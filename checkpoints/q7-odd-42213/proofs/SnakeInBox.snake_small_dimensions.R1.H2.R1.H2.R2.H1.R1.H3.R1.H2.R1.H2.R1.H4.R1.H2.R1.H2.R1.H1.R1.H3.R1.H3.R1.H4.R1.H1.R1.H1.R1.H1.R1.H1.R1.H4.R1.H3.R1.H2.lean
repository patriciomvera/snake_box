import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616867) (lf 57349) (lf 57349)) (lf 1035923583082487942) (lf 1859779) (lf 8523833403)) (node (node (lf 112709673787525) (lf 1597512) (lf 112709673787525) (lf 112709673787525)) (lf 16040452239) (lf 16040845519) (lf 3227925)) (node (lf 17044108140551) (lf 101717107859607) (lf 140202699514015) (lf 3424585)) (node (lf 52231030431767) (lf 139100905971869) (lf 15906676941) (lf 3506559))) (node (node (node (lf 2483101701) (lf 105564391079976) (lf 2483101701) (lf 2483101701)) (lf 828759099802157192) (lf 5436416069) (lf 1711436585126035516)) (node (node (lf 96217938911367) (lf 786504) (lf 96217938911367) (lf 96217938911367)) (lf 11879702673) (lf 2007261) (lf 3359007)) (node (lf 1261021641035644936) (lf 105565532881064) (lf 7315693637) (lf 3293533)) (node (lf 8191210140077751713934) (lf 69823216705591) (lf 16040911023) (lf 286744))) (node (node (node (lf 2617319431) (lf 12080382004) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 1794243) (lf 140204578824383)) (node (node (lf 7674638256168252833928) (lf 15301697636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 6376087579) (lf 3309867)) (node (lf 981871590655615122) (lf 35738222026781) (lf 131407143297191) (lf 3228009)) (node (lf 55528894275589) (lf 140200686117023) (lf 1007667) (lf 86871887822876))) (node (node (node (lf 22541666164743) (lf 15772074038) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 15906611405) (lf 3227907)) (node (node (lf 29139004497941) (lf 16912449656) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 14832738461) (lf 3178813)) (node (lf 86322065875085) (lf 95509714830349899919622172) (lf 1621351947657871400) (lf 3473785)) (node (lf 30239321546759) (lf 106115691421881) (lf 16980549813) (lf 139648446742556)))) (node (node (node (node (lf 548871) (lf 548899) (lf 548871) (lf 548871)) (lf 22542605918217) (lf 15369609413) (lf 16980598971)) (node (node (lf 112710479093893) (lf 15302418532) (lf 112710479093893) (lf 112710479093893)) (lf 26941189333009) (lf 1712209) (lf 3326231)) (node (lf 10256632915856606773254) (lf 9076653869361651925158) (lf 1585320401457348688) (lf 3162443)) (node (lf 10551960982613777399830) (lf 9298023808194401632412) (lf 15906480301) (lf 86871082516496))) (node (node (node (lf 4630683653) (lf 11275075624) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 630851) (lf 9445872513900345000124)) (node (node (lf 927837191354310790) (lf 1925192) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 134155184144532) (lf 3195173)) (node (lf 50029859659795) (lf 8254890043) (lf 125909316706469) (lf 3375457)) (node (lf 106113677893777) (lf 69823216672799) (lf 140203773452495) (lf 12885426200))) (node (node (node (lf 9597689991) (lf 15772057652) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 6241787981) (lf 9445881521099733975230)) (node (node (lf 5570207763) (lf 139653278580836) (lf 5570207763) (lf 5570207763)) (lf 12550856883) (lf 1126021967399051418) (lf 3211569)) (node (lf 1286173) (lf 68723570860061) (lf 1108012517094375590) (lf 3342701)) (node (lf 95119098552453) (lf 105015642808479) (lf 2056437) (lf 100066027552796))) (node (node (node (lf 40133852209157) (lf 12885450816) (lf 40133852209157) (lf 40133852209157)) (lf 3154436111) (lf 1695823) (lf 3326211)) (node (lf 10182836931262867980292) (lf 6936804533563976614036) (lf 69825498701915) (lf 3277119)) (node (lf 121508719730843) (lf 139101174472891) (lf 876643) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 9445602264933595545776) (lf 17114783975) (lf 100066161770526)))) (node (node (node (node (lf 1204357) (lf 15301640227) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 1630279) (lf 9372081034554964132026)) (node (node (lf 1171471) (lf 1925187) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 53331750395921) (lf 3473689)) (node (lf 100615985488007) (lf 9076653868811560468630) (lf 6913040483) (lf 3293515)) (node (lf 88521357582479) (lf 35738356244511) (lf 1957999) (lf 9664266256))) (node (node (node (lf 13221568645) (lf 15771959336) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 12175328519692063703106) (lf 2089087)) (node (node (lf 44533509398541) (lf 15301640288) (lf 44533509398541) (lf 44533509398541)) (lf 12953460905) (lf 1630359) (lf 3211559)) (node (lf 102815008792731) (lf 16845873339) (lf 1062975421309026468) (lf 3490145)) (node (lf 319523) (lf 106115691405495) (lf 140753462198480) (lf 786456))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 7315496973) (lf 17249067261)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 68725987057741) (lf 3506485)) (node (lf 51131384569877) (lf 35738221912093) (lf 6913040457) (lf 3482023)) (node (lf 125905424130181) (lf 7084410014100092207262) (lf 2023651) (lf 10469572636))) (node (node (node (lf 40134926082057) (lf 125357211287616) (lf 40134926082057) (lf 40134926082057)) (lf 91277957943850287122137102) (lf 6375989319) (lf 3547567)) (node (lf 99516339626117) (lf 9002857884217955877012) (lf 69825498701855) (lf 3408193)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 1925347) (lf 3416479)) (node (lf 100616656707719) (lf 9445602263833815416992) (lf 16577781943) (lf 10603986974)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 828759099802173604) (lf 15503843527) (lf 68726792364093)) (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783081) (lf 14027432081) (lf 3326235)) (node (lf 13745439023113) (lf 106115288703145) (lf 1876069) (lf 3227987)) (node (lf 8191075032088930599054) (lf 69823350956087) (lf 13503516619794991923246) (lf 9664659472))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 1925325) (lf 1720444884831944766)) (node (node (lf 7674566190327676371080) (lf 983136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 1794139) (lf 3162411)) (node (lf 102815008776339) (lf 16845856923) (lf 1892455) (lf 3309923)) (node (lf 29140078370853) (lf 106115691372703) (lf 140753461969072) (lf 1925144))) (node (node (node (lf 13356032135) (lf 12214599734) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 15906513101) (lf 141304291885248)) (node (node (lf 15944596496403) (lf 16912449643) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125476) (lf 16980353243) (lf 3424567)) (node (lf 10478164998020038606860) (lf 68723570810925) (lf 8121000009) (lf 3375481)) (node (lf 810742502202318980) (lf 1441187619047702576) (lf 1859763) (lf 10469859356))) (node (node (node (lf 92368171745412) (lf 12885884992) (lf 92368171745412) (lf 92368171745412)) (lf 11745419407) (lf 16040730831) (lf 3211535)) (node (lf 810733704834072708) (lf 1396149973036711974) (lf 140202699612319) (lf 3547567)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 68726792429613) (lf 3359103)) (node (lf 127005875364007) (lf 680003) (lf 8523849851) (lf 15771877406))))) (node (node (node (node (node (lf 155653) (lf 12080021539) (lf 155653) (lf 155653)) (lf 1035927981531652230) (lf 1613893) (lf 114248139091603012690067514)) (node (node (lf 95118293082253) (lf 786499) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 14966972559) (lf 3277077)) (node (lf 30238650343447) (lf 105015642742935) (lf 1144036915530023070) (lf 3457353)) (node (lf 52231030431759) (lf 139100905906333) (lf 15906676909) (lf 3539327))) (node (node (node (lf 1409392645) (lf 11274838056) (lf 1409392645) (lf 1409392645)) (lf 483373) (lf 5436416009) (lf 139104127525053)) (node (node (lf 113810124955783) (lf 15301640264) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766697) (lf 1810581) (lf 3490079)) (node (lf 153933305790472) (lf 1531963) (lf 7315693605) (lf 3342685)) (node (lf 88521357631633) (lf 69823216705567) (lf 17114718415) (lf 11274616856))) (node (node (node (lf 1543626759) (lf 125356405981236) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 1053962173398220994) (lf 140204578693311)) (node (node (lf 1204243) (lf 15772450916) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 14832853147) (lf 3326251)) (node (lf 981886983952629915) (lf 68723839311931) (lf 1108016365720846534) (lf 3178861)) (node (lf 88253503491431971867082756) (lf 105015911309471) (lf 679987) (lf 10469269532))) (node (node (node (lf 40133852209159) (lf 12214796342) (lf 40133852209159) (lf 40133852209159)) (lf 3288719375) (lf 14832738445) (lf 3252619)) (node (node (lf 29138736029701) (lf 17046683768) (lf 29138736029701) (lf 29138736029701)) (lf 103916265447603) (lf 16980353181) (lf 3244349)) (node (lf 103914386186389) (lf 95509714816837451367415836) (lf 1925227) (lf 3506553)) (node (lf 56628540153895) (lf 106115691421857) (lf 2007269) (lf 10603487262)))) (node (node (node (node (lf 548883) (lf 1597475) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 13758931077) (lf 17114816731)) (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 53331750412361) (lf 3375385)) (node (lf 100615985488019) (lf 9076653869361651925142) (lf 193520556818524) (lf 3195211)) (node (lf 10551960982613777399822) (lf 9298010295745849426076) (lf 139104127590573) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 647235) (lf 9445872513899808129212)) (node (node (lf 26939175854089) (lf 983112) (lf 26939175854089) (lf 26939175854089)) (lf 12953460909) (lf 1827015) (lf 3227941)) (node (lf 10404368998033204142098) (lf 94905178124558541550665754) (lf 130307497435301) (lf 3408225)) (node (lf 88521290514576) (lf 69823216607263) (lf 140203773452463) (lf 548888))) (node (node (node (lf 10134560903) (lf 12080578612) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 7315529805) (lf 9445881521099197104318)) (node (node (lf 1812127763) (lf 15435915366) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 1810525) (lf 3244337)) (node (lf 51129237069845) (lf 35738221977645) (lf 1108016365720617126) (lf 3211631)) (node (lf 125905692598437) (lf 140200551833775) (lf 2007267) (lf 105563585773596))) (node (node (node (lf 22541666230281) (lf 13087801408) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 6376005711) (lf 3350935)) (node (lf 99516339626131) (lf 9002857885867424759972) (lf 53332690034719) (lf 3309887)) (node (lf 103914654638229) (lf 103916399665309) (lf 1007723) (lf 3277179)) (node (lf 100617059377319) (lf 9445602264933595545760) (lf 2089207) (lf 105563719991326)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 101716168335497) (lf 43435608825863) (lf 2072701)) (node (node (lf 25840603766799) (lf 1597547) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 53331750363153) (lf 3490073)) (node (lf 10671546503) (lf 106115288719541) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 122606352326807) (lf 69823350956091) (lf 69826438291535) (lf 9664462864))) (node (node (node (lf 13221601413) (lf 11275272232) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 1695949) (lf 69827243532351)) (node (node (lf 10035389073414974177288) (lf 15435874400) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11879653521) (lf 2023575) (lf 3227943)) (node (lf 120407194837147) (lf 12819325083) (lf 1099004218327990436) (lf 3514795)) (node (lf 417827) (lf 106115691405471) (lf 140753462198448) (lf 15301640216))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 100344827939109294114897932) (lf 141304359002305)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (lf 33538661834773) (lf 53332555702301) (lf 3522869)) (node (lf 10478020865789331144716) (lf 68723839311917) (lf 8121016393) (lf 3359091)) (node (lf 99517413499013) (lf 9371810785588751483038) (lf 2023603) (lf 10469769244))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 7449862223) (lf 3383707)) (node (lf 10537312389) (lf 9002857885867424645268) (lf 12913288357382577569822) (lf 3440961)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 2056427) (lf 3441021)) (node (lf 127005875314855) (lf 1597507) (lf 2023607) (lf 125354929586206)))) (node (node (node (node (lf 106662426886276) (lf 17046683683) (lf 106662426886276) (lf 106662426886276)) (lf 792726454291169416) (lf 13893165191) (lf 1711436586065690716)) (node (node (lf 113809185431687) (lf 16913031292) (lf 113809185431687) (lf 113809185431687)) (lf 11879702697) (lf 114912791199888) (lf 3440925)) (node (lf 1261021641035644936) (lf 105565532897460) (lf 7315693667) (lf 3277139)) (node (lf 8191210140627843104918) (lf 35738356146207) (lf 13503584176538449985582) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 1695939) (lf 1720444884026638398)) (node (node (lf 7674638247921714299016) (lf 16912449632) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 6376104027) (lf 3195179)) (node (lf 120407194820755) (lf 9224227824150620029082) (lf 7449927751) (lf 3391845)) (node (lf 29139809902597) (lf 140200686117047) (lf 140753327751344) (lf 983064))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 14832738501) (lf 3162371)) (node (node (lf 29138736029715) (lf 16913358972) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 14832853149) (lf 3506487)) (node (lf 10478164998020038557708) (lf 68723570810909) (lf 8120999977) (lf 3408249)) (node (lf 1026915284316102788) (lf 175926223028284) (lf 1126035163149254834) (lf 15771861020))) (node (node (node (lf 9887797121270329483268) (lf 138551351017536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 14027448463) (lf 3457297)) (node (lf 1237015) (lf 1396149973036711958) (lf 17114587343) (lf 3211591)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 13429720636300764741676) (lf 3383707)) (node (lf 127005338427527) (lf 811075) (lf 8389615707) (lf 10604183582))))) (node (node (node (node (node (lf 548869) (lf 12214255651) (lf 548869) (lf 548869)) (lf 1384489) (lf 55530505183301) (lf 17114833147)) (node (node (lf 112710479126669) (lf 1597536) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 16040714383) (lf 3227927)) (node (lf 30238247673863) (lf 135801968320663) (lf 53332690051153) (lf 3490121)) (node (lf 10551816850382935736334) (lf 7084401006900703232156) (lf 16980484301) (lf 9663873040))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 876589) (lf 12101424440460528091144) (lf 9445872513900345131228)) (node (node (lf 113811198828687) (lf 15435874376) (lf 113811198828687) (lf 113811198828687)) (lf 97318390276241) (lf 1613973) (lf 3522847)) (node (lf 153933305774088) (lf 4228358203) (lf 13134568224772871192612) (lf 3211615)) (node (lf 106113677910173) (lf 34638307647519) (lf 17114718383) (lf 12080021528))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 1679437) (lf 9445881521099734106334)) (node (node (lf 1543675923) (lf 15301804132) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 14967070875) (lf 3457327)) (node (lf 981886983818403986) (lf 33539064504349) (lf 1108016365720846502) (lf 3244397)) (node (lf 88255274378863047984037892) (lf 140200551866551) (lf 1666398938913718322) (lf 92369446043676))) (node (node (node (lf 13745036271621) (lf 138550679928886) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 15906480269) (lf 3260675)) (node (node (lf 29139004465157) (lf 139654889193596) (lf 29139004465157) (lf 29139004465157)) (lf 103915996995749) (lf 139103053652125) (lf 3277117)) (node (lf 103914386186381) (lf 106115557187765) (lf 893035) (lf 3539321)) (node (lf 56628540203047) (lf 141300197695649) (lf 16443547829) (lf 92369580261406)))) (node (node (node (node (lf 9518817198302440767492) (lf 589859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 15369543813) (lf 17114816699)) (node (node (lf 918828891648401540) (lf 15436636262) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 53331750412305) (lf 3408153)) (node (lf 10671546515) (lf 9076626847213796245654) (lf 193520556818512) (lf 3244363)) (node (lf 10551960982613777367054) (lf 1564735) (lf 130307497500845) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 745551) (lf 9335178535360133824700)) (node (node (lf 44531361898505) (lf 16912449608) (lf 44531361898505) (lf 44531361898505)) (lf 11879686289) (lf 1826967) (lf 3309861)) (node (lf 10404369013426366930962) (lf 12819341499) (lf 1099008066820260036) (lf 3440993)) (node (lf 105563922071696) (lf 96111964126363120197550110) (lf 9372022478413690945710) (lf 1597464))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 6241755205) (lf 9445881518900173848766)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 68725987057755) (lf 3391797)) (node (lf 51131384569883) (lf 35738221977629) (lf 9076870067985174806694) (lf 3285391)) (node (lf 99517145063557) (lf 140200551833759) (lf 2007219) (lf 10469531676))) (node (node (node (lf 40133852274697) (lf 12885491776) (lf 40133852274697) (lf 40133852274697)) (lf 4228243471) (lf 7449747535) (lf 3416479)) (node (lf 10537312403) (lf 9002857885867424759956) (lf 69825498701903) (lf 3350935)) (node (lf 121506840682645) (lf 139100906021045) (lf 1941739) (lf 3375485)) (node (lf 96218610196615) (lf 9445602264933595480224) (lf 17114783927) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 101716168319113) (lf 12027628456416746422278) (lf 68727732019293)) (node (node (lf 9961593105863934074886) (lf 983107) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11215908654132681343016) (lf 12396576851988690042896) (lf 3522841)) (node (lf 12282224791) (lf 101717107974313) (lf 15504023779) (lf 3457357)) (node (lf 122606218043535) (lf 35738356211759) (lf 69826438291503) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 1679555) (lf 1720444884832075870)) (node (node (lf 10035389090457605750792) (lf 876640) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12953460881) (lf 14966907031) (lf 3309863)) (node (lf 102814874558611) (lf 16845889723) (lf 9003074083391570215076) (lf 3539297)) (node (lf 811043) (lf 140200686117051) (lf 130857723101360) (lf 15435874328))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 14027432133) (lf 17249067201)) (node (node (lf 801725406134829203) (lf 983147) (lf 801725406134829203) (lf 801725406134829203)) (lf 29140480991253) (lf 68725987057693) (lf 3359031)) (node (lf 10478164980977407000588) (lf 68723839311901) (lf 8121016361) (lf 3391859)) (node (lf 125906229502117) (lf 9371806279240076607646) (lf 2056419) (lf 125354795368476))) (node (node (node (lf 92918464454789) (lf 12885778496) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 14027448519) (lf 3178765)) (node (lf 12147990677) (lf 1499191) (lf 17114587355) (lf 3506497)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 1941613) (lf 3506557)) (node (lf 127004935774343) (lf 565315) (lf 3080313) (lf 126454441230366)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 828755251310133384) (lf 15503777927) (lf 1711436586065690684)) (node (node (lf 96217938927759) (lf 17046683715) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783057) (lf 1522266157645053970) (lf 3490077)) (node (lf 1261021641035644936) (lf 101717040857256) (lf 6778806309) (lf 3178845)) (node (lf 8191210140627843104910) (lf 69823350956079) (lf 17114718439) (lf 10469212184))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 1794255) (lf 141304358985951)) (node (node (lf 7674638256168252850316) (lf 17046683744) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 6241869851) (lf 3244331)) (node (lf 120409073901723) (lf 1548349) (lf 6912794663) (lf 3359079)) (node (lf 55528894308389) (lf 106115691307167) (lf 1007715) (lf 16912449560))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 15906480325) (lf 3187075)) (node (node (lf 29139004465171) (lf 17046683755) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 139103053766813) (lf 3522871)) (node (lf 88521223397525) (lf 68723570745373) (lf 6778593321) (lf 3424633)) (node (lf 1368103) (lf 175926223028272) (lf 16980549861) (lf 10469965852))) (node (node (node (lf 9887797121271134789636) (lf 139650862661696) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226767) (lf 16040714439) (lf 3522833)) (node (lf 17044108140563) (lf 1396146124410372118) (lf 14966972575) (lf 3227975)) (node (lf 1302559) (lf 103915996946589) (lf 13429788191944845393964) (lf 3408255)) (node (lf 127005875298439) (lf 1614019) (lf 8389615675) (lf 138549069316126))))) (node (node (node (node (node (lf 155655) (lf 12885426211) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 55530236715013) (lf 16980599003)) (node (node (lf 95118293049477) (lf 15301640259) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 8781650092566125265038) (lf 3277079)) (node (lf 10256524826167014998022) (lf 7010591510958326464662) (lf 1585320401457348688) (lf 3539273)) (node (lf 10551960965571011592206) (lf 9298023808194401697964) (lf 16980484269) (lf 85771570872336))) (node (node (node (lf 2483200005) (lf 11274879016) (lf 2483200005) (lf 2483200005)) (lf 483375) (lf 647245) (lf 9445872513900345131196)) (node (node (lf 927837190414786694) (lf 876616) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686313) (lf 14832672917) (lf 3178789)) (node (lf 1269787) (lf 4094124083) (lf 130307497681093) (lf 3318163)) (node (lf 106113677910161) (lf 69823216672815) (lf 16040714415) (lf 12214255640))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 5436448837) (lf 9445881521099734106302)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 16846119067) (lf 3178801)) (node (lf 981886983952621714) (lf 68723570860085) (lf 1071983720075411622) (lf 3309933)) (node (lf 99517413531813) (lf 140200551866527) (lf 2023669) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 139650191573046) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 8707854109071898083468) (lf 3293443)) (node (lf 10182728842672787832836) (lf 101716973625493) (lf 1826911) (lf 3162431)) (node (lf 121506572230797) (lf 106115557187741) (lf 909419) (lf 3187075)) (node (lf 56628540137479) (lf 7121298999747529801888) (lf 2007221) (lf 98966650126366)))) (node (node (node (node (lf 1106053) (lf 786467) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 1026932878448541828) (lf 16846119099)) (node (node (lf 918828892453707908) (lf 876611) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 53331750395977) (lf 3424537)) (node (lf 12282159251) (lf 9076653869361651826838) (lf 193520556802128) (lf 3260747)) (node (lf 105014166282395) (lf 35738356244535) (lf 9298226494919463764140) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 11275165736) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 745539) (lf 9445872510601273245884)) (node (node (lf 44531361882121) (lf 17046683720) (lf 44531361882121) (lf 44531361882121)) (lf 106114751733905) (lf 2023623) (lf 3326245)) (node (lf 87421711769747) (lf 12685107355) (lf 1099008066820260004) (lf 3473761)) (node (lf 303139) (lf 96114251522628260181950494) (lf 17248936173) (lf 589848))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 7315628109) (lf 9408965512754617893054)) (node (node (lf 10403094675) (lf 15436021862) (lf 10403094675) (lf 10403094675)) (lf 837769598330101906) (lf 53332555816989) (lf 3424565)) (node (lf 33537050976269) (lf 68723839311925) (lf 8121016421) (lf 3342703)) (node (lf 125906229469349) (lf 140200551768223) (lf 2056439) (lf 13087506460))) (node (node (node (lf 40134926016521) (lf 12885688384) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 5436465167) (lf 3514795)) (node (lf 12147925139) (lf 9002839869819446395028) (lf 53332689936415) (lf 3375425)) (node (lf 121506840682637) (lf 139100906021021) (lf 1958123) (lf 3391869)) (node (lf 127005338443943) (lf 9445602264933327044768) (lf 2023655) (lf 10603790366)))) (node (node (node (node (lf 1597575) (lf 983075) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 12027736546106338197510) (lf 68727731888189)) (node (node (lf 9961593105864873598982) (lf 1597560) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11215841098488869093392) (lf 14027448465) (lf 3244315)) (node (lf 12282159239) (lf 106115288719529) (lf 1053968771944571074) (lf 3178833)) (node (lf 7010483411371519295630) (lf 35738356211743) (lf 69826438094895) (lf 126453501706256))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 128655344124076) (lf 1794253) (lf 1720444884832075838)) (node (node (lf 6493974569610265067656) (lf 1925216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 135254830006422) (lf 3522857)) (node (lf 120407060603027) (lf 12550824091) (lf 1099008066820014244) (lf 3228003)) (node (lf 1351717) (lf 106115691372719) (lf 1153052362329948336) (lf 876568))) (node (node (node (lf 13355901063) (lf 12214403126) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 14832771277) (lf 17249050817)) (node (node (lf 1220629) (lf 1925240) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 12839492372788972978204) (lf 3408183)) (node (lf 10478164998020038606868) (lf 33538661785629) (lf 6912811049) (lf 3252619)) (node (lf 125906229436549) (lf 1581121) (lf 2056371) (lf 126454307012636))) (node (node (node (lf 79174032212100) (lf 15772155968) (lf 79174032212100) (lf 79174032212100)) (lf 12819226791) (lf 14966989007) (lf 3244301)) (node (lf 12147925125) (lf 34638307680279) (lf 14967070879) (lf 3522881)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 68726792429645) (lf 3539325)) (node (lf 100617059360903) (lf 581699) (lf 2056315) (lf 10604077086)))) (node (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 828759099802173576) (lf 1035941177349128326) (lf 1711436586065559612)) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (lf 12953460911) (lf 1810629) (lf 3522845)) (node (lf 153933305790484) (lf 105565532897448) (lf 59930162520101) (lf 3277149)) (node (lf 8191210140627843072142) (lf 69823350956063) (lf 16040911055) (lf 10603446296))) (node (node (node (lf 1543577607) (lf 12080185396) (lf 1543577607) (lf 1543577607)) (lf 3288702989) (lf 1925327) (lf 140204578824415)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 6376087635) (lf 3260715)) (node (lf 837756402579759250) (lf 35738222026805) (lf 13208364209366475784230) (lf 3424615)) (node (lf 55528894341157) (lf 140200686117039) (lf 1007699) (lf 17046683672))) (node (node (node (lf 13745036271623) (lf 12214689846) (lf 13745036271623) (lf 13745036271623)) (lf 3288719399) (lf 13758931085) (lf 3195139)) (node (node (lf 15944596496389) (lf 17047576702) (lf 15944596496389) (lf 15944596496389)) (lf 11363464594523139899412) (lf 16980353229) (lf 3522875)) (node (lf 121506840682651) (lf 95507501207548606221221916) (lf 8120770601) (lf 3449251)) (node (lf 30239724216359) (lf 175926223011888) (lf 2072821) (lf 138548935098396))) (node (node (node (lf 86321394720901) (lf 589891) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 13893165199) (lf 3178773)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 17114587295) (lf 3375433)) (node (lf 52231030431771) (lf 139100905971885) (lf 16980484325) (lf 3441023)) (node (lf 819750800968704134) (lf 1630403) (lf 8523833435) (lf 139648580960286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a301c56b0c05 0x138c3ee48e7872e 0x23a619e834d0c5a 0xc1e18385d3061d) (w 0xc3e347875f0e59 0x173417948eb8a16 0x74c1be82e985d2 0xb0c18548ed81e2)) (q (w 0x3c40e682e891df 0x23ce2fc863891e3 0xefc11b48f58752 0x16fc31c43b5876a) (w 0x1cee3b8873a91ef 0x18aa046c45f0119 0x1b52315c62f0b92 0x23e6345862f8ef6))) (q (q (w 0x23ee15c811f05f6 0x1dba47ac4f111e9 0x23fe39588fd8ee2 0x240e28589018c36) (w 0x241622f845b02f1 0x14c629885cb0a6d 0x14de2e985d90a89 0x110c047809b0175)) (q (w 0x5ec1978146920f 0x170417d490982e6 0xae417d490b8c72 0x177c3028624921b) (w 0x24463bd8778921f 0xd34489c0e105b5 0xb240a245c38b86 0x15fc42149158596)))) (q (q (q (w 0x173c3124917909a 0xecc1de82369233 0x1de43bd87588767 0x18a248ec5f51237) (w 0x1a6a48fc6050ca6 0x1bc234dc6cf0ebe 0x1da438549218ee2 0x179c1ba891e9247)) (q (w 0x1de43bd8728924b 0x1712494c50d124f 0x8da3a9c6730ea6 0x1d7c367492b879e) (w 0x24b63b486ba8d9f 0x24be2f683cd0615 0x1cc2498c57f0a59 0x24d637a89338e66))) (q (q (w 0x248436649378a1a 0x24ee2f9830a9273 0x8da49ec6050c4d 0x24fe0e381cf1186) (w 0x1bba4a0c3990c71 0x18bc37749438ef6 0x251e1518236928b 0x9a6136826905f1)) (q (w 0xb72136c2b107e1 0x18d41d749498572 0x18aa4a5c5c10576 0x175c313494d8afe) (w 0x19bc34e494f8b9a 0x25460ee82f88d3b 0x1cc42fa866f0ec5 0x1b0439387108cdf))))) (q (q (q (q (w 0x8da398c2290862 0xc324a9c56f0b4a 0xb1c176495583e2 0x3bc00d495781de) (w 0x256e15883e892b3 0x17844aec3750c51 0x132c19e862892bf 0x1b0a0a9c15502a6)) (q (w 0x1d6a0aac2290cd6 0x17d4361c6cd0ee2 0xc2a4b1c94912c3 0x182411b49658bda) (w 0x1a163ab868492cf 0x8da344c66b0d11 0x1dc4366424b8496 0x225e44b801a92d3))) (q (q (w 0x25ae27285850c55 0x6a4b6c7330da1 0x17c42a5496f825e 0x7ac183497183e6) (w 0x25d61e2823692e7 0xf7a3bcc9430ef1 0xac411049439272 0x1d7c3ae4977839e)) (q (w 0x1cf24bdc6f312f3 0x17fc31c473d8ef6 0x1b06360822892fb 0x13224bfc47d0b59) (w 0x17cc1864981826e 0x2616158821e9307 0xbf24c3c94507b5 0x1dca339c6730daa)))) (q (q (q (w 0x187c16d86cf8d9e 0x1b5607084d506b6 0x187a4c4c75f0ee5 0x3dc4ac46cf8d9e) (w 0x262e26a861e92b3 0xbe24c6c39905f1 0x1dba4c7c399130e 0x26461ed89219242)) (q (w 0x8a433a87670d71 0x183c2ed499380f6 0x135436782d8932b 0x248c3a5499786b6) (w 0xf724ccc5990862 0x1d7c380499b873e 0x19124cec72d0e03 0x1d7c36c499f8c0a))) (q (q (w 0x18e417c86d98efe 0x1be03787849343 0x3435e87570cc1 0xdb41bf82369347) (w 0x269e266850a934b 0x187a480c9010a0d 0x26a628788ff91fe 0x13224d5c2b905b1)) (q (w 0xf724d6c13309ba 0xcf417649af8732 0x26ce15c82f89363 0xdbe1b78383046d) (w 0x14344dac9270c71 0x19a24dbc39f09e2 0xb1c06a46698cd6 0xf0c12882368cd7)))))) (q (q (q (q (q (w 0xb0c47782ef05da 0x26ee16485da9373 0xb2411b49bd8c1e 0x27061cc89b2937f) (w 0x187a4e1c6070bb5 0xec41f549c58bf2 0x272649a83da938f 0x264430f49cb8a16)) (q (w 0x24e649c83da939b 0x162422149cf85b6 0xffc2dc85b308ea 0x23fe47f850a93a3) (w 0x18724e9c60d046d 0x68c3e649d59242 0x1ccc38249d78f1e 0x1a5633886948e0b))) (q (q (w 0x324ecc4890a1d 0x492330c6630cc2 0x9cc1f446638d1a 0x23ac09249db84ee) (w 0x16c624485b091d7 0x16cc2dc84590b1d 0x277e098819a93bb 0x48a4f0c33d0c3d)) (q (w 0x3ec08f49e380d6 0x26c606b89b093cb 0x26fe0fc89bf0615 0x1ada4f3c2c305d5) (w 0x19c436e46b78ce2 0x143c4ce84248dbb 0x27ae0f7823693d3 0x5da4f6c38d0c6d)))) (q (q (q (w 0x19c436949ef8262 0x1b4e4d182288ce3 0x27a24d1c5750c35 0xb342ed49e98926) (w 0x1af411449f18c1a 0x209c0f988568d7b 0x1c36386843093e7 0x8da4fac365046d)) (q (w 0x13224fbc37d06d6 0x182c27c89f98266 0x1b343b8868c93f7 0x27fe12882ec93fb) (w 0xb3a381c7510e05 0x20c12d42cf81a6 0x280e2e089409403 0x2816038806d0f15))) (q (q (w 0x494503c30f0a1d 0x282e08182fe9413 0x48a506c5c10c71 0x196c0064a0f91f2) (w 0xea4505465b8cba 0x274e2b989d28cbb 0x284630584f90c9d 0x48a509c4e70a15)) (q (w 0x1d7c3474a15820a 0xbfa50bc6f30d1f 0x18143234a19872e 0x287603481249437) (w 0x14ca50fc2b905f9 0x285c0914a21881a 0x48a50bc07107be 0xe644e64a2380e2))))) (q (q (q (q (w 0xf343274a258bf2 0x28a60718124944f 0x26ca515c1a507cd 0x24b43924987930e) (w 0x4bc0ba492d8452 0x28be04180bc945b 0x28c616d85c10c3d 0x19b633686cd0ede)) (q (w 0xb6a366c34f130d 0x25ba3b7c69312da 0x127c0bd817500fe 0xab405e496d894a) (w 0x261e06b84a892df 0x352519c2cb0bb5 0x193a51ac0ed025e 0x1b445184a37878e))) (q (q (w 0x24d428747758eea 0x28e609981749463 0x23fa49cc93905b1 0xcdc2ed4a3b86b6) (w 0x248c3924a3d8672 0x28da392c4f30862 0xa4c1ef49238c1a 0x27d61b889f4946f)) (q (w 0xf7a51fc2510711 0x11642d94a4186aa 0x283c5054a438b72 0xa744fa4a0b8206) (w 0x2fa522c3ef07d6 0x8b41e94a47813a 0x43c44b4a498456 0x1c403587909497)))) (q (q (q (w 0xd9c1bb8236949b 0x164c2ca873086cf 0x25661ff8958949f 0xfba528c5150a89) (w 0xedc1b34a53853e 0x271a52ac3ef07e2 0xaac14f823706ce 0xaac1d949c794aa)) (q (w 0x28fa52bc3eb07e2 0x28fe17782ed065a 0x27d41d9827307dd 0xaa41d94a5986e2) (w 0xa0a52dc3eb07e2 0xecc14e8a5d813a 0x296c1b889f514b2 0xedc155823694b3))) (q (q (w 0x297e1f583f10762 0x1d72530c1f90611 0x262630f875d9312 0x5d2531c1310675) (w 0x15544524a658262 0x1540ff4a678abe 0x29ae13b830314d3 0x92a536c57f0c4d)) (q (w 0xbcc162824b84ea 0x67a179c3f105da 0x139c0cf4a6f8142 0x29ce018853294e3) (w 0x29d62e585d905d5 0x29de2e585d905dd 0x3253cc465011d 0x17bc2a446698cd2))))))) (q (q (q (q (q (q (w 0x7f41864a7b8a2a 0x29fe04e819e94fb 0xf4a540c099017d 0xf2c4ba4a83865a) (w 0x2a16118838892eb 0x2a1e2f281d705dd 0xb0c47782770619 0x2a2e3bc863a9513)) (q (w 0x2982546c5cf0c4d 0x2a245414a618be2 0x27fc1774a8391de 0x1bda547c5e713ff) (w 0x26e454146f78df2 0x26e616182ed1512 0x2a0e1dd85ed11dd 0x1cfa548c9d30c8d))) (q (q (w 0xda411b473f8ebe 0x1534467475f86f2 0x8ac118838a9527 0x2a562eb86468717) (w 0x1a9254bc5150a85 0x17e431b46a58df2 0x17d44bd83dc9533 0x274a54ec39f1537)) (q (w 0x2a7e32686490b4a 0x2a8645683550fa1 0x17dc17d838d0c91 0x24ac54f4aa38b82) (w 0x24ae2f4859d1246 0x2a961b882ab07e1 0x2a9e31285d50a69 0x274c11b83c70c91)))) (q (q (q (w 0x175c2b686269553 0xdd41f582ed05e6 0x192c2e7864c85e7 0x236019808c8c97) (w 0x16b2308c5730c21 0xffc20f45ad8ade 0x145e2008516883f 0x163a207c3fd081d)) (q (w 0x15bc4bf458f8ada 0xb3e19b82ce8c9b 0x15f24bfc3131505 0x15942bd457d8aca) (w 0x7a60d881e88af7 0x105224ec3f90939 0xfdc20b441587ee 0x70e0d781c2882f))) (q (q (w 0x16622cdc5670b35 0x15a428945998ace 0x7160d781c48a27 0x2a9a510c5e31441) (w 0x17c44df4a838bba 0x8be11789d0937f 0x23a24e8c1a714b5 0x135451d48e98bbe)) (q (w 0x293e2b38a4e9477 0x25b252cc1a714b1 0x5c483496d87fa 0x252e15c894a920f) (w 0x32333c6670019 0x1994006465f8cbe 0x199635c8228801b 0x8a235cc6bb0451))))) (q (q (q (q (w 0x1b1413842298d7e 0xcae36f832a84e3 0x10c235dc7090861 0x1c3c21846bf8e16) (w 0x1b7e38884308d8b 0x114a218c7130861 0x1c6424e44538e2a 0x127638d849c8e13)) (q (w 0x144a385c7370a25 0x1d542e245138e72 0x180e3b586028b8b 0x1712350c77b0d41) (w 0x1d4433d45c58ee2 0x9c63a882708cf7 0x1a4a229c75108a5 0x1ccc35146938e66))) (q (q (w 0x1a7e37c869e8d47 0xcaa33ec6f90cf9 0x1d9c373432b8df2 0x19963b386648dcf) (w 0x1aa235dc7670d75 0x1da432f46a98ed2 0x1ae63b486b88cbf 0x1a0235fc7690d7d)) (q (w 0x1d5c35546818eae 0x1ace3ab86b28d57 0x1d0237cc7570df9 0x1d5c38446fd8eae) (w 0x1c2e3ab870a8e13 0x8a2006c74d0019 0x1d3436242298e9a 0x1c3e39387208d8b)))) (q (q (q (w 0x1b7a333c7270ccd 0x1bb435746df8e4e 0x1a6637686988d5f 0x6a21dc43b0035) (w 0x202c00d43fd87fa 0x1c46449801a8ddb 0x6a1f9c3f30035 0x100400d43ff87fe)) (q (w 0x10d621a801a8803 0x6a220c4410035 0x222400d4713904a 0x1c66440801a8e2b) (w 0x6a38dc86b0035 0x227c00d47219136 0x1cce42a801a8e4f 0x6a39bc88d0035))) (q (q (w 0x221400d47398f5a 0x1d3641e801a8e83 0x110a00dc7cf0035 0x4c22140198032) (w 0x5e00b84428027 0x1c2a221c1b50a25 0x26fc1834513836a 0x1d460d1896c8e17)) (q (w 0x228a3aac00f120d 0x1d9e2af87578ab6 0x1b4e15e82bb0da5 0x1da617082db0376) (w 0x4c00b8019112d 0x17c42a4476b91ae 0xc223bdc1f30ee3 0x1eb616181f3147e)))))) (q (q (q (q (q (w 0x18344ff838905d9 0x1b0c16d47cf8bae 0x73c16382ee9017 0x20f64ba8964904b) (w 0x17d442ac97b07b5 0x22062ce85b290d7 0x2322442c1cd05dd 0x1fba444c8af0ab2)) (q (w 0x215a446c7f30ab2 0x226e42d88938ab2 0x215a3e7c5c90f9d 0x210a44fc7ef072e) (w 0x22b2483c83f0ab2 0x92a463c8c70ab2 0x87c10e8309078a 0x7cc2f6859d0a6e))) (q (q (w 0x25b62ce85368497 0x274a4bdc97b0be9 0x191c2a2858303de 0x14542f4859d1102) (w 0x28fe0f98544937f 0x17b428a8a5b8b3a 0x2aae271862a954f 0xfba4a1c94305b1)) (q (w 0x164431b4aad876e 0x2ac627f87fa955f 0xba2559c03505d5 0x139c25b4ab581ea) (w 0x18a41278966956f 0x181432449678c56 0xd412981da9573 0x18a42eb82eb05da)))) (q (q (q (w 0xa7411b41db8c56 0x3fc33042a98552 0x25f6274897c9577 0x298a55ec4eb0a15) (w 0x13dc4d64a63858a 0x43406a49ad8c0e 0x3ac09782c7157f 0x2b0603f871501d7)) (q (w 0x1a1e084800d0d0d 0xbea561c9270a15 0xc2a562c0ff0582 0xb0c18981150772) (w 0x27941834ac78be6 0x2b26274850a93cb 0x1daa55cc5eb1571 0x2ae42408acb89ea))) (q (q (w 0x1b92566c5eb1436 0x2ae21b1c3630452 0x2b3e32984ff0782 0x2b22006c00d0d05) (w 0x117c0474ac9899e 0x2b4e081812295a3 0x11741788037081d 0x18a431584a90bae)) (q (w 0x178427180f515ab 0x3bc07b83f295af 0x2b6e230862895b3 0x18a423084d90ed5) (w 0x1daa56ec605127a 0x199a56fc4fd09ee 0x6438d4ae181b2 0xbe238dc013002e))))) (q (q (q (q (w 0x5c3934ae38b82 0xfb2572c8df0026 0xe8c31c4ae78782 0x2aee0828aba8747) (w 0x2ba60d481a50f11 0x1a2a575c10305f5 0x622576c6391222 0x242a577c7830d4a)) (q (w 0x1cd439486dd1222 0x15ac30e88d89217 0x118412d4af18aca 0x4c078817b03a6) (w 0x4c438a8ac1046e 0x26404f809d0266 0x3ac461819f0336 0x117c019840e9583))) (q (q (w 0x179c07a817b0952 0x2bd62b5861a95e7 0x187a57bc2bf0b89 0xd261a48af98bfa) (w 0x225a57dc5eb0c9d 0x292a57ec10d0226 0x99431b4a4b822e 0x99431d4aff84c2)) (q (w 0x194c49e4b0184c2 0x2c1606b81249607 0xba417882c3063d 0x97c5718afe960f) (w 0x19545734ae384c2 0x2c2633286c695cf 0x125624a86bb0e2d 0xbb22bec2410af9)))) (q (q (q (w 0x267a38bc2c30626 0x1a242184b0b8ca2 0x2c363288ab88d13 0xeec1f48371153d) (w 0x1c82587c6550626 0xbfa588c117021e 0x2bd2589c26104be 0x8f43104af58aca)) (q (w 0x2be258bc579162b 0x69c5734b198686 0x2c7628f87529637 0x2b9a006c00d01d1) (w 0x1a543b24ae7834a 0x1b2e33086ca963f 0x2c8647284ff0ff9 0x1c32591c59d0b71))) (q (q (w 0xdd44f34b258916 0x21a2593c3130bc2 0x18a2594c8990cae 0x1d22595c2f10bae) (w 0x15f62b2857d02aa 0x1d262b585670c69 0x2cb61c986010c71 0x192a595c5e11655)) (q (w 0x11b431a4b2f8b3a 0xf6a598c4ed0a1a 0x185458e4b338726 0x2c76062800c8c2b) (w 0xff259ac46f0a19 0xe441ed4b37806e 0x98c0c24b398686 0x35c1784b3b84c2)))))))) (q (q (q (q (q (q (q (w 0x28560308a14967b 0x193a58ac2411629 0x100c2544b3f8b3a 0x2d0e38287629683) (w 0x2d162f5859d0a95 0x51a5a3c1a71501 0x3d42544b49834a 0x2d3608a83109697)) (q (w 0x18e238dc8770e35 0xe6c1ee4b4f89da 0x2d4e300863696a3 0x24f25aac10305f9) (w 0xdfe2f0837f0b0e 0x2d5e04f84970179 0x121a4f6c59113d9 0x27c24b859f0832))) (q (q (w 0xaac1f64b5989fa 0x19541e081a5153e 0x1b7c3a3857a96b7 0x2d7e3a7859896bb) (w 0x12da5b0c0130e29 0x16ea535c64f14d6 0x112c3984b638aea 0x2d9e187812296cb)) (q (w 0x2cca5b4c59d0a89 0xa343604b338686 0xe741ee4b6b850e 0x16840fc854496db) (w 0x2c3c1558a9e96df 0x2c3e32a85ed0776 0x18e25b8c3b707d1 0x248459c4b739222)))) (q (q (q (w 0x248639887251632 0x193a1d7c6e9075d 0x157445546e98baa 0x15d42d84b75918a) (w 0x16c630d850f0b22 0xf6a5bbc76716e9 0x2c142544b798dee 0x2cb65968730960b)) (q (w 0x2dee34786f307b5 0xf725bec9110c75 0x13743b54a8b9516 0x18243164b7f89ca) (w 0x25633c80949703 0x18bc4888a0305f5 0x19541da8a9e9407 0xa7c1da8a909707))) (q (q (w 0x1c5a548c6550556 0x1c5e2f3837301ea 0xbfa5c2c4df0ed5 0x69c1f64a0f941e) (w 0x16745214b87856a 0x2e2632a859d1522 0x40c09188f90cb9 0x2e361c683e89717)) (q (w 0x19745c7c6d911e9 0x26464c889c48cbb 0x23ca5c8c6090c4d 0x11ac2854ac39586) (w 0x267c13f8aa89727 0x189a5cac37f1572 0x2e5e11b89a50b0e 0x2e6627885f911fd))))) (q (q (q (q (w 0x103a5cdc017166d 0xf3c54f4b9d8026 0x13541aa89cc973f 0x27564ea83da939b) (w 0x2e8627684e90dbd 0x1c3247cc8f905fd 0x12da5d1c4ed09d2 0x2cd40c64ba58832)) (q (w 0x1a2c34786a10e5a 0x2b9259ac1030246 0x2d82572c8df0032 0x1ca25b0c8c3002e) (w 0x13fc3f74b7d96fa 0xe5c5054ba7915e 0x227427f87ec9417 0x46e349811a9753))) (q (q (w 0x24ba5d5c01d081d 0x31c006492f822a 0x2ebe265850a975b 0x2964522827f13e9) (w 0x143a522c1a713a2 0x135428544918922 0xaac14f823694b3 0xdfe1bf83b49763)) (q (w 0x4945d9c30f0a19 0x1bbc31782fa976b 0x27341ed85c1176f 0x2ee61cb810306aa) (w 0x280a5ddc5fb0c35 0x9ec0ff4a038732 0x145a5dec5490a86 0x2acc1764bbf8ae2)))) (q (q (q (w 0x142c49386349567 0x2f062fc8634924f 0x5ea5e1c2c3125d 0x16943234bc5810a) (w 0x161426f890e978f 0x5fc34f8156921f 0x23fc4e680d70eee 0xd542fb87cf0c3e)) (q (w 0x27405e417f89aa 0xbb25e5c2a11793 0x2da5e6c0f513ee 0x15644134bcf8132) (w 0x2f4e18a883317a3 0x175c16283d10c9d 0x2f5644d886287a3 0x2f5e415831510b5))) (q (q (w 0x2f5c5ea8b7717a5 0xa2c5a84bd396ee 0xe5c58983dc96a3 0x248639289210206) (w 0x24841cb835307b5 0xa6c11b49218e4a 0x16d44918bd5854e 0x1f7409887fa97af)) (q (w 0xd541c683970676 0x8dc4e9896d067a 0xa6c10883df07ba 0x2f6646b8285054e) (w 0x7345a2841d112d 0x22412d4bdb841e 0x106411b83ff0ed6 0x25b42a181ef03ea)))))) (q (q (q (q (q (w 0x3ac5ed82f10bb2 0xd543ee80f517bb 0x1fec30f8923067a 0x248425c84eb0bf6) (w 0x205c2f5863109ce 0x167444a88d711aa 0x1a40064bdf97b2 0x48c08f803d0252)) (q (w 0x40c1cb818d0312 0x2f7201ec6a50d2a 0xf43fd84ff1246 0x205c2f582d101ea) (w 0x12e42ce889511ae 0x20c3ee403d8fba 0xcf41aa81c704b6 0xe341e783db046e))) (q (q (w 0x12643b5860b0c9e 0x1a40318bac8253 0xe5c59a8189023e 0x63635286950206) (w 0x8dc1ff808704b5 0x25b42a181ef03ea 0x3ac5ed82f10bb2 0x6343fd84ff1246)) (q (w 0xcf41aa87dd01ea 0x235c40b85eb05a2 0x1bdc5ec859d112a 0xe5c558864e966b) (w 0x23fc1ed85f7071a 0x2cd659a8ab18bd6 0x2eb64b681f5112d 0x70c178801d058e)))) (q (q (q (w 0x1f740db86af01ea 0xd4c1aa85250862 0x18842de85fb067a 0xacc2da85750c36) (w 0x124c24584210f32 0x23541688489091e 0x1544467859d112a 0x108647e873b0ab2)) (q (w 0x2f7c49085751775 0x225446a88170c62 0x1a420384248d5f 0x2c4c0828abb082e) (w 0x1c341ca86fb07ba 0xf2203c7310d7e 0x101c2fd89030aea 0x2ac419e835306aa))) (q (q (w 0x225446a88170d5e 0x1c0436e8b190b3a 0x1cd437b8bd90e5a 0x15642a888cf0a1e) (w 0x248c46b8128807b 0x115c22a8b048253 0x4a43cc849b00da 0x7a2203c5eb0b6a)) (q (w 0x97c08286bd0d66 0xe341ee82f905f6 0x17042fb83530c9e 0x101c2ba861b0c42) (w 0x17ac27384ef0ff6 0x233c2ce88d5102e 0x1a5436e86f71632 0x101e234850f0e6a))))) (q (q (q (q (w 0x1abe081839705f5 0x143c39a86f71669 0x7744b64b358b3a 0xe345eec2f105f2) (w 0x13fc075864f17b6 0xb4407a818d0ff6 0x167444a88170bd6 0x17042fb87dd0dba)) (q (w 0xd5459a85750c36 0x16742038ab1067a 0x143c39a86f717b2 0xe544a84b35919e) (w 0x1a9c178866512da 0x6dc01281c301ea 0xcf41aa85250fba 0x188412385c10b7a))) (q (q (w 0x10142bb84530c36 0x1cbc36e8b35007a 0x2c64210850f0e6a 0x205c168873b11fa) (w 0x15642a888cf11aa 0x118422e84a8804b 0x35c3fd8b590ed6 0x1e6409284b909d6)) (q (w 0x122c21189210b6a 0x142c244848f0926 0x1a343958bd90a1e 0x167401286f10dae) (w 0x235444a8879119e 0x18c42ac8551102e 0x2f5a012c2f5063e 0x17ec3f7861b0aea)))) (q (q (q (w 0xf627388a909d6 0x14941c681b717b9 0xcf455080f50c9e 0x18842e085f70b7a) (w 0x248422385770c36 0x1224273846b007a 0x23f4499850f0a16 0x167437b86dd0e76)) (q (w 0x22943b2875b0ec6 0x21fc436854f0bea 0x94455880d114e 0x19642f5863116ee) (w 0x965e982f5063e 0xf1c092893f1679 0xbe45608069056e 0x2c4c12f80fb1576))) (q (q (w 0x199412e83951536 0x1f543a187450346 0x92419e83550af6 0xacc3f9861b0c3e) (w 0x24843ca84eb0bf6 0x123c249848b09ce 0x24cc58c850f0a16 0x1bdc36e869511fa)) (q (w 0x17d43b2875b0ec6 0x204444388a310e2 0x18c401288c51182 0x2f4c17a831f0cb2) (w 0x70e22e840e804b 0x2f5c22a81290935 0x182c4fc412991ae 0x4a422e876b048f))))))) (q (q (q (q (q (q (w 0x111e50587fa880b 0x95c10d875103ba 0x163c00781cd0062 0xacc2da845d081e) (w 0x122424984230f32 0x27dc1e882f088a7 0x30c5ed821b03de 0x17403480630cc2)) (q (w 0x235c40b831f0bd6 0x10921e8c59d112a 0x2d1438185bd8822 0x282c09181dd0d22) (w 0xacc3cc49518206 0x5f44a8806d07a2 0xc7c31884e70e4a 0x235444a870d05ea))) (q (q (w 0x47c063812c87a3 0x40c1cb81891672 0x7d44fb8750825b 0x1b410d879903de) (w 0x105a3a8c8d700ba 0x1d440918425020a 0x4b43fd80eb17b6 0x1a54352870117b2)) (q (w 0x143439a872d0dee 0x10c437d869907a2 0x235417a831f0d7e 0x1f7407a88cf112a) (w 0x2eac58e43d18806 0x48c092845d020a 0x1c1c37b86950252 0x205c1688751084a)))) (q (q (q (w 0x100c2ce87dd112a 0x248c0758bdb17aa 0x139c27784710ff6 0x16743ee88d70bd6) (w 0x13fc202412988d2 0x1bdc0c68bd90ff6 0x11a4094850d0e6a 0x2d2c2ce845307a2)) (q (w 0x205c44a87dd119e 0x17ac16885590aa2 0x2f4c17a831f0cb2 0x133426884d50996) (w 0x156443c4129804a 0x2e9c5eb41298252 0x1224282812d0fde 0x133426a85eb0c62))) (q (q (w 0x2f5a1e8c59d1152 0x10165ce845508ba 0x10645d28191090d 0x95c123801315e6) (w 0x163c3f78ba7081e 0x14141e8812d08ba 0x132c2f586310912 0x13543e888a9099a)) (q (w 0x7c006412d8b3a 0x47c17f8ac50082 0x64608183970246 0x1c9434c812d0a19) (w 0x133426886310862 0x1012096c87f114e 0x2e9c123812d08d2 0x22942ce81910fde))))) (q (q (q (q (w 0x1a5435289330a9e 0x1d943b186f70dba 0x21b43e88b4b0bea 0x22ac40688a910fe) (w 0x17ac31882d10252 0x2f4c17a831f0cb2 0x4a601284d50996 0xf3c1418213017d)) (q (w 0x2bcc4fb85a5013a 0x124c3ca82b30346 0x84e45188c30912 0x22fc1e8c59d17ad) (w 0x2d842a9845508ba 0x84c286872508d2 0x1fcc27f80eb048e 0x1b7434a89330322))) (q (q (w 0x2d2c2fa87650ec6 0x221c45188710faa 0x231446188c11022 0x135426884cd0252) (w 0x18c416880250996 0xbd418f86590bd6 0x15dc398402597a6 0xf7c3108395162e)) (q (w 0x17f437b88fd07b6 0x23fc39a872b0bf6 0x2e4c28741298a16 0x84e2fa87631266) (w 0xbe2202cb09052d 0xbf220bc39503ca 0x1af43338abb03ce 0x2f4441544718d82)))) (q (q (q (w 0x14165bb8833090f 0x100234cc66f0a15 0x43c08b897511da 0x7cc18683090a8a) (w 0xb0c45488a50b3a 0x17ac44d85590a9e 0x774142821e8d7f 0x48c17f83dd00ba)) (q (w 0x26c237dc103072e 0x1abc08f83db056e 0x2ad23a8c103072e 0x111419e858f038e) (w 0xf42ba89210c42 0x21fc452859d07a2 0x15642a7880d1152 0x12242738751111a))) (q (q (w 0x24cc57a850f0a16 0x1bdc36e869511fa 0x17d43b2875b0ec6 0x17ac31886bf0426) (w 0x25d44768714807b 0xc34184810f022e 0xb0c2a988bf03e6 0x2a024b6c8c30bd6)) (q (w 0xcf4478871500e6 0x17ec15981a30c3e 0x124c49080eb0f2a 0x142c3f98489091e) (w 0x23f449987510a1e 0x1d8c37b86dd0d2a 0x84c2fa87650eb6 0x221c451896d10b6)))))) (q (q (q (q (q (w 0x18c401e88c11022 0x7ac1e58308807b 0xf421e5c2c3179a 0x2e744b6c45508ba) (w 0x2d2c123812d08d2 0x22344548ba7114a 0x24cc3a885590a9e 0x1bdc36e86950d4a)) (q (w 0x1afc2fa87650ec6 0xf426585eb0c62 0x11745ac8b60825b 0x122424983d10f2a) (w 0x1afe27f88c30bd6 0x1c94234896d16c1 0x3ac12386bf0a1a 0x24cc0c887f309fe))) (q (q (w 0x1d8c45f86dd0d2a 0x216c2fa85530eca 0x221c4518b4b0796 0x4b446188c11022) (w 0xf426584d1099a 0x5242f5863105a2 0x4b646b83ca807b 0x64605f802b0179)) (q (w 0x1afe4788bad05d9 0x1dac4fb84651791 0x68c5ac84b90d7e 0x1fec49085b501d6) (w 0x1bec28580d70566 0x1a3439581250f32 0x124c24586f10dae 0x1224210848f0846)))) (q (q (q (w 0x235c46a88170c62 0x17ac0968863112a 0x216e2a888cf0b3a 0x17ec2bb84071241) (w 0x187c3108ab10536 0x205c318833d13ee 0x22ac44a88d711aa 0x1b7437b88cf0b3a)) (q (w 0x143c39588fd0e6a 0x7d420e8b44880f 0x3ac20388f1112e 0x1b7434a86fb0ff6) (w 0x216c28787350dee 0x4b44318551119e 0x22ac46285eb16ee 0x103c476858e825b))) (q (q (w 0x16742da440788ba 0x91c22a876a8aef 0x139c27787fb07a2 0x2cda2c7c46911ae) (w 0x30c10f822103ea 0x18c3cc86690566 0x205c02e806900da 0x10645a246fb912a)) (q (w 0x11544fb876b03de 0x3ac1e882470d7e 0x91e46b85eb09fe 0x163c286818d0e69) (w 0x1fec4a886fb0862 0x233c2ce8453048e 0x218c20184070aa2 0x133407a83cb1696))))) (q (q (q (q (w 0x22ac09684cb09a2 0x235446b8895118a 0x17ac168803d102e 0xa441ef403d8292) (w 0x636277850c825b 0xffa123c1eb0611 0x2d1407b80ef0096 0x27cc3d6824b061a)) (q (w 0x15642a788a9114a 0x224c2f58b770586 0xf442ba86208797 0x22344548aa1114a) (w 0x23f43a885590a9e 0x1d6c37b86dd0d2a 0x139c1e585f50eca 0x19bc287850b0912))) (q (q (w 0x17ec5b243cb8bd6 0x18842878b1504c2 0xf7c1ed8b190c3e 0x1d8c37b88fd1266) (w 0x84c2fa87650eb6 0x204444387d506aa 0x1f52109c3cb1182 0x13541e5c7d10ab2)) (q (w 0x17433142138426 0x1eb4125842101ae 0x1fec0bf85db0a2e 0x19642f582c31786) (w 0x1f7426a88c511ae 0x35c3e785da82ff 0x1a7c3a98157056e 0x130430f87770eda)))) (q (q (q (w 0x2ee439285fb097e 0x18c45df88cf0a22 0xd54462889511aa 0x193a125c7dd09aa) (w 0xf6c06b838d0f9e 0x108c378868d024a 0x139c125859d0842 0x122c0bf88630252)) (q (w 0x205c2f58b77091e 0x22ac462889511aa 0x84c3ee84d506aa 0x19640128505007a) (w 0x2aec47788628253 0x49409180df01f6 0x1af4364829700da 0x2c5c130838d0d72))) (q (q (w 0x23f41ef83db1632 0x1cd439586f70d2a 0xd5444a88d5102e 0x5fc094850e82ff) (w 0x231445587dd09aa 0xf42f58b770426 0x9632c80250a0a 0xf6438855910d9)) (q (w 0x2862012c02510f2 0xd3c30e41298206 0x84e499876282ff 0x12a2125c4930a19) (w 0xac04743d18a56 0x1df2015c0bd017e 0x144054408f8b8a 0x178417940518906))))))))) (q (q (q (q (q (q (q (q (w 0x101e2f68a1a85e7 0x2ab2210c57f0c49 0x297c1b4875f1762 0x13062f88a7c88a7) (w 0x2a42282c5830769 0x51228bc5e90b3a 0x15d4298458f865e 0x1afe2c085ba8cc7)) (q (w 0x13c437dc5f91475 0x9ec2a082008ea3 0x194c50d454180b2 0x114e32b84528edb) (w 0xfaa3d6c09d032d 0x20b23e7caa5076a 0x14ba3eac8270aa6 0x14ba42dc58303aa))) (q (q (w 0x12242db48938a2a 0x15410048ed8aea 0xdec271891e91e3 0x25464da850a9243) (w 0x25b60d482a907e1 0xd4c4d8cb1507bd 0x17e448e8636936b 0x6c40d982f8923b)) (q (w 0x9b618c826c9417 0x17d450cc62f0eb1 0xae452fc2fb1477 0x2a0628a85da94fb) (w 0x622548c3991139 0x13c43c186a50752 0xb1c59b4aa191ea 0x47a558c2e905da)))) (q (q (q (w 0x2ac42544ab581c2 0x2b062d2864a9563 0x171432a85f91139 0xfec1fc85f50eb6) (w 0x2c562a7888a9613 0x17e444e86450b3a 0xfe42fa875b0b8a 0x17d258bc88707f6)) (q (w 0x2cf63a98b358eb2 0x1744118977110d 0xfdc212855f0ab2 0x2c2458b497787ea) (w 0x171c2ef85e31132 0xb6c07087cc96c3 0x2ca4314833d06f6 0x1fb25b2c3d71132))) (q (q (w 0x192455183c10206 0x227432a8b938bd6 0x2d845b28ba58bf2 0x1d6c36e86710b8a) (w 0xfe415c85f50eca 0x130c26284c707f6 0x2d8644a87ab10a6 0x2e4e2fc8b931139)) (q (w 0x2e0c411831913fd 0x23d4091889d00e2 0xbc25d5c8910206 0x1f3459b84d513c2) (w 0x22724f0c1330276 0x1fb447a8bab0bd6 0xfe43a982b713c2 0x2e9448884c507f6))))) (q (q (q (q (w 0x1a5447e84a910fe 0x1d6456c85e70dba 0x131c2fa87650eb6 0x18a24f0c4c3098a) (w 0x22641ba85e11652 0x131c5b0883b13c2 0x220c42983d70986 0x22624f0c8950f56)) (q (w 0x8a43014b618bbe 0xe541cc838f0476 0xd341ed82d907be 0x1bdc217888f1012) (w 0xf6a301c2b90ce2 0x189419e86511522 0x15644434a918c5a 0x17d25d6c57f174b))) (q (q (w 0x25ec5484bc392f2 0x2f365d6887e9793 0x131c5b08bd19792 0x222a5b0c8990986) (w 0x153c44e87ed1256 0x1bdc1ed8399072e 0x221c44885f50eca 0x2f4e12b892b8afe)) (q (w 0x21a444a8b6110a5 0x2ac04a4b6193c2 0x48c0c283530d72 0x1a941ed8b391626) (w 0x1d9437b86dd0d2a 0x202421585f51536 0x40c1cb8009111e 0x13cc1ca892c812b)))) (q (q (q (w 0x271458c89b507b6 0x1f3426a83550a16 0x1bdc47e89330266 0x1d943ad87630fda) (w 0x202421585f5012a 0x2ae093842f111e 0x264a33ac67500f5 0x2ac3d540b18162)) (q (w 0x27844348b611106 0xf7a055c853112a 0x143c0ac89b50162 0x223c40484d506aa) (w 0x2cfa058c429000a 0x14fc44589938bd2 0xfec21583f70b36 0xa440aa874f113a))) (q (q (w 0x2f42148c88f1012 0x2b045cb459b8bbe 0x1d3e30288910ca2 0x19124f0c6050b35) (w 0xf6a59fc5e90b3a 0x1d942fa4b61869e 0xfe41948af6972f 0x2d0c2fa432987f6)) (q (w 0x6400983f295ef 0xcbc1b981449687 0x2f5e2ad882297ab 0x21fa5ecc7630be9) (w 0x2f764118bdb8abe 0x1f325efc37b0c55 0xdec3144be1825e 0x73c18c82e897c7)))))) (q (q (q (q (q (w 0x2f9e18c8bdc97cb 0x2f5a5f4c37505d2 0x2f5a5f5c3f3039a 0x2fac06982ed0632) (w 0x2f5e1ba85e1110e 0x2f5c5f2cbe517b9 0x2f725ebc37517d2 0x2c245c94be9839e)) (q (w 0x23f430f85c10bee 0x1d943ad84e70dba 0x220c26a85f50d32 0xbb419e83730f9a) (w 0x156c41185e70632 0x221c5f5888701a6 0x226442987ab17d2 0x2e9443f4b0997ae))) (q (q (w 0x2f5c5ea8be497af 0x2f9c1774bd58156 0x2f5c2f28bd501a6 0x18b2584cad91612) (w 0x189a5eac5df09c6 0x162c2ee860506f2 0xcbc26f862897cb 0x50c0a0801917d3)) (q (w 0xed455c84ff09f6 0x194c3028be51242 0x1082329c5e31122 0x1d6c2fa44218bc6) (w 0xfe42fb8b3c97cb 0x1aac0e24beb87f6 0x1ec4d986770412 0x143c1ab80af0c66)))) (q (q (q (w 0x49416d81530a16 0x19c434f85c51266 0x1d6c3b186dd0d2a 0x220c2fa89630eca) (w 0x141fc84210996 0x1464093842907f6 0x1f340708653113a 0x2ca415c85e317d6)) (q (w 0xfca03dc61307ae 0x2d92057c0cf01e6 0x1d6c33885c50bee 0x1ec27185f50eca) (w 0xae41fd83f90c26 0x6a405f407b8bc6 0x1224411878f0562 0x78c04880ad00ba))) (q (q (w 0x2d540c381230a1a 0x2e4c2738ba90206 0x17e444e85f70caa 0x1a9434a86dd015b) (w 0x220c3b189330eca 0x17ac2ed85151116 0x17142fb85f9113a 0xfec1fc85f50eb6)) (q (w 0xb6a0a9c5e3024e 0x3841ad81e392c2 0x1ec44c81530f9a 0x20ec16782b917ae) (w 0x214c3d580ab1612 0xae407081e280f7 0xe3c058888282a7 0x23f449983db072a))))) (q (q (q (q (w 0x1d6c3b186f70d3e 0x1f341aa85f50eca 0x176451040b1824e 0x1034254816905e2) (w 0x4bc1f981d70bca 0x1eac09380950fda 0xfca0b4c8690162 0x2c40b480cf01e2)) (q (w 0x198c310416990d2 0x10340db84a90996 0x19c447e83f305b2 0x1fb43b2875b025e) (w 0x178c05780950bea 0x5a441d82b9069e 0x1eac43481270162 0x2264429807b17ae))) (q (q (w 0xca411e857c815f 0x1bdc39d83db0a4a 0x17d454d87650eb6 0x10a41fd83f51012) (w 0x8dc443825d0163 0x71c1cb8169839e 0xbc43f6831f036e 0xe04097813505da)) (q (w 0x184c43488531122 0x78e2f080d3019e 0x98c3b286a50309 0x221c05885f51536) (w 0xbc418f81b7039e 0xe5c081832f05da 0x214c09387ed0286 0x1eac43480d3019e)))) (q (q (q (w 0x6dc0e381688163 0xcf417682f1063e 0x21a4429889107b6 0x22745d4874e8287) (w 0x1bdc0a1838d0732 0x184c42985f50eca 0x4e40a1c8690bc2 0x17840f180b102fa)) (q (w 0x2bc309807b0156 0x1fb2058c0d3019e 0x1714357860317c2 0x17d43b2875b0dba) (w 0x20ec15c83fb07f2 0x21a442987ab0162 0x2c6057861300f6 0xbb417881cd063d))) (q (q (w 0xae411e8362819f 0x24441ed8ae3057e 0x1d6437b86dd0b8a 0x17d454d87650eb6) (w 0x1f34271859b0bee 0xfec447880907f2 0x33a069c3990c26 0x38440540cf95b2)) (q (w 0x20ec15c85f5069a 0x51419b832f019e 0x1eac43480ab0292 0x1ec05883f30bbe) (w 0x2272055c0af10a6 0x1f3406984e313c2 0x1ec43480af0156 0x1b44f4407b90a6))))))) (q (q (q (q (q (q (w 0x1f32055c3f507ee 0x242c28540af89c6 0x55a058c3970206 0x2baa09cc2db0d36) (w 0x2edc1ed41698572 0x78e14983dc830b 0x82619c83330c91 0x23c131c5f91281)) (q (w 0xea40b4408f8bf2 0x1ee03d8894866f 0x1b6a1fac39707b9 0xe5c0c483f78d46) (w 0x2ea2214c1030d5e 0xfe415c8429011e 0x12da047c4e707f6 0x15fc297457d8226))) (q (q (w 0x18ce03681228b37 0x24b2329c2b905b5 0x1a640ac84f3047e 0x226426a835507be) (w 0x2640cf89d70ca2 0x1fb444e8ba90226 0xe5c1c78399072a 0x223c404842b071a)) (q (w 0x1012215c78f085e 0xbec589823d057e 0x1b421583dd07b6 0x1a7c091887f0abe) (w 0x202437b86dd0d2a 0x214c03d8127111e 0x22545cb87ab112a 0x1e3c0398b468857)))) (q (q (q (w 0xc644bb84890926 0xae447a883b0fda 0x1d8c2e289110e0a 0x17d42fc875b0eb2) (w 0x2ca41588655113a 0xfec1fc855f1046 0x170452f442f90d2 0x10be217887e89e7)) (q (w 0x2254429807b0856 0xecc53782368857 0x106c25b46639122 0x182426381448d37) (w 0x127c2e8852c8e9f 0x137c00b841b096e 0x22442bf8bc90986 0x5243a785df01f6))) (q (q (w 0xf5c318865901a6 0x214c44a842b085e 0x22545eb807b002a 0x24b62a9888a9017) (w 0x250643f84b7083a 0x3ec405889d0bd6 0x202e03d88950856 0x34e3a7814901a5)) (q (w 0x5426f85df1792 0x13fc00b86590b0a 0x202c2628ba909fa 0x40c3f6842f07ae) (w 0x1ec44887ab0856 0x2cf2215c853112a 0x202e1fd83f90572 0x2b424f0cbe9002d))))) (q (q (q (q (w 0x2ec25481a906e2 0x1e3c26583ef07d2 0x1741c680910912 0x61c4bb824b0a16) (w 0x1c1449981230312 0x1d943b186950d4a 0x1fb408182b10bea 0x25da048c319024e)) (q (w 0x29143c7849315ee 0x24644883190122 0x124c125899d12ed 0xcbc19983e8830f) (w 0x1e3c4ceca45027e 0x24415880f5030e 0x22442af88230632 0x246007801510fe))) (q (q (w 0x185c0c3c4890a0d 0x5840ae8b650182 0x35c07c84a705b6 0x27a62fb883b0f56) (w 0x5c0d480851211 0x131427f84fb0282 0x2d942fc8b93113a 0x5444889e9093e)) (q (w 0x20ec15c87ab001e 0x185c28549098bee 0x12a45b280d705b6 0xac40398909175e) (w 0x208c43f824b0f1e 0x1b74338893317b6 0x17d42fb87650ec6 0x24441d82b91016)))) (q (q (q (w 0x167444540918f56 0x5041c680ad0c8e 0x1a9449984ff02d2 0x22745d486dd0d2a) (w 0x13142fc87650ec6 0xae458b880b0bea 0x178c2ef883b1132 0x49c2e385c90bce)) (q (w 0x8241e0813e815b 0x4fe2f589211572 0x130c271858f0c4d 0x226443f8b65175a) (w 0x1d9436e86711726 0xae440585f50bee 0x8262738015015a 0x163e43f80ab0f1d))) (q (q (w 0xccc051819f034e 0x130c26f8145002e 0x22443a7895d0996 0x198a3a7c113002a) (w 0x4c456b862b0b16 0x44c3a784e3034a 0x4fc44e84f10fda 0x4fe273801506ea)) (q (w 0x25dc0d484930f1d 0x157c411831904da 0x2672331c37310fe 0x208c3c783190562) (w 0x21fc448855f0156 0x1c1433187cd09aa 0x4fc44c85f50ec6 0x5405682091076)))))) (q (q (q (q (q (w 0x1eac00a80ad0122 0xae40478b168123 0x22642f385e31076 0x23e2e385c90bbe) (w 0x2b627382631751 0x17bc445855310fd 0x24440568941112a 0x17d43f687590226)) (q (w 0x2444348899012a 0x225421587ab00f6 0x34a04ac853024e 0x21a4302889d002a) (w 0x5a069c8950122 0x51c27e84a908ba 0x18a4312832f02c6 0x131400a889109c6))) (q (q (w 0x51427e89e0827f 0x2244262813f0282 0x125c3aa413f802a 0x157c41180730566) (w 0x28c0cf81ad10fe 0x5c089822d0666 0x130c2308141028a 0x5444886290c4e)) (q (w 0x130c5e986248147 0x28c19e832f028a 0x254069813f002a 0x2444348127011e) (w 0x2254429842b0f56 0xe0c49540a380f6 0x138c3148625067a 0x23c069813f0146)))) (q (q (q (w 0x1eac03d809110d2 0x214c09388950856 0xbea03dc883012a 0x29ea047c18907ee) (w 0x154c445841d03ea 0x2563498bd88123 0xac42dd40a38246 0x4fe00b8b4281a7)) (q (w 0x2e420a0c97b07bd 0x224409f41638afe 0x82613a85b6827f 0xf621fbc5dd14d9) (w 0x177c490442b8732 0xae41cc82fa8cc7 0x24261a782d88e9f 0x302490c9290c75))) (q (q (w 0x250624c892b810a 0x168c50d85e91629 0x161c443813f076a 0x24f41fb84df09b2) (w 0x22544488605123e 0x153c44a491f8bbe 0x25de5ac858e92bb 0x15fc0b18bb10b75)) (q (w 0x25dc445895d110e 0x142c24484f10fda 0x137c26c813f0a1e 0x24cc2ef88910996) (w 0x247c44e85f50ec6 0x18aa48fc8951106 0x247e44a891f179a 0x25762dd84790b65))))) (q (q (q (q (w 0xdec41d81530f99 0x2ca448f833d06ea 0x21a444a88531132 0x1874476850c82a7) (w 0x2e0c32384e70bee 0x8ac14f83bf0b4a 0x23b644e85eb1122 0x1f3448fc2b91225)) (q (w 0x23b44fa83671076 0x19c44348891067a 0x24cc3ad88fd0eca 0x54c44185f50ec6) (w 0x2e4a476c853112a 0x187c28585f709ce 0x23f43b286dd09aa 0x17d43b189330eb6))) (q (q (w 0x25de42988951106 0x8dc1da85cd0675 0x241404584a913a6 0x47c27080d702f2) (w 0x13d427d8103027e 0x214c03d88911752 0x2eac43f4905913a 0x1d4c41d82b70bce)) (q (w 0x47c55180d71016 0x24145ad87ed0206 0xfec1fc89770f9a 0x1d9434a86dd10d2) (w 0x17ac2fa87591222 0x22540a98883113a 0x1b8a4bdc8ed10a6 0x202c074835f0d02)))) (q (q (q (w 0x1fb4081811f1546 0x24145c18b5b0472 0x2c00288910f9a 0x1d9434a86dd10d2) (w 0xca4476889d0bd6 0x22542fa875b12f6 0x2d8c30d400590a6 0x1d9436e81031546)) (q (w 0x143c244875b11fa 0x142c2738b830556 0x22442fa87631266 0x22540a988830bd6) (w 0x163a005c86910a6 0x23b400587ed1636 0x142c2738b830556 0x1d8c499800509aa))) (q (q (w 0x22742f588910bea 0x21a444a81531106 0x35c2328178800b 0x122408f87cd0b6e) (w 0x40c09f84cb09aa 0x13d427d850b0a1a 0x16945c184e71752 0x23b4002822b053e)) (q (w 0x1ec448889d0bd6 0x24cc3b2869510d2 0x54c44185f50ec6 0x2f72002c853112a) (w 0x21a41b981a504da 0x1d6448888f50fda 0x17e4405883b0bea 0x22544418153000a)))))))) (q (q (q (q (q (q (q (w 0x2f9c176400b90a6 0x2c3e68977067a 0xfe43a982b710d2 0x179c2fa875907f6) (w 0x142fc880b1076 0x2e429889502a6 0xbdc26a85b11239 0x35c07a811f0f9a)) (q (w 0x202c3a9883b0016 0xfec1fc80050bf2 0x23f43b286950eb2 0x17d43b189330eb6) (w 0x214c44a81531106 0x220c2178852800b 0xc64442400b912a 0xfcc43f855f1046))) (q (q (w 0x179c0058ad9157e 0x1d4c3f6883b056e 0x22742fc88f51016 0x1d6448880050caa) (w 0xfe443481530bea 0x220c429807b07f6 0x9042024005912a 0x1b458688990c3a)) (q (w 0xe64091889d1752 0xf7c1c6839505ee 0x1bdc34a88fd07b6 0x17d419e87650eb6) (w 0xadc2e082bf019e 0x179c1eb888f1012 0x225442980050abe 0x16bc20685308017)))) (q (q (q (w 0xe34324864f004a 0x1bdc44e83db0bd6 0x1d4c3b285f70bf2 0xfe430980ad0bea) (w 0x24442f383d707f6 0x21fc2af8823039a 0x22544298883000a 0x22641b6814282a7)) (q (w 0xf5c067833d02a6 0x2c0028ad90bce 0x50e44a887f02fa 0xb8c4d2829b0431) (w 0x17d444a426d9122 0x223c404840485c7 0x1f341a08ae305ef 0xf6c1ee823d17aa))) (q (q (w 0xe644c681dd04da 0x175c411800510a6 0x22743288b9484db 0x142c05584e704da) (w 0x22445d68a910996 0x220c002855f0bce 0x175c2e9889510a6 0x275c03f817084db)) (q (w 0x185c3e680ab0f1e 0x54c3a9833d06aa 0x1bdc499826d1132 0x50c17187650ec6) (w 0xfec1fc817d0016 0x24443178ad900f6 0x21fc2af8823039a 0x2e44a8883000a))))) (q (q (q (q (w 0x33c2fa833d10a9 0x1fb41cb86af056e 0xf5c429862f0016 0x2cd42f38005112a) (w 0x2cd444a400b912a 0x221c2a781e88157 0x1ae441181cf0d62 0xcf411e820b05e2)) (q (w 0x1bdc34a88e70246 0x17d454d87651626 0x18bc3578129057e 0x3ec3f683970156) (w 0xfcc16380d5157e 0x223c4048ad90016 0x2254429807b0012 0x2252004c5e7000a))) (q (q (w 0x2e9444a400b97ba 0x225443f809110fe 0x2644a8bdd0012 0x2a4203dc5150a59) (w 0x184c2bf8603015e 0x178c37b85f710a6 0xbdc0ee82908123 0x6dc11d80ab8432)) (q (w 0xb641c68395050a 0x17f405683db07be 0x24444c834f0bf2 0x202c2fb83d70636) (w 0x244439e86710dee 0x1d9436e86af0eb2 0x20ec15c80050bea 0x81442988950012)))) (q (q (q (w 0x6dc0df80aa8123 0xb641c68395050a 0x17f405683db07be 0x214c15c834f0bf2) (w 0x2f42055c2050bee 0x180c2ef87cd09c6 0x24444380ab1132 0x202c2fb83d70636)) (q (w 0x244439e86710dee 0x1d9436e86af0eb2 0x20ec15c80050bea 0x2c42988950012) (w 0x7fc2a240058f56 0x2e2ee89308013 0xc32048c5f30621 0x10dc28140ab83e6))) (q (q (w 0xb0c2f282ee815b 0x33e09b80d4815f 0x289a0a1c5830a5d 0xf3418841538bda) (w 0x183c519420b8bda 0x102459b8237027e 0x2244297852d0396 0x4fa136c5e3000a)) (q (w 0x160c2c08237137a 0x106420e85a104da 0x14542f18a7b0a8a 0x140f985f31122) (w 0x24b42af8823174a 0xf1c531413f90fe 0x8dc4e989f704db 0xbaa148c2ad0542)))))) (q (q (q (q (q (w 0x251a171c1cf058a 0x17c418443298532 0xdb62f4854286bf 0x10c21f9c5ef0a89) (w 0x26ea202c44f0976 0xe9c398442f8be2 0xdc0ec44658742 0x163e28a877a8a07)) (q (w 0x16c61bd86570c55 0x174e11b836f1701 0x4c00b80190e71 0x25d420346038f72) (w 0x95c1968236880f 0xb6a30bc6290c4a 0xd6c4c546818da6 0x120c25b46af8bf2))) (q (q (w 0x14d2053c0a70832 0x91431045358b1a 0x23f44b4835905b2 0x6bc0d989088da7) (w 0x1f6228807c8dc7 0x47a228c0ef0dd9 0xedc123473d96f6 0x1dee278850a848f)) (q (w 0x1e3e2f380f71109 0x4923e6c11712a9 0x1e3c3764809963e 0xc340f880ef1017) (w 0x87241dc3150586 0x1bb2429c1cd005a 0xc541818853022e 0x1544054855819a)))) (q (q (q (w 0x20ec06688550612 0x204241dc3150586 0x22160e788558a9e 0x214c376804b043a) (w 0x204c18a80cd060a 0xc1640b883b0be2 0x17c44098885102d 0xedc4b948539076)) (q (w 0x205442982eb13ea 0x20ec2e383150586 0x1741104305860a 0x1a541ef8125050a) (w 0x35c2fa87650dee 0x205c18288070f42 0x20ec2e382eb067a 0x204c44283150586))) (q (q (w 0xc1640b883b0be2 0x9d437681cd0431 0x7ac5448309021e 0xb0c2f983150f9a) (w 0x1f34087880a9077 0x202e16185f3062a 0x214e18a82c30f1d 0x3541998a8f046d)) (q (w 0x202c47788530dda 0x20542f987cd1076 0xc1618283150586 0x204a405c1f914a1) (w 0x157c406483b8aaa 0xc14443c801110b 0x1ac0924305902e 0x73c2bf8892911f))))) (q (q (q (q (w 0x154c408881311db 0x1bb2482c5e10ab2 0x242600980170032 0x2034482855f1001) (w 0x17a450d4905902e 0x17d440b492d8b3a 0x6cc0d8898c9263 0x2556362849c928f)) (q (w 0x2ada36cc6d90c6d 0x13f448449778822 0x143a4bdc81509ee 0x160c4e9498b89aa) (w 0x17240e781ef0a5e 0x942a288870baa 0x193c32585c90baa 0x241440c83d70b3a))) (q (q (w 0xe3440784ff0bd6 0x6c409487e31416 0x205c36e89471036 0x1e843b28305100a) (w 0xc162a9880c804b 0x944094905902e 0x9640b85f5120a 0x160c4fa82e3046d)) (q (w 0x73c10c852f03de 0xac42f285150632 0x15642af88111002 0x944038817102a) (w 0x251e249850e920b 0x20324cec0fb096d 0x16744ee4905920a 0xd9417149bb8caa)))) (q (q (q (w 0x1bb2171c3190bca 0x17944128a7714e6 0xca410c8221009a 0x201c18c881505c6) (w 0x1142412c1cf004a 0x8640268825005a 0x73c17183290442 0x9440388150632)) (q (w 0x942aa8800804b 0x964828813102e 0x2a944fa83b514a5 0x9442a402d8f9e) (w 0x9640b89051026 0xb8e0368b670495 0x114601286e31005 0x14164df85051101))) (q (q (w 0x1412371c0d705b9 0x204440385170caa 0x156422888131002 0x141640a85530abe) (w 0xb723e7c2c90611 0x6bc0d985f50d86 0xfa2412c0251006 0x258416c4855867a)) (q (w 0x26fe2d2875e920b 0x135a4ebc39f07b5 0xc5c40049dd8892 0x202e2f8880a93c3) (w 0x24224f4c4890a19 0x169c22a8909902a 0x76414d85b30b76 0xdbc297852d006e))))))) (q (q (q (q (q (w 0x25342ea86070706 0x9440a857f0842 0xcf44824a1b8bba 0x200c40b81af0366) (w 0x138c50d4a27804a 0x12a420185249437 0x35c3ad873b0bbe 0x6d40d788250bea)) (q (w 0x289c3158575102e 0x6d62718a1b1022 0x2092292c5870c55 0x1e840da87c301c2) (w 0x6d640b80251006 0x206239dc37b12d5 0x258422841b5836a 0x103a228c1b5102e))) (q (q (w 0x282c402496188be 0xfb41f8838d062e 0x286e22888070562 0x2e32442c885102d) (w 0x13c440288f3062e 0x286c0d287e30cba 0x6c444288010562 0x1d644888451100e)) (q (w 0xb641ad87c3067a 0x94401880f035e 0x1b7433881b3036a 0x197649887a10eca) (w 0x286c28b883b1001 0xb641c6833d07da 0x1d9436e86711416 0x6bc40a81b30bea)))) (q (q (q (w 0x201c0128803102e 0x20ee32e881b08a2 0xfb44cb83670f85 0x192411582ab0bee) (w 0x6bc40a81b31706 0xeec01288030bd6 0x6d4407883b100a 0x1144403865d1036)) (q (w 0x18fc5d88a42910b 0x114440388150c1a 0x221427a84fb1212 0x2782442c65d1036) (w 0x3843e189c70aaa 0x191c2ce8813104a 0x20ec40283bb110a 0x17ac2288807102a))) (q (q (w 0x205c3d0865d1036 0x204a412c0251006 0x17ac323859d060a 0xc1640b865d1036) (w 0x1f8c4028a3b16a9 0x6cc0d883c10776 0xc5c443483b902e 0x19c416c833d07d2)) (q (w 0x17d45aa8765100a 0x205c0d781b30362 0x17d450c80251006 0x265c3e181a50fc6) (w 0x17dc3068bb1101e 0x1e84412883b060a 0x20540d9865d1036 0x944018817035e))))) (w 0x6d62288807036a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,609138438938087841323099160710),(5,139103590695108),(6,163423802475829895813851561988),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,1482787),(21,515044718053547161499015979150),(22,77380661348762287078809760),(30,125357211459648),(40,1004398385019674767),(55,648558481267425289),(61,1099008066954502340),(62,9887945740058838016004),(70,108313439240333),(71,28412044404934394966654998),(72,855784546461073558),(74,2302073),(81,66522131382280),(83,74357461085770556256673926),(85,74357461130824696754151574),(86,1144036914724708510),(87,8449437548707872800916),(88,314466089898014497342797111321),(103,8080475631340185878675),(105,1153051260939149481),(117,99516473909395),(141,1932057985513848840),(148,11437274089914821238809),(150,1441187618913361937),(156,27807507699143586152136724),(159,991299),(160,66524816048176),(161,1099004218327802020),(169,9408965508355497320607),(170,15089914065743839068194),(177,9445872510600803221691),(180,11437260579116945760281),(191,14020088513050138124341),(194,2398355985748178911254),(195,1585381974309847132),(198,1585320400517718047),(200,7674638256168252850309),(218,2097187),(225,130307430326404),(226,10773348923201055662084),(237,5192923329947593733634870962725032),(241,1441187619047546897),(244,10847144907794660253702),(260,9445804952206936891567),(261,9408663734191356371094),(265,3088737),(276,14794766160564486242338),(279,9445804942310728138925),(291,74356059178275094828277929),(293,1585320401457192977),(305,14093884498192558989367),(308,1396146124410445839),(310,77078245219249011094184093),(312,128452426897000134244352014),(328,77077654891907955962388625),(340,1053948428160475281),(359,100067639189659),(369,3579091728798478155793),(372,846777897163456660),(377,77380587377133459514589332),(379,20251647521559262446026768),(387,855785096552431766),(391,2892057),(404,1053948428160475305),(405,130870721258093759498174490),(411,11437553313092724842521),(420,1711436584052023325),(431,8523251547150365376678),(433,2515281252579394438835855339831324),(435,1053948428361777309),(438,1148548762367180998),(439,1139539361270186141),(447,77380661434353220591280309),(453,1135011022027219100),(465,14093884496543291498527),(471,120897230824728158263427102),(473,1053948428495978655),(474,1148546560793501868),(485,125354795540508),(488,9003078586990794678420),(505,130857387704486),(506,1441187618577842207),(507,1153060609606852796),(510,108311694327940),(511,109411205955716),(512,124804368744580),(514,123314455468334038047637570),(515,77380661434355422365933740),(519,125358017388676),(522,1468216364308684806),(523,11437445232199360462895),(527,126457663250566),(528,1153060609606852828),(532,28412155085398837223964697),(533,11806488200064943972400),(535,9224471042172615352503),(536,15053020595190753755202),(538,112709740839044),(541,113809252466820),(544,120406322233476),(545,1819510331262394434),(547,47756997386119757592469512),(553,9335106449725059424416),(562,21103644591356310488466181658901839906),(568,28317776302989068642130713059196548773031746617348),(579,125355600846888),(584,1585320401323008017),(586,262470492148165809933201719312),(590,219908366032914),(608,8523224525002509566087),(633,554009278781251606),(641,887308094182588581),(642,11364342836037660778531),(649,1787985133870800962),(651,1148546563343655089),(658,1153060607593250989),(664,129757741613220),(666,73752924623204367514050724),(667,130857387319462),(672,131404995559591),(699,1148547662855405744),(701,1639370194458083372),(702,1108007567412682887),(711,1040457421293019305),(716,1648378493358686254),(717,1139544861513105572),(726,1144045712428351662),(728,1139540462862344349),(734,12101960372664677203976),(737,11363568183911840456729),(738,1878068121400131634),(745,626471413061316077540284399773),(769,119860593524760),(776,1144052860663316666),(778,1022576255403432186992226877477),(779,633901773896676369865131942062),(789,1153060608667254972),(791,3383607),(793,1261048029516054545),(805,1153061708313116862),(806,1144045712428294318),(809,1387141674270367764),(813,14351864145614343290884),(815,14499438098204019703812),(816,14647012050793696116740),(817,140204712665245),(818,14352044302795457003554),(819,14942159955973048942596),(820,15089733908562725355524),(821,815236205016940691),(822,15385147558008749203476),(823,2891897),(824,3547445),(825,1860016886029533206),(826,14315015698960621871108),(829,3481873),(830,3547409),(832,419245489656327939787882393938688118669316),(834,3252503),(835,163424406938748711427205283844),(836,10293760624173689438274),(839,3449113),(841,3514649),(842,3547417),(844,66526963810396),(845,1108007568016588935),(846,3514653),(847,3547421),(848,3383583),(849,3514655),(850,3547423),(852,3219749),(853,3252517),(855,14020097521897922011165),(857,3252519),(859,3547433),(860,14499618255385133416482),(861,14352044320389790793794),(862,14610298719827390726178),(863,1153047412648550576),(864,14905446625006743552034),(865,3088693),(866,14794766178158820032578),(869,11252811141231138619396),(870,4611978786491718869030),(871,1391681012522254396),(873,15385147558008279416877),(874,37783433305389451108917273),(876,1400689311288770622),(878,3547447),(879,14942340130748496445506),(881,1387190602403561508),(883,3187007),(884,9408947493957323702462),(886,80273342496803),(891,3547457),(892,3252551),(893,4686035998008270037021),(894,3252585),(896,3449161),(897,3481929),(898,3514697),(900,218259098591250),(901,70730683699002957085638806),(902,14610298737421724516418),(903,3318109),(904,80273342496875),(905,756685010740740136),(906,1026900988382969956),(907,106115154485405),(908,80273342496840),(909,981897982156210240),(912,1134987379439861884),(914,311992929939422357805041467422),(915,1143994578694602878),(920,2150158270771006118241827568320546),(921,819735405523927094),(923,1035908187637710950),(924,80273342496792),(925,1153060606586658973),(926,2398355985746165415956),(927,3449191),(928,80273342496864),(932,210015244607582),(934,810728206269186100),(935,11437553318590417379350),(936,4686035998005518393373),(937,1860053722890649650),(938,38884340957047103400135936313234882695),(939,125352446328873),(942,3121529),(943,1139539361538744494),(947,15301812265),(948,419245489656327939787882393942537349005318),(949,119860593524856),(950,9408979023553499766974),(951,1265544484197122068),(952,1040455772025577638),(954,15790975927630359339028),(956,3137857),(957,1585336894333091871),(967,828761849185247365),(982,57430433512784046031290513),(998,9076626847213796270215),(999,9076653871010986516646),(1002,126455112474664),(1028,207259619721224),(1029,1071983720276615343),(1054,77077654905422054654574742),(1065,100617462030469),(1066,9445602264933327044669),(1069,1099004218327867565),(1077,66524816064572),(1088,1153061708178972848),(1092,139653278580857),(1094,125354929758238),(1095,1261030437329993745),(1097,1099008066954502308),(1099,80273342496888),(1101,125356540370998),(1103,819741998432395327),(1123,138553766936697),(1139,1441187618913443871),(1140,76473782525577637195653173),(1141,3579091739243838603272),(1142,9335151506615073939625),(1143,9076653869361651949718),(1144,1035923583082487959),(1145,1720444885033271358),(1146,14093884498192760234015),(1147,1720444882952806462),(1148,1265545583842869270),(1149,2287643992258225815572),(1150,3416445),(1151,4612235510914550038588),(1152,37783433354953239219109968),(1153,4612235516962065334364),(1154,544968543817842724),(1155,125356406153268),(1156,119860593524771),(1157,13023973324872827199510),(1158,1396149973036736534),(1159,140754603188429),(1160,3383679),(1161,11363464594523139842073),(1162,981885336094474395),(1163,1067452076055625780),(1164,9445872512251077689564),(1165,3137913),(1166,572025880273862718),(1167,11363464595622852796441),(1168,4685968444013859700798),(1169,9408947493956987871391),(1170,1148557007965921461),(1171,4686022494356415168604),(1172,210562987049040),(1173,62871706577752443885592712),(1174,1153061709319823550),(1175,1148519072331612319),(1176,3080227),(1177,3514721),(1178,2892097),(1179,176478126587984),(1180,2398355985748044693540),(1181,855785096552530070),(1182,9445881522748867313852),(1183,6863004042621361627236),(1184,7563957791726800871560),(1185,2398346974700297912356),(1186,2629943),(1187,1585320401322975249),(1188,1387138925356941332),(1189,7748667831708851914846762539794462),(1190,1153060608197492924),(1191,1153060608666992819),(1192,4686022487209388245054),(1193,140203773083820),(1194,32039855007562595975053330),(1195,1098981675520925843),(1196,109413554888838),(1197,9445602264933595545769),(1198,140753327743152),(1199,9445872513898734166197),(1200,125357547167876),(1201,544965795038658580),(1202,9408695262688423854230),(1203,633901773675270397285614624942),(1204,3416373),(1205,1153060606586618013),(1206,633896029395852148003835191441),(1207,7674624745369370738828),(1208,1071983718196240553),(1209,7010591510958125162646),(1210,1148546560659218604),(1211,135249997324359),(1212,3449209),(1213,122609238007843),(1214,1720444883154198590),(1215,1148524020133961878),(1216,9224371956933029240979),(1217,828762948696850582),(1218,869295894495019144),(1219,134155184144405),(1220,1697925787183448124),(1221,1585335794821365789),(1222,11437553318590417354790),(1223,4685765761687045423142),(1224,4686035995257544884284),(1225,1148555359436914878),(1226,9076897086833690108082),(1228,274854729019115366590001463342),(1229,1441221704109391903),(1230,135254830006295),(1231,9445881522749001547998),(1232,38387896201690914952200230),(1233,1711498158918287452),(1234,1139539361270243502),(1235,1585335794821480539),(1236,4612235510914415722556),(1237,1387141674270367780),(1238,139102919057565),(1239,1441221704109449264),(1240,114859759342597481028878381),(1241,1396149973036736550),(1242,14020966716625669070893),(1243,4686022487208448499743),(1244,42207978943119045691711682398576099476),(1245,631425590996296345203831603372),(1246,9076897086833690108087),(1247,9408979019704940634301),(1248,11437553318590417379366),(1249,9335160520960953245874),(1250,1711437685778513980),(1252,194068164886588),(1253,3579091739246523301948),(1254,4612235510912603635741),(1255,2398355985748044693524),(1256,77379886400860857776201873),(1257,140204578291884),(1258,4612235516959917588540),(1259,1441221704109490207),(1260,193528073035868),(1261,9445602263833815408807),(1262,12839492372788973019164),(1263,67102393593621030745907350),(1265,1261030437330010129),(1266,84631817964534999749435412),(1267,9002857885867559002276),(1268,193528073035870),(1269,8634116660276118233255),(1270,1720506462113882234),(1271,66497856896837421320347788),(1272,9408947497255791190163),(1273,1040423327975784488),(1274,1053948428361834670),(1275,1053946228801650845),(1276,9224371956933029257373),(1277,1148538865956675741),(1278,2531609),(1279,9002839869819446468756),(1280,71333560125763489279221905),(1281,15237582613718174720022),(1282,756683907134595081),(1283,154487894016080),(1284,3579082725447514095624),(1285,170428463505443),(1286,1720444882952634419),(1287,2287643984011888607240),(1288,9408947493956786569375),(1289,193529012559964),(1290,1261038134985170951),(1291,22065294554938933353062422),(1292,3088695),(1294,1261048029516038149),(1295,1396146124611698710),(1296,125909249327237),(1297,1261048030589820950),(1298,4686035995257544867895),(1300,1261037034399662085),(1301,58337681405931764137058461),(1302,66497856775239681491239059),(1303,62870636653085369849487502),(1304,176478126571600),(1305,9224480056518695641235),(1306,801728155383677075),(1307,1441187618913329169),(1308,66499000599473590939918484),(1310,1108019663919866011),(1311,9076870067985174683817),(1312,1441220604597764125),(1313,140753461944496),(1315,62870636662092569238446216),(1316,1144019871287582878),(1317,100615448461432),(1318,79167588868105),(1319,2576140873485644109582156943425570),(1322,633896029395834131955521421469),(1323,77379886400860857776210079),(1324,1585335794821480477),(1325,9408947490108965576873),(1326,71938096822548198350643345),(1328,8523251547150365376687),(1330,66497856896837421320347796),(1331,15436029993),(1332,819750800968704151),(1333,631424986976139917557465677991),(1336,7010483411371250794591),(1338,1022420481855627428),(1339,1022418282630906004),(1340,1067447680156934276),(1341,127008962560166),(1342,544969643463712790),(1343,67102393539577835217404049),(1344,9224480056519031562418),(1345,77380587570812985120686244),(1346,9298023808193663434908),(1347,8449437547608159715461),(1348,9076626847213997645974),(1349,4685968442362645954608),(1350,9445872512251077689532),(1353,74357719574401158568935526),(1354,9445881518900173586611),(1355,1108016365720871110),(1356,1720444885033402430),(1357,66524816064560),(1358,572023677492002847),(1359,9445881518899099844780),(1360,38388006895662306190114838),(1363,1148544913941913769),(1364,633902378211967181993612247199),(1365,1153060608666992797),(1366,77378373727311667630825632),(1367,1720506457818873918),(1368,73752592410662709023113350),(1369,9002857885867424759941),(1370,1261037034668236822),(1373,119988322814686348131360772),(1374,1585320401323122719),(1375,801728155182334099),(1376,1153061707239112879),(1377,4686035998008270356542),(1378,1396149973036507155),(1379,106115154485407),(1380,1585336894333083677),(1381,1148540514352070776),(1382,9445881522746182582392),(1383,140204712665247),(1385,1261038134314082312),(1386,633901773675243375687850434708),(1389,77380587633871627382005948),(1390,77380661434358719021809784),(1391,122609238007928),(1392,1002751380351690879196421210116),(1393,14094708658021262041135),(1394,1144034165945630846),(1395,9408708775685859303581),(1396,869283249304879120),(1398,1265581322467524670),(1399,14130629332913430413334),(1400,208924121587772),(1401,8412706192895818072221),(1402,208915598762076),(1404,1711436584052031547),(1405,1148555359906676926),(1406,87421308928120),(1407,1720444884831576111),(1408,1720444882952527919),(1409,9408979022453853921468),(1410,10331275680545859903496),(1411,73751559392992931148497044),(1413,1148557009711120606),(1415,1148539963723669685),(1416,1135007721545826428),(1417,1396146124343336982),(1420,1711436584052072507),(1421,9408708775685859303569),(1422,163423802475829896913564516356),(1423,3088665),(1424,1135029710100594718),(1425,1153061707843240112),(1426,980480551227314684194674253890),(1427,1139516820879220900),(1429,77380587498732848476881044),(1430,4259615213975922570278424086425014243451830306),(1431,1153061707843354814),(1432,14094897809210108289103),(1433,1441221708136063035),(1435,108312969494662),(1436,1441220604597854239),(1437,10551758312384208519190),(1439,1153061709118496990),(1440,134155183751237),(1442,140203236311206),(1444,65893578449967793822720146),(1445,1098999268512276637),(1446,9076653868811560468639),(1447,14093884496543492988990),(1448,1441187618040832017),(1449,1720444884026376251),(1450,11437229051169768464409),(1451,7637744768021773295756),(1452,127007485845649),(1453,77078097798422107753013405),(1454,269902968788186869195566759980),(1455,1837529677708247086),(1456,1441220604597878837),(1459,194065480204296),(1460,1148553160413692070),(1461,122105418783587037975224354),(1462,1441221704109391919),(1463,1108012517094252719),(1464,77378373745326616365891759),(1465,1860056473280430142),(1466,15301804073),(1467,1867817),(1468,238048629997628),(1470,1589840494832894014),(1471,1139532215585316984),(1473,9408947491757964665004),(1474,1139532216391024760),(1475,9445602264933595340945),(1476,9408947491758568743105),(1477,4685720713594532995080),(1479,11474446839726003904543),(1483,3539065),(1484,4686035998008135876639),(1485,70730204155725630730969234),(1486,8634103167071704154309),(1487,77380661402821424921804959),(1488,122408425186410819356295234),(1489,119688342092277903713206338),(1491,122604002803742),(1496,128655813984433),(1497,154487894032464),(1498,3579091732646768836616),(1500,37782510824071675792039961),(1501,1711436585126035547),(1502,74357461319984127709347974),(1503,15436906723),(1504,1720444885033402462),(1505,3448953),(1506,66498484090639526938181777),(1507,9445881521099733713071),(1509,7674633752569565028492),(1511,53198639737299335484866695),(1514,1139548160517439645),(1519,9445872506202152771741),(1521,77380587633871626241056925),(1522,3407993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d428286511031 0x10642c74305902e 0x181c20488051212 0x201c31684a9131a) (w 0x6c432b84e30afe 0x11462f181b50366 0x864165802f0dd9 0x1074258830d043e)) (q (w 0x17bc18b858f03e6 0x4cc30885da8a0b 0x25ea167ca3d059e 0x66c0b8817508c6) (w 0xe3407d81a5059e 0x2d5450582fd0fc6 0x19641588505100a 0x178c182881b08a2))) (q (q (w 0x204c40885ef0a2a 0x1b740d885530ab2 0x1f0c06b82d9067a 0x1d9433882dd01c2) (w 0x6d42af88011262 0x200c0d781b3102e 0x9640687a1004a 0x144a0d7c3fb0885)) (q (w 0x65402841b187f6 0x656328892c80a3 0x2d2a0d9c6570e75 0xad458d41b58bce) (w 0xc162f48a5a859f 0x1f320b1c5dd02c5 0x159420244438be6 0x11462ef8adc880b)))) (q (q (q (w 0x76a231c5e91711 0x195401641db8bc2 0xdfe32a837e805b 0x29a282c5e71561) (w 0x17ac53540a78bde 0x151c2e8854a8a27 0x118e21c84628a8f 0x2c9a2a5c1bd12c5)) (q (w 0x37c570465d838e 0xf4459546ed804a 0x3d41c084e30c56 0x1cee00c8b9a87a3) (w 0x138c07a838115a9 0x299c3ea47a18bbe 0x293403787ae8f87 0x7060e082dc80df))) (q (q (w 0x1f362c382ad0b75 0x9414b82f70d95 0xc9419382f885ef 0x1f562f685da8d97) (w 0x23323f1c2130a1d 0x154c46848018aa6 0x20162d5864e9007 0x2284403c5591161)) (q (w 0xee418b8306901b 0x204625f849c901f 0x12a2409c9890be9 0x112428548158b96) (w 0x9452744498a1a 0x1da60128768902f 0x197a32dc0250cb5 0x94334465f804a))))) (q (q (q (q (w 0x198601286608cd3 0x1b02333c0250ccd 0x940aa46c1804a 0x1af601286bc82ab) (w 0x1ae2332c0250cc9 0x9411446b9804a 0x1a1e01286868453 0x1cc240cc0251659)) (q (w 0x945b54731804a 0xd8e01283629037 0x2c72006c0250019 0x9455d4825804a) (w 0x11c601284709077 0x1a02232c02508c9 0x122c3984025804a 0x221607687128d03))) (q (q (w 0xe7c2788a0d139d 0x199c35a81e8910f 0x1c7e362871e8d6b 0x6240c580430cd1) (w 0x2774072814b01ba 0x11b421886bb0e3a 0x159c285850d0892 0x1bd449986ef0d42)) (q (w 0x1bcc4bc85f5112a 0x25f4479863b07b6 0x10e443839f09e2 0x1e0a06ec6670d81) (w 0x10e1cf804316f2 0x3960e286670d59 0x6400980170e81 0x19a4218414b916e)))) (q (q (q (w 0x139426e86028313 0x1a860d483ec8c07 0x16541d386d91365 0x26fc3b646ad83ca) (w 0x87c01782188db3 0xb6c01380e48e83 0xc544f340e585b2 0x7d420e85488edb)) (q (w 0x25d432748878bde 0x24b64a288e69213 0x12a2055c5f10155 0x1532498c5e701ee) (w 0xac4418494583e6 0x17c451f49798abe 0x151402c854292f7 0x15f620e857c9313))) (q (q (w 0x4924c6c5531151 0x178c296499780de 0xc24478830a937f 0x15cc2f985da91e3) (w 0x17a432349c78ae2 0x15bc2f7854293bb 0x17e430d49e18ae2 0x236c5ea87da93cf)) (q (w 0x22a44bc88d69417 0x14bc281852c92f3 0x1fc20680388a07 0x20c42af88a89437) (w 0x10740044a2791ae 0x21841cc8a9a8013 0x230c49f852e9477 0x15c42b682350466)))))) (q (q (q (q (q (w 0x15c42b7897a846b 0x235c46f8a3b127f 0x289c4bc8877050a 0x244450682f892f7) (w 0x17d43b287590dba 0x193c1c68a9a9477 0x15cc46b897b0bd2 0x25e443b82850ade)) (q (w 0xd3c1a68a0a92f7 0x282e19e856d0ae6 0x25ea51dc3991475 0x17c44a24a3f8956) (w 0x151a4a2c5710ade 0x28ec46b4a458ade 0x29140ee836d11be 0x15c42b7894510c2))) (q (q (w 0x139c513897910ee 0x193a4a2ca3f12f6 0x8d24bcc8df09fe 0x1fe211ac8c30bca) (w 0xe341cb839912f2 0x237a2b9c56f0ae6 0x15ce2b983990bd6 0x25e619f834b02a9)) (q (w 0x1cc24bdc5cd0611 0x28fe1a18a3b86a6 0x29161c680fb0621 0x25144c6c98d1199) (w 0x293e02c841e928b 0x235a528c1b705b1 0x17e430e4945928a 0x296e0db82e094a7)))) (q (q (q (w 0x16ca52fc053083d 0x25142b6856f0caa 0x29ae034883a94c7 0x29b607180db08e1) (w 0x22a2537c33d05b5 0x29ce46b82350ab2 0x26fe2b8856d137d 0x258c16d82430d79)) (q (w 0x158c03481191076 0x46615c88d71122 0x156420189bf1185 0xe9c1d08119084a) (w 0xfcc0ee89b305fa 0x15bc53988490572 0x19c436e84890ae2 0x17d43b187050eca))) (q (q (w 0x24454841111ae 0x15c411989e10bde 0x15b42b789450b6a 0x263453188df05ea) (w 0x157c418400991ae 0x200446b893f0233 0x21dc00488611152 0x36c0c4400991ae)) (q (w 0x8ce2f189c68313 0x18d21f9c2bb05b1 0x1ee22b1c4ed0b26 0x154c46b40098012) (w 0x68c28c8af29003 0x1fe426587db046a 0x143c19e83551092 0x24cc1ed89b30252))))) (q (q (q (q (w 0x1d943b186f70dba 0x21840ee85730bea 0x24fc2a284890936 0x10fc21c856f0aee) (w 0x235c4a285710ada 0x200446681190bd2 0x2430983d70cb2 0x1d0a08cc7b911ae)) (q (w 0x206c1ef44398cca 0x46608c88b6887f 0x42e165810b1469 0x15bc2d981191151) (w 0x218208cc9450ada 0xb641cc82b70466 0x21240db8a0b07b6 0x230c2ee82350a5e))) (q (q (w 0x1b22119c5710ada 0xa5c03480630cbe 0x22a42ac8232846b 0x17d43b286f70ce2) (w 0x236c46b865111be 0x2408c8a270b66 0x264a2856d0ade 0x46635e81e10cc1)) (q (w 0x1ac20f0c31511dd 0x1b02119c1e90d72 0xb622b6c39d0726 0x11b4398456f8476) (w 0x124626884908ae3 0x15ce32d867f01cd 0xf644d9820705b1 0x81e37b86dd0ce2)))) (q (q (q (w 0x1b922bbc5fd0c39 0x2a7a372c3610452 0xb823dccb5b06ee 0x15223edc34b037e) (w 0xedc11b47f983fa 0x2006004830b0762 0x20c62b585690ea5 0xe8a144c2890d79)) (q (w 0x26402d43a38c02 0x1804192863880b7 0x167428a836c9093 0x6be36f81ae90c3) (w 0x214243bc5ed0621 0x25d2448c7c906f6 0xa3c14448a98012 0xa3e1a383f28513))) (q (q (w 0xfce1c8839b0d79 0x253419e8a5b1505 0xd5c17048b78afe 0x14545b448c38372) (w 0xeec32448cd8bd2 0x175429648d78bda 0x237e0a883da91b7 0x211448b85dd00f5)) (q (w 0x241da48439086 0x8de0048236876b 0xeca3aac0090ea9 0x2438543b38012) (w 0xdbe004836e8e17 0x27d248bc00913ed 0x241b3493f8012 0x25160048a5486cf))))))) (q (q (q (q (q (q (w 0x27424bac00914ad 0x243af498d8012 0x269600489a48ebf 0x26e24dfc0091551) (w 0x2441e49b98012 0x4e0048012907b 0xaa24b3c00912cd 0x2400b42a98012)) (q (w 0x660048018802f 0x2e724e3c0091705 0x245d849d18012 0xb6004802c93c3) (w 0x145a1bfc00906fd 0x2422945178012 0x25b6004896c88a7 0x101a30bc0090c2d))) (q (q (w 0x2419444078012 0xa4600482908653 0x1cea2e9c0090ba5 0x244dd473b8012) (w 0x242600489089377 0x1b624f5c00913d5 0xe5436040098012 0x27d600c87208db3)) (q (w 0x4c00c80170e6d 0x282e0e5814293ef 0x289e1d9832907cd 0x28d600980190e25) (w 0xfc41f583b10651 0x1d7c1948aac94ab 0x8da52bca5506d2 0x1fc01c4a5b879e)))) (q (q (q (w 0x298e2e082d88073 0x27d6009801713e9 0xb64072823b07b1 0xcfc1a586c094e7) (w 0x2a3e1aa87c49507 0x2012548ca630c3d 0x2da1e7c5e9079e 0x17c0914805813a)) (q (w 0x20c09882369547 0x2a961b7817b02ea 0x1db2353c6a70389 0x8da3b6c5e5039e) (w 0x234a1e1c3c90786 0x137438d43c98b1e 0x6400b801a8b1f 0x5c51a401b8026))) (q (q (w 0x2aa61d88236946b 0x7a2556c2c30155 0x7cc1af4ab184ce 0x5d40988a26956f) (w 0x2aa2513c3e70546 0x91416c4aa9876e 0xf0c4ef82369573 0x2b4657f83d89577)) (q (w 0x10842bf85dd11b5 0x2b564f083ec91b7 0x29544a2829906cd 0xb0c123893e928b) (w 0x295611c8730848f 0x9b256bc5a10a89 0x16da136c23713a6 0x6a41f34ad98b4e))))) (q (q (q (q (w 0x18dc2c8854495bb 0x9ae135863695c3 0x2b424dfcb9f137d 0x18c0904ad1873a) (w 0x1bdc3388a728243 0x143c49a83de94e7 0x2bae21c857a926b 0xfca4efc3c713bd)) (q (w 0x4cc0b94af78cc2 0x1b661c786d89613 0x17641648ad7046d 0x2c362f883c30622) (w 0xfa2372c2430dc9 0xc5c15885871552 0x1396272858e962b 0x23c22c7c27512cd))) (q (q (w 0x1da2478c30913b6 0x19c417047699186 0x259e05082369187 0x15224edc55d1189) (w 0x156c4584b1780aa 0x17742cd4b1b9052 0x2c76194821e8b37 0x1eca593c5ab0a89)) (q (w 0x17944764b298ab6 0x2cae2ee88c491db 0x2b5232ec65d1551 0x5c38c4ad58766) (w 0xb82596c0190026 0x9743b44b3593fa 0x58e0b189e08ed3 0x17a411b89eb164d)))) (q (q (q (w 0x2cf62c285ba964f 0x2b92493c591124d 0x8da5a1c59d0b3e 0xa845234b478b0e) (w 0x9ce13985b2948f 0xdbc1c185a5080d 0x9ce13d8272880f 0x296a13dc7791419)) (q (w 0x2dbc11b43c7878e 0x67a506c5d50c12 0xf0c3854a5b8786 0x1236246850c9697) (w 0x1cc25adc6671505 0x14045964b6384ba 0x16ac40544f989f2 0x2da60dc82d896cb))) (q (q (w 0x51a13dc27b139d 0xc5455644c5898a 0xf462f283d0955b 0x24225b5c5f116dd) (w 0x184c42149098bda 0x91e18c82469087 0x2512136c91704d9 0xc5c52b4945862e)) (q (w 0x101e328840694af 0x1ee258ac6571629 0x69451347b98782 0x141400781c2944f) (w 0x175c31684a90a56 0xba42f084e305da 0x1e82282c38101ea 0x19543dc43d187a2)))))) (q (q (q (q (q (w 0x18ac3048b468f43 0x2d1e1b787b98c52 0xc425b7c06d0249 0x2aea5bcc5cf0bae) (w 0x24f253fc3c314fe 0x19cc345493d95b6 0x6ee0dd82dc8ce7 0x1e8a13dc27b07b5)) (q (w 0x1d9c2434adb9652 0x224c1288502890f 0x4f426442518a2a 0x17d458f811e827b) (w 0x2c7e2a788a48a07 0x154c45f4b298ab2 0x18a245fcb291146 0x3925bdc5d50b96))) (q (q (w 0x47a072c223067e 0xf6a522c3db148a 0x137c51a4b818ada 0xc3c08f4b8389b2) (w 0x2e262718bde861f 0x67c5c6c09d0ebd 0x2d1c14f83ec9723 0x195c4104b9386f6)) (q (w 0x1fc079817a972b 0xfac2c783f09737 0xebe11483ae8b1f 0x8da5c2c4d91709) (w 0x137c00d427584ea 0x1a6200dc4e309b2 0xadc5224b9d8996 0x27b42a24a4585b6)))) (q (q (q (w 0x18b42ea85f716f2 0x27b62f88b0d0b0e 0x2882522c34d1489 0x18b25cfc51503a2) (w 0xaf416d4ba58386 0xd041a886c09753 0xd141ab86c086a3 0x2eae22a840e86af)) (q (w 0x28b25d6c2bb05b5 0x8ec1ef4a2d81da 0x18e25d7c34b05c2 0x27825d8c6dd0f06) (w 0x17dc5704bb786d2 0xff2570c5cf0baa 0x103420480170032 0x27464e884a89793))) (q (q (w 0x7cc4f683831619 0xf6c1c9881a93db 0x260400c4bcd87be 0x2f4e2af883697a3) (w 0x48a4b5c40712d5 0x1eac2b94bb39766 0x2a960d18aa48ae7 0x11242868ac91649)) (q (w 0xe9c0ef89b2964b 0x2e604c80b897af 0x1c2a5afc15516bd 0x161c56a4bd99552) (w 0x2b56314862b0c12 0x194a5edc5dd1125 0xa0a5eec11f13fa 0x1dbc08f4bdf8b4e))))) (q (q (q (q (w 0x2f862ab88aa8edf 0x2b52128c57f04a1 0x2f9e2ef84e3034a 0xfa25f4c553115d) (w 0x22aa5f5c2b10632 0xf525f6c79900da 0x221eac22b045a 0x70a004c379076a)) (q (w 0x31c2144bef8022 0x278c3c842c18582 0x2cd659a812497e3 0x2f8a5f9c34d01c2) (w 0x2f225f1c5df09c6 0x236e21088db0c0e 0x2b625fac4810b6d 0x2b661b4875f13c2))) (q (q (w 0x1eba3dcc75f0f71 0x5e25fbc7b30ab2 0x119417d4b499692 0x2fce0de8bf297f3) (w 0x2f9a5fdc053033d 0xa840154be786f6 0x134c2874bfd8456 0xa1c1ee4bff891e)) (q (w 0x9540154287873a 0xa8411b402b817a 0x1c7e38f84d68543 0x2372033c0671451) (w 0x2745fe4c018e92 0x18d4137859897fb 0x16fe2df88f70c6b 0x1ee247bc35705b5)))) (q (q (q (w 0x122426585b90b42 0x30161d5863a9807 0x34a603c0270ae5 0xf2443340d38cae) (w 0x30262a888ca8793 0x1532605c38f0d71 0x36c3344c0d8baa 0x195c5f54c0f81c6)) (q (w 0x27a232ec3750cba 0x115429649e99266 0x15bc1ef4beb88b2 0x21cc2a9886c8adf) (w 0x29160708a449823 0x20fa609cbe911a5 0x1eba422c8450aa6 0x305e3da8c158aa6))) (q (q (w 0x39260cc6ed06a1 0x287433340e58576 0x117431646ed8dda 0x28765b9875888bb) (w 0x21e25b9c0c50ae5 0x19943634c1b8cae 0x15444624c1d852e 0x20662458818983f)) (q (w 0x18e2506c5cf1419 0x8da610c6010742 0x2dac2a18c23845e 0x27742ea860b0c1a) (w 0xeec32a859d0a2e 0x20bc2af88a693bb 0xd9c1f44aa7954e 0x2a1e07b8a86984b)))))))) (q (q (q (q (q (q (q (w 0x232c46a8aa71181 0x229a553c85f11ba 0x2a9e55388d50ab2 0x2a9c613c553114d) (w 0x1d740bf4aa791aa 0x211c0bf88749853 0x67c5c68b869857 0x167c54b4b8d8772)) (q (w 0x30b62af882e952f 0x1c420f0c38d03c2 0x232a388c10f022e 0x157c2a9882f11da) (w 0x1e3c38848ed91aa 0x30223c7c3150586 0x20bc18a878f0156 0x23b43c7c8c116ee))) (q (q (w 0xb0c3c748ed8586 0x132c20689308f1f 0x1c443fb84f11206 0x1c462b58565022a) (w 0x1c4446a81e11239 0x159c47688d90f1e 0x78645388b50be6 0x1c460f985531195)) (q (w 0x138c2a989ed1195 0x5fc2e188d90fb2 0xadc2e688750b8a 0x15943888091101e) (w 0x23f43b286710ad2 0x15ac31b838d0eb6 0x13c43fb81150ace 0x17d43ac89111802)))) (q (q (q (w 0x229c45a86310f6e 0x78442388a7185a 0x78646a885f154e 0x15a60f582b11849) (w 0xbf208cc1df0231 0x36c07181191076 0x40433441df8572 0x25ca2e1c43101fa)) (q (w 0xfc0924711862e 0x203e02c83108f1f 0x211e2c383790c55 0x22aa476c5c712f5) (w 0x25cc3af49318aa2 0x16da1f1c31707c6 0x5c20f497388fa 0x171c48c497b88ea))) (q (q (w 0x24661d489b28b8f 0xdb24f6c4db13f5 0xff21b6c5a90832 0x247a4fdc117021e) (w 0x7c08f491f86b6 0x2c6435e401f8246 0xde41d94aa7936a 0x30261dc893a9803)) (q (w 0x309643080591199 0x28825b4c35916d1 0xe2253bc1d714ee 0x43c06a432f865e) (w 0x286458943898596 0x37250cca9b0bea 0x7c09182bf0082 0x1a5450c82fb05fe))))) (q (q (q (q (w 0x17d43b286dd158a 0x3761a680428083 0x2782616c34f0085 0xd3c4824c2f8592) (w 0x1e945c587e6920b 0x2f6a5c5c839109e 0x19441fb4bdb8afe 0x11fc25b4c318c0a)) (q (w 0x30d60cf85eb1867 0x12da61bc48f0e61 0x17ac32585a3083e 0x30ee23a841e9873) (w 0x15b261ec4ef0a0d 0x29ac0924c3f9742 0x2d4a620c11f14d7 0x13345dd4b538742))) (q (q (w 0x310e1c68b609777 0x29fa622c1150415 0xd3c0c24c47822a 0x2741b34c498572) (w 0x1f5616187d49897 0x12a2626c5c11025 0x40c4f14c4f8bce 0x175422d845c93c7)) (q (w 0x36c32f445b8b96 0x172e23e85b488bb 0x2a464b488fd1521 0x143a628c5e31125) (w 0x2eca629c48f09a2 0x106454b4bb380e2 0x30423d80b6952f 0xd3c49c447b8352)))) (q (q (q (w 0x124c5188a369273 0x79c33981229463 0xb2411b41e780c6 0x20da62ac8010ce7) (w 0x304c2af8515110e 0x7443934c57915e 0x22bc2af8c57106e 0x8dc19a809098af)) (q (w 0x2dac1658a3303e6 0x238a519c5ef021e 0x3bc62b4c598bea 0xc5c2214c5b91c6) (w 0x3b43938c5d97a6 0xd3c1ad887d0fc2 0x6dc4b18867006a 0x219a62fc84f01ae))) (q (q (w 0x35c0db896318ba 0x15fc2e94c5d909e 0x72c33086bd04ba 0x157c092883700d2) (w 0xec62e887d175e 0x227446e872701f2 0x239415d82bd0bc6 0xadc01a84a318be)) (q (w 0x35c42782e105ba 0x200262ec7bf036e 0x157c41b81cb062e 0x3b43f0834d10fa) (w 0xb8415b8c5d019a 0x1a5433885f305ba 0x258c3b288670dee 0x6dc62d884f18b2)))))) (q (q (q (q (q (w 0x316e06b88af11c6 0x27ac5a182cd1329 0x27ae2f78a7b0a86 0x4dc5a1c5d701a9) (w 0x12ac20c873b1302 0x252407087e113d6 0x72c4278a3310ce 0x315c2af8837039e)) (q (w 0x31643b286711826 0x6dc2948409093e 0x1efc62d88af0bc6 0x136c3f0452991c6) (w 0x10644b18ae501c2 0x28cc4f5884f10ce 0x20dc1298581039e 0x315c2af851500f6))) (q (q (w 0x22bc2f181b71826 0x18c02281228e77 0x178c39d84a893d7 0x238c3df852918b6) (w 0x1cee5f488e28a53 0xbf4317875918b1 0x213c2a482b903ba 0x12cc07d81cf0792)) (q (w 0x234c28a85290962 0x2c5c5de43c98e76 0x22bc1e48bd28967 0x136c00943c991c6) (w 0xc5c1e9452989c2 0x1cee44488e287a7 0x9040a043c98792 0x14543b84ae58492)))) (q (q (q (w 0x2c741648ab68ee3 0x5c258bc31703e6 0x51a068c0cd01a2 0xae448241478986) (w 0x28661ca8a188987 0x273a58ec4f71791 0x2a25dec2b901c2 0x1c0c21242818502)) (q (w 0x2d5c2d64bd38d22 0x2cf624c8b3c97d3 0x281e2498a0716dd 0x23fa07cc00f01f1) (w 0x13fc3d04c5789ce 0x30be61783e898b3 0x184262dc1330339 0x184651e85db098e))) (q (q (w 0x58e14f875f02c5 0x2a5a06ac2cd01a9 0x160403d4a978bde 0x1f8c2fa4c5d9792) (w 0xc3e187850e8fc7 0x1432404c8090be9 0x108c490466f8cde 0x164427883a91716)) (q (w 0x1f9c41c81dd109e 0x43c53d88610a86 0x14542f784b1021a 0x48c2798aec94f7) (w 0xf4a576c3a90206 0x28cc0558311045a 0x20e40f98b6b0596 0x18c42f7817d15da))))) (q (q (q (q (w 0x4ec5a184c88157 0x129424f8bc909ee 0x132c34a8b0487a7 0x17d42fc89030eca) (w 0x210c296884d0aea 0x2a5c05587e707a6 0x178c4438b9f0e9a 0x19ba055c7a50a2a)) (q (w 0x154c2ac80ab0846 0x221c5cf874d14f6 0x145441f855f103a 0x1f1a055c907108a) (w 0x132c26a84a901da 0x17e43ad88fd0c36 0x14b442685750bea 0x2aa264c5e31086))) (q (q (w 0x13241e987e709e2 0x29ec54b85530ab2 0x20744438b9f0e9a 0x211428a883f0abe) (w 0x27c459340ab920e 0xf4c055884e87a7 0x221c5cf874d1416 0x17bc28a85e3103a)) (q (w 0x20fc42289070abe 0x17cc25b40ab9082 0x121414043d3822a 0x1a403186608503) (w 0x4540d2819a890b 0xf9c625819c8993 0x19be32a8b3e833b 0x18da0ccc0990331)))) (q (q (q (w 0x8c092474d8732 0x28723d2c0650166 0xea408185f509e6 0x13c41cf863a89e7) (w 0x58e32b81628f8f 0xa740d3809d0055 0x1f9e278850c8057 0x2b2279c4f109e5)) (q (w 0x17ac58540ad8866 0x1a8615a86a0903b 0x20762d184fb1039 0x243a31ac6350c71) (w 0x68c62348398ca2 0x13b42458506907f 0x12fc06489549083 0x210e2f589c6897f))) (q (q (w 0x17cc165810f0619 0x21362758730908b 0x212439883530759 0x17e431c8bc104de) (w 0x27e21d6c6df0dd6 0x5407c46eb89b6 0x212641d870c81f3 0xfa2427c4db1611)) (q (w 0x2e8c59243e387c6 0x4ee09d8abe920f 0x27ba487c0990179 0xa7614e82a906ce) (w 0x25562f1840d0951 0x1024f7c655165d 0x9fc4cf49f1847a 0x185e30286490c2e))))))) (q (q (q (q (q (q (w 0x1c340c6c48b0319 0x192607e81010cc2 0x185e2ef86510c2d 0x1c324a9c9531211) (w 0x27e606c899f890a 0x12be25584af0c9d 0x9d222ec0e308b9 0x258a13ac32d049a)) (q (w 0xcb651480e30042 0x119a50eca05104d 0x2bda519c40b0102 0x198253dc0fd0202) (w 0x19aa55fc0fd0202 0xc0616182ed0602 0x7e4405827f0621 0x43c188427f8be2))) (q (q (w 0x145416185db066a 0xc0219ac5e50be2 0x28f4198833501de 0xb0c28a85f10bb6) (w 0x3bc17843018bca 0x7542978257066b 0xb0c28a81f9046e 0x50a0fcc3010bca)) (q (w 0x9fc186823705ce 0xc042f282c3019a 0x3362f8851503f2 0x754297825705e1) (w 0x43c13f41438bca 0xc040668143046e 0x216a066c2c30a2a 0x157c44b41438bca)))) (q (q (q (w 0x14cc51083fc83f3 0x1c4c0fc871884ff 0x33413f81cf03ae 0x1fe2066c5e50a2a) (w 0x3340fcc5f1083a 0x75429a40cd8a2a 0x45c260427f8bca 0x27fc41e89b885cf)) (q (w 0x2f2429643018586 0x14d62c684c18bc6 0xc4418382c30641 0x11cc25d89988b1b) (w 0xf6431c863704ca 0x1d6448887650dee 0x5fc227861315e2 0x23f41a789c50bf2))) (q (q (w 0x112c398466b8eb6 0xf7c1ed862104c2 0x4923fcc9b51632 0x178c540480b81c2) (w 0x1434266868090b7 0x1cc2340c4490a16 0x2ac417e49b998a6 0x90430e4a8185f6)) (q (w 0x2f021ecc35307b2 0x179c4ab4ab184de 0x1c461db871092af 0x302253bc0f714ed) (w 0x17cc5a64aed822a 0x9462ee825095e3 0x2f9a3dcc6570f71 0x17b44ee4af78cae))))) (q (q (q (q (w 0x14062808c3493bb 0x132250dc0f31435 0x159c5af44c98772 0x29fe0d18a7e960b) (w 0xa7256cc65715b1 0x195c5c9429d8352 0x15a618b85689613 0x2a9a0f3c10503cd)) (q (w 0x1d241d64aa795ea 0x1fe657a87f8875b 0x2172585c8031159 0x2c9642b8b198aa6) (w 0x33a593c5651855 0x155446840cf8596 0x2cbe1a9804091a3 0x1f3a54fc8a9153d))) (q (q (w 0xd4c09647cf9152 0x2a7e2f68a9e967f 0x27de4fb85531659 0x1f445a1c5530fad) (w 0x20c40d785c4969b 0x294c12289aa835f 0x23f43b2867106b2 0x8ac54248318eb6)) (q (w 0x17ec25d861e950b 0x22c2c484668977 0xc4c554830888cf 0x66c093815696bf) (w 0x244e1ad89129717 0xc96193832505f5 0xd9c193c08302ed 0x16d25c9c3bd0766)))) (q (q (q (w 0x11ac5e04aaf955e 0x20c42fa446d88da 0x103440a85329063 0x8da5cfc5e303a2) (w 0xd3c4354be79416 0x30ae08b80909813 0x2f9a61ac34f0281 0x2f525f3c5d90592)) (q (w 0x13644fb4c4786de 0x16cc23c88db09be 0x22fc2bf80d30cae 0x273a069c7c30562) (w 0x195459148db8572 0x12dc1e984b293ef 0x22b2259c5ef09ee 0xb0c4c14b238abe))) (q (q (w 0x312e27181b49307 0x23aa2a0c541095d 0x178c5f348eb80e2 0xd0c15f818497cf) (w 0xa8615682a0857f 0x24d61aa84d51269 0x294a62fc39907b5 0x20c4b74c6195ca)) (q (w 0x8dc4e9842e92df 0x3196245850c98c7 0x143a633c5cd0c59 0x13541aa8c698ff2) (w 0x141c225861a98d7 0x175c2a0450789a2 0x1c445f3830a8a83 0x187c194885497cf)))))) (q (q (q (q (q (w 0xeec46b85f70c1a 0x21561ca86648653 0x29e2055c0ab1095 0xac44fb425984b2) (w 0x239c0818b2e9097 0x29e6026820293ef 0x297a090c1050241 0x25340ed447f88fe)) (q (w 0x143411e857083b7 0x2c044be83a30892 0x244449989d70f8e 0x1d943ac87630dee) (w 0x2aa2b8c39f1536 0x177c25447c7927e 0x2cbe1ba80aa94bf 0x17d43b286f713ed))) (q (q (w 0x31b607f847093ef 0x2972637c5150285 0x128c2c74a5d8b42 0xbce1ba85e705e6) (w 0x20161b3829d1009 0x28e2198c331046d 0x1eb41b34a3989b6 0x2d720b2c1a302ca)) (q (w 0x11ce479863708e6 0x2f23d6c3bd06cd 0x8c03e4187830e 0x2252011c249029e) (w 0x13ec565407d827e 0x178c62e871a829f 0x31c641d8ba29597 0xcda106c2d70419)))) (q (q (q (w 0x2b8c13842d7971e 0xe9c134859503ca 0xc9413386e484d3 0x193a138c2fd05f6) (w 0x274c19d42fb981a 0x193e0ae8237076a 0x2aa19dc15d0675 0x135462646e590a6)) (q (w 0x1b0c429c91306b6 0x2544474b8f8bea 0x66c2418196981b 0x23c661788f08907) (w 0x30be026804b060d 0x23ca626cb0f0155 0x1eba48dc5f51236 0x17e44094997932e))) (q (q (w 0x31d638b80aa98e7 0x1fbc278838d1235 0x246e1dd88af0772 0x161c1bc8b9d0c55) (w 0x13c448d88ad0cae 0xee41dd87ef115e 0x9445c3491b9552 0x2c5c413848700de)) (q (w 0x49402e865701a6 0x1ebc57b87d101c2 0x1dec3f78ac70156 0x1d943b186951266) (w 0x2c5e450891b0bea 0x22941fb854f1145 0x17b40ca80090c0a 0x228448d8b17115e))))) (q (q (q (q (w 0x25343ab41958cae 0x1da43e84757904e 0x1d5c19e837b0ebe 0x195c453887f104e) (w 0xac41f18a568eaf 0x3ec01f8757062e 0x1a54338811f024a 0x246c32b85f50eca)) (q (w 0x19741ba81da87c7 0x2d220edc6570626 0x15fc0e180330022 0x297c58486090c0e) (w 0x177c5f18b8906f6 0xf8c06b80e10fa2 0x65426581db0156 0x22843d7891b0cae))) (q (q (w 0x12a45f78b488023 0x5e42e484c70672 0x76e18b895a832b 0x24cc38684ef0919) (w 0x17d40518763157e 0x6a43f7879100de 0x1ebc453887f034a 0x13543e884cd09a2)) (q (w 0x178c254406f904e 0xaac04684870673 0x1bc1f6817b056a 0x1f4426580d701c6) (w 0x76c00888ad09aa 0x1be45087af1236 0x2564138095132d 0x1bc3508c0d0f21)))) (q (q (q (w 0x1ebc48d81db104e 0x4445684d50fa2 0x14545b5406f9142 0x8140edc7c3090e) (w 0x12a43a089fa86eb 0x15a4388816b11da 0xdd44138317128a 0xd9c14f84cb1236)) (q (w 0x4445684d50fa2 0x2f7a037c06f1142 0x10e204dc1f70136 0x294c16d857b0576) (w 0xdd6598873082d7 0x19c42fc816b068e 0x24443ad88fd0eca 0x17d43b189330eb2))) (q (q (w 0x13b42cb8bc082d7 0xeb404c8a7087c7 0x6a424a87e70fde 0xeb6453887f0f22) (w 0x223c413831717cd 0xf8c5ae861d075a 0xbd40b585f3022e 0x134448d88a710fe)) (q (w 0x17e426a87d1099a 0x1d6c47e87650d2a 0x1d8c49987591222 0x1bc32a88af0bea) (w 0x1ebc4508011115a 0x91417043ad8a32 0x279221cc35914a6 0x156c413831703e2))))))))) (q (q (q (q (q (q (q (q (w 0x1a5448d83ad1146 0x19c43ad88fd0872 0x22bc45085f50eca 0x22b43d7806f0caa) (w 0x1942e143ad8022 0x47c59887ef0f22 0x21fc0d281a9024a 0x223c413448d914e)) (q (w 0x131e15a82b10f22 0x125408587e70fdd 0x5ac5cd83e30e32 0x209c447855b0f22) (w 0x21fc19e83e7062e 0x10e4265891b114e 0xeb4338875b11fa 0x24443b18933091a))) (q (q (w 0x13543e885f90eb2 0x1a5426384d1099a 0x195445785f50eca 0x1ebc00888ad00de) (w 0xf8c5ae43ad9142 0x10e43ac891102d6 0x1d94338875b11fa 0x2adc58f416b8bea)) (q (w 0x6f4413831707c7 0xb6c17082b702d6 0x229c43f83ad14a6 0x19c426684d11236) (w 0x17d43ad88fd0eca 0x22b40378655115e 0x17120b5c8a10022 0x36c28f82d50e12)))) (q (q (q (w 0xb6415b83e2837b 0x27ec49d41bd837a 0xb645cf82b70952 0x2d7445182450bc6) (w 0x19c42658a53037a 0x35c3ad88fd0eca 0x246c598870d062e 0x1d6448887631266)) (q (w 0x195445785f90bea 0x134426688a700de 0x21fc00888ad1142 0x28a0dec7af02d6) (w 0x1fbc3c8810100be 0xcf41f38a270352 0x2cc42188669037a 0x229c43f83170562))) (q (q (w 0x133426884cb1236 0x24442fc84d50fa2 0x17d43b189330eb2 0x22b40378655115e) (w 0x38c06b88a10022 0x6f63d7816b01b6 0x1c64122c955090d 0x28c08087ef0216)) (q (w 0x10c4334803b00c2 0x209c453887f1662 0x35c07180db037a 0x1d8c488893302d6) (w 0x22bc2fa85f90eb2 0x13343e8806f0caa 0x22b426584d109aa 0x1863d788a10022))))) (q (q (q (q (w 0x8dc343808317e1 0xd6434a86c104ba 0x17e44098765068e 0x2b9c09888af0bea) (w 0x694453817b02ea 0x1be43f86670fde 0x28414185a10f85 0xbd4037836703ee)) (q (w 0xec3f788271236 0x27841b38a6480df 0x67a050c1a5053e 0x4c27e80a5022a) (w 0x21c0448131046e 0x2260bd81751472 0x224052c1db06cd 0x36c085806f0e32))) (q (q (w 0x22b445087af1236 0x1fbc05081a50022 0x8dc04d8b2c80df 0x1e4438c8083010a) (w 0x1d9434a888f0112 0x4c4099812f0bea 0x1bc052817b02ea 0x246c3f781a50142)) (q (w 0x209c03087af1142 0x226275843080df 0x1dea04dc9dd0f85 0x22ba050c5f50426) (w 0x1bc0b5c0a10136 0x1a82037c0611142 0x2541b388af0caa 0x25648d81db0142)))) (q (q (q (w 0x21453f84fd1659 0x1a5444787910106 0x1c642fa81110eca 0x5ec0ba8133025e) (w 0x2543f781a5014a 0x2284037801d01c6 0x1be41380610f5e 0x67c0b084e7030d)) (q (w 0x1c6404c8111032e 0x223c08580f30f22 0x1d8c34a8933098e 0x1fbc0d285f50eca) (w 0x228448d80d7012a 0x25641380610f5e 0x59c03c81110905 0x27c5ab80bf0322))) (q (q (w 0x13845968079892e 0x131c44787911472 0x1a540d288270f5e 0x146c5ae40a58eca) (w 0x142c25f84e90b8a 0x229c43f87910922 0xad403c41118bf2 0x138459684690222)) (q (w 0x279c05282d31472 0x23f4499833d06b2 0x17e43ad87631026 0x44456891b0bea) (w 0x25403780611142 0x13e203cc7ef034a 0x22bc2f687a109c2 0x25403787ef00f2)))))) (q (q (q (q (q (w 0x1be03088a102d6 0xc5c32a8a130651 0x1fbc19e8a2a80f3 0x22bc2fc877b1026) (w 0x1d8c47e893300f2 0xc5c15885f50eb6 0x1845c787d100de 0x4445687af1236)) (q (w 0x76c49f40619142 0x6ac15a83e9048e 0xb4587897f0326 0xb618985ed0caa) (w 0x13540508ac70fdd 0x1c5c3e8802d115e 0x4445680610156 0x67a008c8a11236))) (q (q (w 0x2a0c5e6402d80ae 0x14d438d4061850e 0x5fa037c9d30c16 0xd4c0aa40798b82) (w 0x1e603c82da812b 0x12da052c3b714c1 0x266a088c41909fa 0x5c20b0c4f1126e)) (q (w 0x13c44754147828e 0x167c20c854682cf 0x2d843bc88f282d7 0x61e163833482e3) (w 0x22c0bd818f02f1 0xd3c329418f89c2 0x23f437a89b08327 0x6f61a9868d0d26)))) (q (q (q (w 0x6120edc38f057d 0x69c0cf4213872e 0x81e15c8206848f 0xafe27883a912a1) (w 0x18b20acc12702b1 0x181c26c885b05ca 0x2084547883485ab 0x25e33c809685b3)) (q (w 0x2aa172c99d141d 0x2df428540f581ea 0xca61a68bbc8627 0x70219ac60710b5) (w 0xeb60348a2913fa 0x1b6a1dbc5971241 0x38c1d6411b8236 0xf8e48587e6875b))) (q (q (w 0x120e08184f10752 0x123609180db0909 0x8ca263c4850245 0x1a2c31782fd04ce) (w 0x1c06d88fb023e 0x2ae430e42678572 0x77c35e44f986b2 0xbd40028b690ca6)) (q (w 0xe6462441df8572 0xae41cc89ce8a37 0x14d61c788548a3f 0x4f20c8c2a10321) (w 0xdcc055413d89ee 0x15a627a8a3486e7 0x26ca2cfc49715b1 0x17d441945c38dba))))) (q (q (q (q (w 0x47c4fc80a28c13 0xb3c3f2810309d6 0x124c421878b06e2 0x143c05584e708d6) (w 0x208c26a885314b2 0xb3e5ff8833105e 0x249438684cb1579 0x48c06c80ab090a)) (q (w 0x40c0c6811f156a 0xb3c41a8acf0fca 0x24cc3d1882717fe 0x1d943b186950ce2) (w 0x20dc41788230c12 0x182c33787c2859f 0x6a450e46099066 0x48c08f80d702f6))) (q (q (w 0x1d9434a87a30206 0x22c2f587a10fca 0x1f0a045c84306ee 0x12dc2588a690a9a) (w 0x168c32285d5045e 0x18242fa808b146a 0x17ac32a883305ea 0x210c15587c50456)) (q (w 0x8be26589d88117 0x19142db85f71345 0x168c2708a348a9b 0x23f4499822f0a9a) (w 0x20d42fa875b0ec6 0x198c26585eb1066 0x136c42182ab0caa 0x24aa045c7c50116)))) (q (q (q (w 0x2874117c1a9056a 0x174499850d0912 0x40c2fa80a30ec6 0x13d43f28a350f46) (w 0x22c27384ff09f6 0x20dc16788330f8a 0x20cc04d881e8117 0xb3e55980aa8137)) (q (w 0x22e41b808b0135 0x20a204dc5c90951 0x2edc1f5408b8116 0x3cc42743eb87de) (w 0x126404c8a350e26 0xab45ab80c1016e 0x68c40f883f0106 0x1214502883b0186))) (q (q (w 0x49408f805d00d2 0x2e8c27887e509ce 0x121a2a6c82f1046 0x30ea2dbc7c3152e) (w 0x20c51780b7009e 0x13c42b840b788fe 0x1826630856c8ae3 0x2554205884f13a1)) (q (w 0x68c294807f0952 0x187625d87f88a53 0x15a232ec0f31109 0x17ac40e86171072) (w 0x198e1cb89f68ad3 0x8262d282090c8d 0x28a2323c4ff137d 0x5740cf4679890a))))))) (q (q (q (q (q (q (w 0x13f451a415d8342 0xb1e16380aa8e23 0x1c5e2fd84cd11fd 0x28bc51980990e25) (w 0xd9c1c3824d04ae 0x5ec552812f0262 0x65a126c08502e6 0xa84098817704ea)) (q (w 0x26405c80bd0096 0x93407980ed0e26 0x273a05cc0851796 0x5de1a689cd0b82) (w 0x211a0cbc5e318b9 0x3845d7424d8cae 0x5fc11d8a6284af 0xe1e1a58ae507be))) (q (q (w 0x2aa1bec37d0155 0x71c05541d383a6 0xbae17580aa838f 0x2aa177c2ef0155) (w 0xbb4055471b91de 0xd961b280aa85db 0x2aa1b8c3710155 0xba405542f185e2)) (q (w 0x179e2f380aa85d3 0x2aa078c0f10155 0x3dc05540ef81de 0x17862f080aa81ef) (w 0x2aa2f2c5e50155 0x73405543198632 0xc5618a80aa839b 0xe12161c2c30155)))) (q (q (q (w 0xb14055438585a2 0xdae1b580aa858b 0x2aa0e7c1cf0155 0x75c05541d583aa) (w 0xc86168832083af 0xc6a18ec2d10639 0xb440ec431b85a2 0xe061c080aa83b3)) (q (w 0x2aa3a0c9170155 0x2694055475793fe 0x1de654480aa8ed3 0xe2a3d0ca750155) (w 0x3ac055438b85a2 0x6d60da80aa81d7 0x2aa3fccb070155 0x2494055484795e6))) (q (q (w 0xdfe1bf80aa909f 0x2aa429c95f0155 0xa4405540af815e 0xf461e880aa8523) (w 0x2aa42ac9590155 0x9b40554885955a 0x1db63b680aa84db 0x942282c5050155)) (q (w 0x29dc055425185a2 0x1f563ea80aa91db 0x2aa477c9570155 0x334055490b989e) (w 0x245e1688b26819b 0x2aa180c3010155 0x50c055427f84fe 0x3e616880f88287))))) (q (q (q (q (w 0x2aa48dca870155 0x260c055492596be 0x24de62580aa9257 0x2aa179c2f30155) (w 0x31bc0554187830e 0x2ae16a80aa9277 0xb8205cc2d10171 0x1b440542d18372)) (q (w 0x46e08d82fc85ab 0x23ea0ddc0e30375 0x17e436a42fd8752 0x175428985468dab) (w 0x13ec1b685a912e2 0xb142ed45138832 0xdac17845db8c1a 0x17ac25b436b858a))) (q (q (w 0x2561a180948c1b 0x1e2194c3970651 0x22e203cc96911fa 0x19c43bb862109aa) (w 0x17d41a685c11226 0xd3407080790eb6 0x2476232891c927f 0x17ac30584f50c89)) (q (w 0x1984224870c8c8b 0x3345bb444981c6 0x15645658870928b 0x51c0bd495190f2) (w 0x8ca0a3c22d06ee 0x19c40728a730696 0x1d3c192836281cb 0xe6437b86dd07b6)))) (q (q (q (w 0x5fc227857a864b 0x1a024abc34f0c3e 0xa7c1f449599742 0x30044ba429f8caa) (w 0x1a9a1f5c65707d6 0x15c42fa46a78a6a 0xd6c26a866c92b7 0x1dce5e1877292bf)) (q (w 0x15c407497193ce 0x160c0ea853080af 0x7ee0fd8ad683ab 0x2f1a374c5d10dd1) (w 0x23f4304480f8caa 0x1d9437b83db0eb6 0x65c51a46098bea 0x16de3e184870b6e))) (q (q (w 0x74e1be81d305e1 0x2d5a4bac4710465 0x2e24bfc29100fe 0x18ca05cc4e10932) (w 0xebc19682971076 0x5fc4098405031a 0x1af40aa8681069e 0x101613086650d8e)) (q (w 0x38c416854f0389 0x17dc48282db1326 0x139c35584050b82 0x208c41786810d7a) (w 0xf7c130838d106e 0x20a41c38b61069e 0x1632202c08b1042 0x45449783d30a82)))))) (q (q (q (q (q (w 0xe3c3f2881f09fe 0xe3441085eb1672 0x150420288268a83 0x24cc3d1832116c2) (w 0x1d943b186f70d2a 0x20845f289690bea 0xdd2202c8370116 0x134426682411666)) (q (w 0x27140bf8ad10282 0x1d9437b85f9069e 0x1d8c49987591222 0x20c05345418bea) (w 0x67c0bd805308fe 0x69425b8abb01ae 0x17cc08a84e70a9a 0xeac40f8bc10fca))) (q (q (w 0x20bc1c6846504de 0x24443b286951046 0x134426588270eb2 0x14e12e8367099a) (w 0x554029855908e5 0x2cc42688431104e 0x24443b189330bf2 0x133441185f50eb2)) (q (w 0x42c3f240a7905e 0xec0918713157e 0x20ac334848512aa 0x207c06b80e301b6) (w 0x29c41884390af2 0x134426684310e1a 0x1f1452988130996 0x1d9433886950d5e)))) (q (q (q (w 0x208c2a08821104e 0x20a42fc8b31105e 0x1d6448887631266 0x6ba053c4050bea) (w 0x12fc2ca82d30ab2 0x14c47986370a9a 0x1a543ad8823105e 0x17e459888270eca)) (q (w 0x1d6448887631266 0x15ea029c3590bea 0x1d0c02989710ab2 0x208c41786bb0e62) (w 0x20a42fc8b31104e 0x1d6448887631266 0x269a029c3590bea 0x123c3f141af89d2))) (q (q (w 0x29c0d7805309a2 0x1d8c49986af0f8a 0x150441088270bea 0x20bc4118829080a) (w 0x2e84558897c80a7 0x1d0c3a38b5d0cca 0x29e30c857b1082 0x672169c4f70e21)) (q (w 0x6942648b93063a 0x67409985b6833b 0xc8c4f080b905a6 0x13c41d140b9834a) (w 0x92c05c878a833b 0x1d8c49986af0f8a 0x24440ce87e5104e 0x2e641484050eb2))))) (q (q (q (q (w 0x12fc35586150389 0x38c05c84ed1746 0x204c16d84cb09a2 0xd1c2bb82bb051e) (w 0x150441080530446 0x17e44148823105e 0x17d43b286710eb2 0x29a029c7a3080a)) (q (w 0x279c40982490ab2 0x20bc26a834917fe 0x1d6448885f91046 0x22c2fa87631266) (w 0x2e62708bc4814f 0x1f940d28a390b6d 0x22c63a881f09e6 0x29c3e280f506e6))) (q (q (w 0x14c41487a3104e 0x1f0c20884b2814f 0x1e2c5028493084a 0x662111c8271052) (w 0x68c29487130226 0x17d43b187050446 0x242c37584030baa 0x10f426d84f70266)) (q (w 0x1e8c2f380eb0b6e 0x1f0a0ccc05301ea 0x88e007840f019a 0x2efc1be88a91325) (w 0x110459b89550ff2 0x13d45e887d50446 0x179c21e84370c16 0x14c2db81b501ea)))) (q (q (q (w 0x256c41b8663103e 0x29c41081990fca 0x20bc41188290f46 0x14c26d85b680a7) (w 0x31ac2358a5880a7 0x1d943b186f71266 0x187c2fd85f50fc6 0x14c3e282d909aa)) (q (w 0x20a441180a71042 0x15a2029c7730c26 0x29e029883509c6 0x20d427180f30489) (w 0x26b42db419980a6 0x208c41785710fca 0x14c41a80a7106e 0x30aa111c5f51052))) (q (q (w 0x207c32e838d03ee 0x13cc2788a5f0c72 0x1f940e185d70bee 0x1ee42d8894d17c6) (w 0x1d644888b9515ee 0x88c410837b0bea 0x1e8c05388370332 0x20d42ef882909c6)) (q (w 0xee418e40a780a6 0xf5c5ca8b8707d6 0x181c2db4199834e 0x2cbc1eb8b9507ee) (w 0x34a0e1c053106a 0x14c41a819904a2 0x70c0708809140a 0x209c05387c5090e)))))))) (q (q (q (q (q (q (q (w 0x66432487e48333 0x1a44998bff1592 0x17d440485030ec6 0x22c24381c301c2) (w 0x1f144138823105e 0x2e0a045c829014e 0x1a1a0ccc569103a 0x1a403186711752)) (q (w 0x147c40485030eca 0xd3407080dd0bea 0x70c0cc88368387 0x209c02988351046) (w 0x208441480a70f8a 0x2ac5ed408b8116 0x1f0c2db857f0bde 0x14c41a85df090e))) (q (q (w 0x14e41987a30116 0x2432045c23b1355 0x1872053c9b3008a 0x8ca0ccc46b069e) (w 0xe5460541c3814e 0x314540890d0d62 0x14a062c2b9000e 0x221c02941f78abe)) (q (w 0x40c17e42238aba 0x244413589b2848b 0x182128c3a70c5e 0x14a2135c0670cce) (w 0x1b9439c42d381e6 0xc544428443021e 0xb0c60b80cd15b6 0xbf640c850c85b3)))) (q (q (q (w 0x1eba1becbf70f75 0x14542f18a0b03ee 0x30543dd41f78f76 0xdf40fb83a38f6a) (w 0x19ac2fa41f79552 0xe343d58c1505b2 0x14a16cc1f70f52 0xcf43d0437d8eda)) (q (w 0x21ac18a8305038e 0x305c60480cd15b6 0x22a40fb87a9071a 0x21320fbc2d90f7e) (w 0x196a16cc681031a 0x1a1a182c0ff020a 0x20ec4834047808e 0x49408f8bff00d2))) (q (q (w 0x18a21fbc6931266 0x69c1f744058946 0x2bbc31c42a98552 0x1d9437b8c68886f) (w 0x1d8c499875b11fa 0x25457f8b6c8887 0x6bc36f84310c12 0x1d9437b85f90922)) (q (w 0x1d8c49987591222 0x88402940958bea 0x8861b982e8835f 0x2cbc42784611605) (w 0x73c02944618bc2 0xbce32b82f2839f 0xbb62e485d705d9 0x1fec3ee84d5057d))))) (q (q (q (q (w 0x14a15fc5f910c6 0x2614029421d843a 0x2a5c521814a88e7 0xdb42ea866e890f) (w 0x11640a584a389f6 0x191428b88811096 0x2c6a0a5c59d0caa 0x16740a58645090e)) (q (w 0x52e28b86551172 0x1ec222cc4ab1689 0x215417844878cc6 0xe4c14681548967) (w 0xa1c4bc83db07be 0x19541da83ec82ab 0x2aa405288f087db 0x29612687b9162a))) (q (q (w 0xf6c12b82610049 0x1d9401f86f70ce2 0x17d440485030282 0x26a2012c0e1069a) (w 0x9c5b944bf89aa 0x2432264ca7d014e 0x181449e45299762 0x15a625d87168a9b)) (q (w 0x1c522bbc4e314bd 0x100400545798ab2 0x1c8444b857907fa 0x10d4220843b165a) (w 0x61e2f381868017 0x245a09ec60f0279 0x10cc0cb44358ad6 0x8be24c822e832f)))) (q (q (q (w 0x203a14fc3bf053d 0xb0c49243bf877e 0x16de2f586468b1b 0x26622fdc56515d5) (w 0x15945ae46098ace 0x5963d681648c1f 0x12ca03cc34f00f1 0x69c40244b38bce)) (q (w 0x2ae2f080aa8c2b 0xbb20bdc19502f5 0x175c2e487570662 0xa8e1518052832b) (w 0x14a152c2a500a5 0x72402942a7854e 0x71e0e380528393 0x14a14cc29900a5))) (q (q (w 0xac402942af855e 0xc5e18b80528563 0x14a18cc31900a5 0xa6c02942b38566) (w 0x84610880528537 0x14a03ac07500a5 0x734029407380e6 0xc5618a8052839b)) (q (w 0x14a0f5c1eb00a5 0x7bc02941ed83da 0x7d60fa805283df 0x14a0f9c1f300a5) (w 0x74402941cb8396 0x83e107805283a3 0x14a10ac21500a5 0x86402941f183e2)))))) (q (q (q (q (q (w 0x85e10b80528433 0x14a10fc21f00a5 0x8140ff40538436 0x806102820083ff) (w 0xc7a0ecc20503b1 0x814190421b840a 0x816102831c863f 0xf6a133c0ff04cd)) (q (w 0x2af218eca9b13e2 0x73c2994321899a 0x261c4b143318bca 0x7cc4b887330996) (w 0x21842f785490e4e 0x15d40db85530e6e 0x178c26085330e32 0x2c21d844107fe))) (q (q (w 0x2e20083fd0662 0x225c005855f0e31 0x14b412981d88017 0x7cc2a441d98a66) (w 0x17d42e08c2884a7 0x2c2bc43fd920a 0xc22005c8970e32 0x7fa1ffc5ed152a)) (q (w 0x17c412941ff84ee 0x9de1a78a2484a7 0xee40f98317060d 0xf9c0f583668803) (w 0xc5c08a83b9060e 0x17d43ae85408877 0xfbe18b83ee8883 0x30722a4c2810b71)))) (q (q (q (w 0x12ec221457995fe 0x143c235875b11fa 0x14a221c7631266 0x12ee159846b83e6) (w 0x186646387711615 0x18760f881fd11a1 0x18e615381cb00a5 0x1874585841d0c31)) (q (w 0x170437183888c33 0x6dc0e886370016 0x1d6402986711222 0x2a6c2fa82850eca) (w 0xc5c1c6833310f6 0x2394066830d0622 0xb242a28591119a 0x145456b8639046e))) (q (q (w 0x2a7443d43118be2 0x74402982850562 0xc4408a8b110ffa 0x1ef2142c8cd11ca) (w 0xc4602e80fb0146 0xac45ec81cb0431 0x21140054333862e 0x22ea10ac02f042a)) (q (w 0x170646c889912b6 0x2c342f8c58318a1 0x21ec10a85c10ffa 0x239414283110666) (w 0x231c585855f119a 0xc5c2394285915a 0xcce2f382f08623 0x20243b280211185))))) (q (q (q (q (w 0x3841a685f5004a 0x9630c82848043 0x1eec3ee80e117b9 0x3c40e94285869e) (w 0xfa2078c5d70b92 0x13c405841d38632 0xa9c14d82368163 0x170660d894c88e7)) (q (w 0x25aa10fc1f3043d 0x3cc25446198ca2 0x2dfc2ef840b8816 0x1024298461d8866) (w 0xa7448746378b02 0x30402480bc853b 0x88607a82208093 0xa3c16d80270389))) (q (q (w 0x1aa435c83470576 0x19260e482168c8f 0x196e0f88117060d 0x197606d82bd05b9) (w 0x3521f7c3bb07dd 0xe5c46d40d5826a 0x19be24c80ba826b 0x1a0628a81d11441)) (q (w 0xb2418381eb046d 0x225a354c83d1152 0x67c097813112ce 0x73c05746e38336) (w 0x1b961a38bac815f 0x17ea2f6c5ed0f9d 0x3bc00546eb889e 0x1c4e0398bce8e23)))) (q (q (q (w 0x16561ce85951531 0x22f4437814b1165 0x1c562a988a08297 0x2ac26047179166) (w 0x15fc5ed8515152e 0x11d44b940ab8bde 0x125c5fa84b68e43 0x17ac62c47278e42)) (q (w 0x315402a82008e67 0xac44f082ab0bda 0x8061dd83e9053e 0xdc43e381eb0b19) (w 0x1da422b82088557 0x18142c2854d0c4a 0xc5c10042098bc2 0x163620f860c8a9b))) (q (q (w 0x17b61dd83170cb5 0x13411b81c7035d 0x40c3de404d83da 0x2f2427083388c0b) (w 0x118c32289f48c4b 0x71c10c44638b3a 0x16940f583fe8e6f 0xa7e1c5829e87ff)) (q (w 0x1012019c03302f5 0xc6417482eb0bae 0x12da175c5df165e 0x3ec3b7438b88ee) (w 0x1ce60f78ad6880b 0x16ea292c525153d 0x14c23a1c583054e 0x2f242c08757839e))))))) (q (q (q (q (q (q (w 0x1db602682188ebb 0x6400b80130015 0x5e0e585f08027 0x17742c581cb0a5d) (w 0x162e0e682ee8033 0xc540f881171255 0x17c64bc8430822f 0xc723b8c0b7078d)) (q (w 0xbd400283970206 0x7143558744863b 0x1dce21a88d88e8b 0x2bea3c5cbaf18d9) (w 0x17542db83c70b5e 0x13fc198875703aa 0x16be2458c3c83ab 0x4a2dbc74512ad))) (q (q (w 0xc743fa4745813e 0xffc1b347a39196 0x14922a6c3bb0a9a 0x101c00984f509ba) (w 0x101e328881d0c32 0x1e637285fb00f1 0x17ec35581c507f9 0x19c41c38b3907e6)) (q (w 0x1d9437b875b11fa 0x16dc14743f38bea 0x38c1f983af0bfa 0x1b2414b849100f2) (w 0x5041ed82610c8e 0x19c41c387631266 0x1d9437b875b11fa 0xeba03cc34f0bea)))) (q (q (q (w 0xabc56e428f84c2 0x19142518012875f 0x4a1f9c59d0caa 0x207432882090c8a) (w 0x20c15280c08413 0x17541e740c18346 0xfca152c5e90e72 0xf3e32a859d1486)) (q (w 0x44c02d43fd8562 0x124620e81f500e6 0x39c26485350cfd 0x9c2fa87650dba) (w 0x11cc39b40e7818a 0x7cc1af83c51152 0x1ff21afc2c3062a 0xf1643d87bd063a))) (q (q (w 0x2652251c5db046d 0x314c16c42c5858a 0x233461281fe8993 0x204c124861a83ff) (w 0x13761a38af88493 0x30c410485a50ed1 0xd3c0ef45258bd6 0xe541c786710dba)) (q (w 0xb661c882d883bf 0x47a29ac34f040d 0x16de15c84170f16 0x8d22edc1130d35) (w 0x1364009423580da 0x20e440e86170bfb 0xe3c3f446198bd6 0x98462982d90e62))))) (q (q (q (q (w 0xe1c1ed8569113e 0x19c437b8005186a 0x24cc3ad88fd0eca 0x9861a785f50ec6) (w 0x1d40b9812f0015 0x2504270808500e6 0x135422146458566 0x1d8c499835514b2)) (q (w 0x2c04287128887 0x16da328c2d30026 0x16de1968653067e 0xcb42618b290d4d) (w 0x2c2c5b08387164a 0x1d9433886950dee 0x17d43ad88fd0ee6 0x7521c3cc170c32))) (q (q (w 0x1864585467f881a 0x293c02a84b68d37 0x1e2e0e780528e6f 0x106c25b80550096) (w 0xc742a987ee8097 0x1d9437b8b250f46 0x2c943d18c270bea 0x1562fa87650dee)) (q (w 0x22fa20dc1a30ca1 0x19464f680130eba 0x176c005867f117d 0x1f4407586510f47) (w 0x110c02a85eb0aa6 0x1f5a3e1c5f5000a 0x1f5c07587a30ca2 0x17d422180550f86)))) (q (q (q (w 0x305c00285eb0d36 0x1f2202ac717070e 0x107a328c859171e 0x286a016c47f005a) (w 0x8442841d183a2 0x86234dc0050f92 0x8dc0e5852f049e 0xc6c005885b059a)) (q (w 0x151420e85ab0c82 0x26cc07d81dd096e 0x17ac3b286dd121a 0xe3428a85e30d02) (w 0xe340ee82fa849f 0x12dc07d890d143e 0xb362f585a90832 0x22d442c831d0fe1))) (q (q (w 0x198c45642fb8dee 0xc7600288570fde 0x5122d4c6510f4d 0x12c420f81a1002a) (w 0x39c0c9401588fe 0x1b743d484c30886 0x1f2a073c7650ce2 0x5164f68a111886)) (q (w 0x35c1c6809b1325 0x16ae41d8a1e8963 0x264c1b6818f0025 0x2c19980f10bb2) (w 0x15f407589ed0e82 0x3042078c0f50bd6 0xd9c5004387870e 0x126c60b8b8f169a)))))) (q (q (q (q (q (w 0x1d0c2d986370b46 0x2c2c45f85830396 0x195415887170c32 0x19062f589c70456) (w 0x1e840a14387870e 0x50e4e3831906e2 0x73c0a180551821 0x1562f58387117e)) (q (w 0x1ff41cb860514f9 0xff430c886510f6 0x30d411d80e68287 0x1e9c3db85f50986) (w 0x156403c4387800a 0x18c40f088570c0b 0x1a9e2ac86a68ca3 0x2d8419687730fde))) (q (q (w 0x1bdc34a88fd11ce 0x30d43b2875b0476 0xe1c32885f50986 0xd3c1fe85390c32) (w 0x264a0a1c0550286 0x2a5c12781ef00de 0x17d443888cd0a2a 0x50c428886d0ab2)) (q (w 0x1fc2037c05507fa 0x216445d814b090e 0x1864318806f116a 0x1be02a8539000a) (w 0x50e0c984b116c1 0x11540a1895110d9 0x4c2c485b508ae 0x1dcc0738b8f028a)))) (q (q (q (w 0x1b7433888fd059a 0x17d43b2875b0dee 0x11cc1fe8539000a 0x226c30c88c70472) (w 0x17ac4918237002e 0x15403782a50b3a 0x248c11b8017101a 0x16742f5806f054a)) (q (w 0x7bc251406f80aa 0x39e46685151276 0x2b141128235114d 0xe5c3318a1907ea) (w 0x1b7437b81030146 0x22345fb85f50eca 0x17ac2f380e7007a 0x110c406414387fa))) (q (q (w 0x71c2fa80f10796 0x50c1528923046e 0x39c463889b007a 0x16741fe806f0bce) (w 0x18642f5800500aa 0x1be079895480ab 0x242073c65507dd 0x254c2d182c9149e)) (q (w 0x7ac4e940f19212 0x293a078c0f116f2 0x1e460841458b46 0x1c5c5948641182e) (w 0x78430c86311616 0x30220a5c05505ea 0x9401e86e9071a 0xff40f988cd0a8a))))) (q (q (q (q (w 0x18642f5814b0b3a 0x215425b414b80aa 0x162a127c5e70602 0x93c087800b01ee) (w 0x179c1618315022e 0x17ac02a814b189a 0x52e03a80ba80ab 0x1520efc1df0a69)) (q (w 0x152127c6191646 0xfbe3d782cd8abe 0x21b42fa81df0ec9 0x15416688a710ae) (w 0x1a544f1879083bf 0xddc3b287ef12da 0x215c3e885f50e66 0x19544e3822d059a))) (q (q (w 0xfbc5c7820503be 0x77e02a85eb049e 0x2cdc30584db1301 0x160c03d88930982) (w 0x178c28a8c2518c6 0x1543b3851316ca 0x1ebc5c787d114ce 0x93c02a81df059a)) (q (w 0xf4c399801483bf 0x182c2f589c7045a 0x192c2d189ef11ae 0x228200ac6550776) (w 0x77e0ef83ef859a 0x4c28a827f0945 0x140423f809d1792 0x179c2f584b7033e)))) (q (q (w 0x179c4bf82d284ff 0x1dc413f44878346 0x2c2be8113096e 0x17ac14881a3090e) (w 0x264a089c9ed01d6 0xcf41c68a6705da 0x44c3c88a3703c6 0xc7422187d101ea)) (w 0x14309821b10da 0x1bdc3d78b77114e 0x93c0ef85f50eca 0x89c055059a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,1148557009710751933),(5,9798992004),(6,19949194611137382822494212),(8,106115153993800),(9,14631420108),(10,1148539963723669663),(11,127008962355240),(12,1139536614974136360),(13,139103053660188),(15,153933305790469),(16,36573917050359472051167257),(17,1207024627612819469),(18,1135007722552393849),(21,515044718680813029445344657553),(22,69521425910060841983803551),(25,41709335863394957061346095107736240261),(28,59243416400319521383055493),(30,125357211459648),(32,2454434025279855001540276064034838),(33,4685909879624235917343),(35,21460868511588271607922692),(36,7674638256168252833927),(37,609135718522866743386611023912),(38,56221839806624734437081128),(40,122607224676495),(41,792724804889280552),(42,140202631700520),(43,9076694405056833142919),(45,59847953106111429574983815),(48,122113314269300151913193513),(51,1261037035473543173),(55,125908846616709),(57,79723788034088),(58,79723788017704),(60,171523084570021160452959997526519249698841),(61,1099008066954502340),(62,67),(68,1010191112170186327141122588703),(69,11363464595622852960301),(70,108313439240333),(71,28412044404934394966654998),(72,855784546461073558),(74,2576175541247500678888233892323345),(75,14462598659850004193286),(77,138003474841748),(80,572023679639846943),(81,66522131382280),(82,348491185552484633425430619630891932508338),(83,1396149973036736519),(85,139103724937268),(86,139652943683742),(87,8449437548705657290792),(88,38386973855481679487164441),(91,69520577224711166858862737),(92,7564011834922329342097),(96,62870525909568882736169000),(98,51509735024642892240254338878251638803),(102,127008962437172),(103,8080498149338322731155),(104,6936696433976968110220),(105,139103657533561),(106,842259452048605331),(110,4685909879623765975069),(114,324018750575533299625196843059971100861293675057135622),(115,9408708772937080242216),(117,87421711704116),(119,10000425012),(120,5172583968451972881570804331102248),(122,10537312308),(123,10000310324),(124,85771907293237),(133,100615985537171),(136,1108012515818987670),(137,9408839382274478645345),(139,100614374064168),(140,2150098843603716459575852614696964),(141,16624574865259053319356424),(144,10330505474288394600455),(148,11437274089914821238809),(150,1441187618913361937),(154,2398346975800010727444),(156,27807507699143586152136724),(157,986386185600532627),(158,120960977428639),(159,991299),(160,66524816048176),(161,5172586424986507909561674749083688),(162,1148549312055664807),(163,477897147109524877472645136524),(165,62870636526974683537514536),(167,140202699489400),(169,9408965508355497320607),(170,123624471543818438381576233),(172,10478448742390829391884),(174,67102393467518591308046478),(176,4685909887870908629023),(177,139103590424753),(178,58337644381824382372290701),(179,314466089824141939459288670228),(180,11437260579116945760281),(181,15503843494),(184,4686035996357056512053),(187,37782510824075525559132180),(189,5091471663012079701385450131456140),(191,14020088513050138124341),(194,2398355985748178911254),(195,103365100068916),(196,17614096554156082120614521895129235460),(198,1585320400450560031),(199,61964495758257750625460372),(200,7674683292164526555269),(201,11363757335096324431892),(202,1130504673217904692),(203,127008962724045),(204,7708107968795214563182757821292597),(206,1720444883153936415),(215,828759099466383400),(216,218259904036963),(217,139101979811997),(218,120959433678900),(221,11363433067675876794373),(222,1265580220942393389),(224,11363649242107861958661),(225,421967749321867146498696024031951474458663),(226,10773348923201055662084),(227,95118829191208),(228,95118829854760),(229,125905692565544),(230,90718635196456),(231,125905154768936),(232,8449315930624192716840),(233,77378373754336014173110312),(234,9408870909669349425192),(235,125905155432500),(236,73752924623199415415775273),(237,562985691509088278),(239,140202631700533),(240,876598),(243,3800358072196891090951),(244,10847144907794660253702),(245,100617059360808),(246,96218475716648),(247,127005338427432),(248,100616522227752),(249,127005875298344),(250,127004801294376),(251,860288142531305496),(252,127008761110663),(253,1108012517094187143),(255,9408879935012694573097),(256,633902378211949151653123784887),(258,101717039816745),(259,130868618329269356340879401),(260,1148557009711120436),(261,9408663734191356371094),(262,732878941331265312973060743176),(263,101716034101288),(264,101716705206312),(265,2398346975799809400854),(266,6752256019234743697448),(267,6789194543930004275240),(268,828759099600830504),(269,105565532897321),(270,828753601908244520),(271,8523224525002375233576),(272,869295894159401012),(273,1040455767797047369),(276,1806001728584532012),(279,923344037020311688),(281,262474118076930293647676858374),(282,1480779323962796200058800211902473),(283,12483674284),(290,4685720721840870203412),(291,67102504287595721525436558),(292,14020088513051010760749),(293,1585320401457192977),(294,139102986444973),(296,15237582629110666403887),(297,1040455772025577512),(299,96725429056282854917644313),(300,130302598029444),(304,3691789774700414649783159328612405),(305,14093884498192558989367),(307,2150187975286545047489691332583443),(308,1052364497245899770231578312751),(309,435607955214782188190436114303638191620102),(310,9408623198495705374772),(312,51510100117918976274520047852777078806),(313,140753327480999),(314,12819341489),(315,4686035995257544826933),(317,38386863053418398359134228),(320,131402243891334),(322,47152719191456658305228822),(323,1441221704109383721),(324,14610298719827592028177),(327,311992928758686608703602655262),(332,106114751782952),(333,11879702568),(334,4462645154196284682130860201312391),(335,77078319028741654399123509),(336,12483698833),(337,106114751766568),(338,9408879931163329945640),(339,11879686184),(340,77378373754334915199230097),(341,9076667382909312073768),(343,106114751537192),(344,12953460776),(345,11879456808),(351,55011954666224288915193953),(352,28412155085388391460806675),(353,12282388532),(354,9076897086833690107956),(355,12013690932),(359,9002857885867223064628),(360,11363464594522804396052),(361,9002938936915211198597),(362,10330505473189151449105),(363,38388006895662307666550809),(364,3925101313739088668212658934145149051496398879),(369,3579091728798478155793),(370,609133602016585613774564827144),(371,1040432681274720391),(372,846777896022474804),(373,9445872482558893522984),(375,9002839868169239298100),(376,9002857882567748780084),(377,1139516820946157620),(379,1176501089039917271056484411686916),(381,130872935299761706459734041),(382,34897276695311305196193266727460377066783145050156),(384,609140250887782074881311670324),(386,14351864157159685283844),(387,855785096552431766),(391,3579082725447514112020),(392,869295344537632808),(393,4685968444013859799102),(394,101717106917416),(395,106115288719400),(396,106115287646248),(397,105565532897333),(398,623976791754340245302686523417),(399,105565531840553),(400,1585335794821455903),(402,71947041444919404058380947140167041046),(403,66497856833787026402918545),(404,2398324456700885835801),(405,130870721258093759498174490),(406,10330721647072387473413),(407,9298023808193461977243),(408,1031448572635545640),(409,846774597487591476),(410,9335160513814328991922),(411,11437553313092724842521),(412,125908846936212),(413,619027450555939875047811031189),(420,1711436584052023325),(424,14905446628856040898589),(427,14905446626656480772125),(431,1148544910853832744),(433,307041168527758110209454997532),(434,106115557187636),(435,106115557081245),(437,9002853371271070253108),(438,140203236540623),(439,139100905914525),(440,106115557072948),(441,106115556941876),(442,4259921471595942850919671708045275787168170028),(446,1031427681042202664),(447,1148557006153965620),(448,139100905775156),(450,7084401006900166230069),(451,31905163606907429144669615042066710552),(452,100615649919123),(453,1108000421191401622),(465,1884184),(470,3726571094802541256709),(471,58337681405931762861875240),(473,106115691282591),(474,140200686117036),(475,38386973864497126689980463),(479,1148555360443310255),(481,105015642783903),(482,792357794553540458796880314423),(483,140200551743647),(484,17047003262),(485,125354795540508),(487,140203236270256),(488,140754468184116),(489,122059079737503),(490,1144019320927789214),(492,114859759342613973703311405),(497,314466089897960452498001223702),(501,1139516820946157727),(502,9408708775685859410080),(503,140202631700576),(505,140203236360385),(506,1441187618577842207),(507,71282427402458384919758670520064876564),(510,140203236270120),(511,77380661150598955605024808),(512,8523265057397880832040),(514,5571186955378340601876),(515,140204712583325),(517,1098999269116059781),(519,125358017388676),(522,1468216364308684806),(523,11437445232199360462895),(525,4949447747414309689468995805257768),(527,126457663250566),(528,1153060609606852828),(532,28412155085398837223964697),(533,11806488200064943972400),(535,9224471042172615352503),(536,15053020595190753755202),(538,1711473419906539573),(539,38387896201690913341390870),(540,114859316629765052390809620),(541,58337423097458341394489384),(543,122113314174702019414540329),(544,314474553374939047715043549237),(547,47756997386119757592469512),(548,3925075450783760369066426662858031348259635206),(552,9445881522746316783736),(553,1139516820946346144),(556,140203236516006),(557,1139535514053419196),(558,14499438108649850052614),(560,1148557006959288372),(561,77380661429847972568899708),(562,2576128490155799620174094440783916),(563,8117504253867792375965),(565,8523220017553651859496),(566,1720444885033164879),(568,3456759802610970293228846808983953707041439748),(569,12483698728),(573,62569032400989367489888392),(575,15436669071),(577,4685909887870237401113),(578,14647043593583743614985),(582,983009018693486863787871092757),(584,1040418934828884008),(586,262470492148165809933201719312),(590,219908366032914),(599,1148555359906488510),(601,7342650915933889019956),(605,8523220010955307024424),(607,4612235510913610252317),(608,1062975421309206734),(609,4612230989720119058468),(610,1004404982089474194),(611,119996218102232281298157586),(612,58488567378209362339718681320772435999),(622,1711436584052023349),(626,9335047910077265846336),(633,4686017983607143129113),(636,114859316620756203868667949),(641,66522131382292),(642,139100570230836),(643,114860939934234693262360653),(651,140203236270257),(653,4686035980413466746902),(655,4685765761687045447700),(658,140204712960052),(660,38387896201690914952224790),(664,129757741613220),(667,130857387319462),(672,7707630123941009700147670532235317),(675,130857387475110),(676,9445669811229411106950),(677,4464566959640202780692),(678,5192928282312287450340190955216936),(689,14093884496543895789647),(692,1711436584387829820),(694,14905541226988472623148),(695,96725429056286703745384493),(696,933445177480538992479193014303),(697,1033125766064871882756),(699,139101375537300),(700,7748194942241065057763209997778960),(701,1639370194458083372),(702,1108012516825620615),(710,9408875427565782876294),(711,633901773675207332047424520352),(714,14093884498193162969135),(716,1648378493358686254),(717,139103590695076),(719,9335115464621499588753),(724,6715317473099743936565),(725,983018085378830016879719030788),(726,1144045712428351662),(727,12986944727638216351775),(728,1139540462862344349),(731,29233489781398232091543330195542810466743161659412),(734,12101960372664677203976),(735,115465919361872275654205518),(736,9335083946570597466176),(737,1950092727203307558),(738,1878068121400131634),(739,1153060609405583580),(741,1062963875161890992),(745,76473561164703735578198173),(749,1108007568016662663),(752,16980549684),(754,16443547700),(755,2007092),(758,1148524020133584936),(760,2150158270771006118245676865724462),(765,4021840609816753848364),(766,139103053660364),(769,1139532215585316888),(770,171523084570021159545380189100009310191641),(772,33551455035463848864268334),(774,140202632331414),(775,32946918338680239438708780),(776,76776087812561766127648923),(778,544751954929949145337651363976),(779,1148557009710989532),(780,17114833118),(782,1139523416203763832),(786,8449590683741197672596),(789,1153060608667254972),(791,3383607),(793,1261048029516054545),(794,115465919361883271307444302),(795,15369609380),(796,1031419433564831784),(802,61963351929511994608197672),(803,7971749583082149293950498632990760),(804,55617081735400891926749224),(805,1153061708313116862),(806,1144045712428294318),(807,5172492350612421461391375919718549),(809,1387141674270367764),(813,855785096552177704),(814,1387137824704372755),(815,1769950938648330244),(816,1787965337157812228),(817,309521583738395428196966457369),(818,1751958533056086060),(819,1823994134176776196),(820,1842008532686258180),(821,933445177628094913627862581301),(822,15385147558008749203476),(823,7563957783479456989320),(824,3547445),(825,100617327853740),(826,14315015698960621871108),(828,983009018693486863787871059973),(829,3481873),(830,3547409),(831,9408870889326639480872),(832,127008962027560),(834,3252503),(835,19949268407121976427069444),(836,10293760624173689438274),(839,3449113),(841,3514649),(842,3547417),(844,66526963810396),(845,475423986966307636018745352217),(846,3514653),(847,3547421),(848,9445602264933595324561),(849,3514655),(850,3547423),(851,20106723552423732759506753513586991108),(852,9408668240540165390376),(853,3252517),(854,4686022490505305563183),(855,14020097521897922011165),(857,3252519),(858,252559716987521837668862312452),(859,3547433),(860,1769972931565568044),(861,14352044320389790793794),(862,1783483730447679532),(863,1153047412648550576),(864,1819512527466643500),(865,3088693),(866,14794766178158820032578),(869,1396149423549374502),(870,4611978786491718869030),(871,1391681012522254396),(873,15385147558008279416877),(874,38388006895661207953580057),(876,14905446628856175190060),(878,3547447),(879,14942340130748496445506),(881,4503165401215313196312055503683704),(882,1387177408666705940),(883,3187007),(884,1148548762098712766),(885,4021840619162602684460),(886,1002816059322052934992117514246),(891,3547457),(892,3252551),(893,4686035998008270037021),(894,3252585),(896,3449161),(897,3481929),(898,3514697),(900,218259098591250),(901,8523251547150365327510),(902,14610298737421724516418),(903,3318109),(904,81922609938484),(905,53198639737299335484858408),(906,8121016416),(907,15436030048),(908,80273342496840),(909,9076653869361651695668),(911,307041169708493860410606764060),(912,1153051260872089776),(914,311992929939422357805041467422),(915,77380329316383855605891217),(920,262470492037476332793191841836),(921,140200685854877),(923,9076834034239011086471),(924,1108012517094187048),(925,17047519358),(926,2398355985746165415956),(927,3449191),(928,103915527053364),(929,1153047412648288296),(930,981896879624298639),(932,210015244607582),(934,14093884496544365289527),(935,11437553318590417379350),(936,4686035998005518393373),(937,1860053722890649650),(938,4422080338314117699579800034803847),(939,1062975419294580776),(942,8449590683741196812328),(943,139101174472878),(947,15301812265),(948,139100905914420),(949,119860593524856),(950,56221839806623085169639464),(951,2213848007114865426452),(954,15790975927630359339028),(956,9076626847213594787892),(957,1585336894333091871),(965,8449401510561984184360),(967,1261021641102753799),(978,84634842762101855451463685),(982,869299744127836317),(988,1139544860908855470),(995,106115557081140),(998,1153060606787821713),(1002,9408965511654300639284),(1005,11363649248705133256724),(1011,1585336894332993567),(1024,74356059178275094828253334),(1025,1135033558257049673),(1027,125352446525513),(1028,66522131365896),(1029,1261037034668236808),(1030,15301812320),(1032,219908701577234),(1034,124809335308436),(1035,314470321470415540720478142508),(1037,14905446628855839596585),(1038,17114833103),(1042,19949194611138482535448580),(1048,4686036011199792324653),(1052,17114833101),(1053,14647012062339038109700),(1054,9408668240540568223894),(1055,8191178622027521302673),(1056,12987079838376689000521),(1057,140202632290476),(1058,101167352037523),(1059,8412706192894408761396),(1060,2150158270771006118240176891420676),(1065,9445872513898734166068),(1066,109411407282228),(1072,140203236565190),(1077,66524816064572),(1083,9408695262138332397718),(1092,139653278580857),(1094,125354929758238),(1095,1261030437329993745),(1096,9334903781686459678748),(1099,80273342496888),(1101,125356540370998),(1108,140200551833772),(1115,762648444787333532176175505428),(1119,15436906617),(1123,138553766936697),(1131,9445881521098123124919),(1135,11806335077677747380245),(1139,1441187618913443871),(1140,76473782525577637195653173),(1141,29319919527911915526496276),(1142,125906430500916),(1143,103366442246196),(1145,1720444885033271358),(1146,14093884498192760234015),(1147,1000348642941646050462498267156),(1148,1265545583842869270),(1149,2287643992258225815572),(1150,3416445),(1151,4612235510914550038588),(1152,37783433354953239219109968),(1153,4612235516962065334364),(1155,8032705751221024314995693410861085),(1157,120959433605172),(1158,1396149973036736534),(1160,3383679),(1161,11363757328498918924313),(1162,981885336094474395),(1164,11437553313092724899871),(1165,1031425481684066356),(1166,172884214037714819640258312562248000135212),(1167,11363757329598631878681),(1168,4685968444013859700798),(1169,9408947493956987871391),(1171,8818115691462561349724),(1172,210562987049040),(1174,1400655222267109407),(1176,8053907557),(1177,3514721),(1178,4612122911576070422557),(1179,139101375537204),(1180,4611978786491584626724),(1181,127008962355252),(1183,37783470248423791700189209),(1184,7563957791726800871560),(1185,2398346974700297912356),(1186,127005874356265),(1187,1585320401322975249),(1188,1387138925356941332),(1189,7748667831708851914846762539794462),(1191,1153060608666992819),(1192,8523377660035162775616),(1194,125908846542981),(1196,4516380041379105864276142906669658923491246124),(1197,38387859362265205253349407),(1198,140753327743152),(1199,15385147560757058314260),(1200,125357547167876),(1201,544965795038658580),(1202,9408695262688423854230),(1204,3416373),(1207,7674624745370176069774),(1208,572025880273846364),(1210,231979223061511774609214882860209876081912074664460292),(1211,135249997324359),(1212,15089914069593136472110),(1213,1035947775090065607),(1214,1720444883154198590),(1220,1108016365720846471),(1221,1585335794821365789),(1222,9445602263833815277713),(1223,4685765761687045423142),(1224,4686035995257544884284),(1225,1148555359436914878),(1229,1441221704109391903),(1231,2150158270771006149771421596925961),(1232,38387896201690914952200230),(1236,4612235510914415722556),(1237,1387141674270367780),(1238,139102919057565),(1239,1441221704109449264),(1242,14020966716625669070893),(1243,4686022487208448499743),(1244,479138343962291101425352960164701283926060),(1245,77078319199902630703136940),(1246,9076897086833690108087),(1248,11437553318590417379366),(1249,9335160520960953245874),(1250,1711437685778513980),(1251,1148553159809441964),(1252,194068164886588),(1253,3579091739246523301948),(1254,4612235510912603635741),(1255,2398355985748044693524),(1258,4612235516959917588540),(1259,1441221704109490207),(1261,125352379228201),(1263,77077212197062438848536726),(1264,12953534641),(1267,1711437685778645084),(1268,235859270705246),(1269,1261048030455603207),(1270,140202430685341),(1273,1040423327975784488),(1277,108314177495172),(1278,2531609),(1281,15237582613718174720022),(1283,3579082721599223398417),(1284,3579082725447514095624),(1286,1139548709937668268),(1287,2287643984011888607240),(1290,1261038134985170951),(1291,22065294554938933353062422),(1296,125909249327237),(1297,1261048030589820950),(1300,1261037034399662085),(1302,8117414157133750182035),(1304,29319845655362830996938769),(1307,1441187618913329169),(1308,8080520668986331078804),(1309,20771337592410081520240230993746149422),(1310,1108019663919866011),(1311,2535563670948496279326200072478766),(1312,1441220604597764125),(1313,140753461944496),(1314,53175367506875337320618076055888175129),(1315,7674633752569565028488),(1316,1144019871287582878),(1317,100615448461432),(1318,79167588868105),(1320,1387199398966370354),(1322,428359293447726618612752400430),(1324,1585335794821480477),(1325,67102135271650004401569934),(1326,69822476638222597294907537),(1331,15436029993),(1333,983009018693486864887382728724),(1334,3456759802610970293228846919682433648594984981),(1335,1387212592636117012),(1340,1035927981531652233),(1341,2150098845719631791801134525636612),(1344,767611684168060962188527058950),(1346,1135012671898640540),(1349,4685968442362645954608),(1350,9445872512251077689532),(1352,15385147558008749203492),(1353,74357719574401158568935526),(1355,15504023759),(1356,1720444885033402430),(1357,66524816064560),(1360,38388006895662306190114838),(1361,1261021641035620359),(1362,76472675441731484377055377),(1363,119697677108564913964982318),(1364,106115691372716),(1365,1153060608666992797),(1367,115461123573245365132935230),(1370,1261037034668236822),(1375,14647012049144898576388),(1376,1153061707239112879),(1377,4686035998008270356542),(1378,1396149973036507155),(1380,1585336894333083677),(1382,9445881522746182582392),(1385,1261038134314082312),(1386,633901773675207332047424323743),(1387,1108012517094187174),(1388,9335115465172194959549),(1391,122609238007928),(1392,14094443002825301549118),(1393,14094708658021262041135),(1396,869283249304879120),(1398,869295895434641567),(1400,855784546461073567),(1402,208915598762076),(1403,139101174227101),(1406,87421308928120),(1408,1720444882952527919),(1410,4095636594410358423596),(1412,76473561092631299206938781),(1413,138553901154425),(1414,8523220015354763010198),(1417,1396146124343336982),(1420,1035927977974112310),(1422,1031446924040380575),(1424,1135029710100594718),(1426,126456051998774),(1428,15436030053),(1429,139104663568484),(1431,139101174472756),(1432,14094897809210108289103),(1433,1441221708136063035),(1434,2213847999418284015624),(1435,108312969494662),(1436,1441220604597854239),(1437,10551758312384208519190),(1438,1153060606586519697),(1439,1441220604597739537),(1440,134155183751237),(1441,1035913684322951196),(1442,140203236311206),(1443,9445872510600199127197),(1445,8523224525002106986646),(1446,126454307168284),(1447,14093884496543492988990),(1448,1441187618040832017),(1449,1720444884026351671),(1450,11437229051169768464409),(1451,7637744768021773295756),(1452,127007485845649),(1453,2150098845719558045365482201071620),(1456,1441220604597878837),(1457,433311053604868139712348897324),(1459,194065480204296),(1461,127008761110703),(1463,1261048029516038161),(1464,77378373745326616365891759),(1466,15301804073),(1467,1867817),(1468,1130507972356915350),(1469,1153060608063275196),(1472,122113314269300151913250860),(1474,139103053660280),(1475,9445602264933595340945),(1476,1153060608667033757),(1477,47192097015762101986888562523697815572),(1478,5192923323297210287020669779755153),(1479,4612231007312170688537),(1480,5131999333438996736522878270488721),(1483,3539065),(1484,4686035998008135876639),(1485,8117414157133615865989),(1488,122408425186410819356295234),(1489,119688342092277903713206338),(1490,626473226745166383067178696836),(1491,122604002803742),(1493,125358352932996),(1495,11807303351597028188180),(1497,29319919473868719998050326),(1498,3579091732646768836616),(1500,37782510824071675792039961),(1501,1711436585126076507),(1503,15436906723),(1504,1720444885033402462),(1508,125908712800453),(1513,10367430497531830239240),(1514,1139548160517439645),(1515,11437553313092724973609),(1517,139103724937380),(1518,2213857015963387609108),(1520,8053907497),(1521,1153060609606557853),(1524,5152323844186031364923433679986828),(1525,1099004218328096973),(1526,79172890468361),(1529,30527775260712291088408584),(1531,15301812248),(1532,421971238626555051005072979392653101989910),(1533,67102725648525156399890567),(1534,62871669679760696973426833),(1535,1585320400316342301),(1537,633901773675256871642519543889),(1538,14093884489946221633567),(1539,1365185175439622160390),(1543,15089733919008555704326),(1544,126456723087424),(1545,139653412798585),(1547,15436029976),(1548,2150098845719558013830939430526982),(1549,141304223694912),(1550,32038674262801896899411984),(1551,125352379473993),(1552,1720444882952609847),(1553,77380034087409485585186990),(1558,4686035998006323879967),(1559,855785096552194183),(1561,1108007568016588943),(1563,17614238560735380225243086713983975468),(1564,77380661330763831890329734),(1565,126457864577158),(1567,2576128492272046993798201755557932),(1568,119996218102232283311448084),(1570,1148518522240155807),(1571,1139548160517324957),(1577,1585335794821341257),(1578,74356059178275094559817878),(1579,8227810873904600940604),(1581,67103463518288104782012558),(1583,1441221704109490231),(1586,1585320401457242185),(1587,9335178530961013309619),(1590,3456759802610970293228846808983953707041480708),(1592,21103644608692608973194863281422131204),(1593,572025880273715260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c4e3893b14cd 0x77c02a85eb16ee 0x1544a28a668227 0x1561f781df0226) (w 0x13d400988390f79 0x2192089c05509f6 0x13ec27a80131072 0x23641e241df80aa)) (q (w 0x13d400984ff1072 0x17d43b286f709f6 0x8ba0f1c05503be 0x2ad405187df00ba) (w 0x2c8412581030f36 0x24cc0f188391176 0x17d43b287630d2a 0x139c318811303be))) (q (q (w 0x15427d84f50026 0x13d441c80128227 0xce20efc05509f6 0x7cc22c41e39792) (w 0x15408981df1006 0x77c3ae88c68227 0x15427d84f50026 0x65c59241138226)) (q (w 0x154c1c341df9136 0x8be08987a90f62 0x93e17d8c6504c1 0x63428189eb0311) (w 0x40c5aa832d0642 0x10d412787eb10de 0x1b7434a88fd1266 0x17d43b2875b0ec6)))) (q (q (q (w 0x139c0ef82b9045e 0x13d4009844509fe 0x14089805509f6 0x6241fe8b188313) (w 0x1242a480bc83bf 0x126404281a90093 0x1954158824b0f0a 0x142c26a879c817b)) (q (w 0x13d400980bd09ce 0x24cc27384fb09fe 0x44c02a85f50ec6 0x108c28640bd8312) (w 0x1d8c49981030146 0x21402440a38bea 0x126432a82b115d2 0x92c05187c10f12))) (q (q (w 0x17d45c787631266 0xff40ef8717017a 0x4c27f84e70312 0x44c02a84fb09ea) (w 0x305c0cb8bf68093 0x15427d84f50026 0x36c0808448817b 0x30420c4c1250246)) (q (w 0x18c405e860512a2 0x44c02a84fb09ea 0x77e02482f503c2 0x1c5c2ac81971161) (w 0x13ec27a801303be 0x2e3c5a141df80aa 0x1c5c1ff8367182e 0xac41fe865507d2))))) (q (q (q (q (w 0x1240ef83170776 0x50c45f40498226 0x4c3ae84ff1136 0x1402a84fb09ea) (w 0x44e02481130287 0x43c0ca80f70015 0x190c31e871b07fe 0x45c1af8bbf0faa)) (q (w 0x17ac3ae8113062a 0x15427d84f50026 0x157c024c0490bce 0x299c0cb87668227) (w 0x13ec27a8013032b 0x118c58541df80aa 0x8be32a805509f6 0x93e4538b2900f1))) (q (q (w 0x198c12781f31689 0x12ac41c88ad063a 0x13ec27a801309fe 0x1543188ba7017a) (w 0x21b408988a710fe 0x2052127c1df0226 0x115c1f685d90c9e 0x1f441b384c10396)) (q (w 0x2f242c086370d7e 0x290c45f8b8f0b4a 0x195415883fd045e 0x13ec27a80131072) (w 0x93c05e811300aa 0xd7c45f41df83be 0x13fc41c875d063a 0x77c27d84f50026)))) (q (q (q (w 0x44c4538055017a 0x22b40088142817b 0x4c05e886d08c2 0x44c0ef84fb09ea) (w 0x13d4009819500aa 0x44c450805509f6 0x2f61dc865a80ab 0x44e59980950af1)) (q (w 0x68c4a08745017d 0x50e24b8012817f 0x6561598941017e 0x15ac2b3874d03c1) (w 0x8be08a879e83bf 0x174a127c1eb0ebd 0x17742bf82618032 0x13f452d427f89ca))) (q (q (w 0x45424b809f12de 0x55421842918346 0x1cc20aac4e9091e 0x2d6a166c817180a) (w 0x2f5c1cc8207014e 0xf1c37142078dba 0x2eba176c07f0106 0x65218ec6f70ce2)) (q (w 0xd7e02e81958346 0xe1e5b781250f1a 0x2a2c3c1825f0b85 0xe6427685970c76) (w 0x15fc28a8260878b 0x4941af879884c3 0x164c490435f96de 0x319a1f7c4ed0916)))))) (q (q (q (q (q (w 0x1a3c3c743ff8bae 0x1cf415e86f30212 0x62084c9cf07b6 0x15fc31685d30baa) (w 0xdbe1b788c51656 0x422221c8f9023d 0x10c0f083ef0d12 0x169c5f580128893)) (q (w 0x115e2dd85b30baa 0x17ac30b8839029d 0xbde07182f688b3 0x1c8c28689791391) (w 0x135c276848b078a 0xbda1e2c3990e3e 0x92c1a5833f04be 0x1fec1ed83dd06be))) (q (q (w 0x41437b86951266 0x1e0c3c0842901fe 0x25f425e85291342 0x22ac25c84e90bfe) (w 0x2c3217bc3990572 0x1fec2b681150472 0x10a646a804307b6 0xd2c4bc856d076d)) (q (w 0x30721dbc1f30852 0xf74125834b067e 0x1e0437b893307b6 0x10a6274897d0f06) (w 0x42c15982910835 0x11861328b048837 0x584490834b067e 0x1fec278839f0086)))) (q (q (q (w 0x252c4bc856e88c7 0x164c1cf839d0ada 0x1cd433886f707de 0x13b428687291222) (w 0xedc46744878916 0x1b9c39a86f7090e 0x1c74391870f0a1a 0x135c43184ed0916)) (q (w 0x225446a83c50e3e 0x13c408183e2876f 0x1bcc3808424878b 0xe644c783db0a7a) (w 0x14b401b8afc87c7 0x173c2ea84b70b36 0x25ec5f683e311d2 0xa6c2d385b5092e))) (q (q (w 0x1544462836f0afe 0x116447187bb119e 0x1dac56f82b91156 0x77417243e3935a) (w 0x10640b585ef17da 0x2b7c3b583e316b2 0xe641e287fb135a 0xb963dd845911c6)) (q (w 0x10c4db85f711d1 0x169c23a85b4878b 0x45456f876b096e 0xa6c1e287fb135a) (w 0x1544462836f0afe 0xf162f9845911c6 0x5ac3b589ad08c5 0x218c1e288cf03e6))))) (q (q (q (q (w 0x1114226848f05ca 0x116445588e3084e 0xf12172c4cb0bbe 0x176424984c10866) (w 0x1fec20d8af10f32 0x7ac214838d073e 0x23141b7857f04ba 0x22ac47188d50aa2)) (q (w 0x2de21b7c4b908b2 0x10c4748a0d1492 0xf1647183d702fa 0x8ac11185d5188d) (w 0x1fec0858b0d0016 0x65c52588c5078a 0x5ac3b585850c3a 0x218c1b788cf03e6))) (q (q (w 0xb941db84b905ee 0x132c22c88e31156 0x1eec2ef81490c26 0x317c1fb86f485cb) (w 0x8dc0f5809085ef 0x68411c8915147a 0x2efc224838d0ada 0x4542f980e1069a)) (q (w 0x1f7406e87fb10c6 0x11a436f843d119e 0x296a1b7c8d5112a 0xede15982a7035a) (w 0x11f41b7857f0b69 0x11fc455841f1876 0x3743fd886307a6 0x6b4016436f8fba)))) (q (q (q (w 0x117c22480bb071a 0x22541eb8bab081e 0x22ac06e87fb069a 0x11fc46787dd01c2) (w 0x4f41c2862c835b 0x15fc0f186390c0e 0x7c402784a9035a 0xdbc00780f90bb6)) (q (w 0x4542f9847f076e 0x38417b886307a6 0x22541a683d71156 0x238c06e87fb11aa) (w 0x42207cc7dd08b2 0x2e845d1856d0d0a 0x1a543388a448213 0x176457841ad8dee))) (q (q (w 0x233c1c681f304a6 0xc2a129c55104f6 0x17641e18af1041e 0x231431b84c10396) (w 0x13dc27e858504a6 0x22ac2738adf0956 0xbf2107c1150be6 0x9ec39a8783073a)) (q (w 0x2c3411c8109035a 0x45410780f903e6 0x22ac17b88630be6 0x225446a87bb01c2) (w 0x238c06e87fb069a 0x133c2ef87dd08b2 0xb9426587dd09a6 0x426081821281f3))))))) (q (q (q (q (q (q (w 0x64e0c989fd06bd 0x307a107c5e3183d 0x1c34234821383c6 0x36c06b80e30cc2) (w 0x4243fd89ed0326 0x235443182b903ce 0x1334268834f112a 0x1eec45588cf0fba)) (q (w 0x132c07c88e109aa 0x119c4f486f48213 0x94e1c688a916c2 0x233a107c20f1155) (w 0x13ec27a88ab0426 0x4940c6899e8427 0x1b4407e86931266 0x21dc15b82db0ede))) (q (q (w 0x3b4129889703e2 0x102c10980d7094a 0x139c0a784ad041e 0x23841a7889511aa) (w 0x83e3fd88ab119e 0x2afa109c48d0e79 0x1c3410980fd0cf2 0x1bd43478933031a)) (q (w 0x84e1a78b610de6 0x1634078846914a9 0x255460f42538c1a 0x9ee45588cf01e6) (w 0x1cd4029867114a1 0x8e415382b705b2 0x164078804f00ae 0x9ec525860d04a6)))) (q (q (q (w 0x84c1c6839b0722 0x225446a87fb041e 0x1f7426684d1069e 0x13543dd88ab0bd6) (w 0x42426580f911c2 0x54c0a28c4480af 0x3c627f85c90b9a 0x1c9401d84690b19)) (q (w 0x28a412580db0d0e 0x1a54397835f0c66 0x100c21287070e06 0x2fb424980f10952) (w 0x67c0ae81a30f32 0x4541e9841108fe 0x5f44f684ff079a 0x22ac471889511aa))) (q (q (w 0x1344084805705ea 0x238c3dd87dd099a 0x132c07c88e109aa 0x1ba425a809080af) (w 0x7cc5a285450a6e 0x84c1c6839710c6 0x22ac2f5889511aa 0x77436640f18b3a)) (q (w 0xae449c81b70432 0x100c5e981228213 0x20ec242848b0826 0x1af439886670136) (w 0xe541c786d91326 0x35c06d8109071a 0xc6c15c8193075a 0x225446a83d710c6))))) (q (q (q (q (w 0x82a04dc9ed11c2 0x26c0f981150a6e 0x8dc11c8017118a 0x13fc49182a508e6) (w 0x15c2ce80f10ff6 0x238c2f587bb1156 0x1f7426684d10996 0x15e07c88e109aa)) (q (w 0x146c1f780e31091 0x26e1a783990a3e 0x7ac10885ad1485 0x3c62f980910616) (w 0x2ed446280d703c5 0x1e645f684930aa2 0xe3407885cd0836 0x2b7c27e84f702e2))) (q (q (w 0x233c455863109ce 0x30b43fd81150f76 0x8e42a8860e81e3 0xe341e183ef13aa) (w 0x107a084c5f9069e 0x15d433087210076 0x275407180db0e1a 0x17e41a7844907de)) (q (w 0x193461141458136 0x54e239809103d6 0x24443978b3f06e9 0x1c1c37f87030dee) (w 0x17342548403084a 0x5141c9839d02a6 0x11cc3cc8bed0926 0x57409881330346)))) (q (q (q (w 0x11fc08481a1033e 0x45407884b70822 0x1eec04d88630be6 0x18c444a88d5119e) (w 0x22ac61687fb0bf2 0x5c40718c708137 0xd3c1cc851f0a36 0x35c2e684a881e3)) (q (w 0x2fb41c68bb50122 0x122422a84991242 0x162452185bb0b22 0x42608a84e715be) (w 0x1bcc38085210849 0x2bc41c68b6113aa 0x12a43cc85cd0926 0x11ac02e803100ea))) (q (q (w 0x104444b80f30392 0x231408484b70afa 0x4545868017054e 0x3c443181f30216) (w 0x22ac04d85ef0f76 0x17e41a7889511aa 0x1964018cc2d0ff6 0xf5c26580570c62)) (q (w 0x13543ee84cd09a2 0x20ea02bc0f911c2 0xb24185409b875a 0x29ea07cc3c3046e) (w 0x13bc34a8bb300ce 0xb6439887350916 0x42610983910736 0x250c07d82b71079)))))) (q (q (q (q (q (w 0x8e414681b9142e 0x84c1cb88630212 0xc7c44a88d5069e 0x65c3b5410987ae) (w 0x155c4674131952e 0x157446281310267 0x42608487fb13da 0x225c2ae89551189)) (q (w 0x35c06d86870076 0x1a3c0338a23024a 0x2562033c071112a 0xf7c0308287051a) (w 0x19c379872d1666 0x3c43fd88630216 0xd3c08488e3185a 0x186455889511aa))) (q (q (w 0x1eea078c5e313b5 0x134426687dd00c2 0x186265805709aa 0x582084c4fd1639) (w 0x135c245870f1036 0x11840b041458e3e 0xe7c213848f1242 0x157409888c482a7)) (q (w 0x5863fd89ad02bb 0x18447084cb08b1 0x51425c815c82e3 0x10c1a5833f02a6) (w 0x1840b888e309e2 0x233c455889511aa 0x233c455816100ae 0x1f7403088e100ae)))) (q (q (q (w 0x1bdc34a826a828b 0x5145f0805682a7 0x6dc5ed88c4828b 0x22ac0388b3517e6) (w 0x233a0aec0e1069a 0x15c0a2815d17c2 0x22e43dd806111c2 0x10842bf845680af)) (q (w 0x6941d98b0880c3 0xd643984145849a 0xb420aec6530dca 0xdec2e0416186b2) (w 0x22ac4ed84cb10f2 0xe2c56c417180ae 0x10345e489fb0e42 0x58c21088b70c0e))) (q (q (w 0x15c26585c10afe 0x49434689690be6 0x15c43c88ab00e2 0x5c43ee80e116ea) (w 0xea429441718f76 0x64e3fd84f10206 0x2f8c2c785f7034a 0x82e2ef84cb06f6)) (q (w 0x42457e8721096d 0x171c303840d1792 0x15fc0b18421116e 0x4943fd868d12d2) (w 0x3844558071048a 0x81410587dd16ea 0x22e4265817110c6 0x306c3dd805710f2))))) (q (q (q (q (w 0xc5c5b8416380ae 0x120c3fd41718532 0x177c18b80a48417 0x175c2e78b8906f6) (w 0x2bdc0c940a597c6 0x2944318be30bee 0x306c02b88790996 0x182052c8b900ae)) (q (w 0x1ee415884210c0e 0xc5c05e40619836 0x25a40a682da817b 0x40c1d486d7011e) (w 0x23e07082b9066e 0x2e845f6848b1769 0xd141ab8b870e62 0xb7416d81bf067a))) (q (q (w 0x225446a83f70da2 0x53645582b901c2 0x1a3436f896911ed 0x2fb43b5880b08d2) (w 0x18ac5c386070b0a 0x38444a88d50c52 0x9341d987b904ba 0x67c24c8ade8327)) (q (w 0x1740d3809d148e 0x1a4c16a81250f32 0xb6c3b786d101f6 0xecc4558193067a) (w 0x177c3dc824d01c2 0x1fec278808e8327 0x21e426582b90326 0x15c60d84cf09a6)))) (q (q (q (w 0xc1c15b8404811f 0x5c40f5833d0612 0x218c2f983171552 0x1f7407088b9011e) (w 0x306c3dd8163014a 0x21e426587b9049a 0x238a047c5df00ae 0x23e265808f08b2)) (q (w 0x4bc51687ad0335 0x2a052c1a5021a 0x4362f7857d0d02 0x57436886931881) (w 0x233c0f386ad181e 0x10c42fc88ab021a 0x43615c88d5112a 0x2f7447d835908c9))) (q (q (w 0x18bc27c8bf882c7 0x1a34345896911fa 0x58c06d84850246 0xae42fc83ad1076) (w 0x43446288ab02e3 0x69421d80a510c6 0x13b42788ba30ff6 0x15c43c84cb09ce)) (q (w 0x1334268889511aa 0x158a086c4d50fba 0x58a0c9c48b1252 0x574368869314d6) (w 0x64c218870d181e 0xae42fc81e70d5a 0x13dc57e86e282bb 0x5c09886810766)))))))) (q (q (q (q (q (q (q (w 0x5744674163834a 0x225446a88ab02c6 0x1c320b1c2d70ff6 0x20ec091417182e2) (w 0x99c35e81bf890a 0x244412884f91842 0x1ca434a867111fa 0x122c28687350e56)) (q (w 0x17e41d6815d02e2 0x1d430a415d8572 0x5c60d28b9b00fe 0x4bc516816502e5) (w 0x22aa097c1a501da 0x23540b188c502ba 0x69421d415d912a 0x7c4027831082c7))) (q (q (w 0x19344bd85b4809f 0x149c06781f30812 0xe2419c861103d6 0x225c07682cb108a) (w 0xc5c2f982b1009e 0x2aa20b2c06f0bc6 0x7c432d82190396 0x11dc2da4173862e)) (q (w 0x1dac107c5270902 0xe2406783390c22 0x5cc44b80ed0596 0x292c0b284b7015a) (w 0x58c2f985e300de 0xbc10c40ad8562 0x154446781f3043e 0x12da017c3170562)))) (q (q (q (w 0xbc525800b009e 0x57443185f31156 0xddc0d48326809f 0x16442a88a9282cb) (w 0x5943cc84931242 0xec42ec84c50956 0x196c186838d1552 0xbc525800b03e2)) (q (w 0x58c18b85f31156 0x13c158815d10c6 0x14fa017c8b9118a 0x154415d8415102e) (w 0x1c3424e86f90b8a 0x62c3f3846f0d8a 0x404352873f1266 0x1e0c3be877f0f02))) (q (q (w 0x233c28888f3086e 0x7cc0938239071a 0xe24400830b03ba 0x3b408782cb108a) (w 0x2b4462802f0186 0x17cc18b81630ff6 0x225446a815d10c6 0x238445c85f90c62)) (q (w 0x132c158810d0562 0x1334268805710f2 0x22e447084d50fba 0x15f42ed802c805f) (w 0x218c2f983d30772 0x1b940b0873117ae 0x1a3434589690c5e 0x1c401d8c0f024a))))) (q (q (q (q (w 0x10c403788ab0016 0x2940d288d5112a 0x13b427887fb16ea 0x15c43c84cb09ce) (w 0x13543ee84cd09a2 0x13e2f7857c805b 0xf4a056c13109ee 0x21414e410d97f6)) (q (w 0x4ca042c1a50932 0xce20aec8ab015a 0x225c07680a50212 0x22ac4ed806f02ba) (w 0x15c43c84d50fba 0x23c470802f0996 0x4ca0aec8b90f76 0x172a0b2c8ab083a))) (q (q (w 0x4c40f185271876 0x33c19c861113c2 0x3b4165838901aa 0x292c25b8165112e) (w 0x2dd42f985e300de 0x1f7402b88790996 0x218c017863109aa 0x1eec0ae87fb05ae)) (q (w 0x59604788e11172 0x244437281610599 0x494346868b12d2 0x17e40c98431181e) (w 0x14540fc417380e2 0x235401d8173119e 0x5ce16b8863112a 0x18444f0820f03c5)))) (q (q (q (w 0xe2406a80cf0672 0x5cc44b80ed0596 0x178c03788ab1496 0xb5c43185f30c62) (w 0x1fec0b28b7511c2 0x15c43c84cb02ba 0x13543ee84cd09a2 0x23c470802f005a)) (q (w 0x126a016c8b90f76 0x96c31b84790106 0x160c0e587430b66 0xfb2017c2b106ee) (w 0x17641b382370676 0x78c26085a50c7e 0x13d427d85811486 0xbc42183b5029e))) (q (q (w 0x1cc2017c2b10caa 0x2f7447d8347074a 0x33e0818431181e 0x33c607835917b9) (w 0x307a067c1030862 0x13543ee88ab005e 0x132c45c808f11c2 0xb447183fd119e)) (q (w 0x290a017c05710f2 0x233c2ce83f30a2e 0xbc32a88ab0aae 0x15c43c802d11c6) (w 0x454151870a805b 0xbe18b81630772 0x2bf403f807508f5 0xabc0d2809f033e)))))) (q (q (q (q (q (w 0xa8c14c80f880af 0xc5c2f98163022a 0x2bf4097800a811f 0x231206ac171013f) (w 0x5343af802b0d7e 0x1cd43cc8ac9170e 0xe9c244848f0926 0x47c47d830f0d2a)) (q (w 0x1fec1eb8c1b0562 0x22ac3ee80e1048a 0xd5c0d38b8a8057 0x9a416a86ed0f32) (w 0x1cd439786950d3e 0x79c070889511aa 0x69c5c840ed8572 0x143c2498799170e))) (q (q (w 0x1fec1eb8c1b01da 0xfdc3c086db048a 0x3b6070889511aa 0x2e142c28a6f0c55) (w 0xf5c60d84fd15be 0x3ec07f80ec81f3 0xae45587dd0056 0x1c8425b875f1519)) (q (w 0x1ee42c380fb170a 0xe341de83b311f6 0xfdc36880f90056 0xac444a88d5005a) (w 0x1fec1eb8c1b0572 0x177c3ee80e1048a 0x25745c2402b9156 0x306c15880610afe)))) (q (q (q (w 0x12da030c5df07ae 0x189c56f87210b9e 0x161c07d84df170a 0xecc47d875f0f72) (w 0xf5c60d838d077a 0x207422840ed8bbe 0xac47185eb0012 0x2fb2004c3d71836)) (q (w 0xf04093819b034e 0x1fec092815709fe 0x3ec08186930d3a 0x244c3b788e30da2) (w 0x24470835b0daa 0xae43ee80e1005a 0xc1c12783e88013 0xc5c08a83b90057))) (q (q (w 0xae18b802a81f3 0x9342c387271709 0x17cc158802b1552 0x167a015c3d71836) (w 0xdc2548b850c46 0x1d7c0f58217006a 0x1d42ef83170562 0x192201ac02b1496)) (q (w 0xd41f48aa90606 0xac40158a4b00ea 0x6ac1eb8c1b062e 0xac41eb8c1b01f2) (w 0x56a015c31708a6 0x123c24986bb0cea 0x26a427484ed0d3e 0x1abc2fc86fb0eee))))) (q (q (q (q (w 0x13fc00a403586b6 0xb4455803511c6 0x7411c889511aa 0xb240f58897046e) (w 0xee457683070596 0x5618b8115017a 0x225c24c80a90295 0xb2c12a814f09f6)) (q (w 0xd64b286a91872 0x14424c80810175 0x19bc3b54037829e 0x182c12a85a30502) (w 0xdc46b88430c96 0x6ac01a8a4b00ea 0x8042f683bb053e 0x1d44471865501ce))) (q (q (w 0x17cc15880150ff6 0x218c01588e1062e 0x38445c88cf0012 0x126a004c7bb0fba) (w 0x290c2dc8283013a 0x560f785a102d6 0x12dc0ee80fb0235 0x2fb456f841902d6)) (q (w 0x1ee45c384df170a 0x177c07680150ebe 0x3e443182b90bde 0x38415883d71836) (w 0x5600487bb0fba 0x8640d580730429 0xc5c0f9821f08a6 0x914431402b8562)))) (q (q (q (w 0x38400a87fb0056 0xff447187bb0fba 0xadc17340158012 0x8640db821505be) (w 0x218c18b81f3043e 0x1abc3bb86710ca6 0x238c00a88e106b6 0x1f74070800907fa)) (q (w 0x2615888b90f76 0xe34566401595ee 0x40c12288fb11c6 0x103c03f808c8057) (w 0x1842bb824d02f6 0x35c2718be31712 0x6cc1eb8c1b06f6 0xf5c60d802a806b))) (q (q (w 0xd40d980150ff6 0xc3200ac7bb0012 0x724525800b03e2 0x57c4a7825b0712) (w 0x9342c3816d02de 0xc5c22983e91552 0x306c00a88630be6 0x2415883d706f6)) (q (w 0xae3678652802b 0xd615c809b11f5 0xde27084db0025 0x1e645f684931411) (w 0x26406a40519156 0x15c0098c5b09b6 0x35202bc1a515be 0x352030c4e1010a))))))) (q (q (q (q (q (q (w 0x160c0e58531093e 0xd404188c50e26 0x18402b838d0766 0xac444a802d00a2) (w 0x35201ac8ab034a 0x1af202bc01309b6 0x233c3568359006a 0x238c2fc802b068e)) (q (w 0x1eec45c80090e66 0x235400a88e1005a 0x12440308056806b 0xb4028805796b2) (w 0xd445c80090f76 0x15e02b8798806b 0x1861a383590d79 0x23fc4d4848f1745))) (q (q (w 0x1ab40f3866100c2 0x18203fc5f90572 0x1a5412886331076 0x26a428787350e52) (w 0x15c040c5f90926 0x2354016807f119e 0x22ac39988e3112a 0x1eec01a80e301b6)) (q (w 0x2400a88e11172 0x2d40c18508806b 0x1e644558bed0926 0x1994363829500af) (w 0xe9433d87350d42 0xd643488695071a 0x47c47d833d068e 0xf5c46a802d17ba)))) (q (q (q (w 0xb5c47186550206 0x8ec03089aa811b 0x5a402b83a5052a 0x25a4317867b0e6a) (w 0x1a3434586910d2a 0x40c46a87990c66 0x290c0a740579156 0x1a841b38ac10b4a)) (q (w 0x183204cc6550562 0x2e40a3814f01a2 0xed41bb8083016e 0x1b2402b81a90132) (w 0x22ac0f3845d0cc2 0x23406b80e301b6 0xac41eb8895005a 0x238c1fe88cf0572))) (q (q (w 0x1eec01a87fb05ae 0x5447080091172 0x21c0e4825a806b 0x7ac1658c550016) (w 0x17cc32d83070616 0xe345614057862e 0x47407d8057011b 0xcf42ba87350d2a)) (q (w 0x17e45cc89010a1a 0x23c3fd82b109e2 0x19541fe854c80af 0x15a04cc3170be6) (w 0x238c3cc8bed0926 0xeba02bc8ab0132 0x1fec2788317011a 0x23604c88e3011e))))) (q (q (q (q (w 0x238c5cc833d00ae 0xb404787fb0132 0x8c04980b280af 0x18cc55f867700c2) (w 0x23544558bed0926 0x15c0718799112a 0x1cd434a867d011a 0x2e643bd8903067a)) (q (w 0x23c3fd84f1005a 0x218c04c88e30bf2 0x2400a88e1006a 0x1b62004c8b90f76) (w 0x24fc3768a410482 0x41407f86f10d1a 0xa140bb895f0056 0x238c27f861911c2))) (q (q (w 0xb419482f70ff6 0x21e41a6889511aa 0x563dd87dd01c2 0xf6c2858bff187d) (w 0x25a437a873504ae 0xd3434686930d2a 0xaf406581388047 0x49401f80690d0e)) (q (w 0xd3406e8023023e 0x139c30c402b81c2 0x257c39a88e10a16 0xd6016868d0d2a) (w 0x55c470869d0ee9 0x1a1c27f80cb0c32 0x15e44a802d0ff6 0x142c5ff85af0111)))) (q (q (q (w 0xc7453d83da8113 0x19a404487350dee 0xfc034805701fa 0x238c01a811f024a) (w 0x225446a802d0056 0x5443c80e1069a 0x22e43dd80090fba 0x123c2f840159156)) (q (w 0x26bc287884104be 0x1cd44e0897d07b6 0x1a5431789110dea 0xae1cc868b0d26) (w 0x2e8c499848f0a1d 0xf6c4e5883b0dea 0x2a9202bc399030a 0x1e64274848f16c6))) (q (q (w 0x251c285850f1082 0x25d2044c89511aa 0x1d3c4e08ae3020a 0x1bdc36e8911135e) (w 0xcfc04487350e52 0x38c06d80570696 0x138c4d6835f01ae 0x1fec015827711c2)) (q (w 0x225446a802d0162 0x138c22c408d8572 0x1fec4f6835e8133 0xd3c33681350d1a) (w 0x142c0cc850e8137 0x1a5447e86f50e6a 0x2d5a054c68d0d26 0x1d40098afd05da)))))) (q (q (q (q (q (w 0x27b40d180bf0c8a 0x13ac10940b38566 0x122405987fb072e 0x143c629879909ce) (w 0x235401689470a16 0x2de04c88e1112a 0x11c427f8993119d 0xe341ca87fb0bee)) (q (w 0x2d8447384dd0c3e 0x1bdc36e88fd0da6 0x36c05b87350e56 0xd3c04d80d701c6) (w 0x234471809911c2 0x21e444a88d5005a 0x23645582b91172 0x26e2ef89ad0835))) (q (q (w 0x49413280fd0469 0x1bdc34a83dd023e 0x1dec1a583130e6a 0x2de021839f09e2) (w 0xc7427484ed186d 0x23fc4d4839d0726 0x27142fc89910eee 0x1fec04d88e1069e)) (q (w 0x23540168051016e 0x109205bc8ab112a 0x1a543808633008e 0x251c24987350e5a) (w 0x5f404d879917da 0x11e43188ab112a 0x8d435e8abf0245 0x1bdc34a899b04ca)))) (q (q (q (w 0xd2c19f83130e6a 0x10c1cf84f10ef6 0x177c5a08046817b 0x128420d404789c6) (w 0x124c018879909b6 0x23fc4d484e9091e 0x238432c834f0bf2 0x36c05e87fb008e)) (q (w 0x18c405b80d701c6 0x21e444a88d5005a 0x23443188ab1172 0x1fec060883e8063) (w 0x143c0c084e70912 0x1cac02e8b610a16 0x19b408f81250de2 0x2254054834f00a2))) (q (q (w 0x12240594047805a 0xb44a3850f0f32 0x26d414740b389fe 0x23f45b083df09ba) (w 0x2cc39a872b0dee 0xd3c46a802d02fa 0x218c471840711c2 0x1c340c084c68167)) (q (w 0x314c2d783210426 0x48a05bc0a90a16 0x26d41cd823514f6 0x1bdc47e8b6107be) (w 0x1fec05b87350e56 0x35c07180db0166 0x23841a780a9008e 0xb401888e3080e))))) (q (q (q (q (w 0x22e443c889511aa 0x5404688631156 0x2e32004c7bb0012 0x69c1f58205022a) (w 0x8c60d87fb10f2 0x1cd447188e10ef6 0x1a3434a803512be 0x1c4475812509ce)) (q (w 0x235401688ab00a2 0x38445c8009112a 0x238a00ac7dd0f76 0x2bdc04c87fb02ce) (w 0x314c2ae860e8047 0x23f439a81610c36 0x13b4346869512d2 0x1c4475812509d2))) (q (q (w 0x138404240318bf2 0xb4c44b810d15be 0x42c14881150772 0x81201ac0f1034a) (w 0xddc1f886a10776 0x139c47188430caa 0x23ac01882b50352 0x22ac01188e100a2)) (q (w 0x22e43dd8895005a 0x8e43c80150012 0x264245815511c5 0x1bd439a88e10a1e) (w 0x49434986950152 0xb4455807111d6 0x1eec011889511aa 0x8e00a80091172)))) (q (q (q (w 0x2b416984db013d 0x276c5ac85e30262 0x20403f8799119e 0x38c44a88d5005a) (w 0x2bdc47088ab01b6 0xc643c873311c6 0x2b7c0098c33033d 0xcf40338a3909c2)) (q (w 0xb428789a90e5a 0x42c2f9817d1156 0x1e62023c863022a 0xee40238493006a) (w 0x22ac06b803110c6 0x2bdc47085f9034a 0xc643c873311c6 0x12a45f18033081d))) (q (q (w 0x306c1bd85c10b62 0xce0d984e30bbe 0x2afc03083ab11e5 0x1ca434a89111446) (w 0x13c43bd8b990e6a 0xe94507403581c6 0x1cd426e84c90232 0x1a3434a88fd0da6)) (q (w 0x38c15c81031446 0x2a42023c07101b6 0x24c03086c10372 0x2afc3338289016a) (w 0x23f451184dd0202 0x1cd439586950cfa 0x36c07184930a1e 0x17dc62b405180e2))))))))) (q (q (q (q (q (q (q (w 0xcf41b383bf1582 0xeec02887990d42 0x17ac32a804710c6 0xcc470803511c6) (w 0xb445580310ff6 0x21e406b889511aa 0xce5b3877a8063 0x222018c0311171)) (q (w 0xd2c19f86f51266 0xac02b8a1504d6 0x22ac44a88d50572 0x143c42081548057) (w 0x19c379872d0a16 0x238c01588630216 0x2354016809909c6 0xae0be88ab112a))) (q (q (w 0x1ddc24586f702a9 0x17e44e289a911fe 0x18940094035869e 0xa842ae8b57118a) (w 0x27b427f82ed13be 0x1e640d1803511c6 0xd3c5118a3101f6 0xb401588e10152)) (q (w 0xae455889511aa 0xcc39a810102a5 0x2ce421f40338ef6 0x1cd408086f70cce) (w 0x2a41a780b71446 0xcc471809911c2 0x22ac038802b0ff6 0xc444a88d5005a)))) (q (q (q (w 0x8c06b80e301b6 0x2445c87bb002a 0x5628b83ce8013 0x6ba011c34d18bd) (w 0x2fb2015c21914f2 0x2c32016c05d032a 0x127c3dc403183e6 0xd60fe805a8067)) (q (w 0x64a023c4e31549 0x8ac015405189da 0x16e24c801280af 0x160c0418be90b65) (w 0x26aa033c22b055a 0x1c615c82db180e 0x1fe17a800507ed 0x1ac411381e90d95))) (q (q (w 0x3fc370865f06c2 0xbd40028271060a 0x8cc2d540818486 0xd1c12880610107) (w 0x90c03f80810bf2 0xae409082dd0382 0x1d8c3ac82f5000a 0x1d9433886950dba)) (q (w 0x1af2042c0090bea 0x20e17a80050106 0x77c4d78ae30385 0x1b7437b83991382) (w 0x17d43ac89110eca 0x20ec34b40898012 0xcac274890d0256 0x143008c210742))))) (q (q (q (q (w 0x9c27986dd05ea 0xb6c06d80e11356 0x9e00482b90ce2 0xbd400280e107ed) (w 0x23600485f50ec6 0xaa2049c1150801 0x26341b483790766 0x1d3c07f82068133)) (q (w 0x24c3e0409f8dba 0x1fd2049c7d70f92 0x1e5a054c85d011e 0x1a6c00440ad96de) (w 0x8601080088167 0x2dba05ac04f0015 0x2bdc3c340b78d2a 0x1e4c3cd8789011a))) (q (q (w 0x13640a187cc817b 0x69c5c38ad50766 0x1fca05fc6570bbe 0x2cf405f87f1010a) (w 0xac41eb8bdb0cae 0x28b40054085867a 0x2043ef8037003a 0x2345ac8491034e)) (q (w 0x2f404288bb0ffa 0x48419e81b7016e 0x19c434a86531292 0xf5c36e83370572) (w 0xf840f78a5c8103 0x2cf405f80990ebe 0x1ce2042c2b10cae 0x138c1bd8b4716f6)))) (q (q (q (w 0x195c04287c10bde 0x300c3bd40998bbe 0x195c04287e90fce 0xe1a05bc2b30bbe) (w 0x2cc4ad87e9135a 0x2dbc3c680b710a2 0x1d8c49987650d2a 0x219a059c009000a)) (q (w 0x176417340b780aa 0xc4410c821503f2 0x2fe0f982b1062e 0x311c009818f16f1) (w 0x8ac08a89ad0706 0x32e02a88d28183 0x2b14053825f01c9 0xae41cc89c1135e))) (q (q (w 0x1a1a068c6dd0dee 0x38c06d86330076 0x42c05687970016 0x1bc068885d0136) (w 0x843fa87d709c6 0x22cc069887312b6 0x17d43b286950ab2 0x2c2c4458009117e)) (q (w 0x2cc42c40ad8012 0x242fa87650102 0x12dc22685bc8103 0x3ec41d84e71746) (w 0x124c319824b0a1e 0x2bdc3f8406d80da 0x26405e806d0fa6 0x1d9434a86dd066e)))))) (q (q (q (q (q (w 0x17d43b189330e0a 0x2aaa036c5ef0012 0x226c44887c90afe 0x20407180e100da) (w 0x1405680090cae 0x1f2c39c827e80db 0xf40468a970a2a 0x24036885110de)) (q (w 0x982036c0ad0bde 0x1f2428a84e30e72 0x1b401080d11136 0x17d43b285590bbe) (w 0x1405685ef0012 0x4f40cb801280db 0x20639c8037046e 0x145400b87fd0fbe))) (q (q (w 0x231c19b808d152e 0x1b7403688bb10ca 0x17bc00485f50eca 0x2cdc03d406d815a) (w 0x15fc5ed82cb03f2 0x254401e83350a2a 0x1e52046c5df0bde 0x2c0db86810976)) (q (w 0x107434380c30cba 0x1f9c27384b7027e 0x1a421180fb0a1a 0x494281805d00c6) (w 0x1d8c49986710ab2 0x1a545b782f50bde 0x26600485f50eca 0x1f4c28a8b6b04c1)))) (q (q (q (w 0x19cc4e140b39162 0x145400b81e316d6 0x177c0f9816b0bde 0xc42c280c0817b) (w 0x22344d681150026 0x4fc4ad80bd0796 0x6c059809901ae 0x5ac2ef808d035a)) (q (w 0x1b40f980bf004a 0x17d43b285590bde 0x2f6a00dc0ad0012 0x9602a88890792) (w 0x24012804911c9 0x1ea012c0090196 0x15fc43a87390066 0x1d342f785150bba))) (q (q (w 0x78446c88c11222 0x1d642b585671196 0x156401285f50036 0x6e004855f0012) (w 0x18d42cc84e91239 0x962fc8c531662 0x1c24408842d0b7d 0x191c3a580248067)) (q (w 0x24cc48887650ce2 0x1d6412888310ec6 0x962fc80090bea 0x232c459885d0ab2) (w 0x2a024c0050012 0x139c2be806d814a 0x1fdc2f784cb0d02 0x2bd446087490fb2))))) (q (q (q (q (w 0x1d6c47e8025086a 0x19c448f87591222 0x17d43b286dd066e 0x1400485590012) (w 0x5c04040258092 0x1ee2f78a970a2a 0x247c3e98049100e 0xcdc01287f10ce2)) (q (w 0x242fa87650dba 0x9bc30440258036 0x2f0447984cd08da 0x13c43bd87e70a0e) (w 0x24443ad88fd0bf2 0x17d43b189330eb2 0x1ec44d40818012 0x2400280810fd2))) (q (q (w 0x12401285a910b2 0x21ca012c01b0012 0x21c2024c7d70152 0x2fc3f587cb00f6) (w 0x110404080490ab2 0x23f435782f503c2 0x12600485f50eb6 0x30b41c68af10fd9)) (q (w 0x2fc15b886916c2 0xfec44585c503e6 0x1d6c2fc804907f2 0x242fa87650dee) (w 0x8e42ac85fa8093 0x1fc422781150062 0xe741c9817f18e6 0x21bc1a7866b073e)))) (q (q (q (w 0x12444188b3017e 0x23f400d85f9004a 0x9600485f50eb6 0x764084804f00d9) (w 0x14542f1803700de 0x157c0124049952e 0x45401840258012 0x1543ff406d802e)) (q (w 0x26602a887c811b 0x1543f0807b1111 0x314c4f580ce8153 0x2d5405184eb09de) (w 0x15446e80a90ffe 0x1a5436e82b9000a 0x19c448f87631266 0x2fc05b85f50eca))) (q (q (w 0x15445e80090132 0x6c004855f0012 0x26600480250196 0x2d8419684350d4d) (w 0x8ec37b869511fa 0x130c0a087650eb6 0xd3c1eb80090bea 0x1b402a88888147)) (q (w 0x2406580a3016e 0x28e02a88bc80db 0x14cc11b89bd1791 0x2a5c1e480170bc6) (w 0x2dc2f785150e72 0x227446e86631112 0x32c036808d00aa 0x6c04c855f0012))))))) (q (q (q (q (q (q (w 0x9a00dc009004a 0xae45364025868e 0xae420b8c6c80db 0x242a9801a811b) (w 0x2e8463286de8037 0x4a04ccbff1592 0x137c26c81dd02d6 0x9741d387b905f2)) (q (w 0x246408340a98bbe 0xc0008a810466 0x1a1435586b3038a 0x1b942fc825100c2) (w 0x19c45ed86530f7a 0x1d943ac81b70dba 0x1ed43db85f512c6 0xae400480550f7e))) (q (q (w 0x1564001c01b0f4e 0x1ea405f800917ee 0x1ef2056c01b0f6a 0x20c4059c1b717b6) (w 0x2fdc00d800912c6 0x1ea405f87a7015a 0x6c02a87bf0f6a 0x7e400540ad8012)) (q (w 0x30462380f30baa 0x24205ec22b0216 0xb6c1cf82b7045e 0x1eac1a7866b03ee) (w 0x19c400480550f7e 0x10bc11b40cf8eca 0x1ef42ee8019141a 0x17d400181f3019e)))) (q (q (q (w 0x2fdc28a87390ab2 0x1ed42f78009015a 0x2cc3d940038036 0x23f43ed82e10872) (w 0x6c3b2875b0ce2 0x2b400185f50696 0x6c02a87bf0f6a 0x13643dc40038012)) (q (w 0x14542bf87390982 0x662ef85ef152e 0x6c42e280c90065 0x8dc19186bd0452) (w 0x944323874b002e 0x1d6c3ac86711222 0xc3db85f50eca 0x1ce405f87a70572))) (q (q (w 0x1ef42fc85ef0a2a 0x1543df87b50032 0x2fdc2ac801b0012 0x5e00d87a90012) (w 0x2fdc00c88310f79 0x1ea405f87a7002e 0x2402a87bf0f6a 0x2e9425440178036)) (q (w 0x180c03d801d067a 0x15cc038816b15c2 0x8c05381dd0f3a 0x1ed41cc89c1018a) (w 0x1d9433886dd0dee 0x1e7c2ef87591222 0x1543df87b10ae2 0x5c00180d70f6e))))) (q (q (q (q (w 0x8e00d87ab0012 0x1e741a680991701 0x5ac01885870182 0x8c3d381f3045e) (w 0x1eac3d885710f3e 0x1543df87b50f6e 0x5c00180d70036 0x24cc3b286f70012)) (q (w 0x22c21540038ec6 0x8bc01840238696 0xc2fa40338f3e 0x1bac0bf40038012) (w 0x31cc335839d0726 0xc3de85f9069e 0x1d6c47e85590f56 0x1543df80170bea))) (q (q (w 0x1ec2001c01b0012 0x8c3d380330086 0x19c400182390696 0x5c2fa87650dee) (w 0x1ed400480550f7e 0xe00485530036 0xa00bc4df0bf9 0xb6a001c0090abe)) (q (w 0x215a00dc2bb068a 0x2f2019c86d017e 0x5ac08a80310b0e 0x215c4f987d10fde) (w 0x4fc0044031915a 0x1c600188a48087 0x17c070801b0105 0x1e441e5880b00ca)))) (q (q (q (w 0x2234054808515ee 0xcc00c82b9066e 0x1a5436e886d115a 0x242fa87650ce2) (w 0x9a00cc0710006 0x24443b28089067e 0xc400485f50eb2 0x10c00c80210ae2)) (q (w 0x1c400485f50006 0xc45380031142 0x6e02a88ae8033 0x64013c0030012) (w 0x258c12186528033 0x242fa86c30012 0x21b40a287ee8063 0x8c19b85df09c6))) (q (q (w 0x1bdc36e86710fa2 0x17d4018876501c2 0xc0048055115e 0x137c205800a8063) (w 0x24400985cd0596 0x4541e189ad09fa 0x1e443f78491107e 0x8409689d70fa2)) (q (w 0x1d9437b80330696 0x22bc11282390bea 0x27cc42b800900aa 0x6445280430062) (w 0x24c3e540198006 0xce1e18af08063 0x6403dc0031159 0x228c0db8bda8033)))))) (q (q (q (q (q (w 0x216004854b12c6 0x2140708af70fa1 0x21b445084f30fde 0x22940048055115e) (w 0x27a042c0030032 0x1415c86710376 0x22bc0428b9705ea 0x640048055114e)) (q (w 0x4400440858006 0x46001808510ae 0x2e6c005841d0069 0x42c0d18b4b0706) (w 0x20243f780fb00ba 0x138c2fa85710a06 0x2443f80210fa2 0x22600188a0806b))) (q (q (w 0x1a5444780350f21 0xd600485f50eca 0x28dc14980450419 0x9ac52687910246) (w 0xd406b80db008e 0x1fbc08a8b4b0456 0x1a5437b80890ae2 0x215c2fa87650d6e)) (q (w 0x21fc0f080210fa2 0xc7c43680030012 0x21400c80030022 0x15400188af00e2) (w 0x4600188ad0012 0x2429c80d310d9 0x2200cc0030022 0xcfc04640358aaa)))) (q (q (q (w 0xe643a7802307b6 0x22bc17a800503be 0x1a5436e86f7065a 0x1d6448887650ce2) (w 0x8e00480550bea 0x255408485db0015 0xcf41ff40459792 0x18e415e803305b6)) (q (w 0x2c03281f10d0e 0x42c2bf806f0f22 0x1fbc45f84e30136 0x17400488570fa2) (w 0xce08f8125007e 0xcc06b80450951 0x17cc27189ad0216 0x215c3e887ef117e))) (q (q (w 0x1a5429c802112b6 0x242fa87650ce2 0x1f42ef80030046 0x4400c802303c2) (w 0xc02a88af0006 0xcfc03640198012 0x105c17a80050696 0xe3c03640218572)) (q (w 0x5041ed89ab0476 0x1a5437b85b70042 0x105c17a80050ce2 0x17d43b286dd0572) (w 0xd400840218012 0x4400487150032 0x1c24e401180f6 0x7043a98bbb0106))))) (q (q (q (q (w 0x1bf42b0851d0a46 0x194c12880610452 0xbc42b82b912c6 0x229c43687d10fde) (w 0x1d642fc8b8f114a 0x23f421c86e50dba 0x17d43b286710eb6 0x1e00180110012)) (q (w 0x5c427b80a50e31 0x19145ac80370026 0xec0828aa30f22 0x1f443f78083034a) (w 0x2e3c45288a710da 0x9441886950dba 0x17e412887651222 0x38c00485f50eb2))) (q (q (w 0xc008800701ae 0x1fbc0478856800f 0x1c018801990da 0x440048b8f0006) (w 0x1e00880430102 0xf5c21a80430881 0x17d43ad88fd000e 0x1e01380090022)) (q (w 0x1a54196883b0a05 0x1400485f50eca 0x229c03686bd05ea 0xae413482f5000a) (w 0x9441886dd0ec2 0x17d43b287591222 0x8e004801b0012 0x125421c805f181d)))) (q (q (w 0x134416681890862 0x13c43f3819d0642 0x21fc3e880190142 0x1d943388695171e) (w 0x1d8c499875b11fa 0x24442b1802303c2 0x17e400485f50eb2 0x6c0018011000e)) (w 0xcc0090006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,598069),(2,1491011),(3,459420491862835225),(4,983093),(5,9798992004),(6,19949194611137382822494212),(8,8321933337),(9,14631420108),(10,17114652865),(11,16980353230),(12,436884351784124441),(13,8456708168),(15,153933305790469),(16,3911173650125863428121),(21,69520023849412203543560232),(22,65892323940743844538294281),(27,14832746653),(28,59243416400319521383055493),(30,125357211459648),(32,2454434025279855001540276064034838),(34,609135718449129318234157383826),(36,69823915560812743607361577),(37,609135718522866743386611023912),(38,56221839806624734437081128),(39,127008492478599),(40,4686022490508124348489),(41,792724804889280552),(42,2089081),(43,69520023849412203476451368),(45,119860794867857),(51,5192925801596468617547788741484689),(57,79723788034088),(58,79723788017704),(60,171523084570021160452959997526519249698841),(63,8701468188776658315394179276152852),(68,786485),(74,2576175541247500678888233892323345),(75,14462598659850004193286),(76,1002837821979234539649605582877),(80,572023679639846943),(81,8456708192),(85,139103724937268),(87,8449437548705657290792),(88,38386973855481679487164441),(90,1040453570384773252),(91,100064014835766),(92,7564011834922329342097),(101,126452293902438),(102,127008962437172),(117,87421711704116),(119,10000425012),(122,10537312308),(123,10000310324),(132,125909048271007),(136,1108012515818987670),(137,285875567684741415975649976492502192913643003166687272),(139,100614374064168),(148,11437274089914821238809),(152,127008962723960),(153,126451890855977),(157,986386185600532627),(167,140202699489400),(172,10478448742390829391884),(181,15503843494),(195,103365100068916),(196,3925312288806579694630986018135164688240156680),(198,1585320400450560031),(200,7674683292164526555269),(215,828759099466383400),(218,120959433678900),(222,1265580220942393389),(223,983009018693486864887382687748),(227,95118829191208),(230,90718635196456),(231,125905154768936),(232,8449315930624192716840),(233,77378373754336014173110312),(234,9408870909669349425192),(235,125905155432500),(237,562985691509088278),(239,210015244607553),(241,1031445275578318996),(246,96218475716648),(248,100616522227752),(250,127004801294376),(253,1108012517094187143),(255,9408879935012694573097),(260,1148557009711120436),(261,47757255888257861594570777),(268,828759099600830504),(269,105565532897321),(270,828753601908244520),(272,869295894159401012),(273,1040455767797047369),(282,1480779323962796200058800211902473),(283,12483674284),(291,67102504287595721525436558),(292,14020088513051010760749),(293,1585320401457192977),(300,130302598029444),(305,14093884498192558989367),(310,9408623198495705374772),(313,140753327480999),(314,12819341489),(333,11879702568),(338,9408879931163329945640),(341,9076667382909312073768),(344,12953460776),(345,11879456808),(351,55011954666224288915193953),(352,28412155085388391460806675),(353,12282388532),(354,9076897086833690107956),(355,12013690932),(359,9002857885867223064628),(369,3579091728798478155793),(372,846777896022474804),(373,9445872482558893522984),(375,9002839868169239298100),(376,9002857882567748780084),(377,1139516820946157620),(379,172881056634355380324332343279085395582996),(381,130872935299761706459734041),(384,609140250887782074881311670324),(394,101717106917416),(396,106115287646248),(400,1585335794821455903),(402,71947041444919404058380947140167041046),(407,9298023808193461977243),(408,1031448572635545640),(409,846774597487591476),(420,1711436584052023325),(424,14905446628856040898589),(433,307041168527758110209454997532),(434,106115557187636),(437,9002853371271070253108),(438,140203236540623),(440,106115557072948),(441,106115556941876),(446,1031427681042202664),(447,1148557006153965620),(448,139100905775156),(465,1884184),(473,106115691282591),(483,140200551743647),(485,125354795540508),(488,140754468184116),(490,1144019320927789214),(492,114859759342613973703311405),(503,4685936918815461417022),(506,1441187618577842207),(538,1711473419906539573),(545,2287643984011888607252),(547,47756997386119757592469512),(557,1139535514053419196),(560,4095636594410358448172),(562,2576128490155799620174094440783916),(566,1720444885033164879),(569,12483698728),(575,15436669071),(578,14647043593583743614985),(586,262470492148165809933201719312),(599,1148555359906488510),(601,7342650915933889019956),(607,4612235510913610252317),(633,4686017983607143129113),(642,139100570230836),(658,140204712960052),(667,130857387319462),(672,7707630123941009700147670532235317),(675,130857387475110),(689,14093884496543895789647),(692,1711436584387829820),(701,1639370194458083372),(702,1108012516825620615),(714,14093884498193162969135),(717,139103590695076),(752,16980549684),(754,16443547700),(755,2007092),(765,4021840609816753848364),(775,32946918338680239438708780),(789,1153060608667254972),(791,3383607),(793,1261048029516054545),(795,15369609380),(818,1751958533056086060),(830,3547409),(831,9408870889326639480872),(839,3449113),(841,3514649),(842,3547417),(844,66526963810396),(847,3547421),(849,3514655),(858,252559716987521837668862312452),(860,1769972931565568044),(862,1783483730447679532),(864,1819512527466643500),(866,14794766178158820032578),(869,1396149423549374502),(876,14905446628856175190060),(878,3547447),(886,1002816059322052934992117514246),(891,3547457),(896,3449161),(902,14610298737421724516418),(904,81922609938484),(914,311992929939422357805041467422),(923,9076834034239011086471),(924,1108012517094187048),(925,17047519358),(928,103915527053364),(934,14093884496544365289527),(938,4422080338314117699579800034803847),(939,1062975419294580776),(948,139100905914420),(949,119860593524856),(950,56221839806623085169639464),(956,9076626847213594787892),(965,8449401510561984184360),(978,84634842762101855451463685),(988,1139544860908855470),(995,106115557081140),(1011,1585336894332993567),(1030,15301812320),(1034,124809335308436),(1042,19949194611138482535448580),(1053,14647012062339038109700),(1059,8412706192894408761396),(1065,9445872513898734166068),(1066,109411407282228),(1072,140203236565190),(1077,66524816064572),(1092,139653278580857),(1094,125354929758238),(1099,80273342496888),(1101,125356540370998),(1119,15436906617),(1123,138553766936697),(1135,11806335077677747380245),(1139,1441187618913443871),(1142,125906430500916),(1143,103366442246196),(1146,14093884498192760234015),(1150,3416445),(1151,4612235510914550038588),(1155,8032705751221024314995693410861085),(1157,120959433605172),(1160,3383679),(1165,1031425481684066356),(1169,9408947493956987871391),(1171,8818115691462561349724),(1174,1400655222267109407),(1176,8053907557),(1177,3514721),(1178,4612122911576070422557),(1179,139101375537204),(1181,127008962355252),(1187,1585320401322975249),(1196,4516380041379105864276142906669658923491246124),(1197,38387859362265205253349407),(1200,125357547167876),(1208,572025880273846364),(1211,135249997324359),(1214,1720444883154198590),(1220,1108016365720846471),(1221,1585335794821365789),(1238,139102919057565),(1239,1441221704109449264),(1244,479138343962291101425352960164701283926060),(1245,77078319199902630703136940),(1251,1148553159809441964),(1254,4612235510912603635741),(1261,125352379228201),(1267,1711437685778645084),(1269,1261048030455603207),(1270,140202430685341),(1277,108314177495172),(1281,15237582613718174720022),(1283,3579082721599223398417),(1296,125909249327237),(1308,8080520668986331078804),(1309,20771337592410081520240230993746149422),(1311,2535563670948496279326200072478766),(1312,1441220604597764125),(1324,1585335794821480477),(1331,15436029993),(1346,1135012671898640540),(1355,15504023759),(1356,1720444885033402430),(1357,66524816064560),(1360,38388006895662306190114838),(1363,119697677108564913964982318),(1367,115461123573245365132935230),(1377,4686035998008270356542),(1378,1396149973036507155),(1380,1585336894333083677),(1385,1261038134314082312),(1387,1108012517094187174),(1391,122609238007928),(1393,14094708658021262041135),(1406,87421308928120),(1408,1720444882952527919),(1413,138553901154425),(1417,1396146124343336982),(1426,126456051998774),(1431,139101174472756),(1432,14094897809210108289103),(1433,1441221708136063035),(1435,108312969494662),(1437,10551758312384208519190),(1439,1441220604597739537),(1442,140203236311206),(1446,126454307168284),(1447,14093884496543492988990),(1448,1441187618040832017),(1449,1720444884026351671),(1463,1261048029516038161),(1467,1867817),(1479,4612231007312170688537),(1483,3539065),(1489,119688342092277903713206338),(1500,37782510824071675792039961),(1508,125908712800453),(1514,1139548160517439645),(1520,8053907497),(1526,79172890468361),(1531,15301812248),(1534,62871669679760696973426833),(1535,1585320400316342301),(1544,126456723087424),(1545,139653412798585),(1548,2150098845719558013830939430526982),(1550,32038674262801896899411984),(1551,125352379473993),(1552,1720444882952609847),(1559,855785096552194183),(1577,1585335794821341257),(1592,21103644608692608973194863281422131204),(1593,572025880273715260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xf5c21a887f0a81 0x153c03c40238012 0xf5c21a80210046 0x23f400880030032) (w 0x2400385f50eb6 0x156c00440078112 0x125403581888033 0x1f9c26884cd08da)) (q (w 0x299a010c0a109e2 0x2400c88a30092 0x2e3c3e887ef10da 0x23f443f88a10a82) (w 0x2445385f50eb6 0x1d9434a80208033 0x1d8c49987591222 0x228400c80090bea))) (q (q (w 0x4400188a710fe 0x24001801b000e 0x4a001c0030f5e 0x2f52003ca390172) (w 0xb12004c0030702 0x2f2411b80118006 0x24ec54b87390662 0xc2f285ef0a2a)) (q (w 0x22b42af8b0b0033 0x8e32b82ea8043 0xc31684a70665 0x30441cc886a804b) (w 0x94597833d0032 0x1d5c2cd85d50bb2 0xc2f281cf0afe 0x8402a80191826)))) (q (q (q (w 0xc544fd8778804f 0x1cc3c5402f8006 0xc6001829b03da 0x943b4802f1649) (w 0x17442ea85d9081a 0x15fc00c859b0eae 0xbe00181cf0bca 0x45c057891b0e21)) (q (w 0xce00182c3062a 0x9e0108027005d 0x299c017c0030155 0x103408480b4806b) (w 0x9c01a80208077 0x8e00180228043 0x1eea013c02111c1 0x6fc38640358042))) (q (q (w 0x1a3c499897d17fe 0x1bd406c80df1222 0xf6c17b86ef0de6 0x2401287dd067a) (w 0x233c2ea85d907de 0x15fc00c87570b36 0x179446a88790732 0x22ac0198005039e)) (q (w 0x218c29288e30006 0x9c01a80030066 0x73c01140098042 0x22e401380090006) (w 0xbc09940098042 0x2401088ab004e 0x86075803a8013 0xe8a012c5ef0221))))) (q (q (q (q (w 0x157c3d740278032 0x4ea013c0270f76 0x75c510402f858e 0x69c5fe40358006) (w 0x7b44c580770912 0x86401581af0fa2 0xc64158822111da 0xc0e786370012)) (q (w 0x2a6c1ec81128077 0x158c01d886d0732 0x17e447a88a50fde 0x6c45388a10032) (w 0x1d9437b82f5000a 0x1d64488875b11fa 0x242fa87631266 0x103403a80388077))) (q (q (w 0x19c11b80310016 0x3d4075836b0346 0xc600181cf0bca 0xe616380ef05dd) (w 0x22ca01fc3190441 0x44c1ee40438032 0x141cc83d9169e 0x23f43b286f705ea)) (q (w 0x17d43ac89110eb6 0x92436040478bf2 0x97426a80990692 0xac4110802b169a) (w 0x232c0238c110632 0x73c17a80050032 0x1d8c499875b11fa 0x154c00485f90bea)))) (q (q (q (w 0xec2a980430006 0x154c00c80ca8087 0xfa01dc03b0086 0x314c51f403f8006) (w 0x25a021c97d07b6 0x2cfc3d2828b0d72 0x1bdc33e89af1666 0x109429d874c8093)) (q (w 0xa402487070f06 0x2fb42498b6f104a 0x4143fd80310f32 0x235417a80050206) (w 0x233c2fc80510c62 0x9c00488ab0032 0xa6001803b0fba 0x2fb421180310415))) (q (q (w 0x6401d80271156 0xa409140498c62 0xec3ee8049004e 0x1cd42ca80428053) (w 0x1a4c34a89110dea 0x10e2fc80510d16 0x196402189cd0051 0x1430983d70732)) (q (w 0x233c45588d505ea 0x242fc86310032 0x1da014c03b1172 0x9e457e8adf048e) (w 0xafc11883bd009a 0xac10c88ed035e 0x21e418c803f0562 0x22e417a80090052)))))) (q (q (q (q (q (w 0x640e786370076 0x127c02240298006 0x1fec07581d513da 0x3d42f580270206) (w 0x12c39b402b8006 0x7443c580c3112e 0x1740318bed001a 0x14091811f003e)) (q (w 0x64455802705ea 0x179407a836b08e6 0xc0e7803b0fba 0x6340f28a3a8087) (w 0x1409488e70642 0x1daa022cc5305ea 0x19fc4f688970096 0x1cd402287fb01d6))) (q (q (w 0x1a4c34a862f0dea 0xac0ed80430d16 0x1f7407a836b08e6 0x233c45588d50bca) (w 0x18dc0a785eb0032 0x9c004803b039e 0x8fc0ac402b8006 0x29041c686d90342)) (q (w 0x135437b869f07b6 0xcbc0d0404386aa 0x8e42ec83c70666 0x18842ba857b0a5e) (w 0x10c39a877718a6 0x11fc0ea8747094a 0x41425b87fb0dda 0x146407d80ff0206)))) (q (q (q (w 0xbd400286130bca 0x17ac00c88ab11aa 0xf5c0e78637029e 0xd5426a8149004e) (w 0xc004803b0056 0x11649681288087 0x225c1018a85030d 0x19fc57e84b700b2)) (q (w 0x184c0ee80450ff6 0x17ac00c802705ea 0xec0e78637029e 0x241aa814907ae) (w 0xacc3c540458006 0x126001805d17da 0x11402480430245 0x10e013803b0056))) (q (q (w 0x314c1c783950bf5 0x1bd439a862107b6 0x1a4c34a81bd11fa 0x13541aa80430d1a) (w 0x22ac00485190056 0x15c4e3402b8076 0xac43c83190562 0xa447185eb029e)) (q (w 0x73c17a86370032 0xa6001803b1172 0x183a015c0030071 0x6d201cc2490896) (w 0x13cc01b87ef0042 0xc00d88a10fa2 0x2b2401c89e68043 0x17e459884d51316))))) (q (q (q (q (w 0x2a5c01088a10073 0xbd4002851914ce 0x1d64488875b11fa 0x6c2fa87631266) (w 0x2a00dc55f0012 0x4409b823703f6 0xdcc01b81e302ea 0xd449d85e501ea)) (q (w 0xc2f78a970a2a 0xa400d80268043 0x225c295802a8037 0x168456b898904e6) (w 0x23b4008890b046e 0x17bc49d8131006e 0x155c4678515152e 0x184c2f286310cb2))) (q (q (w 0x6c07a88ab0012 0xa417a83d70436 0x2f8401440118006 0x182c257403b8036) (w 0x4c4430859d03fe 0x238c01d88cf0087 0x6c01482f50022 0x40c27882e28023)) (q (w 0x543fd879911c6 0x233c01081a50352 0xa400888790aae 0x9c3ee88b91156) (w 0xbc00540118036 0x2bf42be84b710aa 0x1454098803509ee 0xbd415f80030bde)))) (q (q (q (w 0x233c00880090292 0x238a008c01b0076 0xec46780110086 0x22e400d802905ea) (w 0x6401840118036 0x2cc43f480950f1a 0xfc428865912b6 0x216442f80050c26)) (q (w 0x24442fc8631039e 0x17d43b189330eb2 0xc0048011016e 0x5401c87c8802b) (w 0x1d8c47e89111266 0x2dc2fa875b0eb2 0x216400280090a32 0x157c42b40098022))) (q (q (w 0x30ba004c0110012 0xc5410c821d04ea 0xca00ac00303e2 0xc00480cd14ce) (w 0x246c00a88968013 0x73c18a837d0056 0x4443182c30bca 0x22ac2ab80030012)) (q (w 0x4443180cd119e 0xbba004c0030012 0xc1b240118006 0x660018370802b) (w 0xba200dc00305e1 0xc07a40218006 0xa600180ee804f 0x3a2015c00301ed))))))) (q (q (q (q (q (q (w 0xc2f0402f8006 0xce00185e68063 0x2cba01ac0030585 0xc1c040398006) (w 0x10e00187408077 0x3aa022c0030f8d 0xc0da40498006 0x13600188468097)) (q (w 0x32028c00306c5 0xc167400d8006 0x166001837e80af 0xf4202fc00310a5) (w 0xc13640618006 0x1ae00188ee80cf 0x24da036c0030601 0xc179406f8006))) (q (q (w 0x1d6001850480e3 0xc6203bc00306e5 0xc25940798006 0x1f600181cc80f7) (w 0x71a040c0030629 0xc0e940838006 0x226001876c810b 0x45a045c0030665)) (q (w 0xc155408d8006 0xe0018208811f 0x16a048c0a31171 0x1e7a02dc0bb092e) (w 0x1ea43dd87b712b6 0x2382049c7b1000a 0x2563fe886509e6 0x14279885f12b5)))) (q (q (q (w 0x3204bc009111a 0x54416088ab00c6 0x2c4569801f023e 0x280c377868b11ce) (w 0x218c3fd810309e2 0x1faa04bc005012e 0x25c428887909e6 0xbec5cb40978126)) (q (w 0x24c04b88b910de 0x25e0048bf68127 0x11c463409b8f76 0x17d43ac891103be) (w 0x1ea023c00916ee 0x14dc2a3804f166e 0x7742738591117e 0x1443658c2116a6))) (q (q (w 0xf6c57181df047a 0x1bdc36e8911135e 0x241cc87650eb2 0x176459b801a80f7) (w 0x139c2c88543009e 0x1094125874d0822 0xcc38387350f06 0x6e2f784930806)) (q (w 0xec037807b0be9 0x1ee30981490092 0x306414b80650249 0x1994082883b0d8e) (w 0x8f41a080410d7a 0x26bc1ed8ae303be 0x1bdc36e86951222 0x1061cc87650eb2))))) (q (q (q (q (w 0x17d2032cb4f08c1 0x11c03d83cb0082 0x1444d800916ee 0x19454c40418012) (w 0x256436040478bf2 0x68c003406598a6 0xa2c07d8799004a 0x1b7449980651626)) (q (w 0xcf402387830f02 0x26bc1ed8b33047a 0x1f7401388ab11aa 0x233c2fc8399139a) (w 0x2c00e802e800f 0x1a0c242804f024a 0x314c362870d09ce 0x2b144be8263169e))) (q (q (w 0x18bc488868f1266 0x1c37786f30dea 0x1f740248551119e 0x231446a85f9139a) (w 0x1e00483991156 0x1bb409180011075 0x2b8c1a882350d7a 0x8f436e8695158a)) (q (w 0xe641ed8341135e 0x142c6388b128003 0x2ffc06f88df06a2 0xbe499807f0132) (w 0x4c005845b0445 0x41435a8025003a 0xc9456286cb01f6 0x144300801b0dba)))) (q (q (q (w 0xb40d187990516 0x138c4d6806f009a 0x23540a480270092 0x233c19e823d11c2) (w 0xe6445588c50aa2 0xbc3c0401b8012 0xf6c4d786dd0002 0x3640df40018732)) (q (w 0x2e8c349807f01be 0xd445718b010db6 0x1cd43c1809917fe 0xf6c00d87dd0002) (w 0xe6445588d5135e 0x6fc4834001800e 0x24cc03f8bff01be 0x92c4bb84248037))) (q (q (w 0x1e6407d85ef0926 0x15440d18123119e 0x1bc026802d0806 0x1f74271803b135a) (w 0x1a3c4998ac50036 0x1bcc37a862f0e02 0x1c47080010dde 0x235446283991156)) (q (w 0x2ddc002804110c6 0x600480930136 0x1e03f80d90035 0x443c80090079) (w 0x22e4004880c8003 0x15c00540018002 0x4200dc03300d6 0x46019802b00fa)))))) (q (q (q (q (q (w 0x2c014810f00d9 0xd4040808d0022 0x2ddc008c5f30066 0xf9a000c0090002) (w 0x7603b81a50766 0xe415886570109 0x9404183b2804b 0x1f401040238046)) (q (w 0x234047801a8043 0x6e03c80350be6 0x1d943b18695000d 0x1f043f780078bea) (w 0x1d444d84f30fee 0x6c0028079012a 0xac400e40298012 0x1f7c00ec03f0106))) (q (q (w 0x241e5402d80f2 0xb603c802d00ea 0x1e45688d9000d 0x86005802b0041) (w 0x140168023000d 0x404b80290036 0x24000801b1136 0x24279888c800f)) (q (w 0xa6004801b1136 0xf2c00ec0790039 0x2aba014c0090052 0x122422584650562) (w 0x15d448889331316 0x1d643b1835d0aca 0x31cc4b884e909da 0x142fc86990bea)))) (q (q (q (w 0xa444d84d50036 0x25c00380090036 0x1ac01040078002 0x24003880c8043) (w 0x138c1f2804c800f 0x2403b807500c2 0x1c0048b768053 0x5e403e8960800f)) (q (w 0x132c013803f0096 0xea45508ac3024e 0x1dc3dd84f10206 0x743fd402b8012) (w 0x7647088b90056 0x7d427389270a8d 0x1544467841d009e 0x1e446285f90042))) (q (q (w 0xae00488ab09aa 0x2740c88afd033d 0x124c2738799034e 0x12fc47f83bd0912) (w 0xac19e8045002a 0xbd415f85f91156 0x22e400e87dd09aa 0x6c431401591c2)) (q (w 0x40038b77002a 0x401480078012 0x136424b8754802b 0x16a00bc01709be) (w 0x18ac13e860704b2 0x1cc00b87b900be 0x6c01083d5001e 0xac403c80390062))))) (q (q (q (q (w 0x6ac01180250cae 0x1e4318802300e2 0x2ddc00a8001000e 0x15446440018012) (w 0x1e0008009118a 0xe3c1ed400f8a9e 0x24c400340158686 0x44444007801e)) (q (w 0x26e2007c0550012 0x1cd45a88015167e 0x13bc34986950dea 0x40c171863309d6) (w 0x2cec063800c802f 0x110c351806900c6 0x2c4c12f86db088e 0x541fa8353183a))) (q (q (w 0x5c1cb810307b6 0x3c46a88630ff6 0x30c59b401b800a 0x3401b8815083a) (w 0x5ac2a28b4500a6 0x7c0ee89eb00ba 0x1a3c17f811f15a6 0x6c37786f30c5e)) (q (w 0xe5c00b87990566 0x235400287fb0206 0x167400188e110c6 0x22ac01381490bd2) (w 0x3c46788e30122 0x36000809b000e 0x17642c4836d0025 0x1f4043808b04b6)))) (q (q (q (w 0x2c033804308e6 0x12402782a51246 0x9c00684ff13da 0x1c467859d0bd2) (w 0x2e000800f11c6 0x1a5447e81bf154d 0x1cd4395828b0dee 0x251c49a80df01b2)) (q (w 0x3626a8493140e 0x541ef83951839 0x1c92009c35507b6 0x29645ff850f0916) (w 0x1bd447e89330ad2 0x8e400680130de2 0x13fc1528923046e 0xd544558bb90ff6))) (q (q (w 0x1400587dd09aa 0x238404d886311aa 0x2442f4859d0006 0x1c00788cf11c6) (w 0xe1eb80110002 0x600480010e75 0x92002c00f1155 0x2460f400780b2)) (q (w 0x20c04480208017 0x233c4dd822d0032 0x1e415880070016 0x4001800f10f2) (w 0x157c000c0050012 0x244ed80008007 0x50006 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h44 h52 h58 h59 h64 h81 h106 h107 h108 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u108 (R u107 (R u106 Z2250 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2251 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2252 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2253 106) 107) 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3981,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z985 u81 81),(R u101 (R u65 Z1704 65) 101),(R u57 Z3118 57)⟩,⟨⟨Z286,(R Z4080 u100 100),Z286,Z286⟩,(R u85 Z1171 85),(R u101 Z1998 101),Z3415⟩,⟨Z517,Z1375,Z2428,Z3654⟩,⟨Z743,Z1545,(R u120 Z2791 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1041 u116 116),(R u52 Z1830 52),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z343,(R (R Z4105 u100 100) u112 112),Z343,Z343⟩,(R u120 Z1218 120),(R u108 (R u106 Z2155 106) 108),Z3460⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1446 u76 76) u124 124),(R u52 Z2553 52),Z3747⟩,⟨Z776,Z1566,(R u120 Z2839 120),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4041 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u101 Z1898 101),Z3252⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3524⟩,⟨(R Z666 u69 69),Z1503,Z2639,Z3795⟩,⟨Z903,Z1589,(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨Z149,Z4060,Z149,Z149⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z3321⟩,⟨⟨Z471,(R Z4165 u124 124),Z471,Z471⟩,(R (R Z1314 u28 28) u58 58),(R u106 Z2373 106),Z3598⟩,⟨Z702,Z1524,(R (R u52 Z2670 52) u56 56),Z3862⟩,⟨Z944,Z1633,(R u121 Z2979 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3989,(R u1 Z11 1),(R u1 Z11 1)⟩,Z992,(R u106 Z1755 106),(R u121 Z3138 121)⟩,⟨⟨Z291,Z4088,Z291,Z291⟩,Z1188,Z2011,Z3430⟩,⟨(R Z538 u43 43),Z1389,(R (R Z2457 u16 16) u44 44),Z3661⟩,⟨(R Z747 u16 16),Z1550,(R u120 Z2795 120),Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4025 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1874 37),Z3207⟩,⟨⟨(R Z352 u69 69),(R Z4109 u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,(R u106 (R Z2168 u105 105) 106),Z3489⟩,⟨Z631,(R u21 Z1456 21),Z2577,Z3758⟩,⟨Z817,Z1572,Z2849,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u37 Z1907 37),Z3260⟩,⟨⟨(R u1 Z415 1),Z4147,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1274 121),(R Z2325 u105 105),Z3546⟩,⟨Z671,Z1510,(R Z2644 u116 116),Z3817⟩,⟨Z921,Z1596,(R u121 Z2931 121),Z3945⟩⟩,⟨⟨⟨Z156,Z4065,Z156,Z156⟩,(R u21 Z1141 21),Z1958,Z3327⟩,⟨(R Z484 u42 42),Z1335,Z2385,Z3610⟩,⟨Z707,Z1530,(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨Z959,Z1654,(R u121 Z3036 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,Z1765,Z3155⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,Z1196,Z2026,Z3436⟩,⟨Z555,Z1393,(R u57 Z2490 57),Z3668⟩,⟨Z755,Z1556,Z2806,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z3211⟩,⟨⟨Z369,(R Z4133 u112 112),Z369,Z369⟩,(R u120 Z1226 120),(R u108 (R u107 Z2205 107) 108),Z3500⟩,⟨Z647,(R u85 Z1482 85),(R Z2590 u116 116),Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),Z1580,(R u120 (R Z2906 u116 116) 120),(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R u37 Z1915 37),(R u120 Z3292 120)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2343,Z3569⟩,⟨Z690,Z1514,(R u52 Z2650 52),Z3830⟩,⟨Z925,Z1600,(R u121 Z2936 121),(R Z3949 u100 100)⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,Z1154,(R u37 Z1969 37),Z3339⟩,⟨Z502,Z1339,Z2392,Z3615⟩,⟨Z718,Z1537,(R u101 (R u85 Z2745 85) 101),Z3875⟩,⟨Z970,Z1658,(R u121 Z3040 121),(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u116 116),(R u107 Z1808 107),Z3178⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,Z1213,(R u120 Z2053 120),Z3449⟩,⟨Z567,Z1431,Z2541,Z3701⟩,⟨Z772,Z1560,(R Z2829 u56 56),(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,Z1076,(R u101 Z1892 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z401,(R (R Z4138 u112 112) u124 124),Z401,Z401⟩,(R u57 Z1239 57),Z2276,Z3517⟩,⟨Z656,(R u85 Z1493 85),Z2594,Z3773⟩,⟨Z894,Z1585,(R u120 (R Z2910 u116 116) 120),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4056 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2361 106),Z3575⟩,⟨(R Z695 u16 16),Z1518,(R u52 Z2661 52),Z3858⟩,⟨(R Z930 u81 81),(R (R Z1628 u28 28) u64 64),(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4076 u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z3384⟩,⟨(R Z506 u76 76),(R (R Z1363 u28 28) u59 59),Z2424,Z3620⟩,⟨Z722,Z1541,Z2771,Z3880⟩,⟨Z980,(R u37 (R u1 Z1677 1) 37),(R u57 Z3106 57),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z988 u81 81),Z1712,Z3129⟩,⟨⟨Z287,(R Z4085 u112 112),Z287,Z287⟩,Z1180,(R u101 Z1999 101),Z3417⟩,⟨Z518,Z1384,(R Z2432 u112 112),Z3656⟩,⟨Z744,Z1546,(R u120 Z2792 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1046 21),(R u52 Z1837 52),Z3204⟩,⟨⟨Z344,(R Z4106 u100 100),Z344,Z344⟩,Z1219,(R u108 (R u106 Z2156 106) 108),Z3465⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1447,(R u52 Z2554 52),Z3749⟩,⟨Z805,Z1569,(R u120 Z2840 120),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z3253⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,(R u121 Z1265 121),(R u101 Z2311 101),Z3525⟩,⟨(R Z668 u69 69),Z1504,(R Z2641 u116 116),Z3810⟩,⟨Z904,Z1591,(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨Z150,(R Z4062 u124 124),Z150,Z150⟩,(R u21 Z1132 21),(R u101 Z1940 101),Z3322⟩,⟨⟨Z473,(R Z4166 u124 124),Z473,Z473⟩,Z1315,(R u106 Z2374 106),Z3601⟩,⟨Z703,Z1525,Z2700,Z3863⟩,⟨Z945,Z1635,(R u121 (R u106 Z2980 106) 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R u1 Z16 1),(R u1 Z16 1)⟩,Z995,(R u106 Z1756 106),(R u121 Z3143 121)⟩,⟨⟨Z293,Z4089,Z293,Z293⟩,Z1190,Z2016,Z3432⟩,⟨Z550,Z1390,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3663⟩,⟨(R Z748 u16 16),Z1551,Z2797,Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u37 Z1878 37),Z3208⟩,⟨⟨Z359,(R (R Z4111 u100 100) u124 124),Z359,Z359⟩,(R u120 Z1223 120),(R u108 (R u107 Z2201 107) 108),Z3491⟩,⟨(R Z640 u5 5),Z1470,Z2586,Z3759⟩,⟨(R (R Z825 u76 76) u112 112),Z1573,Z2850,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4047 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z3261⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1277 121),Z2329,Z3547⟩,⟨Z678,Z1511,(R Z2645 u116 116),Z3820⟩,⟨Z922,Z1597,(R u121 Z2932 121),Z3946⟩⟩,⟨⟨⟨Z158,Z4066,Z158,Z158⟩,(R u21 Z1142 21),(R u37 Z1960 37),Z3328⟩,⟨Z491,Z1336,Z2386,Z3611⟩,⟨Z709,Z1532,(R u37 (R u21 Z2720 21) 37),Z3870⟩,⟨Z967,Z1655,(R u121 (R u107 Z3037 107) 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,Z1772,Z3158⟩,⟨⟨Z308,Z4093,Z308,Z308⟩,Z1199,Z2029,Z3437⟩,⟨(R u107 Z556 107),Z1421,Z2511,Z3670⟩,⟨Z757,Z1557,Z2823,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4031 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1889 101),Z3227⟩,⟨⟨(R Z375 u16 16),(R Z4134 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u120 Z1227 120),(R u108 (R u107 Z2206 107) 108),Z3501⟩,⟨Z648,(R u85 Z1487 85),(R Z2591 u116 116),Z3763⟩,⟨(R u21 (R u1 Z847 1) 21),Z1582,(R u120 (R Z2907 u116 116) 120),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4051,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),Z1931,Z3294⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1294,Z2344,Z3570⟩,⟨(R Z692 u16 16),Z1515,(R u52 Z2655 52),Z3833⟩,⟨Z926,Z1603,(R u121 Z2938 121),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u85 Z1156 85),(R u37 Z1972 37),Z3341⟩,⟨(R u106 Z503 106),Z1340,(R Z2408 u43 43),Z3616⟩,⟨Z719,Z1538,(R u101 (R u85 Z2746 85) 101),Z3876⟩,⟨Z971,Z1659,(R u121 (R u107 Z3041 107) 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4015,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1038 u116 116),(R u107 Z1809 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z333,Z4100,Z333,Z333⟩,(R u120 Z1215 120),(R (R Z2059 u100 100) u112 112),Z3454⟩,⟨(R (R Z586 u16 16) u28 28),(R (R Z1443 u76 76) u124 124),(R u52 Z2542 52),Z3703⟩,⟨Z773,Z1561,(R Z2830 u56 56),Z3916⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u21 Z1077 21),(R u101 Z1894 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z402,(R Z4139 u112 112),Z402,Z402⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3519⟩,⟨Z657,Z1496,(R u52 Z2600 52),Z3776⟩,⟨Z897,Z1586,(R u120 (R Z2911 u116 116) 120),(R (R Z3937 u76 76) u124 124)⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,Z1128,(R u101 Z1936 101),Z3317⟩,⟨⟨Z462,Z4159,Z462,Z462⟩,(R (R Z1311 u28 28) u58 58),(R u106 Z2362 106),Z3578⟩,⟨(R Z697 u16 16),Z1519,(R u52 Z2662 52),Z3859⟩,⟨(R Z932 u81 81),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 (R Z2945 u105 105) 121),Z3956⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4077,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),(R u101 Z1988 101),Z3395⟩,⟨Z512,(R (R Z1364 u28 28) u59 59),(R u107 Z2425 107),Z3644⟩,⟨Z723,Z1542,(R Z2776 u56 56),Z3881⟩,⟨Z981,(R u37 (R u1 Z1678 1) 37),(R u57 Z3111 57),(R Z3978 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3985,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,Z1724,(R u121 Z3132 121)⟩,⟨⟨Z288,(R Z4086 u112 112),Z288,Z288⟩,Z1182,(R u101 Z2000 101),Z3425⟩,⟨Z520,Z1387,Z2437,Z3658⟩,⟨(R Z745 u16 16),Z1547,(R u120 Z2793 120),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1048 21),(R Z1840 u44 44),Z3205⟩,⟨⟨Z346,(R Z4107 u100 100),Z346,Z346⟩,Z1220,(R u108 (R u106 Z2158 106) 108),Z3467⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u21 Z1449 21),(R Z2566 u58 58),Z3752⟩,⟨Z806,Z1570,(R u120 Z2841 120),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),Z1905,Z3258⟩,⟨⟨(R u1 Z408 1),(R Z4145 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3540⟩,⟨(R Z669 u69 69),Z1506,(R Z2642 u116 116),Z3813⟩,⟨Z906,Z1592,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3943⟩⟩,⟨⟨⟨Z152,Z4063,Z152,Z152⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z3323⟩,⟨⟨Z476,Z4167,Z476,Z476⟩,Z1319,Z2375,Z3602⟩,⟨Z705,Z1527,(R u37 (R u21 Z2710 21) 37),Z3864⟩,⟨Z954,Z1651,(R u121 Z2981 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3993 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),(R u106 Z1758 106),(R u121 Z3144 121)⟩,⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1193,Z2020,Z3433⟩,⟨(R u107 Z551 107),Z1391,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3665⟩,⟨(R Z749 u16 16),Z1553,Z2798,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z3209⟩,⟨⟨Z360,(R Z4112 u100 100),Z360,Z360⟩,(R u120 Z1224 120),(R u108 (R u107 Z2203 107) 108),Z3495⟩,⟨(R Z643 u5 5),(R u85 Z1475 85),(R Z2588 u116 116),Z3760⟩,⟨(R (R Z829 u76 76) u112 112),Z1574,Z2858,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),Z3262⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),Z2332,Z3564⟩,⟨Z681,Z1512,Z2646,Z3823⟩,⟨Z923,Z1598,(R u121 Z2934 121),Z3947⟩⟩,⟨⟨⟨Z159,(R Z4067 u100 100),Z159,Z159⟩,(R u21 Z1143 21),(R u37 Z1961 37),Z3331⟩,⟨(R u106 Z492 106),Z1337,Z2390,Z3613⟩,⟨Z710,Z1533,(R u101 (R u85 Z2736 85) 101),Z3873⟩,⟨Z968,Z1656,(R u121 Z3038 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1029,(R Z1787 u43 43),Z3166⟩,⟨⟨(R Z323 u5 5),(R Z4097 u124 124),(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1204 u56 56),(R Z2034 u56 56),Z3439⟩,⟨(R u107 Z557 107),Z1422,(R u121 Z2516 121),Z3675⟩,⟨Z768,Z1558,Z2824,Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z378 u16 16),(R Z4135 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u120 Z1228 120),(R u107 Z2214 107),Z3505⟩,⟨Z650,(R u85 Z1488 85),Z2592,Z3764⟩,⟨(R u21 (R u1 Z849 1) 21),Z1583,(R u120 (R Z2908 u116 116) 120),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R u120 Z3299 120)⟩,⟨⟨(R Z455 u105 105),(R Z4156 u124 124),(R Z455 u105 105),(R Z455 u105 105)⟩,Z1296,Z2345,Z3572⟩,⟨(R Z693 u16 16),Z1516,(R u52 Z2656 52),Z3835⟩,⟨Z927,Z1605,(R u121 Z2939 121),Z3953⟩⟩,⟨⟨⟨Z179,Z4073,Z179,Z179⟩,(R u85 Z1157 85),(R u101 Z1985 101),Z3372⟩,⟨(R u106 Z504 106),Z1341,(R u107 Z2420 107),Z3618⟩,⟨Z720,Z1539,Z2753,Z3878⟩,⟨Z972,(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R Z1039 u116 116),(R u107 Z1811 107),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,Z1216,(R (R Z2086 u42 42) u43 43),Z3456⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1444 u76 76) u124 124),(R u52 Z2545 52),Z3742⟩,⟨Z774,Z1562,(R u120 Z2837 120),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4037,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1078 21),(R u101 Z1895 101),Z3240⟩,⟨⟨Z403,(R Z4140 u112 112),Z403,Z403⟩,(R u57 Z1245 57),(R u37 Z2285 37),Z3521⟩,⟨Z660,Z1500,(R u52 Z2604 52),Z3784⟩,⟨Z898,Z1587,(R u57 Z2923 57),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1129,(R u101 Z1937 101),Z3318⟩,⟨⟨Z465,Z4160,Z465,Z465⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3579⟩,⟨Z698,Z1520,(R u52 Z2663 52),Z3860⟩,⟨Z936,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u121 Z2977 121),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4078,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z3399⟩,⟨Z513,(R (R Z1365 u28 28) u59 59),(R u107 Z2426 107),Z3645⟩,⟨Z724,Z1543,(R Z2777 u56 56),Z3882⟩,⟨Z982,(R u101 (R u65 Z1692 65) 101),(R u57 Z3112 57),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3987,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,Z1728,(R u121 Z3137 121)⟩,⟨⟨Z290,Z4087,Z290,Z290⟩,Z1187,Z2009,Z3427⟩,⟨(R Z534 u43 43),Z1388,(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨(R Z746 u16 16),Z1548,(R u120 Z2794 120),Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1050 21),(R u37 Z1873 37),Z3206⟩,⟨⟨(R Z349 u69 69),(R Z4108 u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1221 120),(R u106 Z2161 106),Z3488⟩,⟨Z618,(R u21 Z1452 21),Z2573,Z3756⟩,⟨Z811,Z1571,(R u120 Z2842 120),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1084 21),(R u37 Z1906 37),Z3259⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3545⟩,⟨(R Z670 u69 69),Z1507,(R Z2643 u116 116),Z3816⟩,⟨Z920,Z1595,(R u121 Z2930 121),Z3944⟩⟩,⟨⟨⟨Z155,Z4064,Z155,Z155⟩,(R u21 Z1140 21),Z1957,Z3325⟩,⟨(R Z481 u42 42),Z1328,Z2382,Z3606⟩,⟨Z706,Z1529,(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨Z956,Z1653,(R u121 (R u106 Z2982 106) 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3999 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,(R Z1761 u100 100),(R u121 Z3150 121)⟩,⟨⟨(R Z298 u69 69),Z4091,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,Z2022,Z3434⟩,⟨(R u107 Z554 107),Z1392,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3666⟩,⟨Z753,Z1554,Z2804,Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u37 Z1882 37),Z3210⟩,⟨⟨Z366,(R Z4113 u100 100),Z366,Z366⟩,Z1225,(R u108 (R u107 Z2204 107) 108),Z3496⟩,⟨Z645,(R u85 Z1481 85),(R Z2589 u116 116),Z3761⟩,⟨(R u21 (R u1 Z836 1) 21),Z1579,(R u120 Z2887 120),(R (R Z3928 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z3263⟩,⟨⟨(R u65 Z437 65),(R Z4151 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1282 u81 81),Z2333,Z3566⟩,⟨Z688,Z1513,(R u52 Z2649 52),Z3825⟩,⟨Z924,Z1599,(R u121 Z2935 121),Z3948⟩⟩,⟨⟨⟨Z160,(R Z4070 u112 112),Z160,Z160⟩,(R u21 Z1144 21),(R u37 Z1962 37),Z3337⟩,⟨(R u106 Z495 106),Z1338,Z2391,Z3614⟩,⟨Z712,Z1536,(R u101 (R u85 Z2742 85) 101),Z3874⟩,⟨Z969,Z1657,(R u121 (R u107 Z3039 107) 121),(R Z3969 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4011 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1036,(R Z1791 u43 43),Z3168⟩,⟨⟨(R Z326 u5 5),(R Z4098 u124 124),(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1205 u56 56),(R u120 Z2047 120),Z3445⟩,⟨(R u107 Z558 107),Z1425,(R Z2537 u81 81),Z3689⟩,⟨Z771,Z1559,Z2826,Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1891 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z400,(R Z4136 u112 112),Z400,Z400⟩,Z1235,(R u107 (R Z2222 u105 105) 107),Z3515⟩,⟨Z651,(R u85 Z1490 85),(R Z2593 u116 116),Z3769⟩,⟨Z883,Z1584,(R u120 Z2909 120),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4053 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R u120 Z3305 120)⟩,⟨⟨Z459,(R Z4157 u124 124),Z459,Z459⟩,Z1305,(R Z2354 u42 42),Z3574⟩,⟨(R Z694 u16 16),Z1517,(R u52 Z2657 52),Z3854⟩,⟨Z929,Z1606,(R u121 Z2941 121),Z3954⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4074,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z3375⟩,⟨(R u106 Z505 106),Z1353,(R u107 Z2421 107),Z3619⟩,⟨Z721,Z1540,Z2770,Z3879⟩,⟨Z979,(R u37 (R u1 Z1672 1) 37),Z3105,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1040 u116 116),(R Z1814 u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z335,Z4102,Z335,Z335⟩,(R u120 Z1217 120),(R u108 (R u106 Z2154 106) 108),Z3458⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z1445 u76 76) u124 124),Z2548,Z3746⟩,⟨Z775,Z1563,(R u120 Z2838 120),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4038 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1079 21),(R u101 Z1896 101),Z3251⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3522⟩,⟨(R Z665 u69 69),Z1501,(R Z2620 u59 59),Z3787⟩,⟨Z901,Z1588,(R u57 Z2924 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z146,Z4059,Z146,Z146⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z3319⟩,⟨⟨Z470,Z4161,Z470,Z470⟩,(R Z1313 u58 58),(R u106 Z2372 106),Z3596⟩,⟨Z701,Z1521,(R u52 Z2667 52),Z3861⟩,⟨Z941,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u121 (R u106 Z2978 106) 121),Z3959⟩⟩,⟨⟨⟨Z284,(R Z4079 u100 100),Z284,Z284⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z3412⟩,⟨Z515,(R (R Z1366 u28 28) u59 59),(R u107 Z2427 107),Z3652⟩,⟨Z740,Z1544,(R u120 Z2790 120),Z3883⟩,⟨(R Z983 u81 81),(R u101 (R u65 Z1698 65) 101),(R u57 Z3117 57),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
