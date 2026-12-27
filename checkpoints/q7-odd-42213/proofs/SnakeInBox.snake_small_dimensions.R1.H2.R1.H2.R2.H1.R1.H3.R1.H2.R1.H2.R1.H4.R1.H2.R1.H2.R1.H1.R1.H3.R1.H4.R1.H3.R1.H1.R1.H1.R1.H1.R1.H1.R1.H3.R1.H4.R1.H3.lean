import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2570439 : Store4 := (node (node (node (node (node (lf 155655) (lf 3691421747) (lf 843817) (lf 136351522422836)) (node (lf 13892968591) (lf 175925887369248) (lf 141303956054201) (lf 17047576702)) (node (lf 119307280490633) (lf 1712209) (lf 3227941) (lf 119307280490633)) (node (lf 56628540203047) (lf 139103322218701) (lf 3342703) (lf 56628540203047))) (node (node (lf 4630814725) (lf 105015777091735) (lf 139104396091621) (lf 16107044931)) (node (lf 46732801122323) (lf 1630279) (lf 140754602934462) (lf 46732801122323)) (node (lf 85837127663781805736230924) (lf 5839167571) (lf 3424565) (lf 85837127663781805736230924)) (node (lf 792726454291169416) (lf 15101321435) (lf 3383707) (lf 792726454291169416))) (node (node (lf 11208302727) (lf 12685107355) (lf 132507192058031) (lf 139652204838996)) (node (lf 117108257235077) (lf 1477224662940811272) (lf 1157563659344281824) (lf 117108257235077)) (node (lf 1318945) (lf 122610110881991) (lf 3162443) (lf 1318945)) (node (lf 15906250925) (lf 1585320401457348688) (lf 16912678936) (lf 15906250925))) (node (node (lf 92919001325701) (lf 8523341871) (lf 1007667) (lf 15301697636)) (node (lf 14429659287) (lf 14832738501) (lf 3457297) (lf 14429659287)) (node (lf 319523) (lf 6376087579) (lf 3178845) (lf 319523)) (node (lf 12819226791) (lf 1892455) (lf 16643981347) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 1482805) (lf 991333) (lf 123157516910646)) (node (lf 7674566190327676371080) (lf 1614019) (lf 13946306040904549089338) (lf 16913465464)) (node (lf 7969822186296669536392) (lf 7584096337) (lf 3227943) (lf 7969822186296669536392)) (node (lf 100616656707719) (lf 139103053717661) (lf 3252619) (lf 100616656707719))) (node (node (lf 13221568645) (lf 101167352037526) (lf 132507057627309) (lf 2064451)) (node (lf 46730922074117) (lf 127008023109831) (lf 141304359002361) (lf 46730922074117)) (node (lf 8117414157133615939724) (lf 1744981) (lf 3408183) (lf 8117414157133615939724)) (node (lf 10994736881380318609442) (lf 140202833862863) (lf 125353990062096) (lf 10994736881380318609442))) (node (node (lf 13355901063) (lf 4094074925) (lf 140203773452463) (lf 14362173526)) (node (lf 30238247673863) (lf 1695939) (lf 3227907) (lf 30238247673863)) (node (lf 6509830169) (lf 122060287959190) (lf 3342667) (lf 6509830169)) (node (lf 15906218125) (lf 1585320401457250336) (lf 126454307012636) (lf 15906218125))) (node (node (lf 95118293082253) (lf 140200551866551) (lf 2040037) (lf 16913301604)) (node (lf 12282159251) (lf 8707854109071898083468) (lf 3326231) (lf 12282159251)) (node (lf 1351717) (lf 53332555817045) (lf 3408225) (lf 1351717)) (node (lf 1450033) (lf 131407143297191) (lf 17046986878) (lf 1450033)))) (node (node (node (lf 1335443) (lf 1387137825643986964) (lf 925737) (lf 136351656640566)) (node (lf 1543675923) (lf 6778691653) (lf 1720444884832075870) (lf 1543675923)) (node (lf 1270064576834265106) (lf 132506252353743) (lf 3195179) (lf 1270064576834265106)) (node (lf 127005875298439) (lf 69825498701915) (lf 3449251) (lf 127005875298439))) (node (node (lf 7231862348606289805445) (lf 136901614297241) (lf 9298226494919463764140) (lf 123159530176596)) (node (lf 83418980732527781374738436) (lf 581701) (lf 141304358969569) (lf 83418980732527781374738436)) (node (lf 10403111055) (lf 12544200348022960848916) (lf 3350935) (lf 10403111055)) (node (lf 1532079) (lf 14967070935) (lf 85772107743256) (lf 1532079))) (node (node (lf 1677795335) (lf 103915996946589) (lf 141303419363505) (lf 139652339056726)) (node (lf 47832446984199) (lf 5436448837) (lf 3326211) (lf 47832446984199)) (node (lf 15100813469) (lf 119311441764505) (lf 3490133) (lf 15100813469)) (node (lf 4228259887) (lf 9445746397716005191840) (lf 139648446742556) (lf 4228259887))) (node (node (lf 112711552966797) (lf 17114325175) (lf 2072789) (lf 136354877866086)) (node (lf 14429642887) (lf 6375989319) (lf 3473689) (lf 14429642887)) (node (lf 55528894275589) (lf 51132995575837) (lf 3539297) (lf 55528894275589)) (node (lf 91882494582086001678942224) (lf 15503769766) (lf 11275165736) (lf 91882494582086001678942224)))) (node (node (node (lf 2483101701) (lf 1396149973036711958) (lf 876643) (lf 15301640259)) (node (lf 1220629) (lf 125907840311429) (lf 141304358887647) (lf 1220629)) (node (lf 120409073885339) (lf 123709085556881) (lf 3178801) (lf 120409073885339)) (node (lf 26940786663461) (lf 69825364451415) (lf 3219847) (lf 26940786663461))) (node (node (lf 2617434119) (lf 1116994424494424216) (lf 69826438094895) (lf 15772319828)) (node (lf 117108525670547) (lf 663621) (lf 141304224686305) (lf 117108525670547)) (node (lf 999887088542466190) (lf 1540282755446358086) (lf 3506497) (lf 999887088542466190)) (node (lf 3288702989) (lf 17114587351) (lf 125354526933016) (lf 3288702989))) (node (node (lf 2751668233) (lf 4228341815) (lf 9445818464107209818288) (lf 136354475212896)) (node (lf 100615582834835) (lf 14027432133) (lf 3514795) (lf 100615582834835)) (node (lf 88521223381137) (lf 136904298930329) (lf 3424599) (lf 88521223381137)) (node (lf 7449600047) (lf 106993846205060452603936802) (lf 15302156388) (lf 7449600047))) (node (node (lf 11745239183) (lf 175926021685296) (lf 2039929) (lf 16644923512)) (node (lf 1261021641035644936) (lf 14027448463) (lf 3440925) (lf 1261021641035644936)) (node (lf 125905424130181) (lf 123709890977949) (lf 3342697) (lf 125905424130181)) (node (lf 132503030833321) (lf 843877) (lf 139649252048936) (lf 132503030833321))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 8121098341) (lf 16912908340)) (node (lf 927837190414786694) (lf 565315) (lf 140754200232120) (lf 136355548954736)) (node (lf 6789122479188201341064) (lf 6510223439) (lf 3309861) (lf 6789122479188201341064)) (node (lf 56628540137479) (lf 123709890863261) (lf 3482023) (lf 56628540137479))) (node (node (lf 9463472261) (lf 855785096552431766) (lf 132507057823917) (lf 16107724912)) (node (lf 29139004497941) (lf 5839118407) (lf 1153061708313116862) (lf 29139004497941)) (node (lf 6936696433977169445004) (lf 5704933395) (lf 3506485) (lf 6936696433977169445004)) (node (lf 828755251310133384) (lf 123710025162959) (lf 3441023) (lf 828755251310133384))) (node (node (lf 13355786375) (lf 104466222637210) (lf 140203907735759) (lf 123159664394326)) (node (lf 1237015) (lf 12175328519692063703106) (lf 3162371) (lf 1237015)) (node (lf 2214830105) (lf 119311441649815) (lf 3244363) (lf 2214830105)) (node (lf 12684992677) (lf 12986944728738600452128) (lf 100066027552796) (lf 12684992677))) (node (node (lf 92919001391241) (lf 69823216705591) (lf 679987) (lf 15772450916)) (node (lf 100615582834823) (lf 13758931085) (lf 3178773) (lf 100615582834823)) (node (lf 811043) (lf 14967087323) (lf 3277149) (lf 811043)) (node (lf 12819226767) (lf 7449927751) (lf 16644333688) (lf 12819226767)))) (node (node (node (lf 1204359) (lf 33538661720085) (lf 827433) (lf 125356540198966)) (node (lf 7674638256168252850316) (lf 1630403) (lf 141304224522429) (lf 139654620758136)) (node (lf 7969822190145161576584) (lf 6510223377) (lf 3309863) (lf 7969822190145161576584)) (node (lf 127005875314855) (lf 139103053652125) (lf 3375481) (lf 127005875314855))) (node (node (lf 11074117765) (lf 104465886920854) (lf 139104127590573) (lf 2064579)) (node (lf 46732801155093) (lf 127008023044231) (lf 141304359002353) (lf 46732801155093)) (node (lf 8117414157133615890572) (lf 1531274456545771588) (lf 3424567) (lf 8117414157133615890572)) (node (lf 1433773) (lf 15101321423) (lf 131951059927056) (lf 1433773))) (node (node (lf 13356032135) (lf 4094074909) (lf 8855513644349823500462) (lf 131955757547606)) (node (lf 47830433718279) (lf 1794243) (lf 3252619) (lf 47830433718279)) (node (lf 6509830161) (lf 118761685827734) (lf 3375445) (lf 6509830161)) (node (lf 8707709976289488437388) (lf 1585320401323032608) (lf 131951865233436) (lf 8707709976289488437388))) (node (node (lf 112710479126669) (lf 17114325179) (lf 2040021) (lf 139653278580836)) (node (lf 14429642899) (lf 5436465223) (lf 3375385) (lf 14429642899)) (node (lf 55528894308389) (lf 53332555767885) (lf 3440993) (lf 55528894308389)) (node (lf 3288719377) (lf 15973802182) (lf 116559507521576) (lf 3288719377)))) (node (node (node (lf 1597587) (lf 1387141674136010772) (lf 991273) (lf 16912924726)) (node (lf 1812127763) (lf 5704818693) (lf 1720444884832075838) (lf 1812127763)) (node (lf 10537361555) (lf 123709085573265) (lf 3244331) (lf 10537361555)) (node (lf 6715398561535624495238) (lf 53332690001999) (lf 3506553) (lf 6715398561535624495238))) (node (node (lf 1105927) (lf 101716973658265) (lf 1957999) (lf 125358553464916)) (node (lf 86321931657363) (lf 4765294601) (lf 141304358904033) (lf 86321931657363)) (node (lf 14966546583) (lf 1531274456545656852) (lf 3375425) (lf 14966546583)) (node (lf 1053944579064430754) (lf 17114587355) (lf 100065759117336) (lf 1053944579064430754))) (node (node (lf 13745036271621) (lf 139100905906333) (lf 1153054011731837136) (lf 125359358771296)) (node (lf 10256777027746147745798) (lf 6241787981) (lf 3350935) (lf 10256777027746147745798)) (node (lf 10805780625) (lf 136904298930391) (lf 3539285) (lf 10805780625)) (node (lf 7449485359) (lf 9445746397716005126304) (lf 1597603) (lf 7449485359))) (node (node (lf 918828891648401540) (lf 17114325167) (lf 2072757) (lf 16913317990)) (node (lf 14429905047) (lf 7449731143) (lf 3490073) (lf 14429905047)) (node (lf 88255274378863047984037892) (lf 12839366271999406604316) (lf 3309923) (lf 88255274378863047984037892)) (node (lf 97318524493969) (lf 130857387475110) (lf 131952670539816) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 1396146124410372118) (lf 1007723) (lf 15302418532)) (node (lf 15944596496403) (lf 1026937276964839618) (lf 141304358887615) (lf 15944596496403)) (node (lf 981886983818403986) (lf 132505178579089) (lf 3211569) (lf 981886983818403986)) (node (lf 101716705222823) (lf 69825364418639) (lf 3342715) (lf 101716705222823))) (node (node (lf 4764917767) (lf 1531963) (lf 110620845065368920025317422) (lf 131955623329876)) (node (lf 86321931657349) (lf 5436383241) (lf 141303956250849) (lf 86321931657349)) (node (lf 999903581619568790) (lf 1540282755446358038) (lf 3522881) (lf 999903581619568790)) (node (lf 4094009381) (lf 17114587343) (lf 126454038577176) (lf 4094009381))) (node (node (lf 92918464454791) (lf 8523341883) (lf 1153054011731607728) (lf 16913268832)) (node (lf 118207768879251) (lf 14832771277) (lf 3547567) (lf 118207768879251)) (node (lf 123705863938201) (lf 1117015867454570708) (lf 3473751) (lf 123705863938201)) (node (lf 11879702695) (lf 1876069) (lf 15436374118) (lf 11879702695))) (node (node (lf 13892722831) (lf 175926021685280) (lf 3080313) (lf 2064491)) (node (lf 1261025489527685128) (lf 14966972615) (lf 3490077) (lf 1261025489527685128)) (node (lf 99517413499013) (lf 121510733455517) (lf 3244399) (lf 99517413499013)) (node (lf 132503030833297) (lf 925799) (lf 116560312827956) (lf 132503030833297))))) (node (node (node (node (lf 1106053) (lf 3557187603) (lf 925797) (lf 116560447045686)) (node (lf 82209907429036952849072136) (lf 680003) (lf 8523833435) (lf 16913399920)) (node (lf 7969714099905612644488) (lf 53331750412305) (lf 3162407) (lf 7969714099905612644488)) (node (lf 88859811084653856798556166) (lf 139103322218653) (lf 3391859) (lf 88859811084653856798556166))) (node (node (lf 10000343173) (lf 104465954168998) (lf 139104396091597) (lf 16643981379)) (node (lf 46731190542357) (lf 6912925767) (lf 1153061708313116862) (lf 46731190542357)) (node (lf 8117288054694580748428) (lf 6107619411) (lf 3522869) (lf 8117288054694580748428)) (node (lf 828759099802173576) (lf 140202833862871) (lf 3539327) (lf 828759099802173576))) (node (node (lf 11208351879) (lf 1548349) (lf 140203907735727) (lf 125358687682646)) (node (lf 30238247673875) (lf 1695949) (lf 3187075) (lf 30238247673875)) (node (lf 6509830173) (lf 122060287959238) (lf 3260747) (lf 6509830173)) (node (lf 15906218149) (lf 1585320401457348640) (lf 116558702215196) (lf 15906218149))) (node (node (lf 42333143965709) (lf 69823216672815) (lf 1666398938913718322) (lf 131956697071716)) (node (lf 118207768879239) (lf 15906611405) (lf 3211543) (lf 118207768879239)) (node (lf 1351843) (lf 122060556427418) (lf 3318163) (lf 1351843)) (node (lf 16040583343) (lf 6912794663) (lf 2064419) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 1387141674136125476) (lf 991345) (lf 12214689846)) (node (lf 7674638256168252850312) (lf 1613893) (lf 1153060608667254972) (lf 17047715966)) (node (lf 7969822190145161560200) (lf 7583965201) (lf 3326247) (lf 7969822190145161560200)) (node (lf 127004935774343) (lf 1826911) (lf 3408249) (lf 127004935774343))) (node (node (lf 13221601413) (lf 101717107875993) (lf 139104127393965) (lf 17047249022)) (node (lf 46732801187861) (lf 963883583311200390) (lf 141304359002337) (lf 46732801187861)) (node (lf 10805797015) (lf 1531274456545771540) (lf 3506487) (lf 10805797015)) (node (lf 1417379) (lf 17114603743) (lf 136349106503696) (lf 1417379))) (node (node (lf 7305658333200028598407) (lf 103916399665309) (lf 9372026984762365821102) (lf 136353804124246)) (node (lf 47832447000599) (lf 1053962173398220994) (lf 3260675) (lf 47832447000599)) (node (lf 10805813401) (lf 122060220711062) (lf 3391829) (lf 10805813401)) (node (lf 1433647) (lf 9445746397716005191888) (lf 136349911810076) (lf 1433647))) (node (node (lf 95118293049477) (lf 12819292335) (lf 2039989) (lf 15435915366)) (node (lf 118209782145171) (lf 6376005711) (lf 3408153) (lf 118209782145171)) (node (lf 29140078338053) (lf 53332555767837) (lf 3490145) (lf 29140078338053)) (node (lf 7583703081) (lf 15973802150) (lf 125355600674856) (lf 7583703081)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 13282196226605658701864) (lf 14227767363)) (node (lf 5570224147) (lf 55531042086981) (lf 1720444884831944766) (lf 5570224147)) (node (lf 12550643867) (lf 132505178595473) (lf 3309867) (lf 12550643867)) (node (lf 8486322024707295297670) (lf 69825498701911) (lf 3539321) (lf 8486322024707295297670))) (node (node (lf 1543577607) (lf 136901614182553) (lf 69826438291535) (lf 126458065109076)) (node (lf 117108257235091) (lf 663623) (lf 141304224751857) (lf 117108257235091)) (node (lf 12819062927) (lf 1761367) (lf 3408193) (lf 12819062927)) (node (lf 1417261) (lf 140202699579599) (lf 116558433779736) (lf 1417261))) (node (node (lf 1677795333) (lf 1135011022429913260) (lf 1153054011731837104) (lf 126458870415456)) (node (lf 10256777044238822162438) (lf 5436448781) (lf 3416479) (lf 10256777044238822162438)) (node (lf 15100813465) (lf 123709622509721) (lf 3359063) (lf 15100813465)) (node (lf 4228243495) (lf 9445746397715736690848) (lf 14228414548) (lf 4228243495))) (node (node (lf 1171471) (lf 4228358177) (lf 1876181) (lf 16107044971)) (node (lf 1253401) (lf 14027448519) (lf 3522841) (lf 1253401)) (node (lf 95119098552453) (lf 12839352759550854397980) (lf 3342691) (lf 95119098552453)) (node (lf 132503030849705) (lf 130857387475110) (lf 136350717116456) (lf 132503030849705)))) (node (node (node (lf 2483200005) (lf 1396149973036613654) (lf 1941739) (lf 15435874371)) (node (lf 29138736029715) (lf 954875284410613892) (lf 140754603065566) (lf 29138736029715)) (node (lf 33537319477269) (lf 132506252353681) (lf 3375413) (lf 33537319477269)) (node (lf 101716168319113) (lf 123710025195735) (lf 3416479) (lf 101716168319113))) (node (node (lf 4765048839) (lf 4228341787) (lf 140203907735783) (lf 136353669906516)) (node (lf 99516339658901) (lf 565257) (lf 1157564759124345056) (lf 99516339658901)) (node (lf 999903581619536014) (lf 1540278906820018198) (lf 3547567) (lf 999903581619536014)) (node (lf 11879686309) (lf 1843297) (lf 131951596797976) (lf 11879686309))) (node (node (lf 92919001325703) (lf 4228309039) (lf 1153054011597390000) (lf 139653010145376)) (node (lf 10268893319) (lf 15906513101) (lf 3383707) (lf 10268893319)) (node (lf 123705863938193) (lf 1117012018962530456) (lf 3490135) (lf 123705863938193)) (node (lf 12819243183) (lf 6778560549) (lf 1925283) (lf 12819243183))) (node (node (lf 11745222791) (lf 1441185969645944864) (lf 17249018073) (lf 2064619)) (node (lf 1261025489527668744) (lf 16040714439) (lf 3522845) (lf 1261025489527668744)) (node (lf 8412526040113556504708) (lf 139103053766813) (lf 3285391) (lf 8412526040113556504708)) (node (lf 132503030800529) (lf 991335) (lf 123157382692916) (lf 132503030800529))))) (node (node (node (node (lf 1335429) (lf 3691405331) (lf 7584129065) (lf 117659958689846)) (node (lf 6493974569610265067656) (lf 811075) (lf 8523833403) (lf 139654083887216)) (node (lf 7969822190145161576596) (lf 6510223437) (lf 3211559) (lf 7969822190145161576596)) (node (lf 127005338443943) (lf 121510330736797) (lf 3539315) (lf 127005338443943))) (node (node (lf 11074084997) (lf 104465954168982) (lf 139104396091565) (lf 16644595832)) (node (lf 29138736029701) (lf 5839052807) (lf 140203706269886) (lf 29138736029701)) (node (lf 8117414157133615939732) (lf 5839151123) (lf 3359031) (lf 8117414157133615939732)) (node (lf 828759099802157192) (lf 15101321431) (lf 117657408552976) (lf 828759099802157192))) (node (node (lf 13355835527) (lf 4094124085) (lf 140203773452495) (lf 126458199326806)) (node (lf 47830433718291) (lf 1679555) (lf 3195139) (lf 47830433718291)) (node (lf 2214797329) (lf 999917878962077846) (lf 3293515) (lf 2214797329)) (node (lf 12684992653) (lf 12986944728738600452128) (lf 125354795368476) (lf 12684992653))) (node (node (lf 86321394720901) (lf 12819325111) (lf 2072825) (lf 136354743648356)) (node (lf 118209782161559) (lf 15906480269) (lf 3277079) (lf 118209782161559)) (node (lf 1368227) (lf 1810525) (lf 3375457) (lf 1368227)) (node (lf 16040452239) (lf 61029808136231) (lf 2064547) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 1387141674136125460) (lf 8121098281) (lf 131953610063926)) (node (lf 7674638256168252833928) (lf 5704884293) (lf 2089087) (lf 7674638256168252833928)) (node (lf 1269787) (lf 62128917192721) (lf 3162411) (lf 1269787)) (node (lf 127005875364007) (lf 53332690034775) (lf 3424633) (lf 127005875364007))) (node (node (lf 11074183301) (lf 136901614297257) (lf 8855504637150434525356) (lf 117661971955796)) (node (lf 46732801122309) (lf 1035941177349128326) (lf 141304358969585) (lf 46732801122309)) (node (lf 14966595735) (lf 1531270608053633044) (lf 3522871) (lf 14966595735)) (node (lf 1925293) (lf 140202699612375) (lf 16912613392) (lf 1925293))) (node (node (lf 1122313) (lf 139100906021021) (lf 1974385) (lf 16913186902)) (node (lf 47832446984211) (lf 1679437) (lf 3293443) (lf 47832446984211)) (node (lf 10805813393) (lf 123709622509781) (lf 3424597) (lf 10805813393)) (node (lf 3288719399) (lf 8302034753247350751392) (lf 16912711708) (lf 3288719399))) (node (node (lf 112710479093893) (lf 140200551833775) (lf 2072805) (lf 131956831289446)) (node (lf 12282159239) (lf 7449747535) (lf 3424537) (lf 12282159239)) (node (lf 55528894341157) (lf 53332555702301) (lf 3514795) (lf 55528894341157)) (node (lf 7583703057) (lf 130857387475110) (lf 126455112319016) (lf 7583703057)))) (node (node (node (lf 1089541) (lf 1396149973036711974) (lf 909419) (lf 14228676692)) (node (lf 84672462880915) (lf 117111747289221) (lf 1720444884026638398) (lf 84672462880915)) (node (lf 14698127515) (lf 132506252353741) (lf 3326251) (lf 14698127515)) (node (lf 1384489) (lf 69825498701903) (lf 3187075) (lf 1384489))) (node (node (lf 2617319431) (lf 1116994424628740264) (lf 69826438291503) (lf 14227955796)) (node (lf 99516339626131) (lf 581641) (lf 141304224751841) (lf 99516339626131)) (node (lf 14966546575) (lf 52232641372183) (lf 3440961) (lf 14966546575)) (node (lf 3288703013) (lf 14967038159) (lf 123155503644696) (lf 3288703013))) (node (node (lf 1677860873) (lf 1564735) (lf 1085498367919390896) (lf 131956428636256)) (node (lf 10268893331) (lf 6241755205) (lf 3449251) (lf 10268893331)) (node (lf 15100813457) (lf 136903762043033) (lf 3408215) (lf 15100813457)) (node (lf 7449468967) (lf 9445746396616225063072) (lf 15301640227) (lf 7449468967))) (node (node (lf 9731956871) (lf 1441185969645944864) (lf 1876149) (lf 16643981419)) (node (lf 1261025489527685140) (lf 16040730831) (lf 3277083) (lf 1261025489527685140)) (node (lf 125905692598437) (lf 139103322218715) (lf 3309929) (lf 125905692598437)) (node (lf 97318390276241) (lf 8121016421) (lf 16912810024) (lf 97318390276241)))) (node (node (node (lf 4630683653) (lf 105015777091751) (lf 1958123) (lf 15436636262)) (node (lf 46730922074131) (lf 1026937276495052932) (lf 140754603065534) (lf 46730922074131)) (node (lf 85837127663781805736280084) (lf 1080987069898670284) (lf 3391797) (lf 85837127663781805736280084)) (node (lf 828759099802173604) (lf 140202833862875) (lf 3359103) (lf 828759099802173604))) (node (node (lf 79187223900077411688054791) (lf 12819341499) (lf 132507192058063) (lf 16913170516)) (node (lf 117108525703317) (lf 663561) (lf 1157564758855909600) (lf 117108525703317)) (node (lf 999903581216882830) (lf 1540282755446259734) (lf 3375433) (lf 999903581216882830)) (node (lf 12685025453) (lf 53332690051105) (lf 136349643374616) (lf 12685025453))) (node (node (lf 92918464454789) (lf 8523341879) (lf 1007699) (lf 126459138850916)) (node (lf 12282175639) (lf 14027432077) (lf 3457287) (lf 12282175639)) (node (lf 303139) (lf 1117015867454554264) (lf 3539287) (lf 303139)) (node (lf 11879702671) (lf 129757741613220) (lf 16107462768) (lf 11879702671))) (node (node (lf 13892706439) (lf 175926021586976) (lf 17249018041) (lf 17046683755)) (node (lf 119309428007063) (lf 16040714383) (lf 3178789) (lf 119309428007063)) (node (lf 1368103) (lf 139103322218709) (lf 3309935) (lf 1368103)) (node (lf 1080961229026328720) (lf 8121016361) (lf 125356405981236) (lf 1080961229026328720))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce2244c41b0911 0x16442b542a5854a 0xc8419d456b89de 0x1a4622f84948d1f) (w 0x804349c0ab041d 0x1a5e1da83448d2b 0x149a34cc5a10aa9 0x1a76275869b8b42)) (q (w 0x2ac10080f70432 0x1a8606680f68d3f 0x862351c69909d5 0x168c296849508c2) (w 0x15642ae84d709b2 0x1a9e231833a8d4b 0xd22354c2010431 0x16842cf46ab81c2))) (q (q (w 0x44c05b81228d5b 0x78410f8194816f 0x11b423986888d5f 0x167c2d0858a8d63) (w 0x16842a546b388f6 0x164427c46b58aaa 0x167429a45218a42 0x1ae62d085668d6f)) (q (w 0x1af61e486bb8b3e 0x88a35ac6b5065d 0x9c411346bf84e2 0x1b0e2ce854c8d83) (w 0x1ae42aa46c58ad2 0x15b2363c3c30d73 0x1b2629c856d8ade 0x9dc35bc6b70a3d)))) (q (q (q (w 0x13e42c8854e8d97 0xd22198c1210662 0x117c24844f9874e 0x1b3612f84948a9f) (w 0x14ca367c5a10a65 0x53409c46d18d36 0x1b5610082108da7 0x1b5e23684670c05)) (q (w 0x13ea36cc4210919 0x11c431e44d989b2 0x17ea36dc46709f7 0xf2236ec47308e2) (w 0x15942a346df8ace 0x1b860d482c30a2a 0x145a371c257044d 0x163228bc1a909a6))) (q (q (w 0x1b5423d851f0b3a 0x1b9e0c482228dcb 0x13a2374c3b90d55 0x167428f44e989a6) (w 0x178c31380148dd7 0x17c4116860c8c4f 0x8b411a86108ddb 0x1bc6212848c8ddf)) (q (w 0x15bc29146f38716 0x84437bc5510deb 0xf2a37cc201065e 0x9a40d946fb8d8a) (w 0x1b3e367859e84d3 0xcca37ec6b70501 0x15bc2a846fb8df6 0x14dc2c8858e8aa3))))) (q (q (q (q (w 0xcbc361858c8b1f 0xd1a37fc32108f6 0x121424a4347874e 0x1c0e1c083cc8e03) (w 0x6a2382c463065d 0x1a4419d45158a2a 0x1c26368827a8e0f 0x1c2e26e85270435)) (q (w 0x1c360a0804f0219 0x52387c25f042d 0x85a388c0bb0166 0x432384c25f0e12) (w 0x51438447138176 0x118c10747098496 0x168c2c8852a8e2b 0x144c2c484c88e2f))) (q (q (w 0x80410647198006 0x1c761ca83388e37 0xd9238fc4670b81 0x9fa390c11706fa) (w 0x80410b472384be 0x93c12981b28e4b 0x134626984d0849f 0x14b4269c56f0ab9)) (q (w 0x1ca612f87248e4f 0x1cae1b680ad0659 0x1272396c3090791 0xc8419c472f8772) (w 0x83c35b827a8e63 0x52418483ca8e67 0xbd421482cc8e6b 0x10a6145845b08aa)))) (q (q (q (w 0x114a39bc21f093d 0x12720e0c45b0382 0xab21a0c4830682 0x64a39cc49d05f6) (w 0x86a39dc1db0336 0x80419f873d8e4e 0x136c27a473f819a 0x1d061d8834889eb)) (q (w 0xa3a1c2910665 0x10c2264c4cb0992 0x10c622a845b05ba 0x132e2f684110cc9) (w 0x4ea3a2c30108b5 0x136c2974747822a 0x1d260c381b28a5f 0x14923a5c0ab0da9))) (q (q (w 0x1c640d444db89b6 0x144e28981a88a4b 0x135427682bf01f9 0xa4419986fb0a9a) (w 0x104420586648e33 0x150e2a182c28e9b 0x936128824d0365 0x180c14880ab0df5)) (q (w 0x12a433542518cd2 0x12bc342474f8cd2 0x12d434344af8952 0x10143a8c4af0d1a) (w 0x1d14342474f8e9e 0x19a40a4840504a2 0x64c236819b08ce 0xd0424f821f03c2)))))) (q (q (q (q (q (w 0x1a32128c04b02ce 0x1d3c128874588ce 0x1d4e08b836484a3 0x1d5621884290766) (w 0x1d543abc4050d09 0x19a42e781930336 0x119c0f0821f0cfa 0x59c3a28341093e)) (q (w 0xdb41b383e90096 0x66e1f482510e9e 0x94628f859d09d9 0x17ca0cdc4690335) (w 0x1c1410845f38e9a 0x135626a851f0a9a 0x132a28fc0fd09da 0x2ac10844cb880a))) (q (q (w 0x1d36202860a8a9b 0x167c38784610d99 0xf242b384dd0a4e 0x454121459f8292) (w 0x3f42b583ca8487 0x1c9434e80fc8d9b 0x118424a474f8156 0x1b0c27647558e1e)) (q (w 0x1d6e1b5832a8eb3 0x1d7629387250dad 0x1d7e309825f02fe 0x130e26284c30005) (w 0x1316100846d0c05 0x1d8614884690cd1 0xe340d384810691 0x30c0b486910bee)))) (q (q (q (w 0x1534197804f00b2 0x180c055874f0d3e 0x135c2d1876108da 0x5240bf870f0a56) (w 0x7a4262861304be 0x1474299854b04fe 0x97c0a4875f09ba 0x173a240c19b0c26)) (q (w 0xe341b3836d0ea6 0xb742cf83cb059a 0x7a422a845b0602 0xa2c299856704fe) (w 0x131612f81490cfa 0x120426284dd0eb9 0xfa40bf861304be 0x66e0cd86850552))) (q (q (w 0x2ac148816b0a3d 0x16423486d70cd2 0x131620586688903 0x66c0c584810bed) (w 0x1014334419b8292 0x66c28fc4690903 0x1b5c0b586688337 0x119c0cd452b88d2)) (q (w 0xdb4196419b8e3e 0xcf434c851c8b3f 0x1d3e19080cd0e96 0x1a3425284110ea1) (w 0xa8419c871d071a 0x16407e44a587d2 0x155426e84eb00b3 0x87c2fb8149094a))))) (q (q (q (q (w 0xa843a786130316 0xcf210fc0ab0642 0xc8406686a10d46 0x1a3413884a48e9f) (w 0x62c2fb83210e3a 0x2ac0a4874f0c26 0xdb41e244a58542 0x80439e833c8ea7)) (q (w 0xe5424a473d819a 0x89c12b82710d1a 0x11840a480f70186 0x13ac28e85a30a9a) (w 0x15542ac84dd09ae 0x14ac10f84a50156 0x1cf4309818b0bee 0xa8432783210dae))) (q (q (w 0x66e0cd871f02fe 0x3da10fc0c3067d 0x13ba252c32d0eb2 0x59c39d44d78b22) (w 0x13be190871c89bb 0xab20cdc4670335 0x80410d42ad8516 0x155605380fc8a57)) (q (w 0x66e233819b0c7d 0x3dc27986f5041d 0x164635c83c88ab3 0x25a045c1fb0115) (w 0x2e605c85a38226 0x83a0cdc46b0335 0x1b241e546f588c2 0x11a426285f68d93)))) (q (q (q (w 0x1cf60c5873b88ce 0x1d761b6814d0b9d 0x2323afc4670cf9 0x804384476180c6) (w 0x15bc29687288e13 0x1a342aec4ef0aba 0x157439c868c8ec7 0xa2c150817f0c9e)) (q (w 0x184c36b83e90096 0x119c235863f0e7a 0x6ac21887568abb 0x120c11a84dd0326) (w 0x12c0b3855d06ae 0x19f439e819b07d2 0x157623384690cd2 0x1aaa3b2c40b0bed))) (q (q (w 0x11a42624767871a 0x23a3b4c467098b 0x5f401585cf02b2 0x18c0d38709038a) (w 0x1a142d781fd08ae 0x5fc18083090616 0xf220e2c20902ce 0x14fc2b382c10e1a)) (q (w 0x149c2e785a10e22 0x59c0bf87290e12 0x714025828b0542 0x11f423f87690bee) (w 0x19a4235863f0522 0x1d9c233861308d2 0x1ba434641c588fa 0x119c0cd83e9038a))))))) (q (q (q (q (q (q (w 0x157423e86d70e7a 0x1d8c20284ae8337 0x18fc2ae819b0c9e 0x11a423586130cd2) (w 0x5fc36b873d08ce 0x90412a419b8542 0x90606f86c0838b 0x1a1a12ac1fd0ec1)) (q (w 0x19ac0d584070862 0x119c23481930bf2 0x120c118823509ba 0x59c32e868106b2) (w 0xd061a087388583 0x8d40c944078516 0x127c0f084070462 0x64e02581670582))) (q (q (w 0x7861f483ad0939 0x1824321873f0bf9 0x12741c681e10b6e 0x66c23682a102fe) (w 0x1cdc1f4872f07d2 0x12c145834107d2 0x66c0c9874507d2 0x12dc346419387d2)) (q (w 0x7860c9819b0cba 0x78425484b10cb5 0x11520c9c19b0326 0xd120f0c45b05ba) (w 0xeb425042318746 0x12402582288583 0xd0617e844c8097 0x101e21a84370dc1)))) (q (q (q (w 0xf52218c31107a9 0x94083445b874e 0x12ec24140258216 0x11fe15083f088fb) (w 0x63c11244a982fe 0x137634c858a895f 0xfc2293c115024d 0x1344001453f8086)) (q (w 0x157603c813c89a3 0x9a22d0c0770119 0x1b3c24b426984de 0x16de1d2834884df) (w 0x9fa29dc53d0a75 0x9fa2fcc47b0b1e 0x9ac25045fd8a76 0xa4433446098366))) (q (q (w 0x112e20f844a8cbb 0xa6a157c28b055d 0xa2414e429b8512 0xa26144829e853b) (w 0x11320cac1670329 0x1074217429f883e 0x5960b2817c883b 0xd020bec1670d5d)) (q (w 0x5840c24341883e 0x61620b843a82c3 0x5ca1ecc41907b1 0x6bc214415f82be) (w 0x6be20b840682e7 0xa203c4cf0005 0x1334001441f898e 0xfe26f803e8007))))) (q (q (q (q (w 0x6a2214c50f0351 0x150416141a98a22 0x10ee2a282c2885f 0xb0a226c5470585) (w 0x15d41ec42c38a92 0xf662b983d8898f 0x1192266c58508c9 0x166c24444658b0e)) (q (w 0x13362ce84cc8913 0xfa267c58309c1 0x15bc279403f8b06 0x138629e84fc89bf) (w 0x10a2279c5970a09 0x165c21744298b2e 0x107e2cc841e885f 0x14020d4c5990351))) (q (q (w 0x162428444fd8b12 0xe2be80028a03 0x101a21dc57d0875 0x159422644078aca) (w 0x1416298850c889b 0x52164c2c90029 0xb1c00a428b8516 0xb2e1658014858f)) (q (w 0x52284c61b0029 0x18ac00a450d8c2e 0x144631680148a1f 0x52298c6230029) (w 0x4c16640158c3e 0x14f62e982cc8027 0xb32004c0090599 0x177429e400f801e)))) (q (q (q (w 0x131e0b184c6859b 0x14220b1c16307b1 0x175428643d98bb2 0x14362f3850e8a13) (w 0x14c2287c5e90a21 0x176c00a45118bbe 0x14c612585ce802b 0x149610282030a49)) (q (w 0x2400780130c4d 0x62c1f8453d8cf2 0x151629782188a83 0x151e0d181bd02c9) (w 0x13222a4c269044d 0xcec19f8327054e 0x15be204866a8acb 0x18ca2b9c4090c15))) (q (q (w 0x100c34245758812 0xc441e644038cd2 0x15f620485fe879b 0x11ea2c1c4090cd1) (w 0x62c1f645858b1e 0x8322c4c43d0b0f 0x294199458f8dfa 0x16663ac83328b2f)) (q (w 0x1c14107459b81fa 0x13222cec6eb0d86 0xe4438045d3818a 0xc27380d48bbb) (w 0x186e1d887208c2f 0xe442ee86bb0789 0x81c10c461f86d2 0x18ae1d7853c8c47)))))) (q (q (q (q (q (w 0x85a316c4630431 0x3c28746af88c2 0x174a287c6810012 0x3c431345d38192) (w 0x74c24946bb81d6 0x7440e786af03a2 0x1b3e255849c8d5f 0xb0a37ec2710941)) (q (w 0x12ac25044e989d2 0x1c1627a85948e03 0xdd2384c3b90d19 0x13242b1809f0136) (w 0x124204dc5430876 0x12521bac41b082e 0x12422b1c25b090e 0xbbe1cb83c905de))) (q (q (w 0x25604f80950659 0x24009800f07b1 0xb46168832a8e1b 0x1284253843d0981) (w 0x1c46079822a8983 0x124a390c57b0309 0xb840184487890e 0x135c29b827a8e6f)) (q (w 0x9be137827e8e73 0x1cf61c5837d0a79 0x128239fc43d0939 0xe44226475984e6) (w 0xe442a14761872e 0x4c2874391872e 0xaa41f9450f8d02 0x1ab43aa4681887e)))) (q (q (q (w 0x1d8e2d284968eab 0x1b023b3c433092d 0x15ac1e4476981e6 0x1b14196456b81fa) (w 0x12740f2844a8d8b 0x9cc24f444b8942 0x12be13684ae8ed7 0x60612e8181042d)) (q (w 0x3f23b6c4090bd9 0xaf407e42bb8576 0x1dc620485c68edf 0x1dce361858d08f5) (w 0x123c1f5819307d9 0x1d4e0a287528eeb 0x1dde1aa80e109f1 0xd22020c0410a7d))) (q (q (w 0x39c1a5453f81ce 0xd2417d82ae8ef3 0xff42f742fb8696 0x1df6361872a8ef7) (w 0x66e1f5819b07d9 0x13422cbc2910b2d 0xb0c2b280c70196 0x43c08f477f8a86)) (q (w 0x4bc0998124821f 0x4ce3598492825f 0x11ea359c0cd0679 0x1a6c2c544dd89ba) (w 0x8043c0c21908f6 0x1e16100820e8f07 0x1c4a3c3c4670c51 0xd5c355471380c2))))) (q (q (q (q (w 0x1e260a480f68d57 0x1e2e052836d0665 0x1a961ca825f0d49 0x83a3c6c3950ea5) (w 0x162c23d478f8dee 0x11bc20486188f23 0x12e418e83d28f27 0x18943c986288f2b)) (q (w 0x137419e47878f0e 0x1ba61a886e889bb 0x157a3c9c0ad041d 0x148408f45458a8a) (w 0xd4c27c4521841e 0x54c031810289f3 0x1e6612f84928f2f 0x1e6e1a280490691))) (q (q (w 0xf423cec18d07e1 0x97c10c479f82a2 0x1d409e47a18402 0x11843c047a384ae) (w 0x1e0610084cc88c3 0x11ea3cec2ab0f39 0x161414047a58b26 0x11660ee84588b0b)) (q (w 0xd923d3c14301ed 0x1e3c19747a9873a 0x1eae12f82788f1f 0x125a3b1c52f0ec5) (w 0x1ac04746bd8d7a 0x51413d47ad8636 0x8a23d8c2570f5f 0x8a23d9c18b045a)))) (q (q (q (w 0x9c411547b58316 0x1ee607382268f6f 0xf3a3bcc0430ef1 0x2ac35043cf871a) (w 0x1eee353821a8d43 0x3c00480130a11 0x1ac09245098c72 0x11040fa84548c73)) (q (w 0x13723dec48d049e 0x10f41f944dd8642 0x28405784d087e7 0x1ea61bb87a88f7f) (w 0x1f061fe840d0cdd 0x8623e1c269093d 0x1a6434d80cd0d4e 0x1f1611f81b28d4f))) (q (q (w 0x41a292c525041d 0xf419e47c786b6 0x162c29786990436 0xcaa01ec0d10b2a) (w 0x62c11247c98562 0x1ce639c80f68f97 0x1c1623d870501f9 0x3dc3d2c4df0f49)) (q (w 0x175e20485d68f9b 0x127a2a7c54f0675 0xbf415647cf887a 0x37c3da47d187da) (w 0x1f563e885408fa7 0xb023ebc43d0ee9 0xd6424142c184ae 0x175e23785d68fb3)))))))) (q (q (q (q (q (q (q (w 0x72617381c90839 0x1c72173c18b0fa9 0x1214266441d8542 0x1f5637b832c899b) (w 0x17823edc4670bc9 0x12322ebc7db0bae 0xc5c22e45e1884e 0x175c2f247db884a)) (q (w 0x58e14381628baf 0x1f3a143c287098d 0x2c17d44c78956 0xda41b582c285f7) (w 0x1dee209877a8bcb 0x72624681c90255 0x12723e7c1710421 0x7ec22e449d895a))) (q (q (w 0x1a643dd41fb884e 0xd741e847bb8d36 0x3dc351868e8fbb 0x1c36331870c8d47) (w 0x1f7e02e81890345 0x4f409f814d0235 0x33c103821a8237 0x10342048664827f)) (q (w 0x199622484a6840f 0x1f8618b838307a5 0x49c0f181c70f89 0x71e09d86d3024a) (w 0x86410b803901a5 0x12141cc849081a7 0x4e60ab813883c7 0x1a4a230c4610925)))) (q (q (q (w 0xc4c00446938406 0x12b437e46d38632 0xf2416983c48dfb 0x6be2eb81ae85a7) (w 0xa261c5d70985 0x175c20f40038bae 0x13462eb84d0883f 0x101a264c5d70991)) (q (w 0x175c28a44078bae 0x145e2eb85168a2b 0x10a2289c5d70a25 0x175c0d444298bae) (w 0x15962eb85648353 0x1b8230bc5d70c2d 0x175c04d46e18bae 0x174e2eb85d28137))) (q (q (w 0x14923bfc5d70efd 0x175c3df45258bae 0x1740c481a48baf 0x2cc05d86268f7f) (w 0x101c28581608f8b 0x170411686128fc7 0x1f9e20385148fcb 0xa9c0c284c90af5)) (q (w 0x15ee152871d05e6 0x16ba3f4c0ab0e65 0x175c16147eb8616 0x101c28147ed865e) (w 0xe5424b47ef82be 0x1fce06686a28fe3 0x67a3fac4d10585 0x1d223fbc1a5004e))))) (q (q (q (q (w 0x1fe61f7874982ce 0x834107801d0fdd 0xe6c15183388ff7 0xe4c1c785428ffb) (w 0x74e0e981848fff 0x1e4a400c22f044d 0xa3c3fa47938496 0x80406682188feb)) (q (w 0x20160bf83ec9007 0x3e2403c0e70451 0xa841f748098156 0x1eee06687ba9017) (w 0x87e11582a1043d 0xcea406c0bb0205 0x11c08d480f819e 0x1cc2005c00b0092))) (q (q (w 0x14bc3aa40478d32 0x1aca08dc5950b16 0x165429780cd0c5a 0x1c92316c58b0d32) (w 0x92428b4731900a 0x37c1144755848e 0x95c061822a900b 0x204e0a4827e9023)) (q (w 0x1e5e05980d70f2d 0x167240ac4fd0a25 0x5ac10648178156 0x2066148832e82d7) (w 0x167240dc0c501ed 0x2e240ec0ab0522 0x11bc33140b981d2 0x14420f851a81d3)))) (q (q (q (w 0x3a2331c1f100aa 0x19f43af86790812 0x31c06584d081d3 0x32e02482ac818f) (w 0x141a33cc36b0dc1 0x145233ec1610352 0x1d843afc26104b6 0x8760bf821c903f)) (q (w 0x139a406c0611019 0x1caa001c0d30006 0x1c92273c79308c6 0xeb437e482182fe) (w 0x17e408e82788dfb 0x208e25684a0823b 0x1b0c412c3211031 0x9c613884c6904f))) (q (q (w 0x3e2414c6c31031 0xc84197833d0566 0xb4616883ca8567 0x20ae124816f0425) (w 0xfba3b5c4490ed5 0x121416147678ece 0x20be03b804c905b 0x10ba418c43d07d5)) (q (w 0xb5c1b985610546 0x194c1c285c685af 0x4f417f84a686e7 0x129e21e83ec885f) (w 0x12722b0c0e30a19 0x33c31148338892 0x6ce07481b28c47 0x932127c0e9049d)))))) (q (q (q (q (q (w 0x3a4134424d81d2 0x1826074860884d3 0x222a4c0e90a91 0x3a4007400981d2) (w 0x4e0748012801f 0x1ef23e1c0e90f85 0x3a436947bd81d2 0x71e07481c68da7)) (q (w 0x1d223fcc0e90ff1 0x129c2ed40e981d2 0x176e0b385e90bbe 0x14522efc0d70a19) (w 0x4c28645e984ba 0x4c00780148e93 0x80401e48358012 0xf7a41bc5d7007b))) (q (q (w 0x6ca41cc1770846 0xc8441b483b84e6 0x240078748906f 0x1fec0db82788e93) (w 0x92428a483d841a 0x10841ef4515848e 0x344153833c8843 0x9ce1398664907f)) (q (w 0x1f1a332c2490dc1 0x1e40434841829a 0x38e07186e69087 0x7d60fa81f90365) (w 0x49c03481150365 0xcba373c24f0256 0x99c0d948458bae 0x44c0e3426784da)))) (q (q (q (w 0x2126259873e908f 0x8322b0c5610c25 0x1fba0b7c24902de 0x6ca3f7c0210492) (w 0x582293c24f0a4e 0x4fc31181d583aa 0x17406e81029097 0x211e06b8846909b)) (q (w 0x1fd2427c1d702c1 0x2a426847f58526 0xa0c3fa4851813e 0x211e008884690a7) (w 0xf4a266c2870999 0x215e25c88558622 0x216613387470365 0x143242dc8390365))) (q (q (w 0x6ec0af485d8166 0x2186108820f10bf 0x213e392884f092d 0xa443fa84d10999) (w 0x1ab43cc42938526 0x1ede06187b6899b 0xfb23e8c7d107e1 0x2942df47f58682)) (q (w 0xdb436248638b9a 0xcc2362c3210f1a 0x1961b8829500ca 0x189a198c0570b59) (w 0xfb21b8c0d701ba 0xde429e48658882 0xf443f0831110cf 0xc6429e486987aa))))) (q (q (q (q (w 0x7ac13e43138626 0x12e418e83d684fb 0x21ae1d5853c8633 0x215a436c3f90ce1) (w 0x50c252486f8756 0x21c62df85cd10c6 0x1a3a439c3b30a79 0xaca43ac3950d4a)) (q (w 0x11243ba487789a6 0x18402e850c90f3 0xb06160821890f7 0x6f43e8800502c9) (w 0x4a0b2c1a3034a 0x69243ec3790706 0x75c24945478a8e 0x1e7e1c2879e90ff))) (q (q (w 0x1272304c7590c11 0xe0c4334447888e 0x219e1c6873e8eb3 0x3e2439c3bb10e5) (w 0x3742ef488180a2 0x220e21983ee8bbf 0x1a6426f85510565 0xace34a851d0a46)) (q (w 0x22162a0804905cd 0xaca400c2671001 0x1b12159c0ab019a 0x1bdc3c94887815a) (w 0xa9237bc2010e56 0x1ad619082910d6a 0x652444c14d1019 0x6560d381a303b6)))) (q (q (q (w 0x1d1a0edc17f0435 0xc4429e474784d6 0x178c0e383d3022e 0x8aa445c15b0fc2) (w 0xc5c1eb488d84da 0xe841d5853d0eb2 0x1040b2475990d2 0x106117818b05ce)) (q (w 0x1aca0b2c1170249 0x21a634c821b0952 0x19e2020c4690081 0xe3c124824704ba) (w 0xacc34f84a505e2 0xace066874f0fe6 0x220a178c5010ffd 0x1df42e646798542))) (q (q (w 0xdc434787130aae 0x9fa389c3210186 0xcf23a7c14b03de 0x1e4c197832d05ae) (w 0x14b437586c309a6 0x80419082190a52 0x7dc0f981b285af 0x134e2a2868e867b)) (q (w 0x13bc24b83e7109d 0x1ca41f3c6990d5a 0x15162b885670a5e 0x107c394850707cd) (w 0x154c2a581710a5e 0x97c190832f0df2 0x5c643a80cf01a2 0x2ac10787ef0a99))))))) (q (q (q (q (q (q (w 0xddc1c0853c87cf 0x221c0a685cc8df3 0xa440b8477d8d16 0x17a612c85e882e3) (w 0x1cfc3f7c6f310e5 0x1ad43c78671048a 0xb5a35ac3210522 0x1e4a16bc39904be)) (q (w 0xe142e680ad0faa 0xd743cf47d586ce 0xcd4194838d0f3f 0x5441ae8758909f) (w 0x1d7c13e85168eb3 0x1bac29c882b0d26 0x92c05584ed09be 0x14c063427d8286))) (q (q (w 0x113413e80f701fa 0x2ac19080650586 0xe641cd81430496 0x1384087813880a7) (w 0x14f4061855300f6 0xddc1c08871065a 0x16b40ab87dd06ce 0xcd4194838d00a6)) (q (w 0x2ac07a86250642 0x14e2e681430496 0x8aa032c35d07ad 0x3d4427410f84ce) (w 0x136c34a427d8cb2 0x1a3c26982750abe 0x33410080ab0fe6 0x1e4c12886a08737)))) (q (q (q (w 0xe6a269c2010286 0x9f626985cd04fa 0x1bac28b82490d29 0x13b42f2825904ba) (w 0x1e241c9869f094a 0x8bc3da42598292 0x134e29787a0894b 0x5c2270c35907a9)) (q (w 0x1ae41524171872a 0x1e1c19082588d27 0x966066839b0156 0x6ca350c4db0425) (w 0x11241f646b980fa 0x1d7e3fa83f08893 0x1a523f9c46f0ccd 0x11223fac74b10be))) (q (q (w 0x1172074c1b301d2 0x3bc1564449884a 0x45c038853c81df 0xd92415c1270256) (w 0x11143e141198232 0x19e23e1c24f04a6 0x9ac41d484f82fe 0x217e133813c9077)) (q (w 0x17d4438c40b0fe5 0x99c113488388ce 0x1c9e39382a4910f 0x93c0d9842d0919) (w 0x63e0c7888c885b 0x4ba446c2010f25 0x43424583710046 0x5343b58273020e))))) (q (q (q (q (w 0x93c19a832906b6 0x104434140238bc6 0x122e1a8853e86e3 0x1f7a071c22d01c5) (w 0x12e43ed453f845a 0x1efe11687be8fb7 0x71a3e1c4ab0f85 0x442541c7829a)) (q (w 0xa4e14182928003 0x11923efc0b3108d 0xb5c297841b0832 0xc84100839b1006) (w 0x33443a878704be 0x51c02b80fc85af 0xaf615e832e8737 0x1a2a20cc2350fb1))) (q (q (w 0x10762c48541083a 0x43a232c3a110d5 0x7ec0a186a30186 0x16b42e68053063a) (w 0x62c25c839b0eb2 0x154c338868309ea 0xca440c83f9080a 0x16fc2f18321066a)) (q (w 0x119c37e868b0cee 0x1a2c256865880a7 0x19dc16b825904fa 0x14c32c41fb88ce) (w 0x19c43418699083a 0x20641fc84050a96 0x7ec308846f0cce 0x180419085bf1106)))) (q (q (q (w 0x1f4c338405388ce 0x14c3f9822d07f2 0x1ad20fdc4671106 0x1a2c34184ab10ce) (w 0x65c3128171080a 0x1bdc2e682011106 0x18040fd86110cb2 0x119c43684670642)) (q (w 0x96623387f282e3 0x5c623381710fe5 0x45c05d80730251 0x14f4213888b0f2a) (w 0x1bcc24680c308ca 0x12e443785cd0f42 0x1a0c122824b0a5e 0x2064202878f0aa6))) (q (q (w 0x1f5402981550522 0x7ec308820102e2 0x14e19084670c02 0x1014338873f0d05) (w 0x1a2c25683ad07f2 0x1fcc0b8846700a6 0xbf4065405388ce 0x32e2c385410f6a)) (q (w 0x1a0c0b8c4050fe5 0x14e239805283f7 0x9f6133855d10b1 0x11bc33883f90ccd) (w 0x107638584ea85af 0x1d3a2aec1170275 0xc3e0a5830f0d92 0xe0437c84650861)))))) (q (q (q (q (q (w 0xf4418b84648863 0x10c60aa843107ae 0x97c21b87630301 0xc2c2a283c8886f) (w 0x18c28585ad0296 0x30c0688105080e 0x65c1ca887504be 0x93c379450b8c4a)) (q (w 0x19c439f876b10e6 0x12ac237866707f2 0x1bbc0a6850b0d16 0x196444185e30132) (w 0x284194833506b6 0x16fc05685cd015e 0x142e23380530156 0xe543be87130f8d))) (q (q (w 0xd6c32c80990d16 0x2ac2df8329066a 0x1cfc01187ee8a8b 0x11bc33383f90ce2) (w 0x16fc28585450956 0x26405680ab0b9a 0x8e233888300a6 0x119c01184730c01)) (q (w 0x1ef2011c46703f6 0xfe42328671084a 0x11bc07f86671116 0xe142f184b90862) (w 0x2b42e6809903f6 0x2ac2df88830046 0x1fe2218c46700a6 0x109c29381b10882)))) (q (q (q (w 0xab41fc86710f7a 0x11bc437884d0cce 0x12e40ad83850bc6 0x2b42e68431066a) (w 0x16fc04c88830046 0x7ec23380530156 0x8e23984670c02 0x8c029c4130ed9)) (q (w 0x10c613a86f48363 0x1c7408d884f092d 0x162c3568699072a 0x11bc0d8446584be) (w 0x7d40b980e88363 0x1cfc13583eb0766 0x3a625584c7087a 0x10f4074816707d9))) (q (q (w 0x3a60d880230ade 0x197a0b9c4090045 0x149e0b9850b87fa 0x1c72074c02301d2) (w 0x194c23fc69908fe 0x62c23d84090b16 0x119430545458642 0xc8423d84090ca6)) (q (w 0x8c07481b10a8a 0xd9c0ab83188a8b 0xd741cd832d0b52 0xc6619480f50156) (w 0xc642dc80df0f65 0x6c423c8321066a 0x1b0c2ca84f50a8a 0x5cc2ff847b0b1a))))) (q (q (q (q (w 0x2640e343198046 0xa4c1d08117065e 0x1bcc437870d0ffa 0x9141b985c702aa) (w 0x20f406187930b72 0x80401e88030c46 0xc64305825f0f42 0x14bc26d86c30d32)) (q (w 0x16542c6858b0a76 0x19842ec85ff08f6 0x65c19081730c32 0xf8401180e90362) (w 0x149c2a284b9077a 0x1bfa074c46f0046 0x5a421041738ede 0x80401e883c8363))) (q (q (w 0x165426d853b04be 0x11cc07441c788f6 0xc66204865281d3 0x16e21aec4090a15) (w 0x10242ec44218812 0x3a410380228a17 0x3a620686568047 0x8a293c40d0c1d)) (q (w 0x151636d802388de 0x9c631d82710c81 0x8c20984710bd5 0x59c11445878a8a) (w 0x16d623885b482cf 0x12bc12745ff8046 0x59e0b388868c17 0x45c09886d30111)))) (q (q (q (w 0xddc1c085088263 0x195e2b6872c8c33 0x19920eec1dd0365 0x1a4410782ef04c2) (w 0xb4c231845f064a 0x136c1ca847f0ac6 0x15b42c586ad0b2a 0x9ea177c47b0b26)) (q (w 0x158e0a187a71022 0xdd423f828505dd 0x11ec2c586ad072a 0xbbe1258562850b) (w 0x95c219821f07dd 0x11fc22f86910922 0x87e3568699072a 0xa143e687b70c81))) (q (q (w 0x11c436e86310292 0x161c0c585450046 0xdfc1c285c4850b 0x14241d087dc86eb) (w 0xfbe145854086ff 0x12e43de842506fd 0x11fe0a886190baa 0x11fc1a080ef031d)) (q (w 0x13d417785c50dfa 0x11ec17e85950a76 0x11c436e83ed0a82 0x11e40118335050a) (w 0x3be2c3818b0a8a 0x4c603381510261 0x3bc01184710c09 0xa1620685bc81df))))))))) (q (q (q (q (q (q (q (q (w 0x83a1a0c18b043d 0xd042c545638406 0x19e42a7458788f6 0x16f634c86ad067e) (w 0x3be01180ef0b69 0x33423d84d30b29 0x10cc405862c89a7 0x334356846108f6)) (q (w 0x876066869b043a 0x86407b82750f09 0x165429784f509b6 0x9d6066820108f6) (w 0x9d4230c0230db9 0x16d610e879084eb 0x8c36d827501dd 0x84c0db828081df))) (q (q (w 0x1a4423242758492 0x3be07785fe88cb 0xe542c586ad08c9 0x55e0ab879488cb) (w 0x63a0aec15d0f29 0x93c03282df025e 0xe84284846f0392 0x175419a879f0756)) (q (w 0x11fa032c02302a2 0x54419a806510de 0x103c31e40658046 0xdfc30586f2825f) (w 0x17ac097863b10de 0xdd40a880650472 0x181431885d50b8a 0x264011833508e2)))) (q (q (q (w 0x164a032c0ef0146 0x4be0a483950cae 0x109c0d982670485 0x8e4257824f091a) (w 0x18ec1e283670682 0x162c2c9812f0ada 0x17542e2847b0292 0xe5423886050c7a)) (q (w 0x3bc051802300ca 0x1594179872080cb 0x18ea097c33f0a9e 0x8c31e818f881a) (w 0x11c431841c988e2 0x72425c82438046 0x9842bd426780ca 0x1dfc19281e30bba))) (q (q (w 0x15b41e482d30606 0x162c2c986990d5a 0x18dc31e847b0292 0x12fc22784710c2a) (w 0x19413383bd072a 0x274053848f0046 0x1a42032c46101de 0x4bc2a7833b03b2)) (q (w 0x8c26986da813b 0x180412f85b481df 0x196233806501de 0x1e8435287170e0d) (w 0x272077c39504be 0x1bca04ec6990d5a 0x1034343412f8f86 0x1a9c138860483c7))))) (q (q (q (q (w 0x1cfc2c58257071a 0x190423d84ab098e 0x72422784710c7a 0x19623380650046) (w 0x726204846f0b71 0x834357819902c1 0x141c058824b023a 0x1e1c261841f09c6)) (q (w 0x162c35684db0a76 0x14bc394825f0402 0x17fa08ec47b0b2a 0x138c058406580ca) (w 0x203a058c7870986 0x53c3734199864e 0x8b406c87b484c3 0x83400e811c84cf))) (q (q (w 0x11ec2ca84db0f0a 0x8c0c7411d8402 0xdd436c857484e3 0x12e401182450496) (w 0x1ecc20985ea85bf 0x11c431e806501be 0xb7c13842f38046 0x1e8431180d1023a)) (q (w 0x14bc179860504be 0x3d41f0847b0b2a 0x190431885fb00ca 0x119c01184710c7a) (w 0x9c606f86be823b 0x1cfa0edc1db07e1 0xea422342df873e 0xc960fe81a485e7)))) (q (q (q (w 0xc9e183836f0795 0x61624881d90309 0x766150833703b5 0x11ea0edc46f06b9) (w 0xcee12f833788ca 0x16ea177c0a305dd 0x97c10e434187fa 0x24604880b0843b)) (q (w 0x1462058c0cd01dd 0x5aa1b7c1f10852 0x51412582810d6e 0xdd6206867482d7) (w 0xdd42c484130be1 0x120c11084a086eb 0x19d2110c353074a 0x12942f887d70822))) (q (q (w 0x19ea1bfc67f0c1a 0x3cc1bf43ab88ce 0x19da1bfc6490c1a 0x19fc336837f06ea) (w 0xff433b43758c1a 0x4ca1bac3750756 0x105c20d87b904ae 0x4cc20986ec8267)) (q (w 0x4ce1d586770c1a 0x89a1bfc43f07d5 0x8e623c81970472 0x8ac0c583fd0cd9) (w 0x124c12b82390be2 0x3cc23d858b0d5a 0x4cc20b841b08e6 0x19ec306864906ea)))))) (q (q (q (q (q (w 0x4cc23386768267 0x1c5419641338cf6 0x8e605580f68457 0x1a121bac43304dd) (w 0x5aa1d5c65b0976 0x119c31f416b83da 0xd0c02582ac87d7 0xfb41f88229087e)) (q (w 0x137c2a888768097 0x1046256844a881f 0x19343d4812d0691 0xddc1e884fb0046) (w 0x191c1fc86448853 0x10a62338428887f 0x8c238846f0ae9 0x112e2048644888f))) (q (q (w 0x11bc1b2812d0692 0xddc1e88429088e 0x10a62378644825b 0xd407e44478812) (w 0x11fe2a2864c88c3 0x124e17a800f055d 0xcca096c39d0259 0x13d405480fd0036)) (q (w 0x12be2b486c30ae2 0xd1225dc3a51045 0x8c30244bf8516 0x11b402044d38c0e) (w 0x14fc03083ee8083 0x99c116818b0346 0xb361bc82cc84cf 0xfbe20284690bb1)))) (q (q (q (w 0x138e2f184670bcd 0x179c284c46f0a15 0xb361c182cc8a17 0x138a24ec3a50939) (w 0x2bc00144e38a16 0xcb2001c2010142 0x1034313450b8646 0x98e13184868a33)) (q (w 0x1462243c2db07a1 0x34008800707de 0x36079827c800f 0xd1a008c3530689) (w 0xd3213ec35501c2 0x2a420343478772 0x11a4386409f813e 0xb2c16382c9080a))) (q (q (w 0xfe400a43ef800e 0xfbe1f785188a8b 0xbc600082f10331 0x1a321bfc2a906fd) (w 0xbe4043451988de 0x107407d454f811e 0x8c20c1c0510306 0x5343ef42318552)) (q (w 0x4940e2812a883b 0x15461ce8348838b 0x19ca04bc0b3012d 0x15ee334856587f2) (w 0x1a643dd84a9067d 0xc6c224433f819a 0x12a607987b48893 0xd2407880eb097d))))) (q (q (q (q (w 0x12fe1d383d081d7 0xa241718029011d 0x45409142898536 0x16263d280fa8537) (w 0x15f6301846f0af9 0x12a2dac2f50d2d 0x1b5c300404b8316 0x52c2fc457d8afa)) (q (w 0x10461d284108b73 0x110e22183b50d9d 0x12522ddc28f0eb5 0x53c0064185830a) (w 0xe5c18183c0801b 0x1256429832a8783 0x8a22e2c2ab0695 0xdec0b240ed81da))) (q (q (w 0x2b438a872a82cb 0x15a4361857109b6 0x17560f2829e86f7 0xb601682e30539) (w 0xb8e2fb82350b81 0x6fe11f81bf03b9 0x155405380190dc9 0x18c11a832483bb)) (q (w 0x1402e8546847f 0xc961ab846d0fa2 0x14422a3c5d507d9 0x8c32643ef87de) (w 0xff42ed45118c7a 0x75410d4007800e 0xaa413e41d58432 0xec61d886aa8437)))) (q (q (q (w 0x10b20aec38502b9 0xeec217442d8716 0x60e0648182885f 0xa141c28307cd) (w 0xff433940038f0e 0x19cc1fb866887cf 0x170405586028bb3 0x30c41c810e8bb7)) (q (w 0x62c37f84dd051a 0x8c2f385410542 0x2414588308bd7 0x143e2878013001e) (w 0x19ca16fc4b305bd 0x9a425045f187fe 0x17e623b85da84d3 0x143a2fdc3ad1091))) (q (q (w 0xb7c0e08311062e 0x6b4259848f087a 0x69c0be84a0835b 0x24014839f0342) (w 0xc4418b829d000a 0x108c41c817708ba 0x6b43bd835d03f2 0x56c2e040298966)) (q (w 0x5f604c80ab0256 0x20ea0d6c3fd0b91 0xca4014848f000e 0x1e1d684b30942) (w 0xfba014c40d0d09 0x1c01441c18012 0x8c01440078046 0x8b42fc85ea85bf))))))) (q (q (q (q (q (q (w 0x8c19a86130196 0xa4c37f40cb85be 0x80428288370002 0x1654297858d0f0e) (w 0x11ec2c586990ffa 0xc742d040018642 0x173c0e2807303fa 0x2b41b3815500ba)) (q (w 0xcac41c80990bb6 0xb3c147829d0dfe 0xa1c3c084850586 0x1b0c34c87fd0002) (w 0xca423d858d0b16 0xcc00282df0642 0x19ec3c3819707b6 0x32c23b83e10046))) (q (q (w 0x180c00380230d1a 0x17da019c02308ee 0x8c01980738826 0x32e01185828067) (w 0xe640c240338066 0x61641685810586 0x49c016811510b5 0x58412281cd02fa)) (q (w 0x14bc1ed8729038e 0xd9c04c81550b2a 0x173c2c686c30656 0x2bc20f8507015a) (w 0x61414786ff0142 0x184c41f84130002 0x1ab4019833505ce 0x162c34c87fd0cf6)))) (q (q (q (w 0xf84346832108f6 0x1cc23b8603089e 0x1c16f80cb0bce 0x601186290652) (w 0x162c000821d0b81 0x184c003868d08f6 0xcc19a807305ce 0x8c1f340018046)) (q (w 0x8c31940018002 0x2142019c645000f 0x32e07e80fb0192 0x14426888511035) (w 0xc2065c0cb00aa 0xb640e2812b0386 0x121c22d40fb85b6 0x11c431a4161874e))) (q (q (w 0xe9c0ae417d8046 0x4e608981388387 0x12fa0bec17d0c8d 0xd4c25b838502a2) (w 0x76c33841c782fa 0x5342ae41c7838e 0xa22143c3b3043b 0x3ec14c8083067a)) (q (w 0xc400282c5052e 0x160d9806d02ea 0x160c0fa842308ad 0x1d2417f82f90052) (w 0x8cc10e813d000a 0x21ec08182350d12 0x4542f381b30226 0x115c20140058276))))) (q (q (q (q (w 0xb84172803102f2 0x1d2403780fb038a 0x6ac0f381df0102 0x8cc10e813d000a) (w 0x21ec08182350d12 0xf9a002c13b0226 0x114344803187e2 0x8d4002850d0016)) (q (w 0x45410e813d0206 0x1609d811310f6 0x684005c1690dc9 0x21ec2f3802903ea) (w 0x45409e80450132 0x2ec28680e30c26 0x2f4301813b0226 0x6f40d2406d800a))) (q (q (w 0x1b434482e30346 0x11443d819701ea 0x2ec286807d0366 0x179c09e8113000a) (w 0xb02002c13b022a 0x1e8434684b10186 0x1a7a022c2010186 0xf54251814104ae)) (q (w 0x1b61d282f505fa 0x1be23484810d09 0x12c403682af0fae 0xd4c2db80c30f36) (w 0x18fa008c3a50022 0x1d22008c01108d6 0x138416d85b50762 0xd4c1d284b107a2)))) (q (q (q (w 0x1b62e081550b82 0x16dc11080110c25 0x1b425883530dae 0x43406b887a8023) (w 0x173c171835902b6 0x26405680ab0bb6 0x18fc36b84790d62 0x19a2036c5f708d6)) (q (w 0x20e234808187f2 0x13c03381310251 0x14c407c85af06ce 0x51c0758333048a) (w 0x1b0c40e84df0282 0xe9c294852d0d3e 0x19a42f387a104be 0xd4c235863f08d2))) (q (q (w 0x3ae008868d0dae 0x62c3e5847d0a8d 0x8c40758613045e 0x11a432e83530022) (w 0x1aca008c46b0c7e 0x14bc34c833f03b2 0x206410085530a96 0x193c44283210c26)) (q (w 0x11a433486d70022 0x14a2008c46b0c7e 0x19a436b8045104e 0x116235863f08d2) (w 0x193c02288850c25 0x19cc00885c10eee 0x462fb806d0106 0x10141d5404589f2)))))) (q (q (q (q (q (w 0x152a036c4690cd2 0x103c412852d10d2 0x1b420c85c10bb6 0x19a423c86b1077a) (w 0x11ac31f832108d2 0x184c32786d70402 0x1140418673094a 0x13e2008c5f70022)) (q (w 0x1b420c40458186 0x12942b2406d877a 0x170406686130107 0x30c022864f00da) (w 0x17dc23486690022 0x116070810a8023 0x1b60a381ef0e45 0xd92066c4c50021))) (q (q (w 0x1cda075c11706f2 0x45c0d9874902f6 0x48c095850d022a 0x2de2f3824d016e) (w 0x3ee09a81370009 0x1eac09d870906b5 0xe1c04781e9037e 0x11e408285e705b6)) (q (w 0x54c0918245024a 0x1f8c1fb87fa822f 0x1c940e781b70072 0x28412b82790d52) (w 0x5941b1863f000a 0x1c6c00e81170e92 0x48c09282450f0a 0x14ec29784db01f6)))) (q (q (q (w 0x80423d81970b2a 0x40c05b8603046e 0x1ec03c81530c52 0x1de10a847900ee) (w 0xef403b806300e5 0x19a4041876480ef 0x1a22041c0c308d2 0x5ca05bc0cd0002)) (q (w 0x1a2423d859509ea 0xbac1b4809a81f7 0xf2434783c50076 0x18a433d833905a6) (w 0x2a405b865b0642 0x162415b84dc8077 0xb44161409b818e 0xe4c1c7809b0bca))) (q (q (w 0x15b407d80a90076 0x162c2c986c30d32 0x18a433d847b0b1a 0x1a2405b865b0642) (w 0xee05b865b0292 0x1a2204dc0290d11 0x1cc05b865b0b0e 0x1f1a063c6890d1a)) (q (w 0x53444480e310ba 0x30c2e787f104ae 0x13bc347878d07c6 0x164c34c86ad0ada) (w 0xe5419483350b16 0x17dc11680b70cb6 0xec2e0868907fe 0x1a34063867308f6))))) (q (q (q (q (w 0xf9402340c78d12 0xcec08d858b0ce6 0x31c309825f08f6 0x196c344868d072a) (w 0x2c0d34047816e 0x2cc05e887b0c06 0x1dcc2cf400b8132 0xc8400580c78b9e)) (q (w 0x170434480b70cb6 0x2e30980990076 0x136c43082491029 0xf74010858504ba) (w 0x1bfc0a585b90b2a 0x16bc11d847b0dca 0x80404d81fd03ea 0x2dc32d85e70cf6))) (q (q (w 0x26e0f481970d12 0x26c30180bd018d 0x196c19086130016 0xec2e08689016e) (w 0x6f42a4400b8132 0x14342b0853f0f7e 0xf9a04dc2150bce 0x179c04d802f04ce)) (q (w 0x26c06c86c08137 0xec2e086890016 0x1ffc0cc400b808e 0x13fc27e836b0986) (w 0x1b0c34c8861065a 0xf41ee802109b6 0x8042ca858d0b16 0x180c23d86e50dfe)))) (q (q (q (w 0x26400587e50466 0x196c19086290cf6 0xec2e08689016e 0xac437f400b832e) (w 0x71416d80888137 0x16bc035806300ee 0xa041dd814b0e92 0x6d40db8287000a)) (q (w 0x65c41e815f04ae 0x13fc0a686030402 0xfca002c6290986 0x100c2ec85e91042) (w 0x80433d83db02de 0x180c105800480ef 0x19cc0bf83f0800b 0x14542f481810e4a))) (q (q (w 0x1dc002871b0492 0x30c04d80af080e 0xce434781990542 0x2c02386290cf6) (w 0x14bc29d8321007a 0x1e4c2e7858b0d32 0x1a2423d859509b6 0x180c10080b70cb6)) (q (w 0xec3f285c10466 0x1e040c08162800b 0x1224289832b052a 0x132420385e50586) (w 0x2bc2eb82470492 0x19ec36a871b0142 0x1de36182010c52 0x19ec26885bb0585)))))))) (q (q (q (q (q (q (q (w 0xe4c1c786c30c52 0x11ec2c6803d000a 0x1f942e082330c06 0x2dc32d86890076) (w 0x8437f409b8642 0x16ec17840af815e 0x33c09f84dd07ca 0x2bc04d80bd8642)) (q (w 0x141c9838f00ee 0x14bc26d86c30d32 0x16542c6858b007a 0x1f94119860308f6) (w 0x196c19086290cf6 0xec2e08689016e 0x160cb8047091e 0x173a01ec5830d11))) (q (q (w 0x1a3c3a980c31082 0xec2e08329066a 0x15b434c80050016 0x196c23d858b0b26) (w 0x125203bc689016e 0x1f1c0a685cf06da 0xca419a80c301a2 0x2c01d85c10642)) (q (w 0x1a6405e838f000a 0x14bc2c686c30b16 0x1a240cb847b0b2a 0x196c1c9867b0c52) (w 0x1f2203bc077016e 0x1f1c0a685cf06da 0x17041908329066a 0x1b0c002800b0076)))) (q (q (q (w 0x1dc26e847b0b1a 0x2e34480b70cb6 0x5e40ca88310051 0x2c2ef80dd00c2) (w 0xf403b84dd0542 0x11c01d85c1042a 0x184a005c689000a 0xec2e0800b0482)) (q (w 0x1a240398005008e 0x102c3348469000b 0x1b142e7400b8bee 0xf628f80048077) (w 0x196c04c80b30075 0x35c081403b816e 0x65c17185c10076 0x1b7a01dc0050016))) (q (q (w 0xfe40618301013a 0xac3348103011e 0x18a400b8179005e 0x2dc32d8751072a) (w 0x65c17181fd034e 0x2c34285c100c6 0x1c9c3944017800a 0x6240c686130ce6)) (q (w 0x5fc01d80170a1a 0x2c1908063047e 0x1d441ca86850b82 0x2dc32d8005007a) (w 0xac44228184802f 0x16ec27782a50546 0x159c36186990d5a 0xc8418583c90ad2))))) (q (q (q (q (w 0x19ec07780d1072a 0xae05b865b0c52 0x1fac33986930791 0x2dc32d8321094a) (w 0x184c06f800b000a 0xe5400b85af0056 0x170405b865b0ea2 0x15ea00bc03d000a)) (q (w 0x2c19a84690082 0xad41e1402b800a 0x1b0c34c856909de 0x13ba01dc3950a96) (w 0xcac15882b90d8e 0xee1ca83210076 0x175c0bf80d1007d 0xb0c197823f00ea))) (q (q (w 0xafc15c87eb04aa 0x19ec2c883010606 0xdac1b483210c52 0xe5401586130076) (w 0xf434280050016 0x156c05b865b0b82 0x1fb2015c5570d86 0xac15382a30562)) (q (w 0x18a433d85570d86 0xec1b583690642 0x25a015c0b70cb6 0xc940c6850d0226) (w 0x30c339880d08d2 0x173c015868f054a 0xc841ca803b06da 0x5c24180b70cb6)))) (q (q (q (w 0x14005819705c6 0x1f5c2bd40178b82 0xfe346802b88d2 0xf43428005002e) (w 0x1a140158004802f 0x1d7401d403d807a 0xf434680b70cb6 0x51400bc5c1002e)) (q (w 0x1201dc0b70cb6 0x30c077403d80de 0x62c28686131112 0x65c1718797031a) (w 0x16bc2e0800b000a 0x5c05b865b0296 0x184a01dc03b0b9e 0x14bc2ef88010e52))) (q (q (w 0x19a42af817902ee 0xec33983f9054a 0x170419085e7072a 0x2dc32d800b000a) (w 0x7f40d3803f02fe 0x52c2d78063047e 0x2c2e0819705c6 0xf405b865b000a)) (q (w 0xc84159400b802e 0x1a8a00bc1490156 0xac34683950106 0x19ec0a480170c26) (w 0x1405b865b0c52 0x1b5c01e800b0156 0x11dc2c14005800a 0x2c23686888017)))))) (q (q (q (q (q (w 0x5e12f87ae8017 0x72a015c0690115 0x324440403b805a 0xfe1d48854807b) (w 0x80412586cb041d 0xdb431f4041815a 0x1ce25c8702808f 0x72a003c471000d)) (q (w 0x1094174407582d2 0xed431540778636 0x22e07285c48107 0x25e32780050c7d) (w 0x18d204cc3a101d5 0x190a04dc6470002 0x1c322409d8486 0x2b61d9855c800f))) (q (q (w 0x120a057c0cd0cb5 0x22142ea83430936 0x15041f687b505fa 0x2de0c5822f044a) (w 0x2dc30784690e99 0x2dc23484ca816f 0x2de05b84690be6 0x2205ec467015d)) (q (w 0x184a063c38306f2 0x12c24140cd88ce 0x12e05b80cd045e 0x1cea067c3570905) (w 0x8bc254404b8096 0x12c25a84c481a3 0x3442fb40d7816e 0x12d4066864f01ae)))) (q (q (q (w 0x25a066c0b70096 0x12d4066833508d6 0x12025c0b70096 0x8040b540058046) (w 0x33623583ea816f 0x844068c0390005 0x14bc26d87a10e52 0x25a06bc20104be)) (q (w 0x366066832908ce 0x30c24b87170f41 0x97c1a2834b071a 0x38e06b85a481bb) (w 0x80410c80d1042d 0x1e84061834c81a3 0x564298858e81cb 0xbc0ff810d0282))) (q (q (w 0x68c0f4816902ea 0x36c1f780610fee 0x12641a283490326 0x1d143eb877510f2) (w 0x120c233804b0402 0xbe3ce8357046a 0x119c0cb80110979 0x2ba008c48f0906)) (q (w 0x125a057c4670336 0x36c1a4838d01c6 0x67c3fb81690516 0x10cc22880dd07d2) (w 0xbc12f8011015e 0x8d41ab84830f3a 0x12c236857d0e3e 0x138c06c8335019a))))) (q (q (q (q (w 0x11a423386688023 0xbc0088764805f 0x21f4145401188ce 0x3c0e0402f818e) (w 0x14ec40940af8026 0x3360628788818f 0x2be1be838b015d 0x1542aa82510f9d)) (q (w 0xc8c414852881b3 0x14042e984c903aa 0x10e435e40dd8f0e 0xe442a185130606) (w 0x14b426f80f881c7 0x174c06e87a100a2 0x102c05582010f0e 0x29e05380d880a3))) (q (q (w 0x1ca206cc2470e65 0x7343af40dd8cfa 0x3ae1f0817f0cfa 0xdac123824901c5) (w 0x14438c87e90c3e 0x29c055878704be 0x1d5a028c2010292 0x1443a2819b087a)) (q (w 0x4433d804b07c2 0x18fc23386690dae 0x2f4234846b08ce 0x12e1d386448023) (w 0x146100825f0e65 0x1c92071c4730af9 0x442fa40ef8a5e 0xc5c03940f98bde)))) (q (q (q (w 0x111422c849e80e7 0x4361dc860881f7 0x45e33d84710c6d 0x46e0a180a304e9) (w 0x472091c4770af9 0x824032411d8412 0x2e005857c80cb 0x6419784630a99)) (q (w 0x4431a401b8036 0x8c32341258c7a 0x11c43444125824a 0x2143d1827e8257) (w 0x4c60a887e0810b 0x4d637586c30455 0x4de3268011087d 0x4de09b84690c99))) (q (q (w 0x4fe24f81bf08a9 0x158a0a9c0f30c21 0x11bc2fb4159848e 0x58e055839a82bf) (w 0x3420b2c1b70e35 0xe435440d18156 0x95c380416b8e4a 0x3ee07d824e82df)) (q (w 0x17b402983f901f1 0xe04378405382be 0x14f4008883481f3 0x5ce1ce853c82bf) (w 0x1a092c3f90249 0x4409240078812 0xce23880330a22 0xca092c16b0cf9))))))) (q (q (q (q (q (q (w 0xd32003c46f000e 0x1c92019c34501fe 0x99434d86ad10fe 0x31406484c281ff) (w 0x202401b81d482f3 0x13fc27981790a56 0x11c2e740378fea 0x19040118650808f)) (q (w 0x13d426d80368047 0x80423d85950a5e 0x5e62f48276806f 0x14a041c0830d9d) (w 0x36c17d405d80ba 0x149206dc3570022 0x136c13d811b03a2 0x16142ca80350a76))) (q (q (w 0x92c23d87050f9a 0x74048417b8146 0xfec2068670803b 0x2e071800a8123) (w 0x6162e681430b7d 0x134a07cc4b901f1 0x442a2419388e2 0x142428641958bc6)) (q (w 0x143423783d9032a 0x11bc20483d8832b 0x6660708346832f 0x57a0cbc1970a19) (w 0xb1c165819707f2 0x11bc1ec81950592 0x1408b415f8a1a 0xfe259803e822f)))) (q (q (q (w 0x1302017c2cd005d 0x12ac09f41958022 0x6e054801a827f 0x14a001c0ab0005) (w 0x7e402940a983ee 0x5d60ba8052832f 0x14a0cdc22f00a5 0x7cc029419f83fa)) (q (w 0x18e03180528347 0x14a030c06100a5 0x16c029405f80be 0x696116805280b7) (w 0x14a0c3c18700a5 0x62c029418d831a 0x5de0bb80528317 0x14a0cec19d00a5))) (q (q (w 0x68402941898312 0x11a41fc83d880a7 0x563138011002a 0x17c20d0c18b00a5) (w 0x14a0c8c1890322 0x14e087819702ee 0xc420980490086 0x179c01481910b06)) (q (w 0x3cc2f380528087 0x14e076815e8093 0x14a013c027033a 0x72a029c1a500c2) (w 0xa340168817048a 0x108c23a83df0c7e 0x11ec087858d032e 0x3cc01380530b82))))) (q (q (q (q (w 0xfb417e82ad0092 0xf9c01884130246 0x9e2f380290b06 0x1a82016c1a5100d) (w 0x5ec38285950032 0x66051824b08f6 0x62c013c043004d 0x10e0a180188063)) (q (w 0x1e2a024c6290cf6 0x14dc36184d70576 0x44411e827b0a6a 0xbb416a843b09ee) (w 0x2941e283cb06c2 0xd43f340ed86da 0x3f411e81d10372 0x14ec27a827b0502))) (q (q (w 0x2940768571095e 0x189433b809306da 0xf241cb85e4814b 0xe8c0b940ed8796) (w 0x4be255812e8223 0x1bac44680e30d11 0x218c0c280f709da 0x5f2071c5cd01ea)) (q (w 0x8a2032c33500ca 0x3de0c585bd0186 0x41c3bc80b302bd 0xb2083c0e70216) (w 0x62c029410b8316 0x45435c801480a7 0x5609d813d0226 0x4ee0c581a51009)))) (q (q (q (w 0x27619a809d0cb5 0x7e010801f0da9 0x2192010c18b07d9 0x4c0af413d830e) (w 0xddc004c009001e 0xe8c1e6400f8702 0x50e2f082688027 0x5dc03480a90395)) (q (w 0x174030815e82e7 0x5ee3aa82c280c3 0x226033805f0111 0x220bec1db07cd) (w 0xf4a056c42f015a 0x104424e838505ee 0x173a0c3c3a5095a 0x1722024c5c10092))) (q (q (w 0x1ec0044191838e 0xebc1be8142833b 0x110c09787c30012 0x10ac0b9412f8956) (w 0x72c16e831e8287 0x5ce034808f0a9e 0xa6103846f0051 0x69e135842d0011)) (q (w 0x1c9412b87090329 0x184c23d85950a5e 0x129c0c5817f091e 0x6560be802908de) (w 0x10f42c184ab0e5d 0x656014819502fa 0x6540028447012d 0x12cc1d2873e832b)))))) (q (q (q (q (q (w 0x6de21e80208357 0x4003c0070c9d 0x5f401481950356 0xc601886128053) (w 0x53c03480a9011d 0xa6014800a811f 0x63402d80f1105d 0xa40c740f18556)) (q (w 0x6560be81b7031f 0x10f426382570e61 0x14bc0c7817d0c7e 0x654302847b0b2a) (w 0x48c2ba418f8052 0xa62098029031e 0x332050c0a10a15 0x27e3c38407013e))) (q (q (w 0xfba066c0570cc5 0x81a02dc05b00be 0x11c42c1405f88ea 0xa40c7c4750247) (w 0x306060815e832b 0x40a05dc0bb02bd 0x2320d5c1a501ce 0x2360a787ad033a)) (q (w 0x4ca0cec063033e 0x6de20d84170f32 0x1eb404683150011 0x694113408d833e) (w 0x2ce05980ba8373 0x2ee093811300c1 0x1394199801f083d 0x1e1c0b580d301a2)))) (q (q (q (w 0x125a050c0a10402 0x184a069c4910862 0x2ca093c57308de 0x69411481ab0312) (w 0x18405985a2837b 0x38409381bd00ba 0x11bc01340b3829a 0x16cc1a084210316)) (q (w 0xc8c15e40278166 0x136c361801b0c2e 0x1c142ca858d006a 0x52423d87870f9a) (w 0x6e01380ab066a 0x6b42e1810b0b61 0x163426d86c309ce 0x1dc2013c47b0b2a))) (q (q (w 0x1243c3801908de 0x4cc01380f50292 0x15ba00cc01b066a 0x34a00dc1950a32) (w 0x1abc0eb827f077e 0x91c0be83e10cfa 0x34406b87850376 0x97c394816b0142)) (q (w 0x14ec19a801b036e 0x1b0c2ca84db0a5e 0x11ec2c586ad0b1a 0x10243fa40278032) (w 0x774064809f0a06 0x9c05581490f12 0x11ec2ca84db09ea 0x11bc31f40198032))))) (q (q (q (q (w 0x217a00cc0190aea 0xc5403d802b076e 0x9e271814f01e6 0xae0cd81a50b7d) (w 0x52024c20301b1 0x138c03380691076 0x1840a68044802b 0x1a740c0404581b6)) (q (w 0xc141b740698196 0xe5c35e843704de 0x53c046409f84be 0x1b4406840a1809e) (w 0x3ba059c25f04f6 0x125c13785a5039e 0x32e12f83970872 0x35c181857101d9))) (q (q (w 0x91c12487550dc2 0x18c30d808c81a7 0x35e0a0814b0b5a 0x16b204fc1af013d) (w 0x2861cd80fd0142 0x84c333828d0361 0x1bac055881d0b3a 0x145c18180ec81b3)) (q (w 0x14e42b882750dc2 0x13b426f84f50dd6 0x19dc12d861b0142 0x14d206dc0ab0c4a) (w 0x31a076c27b01b2 0xf2402b857103e2 0x1d84181851b0ad6 0x92428a86e10352)))) (q (q (w 0x113c06d804901da 0x15e05586250cee 0xe5c18184350d79 0x1f1405d81aa818f) (w 0x9b4127802d0312 0x138c073814d0372 0x52406b85be805b 0x35426b84608177)) (q (w 0x9ec39c82050a6e 0x110433840d58e66 0x1bcc1fc824f027e 0x186c333853d084a) (w 0x138c23784ab0886 0x1af 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123703179010133),(1,767548819398283230912360652806),(2,712789),(3,1753174),(4,14631420108),(5,52),(6,67103315912816914985099409),(7,139103322218702),(8,2040039),(9,77380144799410672119767247),(10,631416521322197803319407255672),(11,11806488217657130016797),(12,7933054781343073214504),(13,1032313),(14,25388807397082652425232390),(15,1387146622072692741),(16,130857387352104),(17,1144053407936053374),(18,7969822190145161576581),(19,8892299031259624218769),(20,17114497145),(21,833266544430874648),(22,5132063714482211168876357997232168),(23,8302030241950000717958),(24,1135034107810988072),(25,999917328065306777),(27,20106642489640125014014135105067622404),(29,71334445664062866655125668),(30,1261038133911388167),(31,9408924968811891384480),(32,25691961310803129731907613),(33,4464589483685653487641),(34,75263602232825594143514664),(35,1135023664799686749),(36,279255616047022100),(37,1026944425064693846),(40,4685743240939995136020),(41,69823399006939383589814312),(43,12706374328356431540318917631212997536553670094041998334099481),(44,1261030437799796756),(45,1080944184649654312),(46,84121834545192),(47,16107872377),(48,84122438541352),(49,84122371432488),(50,1139494275454263349),(52,8295760569233734876485125069340697),(54,11806488226452887248913),(55,16913473776),(57,9335137992517187469517),(58,8707709976289488240677),(59,76473450412173454421926028),(64,16913301607),(65,631425893744305124420301193336),(66,53174637196502568180384559759244795912),(68,62870046285209169761968168),(69,1040450275608043655),(70,72845824132859806914510888),(71,7674624743720103247912),(72,16644882545),(74,12544200348019135275027),(75,16913187028),(76,15101288605),(77,8486515701484524347494),(78,15033172055),(79,778591552793359611082451704861855105277165505676803637280),(80,46528010486806752351438768911994265620),(82,337580048373111928989719729907223807320077),(83,3726481021159518445573),(84,97318390079528),(86,9408758316380198248598),(87,1139542661952815261),(88,4685909891718528278553),(89,314462765019825043100026535957),(91,34155881083295567496683549),(92,117110270566547),(93,5132063720829071604739226128941089),(94,2039904),(96,959350843269857414),(99,4685936918815461326880),(101,38386973796929386639122464),(102,2271793298505211346592743012057097),(103,1153058408234418329),(104,93694924242954495960981525),(105,778587062238090089733008669711409212466317233868027199512),(106,5638722814242485519803734944849940),(107,77078356169959120089358456),(108,8458391277344917656434328134393881),(110,421971238626584755520611908643265645445126),(113,74959156740736694431719446),(114,93699942342885268139728949),(116,131956428709984),(117,5152326320365758323935984998473734),(118,42041866001003039941215517272730501145),(120,1040449721154461736),(123,1022608294705032899583736995880),(124,1139543211977056444),(125,5192928284428313656703392140247197),(127,15237582629110666403887),(131,534855083523314630902953484420),(133,1040449723704746024),(134,1153061706769203362),(135,824253300950188182),(136,9150598493086072537208),(139,876631),(140,999920078253678749),(141,11807303344999421419545),(142,9372085527150213128245),(145,15302566009),(146,421967749321867146498696024031951474458663),(149,16644743288),(150,9445872500154771898583),(151,77078356138419626899161245),(152,9445818456959444689053),(153,7181353014),(154,15384998935372755279892),(155,14362280022),(156,68010268414839232853581966),(157,127005875183656),(158,132506654728232),(161,76473007546182902513541160),(169,1117010915222290486),(171,9335137992517187502225),(172,169328750534676),(174,9335137992517186986129),(175,9798992004),(176,9445746394417134674080),(177,1261054628464893969),(178,11363464595622852960301),(179,101167352086678),(181,1396149973036736519),(183,1148557009375445055),(184,139104864895089),(185,39881383598817348051967330852317307016),(186,95118829854760),(187,125905692565544),(188,1000352269719136422296327389216),(189,262470492037476332793393225774),(190,1884281),(192,1396172513025081391),(193,3800277004653611393031),(194,1116978479696379937),(195,631425893449107672498221351069),(197,127005875298344),(198,127004801294376),(199,1745017),(200,1139537164662259740),(201,139102583701558),(202,2089081),(203,132503030833192),(204,140202162569369),(205,136901614297128),(206,72845824349032589565239336),(207,132503030603816),(208,8523220017553651859496),(209,97318524297256),(210,101717107744808),(211,5192928284427464971358665824288925),(213,64986515033277358788378664),(217,102266259734690),(219,210015244607574),(225,9335137992516717224081),(228,139098422452248),(233,13503521126143398363185),(238,84629271732816998652125189),(240,1153054011731583152),(241,139654083887225),(253,139104865878136),(259,16107995257),(269,1040455223410811033),(271,124830114095222515898785879),(284,10330559516384881221654),(295,1139514621251829917),(300,16979525732),(304,76472675441733133644497041),(305,1720444884026351671),(312,1148519072331514009),(313,140203236507823),(318,123709488152729),(321,51177306289150288878322039418528088070),(322,131951596871704),(333,6936818032816577216652),(335,1144046262788145326),(363,139104865796216),(369,1135044007710490648),(375,96724396570101606156312601),(377,1148557008704381135),(391,508960090381336593),(393,9150598490336890331256),(396,125359358943328),(403,1585320400316006429),(408,1116971880478351369),(411,69820152100728444130148407),(430,15436906617),(440,136355548954665),(441,9335079443514820132892),(442,8818115676067049373728),(445,13023838211936069525533),(447,132506655056079),(461,153933305774097),(480,1585336894333091919),(487,8302025743848535490655),(499,16913318009),(501,16711843924),(515,1823994134176776196),(526,999920074092650643),(532,139102583029846),(535,1148531717184946326),(545,1148557009375387855),(547,139102583201878),(548,9445872508949925068945),(549,125358687854678),(550,14942340130748496445506),(557,9445746394417134698656),(562,113949781466451338357882935),(575,139104865665144),(581,999917329071923353),(585,1035947775090065607),(605,1148557008301646014),(611,1148557009375518910),(614,1860056473280561207),(615,3481873),(616,1842008532686258180),(618,15384967400829044949012),(620,3514653),(621,3547445),(623,3514649),(625,163),(628,10293760624173689438274),(634,3547417),(637,139104864895060),(650,1819512527668027438),(656,227799103071384259407772860436),(659,131953610137654),(663,3547447),(664,138548934582325),(669,3547457),(670,1117012568181407864),(680,1013430327178879126),(684,18135842874288826065534996),(694,3514721),(695,139653278580857),(697,125356540370998),(698,125358553636948),(705,16913301625),(715,12544240884268098887705),(716,1265562078530797588),(717,27808430103891370167140360),(750,1720444883154198590),(754,123314344747336099095494722),(765,140203907670241),(766,238048428556320),(779,25994340335139282386731012),(781,139102919516317),(787,1116972980930379896),(796,66498483964537087903039633),(830,262474118076930293647676858374),(832,1085494518219399334),(840,1720444882952806462),(842,11363577188362450542617),(845,3383607),(847,25691961310803128658108438),(854,3383679),(855,14094708658021262041135),(861,1117010915222388856),(862,38387453493361538668937248),(865,3416405),(870,29319845686869884097691656),(871,1148557009375576286),(877,16979525716),(880,262470492037476332793191841836),(881,101167351906367),(884,140202162692249),(885,3416373),(889,9445872508949925167261),(893,29319845709414273399390228),(903,1396185707164614694),(904,118210252169382),(913,1441221703438303264),(916,1396185707164639270),(922,1585329197751697433),(926,9335169515514481582200),(928,120411020517526),(929,1531279404817883156),(931,9408839379524223475862),(933,11363577185613537116185),(936,141303955308656),(938,1842030525804879918),(943,1144046262251012262),(944,122408425186410819356295234),(947,115460939060763134205345854),(948,140202162454711),(955,15101255833),(961,544969643463712790),(962,1387141674270367764),(963,67),(969,1387155418031472669),(970,76473450434700800018350225),(976,1396185707164639254),(979,1261023840260243476),(981,1441221703773904944),(983,1441205211233746973),(984,1441256890629062685),(992,16108011641),(994,9150292209824074612856),(1005,1139543211977056432),(1036,1531279404348096532),(1039,314468810091802611547632033836),(1045,5030582337589516297595698224988280),(1049,9408979015306290380975),(1057,6494042131851214160008),(1067,76473450434700800018735264),(1078,136354877866085),(1080,139104864895017),(1094,1387155418165714973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570439,get4 s2570439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1b0c35686911031 0xf2420a85690ace 0x15e43b08303013e 0x9243aa85150dc2) (w 0x189433b80510092 0x34a04fc25f0402 0x19dc04f80b30416 0xfe412c409f8c4a)) (q (w 0x15c40e985fc81a7 0x16b206dc3c90d7a 0x3be180830b033a 0x1b0c22f80d11031) (w 0x14cc29a869b01fe 0x2342d681eb04fe 0x36c1c6841d00c2 0x534069841501de))) (q (q (w 0x11342bb857f0c36 0xcd42df809f0196 0x189433b836b06d2 0x1a2c12f80bb089e) (w 0x27e308836701ae 0x13442bb80a70829 0x32c06985e5089a 0x1a7c02b80c50192)) (q (w 0x35c345825f013e 0xdac1b486110402 0x2ec22786250cee 0xb601685be813f) (w 0x2ec1b5836900ae 0x27c097868b06ce 0xd9c016405789c6 0x1d426a402d813e)))) (q (q (q (w 0x65c21384ed00e2 0x186c08780a10a7a 0x2ac0c5868101e6 0x27c05d802d09c6) (w 0xfe43388291049e 0x138c02b81cd04b2 0x1460598050805b 0x352016c02d03f5)) (q (w 0x15e09980c709d2 0xb636d84670059 0x1c629d84f505dd 0xb42e6836d0db5) (w 0x1d6344802d88ce 0xb8c2e083570089 0xb40378074808b 0x1a340cd876880df))) (q (q (w 0x5dc01d83de813f 0x20401dc1970846 0x443398245014f 0x33420381788167) (w 0x14d40c080fd00aa 0x1bac062869b09be 0x1a542ac851d0a46 0x60c08681b50166)) (q (w 0x52404f86130402 0x19cc33d86290156 0x11ac31f868d0022 0x27e271844f0ea2) (w 0x27c17180cf0b81 0x1b8a04fc44f0ea2 0x29c0b340b38336 0x3cc0598057048a))))) (q (q (q (q (w 0x18a419a86130336 0x2ac0a480110ce6 0x1a437040578c7e 0x31c02482490bca) (w 0x15c100825f00a2 0x18fc1b4836b0156 0x18a419a814908d6 0x27c00886730cf6)) (q (w 0x11ac02280468093 0xb403a806f0092 0x962022c401005b 0xb4023c6890816) (w 0x12636d8688805b 0x19ca02bc3b904e5 0xb4008c01108ce 0x11605e802d808a))) (q (q (w 0x13ea034c2530285 0x1be0228689008a 0x54409888570011 0x16b203ac4b9074e) (w 0x27e2df81630386 0x4f40d9811900e9 0x12343388111084e 0x36412283f901f2)) (q (w 0x11bc333809f09da 0x138c2df84b910e2 0x1bc053c37100eb 0x1141b3802d0cb2) (w 0x1b40a980848167 0x13c426f84cf0a72 0x1aec09c815e80db 0x24434140858112)))) (q (q (q (w 0xd9c03780750113 0x246022802d0cb2 0x2160a883a70109 0x45402d808f0365) (w 0x2403581290226 0x21403c807b049e 0x186c0a880f10626 0xc34036405b89c6)) (q (w 0xcc40a381ef02c6 0xe9c0a8805b0b5a 0x1d405980910d06 0x1bc016865906ce) (w 0x11434480450b7e 0x12cc098800880b7 0x69a01fc151007e 0x12ec25682f31066))) (q (q (w 0x54404c83a5030e 0x26401f868909c6 0x16c3458367074a 0xfe01680450cb2) (w 0x9407a802b020d 0x9607a802b01ce 0x11432c8777007d 0x4c004402b805a)) (q (w 0x4e25c8073025a 0xb432c83a70d12 0x16b201fc367008a 0x364276816302ae) (w 0xfc1a7863d0d12 0xe9c2e685bf0496 0x11401686590056 0x5c4344402b86ce)))))) (q (q (q (q (q (w 0x114015803f8d06 0x1060f480408057 0x11432c87770055 0x1ba431e402b805a) (w 0x1160d18842805b 0x16b4198830b0d99 0x254231828280b7 0xcb43a180fd006a)) (q (w 0x18f405586fb0472 0x13d426d86c30256 0xc2439a85710ad2 0x196434181490056) (w 0x294090406d8b7e 0x223429184d9023e 0xac095863d01c6 0x1734051824b0292))) (q (q (w 0xc9c40f406f8b7e 0x15c408d87af078a 0x137c27a86eb0a72 0x1ce125814909da) (w 0x185c10280930a41 0x1e9c07e803500aa 0x28c125814900e6 0x1a2c1c6816e806b)) (q (w 0xcd401a83c501da 0x52431286770056 0x18f4344824b06f6 0x16fc2e6806f0256) (w 0x5ea01ac06d0cb2 0xf2c1e081cf060e 0x1ca42ee827b0e46 0x1a6c35685390ae2)))) (q (q (q (w 0x52427584df09ea 0x186c050405584be 0x189433b802b00aa 0x15634480ab0292) (w 0x1094379831b01f5 0x12ac221861b0a7a 0x16c34480550d16 0xac095863d0156)) (q (w 0x15627186590292 0x1ac2cd828d00ed 0x23439e853d009e 0x3cc3a0814f004e) (w 0xd7c055805b0d12 0x524015812b0c7a 0xd402a86110cb2 0x9e02385bf00da))) (q (q (w 0x93a01ac4e30365 0x138c130404789c6 0x36271800c80ab 0x3202dc46f0d11) (w 0x684436400d874e 0x84c0cf861102d2 0x136c0278331111a 0x165c14885530b36)) (q (w 0x12412585bf0146 0x17340c2805b0cce 0x27a027c03f0056 0x18f405582910b32) (w 0x9c2df802b08e2 0x13c02d86670d12 0x4d4276403f807e 0x92c095863d00b2))))) (q (q (q (q (w 0xac2e681850146 0x13ea027c5bf007e 0x9c0278385014e 0xf2a013c689007e) (w 0x144024403f86f6 0x1261258145066a 0x124345803f0059 0x92c0a280270056)) (q (w 0x196434183090b9a 0x1260858610805b 0xb60448027005a 0x11d430880b70ccd) (w 0x15b41e3838d0916 0xa0401f85390c7a 0xac184802d03da 0x92c0a28683004e))) (q (q (w 0x9a016c6590b9a 0xb6016803f8eee 0x1b6a027c2d70d11 0x14619a868b00a2) (w 0x20c12b804103c1 0x11c421e84c70c7a 0x92c01680510956 0x173432c8145009e)) (q (w 0x13c01380490d12 0xb601f868910e2 0x1fc03e829f07e9 0x1f14155818d009a) (w 0xa6c01a40418202 0x5ca024c045008e 0x12402380a902ea 0x14f2022c067008a)))) (q (q (q (w 0xca024c0af0c72 0x44c02482a9076e 0x16b407880450c4e 0x40c308825f061e) (w 0x186c34186590356 0x184412f830e8067 0x17403180530b5a 0x11602780270056)) (q (w 0x53402780410065 0x1140158027005a 0x1a2432c86830d16 0xc3c07885ac8067) (w 0x41430887c504be 0xcc0a68045004a 0xb4013802b0d16 0x9632c8683009e))) (q (q (w 0xce3e282ab0331 0x106016814d004d 0x2a404382f9015d 0xd400a8055011e) (w 0xe2c41540158e8e 0x52022c0ad085e 0x95c18785ad00c6 0x1d1c0238035008a)) (q (w 0x9c01580570772 0x1a0c32c804f005a 0x94027802d0066 0x3843448041004e) (w 0xe433e4015804e 0x9fc3d0870f0d5e 0x159c29d852f0d5a 0x91c07783cb0ae2))))))) (q (q (q (q (q (q (w 0x2ec028861b0492 0xac345825f0d12 0x8041f0802d0cee 0x9c027810b0c22) (w 0xee43678688804b 0x5432c8025087a 0x1a2412c840b009e 0x5842494015807e)) (q (w 0x960aa827d08b6 0x4200bc24b002d 0x5423484670102 0x56344847f0023) (w 0x3da013c0610205 0x2d4060402b834a 0x53405c8026805b 0x9e05f81a501be))) (q (q (w 0x4da019c38900a9 0x11c431d40118022 0xfe23580148073 0x5601f83eb0029) (w 0x1600a80050021 0x16a432983730f29 0x9ec12f81e28023 0x1423d85950a76)) (q (w 0x1c8c3578124802b 0x2c412f8729036e 0x1ab42ca852f0a76 0x524002847b0b16) (w 0x54124824703c6 0x1407480050292 0x141fe8005050a 0x794388864a802b)))) (q (q (q (w 0x62c010875f043e 0x162c20687c10a4e 0x78c002801508f6 0x5600280e9000a) (w 0x52010c4130009 0x1200ac0050826 0x65400a403f881a 0x11c42e74015800a)) (q (w 0x10e02180048083 0xf4124824701d5 0x14bc100870f0f0a 0x11ec2ca84db09ea) (w 0x343074045800a 0x2062006c069008a 0x2ac01c404588be 0x16ac00682068073))) (q (q (w 0x10c2e580390736 0x19d431080150d0a 0x11ec2ca84f50cde 0x1401f81950d0e) (w 0x17c31d400d8042 0x192c0028001000a 0x600a803f001a 0x2006c4090009)) (q (w 0x12000c00507fa 0x191a000c001050a 0x5600286550032 0x1431880190c5d) (w 0x5623880148073 0x187400a80430321 0x1200ac00507ce 0x11bc329403f831e))))) (q (q (q (q (w 0x10a432740438cb6 0x102401f80430032 0x51c0084043800a 0x774025824b0282) (w 0x136c27a80370d2a 0xef4002847b0b2a 0x11241ce80088023 0x171c2d4819f02ba)) (q (w 0x62c340807102c6 0x11bc2ba80110ae6 0x13d420484470972 0x1423d87870b2a) (w 0x3fc11d80dc8023 0xcbc01d845f006a 0xf400f816d048a 0x102401b86950e96))) (q (q (w 0x136c27a852f0b16 0x163436187870b2a 0xc4055800508f6 0x4431f8583027a) (w 0x1400a8043007e 0x65434640018002 0x5600d80048023 0x106c20b84cd0265)) (q (w 0x5423d80010b16 0x11d404b4001800a 0x40328583066a 0x60028413000a) (w 0x200ac1930c25 0x1eaa000c00507fa 0x72200dc24902ca 0x42e080050002)))) (q (q (q (w 0x97c09287288003 0xc60ca866a803f 0x1d9a01ac1950d0d 0x1ca4072817f071a) (w 0x1ab42ca852f04be 0x45c32440378b16 0xf609d80008077 0xf432a87770c8d)) (q (w 0x5041ba403d8002 0xe341eb845303d2 0x4c18b84250fb6 0x97c10d800f0012) (w 0xd542c184b9025a 0xf42b982070002 0x1422581950ade 0x141ae80050632))) (q (q (w 0x125c18b83ce801f 0x56c01784330012 0x30c2e783ed0aa2 0x1ca43d0879302fe) (w 0x14bc26d86ad0556 0x11ec2ca858b006e 0x184c31f825f0402 0xdfc23a846f0022)) (q (w 0x260008355000a 0x3ac1f6843304c5 0x6c394816b02fe 0x14ec29784db0d5a) (w 0x11ec12f85950b16 0x2433a80350c1e 0x196a004c005032a 0xf4003800908de)))))) (q (q (q (q (w 0x4b40124007801e 0x19bc1aa86730972 0x400386550c8e 0x12003c005081a) (w 0x47404b40098246 0x123c0038335001f 0x17ec2b740098012 0x1c04e8009000a)) (q (w 0x2623a8005040e 0x140048029001d 0xd74004c007066a 0x2404d8475000a) (w 0x1c04e8335000a 0x409d8606800f 0x39c02981088013 0x22c0168573034a))) (q (q (w 0x14000800906a2 0x11d42b9400988ea 0x1ec42e8400f800a 0x9c13882230a62) (w 0x165429d847101be 0x40d2800508f6 0xf84003800f0316 0xe540158572801f)) (q (w 0x162c0008475001e 0x241f0800708f6 0x340184009800a 0x83a006c00508ea) (w 0x407a820d003a 0x169c05f8032801f 0xd22008c0010082 0x44327401386a2)))) (q (q (q (w 0x125c0a5838d0026 0x7340e781d704fe 0x6dc0078247003e 0x5c00d870f02d6) (w 0x14ec29784db0d5a 0x1e0c2ca858b0186 0xf84003800108f6 0x97c00282010652)) (q (w 0x97c19b800d0012 0x141f08007001a 0x11432240098012 0x56400f846f01fe) (w 0x11940b580390006 0xec011825f0036 0x14ec2c58029012e 0x1b0c2ca84db0a5e))) (q (w 0x1c1de847b0b1a 0x64002800907c2 0x141f080070012 0x409d80148007) (w 0x1c00480190006 0x140be800507c2 0xb0042 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570439 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1239 57),(R u52 (R u36 Z2657 36) 52),Z4047⟩,⟨(R u79 Z346 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3097,Z4161⟩,⟨Z606,Z2011,Z3491,Z606⟩,⟨Z954,Z2369,Z3825,Z954⟩⟩,⟨⟨(R u1 Z45 1),Z1373,Z2790,Z4095⟩,⟨Z469,Z1765,(R (R Z3260 u123 123) u125 125),Z469⟩,⟨Z697,(R u57 Z2067 57),Z3566,Z697⟩,⟨(R Z1038 u116 116),(R u79 Z2412 79),Z3881,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1481 85),Z2839,Z4123⟩,⟨Z500,(R (R u36 Z1840 36) u44 44),(R Z3316 u96 96),Z500⟩,⟨Z777,Z2201,Z3661,Z777⟩,⟨(R u85 Z1106 85),(R (R Z2456 u44 44) u64 64),(R Z3938 u62 62),(R u85 Z1106 85)⟩⟩,⟨⟨Z181,(R u32 Z1562 32),(R u57 Z2925 57),Z4142⟩,⟨(R u79 Z545 79),(R u101 Z1936 101),Z3395,(R u79 Z545 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2291 37),Z3742,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1166 85),Z2594,Z4011,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1288,(R u52 (R u36 Z2661 36) 52),Z4056⟩,⟨Z401,(R u101 (R u65 Z1692 65) 101),(R Z3129 u62 62),(R Z4165 u62 62)⟩,⟨Z615,(R u36 Z2028 36),Z3501,Z615⟩,⟨Z970,Z2374,Z3854,Z970⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1391 u89 89) u123 123),Z2795,(R Z4099 u62 62)⟩,⟨Z474,Z1808,Z3291,Z474⟩,⟨Z721,Z2117,Z3574,Z721⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2416,Z3910,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1511 32),Z2850,Z4127⟩,⟨Z520,(R u101 Z1894 101),Z3321,Z520⟩,⟨(R u32 Z796 32),(R (R Z2219 u105 105) u123 123),Z3670,(R u32 Z796 32)⟩,⟨(R u85 Z1112 85),(R (R Z2460 u44 44) u64 64),Z3954,(R u85 Z1112 85)⟩⟩,⟨⟨Z287,Z1592,(R u122 (R u121 Z2974 121) 122),(R Z4146 u62 62)⟩,⟨(R u79 Z550 79),Z1957,Z3430,(R u79 Z550 79)⟩,⟨Z883,Z2330,Z3759,Z883⟩,⟨Z1182,Z2639,Z4016,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1312 u28 28) u58 58),(R u52 (R u36 Z2666 36) 52),Z4062⟩,⟨(R u1 Z408 1),(R u36 Z1726 36),(R (R Z3232 u59 59) u64 64),(R u1 Z408 1)⟩,⟨(R (R Z644 u5 5) u15 15),Z2045,Z3519,(R (R Z644 u5 5) u15 15)⟩,⟨Z982,Z2385,Z3861,Z982⟩⟩,⟨⟨Z87,Z1430,Z2804,Z4115⟩,⟨Z481,(R u52 (R u36 Z1821 36) 52),Z3296,Z481⟩,⟨(R u79 Z761 79),(R Z2142 u58 58),Z3613,(R u79 Z761 79)⟩,⟨(R u85 Z1066 85),(R u79 Z2421 79),Z3918,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1543,Z2894,Z4132⟩,⟨Z532,(R u37 Z1906 37),Z3327,Z532⟩,⟨(R u79 Z807 79),Z2253,Z3713,(R u79 Z807 79)⟩,⟨(R u21 Z1131 21),Z2484,Z3960,(R u21 Z1131 21)⟩⟩,⟨⟨Z293,(R u79 Z1598 79),(R u122 (R u121 Z2978 121) 122),Z4151⟩,⟨(R u79 Z556 79),(R u37 Z1969 37),Z3436,(R u79 Z556 79)⟩,⟨Z903,Z2347,Z3764,Z903⟩,⟨Z1205,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4028,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1364 u28 28) u59 59),(R u37 (R u21 Z2719 21) 37),Z4087⟩,⟨Z459,Z1757,Z3245,Z459⟩,⟨Z654,Z2052,Z3545,Z654⟩,⟨Z990,Z2394,Z3868,Z990⟩⟩,⟨⟨(R u1 Z102 1),(R Z1446 u96 96),Z2826,Z4119⟩,⟨Z492,(R u52 (R u36 Z1830 36) 52),Z3304,Z492⟩,⟨(R u79 Z772 79),(R (R Z2191 u44 44) u59 59),Z3618,(R u79 Z772 79)⟩,⟨(R u21 Z1079 21),(R u79 Z2427 79),Z3932,(R u21 Z1079 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1554 32),Z2909,Z4138⟩,⟨Z541,(R u101 Z1932 101),Z3337,Z541⟩,⟨Z814,Z2268,Z3719,Z814⟩,⟨(R u21 Z1144 21),Z2511,Z4002,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3052,Z4157⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1988 101),Z3454,(R (R Z589 u28 28) u44 44)⟩,⟨Z925,Z2359,Z3800,Z925⟩,⟨Z1221,(R u52 (R u36 Z2650 36) 52),Z4033,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),(R u52 Z2658 52),(R Z4048 u62 62)⟩,⟨(R Z349 u69 69),(R u37 (R u1 Z1666 1) 37),(R (R Z3103 u116 116) u123 123),Z4162⟩,⟨Z612,(R u36 Z2016 36),Z3495,Z612⟩,⟨Z956,Z2370,Z3830,Z956⟩⟩,⟨⟨(R u65 Z62 65),(R Z1388 u89 89),Z2792,Z4096⟩,⟨Z471,(R u36 Z1770 36),(R Z3261 u125 125),Z471⟩,⟨Z718,(R u57 Z2074 57),Z3569,Z718⟩,⟨(R Z1039 u116 116),Z2413,Z3883,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1496 u89 89) u125 125),Z2840,Z4124⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),Z3317,Z512⟩,⟨(R u32 Z789 32),Z2205,Z3665,(R u32 Z789 32)⟩,⟨(R u85 Z1107 85),(R Z2457 u44 44),Z3945,(R u85 Z1107 85)⟩⟩,⟨⟨Z184,Z1566,(R u57 Z2928 57),Z4143⟩,⟨Z546,(R u101 Z1938 101),Z3412,Z546⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2304 101),Z3746,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1169 85),(R u52 Z2600 52),Z4012,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1305,(R u52 (R u36 Z2663 36) 52),Z4057⟩,⟨Z403,(R u101 (R u65 Z1698 65) 101),Z3200,Z4166⟩,⟨Z616,(R u36 Z2029 36),Z3505,Z616⟩,⟨Z971,Z2375,Z3858,Z971⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1393 u89 89) u123 123),Z2797,(R Z4100 u62 62)⟩,⟨Z475,Z1811,Z3292,Z475⟩,⟨Z723,(R (R Z2138 u44 44) u58 58),Z3575,Z723⟩,⟨(R u85 Z1060 85),(R u79 Z2417 79),Z3914,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1512 32),Z2855,Z4129⟩,⟨Z521,(R u101 Z1898 101),Z3322,Z521⟩,⟨(R u32 Z797 32),(R (R Z2220 u105 105) u123 123),Z3707,(R u32 Z797 32)⟩,⟨Z1128,(R (R Z2461 u44 44) u64 64),Z3957,Z1128⟩⟩,⟨⟨Z288,(R u79 Z1595 79),(R u122 (R u121 Z2975 121) 122),Z4147⟩,⟨(R u79 Z551 79),(R u37 Z1959 37),Z3432,(R u79 Z551 79)⟩,⟨Z898,Z2340,Z3760,Z898⟩,⟨(R u32 Z1190 32),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4023,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1314 u28 28) u58 58),(R u52 (R u36 Z2667 36) 52),(R Z4063 u62 62)⟩,⟨(R u1 Z417 1),(R u36 Z1727 36),(R (R Z3233 u59 59) u64 64),(R u1 Z417 1)⟩,⟨(R u79 Z645 79),Z2046,Z3521,(R u79 Z645 79)⟩,⟨Z983,Z2387,Z3863,Z983⟩⟩,⟨⟨Z88,Z1434,Z2806,Z4116⟩,⟨Z486,(R u36 Z1822 36),Z3298,Z486⟩,⟨(R u79 Z763 79),(R (R Z2143 u44 44) u58 58),Z3614,(R u79 Z763 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u79 Z2424 79),Z3924,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z152,Z1546,(R Z2906 u116 116),Z4133⟩,⟨(R Z534 u15 15),(R u37 Z1907 37),Z3328,(R Z534 u15 15)⟩,⟨(R u79 Z808 79),Z2255,Z3715,(R u79 Z808 79)⟩,⟨(R u21 Z1133 21),Z2485,Z3992,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u79 Z1599 79),(R u122 (R u121 Z2979 121) 122),(R Z4152 u62 62)⟩,⟨(R u79 Z557 79),(R u37 Z1970 37),Z3437,(R u79 Z557 79)⟩,⟨Z906,(R Z2353 u62 62),Z3773,Z906⟩,⟨Z1214,(R (R Z2645 u116 116) u123 123),Z4030,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1365 u28 28) u59 59),(R u37 (R u21 Z2720 21) 37),Z4088⟩,⟨Z460,(R Z1759 u100 100),Z3246,Z460⟩,⟨(R Z669 u69 69),Z2053,Z3546,(R Z669 u69 69)⟩,⟨Z1020,Z2399,Z3872,Z1020⟩⟩,⟨⟨(R u1 Z103 1),Z1447,Z2829,Z4120⟩,⟨Z496,(R u36 Z1831 36),Z3307,Z496⟩,⟨(R u79 Z773 79),(R (R Z2193 u44 44) u59 59),Z3619,(R u79 Z773 79)⟩,⟨(R u21 Z1081 21),(R u79 Z2428 79),Z3933,(R u21 Z1081 21)⟩⟩,⟨⟨Z173,(R u32 Z1557 32),(R Z2910 u116 116),(R Z4139 u62 62)⟩,⟨Z542,(R u101 Z1933 101),Z3339,Z542⟩,⟨Z816,(R Z2270 u100 100),Z3721,Z816⟩,⟨(R u85 Z1156 85),Z2541,Z4004,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z335 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4158 u62 62)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1995 101),Z3456,(R (R Z590 u28 28) u44 44)⟩,⟨Z926,Z2362,Z3821,Z926⟩,⟨Z1224,(R u52 (R u36 Z2653 36) 52),Z4039,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),(R u52 (R u36 Z2659 36) 52),Z4054⟩,⟨Z378,(R u37 (R u1 Z1677 1) 37),(R u57 Z3117 57),(R Z4163 u62 62)⟩,⟨Z613,Z2020,Z3498,Z613⟩,⟨Z959,Z2371,Z3835,Z959⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1389 u89 89) u123 123),Z2793,Z4097⟩,⟨Z472,(R u36 Z1773 36),(R Z3262 u123 123),Z472⟩,⟨Z719,(R u57 Z2076 57),Z3570,Z719⟩,⟨(R Z1040 u116 116),Z2414,Z3886,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,Z2841,Z4125⟩,⟨Z515,(R u101 Z1889 101),Z3318,Z515⟩,⟨(R u32 Z793 32),(R (R Z2217 u105 105) u123 123),Z3666,(R u32 Z793 32)⟩,⟨(R u85 Z1109 85),(R (R Z2458 u44 44) u64 64),Z3950,(R u85 Z1109 85)⟩⟩,⟨⟨Z262,Z1571,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4144⟩,⟨Z547,(R u101 Z1939 101),Z3424,Z547⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2325 u105 105) u125 125),Z3756,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1170 85),(R u52 Z2604 52),(R Z4013 u62 62),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1310 u28 28) u58 58),(R u52 (R u36 Z2664 36) 52),Z4059⟩,⟨Z404,Z1712,(R Z3208 u125 125),(R Z4167 u62 62)⟩,⟨Z617,(R u36 Z2030 36),Z3506,Z617⟩,⟨Z972,Z2382,Z3859,Z972⟩⟩,⟨⟨(R u65 Z68 65),Z1428,Z2799,Z4102⟩,⟨Z478,(R Z1813 u100 100),Z3293,Z478⟩,⟨(R u79 Z751 79),(R (R Z2140 u44 44) u58 58),Z3578,(R u79 Z751 79)⟩,⟨(R u85 Z1061 85),(R u79 Z2418 79),Z3915,(R u85 Z1061 85)⟩⟩,⟨⟨Z139,Z1532,Z2856,Z4130⟩,⟨Z522,(R u101 (R Z1904 u69 69) 101),Z3323,Z522⟩,⟨(R u79 Z804 79),(R (R Z2222 u105 105) u123 123),Z3708,(R u79 Z804 79)⟩,⟨Z1129,Z2482,Z3958,Z1129⟩⟩,⟨⟨Z290,(R u79 Z1596 79),(R u122 (R u121 Z2976 121) 122),Z4148⟩,⟨Z554,(R u37 Z1960 37),Z3433,Z554⟩,⟨Z900,Z2342,Z3762,Z900⟩,⟨(R u32 Z1200 32),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4026,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1341,(R u52 Z2669 52),Z4081⟩,⟨(R u1 Z421 1),Z1729,(R (R Z3234 u59 59) u64 64),(R u1 Z421 1)⟩,⟨(R u79 Z647 79),Z2047,Z3524,(R u79 Z647 79)⟩,⟨Z988,Z2388,Z3864,Z988⟩⟩,⟨⟨(R u1 Z90 1),Z1440,Z2823,Z4117⟩,⟨Z489,(R u52 (R u36 Z1824 36) 52),Z3301,Z489⟩,⟨(R u79 Z764 79),Z2170,Z3615,(R u79 Z764 79)⟩,⟨Z1076,Z2425,Z3929,Z1076⟩⟩,⟨⟨(R u36 Z156 36),(R Z1548 u96 96),(R Z2907 u116 116),Z4134⟩,⟨(R Z538 u15 15),(R u37 Z1909 37),Z3331,(R Z538 u15 15)⟩,⟨(R u79 Z810 79),Z2256,Z3716,(R u79 Z810 79)⟩,⟨(R u21 Z1140 21),Z2486,Z3996,(R u21 Z1140 21)⟩⟩,⟨⟨Z300,(R u32 Z1609 32),(R u122 (R u121 Z2980 121) 122),Z4154⟩,⟨Z565,(R u101 Z1985 101),Z3439,Z565⟩,⟨Z921,(R Z2354 u62 62),Z3774,Z921⟩,⟨Z1215,(R (R Z2646 u113 113) u123 123),Z4031,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1366 u28 28) u59 59),(R u101 (R u85 Z2736 85) 101),Z4089⟩,⟨Z462,(R Z1760 u100 100),(R (R Z3258 u123 123) u125 125),Z462⟩,⟨Z683,Z2057,Z3563,Z683⟩,⟨Z1029,Z2409,Z3875,Z1029⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1461 21),Z2837,Z4121⟩,⟨Z497,(R u52 (R u36 Z1834 36) 52),(R Z3314 u96 96),Z497⟩,⟨(R u79 Z775 79),(R (R Z2194 u44 44) u59 59),Z3620,(R u79 Z775 79)⟩,⟨(R u85 Z1103 85),Z2435,Z3936,(R u85 Z1103 85)⟩⟩,⟨⟨Z175,(R u32 Z1558 32),(R Z2911 u116 116),Z4140⟩,⟨(R u79 Z543 79),(R u101 Z1934 101),Z3341,(R u79 Z543 79)⟩,⟨Z818,(R Z2273 u100 100),Z3722,Z818⟩,⟨(R u85 Z1157 85),(R u52 Z2557 52),Z4008,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z343 79),(R (R u32 Z1630 32) u64 64),(R u122 Z3090 122),(R Z4159 u62 62)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1996 101),Z3458,(R (R Z591 u28 28) u44 44)⟩,⟨Z934,Z2365,Z3823,Z934⟩,⟨Z1227,(R u52 (R u36 Z2655 36) 52),Z4041,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1251 57),(R u52 Z2660 52),Z4055⟩,⟨Z400,(R u37 (R u1 Z1678 1) 37),(R u57 Z3118 57),Z4164⟩,⟨Z614,(R u36 Z2022 36),Z3500,Z614⟩,⟨Z969,Z2373,Z3841,Z969⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1390 u89 89) u123 123),Z2794,Z4098⟩,⟨Z473,(R u36 Z1774 36),(R (R Z3263 u123 123) u125 125),Z473⟩,⟨Z720,(R u57 Z2080 57),Z3572,Z720⟩,⟨(R Z1041 u116 116),(R u79 Z2415 79),Z3908,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1501 32),Z2849,Z4126⟩,⟨Z516,(R u101 Z1890 101),Z3319,Z516⟩,⟨(R u32 Z794 32),(R Z2218 u105 105),Z3668,(R u32 Z794 32)⟩,⟨(R u85 Z1110 85),(R Z2459 u64 64),Z3953,(R u85 Z1110 85)⟩⟩,⟨⟨Z284,(R u79 Z1591 79),(R u122 (R u121 Z2973 121) 122),Z4145⟩,⟨Z548,(R u101 Z1941 101),Z3427,Z548⟩,⟨(R u85 (R u65 Z868 65) 85),Z2329,Z3758,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1171 85),Z2613,(R Z4014 u62 62),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1311 u28 28) u58 58),(R u52 Z2665 52),Z4061⟩,⟨Z405,(R u36 Z1723 36),Z3211,Z405⟩,⟨Z618,Z2031,Z3517,Z618⟩,⟨Z980,Z2383,Z3860,Z980⟩⟩,⟨⟨(R u65 Z69 65),Z1429,Z2802,Z4114⟩,⟨Z479,(R Z1814 u100 100),Z3295,Z479⟩,⟨(R u79 Z757 79),(R (R Z2141 u44 44) u58 58),Z3579,(R u79 Z757 79)⟩,⟨(R u85 Z1064 85),Z2420,(R Z3916 u62 62),(R u85 Z1064 85)⟩⟩,⟨⟨Z141,Z1536,Z2859,(R Z4131 u62 62)⟩,⟨Z528,Z1905,Z3325,Z528⟩,⟨(R u79 Z805 79),Z2250,Z3710,(R u79 Z805 79)⟩,⟨(R u21 Z1130 21),Z2483,(R Z3959 u62 62),(R u21 Z1130 21)⟩⟩,⟨⟨Z291,Z1597,(R u122 (R u121 Z2977 121) 122),Z4150⟩,⟨(R u79 Z555 79),(R u37 Z1961 37),Z3434,(R u79 Z555 79)⟩,⟨Z901,Z2344,Z3763,Z901⟩,⟨(R u32 Z1202 32),(R (R Z2643 u113 113) u116 116),Z4027,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1363 u28 28) u59 59),(R u37 (R u21 Z2716 21) 37),Z4082⟩,⟨(R (R Z455 u89 89) u105 105),Z1756,(R (R Z3236 u59 59) u64 64),(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z648 79),Z2051,Z3525,(R u79 Z648 79)⟩,⟨Z989,Z2390,Z3866,Z989⟩⟩,⟨⟨(R u1 Z91 1),(R Z1442 u96 96),Z2824,Z4118⟩,⟨Z491,(R u52 (R u36 Z1828 36) 52),Z3302,Z491⟩,⟨(R u79 Z765 79),Z2188,Z3616,(R u79 Z765 79)⟩,⟨(R u21 Z1077 21),(R u79 Z2426 79),Z3931,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1553,(R Z2908 u116 116),Z4137⟩,⟨(R u79 Z539 79),(R u37 Z1910 37),Z3333,(R u79 Z539 79)⟩,⟨(R u79 Z812 79),Z2259,Z3718,(R u79 Z812 79)⟩,⟨(R u21 Z1142 21),Z2487,Z4001,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 (R Z1627 u28 28) 32),(R u122 (R u121 Z2981 121) 122),Z4156⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1987 101),Z3446,(R (R Z588 u28 28) u44 44)⟩,⟨Z922,Z2358,Z3799,Z922⟩,⟨Z1220,(R u52 Z2649 52),(R Z4032 u62 62),Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1372,(R u101 (R u85 Z2742 85) 101),Z4090⟩,⟨Z463,(R Z1762 u100 100),(R (R Z3259 u123 123) u125 125),Z463⟩,⟨Z694,(R Z2058 u100 100),Z3564,Z694⟩,⟨(R Z1037 u116 116),Z2411,Z3880,(R Z1037 u116 116)⟩⟩,⟨⟨Z113,(R u85 Z1475 85),Z2838,(R Z4122 u62 62)⟩,⟨Z498,(R u52 (R u36 Z1837 36) 52),(R Z3315 u96 96),Z498⟩,⟨(R u79 Z776 79),(R (R Z2195 u44 44) u59 59),Z3652,(R u79 Z776 79)⟩,⟨(R u85 Z1104 85),Z2439,Z3937,(R u85 Z1104 85)⟩⟩,⟨⟨Z179,(R u32 Z1560 32),(R u57 Z2924 57),Z4141⟩,⟨(R u79 Z544 79),(R u101 Z1935 101),Z3345,(R u79 Z544 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2275 u100 100),Z3724,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1158 85),(R (R Z2590 u113 113) u116 116),Z4010,(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z344 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u122 Z3091 122),Z4160⟩,⟨Z601,(R u101 Z2000 101),Z3488,Z601⟩,⟨Z936,Z2367,Z3824,Z936⟩,⟨(R Z1232 u96 96),(R u52 Z2656 52),Z4042,(R Z1232 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
