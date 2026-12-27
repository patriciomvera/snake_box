import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941055115281) (lf 6308986960) (lf 57349)) (node (lf 96217938927759) (lf 33538661785629) (lf 16040911023) (lf 96217938927759)) (node (lf 118209782145171) (lf 44535120437257) (lf 3244321) (lf 118209782145171)) (node (lf 56628003282983) (lf 50583239802948) (lf 125354795368476) (lf 56628003282983))) (node (node (lf 10000375941) (lf 3959857203) (lf 9003074085041039229124) (lf 10000375941)) (node (lf 3025491222364862709779) (lf 12819292335) (lf 2007219) (lf 3025491222364862709779)) (node (lf 102815008792731) (lf 5436448837) (lf 3178801) (lf 102815008792731)) (node (lf 1035923583082487942) (lf 51682885550102) (lf 1884262) (lf 1035923583082487942))) (node (node (lf 13355786375) (lf 1098981675319574676) (lf 8781695141208057757862) (lf 13355786375)) (node (lf 12147925139) (lf 125907840344261) (lf 135805122822326) (lf 12147925139)) (node (lf 990895282651824268) (lf 14027448519) (lf 3293511) (lf 990895282651824268)) (node (lf 483375) (lf 14832853147) (lf 483375) (lf 483375))) (node (node (lf 110512261111943) (lf 1107989974220062870) (lf 15638257865) (lf 110512261111943)) (node (lf 47830836371463) (lf 56629748359175) (lf 3252619) (lf 47830836371463)) (node (lf 29139809902597) (lf 14027432081) (lf 3244397) (lf 29139809902597)) (node (lf 15906349229) (lf 778327) (lf 15906349229) (lf 15906349229)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 1859683) (lf 1204359)) (node (lf 927828394321764486) (lf 12685058221) (lf 1908945) (lf 927828394321764486)) (node (lf 7896026205551422750854) (lf 468418346611146760) (lf 3309861) (lf 7896026205551422750854)) (node (lf 56628540137479) (lf 121510330785941) (lf 125354929586206) (lf 56628540137479))) (node (node (lf 13221666949) (lf 12550840499) (lf 9003074085041038983332) (lf 13221666949)) (node (lf 14161207443) (lf 105015642808479) (lf 2023603) (lf 14161207443)) (node (lf 981886983952629915) (lf 14832771277) (lf 3178813) (lf 981886983952629915)) (node (lf 3837174995301750325256) (lf 9076770979996205891734) (lf 3837174995301750325256) (lf 3837174995301750325256))) (node (node (lf 11208417415) (lf 1499191) (lf 1908841) (lf 11208417415)) (node (lf 10537312389) (lf 125908377247941) (lf 16846119099) (lf 10537312389)) (node (lf 52229017165847) (lf 13893165199) (lf 3244363) (lf 52229017165847)) (node (lf 12483674284) (lf 6241869909) (lf 12483674284) (lf 12483674284))) (node (node (lf 13490004101) (lf 3825655849) (lf 15638241449) (lf 13490004101)) (node (lf 10256777031044682629126) (lf 118211393167559) (lf 3350935) (lf 10256777031044682629126)) (node (lf 10773348927599370608644) (lf 6107603027) (lf 3342703) (lf 10773348927599370608644)) (node (lf 7449485359) (lf 778271) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 97318390276241) (lf 15436906723) (lf 4630585349)) (node (lf 792713258540826760) (lf 4228341815) (lf 1007667) (lf 792713258540826760)) (node (lf 14496743572) (lf 8560262138234951729288) (lf 3260711) (lf 14496743572)) (node (lf 96218610196615) (lf 9002984002601856041108) (lf 117659958689846) (lf 96218610196615))) (node (node (lf 2617319431) (lf 1482805) (lf 61029808136231) (lf 2617319431)) (node (lf 46732801122323) (lf 1613893) (lf 1728691) (lf 46732801122323)) (node (lf 51131384602653) (lf 13758931085) (lf 3326269) (lf 51131384602653)) (node (lf 128104447385737) (lf 14564384981) (lf 128104447385737) (lf 128104447385737))) (node (node (lf 22541129293831) (lf 279253966913945622) (lf 7047274537) (lf 22541129293831)) (node (lf 14295408773) (lf 1026932878649892996) (lf 8188182622) (lf 14295408773)) (node (lf 999903581552459926) (lf 1712209) (lf 3178833) (lf 999903581552459926)) (node (lf 4094009381) (lf 6241820701) (lf 4094009381) (lf 4094009381))) (node (node (lf 7379454313395251101828) (lf 4094124059) (lf 15906676941) (lf 7379454313395251101828)) (node (lf 14429642899) (lf 127007083520135) (lf 3227927) (lf 14429642899)) (node (lf 125906229469349) (lf 14698586323) (lf 85771570872336) (lf 125906229469349)) (node (lf 12819243183) (lf 122610245099679) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 9463472261) (lf 1450153) (lf 468429893160960036) (lf 9463472261)) (node (lf 936845489248239752) (lf 4228243487) (lf 67076786634802) (lf 936845489248239752)) (node (lf 1269787) (lf 1695949) (lf 3244331) (lf 1269787)) (node (lf 127004935774343) (lf 52232641372183) (lf 125358553464916) (lf 127004935774343))) (node (node (lf 4765048839) (lf 270246767524872212) (lf 495453140528185382) (lf 4765048839)) (node (lf 46732801122309) (lf 46734143692805) (lf 16443416757) (lf 46732801122309)) (node (lf 846763051944411276) (lf 5436465223) (lf 3227973) (lf 846763051944411276)) (node (lf 1044931881915957384) (lf 8255152219) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 40134926016521) (lf 855784546461073558) (lf 57731139051561) (lf 40134926016521)) (node (lf 1237015) (lf 56630151028807) (lf 3162371) (lf 1237015)) (node (lf 2214830097) (lf 12396576851988690042896) (lf 3162467) (lf 2214830097)) (node (lf 12684992677) (lf 121510666272924) (lf 12684992677) (lf 12684992677))) (node (node (lf 95118293082253) (lf 12550824091) (lf 7449927727) (lf 95118293082253)) (node (lf 12282159239) (lf 1035941177416278150) (lf 3277083) (lf 12282159239)) (node (lf 1026915284316102788) (lf 1744981) (lf 126453501706256) (lf 1026915284316102788)) (node (lf 12819226767) (lf 6376104017) (lf 12819226767) (lf 12819226767))))) (node (node (node (node (lf 141838207991812) (lf 1369121227842879504) (lf 6308986912) (lf 141838207991812)) (node (lf 113810124972175) (lf 1423171021246398492) (lf 131407076245678) (lf 113810124972175)) (node (lf 118208171532423) (lf 468418346611163204) (lf 3277089) (lf 118208171532423)) (node (lf 30239321546759) (lf 50583239802900) (lf 1277980) (lf 30239321546759))) (node (node (lf 11074117765) (lf 3557187603) (lf 9003074085041039229092) (lf 11074117765)) (node (lf 10134659219) (lf 12819292319) (lf 2056439) (lf 10134659219)) (node (lf 120407194837147) (lf 6241787981) (lf 3260721) (lf 120407194837147)) (node (lf 1384489) (lf 9076798002144061571270) (lf 1384489) (lf 1384489))) (node (node (lf 10134610055) (lf 1098977826827436180) (lf 9076843046387410583718) (lf 10134610055)) (node (lf 14295408787) (lf 125908377215173) (lf 2056315) (lf 14295408787)) (node (lf 1302559) (lf 14966989007) (lf 3342663) (lf 1302559)) (node (lf 163831125229612) (lf 14967070931) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 9731907717) (lf 9076653868811560468630) (lf 15638257833) (lf 9731907717)) (node (lf 47832447049751) (lf 56630687948871) (lf 3260675) (lf 47832447049751)) (node (lf 55528894308389) (lf 14027399313) (lf 3211631) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 6376054815) (lf 8707709976289488437388) (lf 8707709976289488437388)))) (node (node (node (lf 9798992004) (lf 1450159) (lf 6913040483) (lf 9798992004)) (node (lf 927837190414786694) (lf 12685058205) (lf 1071986469257216176) (lf 927837190414786694)) (node (lf 14563860617) (lf 8560262142083443769540) (lf 3326245) (lf 14563860617)) (node (lf 10847144907794660253702) (lf 9003002018649834406084) (lf 1294366) (lf 10847144907794660253702))) (node (node (lf 13221798021) (lf 12148170899) (lf 1892455) (lf 13221798021)) (node (lf 7748434236364146507923) (lf 1564861) (lf 2056371) (lf 7748434236364146507923)) (node (lf 981886983952621714) (lf 15906513101) (lf 3244349) (lf 981886983952621714)) (node (lf 3837174995301750308872) (lf 9076798002144061472918) (lf 3837174995301750308872) (lf 3837174995301750308872))) (node (node (lf 13355901063) (lf 30239992635415) (lf 7047274597) (lf 13355901063)) (node (lf 12147990677) (lf 125907840311429) (lf 16846110906) (lf 12147990677)) (node (lf 52231030448159) (lf 16040845519) (lf 3260747) (lf 52231030448159)) (node (lf 1417261) (lf 6241869853) (lf 1417261) (lf 1417261))) (node (node (lf 11342585993) (lf 3825639465) (lf 128108474212521) (lf 11342585993)) (node (lf 10256777044239291965446) (lf 113812943986823) (lf 3178773) (lf 10256777044239291965446)) (node (lf 99517413531813) (lf 5704933395) (lf 3252619) (lf 99517413531813)) (node (lf 4228243495) (lf 6376087639) (lf 4228243495) (lf 4228243495)))) (node (node (node (lf 2483200005) (lf 11879686289) (lf 1876069) (lf 2483200005)) (node (lf 936828446616682632) (lf 4228341791) (lf 811091) (lf 936828446616682632)) (node (lf 118757323341960) (lf 8560262142083443769480) (lf 3309863) (lf 118757323341960)) (node (lf 127005338443943) (lf 9003002017000365523092) (lf 1490998) (lf 127005338443943))) (node (node (lf 4764803079) (lf 270246767524986916) (lf 495453140528414790) (lf 4764803079)) (node (lf 29139004465157) (lf 46734412161093) (lf 9224480056518695862450) (lf 29139004465157)) (node (lf 3394471141484863324172) (lf 15906611405) (lf 3162431) (lf 3394471141484863324172)) (node (lf 792726454291169416) (lf 14564384969) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 40133315338247) (lf 252231819058266134) (lf 57731273269289) (lf 40133315338247)) (node (lf 14295670933) (lf 1026937276964839556) (lf 8188182590) (lf 14295670933)) (node (lf 999903581552427150) (lf 5436465225) (lf 3342673) (lf 999903581552427150)) (node (lf 7315234853) (lf 6241755165) (lf 7315234853) (lf 7315234853))) (node (node (lf 1155085) (lf 12819341499) (lf 15906676909) (lf 1155085)) (node (lf 10671546503) (lf 127008023109831) (lf 3277079) (lf 10671546503)) (node (lf 125906229502117) (lf 14295916691) (lf 86871082516496) (lf 125906229502117)) (node (lf 12819226791) (lf 122609976598687) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 10000343173) (lf 1450129) (lf 486445941139210276) (lf 10000343173)) (node (lf 1204243) (lf 11732412989545260630046) (lf 2023669) (lf 1204243)) (node (lf 10404369013426501156891) (lf 1794253) (lf 3260715) (lf 10404369013426501156891)) (node (lf 127005875364007) (lf 51682885648454) (lf 1736788) (lf 127005875364007))) (node (node (lf 9597689991) (lf 103915996995749) (lf 131407143297191) (lf 9597689991)) (node (lf 10182836931262867980292) (lf 55530236715013) (lf 16577781975) (lf 10182836931262867980292)) (node (lf 990878240020267148) (lf 7449747535) (lf 3260741) (lf 990878240020267148)) (node (lf 1044931881915941000) (lf 4501428942933745877018) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 9731907719) (lf 1107989974220161190) (lf 7047028777) (lf 9731907719)) (node (lf 30238650327059) (lf 43435608825863) (lf 3187075) (lf 30238650327059)) (node (lf 1297054836638056464) (lf 14027448521) (lf 3309923) (lf 1297054836638056464)) (node (lf 11611185293) (lf 1826911) (lf 11611185293) (lf 11611185293))) (node (node (lf 112710479126669) (lf 16845856923) (lf 7449731119) (lf 112710479126669)) (node (lf 14429642887) (lf 1035945575865442438) (lf 3326235) (lf 14429642887)) (node (lf 1026919682631049348) (lf 51132995625029) (lf 1179664) (lf 1026919682631049348)) (node (lf 16040583343) (lf 6376103969) (lf 16040583343) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 11879702697) (lf 6308888608) (lf 1106053)) (node (lf 96217938911367) (lf 12685107381) (lf 1958121) (lf 96217938911367)) (node (lf 118209782210711) (lf 468414498119122952) (lf 3178789) (lf 118209782210711)) (node (lf 56628540153895) (lf 46734747664404) (lf 100066161770526) (lf 56628540153895))) (node (node (lf 13221601413) (lf 3691405331) (lf 8707908163813707907236) (lf 13221601413)) (node (lf 10403094675) (lf 12819226783) (lf 2023651) (lf 10403094675)) (node (lf 102815008776339) (lf 6241755205) (lf 3309873) (lf 102815008776339)) (node (lf 3837174995301750325284) (lf 8191327264458147414166) (lf 3837174995301750325284) (lf 3837174995301750325284))) (node (node (lf 11208351879) (lf 9002857884217955877012) (lf 9076870068535266164902) (lf 11208351879)) (node (lf 99516339626131) (lf 117111478853765) (lf 1007707) (lf 99516339626131)) (node (lf 34636831121435) (lf 14027448463) (lf 3162443) (lf 34636831121435)) (node (lf 1433773) (lf 16846119067) (lf 1433773) (lf 1433773))) (node (node (lf 92918464454789) (lf 31339772813353) (lf 128108608430249) (lf 92918464454789)) (node (lf 47832446984199) (lf 12027736546106405347334) (lf 3293443) (lf 47832446984199)) (node (lf 55528894275589) (lf 1728595) (lf 3285391) (lf 55528894275589)) (node (lf 3288719399) (lf 778319) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 11879702673) (lf 194620404039779) (lf 1089541)) (node (lf 927837191354310790) (lf 12684992669) (lf 1007715) (lf 927837191354310790)) (node (lf 10067542152) (lf 7969930299079227113608) (lf 3211559) (lf 10067542152)) (node (lf 10847144912193109417990) (lf 8117540287063797563540) (lf 1376296) (lf 10847144912193109417990))) (node (node (lf 1105927) (lf 12550856883) (lf 61029808365607) (lf 1105927)) (node (lf 1220629) (lf 1548465) (lf 1859795) (lf 1220629)) (node (lf 1286173) (lf 14832738501) (lf 3277117) (lf 1286173)) (node (lf 92919941079177) (lf 9076798001593970114710) (lf 92919941079177) (lf 92919941079177))) (node (node (lf 13356032135) (lf 34638307581975) (lf 57731273498665) (lf 13356032135)) (node (lf 14295474325) (lf 125908377182341) (lf 8255168575) (lf 14295474325)) (node (lf 855771350710796430) (lf 14966972559) (lf 3293515) (lf 855771350710796430)) (node (lf 3288703013) (lf 51133398294557) (lf 3288703013) (lf 3288703013))) (node (node (lf 13490069641) (lf 4228358203) (lf 15638012073) (lf 13490069641)) (node (lf 10671546515) (lf 127008023060679) (lf 3162391) (lf 10671546515)) (node (lf 125905692598437) (lf 5839151123) (lf 3187075) (lf 125905692598437)) (node (lf 7449468967) (lf 6376054863) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 1450157) (lf 486445941139456068) (lf 4630683653)) (node (lf 936845489248256140) (lf 4228309039) (lf 811059) (lf 936845489248256140)) (node (lf 14496743560) (lf 8560262142083443753096) (lf 3326247) (lf 14496743560)) (node (lf 100616656707719) (lf 9003002018649834291348) (lf 116561655005256) (lf 100616656707719))) (node (node (lf 2617434119) (lf 270246767524986900) (lf 495453140528414758) (lf 2617434119)) (node (lf 46731190509573) (lf 55530505183301) (lf 16443547861) (lf 46731190509573)) (node (lf 103914386186381) (lf 14832738445) (lf 3350935) (lf 103914386186381)) (node (lf 1044931881915957412) (lf 14564368585) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 40134925950983) (lf 105015642841255) (lf 7047258185) (lf 40134925950983)) (node (lf 117110136283269) (lf 1630279) (lf 8188051518) (lf 117110136283269)) (node (lf 2214846493) (lf 5436448841) (lf 3277149) (lf 2214846493)) (node (lf 7315365933) (lf 12839352759550854397980) (lf 7315365933) (lf 7315365933))) (node (node (lf 86321394720901) (lf 16845873339) (lf 1957999) (lf 86321394720901)) (node (lf 12282224791) (lf 127008023044231) (lf 3326231) (lf 12282224791)) (node (lf 125906229436549) (lf 14698602707) (lf 109960827043856) (lf 125906229436549)) (node (lf 11745419407) (lf 122610177982670) (lf 11745419407) (lf 11745419407)))) (node (node (node (lf 11074084997) (lf 1466419) (lf 128108474179749) (lf 11074084997)) (node (lf 1543675923) (lf 12819325111) (lf 2007267) (lf 1543675923)) (node (lf 10404369013426501148690) (lf 1794255) (lf 3309867) (lf 10404369013426501148690)) (node (lf 127005875298439) (lf 51682885648406) (lf 1753174) (lf 127005875298439))) (node (node (lf 10134560903) (lf 846776247694688404) (lf 9076870068535266394310) (lf 10134560903)) (node (lf 10182981046450943836164) (lf 55531042021381) (lf 16577781943) (lf 10182981046450943836164)) (node (lf 990895282651873428) (lf 6375989319) (lf 3211591) (lf 990895282651873428)) (node (lf 385069) (lf 14967087323) (lf 385069) (lf 385069))) (node (node (lf 11342520455) (lf 1107989974220161174) (lf 15638257893) (lf 11342520455)) (node (lf 47830836371475) (lf 56630687899719) (lf 3195139) (lf 47830836371475)) (node (lf 1351717) (lf 14027448465) (lf 3342691) (lf 1351717)) (node (lf 15906218149) (lf 778331) (lf 15906218149) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 1548349) (lf 1648378493358686254) (lf 918828892453707908)) (node (lf 14429905047) (lf 1646665) (lf 3178785) (lf 14429905047)) (node (lf 1368103) (lf 46734814781461) (lf 86871887822876) (lf 1368103)) (node (lf 16040452239) (lf 6376005665) (lf 16040452239) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 11879702697) (lf 6174670880) (lf 1204357)) (node (lf 113811198828687) (lf 12685107357) (lf 1958065) (lf 113811198828687)) (node (lf 118209782145159) (lf 468418346611163144) (lf 3227941) (lf 118209782145159)) (node (lf 56627600613383) (lf 50583239688212) (lf 109961766567966) (lf 56627600613383))) (node (node (lf 11074183301) (lf 12282405043) (lf 9003056068993060733092) (lf 11074183301)) (node (lf 14161191059) (lf 105015911309471) (lf 2023635) (lf 14161191059)) (node (lf 120407194820755) (lf 14027432133) (lf 3326257) (lf 120407194820755)) (node (lf 3837174991453258285064) (lf 9076798002144061571222) (lf 3837174991453258285064) (lf 3837174991453258285064))) (node (node (lf 13355835527) (lf 1098981675319459988) (lf 9076870067985174806694) (lf 13355835527)) (node (lf 117110136283283) (lf 125907571875973) (lf 1007675) (lf 117110136283283)) (node (lf 34636831121431) (lf 14966972615) (lf 3195211) (lf 34636831121431)) (node (lf 1532077) (lf 1810525) (lf 1532077) (lf 1532077))) (node (node (lf 11342520453) (lf 3825655861) (lf 15638241481) (lf 11342520453)) (node (lf 10256632915856606773254) (lf 12027736550504854511622) (lf 3326211) (lf 10256632915856606773254)) (node (lf 10773348923201055662084) (lf 5839167571) (lf 3309935) (lf 10773348923201055662084)) (node (lf 4228259887) (lf 6375989279) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 11879686313) (lf 15504023779) (lf 1409359877)) (node (lf 79724190736521) (lf 1564735) (lf 1007699) (lf 79724190736521)) (node (lf 118757323341960) (lf 8560226109437932765320) (lf 3227943) (lf 118757323341960)) (node (lf 100617059377319) (lf 9003002018649834406036) (lf 1474612) (lf 100617059377319))) (node (node (lf 1543577607) (lf 12282388627) (lf 56631493189671) (lf 1543577607)) (node (lf 29139004465171) (lf 12752224432) (lf 1859763) (lf 29139004465171)) (node (lf 51129505521685) (lf 15906480325) (lf 3309885) (lf 51129505521685)) (node (lf 97318121808009) (lf 119311441764553) (lf 97318121808009) (lf 97318121808009))) (node (node (lf 1122313) (lf 279253966913945638) (lf 7047274569) (lf 1122313)) (node (lf 12147925125) (lf 954875284611965060) (lf 7449862207) (lf 12147925125)) (node (lf 999886538786652302) (lf 16040714383) (lf 3342667) (lf 999886538786652302)) (node (lf 4094042157) (lf 6241820749) (lf 4094042157) (lf 4094042157))) (node (node (lf 13490266249) (lf 4094124083) (lf 200118431744044) (lf 13490266249)) (node (lf 12282159251) (lf 118210990497927) (lf 3211543) (lf 12282159251)) (node (lf 99517145063557) (lf 14430150867) (lf 3219847) (lf 99517145063557)) (node (lf 7449600047) (lf 6376054815) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 4630814725) (lf 11879653521) (lf 486445941139456036) (lf 4630814725)) (node (lf 936845489248256136) (lf 4228309023) (lf 679987) (lf 936845489248256136)) (node (lf 14496727176) (lf 181425459019852) (lf 3162411) (lf 14496727176)) (node (lf 127005875314855) (lf 1761367) (lf 1638472) (lf 127005875314855))) (node (node (lf 4764917767) (lf 252230719546621972) (lf 468430992672604198) (lf 4764917767)) (node (lf 46732801187861) (lf 55531042054213) (lf 16443547829) (lf 46732801187861)) (node (lf 103914386137229) (lf 1695823) (lf 3178821) (lf 103914386137229)) (node (lf 1044928033423917192) (lf 119311374647496) (lf 1044928033423917192) (lf 1044928033423917192))) (node (node (lf 40134925950981) (lf 100617327796375) (lf 7047258153) (lf 40134925950981)) (node (lf 7822230220957683957892) (lf 47834058006599) (lf 7382745150) (lf 7822230220957683957892)) (node (lf 2214846481) (lf 5436416017) (lf 3318163) (lf 2214846481)) (node (lf 11879686309) (lf 121510666338508) (lf 11879686309) (lf 11879686309))) (node (node (lf 95117487743109) (lf 16845889723) (lf 7449927759) (lf 95117487743109)) (node (lf 14429708439) (lf 963883583378350214) (lf 3162395) (lf 14429708439)) (node (lf 810742502202318980) (lf 14430134419) (lf 125353990062096) (lf 810742502202318980)) (node (lf 16040452263) (lf 122610177917086) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 13221568645) (lf 3691421747) (lf 130307497435301) (lf 13221568645)) (node (lf 3422740499) (lf 12819325087) (lf 2007251) (lf 3422740499)) (node (lf 87421711769747) (lf 14631420108) (lf 3326251) (lf 87421711769747)) (node (lf 819750800968704134) (lf 47834259308566) (lf 1867876) (lf 819750800968704134))) (node (node (lf 11208302727) (lf 1098981675319574692) (lf 9076870068535266394278) (lf 11208302727)) (node (lf 10537312403) (lf 11953940561512800755716) (lf 16577650871) (lf 10537312403)) (node (lf 990895282651873420) (lf 7449731143) (lf 3227975) (lf 990895282651873420)) (node (lf 483373) (lf 16846135515) (lf 483373) (lf 483373))) (node (node (lf 13490004103) (lf 1107986125593821334) (lf 128108608659657) (lf 13490004103)) (node (lf 47832446984211) (lf 47833655336967) (lf 3227907) (lf 47832446984211)) (node (lf 29140078370853) (lf 14027432137) (lf 3178861) (lf 29140078370853)) (node (lf 12684992653) (lf 6376054863) (lf 12684992653) (lf 12684992653))) (node (node (lf 87420906365063) (lf 33539064504349) (lf 16040911055) (lf 87420906365063)) (node (lf 118208171532435) (lf 40136939708425) (lf 3211553) (lf 118208171532435)) (node (lf 30239724216359) (lf 51132995510293) (lf 109961632350236) (lf 30239724216359)) (node (lf 1450033) (lf 6241787937) (lf 1450033) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a2d1c2dd0735 0x9821efc2e307be 0x91a12cc2590952 0x97211ec23d0942) (w 0xd9c1ce4247844e 0x128624784d484c3 0xc122d2c28b0481 0xe82229c2dd08a6)) (q (w 0x127421445a785ba 0x5fc1274425884a 0x14640b381c3052a 0x137c26d84e10a0a) (w 0x10fa214c00309b2 0x94224ec4a9095e 0xe322d4c4d50922 0x9421c6c395093e))) (q (q (w 0x16ae0718395843e 0x2a2d6c3670705 0xeaa2d7c0ed01e6 0xe421d2c3a5094e) (w 0x14421d5c0d5058a 0xa940e445118aca 0xd9c1cd429f853e 0x16ce2b785468b63)) (q (w 0x10822dac4930831 0x99c11b45b788d6 0x16ee17684428b73 0xea22dec4bf04b9) (w 0x123c26845bf85da 0x170e17783a48b83 0x7222e2c4ef01cd 0x87c2dc420f841e)))) (q (q (q (w 0x14742ab854c8b73 0x9022e3c1c3062e 0x9722e4c0c70456 0x13a428f45cb851e) (w 0x125420c451f8386 0x13c62b584f08b9b 0xc4a2e7c2270481 0x13d22e8c311064e)) (q (w 0x75c0e444f589d2 0x175610e82368ba7 0x97a2ebc4c509a9 0x532253c4a70962) (w 0x125c1c240a5814a 0x147628e81c28bb3 0x2a2edc4a10739 0x97a2eec0fb01e2))) (q (q (w 0x3bc00545df897e 0x8640dc45e181f2 0x1b408a45e388da 0x1796064811680db) (w 0x12ca2f3c2c3084d 0x125c11a44c98992 0xc5c2d985628bd3 0x15ac26f45b388fa)) (q (w 0x17b600185190bd7 0xc5c00185eb0a91 0x17be10f82328bd7 0xe6a2f8c56b0a91) (w 0x87c12745f387c2 0x139e27484e68beb 0x692274c22b0155 0x8b40e445f782c6))))) (q (q (q (q (w 0xf4405b83828bf3 0x58c22c84188bf7 0x138426f80028bfb 0x8dc24b838289bf) (w 0x13261ba84c889c3 0x17e60cd85f904b9 0x7222ffc227047d 0x48409f46018326)) (q (w 0x17b62f681c2827f 0x70a301c1730bfd 0x152418b45198a32 0x181614281c88a93) (w 0x902303c5d9046d 0x124426a41d983b2 0x182e1e783808c13 0x136626d84d90005))) (q (q (w 0x160c26dc3d10705 0x183e1e884028c1b 0x17ca308c0d90741 0x87c129461386ce) (w 0xb3616684268c2b 0x25227bc56d09ed 0x8bc25946178426 0x2dc11a461986e6)) (q (w 0x18760aa84028c37 0x12ca30fc36f074d 0x22a13cc27b04f2 0x1bc08b427b83ea) (w 0x181614486048c43 0x232311c36f0721 0xddc1d4462583ea 0x722313c4bf0202)))) (q (q (q (w 0x171a143c287051a 0x10da314c47708f2 0x74121462b8926 0x17f2316c0cf022e) (w 0x1a42f245fd856e 0x18c616a84468c5f 0x6c088463388ea 0x7c42e9401b822a)) (q (w 0x174e069839083e3 0xa31ac4b906de 0x12ec22144e789ce 0xc2231bc40f08ba) (w 0xadc1c3463980b2 0x18f604081528c77 0x18fe25b81750485 0x91a320c1f704b5))) (q (q (w 0x7641214643897a 0xe44161817883b3 0x103c21e46458486 0x192623a84468c8f) (w 0x14e2325c01f0721 0x14e615f83170be2 0x17c62c580e30b25 0x19362cb82b70b3d)) (q (w 0x426113822b0211 0x193e01181db02f1 0x9ea312c0450c49 0xec431a427b808a) (w 0x169606585a48c6b 0xb322f3c4b50bcd 0x12e42e942cd896a 0x17e625e85f88ba7)))))) (q (q (q (q (q (w 0xa272c4e50005 0x138c00144dd89ba 0x138e28b81c28007 0xc5a0e1c51b0385) (w 0x151c18b45178a8a 0x15162a583168a37 0xc5a2a3c54d062d 0x157420643178a9e)) (q (w 0x15362ad840c8a97 0x14ca206c5590819 0x15b427645338ada 0x138e2b684e289db) (w 0x103228bc56d0a2d 0x15bc26e440d8ada 0x146e2b7851a89bb 0x143a283c56b0a0d))) (q (q (w 0x15ac29f450f8ad6 0x14ee2b2853a8a7f 0xa291c5650a45 0x15940e140038aca) (w 0x15162b285448387 0x13922a0c5570a81 0x155c2a344e58aae 0x142e29a850a8a8f)) (q (w 0x145227dc53509f5 0x14d429845158a6a 0x149e29a85268a63 0x8ca29ac5f904b1) (w 0x17b22a7c1630b9a 0x5e22abc2230442 0x5e612181d9003a 0x156614b82670b55)))) (q (q (q (w 0x156e133821f0469 0x157606180d10015 0xe841b682df09bd 0x3e40054565873a) (w 0x15b60b782428ad7 0x15be2cf84550b2d 0x16ae11e864f0281 0x17361b583690bd5)) (q (w 0x7222ecc5d90469 0xaba109c2130412 0xf742eb45f9851e 0xddc07f80aa8c9f) (w 0x316062811f0456 0xe0207fc22504a1 0xf7420146518792 0x194a32ac3c90ca7))) (q (q (w 0xcc403e43cb8796 0xa5c1f484d68ca7 0x19660c182528caf 0x170a149c29309a9) (w 0xfcc1d241038206 0xeae25c83aa8b87 0x196e0f381e909a5 0x19760f381e909ad)) (q (w 0x157c237465f8406 0x138c29046618a2e 0x145c2a845218406 0xbb41d1455186b2) (w 0x79c12743a38976 0x199601b84368cc7 0x1992333c28b0b05 0x102c20a4665806a))))) (q (q (q (q (w 0x19ae1a985488cd3 0x10f2336c4b90b35 0xcec268466f85da 0xc1a338c3e5080a) (w 0xac005467386a6 0xdbc1d785be8ceb 0x19e614784d48cef 0x106233dc4c709a5)) (q (w 0x14fc2a444098812 0x66c21f467d85ce 0x764322467f8902 0xeac25c822b018e) (w 0x1a061b283808c8b 0xe8e1d7836f0745 0xe3c1c8832d05a1 0x162a003c007018e))) (q (q (w 0xf742a343af87d2 0xf742a4468387ca 0xda4328468587ca 0x85410581c88ca3) (w 0x1a1e17683a48417 0x1a262e882d30621 0x110c21e81f7033d 0xc4c00f830a833f)) (q (w 0xc4e169830a83ef 0x2a345c0c70721 0x20404a468d86ee 0xcf4202420d841a) (w 0x101219ec3530606 0x6403e43e787ce 0x22a00cc095012e 0x1f60a8814f03f2)))) (q (q (q (w 0x22e03480cf022d 0xc12347c0fd0221 0x192426b4691856e 0x1a4e040814c8c93) (w 0x129e07e84a70751 0x45234ac05f0015 0x304005469781e6 0x3ec08a4699819e)) (q (w 0x44401e81168d37 0x44234fc00b0d3b 0x14dc15f46a181ee 0x131c26a453789b2) (w 0x18ae31585a28d47 0xa3c06c825902fa 0x5cc21146a58b4e 0x18c08646a788e6))) (q (q (w 0x7ec32046a98192 0x190610982ae83f7 0x8f4120822b0ce9 0x54a356c3930d57) (w 0x5c411e46af83fa 0x1ace25d83a88d63 0x16fa35ac1dd02ed 0xb0c1c845bf8976)) (q (w 0xc4e0fb83128d6f 0x1ae61d383470751 0xcb61c7832d0721 0x45a35dc4810915) (w 0x17c34b46bd80ce 0x1afe02e81b88d2f 0x45235bc4b50d6d 0x1b0e1d986c180be))))))) (q (q (q (q (q (q (w 0x432362c29f055d 0x17408646c781a6 0x18861da86208d93 0xe32365c2f10621) (w 0x1ada366c0d30586 0xddc2df46cf86e6 0xd8403d80988da3 0x17c1a1830c80f7)) (q (w 0x1b32369c0fb074a 0x86c04c46cd876a 0x1b5e07e81148dab 0x108236cc375074d) (w 0x127c25684270d6a 0x1b3e06186ce8d6b 0x452360c0f90d81 0x10425346db80de))) (q (q (w 0xfda253c4bf007e 0x129c08a46dd8636 0x187e25f861e8dbf 0x12dc0b880c10485) (w 0x1b8e0ed81768dc3 0xe941d382f50d19 0x8a411f468d8976 0x814107423f82e2)) (q (w 0x64c10381b8840b 0x83e25e825a840f 0x171a33bc4bb0ced 0x139a372c291052a) (w 0x13a2373c0b10172 0x722063c373018e 0x3d404446e984e6 0x10e13d82590086)))) (q (q (q (w 0x45a044c5570469 0x55c2024557876a 0x19640b346eb86ae 0x1464272850701ca) (w 0xe41cf45078a3a 0xb92376c0e504a6 0x3542b646ef8672 0xed41d540d58972)) (q (w 0x66c150825a8757 0xf4430e425b897a 0x18761f4861c8adb 0x19ba2e0c5c10739) (w 0xcbc167466f881e 0x109c23882ce8de3 0xdcc32246f38846 0x12dc142823e8c8b))) (q (q (w 0x43403783b6847f 0x14ec29646f58222 0x1b4215fc283057e 0xecc2df453b81e2) (w 0x1b3e1da86ce8b7f 0x81a29dc3b30a75 0x12e4003420788c6 0x1ab625c86ac800f)) (q (w 0x110622084a50889 0x1a222c22b0dc1 0xa4344400786e6 0x58c2dc46898622) (w 0xf241e783168da3 0x27433285ec8dc3 0x8dc11981e704da 0x87c2fa8253034a))))) (q (q (q (q (w 0x73c11941e7830a 0x61410f81e7034a 0x79c007823683cf 0x61422681a7043e) (w 0x12620f3c1630816 0x59411b440b8a96 0x11360c2825282cb 0x93a2f6c4110965)) (q (w 0xb42137c26d04de 0xae196802b083a 0xe0a20ec05d0015 0x1406b46658926) (w 0x89412946f78012 0x13ac05d46f981be 0x7340b440bb89b2 0x1af606986bc8df7))) (q (q (w 0x16742d083e10b4d 0x56420346fd8b2e 0x6ec23186fc8dff 0x8f406c816f055a) (w 0x1af41d8810d02de 0x19c06a84b10756 0xf641c940d581a6 0x12410c81b28757)) (q (w 0x12e4121822b0016 0x1c0616883928d7b 0x12e4265831b077e 0x130425943bf850a) (w 0x8ec25c8463077e 0x104410386048e07 0x12410c86bf0e06 0x42c35e83b101f2)))) (q (q (q (w 0x104606980d5076a 0x181410384c10bd9 0x104400580ef077e 0x1af411d83b10972) (w 0x34c06a83b50216 0x16841f485a68477 0x165c231858b0b3a 0x3cc02482190d7e)) (q (w 0x35411d83730016 0x3ce06c83b1076a 0x2c02482ad0365 0x42c079844502e2) (w 0x1b2400540f381aa 0x35406984450477 0x8ac11d42ad81e6 0x35406984b90486))) (q (q (w 0xc6c1e087008477 0x4a61b980c70252 0x4a21dfc0f30d8d 0xb441d541298972) (w 0x122c1fa86ae8757 0xc6419983290823 0xcbc19384108667 0xeac18c83330726)) (q (w 0x31c0948127053e 0x6c402e800b06e6 0x8ec3028205077e 0xa1414580f3055a) (w 0x35406984b90512 0x1bf2063c3b1076a 0x174103810d01b2 0x90411583b50016)))))) (q (q (q (q (q (w 0x3541d884b901a6 0x5ac12082290392 0x31c25c80d3047a 0xfbc14b85da818f) (w 0x6440d940e381c6 0xe4431082d081e7 0x1ac412084b1065a 0x45a094c0d30972)) (q (w 0x5ae06380d30362 0x6c606a86bf0015 0x1a0d7c1af022d 0x5c40dc81b100de) (w 0x1e06980c7035e 0x5ac00381ad022d 0x722003c0c701a6 0x2c02e820501e6))) (q (q (w 0xa1400382430456 0x34c25c81290512 0x15f2003c0c701aa 0x15c2063c57302b2) (w 0x31e063815502ae 0x4f40fc81df0dd1 0x3560a8814f0276 0x944127803501d1)) (q (w 0x4a62a182e481e7 0x4ee20283230805 0x5ae02e81950371 0x6b627285130315) (w 0xfda0d7c5450aa9 0x117c33741b1877a 0x165c1ab857a83f3 0x81e3738316840b)))) (q (q (q (w 0x75e0ee81d70915 0x135a0eec3ed09ad 0x4041d3423b87c2 0x8da156c377097e) (w 0x3f430f432382c6 0xcbe26e85c4864f 0x11f2199c09d0175 0xacc2f543ab83d2)) (q (w 0x3441da838c877f 0x5f421f43ef858a 0x1aac25885d28823 0x12e4069869d0482) (w 0x155602581148983 0x15c62a4853f05c9 0x6a22e2c185049d 0x87c2e245d3830a))) (q (q (w 0xe5613383948b8b 0x176e08a80a3022d 0x174a2f6c2650b89 0x3f412c45d384d2) (w 0x188606881168c3f 0x1842094c4e70251 0x432308c26305aa 0x37c1ce466f8192)) (q (w 0x1abe06181108d57 0x1ac607880c30225 0x105a35ec609049d 0x43220bc1d103aa) (w 0x41412c46bf81ee 0x18ae16e862a8d8f 0x1b1a026c04d05f1 0xf8420046c78546))))) (q (q (q (q (w 0x1ba60b182328d93 0x193a37ec04705f1 0x11dc2684701851e 0x138c2af470387ca) (w 0x14640c184de8abf 0x1c1e1e784068e0b 0x1bd200fc01f0719 0x123421a47098196)) (q (w 0x1c36033866e8e17 0x10d60f581ef0869 0x13ca387c0d10225 0x1b6a388c0f30006) (w 0xadc2da46db8766 0x11e023814e8b6b 0x16e20a7c0b909bd 0x99c30a471382ba))) (q (q (w 0xe6c01b83328c2b 0xe6a38ac36704c2 0xa8c12346ef8dde 0x16842c9858b097a) (w 0x6ac0f2818c8e2f 0xe40d34719834e 0x6a40de818c8e37 0x5a638c86fb02d2)) (q (w 0x1374272850d0a12 0x174c37d81a6831b 0x1bec0d441bd830a 0xbfc29b45d3834e) (w 0x70c29646fb8022 0x14b60e781c38506 0x16ae065828b0b55 0x1524282850f02d1)))) (q (q (q (w 0x92c2e945178a2e 0x14540b4424b8932 0x5a6206854b0a0a 0x5a424c83b90a2d) (w 0x92a04fc18d013e 0x5a62a585090772 0x61429b8017034d 0x17aa0c6c6fb05ba)) (q (w 0x5a2125c2b905ae 0xae412584e709ca 0x37c0c686fb06ce 0x171a0b4c325006e) (w 0x27a0c0c2e30302 0xae416b82ff02d2 0xdc19283670b46 0x69c12681dc813f))) (q (q (w 0x14dc2b88017067e 0xdc06f818d0df6 0x6362d5858282d3 0xf441e384130b1e) (w 0x3741ef871683bb 0xdc06c85370a72 0x15c20b4c39b02d2 0xa3c26b833f0862)) (q (w 0x6ac0d381ff055e 0x199c0b48011002e 0x5a62c7839b006e 0xb8e2c982270b49) (w 0x9840ee809f02d1 0xf2419283670736 0xd9c1c1838507a2 0x5a60ee85ac813f)))))))) (q (q (q (q (q (q (q (w 0x16020eec19d0885 0xb8c2c143b98b56 0xf441e383b9096e 0x27e04f826902d2) (w 0x128c261867904b9 0xa7415081c882d3 0x163a1dcc25d053b 0x6aa04fc5ad013e)) (q (w 0x173a206c00f0026 0x160c2c985ab096e 0x9342eb44a38cce 0xadc15985d30496) (w 0xe6c01b84e50a12 0x8e2261c26106ce 0xa4a282c15f039e 0x197428c4293898e))) (q (q (w 0x131418b45178a0a 0x14e626b84d5067e 0x6ac24a84170df5 0x14640af82370472) (w 0xa4c28b85390532 0x92c14885d6882f 0x58c0af85370852 0xdc10f80df0b72)) (q (w 0xe1419282610736 0x130a24ac3670706 0xbfe1b3839b05fe 0x12562dc81610929) (w 0xe0c1c28325082d 0xe6c01b84e709be 0xdc197826106ce 0x105e13083670736)))) (q (q (q (w 0x10a2261c2910d45 0x105a214c21f02be 0x58c15e82370446 0x10a215ec367070a) (w 0xf34141442982c6 0x143c29487190302 0x794282851909c6 0x8e40d381ab0442)) (q (w 0xdc0b08011046e 0xe1419282610736 0xcba008c3670706 0x27430780b502aa) (w 0x14441ef87188443 0xf3627784f30a36 0x14640c0850f0e31 0x51c2024181834e))) (q (q (w 0x10c42a884d709c7 0x138a1efc3df0b46 0x146c218c5390672 0xf7c38c850d0a2a) (w 0x39c14981810402 0x194432e83cf079a 0x4c20681a70702 0x88438a800f002a)) (q (w 0x2741b3839b006e 0xc841ac40e784c2 0x10040ac82ff0672 0xf4430785530702) (w 0xe6c01b833309ce 0x39c130809d06ce 0x151c2b383aa8303 0x6141e784d7067e))))) (q (q (q (q (w 0x69c1c08651049a 0x3c00a8013081a 0x98404f80e70302 0x1352073c3670736) (w 0xa0a0c0c4c704da 0x8060c086e10a62 0x60410082d7057d 0x57c20b8223046a)) (q (w 0xe142fd839b02c2 0xd9c1c182bd079e 0x88c00884168403 0x1b82008c201046e) (w 0x14e2100c3cf0862 0x100c20081470642 0x1b9c19782010702 0xdc00880b90162))) (q (q (w 0x4613083670736 0x93414181cf0349 0x5fc19f847c828f 0x51c2e285f509ae) (w 0x14ac26184290466 0x2e437384df0ad2 0x4410f80df092a 0xe6c01b80e70bf6)) (q (w 0x163a008c26106ce 0x541c083c70946 0x884056809d0176 0x441358269013e) (w 0xd9c130839b006e 0x2762a3854c8023 0x27e05c81610b71 0x92a05dc52b0505)))) (q (q (q (w 0x1c6a073c2b305be 0xbc0d341478066 0xbe0a3839f006a 0x1b8a008c3e10021) (w 0xa0411c41478046 0x1334205420182be 0x8861298251030a 0x3fa125c45d0841)) (q (w 0x103c12540ff81be 0x460d180108497 0xaf610f82670dd9 0xafe362816d0375) (w 0x24216fc42f0315 0xb7c24c42ff8102 0xaa415381c885bf 0xaa605686f4854f))) (q (q (w 0x3641cb83790b5a 0x47c06a433384c2 0xce62b5859281ab 0xb7a1acc0110b19) (w 0x94412984cd052a 0x35607680d485bf 0xf4406c87090b05 0xe5c1bc833304c2)) (q (w 0x5ea076c35907c2 0x5ee0d981b908d2 0xefa076c0ed0b1d 0xaa41c243ab8572) (w 0xe5c1bc826101b2 0x4521dfc3e106ce 0xcbc04d801b083a 0xf2407380dd01b2)))))) (q (q (q (q (q (w 0xde417e82b9076e 0xe6c01b83bf072e 0x39e1f0826106ce 0x160c197c0bf0015) (w 0x6ec0b586f5004e 0x165c037821908da 0xd9c2fd839706f2 0x3b413080e701b2)) (q (w 0xcca073c59307c2 0x442c680e707c2 0x126421782e481cf 0x94428984cd0a82) (w 0xfb41cc82df04a6 0x146414a853882d7 0x5c0e884e709be 0x8dc11a83250302))) (q (q (w 0x37c154821f070a 0xf842d8826101b2 0xaf4133839706f2 0xaa607380ed06ce) (w 0x5ac1cf80d90de9 0xde41f583ed0756 0x87c1338011072e 0x2c415e80ad0702)) (q (w 0x39c1b382a90706 0xde437a401181da 0x4413080d9015a 0xd9c1cb82a90706) (w 0x7641dc401186b2 0x120421f40e7844e 0x5ae033841c81db 0x1bc2154c55505f5)))) (q (q (q (w 0xaf621384230052 0x1092023c04b008d 0xbea16fc4710582 0xb9618883150682) (w 0x1762192c4750881 0x9f42fc4333802e 0xe66377840086b3 0x111a192c2d50649)) (q (w 0x7440e1439f85ee 0x10a2136c26d0387 0xd5c31c43b782c2 0xb1c0ba8426877f) (w 0x1260248442879b 0x722192c17d0649 0xa9c29a43df8cfe 0xfae1db8232854f))) (q (q (w 0xb1c0878027084d 0x1540d443ed80d2 0x2140fe839e8817 0x943294085810e) (w 0x7e625d81f8810f 0xb7a193c3b1064d 0xec435842df88ce 0xf3625b83cc873f)) (q (w 0x21220bc4bd0cfd 0x12ac0b4408583ea 0x7d613283b682d3 0x18aa06ac0bf01a9) (w 0x9c408d43b782fa 0x1076091815084e3 0x17cc35e832509ad 0xc8429b432587c2))))) (q (q (q (q (w 0x98c14784d68853 0x110c22084af08ea 0x17cc1ce82d501b2 0x1c62217c3e1097a) (w 0x20c0a9443182c2 0x103c22f85e688d3 0x110424e8610892b 0x1284268828f08ea)) (q (w 0x12f41f0842f091e 0x110626283ba885f 0x128e13f82810a39 0xa3c22384af041d) (w 0x170425082d508ea 0xe7625e839d0742 0xc961f084a10649 0x39412980390741))) (q (q (w 0xb26164831e8743 0x87c0b1815f0a0d 0x136427580bc8957 0x137c0708564817b) (w 0x138e1b686aa81c3 0x4ec20283cb0cd5 0xa540bf85f48277 0x135c319839a89d7)) (q (w 0x1fc049439b8942 0x8840f5851e80ff 0x37c37c80ff09c6 0x87c36881f506da) (w 0x24e2dc855b03a2 0x24c06fc0e50cb1 0xa7429a4093843e 0x2bc05984e481cb)))) (q (q (q (w 0x87c37440ff8946 0xdb613e86e88443 0x5ea059c0b302c9 0x11640d541658322) (w 0x934250417b82c6 0x64631585a70b46 0x93605e852d0819 0xf4e1aa83d3080d)) (q (w 0x37c271829107d5 0x1a8c0fa43eb843e 0x138c1f5823301be 0x77c00c41f5843e) (w 0xed41c54019812a 0x77e27180bc812b 0x83a04ac2c30129 0xed435b420f833a))) (q (q (w 0x1036069839287d7 0x3762b280dd01c1 0x1902070c1af07a9 0x7bc23e41af838e) (w 0x6bc29a43d589a2 0x12842d141af8546 0x4c4097855a88b3 0x4c614c84d6825f)) (q (w 0x67a14cc0d10d69 0x101223ec4a9095e 0x16fa251c35702b2 0x1a438744e581fa) (w 0x10ce22884328a0b 0xe0a283c47f0c8d 0x120c0eb450d8bd2 0x7160e2831906be))))))) (q (q (q (q (q (q (w 0xe2a0ebc17f0e09 0x19a214cc38d0532 0xa040b34483856e 0xea41e183f682cf) (w 0xa8c2de43a9874a 0x2c405c87108787 0x2c40a743f7843e 0x6241708438829f)) (q (w 0x2c41b583828313 0x10040a584068a23 0x144e148867a8297 0xe42206c4b90819) (w 0x16d41c0451581a2 0x146617985068a2f 0x242015c02b0721 0x10821a2c099068a))) (q (q (w 0xfc436c439188e2 0x126024819e8843 0x4aa28ec4b90d15 0xdcc28e412b8782) (w 0x111e24284468a3b 0x169415782290415 0xfc4164428b8516 0x6d610c81b4890b)) (q (w 0x8e228ac2c50a29 0xf620e7c1cf039a 0x2321ecc319063a 0xf14265408d83fa) (w 0x14620fec2790966 0x11c412542798976 0x41425f83ac8497 0x2361a7808c878b)))) (q (q (q (w 0x242168c4b505a1 0xb441c7434f8426 0x11ec2af4471871a 0x10640e9866108de) (w 0x20400c41d3882a 0x3dc08a40198412 0x12c412b83ac8833 0x11ee034869484af)) (q (w 0x182a265c3190db9 0x117413c45198566 0xf561ea84d484f3 0x134428fc33f0605) (w 0x1fa295c3e506a6 0xcc173407f80b6 0x100229ac3030612 0x59229bc3e506a6))) (q (q (w 0x1410c8287051a 0xbd4359416580ba 0x8bc080825e8a73 0x3443254541897e) (w 0x7e068801e8a97 0x106a068c4bb074d 0xa1c15743a783a2 0x84c143813e8837)) (q (w 0xd4c1f3413f8412 0x9419882ce87cf 0x12f417881dc804b 0x108c0f085fe859f) (w 0x12dc207833182e6 0x103c0b986f308be 0x9cc2e7454d896e 0x9cc054864284e7))))) (q (q (q (q (w 0x190a053c4b7014e 0x9d413b85cf0146 0x103c25e80a70966 0x722053c4b7044e) (w 0x12dc207819b0662 0x28c12f40a9814e 0x28e25e80a9044e 0x5cc21181e10489)) (q (w 0x7ec0e441e1896e 0x2a421f80a303c2 0x89c20784bd014e 0xf3415e863e8147) (w 0x83a053c4b702ea 0x28c2a6800b053a 0x29e2078227014e 0xa415e82cf0015))) (q (q (w 0x103c0b981e1084e 0xa605184b7044e 0xc7a054c4b70d4d 0x12cc1b882c90722) (w 0xbdc025826304ee 0x72425b82270876 0x29c20784170152 0x2a025c47f097a)) (q (w 0x5d400541e1859a 0x83e0ce81e103f7 0x103c051804b0886 0x10fa025c4bd014e) (w 0x29c051840f041e 0xf34005420f897a 0x103c107804b059e 0x19d431a404b8146)))) (q (q (q (w 0x103c02580a303c2 0x12f417a81dc83c3 0xb2c23f831e83bb 0x7ec213420f8016) (w 0xa40e484c9041e 0x12f4221843d0336 0x78405184b7044e 0x7ee207804b03ba)) (q (w 0xb2c18f84c907bd 0xa40058175084e 0x28c25b8227097a 0xbcc20781dd03c2) (w 0xa622e804b03f6 0x12dc14e86050c05 0x28e11681f08097 0xc520bac3b50a09))) (q (q (w 0xc6c1fa41e186be 0x12e42e441f18632 0x25625a809483f7 0x141a107c1050785) (w 0xa84025424588ba 0x98e13284ea8097 0x1b7a139c4550d21 0x3d40d740f981f2)) (q (w 0x8861328220835f 0xa6213ac2b70a2d 0x9942554277896a 0x165c22785a084cb) (w 0x1684225859e8533 0x8fc30081b48543 0x2a620780a902e2 0x16320b8c2c10495)))))) (q (q (q (q (q (w 0x12620dac59f08ae 0x116c2c6409d813a 0xd54383423f8b2e 0x69633181a48497) (w 0x12ec207845f0b75 0x7ac0f78438857b 0xb26326830883d7 0x1a1a165c21f0c35)) (q (w 0x17e411d42cd8766 0xa1c21e8475090e 0x17ec309858305aa 0x12f405384170b1e) (w 0x103c224836706f2 0x6d42c684510b42 0xb7c18f40a78022 0x50409e81470246))) (q (q (w 0x150c19b8399078e 0x2e4373827d0252 0x163c04981f5015a 0x116c11f81b506ce) (w 0x11442d083250522 0x38c2c580110892 0x984309803709c6 0x1634053859304d2)) (q (w 0x12dc145409387c2 0xa3c0da80930253 0x112422885a1064a 0x164c2c682690022) (w 0x2d42144093814e 0xf4426d83810d92 0x138c01b80930b06 0x29c2c9861304c2)))) (q (q (q (w 0xd9c2c6845b08ae 0x136a01bc3e10022 0x98406c86f5015a 0xf841b38379072e) (w 0xa82049c583006e 0x6640b285f1057e 0x5ac00581b9032a 0x1c3437a80bf0196)) (q (w 0x864049826101b2 0xde41cb83e1006e 0x63201bc0110892 0x1832049c3c707a2) (w 0xce2053c0ad0196 0x3bc19c413d8c5e 0xdc003859a828f 0xa4113817882cb))) (q (q (w 0x5641f084048053 0x9620c6c57b040a 0x12c1f085a1076e 0x8fc2cb85930052) (w 0x2c336822b02f2 0x4340c6805b00c6 0xdc2cd8111076a 0x54a014c58302ca)) (q (w 0x6414f808103e2 0xe5c1a880e30b16 0xf1c20640198c0a 0x12e18484010562) (w 0xf8c2c5829f0c79 0xa400c804b07b6 0x8ac0fd81d90c0a 0x18c02d800b06e6))))) (q (q (q (q (w 0x8fc086804f031a 0x166c08883b50b2e 0x5942c180370cda 0x12c1a886ba8033) (w 0x114c2d040298412 0xac420f83e30052 0x1c41b9851d0056 0x5e4121862d0016)) (q (w 0x19b41cb81430212 0x59411f80190b1a 0x1304302869d0b2e 0x45c02780370b36) (w 0x152c258862c8053 0xa42c585af0057 0xdc336859b022e 0x81437f40298032))) (q (q (w 0x5f4223404b8af6 0xf6417b847d04a6 0x12bc2548005072e 0x874134844d0b42) (w 0x1c611385930b1a 0x2141df834f0af5 0x181414482b1010e 0x168403886ad0726)) (q (w 0x4242c98269089a 0x12bc25882270452 0x166c1cb84a9043a 0x3642c680370cda) (w 0x1c60028597047e 0xf8c0aa85650275 0x84c04880810b16 0x8c0c6800d01b2)))) (q (q (q (w 0x9041218605050a 0x160c01b866d00e2 0x64085859702ca 0x51c2c9400d8052) (w 0x342d7858b01c6 0x22c34f400d8032 0x166c00683b50c8a 0x16e2006c165006e)) (q (w 0x6613385ef01fe 0x8e031805b0015 0xfc41d683c50091 0x1ada014c3750976) (w 0xc7c0058371004e 0xc54188835b05e2 0x12541da86cf08f6 0x166c25a81710586))) (q (q (w 0x163422885a1006e 0x9e22481b5047e 0xc7c160835f061d 0xfc32b858b0052) (w 0xaf41768593033e 0x7e423a84bb04f2 0x9c2ce8449081e 0x163422885a1036a)) (q (w 0xecc1854029847e 0x1392024c2c106be 0xa4024831f06ea 0x9c2ce82ed04f2) (w 0x6d411f84510b42 0x32013c58d0892 0x16bc2ce81090b4a 0x1a7408b802b0bba))))))))) (q (q (q (q (q (q (q (q (w 0xa625c80d30222 0x11d42f986310b41 0x8ec250845902fa 0xa2c1f0828f049e) (w 0x9a4254821d095e 0x1c006858d0b4a 0xed42cb84b901a6 0x1e01483b10b3a)) (q (w 0xb741f086a508b1 0x12e400382e28057 0xa41d8859d001a 0x2a414c400781a6) (w 0x1b6a006c4490ade 0x166c01b859d0bba 0x1bc08b80cf000e 0x166c01b859d0766))) (q (q (w 0x11141644029800e 0x13c035816b040a 0x166c0148597001a 0x15b4333400d800e) (w 0x43407b858b075e 0x166c01b859d001a 0x432024c23d000e 0xdc2ce85dd001a)) (q (w 0x1240b780070b36 0xda41b583aa801b 0x29c1c385370093 0x160c005802d07a2) (w 0x2b406580cf0182 0x166c0148597001a 0x1241c1400d800e 0x5cc14f4029870e)))) (q (q (q (w 0xebc3338153047a 0x1004326815907b6 0x15ec10283bf080e 0x2b408680230076) (w 0x9c2c685370052 0x3ec0168009001a 0x166c2cb80370b3a 0x3ec361403b800e)) (q (w 0x32c1e885828093 0x16e003859b021a 0x18e16c86370b41 0xb9a038c2270bbd) (w 0x1524285853f037a 0xadc15c80630dc2 0x8141df83070c9a 0xdc2ce83c9079e))) (q (q (w 0x164c134857b0b2e 0x8c020803f00e2 0x12401d805b009e 0x34013858d0462) (w 0x167407d802d0012 0x26003859b006e 0x13c139845d0b3d 0x10fc207859e8077)) (q (w 0x12ec23a803b04e6 0xee02780370b3a 0x314086801d0015 0x199c11e83af01ee) (w 0x166c01b859d0b06 0x760048699000e 0x10630282ab0c79 0x57425b82750b3d))))) (q (q (q (q (w 0x8ac020823d0482 0xecc2cb804b0046 0xf4407b8111021a 0x1a6401b859d075e) (w 0x166c00680270012 0x7600e83db000e 0x162c020c2970b51 0x19f2024c0d901ee)) (q (w 0x14642d0803b067e 0xee0be81850306 0x195c32786bd0942 0x12e1348037052e) (w 0x1af4250803b09ad 0xee13480370c9e 0xf4404981290b05 0x16e00680070b36))) (q (q (w 0x60c0d381cd0351 0x1cc09980b509be 0x72c08e81c9041a 0x15242a285c709f2) (w 0x4641b4844080c7 0x160c320827d00c6 0xddc27480c5024a 0x8141aa80230136)) (q (w 0x16c29b840106a2 0x162c01d828f052a 0xecc02785970096 0x130c0248111021a) (w 0x166c01b859d003a 0x2434c8027000e 0x76006858d04d2 0x135c24684c703a5)))) (q (q (q (w 0xd541d683db09aa 0x1944139830905aa 0x12dc2cb859f0c9a 0xa3c1d9804f093e) (w 0x91c088810d01ce 0x742c980fd097e 0xdc2ce80090d32 0x3401380070b36)) (q (w 0x1b9427a80f2800f 0x125c1b4836b062e 0x3616b86728013 0x7618c831d07ad) (w 0x1bf2013c0790c2d 0xcec372403b8692 0x156c25084d10502 0xe1c24783690642))) (q (q (w 0xf4420080b70bf6 0x12e0bf81a48093 0xbfa02dc3d10b35 0xa1a031c287027e) (w 0xa1a038c1350d26 0x3ec29c4073854a 0x167401b859a810b 0x5441a6814c806f)) (q (w 0x118417681f6810f 0xfc01e82588117 0xa9c10a82ae807b 0x163a01fc2a301ea) (w 0x124c1c24007800e 0x4ac09c40938bfa 0x24e15b80928137 0x944127803507ed)))))) (q (q (q (q (q (w 0x3dc2e140a7843e 0x2d616282e48153 0xe52023c04705f5 0x442060c14b0292) (w 0xba405440c58aba 0x32e17486d28153 0xfe428d856307a9 0xb0c13b40cf86a6)) (q (w 0x3ec33b40d3876a 0x35e11880d681cf 0x163a084c23102ed 0x8c437b410b8d9a) (w 0x34e11880d28233 0x47605c83330471 0x71c146809b0281 0x7b40f785f48137))) (q (q (w 0x3341f5412584ce 0xbac2ae85568253 0x1b3c23d83b5061a 0xc3422f82a90586) (w 0xdbc1da82c3062a 0x34a095c6cf08f6 0x11ec2ab40d388ce 0x34e06986cf0712)) (q (w 0xc441958341063d 0xb0c25a846b0b6e 0x11ec1b884ad076a 0x34e069812b0d9e) (w 0x42c194835b063d 0x34e1b8812b01a6 0xc52085c45f0d95 0x11c063412b8d2a)))) (q (q (q (w 0xef41e082ef080e 0x17c18f810b0622 0xca41a883c70252 0x4ac1ad8363012a) (w 0x1b3c25a851508ce 0x2c16183b501a6 0x1b3c1da80d30a2a 0xcc2734047896a)) (q (w 0x17e1f482928067 0x25615983550605 0x34e32d81e50e15 0x12fc1bb81010759) (w 0x17d401a83948217 0x4a60a78028806b 0x14d2095c1d5074d 0x105429e848d019e))) (q (q (w 0xf3c330851b0906 0x11bc0a78560819f 0x1234181841505b6 0xf3c067852b06a6) (w 0x4ce22d840a819f 0xc24181800f0065 0xce02d8582801f 0x16e043827b0299)) (q (w 0x1632043c1bb0b19 0x3f408641358432 0x16541e8857e827f 0x17602e858c8287) (w 0x2a0a3c2970bd9 0x16320a4c39f0d36 0x178c2c6414b836e 0x5ae29d800a82cb))))) (q (q (q (q (w 0xa20b7c21503c5 0x16320b8c0a7006a 0xecc054417388da 0x5de25482568153) (w 0x1c2065c3b30195 0x7a4069407180e6 0x34e0b0826480e7 0x16320b0c2110b19)) (q (w 0x118c2c64179842e 0x616232858c82ff 0x1632035c06b0b19 0x19c2c6406f80de) (w 0x196032858c80cf 0x1632030c0610b19 0x64c2c6418d831e 0x64e0cc858c831f))) (q (q (w 0x16320cbc1970b19 0x6542c6416d82da 0x6660d9858c832b 0x6820cfc1b90b19) (w 0x68c08441a18346 0x68e09a819e8213 0x6961d9806f0621 0x6ce23c843509a5)) (q (w 0xa1a0dac29d0835 0xa8c12c82af031a 0x5ec09a41b7820a 0x150400541b983fe) (w 0x19404c41bb80ce 0x2d2032c07702c2 0x45203bc005076a 0x15ac08a40b580ba)))) (q (q (q (w 0x3bc35741bd8bb6 0x6f401e800a81df 0xa3c257839a807b 0xe7406c825904be) (w 0x10c20e3c4bd032e 0x143c06e800100ae 0x6c07c832e80af 0x1a6a06ec0fd0d1e)) (q (w 0x41c12c41d380ba 0x2e40d64107832a 0x7660bc808683ab 0xe3c1c6801f05a1) (w 0x54a0f1c4cb0362 0x42201dc3a50076 0x119c0f04109838a 0x18840de41538582))) (q (q (w 0x1361a3804c837b 0x6820e2c1970375 0x4042a0825d03e6 0x28c0cf4101845e) (w 0x68a051c25904be 0x5fc0cf4195832a 0x542dc41a1832e 0x28c0a54015802e)) (q (w 0x69c0288520802f 0x6405781d70bee 0xc8c025828104fe 0x87c059822102c6) (w 0x1840b981948097 0x165c023859e80a3 0xa84023829880c3 0x28e13385ee808f))))))) (q (q (q (q (q (q (w 0x712057c7130331 0xab2059c1a100ba 0x3b2026c627009a 0x162a076c17f031e) (w 0x51e2d08593028e 0x17602e80670015 0x76c1a286250121 0x1ac0b08087033e)) (q (w 0x246117805c810f 0x52e058837f001d 0x30620080c1080d 0x19ba0b0c083063d) (w 0x63e07e800b00ba 0x5aa0cac179055d 0xbb40c281a5058e 0x4ca0c9c2bd0326))) (q (q (w 0x53c0444133830e 0x66602a81a68113 0x67e112836b0931 0xeaa00dc01b0079) (w 0x11442d0403d80aa 0xe7c310800a8343 0x75e1d880c700d6 0x42a0edc1970d8d)) (q (w 0x13c02e830705aa 0x78615181068217 0xd40c5842d033d 0x131c137851301e6) (w 0x74414186e50382 0x99c10f85b90ab6 0x67e0db85928317 0x62e0c58135075e)))) (q (q (q (w 0x13c4287852f0296 0xe5c3428683062e 0xf941258655025a 0x62a0dbc40707d2) (w 0xfa41f2812d072e 0x14bc342850f09e2 0x1d436a418b8d06 0x1afc08685730bba)) (q (w 0x47c00e807c83cb 0x1742b985dd01aa 0x2b40f2806b00ce 0x1a14094802d0316) (w 0xf941ed824b0caa 0x6dc1ab83f906a2 0x70c2ad401d87d2 0x2bc2c9407d8b72))) (q (q (w 0x2c0ca8045053a 0x43405680bf026e 0x25c03a80790bba 0x4d42bd806b0daa) (w 0xd5c2028351008b 0x25a00ec01d080a 0x742cd407582c2 0x1d603d8074803b)) (q (w 0x101a00ec01d0b2d 0xbe41e2407b8066 0x13840b3850c815f 0x187a06ac0b70c76) (w 0x83c04182f902ee 0x1ac04b81db0546 0x4d4133857b0b26 0xf6c2c5858301aa))))) (q (q (q (q (w 0x4a4016800107d2 0x1ec1a8835707f2 0x92c2a386850a12 0x600e83dd07ca) (w 0x74000860f0b05 0x63a000c5970b36 0x12fc083825d045e 0xa4016800a803b)) (q (w 0xb605680bf0192 0xa0a03dc11f00b9 0x52c2ad85b903a2 0x49426b40838a62) (w 0x32603e8097852a 0x15ec14e8489010d 0x55c07e801d008a 0x67a00ec58b0b26))) (q (q (w 0x76000801d026a 0xd406d81d500f9 0x10409284770d7a 0x130c1338657052e) (w 0x185427980e88083 0xb6416d81ad0006 0x2c405c837f0606 0x1b84020809700fa)) (q (w 0xfec00e84c30106 0x4096839707fe 0x76085813e8007 0xb5405584a90759) (w 0x1741838377023e 0x161435f80f7009e 0xf6c1fe83e9003a 0xd441ab8044810f)))) (q (q (q (w 0xb404380458802 0x1ec0a840878a6e 0x27203dc0f70d7e 0x62415982b706fa) (w 0x3e10f86e7001e 0x5c4147807b0b15 0x99c1cb83db07d2 0x81a016c537005a)) (q (w 0xa5c03e864f006a 0xb4022407b84ce 0x165c0008003010e 0xe1c00a84dc8007) (w 0xd407980a709de 0x56288821f04ce 0xb61fd84c30191 0xbe2001c0030b35))) (q (q (w 0x76c151857908d2 0xc1c0298031086e 0xa41b283c505aa 0x2b408c86650706) (w 0xf6c2c58105003a 0xff42c983e907ca 0x76001800107f6 0x15d41b28469015d)) (q (w 0x3dc0ed82a303c2 0x15fc2c381590bf6 0xf6c1f48593003a 0x172a00ec0010006) (w 0xe0c06b84a1045e 0x4fc04c80ad0042 0x5e425f80fd00d6 0x862008351018e)))))) (q (q (q (q (q (w 0x2c0e480650409 0x187c117822d031a 0xd44151820f03c2 0x164c01984010042) (w 0x760008003003a 0x10402786bf0af9 0x2b41bf86e10612 0xfec261802d0106)) (q (w 0x740a1812f07fe 0x22000c0010006 0xe1c14080098566 0x160c05b85fb0596) (w 0xfa41f28267072e 0xc00e80010b2e 0x402485828003 0x62cd8003003a))) (q (q (w 0x5b40b780250849 0xa62001c6c508e6 0x42c981350166 0x11d420886bc803b) (w 0x861f48657052e 0x162a012c12100b5 0x3b401082870006 0x4d4224856f081e)) (q (w 0x99c00082990976 0x4d41ac4003803a 0xcc2c180150596 0x15bc133840f0042) (w 0x12ec1cb82990892 0x400e80030532 0xf418340018b36 0xeac34040038606)))) (q (q (q (w 0x760b18274802b 0x10ca010c15f0505 0x1c0c23b82d9091a 0x18a409885c68063) (w 0x52c2ea83b8807b 0x61c0d340418dc2 0xc040d5404580aa 0x11437381cf0c0e)) (q (w 0xf40e5815f0082 0xf3c1e483e900be 0x9c411a40418dc2 0x139c07582230142) (w 0xc1c15c837b05c2 0x13ec1e48059077e 0x14e1ab814b09ea 0x80c08e81330111))) (q (q (w 0x9ac0df81c10302 0x1c4011806280b7 0xa8c10782af045e 0x14c2bd858b0436) (w 0xe5c1e386e10082 0x164c07e84bf025a 0x106000826b0062 0xf4094815f0089)) (q (w 0x5141dd403d8a92 0xf41b484c50c9e 0x17c200840306aa 0x541d6403d87d2) (w 0x80a00ac2d505c2 0x4cc02281cd00e6 0x1a141ab85250252 0x5404a80030d06))))) (q (q (q (q (w 0x144401883db07ba 0x7ac14d400384d6 0x4a4327805b05c2 0x140428d85330a46) (w 0x56c27f84fd0a06 0x1004201835706aa 0xc4020803d0006 0x12fc096800104d6)) (q (w 0xfa001c59301fa 0x162c00ac417050e 0x167c2d0840f08ba 0xfe40a580930063) (w 0x8da01ec6e107d2 0x197a010c2350042 0xefc0d381a902be 0x1b9c02a83050072))) (q (q (w 0x1244263802106fe 0x149c2b3803d07aa 0x4b437085470a62 0x50201cc3cf0792) (w 0x1aa403c800b017e 0x117407281dd051a 0xf607e85a1081e 0x24c067812b0a9d)) (q (w 0x282020c3c9056e 0x13dc26c80eb0236 0x131c010852909da 0xcfc16d84d10922) (w 0xc1c15c837f06f6 0x15ec02c83bf02ae 0x1014020859f007a 0xf2401c83e506a6)))) (q (q (q (w 0xe5c000826b078e 0x860018593025a 0xc2c983e90061 0xc60008021003a) (w 0x9c0d7808d0915 0x3940ee828d08e6 0x168410d840f08ba 0xd441ab857b0b3e)) (q (w 0x8400e80310802 0x164c00080fd0006 0x7601980038b2e 0xfc2e381b30b41) (w 0x162c159827d04fe 0x1434332848f06d2 0x8042fd861d070e 0x9ac29b8583016e))) (q (q (w 0x4001801d0b26 0xd4c28f40038b2e 0x17c03e807b06fe 0x27200ec3cf0cae) (w 0x19c42f680350b9a 0x1f401684c70522 0xf3c1e4809f043e 0x662010c26b04c6)) (q (w 0x1b840af84e70306 0x9e1e783c90dca 0x56c02a814f0a01 0x9c1a9833d0612) (w 0x2c4053837f077e 0x27c020801d0042 0xe5c00ec26b04c6 0x8609680030002)))))))) (q (q (q (q (q (q (w 0x17c060835500f5 0x60c13740278a6e 0x9ac2ad807d0052 0x133400783168053) (w 0x14dc20083dd099e 0x3e1df83570566 0x48c08f802300e9 0x4e40478074805b)) (q (w 0x54404083f1050e 0x86c07b802d029a 0xc7c1ed841c805b 0xd441ae83610802) (w 0x162c2bd80f7005a 0x2b4053828f001e 0x14dc28883970052 0x9ac0968263004e))) (q (q (w 0x165c00180010042 0xe5c1e8801c801f 0x9a00ec0010006 0x241c340218c3a) (w 0x9ac05b82010bf6 0x98c01085830a6e 0x40018397003a 0x8da001c597001e)) (q (w 0x1212004c23504da 0x108418f400f87e6 0x1a84061805c803b 0x1822010c0f7022a) (w 0x422013c21d0b96 0x119c0a982df00d2 0x44405f805c8053 0x117400a402d822a)))) (q (q (q (w 0xd6c1894015881e 0xc62308319048a 0x12040cd849d04b5 0xa741574033850e) (w 0x82a01ac21b00f2 0x964157821b004a 0x5a012c2a301ea 0x5fc0cb825f0122)) (q (w 0x157408b4017897a 0xf605a80c48073 0x44402180a50035 0x8da020c0f50546) (w 0x164a021c23301fe 0x166a022c58b01c6 0x179400540038006 0xb407880fb00ba))) (q (q (w 0x694162816a805b 0x14e0c282ed01ce 0x15607e81c50225 0x16e1d8836f01a1) (w 0x762016c3b10059 0xe840ef405f80d6 0x87c11a82330026 0x17e4192401384ce)) (q (w 0x4c13e817f026a 0x4e133837907c2 0xc940ae82950031 0x99c10f83a100be) (w 0x128c2bd817f07c2 0x1a5c01c401987c2 0x165c1da806f0073 0x92402280130032))))) (q (q (q (q (w 0x4c0e385928027 0xb42ce401387c2 0x167200cc0130b06 0x7b42d9402d80a6) (w 0xf4c14b86570bea 0xf2c2cb858b07ce 0x840e981d704ce 0x642ce812d0762)) (q (w 0xe200cc42b0026 0xb400c4039876a 0x19c2f040198026 0x65c0bf80170346) (w 0x4e00980190b22 0x74c2ae80550b25 0x4e00c80130762 0x1a2408b4017806e))) (q (q (w 0x64c037818505da 0x4c00b80010766 0x3dc054801c8027 0x157408940178766) (w 0x165c1f081908033 0x4c14c85a10b26 0x156401c858a803b 0x7600e806f0b26)) (q (w 0x14403b85e10031 0x165c1da806f02e6 0x742d080470056 0xaa00cc59d0026) (w 0x6401b401d889e 0x17d40be81648033 0x162c0378267052e 0x641d9806f0832)))) (q (q (q (w 0x94406c803c8057 0xec410f8267052e 0x842c580190002 0x6401580010762) (w 0x1bc36b40218b26 0x8436b80188057 0x17402681ba805b 0x4c015802d094e)) (q (w 0x2009c0190042 0x6400983b10766 0xc341a181b08003 0xbb41d182c507de) (w 0x2c29d81008027 0x6625f800100d2 0x2010c06902d5 0x7e4169402b828e))) (q (q (w 0xea4265834b0196 0x1407d80e70d1a 0x1617684bb0766 0x162422181630811) (w 0xe5430a829702fa 0xea415882c701b2 0x423080310622 0x2c00982ed0976)) (q (w 0xecc00280210a76 0x1922009c02b0b26 0xb342df83db095a 0x17d41ca817d01b2) (w 0xbb425d800104d6 0x160c307859a805b 0x640a44031875e 0x3f41d980f902ea)))))) (q (q (q (q (q (w 0x37406380308033 0x6407e83b300da 0x40d080138026 0x55c1f484048033) (w 0xd8c16385770b12 0x84045831106a2 0x14ec17680050016 0x115c22483b30032)) (q (w 0x167a002c0010026 0x413585a103ce 0x544093800a8027 0x12941f883ed0206) (w 0xa3c00b831f0936 0x4c2f6802908ce 0x3dc1d980010b42 0x662c980050152))) (q (q (w 0x12413180090059 0x9ac10f86d10b32 0xb341ed86770002 0x174422f810f015a) (w 0xecc29d80f708f6 0x1425d801705da 0x102004c0190b26 0x3dc054800900da)) (q (w 0x812002c3b3000a 0xca42ae840100fe 0xe2c31183c7066a 0xfcc1f8800f063e) (w 0x12d4147803b07b6 0x42d080130bda 0x261b780f7000a 0x24007c0050005)))) (q (q (q (w 0x3e1d8800e8013 0x262c9802b0012 0x1ae402d81e3021d 0xdbc042855d0976) (w 0xa5c2c540138762 0x4a00bc0d9072a 0x4e00b8009000a 0x884025852d02f5)) (q (w 0x130c25a85970b3e 0xc7c1ed804f065a 0x108435c805b021e 0x14131801301ee) (w 0x157425d800104d6 0xec4004836f010a 0x262c980050006 0x1574238801f0225))) (q (q (w 0x3e435c84cb0362 0x12fc1d8836f064e 0x24002800301fa 0x8bc007801a8007) (w 0xc15180fd041e 0x116c2cb40038012 0xe00080050006 0x28c2dc80430499)) (q (w 0xf8426184e301a6 0x98c10f826b01be 0xc1bc859d0002 0xbc05e40058b26) (w 0x8e424b82230576 0x9ac0b186e90a9e 0x1401b40098002 0xc2ce40058006))))) (q (q (q (q (w 0x26c1b981fc801f 0xabc0da813904aa 0x1bac2bd821b006a 0x10bc2c58033082e) (w 0x12f400a845d081e 0x1841f0801d0b42 0x104c066800f000a 0x3bc09e4013896a)) (q (w 0x9242cb83b50222 0xaba00ac005019a 0x9f436480e10e02 0x2415a800d0372) (w 0x167c10283bf00b2 0x9ac00780110af6 0x3600a82fd0002 0xa7402b81cb0175))) (q (q (w 0x60401282af0b16 0x241f0801d04fa 0x44124859f0436 0x54007800104d6) (w 0x260098005001a 0x6f436080690015 0x160a005c3b501de 0x2c2cb40098012)) (q (w 0xf84007400b800a 0x55402b813a801b 0x413580050492 0x18640114013801e) (w 0x162c07a8169021a 0x10bc0ce855d0026 0x168425e845d081e 0x128c2bd8005003a)))) (q (q (w 0x3c004800b001a 0x9c1b64015896a 0x12f42c580f5007e 0x542d080130b3e) (w 0x4135800d003a 0x14005800f0012 0x1600780110b36 0x422b845b00c1)) (w 0xc01b4001800a 0x70002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h62 h64 h76 h80 h81 h92 h96 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u48 := (R (R (R Z4139 u62 62) u112 112) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u63 := (R (R (R Z4167 u62 62) u126 126) u127 127)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1194,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u1 Z3 1)⟩,⟨Z334,Z1517,(R u120 Z2839 120),Z334⟩,⟨Z554,Z1831,Z3471,Z554⟩,⟨Z943,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3953,Z943⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1242 57),Z2588,(R u65 Z66 65)⟩,⟨(R Z429 u137 137),(R u96 Z1584 96),(R u121 Z2934 121),(R Z429 u137 137)⟩,⟨Z647,(R u37 Z1906 37),Z3545,Z647⟩,⟨(R Z985 u81 81),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4152 u62 62) u126 126),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u92 92),Z2643,(R u65 Z118 65)⟩,⟨(R u76 Z488 76),Z1750,(R (R Z3050 u124 124) u127 127),(R u76 Z488 76)⟩,⟨(R Z723 u80 80),(R u101 Z1985 101),Z3649,(R Z723 u80 80)⟩,⟨(R u21 Z1050 21),(R u101 Z2311 101),(R u21 Z1050 21),(R u21 Z1050 21)⟩⟩,⟨⟨Z177,(R Z1392 u92 92),(R u120 Z2679 120),Z177⟩,⟨Z530,Z1775,Z3322,Z530⟩,⟨Z897,(R u120 Z2053 120),Z3813,Z897⟩,⟨(R u85 Z1111 85),(R u63 (R u48 Z2388 48) 63),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1216 96),Z2488,(R u65 Z25 65)⟩,⟨(R Z348 u69 69),(R u96 Z1537 96),(R u128 (R u120 Z2902 120) 128),(R Z348 u69 69)⟩,⟨Z564,(R (R Z1844 u44 44) u164 164),Z3495,Z564⟩,⟨Z956,Z2150,Z3973,Z956⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),Z2593,(R u65 Z70 65)⟩,⟨(R u65 Z447 65),Z1596,(R u121 Z2938 121),(R u65 Z447 65)⟩,⟨(R Z668 u69 69),(R u101 Z1933 101),Z3598,(R Z668 u69 69)⟩,⟨(R Z1014 u148 148),Z2220,(R Z1014 u148 148),(R Z1014 u148 148)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,Z2647,(R u65 Z128 65)⟩,⟨(R u76 Z496 76),Z1755,(R u121 Z3150 121),(R u76 Z496 76)⟩,⟨Z731,(R u101 Z1997 101),Z3665,Z731⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u48 Z2330 48),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u76 Z182 76),(R u60 Z1403 60),(R u120 Z2686 120),(R u76 Z182 76)⟩,⟨(R Z534 u12 12),Z1796,Z3328,(R Z534 u12 12)⟩,⟨(R Z908 u17 17),(R u57 Z2070 57),Z3825,(R Z908 u17 17)⟩,⟨(R u21 Z1133 21),(R u63 (R u48 Z2392 48) 63),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1220,(R (R (R Z2537 u81 81) u97 97) u117 117),(R u1 Z39 1)⟩,⟨(R Z400 u80 80),(R u63 Z1566 63),(R u57 Z2925 57),(R Z400 u80 80)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1868,Z3503,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z968,Z2167,Z4055,Z968⟩⟩,⟨⟨(R u1 Z91 1),Z1288,Z2613,(R u1 Z91 1)⟩,⟨Z469,Z1712,(R u121 Z2944 121),Z469⟩,⟨Z687,(R u101 Z1938 101),Z3604,Z687⟩,⟨Z1031,(R u76 Z2253 76),Z1031,Z1031⟩⟩,⟨⟨Z147,(R (R Z1364 u59 59) u155 155),(R u60 Z2656 60),Z147⟩,⟨(R u76 Z500 76),(R Z1761 u97 97),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u76 Z500 76)⟩,⟨(R Z773 u80 80),Z2011,Z3689,(R Z773 u80 80)⟩,⟨(R u21 Z1081 21),(R u48 Z2342 48),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨Z190,(R u21 Z1455 21),(R u120 Z2791 120),Z190⟩,⟨(R u76 Z542 76),Z1801,Z3425,(R u76 Z542 76)⟩,⟨Z924,(R u121 Z2096 121),Z3896,Z924⟩,⟨(R u85 Z1157 85),Z2421,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 (R u96 Z1226 96) 120),(R (R Z2565 u58 58) u178 178),(R u65 Z62 65)⟩,⟨(R Z405 u80 80),(R u63 Z1573 63),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z405 u80 80)⟩,⟨Z618,(R u101 Z1889 101),Z3521,Z618⟩,⟨Z972,Z2188,Z4116,Z972⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1314 u58 58) u154 154),(R (R Z2619 u59 59) u179 179),(R u1 Z104 1)⟩,⟨Z479,Z1727,(R u121 Z2982 121),Z479⟩,⟨(R Z718 u80 80),(R u37 Z1959 37),Z3635,(R Z718 u80 80)⟩,⟨(R Z1040 u92 92),(R u37 Z2284 37),(R Z1040 u92 92),(R Z1040 u92 92)⟩⟩,⟨⟨Z160,(R Z1388 u92 92),Z2663,Z160⟩,⟨Z512,Z1771,Z3317,Z512⟩,⟨(R u48 Z792 48),(R Z2034 u56 56),Z3765,(R u48 Z792 48)⟩,⟨(R u85 Z1107 85),(R (R Z2379 u112 112) u126 126),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z287,(R u85 Z1490 85),(R u63 Z2824 63),Z287⟩,⟨(R u76 Z546 76),(R Z1814 u97 97),Z3446,(R u76 Z546 76)⟩,⟨(R Z932 u81 81),Z2117,Z3911,(R Z932 u81 81)⟩,⟨(R u85 Z1169 85),(R u48 Z2437 48),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1206 u32 32) u56 56),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z335,(R (R Z1524 u32 32) u62 62),(R (R Z2858 u117 117) u127 127),Z335⟩,⟨Z556,(R (R Z1839 u44 44) u164 164),Z3472,Z556⟩,⟨Z944,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3959 u62 62) u126 126),Z944⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1245 57),Z2589,(R u65 Z67 65)⟩,⟨(R u65 Z434 65),(R u96 Z1585 96),(R u121 Z2935 121),(R u65 Z434 65)⟩,⟨Z648,(R u37 Z1907 37),Z3548,Z648⟩,⟨Z989,Z2217,Z989,Z989⟩⟩,⟨⟨(R u65 Z125 65),(R Z1338 u92 92),Z2644,(R u65 Z125 65)⟩,⟨(R u76 Z489 76),Z1752,Z3105,(R u76 Z489 76)⟩,⟨Z724,(R u101 Z1986 101),Z3651,Z724⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2313 101),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u76 Z178 76),Z1393,(R u120 Z2680 120),(R u76 Z178 76)⟩,⟨Z531,Z1782,Z3323,Z531⟩,⟨Z898,(R u120 Z2056 120),Z3820,Z898⟩,⟨Z1128,(R u48 Z2389 48),Z1128,Z1128⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u120 (R u96 Z1217 96) 120),(R u57 Z2490 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z349 u69 69),(R u96 Z1538 96),(R u120 Z2908 120),(R Z349 u69 69)⟩,⟨(R u76 Z600 76),Z1865,Z3496,(R u76 Z600 76)⟩,⟨(R Z959 u17 17),Z2164,(R (R Z3979 u62 62) u126 126),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2594,(R u65 Z71 65)⟩,⟨Z455,(R u128 (R u96 Z1636 96) 128),(R u121 Z2941 121),Z455⟩,⟨(R Z670 u69 69),(R u101 Z1934 101),Z3601,(R Z670 u69 69)⟩,⟨(R Z1015 u148 148),Z2221,(R Z1015 u148 148),(R Z1015 u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1355,(R u60 Z2649 60),(R u65 Z129 65)⟩,⟨(R u76 Z497 76),Z1757,(R (R (R Z3155 u117 117) u126 126) u127 127),(R u76 Z497 76)⟩,⟨Z734,(R u101 Z1998 101),Z3666,Z734⟩,⟨Z1076,(R u48 Z2333 48),Z1076,Z1076⟩⟩,⟨⟨(R u76 Z184 76),(R u60 Z1409 60),Z2689,(R u76 Z184 76)⟩,⟨(R Z537 u12 12),Z1798,Z3412,(R Z537 u12 12)⟩,⟨Z920,(R u57 Z2074 57),Z3854,Z920⟩,⟨(R u21 Z1140 21),(R u63 Z2394 63),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1222 96),Z2541,(R u1 Z43 1)⟩,⟨(R Z401 u80 80),(R u63 Z1569 63),(R u57 Z2926 57),(R Z401 u80 80)⟩,⟨(R (R u76 Z615 76) u92 92),Z1869,Z3505,(R (R u76 Z615 76) u92 92)⟩,⟨Z969,Z2168,(R (R Z4063 u62 62) u126 126),Z969⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1310 u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R u1 Z92 1)⟩,⟨Z476,Z1723,(R u121 Z2945 121),Z476⟩,⟨(R Z696 u142 142),(R u101 Z1939 101),Z3606,(R Z696 u142 142)⟩,⟨(R Z1036 u92 92),(R u76 Z2258 76),(R Z1036 u92 92),(R Z1036 u92 92)⟩⟩,⟨⟨Z148,(R (R Z1365 u59 59) u155 155),Z2657,Z148⟩,⟨(R u76 Z501 76),(R Z1763 u97 97),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u76 Z501 76)⟩,⟨(R Z775 u80 80),(R u48 Z2016 48),Z3696,(R Z775 u80 80)⟩,⟨(R u21 Z1083 21),(R u48 Z2344 48),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨Z247,(R u85 Z1475 85),(R u120 Z2792 120),Z247⟩,⟨(R u76 Z543 76),Z1808,Z3427,(R u76 Z543 76)⟩,⟨Z927,(R u121 Z2100 121),Z3897,Z927⟩,⟨(R u85 Z1166 85),Z2426,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 (R u96 Z1228 96) 120),(R (R Z2567 u58 58) u178 178),(R u65 Z63 65)⟩,⟨Z406,(R Z1574 u32 32),(R u121 Z2930 121),Z406⟩,⟨(R Z642 u5 5),(R u101 Z1891 101),Z3522,(R Z642 u5 5)⟩,⟨Z980,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z4122 u62 62) u126 126),Z980⟩⟩,⟨⟨(R u65 Z115 65),Z1319,Z2639,(R u65 Z115 65)⟩,⟨(R Z480 u12 12),Z1728,(R u121 Z3039 121),(R Z480 u12 12)⟩,⟨(R Z719 u80 80),(R u37 Z1961 37),Z3637,(R Z719 u80 80)⟩,⟨(R Z1041 u92 92),(R Z2299 u173 173),(R Z1041 u92 92),(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1389 u92 92),(R u60 Z2667 60),(R u76 Z172 76)⟩,⟨Z524,Z1772,Z3318,Z524⟩,⟨(R (R Z798 u12 12) u32 32),(R u120 Z2043 120),Z3773,(R (R Z798 u12 12) u32 32)⟩,⟨(R u85 Z1108 85),Z2382,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z288,(R u85 Z1493 85),(R u63 Z2826 63),Z288⟩,⟨(R u76 Z547 76),(R Z1817 u97 97),Z3449,(R u76 Z547 76)⟩,⟨(R Z934 u81 81),Z2122,(R (R Z3916 u62 62) u126 126),(R Z934 u81 81)⟩,⟨(R u85 Z1170 85),(R u48 Z2439 48),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1213 96),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u65 Z19 65)⟩,⟨Z343,(R u96 Z1527 96),(R u128 (R u120 Z2890 120) 128),Z343⟩,⟨Z557,(R (R Z1842 u44 44) u164 164),Z3488,Z557⟩,⟨Z945,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3965,Z945⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1251 57),Z2590,(R u65 Z68 65)⟩,⟨(R u65 Z437 65),(R u96 Z1587 96),(R u121 Z2936 121),(R u65 Z437 65)⟩,⟨Z656,(R u37 Z1910 37),Z3550,Z656⟩,⟨(R Z1011 u148 148),Z2218,(R Z1011 u148 148),(R Z1011 u148 148)⟩⟩,⟨⟨(R u65 Z126 65),Z1339,Z2645,(R u65 Z126 65)⟩,⟨Z491,Z1753,(R u63 (R u57 Z3117 57) 63),Z491⟩,⟨Z727,(R u101 Z1988 101),Z3661,Z727⟩,⟨(R u85 Z1060 85),(R u101 Z2322 101),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z179,Z1396,Z2683,Z179⟩,⟨Z532,(R Z1788 u33 33),Z3325,Z532⟩,⟨Z903,Z2064,Z3823,Z903⟩,⟨(R u21 Z1130 21),(R u63 (R u48 Z2390 48) 63),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1218 120),(R (R (R Z2511 u17 17) u33 33) u53 53),Z35⟩,⟨(R Z352 u69 69),(R u96 Z1540 96),(R u57 Z2923 57),(R Z352 u69 69)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1866,Z3500,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R Z962 u17 17),Z2165,(R (R Z4032 u62 62) u126 126),(R Z962 u17 17)⟩⟩,⟨⟨Z88,(R u121 Z1274 121),Z2607,Z88⟩,⟨Z459,(R u128 (R u96 Z1647 96) 128),(R u121 Z2942 121),Z459⟩,⟨Z671,(R u101 Z1936 101),Z3602,Z671⟩,⟨Z1018,Z2222,Z1018,Z1018⟩⟩,⟨⟨(R u65 Z130 65),Z1358,Z2651,(R u65 Z130 65)⟩,⟨(R u76 Z498 76),Z1758,(R u63 Z3227 63),(R u76 Z498 76)⟩,⟨(R Z771 u80 80),(R u101 Z1999 101),Z3668,(R Z771 u80 80)⟩,⟨(R u21 Z1077 21),Z2336,(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z185 76),(R u21 Z1449 21),(R u120 Z2692 120),(R u76 Z185 76)⟩,⟨(R u76 Z539 76),Z1799,Z3422,(R u76 Z539 76)⟩,⟨Z922,(R u57 Z2080 57),Z3866,Z922⟩,⟨(R u21 Z1142 21),(R u63 Z2399 63),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 (R u96 Z1223 96) 120),(R (R Z2562 u58 58) u178 178),(R u1 Z44 1)⟩,⟨(R Z403 u80 80),(R u63 Z1571 63),(R u57 Z2927 57),(R Z403 u80 80)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z1870,Z3506,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z970,Z2169,Z4103,Z970⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1311 u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R u1 Z102 1)⟩,⟨Z477,Z1724,(R u121 Z2980 121),Z477⟩,⟨Z705,(R u101 Z1940 101),Z3613,Z705⟩,⟨(R Z1037 u92 92),(R u76 Z2264 76),(R Z1037 u92 92),(R Z1037 u92 92)⟩⟩,⟨⟨Z151,Z1378,(R u60 Z2661 60),Z151⟩,⟨Z505,Z1765,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z505⟩,⟨(R u48 Z781 48),(R u48 Z2022 48),Z3746,(R u48 Z781 48)⟩,⟨(R u21 Z1085 21),(R Z2354 u62 62),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨Z284,(R u85 Z1482 85),Z2806,Z284⟩,⟨(R u76 Z544 76),Z1811,Z3430,(R u76 Z544 76)⟩,⟨Z929,(R u121 Z2102 121),Z3906,Z929⟩,⟨(R u85 Z1167 85),(R (R Z2429 u112 112) u127 127),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,Z2583,(R u65 Z64 65)⟩,⟨(R u1 Z408 1),(R u96 Z1580 96),(R u121 Z2932 121),(R u1 Z408 1)⟩,⟨(R Z644 u5 5),(R u101 Z1895 101),Z3524,(R Z644 u5 5)⟩,⟨Z982,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z4131 u62 62) u126 126),Z982⟩⟩,⟨⟨(R u65 Z116 65),(R Z1335 u92 92),Z2641,(R u65 Z116 65)⟩,⟨(R Z481 u12 12),Z1732,(R u121 Z3040 121),(R Z481 u12 12)⟩,⟨(R Z720 u80 80),(R u37 Z1969 37),Z3644,(R Z720 u80 80)⟩,⟨(R u21 Z1044 21),(R u101 Z2304 101),(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1390 u92 92),(R u120 Z2674 120),(R u76 Z175 76)⟩,⟨Z525,Z1773,Z3319,Z525⟩,⟨Z883,(R u120 Z2047 120),Z3774,Z883⟩,⟨(R u85 Z1109 85),(R u63 (R u48 Z2385 48) 63),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1500,(R (R Z2829 u53 53) u56 56),(R Z298 u69 69)⟩,⟨(R u76 Z548 76),Z1818,Z3469,(R u76 Z548 76)⟩,⟨Z936,Z2126,Z3940,Z936⟩,⟨(R u85 Z1171 85),(R u48 Z2444 48),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1215 120),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R u65 Z21 65)⟩,⟨Z346,(R u96 Z1529 96),(R u128 (R u120 Z2894 120) 128),Z346⟩,⟨Z558,(R (R Z1843 u44 44) u164 164),Z3491,Z558⟩,⟨Z946,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3969,Z946⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),Z2591,(R u65 Z69 65)⟩,⟨(R u65 Z441 65),Z1591,(R u121 Z2937 121),(R u65 Z441 65)⟩,⟨Z657,(R u101 Z1932 101),Z3551,Z657⟩,⟨(R Z1013 u148 148),Z2219,(R Z1013 u148 148),(R Z1013 u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1340 u92 92),Z2646,(R u65 Z127 65)⟩,⟨Z495,Z1754,(R u63 (R u57 Z3118 57) 63),Z495⟩,⟨Z730,(R u101 Z1995 101),Z3663,Z730⟩,⟨(R u85 Z1062 85),Z2329,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u60 Z1398 60),(R u120 Z2685 120),(R u76 Z181 76)⟩,⟨(R Z533 u12 12),(R Z1791 u33 33),Z3327,(R Z533 u12 12)⟩,⟨(R Z906 u17 17),(R u57 Z2067 57),Z3824,(R Z906 u17 17)⟩,⟨(R u21 Z1131 21),(R u48 Z2391 48),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1219 96),(R u121 Z2516 121),(R u1 Z37 1)⟩,⟨Z380,Z1553,(R u57 Z2924 57),Z380⟩,⟨(R (R u76 Z613 76) u80 80),Z1867,Z3501,(R (R u76 Z613 76) u80 80)⟩,⟨Z967,Z2166,(R (R Z4048 u62 62) u126 126),Z967⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1277 121),Z2610,(R u1 Z90 1)⟩,⟨Z465,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u121 Z2943 121),Z465⟩,⟨Z684,(R u101 Z1937 101),Z3603,Z684⟩,⟨Z1027,Z2251,Z1027,Z1027⟩⟩,⟨⟨Z141,(R (R Z1363 u59 59) u155 155),(R u60 Z2655 60),Z141⟩,⟨(R u76 Z499 76),(R Z1760 u97 97),(R u63 Z3231 63),(R u76 Z499 76)⟩,⟨(R Z772 u80 80),(R u101 Z2000 101),Z3670,(R Z772 u80 80)⟩,⟨(R u21 Z1078 21),(R u48 Z2340 48),(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u21 Z1452 21),(R (R (R Z2777 u53 53) u56 56) u62 62),(R u76 Z187 76)⟩,⟨(R u76 Z541 76),Z1800,Z3424,(R u76 Z541 76)⟩,⟨Z923,(R u121 Z2093 121),Z3868,Z923⟩,⟨(R u21 Z1144 21),(R u63 Z2401 63),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1225 96),(R (R Z2563 u58 58) u178 178),(R u1 Z45 1)⟩,⟨(R Z404 u80 80),(R u63 Z1572 63),(R u57 Z2928 57),(R Z404 u80 80)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3517,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z971,Z2170,(R (R Z4112 u62 62) u126 126),Z971⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1312 u58 58) u154 154),(R (R Z2618 u59 59) u179 179),(R u1 Z103 1)⟩,⟨Z478,Z1726,(R u121 Z2981 121),Z478⟩,⟨Z714,Z1958,Z3632,Z714⟩,⟨(R Z1039 u92 92),(R (R Z2270 u112 112) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩⟩,⟨⟨Z157,Z1381,(R u60 Z2662 60),Z157⟩,⟨Z510,Z1770,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z510⟩,⟨(R u48 Z786 48),(R u48 Z2029 48),Z3756,(R u48 Z786 48)⟩,⟨(R u85 Z1103 85),(R (R Z2376 u112 112) u126 126),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z285,(R u85 Z1488 85),(R u63 Z2823 63),Z285⟩,⟨(R u76 Z545 76),(R Z1813 u97 97),Z3441,(R u76 Z545 76)⟩,⟨(R Z930 u81 81),(R u121 Z2106 121),Z3910,(R Z930 u81 81)⟩,⟨(R u85 Z1168 85),(R (R Z2432 u112 112) u127 127),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1239 57),Z2586,(R u65 Z65 65)⟩,⟨(R u1 Z420 1),(R u96 Z1582 96),(R u121 Z2933 121),(R u1 Z420 1)⟩,⟨Z645,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3525,Z645⟩,⟨(R Z983 u81 81),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z4146 u62 62) u126 126),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u92 92),Z2642,(R u65 Z117 65)⟩,⟨(R u76 Z486 76),(R Z1735 u33 33),(R u121 Z3041 121),(R u76 Z486 76)⟩,⟨(R Z721 u80 80),(R u37 Z1970 37),Z3645,(R Z721 u80 80)⟩,⟨(R u21 Z1046 21),(R u101 Z2310 101),(R u21 Z1046 21),(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1391 u92 92),Z2676,(R u76 Z176 76)⟩,⟨Z528,Z1774,Z3321,Z528⟩,⟨Z894,(R u120 Z2049 120),Z3810,Z894⟩,⟨(R u85 Z1110 85),(R u48 Z2387 48),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z331,Z1506,(R u120 Z2838 120),Z331⟩,⟨Z551,Z1822,Z3470,Z551⟩,⟨Z941,Z2135,Z3949,Z941⟩,⟨Z1182,(R u48 Z2450 48),Z1182,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
