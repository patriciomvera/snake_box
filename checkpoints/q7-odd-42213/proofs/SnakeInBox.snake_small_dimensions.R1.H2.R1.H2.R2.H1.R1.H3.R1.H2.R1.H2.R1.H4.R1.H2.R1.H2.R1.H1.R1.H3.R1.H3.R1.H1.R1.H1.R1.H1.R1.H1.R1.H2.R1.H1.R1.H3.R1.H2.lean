import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 97926090784102505085681668) (lf 8389615707) (lf 16912449603)) (node (lf 47830836371475) (lf 5302181903) (lf 3473717) (lf 47830836371475)) (node (lf 10920724715757726105608) (lf 6376087639) (lf 3506553) (lf 10920724715757726105608)) (node (lf 34638307581975) (lf 68727060930605) (lf 12215148598) (lf 34638307581975))) (node (node (lf 1089541) (lf 56630687948871) (lf 140754603065566) (lf 15772319828)) (node (lf 1237129) (lf 5436416017) (lf 3293509) (lf 1237129)) (node (lf 3288703013) (lf 106993846205060452603936802) (lf 1335312) (lf 3288703013)) (node (lf 94905178124558541550665754) (lf 110620845065368920025317422) (lf 1925155) (lf 94905178124558541550665754))) (node (node (lf 11208302727) (lf 1477220814650114056) (lf 3252619) (lf 138553901154406)) (node (lf 1351717) (lf 1540282755446358086) (lf 3375457) (lf 1351717)) (node (lf 4228243471) (lf 127558852591782) (lf 1597468) (lf 4228243471)) (node (lf 69823216705591) (lf 1657386792661942320) (lf 138549740404776) (lf 69823216705591))) (node (node (lf 10403094675) (lf 1794243) (lf 3211559) (lf 10403094675)) (node (lf 56628540137479) (lf 1007707) (lf 3342701) (lf 56628540137479)) (node (lf 132503030833321) (lf 136904835670185) (lf 548894) (lf 132503030833321)) (node (lf 2105535) (lf 2040021) (lf 138550679928886) (lf 2105535)))) (node (node (node (lf 286739) (lf 125908377215173) (lf 8255135803) (lf 116561655005256)) (node (lf 47832447049751) (lf 14027448519) (lf 3473719) (lf 47832447049751)) (node (lf 1044931881915957412) (lf 6376054815) (lf 3309947) (lf 1044931881915957412)) (node (lf 104465886920854) (lf 132507057823949) (lf 1597603) (lf 104465886920854))) (node (node (lf 2483200005) (lf 98531217821735768159698950) (lf 140203706269886) (lf 139652204838996)) (node (lf 14631002258) (lf 5839167571) (lf 3490121) (lf 14631002258)) (node (lf 7315234853) (lf 1603336999258325028) (lf 13422362640) (lf 7315234853)) (node (lf 33539064504349) (lf 140203907735727) (lf 16107462768) (lf 33539064504349))) (node (node (lf 13356032135) (lf 7969930299079227113608) (lf 3350935) (lf 16912449643)) (node (lf 55528894341157) (lf 122060287959238) (lf 3309923) (lf 55528894341157)) (node (lf 12819226791) (lf 128108608659625) (lf 15301640220) (lf 12819226791)) (node (lf 69823216672799) (lf 9445818464107209818288) (lf 12080472116) (lf 69823216672799))) (node (node (lf 29139004465171) (lf 663629) (lf 3408169) (lf 29139004465171)) (node (lf 100617059377319) (lf 745501) (lf 3441009) (lf 100617059377319)) (node (lf 3959857203) (lf 9150666052579047833768) (lf 14362001438) (lf 3959857203)) (node (lf 565315) (lf 2072757) (lf 14227767363) (lf 565315)))) (node (node (node (lf 1335429) (lf 8412634141899923931268) (lf 1711436586065690684) (lf 13422649416)) (node (lf 12282159251) (lf 16040845519) (lf 3178813) (lf 12282159251)) (node (lf 10994736881380318609442) (lf 69825364451415) (lf 3539325) (lf 10994736881380318609442)) (node (lf 31339772813353) (lf 9298226494919463764140) (lf 14228414548) (lf 31339772813353))) (node (node (lf 11074183301) (lf 127007083520135) (lf 17249067249) (lf 15772336214)) (node (lf 52231030431767) (lf 5839151123) (lf 3293515) (lf 52231030431767)) (node (lf 12684992677) (lf 56631493189671) (lf 16912449552) (lf 12684992677)) (node (lf 68723570810925) (lf 8855513644349823500462) (lf 16912769148) (lf 68723570810925))) (node (node (lf 40134926016521) (lf 8560262142083443753096) (lf 3383707) (lf 139654083887216)) (node (lf 125905424130181) (lf 122060220711062) (lf 3457381) (lf 125905424130181)) (node (lf 62125695688745) (lf 128108608430249) (lf 16107044892) (lf 62125695688745)) (node (lf 12819292335) (lf 1007699) (lf 109963377180726) (lf 12819292335))) (node (node (lf 46732801122309) (lf 893005) (lf 3195179) (lf 46732801122309)) (node (lf 127004935774343) (lf 1024085) (lf 3391859) (lf 127004935774343)) (node (lf 1482805) (lf 876643) (lf 16107044894) (lf 1482805)) (node (lf 1614019) (lf 2039929) (lf 15301640259) (lf 1614019)))) (node (node (node (lf 1597575) (lf 56630151028807) (lf 1720444884832075838) (lf 117661971955796)) (node (lf 14429905047) (lf 7583965263) (lf 3350935) (lf 14429905047)) (node (lf 1433763) (lf 140202699579599) (lf 3441023) (lf 1433763)) (node (lf 1531963) (lf 62129856897071) (lf 15302156388) (lf 1531963))) (node (node (lf 4764803079) (lf 8486466157489704943750) (lf 3162371) (lf 126459138850916)) (node (lf 417827) (lf 1531270608053633044) (lf 3359063) (lf 417827)) (node (lf 7449485359) (lf 1612345298024710182) (lf 11274616860) (lf 7449485359)) (node (lf 16980091067) (lf 62129856946225) (lf 13087604776) (lf 16980091067))) (node (node (lf 11342520453) (lf 1794253) (lf 3277079) (lf 11342520453)) (node (lf 56628003282983) (lf 16711885015) (lf 3457383) (lf 56628003282983)) (node (lf 11216124826914795126800) (lf 128108474212521) (lf 286750) (lf 11216124826914795126800)) (node (lf 140200551833775) (lf 679987) (lf 126456051843126) (lf 140200551833775))) (node (node (lf 14295408773) (lf 5436465223) (lf 3326251) (lf 14295408773)) (node (lf 1384489) (lf 1024029) (lf 3408249) (lf 1384489)) (node (lf 11363464594523139899412) (lf 1941613) (lf 11275624488) (lf 11363464594523139899412)) (node (lf 55530505183301) (lf 25233924152) (lf 16107044931) (lf 55530505183301))))) (node (node (node (node (lf 155653) (lf 97926681079912863791333380) (lf 8389615675) (lf 16913031292)) (node (lf 47832446984211) (lf 7449862223) (lf 3522869) (lf 47832446984211)) (node (lf 10920724719606218145800) (lf 6376087583) (lf 3539321) (lf 10920724719606218145800)) (node (lf 11437260579666835947558) (lf 62129722466349) (lf 548899) (lf 11437260579666835947558))) (node (node (lf 1409359877) (lf 56630687883271) (lf 140754603065534) (lf 131955623329876)) (node (lf 1777815) (lf 62127843385361) (lf 3342661) (lf 1777815)) (node (lf 4094042157) (lf 1876069) (lf 12214255632) (lf 4094042157)) (node (lf 12685107355) (lf 140203907735783) (lf 1335403) (lf 12685107355))) (node (node (lf 13355786375) (lf 1477224663142154248) (lf 3260675) (lf 139653412798566)) (node (lf 29140078370853) (lf 1540282755446358038) (lf 3440993) (lf 29140078370853)) (node (lf 7449600047) (lf 130857387475110) (lf 13422362652) (lf 7449600047)) (node (lf 69823216705567) (lf 1657386792527724592) (lf 12080144436) (lf 69823216705567))) (node (node (lf 10403111059) (lf 1053962173398220994) (lf 3227943) (lf 10403111059)) (node (lf 88858040197222780681601030) (lf 14967070875) (lf 3211631) (lf 88858040197222780681601030)) (node (lf 16174686381) (lf 9150666052579048063176) (lf 1597470) (lf 16174686381)) (node (lf 2105521) (lf 2039989) (lf 139650191573046) (lf 2105521)))) (node (node (node (lf 9518817198302440767492) (lf 117111478853765) (lf 114248139091603012690067514) (lf 117661166649416)) (node (lf 47832446984199) (lf 16040730831) (lf 3506487) (lf 47832446984199)) (node (lf 1044928033423917192) (lf 8523604047) (lf 3391869) (lf 1044928033423917192)) (node (lf 12752183462) (lf 139104396091565) (lf 13422362659) (lf 12752183462))) (node (node (lf 4630683653) (lf 118211393167559) (lf 141304359002353) (lf 125358687682646)) (node (lf 14631256219) (lf 6107603027) (lf 3162443) (lf 14631256219)) (node (lf 7315365933) (lf 1603340847750348836) (lf 14227767312) (lf 7315365933)) (node (lf 68723570860085) (lf 140203773452495) (lf 16643981347) (lf 68723570860085))) (node (node (lf 1122313) (lf 8560226109437932765320) (lf 3449251) (lf 16913358972)) (node (lf 55528894275589) (lf 999917878962077846) (lf 3375461) (lf 55528894275589)) (node (lf 16040452263) (lf 132506789404873) (lf 15435874332) (lf 16040452263)) (node (lf 69823216607263) (lf 9445818464106941382832) (lf 138550545711156) (lf 69823216607263))) (node (node (lf 46732801122323) (lf 7315529805) (lf 3457321) (lf 46732801122323)) (node (lf 127005338443943) (lf 6107602973) (lf 3457393) (lf 127005338443943)) (node (lf 3557187603) (lf 9150666052578913616040) (lf 15301640222) (lf 3557187603)) (node (lf 581699) (lf 1876181) (lf 14228676692) (lf 581699)))) (node (node (node (lf 1597573) (lf 8412670172895966150788) (lf 140754468831420) (lf 131954818023496)) (node (lf 14429642899) (lf 1712209) (lf 3244349) (lf 14429642899)) (node (lf 1433773) (lf 69825364418639) (lf 3359103) (lf 1433773)) (node (lf 66524279136309) (lf 1957999) (lf 14362001443) (lf 66524279136309))) (node (node (lf 13221798021) (lf 127008023109831) (lf 17249050873) (lf 131955757547606)) (node (lf 1335331) (lf 6107586579) (lf 3342667) (lf 1335331)) (node (lf 15906218149) (lf 61029808136231) (lf 245788) (lf 15906218149)) (node (lf 68723570810909) (lf 9372026984762365821102) (lf 17046683683) (lf 68723570810909))) (node (node (lf 11342520455) (lf 12175328519692063703106) (lf 3178773) (lf 138555109113976)) (node (lf 8412526040113556504708) (lf 119311441764553) (lf 3539301) (lf 8412526040113556504708)) (node (lf 62125695688721) (lf 132506789388489) (lf 16643981340) (lf 62125695688721)) (node (lf 17114325175) (lf 1007667) (lf 116560447045686) (lf 17114325175))) (node (node (lf 10182981046450943836164) (lf 14027432133) (lf 3244331) (lf 10182981046450943836164)) (node (lf 100617059360903) (lf 696349) (lf 3539315) (lf 100617059360903)) (node (lf 11363464596172608782372) (lf 1007723) (lf 16912449566) (lf 11363464596172608782372)) (node (lf 1630403) (lf 3080313) (lf 15302418532) (lf 1630403)))) (node (node (node (lf 1335443) (lf 56630687899719) (lf 1720444884831944766) (lf 125358553464916)) (node (lf 118209782145171) (lf 5436465169) (lf 3178821) (lf 118209782145171)) (node (lf 1532067) (lf 139652943790286) (lf 3473791) (lf 1532067)) (node (lf 4228358203) (lf 69826572574799) (lf 15435874339) (lf 4228358203))) (node (node (lf 2617434119) (lf 1646665) (lf 3187075) (lf 15301697636)) (node (lf 811043) (lf 118761551593620) (lf 3424599) (lf 811043)) (node (lf 4228243495) (lf 1612349146650951718) (lf 12080021532) (lf 4228243495)) (node (lf 16980091053) (lf 62129722499121) (lf 116559507521576) (lf 16980091053))) (node (node (lf 13490004101) (lf 1925325) (lf 3178789) (lf 13490004101)) (node (lf 30239321546759) (lf 14564368585) (lf 3539303) (lf 30239321546759)) (node (lf 11879702697) (lf 136905372803273) (lf 1335326) (lf 11879702697)) (node (lf 1144019321196298414) (lf 1666398938913718322) (lf 12214689846) (lf 1144019321196298414))) (node (node (lf 954862087049461892) (lf 6376005711) (lf 3457327) (lf 954862087049461892)) (node (lf 26940786663461) (lf 8389304349) (lf 3424633) (lf 26940786663461)) (node (lf 11363464596172608667668) (lf 68727060930661) (lf 12080021539) (lf 11363464596172608667668)) (node (lf 55531042054213) (lf 25233924152) (lf 16107724912) (lf 55531042054213))))) (node (node (node (node (lf 286725) (lf 97926681115943859833552900) (lf 8523833435) (lf 17046683715)) (node (lf 30238650327047) (lf 7449731087) (lf 3359031) (lf 30238650327047)) (node (lf 10920724719606218129416) (lf 6376054863) (lf 3187075) (lf 10920724719606218129416)) (node (lf 11437260579666835947542) (lf 68726792429613) (lf 1597475) (lf 11437260579666835947542))) (node (node (lf 2483101701) (lf 98530627489893313900199942) (lf 140754602934462) (lf 136353669906516)) (node (lf 118757323341960) (lf 7583965201) (lf 3227975) (lf 118757323341960)) (node (lf 7315267629) (lf 1603340847750594628) (lf 548880) (lf 7315267629)) (node (lf 104466222637210) (lf 132507192058031) (lf 1925283) (lf 104466222637210))) (node (node (lf 11208417415) (lf 1477224663142137864) (lf 3293443) (lf 16107044971)) (node (lf 29139809902597) (lf 1540278906820018198) (lf 3490145) (lf 29139809902597)) (node (lf 91277957943850287122137102) (lf 132506789404901) (lf 14227767324) (lf 91277957943850287122137102)) (node (lf 34638307647519) (lf 132507057660081) (lf 13087703092) (lf 34638307647519))) (node (node (lf 84672462880915) (lf 1679437) (lf 3309863) (lf 84672462880915)) (node (lf 88859811084653856798556166) (lf 745557) (lf 3285391) (lf 88859811084653856798556166)) (node (lf 16174686377) (lf 9150666052579048063144) (lf 13422362654) (lf 16174686377)) (node (lf 140750240579760) (lf 2072805) (lf 13422362691) (lf 140750240579760)))) (node (node (node (lf 1106053) (lf 125907571875973) (lf 2072701) (lf 125357748158536)) (node (lf 10256632915856606773254) (lf 14966972615) (lf 3522871) (lf 10256632915856606773254)) (node (lf 1044931881915957384) (lf 6375989279) (lf 3416479) (lf 1044931881915957384)) (node (lf 12752183446) (lf 132507057627309) (lf 13423108168) (lf 12752183446))) (node (node (lf 4630814725) (lf 127008023060679) (lf 17249067261) (lf 126458199326806)) (node (lf 1946378261) (lf 5704933395) (lf 3195211) (lf 1946378261)) (node (lf 11879686309) (lf 1062977070777794724) (lf 14362001424) (lf 11879686309)) (node (lf 68723570860061) (lf 140203773452463) (lf 16644333688) (lf 68723570860061))) (node (node (lf 22541129293831) (lf 8560262138234951729288) (lf 3514795) (lf 17046683755)) (node (lf 88255274378863047984037892) (lf 122060287959190) (lf 3391845) (lf 88255274378863047984037892)) (node (lf 16040583343) (lf 132506789404841) (lf 876572) (lf 16040583343)) (node (lf 12819325111) (lf 9445818463007429755056) (lf 12214362166) (lf 12819325111))) (node (node (lf 29139004465157) (lf 630853) (lf 3522857) (lf 29139004465157)) (node (lf 100616656707719) (lf 8389353501) (lf 3482023) (lf 100616656707719)) (node (lf 3959873587) (lf 893035) (lf 15435874334) (lf 3959873587)) (node (lf 680003) (lf 1876149) (lf 14362001475) (lf 680003)))) (node (node (node (lf 1204359) (lf 1630279) (lf 2089087) (lf 138551887888456)) (node (lf 12282159239) (lf 5436465225) (lf 3277117) (lf 12282159239)) (node (lf 1417379) (lf 69825364418591) (lf 3383707) (lf 1417379)) (node (lf 66524279136297) (lf 69826572574823) (lf 14362632278) (lf 66524279136297))) (node (node (lf 7231862348606289805445) (lf 127008023044231) (lf 17249050865) (lf 138552827412566)) (node (lf 303139) (lf 1744981) (lf 3359055) (lf 303139)) (node (lf 3288719399) (lf 1612349146651181126) (lf 286748) (lf 3288719399)) (node (lf 68723570745373) (lf 9372022478413690945710) (lf 17046986878) (lf 68723570745373))) (node (node (lf 13490004103) (lf 1695949) (lf 3227925) (lf 139654889193596)) (node (lf 1368103) (lf 14564384981) (lf 3359079) (lf 1368103)) (node (lf 62125695672361) (lf 132506789388457) (lf 16912449564) (lf 62125695672361)) (node (lf 17114325167) (lf 811091) (lf 117659958689846) (lf 17114325167))) (node (node (lf 14295408787) (lf 15906513101) (lf 3260715) (lf 14295408787)) (node (lf 127005875364007) (lf 1024077) (lf 3252619) (lf 127005875364007)) (node (lf 11363464596172608782356) (lf 1941739) (lf 17046683678) (lf 11363464596172608782356)) (node (lf 1613893) (lf 25233924152) (lf 15435874371) (lf 1613893)))) (node (node (node (lf 1597587) (lf 47833655336967) (lf 1720444884026638398) (lf 126458065109076)) (node (lf 118209782145159) (lf 62127843418185) (lf 3227973) (lf 118209782145159)) (node (lf 1053944579064430754) (lf 23623090256) (lf 3539327) (lf 1053944579064430754)) (node (lf 4094124083) (lf 69826572574767) (lf 15436374118) (lf 4094124083))) (node (node (lf 4764917767) (lf 40136939708425) (lf 3195139) (lf 138553766936676)) (node (lf 1351843) (lf 1761367) (lf 3490135) (lf 1351843)) (node (lf 3154436111) (lf 130857454854342) (lf 12214255644) (lf 3154436111)) (node (lf 1564735) (lf 1657386792662171728) (lf 117659019165736) (lf 1564735))) (node (node (lf 13490266249) (lf 1695939) (lf 3227941) (lf 13490266249)) (node (lf 56628540153895) (lf 16711885001) (lf 3178861) (lf 56628540153895)) (node (lf 16174686383) (lf 136905372803241) (lf 12080021534) (lf 16174686383)) (node (lf 1564861) (lf 2072825) (lf 131953610063926) (lf 1564861))) (node (node (lf 1237015) (lf 6375989319) (lf 3178801) (lf 1237015)) (node (lf 26940786663433) (lf 8389238813) (lf 3449251) (lf 26940786663433)) (node (lf 103366241058964) (lf 62129722662957) (lf 12080930868) (lf 103366241058964)) (node (lf 46734143692805) (lf 140754200363224) (lf 16643981379) (lf 46734143692805))))) (node (node (node (node (lf 155655) (lf 125907840344261) (lf 8523833403) (lf 17047249022)) (node (lf 47830836371463) (lf 100949364644900102929432590) (lf 3408183) (lf 47830836371463)) (node (lf 792726454291169416) (lf 8523604055) (lf 3219847) (lf 792726454291169416)) (node (lf 11437233557518980268054) (lf 110016824881924623630434348) (lf 1335363) (lf 11437233557518980268054))) (node (node (lf 4630585349) (lf 98531217785703672605851654) (lf 1153061708313116862) (lf 138552693194836)) (node (lf 32437673631771) (lf 132505178595529) (lf 3375433) (lf 32437673631771)) (node (lf 4094009381) (lf 1603340847750594596) (lf 1597456) (lf 4094009381)) (node (lf 1548349) (lf 140203907735759) (lf 16107044899) (lf 1548349))) (node (node (lf 13355901063) (lf 8560262142083443769540) (lf 3326211) (lf 16644923512)) (node (lf 55528894308389) (lf 1540282755446259734) (lf 3514795) (lf 55528894308389)) (node (lf 11879702695) (lf 128108608659657) (lf 14362001436) (lf 11879702695)) (node (lf 69823216672815) (lf 9445818464107210014896) (lf 116560312827956) (lf 69823216672815))) (node (node (lf 1220629) (lf 5436448837) (lf 3375401) (lf 1220629)) (node (lf 88859811120685952352403462) (lf 1024091) (lf 3375473) (lf 88859811120685952352403462)) (node (lf 3691421747) (lf 9150634525732254580904) (lf 14227767326) (lf 3691421747)) (node (lf 1597507) (lf 2072789) (lf 13423370312) (lf 1597507)))) (node (node (node (lf 1204357) (lf 125908377182341) (lf 8389500989) (lf 126457259802696)) (node (lf 10256777031044682629126) (lf 16040714439) (lf 3391803) (lf 10256777031044682629126)) (node (lf 1044931881915941000) (lf 8523603999) (lf 3441021) (lf 1044931881915941000)) (node (lf 12282282134) (lf 9298240007368015970476) (lf 14227767331) (lf 12282282134))) (node (node (lf 13221568645) (lf 118210990497927) (lf 17249067257) (lf 14362173526)) (node (lf 4093878293) (lf 6107619411) (lf 3244363) (lf 4093878293)) (node (lf 15906250925) (lf 1892455) (lf 16107044880) (lf 15906250925)) (node (lf 33538661785629) (lf 9372026984762366017742) (lf 16912449571) (lf 33538661785629))) (node (node (lf 40134925950981) (lf 8560262142083443769480) (lf 3547567) (lf 138554572243056)) (node (lf 95119098552453) (lf 118761685827734) (lf 3424613) (lf 95119098552453)) (node (lf 1450033) (lf 136904835915977) (lf 1925148) (lf 1450033)) (node (lf 17114325179) (lf 1007715) (lf 13087719478) (lf 17114325179))) (node (node (lf 46732801187861) (lf 7315497029) (lf 3162411) (lf 46732801187861)) (node (lf 127005875314855) (lf 696397) (lf 3359091) (lf 127005875314855)) (node (lf 3691405331) (lf 909419) (lf 876574) (lf 3691405331)) (node (lf 811075) (lf 1745077) (lf 14362894422) (lf 811075)))) (node (node (node (lf 1335431) (lf 47834058006599) (lf 1720444884832075870) (lf 139651399532616)) (node (lf 14429642887) (lf 62127843434569) (lf 3326269) (lf 14429642887)) (node (lf 1532077) (lf 140202699612375) (lf 3408255) (lf 1532077)) (node (lf 66524279119913) (lf 62129856897103) (lf 15301640227) (lf 66524279119913))) (node (node (lf 1543577607) (lf 8486430125394151096454) (lf 17249018097) (lf 139652339056726)) (node (lf 319523) (lf 5704818709) (lf 3391829) (lf 319523)) (node (lf 4228259887) (lf 1612349146651181094) (lf 1335324) (lf 4228259887)) (node (lf 11658900734477227884572) (lf 1974385) (lf 11274838056) (lf 11658900734477227884572))) (node (node (lf 110512261111943) (lf 1679555) (lf 3211543) (lf 110512261111943)) (node (lf 30239724216359) (lf 14564384969) (lf 3424615) (lf 30239724216359)) (node (lf 62125695639569) (lf 136904835899593) (lf 17046683676) (lf 62125695639569)) (node (lf 140200551866551) (lf 811059) (lf 125356540198966) (lf 140200551866551))) (node (node (lf 12147925125) (lf 15906480269) (lf 3309867) (lf 12147925125)) (node (lf 8486285992611741450374) (lf 630813) (lf 3375481) (lf 8486285992611741450374)) (node (lf 11363446580124630417428) (lf 1958123) (lf 11274616867) (lf 11363446580124630417428)) (node (lf 46734412161093) (lf 25233924152) (lf 15436636262) (lf 46734412161093)))) (node (node (node (lf 873787397950718084) (lf 56629748359175) (lf 140203773386943) (lf 14227955796)) (node (lf 963870385950048390) (lf 7583965257) (lf 3260741) (lf 963870385950048390)) (node (lf 1417261) (lf 6913040483) (lf 229392) (lf 1417261)) (node (lf 8254890043) (lf 69826438291535) (lf 876579) (lf 8254890043))) (node (node (lf 4765048839) (lf 1477224663142154308) (lf 3227907) (lf 15435915366)) (node (lf 1368227) (lf 47834326425623) (lf 3318163) (lf 1368227)) (node (lf 7449468967) (lf 130857454854310) (lf 548892) (lf 7449468967)) (node (lf 34638576148511) (lf 1657386792662171696) (lf 11275165736) (lf 34638576148511))) (node (node (lf 1543675923) (lf 1794255) (lf 3309861) (lf 1543675923)) (node (lf 56628540203047) (lf 778331) (lf 3309933) (lf 56628540203047)) (node (lf 11879686313) (lf 132506789159081) (lf 12214255646) (lf 11879686313)) (node (lf 1564849) (lf 2040037) (lf 136351656640566) (lf 1564849))) (node (node (lf 30238650327059) (lf 7449731143) (lf 3391797) (lf 30238650327059)) (node (lf 10920724719606218145828) (lf 1826911) (lf 3473785) (lf 10920724719606218145828)) (node (lf 1499191) (lf 68727060930637) (lf 12214255651) (lf 1499191)) (node (lf 55531042021381) (lf 8523849851) (lf 16644595832) (lf 55531042021381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb02205c3730815 0xc1416046578436 0xffc20d46598442 0xb0a32ec1c90cb7) (w 0x75408e465f8552 0xf4420d41cf839e 0x133628684cc83ab 0x12e2330c3190591)) (q (w 0xf5c0c344b98a2a 0x145424246638672 0x1976187865c8ccb 0x60a285c50d0a15) (w 0x33408881c701ae 0x10ec220845b08e6 0x116e0058439087e 0x199e20d83d30309))) (q (q (w 0x112c22685190916 0xb0a225c4bb097a 0x59c0c2444d87b2 0x144a25dc0890917) (w 0x22416244bd8a2a 0x19ae18f83348cd3 0x19b6289851509ed 0x141c256466f87ee)) (q (w 0x144c28a84c0895b 0x13bc1ed4671863a 0x143425b44ef88a2 0x19ce0c98176896f) (w 0x131233ac22d0681 0x8b416744c5898e 0x19e61e884168cef 0x115c046467b8582)))) (q (q (q (w 0x115e0af811c811b 0x164431081cf0c51 0x50409e81828cfb 0x5062428182827b) (w 0x139a242c1670ce5 0xf9c31246738a2a 0x12fc258462587ba 0x19fe088825308ee)) (q (w 0x19ea340c0ed031d 0x792140c281050a 0x8bc00f428582ca 0x44422484788cf7) (w 0x11fc28684f888f3 0x1214342c3f70d07 0xf5c19446878326 0x934139824e8d13))) (q (q (w 0x11fe286847e84e7 0x17fe2d685ff003d 0x472345c0e90311 0x7cc33d41d783ae) (w 0x2f405f810a8cf7 0x1a3e1bc84128d1b 0x13e2348c4fd09f5 0x1a4e1fb82b9096e)) (q (w 0x132c34ac51509a9 0x1a66202841a8d2f 0xae234dc1e10319 0x11dc088469d87b2) (w 0x144e339851288ef 0xa3c1da46738832 0x1a860ea82c28d3f 0x158e2ad8563003d))))) (q (q (q (q (w 0x1a8e2b480970126 0x1a9605f818f0b01 0xd7c0878133078d 0xd7c0b2810c8d4f) (w 0x1f403380a48d53 0x94c25684e28d57 0x13d421f43a18742 0x138e0058473095b)) (q (w 0x94c00584ad095d 0x1ab60b38172895b 0xc9a357c4f5095d 0x59c0c146b1879e) (w 0x1ad606383288d67 0x3fa223c449088d 0xaa41604449818e 0x12a626384a88d6f))) (q (q (w 0x2a263c2a50639 0x50221fc441087e 0x51c0f2414188a2 0x9d41c841478292) (w 0x11b21c8c3c70796 0x113c2464441889e 0x11b6075811c88a3 0x120a246c29f0485)) (q (w 0x138c088444f889e 0x138e14f823e8907 0x94a239c4730221 0x13b427544af895e) (w 0xa7c152852889d7 0x1aee1e9841a8d73 0x10e621d84390015 0x108a21dc4ed08d5)))) (q (q (q (w 0xbcc29e446b83a6 0x1afe17985468d7b 0x14e2360c167030d 0xbcc2aa46c385e6) (w 0x1b1e28a84668d8b 0x189a364c2dd07f9 0xf741f086cb8d8a 0x1b3e17c85448d9b)) (q (w 0x1b341f086d185e2 0xe040d884108d9b 0x1b5604485668da7 0x144e20b8513077d) (w 0xc9a36bc1f50575 0x1b6e0bb86d987ae 0x9d61e58275078d 0xcd2339c673077d))) (q (q (w 0x1b7e16286dd87aa 0x63a370c395082d 0xeca371c0470092 0xf5419c46e5851e) (w 0x13a627e84e88dcf 0x1362267c4fd099d 0x26435244d989da 0x135636384d48d4b)) (q (w 0xd0a363c37b0821 0x63a374c393042a 0x13b426846eb80fa 0x1bb625c84f689a3) (w 0x86c1f986ef858e 0x1bce33683f28de3 0xaa41f986ed0585 0x1bde0e9818a8deb)))))) (q (q (q (q (q (w 0xfca37cc6f30cb5 0xe5430e46fb89f2 0x10c1a046fd8c46 0xda61a183688dff) (w 0x2a380c2a30489 0x7640eb4447888e 0x76618f833683af 0x13ea118c231049d)) (q (w 0x3404f44e989d2 0x6f40c4400f801e 0x75c0c6409f81aa 0x13ee18f833883af) (w 0x135a381c1d30319 0x5fc35244d789fa 0x6ec0dc811c89fb 0x1a961c983428373))) (q (q (w 0x1272382c3ff0831 0x80c357c2530d5e 0x15cc04485e08e0f 0x1c2e18a865a8e13) (w 0xeba1dac3770769 0x7cc11c43af86ee 0xec61bb83b08473 0x84a11bc1f3046d)) (q (w 0x7c4108421383e2 0x3de05f80f68423 0xe3a1d9c3770765 0x2f4069437586ea) (w 0xe3e1bb869e81a7 0xe1a1bbc3770dc9 0x2dc071438786da 0x39e05b80e681c7)))) (q (q (q (w 0x812072c0b701c9 0x7a4101420583d2 0x8960f582248407 0x89a114c1eb0451) (w 0x7a4100422783d6 0xc861b883208403 0x1a9a066c0b50199 0xc4c140416182c2)) (q (w 0x116e05a845a8503 0x2a222c4450015 0x110c005443d887a 0x110e23781108017) (w 0x442237c4710221 0x11ec0a2411188ea 0x68624781a0828b 0x94a238c4ab04a5))) (q (q (w 0x12cc12944758962 0xa1e25a828684a7 0xf6a190c4c90641 0x13cc1ed447b89e2) (w 0x102e284840a87b7 0x682143c515050d 0x143423d41a18a1a 0x516276814488f7)) (q (w 0x11c2221c5050885 0x141c21e44718a0a 0x11be283846e887b 0x117222ac4f508a9) (w 0x13d4231445d89ea 0x123e27a849c88c7 0x127a24ec4f50949 0x1394005449f89ca))))) (q (q (q (q (w 0x44627281108017 0x1112250c4bf0941 0x12fc23a4445897e 0x125e24c849688eb) (w 0x7a12ec25d003d 0x161400f41f183e2 0x79e0f3801e8933 0x7a0f9c1f3003d)) (q (w 0x98400f425784ae 0x12962dc801e84c3 0x7a255c5f3003d 0x17ac00f44b18bce) (w 0x12d6301801e8967 0x7a25fc607003d 0x17bc00f44c98bf6 0x13b62e7801e89cb))) (q (q (w 0x7a278c5f7003d 0x149c00f44f38b8a 0x7e2a0801e89eb 0x98a00ec01d04c5) (w 0x4c13145058b12 0x6600c82628027 0x1262131c5a50a09 0x161c0f344998166)) (q (w 0xc8605d832083cf 0x12aa252c5790949 0x163425844ab8b32 0x12ce2c884b28963) (w 0x12fa25ac5b10969 0x16a426444bf8b6a 0x13962ca84e48993 0x13c2276c58109d9)))) (q (q (q (w 0x15f427944f18b3a 0x13d629084f489e7 0x1b6a00fc537003d 0x31c1954505818e) (w 0x31c34481728a0f 0x17fa284c47f099a 0x191c0098019003a 0x25404881f08a1b)) (q (w 0x133c36c81728a2b 0x1044288850f089e 0x612267c0c706f6 0x12ea287c51d08a2) (w 0x5d2288c1c90326 0x64c0b383f50d06 0x494137867e8a3b 0x1486193832906da))) (q (q (w 0xb1c158821d087d 0x7cc12645278586 0x145604880950a2a 0xa8c1f984e90785) (w 0x1204268832689d3 0x31c2678173079e 0x120626783d306f6 0x12b2267c49b0401)) (q (w 0x912256c2ad0556 0x3740ec4541853e 0xdb41b783be8b0b 0x16960b781848b13) (w 0x16e62af81d30ae9 0x10722e2c0dd0671 0x19822e7c1c9061e 0x1f416645e78456))))))) (q (q (q (q (q (q (w 0x17be06d81868bd7 0x106a2f9c42d0849 0xc9c2cb41c38386 0xc922fbc0b50176) (w 0x7bc2f8860106f6 0x104432445fb83d2 0x1b1a301c36d06e6 0x4e420c460787fe)) (q (w 0x4e420e4647826e 0x13741c34683826e 0x11f2344c36d08e2 0xb220acc1590886) (w 0x4941c3447d845a 0x80422384a28d3f 0xb32353c1e90056 0xdc419346d985a6))) (q (q (w 0x1b9609b81828db7 0x1c3605b80b50201 0x762387c03d0671 0x13fa388c139026a) (w 0xfe419384d189a2 0xec3874713863e 0x1c5618f83248e1f 0xcaa38bc295095d)) (q (w 0x138238cc26d04e2 0x11e61b6869f08f2 0x13861b9836f082d 0x194238dc3e90c91) (w 0x195238ec42d086a 0x1c7638e864f0862 0xd2c38fc22d0679 0xc7c38747218746)))) (q (q (q (w 0x1b6e1b686da8e47 0x1c961c281230821 0x1c92393c03303e1 0x402358c3850d62) (w 0xb4c33b47258052 0x1cae25485008e53 0x13fa393c0bd0e4d 0x1274257472d89b2)) (q (w 0xe9407a833e8e5f 0x4c00c84e4874b 0xb42318c631003a 0x73c2124731845a) (w 0x73c21147338862 0xce239ac43102c6 0x37418f858504fe 0xd2c1d182748e6f))) (q (q (w 0x1ce621883a30e6a 0xb2a39dc2d308f9 0xc3c314473d842a 0xe8c210473f8ace) (w 0x1d0e22884da8e83 0xf0a0a0c14108cd 0x57408e474586f6 0xbc42f0474782c6)) (q (w 0x9cc109824c8e93 0x93c01782468e97 0x84e1098246849f 0x1094210814d0761) (w 0x91e1ca856c829b 0xeca3a6c3ff082d 0x3840c3474f8516 0xc36186831c8ea3))))) (q (q (q (q (w 0xfca3a9c3170591 0x8da261c4c30d22 0x13142804691851e 0x1d5e150831c8eab) (w 0x144e1ca83ff0a25 0x19ce1bd83ff0ce5 0x1cd23acc4cd0df5 0x7ec120475b8746)) (q (w 0x10602086fe8ebb 0xc722e0c2f90b81 0x1bfe15084c38986 0xc723afc0990599) (w 0x3cc0c447558eaa 0x14e41f385c081e7 0x1d8621684228b83 0x17062e086c30b75))) (q (q (w 0xb3a3b1c29f0985 0xa3411b47658132 0xcd23b4c2cd0ecf 0x10723b5c3970432) (w 0xc2432f476d872a 0x1dc6044865e8edf 0xdd23b9c4f707e5 0x126c101427784ee)) (q (w 0x101c20d43758872 0x1dde04c818c8eeb 0x195a3bcc30f0ec5 0x1a5406a86e78dce) (w 0x1f427b81890972 0x1be437883f3037a 0x11407b477b8436 0x85c14082868efb)))) (q (q (q (w 0xa0625e84b90736 0xa1e25c86950dbd 0x60a36fc31f064d 0xfda3bfc0b70172) (w 0x1d642fd46ed8dda 0x1d6633284f68bf7 0x15823c0c06103cd 0x7b40f582c50112)) (q (w 0x1e1617885e88f07 0x1e1e1ee860107c2 0x79a3c0c0790f01 0x7b4349407780ee) (w 0x1bc29f469383d2 0x17a42e181930d26 0x18041f3869387d2 0x10c41ff86048f13))) (q (q (w 0x17ec27c85f908f6 0x10340f781ed07ee 0x64c17885e907d6 0xfbc3c2478b82ce) (w 0x1e2e3c585c30f1b 0xe4c1d183350be9 0x1a541ff86050842 0x13e427b85f908f6)) (q (w 0x7b40f583f70bf6 0xfac2fac40d03de 0x59c0c982f10bd2 0x1e243c5878d0b86) (w 0x13dc1fb45fb85c6 0x8fa3c5c4ef0f13 0x17f23c7c1e903d6 0x17ee2e687870bf6)))))) (q (q (q (q (q (w 0x7a41fa84d10649 0x19a2192c37b03de 0x5d2334c1ed03d6 0xa84292479180de) (w 0xfda3c7c78f0a4b 0x134419447938326 0x2ae0d180aa89a3 0x68e0f781e90d69)) (q (w 0x17b23cac4f907e9 0x13dc25c82d50f06 0x1e5e179853e8f07 0x1e0e3c187998bd2) (w 0x12c05280630151 0x12a40f481eb0482 0x2923cdc7810a02 0x18c2db879d80ba))) (q (q (w 0x82c2f881e70346 0x170c3cd85e50412 0x13343c082bb07de 0x17343cc878309f2) (w 0x1da031c3f70bf6 0x13441f9406180c2 0x7a4055817d0182 0x1841f685f103de)) (q (w 0x173403181930b86 0x93c10940618bf6 0xb3414682ce80c7 0x1841ee85fc80ef) (w 0x1841f085fc8157 0x18605586010f0a 0x11e16480470599 0xb3a055c2e30151)))) (q (q (q (w 0x149411f4045808a 0x84e3ac83f68347 0x7b40b381930f15 0x6cc0ba42e383de) (w 0xb5405582cc87db 0xbc434986008157 0x2ac2f444d1856a 0x18404b801509a2)) (q (w 0x562e687870bfa 0x170a030c78f0bc9 0x13dc1fb819307de 0x17a42b086690972) (w 0x17f400a85ed0f2e 0x109a00ac5cd0f0e 0x59c23d40ab874e 0x14960b3817489a3))) (q (q (w 0xfb22b0c1b30a7d 0xfe21f6c1670326 0x16c12445b7832a 0xd6c21b86c88bf7) (w 0xa9e15383ca86b7 0xd9a21bc2ff0639 0x24c0f3436781f2 0x8bc0f34669812e)) (q (w 0x5433482cf00ca 0xbfc21885f4802b 0xc942fc832302ce 0x17f417183ff0c0a) (w 0x182032c5cd0f0e 0x1e34300406185b6 0xaec105801483cf 0x19c2b0851c802b))))) (q (q (q (q (w 0x18042e681e70b86 0xb02117c7870bfa 0x17c400a85ed00ca 0x12e40f681eb0412) (w 0x8bc15d83f509ee 0x170c0c982f10bd2 0x17f430085cd03ce 0x68c2f240158f0e)) (q (w 0x12a40f481eb002a 0x170c0c983f50a02 0x1e1c2fe85cd03ce 0xfd428084a900c2) (w 0x170c0c982f10bd2 0x17f430085cd03ce 0xf9c3cc40158f0e 0x7840c44015802a))) (q (q (w 0x196077818e80c3 0x1aa20d1c42f06ed 0xbe429f41e780ba 0x622104c3e70c02) (w 0x1cb41f9422f83a6 0x826104879885c7 0xc6a021c0430ec9 0x11340c3432584b2)) (q (w 0x4c00e84b28a7f 0x115a2b0c6210032 0x71c33f415b82b6 0x4fc07144578382) (w 0x111a071c3350672 0x6122e1c06b00e2 0x17bc06645cd889a 0x11cc222845d0116)))) (q (q (q (w 0xfc16245e588ee 0x13dc22884b9030e 0xce22f6c08b0a06 0x17c605d80b70436) (w 0xca22fac09d0d01 0x13fc1fa45f983f6 0x1cb419b45fd8876 0x1262334c3f50c0b)) (q (w 0xfca24cc0950122 0x62a302c3950c0a 0xb0a07ac0f503a2 0xe8c21146798cf2) (w 0x1a4e1fb85aa8d03 0x16aa2acc1c90ab1 0x10d421985a70c0a 0x1dfa219c0bb016e))) (q (q (w 0xbfc21345598ab2 0xc1c20b44278726 0xbc42c7460587fe 0x1cb617985348d93) (w 0x1dfe1f787598b1e 0x1e062cb837b0bed 0xe4621883a30721 0x5e43c1c1b30a69)) (q (w 0x15ec05a80b900ce 0x1e0c2bd47858efe 0x64c2bf47878efe 0x82c1f084990b56) (w 0xb6c3bf857b0576 0xb6c3c2805d014a 0x2d43bf857b02e6 0x16aa3c5c0b908fe)))))))) (q (q (q (q (q (q (q (w 0x15dc0cb878d87c2 0x162c3c381730f16 0x1dfc2bd80b50172 0x130a3c3c58f08fe) (w 0x114c2388295060a 0x104413882f900e6 0x140bc83e10b56 0x167c2c180b50012)) (q (w 0xabc285847f0b1e 0x1dfc2bd847b0f0e 0x17c2002c0b90176 0x1e0c002400985c6) (w 0x5ca002c77f0af6 0xdec2d340bb8f06 0xd240bcc5970bee 0xe9c1534271869a))) (q (q (w 0x2e405a80ba854f 0xb8e23f877f0af6 0xb6c15382390499 0x242d3858b0862) (w 0xcc068859b0f02 0xaf4086810f01de 0x1c0c24c8059012a 0xcb413b80348693)) (q (w 0x169c3c0820f01a2 0x1641a4816502be 0x15fc3c287030932 0xb8c0cb81930aee) (w 0x16cc206877f0af6 0xf842d584cd07fe 0x1623f858f000a 0x162c1af835902f1)))) (q (q (q (w 0x15dc138859b0012 0x1dfc2bd82e3032e 0x163c1f085ab099a 0x61c2bf4005800a) (w 0xd617c85348013 0x163c3c680050df5 0x127c24a400585e2 0x14d2068c1b70406)) (q (w 0x19c36b417980de 0x1cb41f3858e841f 0x6e2002c0050b5e 0x74c3b042718752) (w 0x16bc1f086c884ef 0x5e40bb42e387ba 0x1dfc2bd80b50172 0x1a4a0bcc3e70b1e))) (q (q (w 0x264004434985c6 0x13e41a4400980fa 0x1db20bcc17908fe 0x58426c85a70a36) (w 0xe3c08e84fb00ba 0x7342d9859b046e 0xa3407780e9037a 0x63438182ff042a)) (q (w 0x26416682cf031e 0x64c2bb857f0bea 0xf942cb8179032e 0x15ec2d080b3016e) (w 0x16ac00285930efe 0x69c34740b385c6 0x5e6049867682c3 0x164c05c80b70011))))) (q (q (q (q (w 0x2640324009800a 0xf3414583b4816f 0x84c359428d878e 0x164c16a87588427) (w 0x2ce0598349800a 0x19da1acc099031d 0x2cc2d7438f85ae 0x74c3bb40b3806a)) (q (w 0xf360028593076b 0x16bc05b84330b35 0x2cc0028593006a 0x64c3328558800b) (w 0xb8c2d580050afe 0x64c3c4877f0af6 0x1dfc2bd80050afe 0x16ca002c2e30b56))) (q (q (w 0x2ca01ac005079a 0x1600285b3085a 0x15ec059c1930d09 0x16ac01a857f0efe) (w 0x64c05d40b785c6 0x2e405a80350afe 0x16ac05b877f0af6 0x1600285af05c6)) (q (w 0x11441a480090149 0x19c220870d0096 0xfd4281844f02ee 0x16ac0028577032e) (w 0x1dfc2bd80b905c6 0x7bc1904005816a 0xd621586808013 0x1ac205ac2d702f1)))) (q (q (q (w 0xc4c14040b78242 0x2ee12d87388173 0x1a1a05cc2970171 0xbbc1294179818e) (w 0xc7c35a41ef85ca 0x14240b0850684b7 0x65c1fc84f9099a 0x17c387848282c3)) (q (w 0x5dc0b981370336 0x113c359818701fe 0x3740b384510882 0x48c0b94281800a) (w 0x1104227828101fe 0x3fa140c0dd02ce 0x37438881430282 0x17c22241418b0a))) (q (q (w 0xca40c3802b0e1e 0x11fc266866502ee 0x540b3846908ce 0x374063831f02fe) (w 0x8c0bb42e3800a 0x540b3844f0502 0xab41ed428182fe 0x1a7c22282010802)) (q (w 0x9c11e826f0772 0x134c19483270a42 0x40407f80390502 0x110c25084dd05c6) (w 0x1cdc0bf801508ee 0x50418f80dd0672 0x16141b780c702ce 0xacc1ed4141800a)))))) (q (q (q (q (q (w 0x12b41ed42b38812 0x1a2424784030402 0x806002826f095e 0xf6c21c82ab099d) (w 0x50410084090566 0x8f413783b9024a 0xa042698329064e 0xdbc39b817f002a)) (q (w 0x40401c80ff0b0a 0x1418f80dd0672 0xaae06581768403 0x14fa159c00506e9) (w 0xcd2171c6650972 0x5bc0c343138436 0x1bb432f416f8106 0xc3c18486368643))) (q (q (w 0x15a418385748673 0xbe429843398672 0xbe42a943498a3e 0xa94150861286eb) (w 0x4d409f83c08773 0xf6e2668504879b 0x23a200c6710dc1 0x10260c281830076)) (q (w 0xc9c137837d0cfd 0x105a137c0050652 0xc72194c4050622 0x1421c426984d2) (w 0x2e002800a86fb 0x12b2215c0050879 0x142234433800a 0x10f6002843e8873)))) (q (q (q (w 0x11da21fc0050889 0x142394445800a 0x110e0028442888f 0x442233c00508dd) (w 0x142934111800a 0x11be002867e88d3 0x1a9a0acc00502b1 0x1423c4473800a)) (q (w 0x115e002845688ef 0x179223cc0050b85 0xa542374005800a 0x10fc23280e48907) (w 0x12661a3871e88cb 0x16f224fc0870585 0x117a256c62b018e 0xf0222fc0cd087e))) (q (q (w 0x10e412944cf853e 0x13ee0cb83f889bb 0x1d82290c0c702ed 0x2fc236427184e2) (w 0x5d4014845e88db 0x9ec1de445f82e6 0x13dc25e839b082e 0x23213dc4ff09d6)) (q (w 0xc04257408d8856 0x7dc26e442b860a 0x1e416d82ba8a4f 0x3bc1a145358416) (w 0xd161a2833e8a7f 0x1aca2acc3e70c95 0x17f4082457781ba 0x15fe16b82cc8af7))))) (q (q (q (q (w 0x15622c1c73d0675 0x153c179862105f2 0x62c3be818c8a9f 0x161604c81888ab3) (w 0x6322c5c0d5067d 0x20c161458f8122 0x24c03a80a48b27 0x12f435d81828b2f)) (q (w 0x166e28184f708a2 0x167e093812b064d 0x41212dc1fb04b5 0x86c37345a1818a) (w 0x11602480448b4f 0x169e25c86950b4d 0x762024c049046d 0x50226ac44909aa))) (q (q (w 0x6ac06386df0d2e 0x16ae1bd84810362 0xc4a2d7c3ff0821 0x100426083cf0d2a) (w 0xc4e1ca829f063a 0x135c36f80fb066d 0x11342874401899a 0x135e0638172889b)) (q (w 0x143e1fb872b0485 0x5ca2d9c3070ef5 0xe7c20b45c382d2 0x36c21e45e58616) (w 0x6ac20845f1888e 0xe7422344118806 0x17de1ff86e08beb 0x11822fec66f0cb5)))) (q (q (q (w 0x119e072846188ce 0x5ca017c02f0575 0xf3c19b41218242 0xc72310c3950dc2) (w 0xf261e4864b8526 0x116232fc0790149 0x1e72204c4090016 0x4ac1e1467185ae)) (q (w 0xc7c14081008cef 0xb541664281818e 0x1a1613f874c8cff 0x404082813501cd) (w 0x1a4e01f810081cf 0x13ba34fc3bd0c89 0x8f4159440b8816 0x44424a423d804e))) (q (q (w 0x12560918111836e 0x137207dc0fb03b1 0x11ba353c1fd042e 0x13ba06cc22101b2) (w 0x9e418e46b1833e 0x155235dc1ef0d6b 0xbcc178853b07d2 0x188404f876c8d93)) (q (w 0x74405f811c8c43 0x153c0c6818f039a 0x1bb601187248dcf 0x1bee01180290209) (w 0x1c361b9837109dd 0x9e613c827f0779 0x1c96061812302f5 0x111a0e1c4070385))))))) (q (q (q (q (q (q (w 0x94a341c7250d06 0x107420d827f080a 0xf5c2cf823c84ff 0x30c0bb817b020a) (w 0x1a0c13f81cb088e 0x70434c41cb8386 0x30c159845b0d4e 0x59c0418485018e)) (q (w 0x12f4281844f08a2 0x13dc25c82c1007a 0xaa415c826d0642 0x3141fc84f9096e) (w 0x11040e54405890a 0x12f42668503089e 0x13e425b82b904da 0xb0401e8439087a))) (q (q (w 0xaa41fc84f70972 0xf4104808d0642 0xfe427b84b90582 0x582046c3210552) (w 0x7043ba416183f6 0x59c061845a8397 0x5dc0b5808c88b7 0x140c22780c703fe)) (q (w 0x13e425b82a90572 0x31c22d468387f2 0x1d3417581b688b7 0x1244073833301b2) (w 0x1c94223844308c6 0x4040828169026a 0x314013817702f6 0x12f4281844f0882)))) (q (q (q (w 0x13dc25c82c1007a 0xaa415c826d0642 0x4161fc84f9096e 0xfe4281844f0809) (w 0x6c40e3844685d7 0x118c07343338df2 0x366080844701b2 0x101632c86570e0d)) (q (w 0x110e203819b0835 0x12460f78497036d 0x196622182f109c2 0x110c32c821701a1) (w 0x30c046816b02ea 0x140c2278209018a 0xae417984b90582 0xaa4178868305de))) (q (q (w 0x12f427084f9096e 0x232068c3f309ee 0x3440bb816b020a 0x1384281844f0412) (w 0x2361f984f7097a 0x11e4068c4e10d75 0x14042628209011a 0x12e4160803d097a)) (q (w 0x1bd415483f309ee 0x41609180fe811b 0x9fa32cc181036e 0x5cc199865905de) (w 0x10f424981cb08b6 0x20c175807108f2 0x1b24179808d02ce 0x113c22084510412))))) (q (q (q (q (w 0xf425e84e10a06 0xfcc27b84b90582 0x1b22046c6f50552 0x22046c08d032e) (w 0x72e10b821b08ea 0x85c0e584750815 0x5540a8844685d7 0xcce0d585c282ab)) (q (w 0x102e03880c50909 0x5d22e1c71b0b91 0x1a9c0b582eb0d62 0x176a0e5c2a90396) (w 0x193438681670e06 0x11e40e582b885d7 0xaa417282ef03de 0x1f410482eb042e))) (q (q (w 0x13e425b8503089e 0x12e419082c1007a 0xaa40cb83f909ee 0x8f42d042eb85e2) (w 0x101400445a18566 0x6dc0cf870d09de 0x128c25080c3092e 0x5ac101817502ee)) (q (w 0x176a001c4b90006 0x35409a80d9031e 0x1c940bb810102d2 0x8f42d080c50816) (w 0x82415b80030566 0x140c227844100fa 0x12e4160803d05e6 0xc8415483f909ee)))) (q (q (q (w 0xbbc17282eb032e 0x12e435a82c08007 0xae423c854d03de 0x140426282090006) (w 0xf427c84b705e6 0xfe427b84b90582 0x2340cb83210552 0x6da001c6c905e2)) (q (w 0x5ac0b4843d0926 0x5ec17881ff0256 0x82415c850502ee 0x2606382f3032e) (w 0x11e428084c50d75 0xc8401e80090412 0x12dc27b84b90582 0x1b6c1548503089e))) (q (q (w 0x65c1fc84f9099a 0xe3648003018e 0x1a9a004c21d0395 0x1a4a046c1f7043a) (w 0xdc08040d98072 0xde06c82c50076 0x175c06cc1d30be5 0x67e05f818a826b)) (q (w 0xbfc19c85b90be5 0xaf418482f30aaa 0xc1c00141b78006 0x20c16241b7836e) (w 0x10ac383843d0012 0xb7c1368305060e 0x12e427c84b70572 0x1c34281844f0816)))))) (q (q (q (q (q (w 0xfe40b385ed09ee 0x7ba004c1970552 0x240e5c479060a 0x13dc38680030412) (w 0xaa41fc81670bda 0x1212004c1b7032e 0x17b400480c70396 0xaa40db81670e1a)) (q (w 0x113c27b80030412 0x260cb83f90a06 0x220dbc3a30689 0x37419d400985e2) (w 0xfa4184855c8397 0x2400183090ae6 0x80e04185a48013 0x4720e7c54f039d))) (q (q (w 0x153c0dc411d8a9e 0x75e2a781d68373 0x62009c54f0025 0x153c00e40198a9e) (w 0x8f62a78734803b 0x1d1a159c54f0e65 0x153c3ad42c58a9e 0x56e2a7815a85d7)) (q (w 0x11b21a2c54f0721 0x153c13843918a9e 0x10160b684ee84e3 0x1522004c40d0011) (w 0xbc42b9440b87ca 0x24001830908db 0x16a40db859c8007 0x2605f85990b6a)))) (q (q (q (w 0x1532201c4030809 0x1bdc276440585f6 0x125e00e84b48927 0x12860b381930bd9) (w 0x114425d44a388f2 0x2fc24944ef8a06 0x124e00d8011002e 0x38a251c2a90945)) (q (w 0xf4c0b940e38e1e 0x4c00c84968a9f 0x15761798532892f 0x9c40f245a18612) (w 0x15542a881d302ca 0xa9428f45a58a7a 0x1554216831d0b4a 0x124c1f98501098a))) (q (q (w 0xbc417980030a72 0x1bd404485328a73 0x14e62d0853905e6 0x155a2d0c1cd0239) (w 0x14e629c85a585e6 0x5bc101813b01c9 0x80e183853882df 0x14ea2d0c1d10b41)) (q (w 0x7f429345b985e6 0x17261ce83be8a4f 0x1c401e843901a1 0x131415c82c100d6) (w 0x140425b84b9097a 0xfcc37a84f909ee 0x80c36485390552 0x20429940d18412))))) (q (q (q (q (w 0x7a417282f3011a 0x13dc25c82c101a2 0x80c37a82a907e6 0x196032854a811b) (w 0x1741af864b0495 0x8540fa85430aa2 0xbcc032424b85e6 0xb04046824b0c42)) (q (w 0x12e434a84bd098a 0x1bd427b850100fa 0x80c29c82a907e6 0x12ba032c6bd01a2) (w 0x194361408d88c6 0x48c09040658006 0x111c0e3827e81a3 0xb40938439087a))) (q (q (w 0x5dc0ba826d0886 0x5fc00a81670572 0x5fc00a86ba8243 0x20c09084a30d6e) (w 0x64c10186b70642 0x5fc00a82a90942 0x12e427c84b7089e 0x140426284f7097a)) (q (w 0x1b2429c87930a06 0xcdc31f406580ca 0xdc41b780d501de 0x13dc03e8695031e) (w 0x1942df83f30dea 0x10142e140038006 0x80c001408380ca 0x13e423d81670bb6)))) (q (q (q (w 0xdc4154837307e6 0xcfa001c0650106 0x2243b7406586ee 0x48617985528107) (w 0x392101c6470b91 0x37c19b424b879a 0xf3c137427f8732 0xaa609f841884df)) (q (w 0xcb2190c3cd08c9 0x8e2103c389040e 0x94612682510512 0x4821b9c6e303e5) (w 0xbc436243778006 0xe6617c85428713 0xf3605e80bf0211 0x88e111822109b9))) (q (q (w 0x101634a84bd0c41 0x802221c1270221 0x31422d447b8d2a 0xb0c03e862088b7) (w 0x128625c8695097a 0x134c265844108f5 0x59c18f80c7064e 0x128e028848c88f7)) (q (w 0xa4621182910849 0xd5e16e835707f9 0x39607280c908c1 0x15620f4c1e90a4d) (w 0x73a0a3c18b028e 0xf741bb44618716 0xe741cd826e86ef 0x9be0e1841d0836))))))))) (q (q (q (q (q (q (q (q (w 0xe8c01a8461078d 0x65c2e0446185d6 0x1a340ad810c8997 0xeb61d6876082b7) (w 0x149e2c6805d0d19 0x1dc229cc5a10b1d 0x156615e85750672 0x56e02e839102b5)) (q (w 0xeb2032c0650681 0xe460dc81bb039e 0x108a1d6c1930a49 0xa6c18e458f8762) (w 0x163e148858e8b7f 0xb422e1c0c302e5 0xb543af45c9862e 0x81e1a982068bb7))) (q (q (w 0x10ca1a9c2d50b2d 0x49423b443383da 0x11862188460824b 0x56a23bc01b0a71) (w 0xc3c263415b86a2 0x5060c881408a73 0x88a2cbc1910b55 0x1c0b7422383d6)) (q (w 0x5be0638200800f 0x15da100c19108b5 0x6440b7445b8322 0xae60fd82b882df) (w 0x90414e804f09b9 0x47c2234577847e 0x16d41d1833e8b57 0x11fc1ed45ed817e)))) (q (q (q (w 0xa460e9829087b7 0x159a018c0310575 0x314073464787ce 0x6a40d7844481cf) (w 0x5a60b481748c97 0x12f416386e90cf1 0xfc16346598972 0xb0201fc08b030e)) (q (w 0x8120f5c1eb03da 0x1f404f41ed8936 0xfec14f8754813f 0x31c06180048d07) (w 0x1a360bf801502ce 0xc44349c2af0585 0xdf422980728623 0xe0c2fa44538412))) (q (q (w 0x55414e83c30782 0x21c2344155895e 0xa40b94087887a 0xac42c9438388a6) (w 0xc7417487168b27 0x35c35945f584d2 0x22c2f746a7838e 0x1ac606383268bdf)) (q (w 0x83e284820f02f5 0x10fa35ac5a10319 0x192e325806900da 0x3ca35bc16709ad) (w 0xaaa079c1b903ba 0x1aee11181dd80da 0x5ae0bd816b08e5 0x5ba0bdc6ef0f25))))) (q (q (q (q (w 0x10ec26c852100da 0x59c243848908fe 0x714233416f8322 0x119e1f2856a8877) (w 0x11ce0c984ef0f25 0x17320bdc08902f5 0x140c27b84510972 0x76a243c19507f2)) (q (w 0x9c208bc113022e 0x14820edc1bb039e 0x134c220844f0dda 0x59c063847b0dbe) (w 0x7d4283427181ba 0x109e213828688f7 0xa02244c4bb0acd 0x1b6c140c44101ba))) (q (q (w 0x125437d44d3818e 0x1134350449588a6 0x112e0e480890896 0x114a07dc0fb0dbd) (w 0xf44250444d8b26 0xc5422543d18dc2 0x11a404080868897 0x135c0b585088103)) (q (w 0x13843264087818e 0x7560ea865682d7 0x11a605f81e70b19 0x79a250c2a509e9) (w 0xe0c28e44e181d2 0x4400b84f48707 0x12f40ea44ef8036 0xdbc34f41d58972)))) (q (q (q (w 0x9c102450786da 0x1472284c243047e 0x59c1c145cd80d2 0x13dc25e83d08707) (w 0x7340d243d187e6 0x17e02f8452834b 0xe3a0e6c69904dd 0x10c4340426f8132)) (q (w 0x1ac431d469983a6 0x191414f85068d3f 0x12602481888a0f 0x1072322c05b0cbd) (w 0x62416681bd05fe 0xdc41b786688d43 0x17c606b85f08cd3 0xefa053c0a70341))) (q (q (w 0x6ec20943bf86f6 0xddc25946b18716 0x7ec38a46c387ce 0x8541c983688d93) (w 0xeac119833c86d3 0xe041bd845e8467 0x145c2008518867b 0xc7c2fb83950a26)) (q (w 0x6c42e1438186f6 0x10060f982c88757 0x174a22fc2f9003d 0x189a289c5d506ee) (w 0x2fc1a0451785f2 0xf3228cc595045a 0xe5427843cd82ca 0x454234815b0b52)))))) (q (q (q (q (q (w 0x46c00b80110036 0x2fc1a145c38476 0x4400d86c28bef 0xeec28446e1802e) (w 0xc2c843bb86f6 0x176c3b382ce8dc7 0x98a374c2d50132 0x1022377c3170632)) (q (w 0x10260b3806b00e2 0x3340708723030d 0x161c223845d087a 0xb5c11b40cd8b46) (w 0x5c13182cd0b92 0xbc424842638dde 0x5dc0cd812705e6 0x59c2d18587075a))) (q (q (w 0xeb61fc8503089e 0x166222ec1b3003d 0xd84293449187be 0xbc42d843618476) (w 0x13d22e4c3dd0a4f 0x4400d804b0e02 0xf8425946f5802e 0x4400d85c98b92)) (q (w 0x6c22f4707802e 0x16c4386c0170022 0x6c00884b307ce 0x170c2e74715802e) (w 0x1740f181068e2f 0x2fc05e845b0af2 0x12fc21685268e37 0x140c228871b0392)))) (q (q (q (w 0x1c540c9855b07ee 0x6c00887070bfe 0x163c25f471b802e 0xcbc08c81bd0392) (w 0x5c00d80110ab6 0x1ec33847238e36 0x116c0c2857900fa 0xfe428184510e46)) (q (w 0xad40c9816702e2 0x17fc38a800309ca 0x5c00d80110e0e 0x98c37780aa80f7) (w 0x1f42cc84bf040e 0x61c26981bd0392 0x1144266869508b6 0xfe428184f909ee))) (q (q (w 0x1ec0f384a501ba 0xcbc05f80bd0e36 0x13940c9855b02ce 0x1c1c2ff87150006) (w 0x1ee00b801b0022 0xeb4055c06f0a6d 0x1c1c2ff87150326 0x79e00b801b0022)) (q (w 0x10cc26f8403070d 0x32406580cd087e 0x1b242fc824504d6 0x12ac025831f03f6) (w 0xf340b28355020e 0x15e403f808501be 0x79c22d81850d66 0x161c05f80bd076e))))) (q (q (q (q (w 0x1c542ad81670b46 0x13e4266850308a2 0x140425484f70d2a 0x64c03d84b107f2) (w 0x6c00887070bfe 0xb8426840cb802e 0x7dc0f483310866 0x12c37a850f03fa)) (q (w 0x2f427781070546 0x13e438a85a3017e 0x32c2d485010952 0x614042807f0d66) (w 0x116c2bc855b02ce 0x12c41fc850308a2 0x1c1c2ff819300f6 0x33600b801b0022))) (q (q (w 0xbfc1c9842d0841 0x14e43ab84cf097e 0x37e00b80110036 0x16c4274840f0679) (w 0x3340a784f501be 0x116c0c2807f010a 0x11442ad81670b0e 0x14042628503089e)) (q (w 0x12c41fc84ff09d6 0x1c1c2ff819300f6 0x16a400b801b0022 0x10b42c7407b8196) (w 0x72425f870d0b62 0x156c065807b037a 0x46400b80110036 0x1c5c2bc407b865e)))) (q (q (q (w 0x724187859b01ba 0xfd42ad84f7097a 0x33629385908197 0x13f42ca83e10dc2) (w 0x12ac1c085b081bf 0xf7c1ee84a50b52 0x13b20f3c36106b6 0x6c00b801101be)) (q (w 0x41c0a7867281bf 0x1742e185a90956 0x17f4265846907d6 0x67c0de8563062a) (w 0x124c2da80bf017a 0x13f42ca86c30b62 0x4400d801709da 0x165400184b30476))) (q (q (w 0x37c2ff84ed09fa 0x67e00b801b0022 0x6c0de870b0ac5 0x158a0fbc0170022) (w 0x62403e86f1062a 0xfcc27b84bd03ee 0x1b0c2d8819f0962 0x13f42ca80df0bfe)) (q (w 0x1ec27684930b6a 0x2fc00b80110036 0x1bcc32e855a80f7 0xc27284fd09da) (w 0x5c00883ef0b22 0x164206fc57d0036 0x7de2be83ef05e2 0xfbc06641fd8b62))))))) (q (q (q (q (q (q (w 0x7f603d81fc819b 0x7f4103c3e90af9 0x6c0f3407b80f6 0xc2c2c680170022) (w 0x64c06541e780f6 0x37c2d840cb833e 0x79c2ff80cb040e 0x163400b80110036)) (q (w 0x15f410380cc8197 0x1740ef8106819b 0x2f40de845b0af2 0x134c25540df817e) (w 0x163c23483e5094a 0x1144266869501be 0x1e4c28184f909ee 0x64c38685b1085a))) (q (q (w 0x16341978119019a 0x6c06584bf0926 0x13ca06fc011002e 0x16c41f184ab0b2e) (w 0xf7425285a906ae 0x16b41b0835b085e 0x32c25f849301be 0x5c008801b0b1a)) (q (w 0x1cdc34b825a8197 0x124c065807b0922 0xf3206fc3e10b22 0x1a543b584c906ba) (w 0xc7c0fd823f094e 0x37c2bc83df0956 0x4400d83e10b22 0x32c10c8295002e)))) (q (q (q (w 0xe5c1e040df80f6 0x41c0a781650b52 0x13d20cfc0bf017a 0x67c25281df80a2) (w 0x143c27f804b09d6 0x37c2ff81930f26 0xa5400b80110036 0x124c03d80cb0432)) (q (w 0xf3c2f2404b819a 0x13dc34a84bd066a 0xe7c065821907e6 0x33603d804b0b6a) (w 0x1d3206fc66b0921 0x37c2d884d90a36 0xc2c06685ad07ba 0x86402585b5073e))) (q (q (w 0x1d32025c07b0196 0x13f4272407b8de6 0x12c27840cb8d86 0x37e1798536819b) (w 0x6c3b185c90b59 0x156a0cfc0170022 0x13920f3c19f0612 0x4400d81e705aa)) (q (w 0xfbc2be41fb802e 0x8fc0fc846f0822 0x79c27282c9042a 0x2dc141813903f6) (w 0x13ac16f83c3077a 0x13fc266850b0952 0x17fc1f984f90a02 0x6c255837b07c2))))) (q (q (q (q (w 0x168c2c380170022 0x16c40cf82ff053e 0x67e16a82c88273 0x5c008801b0199) (w 0xf9c1f58138819b 0x4e406f85908273 0x4e60c9848a81bf 0xd0419f81a307f9)) (q (w 0x2fc025859d069e 0x6cc29b40bf8232 0x68e39782248233 0x13b410380ab02f1) (w 0x129425582d70eca 0x14641168351068e 0xf9c2c8804b0b3a 0x37c2c686c309ca))) (q (q (w 0x5c00d80110bfe 0xfac37185188157 0x46427941e7868e 0x16c405e81a702fa) (w 0x4400d80670156 0x132c24040bd802e 0x12ac05e81f70233 0x16740ad84a503ce)) (q (w 0x163408d81150096 0x6c00885ff01be 0x2f605585b1002e 0x166402581e70b39) (w 0x442ff80df0b1a 0x1e520bec0170036 0x12940fb84cb07b6 0x454025859d02b6)))) (q (q (q (w 0x46c00b80110036 0x16c405e817d06f6 0x4400d85ff0156 0x2ae06f858d002e) (w 0x163405582dd017d 0x14fa055c3b701be 0x1db420e84f10726 0x1a8a05ec0ab03e6)) (q (w 0xaf40f982d1061e 0x98412e831a817f 0x13b206fc4150156 0xaf404c86a30392) (w 0x45406f82d0822b 0x100208ac0ab03e6 0x37e05580df05b2 0x12d437c82ff017d))) (q (q (w 0x37c2ff81150156 0xc6c16840bf87d2 0x97420a81f30132 0x13c208dc0ab04c2) (w 0xbfc3b6841d0d4a 0x61406a807d05a2 0x46c27681670d66 0x114425e80bf09e6)) (q (w 0x7cc1fa850309ee 0x37c2ff81150156 0xfcc33680bc8237 0x13b404c82d105fe) (w 0x2fc27984cb0326 0x45406f85ff0236 0x12d205ec0ab03e6 0xec4259876105e2)))))) (q (q (q (q (q (w 0x1a2c16780ef05aa 0x13b40e980990312 0x7cc1db84cb0326 0x2ac12e80bd097e) (w 0x2fe22f84b4817b 0x2f605e84f307d2 0x12ca06fc2ff0ec5 0xf741f084b505e2)) (q (w 0x97405e850d022b 0x2f6055825704c2 0xfdc25082ff0ea9 0x2f608a85ff017a) (w 0x45616880a30591 0x2f605581f3017a 0x1b4c0d880c90a9d 0x56e1f384b48237))) (q (q (w 0x6b40da820308dd 0x2fa0bec2fd05da 0x95c05e86310d86 0x2f6055826104ba) (w 0xffc13d817d0d8d 0x12f427c850b06f6 0x2fe27f84eb09ee 0x5f6048809509c9)) (q (w 0xa320d6c21708e9 0x44e089812d0266 0xc20dac0dd0d81 0xbe42ab40318066) (w 0x18a41f3865503cf 0x7e60d585f083ef 0x14ea0fdc2670409 0xfac10841fd85f2)))) (q (q (q (w 0x81e16b875e8407 0xaea108c2890cc1 0xf9c2e542038406 0x8663878750842f) (w 0xcd2112c5b90b8d 0x52c1a04257842a 0xebc1d9822d068e 0x15602a824884bb)) (q (w 0x8a2124c2550649 0x8a611f82450072 0x63a130c235059d 0x25c16742638136) (w 0xbe03c802e84cf 0x85a135c30308dd 0x49c19541fd83fa 0x85e14a830c824f))) (q (q (w 0xa0e04a80910965 0xb1c16083d501c5 0x1322071c6950972 0x2ac2d440bd817a) (w 0x16ec1bb85bc8513 0xa5617d8546851b 0xb4630a82fb0a85 0x93216cc2db0c89)) (q (w 0x7cc0f880bd0696 0x12a40ef875c85bb 0x16342bc85b70a02 0x17dc390834d042a) (w 0x167400485ed0746 0x4400d84150096 0x160405585a9002e 0x11742d841df83a6))))) (q (q (q (q (w 0x31c22783e70d5a 0xd341fc85790a06 0x242be85ed0326 0x19f402583ef0b3a) (w 0x5c008801b082a 0x73c2c080ab0b52 0xc2ca400983a6 0x260e7800903be)) (q (w 0x9a418e82e70905 0x196c0a1874c8097 0x73e21682908157 0x5f20efc3cd0511) (w 0x644138417d8132 0xa460c886a684e3 0x462079c01701e5 0x7ac040411981f2))) (q (q (w 0x7ae0c8868c8103 0x1022043c47f010d 0x1b6c0e642df8412 0xb8600980bc839b) (w 0x6c42d781290d59 0x13e42858503089e 0x7cc3b284ec8253 0xbf61bb861a85db)) (q (w 0x151a07fc6e501fd 0x66c0c2430385f2 0xd1c33a419d833a 0xddc1f3861c8617) (w 0x9f613e86848637 0x4a60c9812907ed 0xc9615283090985 0x13dc22886950cc5)))) (q (q (q (w 0x37426a432b8a06 0x24604887028663 0x64c356864b0909 0x169c04f82c6866b) (w 0x86c18384b903aa 0xcf60e4866683ab 0x190219fc3ef0d95 0x6de06a80dd036e)) (q (w 0x5320fec1fd0449 0xbc430c422584be 0x114422080fe84bf 0x37410940ff81ae) (w 0xd561f481fc869f 0x101c0b681c10341 0x6861f382fc82db 0xe22130c09704c1))) (q (q (w 0x1f438142fd86ee 0xd6e17c861486af 0xd762a882f90c9d 0x115a112c3170449) (w 0x64c09485fd05ea 0x67409d844286c3 0xaea09dc187030a 0x2f20cec40f08f6)) (q (w 0xb5c05a822d00aa 0xaee179855080ab 0xe0615d83e70c45 0xd721c3c3170599) (w 0xbc4327435d8702 0xe261f781fc8703 0x27604e809b0179 0x150a1cfc34b0a31)))))))) (q (q (q (q (q (q (q (w 0xa140a343ad85e6 0x150c1f3835a828f 0x18521adc3ad0c12 0xac411143af87ce) (w 0xbe41f785448767 0x7f419f81fd05e2 0x104a1e6c1fd07d2 0xd7421a85a10716)) (q (w 0x4400b80ca8717 0x6e41c540cb8036 0x18b20e8c1d10196 0x7440a3431b8636) (w 0x18621c5c35d086a 0xf762a383d585e6 0x13dc10a84b9058e 0xce41e283f700c6))) (q (q (w 0x145412c85350826 0x1f404c80a30142 0x11dc0c681a50152 0xf940f28163058a) (w 0xd2c21a82850996 0xd6c0e883cd0716 0xd2c1d240a186ba 0x18ac25686de8153)) (q (w 0x1c4c063828c834b 0x13340d283e70342 0x132c18d83f509f2 0x2a60dc80a90eee) (w 0x135a0d0c1a10c55 0x18dc2de841707a6 0xddc33c8628834b 0x68403e81a507ce)))) (q (q (q (w 0xf241c9814b0312 0x113c25c84bd098a 0xfd428184f70a02 0x2a41bc87770672) (w 0x69c0e8843506b6 0xd7405081b902ba 0x13841f283cd0996 0xd741ad80a10372)) (q (w 0x19c0ce40a18196 0x151a054c4cd07b6 0x83a065c54506ee 0x15220aec0c708fe) (w 0xbf431b419d85f2 0x7461808692834b 0x22e045821d058d 0x189a003c00700e5))) (q (q (w 0xec16f40738da2 0x60e0b381850306 0x2f2107c0930599 0xddc323421d812e) (w 0x87610e82cc84b3 0x5fc00a81b103f1 0x83e107821c83f3 0x159a10ec1b30a65)) (q (w 0x10411842858896 0x7400c82e08083 0xa361dc852e8463 0x9420f6c47103d9) (w 0xdfc28442518416 0x53c26742c586f6 0xb860de813885bf 0xbf60de85eb0271))))) (q (q (q (q (w 0xc0632483e70c3d 0x159c29583090ead 0xfcc28084c507ce 0x10d4358435b8006) (w 0x9b414e82448717 0xa7604b872884db 0x34a09ec13d0289 0xcfc0fe40d382e2)) (q (w 0x7fc34e82aa828b 0x7f60b3879082e3 0x11120ffc1570af5 0x116404781bf038a) (w 0x1a1a005c00b087e 0xcb2047c071018a 0xf0412180d506d2 0x40c0fa80c106f2))) (q (q (w 0x1c040ff84e90546 0xedc1f8815700a2 0x12a428184410476 0xfec27f84eb0a02) (w 0xddc2b4405181f2 0x17ec02a41038ace 0xb4c2f34055845a 0x7fe337876c82af)) (q (w 0xfdc27b84bd0c09 0xaae32b86088547 0x18a433e842d03c9 0x14ac1928622865b) (w 0x10a219fc5670c32 0x4921b4c42103c2 0x116c13881370332 0x186c198811d02de)))) (q (q (q (w 0x15141c983a906aa 0xd421183e50c3a 0x188c21885910c4e 0xc642b086d104ca) (w 0x1644159867d062e 0x4763148623032a 0x61a09bc3170841 0x1b120ccc1670326)) (q (w 0xbcc065433186ee 0xea63b18632874b 0x61a1dcc7570a59 0x84a1e2c0db010a) (w 0x50e0c9813f0286 0x1ab21e9c1510782 0xf9c30c40b38166 0x151c181863505e6))) (q (q (w 0x14f40d985e087b7 0x14c4192857287bf 0xb021f0c6350c9e 0x88425c86950dba) (w 0x10e2182c305072e 0xc3c0e140398072 0x1acc01d813887c7 0x1c603881708077)) (q (w 0x792093c12b024d 0x6fc25d4117822e 0x12f415486b28257 0x9aa0b8c1c70cca) (w 0xe20e3c04b042e 0xe6122823f0046 0x1b4056816d0009 0x113c0b885250d5a)))))) (q (q (q (q (q (w 0x140c27c84f708a2 0x59c1ff83f70252 0x1d242e940058366 0x4a636886ca815b) (w 0x174a0b6c4110889 0xddc31b41718d7a 0xddc296423f8c52 0xf9c1ee42458a56)) (q (w 0x43e08785c084d7 0x1974154c2f90a65 0xfbe17c853c87d3 0xb7616e839f0179) (w 0x512146c6b90519 0xeb4304435586aa 0xff63a185c4875b 0x1be2200c6910851))) (q (q (w 0xc242b34403860e 0x105e00186288813 0x152a029c0530b81 0xbec299441d85f6) (w 0x1bfc2e840838106 0x13b427e82ec85f7 0x177c17d852285db 0xb3c1b982ff0cf6)) (q (w 0xbb400b8097008e 0x41a176c3530d9a 0x30406385c102ca 0x18f43b186870c9e) (w 0x1d5c28f42fb8c2a 0x6cc262854306e7 0xbec1fa851d0a02 0x194a17dc3cd0326)))) (q (q (q (w 0x19ec17d855305f2 0x11c02282cf05fe 0xd4c36683e707d6 0x294033801705da) (w 0x42c2e04067812e 0x42e35485c0812f 0x7a092c1250891 0xb3c03e819902de)) (q (w 0x9341af85c101ba 0x33427881f103e6 0x19c25580bd05ba 0xaf41e683eb06a6) (w 0x2d416e41f185ae 0x15da0f9c2d7057a 0x66414b81fb057e 0xdf40fc83d30936))) (q (q (w 0x12a406280c703d6 0x17bc27f84eb0a02 0x59c27d850308a2 0x6ac15782b10326) (w 0x9b40d6824083f3 0x114c222804f0056 0x6ac0fc848501fe 0x82415882af0706)) (q (w 0x11442f785010952 0x13ec281844f0756 0xb8a0d6c19302ce 0x5842e041f98112) (w 0x17e014805e83f7 0x12c2120c3e70a25 0xd340ef41fb83f6 0x9b62e081df819a))))) (q (q (q (q (w 0xa5e25a83e70b21 0x77c2ff839f03f5 0x12ac1e686cd019a 0xcc405e843507ca) (w 0x1702066c4b5052e 0xbcc00f41df86be 0xc0200fc15b0966 0x6c066415b8662)) (q (w 0x7ee0c886b6819b 0x15214bc31908f9 0xdbc1d0405585ae 0xa060c88280857f) (w 0xeea0f5c0c503d5 0x82400542dd86fe 0x2a6054815c8017 0x17020afc15f0b81))) (q (q (w 0x5942e040cf819e 0xb8e1a685c082cb 0x170217dc3510b81 0x1642e0405d80ba) (w 0x15e02b85c080b3 0x1702074c0e90b81 0x3c42e040eb81d6 0x3be07785c081e3)) (q (w 0x1702076c0ed0b81 0x41c2e041098212 0x43608685c0820f 0xdaa07bc0f901ed) (w 0x3e41b2430181f2 0x2c40e2804a81f3 0x116c0cc83ab037e 0x12e06e819502ce)))) (q (q (q (w 0xf32058c1650219 0x174126434d832e 0x77c126435185ae 0x74c0a3424d80ba) (w 0x7e22f801e86bf 0xda0c4c0ef0311 0xde0b9808707b2 0x7a043c0d503f1)) (q (w 0x16821b2c05904c6 0x62e04b818b019e 0x9421b5c0ed003d 0x1bda128c00d05b6) (w 0x1a4002437d81de 0xfd40d980bf0a3a 0x112c2b9856f0ae2 0x1c141238570800b))) (q (q (w 0x1bac32c40bf8e16 0xc543b1424781de 0x91e123877286ff 0x64c18a837f0ba2) (w 0xce41234383832e 0x65c1c1855f073f 0xe0e15e84150326 0xe7e15e8415073d)) (q (w 0x204000804f01cd 0xe742d5400188c6 0xca4188807d0d6a 0x70c0b5800102aa) (w 0xedc1448415062a 0xfac2b5404f82fe 0xfcc27c850b0c0e 0x15cc2b3821d0ae6))))))) (q (q (q (q (q (q (w 0x8241cf804f04b2 0x12f425c85030882 0x13fc27584f70172 0x14299404f87e6) (w 0x8241db82590abe 0x1418a8682800b 0x161c18003009e 0xe6c10482f508e9)) (q (w 0x70c05584450e9a 0x1b4c18a84f7097a 0xffc1fb84f90a16 0xc30483e70c2a) (w 0x89c160404f8c22 0x127402782af093e 0x1d3405584470736 0x12e425e86d30386))) (q (q (w 0xfdc27c84f70a16 0x18541ff83150c22 0x1594001860907ce 0x183a002c383000a) (w 0x16002856d06fe 0xc4c30a83e70c11 0x13e001839500f6 0xa1c19d809f017d)) (q (w 0xfcc27b8695097a 0x9642b985650436 0xcbc1db804f062a 0xa8a03dc005072a) (w 0x9642b9855f0326 0x1ee03d8005072a 0x1403d8315009d 0x13e1bd80a8800b)))) (q (q (q (w 0xbfc1e782570595 0x4e40ff841900fa 0x1a5428184510392 0xe541fa84f7097a) (w 0x14e029806680f7 0x12616780770091 0xa2c020824f003d 0x8b424c834704ba)) (q (w 0x13e02787948083 0x2640244081832e 0x27e02c865e8093 0x25604a80ed045d) (w 0x160a055c769059d 0x188435082ff01aa 0x2e61ca8695097a 0x10e006804300cd))) (q (q (w 0x116a006c00d00a5 0x62c069405387fa 0x3bc086809702be 0x2d4020406785f6) (w 0x2fe07783648083 0x98c0c6814901ed 0x3b4058409b8136 0xefc09f844881cf)) (q (w 0xac24240f782a2 0x6ac0f5402b805a 0x113c22886870a4a 0x5a2016c7930a06) (w 0x3b40c741498356 0xe14064832682ab 0x404026815882d3 0xcd403485f10892))))) (q (q (q (q (w 0x148407f81af0352 0x77422081fb018e 0x332026c167089e 0x452066c011002e) (w 0xd7a080c1e5083e 0xd3c09a411583b6 0xa0209ac1970c72 0x62e28184f70d2a)) (q (w 0x15e02b81df01cd 0x74c2f08709090d 0xf6c1848423037a 0xb5402240e78746) (w 0xe8c07382350686 0x18f2022c6270ae6 0x70e31380e787d6 0x10c2f0818b07f1))) (q (q (w 0x19241e6819705aa 0x4dc24b41ff8c4e 0x33606683a30176 0x62c10ec3b50bc1) (w 0x19041e6819707f2 0xfac0ab863d019a 0x33631386490c2a 0x2ac228807d0369)) (q (w 0x1ba416a85030bc2 0x8ec1e6819709f6 0xe8c235422f8c82 0x1554026863c846b) (w 0xf343c9850307d6 0x17840ca86490c02 0x189c066822f046a 0x7142208124819b)))) (q (q (q (w 0x171402984db037e 0xb3c24b821504ca 0x9c406e831f070e 0x6640b7855480a7) (w 0x55c06e805300fa 0x8441e540538ae6 0x28c0eb4125874e 0x2ce0c980b28147)) (q (w 0x66208bc1bb022d 0x7c06a809f00fa 0x55e16a8353020e 0x4c00c801d003d) (w 0x4400b801e8027 0x72422d40118036 0x195432085e10ae6 0x4bc099810e802f))) (q (q (w 0x63c067836a8033 0x7628386108037 0x33e2e980030ba9 0xe603582b70071) (w 0x10e40f480250a81 0x1a1c09d808500fe 0xbcc0f780390a3a 0x5fc00a82e5042e)) (q (w 0x140c22881670326 0x1e4c28084c50952 0x48c33b4039853e 0x6fc0e28110825f) (w 0xec40a585848267 0x73c0a5c27703a6 0x8740ddc17102df 0x18540b785d0839f)))))) (q (q (q (q (q (w 0x15442a6803882df 0x57c06a810883d3 0x6f400483630426 0x64c1f885f307ca) (w 0xbcc0f44109879a 0x73c1d6855d079a 0x7a601c8572839f 0x87c04280e10655)) (q (w 0x38617881ce810b 0x5c408ac1150251 0x73e070826d0862 0xbcc108c40b0aa9) (w 0xbbc10b86890d92 0x794004811f05ca 0x155210fc431076e 0x8be0d381db03fa))) (q (q (w 0x13e4266821f0ab9 0x113c1178501098a 0x87e3c985030326 0xeb2117c2f30a95) (w 0xf340e7822f043e 0x3840b2826d0412 0x75c00d810e81c3 0x38617880e08037)) (q (w 0x4a20e7c4670ae5 0xa3c08041bb8376 0x534004812d0262 0xbfc21281090842) (w 0x1824311842d0ec6 0x8c343410181c2 0x8e0158541004a 0x960dd81010251)))) (q (q (q (w 0xae21885910229 0x10540ed838b0659 0x1a426e41018b22 0x189c1f682e700da) (w 0x21410b82f70202 0x17a430f85450ace 0x14042628503089e 0x174c0c9816507e6)) (q (w 0x182430e80250056 0x1afa012c3cd01c2 0x1a6012802b8006 0x38c13482af0119) (w 0x102410b82ab02f6 0x86c2f4861f0ace 0x140426284b90c12 0x187430c83f309ee))) (q (q (w 0x961e6802500d2 0x41a034c2990619 0x7640a780c101aa 0xdbc2c4863b0dbe) (w 0xf94094406d86da 0x121403f813a810b 0x86423c843d0a3a 0x1c418f8253095e)) (q (w 0x14cc2a482e500d2 0x12dc281844f08a2 0x64c27b869509f2 0x140426282ef02ce) (w 0x4a420682f307e6 0x13ac27b869500da 0x1334012805d09fe 0xd740b883f309f2))))) (q (q (q (q (w 0x1b61178085002a 0x3a41d882770251 0xb5c2c2809900ee 0x1b603681d3004a) (w 0x1b417883a50d95 0x173421e406d879a 0xba423784af0352 0x3242b3806905ee)) (q (w 0x8642a281dd066a 0x113c34a84c504fe 0x140c27b850108a2 0x187c0c9816707ea) (w 0x186c18f835d0bd2 0x1c6036861d010a 0x1de17f84c70a55 0x7441d94085840e))) (q (q (w 0x1f417b82c70586 0x145c06c870305fe 0x12e426280850c32 0x187c1f984f70a02) (w 0x25400f80210a8a 0xd7403885d30122 0xf34036861d004a 0x1214355818680db)) (q (w 0x43c08680c101aa 0x59c0c9805d05ae 0x113c228816503be 0x940b887930a06) (w 0x20c198407180da 0x1e4c27b84b907b6 0x1c41ed8377015a 0x24404c801a8107)))) (q (q (q (w 0x5940ef801b80ba 0x28c12640858022 0x24408787270262 0x59402b81df00ba) (w 0xa9c042808d8472 0xd7c012805703be 0x1b40b284310022 0x102404340838106)) (q (w 0x21602e810d0ace 0x1c430c879309ee 0x1b40b2802503be 0x1c604185d30326) (w 0x15c1af801b0119 0x594153801100e2 0x1b4218802503be 0x8340f9401b879a))) (w 0x8b417d805d06a2 0x8c2012c30b01e2 0xb5c3a9829704e6 0x1b611682fb00ba))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4427163477369781419993341957112746164537860127),(1,8120885333),(2,7379269653164534194229),(3,3457015723696180486357195690514553264350076932),(4,140200551743609),(5,2150148362716445149295238034014212),(6,972895731307307048),(7,117659959222405),(8,163),(9,14631420108),(10,1491011),(11,767599600444676240517840150569),(12,1067480666646577192),(13,1148544363044741160),(14,202326247276651),(15,9798992004),(17,812181757523940799511748059141),(18,1040457422434017320),(21,14362288213),(22,170161290184056315065168550072900196139026),(23,118761551110277),(24,118761551339653),(26,1148557009375518910),(27,312067688608912716377454709641777287756617318670868516),(28,2515318406498379691298989550247967),(29,93696215411453565665189895),(31,846844682090599971607034609671),(32,76775645023141755679858889),(33,972895731307700359),(34,42540468503560865212347188616333262889),(35,122060287959175),(36,8486475169636829085879),(37,32156493056034284135532367116196124164893656293407),(38,589389166352394014996270245972915622584349),(39,4381527874628892867554999714357289),(40,69215467793950251789131793),(41,1563334040203131341973639703014705162515074119278929551401),(42,8855477605105967636676),(43,1085478023396909096),(44,9195003944),(46,13490004008),(47,3099219652964123844614),(48,141299526451350),(49,574473094970082798742581878982),(50,9372026980913873535142),(51,571997214337979086298971283496),(52,193521630437407),(54,9408920468510463303720),(57,16913170516),(59,1585389678608916564),(61,35893516918730857831501933853503037471),(64,534854476883409773871459901481),(66,68626101326371660799280040219119116328),(69,12617996332615961337863),(71,4464494902046164852741),(72,17114259603),(74,140200014569512),(75,1044926384022028328),(77,8486470648441458442281),(78,1080982120351064196),(79,972894627567804456),(80,9372085500763611988040),(83,1032478867289171909012273487901),(84,8458299659199629918006480000688169),(85,8486475169636828758150),(88,1085495064686297128),(89,544968543952085028),(90,127008023060627),(91,14021128846212858257453),(92,1022603762376907489940922572903),(93,9408924972109419585698),(94,131951194325124),(95,8523364136588206456872),(101,139102583947292),(102,348491517981170602983807997198339851059241),(103,963886880704634934),(104,11363446580124630523949),(105,1026915284114505781),(111,122603667595337),(114,17614340000011127101951973209923690502),(115,138552760303716),(116,100617059360808),(117,127005338427432),(118,100616522227752),(119,127005875298344),(121,1139514621855711367),(122,15503646895),(123,7464659632430172943147501070180393),(124,9150666052579048063017),(125,886472666585048120431806390313),(127,130868286256345334082248740),(129,139102583947294),(130,89462761406485872389701668),(133,1085478022256066600),(135,1044931881580167208),(136,37480611392548597035008028),(137,77380624486820780614983845),(139,9445877019145078702253),(140,37783396483985286678093865),(141,940927521757194316084163289133),(142,4361243003350225510317978775117865),(144,16643981397),(146,633902378027490730761478856880),(147,1603336997245001773),(148,2064596),(149,93694961019345754533568543),(151,1657386790648520749),(153,307041168601558598952308432924),(154,42374274384795252355318428279262060585),(155,1153061708313092311),(156,11437526295343385714710),(158,70621525095416336825116922681294708774),(160,886396201694690895436865437737),(161,544996581498593327),(162,16912449588),(163,9445818459706076135607),(164,11363757331797856657428),(165,77078356133924275756843191),(166,9445881515601102094542),(170,100615381377064),(171,421985862304939464351279779324386005655592),(172,33853833920188962826453008),(173,8322375767),(174,1032507282617034211193044508713),(175,11879686184),(176,633901769136772302177871241257),(178,16174686248),(180,13134644785966536368173),(181,210023767433310),(182,1000370404307623117354906796076),(183,631421964071191475734798991414),(184,14228570166),(188,4464566959640202780692),(189,36573474423080044110192671),(190,100615448461398),(193,6287759928510736232138759754465301),(196,1040435979809374248),(197,113945169672348716788785193),(204,11437526291494960676886),(206,15301845092),(207,122060220833990),(208,139103523487844),(209,2150158273188931589491075288940550),(210,139652339056725),(214,1393961290351249271869179787538116998861234204),(218,93695551301644764466978838),(219,631425591254541697852643811367),(220,139100905914530),(225,138546787418196),(227,58488567378203015479165704517605228575),(229,13208364209364596613161),(230,63477857651019558785384092990754291743),(231,8322318366),(232,188022595969046),(234,15237834833441799725129),(237,1148557009375174818),(239,132506789158952),(243,17046683773),(244,5111474265824139206074367845261365),(245,51509734987502575441508606129801043986),(246,2150183033198864486649485104529412),(247,1837526927788326978),(248,64987622022560019160965175),(249,8523364146483743998084),(251,17046683732),(252,124825059254940277282226207),(253,11363649245956488470569),(254,93090424327065744735379485),(255,5111699575142935409869115101970473),(256,421971238626495623837783361260723659489286),(257,7969952818726765232260),(258,11953940565911115702276),(259,122060220735671),(260,67),(263,1080985970856878212),(264,8322318364),(265,4464391319804625461286),(267,193519348686879),(270,1148556457873997878),(273,262474421489161483201370275844),(274,9445881515601102069975),(275,12027736546106405347334),(276,812187196989031197201966637124),(279,15435874389),(281,1148545463832207567),(283,1035941177416278150),(286,1148550412103983266),(287,1144053407936053374),(288,139102583701558),(290,139102583947280),(291,69822218163099491973652520),(292,17047478477),(293,911212729131205129373596573702),(296,70126184003809830262341765),(301,107598198429891477224464425),(303,117661972275286),(304,127008090284167),(307,118761685827719),(308,23623090253),(309,16980295766),(311,127008023060663),(313,8560262140434176327816),(314,9445818464106941358256),(316,1657386792527716423),(317,13909417055807471452239),(318,1720444885033148487),(321,954863736451006548),(322,7821991492239919349815),(323,15237506057473788264470),(326,16107765841),(328,11437553313092724973609),(330,117656133484629),(334,1040449725718405255),(340,1024030),(345,1148550411030200482),(348,12544240880419607224340),(349,16107044949),(351,277332120254960645426268094510),(354,6653432572926306143529197363601478),(360,138551887568968),(364,117111478468741),(366,6653432572926306143529196893814833),(367,1657421977235603529),(368,11437841579752894668822),(369,132506789404712),(373,1148550411634221218),(374,7969961830869527199798),(381,128108608430120),(382,767589927709886201130545242165),(384,9150666052578913615913),(385,14362320982),(386,1860048775423909967),(397,139103657705574),(400,61146779970955291758093282631647019012),(402,544997683157524497),(408,8322211925),(409,11363757331797856657444),(410,51177732271744540592822693277680771078),(412,17047404639),(414,945879886450947027661186392086),(415,1080981572541161556),(418,631425591254555267487008948396),(420,2064400),(422,8120639529),(424,8560257634635324358696),(425,118211795378312),(426,1015860),(427,17114259479),(428,14429905062),(429,139096341798985),(430,1966192),(431,9445881516150857629879),(432,21104030033899525450825997396321165365),(435,9150634525732254580777),(436,17114710238),(441,193520355319836),(442,16644022392),(443,16979255381),(446,140203236188200),(448,138554572144725),(452,1744948),(455,127008023060630),(456,1148557008704086178),(460,13422796872),(466,139102583947349),(468,8855400992227604480073),(469,93091900048575593386975273),(470,14228717640),(471,117111411146824),(474,17114521783),(476,1585384722887524425),(482,93693817303195486557298695),(484,106394917944551474583699550),(486,52),(488,55313042265361691200700503),(490,117661971955741),(493,1753174),(494,14363033686),(495,1135007165749575733),(496,1135039061855010937),(497,210015244214303),(500,210015244754999),(503,12214837302),(512,77077507502615598076510342),(513,572025880273674302),(514,124828343059151210662387806),(516,116554608599124),(520,1711436585125765173),(523,1144030862041358423),(526,126452226637909),(531,8377269068684285226894576910385174),(533,14610298740171107565634),(539,23624147024),(541,17614339905927684190041041413173665798),(542,1787965337157812228),(544,3547433),(545,37480611392548597034950684),(546,1819512527466643500),(547,1783483730447679532),(548,89464237146016167670128678),(549,572004985190408223),(550,6936816843473492813817582807203844),(551,3547445),(552,3547447),(554,3252501),(557,11437445230550093045801),(560,9408979020804318355618),(561,3252519),(562,252559716987521837668862312452),(566,16912130078),(567,262470492037476332793191841836),(569,4464503913093844607007),(570,14942340130748496445506),(572,15089819494550180372486),(574,1040453574210543817),(576,37783101282014371540017193),(578,11363739315200122454036),(580,767586900635487151066496557109),(582,1477242805084012552),(583,3252549),(586,27039163081117694591207198538888223282490434011142),(590,3252551),(593,12101573059248231096337),(596,3514697),(599,14610298737421724516418),(603,3416405),(604,3383639),(605,93694961032856553415680031),(606,3383679),(610,3514721),(611,193521630560273),(614,3416421),(615,1657386792661884976),(617,8783169831047500055721520677691433),(625,1477242805084012612),(629,3481969),(642,881506399244252696448139075604),(645,3416445),(648,93696437038111870624899103),(650,574469467639091002962252726404),(654,544968543952085012),(656,93091014604860055328464916),(666,14295834757),(668,1585336895406333969),(684,12618716929997757128759),(686,696350),(703,122060220735638),(706,118210252169382),(709,130857454854183),(713,1540282755446136851),(717,113945944395045975534002214),(719,1603336999258267693),(722,17046683733),(729,55313042283380487756636233),(735,193520355368977),(743,1720444884026318879),(749,122060220833975),(757,122060287959063),(759,93694961005834405560000519),(760,2150098843603716459575852614696964),(761,140204712902846),(762,119696643127109422267514909),(769,208924121587772),(770,1720444885033402455),(786,16979525716),(805,262463237855265752723526688774),(814,1720444885032951839),(820,544994385696587814),(821,1612349146651205702),(829,7933005284632488460420),(831,122060220833942),(832,1153061708514517182),(835,544965795038658580),(836,307042983687519092713074475052),(839,140754468438125),(842,3383655),(844,140203907670199),(845,17248477334),(847,107602810147447198309589033),(854,11363464596172743024676),(855,11990861078954968186946),(857,11437260579666835972134),(861,28135088598328521798953154800358904207786746552338),(862,12214509622),(863,14362001493),(869,16913170556),(870,249),(871,14228103252),(873,14020088513050473570349),(874,954810955395948567),(875,118761551200325),(876,999917329072070806),(877,195720251220004),(883,12282331286),(884,8486470664937690030214),(886,10920724715757725982725),(888,4464575988282216226838),(893,10920724719606218006533),(894,8855473099851636269140),(897,17114259606),(900,1135007169977704471),(904,1612345298225864751),(908,195719848370212),(910,141295700902000),(911,1071984270166909129),(920,1040453574143320214),(925,1040453574143418569),(927,139652204585044),(928,1153061708514517214),(930,13577366650332836921392),(933,574473094970082794893887996036),(935,1144046262788169902),(939,193520355319825),(944,140204713033918),(956,572023680713433119),(969,206716306645045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5c40e980ef0b09 0xe4c16f40718036 0x10b41c8876103ca 0x1fc15c856a8107) (w 0xc82043c06b055a 0x5fc00a8023053e 0x14042548503089e 0x21c3c984ff09d6)) (q (w 0xf94109803b0272 0x64c1978083037a 0x13e425b850308a2 0x20e3c984ff09d6) (w 0x13fc275801d03d1 0x6c03880830f26 0x17ca038c2bb0022 0x1c41d6408381be))) (q (q (w 0x1c600d806d05e2 0xbc403883310d7d 0x4dc119801280e3 0x9d401583a30862) (w 0x59417183a30862 0xae1e6801b00e2 0x84c01d84630495 0x6f417b82e9095e)) (q (w 0x159c14f808300d2 0x187c197806d0c12 0x64c2a286230bd2 0x1404262850308a2) (w 0x174c3c984ff09d6 0x1b6015801b06fa 0x2415284370be5 0xbec042815f0a56)))) (q (q (q (w 0x1b430c835b0c12 0x1e4c27b8501098a 0x6c1be85d30326 0x11ba036c02b0c46) (w 0x1d1408d841102a6 0x1274114820506f6 0xbd417384af091e 0x13e4285819300d2)) (q (w 0xa7c27f84eb098a 0x113c28084a90046 0x4a2038c7930a06 0x164c232406d80da) (w 0xc240fc81c50116 0x131a041c4b90976 0x118403940858612 0x6c03682e30022))) (q (q (w 0x1092015c3cd0056 0x140c228845b037a 0x1ce0de85f280db 0xc64179814b0a79) (w 0x4d2045c073010f 0x10b40b783e502c2 0x21c045802b081a 0xa2c16b8062810f)) (q (w 0x108407c82550456 0xac1f883e5029a 0x52c291408b885a 0x22c17f8319098e) (w 0xfec28084c5010e 0x68a043c02b032e 0x14cc01c806905ca 0x9940e5803d05e6))))) (q (q (q (q (w 0xc643b080130726 0x6d40368669037a 0x114420680dd08b6 0x131427b86950a06) (w 0x65c1fd82090a02 0xddc135842d044a 0xddc1358087045e 0x14c201cc35d0056)) (q (w 0x96c178863d00a2 0x65c1fd84f9099a 0xf601c82d10056 0xf601e820702e1) (w 0x14626382f30a3d 0x1404262803d05fe 0xf6015819707f6 0xe401e82950d95))) (q (q (w 0x1074320403d8006 0xf601c803d00db 0x11bc23c80c30d0d 0x1a417782e503de) (w 0x116c33481bf038a 0x82428084c501ba 0xfec2818451078a 0xe40368167032e)) (q (w 0x11b201ec03d0056 0xe41c0803d0072 0xf62f581b48073 0x1522034c3b50d79) (w 0xac1f2842d02c2 0x1f4039813880db 0xe403685430e62 0x65c1fd850308a2)))) (q (q (q (w 0xbcc2aa80690056 0x71409e403985e2 0x13fc06b814302a2 0x65c1fd850308a2) (w 0x1314028406982ce 0xac0cb83fb0a02 0xe61ae803905fe 0xa52028c00304d6)) (q (w 0xe402886cb0006 0xbd40e34039879a 0xe41da85d280a3 0x59c07f833480db) (w 0x6541fa8503089e 0x31c1f2861a80e7 0x11441e2854500e6 0xf340b383f50a06))) (q (q (w 0x1b40ca85e90c3e 0x21e01c85670056 0x182402580710a55 0x140426285e90c3e) (w 0xfd42818451089e 0x1872025c623032a 0x1dc16b803d08fa 0x114431382bd0096)) (q (w 0xfd428084c50a06 0xac0ca8623010e 0xf601c83cd00da 0x2c06286ed0909) (w 0x116c0da80dd00fe 0x6541e2844f0882 0x152005c45102ce 0xf42b3404b83ea)))))) (q (q (q (q (q (w 0xbd4111403d8072 0xb0c16380210562 0x187c03e828303a2 0xf401c833e8043) (w 0x89c20782788073 0x7ac0d6849d0166 0x5ec2c982c3088e 0x1a409582f9036a)) (q (w 0x13dc25c80890612 0x11442f784ff09d6 0xfdc281844f0756 0x14f201ec167032e) (w 0xd417981db028e 0xedc20a871d0022 0xcc41ed821d0072 0x15617881bd006b))) (q (q (w 0x18ea034c06b0be1 0x842035c64907ca 0xfdc281844f03fa 0x4ca036c02b032a) (w 0x1ac03681cf05e6 0x66c36d806880d7 0x7ec06381790892 0x11040bf801500d6)) (q (w 0x13e42668503089e 0x154047819507ee 0xadc09340698056 0x1a1c059806f0422) (w 0x13e426680690186 0x154015819507ee 0xd202ac2f106aa 0xe4c214406985e2)))) (q (q (q (w 0x116c340822e80db 0xedc20a871d0056 0x140c22883550072 0x1a4178806f87e6) (w 0x74c29e406980aa 0x74c2f0407185e6 0x21e038806880ef 0x4d40b0857f0c1d)) (q (w 0x105438e864107ca 0xac22d8039076e 0x140c228813900fa 0x105438e874107e6) (w 0x22e1e68039076e 0x2411e838d0791 0xfcc28084c50022 0xe41db84150e3a))) (q (q (w 0xc6418b841f0026 0xbc4004c08b05fe 0xf6c043806900aa 0x1c401a40558006) (w 0x1ba034c2f1006b 0x2600183db0012 0x18fa037c1670755 0xdb41b7863b01f6)) (q (w 0x154068806a80e3 0x6541fb8503089e 0xf5c0a2806b8056 0x6dc2118393066e) (w 0x1a5419183e50c82 0xac0ca83f709ee 0xe41db84150e3a 0x21e0348009037a))))) (q (q (q (q (w 0xbcc2b681230265 0x59c035818b03f6 0xfdc281844f00aa 0xd540158069032a) (w 0x154004808700e2 0x13dc34a84f9099a 0xac034819507ee 0x6f4340405585e2)) (q (w 0xedc20a871d0012 0xbc401a803900aa 0xd606380368013 0x13dc25c80210e05) (w 0x189c015834d07f6 0x24008803903b6 0xe4218835f0812 0x241da86190c3a))) (q (q (w 0xf3400585668043 0x47c15e85030c3e 0x240158415023a 0xd341fd8039076e) (w 0x1b540da40378056 0x1144004834d079a 0xdc30c802b0a06 0x18741fd80210ba6)) (q (w 0x86004802b069a 0xde01c84310e81 0x182402ac7570a55 0xbfc18c80130176) (w 0x10c41d181370022 0x1e4c28084c5006e 0xf3401c80210ba6 0x122201bc3b50012)))) (q (q (q (w 0x140c2288423037a 0xd3421883cd0f26 0xe401083a30056 0x174c00480370c32) (w 0xe401086990012 0x67c02384008013 0xf9c004402185aa 0xde17e84248057)) (q (w 0x19ea01cc2d50091 0x17416c82cf06a6 0x8da024c2d30132 0x2416a819f001a) (w 0x67c147836880d3 0x2f2034c00900d2 0x11c04980090a6a 0x1a400486d905a6))) (q (q (w 0x1ae1f785e080d3 0x55c0de81e30849 0x140c22880310272 0x9841f3806b0f26) (w 0x83c02c82cd00fa 0x176c00482d500d2 0xda018c3cd0012 0xfd4281845105aa)) (q (w 0x242f080378326 0xc41f3843107de 0x10c400480370012 0x162c0cc40318062) (w 0x2416a82cd00fa 0x240188388806f 0x148a018c0090bb6 0x4e42ee85d10946))))))) (q (q (q (q (q (q (w 0x1f410a8021037a 0x12a42818451059a 0x65c16a83f50a02 0x14d4004819f0062) (w 0xb340238093003e 0x138a010c00905aa 0xfe428084a90dae 0x1a60cb86150c9e)) (q (w 0x65c2ee804f0bad 0x133c07e848c809f 0x142038c0810c1a 0x1c43098571037e) (w 0x1bc00e80d70726 0x13ac09c8199006e 0x114422784a9098a 0xfd4281850109fe))) (q (q (w 0x540cb8069009e 0x1f40cf821507ce 0x1e41f58301059a 0xc41f882d5041e) (w 0x176c00480210e76 0xd9c09240158012 0xacc0b18741046e 0x67c02383eb0862)) (q (w 0xc400483f105aa 0x175a010c011002a 0x6f409c85d90cd6 0x10c421084250726) (w 0x140c27b84510d2a 0xb2403e821507ea 0xb4c39d83eb0db2 0x5401881970042)))) (q (q (q (w 0xf3400485db0012 0x8603c801e802b 0x1314018c7570a61 0xf9c2f087930a02) (w 0xde00a82ff0012 0xe604c81890071 0xdc0bf802b00ee 0xae1aa823b0012)) (q (w 0x10341a4403787de 0x131417f80478eae 0xac00a83f70a02 0xe2015c0370326) (w 0xac11d800903a6 0xde04e818c8057 0xae01583890011 0x5417f828d0639))) (q (q (w 0xfec28084c50476 0x241c4802b032e 0x70c0ff86408073 0xad438e80cd008a) (w 0x105400483e7076e 0x11a01cc02b0072 0x65c1fd8501098a 0xe400a82ff0056)) (q (w 0x7c2015c0090712 0x12402e85e10a6a 0xac00483e70c2a 0xac1cc40398022) (w 0x11e29a801e808b 0x34022805d06a6 0xe601c800905aa 0xb5413080b5008d))))) (q (q (q (q (w 0x26416c8036809f 0xfd40c585e100ee 0xe40cb804f0c82 0x18541f5863d0c92) (w 0xde00483e70056 0xed432080530bc1 0x18f401b83b70176 0x65c015861507d6)) (q (w 0x4c16a83e70072 0x2400a8319062e 0x4640ce402b8022 0x152201bc00907d6) (w 0xfac01b81b30102 0xde00482d506ba 0x18e42eb806f0015 0x113c0ae86030ad6))) (q (q (w 0xfd427c850b0a06 0x5042a5404f832e 0x6cc0d583df0a92 0x13dc34a804f0362) (w 0xfac05d83b507ea 0xaf40158037008a 0xb541f38039032e 0x5418c83170026)) (q (w 0x241c480110012 0x562d286288027 0x110c28e402b8026 0x4c2d240378d0e) (w 0xe4187855c8073 0xbcc150851e8073 0x14042628039063a 0x4c39f403987e6)))) (q (q (q (w 0xfcc28084c500aa 0x14ca01cc3ad0072 0x48431240458cba 0x13e36683750ca6) (w 0x1452028c0110371 0x4417540538022 0x19e008806680ab 0x1482008c0110091)) (q (w 0x12a024c1670322 0xbc052404b8526 0xbec07a8064805f 0x3c04f406581de) (w 0x1aba007c11701a6 0xf0c1e082c5072e 0xd1400c83c680d3 0x6621881650746))) (q (q (w 0x104a038c0ef031d 0x4bc08840798d36 0x21e26085388103 0x554010c0750041) (w 0x192c0bb4075814a 0x112c2f0408b82e6 0x9ec23a408d8ae6 0xdec22282f505ce)) (q (w 0x13a049c3ff0356 0xc6c320409d8072 0x28e1f38554813f 0x86c02784270de1) (w 0xb7405b816c815b 0x1a40f6848f0e22 0x90c01384af08ea 0x175400985e2804f)))))) (q (q (q (q (q (w 0x1954009863480d3 0xdb41b8869e816f 0x2f61b786048177 0x3062b480130ae9) (w 0x17a062c2410bc1 0x70419981850076 0x326027819302ce 0x174a066c0a10ba9)) (q (w 0x56c31740d18142 0x155c009854681a7 0x120407b809281af 0x13fc27585030882) (w 0xffc27c850b0da6 0x110438c80348127 0x13e42668503089e 0x31c1fb84f70972))) (q (q (w 0x82c0f940d9809e 0x174116829d06a2 0x2fc05240df85f6 0x17c0ba40bf8132) (w 0xbe405b405f82e6 0x35c02780e187ce 0x20c2b940e3809e 0x5cc0ba80290107)) (q (w 0x13dc0b381930412 0x1e4c281844f08a2 0x3c630a804f065e 0x64c10480230105) (w 0x140c227845109ee 0x13c3c985010952 0x79438482e08047 0x8c327871d00aa)))) (q (q (q (w 0x11440bf80f1034e 0x13c19787930a06 0x38c1f386150caa 0x115423180068047) (w 0x114401f844c800f 0x5cc01484f70972 0x113c0c9816702ea 0x15602787930a06)) (q (w 0x1c02a82f50855 0x5cc0ba86030052 0x11440b381930412 0x13e42858503089e) (w 0x1e02782f90f26 0x22425d843b0331 0x1e4c28184510326 0xc241b94029809e))) (q (q (w 0xfc01440558a66 0x11440b381930612 0x1e4c27b84b90a06 0xbe4014c533009e) (w 0xf9c00381ab0362 0x8c19782b501c6 0x8e01182f90a9a 0xa200cc01903ed)) (q (w 0x1c0d881ab0a9a 0x1e1f382b505f2 0xbec003801907c1 0xf9c01183eb00ba) (w 0xcbc02780e3057a 0xdf42ab4019856a 0x8e00c82f90a7a 0x8c32a837d0bc1))))) (q (q (q (q (w 0xaa200cc01907ce 0x8e02781930896 0x640bf8193011a 0x14f2014c04f07ce) (w 0x64183804f048e 0x178201fc2f90052 0xc1c014803f048e 0xa6027801907ce)) (q (w 0x1e4c27b84bd0089 0xfe17c8019009e 0x4fc15f40458146 0xbdc0e485cf0d66) (w 0xf9c30a8573042e 0x114425e84c505d2 0x1e4c28184f70a02 0xedc02781930412))) (q (q (w 0xcbc00c803f008a 0x193c3bc8572808b 0x1141d783e7009e 0x43a022c03f0032) (w 0x3e0b28435001e 0xec2cd839d01c9 0x7242e783e3039a 0x133425e85690672)) (q (w 0x140c27c84f708a2 0x18d4007835d07ea 0x17417d862b0c5e 0x11416d83eb01be) (w 0x8240bf8193007e 0x13c00c8415065e 0xa4181400f8052 0x8405f83ee8077)))) (q (q (q (w 0x3c01d82d5001a 0x2c402c817c8077 0x3bc01482e300e2 0x175430583390752) (w 0x3c0278019082a 0xf9c2f040198052 0xb540068021017e 0x66007803b0032)) (q (w 0x37c02e80670ba9 0xa4007801907d6 0x240d28628801f 0xfa200cc00f009e) (w 0x1e4c014c4f7097a 0xa1201dc019009e 0x3c00c81930662 0x3c1ea804f0076))) (q (q (w 0x3c01d86cb0196 0x5943a7871e8077 0xcc04b810f01d6 0x9cc03183510e96) (w 0x9402e82fb045a 0x2401d803905ae 0x192012c04f001e 0x16414140338162)) (q (w 0x188c17180710162 0x13c2e980ef000a 0xc00c8025001e 0x3bc0194005809e) (w 0x174027800f0012 0x33c027401985f6 0x9400780050032 0x5c2002c00f07ba)))))))) (q (q (q (q (q (q (q (w 0x94002803904de 0x5ea002c04f001e 0x1902007c04f0612 0x1e1f38005000e) (w 0x8840b482f508dd 0x133425c81d1037e 0x224239800f038a 0x153427c84f7063e)) (q (w 0xbe41fb85490a66 0x6602781930412 0x164c17482690d75 0x3c22784b9098a) (w 0x140c27b85010612 0x34c07385730aaa 0xf9c00380190f26 0xfac0b3804f0326))) (q (q (w 0x84052400787b6 0x9440298074801f 0x9a00cc05d05b6 0xa7c18284e305ea) (w 0x1c1f7402585ce 0xce17c854a804f 0x1c0c03e80ad0731 0x140e984310066)) (q (w 0x79c02783f309ee 0x14019403b804e 0xa1c17f806c8067 0xfcc27b821b0de2) (w 0x214294403f809e 0x1f401f85650c26 0x13c1f98501098a 0xce381803303a6)))) (q (q (q (w 0x185c328821b0049 0xec00e80330c86 0x142c34a84a909d6 0x13dc28084ff099a) (w 0x1410483f309f2 0x960278027056a 0x185403b8357007d 0x9404f80c50caa)) (q (w 0x961f38007000a 0x79c04a8091008d 0x9e003802507de 0x31400c81df07c1) (w 0x13c1f38025004e 0x661ed8007000a 0x9600c802307dd 0x140c22885110ae5))) (q (q (w 0x94062819307ea 0x9602783e70032 0x140426282f900a9 0x14307804f07e6) (w 0x9c2d98398804f 0x14c0074027809e 0x3e0ef805704a2 0xbe42a583d106ba)) (q (w 0xc1c01382db00ba 0x9400c804f000a 0xb6c02e800e804f 0x13dc32781d50c2a) (w 0x27c18383f307a2 0x141f38025004e 0xc0c007c019009e 0x131419c83b8804b))))) (q (q (q (q (w 0x105430583f30a02 0x9e027800f0032 0x3cc1de80610d1d 0x101401084e701da) (w 0xce1528395014a 0x14b4019853502f9 0xb6c02e80cd0672 0x1c06280270476)) (q (w 0x3c31680250c6a 0x140278019082a 0x13dc25c8558800f 0x6c31485e30f26) (w 0x3e0278005000e 0x1c0278023019d 0x112c0814019801e 0x6436580c50326))) (q (q (w 0x3e003804f001e 0x14003801b082d 0x1c3674019809e 0x13da011c04f0006) (w 0xf4405083f303aa 0x8c365809f060e 0x1c00d800f0032 0x97c007c04f000a)) (q (w 0x40c3654019800e 0x1b2c1d286188037 0x1e003800f0032 0x1acc1ae80d50215) (w 0x140c22881c900f6 0xb5c027819307ea 0x159a007c05d000e 0x14cc1f3801985e6)))) (q (q (q (w 0x1872007c00f0ae6 0x19041f38023845e 0x2aa007c005001e 0x140e4818500fa) (w 0xb5400681670326 0x9602780070072 0x94013c3e70ae5 0x140c228800f0072)) (q (w 0x13c0c9800707ea 0x3c01483f6801f 0x1a007c04f0326 0x35c070804f0056) (w 0x13c003800f057a 0x961f385d2801f 0x1ac007853d05e6 0x784089400f801e))) (q (q (w 0x77c08786e7031a 0xa604c805d02ca 0x152c28f80b9010d 0x3a402880788057) (w 0x189c1de837906b2 0x2e417c82a509ce 0xbcc30e852b0dfa 0x264014835d0056)) (q (w 0x13c009800f0022 0x14ca014c005000e 0x4401480198032 0x1ba2014c007001e) (w 0xa4006c039001a 0x3c0038005009e 0x3c00880148053 0x13c00380130052)))))) (q (q (q (q (q (w 0x13c0038005001a 0xb5c01c4005801e 0x1c002804f05aa 0x101c0d480a6800b) (w 0x614039807f0402 0x8240b381c9078a 0xfd4281845109f2 0x1e0278005032e)) (q (w 0x16c00f80b50135 0x1c2a5400d800a 0x116c0e48018801f 0x65c1fa850308a2) (w 0xfac0b8804f000a 0x134c0e4856a8023 0x13c002819708b6 0x13e4266850308a2))) (q (q (w 0x5a00cc4f70d2a 0x14f417c82f3004a 0x140c22880110032 0x140cb801307ea) (w 0x4143564011809e 0x1a400580dd0186 0xaf4008864d0182 0xfd4281844f0882)) (q (w 0x13c00281970026 0x176431f800e8017 0x4c005856d0c86 0xb5c133400b809e) (w 0x3541a0400f845a 0xd2c167807d0332 0xb5c116850308a2 0x1f41c74011809e)))) (q (q (q (w 0x140cb830f067a 0x12c0934017809e 0x60c0e081110102 0x7ec024809305e6) (w 0x82400b856b0ace 0x13dc25e844f057a 0x114414884ff09d6 0x10405d835d0a06)) (q (w 0x13e4266801305ae 0x14027819707ea 0x140cb83f50022 0x3c05a801f0a6a) (w 0x7c29a8171009e 0x46005800f016a 0x4431482f301ad 0x2d4007801f0a6a))) (q (q (w 0x13c00982bd0016 0xb6400682ec8017 0x2640bf82d70086 0x28405c8022801b) (w 0x26416b823b0252 0xfd427b800b001a 0x13c00281970026 0x340278013002a)) (q (w 0x2e005826f0016 0x17841f3800d813a 0x15ac0268532801f 0x4e40e483eb0ade) (w 0x140c228820900fa 0x13c002819707ea 0x15cc00385548023 0x19fc17f816b07ce))))) (q (q (q (q (w 0x4c1fa84f7097a 0x560278005032e 0x15ac06380730a65 0x72406d83eb003a) (w 0x4409c8199076e 0x2c104801500fa 0x13fc275850308a2 0x13c002819707ea)) (q (w 0x441f380b68023 0x79a008c04f057a 0x12f41f4804f0026 0x65c1fa801109ee) (w 0x17a008c04f000a 0xdc09c807f092a 0x7241e2865d07c6 0x12f42278441000e))) (q (q (w 0x1144148816709ee 0x140cb83f50a06 0x440064007809e 0x341f7800f001b) (w 0x840178202801b 0xb542ed80430492 0x13c009809d0132 0x1252005c00d0016)) (q (w 0x7ac05984850116 0x4ac18481c50b26 0x140cb82090976 0x140c227844108a2) (w 0x2c06984f70972 0x18d2006c167009e 0x2c1e2800d04d6 0x65c1fa850308a2)))) (q (q (q (w 0x59c15a804f000a 0x3600580c5004e 0x522007c00b07b5 0x13c00281970192) (w 0xb1c13e83608023 0x10f4376818103a2 0x442c98447005a 0xbe42018307017a)) (q (w 0x12e422082090522 0x113c03784f7097a 0x140c22881670bde 0x13c002819707ea) (w 0x5642df846e8023 0x17c401686fb05ea 0x7140cc81d10b26 0x2240958309007a))) (q (q (w 0x110422882090976 0x140426284f70972 0xfd4281844f00de 0x14cc0278005032e) (w 0x4e17c82b5001e 0x133400983eb0175 0x140cb83f509f2 0xbe429e800d009e)) (q (w 0x167c059400d801a 0xf9410085f10342 0x4e420d807f079e 0xf8c187808f0426) (w 0x8241e280070392 0x13e4266850308a2 0x65c1fa84f7097a 0x34c0678167000a))))))) (q (q (q (q (w 0x2400586cb047e 0x6a003c04f001a 0x1e003800d0016 0x4e005800d04be) (w 0x4c00180110c51 0x340678009000e 0x2a2003c04f0016 0xfac2a480d9081e)) (q (w 0x13e4001854305b6 0x3c002819707ea 0x131402a804f0146 0x65c00783f50a02) (w 0x1412006c04f000a 0xd40d780af0d12 0xc7413482e90536 0x39c01385310612))) (q (q (w 0x113c22080030412 0x12e427c84cd0a06 0xfd428084c509ee 0x341f38005032e) (w 0x3417c804f001e 0x13c1f383e08023 0xbe40058011076e 0xc240134011801a)) (q (w 0x42fa4013801e 0x1104003817f0412 0x131427b84b90a06 0x140cb83f50a02) (w 0xc2000c04f001e 0xfd428084c50026 0x441f38005032e 0x3600682f9009e)))) (q (q (w 0x75406580010acd 0xfd427b817f01a2 0x1c30f8005032e 0x18a4183800b0c4e) (w 0x13c001800d0012 0xc941224001801e 0x3c00180010c4e 0x40c027800b001a)) (w 0x3c001800d0c4e 0x34367800b009e 0xf34027800f0006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h46 h48 h52 h58 h59 h64 h76 h80 h92 h96 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1734,(R u57 Z3111 57),Z4099⟩,⟨Z525,(R u37 Z1971 37),Z3568,Z525⟩,⟨(R Z1013 u52 52),(R u48 Z2383 48),Z3863,(R Z1013 u52 52)⟩,⟨Z1358,Z2768,Z3986,Z1358⟩⟩,⟨⟨Z35,Z1782,(R (R Z3258 u123 123) u125 125),Z4119⟩,⟨(R u80 (R u76 Z596 76) 80),(R u48 Z2029 48),Z3639,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u21 Z1077 21),Z2511,(R Z3899 u72 72),(R u21 Z1077 21)⟩,⟨Z1470,Z2829,Z4006,Z1470⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1842 u44 44) u52 52),Z3322,Z4152⟩,⟨Z883,(R (R Z2191 u44 44) u59 59),Z3758,Z883⟩,⟨(R u21 Z1143 21),(R (R Z2644 u113 113) u123 123),(R Z3948 u78 78),(R u21 Z1143 21)⟩,⟨Z1566,(R (R Z2884 u52 52) u64 64),Z4032,Z1566⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1898 101),Z3500,(R u65 Z437 65)⟩,⟨Z956,(R u46 (R u37 Z2284 37) 46),Z3817,Z956⟩,⟨Z1221,Z2693,(R Z3967 u79 79),Z1221⟩,⟨(R u96 (R u80 Z1642 80) 96),(R u122 (R u121 Z2975 121) 122),Z4063,(R u96 (R u80 Z1642 80) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1752,(R u57 Z3124 57),Z4103⟩,⟨Z531,(R u101 Z1985 101),Z3577,Z531⟩,⟨(R Z1037 u92 92),(R u48 Z2389 48),Z3871,(R Z1037 u92 92)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2791,Z3992,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u1 Z43 1),Z1791,(R (R Z3263 u123 123) u125 125),Z4123⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u57 Z2067 57),Z3658,(R (R (R Z666 u69 69) u78 78) u79 79)⟩,⟨(R u21 Z1083 21),(R (R Z2565 u52 52) u58 58),(R Z3906 u72 72),(R u21 Z1083 21)⟩,⟨Z1506,Z2841,Z4010,Z1506⟩⟩,⟨⟨(R u65 Z130 65),Z1866,Z3328,Z4158⟩,⟨Z901,(R (R Z2217 u105 105) u123 123),Z3773,Z901⟩,⟨(R u85 Z1166 85),Z2677,(R Z3953 u78 78),(R u85 Z1166 85)⟩,⟨Z1572,Z2909,Z4044,Z1572⟩⟩,⟨⟨Z465,(R u46 (R u37 Z1907 37) 46),Z3509,Z465⟩,⟨Z967,(R u48 (R u46 Z2333 46) 48),Z3828,Z967⟩,⟨(R u57 Z1242 57),Z2698,(R Z3971 u79 79),(R u57 Z1242 57)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2979 121) 122),Z4081,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1761,(R (R Z3180 u58 58) u64 64),Z4108⟩,⟨(R u76 Z541 76),(R u101 Z1998 101),Z3598,(R u76 Z541 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2394,Z3879,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1396,Z2804,Z3996,Z1396⟩⟩,⟨⟨(R u65 Z69 65),Z1801,(R u96 Z3299 96),Z4128⟩,⟨Z743,(R u57 Z2080 57),Z3668,Z743⟩,⟨(R u85 Z1107 85),Z2610,(R Z3916 u72 72),(R u85 Z1107 85)⟩,⟨Z1518,Z2855,Z4014,Z1518⟩⟩,⟨⟨Z160,Z1870,Z3341,Z4164⟩,⟨Z925,(R (R Z2222 u105 105) u123 123),Z3780,Z925⟩,⟨Z1189,Z2683,(R Z3957 u78 78),Z1189⟩,⟨(R u96 Z1584 96),(R u57 Z2924 57),Z4053,(R u96 Z1584 96)⟩⟩,⟨⟨Z479,(R u46 (R u37 Z1913 37) 46),Z3519,Z479⟩,⟨Z972,(R u48 (R u46 Z2341 46) 48),Z3835,Z972⟩,⟨Z1288,(R u37 (R u21 Z2719 21) 37),(R Z3977 u79 79),Z1288⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3052,Z4087,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1771,(R (R Z3233 u59 59) u64 64),Z4114⟩,⟨(R u76 Z548 76),(R u48 Z2019 48),Z3613,(R u76 Z548 76)⟩,⟨(R u85 Z1065 85),Z2425,Z3883,(R u85 Z1065 85)⟩,⟨Z1447,Z2813,Z4002,Z1447⟩⟩,⟨⟨(R u1 Z92 1),Z1817,Z3317,Z4141⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2141 u44 44) u58 58),Z3716,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1133 21),(R (R Z2618 u52 52) u59 59),(R Z3943 u78 78),(R u21 Z1133 21)⟩,⟨(R u96 Z1530 96),Z2863,Z4021,(R u96 Z1530 96)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 Z1891 101),Z3427,(R u76 Z181 76)⟩,⟨Z943,(R u76 Z2259 76),Z3789,Z943⟩,⟨(R Z1206 u32 32),Z2689,(R Z3961 u79 79),(R Z1206 u32 32)⟩,⟨Z1597,(R u57 Z2928 57),Z4058,Z1597⟩⟩,⟨⟨(R u76 Z500 76),(R u37 Z1959 37),Z3525,(R u76 Z500 76)⟩,⟨Z989,(R u48 (R u46 Z2345 46) 48),Z3859,Z989⟩,⟨(R Z1313 u58 58),Z2753,Z3982,(R Z1313 u58 58)⟩,⟨Z1724,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4095,Z1724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1735,(R u57 Z3112 57),Z4100⟩,⟨Z528,(R u37 Z1972 37),Z3570,Z528⟩,⟨(R Z1014 u52 52),(R u48 Z2386 48),Z3864,(R Z1014 u52 52)⟩,⟨(R Z1363 u59 59),Z2769,Z3989,(R Z1363 u59 59)⟩⟩,⟨⟨(R u1 Z37 1),Z1785,(R (R Z3259 u123 123) u125 125),Z4120⟩,⟨(R u80 (R u76 Z598 76) 80),Z2030,Z3641,(R u80 (R u76 Z598 76) 80)⟩,⟨(R u21 Z1078 21),Z2541,(R Z3902 u72 72),(R u21 Z1078 21)⟩,⟨(R u85 Z1481 85),Z2837,Z4007,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1843 u44 44) u52 52),Z3323,Z4153⟩,⟨Z894,(R (R Z2193 u44 44) u59 59),Z3760,Z894⟩,⟨(R u21 Z1144 21),(R (R Z2646 u113 113) u123 123),(R Z3949 u78 78),(R u21 Z1144 21)⟩,⟨Z1569,(R (R Z2885 u52 52) u64 64),Z4036,Z1569⟩⟩,⟨⟨(R u65 Z443 65),(R u101 (R Z1904 u69 69) 101),Z3501,(R u65 Z443 65)⟩,⟨Z957,(R u101 Z2317 101),Z3820,Z957⟩,⟨(R u96 Z1223 96),Z2694,(R Z3968 u79 79),(R u96 Z1223 96)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R u122 (R u121 Z2976 121) 122),Z4064,(R u96 (R u80 Z1652 80) 96)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1753,Z3129,Z4104⟩,⟨Z532,(R u101 Z1987 101),Z3578,Z532⟩,⟨(R Z1039 u92 92),(R u48 Z2390 48),Z3874,(R Z1039 u92 92)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2794,Z3993,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z44 1),Z1796,Z3292,Z4125⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u57 Z2070 57),Z3661,(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨(R u21 Z1085 21),(R (R Z2567 u52 52) u58 58),(R Z3907 u72 72),(R u21 Z1085 21)⟩,⟨Z1507,Z2849,Z4011,Z1507⟩⟩,⟨⟨Z141,Z1867,Z3333,Z4159⟩,⟨Z903,(R Z2218 u105 105),Z3775,Z903⟩,⟨(R u85 Z1168 85),Z2679,(R Z3954 u78 78),(R u85 Z1168 85)⟩,⟨Z1573,Z2910,Z4048,Z1573⟩⟩,⟨⟨Z469,(R u37 Z1908 37),Z3512,Z469⟩,⟨Z969,(R u46 Z2336 46),Z3829,Z969⟩,⟨(R u57 Z1245 57),Z2699,(R Z3973 u79 79),(R u57 Z1245 57)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2980 121) 122),Z4082,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1763,(R (R Z3208 u110 110) u125 125),Z4110⟩,⟨(R u76 Z542 76),Z2011,Z3601,(R u76 Z542 76)⟩,⟨(R u85 Z1060 85),Z2399,Z3880,(R u85 Z1060 85)⟩,⟨Z1398,Z2806,Z3997,Z1398⟩⟩,⟨⟨(R u65 Z71 65),Z1808,(R u96 Z3303 96),Z4129⟩,⟨Z830,(R u57 Z2083 57),Z3670,Z830⟩,⟨(R u85 Z1109 85),Z2613,(R (R Z3940 u78 78) u79 79),(R u85 Z1109 85)⟩,⟨Z1519,Z2856,Z4015,Z1519⟩⟩,⟨⟨(R u76 Z175 76),(R u37 (R Z1888 u5 5) 37),Z3412,Z4165⟩,⟨Z934,Z2251,Z3783,Z934⟩,⟨Z1192,Z2685,(R Z3958 u78 78),Z1192⟩,⟨(R u96 Z1586 96),(R u57 Z2925 57),Z4054,(R u96 Z1586 96)⟩⟩,⟨⟨(R Z481 u12 12),(R u101 Z1932 101),Z3521,(R Z481 u12 12)⟩,⟨Z979,(R u48 (R u46 Z2342 46) 48),Z3841,Z979⟩,⟨(R Z1310 u58 58),(R u37 (R u21 Z2720 21) 37),(R Z3979 u79 79),(R Z1310 u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4088,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1773,(R (R Z3234 u59 59) u64 64),Z4116⟩,⟨Z554,(R u48 Z2020 48),Z3632,Z554⟩,⟨(R u85 Z1069 85),(R (R Z2432 u79 79) u112 112),Z3884,(R u85 Z1069 85)⟩,⟨(R u21 Z1449 21),Z2814,Z4003,(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1818,Z3318,Z4142⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2165 u105 105) u110 110),Z3719,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1140 21),(R (R Z2619 u52 52) u59 59),(R Z3944 u78 78),(R u21 Z1140 21)⟩,⟨(R u96 Z1541 96),Z2875,Z4023,(R u96 Z1541 96)⟩⟩,⟨⟨(R u76 Z182 76),(R u101 Z1892 101),Z3488,(R u76 Z182 76)⟩,⟨Z944,(R u76 Z2264 76),Z3792,Z944⟩,⟨(R u96 Z1213 96),Z2690,(R Z3962 u79 79),(R u96 Z1213 96)⟩,⟨(R Z1605 u79 79),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4059,(R Z1605 u79 79)⟩⟩,⟨⟨(R Z510 u78 78),(R u37 Z1960 37),Z3540,(R Z510 u78 78)⟩,⟨Z990,(R u46 Z2348 46),Z3860,Z990⟩,⟨(R Z1314 u58 58),Z2764,Z3983,(R Z1314 u58 58)⟩,⟨Z1726,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4096,Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1737,(R u57 Z3117 57),Z4101⟩,⟨Z529,(R u37 Z1974 37),Z3572,Z529⟩,⟨(R Z1015 u52 52),(R u48 Z2387 48),Z3866,(R Z1015 u52 52)⟩,⟨(R Z1364 u59 59),Z2771,Z3990,(R Z1364 u59 59)⟩⟩,⟨⟨(R u1 Z38 1),Z1787,(R (R Z3260 u123 123) u125 125),Z4121⟩,⟨(R (R u76 Z615 76) u92 92),(R u48 Z2031 48),Z3645,(R (R u76 Z615 76) u92 92)⟩,⟨(R u21 Z1080 21),(R (R Z2562 u52 52) u58 58),(R Z3904 u72 72),(R u21 Z1080 21)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2839,Z4008,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1844 u44 44) u52 52),Z3325,Z4154⟩,⟨Z897,(R (R Z2194 u44 44) u59 59),Z3762,Z897⟩,⟨Z1154,Z2674,(R Z3950 u78 78),Z1154⟩,⟨Z1570,Z2901,Z4037,Z1570⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1905,Z3505,(R (R Z455 u89 89) u105 105)⟩,⟨Z959,(R u48 (R u46 Z2330 46) 48),Z3823,Z959⟩,⟨(R u96 Z1226 96),Z2695,(R Z3969 u79 79),(R u96 Z1226 96)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R u122 (R u121 Z2977 121) 122),Z4079,(R u96 (R Z1654 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1754,Z3158,Z4106⟩,⟨(R Z533 u12 12),(R u101 Z1995 101),Z3579,(R Z533 u12 12)⟩,⟨(R Z1040 u92 92),(R u48 Z2391 48),Z3875,(R Z1040 u92 92)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2795,Z3994,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z45 1),Z1799,(R u96 Z3294 96),Z4126⟩,⟨(R u46 Z678 46),(R u57 Z2074 57),Z3663,(R u46 Z678 46)⟩,⟨(R u85 Z1103 85),(R Z2590 u113 113),(R Z3908 u72 72),(R u85 Z1103 85)⟩,⟨Z1510,Z2850,Z4012,Z1510⟩⟩,⟨⟨Z147,Z1868,Z3337,Z4160⟩,⟨Z906,(R (R Z2219 u105 105) u123 123),Z3776,Z906⟩,⟨(R u85 Z1170 85),Z2680,(R Z3955 u78 78),(R u85 Z1170 85)⟩,⟨(R u96 Z1580 96),Z2911,Z4051,(R u96 Z1580 96)⟩⟩,⟨⟨Z476,(R u46 (R u37 Z1910 37) 46),Z3515,Z476⟩,⟨Z970,(R u46 Z2339 46),Z3830,Z970⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2710 21) 37),(R Z3974 u79 79),(R u57 Z1248 57)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2981 121) 122),Z4083,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1765,Z3211,Z4112⟩,⟨(R u76 Z546 76),(R u48 Z2016 48),Z3602,(R u76 Z546 76)⟩,⟨(R u85 Z1061 85),Z2401,Z3881,(R u85 Z1061 85)⟩,⟨Z1403,Z2811,Z3998,Z1403⟩⟩,⟨⟨Z87,Z1811,(R u96 Z3305 96),Z4131⟩,⟨(R u21 (R u1 Z836 1) 21),Z2117,Z3680,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),(R (R Z2615 u52 52) u59 59),(R Z3941 u78 78),(R u21 Z1130 21)⟩,⟨Z1520,Z2858,Z4016,Z1520⟩⟩,⟨⟨(R u76 Z176 76),(R u101 Z1889 101),Z3415,Z4167⟩,⟨Z936,(R u76 Z2253 76),Z3784,Z936⟩,⟨Z1195,Z2686,(R Z3959 u78 78),Z1195⟩,⟨(R u96 Z1588 96),(R u57 Z2926 57),Z4055,(R u96 Z1588 96)⟩⟩,⟨⟨(R u76 Z489 76),(R u101 Z1934 101),Z3522,(R u76 Z489 76)⟩,⟨Z980,(R u48 (R u46 Z2343 46) 48),Z3854,Z980⟩,⟨(R Z1311 u58 58),(R u101 (R u85 Z2736 85) 101),(R Z3980 u79 79),(R Z1311 u58 58)⟩,⟨Z1712,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4089,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1774,(R (R Z3236 u59 59) u64 64),Z4117⟩,⟨Z558,Z2023,Z3635,Z558⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3886,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u21 Z1452 21),Z2815,Z4004,(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1822,Z3319,Z4146⟩,⟨(R u85 (R u65 Z862 65) 85),Z2170,Z3722,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1141 21),(R (R Z2641 u113 113) u123 123),(R Z3945 u78 78),(R u21 Z1141 21)⟩,⟨Z1553,(R (R Z2880 u52 52) u64 64),Z4024,Z1553⟩⟩,⟨⟨(R u76 Z187 76),(R u101 Z1894 101),Z3491,(R u76 Z187 76)⟩,⟨Z945,(R u76 Z2269 76),Z3810,Z945⟩,⟨(R u96 Z1217 96),Z2691,(R Z3964 u79 79),(R u96 Z1217 96)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R u122 (R u121 Z2973 121) 122),Z4061,(R u96 (R u80 Z1635 80) 96)⟩⟩,⟨⟨Z512,(R u37 Z1969 37),Z3545,Z512⟩,⟨Z995,(R u46 Z2349 46),Z3861,Z995⟩,⟨(R (R Z1335 u89 89) u92 92),Z2766,Z3984,(R (R Z1335 u89 89) u92 92)⟩,⟨Z1727,(R (R Z3103 u92 92) u123 123),Z4097,Z1727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1750,(R u57 Z3118 57),Z4102⟩,⟨Z530,Z1983,Z3574,Z530⟩,⟨(R Z1036 u92 92),(R u48 Z2388 48),Z3868,(R Z1036 u92 92)⟩,⟨(R Z1365 u59 59),Z2777,Z3991,(R Z1365 u59 59)⟩⟩,⟨⟨(R u1 Z39 1),Z1788,(R Z3261 u125 125),Z4122⟩,⟨Z621,Z2043,Z3652,Z621⟩,⟨(R u21 Z1081 21),(R (R Z2563 u52 52) u58 58),(R Z3905 u72 72),(R u21 Z1081 21)⟩,⟨Z1500,Z2840,Z4009,Z1500⟩⟩,⟨⟨(R u65 Z129 65),Z1865,Z3327,Z4157⟩,⟨Z898,(R (R Z2195 u44 44) u59 59),Z3763,Z898⟩,⟨(R u85 Z1156 85),Z2676,(R Z3951 u78 78),(R u85 Z1156 85)⟩,⟨Z1571,Z2907,Z4039,Z1571⟩⟩,⟨⟨Z459,(R u37 Z1906 37),Z3508,Z459⟩,⟨Z962,(R u48 (R u46 Z2332 46) 48),Z3826,Z962⟩,⟨(R u57 Z1239 57),Z2697,(R Z3970 u79 79),(R u57 Z1239 57)⟩,⟨Z1659,(R u122 (R u121 Z2978 121) 122),Z4080,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1758,(R u46 Z3178 46),Z4107⟩,⟨(R Z534 u12 12),(R u101 Z1996 101),Z3591,(R Z534 u12 12)⟩,⟨(R Z1041 u92 92),(R u48 Z2392 48),Z3876,(R Z1041 u92 92)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2803,Z3995,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z65 65),Z1800,(R u96 Z3297 96),Z4127⟩,⟨(R u46 Z690 46),(R u57 Z2076 57),Z3665,(R u46 Z690 46)⟩,⟨(R u85 Z1106 85),Z2594,(R Z3914 u72 72),(R u85 Z1106 85)⟩,⟨Z1517,Z2853,Z4013,Z1517⟩⟩,⟨⟨Z157,Z1869,Z3339,Z4163⟩,⟨Z921,(R (R Z2220 u105 105) u123 123),Z3778,Z921⟩,⟨Z1182,Z2681,(R Z3956 u78 78),Z1182⟩,⟨(R u96 Z1583 96),(R u57 Z2923 57),Z4052,(R u96 Z1583 96)⟩⟩,⟨⟨Z478,(R u37 Z1911 37),Z3517,Z478⟩,⟨Z971,(R u48 (R u46 Z2340 46) 48),Z3833,Z971⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2716 21) 37),(R Z3975 u79 79),(R u57 Z1251 57)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2982 121) 122),Z4084,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1770,(R (R Z3232 u59 59) u64 64),Z4113⟩,⟨(R u76 Z547 76),Z2017,Z3604,(R u76 Z547 76)⟩,⟨(R u85 Z1062 85),Z2420,Z3882,(R u85 Z1062 85)⟩,⟨Z1409,Z2812,Z4001,Z1409⟩⟩,⟨⟨(R u1 Z90 1),Z1814,(R u96 Z3308 96),Z4132⟩,⟨(R u21 (R u1 Z842 1) 21),(R u46 Z2135 46),Z3708,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),(R (R Z2616 u52 52) u59 59),(R Z3942 u78 78),(R u21 Z1131 21)⟩,⟨(R Z1524 u32 32),Z2859,Z4020,(R Z1524 u32 32)⟩⟩,⟨⟨Z177,(R u101 Z1890 101),Z3424,Z177⟩,⟨Z941,(R u76 Z2258 76),Z3787,Z941⟩,⟨Z1201,Z2687,(R Z3960 u78 78),Z1201⟩,⟨Z1592,(R u57 Z2927 57),Z4057,Z1592⟩⟩,⟨⟨(R u76 Z499 76),(R u101 Z1941 101),Z3524,(R u76 Z499 76)⟩,⟨Z985,(R u48 (R u46 Z2344 46) 48),Z3858,Z985⟩,⟨(R Z1312 u58 58),(R u101 (R u85 Z2742 85) 101),Z3981,(R Z1312 u58 58)⟩,⟨Z1723,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4090,Z1723⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1775,Z3257,Z4118⟩,⟨(R Z564 u79 79),(R u48 Z2028 48),Z3637,(R Z564 u79 79)⟩,⟨Z1076,(R u57 Z2490 57),(R (R Z3896 u72 72) u78 78),Z1076⟩,⟨(R u21 Z1456 21),Z2823,Z4005,(R u21 Z1456 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1839 u44 44) u52 52),Z3321,Z4148⟩,⟨(R u85 (R u65 Z868 65) 85),Z2185,Z3756,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1142 21),(R (R Z2642 u113 113) u123 123),(R Z3947 u78 78),(R u21 Z1142 21)⟩,⟨Z1565,(R (R Z2881 u52 52) u64 64),Z4028,Z1565⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1895 101),Z3495,(R u1 Z408 1)⟩,⟨Z954,(R u46 (R u37 Z2278 37) 46),Z3816,Z954⟩,⟨(R u96 Z1219 96),Z2692,(R Z3965 u79 79),(R u96 Z1219 96)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R u122 (R u121 Z2974 121) 122),Z4062,(R u96 (R u80 Z1640 80) 96)⟩⟩,⟨⟨Z524,(R u37 Z1970 37),Z3564,Z524⟩,⟨(R Z1011 u52 52),Z2382,Z3862,(R Z1011 u52 52)⟩,⟨Z1341,Z2767,Z3985,Z1341⟩,⟨Z1732,(R u57 Z3106 57),Z4098,Z1732⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
