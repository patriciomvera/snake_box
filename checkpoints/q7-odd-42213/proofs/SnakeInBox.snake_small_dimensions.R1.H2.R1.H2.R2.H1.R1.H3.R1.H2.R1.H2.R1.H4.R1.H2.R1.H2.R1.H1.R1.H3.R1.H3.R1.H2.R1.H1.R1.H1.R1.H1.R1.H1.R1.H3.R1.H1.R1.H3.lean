import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2505761 : Store4 := (node (node (node (node (node (lf 57349) (lf 4026826772) (lf 62129453998121) (lf 57349)) (node (lf 9961593105863934074886) (lf 56630687948871) (lf 67077457805372) (lf 9961593105863934074886)) (node (lf 6375612439) (lf 53331750412305) (lf 3244363) (lf 6375612439)) (node (lf 4094042157) (lf 794717) (lf 139651399532616) (lf 4094042157))) (node (node (lf 1105927) (lf 4362575917) (lf 69826572574799) (lf 1105927)) (node (lf 1677893651) (lf 57729259987013) (lf 141304358772929) (lf 1677893651)) (node (lf 87046201075363972785569808) (lf 132505178579145) (lf 3211631) (lf 87046201075363972785569808)) (node (lf 3154436111) (lf 8523620447) (lf 3154436111) (lf 3154436111))) (node (node (lf 22541129293831) (lf 140200686117051) (lf 1144046262788145326) (lf 22541129293831)) (node (lf 47830433718279) (lf 1794255) (lf 3326235) (lf 47830433718279)) (node (lf 1368103) (lf 6174687252) (lf 109961363914776) (lf 1368103)) (node (lf 35737416622097) (lf 53332622934096) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 110510650499205) (lf 9445602263833815416992) (lf 1007667) (lf 110510650499205)) (node (lf 7969714099905612644488) (lf 5436465223) (lf 3326251) (lf 7969714099905612644488)) (node (lf 97318121824421) (lf 123709622509721) (lf 139649252048936) (lf 97318121824421)) (node (lf 132503030833321) (lf 495453140528414758) (lf 132503030833321) (lf 132503030833321)))) (node (node (node (lf 1204357) (lf 4228358203) (lf 7584194637) (lf 1204357)) (node (lf 2951695233922430500872) (lf 118211393167559) (lf 69827176546366) (lf 2951695233922430500872)) (node (lf 279240770828025870) (lf 62128917192777) (lf 3211601) (lf 279240770828025870)) (node (lf 7315365933) (lf 761933) (lf 126458870415456) (lf 7315365933))) (node (node (lf 4764852231) (lf 106115557187741) (lf 69826438291503) (lf 4764852231)) (node (lf 1677893637) (lf 468418346611163144) (lf 3162371) (lf 1677893637)) (node (lf 106113677893777) (lf 132506252353737) (lf 3252619) (lf 106113677893777)) (node (lf 11879702695) (lf 69825364418639) (lf 11879702695) (lf 11879702695))) (node (node (lf 13745036271621) (lf 35738221944865) (lf 508967238281003088) (lf 13745036271621)) (node (lf 118207768879239) (lf 7315529805) (lf 3195173) (lf 118207768879239)) (node (lf 1324114368627269638) (lf 1761367) (lf 92369446043676) (lf 1324114368627269638)) (node (lf 62125695672361) (lf 9445746397716005191888) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 92919001391241) (lf 1459208065542299652) (lf 67076786634802) (lf 92919001391241)) (node (lf 10404369013426366930962) (lf 7449731143) (lf 3277119) (lf 10404369013426366930962)) (node (lf 828759099802173604) (lf 6376104027) (lf 1835104) (lf 828759099802173604)) (node (lf 132504104607913) (lf 15973802150) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 4630585349) (lf 12685107355) (lf 16175177933) (lf 4630585349)) (node (lf 7674638256168252833928) (lf 127007083520135) (lf 140203773386943) (lf 7674638256168252833928)) (node (lf 6509830173) (lf 101553901283135817486237712) (lf 3228003) (lf 6509830173)) (node (lf 15906218149) (lf 121510666272924) (lf 139653412798566) (lf 15906218149))) (node (node (lf 10134560903) (lf 1564735) (lf 140203907735783) (lf 10134560903)) (node (lf 86321931657363) (lf 972888033719779464) (lf 3252619) (lf 86321931657363)) (node (lf 123705863905425) (lf 712787) (lf 85771570872336) (lf 123705863905425)) (node (lf 16040452263) (lf 123710025195735) (lf 16040452263) (lf 16040452263))) (node (node (lf 40133852274697) (lf 35738289045536) (lf 1153054011731837136) (lf 40133852274697)) (node (lf 17593863946260) (lf 7315628109) (lf 3211559) (lf 17593863946260)) (node (lf 126455515504774) (lf 51682885550102) (lf 123155772080156) (lf 126455515504774)) (node (lf 62126769446953) (lf 9445746397715736690848) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 9887797121271134789636) (lf 112163609419908) (lf 8523833435) (lf 9887797121271134789636)) (node (lf 6936696433977169445004) (lf 14027448463) (lf 3227973) (lf 6936696433977169445004)) (node (lf 828759099802157192) (lf 14967087323) (lf 109964048269376) (lf 828759099802157192)) (node (lf 4094058533) (lf 130857387475110) (lf 4094058533) (lf 4094058533)))) (node (node (node (lf 13221568645) (lf 499771) (lf 1957999) (lf 13221568645)) (node (lf 10134659219) (lf 963883583378350214) (lf 1153061708313116862) (lf 10134659219)) (node (lf 4362346513) (lf 114912858284177) (lf 3228009) (lf 4362346513)) (node (lf 4228259887) (lf 69825498701911) (lf 4228259887) (lf 4228259887))) (node (node (lf 13355901063) (lf 8523358271) (lf 140203773452495) (lf 13355901063)) (node (lf 1237015) (lf 745549) (lf 3178761) (lf 1237015)) (node (lf 2751766533) (lf 5839151123) (lf 126453501706256) (lf 2751766533)) (node (lf 1450033) (lf 140202833862863) (lf 1450033) (lf 1450033))) (node (node (lf 92919001325703) (lf 7121298999747529801888) (lf 1153054011731607728) (lf 92919001325703)) (node (lf 101715094462613) (lf 14832738501) (lf 3195179) (lf 101715094462613)) (node (lf 468400752277372964) (lf 999917878962077846) (lf 1376296) (lf 468400752277372964)) (node (lf 106114751783081) (lf 1892455) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 112710479126669) (lf 43435608825863) (lf 7315628093) (lf 112710479126669)) (node (lf 4228128795) (lf 1712209) (lf 3293511) (lf 4228128795)) (node (lf 1532077) (lf 6510321755) (lf 131954281152576) (lf 1532077)) (node (lf 4026941476) (lf 7047274537) (lf 4026941476) (lf 4026941476))))) (node (node (node (node (lf 155653) (lf 106115288604825) (lf 7047028777) (lf 155653)) (node (lf 113261375774854) (lf 56630151012359) (lf 7248511036) (lf 113261375774854)) (node (lf 6375858209) (lf 53331750395977) (lf 3293515) (lf 6375858209)) (node (lf 7315267629) (lf 6510321693) (lf 123159664394326) (lf 7315267629))) (node (node (lf 1543577607) (lf 4362575901) (lf 69826572574767) (lf 1543577607)) (node (lf 172051) (lf 40136939708425) (lf 141303419248833) (lf 172051)) (node (lf 88521223381137) (lf 114912724066449) (lf 3285391) (lf 88521223381137)) (node (lf 7449468967) (lf 69825364451415) (lf 7449468967) (lf 7449468967))) (node (node (lf 22541666164743) (lf 140200686117039) (lf 1974385) (lf 22541666164743)) (node (lf 5838659603) (lf 14631420108) (lf 3244321) (lf 5838659603)) (node (lf 25841275035655) (lf 5503483924) (lf 117657945423896) (lf 25841275035655)) (node (lf 62126769446959) (lf 53332622934048) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 92919001325701) (lf 1613893) (lf 811091) (lf 92919001325701)) (node (lf 7969822190145161576596) (lf 6376005711) (lf 3178801) (lf 7969822190145161576596)) (node (lf 101716705222823) (lf 119311441666201) (lf 1572928) (lf 101716705222823)) (node (lf 106114751766673) (lf 468430992672604198) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 4094124059) (lf 7584194605) (lf 1204359)) (node (lf 2951695242168969052172) (lf 127007486189767) (lf 69827176415294) (lf 2951695242168969052172)) (node (lf 423372451980984334) (lf 53331750363153) (lf 3293521) (lf 423372451980984334)) (node (lf 3984766962290204639244) (lf 761885) (lf 131956428636256) (lf 3984766962290204639244))) (node (node (lf 2617434119) (lf 106115557073053) (lf 13503521126143398363182) (lf 2617434119)) (node (lf 204821) (lf 972891882211819716) (lf 3187075) (lf 204821)) (node (lf 123705863938193) (lf 123709085524113) (lf 3187075) (lf 123705863938193)) (node (lf 11879702671) (lf 6376054863) (lf 11879702671) (lf 11879702671))) (node (node (lf 22541666164741) (lf 292768064666468384) (lf 508967238281003056) (lf 22541666164741)) (node (lf 117657878806662) (lf 6241755205) (lf 3227941) (lf 117657878806662)) (node (lf 127005338443943) (lf 51682885648454) (lf 1277980) (lf 127005338443943)) (node (lf 35737416605713) (lf 8302034753247350751392) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 110511187435657) (lf 13758963909) (lf 1040507) (lf 110511187435657)) (node (lf 120407060603027) (lf 7449862223) (lf 3350935) (lf 120407060603027)) (node (lf 792726454291169416) (lf 6376087635) (lf 1884262) (lf 792726454291169416)) (node (lf 132504104607889) (lf 130857387475110) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 2483200005) (lf 1548349) (lf 16175177901) (lf 2483200005)) (node (lf 1204243) (lf 127008023109831) (lf 140754603065566) (lf 1204243)) (node (lf 2214797329) (lf 101553901350691461298487312) (lf 3309923) (lf 2214797329)) (node (lf 15906218125) (lf 1826911) (lf 139654083887216) (lf 15906218125))) (node (node (lf 11208302727) (lf 4362592315) (lf 132507192058063) (lf 11208302727)) (node (lf 86321931657349) (lf 972891882211819656) (lf 3293443) (lf 86321931657349)) (node (lf 123708011454617) (lf 745555) (lf 92368640737296) (lf 123708011454617)) (node (lf 12819226767) (lf 140202833862875) (lf 12819226767) (lf 12819226767))) (node (node (lf 40134926082057) (lf 35738154827808) (lf 1153054011731837104) (lf 40134926082057)) (node (lf 13745371906056) (lf 14027432133) (lf 3227943) (lf 13745371906056)) (node (lf 1384489) (lf 122610110881991) (lf 126454307012636) (lf 1384489)) (node (lf 62126769446929) (lf 9445746396616225063072) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 86321394720901) (lf 1630279) (lf 8523833403) (lf 86321394720901)) (node (lf 8117288054694580748428) (lf 14966972615) (lf 3293509) (lf 8117288054694580748428)) (node (lf 483375) (lf 14832853147) (lf 117660629778496) (lf 483375)) (node (lf 4094058517) (lf 7584161895) (lf 4094058517) (lf 4094058517)))) (node (node (node (lf 10000375941) (lf 4362575917) (lf 69826572574823) (lf 10000375941)) (node (lf 10403111059) (lf 1035941177416278150) (lf 140203706269886) (lf 10403111059)) (node (lf 6509830161) (lf 132506252353743) (lf 3178861) (lf 6509830161)) (node (lf 3288719375) (lf 6510338135) (lf 3288719375) (lf 3288719375))) (node (node (lf 13356032135) (lf 8523341883) (lf 140203773452463) (lf 13356032135)) (node (lf 1677910035) (lf 181425459019852) (lf 3244301) (lf 1677910035)) (node (lf 1315075283132653572) (lf 6241804309) (lf 85772107743256) (lf 1315075283132653572)) (node (lf 35737416622121) (lf 140202699612375) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 110511187370119) (lf 9445602264933595545760) (lf 1153054011597390000) (lf 110511187370119)) (node (lf 101715631349911) (lf 13758931085) (lf 3244331) (lf 101715631349911)) (node (lf 468396903785332744) (lf 122060287959190) (lf 105564391079976) (lf 468396903785332744)) (node (lf 106114751783057) (lf 61029942616135) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 112710479093893) (lf 56630687899719) (lf 8188166236) (lf 112710479093893)) (node (lf 6375612443) (lf 53331750412361) (lf 3342663) (lf 6375612443)) (node (lf 1532079) (lf 6510321755) (lf 123158724870216) (lf 1532079)) (node (lf 4026941460) (lf 57731273269289) (lf 4026941460) (lf 4026941460))))) (node (node (node (node (lf 141838207991812) (lf 12886417576) (lf 13282160193960348811304) (lf 141838207991812)) (node (lf 26939175854089) (lf 56630687883271) (lf 2089087) (lf 26939175854089)) (node (lf 4228079639) (lf 62127843418185) (lf 3342667) (lf 4228079639)) (node (lf 4094009381) (lf 6510321741) (lf 126458199326806) (lf 4094009381))) (node (node (lf 2617319431) (lf 499757) (lf 62129856700463) (lf 2617319431)) (node (lf 1946361877) (lf 44535120437257) (lf 141304291786944) (lf 1946361877)) (node (lf 106113677893785) (lf 132506252353741) (lf 3309935) (lf 106113677893785)) (node (lf 7449600047) (lf 6376087639) (lf 7449600047) (lf 7449600047))) (node (node (lf 40133852209159) (lf 105565935583406) (lf 62129856946257) (lf 40133852209159)) (node (lf 5838659591) (lf 5436448837) (lf 3326241) (lf 5838659591)) (node (lf 56628003282983) (lf 50583038361620) (lf 126454038577176) (lf 56628003282983)) (node (lf 35737416605737) (lf 53332622835744) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 110511187370117) (lf 5167980613) (lf 811059) (lf 110511187370117)) (node (lf 7969822190145161576584) (lf 7449747535) (lf 3211569) (lf 7969822190145161576584)) (node (lf 97318121824393) (lf 123709622395033) (lf 1638472) (lf 97318121824393)) (node (lf 132504104607917) (lf 495453140528185382) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 9798992004) (lf 8254890043) (lf 62129722466349) (lf 9798992004)) (node (lf 6493974569610265067656) (lf 127008023060679) (lf 69826371108926) (lf 6493974569610265067656)) (node (lf 1318945) (lf 62127843385361) (lf 3318163) (lf 1318945)) (node (lf 15906250925) (lf 123709890977949) (lf 139653010145376) (lf 15906250925))) (node (node (lf 4764917767) (lf 105565801365676) (lf 13503584177088541343790) (lf 4764917767)) (node (lf 237589) (lf 7969930299079227113608) (lf 3195139) (lf 237589)) (node (lf 123708011454621) (lf 132506252353681) (lf 3219847) (lf 123708011454621)) (node (lf 12819226791) (lf 8523604055) (lf 12819226791) (lf 12819226791))) (node (node (lf 40133852209157) (lf 35738289143856) (lf 508967238012370992) (lf 40133852209157)) (node (lf 1253401) (lf 7315497029) (lf 3309861) (lf 1253401)) (node (lf 127004935774343) (lf 51682885648406) (lf 105563585773596) (lf 127004935774343)) (node (lf 62126769446957) (lf 9445746397716005191840) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 110512261177481) (lf 112713432342661) (lf 1007707) (lf 110512261177481)) (node (lf 119859250946194) (lf 14027448519) (lf 3178821) (lf 119859250946194)) (node (lf 828755251310133384) (lf 8255135771) (lf 1966192) (lf 828755251310133384)) (node (lf 483379) (lf 15503769766) (lf 483379) (lf 483379)))) (node (node (node (lf 4630683653) (lf 4362575931) (lf 132507057627309) (lf 4630683653)) (node (lf 1543675923) (lf 118211393151111) (lf 140754603065534) (lf 1543675923)) (node (lf 4362346521) (lf 123709085573321) (lf 3342691) (lf 4362346521)) (node (lf 8707709976289488437388) (lf 6510338139) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 13355786375) (lf 4362592303) (lf 132507192058031) (lf 13355786375)) (node (lf 83572884127876) (lf 972891882211803272) (lf 3326211) (lf 83572884127876)) (node (lf 1351717) (lf 679955) (lf 1179664) (lf 1351717)) (node (lf 16040583343) (lf 123710025162959) (lf 16040583343) (lf 16040583343))) (node (node (lf 79791760533807327459983364) (lf 141300197728441) (lf 1085498367919390896) (lf 79791760533807327459983364)) (node (lf 17593863946248) (lf 14832771277) (lf 3326247) (lf 17593863946248)) (node (lf 26940786663461) (lf 122609976533143) (lf 131951865233436) (lf 26940786663461)) (node (lf 91880723694654925561987088) (lf 23757373539) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 95117487743109) (lf 47834058006599) (lf 8255135803) (lf 95117487743109)) (node (lf 8117414157133615890572) (lf 13893165199) (lf 3342661) (lf 8117414157133615890572)) (node (lf 163831125229612) (lf 122060556427418) (lf 123158187999296) (lf 163831125229612)) (node (lf 3422855189) (lf 62129454243913) (lf 3422855189) (lf 3422855189)))) (node (node (node (lf 13221601413) (lf 4362575901) (lf 62129856897103) (lf 13221601413)) (node (lf 1220629) (lf 1646665) (lf 141304358904033) (lf 1220629)) (node (lf 6510092321) (lf 123709085573265) (lf 3309933) (lf 6510092321)) (node (lf 7449485359) (lf 69825498701903) (lf 7449485359) (lf 7449485359))) (node (node (lf 1122313) (lf 8523341871) (lf 1144046262788341966) (lf 1122313)) (node (lf 1677910023) (lf 1695949) (lf 3244303) (lf 1677910023)) (node (lf 11611218085) (lf 6241689621) (lf 1245208) (lf 11611218085)) (node (lf 26941189333009) (lf 140202699579599) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 84122371432581) (lf 9445602264933595480224) (lf 1007715) (lf 84122371432581)) (node (lf 101715094462601) (lf 15906480269) (lf 3260715) (lf 101715094462601)) (node (lf 468400752277372936) (lf 118761685827734) (lf 109962437656616) (lf 468400752277372936)) (node (lf 106114751766697) (lf 56631493189671) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 918828891648401540) (lf 47833655336967) (lf 8188166204) (lf 918828891648401540)) (node (lf 2214780943) (lf 62127843434569) (lf 3162443) (lf 2214780943)) (node (lf 12483674284) (lf 761947) (lf 126457259802696) (lf 12483674284)) (node (lf 3355738132) (lf 7584161865) (lf 3355738132) (lf 3355738132))))) (node (node (node (node (lf 1106053) (lf 12416516248) (lf 1941613) (lf 1106053)) (node (lf 26940249612297) (lf 12027736546106405347334) (lf 69827176546398) (lf 26940249612297)) (node (lf 6375858199) (lf 62128917192781) (lf 3178833) (lf 6375858199)) (node (lf 7315234853) (lf 6510321693) (lf 131955757547606) (lf 7315234853))) (node (node (lf 4764803079) (lf 499741) (lf 69826438291535) (lf 4764803079)) (node (lf 1677893637) (lf 468414498119122952) (lf 141303352131776) (lf 1677893637)) (node (lf 123705863938201) (lf 123709085556881) (lf 3342703) (lf 123705863938201)) (node (lf 4058562945784431820814) (lf 8523604059) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 40134925950983) (lf 1581121) (lf 62129856946225) (lf 40134925950983)) (node (lf 118207768879251) (lf 6241787981) (lf 3178789) (lf 118207768879251)) (node (lf 56627600613383) (lf 6174572564) (lf 139648178307096) (lf 56627600613383)) (node (lf 26941055115281) (lf 53332488618016) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 110512261111941) (lf 4899512325) (lf 679987) (lf 110512261111941)) (node (lf 7969822190145161560200) (lf 6375989319) (lf 3244351) (lf 7969822190145161560200)) (node (lf 101716168335497) (lf 1794139) (lf 1753174) (lf 101716168335497)) (node (lf 106114751733905) (lf 15973802182) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 2483101701) (lf 4501284810151336230938) (lf 1639371844329504812) (lf 2483101701)) (node (lf 7674566190327676371080) (lf 118210990497927) (lf 141304358756543) (lf 7674566190327676371080)) (node (lf 4362346525) (lf 62128917192721) (lf 3162467) (lf 4362346525)) (node (lf 11611185293) (lf 123709890863261) (lf 131956831289446) (lf 11611185293))) (node (node (lf 4765048839) (lf 103916332482716) (lf 13503584176538181550126) (lf 4765048839)) (node (lf 172037) (lf 936859236700815496) (lf 3227907) (lf 172037)) (node (lf 106113677861009) (lf 8855378520966094717072) (lf 83572547584016) (lf 106113677861009)) (node (lf 11745419407) (lf 8523604047) (lf 11745419407) (lf 11745419407))) (node (node (lf 22541666230281) (lf 35738289143840) (lf 508966138500743216) (lf 22541666230281)) (node (lf 18143619768341) (lf 5167947789) (lf 3326245) (lf 18143619768341)) (node (lf 95668787273862) (lf 47834259308566) (lf 117658213859356) (lf 95668787273862)) (node (lf 35737416572945) (lf 9445746397716005126304) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 110512261243017) (lf 13490495621) (lf 1007675) (lf 110512261243017)) (node (lf 1286173) (lf 16040730831) (lf 3195205) (lf 1286173)) (node (lf 828759099802173576) (lf 4501428942933745877018) (lf 2080894) (lf 828759099802173576)) (node (lf 417811) (lf 130857387475110) (lf 417811) (lf 417811)))) (node (node (node (lf 4630814725) (lf 4362575931) (lf 131957301805228) (lf 4630814725)) (node (lf 3422740499) (lf 127008023044231) (lf 140754602934462) (lf 3422740499)) (node (lf 6509830169) (lf 132505178595529) (lf 3211625) (lf 6509830169)) (node (lf 3288719399) (lf 53332690001999) (lf 3288719399) (lf 3288719399))) (node (node (lf 11208351879) (lf 69823350956079) (lf 140203907735759) (lf 11208351879)) (node (lf 85771907383428) (lf 647245) (lf 3350935) (lf 85771907383428)) (node (lf 3020234789) (lf 6107619411) (lf 105562780467216) (lf 3020234789)) (node (lf 16040452239) (lf 140202833862871) (lf 16040452239) (lf 16040452239))) (node (node (lf 79791760605864921497911300) (lf 141300197695665) (lf 9445818464107209818288) (lf 79791760605864921497911300)) (node (lf 17593863929864) (lf 15906513101) (lf 3162411) (lf 17593863929864)) (node (lf 22542605918217) (lf 122060287959238) (lf 139648446742556) (lf 22542605918217)) (node (lf 91882494649641645491191824) (lf 15839297700) (lf 91882494649641645491191824) (lf 91882494649641645491191824))) (node (node (lf 95118293082253) (lf 56630151028807) (lf 8255152189) (lf 95118293082253)) (node (lf 2214813719) (lf 16040714383) (lf 3227975) (lf 2214813719)) (node (lf 1433773) (lf 1810525) (lf 126456722931776) (lf 1433773)) (node (lf 4093943829) (lf 7047274569) (lf 4093943829) (lf 4093943829)))) (node (node (node (lf 7231862348606289805445) (lf 532541) (lf 62129856897071) (lf 7231862348606289805445)) (node (lf 1677893651) (lf 44535120453701) (lf 141304358904001) (lf 1677893651)) (node (lf 35736342732817) (lf 123709085556937) (lf 3342701) (lf 35736342732817)) (node (lf 4228243495) (lf 6510338127) (lf 4228243495) (lf 4228243495))) (node (node (lf 13745036271623) (lf 11732696719620923932718) (lf 1080995317645164718) (lf 13745036271623)) (node (lf 5838675991) (lf 1794253) (lf 3244315) (lf 5838675991)) (node (lf 11342749829) (lf 6174687300) (lf 105563317338136) (lf 11342749829)) (node (lf 62125695688745) (lf 1843297) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 92918464454789) (lf 9445602264933327044768) (lf 1007699) (lf 92918464454789)) (node (lf 119309428007063) (lf 1695823) (lf 3309867) (lf 119309428007063)) (node (lf 468400752277356552) (lf 123709622509769) (lf 126455112319016) (lf 468400752277356552)) (node (lf 97318390276241) (lf 495453140528414790) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 3154255887) (lf 56629748359175) (lf 8188035132) (lf 3154255887)) (node (lf 4228128791) (lf 62128917192783) (lf 3195211) (lf 4228128791)) (node (lf 3288703013) (lf 6510321741) (lf 131954818023496) (lf 3288703013)) (node (lf 32988704571412) (lf 7584161833) (lf 32988704571412) (lf 32988704571412))))))
set_option maxRecDepth 65536 in
private def p2505761 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5e14083970695 0x16562b583f30ad9 0xd322cbc46b0915 0x117c19f45998662) (w 0x90c0be459b88f6 0x117c24542418482 0x1f616d807c8b3b 0xd5a2cfc0ab03f5)) (q (w 0x84407645a1877a 0xd32076c0f301ea 0xcc41a045a388ce 0x169e235847e8b4b) (w 0x16a61da828906b1 0xf322d5c52d09fd 0x80c2ac45ad8942 0x14f42d8c5630b5f))) (q (q (w 0xd76146835c8b67 0xd622dac45f090d 0x7740be45b7851e 0x16ee19483d28b73) (w 0xaec26f850d0a05 0xa3c00645bd82ea 0x5d425b84e08b7f 0xac416982b289c3)) (q (w 0x49c092857485a7 0x170e19883428b83 0xd0a2dbc3b10b6d 0x137c0ba45c588ce) (w 0xdc416c82c289bf 0xb661e883d305e6 0x32075c0eb06e9 0xf12179c0c9018e)))) (q (q (q (w 0x89c23f45c78742 0x3821c3c3870b93 0x2c400645cb80d6 0x2cc07345cd8166) (w 0x174608e83c28b9f 0x10ac15d85ab0a41 0x16ae29484ae8a43 0x53a2e9c00509b6)) (q (w 0x6440b845d582a6 0x14020c6c417031a 0x64615d80050b56 0x12d20d7c1af0105) (w 0xec0a744b5896e 0x12de08e8250829f 0x16ae25584ed04d1 0x11ea2ebc2bb09fa))) (q (q (w 0x118c1a145d988d6 0x2ac23381fc8bb7 0x177e109825c8bbb 0x94a2f0c21f08fd) (w 0x100415445e3843e 0x179e205847c8bcb 0xf122f4c40102b9 0xc3c1e245eb8612)) (q (w 0x17be22f83408bdb 0x12be25884af0009 0xf5a258c4670681 0x12c40fe45f1826a) (w 0x17d627085268be7 0x11ea2fbc0b901a1 0x146c20745f9859a 0x17ee15d84fd0956))))) (q (q (q (q (w 0x5d22f2c3090bc9 0x2ac2f945d38ba6 0x2ac23081fa8bfb 0x5d22f0c5e1043e) (w 0x117c23d44db89b6 0x140415d45ff8682 0x180622f847e8a03 0x17140fe4603867e)) (q (w 0x181e05581fc8c0b 0x122a2e3c1170b8d 0x12a4002460988c2 0x16ac25444ab8956) (w 0xe0c1e144a9800a 0x16ae1c083c28707 0x35a305c239049d 0x118423f460d814e))) (q (q (w 0x174047460f83f6 0x184e05681fa8c23 0x122a30ac5f50855 0x89423e46178472) (w 0x1cc30846198816 0x846108822c8c23 0x185a116c06f01cd 0xe2c2d24617875a)) (q (w 0x116416b84528c37 0x17a602985e885af 0x902052c0a50c35 0x187612d826103c6) (w 0x121a30fc38b0681 0x10ec0be46218836 0x18961d883568c47 0x189e114822b02f9)))) (q (q (q (w 0x982277c52d09dd 0x10a42de4629825a 0xe2c23f462b884e 0x18be23584868c5b) (w 0x18c618d83b507a1 0xec61d8838d0799 0x97a319c0650b9d 0xca422c46358352)) (q (w 0x18e61d685968c6f 0x18ba01ac03507d9 0x12d4002463b8836 0x18f614882b2896b) (w 0x126a31fc3b706b5 0x11ac30b46418832 0x190e19482b28c2f 0x8ba322c0ad0c3d))) (q (q (w 0x12220bdc17702f6 0x88c2a5422f88d6 0x192620485d68c8f 0x6ba03ec01d00f9) (w 0xd7c2d44037806e 0x16a60918610835f 0x12259c4b30009 0x135c0ba4005895a)) (q (w 0x135e26c8174895b 0xaea0bac4dd02e9 0x13fc15d44d989fa 0x13f628182ba89bb) (w 0xf5215dc5050575 0x14541ea44ff8a22 0x141628983d48a07 0x12b21eac50f07a9)))))) (q (q (q (q (q (w 0x14ac26c44ad8a56 0xf5629583d489b3 0x12264c52d0991 0x14b426b40058a5a) (w 0x137629684dc89af 0x134a265c5290995 0x14a427844d38a52 0x13de29484f689e3)) (q (w 0x13fa287c5290a31 0x148c0ba44ff8a52 0x13ce28684f282eb 0x142a27cc50d09f1) (w 0x1434259450b8a1a 0x13f628684fc8967 0x1302267c4eb099d 0x13ac26a44c189d6))) (q (q (w 0x131627584c489ab 0x174a275c3b90585 0x4e4286c1ef03da 0x1142288c20103f6) (w 0x13aa228c411064a 0x87430544eb8766 0x114e21884528a27 0x14561dc831b0791)) (q (w 0x97a28cc4310929 0xccc0c845238486 0x17140fd4529866a 0x5140a385d28a57) (w 0x78c0ed817c828f 0x76e118825882fb 0x14b617f83070575 0x94a308c3950785)))) (q (q (q (w 0x4a42a5464b83a2 0xccc1a0464d8a6a 0x17de08685f68c9f 0x3421bcc3790c21) (w 0x1682308c0a10176 0xc1c1e346518512 0x194e11d848a860f 0x195602180bd01a9)) (q (w 0x11fa32bc381078d 0x674244465988de 0x674246465b8332 0x12b4271465d8332) (w 0x136428341d783ae 0x120a283c31109c7 0x85c32c465f8302 0x198e01683e28cc3))) (q (q (w 0x198a306c04b0c19 0x10c422c46638056 0x199e074810a8ccb 0xf9a24cc4310931) (w 0x19ae2188669851a 0x93a336c0530551 0x199a10bc2170466 0x60c32f46678336)) (q (w 0x126c21884a68cbf 0x8d412844a7892e 0xb14164859a8cdf 0x6ec0e284de8ce3) (w 0x19d6199833e8ce7 0x127c33bc241092d 0x79412084948cf3 0xa34159467b893e))))) (q (q (q (q (w 0x184430684ae8cfb 0xa24161460d8caa 0x19fe18c82b28cab 0x1a0615980190555) (w 0xab20dac1b5087d 0x186030826d0646 0x14720e0c1c10cdd 0x9b6207826909e6)) (q (w 0x19be1a08189002a 0xd5a341c39f0789 0x10641f046858776 0x1a1e23f845d0936) (w 0xf42344c21f08f9 0x16c006468b862a 0xce01980348d1b 0x39a01ac41108b5))) (q (q (w 0xf7a347c0b300ba 0x39a13bc41d04ee 0x121a018c0e30062 0x132c28046918842) (w 0x1a56194845a8d27 0xd7c34bc32907a1 0xda41b583408d33 0x17b608d85ec86d7)) (q (w 0x1a6e194835f0791 0xf9a34ec32d079d 0x124a34fc4390516 0x1ec07646a18862) (w 0x3b608b83c280f7 0xf3a351c1cf04a1 0xe41ad46a5825a 0xa541ac46a786ae)))) (q (q (q (w 0x124c0da8496852b 0xa440a683ec836b 0xc7c13582ac8d53 0x1ab620d822e8d57) (w 0xb0a357c115049d 0xf222dbc1af0b6e 0x32414a46b1876e 0xa3c35585b6852b)) (q (w 0x105a2dbc05b0192 0xecc1ba41938326 0x105e03282ac86eb 0x11322f3c2210bcd) (w 0x1132186c1d3061a 0x1e404846ab83a2 0xc5e18b84588d67 0x39235ac3290569))) (q (q (w 0x43c289405b80b6 0xd9403780e48a27 0x1ae626981488d6f 0xd3a0ecc1d90b71) (w 0x10c41f745b98662 0x9de1fa827687df 0xfd605180af0969 0xb0a35dc3810c05)) (q (w 0x163a35ec315063e 0x7ea35fc3f707fa 0x11ac1c3450d8a1a 0x1b06112847e870f) (w 0xcc4361c0bf0699 0x7e40c384828d8b 0xb8414346c7844a 0x8e42ce834c8d93))))))) (q (q (q (q (q (q (w 0xd322cec0bf075a 0xe042d245b58b6a 0x1b36207847c8d97 0xc5a367c29f0781) (w 0xd942dd4317886e 0x8b61b2822c8b77 0x382183c37f060d 0x9cc15846d180de)) (q (w 0xd76063835c8da7 0x1b56098832d07a1 0xd720c9c2dd0325 0x127428a42dd86c6) (w 0x70608c81c086bb 0x19c228ac3630b6d 0x127434e45b78712 0xedc1b086d48ce3))) (q (q (w 0x1b5e23183408d3b 0x2e0058007016d 0x2de15d837d067d 0xcfa36cc4b50952) (w 0x14c236dc3890bf2 0xfc236ec1110236 0xe041e043f18c46 0x65c0d1844c8c47)) (q (w 0x1a4622f86908347 0x121a312c28d0c49 0x16d236fc4710746 0xd322dac0bf075a) (w 0xa1a370c0bf074a 0x7b42cf46e389f6 0xf1416383c28b3f 0x1abe11c86ae8dcb)))) (q (q (q (w 0x42a373c27f07c5 0xfd415d40818102 0x1bae25584b88dd3 0x12fc333405780ae) (w 0x199e25984af09be 0x972314c6270c51 0xd841e946ed8252 0x1d404646ef8266)) (q (w 0x140a0bec05d02fa 0x1bc613d827d07ea 0x183a379c0bd095d 0x184a37ac38b015a) (w 0x9940c8421d843a 0x17461c085d08c27 0xa1a361c3ad0d85 0x140237bc50109ee))) (q (q (w 0x26407346f989fe 0x44c06b409981ca 0x34a37ec0510df7 0x102c2de46ff8156) (w 0x1b8e25a86e28817 0x38609185cd01c1 0x48e10a821b09c1 0x1c060f681ef028d)) (q (w 0x11ea375c6eb00a9 0x57a381c46d06fa 0x107c2de470580a6 0x1c26235847c8e0f) (w 0x7e2385c0ab0a55 0x109c243470d83da 0x138c189439d873a 0x1836306850089c7))))) (q (q (q (q (w 0x56a387c32b0795 0x108c26d47118272 0x1c5613185c28e27 0xf1a38bc1ed041d) (w 0xb1c224437f86fe 0x1b6a38cc40908f6 0x11741f0471b8662 0x67c0d283e08e3b)) (q (w 0x44608883828e3f 0x12ba1c1c28f0559 0xba42264721815e 0x10c06080d28e47) (w 0x9c017815c8183 0xb8c2264725850e 0x1b24391472785d6 0xb425a84fb0e4a))) (q (q (w 0x1b2619885990696 0x2de27a8269016d 0xd2c391c2e90c5d 0x11b423f47258752) (w 0x65c0a4472986fa 0xb0a395c15b02be 0x1cbe1c6872d871e 0x56a398c231045d)) (q (w 0x11bc3664733805e 0xdf426c85bd0a36 0x1cde237847c8e6b 0x15a226ac4d50e55) (w 0xc5c16147398942 0x4415184a88e77 0x4415185d68e7b 0xdac1a780d305ce)))) (q (q (q (w 0xd041a182cb0b32 0x16f239fc0bf0662 0x1caa3a0c62f05d2 0x135c17584d107be) (w 0x56c0af81970b7a 0x165c0d287408e87 0x2ac39f47418c5e 0xaae19482aa8e7f)) (q (w 0x140a3a2c3b30585 0x13560ad83dd09aa 0x16342c483ef0b15 0x99c13a81908a07) (w 0xa040a285bc8323 0x1ae635c84da8e8f 0x136a3a4c3ed0b1d 0x86c100474b837a))) (q (q (w 0x604100474d826e 0x11cc3294181826e 0x60432e84da8ca7 0xba423882ba8cbb) (w 0x57a3a7c48d0916 0x8f426d81370e7a 0xb2c329865d0e9e 0x12d425783410686)) (q (w 0x1664198834b005a 0x1d3e1b282aa8cbb 0x1d46151827b0e55 0x7ec1be82190e81) (w 0x4e409b865d03de 0xd041a182cb0696 0x8943a0465d8662 0x7f410081ed06fa)))))) (q (q (q (q (q (w 0xd0c165834b0cba 0xdba32ec3310682 0x414174850106fa 0x11ac2cb862f0db6) (w 0x197405780a3095e 0x1664198834b005a 0x1d1c269872a820b 0x122a269c15b09b6)) (q (w 0xd02239c4730412 0x10c41f3465d8702 0x1d1e3a884a88e83 0x7043a886eb02bd) (w 0x12cc26d84d10ce6 0x1d4e01684af000a 0x4e4254837d0321 0x13443a347558596))) (q (q (w 0xd041a182cb000a 0x1664198834b005a 0x65c1be84d28e8f 0x440ad815f0302) (w 0x1d540fe81ed0e8e 0xb41a083430596 0x6062cc83310696 0x9ee13a827b0df1)) (q (w 0x175c276828107a9 0x11dc234827b04d2 0x30c0c047478596 0x46412541818b32) (w 0x136c0ae82350dd6 0x51c25984af0ce6 0x7240df84da8497 0xe241be85008393)))) (q (q (q (w 0x71e0e3874a8eab 0x7cc339818b0495 0x56a3a5c4b303da 0x136c0e381970dd6) (w 0x8643864757895e 0x8cc11a84da8e1b 0x15e43a785708eb3 0x5223adc5750a7e)) (q (w 0x19cc0ac824d046a 0x83a3aec1ed03e6 0x19ca216c42d0e3a 0x1d64207824d0e6e) (w 0x4dc3ae81f88e6f 0xba414086ab0e6e 0x1ca41c482bb05c2 0x147c25984af043e))) (q (q (w 0x2bc00284d107ea 0x93239bc095005a 0x6443ac84750ce6 0x4dc0fa81f708d2) (w 0xcc437882650ea2 0x1426884b3095e 0x3dc2164673815e 0x93c0b9815503a2)) (q (w 0x7dc3ac824b049a 0x254257813703ea 0x86c10a875282ab 0x1b8c0aa874b03f2) (w 0x12a415b82cd059e 0x149c04a80af0ce6 0x1cdc19f802d07ea 0x68408541558662))))) (q (q (q (q (w 0x6640854173833e 0x67e0b981590336 0x2060cf823f0101 0xcc41a582750ea9) (w 0x42a0cfc0af095e 0x71c0cd81990242 0x69c07f808a8337 0x1fe0ae86eb00fe)) (q (w 0x22609080fd0111 0x3f60a3875702b1 0x62c0e381210101 0x7b40f980e901fa) (w 0x130c25f84bd09ce 0x2140854081895e 0xf743758159010e 0x824105846909aa))) (q (q (w 0x2240b94085841a 0x130c03f8157010f 0x484333407f895e 0x136c03f81c70332) (w 0x1c4234846f01d2 0x12fc25d813703ea 0x1fe04a84af0986 0x15942dd83ef0a89)) (q (w 0x140c3a4810d093a 0x1b240a0814902e6 0x9cc07481c702b2 0x1bac2b784af097e) (w 0xb400284d10e56 0x1c342cc83310696 0xba4140850500fe 0xe241be875505c2)))) (q (q (q (w 0x12cc2578377033e 0x5540168095015e 0x2b42cc83310696 0x66c043815c80ff) (w 0x11a41b6847509b6 0x64409b81f500e2 0xa7c37882650ea2 0x12ec05683310546)) (q (w 0x1426884af0986 0x1c604a802d015e 0x3f2043c1f70905 0x2040fc8085044a) (w 0xb3416786e3010e 0x1c425482b70572 0xb4057807f067e 0xcc41a58155012a))) (q (q (w 0x41439f80ad0b32 0xb2c25440718302 0x120a03fc3410686 0x1b3c19f4081859a) (w 0x216198834b0702 0xfd417082c5016d 0xd0419f83c1015e 0xd2c01680850702)) (q (w 0x1c4042c3310b32 0x99413e819080e3 0xd3c06283f48113 0xcc413280890576) (w 0xd9434b40958146 0xeac1d28094816f 0xd3c0138732820b 0xaec1fa810b818a)))))))) (q (q (q (q (q (q (q (w 0x50619883ab074a 0xaea0a4c0c5069d 0x7bc25a81558756 0xaec06184b482e7) (w 0x7ec3a3834f0756 0xdac1a0838902e6 0xc4a061c3310686 0xaa40ae81bf037a)) (q (w 0x9f402385090286 0x50e2eb84dd0b7a 0x13c428e81c90d99 0xaa40ae826909e6) (w 0xb8c1a780230056 0x7b40f8814305ce 0x5ce085813708c2 0xf9413484f30a09))) (q (q (w 0xbac011802b0552 0x50c234834f05c6 0x7ec10c84770e8e 0x30c085813702e6) (w 0xdac1a083890702 0x1d0a061c3310686 0x7b4112819709a6 0x8040ad815f08ca)) (q (w 0x409c801103fa 0xd0c1b583890186 0x502061c3310682 0x118419e8481059a) (w 0x5020a1c1f503e6 0x50c19f81418712 0x50e061833103ea 0x22a0b9c43107d1)))) (q (q (q (w 0x1541a781a10202 0x1d5c395828702b2 0x86411284df01fa 0x12e4259808703f2) (w 0xb3c00284d10956 0x9a415b82c5059a 0xfd427a84fb020a 0xcc40a180a3015e)) (q (w 0x175a002c0c3067a 0x120a02ac0af020a 0x11a423781c9081e 0x13cc27883d50a3a) (w 0x5741f2826909da 0xd3c011802b0552 0x15417382e305d6 0x7dc09b833d015e))) (q (q (w 0x1ca404083310216 0xcf4002810b03ee 0x1c406183310286 0xfd40aa40058e7e) (w 0x6ec0e887348057 0x40c12940558712 0x1561d58055049a 0x6f40cc81210211)) (q (w 0x11a423785bd01d2 0xa14014815d09fe 0x3141a78027005e 0x1d5415d84c50982) (w 0xe241b483810662 0x7dc01580550756 0xda41c48141026e 0x28c0a18005067e))))) (q (q (q (q (w 0x1914038873f0186 0x9f40a440058662 0x600085d70053 0x112421781bf089d) (w 0x494099855080ab 0x20603786b480e3 0x902043c4130481 0x22e12d826103ba)) (q (w 0x1694061c0ab0a79 0x3f6002855881d3 0x8b42bf8105067d 0x1554092839b0b16) (w 0x2741018331015a 0x42e05680708213 0x5a4229805902a1 0x90409e841302e2))) (q (q (w 0x90c0f4849f0406 0x7a41cd810b04be 0x3f41018109093e 0x1ce4045410981d2) (w 0x25432484830426 0xeac0578331067e 0xe6c0858203074a 0x25607480fd0212)) (q (w 0x4cc11681050b01 0x25419f839b0b1a 0x3f41018331013a 0x2562b185a501d2) (w 0x3a612081d904bd 0x120a07ec073003d 0x11840fc4105843e 0x11842f881f88213)))) (q (q (q (w 0x87c085c40708fe 0x25419f8263020a 0xd9436840958662 0x85410d84de8243) (w 0x50e084847e8283 0x5261b2806f0c85 0x14ea040c3650101 0xd3a0a8c0ab015a)) (q (w 0x37e05c80df0da6 0x3a20aac39b0ad1 0x128404582290456 0x3a639f853c8117) (w 0x15642a5808b0ac5 0x16c41df854b0b82 0x4cc093854c8117 0x22e002808a82d3))) (q (q (w 0x152a0c0c0e902aa 0xdd4161418b824e 0x32c16983150136 0x1bc1b281210566) (w 0xd3c139827d0aca 0x2740158021018a 0x12d2015c3310692 0x8040f780170002)) (q (w 0xaec015834303f6 0xcc41c4821f0756 0x6040c5836906ee 0x156404a815501d2) (w 0x15bc04a838b000a 0x4362853c8003 0x21600080848057 0x1fa04ac46d06dd)))))) (q (q (q (q (q (w 0xd0c0f780170112 0x1ca419881fb0402 0x21604285688137 0x21401580ad0115) (w 0x21430d808a818b 0xcfa045c0c50056 0x9d404480c58eaa 0x72c3ac40cb8662)) (q (w 0x3a608c8253049e 0x14cc09383650b95 0x14c20aac5490aba 0x1592098c1270262) (w 0x3a40aa81310242 0x12bc065809d0172 0x1ca404d80a3015e 0x141988645043e))) (q (q (w 0x1664198834b005a 0x214015808b0002 0xae1d680018ade 0x2161be827b08d1) (w 0x12d2045c2670c25 0x122204dc0a10152 0x11ac04240cb8846 0x1adc2b240858662)) (q (w 0x55632d824c81d3 0x21604481ef0109 0x8040c380170275 0x9a2044c21f08fa) (w 0x12bc3aa4181802e 0xcfc05180af0317 0x3a42b441918686 0x16cc3ad853d00e2)))) (q (q (q (w 0xa1c044863b017e 0xe0404284cb09ee 0x2e419e837d0eaa 0x9cc322846b0e36) (w 0x18bc174819104c6 0x1c6198834b005a 0x11cc05180af0ba5 0x1c42d383410d82)) (q (w 0xd2c317802d034a 0xcc423585970b32 0x60158001000a 0x1562015c1270241) (w 0x4ea000c0050002 0x7a002c1fb030a 0x1c61eb801f8326 0x180a042c3930c81))) (q (q (w 0x4a412c408984c6 0x616204840a81d3 0x64631980990019 0x64e22782e50895) (w 0x666208826b07ad 0xfaa0aac23702a9 0x9bc1eb419b8832 0x9bc00f819f827e)) (q (w 0x5c295401f827e 0x69e1d685988343 0xab200fc067003d 0xdf42de41bd85ea) (w 0x2fc0d341c78712 0x72e10981da834f 0xca40a482d90101 0x74e0e9825283b3))))) (q (q (q (q (w 0x158a0edc32108b5 0x189c13041f18c2e 0x9cc0cd41f5824a 0x7f410d813a8337) (w 0xc94161420983f6 0x82623282088417 0x1562106c46507bd 0x81a125c56d07fe)) (q (w 0x7bc03f420782a6 0x96e02980d680ff 0x50212fc0470bc9 0x107438341418386) (w 0x99e09b81f884c3 0x1a72134c35f0c49 0xcdc3704275893a 0x7661b281d884f7))) (q (q (w 0x1b6206ec0dd01bd 0x9c39e40df8a52 0x5f6097817c804f 0x35a13ec2270de9) (w 0x98c3a7405180a2 0xade09c81fc8547 0x154a162c0ad0a95 0x70c27042cf815a)) (q (w 0xfe42c841cd839a 0xf6c1a542e18ac2 0x15fc1f9857c85d3 0xc4e0f781fc85eb) (w 0x94219bc43508b1 0x7ea0a0c24f0282 0x5fc129424f83da 0x158a128c21b0402)))) (q (q (q (w 0x3ac161434f8b3a 0x7400c808e86d7 0x113420687128033 0x14040e48305089e) (w 0xc16289854a8393 0x9160bb81790489 0x76217ac6bf05e9 0x5d427441d98266)) (q (w 0x121c0d2842a82eb 0xd3401686f686db 0xc242b6402d8696 0xc8c18c82c2869b) (w 0xab634682ac86df 0x12321bac4030ac9 0x4c09d43a5847a 0x15b41fe85648027))) (q (q (w 0x15e41f985768757 0xf6e095870e87ab 0xf761db835f06ad 0xf9a1e7c12b079d) (w 0x128c35243df8866 0x40c08380d087d7 0x1a0400641078156 0x102e05580d087df)) (q (w 0x103a206c4070d11 0x53c1f3442b859a 0x6b431a414f87d2 0x4540898536885b) (w 0xd7c1448356885f 0x8f40654289876a 0xd7c1da868a8867 0x10d42fb81ae886b))))))) (q (q (q (q (q (q (w 0x10e414983e6835f 0x18bc0cd834a886b 0x1d0401d81728337 0x99e11282668077) (w 0xd0401180110a51 0x10e606880d7068e 0x61223ac0010ae5 0x932236c46f08da)) (q (w 0x10341eb4481843e 0x8040fd813508c2 0xd841e8440d843e 0x12a60518720890f) (w 0x28c255c3350681 0xf0408183c6896b 0x12ee1cf83c08973 0x121e25083b7090d))) (q (q (w 0x12f613284090b35 0x11de230847703f5 0x12fe1c586010c3d 0x12ca25ec3890979) (w 0x1bfa050c0a10152 0xe6c1e044c180a6 0x131609985ac8987 0xcfa268c49d0d41)) (q (w 0x108431744d38662 0x2b42e244d58e4e 0x12c40ff44e7843a 0x73c08c825283ff) (w 0xc0e181837e8963 0x232149c29307bd 0x4a41bfc09105e2 0x13a60e8848087bf)))) (q (q (q (w 0x13b60c4818304a5 0xc42278c4030e09 0xc461e383c305c6 0x3ce079821101e9) (w 0x47e111811f04a5 0x170c108c2630819 0xaae14682aa8447 0x67c15a831f0319)) (q (w 0x464351418d84de 0xc7e24e8664833f 0x10361c085b7078d 0xb0a0edc41503b5) (w 0xe3c03d44f385aa 0x6dc041407b857e 0x13d621081c6836f 0x19418c81bd0b51))) (q (q (w 0x6f6313825c80cb 0x7d6092852303e9 0xd212ec4190c5d 0x46c1e340358642) (w 0x13de1d085ea8633 0xa6e34286a70535 0x12ba0dbc2f7036d 0xa6217bc04d008a)) (q (w 0x168214cc7410076 0x542eb42ed85da 0xfb227dc33f0682 0x10f4220828d0362) (w 0x7ae0f586ec8363 0x3b21b6c36d0915 0x127c24c40ed8742 0x110609583ca887b))))) (q (q (q (q (w 0x20a24cc2fb0d05 0xd4c24d41b38366 0x24059807a86a7 0xb6c1384009824e) (w 0x1184133401d803a 0x6942fa407b8bce 0x1b7c2cb836d08e6 0x1bca138c46b0746)) (q (w 0x100c15342db8176 0xdf404a42a780a6 0xda429040958666 0x12240ce844705d6) (w 0x1a24168824d0916 0xda610f85a708d6 0xad208fc1cf023d 0xcb41e743218642))) (q (q (w 0x4ae09586708747 0x884126818308f9 0x5e60bc817c8307 0x121a0bec4a303b1) (w 0xd7c15541d98266 0xaae064800c849b 0x722033c0670319 0x6ac041418d8802)) (q (w 0xaca047c091011e 0x15aa0d5c06f06ca 0xac20e4c56507ee 0x27400680390e2a) (w 0x39404c80e700ce 0x4cc1b2806f0406 0x19e12580008073 0xe600080390495)))) (q (q (q (w 0xb2c06980270b71 0x80e2e183310682 0xb9c2eb424b817e 0x16e410185990006) (w 0xb2c14e8003817e 0xcc41a0837d0686 0xe406180390a7a 0x80e05582228073)) (q (w 0x98c19e810b0209 0x1f40794105843e 0x3ce34f874480fb 0x1aa4122843f0935) (w 0x7c0bb836b001a 0xcac1e6807d094a 0x6ac1698377062a 0x98c1398393067e))) (q (q (w 0x2e406e85b90b32 0xe4198822d0242 0x7e033806f06ca 0xac4148822307a9) (w 0x2cc2e1800d04c6 0x400f809d0162 0x19c03783650072 0x19e13e854a803f)) (q (w 0x87c0e9401f803e 0x4342a685550262 0xe400f827d024e 0xdf4001853e803f) (w 0x170c1a082230596 0x7c14e80c30662 0xea43aa40038072 0x9cc131833f0696)))))) (q (q (q (q (q (w 0xc19881490102 0x143c01cc53d003f 0xf642218153080a 0x1f60018001053a) (w 0x151c06ec0f309a1 0x42e1d984d081e7 0xa2c16181218ade 0x66403e80f30292)) (q (w 0x7c2b7407d8006 0x7c01c8546803f 0xc7c0b08172803f 0xca403e801f0073) (w 0x110c0a984050a1e 0xf6414e80010006 0x1f6055824a803f 0x53403e80930019))) (q (q (w 0x66a03ec13f003e 0x2ac2f987550752 0x101428780938662 0xa74000844302a6) (w 0xe403e856f07b2 0x7c0018329026a 0x66406e856e8073 0xd2a03ec0030072)) (q (w 0xd9c38d84dd0752 0x9cc14582c308d6 0x59c15740dd8662 0x98c25181e90c52) (w 0x9f42e185630a96 0x52c05583290406 0xe40cc807d01ba 0x54c2028517003e)))) (q (q (q (w 0xa7400080030886 0x1c6c0c0403987b2 0xe4049846b0b86 0x145c277850f0156) (w 0xc2218153080a 0x7c1ec829d0002 0x4cc05b401f80fa 0xeb401640398946)) (q (w 0x1c6c1ec829d00fb 0x24e198872508d6 0x1ca4381818904e1 0x110c19887250126) (w 0x19d2049c3d90006 0xdf439487030cde 0x15ba06ec3310572 0x3ce04982c30d3e))) (q (q (w 0x11541f481a9029d 0x4c4218856e8263 0xc19480f30822 0x24c0908093003e) (w 0x1c9427d401f8006 0x5f40f840938e36 0x14f42b583f90ab2 0x69c00f80030002)) (q (w 0xe341f540f38ade 0x484322853a8243 0x4861d983290072 0x14e4093811f0aa5) (w 0x15141b286d5016e 0x12bc062411f87f2 0x124157861104c6 0x14d421780d5007a))))) (q (q (q (q (w 0x152c1c683eb0256 0xc1948331014a 0xa141d985b904e6 0x15ac07985b90502) (w 0x180a024c0bf003e 0x49c13183770c8e 0xd9405b80810792 0x124090853d0ac6)) (q (w 0xecc2b583f90ab2 0xcc400080f3093a 0x12600f80030652 0x2962bb83f90ab5) (w 0x4b42a386170a7d 0xba431740b7824e 0x30c1118562818b 0x12742b740f383d2))) (q (q (w 0x1cec2b741218006 0x48400180350092 0xd62ac800301e6 0x7a41d6825d0c6d) (w 0xc2ac834f0946 0x15aa01ac0350a7a 0x401a80f387f2 0x9cc1514035803e)) (q (w 0xe4c1bb834b067e 0x128c09980390b76 0xddc1ae40398662 0x98c135833f0586) (w 0x9cc0a4874f05c2 0xc198834b018a 0xd41b28049003e 0xeb42ab41218002)))) (q (q (q (w 0xf241e5849d016e 0xc19483770716 0xe4c01a8365019a 0x20408280a4816f) (w 0x2dc1a0833f04c6 0xc19880390242 0x2960008035003e 0x2e404e802b059d)) (q (w 0x9cc13185b90b86 0x7c00181490102 0x24a015c0a5006a 0x47c24e82e108d6) (w 0xcc40008393016e 0xac2af8035019a 0x110c06e801f014a 0xb2015c29d0006))) (q (q (w 0xcfc161838905be 0x9cc3a7826304d6 0xcc406e802b0696 0x1240018443053a) (w 0x15da015c0a5006a 0xd4052802b0072 0x2001c003003e 0xa64001801f8392)) (q (w 0xae00183490772 0x401584d10391 0x1284352402b8006 0x401583aa805b) (w 0xeac000402b8006 0xe637c8468806b 0x147c2ec86c1081d 0x2bc05183f50316))))))))) (q (q (q (q (q (q (q (q (w 0x25c045404988d6 0xa841be85b90072 0x1c6c19885c30682 0xcc401440818002) (w 0x1c9438d807c8053 0x1f62c080dd08d6 0xd422183310052 0xa61ec80030056)) (q (w 0xcc4392846b0101 0x24e015856e8103 0xf6422180490101 0x11ac38d83310e4a) (w 0xc01a80290126 0xd4221833100fa 0x7241ec80030056 0x11fa001c0030002))) (q (q (w 0x9ac16140298702 0xae126829304d2 0x185201ac0030ae5 0x18ac0d2844505ca) (w 0x1262cb862f0782 0x1f618e83b50795 0x18ba040c2e70e45 0x1ad2049c2e505c6)) (q (w 0x21c28c409785b2 0x21e0f4849f08a6 0x67a051c49f0cc9 0xe7c27e40a58472) (w 0xccc19a808a816f 0x16a05cc3470682 0x18fa02dc0c906c6 0x138a08fc361018e)))) (q (q (q (w 0xc62090c37d0712 0x2142264131861e 0x16c0c840858782 0x5141f0405b86c6) (w 0x1ac0704145883e 0x134a070c359051e 0x103c38141498702 0x71a0a6c51f0576)) (q (w 0x11441614161837e 0x59e218810b093a 0x35c06a80bd0135 0x184415d850105ee) (w 0x3861b180e082fb 0xde4181849902f9 0x65c0ce83e482fb 0x62e05f83508303))) (q (q (w 0xe141e082c908f5 0x5f608b817c8323 0xe9c08183af0c19 0x4400b815e8207) (w 0x6e00d800c82bf 0x6d20ccc4190e61 0x10c40a7419b8582 0x67e16585f8829f)) (q (w 0x17ea0d3c31b0585 0x122417585bd0196 0xeec0cd40cb8b2e 0x6ae10c86588353) (w 0xab20e4c2cd04d9 0x74e1b182dd051a 0x16ac206839f0871 0x7c608b80ab0702))))) (q (q (q (q (w 0x76a101c6ff0a8d 0xdc41e941db83ca 0xc2a7422387a2 0x9160018584845b) (w 0x64402480f90129 0xe842cb84730786 0xe042ec818908d6 0x3e60c382008093)) (q (w 0x16f20c4c2250e12 0x169a125c23b047a 0x167a0e5c5970396 0x4143014215842a) (w 0x9362308688820b 0x7ea12ec6290a95 0xca404b424d849a 0x88c39683d2812f))) (q (q (w 0x9b62db85bc8447 0xe0410f81050c1d 0x9c6063835a820b 0xf32140c2ab06b5) (w 0xa2e2a681690e5e 0x18f2140c2710501 0xc9c22040338066 0xa462108184851f)) (q (w 0x112c22782c704c1 0xf4409383908533 0xa8616082bd0792 0x16f2151c21f0d5d) (w 0xedc0da42ab8666 0x104c33c41b58ca2 0xabe37480b8855b 0x1261c080490b4d)))) (q (q (q (w 0xa6e16083bb0535 0x94c344817f0211 0x762084c21b09da 0x17741a1417f85da) (w 0xa6a008c011001e 0x2c018429b86c2 0xebc1d3824a8017 0x2bc0d082008497)) (q (w 0x3fc08085968343 0x3f605980fc8563 0xada15cc1370401 0x9a40cd42b7814e) (w 0xedc1e886990d7a 0xa3420b81d28337 0xaf6146835683a7 0x4ae1d9838d0255))) (q (q (w 0x33c25786e50a01 0x89c31640cf814e 0x76416a84c4858f 0xb4420742c9876e) (w 0xb2e10f847f0d12 0x11f20ffc13503fd 0x89c2a542cf88c2 0x11940a2850c85ab)) (q (w 0x8040fd81370272 0xb6602786fa828b 0x7f2170c6930275 0x194a0abc1570e02) (w 0x84438542e38742 0xb9610f80ab0423 0x188a0b3c29302cd 0xbf422442938612)))))) (q (q (q (q (q (w 0xe9c1d782ba85cf 0xccc132869285d3 0xd041a380170276 0x2e200bc0ab0bfa) (w 0x119c10e42658952 0xafc197421d868a 0xd7c1ed42bf8582 0xa0c10681f88583)) (q (w 0x132c05784a90276 0x5140a386e683f3 0x11940f681ef0272 0x5161fd81fb0402) (w 0x159a0f7c3810bfd 0xa0e2b4820d8006 0xf72175c3610515 0xddc2e442ed851a))) (q (q (w 0x2b6056821c8607 0x15920b8c1710ab1 0x4c429a421d869a 0xffc00041318ad2) (w 0x16602c8558861f 0x5e404882f10105 0x174097817703c6 0x20c0bd8258825f)) (q (w 0x23404882f10366 0xe3c19286ee8107 0x5b60b6855882ef 0x12541218087029d) (w 0xb0a043c49f0862 0xdcc279414f85a6 0x3d407883df0122 0x246039825504ae)))) (q (q (q (w 0x5fa078c1e50329 0x45429d417986c2 0x14b4341410f821e 0x47410d81230b7a) (w 0x5ee24e86b08247 0xaf20bfc38f051d 0x17407e4195877a 0x3f61af819a80bb)) (q (w 0x74a0cdc3610591 0x1c09741b386c6 0x4be2118290800f 0x4820e9c21f0499) (w 0x11ac0aa41218702 0x46054801082ab 0x1562054c1dd0ab1 0x7842ac41dd83be))) (q (q (w 0x7860f3855883bf 0x15620f1c1e90ab1 0x5942ac416382c6 0x1a6034855882cb) (w 0x1562036c06d0ab1 0x18c2ac406f80de 0x17e02f855880c7 0x15620a5c14b0ab1)) (q (w 0x4fc2ac413d827a 0x5be0b78558827f 0x8120b5c16b0ab1 0x2ec17b415382a6) (w 0x7a62d781f483cf 0x7f20d6c1ad0ba9 0x3e05380d3001e 0x12ca03fc46700fd))))) (q (q (q (q (w 0x1c2050c0a10956 0xaca053c13f04de 0x107417341fd80de 0x86e17e8500840b) (w 0x7b4386801303f5 0x4e26484d70432 0xfba126c23906d1 0x19a40d882ef0066)) (q (w 0x27c1894033851a 0x654342814e8363 0xce16e8032829f 0x173212ac26b0641) (w 0x95e07180e500b2 0x93a003c075000d 0x10a411740758432 0xeec1564237846e))) (q (q (w 0x118c331424f8586 0x14c06983410172 0xd74105428f87ee 0x5ee1b0829b02f6) (w 0x77e20981df08b5 0x5a105c31b0541 0x153439782df051e 0x2ac3078227044a)) (q (w 0x19541ee422786ee 0xa3e34d838f071a 0xa460d4819b0585 0xa0419780070ced) (w 0x5e41b081d90336 0x5e41484007876e 0x5e414d82c283b3 0x14ac10980f08543)))) (q (q (q (w 0x104c1eb8263003a 0xa8209ec0c3027a 0x4b40de42ad8336 0x28c16b81a6837b) (w 0x28e218810b03c6 0xb0a085c41508ad 0x4cc31883b102ee 0x19e40ed824e82ef)) (q (w 0x78c18b8695076e 0x164031800c834f 0xdfc01b808c80b3 0x7740b8816f031e) (w 0x5f429e406380d2 0x822034c5690aca 0x136c13b81f90996 0x159a0bec2610b7a))) (q (q (w 0x73415d418f8002 0x76e17d84ba839b 0x15a40eec1050ac5 0x70c10b817c83f3) (w 0x1ca40d085e30212 0xbd42b684bd043e 0x4fc044805c8213 0xa5403e800d06ee)) (q (w 0x49c1b0817f0586 0x42408c853480bb 0xa6c1db821f00ba 0x9f42a5856b023e) (w 0x158c0fc82f5031e 0x147c13b82ca80bb 0x4ec26384cf09b2 0x8041c4818708ca))))))) (q (q (q (q (q (q (w 0x17840e9847703f6 0x1ca40d0853d0156 0x1094226407d843e 0x136425682fd0386) (w 0x8040c3813b098e 0x12f4055821503a6 0x87c394858f0a8a 0x17410f81a100fa)) (q (w 0x9dc170407d85ea 0x80423084650c32 0x12f40d0872903f6 0x4260ba823e8113) (w 0x9dc10284790dad 0xa7c2ed83e08233 0xa6422481970302 0xdf423c81c704c2))) (q (q (w 0x2241128119002e 0x14fc05584bd00ea 0x17403e85770af2 0x2e202ec56505ea) (w 0x82c396407d8232 0x12741b0829b02f6 0x30c10840b9876e 0x7e42a580b90a7a)) (q (w 0xa0c13e821f00ba 0x12fa02ec1f9077e 0x124a05cc54b0c8e 0x1742b14175886e) (w 0x14dc217805080bb 0x2ac113854d0746 0x864270405184fa 0x117420f847f0d8e)))) (q (q (q (w 0x941f183e508ca 0xaec132827f0552 0x12f40ed83950a02 0x15b41c083090526) (w 0xbd42b2856b0ad2 0x9640dc8084804b 0x16bc0fa8066810b 0x174012849f03c6)) (q (w 0x5f60f8853c82f7 0xbe424b81df0481 0x127c2d586570726 0x940bd853d022e) (w 0x1122012c56900ba 0x11e4016826105f2 0x46400b837706fa 0x152c25e8089044a))) (q (q (w 0x2ac03a827d0ada 0xbd429e856b076e 0x5a044c4a103b2 0x2240124017838e) (w 0x19e2044c56500ba 0xab404483b7027a 0x173a012c05d004a 0x7c2b3405d824a)) (q (w 0xbfc341401f804a 0x48c0e68252804b 0x13f40a082350466 0x2261bc8307004a) (w 0x12cc02b81c109bd 0x35c12880bd0022 0x2ac10a840b0c22 0x2cc0534057822a))))) (q (q (q (q (w 0x1bc2a58515001a 0x152a053c11f04fa 0xf44131812709ce 0x29c194849d0d6a) (w 0x7e4037835f076e 0xa7402b40a7803e 0x29e00f80a70a7a 0x158a091c2890e5d)) (q (w 0x47404440a7814e 0x41608285688113 0xf2411683770159 0x25c13184eb024e) (w 0x1bc0fe86b504aa 0x25e24e832906ca 0x161c04b80570a85 0x914001818f07e6))) (q (q (w 0x29c00f829d020a 0x175c2db84c280af 0x5243658397002a 0xe04198829d01ba) (w 0x11d42b9857507e6 0x7c02b8577006a 0x11e414c4015814e 0x9b4227403586fa)) (q (w 0x2e202bc7030326 0x1274147409782a2 0x25c2b140a7876e 0xe04300865c812f) (w 0x1741798256815b 0xd8c2d7806f024a 0x9bc13885be8173 0xbe41c982b50566)))) (q (q (q (w 0xd8c1c083c70786 0x20a06ec01f00de 0x39c04c81e10036 0x37408686dd0016) (w 0x1bc1b180b90ad2 0x63c00f80150b5e 0x2e2b5856d07e6 0x128400181d90acd)) (q (w 0x15a40be80150016 0x6e2ca818e8017 0xc2b3835f0369 0x5400f800b0942) (w 0x20e0f080e88017 0x5c416282d503fd 0x16cc1c0806f03d2 0x7c123853d0ad2))) (q (q (w 0x54005849f03c6 0x2640f885688133 0x2640d3820c8133 0x54005849f003e) (w 0x15b404485688017 0xa5c0db40158ac6 0x7e01b83e907da 0xf5a01bc3ab031d)) (q (w 0x14d417c84070032 0x6e4186844d0896 0x5b40b5841901b6 0x23200cc13f07d2) (w 0xb0c15f8163003a 0x241e580e700e2 0x152c093872f0166 0x47c02c801904fa)))))) (q (q (q (q (q (w 0xa0409f863f003e 0x2c21a8361076e 0xeac00a853d0aca 0xdc2b182e50ada) (w 0x1bc1b1814e8013 0xbb41064019851a 0x260058009002a 0x240fc81670419)) (q (w 0xd5407240098016 0x9640b2849b06a6 0x18c098401d8b5e 0x4942d783810482) (w 0x52c313801c80e3 0x7609283e907ce 0x7421d86270109 0x16bc2a5812500e2))) (q (q (w 0xeac034830904fa 0x24005856d0aca 0x5f200ec5690702 0x15a400e800b0032) (w 0x1a608d83c2803b 0xe6c0b781e10a6a 0x1a61cd806880e3 0x14d404180630481)) (q (w 0x1c40a5862700d2 0x18e03781250b5e 0x18c16282d50159 0x15a42b380370702) (w 0x7600e80090016 0x21c00e817d0ad1 0x1a00ec0090016 0x6625080a30032)))) (q (q (q (w 0x3d402f80eb0169 0xc9c03b808d0586 0x1bf429a40378e5e 0x8ac00f803700bf) (w 0x125c01682410152 0x3f42b284350e5e 0x14f413e854b025a 0x641db84a10186)) (q (w 0x2c004801d041a 0x6613f825e8013 0x640ed8395055d 0x241c08293097a) (w 0xc8c04740198aca 0x19403981a90586 0x364006809104de 0x38402d80c70192))) (q (q (w 0x19c098812900d6 0x641b180150702 0x23c1358382803b 0x193403580790646) (w 0x4441b180670a6a 0xef41dd85ed0586 0x6400a801d0726 0x15b42b5801b02fa)) (q (w 0x4640b08034802b 0xfe423b8619028a 0x1f4307401980ea 0xfe426080bd0032) (w 0x5600a85688033 0xb0c39782c10535 0x15c0bf818505be 0x1ca411982350a6a))))) (q (q (q (q (w 0x87c03d84e90962 0xedc2b1854b03a2 0x541fc827d06c2 0x1284148401d8012) (w 0x7600a801d02f2 0x1cbc17e82c10a81 0x61413082df0d56 0x43c02b852f0812)) (q (w 0x12c41198235022a 0x13a4394864b03a2 0x7e1db821f00f6 0x15c41af812307b5) (w 0x153416c80190a6e 0x7c29f80ab04fa 0x5400483f9076e 0x3f42b2401f803a))) (q (q (w 0x14f42a58019025a 0x7c13e84a10186 0x15b400a8009003a 0x1c5a00ac01b0ad6) (w 0x6fc0c2846d0432 0x11c2f2802f02ba 0x1404292826500aa 0x12e41ca80fb09fa)) (q (w 0xf1c14984bd03b6 0x12142b283ff0612 0x542b4838107b2 0x18409840198012) (w 0x1a140ca82810586 0xe0400c828d06c6 0x6ca00cc0150ad2 0xb0c2b282f904d6)))) (q (q (q (w 0xef41dd82930782 0x15a41c080190726 0x12a42864019802a 0x11c13c82a88037) (w 0x11bc014401d85fa 0x6ac26d401f8432 0x5f2014c4b5095e 0xbf404540198032)) (q (w 0xb61ff866d054e 0x662b680190ad1 0x128409980fd000d 0x152c3478534800f) (w 0x12c4086802f82a6 0x87c1b0827d0c96 0xde1768564806b 0x1c2b180350011))) (q (q (w 0x641db83610502 0xb0400e8540800f 0x6c0c282df0e5e 0x454087852f00ae) (w 0x1ca411a82330eb2 0x684240864b0962 0x87c0e883ff00f6 0x1c0048019076e)) (q (w 0x9cc21683f08037 0xb411586270452 0x40429a80950c3a 0x44c05d80bd01ee) (w 0x4b401b825b0982 0x30c2b1854b0942 0x2413e853d040e 0x6c0038019002a)))))))) (q (q (q (q (q (q (q (w 0x2418785670ada 0xde430640078ada 0x5608b8307004a 0x4e4057815f0c09) (w 0x17441bc80b68033 0x94c11084df081a 0x19ac2b5401b823a 0xb61fc84030aca)) (q (w 0x15a411982350035 0x4dc38f81088037 0xd623f814308ba 0xc2c180804101bd) (w 0x7ac0a3853502ba 0x16dc01a8213044a 0x15ac00c801f0972 0x9f42a585630462))) (q (q (w 0x121428c8381096a 0x158c24f80090462 0x1c004802d000e 0x7240ed85fa805b) (w 0x120c0a182cd026e 0xe040d086bb0e52 0x6e00d802c806b 0xe6c2cc80ff0b55)) (q (w 0x6e2b4801b0ace 0xe0435d842b0905 0x7bc0e48346805b 0xedc24b40378702) (w 0x6c1188041893a 0x127428c4047800e 0xc023856680ab 0x104003401b8036)))) (q (q (q (w 0x11c02a8244808f 0x156003800907f2 0x15a2020c0410acd 0x16e00d8057896e) (w 0x118c0cf802707c5 0x7dc1a0834708be 0x51c0ac815d0d0e 0xe0425a8019003e)) (q (w 0x15da031c00900c3 0x16c2ba8063094e 0x24030856a80c7 0x18c2b48007087a) (w 0xd1c152803680c3 0x5640ae803503ee 0x12d400c801f028e 0x16c2b140378702))) (q (q (w 0xf0401b856a80c7 0x1c22183930702 0x1c24f85190012 0x18603080630ad2) (w 0x14d4209807701e1 0xf1c0ac811b026a 0x6400f8037028e 0xe0425a84430ad6)) (q (w 0x1a8413e854b0456 0x242b1849f0cf2 0x19ec0854019800e 0xf0417c85630482) (w 0x12442478393000e 0x641dd83bd0586 0x6c02b85690702 0xec0d6401980c2))))) (q (q (q (q (w 0x642b3401f82e6 0x8940a140198002 0x15a400481370702 0x6c24040198032) (w 0xedc0cd82ea8037 0x29c0288570806f 0x4020403b8a9a 0xa82020c0070032)) (q (w 0xdc0b4828b01fa 0xedc24e83610416 0x15dc01d853e806f 0x97201dc3b7093a) (w 0x90412181e5040e 0x1c24e80370076 0x1c13e81670012 0x42b38041006f))) (q (q (w 0x22000c0190036 0x127c28c401981e6 0x1c004801f0ac6 0x6e000805b0032) (w 0x2400f80190001 0x6c0008055000e 0xc4417d814c8003 0xb4124840d078e)) (q (w 0x12b4270850b0a36 0x6e1c0866109be 0x73c0dd81c50ad2 0x400384430012) (w 0xd409285de805b 0x152c2b1849f02fa 0x40dc80070886 0x9c0ad403b8012)))) (q (q (q (w 0x197436d833f03ee 0xf8438e818108c6 0x6740cb8381096a 0xde418084fc804f) (w 0x75c08d840d078e 0x15ac01a802709be 0x432f80070886 0xb41c080090356)) (q (w 0x6a00cc0190ad2 0x6e0e781bb038a 0x6c13e801f0075 0x6422180090002) (w 0xb0a00cc569000e 0xe8c095838f02ea 0x127429a8275012e 0x91c00481cf076e))) (q (q (w 0x83400380010032 0xdc02340018032 0x6400180010ace 0x27c05e80ce8003) (w 0xe08b80d701aa 0x13dc003c0010add 0x2402485928013 0xe8400340098002)) (q (w 0x41d085808033 0x6c2004c0090b56 0xbec090401b8276 0x641e283c30616) (w 0x262b280090886 0x78c0e54019823a 0xe841e0821d0ac6 0xe04003810d0b66)))))) (q (q (q (q (q (w 0x2408b80190012 0x661c3854a8013 0x16f200fc049000d 0xb0a013c62b074a) (w 0xae2016c6550cfe 0x108c27a4035844a 0xd842518176806f 0x86411284da8077)) (q (w 0x119c15b81c88083 0x2ac1a0834708f6 0x172023c0ab0bde 0x95c06382f300b2) (w 0xa1c021873280a3 0x128c19b81bc80ab 0x1660aa851080af 0x11c415b82db0319))) (q (q (w 0x122c30486530842 0x130407f8101091a 0x3440f384da80b7 0x10cc055807501ae) (w 0x1762b7846b0c32 0x13940ea84d5002d 0xff405580750026 0x44c219846b0c32)) (q (w 0x17408a846b00ba 0x2ac12d40138ade 0x8ec07d820e802f 0x11ac10c81ed0ca6) (w 0x1ae438882da80bb 0x86a030c0bd09b6 0x17a409c81a305b6 0x25403081bf09e2)))) (q (q (q (w 0xd403a810101ee 0x16c10180ab097a 0x4c02983fd002e 0x18ec08386ac8027) (w 0x4e00080130ade 0x15b200bc2cf03f5 0xac406940138026 0x193c2de403581ae)) (q (w 0xba43178421006e 0xe202dc07509c2 0x165c06583af03da 0xdc317403988d6) (w 0xcec01c823b0496 0x18642d387090e52 0xaac234403788d6 0x7cc25484ff003a))) (q (q (w 0x16c01b82190082 0x12f423586190866 0x4e009853c803b 0xdec04981a50a41) (w 0x171c0c8862f0b2e 0xde23583a101da 0xe600985690886 0x128c22c819900ad)) (q (w 0x104196805e8083 0x78c055827d0a96 0x10412685628083 0x4e01c80130ad6) (w 0x4c02980ab0069 0x132c00d4013800e 0x1d426f84db0966 0xd402680450312))))) (q (q (q (q (w 0x10a411e822e8037 0x4c055801b0073 0x3e400b4013800e 0x14c01a4017844a) (w 0x14f40558013000e 0x34401180d68027 0x1fc00286068037 0x184425984cd0156)) (q (w 0x2ac06b801b0022 0xc1c1bc85bc800b 0xb8c01284330c32 0x1c2358037022e) (w 0x1b41b786b28037 0xfc04d402383c2 0xc15d85070312 0xde41c2863b004e))) (q (q (w 0x3b41d085c705c6 0x6c235839d022e 0x3a00dc0070026 0x8c016400f8b46) (w 0x152c29a826900da 0x158c2b3835f0ad6 0x9f4002810d0226 0x4c00d85690aca)) (q (w 0x18641258620800b 0x106c1f986ad0e32 0x4ec302402388d6 0xf400886b504c6) (w 0x136c26580350156 0x159c01c835f00ea 0x15a42b280ab002e 0x4c00280230ada)))) (q (q (q (w 0xa0a002c0070036 0x6c00280118692 0x15da002c0070546 0xf9200dc3f90056) (w 0xa40e38081084e 0x19f42bb803902ae 0xd401e804b0086 0x1d400b835f0036)) (q (w 0x88a00dc3290156 0x128c2a581af025a 0xd7c2b683290036 0xe24050401b8156) (w 0x137c02d804b0086 0x1d400d8433006a 0x9f42b380ab002e 0x159423580050546))) (q (q (w 0x13c001401b8026 0x19a42c440038a0e 0x18ba012c4190c56 0xe24012822f0206) (w 0xebc348402586fa 0x102409c83330bae 0x17f41a08347008e 0x5c03a80250bb2)) (q (w 0xa00bc5830156 0x541c2837b0126 0xe07683a10b8e 0x6c0028013002e) (w 0x54001857a802b 0xe00280130036 0x1c2200ac21f00b1 0xffc097805503ee))))))) (q (q (q (q (w 0x149c14280c106da 0x138404084f90966 0x8f40c5826709be 0x3c2d183390476) (w 0x18e41d6827b0b6a 0x4c23580bf0d86 0x14f40038003000a 0x162d780508007)) (q (w 0x4cc13e80510a95 0xd8406685b30ac6 0x14001400f8006 0x159c126800e800b) (w 0x44007c569000e 0x1609280048023 0x1c1ec80490021 0x44005856e8023))) (q (q (w 0x46008856a8017 0x440c783310189 0x2e141800b0732 0xba402e818309c1) (w 0x87c23582390c16 0x2e00585668023 0xb4411c80110b2d 0x8dc10f86890b4e)) (q (w 0x2c1a4800f08d6 0x3e00381dd0ac6 0x1600580050005 0xc00783630032) (w 0x2400580010ade 0x11ac163854a8013 0x242b48361000a 0x4001800f0ade)))) (q (q (q (w 0x29401740058016 0x3400380050006 0x54c0718031018e 0x49c0778361000a) (w 0x52004c00303f2 0x143a6800d0042 0x27400180b10166 0x15bc18280070012)) (q (w 0x15a2004c5630002 0xc0c2a5400b803e 0x4cc01d84a30b76 0x2e00180090016) (w 0x2c2b680230ad5 0xca006c00708d6 0xc1b1846b0016 0x1e003800d0002))) (q (w 0x9f42b4803b0a95 0xe0048003003e 0x42b780230ada 0x742b640098ad6) (w 0x241ec80050006 0x1c2b280010ade 0x6002800706ea 0x801f0505)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2505761 : (runProg 5 (evenMask 217) (s2505761,get4 s2505761 0) p2505761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h114 h116 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u26 := (R (R (R Z4034 u27 27) u90 90) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u42 := (R (R (R Z4054 u27 27) u91 91) u106 106)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u60 := (R (R (R Z4062 u27 27) u91 91) u124 124)
  have u62 := (R (R (R Z4063 u27 27) u91 91) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2505761 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2666,(R u1 Z3 1)⟩,⟨(R Z323 u5 5),Z1782,(R (R u62 (R Z3183 u58 58) 62) u190 190),(R Z323 u5 5)⟩,⟨(R u15 Z731 15),Z2020,Z3665,(R u15 Z731 15)⟩,⟨(R u21 Z1078 21),(R u62 (R u42 Z2341 42) 62),Z4113,(R u21 Z1078 21)⟩⟩,⟨⟨Z88,(R u62 Z1515 62),Z2814,Z88⟩,⟨(R u42 Z463 42),Z1821,Z3300,(R u42 Z463 42)⟩,⟨Z803,Z2049,Z3820,Z803⟩,⟨(R u21 Z1141 21),(R u15 Z2392 15),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨Z147,Z1583,(R Z2856 u117 117),Z147⟩,⟨Z521,(R u101 Z1895 101),Z3449,Z521⟩,⟨Z936,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3928,Z936⟩,⟨Z1190,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1190,Z1190⟩⟩,⟨⟨Z180,Z1658,(R u57 Z2925 57),Z180⟩,⟨Z613,(R u37 Z1959 37),Z3525,Z613⟩,⟨Z1016,Z2256,Z4033,Z1016⟩,⟨Z1221,(R (R Z2616 u59 59) u179 179),Z1221,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),(R u62 Z2767 62),(R u65 Z21 65)⟩,⟨(R Z376 u136 136),Z1796,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z376 u136 136)⟩,⟨(R (R u15 Z745 15) u143 143),Z2028,Z3690,(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1085 21),(R u62 (R u42 Z2346 42) 62),Z4134,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z101 1),Z1529,Z2824,(R u1 Z101 1)⟩,⟨(R u42 Z474 42),(R (R Z1843 u44 44) u164 164),Z3317,(R u42 Z474 42)⟩,⟨Z817,Z2054,Z3854,Z817⟩,⟨(R u85 Z1156 85),Z2399,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z152,Z1620,(R (R Z2880 u64 64) u184 184),Z152⟩,⟨Z547,(R u37 Z1908 37),Z3489,Z547⟩,⟨(R (R Z962 u17 17) u27 27),Z2170,Z3943,(R (R Z962 u17 17) u27 27)⟩,⟨Z1195,Z2482,Z1195,Z1195⟩⟩,⟨⟨Z184,(R (R Z1735 u33 33) u50 50),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z184⟩,⟨(R Z643 u5 5),(R u37 Z1970 37),Z3610,(R Z643 u5 5)⟩,⟨(R Z1037 u116 116),(R u37 Z2278 37),(R (R Z4056 u27 27) u91 91),(R Z1037 u116 116)⟩,⟨Z1226,(R (R (R Z2642 u113 113) u116 116) u123 123),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1481 85),(R u114 Z2791 114),(R u1 Z39 1)⟩,⟨Z405,Z1801,Z3257,Z405⟩,⟨(R u15 Z781 15),Z2034,Z3769,(R u15 Z781 15)⟩,⟨(R u85 Z1109 85),(R (R Z2380 u106 106) u126 126),Z4153,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1553,Z2837,(R u65 Z116 65)⟩,⟨Z486,(R Z1868 u116 116),Z3322,Z486⟩,⟨Z821,(R u57 (R u42 Z2067 42) 57),Z3896,Z821⟩,⟨(R u85 Z1168 85),Z2409,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z159,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2906 u116 116),Z159⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1913 37),Z3500,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3952,(R (R Z988 u81 81) u91 91)⟩,⟨Z1200,Z2486,Z1200,Z1200⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1760 u97 97) u106 106),(R u57 Z3117 57),(R Z272 u5 5)⟩,⟨Z718,(R u101 Z1988 101),Z3635,Z718⟩,⟨(R Z1041 u116 116),(R u101 Z2304 101),Z4067,(R Z1041 u116 116)⟩,⟨(R u26 Z1293 26),(R (R Z2646 u113 113) u123 123),(R u26 Z1293 26),(R u26 Z1293 26)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u62 (R u26 Z1507 26) 62),Z2806,(R u65 Z65 65)⟩,⟨(R u65 Z434 65),(R Z1813 u97 97),(R Z3261 u125 125),(R u65 Z434 65)⟩,⟨(R u15 Z785 15),Z2044,Z3795,(R u15 Z785 15)⟩,⟨(R u21 Z1131 21),Z2388,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u15 Z1563 15),Z2849,(R u65 Z129 65)⟩,⟨Z512,(R u37 Z1875 37),Z3351,Z512⟩,⟨(R u26 Z897 26),(R u57 Z2080 57),Z3911,(R u26 Z897 26)⟩,⟨Z1182,Z2416,Z1182,Z1182⟩⟩,⟨⟨Z175,Z1653,(R Z2910 u116 116),Z175⟩,⟨Z594,(R u101 Z1936 101),Z3519,Z594⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2218 u105 105),(R (R Z4018 u27 27) u91 91),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1213,Z2594,Z1213,Z1213⟩⟩,⟨⟨Z288,Z1772,(R u62 Z3178 62),Z288⟩,⟨(R u15 Z727 15),Z2011,Z3649,(R u15 Z727 15)⟩,⟨(R u85 Z1062 85),(R u42 Z2330 42),Z4075,(R u85 Z1062 85)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u60 Z2656 60),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1437,(R u60 Z2667 60),(R u1 Z5 1)⟩,⟨(R (R Z352 u69 69) u79 79),Z1784,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R (R Z352 u69 69) u79 79)⟩,⟨(R u15 Z734 15),Z2022,Z3668,(R u15 Z734 15)⟩,⟨(R u21 Z1080 21),(R u42 Z2342 42),Z4124,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u62 Z1516 62),Z2815,(R u1 Z90 1)⟩,⟨(R u42 (R u26 Z469 26) 42),Z1822,Z3310,(R u42 (R u26 Z469 26) 42)⟩,⟨Z814,Z2050,Z3823,Z814⟩,⟨(R u21 Z1142 21),Z2394,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z149,Z1588,Z2859,Z149⟩,⟨(R u15 Z525 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3471,(R u15 Z525 15)⟩,⟨Z942,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3930,Z942⟩,⟨Z1191,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1191,Z1191⟩⟩,⟨⟨Z181,Z1712,(R u57 Z2926 57),Z181⟩,⟨Z614,(R u37 Z1960 37),Z3545,Z614⟩,⟨Z1020,Z2258,(R (R Z4050 u27 27) u91 91),Z1020⟩,⟨Z1222,(R (R Z2618 u59 59) u179 179),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1455 21),(R u62 Z2768 62),(R u65 Z25 65)⟩,⟨(R Z377 u136 136),Z1797,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z377 u136 136)⟩,⟨(R (R u15 Z748 15) u143 143),Z2029,Z3694,(R (R u15 Z748 15) u143 143)⟩,⟨(R Z1102 u150 150),(R u62 (R u42 Z2348 42) 62),Z4137,(R Z1102 u150 150)⟩⟩,⟨⟨(R u1 Z102 1),Z1540,(R Z2829 u53 53),(R u1 Z102 1)⟩,⟨(R u42 (R u26 Z475 26) 42),(R Z1865 u116 116),Z3318,(R u42 (R u26 Z475 26) 42)⟩,⟨Z818,Z2055,Z3866,Z818⟩,⟨(R u85 Z1158 85),(R u15 Z2400 15),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z155,(R (R Z1627 u28 28) u160 160),(R (R Z2881 u64 64) u184 184),Z155⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 Z1910 37),Z3491,(R (R Z564 u79 79) u91 91)⟩,⟨Z969,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3945 u27 27) u91 91),Z969⟩,⟨Z1196,Z2483,Z1196,Z1196⟩⟩,⟨⟨Z185,(R u114 Z1750 114),(R u62 (R u57 Z3106 57) 62),Z185⟩,⟨Z651,(R u37 Z1972 37),Z3613,Z651⟩,⟨(R Z1038 u116 116),(R u37 Z2287 37),(R (R Z4058 u27 27) u91 91),(R Z1038 u116 116)⟩,⟨Z1228,(R (R Z2643 u113 113) u116 116),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1500,(R u114 Z2792 114),(R u1 Z43 1)⟩,⟨Z406,Z1808,(R (R Z3258 u123 123) u125 125),Z406⟩,⟨(R u15 Z782 15),Z2035,Z3773,(R u15 Z782 15)⟩,⟨(R u85 Z1112 85),Z2382,Z4164,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u15 Z1556 15),Z2838,(R u65 Z117 65)⟩,⟨Z496,(R Z1869 u116 116),Z3325,Z496⟩,⟨Z822,(R u57 (R u42 Z2070 42) 57),Z3900,Z822⟩,⟨(R u85 Z1169 85),Z2411,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z161,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2907 u116 116),Z161⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1932 101),Z3501,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z989,Z2201,Z3954,Z989⟩,⟨Z1202,Z2487,Z1202,Z1202⟩⟩,⟨⟨Z284,Z1765,(R u57 Z3118 57),Z284⟩,⟨Z719,(R u101 Z1995 101),Z3639,Z719⟩,⟨(R u21 Z1050 21),(R u101 Z2311 101),Z4069,(R u21 Z1050 21)⟩,⟨(R u26 Z1294 26),(R u60 Z2652 60),(R u26 Z1294 26),(R u26 Z1294 26)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u26 Z1511 26),Z2811,(R u65 Z66 65)⟩,⟨(R u65 Z443 65),(R Z1814 u97 97),(R (R Z3263 u123 123) u125 125),(R u65 Z443 65)⟩,⟨(R u15 Z786 15),Z2045,Z3810,(R u15 Z786 15)⟩,⟨(R u21 Z1132 21),(R u15 Z2389 15),(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u15 Z1569 15),Z2850,(R u65 Z130 65)⟩,⟨(R u15 Z513 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3375,(R u15 Z513 15)⟩,⟨(R (R Z906 u17 17) u50 50),(R u42 Z2124 42),Z3918,(R (R Z906 u17 17) u50 50)⟩,⟨Z1187,Z2420,Z1187,Z1187⟩⟩,⟨⟨Z176,Z1655,(R Z2911 u116 116),Z176⟩,⟨Z597,(R u101 Z1938 101),Z3521,Z597⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2219 u105 105) u123 123),Z4019,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1216,Z2600,Z1216,Z1216⟩⟩,⟨⟨Z291,Z1773,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z291⟩,⟨(R u15 Z728 15),Z2016,Z3651,(R u15 Z728 15)⟩,⟨(R u85 Z1066 85),(R u62 Z2332 62),Z4105,(R u85 Z1066 85)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2657,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1442 u90 90) u91 91) u124 124),(R Z2670 u50 50),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z359,Z1785,Z3211,Z359⟩,⟨(R u15 Z736 15),Z2023,Z3670,(R u15 Z736 15)⟩,⟨(R u21 Z1081 21),(R u62 Z2343 62),Z4126,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u62 (R u26 Z1518 26) 62),Z2816,(R u1 Z91 1)⟩,⟨(R u42 Z472 42),Z1831,(R (R Z3312 u124 124) u126 126),(R u42 Z472 42)⟩,⟨Z815,Z2051,Z3824,Z815⟩,⟨(R u21 Z1144 21),(R u15 Z2395 15),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z150,(R (R Z1600 u79 79) u91 91),Z2862,Z150⟩,⟨(R u15 Z530 15),(R u37 Z1906 37),Z3475,(R u15 Z530 15)⟩,⟨Z943,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3933,Z943⟩,⟨Z1193,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1193,Z1193⟩⟩,⟨⟨Z182,(R u42 Z1723 42),(R u57 Z2927 57),Z182⟩,⟨Z616,(R u37 Z1961 37),Z3546,Z616⟩,⟨Z1021,Z2267,(R (R Z4053 u27 27) u91 91),Z1021⟩,⟨Z1223,(R (R Z2619 u59 59) u179 179),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1456 21),Z2769,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z400,Z1799,(R (R (R Z3236 u59 59) u64 64) u191 191),Z400⟩,⟨Z777,Z2030,Z3756,Z777⟩,⟨(R u85 Z1106 85),Z2359,Z4140,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1548 u90 90) u126 126),(R Z2830 u53 53),(R u1 Z103 1)⟩,⟨(R u42 (R u26 Z478 26) 42),Z1866,Z3319,(R u42 (R u26 Z478 26) 42)⟩,⟨Z819,Z2057,Z3868,Z819⟩,⟨(R u85 Z1166 85),(R u15 Z2401 15),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z156,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),Z156⟩,⟨Z565,(R u37 Z1911 37),Z3495,Z565⟩,⟨Z972,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3946,Z972⟩,⟨Z1197,Z2484,Z1197,Z1197⟩⟩,⟨⟨Z186,Z1751,(R u62 (R u57 Z3111 57) 62),Z186⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1985 101),Z3632,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z1039 u116 116),(R u37 Z2296 37),(R (R Z4061 u27 27) u91 91),(R Z1039 u116 116)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z2644 u113 113) u116 116) u123 123),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u26 Z1501 26),Z2795,(R u1 Z44 1)⟩,⟨(R u1 Z408 1),Z1809,(R (R Z3259 u123 123) u125 125),(R u1 Z408 1)⟩,⟨(R u15 Z783 15),Z2042,Z3774,(R u15 Z783 15)⟩,⟨Z1128,(R u15 Z2386 15),Z1128,Z1128⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1561 15),Z2839,(R u65 Z118 65)⟩,⟨(R (R Z509 u90 90) u106 106),(R Z1870 u116 116),Z3327,(R (R Z509 u90 90) u106 106)⟩,⟨Z883,(R u57 (R u42 Z2074 42) 57),(R (R Z3902 u27 27) u91 91),Z883⟩,⟨(R u85 Z1170 85),Z2413,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z163,Z1645,(R Z2908 u116 116),Z163⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3506,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z990,Z2214,Z3957,Z990⟩,⟨Z1203,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z1203,Z1203⟩⟩,⟨⟨Z285,Z1770,(R u57 Z3124 57),Z285⟩,⟨Z723,(R u101 Z1997 101),Z3641,Z723⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2325 u105 105) u125 125),Z4070,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u26 Z1296 26),Z2653,(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u26 Z1512 26),Z2812,(R u65 Z68 65)⟩,⟨Z459,Z1818,Z3298,Z459⟩,⟨(R u15 Z787 15),Z2046,Z3816,(R u15 Z787 15)⟩,⟨(R u21 Z1133 21),Z2390,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z141,(R u15 Z1573 15),(R Z2853 u117 117),Z141⟩,⟨(R u15 Z517 15),(R u101 Z1889 101),Z3385,(R u15 Z517 15)⟩,⟨(R u114 Z922 114),(R u42 Z2135 42),(R (R Z3924 u27 27) u91 91),(R u114 Z922 114)⟩,⟨Z1188,Z2425,Z1188,Z1188⟩⟩,⟨⟨Z178,Z1656,(R u57 Z2923 57),Z178⟩,⟨Z599,(R u101 Z1941 101),Z3522,Z599⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2220 u105 105) u123 123),Z4022,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1219,Z2610,Z1219,Z1219⟩⟩,⟨⟨(R Z296 u69 69),Z1774,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z296 u69 69)⟩,⟨(R u15 Z729 15),Z2017,Z3661,(R u15 Z729 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u62 (R u42 Z2335 42) 62),Z4107,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u60 Z2664 60),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1444 u90 90) u91 91) u124 124),Z2753,(R u65 Z19 65)⟩,⟨Z370,(R Z1788 u33 33),(R (R (R Z3232 u59 59) u64 64) u191 191),Z370⟩,⟨(R u15 Z743 15),Z2025,Z3689,(R u15 Z743 15)⟩,⟨(R u21 Z1083 21),(R u62 Z2345 62),Z4129,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u62 (R u26 Z1519 26) 62),Z2823,(R u1 Z92 1)⟩,⟨(R u26 Z473 26),(R (R Z1842 u44 44) u164 164),(R (R Z3316 u124 124) u126 126),(R u26 Z473 26)⟩,⟨Z816,Z2052,Z3825,Z816⟩,⟨(R Z1154 u151 151),(R u15 Z2398 15),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z151,Z1606,Z2863,Z151⟩,⟨Z542,(R u37 Z1907 37),Z3488,Z542⟩,⟨Z946,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3939,Z946⟩,⟨Z1194,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1194,Z1194⟩⟩,⟨⟨Z183,(R u42 Z1727 42),(R u57 Z2928 57),Z183⟩,⟨Z617,(R u37 Z1969 37),Z3609,Z617⟩,⟨Z1023,Z2276,(R (R Z4055 u27 27) u91 91),Z1023⟩,⟨Z1225,(R (R (R Z2641 u113 113) u116 116) u123 123),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1470 u157 157),(R (R Z2776 u50 50) u53 53),(R u1 Z38 1)⟩,⟨Z401,Z1800,Z3247,Z401⟩,⟨(R u15 Z780 15),Z2031,Z3765,(R u15 Z780 15)⟩,⟨(R u85 Z1108 85),Z2370,Z4150,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1551 u90 90) u126 126),(R Z2832 u53 53),(R u1 Z104 1)⟩,⟨(R u42 (R u26 Z479 26) 42),(R Z1867 u116 116),Z3321,(R u42 (R u26 Z479 26) 42)⟩,⟨Z820,Z2060,Z3895,Z820⟩,⟨(R u85 Z1167 85),(R u15 Z2402 15),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z158,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),Z158⟩,⟨Z566,(R u37 Z1912 37),Z3496,Z566⟩,⟨(R (R Z983 u81 81) u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3951,(R (R Z983 u81 81) u91 91)⟩,⟨Z1199,Z2485,Z1199,Z1199⟩⟩,⟨⟨Z187,(R u114 Z1754 114),(R u62 (R u57 Z3112 57) 62),Z187⟩,⟨Z671,(R u101 Z1987 101),Z3633,Z671⟩,⟨(R Z1040 u116 116),(R Z2299 u173 173),(R (R Z4064 u27 27) u91 91),(R Z1040 u116 116)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z2645 u116 116) u123 123),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 Z1504 62),(R (R Z2803 u117 117) u126 126),(R u1 Z45 1)⟩,⟨(R u1 Z420 1),Z1811,(R (R Z3260 u123 123) u125 125),(R u1 Z420 1)⟩,⟨(R u15 Z784 15),Z2043,Z3794,(R u15 Z784 15)⟩,⟨(R u21 Z1130 21),Z2387,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1562,Z2840,(R u65 Z126 65)⟩,⟨(R (R Z510 u90 90) u106 106),(R u37 Z1873 37),Z3328,(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z894 26),(R u57 Z2076 57),Z3903,(R u26 Z894 26)⟩,⟨(R u85 Z1171 85),Z2414,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z164,Z1650,Z2909,Z164⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1934 101),Z3517,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z992,(R (R Z2217 u105 105) u123 123),Z3960,Z992⟩,⟨Z1206,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z1206,Z1206⟩⟩,⟨⟨Z287,Z1771,(R u62 Z3168 62),Z287⟩,⟨(R u15 Z725 15),(R u101 Z2000 101),Z3645,(R u15 Z725 15)⟩,⟨(R u85 Z1060 85),Z2329,Z4072,(R u85 Z1060 85)⟩,⟨(R u26 Z1305 26),(R u60 Z2655 60),(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩⟩,⟨⟨⟨Z87,(R u62 (R u26 Z1513 26) 62),Z2813,Z87⟩,⟨(R u26 Z462 26),Z1819,Z3299,(R u26 Z462 26)⟩,⟨Z791,Z2048,Z3817,Z791⟩,⟨(R u21 Z1140 21),(R u15 Z2391 15),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z146,(R Z1575 u27 27),(R Z2855 u117 117),Z146⟩,⟨(R u15 Z519 15),(R u101 Z1891 101),Z3445,(R u15 Z519 15)⟩,⟨(R u114 Z925 114),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3925,(R u114 Z925 114)⟩,⟨Z1189,Z2435,Z1189,Z1189⟩⟩,⟨⟨Z179,Z1657,(R u57 Z2924 57),Z179⟩,⟨Z601,Z1958,Z3524,Z601⟩,⟨(R (R Z1015 u28 28) u148 148),Z2254,Z4027,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1220,(R (R Z2615 u59 59) u179 179),Z1220,Z1220⟩⟩,⟨⟨(R u15 Z308 15),Z1775,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u15 Z308 15)⟩,⟨(R u15 Z730 15),Z2019,Z3663,(R u15 Z730 15)⟩,⟨(R u21 Z1077 21),(R u42 Z2340 42),Z4110,(R u21 Z1077 21)⟩,⟨(R (R (R u26 Z1313 26) u58 58) u154 154),(R u60 Z2665 60),(R (R (R u26 Z1313 26) u58 58) u154 154),(R (R (R u26 Z1313 26) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2505761 ok2505761)
