import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2598598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 7010483411371519295630) (lf 16913358972) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356146207) (lf 1585320401457348688)) (node (node (lf 92919001325703) (lf 123154966773776) (lf 92919001325703) (lf 92919001325703)) (lf 1384489) (lf 118210990497927) (lf 16175194287)) (node (node (lf 46732801122323) (lf 12886237248) (lf 46732801122323) (lf 46732801122323)) (lf 12819226767) (lf 7449862223) (lf 141304224653501)) (node (node (lf 101715094462601) (lf 116561118134336) (lf 101715094462601) (lf 101715094462601)) (lf 101716973658265) (lf 1761367) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 88521223381137) (lf 175926223028284) (lf 1892455)) (node (node (lf 9887797121270329483268) (lf 116558433779736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 828755251310133384) (lf 12101532530700077023240) (lf 132507192107217)) (node (node (lf 117108525670547) (lf 16107462768) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 17249050849)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 12685107379) (lf 1126020867820241050) (lf 3227943))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (lf 1859747) (lf 9445602264933327044768) (lf 62129453998121)) (node (node (lf 113809185431687) (lf 10469531676) (lf 113809185431687) (lf 113809185431687)) (lf 3288702989) (lf 1925325) (lf 1728691)) (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 132505178579089) (lf 9482761497348356702400)) (node (node (lf 103914654638235) (lf 136352864600136) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 123709890978005) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148056197) (lf 112713432342661) (lf 139104396091597)) (node (node (lf 1543675923) (lf 105563719991326) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 14027432133) (lf 2072827)) (node (node (lf 87421443301511) (lf 12885426230) (lf 87421443301511) (lf 87421443301511)) (lf 101716973740181) (lf 14698569875) (lf 3383707)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 9298167940976811344076) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 855771900802154638) (lf 11732412989545260630046) (lf 123709823778976)) (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929608) (lf 127007486173319) (lf 16040714415)) (node (node (lf 29138736029701) (lf 13422362659) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 14027448463) (lf 1153060609606779068)) (node (node (lf 720660063086346376) (lf 12885778496) (lf 720660063086346376) (lf 720660063086346376)) (lf 136902151184553) (lf 14430126230) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (lf 123705863938193) (lf 106115691421857) (lf 130857387704518)) (node (node (lf 95118293082253) (lf 10201423896) (lf 95118293082253) (lf 95118293082253)) (lf 483373) (lf 114912455614601) (lf 141303419347121)) (node (node (lf 117108525703317) (lf 16912769148) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 101553901283135817486237712) (lf 17249018049)) (node (node (lf 120409073901723) (lf 16107724912) (lf 120409073901723) (lf 120409073901723)) (lf 12819325083) (lf 53332555816989) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (lf 29140078338053) (lf 581699) (lf 1941739)) (node (node (lf 113810124955783) (lf 117658213859356) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 1794243) (lf 991287)) (node (node (lf 17044108140551) (lf 12080144436) (lf 17044108140551) (lf 17044108140551)) (lf 12550824083) (lf 132506252353681) (lf 3227907)) (node (node (lf 121508719730843) (lf 126458065109076) (lf 121508719730843) (lf 121508719730843)) (lf 33538661785629) (lf 121510733455517) (lf 3359031))) (node (node (node (lf 40134925950983) (lf 3383707) (lf 40134925950983) (lf 40134925950983)) (lf 56628003282983) (lf 14295867589) (lf 16980484269)) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (lf 3288719375) (lf 14832738501) (lf 2056379)) (node (node (lf 118208171532423) (lf 14227767350) (lf 118208171532423) (lf 118208171532423)) (lf 103915996881045) (lf 186923151433796) (lf 3326221)) (node (node (lf 52231030431771) (lf 136354475212896) (lf 52231030431771) (lf 52231030431771)) (lf 103915996946589) (lf 9298167940976408625308) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (lf 106113677910173) (lf 12953575599) (lf 1153045214430625952)) (node (node (lf 110512261111941) (lf 10939990040) (lf 110512261111941) (lf 110512261111941)) (lf 101716705222823) (lf 8486466157489704943750) (lf 62129722695761)) (node (node (lf 46732801187861) (lf 14362001443) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 1071971074416623758) (lf 17248936127)) (node (node (lf 828750302635262088) (lf 138551351017536) (lf 828750302635262088) (lf 828750302635262088)) (lf 1116998273120764072) (lf 1794139) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 106115557171361) (lf 1071983720075411622)) (node (node (lf 112711552835717) (lf 138548666662936) (lf 112711552835717) (lf 112711552835717)) (lf 1532077) (lf 110514207752328) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 11274838056) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 132506252353743) (lf 141304224751857)) (node (node (lf 981886983818403986) (lf 16913031292) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 68725987057749) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 1859779) (lf 1941613)) (node (node (lf 10035389090457605750792) (lf 131951865233436) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879686285) (lf 5436448837) (lf 2039929)) (node (node (lf 47830433718279) (lf 117659824472116) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136010772) (lf 8855446076609906966672) (lf 3318163)) (node (node (lf 121506840682637) (lf 136353669906516) (lf 121506840682637) (lf 121506840682637)) (lf 106115557187765) (lf 123709890928797) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 9663963152) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 1957999)) (node (node (lf 12013756563) (lf 136350046027806) (lf 12013756563) (lf 12013756563)) (lf 91277957943850287122137102) (lf 15906480269) (lf 208915598770236)) (node (node (lf 1261021641035644936) (lf 876598) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 846776247694688404) (lf 1531274456545656852) (lf 3178773)) (node (node (lf 10551960965571011592206) (lf 131956831289446) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 9298023808194401697964) (lf 53332690001951) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (lf 123705863954585) (lf 864796144299262110) (lf 15839543460)) (node (node (lf 110512261243017) (lf 105563317338136) (lf 110512261243017) (lf 110512261243017)) (lf 101716168319113) (lf 44535120437257) (lf 13577312605488510795824)) (node (node (lf 86321931657363) (lf 15435874339) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 62128917192783) (lf 17181819070)) (node (node (lf 10404369013426366930962) (lf 14228676692) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124059) (lf 16846135515) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 319523) (lf 7121298999747529801888) (lf 66527500754985)) (node (node (lf 17043571204103) (lf 92369446043676) (lf 17043571204103) (lf 17043571204103)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 123156577386536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 132505178579145) (lf 141303956250849)) (node (node (lf 33537050976269) (lf 126457259802696) (lf 33537050976269) (lf 33537050976269)) (lf 68723570860085) (lf 68725987057693) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (lf 11342749829) (lf 11953832472922519257092) (lf 13429788191944845393964)) (node (node (lf 7674638247921714299016) (lf 10940039198) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 6241755205) (lf 17181909176)) (node (node (lf 84023517438318590189256710) (lf 15772057652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136010772) (lf 14698586323) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 14362173526) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 139103053717709) (lf 3326269))) (node (node (node (lf 79791760605864921497911300) (lf 105562780467216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774343) (lf 118211393167559) (lf 16175194343)) (node (node (lf 15944596496403) (lf 12080930868) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 7449747535) (lf 1711436585126035516)) (node (node (lf 153933305774088) (lf 16912449590) (lf 153933305774088) (lf 153933305774088)) (lf 1396149973036613654) (lf 120960574963860) (lf 3277079)) (node (node (lf 88521357582479) (lf 16108052592) (lf 88521357582479) (lf 88521357582479)) (lf 35738356244535) (lf 1843297) (lf 3424585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 720663361889681550) (lf 136355548954736) (lf 720663361889681550) (lf 720663361889681550)) (lf 34638576148511) (lf 193520556818512)) (node (node (lf 110511187370119) (lf 126453501706256) (lf 110511187370119) (lf 110511187370119)) (lf 10920688686960707141640) (lf 127007083520135) (lf 16040911055)) (node (node (lf 15944596496389) (lf 1597475) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 100949364644900102929432590) (lf 141304224522429)) (node (node (lf 88520954912905) (lf 117660629778496) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280873) (lf 1540282755446259734) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (lf 106113677893785) (lf 175926223028272) (lf 61029808136231)) (node (node (lf 9887797121271134789636) (lf 117657945423896) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 828759099802173576) (lf 12101532530700077006856) (lf 132507192107185)) (node (node (lf 117110136283283) (lf 16643981347) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 53331750363153) (lf 17249050817)) (node (node (lf 102814874558611) (lf 15435874371) (lf 102814874558611) (lf 102814874558611)) (lf 12685107355) (lf 1810525) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3441009) (lf 1543577607) (lf 1543577607)) (lf 1351717) (lf 9445602263833815416992) (lf 66527500509225)) (node (node (lf 96217938927759) (lf 13087506460) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 1695939) (lf 137454121795762)) (node (node (lf 17044108140563) (lf 138549740404776) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827497320616) (lf 132506252353737) (lf 3162371)) (node (node (lf 86322065875085) (lf 138551887888456) (lf 86322065875085) (lf 86322065875085)) (lf 35738221912093) (lf 139103322218715) (lf 3473717))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 6641602578041397330052) (lf 14295834821) (lf 139104396091565)) (node (node (lf 1812127763) (lf 13087522846) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 14832771277) (lf 16980599003)) (node (node (lf 118208171548823) (lf 548918) (lf 118208171548823) (lf 118208171548823)) (lf 99517816152213) (lf 8043744303020015894674) (lf 3178761)) (node (node (lf 17044242358287) (lf 126458870415456) (lf 17044242358287) (lf 17044242358287)) (lf 106115557073053) (lf 8265136760400524181660) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 855771350710796430) (lf 106115691405471) (lf 140752589652128)) (node (node (lf 110510650499205) (lf 85772107743256) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331913224) (lf 127008023044231) (lf 8855513644349823500462)) (node (node (lf 46730922074117) (lf 13423108168) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 16040714439) (lf 1139548160517701820)) (node (node (lf 828750302635278484) (lf 15772155968) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184537) (lf 118211594469526) (lf 3293467))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (lf 123708011454621) (lf 106115691389089) (lf 130857387704486)) (node (node (lf 112710479126669) (lf 15771828248) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318609442) (lf 114362699792580) (lf 1153054011731837136)) (node (node (lf 99516071190661) (lf 98967321215016) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607919) (lf 123709085573321) (lf 17248952545)) (node (node (lf 837756402579759250) (lf 16643981379) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824091) (lf 68725718605909) (lf 3506473))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 10773096719422698307588) (lf 1614019) (lf 1958123)) (node (node (lf 927837190414786694) (lf 123155772080156) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 1925339) (lf 843863)) (node (node (lf 30238650343447) (lf 13087703092) (lf 30238650343447) (lf 30238650343447)) (lf 837768498751226002) (lf 8855446076609906966728) (lf 3252619)) (node (node (lf 88521223348365) (lf 14227955796) (lf 88521223348365) (lf 88521223348365)) (lf 68723570810925) (lf 139103053766813) (lf 3408183))) (node (node (node (lf 22541666164741) (lf 83572547584016) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546759) (lf 117111747289221) (lf 15906480301)) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 15906480325) (lf 16846119099)) (node (node (lf 711652314142883974) (lf 14362001462) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163571364) (lf 1531274456545656852) (lf 3326223)) (node (node (lf 52228882882575) (lf 138553498501216) (lf 52228882882575) (lf 52228882882575)) (lf 139100905971885) (lf 53332690034775) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 12953575583) (lf 1892579)) (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 101716168335497) (lf 1646665) (lf 62129722499121)) (node (node (lf 46732801122309) (lf 14362632278) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 1712209) (lf 17181917422)) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (lf 1116994424494424216) (lf 6376104027) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 141300197728433) (lf 66528037642343)) (node (node (lf 918828891648401540) (lf 86871887822876) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433763) (lf 114362699792520) (lf 1153054011731607728)) (node (node (lf 117108525670533) (lf 109962437656616) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833321) (lf 123709085573265) (lf 141304224686305)) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 53332555767837) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 11611218085) (lf 1613893) (lf 68727060930637)) (node (node (lf 10035389090457605734408) (lf 136349911810076) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 15906250925) (lf 6241787981) (lf 25233924200)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (lf 169328817643556) (lf 8855446076609906933904) (lf 3326211)) (node (node (lf 121508719763613) (lf 138552693194836) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 139103322218701) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 92368640737296) (lf 40134926016521) (lf 40134926016521)) (lf 88859811120685952352403462) (lf 1630279) (lf 62129856897103)) (node (node (lf 14161240211) (lf 138549069316126) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 8707854109071898083468) (lf 208915598639164)) (node (node (lf 153933305790484) (lf 1925174) (lf 153933305790484) (lf 153933305790484)) (lf 846777897163456660) (lf 1531274456545656852) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 136354877866086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9298023808194401697948) (lf 53332689936415) (lf 3342661)))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (lf 106113677910161) (lf 1581121) (lf 15168209060)) (node (node (lf 6198790635083801870468) (lf 10201096216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 12101532530700077023300) (lf 13577312605488242360368)) (node (node (lf 99516071190675) (lf 15436374118) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 53331750395977) (lf 16779165886)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341787) (lf 14832853147) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 1351843) (lf 9445602264933595545776) (lf 57731273269289)) (node (node (lf 43433863667727) (lf 98966515908636) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 1695949) (lf 2056371)) (node (node (lf 7822122132367603810436) (lf 126455112319016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 114912724066449) (lf 141303956250817)) (node (node (lf 10478164998020038606868) (lf 13422649416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570860061) (lf 68725718556749) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 99517413499013) (lf 11953868503918561476612) (lf 16980517101)) (node (node (lf 7674638256168252850316) (lf 92369580261406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 7315497029) (lf 2039992)) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136010772) (lf 14295916691) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 15772336214) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 121510330736797) (lf 3277119))) (node (node (node (lf 84122371432583) (lf 9664225296) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 127007486189767) (lf 132507192058063)) (node (node (lf 29138736029715) (lf 442403) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 5436465167) (lf 141304224768221)) (node (node (lf 88520954929301) (lf 12885450816) (lf 88520954929301) (lf 88520954929301)) (lf 106115288703145) (lf 117112082825364) (lf 3375385)) (node (node (lf 105014166282391) (lf 16643981419) (lf 105014166282391) (lf 105014166282391)) (lf 35738356244511) (lf 53332690051153) (lf 3457353))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 855771900802187414) (lf 138554572243056) (lf 855771900802187414) (lf 855771900802187414)) (lf 34638307647519) (lf 193520556802128)) (node (node (lf 110512261111943) (lf 131951059927056) (lf 110512261111943) (lf 110512261111943)) (lf 10920940892388331929636) (lf 127008023109831) (lf 16040911023)) (node (node (lf 29139004497941) (lf 1335363) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 14027448519) (lf 1153060609606910172)) (node (node (lf 101715631349909) (lf 123158187999296) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280857) (lf 118211661586583) (lf 3522841))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (lf 123705863938201) (lf 175926223011888) (lf 127008828350631)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 828759099802157192) (lf 114912455614661) (lf 141303419363537)) (node (node (lf 86321931657349) (lf 16644333688) (lf 86321931657349) (lf 86321931657349)) (lf 97318524493969) (lf 62127843385361) (lf 17249018097)) (node (node (lf 120407060603027) (lf 15436636262) (lf 120407060603027) (lf 120407060603027)) (lf 16845873339) (lf 53332555817045) (lf 3408169))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (lf 29140078370853) (lf 1597507) (lf 893035)) (node (node (lf 113810124972175) (lf 109961632350236) (lf 113810124972175) (lf 113810124972175)) (lf 4094009381) (lf 1794255) (lf 991335)) (node (node (lf 30238247673875) (lf 12080037940) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 123709085524113) (lf 3187075)) (node (node (lf 103914386186389) (lf 117661971955796) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311917) (lf 123709890977949) (lf 3506485))) (node (node (node (lf 22541666164743) (lf 3506557) (lf 22541666164743) (lf 22541666164743)) (lf 1368103) (lf 117111478853765) (lf 132507057627309)) (node (node (lf 10134659219) (lf 109961766567966) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 15906513101) (lf 16980598971)) (node (node (lf 118207768879239) (lf 1597494) (lf 118207768879239) (lf 118207768879239)) (lf 103916265447589) (lf 1744981) (lf 3211529)) (node (node (lf 34636696870935) (lf 15772418144) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472877) (lf 9298167940976811344028) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 12953575611) (lf 1153045214430625952)) (node (node (lf 92919001325701) (lf 86871619387416) (lf 92919001325701) (lf 92919001325701)) (lf 101716168335525) (lf 7896134315035445444742) (lf 1974385)) (node (node (lf 46732801155093) (lf 14227767331) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 13893165199) (lf 1153060608667254972)) (node (node (lf 828746454143238280) (lf 131954281152576) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614182553) (lf 14430027926) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (lf 106113677861009) (lf 141300197744817) (lf 127008761233574)) (node (node (lf 95118293049477) (lf 131951596797976) (lf 95118293049477) (lf 95118293049477)) (lf 1433773) (lf 936859236700815496) (lf 1153054011731837104)) (node (node (lf 117108257235077) (lf 11274731560) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849681) (lf 132505178595529) (lf 17248952513)) (node (node (lf 981871590655615122) (lf 16644595832) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 68725718605853) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 10773132750418740527108) (lf 1630403) (lf 1925347)) (node (node (lf 927837191354310790) (lf 126454307012636) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 1053962173398220994) (lf 843831)) (node (node (lf 47830836387863) (lf 109963242962996) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 8265082710607389065360) (lf 3260675)) (node (node (lf 103914654638229) (lf 15772319828) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810909) (lf 123709890928845) (lf 3473719))) (node (node (node (lf 40133852209157) (lf 85771570872336) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 13758931077) (lf 139104127393965)) (node (node (lf 10403111059) (lf 126454441230366) (lf 10403111059) (lf 10403111059)) (lf 3154436111) (lf 13758931085) (lf 2072701)) (node (node (lf 963853893275631750) (lf 15033172022) (lf 963853893275631750) (lf 963853893275631750)) (lf 846777897163571348) (lf 186923151433748) (lf 3457297)) (node (node (lf 52231030431767) (lf 15435915366) (lf 52231030431767) (lf 52231030431767)) (lf 139100905971869) (lf 53332690034719) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (lf 88521357598865) (lf 12819325087) (lf 15906414757)) (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (lf 101716705222821) (lf 40136939708425) (lf 13577312605488510992464)) (node (node (lf 83418980732527781374738436) (lf 15033172003) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695672361) (lf 53331750412361) (lf 140754267521214)) (node (node (lf 32437673631771) (lf 13423370312) (lf 32437673631771) (lf 32437673631771)) (lf 1116998273120665752) (lf 6376087579) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (lf 1335331) (lf 141300197728417) (lf 62129454243913)) (node (node (lf 918828892453732493) (lf 10469269532) (lf 918828892453732493) (lf 918828892453732493)) (lf 1532079) (lf 114362699776136) (lf 1153054011597390000)) (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 132505178595473) (lf 141304224686273)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 68725987057741) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 46734412161093) (lf 68727060930605)) (node (node (lf 6493974569610265067656) (lf 138548935098396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 7315529805) (lf 2097401)) (node (node (lf 30238650327059) (lf 126455917625396) (lf 30238650327059) (lf 30238650327059)) (lf 169328817643540) (lf 8855446076609772716176) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 123159664394326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472891) (lf 123709890863261) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 98965710602256) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196615) (lf 43435608825863) (lf 62129856897071)) (node (node (lf 7748434236364146507923) (lf 11274616867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 1695823) (lf 1711436585126035516)) (node (node (lf 1261021641035644936) (lf 16107044918) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638307581975) (lf 121510330785989) (lf 3326229)) (node (node (lf 10551960982613777367054) (lf 138553901154406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 9298023808194401632412) (lf 12913153249393756520478) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (lf 123705863954577) (lf 35738356260913) (lf 129757540286628)) (node (node (lf 7379454313395251101828) (lf 13087473688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 828759099802173604) (lf 12101424440460528091144) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 1925283) (lf 117108257235091) (lf 117108257235091)) (lf 62125695639569) (lf 62127843418185) (lf 17249050873)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 1414164371881811994) (lf 14698569883) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 1368227) (lf 9445602264933595545760) (lf 66528037642313)) (node (node (lf 9961593105863934074886) (lf 10469425180) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703013) (lf 1679555) (lf 1859795)) (node (node (lf 7822230218758660702340) (lf 15771959336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607913) (lf 132506252353741) (lf 141303956119745)) (node (node (lf 10478164998020038557708) (lf 15772221512) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 35738221977645) (lf 68725718556701) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 12148121765) (lf 117111747322053) (lf 16175177933)) (node (node (lf 7674638256168252850312) (lf 98966650126366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 5167947789) (lf 17181909176)) (node (node (lf 87421443301523) (lf 136351522422836) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447603) (lf 14698602707) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 131955757547606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138605) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 92918464454791) (lf 109960827043856) (lf 92918464454791) (lf 92918464454791)) (lf 783718705347707014) (lf 113812943986823) (lf 132507192058031)) (node (node (lf 46730922074131) (lf 1335350) (lf 46730922074131) (lf 46730922074131)) (lf 11745419407) (lf 6375989319) (lf 139105067180221)) (node (node (lf 101715094462613) (lf 13087801408) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703129) (lf 990909030104334484) (lf 3408153)) (node (node (lf 105014032031887) (lf 16644923512) (lf 105014032031887) (lf 105014032031887)) (lf 35738356211759) (lf 1585320401457348688) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (node (lf 855771900802187406) (lf 138555109113976) (lf 855771900802187406) (lf 855771900802187406)) (lf 11732417495893935570990) (lf 140752589652176)) (node (node (lf 84122371432581) (lf 136349106503696) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 118211393151111) (lf 131407143362735)) (node (node (lf 46731190542357) (lf 1597603) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715618958) (lf 16040730831) (lf 1153060609606910140)) (node (node (lf 6789122479188201341064) (lf 126456722931776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 14430126278) (lf 3244315))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (lf 106113677893777) (lf 106115691421881) (lf 131407143297191)) (node (node (lf 95117487743109) (lf 126454038577176) (lf 95117487743109) (lf 95117487743109)) (lf 385069) (lf 110514274869385) (lf 141303419347153)) (node (node (lf 99516339658901) (lf 16912449571) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 62128917192721) (lf 17249018081)) (node (node (lf 120409073885339) (lf 16107044931) (lf 120409073885339) (lf 120409073885339)) (lf 12819325107) (lf 68725987057755) (lf 3424553))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 29139809902597) (lf 565315) (lf 909419)) (node (node (lf 96217938911367) (lf 116558702215196) (lf 96217938911367) (lf 96217938911367)) (lf 3020201997) (lf 1925327) (lf 991319)) (node (node (lf 47830433718291) (lf 105565196386356) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 132505178546321) (lf 3195139)) (node (node (lf 121506572230805) (lf 123159530176596) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311901) (lf 139103053766869) (lf 3522869))) (node (node (node (lf 40133852209159) (lf 3539325) (lf 40133852209159) (lf 40133852209159)) (lf 30239724216359) (lf 13490495621) (lf 16980484301)) (node (node (lf 10403094675) (lf 116558836432926) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 14027432077) (lf 2056411)) (node (node (lf 118208171532435) (lf 13422362678) (lf 118208171532435) (lf 118208171532435)) (lf 101716973625493) (lf 51132995510293) (lf 3293453)) (node (node (lf 52228882915351) (lf 131956428636256) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472861) (lf 9298167940976811278492) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (lf 88521357631633) (lf 106115691307167) (lf 140752589553824)) (node (node (lf 110511187370117) (lf 10200834072) (lf 110511187370117) (lf 110511187370117)) (lf 92919941079177) (lf 8486430125394151096454) (lf 62129856946281)) (node (node (lf 29139004465157) (lf 14228414548) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 16040714383) (lf 17249034479)) (node (node (lf 828750302635278472) (lf 136352327729216) (lf 828750302635278472) (lf 828750302635278472)) (lf 864792845361676440) (lf 118211594469526) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 141300197744801) (lf 130857387475110)) (node (node (lf 112710479093893) (lf 136349643374616) (lf 112710479093893) (lf 112710479093893)) (lf 1417379) (lf 936859236700815496) (lf 1085498367919390896)) (node (node (lf 117110136316053) (lf 105564391079976) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 114912858284177) (lf 17248821441)) (node (node (lf 981886983952629915) (lf 16912449603) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 53332555767885) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (lf 99517413531813) (lf 1728707) (lf 2056427)) (node (node (lf 10035389073414974177288) (lf 15771861020) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12685025453) (lf 1679437) (lf 712759)) (node (node (lf 30238247673863) (lf 116560312827956) (lf 30238247673863) (lf 30238247673863)) (lf 33538661720085) (lf 8855378520966094717072) (lf 3293443)) (node (node (lf 121506840682645) (lf 131955623329876) (lf 121506840682645) (lf 121506840682645)) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 86871082516496) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 14295801989) (lf 9298240007368015970476)) (node (node (lf 12013723795) (lf 131951999451166) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 15906611405) (lf 208915598770268)) (node (node (lf 1253401) (lf 15435874358) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 186922681532436) (lf 3522833)) (node (node (lf 10551816850382935736334) (lf 15772467302) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 139100905906333) (lf 53332690001999) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677910169) (lf 12819226783) (lf 15839543492)) (node (node (lf 110512261177481) (lf 10200989720) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 44535120453641) (lf 13577312605488510992432)) (node (node (lf 83418980840616371454885892) (lf 15033720928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 62126769446957) (lf 62127843434569) (lf 17181917374)) (node (node (lf 50029859676187) (lf 14227767363) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 14832853203) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (lf 303139) (lf 141300197695665) (lf 62129454243881)) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (lf 1925295) (lf 647245) (lf 2056419)) (node (node (lf 117110136283269) (lf 117659019165736) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607917) (lf 123709085556937) (lf 141304224555201)) (node (node (lf 51129237069845) (lf 123158724870216) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311931) (lf 53332555702301) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (lf 12148088997) (lf 46734143692805) (lf 13429734148749316948012)) (node (node (lf 7674566190327676371080) (lf 10603487262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 5436448781) (lf 17181909176)) (node (node (lf 30238650327047) (lf 12080472116) (lf 30238650327047) (lf 30238650327047)) (lf 169328347742228) (lf 14430150867) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 126458199326806) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399665309) (lf 139103322218653) (lf 3277117))) (node (node (node (lf 79790579942186610048679940) (lf 9664118800) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005338443943) (lf 98531217821735768159698950) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (lf 11879702671) (lf 6376005711) (lf 1711436585126035516)) (node (node (lf 153933305790472) (lf 16643981366) (lf 153933305790472) (lf 153933305790472)) (lf 4228309015) (lf 120960574963908) (lf 3211543)) (node (node (lf 88521357615255) (lf 16107044971) (lf 88521357615255) (lf 88521357615255)) (lf 1564735) (lf 12913148743045081579550) (lf 3408201)))) (node (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (lf 123708011454623) (lf 1441187619047702576) (lf 15839297700)) (node (node (lf 7379454317793297612932) (lf 109961363914776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 792726454291169416) (lf 12101532526851584983048) (lf 141303419363565)) (node (node (lf 99516339626131) (lf 16107044899) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446929) (lf 62128917192781) (lf 17249050865)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 16846119067) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466531) (lf 9445602264933595480224) (lf 66528037642281)) (node (node (lf 87420906365063) (lf 105563585773596) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 1794253) (lf 1859763)) (node (node (lf 7822230220957683957892) (lf 131952670539816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030800529) (lf 123709085556881) (lf 141303419248833)) (node (node (lf 88521223397525) (lf 131954818023496) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (lf 11611185285) (lf 13758963909) (lf 16175177901)) (node (node (lf 7674638256168252833928) (lf 10603642910) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 7315628109) (lf 17181909176)) (node (node (lf 118207768879251) (lf 138550545711156) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 14430134419) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 136353804124246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 139103053652125) (lf 3375425))) (node (node (node (lf 110510650499207) (lf 117657408552976) (lf 110510650499207) (lf 110510650499207)) (lf 1035923583015338118) (lf 127008023060679) (lf 16175194319)) (node (node (lf 29139004465171) (lf 12885426211) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 7449731143) (lf 141304224653533)) (node (node (lf 101715631349911) (lf 109964048269376) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184565) (lf 120960574849172) (lf 3424537)) (node (node (lf 105014031999119) (lf 16912449643) (lf 105014031999119) (lf 105014031999119)) (lf 35738356211743) (lf 193520556818524) (lf 3539273))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25d2504c3ff0841 0x12e2505c96f0c66 0x18142ff851f0bd6 0x283e4298826941b) (w 0xfa41b94a118efe 0xdca509c13104b6 0x285e0988a1584aa 0x286616a82d703a9)) (q (w 0x103620684110571 0x286e041808f002d 0x1dec3b0881b0b05 0x160a50ec5f102ee) (w 0x4341aa4a1f8be2 0x288e43487c89443 0x218442f4a258ef6 0x1bbc514c825144f))) (q (q (w 0xa516c5ff1457 0x32a517c06500d6 0x1ae43894a31860a 0x28d632d87049467) (w 0xe8c0d94a378dc6 0x5a51cc1d703be 0x15dc2bc803b0242 0x28f637087049477)) (q (w 0x5a51fc1630b11 0x1632520c15d02c2 0x11942bd4a4388f2 0x2102523c137148b) (w 0x292634a86ef144e 0x287a525c10506a9 0xbec13f4a1f829a 0x263c1c6892e949b)))) (q (q (q (w 0x294638e8a3c949f 0x103e205840f0571 0x1c223c6c8610f19 0x1b7a529c6e10e46) (w 0x87c4c746df870a 0x1e3a52ac9e911e2 0x6f43c7c7c110a6 0x21843f0435186a2)) (q (w 0x29661c58a4e94af 0x296e394871d1321 0x2502401c85d1005 0x293e5278a59070e) (w 0x208a52cc3e114a5 0x1cbc3054a5d90d2 0xe041c2894094bf 0x298e38e86d494c3))) (q (q (w 0x1622532c8530f81 0x25444a78a678aae 0x18ce319869a94d3 0x1c5a535c48100c1) (w 0x1c8c4c74a6d8826 0x1c52537ca5b140e 0x21844084a718cf2 0x24b253ac82514e7)) (q (w 0x29de44b8961070e 0x18b252eca5d1035 0x20b44154a7988fe 0x180c53ec7e714f7) (w 0x2a0652b87be94ff 0xd5a541c8250c01 0x2a1e3ab8a858f7e 0x22ba544c47f0b15))))) (q (q (q (q (w 0x293c44988990712 0x2a2e4298812949f 0x2092546c8650de5 0x11742bb4a8f90c2) (w 0x24ac1c6895c9523 0x1b843834a6194c2 0x2a56240858c9527 0x231a54bca230fbd)) (q (w 0x56254cc8bb025e 0xcbc15c41598eee 0x2a7622e857e9537 0x1c2a54fc20d0405) (w 0x1c32550c5a30ca2 0x1d743c84aa38cb6 0x1edc41088088f23 0xae2552c2ab0972))) (q (q (w 0xdb2553c64b0d02 0x2aae0918aa9868e 0x5a556c123002d 0x1d543dc4aaf8902) (w 0x155c2bc47b98556 0x2ace20982089563 0xf84127840d0875 0x2ade1f68708956b)) (q (w 0x62255cc3f70845 0x4a44a74abb841a 0x15e254cca99024e 0x176c2664abd8bba) (w 0xe044964abf8b92 0x13842594ac1928a 0x21843df4ac38962 0x24944d68016958b)))) (q (q (q (w 0x177c330870c935b 0x2b2641687c4958f 0x29d43024acb902e 0x176c090857e959b) (w 0x2a042124acf88ba 0x2b4e566857295a3 0x1b5a56ac82d102d 0x11345574ad78e3a)) (q (w 0x2b6619e82a4955f 0x2b6e112820d11d5 0x1f8c428c85310a1 0x2b7e539884e95bb) (w 0x181a570c6e30b41 0x1edc1554ae38ba6 0x1d4615d87510f6f 0x2b9649c838d13d1))) (q (q (w 0x168255bc5d7156d 0xa920d2c561034a 0x2aca573c32f049e 0x57c00b4ab3843e) (w 0x49c0c84ae982ca 0x238c00b4aeb8446 0x58c0b2815f11b2 0x267452088e891b3)) (q (w 0x6f246cc8d91226 0xf9c22148e38b72 0x11ec4da4aed8446 0xad41a54aef890a) (w 0x8f41c4837f04fa 0x3bc237801695e3 0x13a426685990d86 0x26f411e85790af6)))))) (q (q (q (q (q (w 0xec01c861a937b 0x26f4072801715e7 0x26f62ab823d0b12 0xd54532ca6510c5) (w 0xf3457bc6f315eb 0x28ea57cc1050b72 0x29943794a3b957e 0x2ab257dc35b157f)) (q (w 0x26f44d94aad826e 0x189402f844d091a 0x156427784cc937b 0x98c01c857b0afe) (w 0x185c30d828d05b2 0x1b6c4ed823d08c6 0x12d4018837095fb 0x15fc2ec84e307ea))) (q (q (w 0x156c266801708ba 0x1b0a57fc6c10ab2 0x5c26683470b32 0x15ec2bc846508ba) (w 0xad457fcaad15fe 0xdfc1c1827d055a 0x276c11e81b515fa 0x4cc2bf4afd8db6)) (q (w 0x133400b85db08ba 0x2c0651d85590ab6 0x2a7257ecafd1192 0x15642668b038bb6) (w 0x12d4271857e960b 0x156c2668a1b08ba 0x118c2bd445d8ab2 0x1176226845d1437)))) (q (q (q (w 0x1174096811d002d 0x2a041aa445d889a 0xefc584ca09160f 0x46410088c911d2) (w 0x614579801701ce 0xe2c4c180f702fa 0xbf41c2895112d6 0x8f41c6827d05f6)) (q (w 0xc6c39289dc95e7 0x194430c4b0b884a 0x63a587c243161b 0x168c3794b11812a) (w 0x2c56237857a9627 0x28ec23585990bcd 0x2c5258bc57b0af2 0x11340b38017026e))) (q (q (w 0x2a5c1bc4b198aae 0x2c6e35c871a952f 0x139430b4b1d947e 0x2ba258fc54b09c2) (w 0x2c862ab817d162e 0x2c8e44b83851289 0x2c961428b0f0d39 0x2c9e0928119002d)) (q (w 0x5a594c7291301 0x162438d8167162e 0xd541fb888d01ee 0x1f843e084211412) (w 0x217c43187570eb2 0x22c42dc8b0d0df2 0x225c44a83bf0e3a 0x28ec1c1828d1116))))) (q (q (q (q (w 0x8f42fc88ab1126 0x1b4436d8a4f0aae 0x2cb652b885e9657 0x29941a94b2f8842) (w 0x2cc6092819094cb 0x2cce3d388530fc5 0x117259ac4eb0cdd 0x117602f823d08f6)) (q (w 0x186a59bcb070849 0x2cee1218b3988c6 0x2c1259ec6eb0d85 0xad457f8a3b026a) (w 0xd4a57fc27d055a 0x2cec1e685b9157e 0x1c744584b05912a 0xe0c57f4b05960a))) (q (q (w 0x2bfe36d823d06fe 0x222c57f8b050da9 0x8f4226847b1602 0x2c16455862500be) (w 0x2bd259dc6cf112d 0x2cfe2bc86f301ee 0x162401d80e5002d 0x155c2cc85770af2)) (q (w 0x2bc407785889683 0xa045a086c3071e 0x12142ab8b2b099a 0x8f42268b3b1146) (w 0x22ac312862700be 0xe3a578c6d50db6 0x2cac1408b418e52 0x113457884bb091a)))) (q (q (q (w 0x2c14312862700be 0x2c92578c6db0daa 0x2c96290831b0c82 0x20e2595cb3b1145) (w 0x28ea41cc4b91006 0x8f4226848d0aae 0x21145924b3b80be 0x1d6e3ac875b0f4e)) (q (w 0x1862592c7e30fca 0xc6c1428b438486 0xd9c2bd4b458c82 0x1a7424d8b0d08a6) (w 0x1d643ae88430ffa 0x1ae45a287a70f56 0x11cc25d866f0e36 0x190418d85211156))) (q (q (w 0xf1c2124b45915a 0x2d1459d888b168f 0x22c4456831b164a 0x22ac132871d0e4a) (w 0xdfc44c86d5113e 0x9f417d82ad1126 0x17c11e86db0706 0x2c14312862715e2)) (q (w 0x2c1642987f895e3 0x2d162508b25904e 0x21aa5a4c6e10e25 0x21343a44b4b80e6) (w 0x185a5a6c0030f66 0x116a5a7c65108a6 0x12e440087450fda 0x186c16c866e96a3))))))) (q (q (q (q (q (q (w 0xb641524b538c2e 0x7725aac66f05a6 0xfac15c4b578346 0x2d6e42987a696b3) (w 0xf645ac4b5d9086 0x2d7e32886f096b3 0x1d5c5b0c85f0de5 0x2d9651486f296c7)) (q (w 0x11bc5a94b678c0a 0x2dae1e0835296d3 0x2db62b48b4f0ddd 0x15a25b7c8250c09) (w 0x22ac5a98453159a 0x2dc645088b10b62 0x2dce40888610fed 0x1c94456852116e1))) (q (q (w 0x160424684bb0e3a 0x2bc4312805f089a 0x29d42b44b718926 0x2dde169861896eb) (w 0x16825bcc0890549 0x185a5bdc1a10b96 0x199c30c4b7d8cce 0xd2437286c296ff)) (q (w 0x2e0e12e836a9703 0xfbe1ed83ef0571 0x2cd23a9c7550ea5 0xa9430d82d30d52) (w 0x1aa61c182570c32 0xac41a586e70d85 0x157423880070cde 0x1d5635484cd16a6)))) (q (q (q (w 0x186c59ac28d0db5 0x11343aa84eb170b 0x2cd430c4b87847a 0x22ac3928b87166b) (w 0x2c343774b898926 0x1d5c4088568961b 0x18c24e87f71717 0x22c42d884731712)) (q (w 0x114c5c24b899142 0x1c944564b859712 0x12143128b850a42 0x9f25c2caf11146) (w 0x2e3602f8b89847a 0x1814413875b1051 0x22623adc8ad0a42 0x1894132875b0e52))) (q (q (w 0x2bc445088b10b62 0x1c745c288930e4a 0x1fb422c475b96e2 0x12e44008af18e8a) (w 0x227c23f8b2a96e3 0x47c554475b8eb6 0x2cae50b80171553 0x15b25c2c6e30d85)) (q (w 0x186a5c7c5b30222 0x2e4e2b48b9188a6 0xd543028a8f0f7d 0x28a65148604951f) (w 0x10823adc75b0da9 0x2e5e2ff8b9594fa 0x2e664a286cf12a1 0x204c3ac88630ddd))))) (q (q (q (q (w 0x10fa5cec56d1737 0x1b3c4b04b9f8762 0x1bca5d1c9831743 0x2a042104b2f965e) (w 0x15b25d3c355174b 0x14843024ba9821a 0x2eb65b285fe9757 0x2ebe35982d30d55)) (q (w 0x287c5d8ca5d0bfd 0x2ed636789689767 0x2ede179829104f9 0x1bc25dcc6e90571) (w 0x2eee1e08425165a 0x1df250ec14d1439 0x1ff25dec6f9144e 0x2f063d58bbf905a))) (q (q (w 0x190429082890942 0x2d0c1a94bc38636 0x19443f087570f7e 0xf045dd8b43884a) (w 0x2f1e3af8784978b 0xf8c2074bc982f2 0x2f2e10884430882 0x218a5e6c14102ed)) (q (w 0x1bbc2b58bcf9516 0x186430d865108a6 0xf0455f8a2097a3 0x1d2c3a4800297a7) (w 0x2f5e1218bd097ab 0x16c45ecc3c115ed 0x1bbc5a7857297b7 0x1d7443188170ae7)))) (q (q (q (w 0xd5c3e087c50eb2 0x12723e0c10d17ae 0x1f025eec56b16e6 0x1f063ad85b10c4a) (w 0x2f7e17d82f30875 0x8125f0c6510ddd 0x1bc0bb4be3833e 0x1d64409856897cb)) (q (w 0x157459e4be790c6 0x2fae01e826297d3 0x108a5f6c4db0ddd 0x3dc2b54bef8612) (w 0x181450787a697e3 0x1eb63af87ac8f4f 0x12723e8c75f0fa1 0x5a507c605164a))) (q (q (w 0xdb450b8bf3868e 0x2fd613b82b8942f 0x2fde29086410941 0x67c0ed4bf980ea) (w 0x2ff6086835697f7 0xaaa3afc75f0f8d 0x9845f947c7969a 0x11c25a6c37306da)) (q (w 0x186430d803309d6 0x9f2354c2570d52 0x2c943024bf3856a 0x1d42908a0e964b) (w 0x2ffe4bf892f131a 0x148c141c7a70505 0x1d45e188850632 0x1bc29382829803)))))) (q (q (q (q (q (w 0x30044df887d0636 0x14840388a0e8507 0xa0c499893f10e6 0xbf417980d917fe) (w 0x1ba439487250572 0x130427084ed0d86 0x11c404f855f068e 0x90c12b825d002e)) (q (w 0x185c30c8453007a 0x99411e8473089a 0x148449f44c180be 0x283e14186051266) (w 0x283c4bf8bab1319 0x139417e82f301b2 0x1ba433782b909e2 0x99411e87290e4a))) (q (q (w 0x217c3ab88250c92 0x157c1a386c30dde 0x9741308017013e 0x8f4239844d0486) (w 0x283e32886ed00be 0x9f415687250cdd 0x1aa4507861b09d6 0x8f422684c10c92)) (q (w 0x2a12260c6ed00be 0x2f0c4ad46a9821a 0x2e42507c075128e 0x1aa42b58a858486) (w 0x5e2354c10d1022 0x43435487570efa 0x1aa62d88075141e 0x283e4978bd31255)))) (q (q (q (w 0x25345c8cbd312fd 0x1ca43928a0f0d52 0x18c5c346a98b62 0x186430d845317ba) (w 0x1b0a507c56508e6 0xae42af86e90692 0x2e1e12c8253002e 0x11344c68521141e)) (q (w 0x1c944c5805f047a 0x1bb40868b9117a6 0x20442b64a0f8b62 0x30064128b918eae) (w 0x2d5a601c5b10c0a 0x1be415c80170762 0xb6412c84ef09e2 0x185c30d8b530ca2))) (q (q (w 0x114c2b44b578dda 0x3dc08388bb16ae 0x1d5c408885f1806 0x256c2908605104a) (w 0x283c4a689590e4a 0x16c402f823d089a 0x283e23982650d52 0x283c5abc3890db5)) (q (w 0x11cc26086a904ee 0x15943ad862504ca 0x1b542d8848508fe 0x1aa6290849a8983) (w 0x12e2507c7b30555 0xf4415c4c03900a 0xfa41eb82b8980b 0x285e1c18a17180f))))) (q (q (q (q (w 0x2112604cb2d0df1 0x302e4148845908e 0x2812606c6050d3a 0x1682607c71d0e4a) (w 0x2f0a608c6e70342 0x19ac30c4c1380ea 0x186c2758754982b 0x8f414682930c32)) (q (w 0x11c40198754982f 0x1d5630c861b09d6 0x250c60bcc170db5 0x296c60787251826) (w 0x11344e18a010daa 0x11fc312826508e6 0x16cc5694c19890a 0x159438e8c189837))) (q (q (w 0x1efc430877c9833 0x306660c86d4983b 0x2fdc3ff87ad050d 0x24bc4c680750c82) (w 0x83c06f4c1f92fe 0x308e08388c49843 0xdb2612c031013d 0x211c3fd4c2785aa)) (q (w 0xd2a614c7810ff7 0x30a40bc40f181e2 0x1484293887c9857 0x1d6c2608c18985b) (w 0x306605281de8983 0x30be4b08c131259 0x108a618c6690e15 0x1c44394c338fc6)))) (q (q (q (w 0x30ac5fb4c3580ea 0x28443024c2b80ea 0x19a430c4c3782f2 0x30ee229856e9873) (w 0xa61eca730ef9 0x2caa3a2c7450e86 0x6741024b2b8706 0x31063678978987f)) (q (w 0x31162608c4393c2 0x1e043d4c8470f51 0xc5788742988f 0x2bc639489608e87) (w 0x16c45e98c498d9e 0xa1434886049897 0xc6c3ab87a5104a 0x95c2b4892d1022))) (q (q (w 0x185c30c84530486 0x1e964ba85b10ca2 0x5440bb80630969 0x20143a587490006) (w 0x146407e810b141a 0x148422989670ada 0x204c30285690a26 0x1d5c3ac877d104a)) (q (w 0x23ec4b1885f10c6 0x25d43d286ef12e2 0x1b3c2d88625128a 0x2eca3d2c72504ca) (w 0x193c5dc48138be2 0x28365b187e08c9f 0x30f40b94bb3884a 0x31360a08bb98ada)))))))) (q (q (q (q (q (q (q (w 0x3122627cc3d0ad9 0x8dc5fe47a58f4a 0x1e9662587a49893 0x2544625c3830db5) (w 0x311436a87a50f82 0x28ba628c75b0982 0x314e0b98179028a 0x1d5c408885f0ae5)) (q (w 0x1d2c3a48c530efa 0xf141db82ab0f66 0x1c944ee831b1766 0x2764488899b0b62) (w 0x24dc17187291306 0x8f44b58c5104fa 0x1b543d2862500be 0x15ce3ad84c1188a))) (q (q (w 0x285e11e8a1704f9 0x16c4408885f16d9 0x314e0a7817698a3 0x1d2c3a48a2f0006) (w 0xf141db82ab0f66 0x1d5c3be87e11616 0x1b6c1bf898318a2 0x285c1718277126e)) (q (w 0x42c08388c912d6 0x25442b980f701fa 0x24444ec89db0f82 0x17c22687a51336) (w 0x1b54260875b0c4a 0x214c3bf44c1988a 0x5cc3d2c7e30ae7 0x13023e0c4230f67)))) (q (q (q (w 0x1b8438a44c18e3a 0x130626086d4942f 0x2042517c23d176d 0xefc5c7842514ae) (w 0x295e2d988bc9023 0x424585c06d02f1 0x31163678974976f 0x181407b85a30af1)) (q (w 0x31463bd882302e6 0x304c5778afd1369 0x260c4ed89dd126e 0x99411e8473089a) (w 0x26d257ec62500be 0x260c4ee89371826 0x315e29089dc98ab 0x17c226847b15fd))) (q (q (w 0x1b3c49b4aff8c4a 0x13342cc871a98b3 0x155c2bc857b09d2 0x24f4313844d090a) (w 0x9f449682fb18b2 0x113411e805f155a 0x304c472493d9896 0x204c1038bff11de)) (q (w 0x168c0e981c908a6 0x1c9457e85790af6 0x99423986b90e32 0x186a0e4c75b0c4e) (w 0x204e00b81d388de 0xfd40e486c30ab6 0x18941bf835d06ca 0x298c625823d155a))))) (q (q (q (q (w 0xbf415a82ad127a 0xadc57f844d05f6 0xd1c40941c980be 0x1c943678c549027) (w 0x11cc0e486d70e52 0x2bfc625875b04ca 0x1ca461741c9856e 0x1c944ba4afd88e6)) (q (w 0x259c36a8afd17ff 0x312c3ad82650392 0xfd20e4c2b715fe 0x155c51d86db06fe) (w 0x8f422681c9090a 0xad41568a6300be 0x2c640b541c9856e 0x13342cc86c3068e))) (q (q (w 0x15e42bd858909d2 0x2ab431284850aae 0xadc226823d00be 0xdc401e801695fb) (w 0x15e42bf86c10ab6 0x113411e805f155a 0xd7c4094b198392 0x3740e880d89027)) (q (w 0x18543578c1f0506 0x98400b855b0af6 0x204c1b88243184a 0x2c642d185e7169a) (w 0x1894313826508e6 0x312c11e8aad0eb6 0xbf449e85f914c6 0x131425d81c905e6)))) (q (q (q (w 0x113457e848d0a0a 0x74602f82b715fe 0x7441bf872917bd 0x1e940bb41c98392) (w 0x9f2141c42503a3 0x17c11e8c4b0392 0xf1c2dc8bb28393 0x24f639289ce9027)) (q (w 0x274c36a88130636 0x204e53184c10392 0x7244098c4b1269 0x301c59548138982) (w 0x2712556c23d04ee 0x26cc23f8afd8d9e 0x99449e84731826 0x24d43ad84c10daa))) (q (q (w 0x204c4638969155a 0x1304226805f139a 0x72436a8b290392 0x217c37741c98982) (w 0x13045da48138eae 0x2bfe0848178955b 0x26cc2398c131651 0x1b543ad8265127a)) (q (w 0x130455689c508fe 0x27342268c16927b 0x121449e89350e4a 0x1b5455689c508fe) (w 0x24f653184c10c4a 0x28ee4c58a3b117d 0x1622556c3891681 0x2cae0b98b198282)))))) (q (q (q (q (q (w 0x2c3e1a98b0f0de1 0x12325a6c19d03b1 0x17c11e844d1602 0x82410788769603) (w 0x108421283f7063e 0x20ac0a0875d0fce 0x5a5dac6030b06 0x25cc105819d16d2)) (q (w 0x1d245db800297bf 0x16d425c88050e96 0x1d743bf882b0c0a 0x10843f187e70eb2) (w 0x51c0a88bdf07ee 0x25c447d89630282 0x25d429089790782 0x2a419880de8e93))) (q (q (w 0x18c0388877041e 0x1f8c3ac877f02ee 0xfdc20a84210572 0xc7c141474b92e6) (w 0x81c107887700e2 0x1d2c5ef816d01da 0x237c5da85eb0e92 0xf04239844d143e)) (q (w 0x25d4290896b12f2 0xa0e05480da82db 0x21dc46f864f041e 0xc2418f85f10e36) (w 0x1084212860307ee 0x206c3b087df1046 0x25ac4bc83c102da 0xd520b6c9750a42)))) (q (q (q (w 0x2a3a3a4c7570f7e 0x5b445e81050b72 0x259c2908c2f04ee 0x1434282848508f6) (w 0x8f423984bb09ea 0x1894313805f04ca 0x25e44b083c112ea 0x2c0423f8b3a82db)) (q (w 0x5b457c88bd0e97 0x25e44b987290e4a 0x5b649e8a630eb6 0xadc3248b3504f9) (w 0x189402f823d0e96 0x1efc42f8b0e8eb3 0x10843aec7e10eae 0x315c577477f8782))) (q (q (w 0x209430286cf090a 0x1d5e379885f0eae 0x9dc40487510c9d 0x24444ec8c550972) (w 0x16d42d386cf1336 0xff41fc871b0eae 0x11cc392877f07ee 0x18943138265047a)) (q (w 0x121427a83c10eb6 0x5b449e875908f6 0x1d5e36788c88ea3 0x2c646284759890a) (w 0x13bc2bb48058aae 0xfcc058846b05c2 0x1ba43278017099a 0x162438d81670dce))))) (q (q (q (q (w 0xde41fb83ff1166 0x20143b087c91632 0x28bc1c78277051a 0x155c46286db0a42) (w 0x1d6436788c908fe 0x1134467872511a2 0x189c02f8265047a 0x5b449e81c914c6)) (q (w 0x1d6c57c87510eb6 0xfce56483548163 0x1d460b9846b8f06 0xefc08285890282) (w 0x12142ab874b11aa 0x298c500875b127a 0x1d6436789e08eb3 0x2c60b68a630162))) (q (q (w 0x4142dc83cd151d 0x155c4bf8a3b0a42 0x1b3c4c1847f090a 0x2c44c88725131a) (w 0x1d6c02f823d089a 0x1ca40b6893d14c6 0x160c52e86028163 0x1d66614817682db)) (q (w 0x12d23b0c46f0afd 0x118c2bb47c988c6 0x206e20a871a900b 0x2e62411c64f0572) (w 0x1214467c1c90162 0x2f244174a1f8daa 0x5c07b8b169477 0x5040b3871b02e6)))) (q (q (q (w 0x28241fb88dd14d2 0x1fac3f387850842 0x1814415882f105a 0xf1c392895b0a42) (w 0x155c2c085f9047a 0x1e164af85b912b2 0x25143c28aad128d 0x2c44ac874b1176)) (q (w 0x113424686db137a 0x724531875b0c4e 0x24f450f86d50982 0x233c36a40b180be) (w 0xd52058c0b108fe 0x1c744af41c98f8a 0x2c436d86d5070a 0x374055854a8983))) (q (q (w 0x18123adc22101aa 0x21c06b478594fa 0x24f60398bc2919f 0x37406a84e70a95) (w 0x1cc3ad888892b3 0x250c17e8bc300c6 0x1b6c1c68a2f04fa 0x99423f84851386)) (q (w 0x17e402f8473047a 0x2c452d8725181e 0x26f65318c4314c6 0x16cc50fcacd171d) (w 0x15e417d8b1a94bb 0x1b6c1c6818504fa 0x13142f38a5d13a6 0x270c24685210976))))))) (q (q (q (q (q (q (w 0x17e402f844d047a 0x20444e94a6991aa 0xe344a1831b08ba 0x28043138a690db6) (w 0x296c4de88d5181e 0x204605884c114c6 0x274c2128111160d 0x5fc4a18a670636)) (q (w 0x303c40886db071a 0x296c4de88d5077e 0x130605884c114c6 0x24f403189591111) (w 0x9f44a182fd1786 0x270c36d838d145e 0x8f4132847f090a 0x303c2fc805f08e6))) (q (q (w 0x298c0588a5b0e4a 0x1b545318c430982 0xf340888af68983 0x26f61e08bac9023) (w 0xd4a500c0f70ad9 0x29a61e08a5b974a 0x9f4556c38d0db5 0xeb41d586c29593)) (q (w 0xfce1f9881695df 0x26f240bcb8f0222 0x16c43948ba10be2 0x1a4c21249bd8982) (w 0x12d42298be70df2 0x149c4da887f012a 0x209430285130a42 0xf045b088610fc2)))) (q (q (q (w 0x26f4349c9dd1306 0x16c439487250162 0x200c40f487f8982 0x233a2fbc5f70972) (w 0x16c43494803814a 0x233e1d183f08d27 0x36c0ef81d7059e 0x2c0611e8bf2937b)) (q (w 0x26f4054866f0c2d 0x8f4593880308e2 0x1ca4392834d0dda 0x22e24dec4930aca) (w 0x2c3e03180931786 0x35c17982d11045 0x206a168cb0f01ba 0x1b3c43b481b8dd2))) (q (q (w 0x2c3e17e80ca9047 0x2c5e1c680990321 0x133458cc6e70e35 0xbf417d80dd0a76) (w 0x25604a82b705e6 0x2c5e11e8b1704f9 0x2c5c07b83f30ad9 0x17c226847b012a)) (q (w 0x13042d880b10c4e 0x29040ce8202812b 0x14142868803002e 0x205c45943f3889a) (w 0x2c404a82150442 0x22cc2908a5c812b 0x85411088ef11ca 0x205e1e088169483))))) (q (q (q (q (w 0x297646883f311dd 0x8f41f989bd11c9 0x12ec263805f089a 0x23121f9c50d0a0a) (w 0x29741f988b305a2 0x14342f08a41102e 0x131c25d84c50a0a 0x8f41328095091a)) (q (w 0x189c02f844d08e6 0x21fc2b286ed0bf2 0xf0431280b10e4a 0x1f9c21240958982) (w 0xb46302882b105a 0x2a321f9c3190849 0x149c41144c7905a 0x131c2d8882b0c0a))) (q (q (w 0x16c41e08095188a 0x130439287290d26 0x2e8434940958162 0x1ca404a80b10982) (w 0x179c2bc40958e4a 0x1a4e3948ba2898f 0x3741108185098d 0x24f45e1887700c6)) (q (w 0x12344b384bb0a0a 0x1c6c22e86b90dce 0x9f449682fd05f6 0x28bc4b4897512e6) (w 0x99436786db071a 0x17c2268473047a 0x1bb405885f90c4e 0x1a4c04a87250982)))) (q (q (q (w 0x15e42d18bb288bb 0xc6c17d871b0d72 0xe34579893704fa 0x11744e289dd0db6) (w 0x189402f844d047a 0x25439280b10c4e 0x25626086930782 0xe3449a831b1789)) (q (w 0xbec564445d8db6 0x1c9422e89ce898f 0x1a4e18d8bb288bb 0x16c436d838d125a) (w 0x2bc0ea481792ea 0x1f2c1bc83ff1166 0x2ba442f81b310c2 0x13340a0817f02be))) (q (q (w 0x1ae437385890de6 0xbec1f88b1d0e36 0x2c0413e82ad056e 0x1bb411e8265071a) (w 0x2bdc40880f70db6 0x16c41e0834d102e 0x299c590871a902f 0xe3413e82b705f6)) (q (w 0x17c226823d0db6 0x130437685f90c4e 0x2ca215bc4850162 0xfc40ea445d88ba) (w 0x6cc45f82ad015e 0x57c574881104fa 0x13341c6817d02fe 0x1b9c37486db0b12)))))) (q (q (q (q (q (w 0x8f458e871b0d72 0x131c4c5834d0dda 0x1ca4392823d102e 0x121415b845d0b62) (w 0x189402f844d012a 0x25626080b10c4e 0x2eca22ec3850db5 0x18c3ad88bb078e)) (q (w 0x24f45e182fd10ea 0x2984517827d0636 0x256c4a386db071a 0x8f413287250e52) (w 0x11744a685f90da2 0x131e02f84730b62 0x117426382b7129d 0x1304058847f090a))) (q (q (w 0x25604a8b99012a 0xdba15bc3dd1809 0x117404a44c184c2 0x275204ac6d50162) (w 0x131e4b680b18d9e 0x1bc240bca970845 0xe3c36d482395ea 0x217e27586189057)) (q (w 0x19bc5a98beb0c31 0x24f6282860890ff 0x12d24decb5d0511 0x98c2728a2f811e) (w 0x290622f861b0c2e 0x23ac1ff875d083d 0x12ec520848d163a 0x8f44a983c110fe)))) (q (q (q (w 0x27ac4f2805f089a 0x11744f3831b0502 0x25b413e82ad05f6 0x189c312805f047a) (w 0x261439282810e3a 0x1b5439380950e52 0x232c3a589c68ebb 0x2544f28105021a)) (q (w 0x1ece3d984248e97 0x21fe61284f101b1 0x25436a8727098d 0x186c43f8616898f) (w 0x155c2bd487f96a6 0x149443f88809483 0x127c25084530a26 0xa243d5882d0ffa))) (q (q (w 0x11fc4db80750c82 0x27943128473098e 0xbcc3ae88a50636 0x1ca44c2827d05fa) (w 0x99439289e70e3a 0x1c9c02f823d0502 0x204213ec0950daa 0x312c49c475d8b7a)) (q (w 0x25436a872704fa 0x1c945c387548ffb 0x1d56393871d13ca 0x8f43aa85571655) (w 0x21843be805f089a 0xf043a583550f7e 0x27ac31287fd12a6 0x9dc39489850e3a))))) (q (q (q (q (w 0x11fc242827d1272 0x25436a8727098e 0x229457286da898f 0x1c9c04a86d1098e) (w 0x1bca13ec27d0daa 0x131e2de856d179e 0x1ab2312c38b0db5 0x3323a5c6b309ca)) (q (w 0x311c0bc42fd85fa 0x1d5603a86410512 0x19043dfc0750511 0x21fe08388bc8ffb) (w 0x41c52ec5bd0ad9 0x10f4334840c952f 0x2b2637083e10e0e 0x1c1c35d82cd06d5))) (q (q (w 0x30c06e4ae585a6 0x6540cb8aa495d3 0x2bce309862c832f 0x161a57acb730945) (w 0xb341b94b018aba 0x1bc43e4b178886 0xf8c15c487d80ea 0x41c26343d387a6)) (q (w 0x2c7616b81de9637 0x63a429c8531085 0xc41b74b2180a6 0x1102593c12b0322) (w 0xf341ac4b298656 0x174c29b86109657 0x1bde5e786f6966b 0x10f42218337081d)))) (q (q (q (w 0x2d86298860e9677 0x182a5c3c5d50c21 0x11cc3184ba18b8a 0x63c017818a9747) (w 0x2ed60938372974b 0x1fe634e88530ff1 0x214e03985250946 0xeba5dbc5430d65)) (q (w 0xc41b94bc5833e 0x18e44dc4bc9805e 0x194430e4bcf8c86 0x2f9e32d870697bf) (w 0x3dc0938a5d11a5 0x2fce02a862c97d7 0x15a2602c12f0af5 0x1afc1b54b9b9736))) (q (q (w 0x305e22984a29827 0xdba60fc5250945 0x155c6024c258d7e 0x30be27286109853) (w 0x128a3a9c7530005 0x2fc06e4c4580e6 0x315624184b298a3 0x1c6a613cc2706dd)) (q (w 0xc644424c578ce2 0x1fac3f44c5b8636 0x31762a480de8fd3 0x317e435831d1159) (w 0x1c52630c0c50a21 0x1409d4c638c9e 0x14944354c65801a 0x31a62e7857898cf))))))))) (q (q (q (q (q (q (q (q (w 0xae2635c2f90c9d 0x2972636c3e507aa 0x184c3144c6f8222 0x21e418e898c98e3) (w 0x1e5e3f5879698e7 0x31d64bc83c71179 0x1c6438b86810c9d 0x190c31f89be98ef)) (q (w 0xf7419b844298f3 0x31f635b861c98f7 0x105438b4c7f8e0a 0x28c2640c64f0572) (w 0x15c17e4a318a1e 0x15e02b8b0e85fb 0x12421a5c23f0695 0x192c3454491889a))) (q (q (w 0x123e226848e8d17 0x158a246c44d0919 0x112c2384563889e 0x9fe11e827e88e3) (w 0x98a337c6490cdd 0x8f452642638476 0x3c61d580f0949b 0x195a1d5c6450cb1)) (q (w 0x8e413946578c8a 0x9c611c827084e7 0x116222dc44708b5 0x112423b4459888e) (w 0x1966323867688ef 0x932125c2370495 0x5a454a424d846e 0x2bae1be8aea8cef)))) (q (q (q (w 0x200a573c37b15cd 0xfac57248038442 0x19263248b5495cb 0x2ad2429c31d10a5) (w 0x1d3c0014ab58476 0x1d1e3a380028e9f 0xaaa001c74d0005 0x1ec4155474d8f5e)) (q (w 0xaae3da82aa8f5f 0xe72178c7bb05e1 0x1f541ce47b18fa6 0x1ed640084b8873b) (w 0x12e23ddc8070971 0x202c25c47d39012 0x140e40685028973 0x1ec23cac8690f29))) (q (q (w 0x21a428147b190d2 0xe76430839c8a07 0xbc23b6c8470ed9 0x20b43c142f1908e) (w 0x1e4e3f587928f07 0x1d323b7c7eb0edd 0x216c3da474d90b6 0x1d1e42e87468f6b)) (q (w 0x1e6a3d7c85d0f5d 0x21343d0479b909a 0x1f5642687ee8f43 0xa3f5c84d0fe9) (w 0x20ec15540039076 0x1eee41d87ba8557 0x1e2a3b3c8210ecd 0x20843f8478b9042))))) (q (q (q (q (w 0x1d3e410874e8fdf 0x1daa3e9c8210fa5 0x1f743cf476b8fba 0x1dd63ee87748f3f) (w 0x1da23ecc7dd0fb1 0x130c00b47698fba 0x113e22780168987 0x5a225c44b002d)) (q (w 0x111400b47dd9206 0x11362268016888b 0x5a228c451002d 0x132400b44bd897a) (w 0x1fc64ca80168993 0x5a3fac999002d 0x26c400b480192fa 0x20264d48016900f))) (q (q (w 0x5a405c99d002d 0x269400b480d92ca 0x20b644e80169043 0x5a41dc9a1002d) (w 0x230c00b48479296 0x5600a84cc802f 0x1332426c9070999 0x44266400b8016)) (q (w 0x133648e884c8023 0x1f72078c23f01e1 0x24142224235846a 0x11461208450888b) (w 0x1fd23eec90b0fe1 0x240440047f1921e 0x200649488068feb 0x202a403c9211011)))) (q (q (q (w 0x23f440648099226 0x203648d88209017 0x20ea410c8911059 0x23e4423482d922e) (w 0x5e45b80169077 0x2ad2423c64110a5 0x1c8c564484d86f6 0xefc1e088d490a7)) (q (w 0x21762a187c890b7 0x2c00880151359 0xefc59b486193fa 0x197c1fa48698222) (w 0xdcc1b78619068a 0x1aaa1fac257184a 0xdba44ec65d0a7a 0x108245bc257068e))) (q (q (w 0x19e435648c395ba 0x1c5c18184189203 0x181a481c6e11692 0xffc4b349058a62) (w 0xefc504490791ca 0x197c13b864e9217 0x19e448087150c56 0xb3c635491d8c26)) (q (w 0x110421e87170e32 0x52c47849218826 0x259620884409297 0x25f617a830101a9) (w 0x15aa4cac5210945 0x41c0bc8999987a 0x2c94251499d8b66 0x9a413787c69343)))))) (q (q (q (q (q (w 0x269637087168f8f 0x26a612182650509 0x26c619a83290571 0x12e255ac14517a9) (w 0x162a564c5190a3e 0x40c0bc4b0f8d72 0x1814550869c964b 0x2d562f685fe9543)) (q (w 0xa225e2c3451789 0x1092635c17706ea 0x191c34b4c838636 0x8dc1424c858c8a) (w 0x15745bd4c878472 0x2f1c4254b7b8dc6 0x157c0b380f49913 0x322e08f819d068e))) (q (q (w 0x21dc4b988fd1361 0x1eb45e38c6a991b 0x56c001877898d7 0x1f4c41a83aa8ef3) (w 0x32462d28568991f 0x2d52649c41311bd 0x50c0b94c958b4a 0x52c5dc4c9781fa)) (q (w 0xf3c15587d69933 0x1c8c20989a48faf 0xe00187729937 0x1dce09181370889) (w 0x15e264ec47d0959 0x13bc3844c9f826a 0x328e23c85869943 0x15e2548c5d91521)))) (q (q (q (w 0x3e43a74ca5826e 0x4400a87f4994f 0x22c06f4ca98016 0x1c8c4d24cab814a) (w 0x314603f8c50995b 0x352657c413087d 0x1812658c0bf0152 0x5240bb4cb38a3e)) (q (w 0x53c55a4cb580ca 0x32de03a8176956b 0x27fa65cc5b10c09 0x1bca65dc6450de2) (w 0x31444d643bb8776 0x5a44d64c519956 0x111c2b44cbd82ce 0x33063918a92997f))) (q (q (w 0x203a657c211195d 0x161a294c5290f6a 0x1c7c5a4480f88fe 0x331638f89a49987) (w 0x8f432582ff16b1 0xb9c1728378998f 0x332e32286ee9993 0x1bca15fc2bf0df1)) (q (w 0xc08b4ccd876e 0x1ac08581788007 0x33465e38858999f 0x16fa669c6790d65) (w 0x2f5440e80fd01f2 0x263207ccc030f76 0x264266ac71f0e46 0x335666a8a050e5a))))) (q (q (q (q (w 0xba617382e903e9 0x1c6266bccd10da5 0x11fc3144cd98cf2 0x15f266ec67919b7) (w 0x1d42504cdf8aae 0xe070800299c3 0x5e2671c03d0895 0xfec2104ce580ea)) (q (w 0x1946294ce7876e 0x33a607e856c98a7 0x1d0215fc2c3057d 0x33ae38b871b0cf2) (w 0x2a22676c45319bd 0x311c1454cef8aae 0x2efc42b4cf182f2 0x33b607b8cec99e7))) (q (q (w 0x33d62ab81350af9 0x1b4a671c23b19c5 0x32a267bc42515ba 0x11cc2c6498b9316) (w 0x10042114ca98282 0x15ec27485e699f3 0x33f633f8b4899f7 0xfac67fc6631525)) (q (w 0x31429a80da9a03 0x341600a844c9a07 0x10fa683c4d50ddd 0x104c1088c77066e) (w 0x28440bb4d098e5a 0x343633c862a9a17 0x343e18583130f6d 0x5400580111011)))) (q (q (q (w 0x83c62849db93b6 0x10263ed840898a3 0x2cce2118b330511 0x161a688c6b70e35) (w 0x34562408d138aae 0x181268bc5570b1d 0x1f8c2104b45968a 0x1e940bc4d198ae6)) (q (w 0x177c2e588609a37 0x347e372870a9a3b 0x3486396840d18ed 0x348e3c087fb0945) (w 0xcdc195840d18c5 0x9b41434c638e5a 0x349e2ab880e9a4b 0x7e606f81f901b1))) (q (q (w 0x2182694cc9911e1 0x1c1a695c52d0a72 0x1740b546e58dca 0x333c5ea4d2d8b0e) (w 0x127a65accb5192e 0x446714d2f88a6 0x1c4c35b862a9a63 0x18a2699c7250cf2)) (q (w 0x19e404a87130d6e 0x31da699c7251a66 0xf1c5974d35882e 0xde269cc5b91a6f) (w 0x34ee0bb8a25944a 0x1c9436a4d3d8296 0x34f61ff8d3c9a7f 0x5c253eca7d0bfd))))))) (q (q (q (q (q (q (w 0x1c745494d418f06 0x311e62381769a87 0x31ac2114d458512 0xc6c301882f0fd2) (w 0x3526285871a9a8f 0x17fa6a5c5b10bfd 0xcac15c4d4d8b72 0x8ec1b54d4f866e)) (q (w 0x34042064d51847e 0x354e35d836e9a03 0x35560a084730b1d 0x5e46abca110c05) (w 0x163c35e862c9ab3 0x35762d889789ab7 0x34126afc48b0b15 0x201a682c4790902))) (q (q (w 0x35864fc80150022 0x291a6b1c1230899 0x30242124d658aae 0x752604c3c50caa) (w 0x11fc2c64d678342 0x18a417f8b889ad3 0x15cc61942ff8c5a 0x1fc2a384b29867)) (q (w 0x12cc56185509ad7 0x12cc01984aa9adb 0x35c613688169adf 0x2cca6b9c1230af5) (w 0xc0c3454d7584da 0x35e64d28b491aef 0x1622650cca11a85 0x14ec2564d2d9a5a)))) (q (q (q (w 0x113a230c08b08c2 0x176451e4d7b8abe 0x30c06d4a3d8cc2 0x1a0420b87149afb) (w 0x360605f80d49aff 0x33e26c1c14b11d1 0x32fc4cb430f861e 0x361e23985869b0b)) (q (w 0x195c22c87ef1069 0x111c24d899288b3 0xb406d47ef8892 0x17cc301483581ba) (w 0x52c1ff83789b13 0x18a413e862a9b17 0x363e1e086f09b1b 0x11326c8c50b091d))) (q (q (w 0x17342e080e50016 0x364e02e85770af6 0x17926cac0ed0365 0x215a2f2c5e9097e) (w 0x148c30145e994f6 0x3666295860e9b2f 0x81410183010195 0x23c09581909b37)) (q (w 0x10341ee8b169b3b 0x3404e4b178e5e 0x2e940c5818f027e 0x15c656a85709b3f) (w 0x187a631c67918c5 0x14c5f94da18ca2 0x368e2f4860297e7 0x31b421d86a31981))))) (q (q (q (q (w 0x31ba6d2ca170d02 0x17fc4128da794e6 0x1c8c50b4da98b62 0x36b604381909b57) (w 0x113a6d7c7691591 0x157c2c44db18106 0x8540b0818e9b67 0x302c3024db580f6)) (q (w 0x10f26dbc69b1817 0x6426dccc7b081a 0xdca6ddc18b00a2 0xcc01e8191086a) (w 0x28a651486f89b7b 0x8226dfc0a901bd 0x97430c40cb8196 0x18542be4dc18cbe))) (q (q (w 0xdb435d86c10e16 0x18a404a862a9b87 0x371e30986189b8b 0x37260928087030d) (w 0x36926e5c6130c2d 0x17745294d019a02 0x184c6e24da587ce 0x373e2ab85769b9b)) (q (w 0x2e0a260c1310981 0x26c421c4b8387ba 0x64c0dd4dd18436 0x37562e7870c9ba7) (w 0x10926ebc5430d69 0x37661e282bf857e 0x15b26edc5430c1d 0x184c3614ddd8b26)))) (q (q (q (w 0x15e26f0c48f1bbf 0x5ca6f1c5770076 0xffc69b49999332 0x29d465f4d378b7a) (w 0x32fa6f2c5b11756 0xd1c6714cbf8b62 0x108a6f3c37306da 0x16cc2b54de987fe)) (q (w 0x15c40e44deb820e 0x37b634087188ae3 0x37be38c83050411 0x15fa6f8c5430c0d) (w 0x1aa26f9c13308ca 0x37d622384490c7a 0x26aa2a4c5490c19 0x11ec3144df78d92))) (q (q (w 0xdca6fdc6831bf3 0x1c4a6fec38104ae 0x1b244b14dff8cf2 0x380e2ab8a3e9c03) (w 0x127a702c0af1471 0x19fc38c4e0799e6 0x382e23384ac9c13 0xbfa706c11106a9)) (q (w 0xb641314e0f8c26 0x384e10b818a9c23 0x385612b837b06e5 0x1c2a70bccf30da5) (w 0xf943834e198bba 0x1c2a383c6690dc2 0x1fa42124e1b8cce 0x35fe3708d7e9c3b)))))) (q (q (q (q (q (w 0x37aa70fc5330c1d 0x1e3c0dd4a7594ea 0xdfc1b6478f86aa 0x1b661c586d89c43) (w 0x15c2711c71d1349 0x13a42bd45718222 0x33ec2bc4e258af2 0x90c184829e99f7)) (q (w 0x38a624285869c4f 0x38ae3928bab134d 0xeb61d683a90e35 0x1832716c3190845) (w 0x1b344b14e2f8456 0x1d7c1ab4e319346 0x161c02e85889c67 0x5a4243858c9c6b))) (q (q (w 0x38e62ab8e349c6f 0x25ea71dc3c11441 0x28841e08e3d8e52 0x163271fc8190ebe) (w 0x5a42c74e4180b6 0x391639c86d49c87 0x98a723c65b0c31 0x1c40bb4e498cd6)) (q (w 0x1c4c6bb87169c97 0x37d431e8e169aef 0x385e1df83549beb 0x268a548c5571521) (w 0x121c2c74e4d9512 0x2af60948abc9c9f 0xf341aa4e518aae 0x395629684b49ca7)))) (q (q (q (w 0x18b272bc4830961 0x3966241861304f2 0x1c3272dc6b91c69 0x14dc3044c2f985e) (w 0x168c2e88d849cbb 0xd1c2af80f49cbf 0x15e207ac15f0236 0x196c3724e618ab6)) (q (w 0x398e17a86b08dcb 0x19ba732c0f70311 0x156c50d4e6785be 0x39ae309861a9cd3) (w 0x12aa736c6e70b41 0x23c2564e6f88c6 0x175410986089ce3 0x380436a89aa9ce7))) (q (q (w 0x39de292869a9ceb 0xb743374e79863e 0x26ac3938e749cf7 0x157471a4e019c02) (w 0x39f636789629ceb 0x111273fc31b0d35 0x38d45588de301ca 0x155c71585a30b12)) (q (w 0xd4c04a8e26888b 0x25241e08587084a 0x18c49889a30706 0x126c24e8bf90c6a) (w 0x209c3f4875f160a 0x155c36d8445105e 0x111c2248de5132e 0x39f44cd89930daa))))) (q (q (q (q (w 0x1ffa222ce01133e 0xc6c32087ef1c3a 0xf0436d838d1262 0x111444d845d1292) (w 0x111636a8e3d1326 0x3932224c7290da9 0x155c50d817d0d9a 0x2e2c3f084248fdf)) (q (w 0xc6c3f789970b62 0x267c2238931071e 0xd347008e7d1336 0x11244bd83c112c6) (w 0x38fc65f47ef888a 0x2a3a498ce01133e 0x286c2bb80f70b46 0x24c44cb855708c6))) (q (q (w 0xf043f78aad1136 0x39f44cd8e01133e 0x1114224897b0daa 0x286c71a87728fdf) (w 0x2b3465f47738aae 0x1dce3b989970b62 0x267c3b987ef1291 0x111473e899b0db6)) (q (w 0x1fc70744459c02 0x38c423f84b3012e 0x149c290887b1326 0x38044cf84450a26) (w 0xbfa222ce7d1336 0x2a223b9caf31c82 0x11fc3b947ef8abe 0x1c744d7489b8c26)))) (q (q (q (w 0x1b52222c6d5088a 0x4a455849318e62 0x150405580de9327 0x2a261bf86d69337) (w 0x269c3668d331345 0x38044cf8963088a 0x267e29686b2888b 0x39ba4d1c71f1afd)) (q (w 0x16324d3c4790a5a 0x19fc3594a8f82ca 0x37962f885fe9aff 0x2ac2700c48f0b0d) (w 0x118c6e74e0f825e 0x258c2228df69c4f 0x258e2ae8588888b 0x185a6fbc6bd0c2d))) (q (q (w 0x1af4708c61b1c22 0x38c608e8e689c57 0x1c1270ec31b1c39 0x38f6370865b0e3e) (w 0xdba71fc5cf0aed 0x2b742124e41825e 0x1e863d0827295bb 0x3372726c2d704c5)) (q (w 0xf042104e7d8c26 0x2c00a87f09d03 0x2f124e6c9cd0022 0x193c6038bc5882a) (w 0x3a0e19c832d0572 0x16342c4848b1af5 0x95c1a2836a9af7 0x2a6e1918a9a9d0b)))))))) (q (q (q (q (q (q (q (w 0x3a1e13b83270545 0x12d428580550921 0x164c25c4e898956 0xf41314e8b89be) (w 0x31862978c609d1b 0x2486397821f1241 0x347e15c83ef1a3d 0x3a3e08081130ea5)) (q (w 0x1b4a748c5b11715 0x544104e938c7a 0x3a56455800b0022 0x3a5e2e1855d15c1) (w 0x3a6629585370021 0xb741cfc39f0571 0x358274dc7090e0a 0xd2a4fcc9f90016))) (q (q (w 0x3a2a6b0c0e906c2 0xd5437880270ea6 0x2aea378c3530de6 0xcc414f4abb82c2) (w 0x1872128c08904a2 0xb2437c4e8b8cd6 0xc14287868a9d3b 0xf2c74e83529d3f)) (q (w 0xfc274eca27158a 0x2daa750c2ad056a 0x24c47a4b6b846e 0x21c618f831b10e2) (w 0x23dc1e08ad116d5 0x21c4493845d15a3 0x1c9448f872911fe 0xe1456848718e3a)))) (q (q (q (w 0x2b4639488ff031a 0xc6c47a838d0319 0x247c493887115a2 0x1ca447f87250e3a) (w 0x1b3c488487181ee 0x3a8e0b18ad191f6 0x249a752c6cf11f5 0x1f2c5628b6b0e3a)) (q (w 0x8e447d83ff06f2 0x23fc0a08ea311ae 0x285447a4ea78e52 0x1084211831b0762) (w 0x1c94511891f0fbe 0x23ec11a83ff06f2 0x23fc11c816502be 0x3a8c46b81410e52))) (q (q (w 0x2b4475388f7070a 0x5ca438c0f710e2 0x29cc52e4a159a32 0x14845a24ad18efa) (w 0x3740e580d89a33 0x72e66b817281b3 0x23ea751c06f02f1 0x371a491c9230d92)) (q (w 0x1b3448c4ea78cb6 0x3aae12e8c389d53 0x285a756c5571435 0x4bc70a4eaf8cf2) (w 0x19441d8870a9d63 0x181434e8cf70b46 0x336a759c31f0a4e 0x289c5864cdb8c26))))) (q (q (q (q (w 0x1ff45ae869a961b 0x19c448486410a42 0x244411c8dcd1136 0x245436689190d9e) (w 0x1c9448f831b0e4e 0x1ca447f8c4b11ea 0x1174447423991f6 0x371a11cc6d50472)) (q (w 0x13ac2384b5d8ca2 0x2c3e587871a9d6b 0x2a2275bc0f717a1 0x16c42b64a898e52) (w 0x8e611c89229d73 0x3a1275dc5230c09 0x2ca2742c37b07a2 0x36e463d82b7081a))) (q (q (w 0x31ee285848c9653 0x2dae11c8b6b11ed 0x267a6dcc4630af9 0x2b145b5499f8cfe) (w 0x3afe27284b49d7b 0x19e46c64ec18c2e 0x3b162d78cb29d87 0x223a763c71f17cd)) (q (w 0x8dc624835710e2 0x31b2624c23911ee 0x2b2c2b64ec98d02 0x3b3643386f29d97) (w 0xe3a39dc73b0da9 0x1124140816f0472 0x226c48c4ecf8db6 0x246632086371212)))) (q (q (q (w 0x11fc57982930961 0x1b6c47d84631d52 0x3b3c47a8ea51222 0x378c11a49099212) (w 0x16245d581670b46 0x282446b89091c72 0xf0475e87e1104a 0x1c743938927122a)) (q (w 0x1b6c1c488fb11fe 0x247c11c88f70daa 0x3a9448885571a7e 0x22d211acecf11ea) (w 0xd6c49383bf157a 0x8e447b823716d6 0x8de75289110aae 0x1ea445ac919190d))) (q (q (w 0x23d418d82370f86 0x18941c688ff10e2 0x8d444786d50db6 0x34fc48f8ea51222) (w 0xa0418d88b4846b 0x34fc48f8ea51222 0x2bda11bc7c30f52 0x2f6c48a48718b62)) (q (w 0x43438e8727124e 0x1b5436d838d111e 0x8d4486823911ee 0x23fa11bc23711ea) (w 0x8de36a82370e52 0x8dc11a8c491219 0x2340c842358daa 0x57c3f74237870e)))))) (q (q (q (q (q (w 0x8d611a89228473 0x1ad23f7c03d08e1 0x30ba447c6610a7a 0x2b545c748b58ba6) (w 0x155c63448d78f8a 0x23de0968cfa91eb 0x1c1a47dc4f11ccd 0x1c7c75747078e46)) (q (w 0x2426395890491ff 0x3282486c5c7146d 0x1c8c42649118dc2 0x24563228c8e909b) (w 0x2ca248cc03b1b79 0xc5c604491f8e5a 0x249e3968d009247 0x154e2aa84bb0aa5))) (q (q (w 0x24622aac71d1221 0x16ec683491186fa 0x250404b88869233 0x250404289ac946f) (w 0x16942d784b8957b 0x8d40818ca69653 0x2dae00a8d308207 0x2d2e43e8b4b113d)) (q (w 0x2d223a1c2350e85 0x1cac2a44bdb8e42 0x3026275870c8a93 0x1fba617c6cf1305) (w 0x1b2c4f94c4989d2 0x4dc6b14c878d8e 0x32862ae858e991f 0x824105820d0361)))) (q (q (q (w 0x34062d58568994f 0x8d43a987430972 0x16ec5f685689a0f 0x36b2698ca2714e6) (w 0x46c0c54d638256 0x30940e94dbd82be 0x399e1be812f04aa 0x132422585e70af9)) (q (w 0x1c3c3614ea5897a 0x148429188849d53 0x1b1c364896a9d5f 0x3b3e342871a9d7b) (w 0x25dc768c6cf13bd 0xa6a76acebd1da7 0x20454d82b904ea 0xd1c67d8ea50996))) (q (q (w 0x95c1b7823f0d82 0xf741f083d107be 0x399c1be812f1d62 0x149c29189be8997) (w 0x3a9638e8b489ccf 0x2e1a758c5d70e15 0xbbc34d4b878a7a 0xf1437942e585ca)) (q (w 0xc0416d839e85df 0x81454f81d703b2 0x16c02f858c85b7 0x14402a858c8603) (w 0x3b5e23f8b00873f 0x3b6629f85330015 0x17fa2bec6bd0af9 0x65a76dc60309a6))))) (q (q (q (q (w 0x8d43e34197846a 0x1d1611a87448f8f 0x1d4a3a3c2350e8d 0x8d45ea4753846a) (w 0x1d3e11a874e97ab 0x1ee23dbc2350f6d 0x8d450747b9846a 0x1d3611a874c941f)) (q (w 0xaaa3d7c2350f5d 0x8d43bc42ab846a 0x2a9611a8aa48ef3 0x1f5a687c2351a1d) (w 0x8d465a47d7846a 0x3e611a80f8996b 0x2ad2001c2350005 0x8d43784ab5846a))) (q (q (w 0x8d611a8e8e8de3 0x26b2747c5151549 0x9c276ec119024a 0x2072138c74f0f46) (w 0x1d3c3db481d8f76 0x3b860868ba69dbf 0x3b8e16c82cd0d5d 0x1e603c87450ec5)) (q (w 0x1d8e125874f0f39 0x20b2772c5210d35 0x279400a800b0022 0x3b9e3a984b893cb) (w 0x108421283f91a1d 0x3bae113843e9dd3 0x1032428c8510da5 0x22444558cad0e0e)))) (q (q (q (w 0x22ae2748c089123 0x227a604cec91b55 0x1842633c8ad18ce 0xb740ef4cad845e) (w 0x8f45fa4ec985be 0x3cc2ce81b097eb 0x5941cf81888363 0xc041cf8a6a9ddb)) (q (w 0x123c2c64a6b82ca 0x9c3b14eef9af6 0x3523b1c35306aa 0x3bc604389b1014e) (w 0x18b26cec37d1b39 0x3bd613c8ef38916 0x3bde2f785eb1805 0x3be627784e50c11))) (q (q (w 0x383277dc2df0169 0x11547734e0d877e 0xcc01d819088ab 0x4b42bf4ee788e2) (w 0x9945d14efd88ca 0x38ce71988589747 0x27f64fe86c912e5 0x18a277fc0550919)) (q (w 0x390a780c62b00be 0x1b344b94f038916 0x9b40a5837892e7 0x25ce4b989ee9e0b) (w 0x2a924f7c10d02e9 0x1d460b4f078caa 0x3c2601d8470982f 0x3a3630c8e8d0c2d))))))) (q (q (q (q (q (q (w 0x1132590c05b1641 0x8840c481250232 0x173c2ab8de29e17 0xecc1de87b89e1b) (w 0x3c462d88bd29e1f 0x2a92599c0751665 0x1d1c0ac4f13878a 0x3c563cd8a0e82b3)) (q (w 0x163278bc5ab0ddd 0x1d41454f1982c6 0x20fe3dc883e9e37 0x25ca78ec34f0849) (w 0x192e326864b1b1a 0x1092326c10d0e91 0x346c212497394fa 0x58c5d28d7a94fb))) (q (q (w 0x28ec5d54ba58432 0x3c7e02c848e9a37 0x1282790c14502e5 0x1fcc22d4cf399e6) (w 0x11cc6704f238ea6 0x3c962e8860899c3 0x1092793c74d1061 0x13643024f299a1e)) (q (w 0x1ef2795c51b0946 0xc8403680670e8e 0x1ef603a84a28643 0x2f522a2c5450c11) (w 0x2b22135ca0f04d6 0x3cb62ff86030b4e 0x3cbe0a381510ea5 0x107a798c4d50755)))) (q (q (q (w 0xb0c34a4f33862e 0x137c34a4f358d36 0x3ce62d786049e6f 0x1a5479dc5010bed) (w 0x13dc27e849a9e7b 0x3d0609987609e7f 0x18c2461c8c30da5 0x168c3024f438916)) (q (w 0x2e3e5398b8e9e8b 0x27f27a3c11317a9 0x1c844d2464b8c96 0x3d2634a89f693fb) (w 0x31da100c19f0401 0x12aa684cd0907c6 0x9341424f4b8a86 0x3d3e18d8c849e9b))) (q (q (w 0xd6a448c8911161 0xa2a7a8c245077a 0x2fc0304f538586 0x3d5633c8c7080c3) (w 0xc5618a830d141d 0x3d5e2dd85ab1805 0x283a7acc65b0c3d 0xdca7adc3fb0802)) (q (w 0xd47264f5d86fa 0x9141e4835a9c9b 0x34363098d0c8793 0x98a7afc68517b5) (w 0xc6c34e4f618cd2 0x1036325840c9ec7 0x103a15cc64b0571 0x192c426440f8c96))))) (q (q (q (q (w 0x2da63258b68909b 0xfba5e5c64b1795 0x192c60343ef8c96 0x2d4e3258b52980f) (w 0xf4a15bc64b056d 0x192c42943d38c96 0x2cee3258b3a90a7 0x2d62636c64b18d9)) (q (w 0x192c6404b598c96 0x2e325800a9903 0x424d8c64b1361 0x192c00a40118c96) (w 0x34863258d20802b 0x249a58bc64b162d 0x192c6a749278c96 0x364e3258d929a9f))) (q (q (w 0x318a48fc64b123d 0x192c6824c638c96 0x37463258dd09a0b 0x2a6a74dc64b1d35) (w 0x192c7414a9b8c96 0x3a663258e989d07 0x3b6268fc64b1a3d 0x192c16d4ed98c96)) (q (w 0x2dae3258b6a85b7 0x2fd2778c64b1de1 0x192c6044bf58c96 0x3026164824c8c97) (w 0x1eda7b2c00b1075 0x544054f6787fa 0x444064f698016 0x10327b5c00b002a)))) (q (q (q (w 0x3db6220844307ba 0xcbc15b840d0879 0x3d927b6cf6d0646 0x10327b2c0150022) (w 0x3dbe21e8443065e 0x3dc6129865f0c31 0x4c004800f1015 0x21341a28a9a9ee7)) (q (w 0xf846a8837306da 0x103454d8440909b 0x1c8c7b783e507aa 0x2a6a7bac22f07ab) (w 0x105c15c4f779d0a 0x3dee3348a929ef3 0x1aec1a28aa70e35 0x3df60868896954f))) (q (q (w 0x1be27bfc0a5007d 0xef43db4f818782 0x8ec1b74f838766 0x105c4d24f85847e) (w 0x37be20b8dee9f0f 0x3b3a7c4c4170e31 0x37bc6404ecf882e 0x83410a886c9f17)) (q (w 0x22cc110886e90db 0x2bc7b4486f90da 0x95c7354f8d9016 0x3e4619280d49f1f) (w 0x20b27c9c0c301a9 0xae27cac119024a 0x77c0ec80a9033e 0x100455241d987de)))))) (q (q (q (q (q (w 0x84c11588e09f2f 0x3e6e44888989f33 0x5a7cec50b0e25 0x3e7e00580150022) (w 0x33c06882c10145 0x33e43f88968147 0x1c22068c19d05b5 0x139425742db96b2)) (q (w 0x47c098882090ff 0x447b448219116 0x3e8633a869a9ed3 0x2ede19e8e89176d) (w 0x95c7428a9b0549 0x3460ae80d09d13 0x3e8e13a80810535 0x1d4a22ac45708a9))) (q (q (w 0x2dc27d2c0fd0216 0x4c0684b71888e 0x3e9e298860c81a3 0x126a7d4c2c50495) (w 0xf3437b4fab89a6 0x22ba37bcc6f0b7a 0xfa7d6c8d3020e 0x3ec630f8faf91f6)) (q (w 0x3ece46581071149 0x30e27dac6cb13e9 0x19f43154fb784a6 0x3eee2e288609f73) (w 0x3ef6299853f10c1 0x2f1615c864f1789 0x32c27dfcfad1771 0xfb45da4cb180fa)))) (q (q (q (w 0x3f062c08ed4976b 0x3e1e1b98f8716b1 0x186c30c84eb0cdd 0x3f1675a86189f87) (w 0x3f1e0938c0706e5 0xf847c28f871205 0x212a481c37307b2 0x29cc54b4f858fd2)) (q (w 0x186401d8eb49f0f 0x1b3c4b74eb58c36 0xcc465846cb8d96 0x3f262d88bb89963) (w 0x52783c6531e0d 0x108a7e5c5c50baa 0x13e434b4fcd9f0a 0x30cc0bb44f98d3a))) (q (q (w 0x108a7e7c071063e 0x1a2438d4fd18622 0x348e69181769fa7 0x2d4a7eac7270da9) (w 0x1fec2504fd788e2 0x34d669a8c809fb3 0x3eea7edc68317b5 0x117c30f4fbb8baa)) (q (w 0xd1415c4fdd8cba 0xae45fa8fb89fbf 0x3f8e36789769fc3 0x16f456a88651f01) (w 0x19c0ba4fe598de 0x12d428284909fcf 0x3a7c38d4fe98962 0x119c30f4feb8412))))) (q (q (q (q (w 0x2ddc14f4fed84b2 0x14dc4304b7784a6 0x119c7d78fec9fdf 0x1af45a94faf84b2) (w 0x3fce60e81729fe3 0x9fa565cacb1c19 0x90c5fe4ff585e6 0x3ebe0488fae9fef)) (q (w 0x3fe62dd85ab1549 0x1812793cf270cad 0x2b2c6374ffb8a4e 0x2f8e20a8be29597) (w 0x29f27fecbd51eb5 0x18427ffc071063e 0x14e435a50018a7a 0x20643af8a20a007))) (q (q (w 0x2ee2637cc6f079a 0x2b14706500582a6 0x3dbe1e98f6ea00f 0x402611183d30885) (w 0x11027b7c2231edd 0x88c7b784110646 0x402e293869a9edf 0x29fc806c31f0845)) (q (w 0x174c430500f8a4e 0xfe47b350118b86 0x3b2e7658e0c9ecf 0x311260fc073183d) (w 0x1c1c20650138a46 0x2fda80ac7170e0f 0x31ec17f501780e6 0x40664228ee498f7)))) (q (q (q (w 0x320222ac44708a9 0x269420b8b591ef6 0x10f4169840c9ef7 0xf9c1118aed1526) (w 0x198e331840c95db 0xae280dc2d504c5 0x16cc469501d818e 0x185c7b0861aa03f)) (q (w 0x23fc33186ac9ec3 0x186a331cc630cf2 0x18b247fc46704c2 0x14b435a502180b6) (w 0x1b8c6a7845f16d6 0x353a5b5c6190c2e 0x1adc5b550238dca 0x1b9632d8be70dca))) (q (q (w 0x1c1c63686851b55 0x4096342862a96d7 0x409e23382591cd5 0x2882814c6671525) (w 0x1e663cc8bfd1f52 0x31b27d4cc1d06b5 0x409233ec6ad0cfa 0x2df2812c2b917ea)) (q (w 0xcb45744b7d88be 0x37e633d8df895d3 0xb3674682cd0c31 0x7527bcc4151ef1) (w 0x14bc06b42df85be 0x40b60328176a057 0x1c32817c6511ec5 0x40c61f782b90cda)))))))))) (q (q (q (q (q (q (w 0x3e0a53ec07514f9 0x2f044ca50338622 0x10043d08f5a9783 0x2ac27947a187fe) (w 0x199c22f85df0a76 0x29fe53f8424a06b 0x158a60cc1251831 0x107a079c0f30b3a)) (q (w 0x1a41444563960e 0x40de03d89ac8b3b 0x33f277dc4f11df5 0x1cbc5364cfd8e42) (w 0x223e399888ea073 0x3c927a7c63f1e9d 0xdec4264f258426 0x111e2238742909b))) (q (q (w 0x2f123a1c37b1d11 0xdec7b64bc5980e 0x3db61c38f6e9d13 0x198a60fc641183d) (w 0x2477846638e5a 0x2bb63918aec9de3 0x3422783c6451e0d 0xfb45544d098826)) (q (w 0xdcc2ee8dc29edf 0x32c26e1c3ed026a 0x8b47784cb1841e 0x2a9e11f8aa69de3) (w 0x3422068c11901a1 0x18ec4f84d098e5a 0xe3444b503b8c82 0x40fe0388178a07b)))) (q (q (q (w 0x1c2a820ca631fc5 0xb2c34b50438d6e 0x14dc295800aa08b 0x412661d8616a08f) (w 0x318224ac4950511 0x20fc32c504b8d06 0x41360d08204907f 0x2bca827c6ff0c31)) (q (w 0x12ba13dc48304f6 0xa2a828c17700c6 0x3e245e24bc19782 0x1e148064f89924a) (w 0xbd438c50538a4e 0x2d64340865b0d5a 0x415638f86e117ce 0x40aa82bc0870311))) (q (q (w 0x1a0c6c6502b818a 0x308c44f50598c26 0x416e36688a69847 0x233282ec1111179) (w 0x27ca82fc8a7020e 0xc443dc50618d9a 0x13842385063862e 0x18fc4ba5065894a)) (q (w 0x1b1c8205067925a 0x6a60d485a0a083 0x4400a800b08a1 0xaa41d98762a0d3) (w 0x51c7f983568553 0x34be2398d2e8ec7 0x5ca7f9c5330c11 0x534301906b9422))))) (q (q (q (q (w 0x1d9c3db506d8be2 0x294e5b58a528ecf 0x41be03a85211ab1 0x11bc0e980390afd) (w 0x28ee03a8a3aa0e3 0x190c66bccd702f1 0x1d4c564507380ea 0x41de341871aa0eb)) (q (w 0x40ce21090330845 0x41e6052813303bd 0x27362e185d31399 0x102283dc6131671) (w 0x176443044098556 0xbd415c507d8b8e 0x14947ec878085eb 0x74a7ecd03f00e2))) (q (q (w 0x1eda83fc61304b2 0x2d32840c3b50786 0x4844d64b4d8242 0xd6c15e8424a107) (w 0x28445d542bd877a 0x4400a844a86b7 0x42162378469099a 0x368e74985211b45)) (q (w 0xa2a816c1512059 0x114c4234f1d9e3a 0x42260d28014a10f 0x3c72845c66d0571) (w 0x5da78ec7e90f5a 0x17a45d54d579aae 0xcc06b508d9d26 0x1dc408a508f806e)))) (q (q (q (w 0x76208ac4450e8a 0x16dc55241d9841e 0x148418d8a7e8ee3 0xc6c18f887294ff) (w 0x424605f80d690e7 0x42849c54f0c11 0x286a84ac4e10a0e 0x37de32d84631bee)) (q (w 0x425e1c58385128d 0x42662e385590aed 0x92a84dc7071349 0x11cc7aa509d8046) (w 0x221c03889c0a13f 0xf94206864aa143 0x192e2ac86c287cb 0x428e15682b10831))) (q (q (w 0x12827d4cfa902f1 0x3b0c48d47598eb2 0x104438c50a58482 0x39409c46898d12) (w 0x42a6266844ea14f 0x40ec4df86371371 0x42ae07b8174a077 0x3dd2856c0590411)) (q (w 0x145425c4f75870e 0x420477450af8a36 0x146c2db86049dd3 0xff41858422a163) (w 0xcb415c4ee99dd2 0x35466a888f8865b 0x42ce18d863f19ed 0x3d9a155c2ab0fb5)))))) (q (q (q (q (q (w 0x1f6e2128421062e 0x61a2dfc81d0b7d 0x1ac797481d80f6 0x2c960358b249e5f) (w 0x27da035c06b15fd 0xc4c2124f4f9e9e 0x90c30f50b58786 0xa2c85bc4530ca2)) (q (w 0xc740398c450d3a 0x42e63648896988b 0x420485dc3fd1fa1 0x191c7a450bd8fb6) (w 0x42043ed4f498c8a 0x17a62f486d2a103 0x42fe3e98f830fb5 0x92a860c3bf1185))) (q (q (w 0x9e1aa8353004e 0x424861c0fb0ea5 0x431e23184aea18b 0x43264ba863d12cd) (w 0x236a70bc1051c2d 0x242e49588b91216 0x15e2865c12d1c55 0x156460850cd8252)) (q (w 0x12d402a84aa9823 0x43461df8420a19f 0x434e29685390015 0x151286ac029093d) (w 0x2c2c3a750d78452 0xbe414f4b0b8206 0x1cc439a898ea1b3 0x43762cd85e0a1b7)))) (q (q (q (w 0x3d264fb85211e91 0x43486fc5b11739 0x2c562ab8b14a1c3 0x16c431a85211491) (w 0x1c7439289ff13ee 0x2622524c6470c8a 0x31c2871c9571b1e 0x7b40b9467b8cf6)) (q (w 0x439e0868172a1cb 0x353e21d83af1a9d 0x10941ff831b1259 0x1b3c4ee50e98842) (w 0x43b62f98600a1d7 0x256a877c3ff1a71 0xf1c2dc87250d26 0xe2c4a3838d1256))) (q (q (w 0x1c9c4a94693870a 0xe1445d895f0d26 0x9ae133826a8d27 0xa2434786910a05) (w 0x10c023804d0bea 0x1ebc7838bd5103e 0x1a3c178404d941e 0x56402180470512)) (q (w 0x9ac1bc86cf009a 0x1bcc2d681b70f62 0x288c3f284451b1e 0x1f8c5ad8a270fbe) (w 0x3fc1a98247048a 0x107c3f08ac506aa 0x19446c740478636 0x11c46686130c32))))) (q (q (w 0x2b141a98cbb0486 0x107c36687e1144e 0x27aa023c85b0636 0x5bc023804d8e4e) (w 0xbc450740478d26 0x1bc43d8850104d6 0xd4c1238bd5048a 0x5540ab81eb03ce)) (w 0x2b3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555024665588318212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,11364509433485181943848),(35,23478180282474621997254498892468043480464374439966),(38,1157563659410440288),(43,113260906021007),(48,59847953106111429574983815),(53,1261037035473543173),(60,178283314408939000453610389508),(74,1121523314164293729),(81,5517478972235631742642921981149188),(88,123159664394295),(101,510088726582195969156782882950),(103,702645110458204181),(104,8117288055794293743763),(108,62870636581021727692275848),(120,12081062043),(121,117661972979867),(122,968373436022988947),(124,168797668150216573936684183442075429158916),(129,14942159953224739758086),(138,25388475337673277540712452),(172,21344677867326118904995654092738926868737811337296004621000727),(182,3579091736498750930966),(203,2150128559605231334346751075393563),(210,1126020867819806867),(212,9224362949183414952095),(216,116010960257179),(228,235299515310100),(229,544992731194376212),(232,176473294159880),(233,124259109470341),(236,626464157218677831915835392145),(252,62870636590030026458628232),(256,57430876234641815261855886),(282,15089819494550180372486),(283,7121204408760111628421),(284,1040449724912705683),(293,1315075283132653572),(294,1315079681447600132),(296,779215655408902277),(305,810742502202318980),(309,2150098843603716459575852614696964),(312,252559716987521837668862312452),(313,10847144912193109417990),(317,127007083323527),(318,136904701436071),(319,126455515504774),(321,62870636653085369849487502),(340,762591013874160361819242381318),(341,1436706559140151340),(347,869298644079460514),(348,102266259734690),(350,11807303351597028188180),(351,114859759342597481028878381),(358,1062973768954421416),(360,3579082725450198777904),(365,77380587633858429484122274),(367,71635791567149200395419796),(370,13577312602188096593959),(372,10551960975468025602070),(375,1711436584052072493),(378,860289795288826018),(382,113260906135695),(383,1040455772025454726),(384,14429773959),(391,1441187618040832017),(394,14610330271413866733609),(400,152458630924802334858062705820768063848457),(406,8892168410377017901201),(421,102266662445202),(424,27807507699135889570693132),(429,1265573624208392265),(462,1878035133500973082),(463,14429528199),(469,1639378441399271468),(470,15973441691),(477,1711436584052023325),(484,11363433064927097757716),(489,869298643609600157),(490,9334921797191528104096),(498,1139543209829441698),(503,1139514621251829917),(505,1441187618913329169),(506,623994624664841926109983637652),(516,32038858770779428822024222),(518,106115691282594),(519,869299742987010207),(546,67),(547,2804229396311381688324),(548,2040001),(549,887298196832829572),(550,896305396087570564),(551,950348591616016516),(552,124804368744580),(554,262470492295739760873408970758),(556,33853944681730844303654916),(557,1459212463857246212),(558,16711590041),(560,923348437818286213),(565,154485410668564),(568,954875284611965060),(571,12027736550504854511622),(582,963883583378350214),(583,1035941177416278150),(584,1035945575865442438),(586,732891938021799531370334461990),(604,15053020595190753755202),(606,923326993851793540),(608,828761849185149061),(609,932334193106534532),(611,562996686692261908),(612,986377388634980484),(613,8265100717857529208985),(614,119860593524899),(636,13577312604388730724400),(660,2271892346101135253292025345753104),(674,1013430875927609489),(676,1085491220019675281),(681,1080987069898621072),(682,139104932700348),(689,2398355985748044677140),(696,3394583752918306299933),(697,3449113),(702,1022438075987951764),(718,89464347903039054343880711),(735,2515281262251981731506388558430236),(754,1135030266232471708),(756,23690420328),(763,262472003637517751443241058334),(786,16711688345),(793,111225640025578959729721392),(804,76171182140342292813521032),(805,1126024166355148978),(806,1878047777884643353),(807,138000387637410),(811,1639371844329504812),(812,1648378493358686254),(817,1139543212379611298),(823,1135039063399170220),(827,118210990170247),(829,132506654990534),(830,5192923329041194566371423450169506),(836,140751381471407),(837,1080995317645164718),(841,77682782190751096599945268),(852,99136086640987943144570948),(869,1884247),(876,140754200043673),(879,140754199945369),(882,77380587593315588282744994),(891,563009332753899549),(899,139101174489250),(925,16712081601),(929,869294245227544712),(930,1751936540138848260),(931,1769950938648330244),(932,229252201357332),(933,1153054011731583152),(934,1751958533056086060),(935,1823994134176776196),(936,270245116378267668),(937,1842008532686258180),(938,34154847844943360432480276),(939,117658213605404),(940,31435023117833409453539336),(941,39881383643390443131807643919503704200),(942,68725181423645),(943,3547445),(944,120960574455941),(945,3209972179398599802899),(947,1211526577771626540),(948,3350797),(949,3350799),(950,3481873),(951,3547409),(952,17614238568165740544017971682778382365),(953,1040455773166551208),(954,3350805),(956,212945636025492529259076435972),(959,1017882239625052213),(961,3514649),(962,176478126571600),(965,3318043),(966,3416349),(967,3394471154679204233236),(968,3514653),(969,3547421),(970,3383583),(971,3547423),(972,117277168079803543099482116),(973,3252517),(975,3350821),(976,262474118335261271873208705030),(978,2629913),(979,163283987038288),(980,3481897),(982,3547433),(984,1860020734991491098),(985,2398346971949840908308),(986,14352044320389790793794),(987,1819512527466643500),(988,1842030525603495980),(989,14794766178158820032578),(990,99135754491495030840434713),(991,89464347903039054343880729),(992,2398355979149095649300),(995,2150190453584585897409895756611588),(996,117111948648584),(1000,3547447),(1001,14942340130748496445506),(1002,3252549),(1003,307041168527758110209454997532),(1004,3350845),(1005,122113314206249757130063927),(1006,900800198816596040),(1012,3547457),(1013,3252551),(1015,954875284611965093),(1016,954843394345042004),(1018,864771401797632064),(1020,12138466566639385706544),(1021,3481929),(1022,89464679944432381115809817),(1024,1134987379439861884),(1025,7674552683927042113669),(1026,120960574963913),(1027,1080944183911415920),(1028,963850593599782998),(1029,80273342496822),(1030,1035908187637710950),(1031,127008023134409),(1032,563000536660877341),(1033,229256563884124),(1035,2398355982998929981462),(1037,15973441695),(1038,55616491349509745386070151),(1040,6678405983748827086872),(1041,563009331076177940),(1045,1121501872412491928),(1046,1008886589873487968),(1050,7674638256168252850309),(1052,13540387581146570522690),(1053,810728206269186100),(1055,33551602663459632861003820),(1058,3481969),(1059,4169450589554852831249),(1062,1139516820744904852),(1064,28253823080),(1065,9334921797192333410464),(1069,1134992872366907445),(1070,1085491219550249096),(1071,124258572869796),(1072,1117012568181407864),(1076,382841706011557917),(1078,725166961448943632),(1079,725163654659670032),(1080,4612122914324513988628),(1081,756683909819277361),(1086,900799093062967305),(1087,8744680039376146169992),(1095,1139543211977056432),(1096,106113073643544),(1101,127008023060648),(1102,1153054011731747021),(1109,1153060606586691772),(1114,9445872500153832145056),(1115,828761848581095571),(1121,544992733879058492),(1127,9298023808193998979227),(1131,1391665616876118045),(1132,689133764974657566),(1137,85838345315539249942134796),(1146,1139534415213011092),(1147,623989487689469876100127727749),(1149,138554573168781),(1151,124258304303237),(1152,1153054011597578416),(1153,9445872477612232966292),(1154,1153054010859290831),(1155,900806791725064255),(1156,132506252443855),(1157,792336033003343697522104655912),(1158,1153060609002791125),(1160,9482513769128321556613),(1162,37480722203628425615786028),(1164,1711436583582441549),(1166,77380144826415774524842146),(1167,8892199939423304171680),(1168,1013416031379800223),(1169,563012082002829357),(1171,9335137974922451001506),(1176,16980582641),(1182,1013430876330582176),(1189,9150296695275450998807),(1196,4868332964281059952614886513688712),(1201,14698602646),(1202,9445602261634255282336),(1209,3579091739246523285552),(1214,7047444454062500708488),(1221,981897982156210240),(1225,990910129816969369),(1226,99136086640987943144554504),(1228,3394583752915957235732),(1229,72845344589573134576918664),(1230,3579051193653321211912),(1231,1153054009651175600),(1232,31435650392705809278074888),(1233,139104395583647),(1234,17181941950),(1235,1085485721992159433),(1236,10921224683490514436137),(1238,1116972980930379896),(1240,869296994543485073),(1246,13614165527149926465544),(1254,9335065932723455115348),(1261,981902380337037398),(1266,1008926177124515936),(1271,10330559516384411435016),(1276,1080983771162443888),(1278,16980385982),(1280,186926976696405),(1284,1441187618913443871),(1285,1080990362527146038),(1286,176480005619772),(1287,1783483730447679532),(1288,2892057),(1289,828761848849604741),(1290,2398355985746165415956),(1291,140754468847806),(1292,6383316631413488566420),(1293,117112082866324),(1294,3579060201952221798408),(1295,3579082728199984422941),(1296,1387155418501259289),(1297,3383607),(1298,1265545583842869270),(1299,3416445),(1300,4612172460519632535612),(1301,194072191795292),(1302,563009333559541852),(1303,936859236566245509),(1304,131401304367238),(1305,17181819091),(1306,1153060609606951132),(1307,9150490359409638965264),(1308,544759509646406076895413289100),(1309,1589810803387867156),(1310,1153060609002741965),(1311,118211594150041),(1312,118211795779732),(1313,118211393167510),(1314,959382182840926341),(1315,959382182841196677),(1316,77682670870730423319306313),(1317,1387141674135953433),(1318,126456656355462),(1319,833231906056503320),(1320,139104932954332),(1321,1139537714083274914),(1322,9150310206077084893214),(1323,702614874425565238),(1324,139102986444981),(1325,292768064666509348),(1326,1531292598487195668),(1327,123709823656096),(1328,833250051756556328),(1329,2072825),(1330,209460992057380),(1331,14430150806),(1332,562985691710398500),(1333,968384431072067719),(1334,140754267152543),(1335,141295566651456),(1336,1153058959735447742),(1337,3416405),(1338,13023838211936606199833),(1339,833201119059836952),(1340,1040455773166575782),(1341,3514721),(1342,22065294554938933353062420),(1343,34155733495842075348271145),(1344,2629941),(1345,1873550777609060432),(1346,15167168549),(1347,229251731456020),(1348,16711688373),(1349,3449173),(1350,235303877705788),(1351,118210788794503),(1352,1139528917520589001),(1353,140754468831420),(1354,118210990096519),(1355,1531292598487195673),(1356,689132662241525788),(1357,869296994543542434),(1358,990909029768831124),(1359,5866771765253798805646),(1360,61151627840759840220177423281523654704),(1361,1153060609002799292),(1362,262470492037476332793191841836),(1363,1085471975949099180),(1364,846777897163399315),(1365,959370087072440467),(1366,16711491737),(1367,7933005284632488460420),(1368,120960709206164),(1369,1013416029701980302),(1370,14647012062339038109700),(1371,9445872513899069612189),(1372,175934678769712),(1373,5866771764703707332743),(1374,74960817064825511073480744),(1375,169882935853116),(1376,833250047327371304),(1377,112713432350856),(1378,3416373),(1379,9445872508949925167261),(1380,123314603042287727034376258),(1381,562996687028002845),(1382,187473242849360),(1383,959379434061930643),(1384,1265580220472336404),(1385,3579082728199984545812),(1386,3514709),(1387,16980582584),(1388,8892199939422498881672),(1389,725165861937872926),(1390,207262304403504),(1391,3088725),(1392,1139531666702352538),(1393,1153060607928959181),(1394,9445872477612233072813),(1395,869294245496037512),(1396,72845455265533977341075592),(1397,869294244422164616),(1398,9334921797191058301081),(1399,124258908332187),(1400,141303954800694),(1401,15503769766),(1402,12581147876616525348872),(1403,563000534983155732),(1404,563003283292266521),(1405,4612100382582011887636),(1406,117661971939383),(1407,1261037034399662085),(1408,14698602694),(1409,959379434061930644),(1410,3449161),(1411,176475643224084),(1412,2398346975800010727444),(1413,1002816059322052934992117514246),(1414,1878125300434313308),(1415,1071974922103275670),(1416,7416419867933875028113),(1417,208922041360444),(1418,118211795386501),(1419,557131355396702527567445622932),(1420,15973703870),(1421,562996686692261913),(1422,66497856833789775383339156),(1423,8855455092055700259016),(1424,828754151395762311),(1425,1121498015665127448),(1426,1261030437598470149),(1427,6789217068524942598277),(1428,123314344747336099095494722),(1429,11363757328497979400212),(1430,3121473),(1431,563000535318773820),(1432,6789122481387425824901),(1433,257513593465923043311625748505),(1434,9445872500153832251552),(1435,292766964685078548),(1436,124259109773476),(1437,633898145016036472503902929055),(1438,1017933926403367090),(1439,66498779337604652276875317),(1440,9482747951910831325336),(1441,8338419249414255583280),(1442,31435650392705809278091272),(1443,1441220604597764125),(1444,17181941998),(1445,900803498021822473),(1446,66498779238544706425299091),(1447,15167496261),(1448,262470492258846274375257702404),(1449,1135039062660972740),(1450,1585320401323122719),(1451,16711688361),(1452,1139514621721690274),(1453,3449129),(1454,15503491181),(1455,208923115102268),(1456,1153054010859184288),(1457,229256563753020),(1458,194072191664188),(1459,563003285909930044),(1460,9298240001319292731525),(1461,1139537712271302818),(1462,14021056844145768497237),(1463,228704928890960),(1464,32039854985043498058162180),(1465,2793801),(1466,194069977014340),(1467,1017908634884292744),(1468,6789194545579271790725),(1469,1139531116677685405),(1470,139103389196489),(1471,139103389196452),(1472,1139534964633067667),(1473,869295895300423853),(1474,1139534965237235890),(1475,9445818456958303469725),(1476,95668787273862),(1477,229254349103172),(1478,109413085282471),(1479,1878054376632131613),(1480,229254349103124),(1481,1531348129126514773),(1482,194068164886588),(1483,3579091739246523301948),(1484,14362771508),(1485,563009333223923780),(1486,563009333223923732),(1487,9445602264932790042685),(1488,1153045214363123869),(1489,1071983720074371111),(1490,69823768085953089964859545),(1491,292768064666509332),(1492,1531274456545533977),(1493,1585329197751697481),(1494,563003286044246076),(1495,1153054011731607725),(1496,188572754493532),(1497,563000535318757424),(1498,9334881263145278742681),(1499,42540184495352216030265569345459986601),(1500,414377896640167956),(1501,563009331411722288),(1502,1265580222016356412),(1503,3514697),(1504,2292169806059954773563903186337800),(1505,279803768023161519357078847496),(1506,6678505075586893078685),(1507,3547417),(1508,846777897163235461),(1509,77378373727307818400473245),(1510,153941761531912),(1511,1035937873579024425),(1512,8338666980381257539604),(1513,4612100396326712680473),(1514,1787965337157812228),(1515,8338491321853378076692),(1516,563000535318700052),(1517,16980492513),(1518,227806659853984634505198206984),(1519,124257968619629),(1520,208923115102300),(1521,842261101920100502),(1522,1261030437330010129),(1523,1153060609606951100),(1524,1017933926738911410),(1525,841874186793285181288087486549),(1526,1711436584052170821),(1527,175933739245630),(1528,1531305793096949828),(1529,127008760733831),(1530,1040433780048076967),(1531,99136086609449551411879944),(1532,99136086609449551411879961),(1533,66497856896837421320347788),(1534,1387155418031357977),(1535,141303955193910),(1536,194069977014292),(1537,14610298737421724516418),(1538,959382182505652377),(1539,851279847053607069),(1540,1315111018065862660),(1541,202866405638224),(1542,34156139369260889183748144),(1543,141303955292272),(1544,990912328840241309),(1545,1022420481855627428),(1546,124258572673188),(1547,99139185693982980500168729),(1548,66497856775238581711151237),(1549,3579051200253008257044),(1550,2531609),(1551,12101573059248096878609),(1552,62870636590033324993511560),(1553,7379400274594278998037),(1554,1022418282630906004),(1555,828761849185280148),(1556,968391031027835033),(1557,34155733401264832295149588),(1558,900799097895395409),(1559,117660629598263),(1560,1139548159443697837),(1561,154485746286640),(1562,756683907134595081),(1563,3579082725447514095624),(1564,139103388934308),(1565,186930197864468),(1566,2793753),(1567,7010483411371720622227),(1568,16912449623),(1569,16913186940),(1570,7464738912274266009534486196592657),(1571,163279154626568),(1572,995412079304810661),(1573,16711590057),(1574,680094126972280852),(1575,154487558414356),(1576,5030552625516973389041000359534712),(1577,1261038134985170951),(1578,1040445876621869191),(1579,16778772591),(1580,117659018911784),(1581,1080943079768596521),(1582,72846082459336082153635976),(1583,8855121781692070961176),(1584,8781582534722819711121),(1585,1085494516742758562),(1586,954848893111279751),(1587,8855337958878606925848),(1588,1139534415078768788),(1589,1072087508416986776079123554312),(1590,1139516821281816738),(1591,562996686222499865),(1592,15973802182),(1593,8855301925678172479529),(1594,1134992872366907446),(1595,1153054008510087330),(1596,1080973869852729385),(1597,72241841135667323954593926),(1598,138004548583588),(1599,9445872506202152796324),(1600,1153017173662515359),(1601,1441214007528095785),(1602,1657386792460812336),(1603,16644882519),(1604,3023129),(1605,968373436358566035),(1606,869296994542600208),(1607,7859209291242790887558),(1608,1531277205727518788),(1609,106115690315806),(1610,1585320401255964703),(1611,1261054626988498963),(1612,3394583745769534332948),(1613,16980123807),(1614,7674777890300112208007),(1615,990909030104211613),(1616,120410953269398),(1617,118211594543305),(1618,990909030104211589),(1619,539799287967762446625228865678),(1620,14428987415),(1621,62871559003799854209179781),(1622,9445746396615688069273),(1623,9445602263833278406813),(1624,6383334645262242160775),(1625,1585329197751697485),(1626,119996218156275477900419097),(1627,1261048030589820950),(1628,1585335794821406800),(1629,208924121587772),(1630,9150553421901131186296),(1631,1531292599292960835),(1632,139104060186812),(1633,16980517102),(1634,16980517054),(1635,1139542110049312935),(1636,1396146124343336982),(1637,208915598762076),(1638,1711436584052072507),(1639,1261054627659587589),(1640,3088665),(1641,1153054011261845680),(1642,141295566585920),(1643,544992731194359816),(1644,140753663484094),(1645,130857387614409),(1646,1085494518957662409),(1647,990910129817288852),(1648,99139259480959275338375193),(1649,108312969494662),(1650,1261048030589820948),(1651,1441220604597854239),(1652,1531274456545304595),(1653,76171551124778208997146814),(1654,990910129816248341),(1655,1040449725718405270),(1656,31433842382078812268691464),(1657,13909313449923613081608),(1658,8117535783463230546077),(1659,544992733879042096),(1660,1441187618108071967),(1661,76170591758968490734878868),(1662,139104395993295),(1663,1153060609002537133),(1664,1531292598890307652),(1665,72845418376549429549342860),(1666,65894390187793823386845316),(1667,462804790350056340991316879557594156417028),(1668,1085473623941308573),(1669,194065480204296),(1670,16175128742),(1671,14905446628855839596585),(1672,15973769406),(1673,14430150854),(1674,118211795820679),(1675,118211795796118),(1676,34155991763780352061521928),(1677,34155733486834873408847880),(1678,9335169515514481582200),(1679,76473265944715673285705885),(1680,132504104566946),(1681,31435023117832309941911560),(1682,89464348038150891455676424),(1683,127008023158985),(1684,614066016483056349791312355348),(1685,9150670547930928717944),(1686,968389379210018962),(1687,12101960436988187844616),(1688,229256563695693),(1689,136905372786785),(1690,1153054007302045855),(1691,4612068860133533540381),(1692,563003284097843229),(1693,2287643984011888607240),(1694,2398324448454548594696),(1695,2040049),(1696,1932057985513848840),(1697,139104932954300),(1698,31433842382079911780335624),(1699,18777455051249496808386898365258080264),(1700,137452846637246),(1701,1585335794821480533),(1702,1585335794821480477),(1703,42540367064263657467487037007441707162),(1704,103366442377268),(1705,1130504673687797908),(1706,118211593429015),(1707,3579091732646768853000),(1708,3579091732646768836616),(1709,1040449724711485590),(1710,1134960438653132854),(1711,1040449725516660871),(1712,102266997989525),(1713,6789217058628868120709),(1714,968391031363379333),(1715,66195625320336024197562508),(1716,127008023060630),(1717,1085478024403624071),(1718,72543814246074809807143048),(1719,114362699792517),(1720,31132238211059700178690070),(1721,959382182505652371),(1722,257522660409570156879196528648),(1723,1153058959668330702),(1724,1153060608935772366),(1725,1040449722295435396),(1726,62870636662092569238446220),(1727,1153054009718333616),(1728,53198639737299335484866695),(1729,7895918079571503816727),(1730,186931204554819),(1731,14430126151),(1732,1585320400517718047),(1733,11437274089914821238809),(1734,136905171460322),(1735,1711436585125814325),(1736,1076486768202145926),(1737,557137400726875964603970633879),(1738,981886983952621719),(1739,1585320401457192977),(1740,1153045213558153376),(1741,62265583384414002768642182),(1742,7416460411875863240837),(1743,35228598825837343283764946502390300816),(1744,13154680941),(1745,544997683829129289),(1746,139102516682909),(1747,1878069769794920477),(1748,4612122919273994035229),(1749,139104194404542),(1750,6789122479188067098757),(1751,81304430810679363213336642),(1752,63778253305456582278062212),(1753,14429634707),(1754,828749752879423623),(1755,34156213156237184021954608),(1756,990909030104375444),(1757,828750302635262087),(1758,7932928713543084351635),(1759,62870636653085369849487496),(1760,132506319233197),(1761,1139527816062607517),(1762,1121527164602957921),(1763,15839584420),(1764,55616491367525793297211525),(1765,15839584452),(1766,136905171460193),(1767,120960709206212),(1768,477902286077402023408285507729),(1769,10478448742390829391892),(1770,9445872506202488479932),(1771,9445818463006959935664),(1772,14020966716625669070893),(1773,1153054010859135136),(1774,1531276106215890964),(1775,137454457340082),(1776,75565612286276769188036742),(1777,120960574963845),(1778,1585320401323089951),(1779,7268863942938726662278),(1780,1441187618577842207),(1781,12544222866020157857817),(1782,140753663148207),(1783,1153017722612998294),(1784,1153054010859290825),(1785,990909029500035205),(1786,544997683828957251),(1787,1139543211171717268),(1788,1085494518957596873),(1789,127008761307337),(1790,846776247090618516),(1791,140754267545831),(1792,8486470663288825380998),(1793,118211795476633),(1794,4462669916623847844076646281920645),(1795,13909313446075121041416),(1796,140753663287486),(1797,936859236700323973),(1798,1387155418836803613),(1799,990910129817165977),(1800,1017921280006226052),(1801,7121271962204766388372),(1802,869298094323605652),(1803,1387144422915022873),(1804,9335178530960543547549),(1805,1139548159443837116),(1806,1950120765420961833),(1807,1153045213557817489),(1808,9187347846801680384148),(1809,16980582590),(1810,117112082899092),(1811,120960709206217),(1812,127008023134415),(1813,950367285595668612),(1814,1441187619047546897),(1815,9445746396615688069277),(1816,117111478493331),(1817,207261498900500),(1818,14430126215),(1819,118211392823431),(1820,14430150791),(1821,11363757346092111798297),(1822,16980517084),(1823,1139534415078768836),(1824,7859141737249454194841),(1825,968389381894430855),(1826,16712081633),(1827,139104396001444),(1828,8744680027829260558468),(1829,1261048029516054545),(1830,98967322140813),(1831,968389382498336903),(1832,1139528917520195737),(1833,1387177408263856148),(1834,1085481323140251784),(1835,1040442027995627655),(1836,127007083274375),(1837,16846086279),(1838,1013430876196380832),(1839,1531347583196438595),(1840,120960574455955),(1841,77380144857966262831538351),(1842,720660063086247957),(1843,1080973868241920017),(1844,117111478452371),(1845,15503753380),(1846,120960977617050),(1847,117111948648646),(1848,7674750867053080682629),(1849,1013424279126270109),(1850,14698602631),(1851,111225344864159680946372625),(1852,111225344864159680946511889),(1853,1135039063399170237),(1854,132506655056073),(1855,111225344864159681416273961),(1856,1441220604597878837),(1857,72844459150362295791755409),(1858,106115422920873),(1859,8892371076208741654664),(1860,9445602259984517972128),(1861,1017926228882333860),(1862,1062973768954380456),(1863,17614238560735380151456110419145769004),(1864,1878069770600489028),(1865,206716307120201),(1866,981897982155882520),(1867,1139534415481462938),(1868,1013429776953188487),(1869,77380587633858430155210914),(1870,1878069770264682541),(1871,131957436235919),(1872,1135012671898681519),(1873,1261030437329993745),(1874,16980582638),(1875,139104396042404),(1876,1157556511042060466),(1877,139103388999853),(1878,118211795820692),(1879,1080943081916342345),(1880,9335178530961348853917),(1881,61151627840759837748313717404443615249),(1882,1017930077441392789),(1883,8338666993577611722837),(1884,1531292599292960788),(1885,1585320401322975249),(1886,1753209),(1887,1067465825119142024),(1888,1017926229218066568),(1889,136905372786914),(1890,1585329197751640141),(1891,139105000104124),(1892,8744747577974843482260),(1893,3394583751268568899604),(1894,237502900961340),(1895,137454457053343),(1896,136353804124215),(1897,16644751480),(1898,2031830),(1899,127008291610825),(1900,1013429776952729733),(1901,193520556818509),(1902,9150292209824074612856),(1903,262463237744553761983627837444),(1904,3136239260595290284057),(1905,1085498366040055973),(1906,111225344864159682557190192),(1907,64080595611985659475263641),(1908,122113314174702019078856733),(1909,77378373754336014173970577),(1910,968361891083747463),(1911,64987363763653682459099268),(1912,58337533764408135539343493),(1913,1040455773166289031),(1914,1040455773166313607),(1915,119687567288493311217205314),(1916,130307229065376),(1917,130302598054029),(1918,990909029500002437),(1919,963883583378350217),(1920,130857387704455),(1921,1040449725516734599),(1922,93695551328666361425813529),(1923,309519165997544756919495245870),(1924,954875284611965077),(1925,492749102924242514252317917318),(1926,1139534415213011077),(1927,15089914069593136472110),(1928,4612122914324849532953),(1929,20771337592410081520240230993746149422),(1930,1319612968828518444),(1931,1711436585126027349),(1932,118210788843673),(1933,89464347903039054343864345),(1934,1072087508490764745174706987016),(1935,1035941177416278159),(1936,1261038133911388179),(1937,25390246427791075900964868),(1938,1013427028106666141),(1939,33853944816841031409844268),(1940,122113314174702019414540329),(1941,106397573658627413568462856),(1942,1010265462141191375150966882370),(1943,123615875086324775648419849),(1944,1639378441399312428),(1945,11806425149670295044141),(1946,13577312605488242360365),(1947,111225344864159682288812109),(1948,1585320400853270605),(1949,274854728760860953956114251806),(1950,4103490942106211058262652449132422841909133342),(1951,12101532538946816909380),(1952,120960574529669),(1953,8781690634858912858247),(1954,193528878342224),(1955,119989023840511190087385094),(1956,13577884560991651110985),(1957,1085491218744918212),(1958,6004316231097827095129925926305796),(1959,13577884568688433569833),(1960,11363487112520941248532),(1961,89464532510089730620424200),(1962,16175128774),(1963,119688268305299409180672066),(1964,139104395755684),(1965,14610298723676822274079),(1966,7121289988698641997972),(1967,139103724904623),(1968,9335070422577039343748),(1969,111225344855152482161532969),(1970,981897982156111924),(1971,14905446628856175190060),(1972,119860593524790),(1973,1035947774888738918),(1974,9445602253386978402457),(1975,1139511872942481555),(1976,132506319167657),(1977,1335350),(1978,9335065917327406284953),(1979,869294245764472994),(1980,105014904504479),(1981,1153060604975792287),(1982,684593876228808725),(1983,59243416400319521383055493),(1984,14020088505352482988085),(1985,14905446628856040955950),(1986,3023169),(1987,1878069769794723865),(1988,633900262296396232944155598968),(1989,9445507673946378723478),(1990,65894057934701073666195510),(1991,127006747828393),(1992,52896740328292604724740232),(1993,53199193144132843315757192),(1994,8264848494286016135264),(1995,17614096554156082120668585983861948447),(1996,1013398437381013534),(1997,83571205734424),(1998,140754267267271),(1999,981897982155915292),(2000,111225344837137533896097839),(2001,55617081744409742328144007),(2002,15089819494548301324294),(2003,9445818456959310487712),(2004,2213847999418284015624),(2005,99135754550044025355288644),(2006,9150287705672744869909),(2007,9298239987572444135557),(2008,76171181955672715442585733),(2009,8264843990133075779605),(2010,138553901154391),(2011,139103388934313),(2012,1085494518957334694),(2013,9150598491985956544632),(2014,9150598490336890331256),(2015,614065413200864267834006642710),(2016,2031703),(2017,1135039062660710564),(2018,8338883194402104443012),(2019,55617266207344130883035289),(2020,4612122914322164924436),(2021,1013431426018943123),(2022,202864257908784),(2023,34154847921516098097430545),(2024,1441214007528112175),(2025,137452846563503),(2026,2040033),(2027,76171182090807096301387908),(2028,34155991655681863155089425),(2029,139103724904655),(2030,132504910110884),(2031,815249950523097250),(2032,72846304045459243500118178),(2033,16643981399),(2034,4612172453920750608413),(2035,10330505457795518857223),(2036,8486466154740724072582),(2037,75566719199002082642485398),(2038,129755862343813),(2039,74961702832839809687953528),(2040,1135039061654339780),(2041,1013430876330262673),(2042,126455716831366),(2043,1387199400644091929),(2044,2535563671855448907461402672087084),(2045,1585329197751697425),(2046,2150098845719631791801134055735300),(2047,34154847921514998585786385),(2048,9445818456959310471328),(2049,9445818463005617758384),(2050,3394592769463074103316),(2051,1878047778220187677),(2052,633883637574105654933947916441),(2053,111225344864159682556985361),(2054,1441214007528112145),(2055,4169401061503622692881),(2056,9335169517714511872120),(2057,99135754568056224505733137),(2058,1153060609606557858),(2059,99136086609449551411879953),(2060,128452537793668148296753200),(2061,851279296895164548),(2062,6862963503626974257287),(2063,9150287688079015387221),(2064,1040455772025315463),(2065,77380587593311189900599458),(2066,8523413677835724071074),(2067,127007083274373),(2068,140754468577468),(2069,62569327476838052316414088),(2070,1261055727171215367),(2071,111229919670200760267186217),(2072,633901772789696058665725083805),(2073,122113314206249757130080309),(2074,1139523419156750481),(2075,74959046177398833338679416),(2076,137454054547615),(2077,1080990367828746281),(2078,1121498023382663192),(2079,1261048029516038161),(2080,2072663),(2081,1139540463332327612),(2082,111225344864159680141066285),(2083,1013429776953188485),(2084,1531353630845345812),(2085,8523328117690885988497),(2086,8080529676185585819798),(2087,1157564207623544996),(2088,84632482123891095309066262),(2089,4169401060404111065105),(2090,139104395632802),(2091,5903647236803349586053),(2092,16711999695),(2093,126454038192152),(2094,702608274738290709),(2095,8486204919017993052181),(2096,136354877866039),(2097,15089945617330784911409),(2098,954878033323925636),(2099,1080956277666684982),(2100,124809201172684),(2101,194065480204308),(2102,3579060207449779937300),(2103,34155733495842073737371668),(2104,124259579633797),(2105,544975689837912084),(2106,2292174757820739162940198124306436),(2107,137454457315518),(2108,66498779238544706290983045),(2109,127007888842916),(2110,9335169515514951745656),(2111,127007888580741),(2112,1000352269977598010409148071965),(2113,74961259836229473207877752),(2114,119861063303365),(2115,7268526131177983385617),(2116,9224362942036186472595),(2117,9335119967121145446562),(2118,544997683829112905),(2119,7674732831760427630725),(2120,62870046294216368882516103),(2121,594279229051831100961706999952),(2122,1076480171736342663),(2123,1121498022309003316),(2124,139102919499972),(2125,140754468479138),(2126,1315075283132653581),(2127,16175128647),(2128,9150485859658302169097),(2129,105565935476894),(2130,136905372229734),(2131,6641530511650326749316),(2132,65894242622850078675615876),(2133,1261089810957910024),(2134,7342659913237203697799),(2135,123314344747334449559576642),(2136,1585320400316342301),(2137,544997681681367081),(2138,1441187617906696221),(2139,7315431461),(2140,10201538584),(2141,1441214007528054831),(2142,122113314206249757130022941),(2143,435580207154399965940830382033066233602094),(2144,4464580475937247109149),(2145,123615100264518088329838596),(2146,15089733919008555704326),(2147,959381083329708168),(2148,1080973869852729398),(2149,64383085303282603270545557),(2150,990909030104015001),(2151,114362699776135),(2152,1441187619047645213),(2153,1085487370991116421),(2154,99135754459968181027012613),(2155,1013430875927584913),(2156,8818331890087829471368),(2157,1157564208629350464),(2158,9298167940976408625307),(2159,563009333559468052),(2160,4612172460519162552345),(2161,14020390286112150356075),(2162,10330604557878645956628),(2163,1261054628464893974),(2164,11806672874038280814623),(2165,131955757547575),(2166,12986944727638283509791),(2167,4612122903329061986333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598598,get4 s2598598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300c7ab85ad0229 0x1eda08ac44517aa 0x2ee05d81e30f62 0x7ca0f1c7271195) (w 0x56408a80bb036e 0x1d3c6c786f30ca6 0x1f94222815702aa 0xd5451387df0f2a)) (q (w 0x2b141a98247048a 0x2ee18d841f0fc2 0xde413581950739 0x91c0f180bb01fe) (w 0xd4c1aa8cbb048a 0x2b145138047009a 0x107c3ef87e11446 0x216c0b784450636))) (q (q (w 0x55c1bc40478d26 0x1ec4418826b0e8a 0x1bcc26f81b70cae 0x288c07f810f1b1e) (w 0x296c12290d10fbe 0x1f845138ba71976 0x1c944f3404da1a2 0x24e2023c0470e4e)) (q (w 0x11e1c680470e4e 0x2c205dcfd51271 0x23ac08889c71c06 0x279c18d8b3707fe) (w 0x1a4c42d87251faa 0xe3402380bb03c6 0x15fc8658576808f 0x3fe393896c8177)))) (q (q (q (w 0x28348744047808e 0x237c2dc872512ea 0x43e42d88bd12f2 0x1d5a08ac85b1765) (w 0xffc5d380f71562 0x5662d185b91166 0xc6c45c90ef11b5 0x216c1c68159022a)) (q (w 0x23441ff804c822b 0x454026c93f11de 0x45642d838d088a 0x270c0acc6411dc9) (w 0x27d46e6889b0ce2 0x28243f288450d9a 0x303c4798c430636 0x43c42d81151286))) (q (q (w 0x456023838d0d26 0x239a026c85b0099 0x65618d886921de 0x242c49a8da70fc1) (w 0x16c45064195832a 0x65445988c721d2 0x43c42d8385009a 0x11c3498445071a)) (q (w 0x4445d3404d822a 0x235447989d307fe 0x43c42d8115009a 0x1c94349838d008e) (w 0x43e26d8656809b 0x4563158b8d0c51 0x6aa0cac7211af1 0x7dc07683a30382))))) (q (q (q (q (w 0x6ae74b89630e12 0x277c2e1860b0dc6 0x3e1434c41b7a082 0x6de36a81b68383) (w 0x182c37181ab1d79 0x25a20d5c1b70b86 0x355425041b78d92 0x215c5e38bbf02ee)) (q (w 0x5243a941e390b2 0x275a0f3c4b90286 0x1d9c05041eb8d8a 0x91e820895083ef) (w 0x5e20b8c46b02e1 0x142c35842f188d6 0x4346278178873b 0x34147a5446b80ea))) (q (q (w 0x5400589f90896 0x2740c845038022 0x1af4318413f827e 0x1af42c345ad8b0e) (w 0x1a3e01c85f58c36 0x1a3c0c880310be9 0x4fc005860f0a0a 0x3b9c6cf816502be)) (q (w 0x175c2e9822f0e6e 0x44247413f8b86 0x33fc34545f58a0a 0x103420884270a0e) (w 0x183c39b89a517b6 0x1a3e09f822f0e6e 0x4044371c6c91ed1 0x4fc1c585c30ba6)))) (q (q (q (w 0x1bc60db89d0827f 0x163435e816505fd 0x1a3c09f84850b0e 0x4fe39b822f0c16) (w 0x1a3e39b822f0c15 0x1c26226844f0b0d 0x3b640088015099a 0x14ce2e185d30a66)) (q (w 0x1d5e39b822f0c1d 0x13343b3c50717b5 0x174c2b28533027e 0x14ce3ab868f0b86) (w 0x27344878e1f027d 0x14cc11787370b9e 0x4fe11787370c16 0xdf41f08d5110a5))) (q (q (w 0x4fe117813f069a 0x3dd2299c15f1b65 0x31fa159c13f0566 0x31b427284e10476) (w 0x1cdc2e988b5195a 0x13347ba468f845e 0x1cdc0d582b30d1e 0x41844bb413f827e)) (q (w 0x4fc3b3860e8567 0x218209fc737045e 0x6ac59a86d90dc6 0x1cdc117813f1b32) (w 0x1a3e002816a827f 0x42c0bc80210ad5 0x2094539882f178e 0x1b8e2e48c108db3)))))) (q (q (q (q (q (w 0x18a23abc4630c3d 0x292a3b3c683090a 0x333450747af879a 0x1b144c347b19bb2) (w 0x207e64289f68fbf 0x3432429c6e10e15 0x15da42dcf5500be 0x2ac2459d0850b9a)) (q (w 0x1b042c348b5826a 0x23ce820896a9177 0xeaa485c5251889 0x77a3dcc7b9106e) (w 0xf0420f493587a6 0x8ac1e9843c92a3 0x19260198648939b 0xa6a4fbc3c106a9))) (q (q (w 0x18b2525c37b1eee 0x11fc11ec23d0482 0x1bb47e14b359226 0xabe120823b055e) (w 0x42941578a631251 0x24009880b0d9a 0x202a157c925001e 0x240098b378d92)) (q (w 0x13647d54b8d801e 0x90411d86189823 0x31fe3708ec6988b 0x386a642c5d51cb9) (w 0x143c5874cbb8bbe 0x3d1a587c2090a1a 0x2e341574cff8202 0x366c2868202855f)))) (q (q (q (w 0x8ec59c4d9b8b1a 0x141424742418482 0x23e41f08d509b3f 0x36ce36289ac9aa3) (w 0x3b9270dc72f0c1d 0x1b8438d4e1f9f9a 0x1bba72ec7190e82 0xdf46a84e978ca6)) (q (w 0x1b144064d5191f2 0x33c618d8cf09d8f 0x218a773c4e30c15 0x182a428c6f310a2) (w 0xdf47204f478b82 0x109211fc23b047e 0x174445a4e41863e 0x3d5e59b89ac916b))) (q (q (w 0x3d9a7bac5ab0de5 0x3d5a7bbc7db078a 0x11445a94f5794c6 0xabc225868d097a) (w 0x4340e54fab9eae 0x16ee2dd8e969f87 0x3a5e07e810b0e9d 0x17f24f7c07513dd)) (q (w 0x2a40ea4fcd8b62 0x432e22882fea14b 0x3b2430e82d51639 0x297e1178a5e963b) (w 0x1d42325c6e70c95 0x1c840d550d1821a 0x98c01884aea1d3 0x2d4c30b82d909ca))))) (q (q (q (q (w 0x43c60a58be4895f 0x92a879c12d0af5 0xecc1a983550226 0x27e40058faaa1eb) (w 0x14dc74c801513f3 0x43e603f9090a1ef 0x43ee37a8b2d1905 0x2c2c84050fd878e)) (q (w 0x311e623828a9617 0x146c840c5b50c09 0x440603a8d56a1ff 0x1b52881c4850cf5) (w 0x118c715473d8e7a 0x37c28480d4a20b 0x44265b28baaa20f 0x54c1a98c1d02ed))) (q (q (w 0x443632e8616a217 0x387a882d1051435 0xfca887c31b0c82 0x2542888c5230f0a) (w 0xe42bd51138636 0x17d288ac557007a 0x182c30785c10b9a 0x4466285858ca22f)) (q (w 0x5da692c0751a49 0x78a88dc0670096 0x408417f511d80ea 0x176c2e4800aa043) (w 0x40062e69000a23f 0x448607280ed03a9 0x6ca595c1051655 0x156c6b951238b36)))) (q (q (q (w 0x40e0818ee89ae7 0x342774c6431e35 0x233c0ef40d1841a 0x134422d48cf83ae) (w 0x14c439c8606a24b 0x44a607d874ea24f 0x44ae1bd833d0539 0x43ca896c47f1e95)) (q (w 0x1a9c25a50f388ca 0x44c62e48578a25f 0x44ce2ad81230af1 0x111a89ac3e11cf5) (w 0x33a4032807509ba 0x2c940bc81bd0ad6 0x41c3c1879115aa 0x33a63098d8c888f))) (q (q (w 0x44de01c80e90899 0x334a89cc6cd13e9 0x343c67c513b8e56 0x146c28a87d3154a) (w 0x33346ec8605192a 0x2f1c51387e7105e 0x33e62d8877d0f06 0x148437782ef0cad)) (q (w 0x289c41985b10a36 0x20ce7ad842285df 0x181441787e91bb2 0x289c6668d0f05de) (w 0x325485742ef8b62 0x1d4c17788250c0a 0x333c65b81490e9e 0x16c467c8cb5192e))))))) (q (q (q (q (q (q (w 0x18145f68b7485df 0x400a5bac5b11232 0x57c2c54cf98cca 0x12ec26285e6a007) (w 0x18f4531895ca15f 0x341423c800aa27b 0x118c2c390991a0b 0x23e489fc5571522)) (q (w 0x91e89e894d048e 0x18d44aa861303a5 0xab413f8250a27b 0x17e412385510cde) (w 0x254a123c0050d1a 0x328c7f682471b26 0x23e453385871a4e 0x119404884b509c6))) (q (q (w 0x378c88a913d129a 0x39475642478aae 0x16e454c857884a3 0x251254cc5650b46) (w 0x38126c9c9550d9a 0x452702c4bf0baa 0x1864285866f055a 0x2d4c2338ce3091a)) (q (w 0x1c309902100ba 0x44f6092818899c7 0x20ea182c3050199 0x200a8a0c16502be) (w 0x298c4af51438a1a 0x45160fd860e92bf 0x35ec0b481670e11 0x5042398758a28f)))) (q (q (q (w 0x155c53387598b0e 0x452e0028138a293 0x19225bcc33b16f1 0x96430c861b09d6) (w 0x45360798aee8c93 0x40228a7c6cd12a9 0x25724b2c22312ca 0x32e44a750098892)) (q (w 0x32dc5e3882f2292 0x45264af864100ea 0x256a51dca3b1755 0x14848a451519a7e) (w 0x2cec19583d2a293 0x251259dcbcb0422 0x32d46014bcb8d92 0xcac6369022a2a7))) (q (q (w 0x408e072858898db 0x16646bd80ef0d85 0x184c2ab90230af2 0x455632e8dcaa047) (w 0x41ac3025157a10a 0x456e0039022a2b3 0x45765808e75091d 0x2f52182c50f0609)) (q (w 0x4586036915f80ce 0x12322f4c5e90c09 0x37fa8b1cf5510b6 0x28cc2c351658e5a) (w 0x45a6283850522cf 0x3fc28b5c16312c5 0x453a8b6ca1b08c6 0x11fc6c9514f88fe))))) (q (q (q (q (w 0x45c61e386f2a2df 0x31b25e5cbcb12b9 0x26a430c4c6d8e6a 0x405639190149353) (w 0x12b28b9c7232135 0x23c6d851758106 0x3bae1a08eea9b63 0x3bd28bbc67f1985)) (q (w 0x4846dc51798c26 0x11f4863517b8ab6 0x1542c550c7810a 0x4b458a517d8aae) (w 0x2a928c0d14122ff 0x460453351838bda 0x299c072844ca303 0x452a8c2cd131c72))) (q (q (w 0x1f5422d514b801a 0x457e8af8c028fab 0x44962509125093d 0xca44d883d317f5) (w 0x461e3738d7697f7 0x33628c4c46f19bd 0x13ec5524cd98e5a 0x10942008f1289f7)) (q (w 0x28f2789cce70846 0xc0c5a44a3d8e3e 0x3a6e37087171d36 0x155c6f191851561) (w 0x463647c85a32317 0x3a6a8c7c5151b11 0x3bc75451918e3e 0x255441d8dcd0c26)))) (q (q (q (w 0x114c24d8635048e 0x2c140b980f71482 0x20bc413892b178e 0x256c5d585212292) (w 0x22542ab86d51a7e 0x254c0a0918d2302 0x38e453384731faa 0x91e4a6895d1a26)) (q (w 0xbd241dcb8f1049 0x49470242f58752 0x3eda1d4c225000e 0x13b4238495d8c26) (w 0xe344584b8f806e 0x129c73551499286 0x184c14982990c5a 0x16342af816a8527))) (q (q (w 0x14ec87c44a78b0e 0x26c42058200a327 0x190c3694201841e 0x35266a4848c8817) (w 0x3ff60a181491ff9 0x46560a1814917a9 0xdc259ec5611679 0x465e12e861905ba)) (q (w 0x466630d81d30895 0x984403cfab100d 0x381c2055199a332 0x2e12703c0750c86) (w 0x11b430e4b858aba 0xc6c53e519b84c2 0x1d40e88c8294fb 0x3a2e12e8e8a83a3)))))) (q (q (q (q (q (w 0x192e341864b0021 0x201a54bca97117d 0x31ca8cec11f0262 0x2d2c1448c5b98b6) (w 0x467e2d88b6298e7 0x234a8d0d0850c2d 0x468e4e88a070eba 0x452a8d2d04113bd)) (q (w 0x15642bd85770b92 0x46847248e6aa34f 0x372a724c613210a 0x2fcc241845f10fe) (w 0xc645a351a98c26 0x46b65178262a357 0x46be226844b0961 0x1be417384d51549))) (q (q (w 0x376466684250842 0x46c608281788df3 0x196c6e58c491d4d 0x18ac13b8c069893) (w 0x95c75a8dfd07ea 0x40926fec3810c26 0x20728d9c6b70dd2 0xd1c7d5481d82c2)) (q (w 0x46d61b9826106da 0x15225c6cb8d0819 0x169c74745498452 0x3a3e76d85ff0c06) (w 0x175c76dc7211d35 0x1ec41888fa0a36f 0x17042e68860a373 0x46f60cf8206a377)))) (q (q (q (w 0x1a228dfcbfb01bd 0x8ec89b46898e5e 0x3bc61588ef08477 0x386a60cc2211831) (w 0x8742a25137845e 0x15162af9002843b 0x1b92801c5df2061 0x19143dc46e58e6a)) (q (w 0x38160038e048f73 0x140a7c5c2af1f15 0x1b8465d44cd899a 0x32ee31d8d248a07) (w 0x1d8a5fdc22717f5 0x332c3d8476381f6 0x1be666586f88f63 0x37c06b82f70199))) (q (q (w 0x396481391ae85ef 0x40c62a1913a9a4b 0x47061e0856716c5 0x393446782d503bd) (w 0x23ec76488ce9c9b 0x3a145fa912a9d93 0x44ae3098dc104ae 0x4552871c64521c5)) (q (w 0xbcc08a51c388be 0x37fa8e2c6af0c56 0x18aa8e3c72b0dce 0xbce35b864f05e6) (w 0x3f12717c72f1c5d 0x3f163098f8f04ae 0x186401986a30549 0x3e3c12b8fc51bfa))))) (q (q (q (q (w 0x1a8e1c0912b0c26 0x440c76b845f0999 0x1bca6fec68d225a 0x53c7d24fc58b26) (w 0x3ce2895c17902ee 0x3e94790451b8a36 0x44ac03680670ea6 0x77c16a803e9e73)) (q (w 0xb5627184e1119e 0x29e2896c4670c35 0x4ac7ae4a798c26 0x4dc52080b0a393) (w 0x122433d40b188de 0x1564227801116a6 0x15fc2bd8d7309de 0x2ac8c9467b8c26))) (q (q (w 0x472e390860aa327 0x39826eac7331ba9 0x41948e24e618242 0x184c314826104ae) (w 0x183a832cdcb1b8e 0x1ee434a4ee79dce 0x161c29b848e8f73 0x1ae425d86071cb6)) (q (w 0x11bc2be861a8a6f 0xfbc70c51c584b2 0x4736106904c9c33 0x26428e7c6c912f1) (w 0x1f128e8c38b1c1a 0x45a43074d419a82 0x30f661e89eea3a7 0x193a8eac4ef1b95)))) (q (q (q (w 0x39942b651d78d0a 0x4766047913c9ccb 0x34128edc36720f5 0x17142d051dd990a) (w 0x170440251df8342 0x2a6c14e51e18ab2 0x478e1bd82571d0a 0x2e328f2c6bd05fd)) (q (w 0x1cb4480891d0cbe 0x1741044901867a 0x479e24682fe923b 0x1c5a8f4c4e91b95) (w 0x94c46751eb8dce 0x3b246e58619171e 0x1cb46694ec98c26 0x47b61a38dde99a7))) (q (q (w 0x185a810d0210b1d 0x27d243fc45f10fe 0x1fa471651ef8d8a 0x207610a881ca3e3) (w 0x281a8f9c5f30fa5 0x300a8fad1cf08ba 0x11f425951f78be6 0x5cc7978178a3f3)) (q (w 0x12e456490809e5f 0x17be79685ef0bd6 0x21544228c570d35 0x2c461168b109e5b) (w 0x253a419ccb51065 0x39aa840c5b1231a 0x9941218af31a5e 0x2c145ad82891e36)))))))) (q (q (q (q (q (q (q (w 0xce41964b5b80ea 0x3d9482c8d92865b 0x187a19cd14f1602 0x2b0c255829909ca) (w 0xce48b78d2f88be 0x9645c943398db6 0x256c5d5882514e6 0x254c2c486bd1a7e)) (q (w 0x3f427b2c94d1faa 0x45843a787b11eee 0x5cc0bb80fd00ce 0x20943f48bc7144e) (w 0x45443d8cbab105e 0x91c4a78f650282 0x25244ab8aad112a 0x1b44804894712be))) (q (q (w 0xce44a68fd512a6 0x42044af4f658032 0x25127bbcfd512a6 0x25127b2cf771eca) (w 0x18d48dc43398672 0x50455a8d7b12aa 0x1fa451388450f62 0x20bc41288290db2)) (q (w 0x255c47c85211756 0x25347b28f771292 0x254c1c68895128a 0x253c80489471faa) (w 0x257c3688339048e 0x364a123c6db22a2 0x35a19cc2471136 0x1640088e2b09da)))) (q (q (q (w 0x3c2c1108005090e 0x404c031851310ea 0x24ac47c849f0936 0x34cc4ad44ed88e6) (w 0x13b431d864112aa 0x3ddc2b488150ff6 0xce44a682471256 0x1a4c4b18fd512a6)) (q (w 0x1b6c4af86ed0daa 0x46044a785890b1a 0xffc8f8882e89db 0x83429188dd0c0a) (w 0x14785818910ea 0x186c71580310072 0x2c8c34984ed08a6 0x163435e86db0daa))) (q (q (w 0x257c37688f90b12 0x3ddc3689009128e 0xce44a682471256 0x13b644a8fd512a6) (w 0x185c72684ef0bc1 0x205635e855d0c36 0x1a7c2628dc5091d 0x185c2778b530bc2)) (q (w 0x12ec26285e090eb 0x21d643a8613091e 0xfc30f8d3f11f5 0x20542c388751c9a) (w 0xce412386d12012 0x45048c08fd512a6 0x5f40bf818102ca 0x1bb436a869309da))))) (q (q (q (q (w 0x21d636d889512be 0x1314078859f1bc1 0xd2a2cfca3903ae 0x123c0ea8ddf0742) (w 0x1784262859b0b32 0x28e21d0c5870b3e 0xe861d0855d0bc2 0x1a4c43a8b8f08da)) (q (w 0x1b6c36a817f02fa 0xce47ea895f0dda 0x58c0af91412302 0x5f644a84ed02ca) (w 0x91c0be816f1055 0x2ce20bec6d12012 0x91e35e8e2b0062 0x20ba0bec17d1731))) (q (q (w 0xb4219cc6051c3a 0xbfa168c3c70b72 0x46b2276ceff17e6 0x372c5a982d909ca) (w 0x352417f459f9cd6 0x3cc07886c28d27 0x39fc5ad884290eb 0xc6c2908dcd0ce2)) (q (w 0x42ec50748958c82 0x248c36c87b1156a 0x289c666882f0fd2 0x3c5a3d8cbab104a) (w 0x237641b84b90cae 0x23e67498cd11c95 0x1812495cab913f9 0x46824a2c5210b72)))) (q (q (q (w 0x189c38d49478cd6 0x19c40ac49498b1e 0x5dc0a48fa4929b 0x12e4601916102f2) (w 0x325428d918f192e 0x254e0929056929f 0x1d324aac6f90c09 0x99453c495787fa)) (q (w 0x58c2098b0e92b7 0x9fe029827e92bf 0x3f9a5adc06d0945 0x23489e4b99829e) (w 0x2e940b191470722 0x34ce262918699a3 0x3c7a0bec17d1795 0x46c710450d8a1a))) (q (q (w 0xdf448f4bcb868e 0x444729491f82fa 0x19e430981149a93 0x187632e861c822b) (w 0x5f215bc2b702f9 0x150c5db4d939d0a 0xf861f0817c976f 0x270a5f6c4d917d9)) (q (w 0x14842f44de188c6 0x37063098dc09c43 0x39361ee8335087d 0x4664729c48b2041) (w 0x3a1630982af0aae 0x3b62571c73315c5 0x3e4a76ccf250dc6 0xae25fdc3d317f6)))))) (q (q (q (q (q (w 0x2e545d54eff874a 0xcd420791bc972b 0x4744034f1f9362 0x3c962ab8c691e1a) (w 0x287a6afc1651abd 0x1b344f84f658b62 0x4cc09088069eef 0x29160998a449f27)) (q (w 0x21c27e8c33b0549 0x19e46744871821a 0x1ebc60e91b09fcf 0x1ebc0a58d40983b) (w 0x4346274d41820a 0x1b841579014a013 0x1b9c0d28aaea02b 0x8ac2e8860aa043))) (q (q (w 0x11243648a02a103 0x116626d8458a177 0x8e423f9175100d 0x624041880689b7) (w 0x173454e513da3b2 0x45066dd8806953b 0x29028a7c47d0955 0x258c67d51519bce)) (q (w 0x45d65398eb8a2df 0x213c539810d1d71 0x42ee85d8974a303 0x3d2a0f5c6c703d5) (w 0x4347194f4b88f6 0x461e36389d69c67 0x22c28c6c5ed0971 0x96c8e451ada3ea)))) (q (q (q (w 0x16c42dc88c6a363 0x46e636389d4918f 0x28a28dec02f0985 0x358429085790b46) (w 0x2ce42ac8ddf12ce 0x25b47b48f1112d2 0x3f5482c8d8d0e1e 0x25d432884eb0782)) (q (w 0x3dc4735861912f2 0x184c15882531f6e 0xe0c0be903d0daa 0x358636d838912c2) (w 0x39ac30c84690cdd 0x36443b51c98c26 0x12347ff914b00b2 0x15fc8c5896701ee))) (q (q (w 0x19bc27284ef096a 0xf044ba88fd0c2a 0x5f44bc8f1112d2 0x44242d185a081b3) (w 0x118c2ac896715de 0x2bcc06c86172342 0x47241468299052a 0x25e478883c112d2)) (q (w 0x41648d9902512da 0x23f43098fd514c6 0xe0c0be903d071a 0x358436d838912c2) (w 0x36636a872512ea 0x2d02146c2632391 0x1b5436d829582de 0x194487d448d81b2))))) (q (q (q (q (w 0x18560be83c11d1a 0x286430c82dd05bd 0x25cc2f888de85bb 0x3dc30a82dd041a) (w 0x16c43ae8af7117a 0xf044b5896910ea 0x25d418d897902fa 0x3da216fc92d12c2)) (q (w 0x343494615928e 0x2d4c75484630696 0xac430a84bf0ab2 0xd2e388870f0c26) (w 0xa3433784ef20e1 0x1c3c16f834b1d1a 0x371406c86d520b2 0x123444b838b0c26))) (q (q (w 0x1b5439286db12da 0x33c263428d9faa 0x1f9a16fcc75117a 0x22f41a5cc83088e) (w 0x68c7d5444798ea 0x13bc8d481dd0572 0x39ac5a988fb04ba 0x15a407b84531b96)) (q (w 0x184c47f85b11d72 0x3e9479741a3980e 0x2f1c412902d0bde 0x111c0d1881914e6) (w 0x16c444a868512ce 0x25a47ea896d1b8a 0x25c447e84450c26 0x25ac4bc80d9125a)))) (q (q (q (w 0xdfc4b0834d1646 0x68e4ba86db051a 0x23fc1b3867b1b95 0x1b6c309907b08c6) (w 0x1b5444a80fe888f 0xdfc4b0834d1646 0x259c06c892d0db6 0x23f44ba81a3088e)) (q (w 0x3fe36a8725051a 0x3da48428d731c91 0x38a447e880b2046 0x184c06c85571ca6) (w 0x68c88a81d28347 0x2cb46c741a38c26 0x16c46db428d92a2 0x25e47ea896d0a42))) (q (q (w 0x33a433881a312d2 0x226c4b3892d0c82 0x2bc207fc0d901fe 0x24b436a80ff0636) (w 0x298c36a8bff01b2 0x3fe788896081b3 0x15aa0d1c1c10849 0xecc51041c196e6)) (q (w 0x185659e8014891b 0x41c45b4846f23a9 0x47045c5467b8c26 0x1b9c2b08dde8d27) (w 0x28663378e8c928f 0x2bc65028f11139d 0x2c8e4a188951385 0x2a578caf11159))))))) (q (q (q (q (q (q (w 0x3f544f54b2d88da 0x211e4238880967b 0x165e37585971bbd 0x3eaa2c1cbb10b05) (w 0x459a5a0d079169a 0x1ffa5a6c683090a 0x2da603990131e3a 0x163a2f7cf2f0bdd)) (q (w 0x1d642c44b73890a 0x2e2e290875980ea 0x43f25d8c0371269 0x448c0ea4bff8b72) (w 0x17542e2800a9ac3 0x392688f8de29b8b 0x39aa746c6cf01b1 0x3e961218f2f88a6))) (q (q (w 0x3842809d0dd03a9 0x3fdc735503d88e2 0x2b4c41784530ebe 0x41e622e817c9fef) (w 0x43761a3812306e1 0x3bf42bf8137071d 0x254c03d844e9dfb 0xc8c14e50fb8312)) (q (w 0x24440be50fd84ee 0x343e68784229223 0xafa0e8c3c703a1 0x1df43c18a270fce) (w 0xf1c5ca42bf878a 0x425425951158b72 0x228a8b3c4b10c5e 0x2c4c55851b39d1a)))) (q (q (q (w 0x2e9c3f080f7144e 0x22341ff83c10842 0x3644458e49228e 0x2c4e45085571c52) (w 0x43bc446907f228d 0xabc06c88a31626 0xe3453191491142 0x1b44527838302fa)) (q (w 0x2292589ce8d0502 0xe3458991c19faa 0x2bf406c4b138db6 0xf043498af695fb) (w 0x3e942b446938b62 0x218c3af8a8b06a6 0x2ab48d951c990ce 0x16c453188b0a3ab))) (q (q (w 0x47228f8d1c11626 0x312c0be91f10782 0x47c41e086f31626 0x388a589cc4b02fa) (w 0x2942711cb85074e 0x388c74a866723d2 0x184c8ea9059204a 0xabc58988b112ba)) (q (w 0xae486c862a94a3 0x2ab45284b1397ea 0x294452786da94a3 0x201a528c6d10502) (w 0x1cf44524aad82ca 0x1a0c38c48a58c4a 0x4a443a82049c47 0x13b48f38abb02c2))))) (q (q (q (q (w 0x144a98a3089db 0x254e0b191470412 0x4764102910510e9 0x2bc16a8a2ea1b3) (w 0x5748d7846719c6 0x1b6c7ca90d90302 0x2792057c61309da 0x2bc8d48161239a)) (q (w 0x1c3c56d895309da 0x1b6c82c8ce9008e 0x23ac4c2834d0c26 0x1b5483c87250e3a) (w 0xfdc7ea898507fe 0x22941578a5101b2 0x190434b4047a382 0x226c30c89b70ca2))) (q (q (w 0x1b3c1a989d50486 0x1f843f28ac5108a 0x19c459e89510782 0x5f43098ce914c6) (w 0x279c18d86db070a 0x36449c89851a7e 0x294445280472382 0x2ab46bd40479faa)) (q (w 0x5768a8817c815f 0x1b440c0ca6f0da9 0x184c22e859e85ab 0x167e61780d889db) (w 0x226a452c46309d9 0x29ec65c495394a2 0x1a5405d88491302 0x2d4c338865109de)))) (q (q (q (w 0xe143098dcd1b96 0x11c29082d50dda 0x167c4a9897f0c82 0x1b6c4c68a51125e) (w 0x166c0bf82dc8177 0x13a42f08a1912c6 0x258c0bf83a09093 0x262c844800522d6)) (q (w 0xe865c7838508e2 0x2be057815f1af5 0x1d7445f88490741 0x124c37685f91302) (w 0xec33d8385212e 0x416438780af08da 0x1b6c3098dcd0daa 0xb5437682af14a2))) (q (q (w 0x2ee05d859f008e 0x167c05d889b12fd 0x450205dcd3f14a2 0x49c1ef8dbd1792) (w 0x2ea16ac22315d6 0x121468940bb8c4a 0x2ec22488988743 0x167e2ac91308177)) (q (w 0xb32424c47b2095 0x3f7c75442cd85a6 0x217c735498b8d0a 0x28665f98c5490bf) (w 0x21cc6168b430d31 0x21ce22e91b28d33 0x26d40ac8e1d1095 0xf040238dcd0ce2)))))) (q (q (q (q (q (w 0x277418d887302fa 0x294474689370176 0x473443488c8945f 0x117c23389db11b2) (w 0x229438884ed138a 0xc6c51786d520b2 0x24dc8d986ed13ba 0x11c6e680bb14a2)) (q (w 0x3a34474887302fa 0x1864328828c89db 0xc6c1ff8a690486 0x5f476189dd09da) (w 0x3a3449b861310e6 0xa3605d8a5101b2 0xa34276c2af228d 0x289c5ae86ee90e7))) (q (q (w 0x373433881591082 0x224c44f80bb0636 0x16c4528828d1136 0x356a452c0471142) (w 0x3eac132848b02d2 0x22941218261050a 0x56442587ad0c82 0x11c18d8dcd0ce2)) (q (w 0xa3444d889f0176 0x29447428a511126 0x254c14648a5851a 0x3dc436881491b3) (w 0x2bdc88888d1165a 0x16342d88acb090a 0x380c51f9147139e 0xabc2fc817d0782)))) (q (q (q (w 0x2ec02386ed0836 0x24fc146816322d6 0x205646c89bf14a2 0x1f0c10a88450d31) (w 0xe401883530312 0x2cb43388e6b0486 0x1af42c684851b9a 0x45ac0238a51147e)) (q (w 0x2ec1e0828d02c6 0x117440a887302fa 0x564472481591b2 0x373444d88450ce2) (w 0x11c1e08c830fca 0x294446d831b051a 0x205447790790176 0x212c1e38e1c902b))) (q (q (w 0x19c46458e7f1116 0xa3405d8dcd114a 0x227c32080470a42 0x224c456888d11b2) (w 0x2532436ca51102a 0x320c3f28dcd108a 0x227c436817d0782 0x224c456831b11b2)) (q (w 0x2ec0238a51102a 0x106c528882a902b 0x14182486d8176 0x2c7c34c80af1006) (w 0x416436a8671009a 0x184c6e6889b0db6 0x78437682af0bf2 0xf0421087e5108a))))) (q (q (q (q (w 0x11c528817d10da 0x36405d881507fe 0x443c44f4699851a 0x224c6e6889b0ce2) (w 0x3641ff828d14a2 0x205422e80470176 0x16c437a46998d32 0x18644e78a270ca2)) (q (w 0x1084121867b0fc2 0x5f41e08a69015e 0x1bb4157861308ba 0x2ec40a80d907fe) (w 0xa3434c88ad008e 0x58c17b428d9a7e 0x23540528f0b0442 0x405c8e880631112))) (q (q (w 0x11cc3af8b0517ee 0xbfc4e9884b1086 0xc6c002867b0d36 0x5f405785210c82) (w 0x270c58f9149181e 0x1b5422e8a630ce2 0x373444d90590db6 0x17e45288d3f0c26)) (q (w 0xa3405d82af008e 0xa345318c4285ef 0x165c74a42f785ee 0xb6c15c8555068a) (w 0x1a141c78eab16b2 0x4164370871d15ae 0xbdc45886131b9a 0x106c157804714a2)))) (q (q (q (w 0x28e2023c28d0176 0x1c7474d40bb8bbe 0xb6e625889a851b 0x81e0618417040d) (w 0x81c5e28c072149 0x2f1208fc11f033a 0xbde10381d50152 0xae47358365075d)) (q (w 0x3ac4ed919708be 0x1c3c388894701e6 0x184c4898ea90d0a 0x202417f850b068e) (w 0x3d9a079c61311fe 0x1fa42118ad31d2e 0x32e418d8923105e 0x454289845313ba))) (q (q (w 0x2fcc13d8a190962 0x373407980410906 0x24dc4ec85b10c26 0x11147468983138a) (w 0x1b54625804701b2 0x298c62186db06fe 0x3f544ea404182fa 0x9ee8238d6e81e7)) (q (w 0x3ca1b2c3c71635 0xb6c06c80410d9e 0x54c6c1404182fa 0x156c35e919881e7) (w 0x2fcc25842db855e 0x2c854445d8906 0x117439282da8aab 0xb6e36a86bd0aea))))))))) (q (q (q (q (q (q (q (q (w 0x165e2bd82af191d 0x165a34cc2af0899 0xb6e16d848308c6 0x8f436a871d088d) (w 0x8f60be804105b6 0x16e028805b22cd 0x18a216dc4651df9 0x15fc35e8559212a)) (q (w 0x39bc36d91db0af2 0xdfc16d91332196 0x1a62223cc4b0db6 0x44cc16d84470906) (w 0x1b6c1bf8041047a 0x3112020c17d1896 0x25436a862b0d3e 0x20b42288807089a))) (q (q (w 0x25409b8760812b 0x47946524095a266 0x25486580951896 0x3aa204ad1331896) (w 0x1b6c36a857906c2 0xd9c735423d8c26 0x11a432542db8afe 0x31c411e86c105b6)) (q (w 0xd8604a86db0c26 0x156436d908505b5 0xb6e04a83610912 0xb6c309823d0c55) (w 0x3f5404a836100be 0x444fc409582fa 0xd1c7548d8c847b 0x312c2ab8e53105a)))) (q (q (q (w 0x2cf4121904e85b7 0x27540a981d1188e 0x1d4320831b05b6 0x279c46589850162) (w 0x11c5448fd5136e 0x2c636a861301b2 0x18642ba835f1bbd 0x184c37d86ff1b96)) (q (w 0x156427791a083a3 0x9741af898b0c96 0x2ffc46242db8c26 0xd7e02388951646) (w 0xf1c0a98bbd02ed 0x281446889dd00ea 0x11c06c835f137e 0x190429089a086c3))) (q (q (w 0xd844bf898d00ea 0x1864735865108a6 0xabc2d18c7b05b6 0x11c6e681d10c26) (w 0x155c8f6880685b7 0x373438782db1c72 0x2a248578c4b0162 0x1b540e8867b1faa)) (q (w 0x236c8a38c588163 0x24fc45c911507fe 0x24e449789331286 0x1b540e8867b0162) (w 0x312c5448fd5055e 0x25436d8d3f01b2 0x4212058c17d0082 0x34fc3098b5320b2))))) (q (q (q (q (w 0x2c42ee85c90bb6 0x171411e4095812a 0x8f2058c5d51f96 0x316406c41d1802a) (w 0xb6e2d887b0847b 0x3a344ea88951305 0x5f4625823d008e 0x26d211ec0d921d6)) (q (w 0x10406c823d0d9e 0x30841af423d9faa 0x194447d82d30066 0x186473587dd02d6) (w 0x262c754825d068e 0xabc023816f0b0a 0x184c6c689bf1266 0x2cb4735435f8916))) (q (q (w 0x41644b18d7b04c2 0x5dc5088cb886c3 0x5041af887d185a 0x26dc58f877306c2) (w 0x270c309872720b2 0x25fc49989bf1366 0x1b546258047055e 0x1fec757849c86bf)) (q (w 0x279a1bfc1770f02 0x30d41bf8939108e 0xb4c229803303f2 0x1c240b5865111f6) (w 0x9741a386191cd6 0x5042c2898b1d52 0x1dcc1b084730916 0x1c9c82c8d8d163e)))) (q (q (q (w 0x312c02382af02de 0x104309835f0daa 0x298c11e817d012a 0x5da020c17d1512) (w 0x34fc02040958296 0x7e6309885e8083 0x221211ec6831691 0x111416d435f9cce)) (q (w 0xd86008855485b7 0xdfe2e585df03a1 0x742223c3b3174d 0x294c232c5c70bb2) (w 0x2c040e84489969a 0xa4c25986a50a0e 0x11fc44d8cdb1a5e 0x26622aac6d50db6))) (q (q (w 0x83c0798afd021a 0x2ddc16e827d1ada 0x168481285a30bca 0x158443a80e90692) (w 0x7442298463128e 0x37ec2aa8a6316a6 0x34943098d8d0e1e 0x1b54394838f0526)) (q (w 0x1b6c020834d01b2 0x3ce157804702de 0x3cc22f8ebf1b95 0x5bc394838f0526) (w 0x1b6c020834d008e 0x44bc6e540f38daa 0x1cec1c782930daa 0x11c0b78041069a)))))) (q (q (q (q (q (w 0x1a94638427d8db6 0xd2430a42dd894a 0x1a640098fe1094b 0x9f416e8a190966) (w 0xe3c14990271ee2 0x3cc39d91c31bf2 0x5bc30986db0daa 0x3f540238041069a)) (q (w 0x11c57c804081e7 0x15ac24c860484fb 0x1e0c56a8a7b02f2 0x298c07989c3008e) (w 0x22241c48fd08527 0x18c03a80711286 0x298c07989c3008e 0xb74797899c85bb))) (q (q (w 0x38345fe89910486 0x274c2d982930f8a 0x11c0828a6304fa 0x1d7402042938082) (w 0xb747ea89c685bb 0xa4e5318293167a 0x1ca44758a091309 0x34fc33d86d5228e)) (q (w 0x1ebc56287e1079a 0x3640208a63167a 0x3f544ea8917008e 0x9f44f042dd8526) (w 0x3eaa2aac2dd14c6 0x3aa471c8a6701de 0x184c33d8dcd0daa 0x3be346855714c6)))) (q (q (q (w 0x3be0778d3f1409 0xa4c16e855504fa 0xe84724427d94c6 0x298c07742938aae) (w 0xd3414a804681df 0xd2475442958082 0xe866e6861305bb 0x3dc412981f91fad)) (q (w 0x200434283a10572 0x3cc49482951dea 0x1b546e6861314c6 0x45e414a43a18db6) (w 0x24a41d0855f089e 0xe8636d86d514c6 0xa5636d82950da9 0x189c58086831659))) (q (q (w 0xcc34f866f16ee 0x96473581f90c32 0x1b541d082950aab 0xa5653186131b9a) (w 0x32041e982cd087d 0xb3639486850826 0x32e2077c0ef0529 0x3fdc65c4295a0d6)) (q (w 0x25fc2d8810d0a42 0x1040238f1101e6 0xe84761898c8743 0x1040238f110c26) (w 0x176c00a40ef81de 0x201a1d0d0231cc2 0x373a2b0c3a10cf2 0x42147cf91a109de))))) (q (q (q (q (w 0xabc2b080172046 0x184c2ab907f1c52 0xd248124575a2f2 0x1a7c7eb866b1d52) (w 0xb7415c43498c26 0x157c1a4861904a6 0x243c8bc80f30fe2 0x155453186130d0a)) (q (w 0x15d43098a630daa 0x5bc4158dcd01de 0x9f40238041069a 0x5dc07d916081df) (w 0x3a8c5088ffa85bb 0x1041a682cc8693 0x3ba166c2110c26 0x1cf44db40ef8892))) (q (q (w 0x3e9424f455581e6 0x1e0456287fb17fa 0x127e02380410efa 0x23ac30982cd1b19) (w 0x1f143c189ef0296 0x232c49c891701b2 0x104023855516ae 0x16161088d66859b)) (q (w 0x3f9c24f864113cd 0x1614475814b13de 0xbfc239848513ca 0x7e45c7903d000a) (w 0x90c1d88eb51cd6 0x1d41668bfd1442 0xd3406c88cb1272 0x11c2aa856501e6)))) (q (q (q (w 0x1cf45ab86130082 0x38a41d0882c859b 0x155c1498b571ca6 0x1cf448b89c71196) (w 0x1582166c2cd0c26 0x155c14985751ca6 0x96475a42938c26 0x298c020834d1d92)) (q (w 0x1efa17fc61301e6 0xc6c4f7864106ea 0x1e0c3e187a92226 0x288456287e10f8a) (w 0x3aa464043758782 0x3ad407580e904a6 0x45e476482ff100e 0x23ac10783751272))) (q (q (w 0x1f8444085a31412 0x28845628fff15ee 0x1a1414989c7021a 0x41647618d8d13ce) (w 0x184c02380d9069a 0x232c48b80f3136e 0x10416689850782 0x3bc7ea8a63167a)) (q (w 0x29946c740eb84fa 0x46840fc86510486 0xffc47486e313b6 0x184c13e88c90efe) (w 0x416478889c50782 0x3ac4f08fd513aa 0x364023804114c6 0x10422489828083))))))) (q (q (q (q (q (q (w 0x45840bb404181d6 0x36688d8270808f 0x208a020ce8d0081 0x14fc30640eb879a) (w 0x3ae08280ea81df 0x4462079cf9d1aed 0x6545ed9169228a 0x9c61c1817c83f3)) (q (w 0x9f62af81670b11 0xa4e1e68abf0f5d 0xb360e88e9923f1 0x24b217fc3f912ad) (w 0xdd6020893b0d9a 0x5f20d4c55d0351 0x104699438387be 0xf7e1d88b668743))) (q (q (w 0x112623290851b9d 0x127e2c3850b1691 0x34822aac1631c25 0x2f8435845618cbe) (w 0x104c0b38c3e8aeb 0x4cc8c445858422 0x17160948a1a8b2f 0x24b41ba86c91281)) (q (w 0x1b4084817486eb 0x185623c8f188bb3 0xa0c06a80551b3d 0x4622141c50d0152) (w 0x3f1437c4627a23e 0x19ee45a817c8c97 0x326234cc5b11931 0x4d40be469f8b7a)))) (q (q (q (w 0x1a9629e8ae2826b 0x1a063408e630e29 0x2f52358d16115fd 0x5440a38ef70036) (w 0x5cc0bc8d4d11c6 0x7243be88250f22 0x5f20a3c1050e92 0x6fc1044127824e)) (q (w 0x194c51441518416 0x85482b41bf8a3e 0x1be6262915c8ca7 0x2eb21a3c34702f9) (w 0xdf40be46fb8b4e 0x2fb428e84a286fb 0x44dc39791688a3b 0x51400d874e8e1f))) (q (q (w 0x5cc0bc81bd029e 0x1fa45e387930fb6 0xe6c0f284088e4b 0x2d1c21081730622) (w 0x2f1c3f489230e4a 0x7961e387930376 0x16f476687930379 0xfa61f4817c8e4b)) (q (w 0x5f212dc25b02f9 0xe140be424f849e 0xdae1b5817c870b 0x5f21b7c36f02f9) (w 0xdb40be473b9426 0xf461e8817c86db 0x5f21eec3dd02f9 0xdc40be412f825e))))) (q (q (q (q (w 0xdce1b9817c86e3 0x4f209cc34d0271 0x4c40be413d869a 0x46e08d817c8263) (w 0x5f2091c12302f9 0x4dc0be412b8256 0xd9e1b3817c826f 0x5f21bdc37b02f9)) (q (w 0x9540be43818702 0xd761ae817c84ab 0x5f21b1c36302f9 0xf5c0be4345868a) (w 0xf661ec817c87af 0x5f212bc25702f9 0x9840be425d84ba 0xe4e1a6839284c3))) (q (q (w 0xe421c7c34d071d 0xd341314391869a 0xfc61a683f084c7 0x5f21b4c36902f9) (w 0xfac0be43ed87da 0x1cf6573817c87d7 0x3c23b0cc0702f9 0x2f240be40f1869a)) (q (w 0x1ec6602817c8ee7 0x5f23eecc2902f9 0x309c0be47f195ca 0x20265ac817c9007) (w 0x5f240acbeb02f9 0x304c0be4823964e 0x211e612817c9057 0x5f242fcc8b02f9)))) (q (q (q (w 0xfd40be486d916e 0x21ce67a817c87eb 0x5f243aca4702f9 0x331c0be487d94b2) (w 0x221658b817c9103 0x5f2444cab702f9 0x38540be4893924e 0x226e6f3817c912b)) (q (w 0x5f207ac0f502f9 0x1b7c0be44c18982 0x22961a68ea08dbf 0x5f245ac34d1c55) (w 0x383c0be48b79aca 0x232e741817c9173 0x5f2265c4cb02f9 0x358c0be48d19b7a))) (q (q (w 0x236e647817c91b3 0x5f2471ca8902f9 0x2a9c0be48e99b3a 0x1d0e3a1817c91d7) (w 0x5f2410c82102f9 0x2f140be490f9f1e 0x249e744817c9227 0x5f2426c84d02f9)) (q (w 0x240c0be49299f8e 0x24b65da817c9207 0x5f2497caa902f9 0x3dec0be49339b86) (w 0x24e61a68f60926f 0x5f249dcf6f02f9 0x23fc0be493f9f12 0x250e82a817c91ff)))))) (q (q (q (q (q (w 0x38424a3ca4b02f9 0x8fc0be494d869a 0x254e1a690a6847f 0x233a4abcf5d02f9) (w 0xd3425748cf869a 0x262e89a817c895f 0x5f24ccc34d2035 0x2aac0be49b39ae6)) (q (w 0x27161a690e2936f 0x5f24ecd19b02f9 0x3a2c0be49dda332 0x1a8e351817c93cf) (w 0x5f24fcc34d234d 0xd348a54a13a33a 0x28a68da817c9433 0x5f2517d06502f9))) (q (q (w 0x47d40be4a47a3c6 0x29466a9817c9497 0x5f2123c34d048d 0xd346684a53a35a) (w 0x2996726817c94b3 0x5f2534d0dd02f9 0x2f2c0be4a89a362 0xd361a69104954f)) (q (w 0x5f2554cdc102f9 0x47c0be42d585aa 0xbde17b817c823f 0x5f2555cc9f02f9) (w 0x842b7417d9706 0x274402089c8956f 0x2b2e309912c957f 0x2b4e21c8d931535)))) (q (q (q (w 0x2b6e1448ba30941 0x2b8e2e485db03a1 0x25aa0d9cd330365 0x275e02089d70d9a) (w 0x197435a84e10c3d 0x2ff42d88bd689c3 0x5143a74ae5821a 0x1a0c8088eda95cf)) (q (w 0xe7c1664aeb97b6 0x12ec0fc81ab094e 0x2f6c39081950a16 0xabc8d28aeb13fa) (w 0x3b4a0fccfd5140e 0x1bb48b642cd9d5a 0x1b0a0fcca9d03f2 0x320a253c6e9068a))) (q (q (w 0x14ac87b4a9d960e 0xd141eb83708a57 0x6be2cd81ae87af 0x376c2958ed71a65) (w 0x3fbc3084aeb8c1e 0x18466cc8fbb1742 0x236c4ee86bd1435 0x26cc25584b500aa)) (q (w 0x39471a870893bb 0x299c2ab8f0d18d2 0x2bf667289c08e13 0x136e23f8e7109b5) (w 0x281c5378b6b0e19 0x37ea386c41b124a 0x2c5e23f85870d7a 0x81e17b82070ec1))))) (q (q (q (q (w 0xbde32a8f151811 0x420a32ac5b5037d 0x155c6514b1b9be6 0x133434681d09647) (w 0x541288a42899b 0x94671385cd0b82 0x286c256839f2379 0x14ac682855708c6)) (q (w 0x17342e082af03a2 0x13344d382511c4e 0x94671385c10b9a 0x13362e185d31a09) (w 0x1c6a521c213170d 0x2d2217c713085e 0x8b41ee8efb13b2 0x255c01f88470446))) (q (q (w 0x984474808f08ce 0x8b448f403f86fa 0x23a63738712816b 0x3752593c6cd1391) (w 0x41046204b438cb6 0x2d3636489609693 0x29625acc041131e 0x35840ef4a598082)) (q (w 0x2dde15883e316bb 0x297a122c2451ea5 0x365252fd13709c6 0x2bbe577858f02c6) (w 0x12f25c1c45f2219 0x20da5c3c1250232 0xd405947d98fb2 0x1cb4195843a806b)))) (q (q (q (w 0xcae86984b48167 0x387a5d1c9d713bd 0x90c57d4bad863e 0x2ef61e08b66976b) (w 0xdb25e2c4531efd 0x2e8a5e4c3ed024e 0xd1c1b64bcb9d7a 0x9046d887c897af)) (q (w 0xf344bc47c99c62 0x28341f94beb917a 0x2ffe1868fa097db 0x1dc2602c3cd0e91) (w 0x14141b047718b52 0x118c30b84b109ca 0x9046d885590d7a 0x25da3e4c7c91c62))) (q (q (w 0x32740e84c078d9a 0x118c8f085cd1d32 0x38c44038083100a 0x2a52604c7c921e6) (w 0x395c0f58c1382ca 0x38c44038c218106 0x309623187c921e6 0x23c460285f11505)) (q (w 0x2a0e4f488d3140e 0x2584613c6cd130d 0x34cc541838b009a 0x2e8c07b81850406) (w 0x2c443a08d32809b 0x7442cd804d0db6 0x17402c84650aa2 0x168c50d87b10a0a)))))))) (q (q (q (q (q (q (q (w 0x302460980831cae 0x17148798e31100e 0x138c2898c2508c6 0x20c25887c9100a) (w 0x1f248798e31100e 0x201c04184b508c6 0x1f2487984631c62 0x12ac041844c809b)) (q (w 0x2644a64059896a 0x90422684510962 0x43cc23187b11c62 0x34fc02641858f92) (w 0xe2c6438ba28717 0x20c72b84b10902 0x118c6108463030a 0x179c04c8938830b))) (q (q (w 0x113426484510962 0x1642718543030a 0x171440290f3009a 0x90471887c90f62) (w 0x196c8d0404d88c6 0x228a02cc5e720d2 0x61646489e115f2 0xe2e35086a70e25)) (q (w 0x234c4bb83cd2215 0xa6436d88af140e 0x1341c587570486 0x184c0f58ba300c6) (w 0x254c074858d0d86 0x286c01781390136 0x1642ac85c70b32 0x138c2a185470a5a)))) (q (q (q (w 0x13423184b10956 0x286c11d8dde81d3 0x179c11dc5590b32 0x42bc248907b2386) (w 0x154636288cc8717 0x2be42ccc6c5114d 0x426402c459b809a 0x17164d384631522)) (q (w 0x11fc2a8859b23de 0x372c0f545518bf2 0x1b1c2a881850cb6 0x616074804d08c6) (w 0x3a22a8c5cf2371 0xe2e0c285510716 0x7aa2a8c73f176d 0x478423189db1e96))) (q (q (w 0x286c017809a83d7 0x154430782470462 0x21742a1804d08c6 0x1b1c0f545518e7e) (w 0x286a0f5c38b0b9a 0x118c048802f048e 0xe2e36289e2848f 0x6140f5825108fe)) (q (w 0x3ac469418581d2 0x1a9c36a88af140e 0xe425a861f0ca2 0x3ab40268463005e) (w 0x17147568241230a 0x1242075c18504a2 0x3e020f5c4bb2386 0x1d7c35788670ca2))))) (q (q (q (q (w 0x263c1318b2b052e 0x42bc28585511dc6 0x3fa424884a9048e 0x3ac07485a308c6) (w 0x90c469804d115e 0x1622cdc185140e 0x166c23d91bb0476 0x3ac0c280e903d6)) (q (w 0x3ac0c289df2082 0x19441848bba83d7 0x15444c7872b0d66 0x281c25490af0a16) (w 0x3d6430f8fe90922 0x3a423181eb20f6 0x1aaa0c2c0eb030a 0x3914857865b0e62))) (q (q (w 0x3fa424884a90a16 0x3a407581850082 0x21742f340e988c6 0xd3435e80851706) (w 0x28644fc8a1b1bee 0x13423180e9000a 0x156c838813881d3 0x3a42bb857f0d7a)) (q (w 0x42074c04d08c6 0x113c5c180851caa 0x398435e8559116a 0x118c12085771e82) (w 0x14b486340eb81d2 0x156c1b088b5089e 0x453a0c2c4630482 0x26b20f5c0110a5a)))) (q (q (q (w 0xa3c36e862f1d8e 0x1a84353809b0532 0x12ac59c86170a8e 0x48422684510962) (w 0x13412081851436 0x3ac2ed85c903d6 0xcaa04dc46301d2 0x3ac2e4809b048e)) (q (w 0x130a04dc46301d2 0x1af41b081eb11fe 0x4d45818a1b0b3e 0x118c04d89b30482) (w 0x15dc2a1805881d3 0x12f4261844f0956 0x26c4d98241089a 0x433a02cc0e908c6))) (q (q (w 0x21d2074c1eb0a72 0x162075c8ff0d7a 0x26c075846301d2 0x132471a8ed480b3) (w 0x26c4d9824101d6 0x3a602c855908c6 0x225a0c2c6c512dd 0x187a0f5c8a70d9a)) (q (w 0x1b5436d86a706ce 0x3ac26490cf01d2 0x156450d89b30482 0x166231809b00b2) (w 0x26e240839f0961 0x3a62ad855906c1 0x1adc3738b8313c9 0x8ee36689e281d7)))))) (q (q (q (q (q (w 0x4142123c6c712d5 0x160c4178473178e 0x34344f9428f8bfe 0xa3a14cc26504da) (w 0x433c4d6428f829a 0xd360908e688657 0xb32147c5f1051d 0x22c03f88070242)) (q (w 0xa3c4ef42cd80b2 0x22bc23181211d5a 0x17444f485a3009a 0x5346858de4851f) (w 0x1344578ead13be 0xd862e889e90b46 0x3dc09983491579 0x17444f4828f06c2))) (q (q (w 0x22bc02c8a030b46 0xa3e4438063009a 0xcaa1b3c52720d9 0xa3c8bd84630266) (w 0xd459c432b859a 0xcac2be8a39163a 0xb34231828f22f6 0xd647884c50976)) (q (w 0xa3e23183610afd 0x26c195c36713bd 0xa3c07b8133135a 0xd429589e9069a) (w 0x164501846311e2 0x221c031804d115e 0x15da01ac4c5059a 0x118c10188b5038e)))) (q (q (q (w 0x3240288133026a 0x4cc55e89ad0502 0x3fc201ac0350242 0x15fc50d809b8bba) (w 0x16423184bb006a 0x2144cc8382806b 0xc427889ad03be 0x15f40748b390c2e)) (q (w 0x2b8c8bd84631b72 0x2ce2064c059006a 0x1642318b7d095e 0x4cc4d6808500aa) (w 0x16401a8ae322f6 0x2d4a074c0c9026a 0x4d423180e91272 0x32409989ad010a))) (q (q (w 0x16401a8ae322f6 0x32435e88048193 0xd602c803515c6 0x177450383c11539) (w 0x29142bb80f7157a 0x118c35e834d1436 0x3264c780591406 0x118c2ed85dd16a5)) (q (w 0x3b52064c0c900b2 0x26a064c0c91c4e 0x4d42bf8a1b1606 0x26e02c84630192) (w 0x277c0a685f11aad 0x18c02688af1d5a 0x164501852711e2 0x8ac4f48227110e))))) (q (q (q (q (w 0x32604d80350422 0x3dc0e78e270655 0x27a447888870192 0xd41158211044e) (w 0x22bc02c8a030136 0x245434e4035809a 0x32657c8a068137 0x277c2c6847920fa)) (q (w 0x22bc23189b301ca 0x389c01a88d3009a 0x3967e089df1d5a 0xbc072839f100d) (w 0x1647e089df1d5a 0xbc09c89dc81cb 0xd402684630482 0x27a402c91e10a56))) (q (q (w 0x16402681f901ca 0xbc2074c0e513d2 0x134457810500c6 0x156c71f8a07079a) (w 0x3a44d9803511a6 0xd607289e908c6 0x1747f18d1313bd 0x22dc091880680bb)) (q (w 0x3b44072c0591d5a 0x39202ec97700ba 0x1747f189df152a 0x27a41288ed480bb) (w 0x4860df814681d3 0x17402680c9115d 0x184c64340c981d2 0x277c02c846316a6)))) (q (q (q (w 0x234c57185db1646 0x482064c0590192 0x86c8df88d3079a 0x4864fd88af1356) (w 0x1d0472e86851901 0x29ec7fd88870242 0x23c47bc86ef10ca 0x280c2fc8a2d0be2)) (q (w 0x84449a4121940e 0x17e47bc8ceb1d9e 0x5b403290748273 0x1960a685f1143a) (w 0x1d8c032813911e1 0x47146dc89410d72 0x45ec40380190266 0x4842dc85a711a6))) (q (q (w 0x139432884730906 0x90c16c887f09e2 0x184c83d8b530c2e 0x27ec4d584630482) (w 0x281c02c8a03006a 0x32471389df00ba 0x321c02688af01d2 0x1960648e2713be)) (q (w 0x389c83e84790961 0xd6032803508c6 0x4692064c52f03a1 0x382201ac065006a) (w 0x1143a940e98e56 0xfa412d83708243 0x51e12e83708273 0x53646580a51a05))))))) (q (q (q (q (q (w 0xf0421282c31b1d 0x6fe0b48e4e82db 0x11220e7c1411a2d 0x14ac30341f9893e) (w 0x96e2de91708483 0x38ea147c10d207d 0x77a161c8590ebe 0x3f32166c0a50262)) (q (w 0x69c57042f18a42 0x13dc46e432b8aba 0x32e428d8dd91e72 0x41221a6c5b105b6) (w 0xbec3184361821a 0x181c29b85f486cf 0x1be2224c6b90b0e 0x794766447b8082))) (q (q (w 0x1246644817883cb 0x404a254ca731751 0x12ae2f28b8f09d2 0x2dc2257c3f71989) (w 0x15a42b684d10216 0x13dc1e0864a897b 0x13465f883708993 0x2b1c278c68107dd)) (q (w 0xdc229bc5390cc2 0x365c03b453981ee 0x1d1c60187651e7e 0x126c022810119fe) (w 0x148464889950b5e 0x16f40839004808b 0x43a412040779692 0x190c2ce42418e42)))) (q (q (q (w 0x1546003868e8a8f 0x15b22acc38706e9 0x246c84d455b987a 0x426a2bbc7370082) (w 0x1cdc3668577124a 0x3c45c245778d92 0x21840208f6a8afb 0x160e3678bca8aff)) (q (w 0x166e1bd825506e5 0x16760b28a951381 0xdd4044807d1359 0xc2418d80d50b8b) (w 0x4ce09986268b9b 0x179e26284bf0a9d 0x460a2f8d1dd0b19 0x4822face8f231e))) (q (q (w 0x76251849b003a 0x22ba090c64f1e59 0x189e02084a3a172 0x291a325c6c9115d) (w 0x1d12347cd9317ea 0x1a3a350c145029e 0x35744b4468f8e7a 0x1aae1c38ad88d4f)) (q (w 0x391c02091cf140d 0x468a36ec2590c26 0x23fc35147318d92 0x184c723907f0012) (w 0x10439846a384b2 0x9643098e4720fe 0x1b244c747318d46 0x96404686ab0082))))) (q (q (q (q (w 0x15a45e288868e6f 0x218c4128a8b1d76 0x33744e086f30d26 0x1b2455f86cf1746) (w 0x1cc409287370782 0x184c83f86210082 0x1a8c36e8259011a 0x15a45e288768e63)) (q (w 0x218c4b38a8b1d76 0x209407b86f319ba 0x1a4c5ec88bd1daa 0x25844b483c10eba) (w 0x41fc30980410e62 0x1b7412c808d0d56 0x16c455f46a38d46 0x1b763108041140e))) (q (q (w 0x1aac87e8bb11f61 0x96400483870446 0x1a9a398c125011a 0x1b7683f86dd0d92) (w 0x3edc00483451625 0x96473580330c26 0xdc41ec8b128e6f 0x3ad47db80090e6e)) (q (w 0xcc83f8613204e 0x25a239bc2591cd6 0x407c55f473d94ae 0xf6c39e86c90e8b) (w 0x2431080411626 0xcc3098fb720fe 0xf6e12c86dd1cd6 0x1b2431080410e89)))) (q (q (q (w 0x45343b381d08e8b 0x1d143abc1dd034e 0x409c75a8b7f1c8e 0x3edc589803720fe) (w 0x39ac01986130012 0x1b741ed85a304b2 0x1d143ab873c8e8b 0x3edc2d180091626)) (q (w 0x409c75a8b7f1c8e 0xdc019907f0c26 0xf6c36e82591cd6 0xf6e0208ed4806f) (w 0xe9c57086ff1349 0x2cb45c2855d01e2 0x18641ed86130ece 0x2473580331626))) (w 0xe9e3098fb704b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555024665588318212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,8296317647994327530687072294838290),(19,11364509433485181943848),(26,136353737678968),(27,1040424431581405277),(31,7416460396481894981684),(32,2040039),(34,144821476771705099419698638410232651765491291969936007556690518020),(35,119996218102232281298157586),(38,14295834777),(43,113260906021007),(44,16174981321),(45,8523377657286786998407),(46,1117009819066105908),(48,59847953106111429574983815),(50,1135043459835043960),(53,1261037035473543173),(59,391859900516638745),(60,178283314408939000453610389508),(74,1261038134314082312),(77,500916249433725888358710319855722331242540),(81,5517478972235631742642921981149188),(87,8855477605102880235652),(88,1080987620459790493),(89,8892199942722308997295),(90,8892199927326797078580),(93,5131989433544352968066905574359180),(100,8855419055012008501393),(101,510088726582195969156782882950),(103,702645110458204181),(104,990879339733262483),(108,46525048839010822730986271454626201604),(114,968391031362994228),(116,132506252337342),(117,9261351015671519584352),(119,9445746396615486472337),(120,12013756469),(121,1153058959668330695),(122,968358592548855860),(124,168797668150216573936684183442075429158916),(127,58033051464416524497231897),(129,53171269930242354252782666467992838150),(135,1639371844329447468),(138,132506654720168),(141,84122639949876),(143,48967399368654730912997428),(144,7646938890386227757175569608474672),(145,117107988783156),(147,86321931657268),(149,84122639835188),(151,117108257234996),(152,86321663090740),(153,968391031698727045),(154,117108525670452),(155,117107988668468),(156,6567820099297731452980),(158,7822104116319625445429),(159,1139534415212847257),(163,846774598091571252),(166,4888573270623716088259826576039988),(168,7010478906672111853710),(172,111225344864155832655675433),(174,64987621964039613358063668),(182,14020966716623857033261),(184,2213847993370768736264),(190,869295895099056180),(192,136897520140352),(194,15436030006),(202,1139542662556950734),(203,2150128559605231334346751075393563),(209,34156213174242234870497328),(210,1126020867819806867),(212,9224362949183750496415),(213,140754468741339),(215,995397782834741403),(216,116010960257179),(217,77380107928421827247038610),(219,14228070484),(223,968389382498410631),(224,1481734860644581396),(228,235299515310100),(229,544992731194376212),(231,118211795795991),(232,131956026753228),(233,124259109470341),(236,626464157218677831915835392145),(241,933471777132081942896702595080),(242,20771479608895619210494630798643372052),(243,2150158270771006118226982751887364),(245,15436283928),(251,262466260059102798556430442500),(252,77380587588821335980810450),(256,477898356109135971996419629198),(259,401140935628019559487767715892),(270,1013430875927601297),(282,15089819494550180372486),(283,7121204408760111628421),(284,1040449724912705683),(285,126458870366263),(286,140754468790479),(287,959372834441994292),(288,1139542662221365449),(290,89464532510094128935411720),(291,14362288182),(293,1315075283132653572),(294,1315079681447600132),(295,95119098552372),(296,123709488275657),(298,92919806599220),(299,11342749748),(301,1711436583582310429),(302,11611185204),(304,11074052148),(305,774711505958502453),(309,2150098843603716459575852614696964),(312,136901614182452),(313,10847144912193109417990),(317,1013429776416292997),(318,14429708435),(319,126455515504777),(321,569512871704852527901645709457),(326,139104932823202),(327,10330559527381406785553),(329,563000534513197081),(330,37782510914157411832086548),(332,9150670494044522881063),(340,762591013874160361819242381318),(341,1436706559140151340),(343,163),(345,16644882552),(347,869298643609600052),(348,102266259734690),(350,11807303351597028188180),(351,1265580220942393389),(353,13909408028264029921305),(358,66497856775238581174181940),(360,4612122911576070422557),(362,72543482146125339279171636),(365,2535581006945450569919611258986521),(366,983009018693486863787871092757),(367,76168082704488503928430646),(370,13577312602188096593959),(372,10551960975468025602070),(375,20771337609743357579739415999789916185),(376,106390084321065885277790281),(377,9261337508718981775522),(378,860284847150874779),(379,2535581007852476854415173825634308),(382,113260906135695),(383,14352044306644888641580),(384,14429773959),(386,131402243891334),(391,1441187618040832017),(394,14610330271413866733609),(400,152458630924802334858062705820768063848457),(405,9335043413626007806109),(406,1085469776657268881),(412,34155733486838724384227369),(418,12550823988),(419,12013690932),(420,34155733486817281222803473),(421,279802257308586338092723707929),(422,284381915163622120417098165590774022756588177945190425),(424,27807507699135889570693132),(429,1265573624208392265),(430,103916265431092),(431,8855337954478413062225),(432,12544848943885073162265),(433,98417364869172),(434,562996687027806233),(435,8781690634857772212399),(436,103914923008052),(437,846777896962129972),(438,846777896961998900),(439,828760198978109492),(440,846774597487591476),(441,846777896022474804),(442,1376296),(445,106115288604724),(446,106115288473652),(447,1139542661952815261),(448,101716168220724),(449,106115556941876),(450,136901614051380),(453,126458870571104),(455,864792844556238901),(456,1116998273120665653),(457,1116994423688986677),(462,77380144848943670346965168),(463,14429528199),(464,140754200428763),(467,1139537710660231221),(468,8301958157964865118341),(469,1639378441399271468),(470,15973441691),(477,1711436584052023325),(484,11363433064927097757716),(488,106115557187636),(489,869298643609600157),(490,9334921797191528104096),(491,842263300809064500),(492,139100906020916),(494,106115557072948),(495,851249055560073296),(496,139101174472756),(498,1139543209829441698),(500,103915459944500),(501,139100905906228),(502,139100905775156),(503,1139514621251829917),(504,9298023808194401632309),(505,1441187618913329169),(506,623994624664841919512041390132),(516,32038858770779428822024222),(517,206716306792489),(518,106115691282594),(519,869299742987010207),(535,137454926962849),(546,67),(547,292768064599400468),(548,633901168695811223512527069384),(549,887298196832829572),(550,896305396087570564),(551,950348591616016516),(552,124804368744580),(554,262470492295739760873408970758),(556,4132561604457372418052),(557,1459212463857246212),(558,1040455772227010695),(560,923348437818286213),(562,1139542661952872654),(565,3394583755666615509017),(568,954875284611965060),(571,12027736550504854511622),(573,136903896260808),(580,633901773527682931149954883746),(582,11363577191111498047513),(583,1035941177416278150),(584,202861573210120),(586,732891938021799531370334461990),(591,1153060607257886927),(593,16644243480),(594,1017926779175133331),(595,124258908332084),(596,1878051627853062169),(597,5111721884058794651221616871342228),(599,16980516927),(604,15053020595190753755202),(606,6896281736338511092680586571612185),(608,828760198508224564),(609,932334193106534532),(611,562996686692261908),(612,7708107968795214563182757821292597),(613,8265100717856723771444),(614,76472860120872193237770402),(616,841856052795360005665344487476),(621,72544072541028086879649945),(624,1153054009516753060),(630,127008022716548),(632,5192923331761462150471320662720669),(636,13577312604388730724400),(637,2150158271677700482952799449350159),(641,139101979771037),(646,126457260597391),(653,1585320400853246025),(654,940933566386292390880713711624),(660,2271892346101135253292025345753104),(661,1080987620258488521),(665,14429659283),(667,633901773896662843122055921821),(668,846774597486805013),(674,118210788794515),(675,89464975092337560468635655),(676,1085491220019650705),(680,86871620378757),(681,1080987069898621072),(682,7932969247588931018900),(684,106115288473640),(685,227806659595640129534912806932),(688,132507057528994),(689,2398355985748044677140),(696,3394583752918306299933),(697,3449113),(698,940911810001746959790855135324),(699,139103321989175),(702,9335070435223771766837),(703,981897982155620454),(705,1753143),(706,968380033428332691),(715,990910129816969349),(716,126454038732824),(717,7121289982100498325556),(718,9150553418601522462792),(719,120410818715796),(726,1071983719337214118),(733,1711436585461522509),(735,2515281262251981731506388558430236),(738,9150242665829321605160),(742,41209313416391296599083807866649845809),(748,10330505473188882989061),(754,1135030266232471708),(755,1080984321119551632),(756,544992736026787920),(759,479164098140114835557433659434000065962004),(760,557138912068595385286016606358),(762,479138343962291097193928092543165833510943),(763,262472003637517751443241058334),(776,77380403053817254934454392),(778,968387732828315801),(782,1085491768769151140),(786,16711688345),(787,15503392792),(793,111225640025578959729721392),(804,9298240001317346287749),(805,136349642842136),(806,1878047777884643353),(807,138000387637410),(809,5866753748655930482821),(810,563012082338471996),(811,1639371844329504812),(812,1648378493358686254),(817,1139543212379611298),(823,1135039063399170220),(827,118210990170247),(829,1013428127953821748),(830,5192923329041194566371423450169506),(832,9445858998153123594415),(836,123708951240879),(837,1080995317645164718),(839,8523265049701500649524),(841,15385147560759206092853),(844,37782510914143668339417108),(847,37782068057164716215312404),(848,14351864157159685283844),(849,72846303788735920180306012),(850,139104395993293),(851,1135023660840230966),(852,99136086640987943144570948),(853,8892199931175826038920),(856,983009018693486863787871059973),(869,1884247),(876,1589821251701121029),(879,140754199715892),(881,120410818732189),(882,9335137979321101549730),(888,16644735060),(891,563009332753899549),(892,126458535796936),(893,563003286044237884),(899,139101174489250),(900,1139534415213011106),(902,74962108719762272894812280),(903,1013428127551463577),(914,4612068857383009550348),(920,623991603383351083463552999557),(923,1139537710660231220),(925,828757449729155124),(926,954848889419833398),(929,869287647687802932),(931,1769950938648330244),(932,229252201357332),(933,1153054011731583152),(934,1751958533056086060),(935,1823994134176776196),(936,270245116378267668),(937,1842008532686258180),(938,34154847844943360432480276),(940,64987510905215622763061273),(941,39881383643390443131807643919503704200),(942,68725181423645),(943,3547445),(944,851275997957562420),(947,127008761372879),(948,3350797),(949,3350799),(950,3481873),(951,3547409),(952,2150175606465101724096830399414301),(953,846777894210412596),(954,3350805),(956,212945636025492529259076435972),(959,1017882239625052213),(961,3514649),(962,176478126571600),(965,3318043),(966,3416349),(967,3394471154679204233236),(968,3514653),(969,3547421),(970,3383583),(971,3547423),(972,117277168079803543099482116),(973,3252517),(975,3350821),(976,262474118335261271873208705030),(978,2629913),(979,163283987038288),(980,3481897),(982,3547433),(983,1387177408263856153),(985,2398346971949840908308),(986,14352044320389790793794),(987,1819512527466643500),(988,61147003104704681136526135748672733228),(989,14794766178158820032578),(990,99135754491495030840434713),(991,89464347903039054343880729),(992,2398355979149095649300),(995,2150190453584585897409895756611588),(1000,3547447),(1001,14942340130748496445506),(1002,1787975236655292420),(1003,307041168527758110209454997532),(1004,2990397),(1005,122113314206249757130063927),(1006,968391031027605556),(1007,126456723087424),(1012,3547457),(1013,3252551),(1015,954875284611965093),(1016,9445872477611964604468),(1018,864771401797632064),(1020,12138466566639385706544),(1021,3481929),(1022,89464679944432381115809817),(1024,1134987379439861884),(1025,828760199582089268),(1027,131951194325124),(1028,1139514621251829812),(1029,80273342496822),(1030,1035908187637710950),(1031,127008023134409),(1032,563000536660877341),(1033,229256563884124),(1034,841874185760249485567367749684),(1035,2398355982998929981462),(1037,15973441695),(1038,6789117975588439728263),(1039,1657456611449176112),(1040,5608481308422950846488),(1041,6789203547829985910836),(1045,1022420481855488052),(1046,1008886589873487968),(1049,435607954788799593032101026912852355833881),(1050,7674638256168252850309),(1052,13540387581146570522690),(1053,1589824000480419869),(1055,33551602663459632861003820),(1058,3481969),(1059,1022418281489924148),(1060,1040445326866243729),(1062,1139516819939426356),(1064,563016480854868028),(1065,139104060407996),(1069,16175128711),(1071,968361341596360756),(1072,1117012568181407864),(1076,382841706011557917),(1078,828755250102034484),(1079,725163654659670032),(1080,4612122914324513988633),(1081,8117535783463230349364),(1086,139102986444852),(1087,1017926229218082952),(1088,1139542110049198132),(1090,557131355396702517121950842932),(1092,9445872513899069415476),(1095,1139543211977056432),(1096,106113073643544),(1097,9335137974922450845748),(1098,869298093518127156),(1101,7268863942936511954996),(1102,1153054011731747021),(1106,1135012671898640437),(1109,1153060606586691772),(1113,8302016735000147902669),(1116,990910129816936500),(1117,14430027955),(1121,544992733879058492),(1123,954848891298914397),(1125,72844311508854062303027252),(1127,5111711971772292256281481385705525),(1128,7932928701997742448692),(1131,1391665616876118045),(1132,6789122479187865673780),(1133,7859209280796557885492),(1134,67798335410198960808242130852264820780),(1137,16711688244),(1140,17181819099),(1141,1085471975814823988),(1145,16980295734),(1146,1139534415213011092),(1147,623989487689469876100127727749),(1148,4464621012729456672785),(1149,138554573168781),(1151,124258303909940),(1152,8892371081156141269113),(1153,9445872477611091984436),(1154,1153054010859290831),(1155,900806791725064255),(1156,132506252443855),(1157,911223011752229737491532685329),(1158,1153060609002791125),(1159,127006747729972),(1160,9482513769126442344500),(1161,6420241645857945133108),(1162,37480722203628425615786028),(1164,1711436583582441549),(1166,7342659913237203632263),(1167,8892199927327266906164),(1168,1013416031379800223),(1169,563012082002829357),(1171,9445602253386978426932),(1172,55617007907890002828402740),(1173,1441290984079499312),(1174,9334881253798960111668),(1175,846777895552704564),(1176,16980582641),(1177,1139527816062410804),(1179,1153060603700699188),(1181,1139511871331786804),(1182,1013430876330582176),(1183,633900262296355693400549163060),(1185,139104395477044),(1186,12987070839973862776861),(1187,58336906543590480477749300),(1188,75566387090065758589608086),(1189,9150296695275450998807),(1191,7140101458947501073167453675315225),(1192,11806479192865823432752),(1193,5756068781163868618805),(1194,517287690242321588260938783469957099823164),(1195,7121289979352054923316),(1196,4868332964281059952614886513688712),(1197,127008023060519),(1198,139103724478633),(1199,7933032302931583688857),(1201,14698602646),(1202,77378373727307818400456857),(1209,3579091739246523285552),(1214,7047444454062500708488),(1221,8855504620655411175476),(1225,990910129816969369),(1226,99136086640987943144554504),(1229,72845344589573134576918664),(1230,3579051193653321211912),(1231,1153054009651175600),(1232,31435650392705809278074888),(1233,139104395583647),(1234,17181941950),(1236,89469218532590681822986281),(1238,1116972980930379896),(1240,869296994543485073),(1243,959370087072161844),(1246,13614165527149926465544),(1250,1711473419906539573),(1254,633893309312767021187264168093),(1259,16711860310),(1260,1062973770631782452),(1266,1008926177124515936),(1267,1017926228882333748),(1271,84627943648308485461057558),(1275,1387177409069359124),(1278,16980385982),(1280,186926976696405),(1284,1441187618913443871),(1285,1080990362527146038),(1286,176480005619772),(1287,1783483730447679532),(1288,2892057),(1289,1080950232232017972),(1290,2398355985746165415956),(1291,140754468847806),(1295,3579082728199984422941),(1296,1387155418501259289),(1297,3383607),(1298,1265545583842869270),(1299,3416445),(1300,6936804515419081547828),(1301,194072191795292),(1303,8892402629997194018868),(1304,131401304367238),(1305,17181819091),(1306,1153060609606951132),(1307,9150490359409638965264),(1308,544759509646406076895413289100),(1309,34155733486834874482630676),(1310,139104395894989),(1311,118211594150041),(1312,118211795779732),(1313,9445818456958303461533),(1316,77682670870730423319306313),(1317,138548733771828),(1318,126456656355462),(1319,833231906056503320),(1320,1130504672546816052),(1321,138546787024920),(1322,9150310206077084893214),(1324,38386022452822518765463580648129372213),(1325,292768064666509348),(1326,1531292598487195668),(1327,123708817023129),(1328,833250051756556328),(1329,2072825),(1330,77378373754327766762922036),(1331,14430150806),(1332,959370085729984564),(1333,968384431072067719),(1334,140754267152543),(1335,141295566651456),(1336,1153058959735447742),(1337,3416405),(1338,13023838211936606199833),(1339,833201119059836952),(1340,127008023060646),(1341,3514721),(1342,34154847921514999659569172),(1343,34155733495842075348271145),(1344,2629941),(1346,15167168549),(1347,229251731456020),(1348,7121289984299857125428),(1349,3449173),(1350,235303877705788),(1351,118210788794503),(1353,140754468831420),(1354,118210990096519),(1355,102765778919598051369156633),(1356,64383048216109430539526196),(1357,869296994543542434),(1359,5866771765253798805646),(1360,61151627840759840220177423281523654704),(1361,1153060609002799292),(1362,262470492037476332793191841836),(1363,9187347846799801081908),(1364,132506654711860),(1365,990909030104014900),(1366,8855405513423243591812),(1367,7933005284632488460420),(1368,120960709206164),(1369,1013416029701980302),(1370,14647012062339038109700),(1371,1531270603892400133),(1372,175934678769712),(1373,5866771764703707332743),(1375,116556286443604),(1376,833250047327371304),(1377,112713432350856),(1378,3416373),(1379,9445872508949925167261),(1380,123314603042287727034376258),(1381,127007083233413),(1382,187473242849360),(1383,959379434061930643),(1384,1265580220472336404),(1385,477902286077393007962693566516),(1386,3514709),(1387,16980582584),(1389,446499651663900788226638423720145010892808),(1390,207262304403504),(1391,3088725),(1392,1139531666702352538),(1393,1080985420899664029),(1394,93095626601651048609652761),(1395,122406174453910658544091140),(1396,72845455265533977341075592),(1397,1153045214095024288),(1398,9334921797191058301081),(1399,68312352557032067629801625),(1400,623994323171112632275012427829),(1401,15503769766),(1402,12581147876616525348872),(1403,563000534983155732),(1404,563003283292266521),(1405,4612100382582011887636),(1406,84633957858870501090467860),(1407,1261037034399662085),(1408,14698602694),(1409,959379434061930644),(1410,3449161),(1411,176475643224084),(1412,2398346975800010727444),(1413,29233155004771096251301176074476658078233057705990),(1414,1878125300434313308),(1415,7933032301282316247190),(1418,118211795386501),(1419,127008023109833),(1420,15973703870),(1421,614084758264845706201608011896),(1423,8855455092055700259016),(1424,828754151395762311),(1425,118211795869897),(1426,1261030437598470149),(1427,126458064961591),(1428,123314344747336099095494722),(1430,119860593467525),(1431,563000535318773820),(1432,6789122481387425824901),(1433,257513593465923043311625748505),(1434,127007083225174),(1435,80273342496889),(1437,77380144655275689210273949),(1438,138555176222816),(1439,66498779337604652276875317),(1440,4462657532085520261415322724122737),(1441,1139543211977121980),(1442,31435650392705809278091272),(1443,1441220604597764125),(1444,1015895),(1445,900803498021822473),(1446,12885893184),(1447,15167496261),(1448,262470492258846274375257702404),(1450,1585320401323122719),(1451,16711688361),(1452,15503720512),(1453,99135754491495030840303621),(1454,465521675725584822268471689356),(1455,208923115102268),(1456,1153054010859184288),(1457,229256563753020),(1458,194072191664188),(1459,563003285909930044),(1460,17281931519695260432695030251784413201),(1461,1139537712271302818),(1462,14021056844145768497237),(1463,228704928890960),(1464,32039854985043498058162180),(1465,1040449725517127830),(1466,1711436584387780685),(1467,477897147109524877472645136524),(1468,7121271967703062683781),(1469,1139531116677685405),(1470,139103389196489),(1471,139103389196452),(1472,1139534964633067667),(1473,132506319429833),(1475,7563894739682481840262),(1476,95668787273862),(1477,532377689667675874589113917465),(1478,106115691282553),(1479,116561655931021),(1480,229254349103124),(1481,1531348129126514773),(1482,34155733486834876093546556),(1483,3579091739246523301948),(1484,10330505474288394600455),(1485,563009333223923780),(1486,563009333223923732),(1487,9445602264932790042685),(1488,1153045214363123869),(1489,14362280022),(1490,69823768085953089964859545),(1491,292768064666509332),(1493,1585329197751697481),(1494,279807698175895001061485166609),(1495,1153054011731607725),(1497,563000535318757424),(1498,6087988544859135189012),(1500,414377896640167956),(1502,4612122918174146961461),(1503,3514697),(1504,2292169806059954773563903186337800),(1505,279803768023161519357078847496),(1507,3547417),(1508,9334881261495541506100),(1509,1753174),(1510,153941761531912),(1511,1035937873579024425),(1512,8338666980381257539604),(1513,4612100396326712680473),(1514,1787965337157812228),(1515,846777894948724788),(1516,563000535318700052),(1517,16980492513),(1518,227806659853984634505198206984),(1519,124257968619629),(1520,208923115102300),(1521,842261101920100502),(1522,1261030437330010129),(1523,1153060609606951100),(1524,1017933926738911410),(1525,1134992872098414645),(1526,4612100385331260760081),(1527,175933739245630),(1529,127008760733831),(1531,99136086609449551411879944),(1532,99136086609449551411879961),(1533,36557684857128993526488914619855372424),(1534,1387155418031357977),(1535,111225344837137533896089641),(1536,194069977014292),(1537,14610298737421724516418),(1538,1878069767647240212),(1539,16643981415),(1541,202866405638224),(1542,34156139369260889183748144),(1543,141303955292272),(1544,12101532537847171063878),(1546,124258572673188),(1547,99139185693982980500168729),(1548,8117414155484079988869),(1549,3579051200253008257044),(1550,562979092425809928),(1551,12101573059248096878609),(1553,7379400274594278998037),(1555,126456722620471),(1557,34155733401264832295149588),(1558,900799097895395409),(1560,1139548159443697837),(1561,154485746286640),(1563,3579082725447514095624),(1564,139103388934308),(1565,186930197864468),(1567,7010483411371720622227),(1569,16913186940),(1571,31433842382078812268707848),(1572,9335137995815655211208),(1574,680094126972280852),(1575,154487558414356),(1576,5030552625516973389041000359534712),(1577,1261038134985170951),(1579,16778772591),(1581,1080969473349263401),(1582,72846082459336082153635976),(1583,8855121781692070961176),(1584,8781582534722819711121),(1585,1085494516742758562),(1586,954848893111279751),(1587,8855337958878606925848),(1589,1072087508416986776079123554312),(1590,1139543209829343394),(1591,562996686222499865),(1593,6004187514353126643102416340590630),(1594,1134992872366907446),(1595,1153054008510087330),(1596,1080973869852729385),(1598,138004548583588),(1599,16980517052),(1601,1441214007528095785),(1602,1013422629590401181),(1606,869296994542600208),(1608,1531277205727518788),(1609,106115690315806),(1610,1585320401255964703),(1611,1261054626988498963),(1612,3394583745769534332948),(1613,16980123807),(1616,120410953269398),(1617,118211594543305),(1619,539799287967762446625228865678),(1620,14428987415),(1621,62871559003799854209179781),(1622,9445746396615688069273),(1623,9445602263833278406813),(1624,6383334645262242160775),(1625,1585329197751697485),(1626,119996218156275477900419097),(1627,1261048030589820950),(1628,1585335794821406800),(1629,89464311009554755215458329),(1630,9150553421901131186296),(1631,1531292599292960835),(1632,139104060186812),(1633,16980517102),(1634,16980517054),(1636,1396146124343336982),(1637,208915598762076),(1638,1711436584052072507),(1639,1261054627659587589),(1641,1085494517749522608),(1642,141295566585920),(1643,544992731194359816),(1644,132506654875838),(1645,130857387614409),(1646,1085494518957662409),(1647,990910129817288852),(1648,99139259480959275338375193),(1651,1441220604597854239),(1653,76171551124778208997146814),(1654,990910129816248341),(1655,1040449725718405270),(1656,279805883348067319445595521032),(1657,13909313449923613081608),(1659,544992733879042096),(1660,9445818445962918887597),(1661,76170591758968490734878868),(1662,139104395993295),(1663,14647097636781151133702),(1664,1531292598890307652),(1665,72845418376549429549342860),(1666,8043748802220925706402),(1667,462804790350056340991316879557594156417028),(1668,1085473623941308573),(1670,16175128742),(1671,122113314174702019548758057),(1672,15973769406),(1673,14430150854),(1674,118211795820679),(1675,118211795796118),(1676,34155991763780352061521928),(1677,34155733486834873408847880),(1678,9335169515514481582200),(1679,76473265944715673285705885),(1680,132504104566946),(1681,31435023117832309941911560),(1683,127008023158985),(1684,614066016483056349791312355348),(1685,9150670547930928717944),(1686,968389379210018962),(1688,229256563695693),(1689,140753596367067),(1690,1153054007302045855),(1691,4612068860133533540381),(1692,563003284097843229),(1693,2287643984011888607240),(1694,2398324448454548594696),(1695,2040049),(1696,37780961243513094387474440),(1697,139104932954300),(1698,31433842382079911780335624),(1699,18777455051249496808386898365258080264),(1700,1387177410411536413),(1701,1585335794821480533),(1702,1585335794821480477),(1703,42540367064263657467487037007441707162),(1704,1139516819536814132),(1706,118211593429015),(1708,3579091732646768836616),(1709,1040449724711485590),(1711,1040449725516685447),(1716,127008023060630),(1717,1085478024403624071),(1720,31132238211059700178690070),(1722,257522660409570156879196528648),(1723,1153058959668330702),(1724,1153060608935772366),(1725,1040449722295435396),(1726,62870636662092569238446220),(1727,1153054009718333616),(1728,53198639737299335484866695),(1730,186931204554819),(1731,14430126151),(1732,1585320400517718047),(1733,11437274089914821238809),(1736,1076486768202145926),(1741,64985666478546918411731078),(1743,1035942826683719814),(1744,13154680941),(1745,544997683829129289),(1746,139102516682909),(1747,1878069769794920477),(1748,4612122919273994035229),(1749,139104194404542),(1750,6789122479188067098757),(1751,81304430810679363213336642),(1752,7785431311701242953865),(1753,1116972980930379879),(1754,828749752879423623),(1755,34156213156237184021954608),(1757,828750302635262087),(1759,62870636653085369849487496),(1762,1013431426018943109),(1763,15839584420),(1764,55616491367525793297211525),(1767,120960709206212),(1768,477902286077402023408285507729),(1769,10478448742390829391892),(1771,9445818463006959935664),(1772,14020966716625669070893),(1774,1531276106215890964),(1775,137454457340082),(1776,1135024217307185224),(1777,120960574963845),(1780,1441187618577842207),(1781,12544222866020157857817),(1782,140753663148207),(1783,1153017722612998294),(1784,1153054010859290825),(1785,990909029500035205),(1786,544997683828957251),(1789,127008761307337),(1790,1085494518890553545),(1791,140754267545831),(1792,8486470663288825380998),(1793,118211795476633),(1794,68009641239055924328562821),(1795,4464440867097980248089),(1797,936859236700323973),(1798,1387155418836803613),(1803,1387144422915022873),(1804,76473782525628771802038429),(1805,123709018349728),(1806,1950120765420961833),(1807,279807698175895001061485166640),(1808,4464621029776719315017),(1809,140752992198846),(1810,117112082899092),(1811,120960709206217),(1812,127008023134415),(1814,1441187619047546897),(1815,1013430876397641885),(1817,1697903792319922201),(1818,14430126215),(1819,118211392823431),(1820,14430150791),(1821,11363757346092111798297),(1822,16980517084),(1824,1441214007528095761),(1825,968389381894430855),(1826,16712081633),(1827,139104396001444),(1828,959382183176544389),(1829,1261048029516054545),(1832,1139528917520195737),(1836,127007083274375),(1837,16846086279),(1838,9150666055327424184510),(1839,1531347583196438595),(1842,102764598314480282393870421),(1846,120960977617050),(1849,1013424279126270109),(1850,14698602631),(1851,111225344864159680946372625),(1852,111225344864159680946511889),(1853,1135039063399170237),(1854,132506655056073),(1855,111225344864159681416273961),(1856,1441220604597878837),(1859,8892371076208741654664),(1864,1878069770600489028),(1865,206716307120201),(1867,14942245541958624911366),(1869,140754468700322),(1870,1878069770264682541),(1871,131957436235919),(1874,16980582638),(1875,139104396042404),(1878,118211795820692),(1880,9335178530961348853917),(1881,61151627840759837748313717404443615249),(1882,1017930077441392789),(1883,8338666993577611722837),(1884,1531292599292960788),(1885,1585320401322975249),(1886,1753209),(1888,1017926229218066568),(1890,1585329197751640141),(1893,3394583751268568899604),(1894,237502900961340),(1895,137454457053343),(1896,136353804124215),(1897,16644751480),(1898,2031830),(1899,127008291610825),(1900,8301994187311639830661),(1901,139103322210466),(1902,9150292209824074612856),(1903,262463237744553761983627837444),(1904,3136239260595290284057),(1906,111225344864159682557190192),(1907,140752589529248),(1908,89464975092337560468619289),(1909,77380144655278989489971345),(1910,968361891083747463),(1911,64987363763653682459099268),(1912,7121222419309793493125),(1913,1040455773166289031),(1916,130307229065376),(1919,1130507421997170850),(1920,130857387704455),(1921,1040449725516734599),(1922,93695551328666361425813529),(1923,309519165997544756919495245870),(1924,954875284611965077),(1926,1139534415213011077),(1927,15089914069593136472110),(1928,4612122914324849532953),(1929,53171655395067583412431608611286155295),(1931,1711436585126027349),(1932,118210788843673),(1933,89464347903039054343864345),(1934,1072087508490764745174706987016),(1935,477898356109140476696028389518),(1936,1261038133911388179),(1937,25390246427791075900964868),(1938,76473413541208803838730374),(1939,33853944816841031409844268),(1940,122113314174702019414540329),(1941,106397573658627413568462856),(1944,1639378441399312428),(1945,11806425149670295044141),(1946,13577312605488242360365),(1947,111225344864159682288812109),(1948,123622995615123215393153049),(1949,274854728760860953956114251806),(1950,4103490942106211058262652449132422841909133342),(1953,8781690634858912858247),(1954,193528878342224),(1955,1153045214363558048),(1956,13577884560991651110985),(1958,6004316231097827095129925926305796),(1959,13577884568688433569833),(1960,11363487112520941248532),(1962,16175128774),(1963,139098019905668),(1965,14610298723676822274079),(1967,139103724904623),(1969,111225344855152482161532969),(1970,4612122914325856165917),(1971,14905446628856175190060),(1972,119860593524790),(1974,9445602253386978402457),(1977,1335350),(1978,1711436583985127484),(1979,131956831289399),(1980,105014904504479),(1982,684593876228808725),(1983,59243416400319521383055493),(1984,14020088505352482988085),(1985,14905446628856040955950),(1986,3023169),(1987,1878069769794723865),(1989,1153016073345556630),(1990,65894057934701073666195510),(1992,52896740328292604724740232),(1993,1080981019094589574),(1995,17614096554156082120668585983861948447),(1996,1013398437381013534),(1997,83571205734424),(2001,55617081744409742328144007),(2002,15502712869),(2003,9445818456959310487712),(2004,2213847999418284015624),(2005,80273342496881),(2006,9150287705672744869909),(2007,9298239987572444135557),(2008,76171181955672715442585733),(2009,8264843990133075779605),(2010,138553901154391),(2012,1085494518957334694),(2013,9150598491985956544632),(2014,9150598490336890331256),(2015,614065413200864267834006642710),(2016,2031703),(2017,4464580486931759177750),(2018,1711436584253612092),(2020,4612122914322164924436),(2023,34154847921516098097430545),(2025,137452846563503),(2026,2040033),(2027,76171182090807096301387908),(2028,34155991655681863155089425),(2029,139103724904655),(2030,132504910110884),(2034,4612172453920750608413),(2037,75566719199002082642485398),(2038,129755862343813),(2041,1013430876330262673),(2042,126455716831366),(2044,2535563671855448907461402672087084),(2045,1585329197751697425),(2046,2150098845719631791801134525636612),(2047,34154847921514998585786385),(2048,9445818456958840709280),(2049,77380587431177754084917405),(2051,1878047778220187677),(2052,1265562078530674713),(2053,111225344864159682556985361),(2054,1441214007528112145),(2055,4169401061503622692881),(2056,9335169517714511872120),(2058,2072769),(2059,99136086609449551411879953),(2060,128452537793668148296753200),(2062,6862963503626974257287),(2064,544759813907196506535418372228),(2066,8523413677835724071074),(2068,140754468577468),(2069,62569327476838052316414088),(2070,1261055727171215367),(2071,111229919670200760267186217),(2072,1085494518890438832),(2073,122113314206249757130080309),(2074,1139523419156750481),(2075,74959046177398833338679416),(2076,137454054547615),(2077,1080990367828746281),(2079,1261048029516038161),(2081,1139540463332327612),(2082,111225344864159680141066285),(2086,8080529676185585819798),(2089,4169401060404111065105),(2093,126454038192152),(2094,702608274738290709),(2095,8486204919017993052181),(2096,136354877866039),(2097,15089945617330784911409),(2099,1080956277666684982),(2103,34155733495842073737371668),(2105,544975689837912084),(2107,137454457315518),(2108,16711360564),(2111,127007888580741),(2112,1153045213960741021),(2114,119861063303365),(2115,7268526131177983385617),(2116,9224362942036186472595),(2117,9335119967121145446562),(2118,544997683829112905),(2119,7674732831760427630725),(2120,62870046294216368882516103),(2121,594279229051831100961706999952),(2126,1315075283132653581),(2127,16175128647),(2128,9150485859658302169097),(2129,105565935476894),(2133,1261089810957910024),(2134,7342659913237203697799),(2136,1585320400316342301),(2137,544997681681367081),(2138,1441187617906696221),(2139,7315431461),(2140,10201538584),(2141,16107708528),(2142,122113314206249757130022941),(2143,435580207154399965940830382033066233602094),(2144,4464580475937247109149),(2145,123615100264518088329838596),(2146,15089733919008555704326),(2148,1080973869852729398),(2150,990909030104015001),(2152,382838957232300054),(2154,99135754459968181027012613),(2155,1013430875927584913),(2157,1157564208629350464),(2159,563009333559468052),(2160,4612172460519162552345),(2162,10330604557878645956628),(2163,1261054628464893974),(2166,12986944727638283509791),(2167,4612122903329061986333),(2168,10330424401798923231249),(2170,762659318920865376213167079464),(2172,62871558931741709610090631),(2173,4279989567306056674019465418129553),(2174,8523265057948710543524),(2175,1585335794821341257),(2176,29319919473868719998050326),(2177,132506655056079),(2179,7637744768020833730696),(2180,4612194978517769330748),(2183,34156213124698790678741033),(2184,29319845655362830996938769),(2185,96718677764131257546350633),(2187,77379738971037201145061536),(2188,131406069620886),(2190,933471777132081942896702726169),(2191,995412629462950021),(2192,6936696433976968110220),(2193,995397782834733202),(2194,812186592599899355134134648836),(2195,1121528813467697359),(2196,122406174444903459155132420),(2197,123622995615119366364012552),(2203,123709018349721),(2204,138553901154359),(2205,1085494518890496176),(2206,594271973283083419918869364882),(2207,1139528917520556194),(2209,62871780468309880617443461),(2211,1040449722295509124),(2217,46525130010744942251767831227258888217),(2218,132506654974148),(2219,8892371094902989766861),(2220,3579082725447514112020),(2221,8523382168584002486419),(2223,17614096554156082378927485722017472516),(2224,14647043593583743614985),(2225,1085494518152282312),(2226,137455128600769),(2228,140751918473423),(2231,623989487578789411657870393492),(2233,16980123810),(2234,1878069770600488980),(2235,16980517071),(2238,968391027940466823),(2239,118211795427461),(2240,13909408034862441865241),(2242,968391028745871492),(2243,126458199482470),(2244,990910129816895621),(2245,120960709206178),(2246,1010191112170186327141122588703),(2247,1585320400450560031),(2248,139104395952290),(2249,61964864567030738534408327),(2250,14647012049144898576388),(2255,1878069770600489020),(2256,1062973771504853198),(2257,9298276022415904407605),(2258,139104865665144),(2261,11806479192864413949969),(2263,7416320781044350500996),(2267,139103321735325),(2269,9150598491986426708088),(2273,132506654974153),(2275,132506655138011),(2277,139103322210464),(2279,16912449657),(2281,1153045214095073440),(2283,1130534913613070498),(2286,557138912068595405627115962525),(2287,9224385467181551575197),(2293,17181663422),(2295,138553901154425),(2297,1002763471934474052088797610015),(2299,980480551227337207140613373983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa1edcaf11319 0x259c2298e9315be 0x2e743288fed0c3e 0x12aa36ec259021a) (w 0xa947d78fb10866 0x4947b687310446 0x1b743138a77011a 0x24140875d117a)) (q (w 0x25a401b85f904b2 0x1a341d3897920fe 0x3a4c4b346dd92c2 0x1a4c07b884f1f5e) (w 0xdc34686dd17b2 0xe9c4bc907f12d2 0x240407f86268dbb 0x25a436e89750d46))) (q (q (w 0xdc83f800912f2 0x3fe0208977074e 0x20947d78bab1381 0x148d186931dba) (w 0x3c4445786a31406 0x41fc3108abf140e 0x1b7602083a7006e 0xf4c7d784ab1f61)) (q (w 0x234c76e87310446 0x2de444385271eca 0x1a8c1c38a0321fa 0x9640028009011a) (w 0xe9c50380370bf2 0x263c83f8621157e 0x1e621c3c0410dba 0xa5441786a10ebe)))) (q (q (q (w 0xa5608684450c0a 0x281c309875f15c9 0xe1c3138041074e 0x12ae83f8621157e) (w 0x281c25588191d71 0x189c0868041074e 0x41fc3108abf070e 0x1bc207fc0ff0d92)) (q (w 0x25e21c3d07f0082 0x1cdc01b86c91736 0x9646e3865108a6 0xe9e1c380ff121e) (w 0x1924743876107e9 0x3ad439b80051136 0x41fc309825911fe 0x3fc48780330d1e))) (q (q (w 0x2a2c64843f58012 0x14541a684b910c6 0x32e479c85ff0a36 0x1df44128a610c4e) (w 0x27044c788130fc2 0xe9c4fd8a0712ee 0x23fc01b82810082 0x114c22287370c26)) (q (w 0x1a3c12c8dc70ca2 0x2407f890f0066 0xdd201bc3f5070e 0x13142f140ff84ae) (w 0x40643c0434d8976 0x30ac3aa81790c46 0xe1e18d863700ea 0x25521d3c0c31f21))))) (q (q (q (q (w 0x213c51388590fd2 0x3d21fac85714f6 0x112c1c183d1035e 0x1f7445c823f1136) (w 0x3d6097837d0aaa 0xdf40b2917d0319 0x1ca436f41af825e 0xa961528374847f)) (q (w 0x27a41e8c6c912d9 0x255a255c23f0897 0x1c5a262c12b04c2 0xc4528872f110a) (w 0x12ac11781910012 0x247a2aac37d0256 0x8bc4688807055e 0x46c5eb45e386fa))) (q (q (w 0x15542f183d08c47 0x10d446846279796 0x189c4f486df154e 0xdf42aa85e3105a) (w 0x13bc66045559796 0xdb2277c3e110fa 0xe7c0c745e38d7e 0x15540b284ab045e)) (q (w 0xdb2255cbcb06fa 0x11cc2a245558d82 0x15165df8bf71f56 0xabc111891f05a9) (w 0xe0c4ab42d586fa 0x3b3c7f54627824e 0x46c1a3836e8c93 0x1a8632189668d1f)))) (q (q (q (w 0x27647e80b50139 0x21dc463852316cd 0x21c31383b10fba 0xdf401887730066) (w 0xec42a28a8c8d47 0x1a9c08d89751452 0x1a8c07a880b013a 0x18c376837d12ce)) (q (w 0x2bcc0c2409d86ea 0x27604e805300aa 0x23c40582390309 0x2f2c364809d0106) (w 0x2a5440540838956 0x2760c6812b0236 0xfa2a2c3dd1511 0x57c0b2880b0256))) (q (q (w 0x20c364837d013a 0x2cd48d7403f9796 0x1a8e3648184813b 0x1b7608d812b1015) (w 0x3c0b28d7b0d45 0x1b2436e812b1796 0x1b760d78968801f 0x24442148a510e2d)) (q (w 0x1b740ae80f5007a 0x25a40c887dd06fa 0xd7a01ec6c906fa 0x14844ba40f5985a) (w 0xdf40c8435f92ce 0xc7403980d28853 0x25d445e88770372 0x2d9c4178c010ede)))))) (q (q (q (q (q (w 0x10a4111822d0c0a 0x34e4b385b106be 0x148c039909f1689 0x25bc06980b510ee) (w 0x16c47b986c512ce 0xdd436486a1007a 0x2f2c041803f001e 0x25f415c400f8956)) (q (w 0x4bc0d7815c807b 0x35448b9403f86fa 0x742007c00f1496 0x2bb40bd834d12c6) (w 0x21341ea887d09de 0x20e15784cb06fa 0xebc0c380ed1559 0x2a6c14b83450dd2))) (q (q (w 0x166c127840d0872 0x49c1c182230c4e 0x201a069c2af06fa 0x3b60af8165046e) (w 0x204046886d100d 0x3b61be80ed030e 0x5f20bdc2af15a5 0xa6c02f858f0d82)) (q (w 0x5f65c6842d049e 0xadc1b484331f45 0x594040817d02f6 0x3b4095811b100e) (w 0x3b6157837d124e 0x5ee364856d12d1 0x3d4302882514e6 0x61e157874282fb)))) (q (q (q (w 0x5f407b83df1129 0x2640c340f581ea 0x231c076822d01ea 0x132c0418a4b01a6) (w 0x95c35540838bf2 0x12ac0078bcb0106 0x2042998b3681a7 0x34e5e5800f01a6)) (q (w 0x34c00485451a41 0x12ac0078bcb0106 0x57c0b289ac801f 0x34e11f82b28107) (w 0x1c6435d84351045 0x1a1469080af0e36 0x103415b837d01a6 0x2f2c11f892507ba))) (q (q (w 0xdf431140d3801e 0x3d6539881481db 0x20920becbab1405 0x21f452540f581ea) (w 0x2ba0c3c5a30b62 0xd342068d790a8a 0x29bc43e8893134a 0x24941be841b1496)) (q (w 0x6be16a803f047e 0xe7c0be80f50319 0xdf431189ad0b3a 0x17e40d784c50106) (w 0x34c01f89d1030e 0x2f2c007823f0956 0x8fc07689ac81eb 0x34ac25940ed898a))))) (q (q (q (q (w 0x3449289c1155e 0x5f60b28963000a 0x1034059864f1a9d 0x1cb41be836304ba) (w 0xb540b28963035a 0x85c06980ed001a 0x8fc49280f5123e 0x1872059c00f1796)) (q (w 0xdd40398bdd08a6 0x121c02f8861128e 0x2494291858d08e6 0x20ac0be80f702ca) (w 0x221c1be81830166 0x3b40b28963016a 0x34c01f89d1030e 0x249407a891f0956))) (q (q (w 0xfe0078bcb047e 0x63402a85550b15 0x3b40b2803f00ab 0xdf45e5800f01a6) (w 0xfe0b28054801f 0x25dc547848b20c1 0x16bc79d40559746 0x2eb4829900f0b4a)) (q (w 0x232c6df891280e7 0x3f0400740b395d2 0x2d635d836c801f 0x21da069c6c912e9) (w 0x3a076c96d1ff6 0x2041ba400f847e 0x3d65ab83748103 0x3bc406f85090199)))) (q (q (q (w 0x21c11682ad066a 0x175429e8cac82fb 0x61e459857e8307 0x2720c6c2a106e9) (w 0x1aca04ec5810472 0x19e48b18c630a0a 0x27920d6c72d1eaa 0x45920d7d1030e96)) (q (w 0x6ba0dcc7670d6e 0x318c396867911d2 0x240408a41af922e 0x1044f489170822) (w 0x6b46fd80ea822b 0x1c5435b81af122e 0x3ae3968679022a 0xb8208ac13106e1))) (q (q (w 0x103421f41af866e 0x1e9465b422d8e5a 0x18f44f94237884a 0x44845ae42398c6a) (w 0x8fe15883e90152 0x95e0ef85491425 0x37ec81284a51015 0x184c4ae8e5916fa)) (q (w 0xdc47e8a0b20ce 0xde50590672192 0x1c6c55286712089 0x29ec42285ff0bda) (w 0x215c42a85190a3e 0x111414bc6d30bd2 0x25d42d186e112e2 0x1c8438f896d006e))))))) (q (q (q (q (q (q (w 0x350c549870b12ee 0x1a5a14dc3b10dc2 0x1b4c42a884518ae 0x25d420e80370dc2) (w 0xde32883f707fe 0x3c3c5528ac91b11 0xdc14d42a1877a 0x25b41fd8401083a)) (q (w 0xde1ff83f713fa 0x3cf214dc6cb12d5 0x2f1c53d8845129e 0x194442c885710aa) (w 0xfb44298e931b46 0x1b1c2908971088a 0x15ba15bc9770c7a 0x1d7c5398bfd1f4a))) (q (q (w 0x4343698859109e 0x18f4362896f056e 0x16bc2d286a712ee 0x25dc84685a30e7a) (w 0x1e7c87a42b792d2 0x16942d78b29154a 0x354054840e85ab 0x1ec05f82010412)) (q (w 0x23f41f38c191016 0x202a100c0d10442 0x8841c88dc91b6a 0x8060b1820101a2) (w 0x3da417d848700c1 0x30c055807b194e 0x7640ef880b056a 0x8041f68127059a)))) (q (q (q (w 0x88447e80d1051a 0x1c2a100c16316f6 0x70c01e433598fa 0x2a7c1048cb1033e) (w 0x88447e88f30402 0x2aec05f807b02c2 0xe9c0ec403d80f6 0x202c0498125014a)) (q (w 0xf447980d10402 0x2ea01ec22111fa 0x172c7b4407b897e 0x1cac30340bb8bbe) (w 0x70e7e286fa82c3 0x14aa100c1630b1d 0x3c448434d8a86 0x6a637581a886bf))) (q (q (w 0x1b921b4c7270741 0x85c4af437d855e 0xe7e1108dc8842f 0x3e9a1d0c20f2325) (w 0x12ec8ab43a78e56 0xf762e890d687ab 0x2d221efc0411aed 0x3c44b44119a96)) (q (w 0x2be15780ae8853 0x3c9a216c647107d 0x18dc5ff44338c8a 0x5f6002817c886b) (w 0x24da243c04119d5 0x83c5a044ab8e42 0x12fe1088f1e8977 0x3972009c013023d))))) (q (q (q (q (w 0xf043a4411f8082 0xbde32282f6898b 0x2fea265c40d23d5 0x88487d44ef8436) (w 0x81e10782068a13 0x2f02004c0090299 0x42c55b414d8c82 0x15161e685708a57)) (q (w 0x2d22a4c31916d1 0x2d635d88031dfe 0xdd21c6c38d06e9 0xcc41ba432f865e) (w 0xcce19983748663 0xdd2127c24f06e9 0xcec1ba43238646 0xcf619e83748677))) (q (q (w 0xdd21c4c38906e9 0xcfc1ba437b86f6 0xc9e1938374867f 0xdd2192c32506e9) (w 0x24c1ba42918522 0x25e04b83748127 0xdd204cc09906e9 0x2241ba408d811a)) (q (w 0x1f603e83748113 0xdd2042c08506e9 0x9d41ba425584aa 0x9de13b837484eb) (w 0xdd213cc27906e9 0x9641ba425384a6 0x246048837484b3 0xdd21c0c38106e9)))) (q (q (q (w 0xa741ba427184e2 0xa8e1518374853b 0x2e2214fc29f06e9 0xa0413143758502) (w 0xe56140839484c7 0x27a1a1c2810685 0xa041c9409f8502 0xe3e140838e8727)) (q (w 0x2002140c2810721 0x90c29c43919eae 0x15562d38b548a73 0x36ca2b7c0ff0c35) (w 0x201c7aa880d1a7e 0x50c8b04571889a 0xe361c686da8b17 0x2592258c0990961))) (q (q (w 0x1cb419e859b8ab2 0xf041e687f5002e 0xdd200bc8070722 0xabc2b842fb85f6) (w 0xabc22686288723 0x113622888070cf2 0xfd2228c4510c55 0x13dc4278a271f8a)) (q (w 0xfd642b8a7b0c0a 0x15c619f822918b9 0x26445028add1d25 0xf1c0f2459d940e) (w 0x1aec09881388bab 0x105c342811e8263 0xff4619912a8273 0x8424c8b708bbf)))))) (q (q (q (q (q (w 0x29cc2b98deb02f2 0xe6c21087e10fc6 0x135c3dd87890336 0x17fc302859509ee) (w 0x3b7a0cdc5b3020e 0xe6c17382c10086 0x2f1c210842502f2 0x66c41786d90fd2)) (q (w 0x263c07185b3020e 0x28820cdc9ab13f6 0x6c1a842e791ae 0x1044f6401b803e) (w 0x1ef44e0435193f6 0x274426c84d307ba 0x26ac4fd8ff9154a 0x229c312898687bb))) (q (q (w 0xc9c15c44998082 0xc6c0a644d38666 0x11cc6508860829b 0x2c14601849b09ea) (w 0x3d8c034884319fe 0x196c5018521029a 0x2ac13183350ca2 0x77c0418b8f0152)) (q (w 0x152444382211832 0x29cc64889fb088a 0x16bc2d1900711a6 0x40ba0a6c0f713a2) (w 0x27a450188530a42 0xcd686d8aa284c7 0x19b415c8f790c91 0x58c106886117c6)))) (q (q (q (w 0x13d42f988f116f6 0x2bba26bc6e1124a 0x81435b86b90a1a 0x58c8268feb0412) (w 0x1464876461d841a 0x62414080988c47 0x2c1c3ed46278316 0x9642338fb08c53)) (q (w 0x12ce04c84b28c8b 0x1f0430182e909f5 0x3e5a174c1f5192a 0x1e5430182e90a32) (w 0x2f1c4178c950ef6 0x5bc7df42e982e6 0x12602480bc89f7 0x2f632e84690c3d))) (q (q (w 0x36a323c3251af9 0x1c5a027c0df009e 0x27a324c71923ae 0x17040e8409f805e) (w 0x1a8607b8a408cdb 0x347a355c3bd1e65 0x1b763338b7f04a6 0x4082372d11f1be5)) (q (w 0x2c8c3728b010b92 0x1bee35e8b828dd7 0x1bfe7148ae30af1 0x1044f186cd12d9) (w 0x35d2398c9e90e2b 0x1cde31a80750636 0x6ea0fcc55703f1 0x9e43174197832e))))) (q (q (q (q (w 0x11bc3ee44838906 0x184c12c81d28c5f 0x1d0e6f1895283a7 0x956095825506e5) (w 0x6323a2c31b1ae1 0xe423abc2a51fea 0x8240ce819f203a 0xc8c15c4205840a)) (q (w 0x5f6053817c8ec7 0xd523b2c07d1b01 0x245c8b9435581f6 0xe76282839c8edf) (w 0x1a021c5c0eb0715 0x40a4382880909c6 0x3a6a282c6e10cc2 0x37fc3ef45cb8b96))) (q (q (w 0xf9663f83e50dc2 0xa92241c6790905 0x9d402982b9049e 0x1c161fb8eea8d03) (w 0x1e2684285db19bd 0x1ace33f91690d65 0x19f4551837d1891 0x3ee233ecc6d0cb6)) (q (w 0x382c1c8479984ee 0x1ec62af8a6b1b62 0x2c00880150721 0x462e985c30017) (w 0x185c723888f0fdd 0x28d41d286b709a6 0x5632d82af1546 0x8f41d2c0111d35)))) (q (q (q (w 0x1ec22e1c2af047b 0x44287849f22d2 0xabc12084cd17b6 0x197c19986b48023) (w 0xcce07f861e8483 0xbca24fce351c01 0x19e489d82f3975e 0xae41298c14899b)) (q (w 0x1c6437481d10d0a 0x184c157871723d6 0x132c209817c8a1f 0x2bc0e8854f23d6) (w 0xabc387913714be 0x97c2368c7c82fb 0x2d4217425f8cd6 0x142c46d91170d12))) (q (q (w 0x155c689849f1c6a 0x10ae2158718816b 0x236c2bc8e250cd9 0x388c8f581d0885f) (w 0x1c3c37c800a88db 0x28cc2c744cb94be 0x185e340829c8ba7 0x2a2e0c5c10c19)) (q (w 0xcf4669874b0a62 0x2a336c679238e 0x1a067738f4716c2 0x60c005421f843e) (w 0x60e1178b611742 0x1a26129865f1b8d 0x19a633482530c31 0x204387c08d0721)))))))) (q (q (q (q (q (q (q (w 0xb4c16c82a48f63 0x441c17e80d485b3 0xcc415282a305ae 0xadc44b42a38126) (w 0x1b444b6896712ea 0x26047e18898856f 0x1eee2398c1085af 0x12e23e4cf491375)) (q (w 0x159c02247dba0c6 0x4042b3801c808b 0xa0e1418f788fdf 0x1ae472d8d910b0d) (w 0xf23fac7170e32 0x22f443b88df0176 0x2c3c826800a8177 0x200e4e289fe9003))) (q (q (w 0xa92402c4531d21 0xf5c19386170e1e 0xe0434781271252 0x1454876470f81fe) (w 0x437c85b856a9017 0x46dc45e480d9c66 0x25e44fe83f72182 0x175c283860c9027)) (q (w 0x1836390819517b6 0xdc2155c2ab080d 0x3040e844078d82 0x30602780dd0156) (w 0x25a240ac3250571 0x1a9400548238d9a 0x20fe062800a905b 0x138400585311afd)))) (q (q (q (w 0x477a270c72b01fe 0x10f2421c6e70aba 0xf9c111832f171a 0x10f639185590b36) (w 0xc2419783230241 0xc8c48941218872 0x104c1088439065e 0x1fd620987f4909b)) (q (w 0x10fc374832f0ec5 0xabc490443f8e2e 0x21761118b308ec7 0x403467b80370d4d) (w 0x21dc07688df063e 0x25d44b68221041a 0x172c29b800a90cb 0x14de370871f22ee))) (q (q (w 0x189c4b18b8703a1 0xabc30a867702c6 0x58c4b1800a8c4f 0x14646c446158c2a) (w 0xa843ed842490db 0x1f4c819840107f6 0x21643f48ec510da 0x215c53d8c95088a)) (q (w 0x21f618f900a90eb 0x221644b8f1112f1 0x335c601852b2329 0x238464a886d1d8a) (w 0x111442b8a7b05ae 0x434369884f14e6 0xc3c50742d79132 0x325c0a4919500f2))))) (q (q (q (q (w 0xaf424684450a56 0x1c840084079821a 0xc3e1a686088023 0x7d40f785ed0331) (w 0x223e2338f7e891b 0x1b0450984811c85 0x1342448c36b06e6 0x187c30c84530d7e)) (q (w 0x2226370888889a3 0x5a463284070b1d 0x17c3ab44078902 0x1a9c406405f831a) (w 0x12064278a7312f2 0x20367be889722e6 0xcec65580c10721 0x21b464a81e69127))) (q (q (w 0x29ec42c8bc721ce 0x14ec06441e790ae 0xd3c2b640c99126 0xcec04b82a49127) (w 0xe0c1bd884c812f 0x110419189cc909b 0x2fac5da44418456 0x2642cd82a520ba)) (q (w 0x225c4b68a770d4e 0x439a2cdc2af0836 0x33e400548958296 0x267c2098d3523d6) (w 0x13942a5489b8e5a 0x2a406f910705c2 0x1b8475980ba9147 0x29ec4228e0d12f2)))) (q (q (q (w 0x21d43b3875f0d26 0x2164427885710aa 0x225c8648e930c26 0x25c44b0897512da) (w 0x122c18248b392ce 0xbf617e862b0c5a 0xc1635186c91165 0xc140b786c9056d)) (q (w 0x186a182c6d11daa 0x187a316c963165a 0x21dc2898651211e 0xc2473c869b0d2e) (w 0x63414f867102fe 0x5fe12c86130c56 0x3522e1c7210b85 0x2c2f38291171e))) (q (q (w 0xea430481911f62 0x22f411280b1024a 0x21140bf89790eba 0x14cc3d886d310aa) (w 0x964316816305fa 0x170c3098767015e 0x259a0bfc6c90d46 0x42e40bf862d8d92)) (q (w 0x1b24864417f860a 0x5fe069817f1167 0x105620a90030015 0x1b4c36482c31025) (w 0xc14157817f1166 0x2720bfcebd169a 0x11fc04c84b108ce 0x2b2a04eca7904f2)))))) (q (q (q (q (q (w 0x15745c0844d04b2 0x2df4334800b0572 0x29e413b82790c26 0x473c78883d08587) (w 0x37ec04e90b90586 0x2b0c0e843058c26 0x11fc04c8b01162e 0xabc1828b4c8963)) (q (w 0xc1675e86a302fe 0x9ec2af805b089d 0x3b5c23f880f0b1a 0x5fc1828ebd00b7) (w 0x38f20bfc2af0d46 0x2a142b4427b9892 0x218c3af8a8b06a6 0x25b435386f310ce))) (q (q (w 0x184c8e786c90782 0x2d34351817f04f6 0x3af4351817f1cfa 0x1d9c29e800a860b) (w 0x1cac6ff86b7099a 0xc1475e8353a38e 0x5fe15786a302fe 0x1cf433883091b6d)) (q (w 0x1c1c5b58dab0876 0x14842ac8723087a 0x259c86482b712f2 0x5fc35182af12ea) (w 0xc143b789ea860b 0x193c38d430582fe 0x10f62ac8439065e 0x209451588051b41)))) (q (q (q (w 0x104c12982a301da 0x88c2ac85b1171a 0x9dc1e9843c8547 0x1b4a21ec2230c56) (w 0x10f434283d30242 0x22f411186130546 0xadc290875d0ab2 0xabc4ba89672192)) (q (w 0x25b4182817f0d46 0x40544bc41218d92 0x2b32151c6c902fe 0x2034369817b0d22) (w 0x42ec1578f7d21be 0x16c435184b102fe 0xf4409082a30d92 0x2a090c6c9048e))) (q (q (w 0x19e439688e90372 0x43842cd81ac82f7 0x198c3a5817b1886 0x1cb43568651055e) (w 0x484075833d0cf2 0x3ae364817f0d46 0x1cbc33684b102f9 0x1b9c0d2813c8243)) (q (w 0x3540e881df0112 0x4f6058853f0152 0xbf409e903f10ed 0x2e34209832f07c6) (w 0x1d9c058850f1c5e 0x1b4c42c8bc70c26 0x8ac57590c912ce 0x45cc4bc875d117a))))) (q (q (q (q (w 0x19b41578f7d112e 0x3ac75e81210e5e 0x3ae36486a302fe 0x3c02090c70106e5) (w 0x113415c813d8d0a 0x9542f18345049e 0x49c5e4893b125a 0x2e4a0bfc38107da)) (q (w 0x2094539861301fe 0x14840bf873d0c0a 0xabc525896d12ce 0xadc07589750d46) (w 0x184c6fd82c282ff 0x5fc0d6c2af034b 0xdca0bfc9790d46 0x186c75a84eb1cf6))) (q (q (w 0x6e630980ff0c32 0x186c32884531735 0x1a9c30980ff0c32 0x5fc376824f92da) (w 0x2a0bfc0eb0d46 0x45dc38f850511d2 0xae41a2836e8547 0x2aa407f87991d6a)) (q (w 0x25e2161c2af0c26 0x5fc33c82a3049e 0x5fe07586a3055e 0x1962127c34506d5) (w 0x24422642a39072 0xcc406f4305810a 0x113221ec20f0152 0x141653c8acb04f2)))) (q (q (q (w 0x143e3cc86b71d9d 0x5fe75e86c902fd 0x37ec15c84a50899 0x3fc8e18acb0f32) (w 0x120e24186131552 0x3ad4275898b06e5 0x184c07f86190c36 0x1d2c0bd44a586f6)) (q (w 0xcf42acc72d0cf2 0xe9639083a48ad3 0x5fc3098767239e 0x8f22cdc2af0d46) (w 0x5a4030423d8e42 0x186245827900fa 0x1cec5288ecf1225 0x10642a889488bc7))) (q (q (w 0xa7c56082df1086 0xb4c16c86e70aba 0xcc59682ad0562 0x2584275866f08e2) (w 0x3fc30c861b0ece 0x5fc11e805b0c26 0x166c15786a301d6 0xb0a156cebd0d92)) (q (w 0x343427084830522 0x1a8c15691c7055e 0x1292148c17f01d6 0x1cbc75e866d00b6) (w 0xabc075817f0522 0x228c15c40eb8d46 0x3d6c3cd802682ff 0x18f41e0816d1186))))))) (q (q (q (q (q (q (w 0x289c42c875f0fd2 0x6da013ce93109e 0xc9418340eb81d6 0x1a1413b84170186) (w 0xa462758e7a836f 0x1b4a137c26f0a8d 0x189a156c63f10ea 0xac646f88bd041a)) (q (w 0x21645e38ccf03cd 0x460444b41e7888a 0x3b140f342df92f2 0x79e42b8a7b1162) (w 0x652183c1010ad9 0x20720cac72123a6 0x80c2af844f038e 0xe7c24280c50402))) (q (q (w 0x403443b80bb007a 0x564338811f07ee 0xac4432816312ce 0xc6c15688bd11be) (w 0x1b444b082811c1a 0x1d7c3f486a3055e 0x211442b8a7b10b2 0x3ac31f86d310aa)) (q (w 0xf680a896d12e2 0x2bc005846101d9 0x2ee23f8b01162e 0x29ec05d8e2112cd) (w 0x1a9c31f86d310ae 0x3ac351803d12da 0x39fc7988696807b 0x128205dc6711062)))) (q (q (q (w 0x3b628b806908ea 0xe4201ec6c90079 0x7448448ca10916 0xb5a0acc1d10dce) (w 0x78415681e7202a 0xf4075863f0da6 0x124c15b41c792e2 0x504873889683cf)) (q (w 0xac6845870a855b 0x83c1bf800b17c6 0x259c75988771092 0x215c53d8b7b07de) (w 0x1b843698855108a 0xab445e841b0272 0x1d7c7068bc711be 0xabc0f386d310b2))) (q (q (w 0x3ac01e863f0d46 0x79e0e3803d110a 0x25e446f8c9b12c1 0x12020e3c1c703ce) (w 0x18fc36988971efa 0xf407581c70dda 0xc6c7a88832807b 0x1b2401e896c838f)) (q (w 0x2bac0be403d81a6 0x21620bec72f045e 0x42ca0f3c6d31c3a 0x259a117d1cf0782) (w 0x8bc07542ad80b6 0x170c0be86c912c2 0xab2117c03d0d46 0xabc44b8f7d20e6))))) (q (q (q (q (w 0x8bc01e86a301d6 0x2df201ec0d30d92 0xf475e422f8c26 0x42cc01b8422807b) (w 0x18fc36988590fd2 0x148455040378636 0x4e46b4880912ce 0x25b401b88df02c6)) (q (w 0x29ec370800f055e 0xc6c42a884510ae 0xf4075863f0da6 0xf452586a30d92) (w 0xbfc05d871a806f 0xc6c21190b507ee 0x2c04230800a8177 0xade23f80af162e))) (q (q (w 0x2d3216bc4a70571 0xde01e800f006e 0xb2c1d587d9079d 0x19c4319869709aa) (w 0x108c1fb83970e36 0xb2e18d863f1906 0x3b144368c9522a5 0x201c5578e4285ff)) (q (w 0xe5c2008296879f 0x21643f4842307ee 0x8bc61142978da6 0x17dc2c88ddd0016) (w 0xdfc2ff8d85052e 0x1a5c328870b0b46 0x148428c86710d06 0xec41fb8aa1023e)))) (q (q (q (w 0x16046418ec50846 0xc6c20d86a3006e 0x213c53988590fd2 0x29ec42a88451e9e) (w 0x3ac31f86d310ae 0x40545a642978dc2 0x3ecc2b64297852e 0x194438585a306fe)) (q (w 0x47c33886830d2e 0x21144278a730dc2 0x320c1d8841b10aa 0x1fa418d842307ee) (w 0x3ac31f86d310b2 0xde14b86a3006e 0xa5c01b90151309 0x10047834037a39e))) (q (q (w 0x14e46ee4297992a 0x17dc20482eb050a 0x1aec37786c9052e 0xec41fb84f70e2e) (w 0x320c21185ff0bd2 0xc6c2c0892316ea 0x29ec42c87ad0fd2 0x332c5398cbf10ae)) (q (w 0x1b4c4278a27199a 0x3a4214bc5b10c7e 0xadc43c437f96e2 0x17a4290852712fe) (w 0x1b440078741052e 0x1bb4075863f007a 0xa5e35180370b62 0x225a15bc0fd1a0d)))))) (q (q (q (q (q (w 0x3c5a14bc6c9052e 0xbfc2fb8d01169e 0x289c53d8ccb0bfe 0x146428f8bc714e6) (w 0x184c42c884f10ae 0xa5c22286d30bd2 0x16c4075863f0b02 0x201a01bc6a3006e)) (q (w 0xdc1e842979c6a 0x292c11e86a2806f 0x118663a8c828833 0x371489186830759) (w 0x294002825703aa 0x1b9c714800a83ab 0x25f438d43ad8d72 0x2940ea87610d0a))) (q (q (w 0xeb40958533010e 0x242c15641d58752 0x21543d68bbf108a 0x18fc369885910ae) (w 0xdc35182af01d6 0xf415781d510ee 0xdc35180af03c2 0x1f84513825a83ab)) (q (w 0x96e37688bd08c2 0x106412d822503a9 0xdc075800f12c2 0x33ca0eac2af007a) (w 0x21dc0318e930a4a 0x44f4284818912ce 0x21c43b425b824e 0x3bb40c491ab100e)))) (q (q (q (w 0x131c42c80f70fd2 0x96c63a88bd0da6 0x28fc10c816308e6 0x1bb40ea88df1e32) (w 0x18fc15789610832 0xdc299800f01d6 0x8f40ca41d5807a 0x32e76780ca832b)) (q (w 0x1f1a0eac6c903a9 0x325c2118397058a 0x16743fe8ee9199e 0x1b4452989f51386) (w 0x21643d68bc70fd2 0xc6c20d863f0da6 0x108c1e28f5a84b7 0xab618d8cb51906))) (q (q (w 0x1fa44b8825b0b32 0x18fc3698859178e 0x51e1f48146858b 0x2a20cc2c50fbd) (w 0x25843978ee723a6 0xf422286f9058a 0xdc30681d501d6 0x1b9c8ee8586858b)) (q (w 0x211416544718d72 0x1b4c42c88550fd2 0x3ac31f899113ea 0x11d64b185f08597) (w 0x2f9443d8e5f21ad 0x2f1c5398599055a 0x1b4c42c884f0fd2 0x1f7c0a089710c7e))))) (q (q (q (q (w 0x1cbc23882cb08ea 0xabc30682c515d6 0x75401b80eb007a 0xab444b42c5836a) (w 0x11c607b90728597 0x38bc0ac84e703bd 0x12142e941598162 0xb342a744758d06)) (q (w 0x2c40ac8e2f1c0a 0x7844b3847108ea 0x19220acc3830e5e 0x42ac11f42cd971a) (w 0x5044b3887700ea 0x5640a08be5059a 0xb2c4b0872f112e 0x21643f48bc712f2))) (q (q (w 0x3ac31f84450da6 0x8f40f0897103aa 0xabc01e8037058a 0x3b5c58b81d082b3) (w 0xb140ac823f990a 0x24ac12d4159806e 0x21643f484450636 0x41ca12dc63f0da6)) (q (w 0xb1645f897f020e 0xf4075859904b6 0xb1212dc1d5006e 0x25c412d8599055a) (w 0x21645e387e9088a 0x3ac31f81d50da6 0x259c067907284b7 0x5640ea80eb112e)))) (q (q (q (w 0xd9446082ac858b 0x1b4c42c8bc70fd2 0x29cc4bc8a970c7e 0x1cbc2cc86d3109e) (w 0xabc1628aeb032a 0x75401b80eb0c7e 0x79a0acc15912e2 0xc401783710762)) (q (w 0x13a42568051089e 0xd3400589610c12 0x1cbc45d858d0abe 0x11fc4078ed7162e) (w 0xabc0ac82c515d6 0xdc075863f007a 0xc64158eb4805f 0x30c05f876104ad))) (q (q (w 0x56640082090156 0x1c4439d8f4308a1 0x56642f81591ef2 0x5a485585e30721) (w 0x16320cac85f0282 0x5660ac80b1090a 0x11d405880ef0015 0x242c43b819502b2)) (q (w 0x3ba413282430c26 0x25841ca831b0f7e 0x21643d68bc70da2 0x21544228857177e) (w 0xf4351863f0da6 0xbc46f8843055e 0x225c0758075006e 0x39dc64640ef83aa))))))))) (q (q (q (q (q (q (q (q (w 0x1c6437483090ce2 0xe0c6499039195e 0x237c4b380ef0e5e 0x2154422802f007a) (w 0x3ac01b863f0da6 0xbe3518037047e 0x22f40678a5d12f1 0xbc35182af047a)) (q (w 0x754369884f14e6 0x1b2407580370c7e 0x3be5098a28805f 0xb2a0acc34517d1) (w 0x222c109888d07fe 0xfdc4fe88b1078e 0x226418d8c830846 0x2f1c3f484451152))) (q (q (w 0x65631f86d310b2 0x56a0f3c7211111 0x8fe22285810832 0x31ac1368423130d) (w 0x1d1c3bb81e7047e 0x5dc0bc80e10096 0x8a46398c5b1696 0x333c3d687e9088a)) (q (w 0x1b4c42c8bc7032a 0xc6c13741e78c7e 0x3f40838779117e 0x1d4839817720be) (w 0x2f1c66787ad088a 0x259c31f86d310b2 0x16040f386c904b6 0xdc0ea802f032a)))) (q (q (q (w 0x1e820f3c0eb007a 0x9cc0ad8423054e 0x12c310858112c2 0x52c2118f9882b7) (w 0x1e8c3bb815b18d6 0x3840258e970e8e 0x2d2c40f817702f2 0x1fa41148c7318b6)) (q (w 0x12e5e38ccf0f5a 0x21643f4846112c1 0x12c364863f0da6 0xabc0ca81e7047a) (w 0x211442c8445005e 0x18fc0ea86d310aa 0xbda025c0eb006e 0x307c34e82e50056))) (q (q (w 0x16f41dd82890516 0x222c62f886b18ce 0x56e5a5889f06be 0x5e408386c91179) (w 0x8ac1188b4b02b6 0x289c5df88450096 0x215c42a8bc70f5a 0xf43698859109e)) (q (w 0x75407580370c7e 0x16c351402f805e 0xbe1578037005e 0xde130808b111d) (w 0xa5a017c02f12e9 0x1b24017403d8d82 0x12e0b18652805f 0x25aa083c38301dd))))) (q (q (q (q (w 0xbe36486c7005e 0x13e434b89190545 0x39fa0adc31b1ec6 0x1d428b84a109fe) (w 0x75687f85f4832b 0x25a20f3c5b51965 0x44641d2402f805e 0x12dc1d5422997b6)) (q (w 0xbe364802e8463 0x184c22e868506e9 0x8f622f8cdb14f2 0x81a11fc31b1bd1) (w 0x463c3e941a18342 0x25e212bcc950a36 0x96e1fb802f198a 0x25e401782af07c9))) (q (q (w 0x9be017868d19aa 0x9ce1e085b110a1 0xa2e0c28e7d12cd 0xa2a151c3c11765) (w 0xbc139828b8c86 0x25b475e825b01d6 0x352c2aa91f284e7 0x29ec3db8cbf16ea)) (q (w 0x215c1e28a73144e 0xa9e3698cf7109e 0xab64b38e7d12dd 0xfec200828b054d) (w 0xa9e4b880eb005e 0x854104850d1e31 0x58c2498ebb10ee 0x185437d8a3e842b)))) (q (q (q (w 0xfdc017821512ce 0x237c369885714f6 0x1bbc3288a2e842b 0xbc44b82150cf2) (w 0x16c4369884f144e 0xbac3cf8f4c842b 0x2dd427b840911ba 0x333c65c8d4b078a)) (q (w 0x1eb45e3897119ee 0x32fc42b8a7b10b2 0x213c5138ccd14e6 0x1a3410a85b10da6) (w 0x9cc15380eb005e 0x3ac017828b04b6 0x96e5c1800a842b 0x8564b68215048d))) (q (q (w 0x47da139d19f109d 0x32d46a58b750aaa 0x10a44b0428b997e 0x61666c8184854f) (w 0x8541fb802f12c2 0xb161c58984842b 0x289c748810f0de9 0xa422c410f8b62)) (q (w 0x289c8ba8e910dea 0x1b2410a40298b62 0x1c6433c91ee842b 0xfdc017872b13fa) (w 0x168c30342cb842a 0x10cc172c6ef059b 0x133c34683fb0802 0x1b4c4278a270a7a)))))) (q (q (q (q (q (w 0x20dc32b82e485ef 0xa2400f824d0f3e 0xedc20482eb050a 0x289c17b8add0782) (w 0x1b4c42c884f0f5a 0xb2c4b880eb0d1a 0x1b9c005853d099e 0xfdc074872b0e2e)) (q (w 0x40c200fc02f042a 0x1cac33c8a7105e6 0xb34379424d8a86 0x2e3c0d742898a7a) (w 0x1adc4b08b8318fa 0xbac14282430cca 0xa241d883970556 0x1c5c373800b12e2))) (q (q (w 0xabc63b897901d2 0xbc1fb89fd0e56 0x289c42c87ad003e 0x3ac10a86d3109e) (w 0x1b9c12d401f8d92 0xd4c38b8bcf0d6e 0x3a439580eb055e 0x9344da41af805e)) (q (w 0x18e432181af230e 0x6be01780eb055e 0x7c15d872b18ed 0xfdc10a86c7035e) (w 0x108a00fc02f055e 0x6be36988590fd2 0x19444d44215803e 0x1eb451386ef1a1a)))) (q (q (q (w 0x3ac3698859109e 0x19e468885b1005e 0xbc4c286c5130e 0xba10ac21504de) (w 0x6163648215030a 0x107c1d88c7f005d 0x7c36988590fd2 0xa1210ac26f12f2)) (q (w 0x343413982651126 0x1eb42d8802f0fbe 0x1b4c4278a7310b2 0x1a422a424d81d6) (w 0x17b424d8adb04b7 0x17f423989670be6 0x1adc289858719ba 0x19e46ff85751466))) (q (q (w 0x348464983370d46 0x29ec183824d0e5a 0x1eb45398a27177e 0x1b4c42c884f10ae) (w 0x25c401780eb055e 0xa2c214424d8b62 0x289c53d89611926 0x213c42b8bc714e6)) (q (w 0x3ac12686d310b2 0x8540d782c512e2 0x7e0c2801f005e 0x616686885b05f5) (w 0x1b1c5e586c9003d 0x33f40d5882c803f 0xd4c35141af8e56 0x1b1c0178bcb055e))))) (q (q (q (q (w 0xab4017401f803e 0x7c10ac6430c72 0x3aa00fc24701d6 0x19740bd4215842a) (w 0x7e364801e82f7 0xb7c1398223173d 0xbc45e89610e5a 0x936376801f0612)) (q (w 0x1bba137c3b90de5 0x289c6988ccd0866 0x3a5c79042738b62 0x25e2144c4450e9e) (w 0x1a8c0178e7d04f6 0x213a145c6c9048e 0xc2c18986d304e6 0x1b9c8aa800a84e7))) (q (q (w 0x1b4c0c2824c8557 0x7c14582730eba 0xbc351868d01d6 0x28bc0bd8960849b) (w 0x2f2c3518679049a 0x3ac00f828b04e6 0x1b24363802f0d1a 0x1b9c243401f87a2)) (q (w 0x614517865d0016 0x7a075c6792206 0x7e3648247042a 0x2f2c0bdc2af06a5) (w 0x1a8c00f86c7005e 0x2a00fc6c912d2 0x19e439591c7113a 0x1cb40c28718842b)))) (q (q (q (w 0xfc0ae424d8cf2 0xfe45c812f0e06 0x1c6c07c86711e6d 0x1b8437683f721ca) (w 0x1eec60140f98b26 0x4be0a091950b1e 0x125c0aecbcd1a2d 0x1c4190427388e6)) (q (w 0x1f404488068517 0xaee157913e855b 0x4bc819912902e5 0x78c033806d01f2) (w 0x368c5d585210b26 0x1fa400f85571bea 0x21145df8859178e 0x215c53d886d10aa))) (q (q (w 0x171c00540f98da6 0xb1651e91772322 0x2240eb819d0721 0x266c2ed80ab00fa) (w 0x16e41fa407d867e 0x215c53d83c71a9a 0xc13990d48597 0x15940bb8cd703c6)) (q (w 0x21645e3801f0aae 0x441a001c857177e 0x1cbc05a42cd814a 0x430c0e540b5855e) (w 0x79c2aa812f0972 0x21b425080211756 0x25b446f85210d52 0x2efc00f855712e2))))))) (q (q (q (q (q (q (w 0x1114369885714f6 0xb7e11389588043 0xb964b68af91179 0x5dc0f380fb22bd) (w 0x29ec0e5855510da 0x21645e385d910ae 0x3e3427741cb8da6 0x5a437184bb055a)) (q (w 0x21dc0e588df02ce 0x2f1c4b8896d1c96 0x50422286d310b2 0xbae157801f15c6) (w 0xbce286891d091d 0xb3619d82ad0599 0x2eac0f1806d025d 0x7c2ab81cb0aaa))) (q (q (w 0x1b4c42b8a7b177e 0xb3443b412f8a42 0x2c3c40381411c96 0x324c0df82110b0a) (w 0x25b4172812f11be 0x2f1c00f855712e2 0x13d422286d310b2 0x38a42328de2825f)) (q (w 0x25820e5c557015e 0x1b2407cc8df01f2 0x122c2c781690c5a 0xb3600f8d270aae) (w 0x3b3c43b83ef0975 0x1b844b080f91d66 0x211442b8a7b003e 0x3e615786d310aa)))) (q (q (q (w 0xbde45e8e1712c1 0x1b4c42c875f0d92 0x259c16680f8860f 0xc1c2ee86c912ea) (w 0x1b4c42a88450f92 0x7c69381cb2172 0x2ba07cc3d10d46 0xb3600f86a303a6)) (q (w 0x19c20483550551 0x33dc0b681e30622 0x14840138e810782 0x25d44b3897912c2) (w 0x1d7c3f484450aae 0x7c69390b910b2 0x213c51388030d46 0x1b2407c82cd0da6))) (q (q (w 0x199c8d040f987a2 0x377c0788ae103a2 0x3c630986e108ca 0x1a8c69388b301f1) (w 0x1c8c24440f9803e 0xf4c25d416d855e 0x19c43b8021036e 0x11cc24584a100e2)) (q (w 0xb941758ae30b1e 0x225c4bc8521025e 0x349c2ab897512ce 0x7c35180f902da) (w 0xb343698857177e 0x22cc1e886c9055e 0x8600f86a31a4e 0xbda038c2af0749))))) (q (q (q (q (w 0x21dc46f91471db2 0x5045ac88f9004e 0x1c44bc897114ce 0xabc00f85571c52) (w 0x42043d788bc804f 0x21643af80270e5e 0x259c44b89791d26 0x38a40388d2712ea)) (q (w 0x7c01086a30aae 0x352010c6c9059a 0x22405380278662 0x59c288844d0aa6) (w 0x6fc0fd81ff1ef2 0xabc242858f0d06 0x344c714842e80e3 0x29e15785571c6a))) (q (q (w 0xd1c22682791de5 0x186c84286e71bbe 0x74c07f86130ece 0x7c2ab86a30042) (w 0x2abc5678d048043 0xabc59186e50dd6 0x3e616291ce81ab 0x4be157801f0042)) (q (w 0xaaa0b3c1d30721 0xfdc24386e7210a 0xb1430991030efe 0x7c35180210ad2) (w 0x15a45a6812f055e 0xae2097c6a30042 0x5b6287881b0d12 0x184c554827705ad)))) (q (q (q (w 0x1a8c09782af1a1a 0x4be00f80210aae 0x1c4c37484d30d65 0x9442ab849f0cfe) (w 0x6fe0bd82af0e56 0x8600f8021025e 0x7c097d17f015d 0x148488e41e38d46)) (q (w 0x25d44b3889703f7 0x1b4c36481ff8aae 0x7c6938c7903c6 0x78e1e886a30042) (w 0x3e6157801f01f2 0x38d40af917f0721 0x42e400f85570b12 0x14545a88e0684f3))) (q (q (w 0x447413990ff0386 0x155c2b283c100d6 0x21645e38643003e 0x215c53d884f144e) (w 0x27145a680210816 0x84205884f144e 0x1a8a035c62d088a 0x9e40358021049a)) (q (w 0x78c02c81e301f2 0x42ca035c3d1003e 0x148418d8aa10762 0x1b840e588ad1f36) (w 0x190c00f806b14a6 0x2154422885714f6 0xa07cc0210816 0x190c8398c530206)))))) (q (q (q (q (q (w 0x102c42c8bc70fd2 0x2632081c02100ea 0x5bc0ff810303f6 0x155c7a486a301f2) (w 0x190c222806b003e 0x842058855108a 0x2644081897881f3 0x3e41628a5313fe)) (q (w 0xabc222806b003e 0x26e40a08d7081f3 0x380c0e589070b12 0x26fc18d89670aae) (w 0x2ea081c2af058a 0x215446287e9108a 0xe54369893310b2 0xb1463c89bf0206))) (q (q (w 0x259c4e1897f0dc2 0x7c36880f91376 0x3e6157806b0042 0xabc07c9173239d) (w 0x39671a80e481f3 0x1ac00f855701f2 0x114c35480d281f3 0x7c68987dd08e6)) (q (w 0x842058857177e 0x8463c806b2172 0x7ec4ba40d38c5a 0x84369801f0aae) (w 0x381c5928f228207 0x314c13981450006 0x159488e8cb71e56 0x2f1c03a801f0aae)))) (q (q (q (w 0x215c53d8bbf10b2 0x40a0e1c0210da6 0x8463c80d30d92 0x184c4f382d681a7) (w 0x143406190850016 0x155c2c78209161e 0x34c3164103855e 0x3924289914281a7)) (q (w 0x57c1c8849b10ee 0x11cc2298ebb117a 0x2a6416585891c6a 0x225c1538d130fba) (w 0x29ec5df84450aae 0x2409941cb90ae 0x1b240e54009841e 0x3e4035801f0da6))) (q (q (w 0x1fca099c0210c86 0x489281170eea 0x32dc00180e104e6 0x25841659073223a) (w 0x111400f85570aca 0x2efc42c8bc700ea 0x8432186d310ae 0x8432184450386)) (q (w 0x348455486a28007 0x1ac0998003055e 0x40a001c0d301f2 0x3c0c0b4858f0506) (w 0x232c10780090722 0xabc371885f0aae 0xe001862c8013 0x3c4a069c55701c9))))) (q (q (q (q (w 0x155418d81e710da 0x7c069800281c3 0x5d2001c3d100d6 0x102c42c8bc70d42) (w 0x9e4703807508a6 0x11cc53381410042 0x1c22010c01f1a26 0x84316406b855e)) (q (w 0xe00f800304a2 0x2a010d08519bd 0x188c0cb40e58f12 0x72420088250f22) (w 0x16e41e08d390e92 0x7cc071819881f3 0x372081c0b703ea 0x45e107899b107e))) (q (q (w 0x266c08b85350015 0x410c7234133867e 0x66612c861e832f 0x70e24d825b0941) (w 0x17cc6ac858b05d1 0x169418887db141e 0x253a0e5c5210b5e 0x1f8c3f3857314f6)) (q (w 0x108c35581ca83c7 0x72e086844703c6 0xabc2d1828d12ed 0x21f20f3c5b112f2) (w 0x439a0f9d00d1f0a 0x2f1c3af8a7300f2 0x356441788250fd2 0x5e203cc10d0c06)))) (q (q (q (w 0x465453985730a56 0x40cc3e087e10fc6 0x111c3e98c030fb6 0x9241ac41f5821a) (w 0x1ecc3f09195158a 0x1f6c5528f0f084a 0x43428c8ac91806 0xa2415e8f6683f7)) (q (w 0x7fe3f48bc70ebe 0x3564417806700da 0xa32124c10d0c06 0xa24819424d855e) (w 0x1b412dc7e9178e 0x180c6ac882f00ce 0x5fa139c10d0a42 0xab42e680390186))) (q (q (w 0x1d940ce819f0722 0x2ac18481df03b6 0x13d428088611c3e 0x2dec10782730bee) (w 0xec403988f1110e 0x17e42c08ba70396 0x79c12689fb021a 0x16942d784450926)) (q (w 0x3bba01cc2af0b46 0x1d440a08ab50032 0xc5c20e8765141e 0xabc1fc83fd0612) (w 0x3e0c036828882ff 0x2f1c2128b9902f2 0x5fc772884b0fd2 0x218444380ab041e)))))))) (q (q (q (q (q (q (w 0x2dec27a85011fb2 0x92447885f709fa 0x27ec01c83fd07fe 0x168c2c0810d049a) (w 0x148422285af0b4a 0xa3201cc49303ce 0x7620bfc2af0b46 0x17343b280c31dba)) (q (w 0xbd2124c2af0612 0x1843b2861d0662 0xec460c81db002e 0x158c00bc2af01a2) (w 0x812030c0d10492 0xabc05280a91ef2 0x2c1453d804484e7 0x1f843f187e714e6))) (q (q (w 0x18420f80458226 0x3441398249002e 0x23c4443886f02c6 0x6d42d1858100e6) (w 0x124c0bf88af13f6 0x40a00bc039088a 0x20bc3c5875b0f2e 0x1edc27a85f30126)) (q (w 0xc443ed88870542 0x6d42fc8309063e 0x2452030c3bd13f6 0x211453d869d10da) (w 0x1846f487e50fce 0x124c2238ba7077a 0xecc03040738a42 0x114211842100c3)))) (q (q (q (w 0x1694376801700e6 0x5fc45789fb0b5e 0xe4222849303ce 0x20041f782b0802f) (w 0x58c30e8ecf17c6 0xfdc1ff88f1041a 0x5fc45786e1002e 0x124c2d181e70072)) (q (w 0x1047bb4017855e 0x1164ba8a030073 0x298c4bb4017802e 0x1fa45f780de80e7) (w 0x20bc107853b0156 0x403c3018a37110e 0x37c0cf88148207 0x14ec055843d03b6))) (q (q (w 0x7cc51b8887041e 0x146443081030a02 0x14aa081c2af09ea 0x177c3f08ab514e6) (w 0x1f6c55290330f82 0x169459487d31806 0xef408684470b5e 0x2dec081419f9dc2)) (q (w 0x23c42f980788207 0xec40cf85190206 0x27044fd85a31dc2 0x439c2958ab480f3) (w 0x21045e38a7302f2 0x1074507869b1096 0xfe41fe810d077a 0x211479a87b88207))))) (q (q (q (q (w 0xff40818a210f86 0x3c3c314410387f2 0x40c28c8ac90fa6 0xfdc1fe871b0ce2) (w 0x298c4fd86e100f2 0x16bc2d286ed021a 0x418203cc073088a 0x298c4e088af0962)) (q (w 0x11400b807300f2 0x1fa43af82bc802f 0x18c1078132808b 0x168c71e801680e7) (w 0x5e40398886802f 0x168c71e4073a07e 0xc5c16481a280f3 0x296c32c8ac505aa))) (q (q (w 0x42fc787883d0fc2 0x16bc2d28b290fa6 0x20c7bc88008207 0x214c60c88f10cce) (w 0x108421183b100c2 0x221c41782210fd2 0x14844d5900f0c06 0x1861578a031382)) (q (w 0x135c4788ecf1a3d 0xabc37080610be6 0x3b3c36e886080c3 0x72c478813396f6) (w 0x168c0818061115e 0x26ac4fd85af0b4a 0x1b8433485210c6a 0x270411c86130ece)))) (q (q (q (w 0xabc00b80791406 0x1d9c370813280c3 0x25da081c2af0c26 0x23c44bb83ff00c2) (w 0x270411c85a30206 0x18603c8a03002e 0xae43b3832b03a1 0xabc30986690dba)) (q (w 0x40c17180608207 0x5c2d189c10472 0x5ca00bc0791406 0x6944f94061944a) (w 0x25dc15780170d9a 0x40e3668974802f 0x298c00b413393e2 0x67e1ea8860802f))) (q (q (w 0x27cc309876701e1 0x27444bb85570d9a 0x76200bc079002e 0x155c0db8f031f26) (w 0xffc4bb40f1855e 0x5e0bf80168347 0x168c0d2c2af2315 0x72e32d86ae836f)) (q (w 0x378c0edc0830b11 0x254c2c441f38aae 0x155c6f1857903e6 0xd44e0424993a2) (w 0xe4211cc23904f3 0x4762ab811d1abe 0x168c46985b30491 0x299a00bc17f002e)))))) (q (q (q (q (w 0x4334457424992a6 0x274446982838aae 0xa8616e8a14851b 0xa840a186b12329) (w 0x15cc53d918f1806 0xf0474087e30fce 0x2c6c58188608543 0x155c68a8ca30dd6)) (q (w 0x68c15042a7855e 0x27040d1c9ab13f6 0xaa40b688f08553 0xa3415382b30cf2) (w 0x27442d385b50b46 0x281c2dc88d30b62 0xa0a0b6c2af002e 0x68e4e889c10346))) (q (q (w 0xa3638c86830041 0x3e4c14680710041 0x1b8c2ab85f91e06 0x68c478897720c2) (w 0x5b43a0806513a2 0x16d42d389d111a6 0x168c50385b10b72 0x8600b85f90836)) (q (w 0x2afc038c6cd0d4d 0x5c0db85b102db 0xa3602091388347 0x4348688ae70c51) (w 0x27d436681e68553 0x6dc0d189d30082 0xaa200bc0170042 0x1b52010d0d1029e)))) (q (w 0x67a0d1c68d181e 0x6940b6419fa206 0x5b62d186ed0b62 0x180c0d2cf1d105d) (w 0xc6c290807520de 0xaec50189c10c82 0x1e79c7a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1761401),(4,596752086557571361566973108276),(5,14631420108),(7,12953264180),(8,9335133488917090214041),(9,5903674262249337397300),(10,633901773564549400448321781800),(11,64984190459764303940984872),(13,27807507699132040675926021),(14,8296317647994327530687072294838290),(15,1736825),(16,18777495586349680134716477049340633092),(19,52291945309536319553208360),(20,1032479775828377674836450181164),(23,16107864185),(24,64080447983982726102556724),(26,136353737678968),(27,7416298264146329247796),(28,136905304703031),(30,1080982120082587780),(31,77682818931132251730288692),(32,2040039),(34,1950094376336465940),(35,119996218102232281298157586),(36,9961593105865477586959),(37,7932816108158431928453),(38,14295834777),(39,7674638256168252833927),(42,1116976829288087638),(43,113260906021007),(44,16174981321),(45,1040455223410761890),(46,1117009819066105908),(47,8486398591398317195304),(48,2287643984011888607252),(50,1135043459835043960),(53,139103322169557),(56,1135023661242916957),(57,381157461907920915868814724106337302814740),(59,391859900516638745),(60,16980516957),(61,626459623230327427493937692812),(62,4888588138900140073680389195046952),(64,84121834545192),(65,9150553418602596302968),(66,110510113611816),(68,79723788017704),(70,84121834528808),(72,110510113595432),(73,84122371432488),(74,1261038134314082312),(75,7416460413525399052328),(76,110511187370024),(77,500916249433725888358710319855722331242540),(78,1040449724912705576),(79,7379382258549992243241),(81,5517478972235631742642921981149188),(83,8855477610603995635764),(87,1080990918591586436),(88,1080987620459790493),(89,4888575746503794659020376374313012),(90,569520428081687577724527771700),(93,500948818298362259051729536983961501507613),(94,132505447014564),(96,4868318109604165922084120947654791),(100,39881261936551304618451157678952611880),(101,5071174391477757645238589965074566),(103,702645110458204181),(104,990879339733262483),(105,118211795820596),(106,968391031363526813),(108,46525048839010822730986271454626201604),(112,58492522495128632829198984850239201311),(114,8043748807169063231636),(116,132506252337342),(117,5111763977042887692607546422886441),(118,99136086640978047539683335),(119,72542485981398117366243380),(120,42041703716997637884468443067127570472),(121,1153058959668330695),(122,16711688232),(124,1393950400152250736599993011086535905322967060),(127,11073388584),(129,16107044967),(131,72542670448838854461759540),(135,1032552009625782555438439956524),(138,6936777502618954014772),(139,596752993067360545410701729928),(141,84122639949876),(142,8523364153081954738308),(143,8855509139100525920446),(144,77682819030195499271618612),(145,117107988783156),(147,86321931657268),(149,84122639835188),(151,1080990918592077977),(152,1130498624762978356),(153,16108011632),(154,117108525670452),(155,117107988668468),(156,8855477610052696006815),(158,127008761045127),(159,1139534415212847257),(163,801735851965055028),(166,11512965616792089505030212423438937672189423569071324986279695859981778965),(168,7010478906672111853710),(172,1017933926738911284),(173,284383374490709483017567952372610797999171545051021353),(174,10331145072308509679624),(176,132506252443856),(179,1040448621709934632),(182,968342647415251037),(184,2213847993370768736264),(189,132506655138007),(190,8855477610603995472025),(191,16980582493),(192,136897520140352),(193,9445818456957498138777),(194,132506654859305),(195,68010121093121211617968230),(198,828753601908244520),(202,7464738856965577608178035170025497),(203,9335137998564366975140),(204,129755526504488),(205,2765553761415980091263602915839263039631319053),(207,74962293187201911955824760),(208,66194666085139491557875764),(209,16712081532),(210,874017102205103901190847111176),(212,990912328974688415),(213,140754468741339),(214,1139537713747796008),(215,16980517089),(216,116010960257179),(217,77380107928421827247038610),(219,14430150749),(220,623994323872359171437967605800),(223,1085491219684565032),(224,1481734860644581396),(225,446468079780808867878734050117595882135570),(227,29233467442513660527074921914053893508524859924500),(228,235299515310100),(229,1139543212849496240),(231,118211795795991),(232,131956026753228),(233,127007888285736),(234,58488567378209362339718681320772435999),(236,626464157218677831915835392145),(237,9150553449938811912312),(241,794789545334485120562950823961),(242,20771479608895619210494630798643372052),(243,2821381864280240527908723732348593245887209497),(245,15436283928),(249,9150575970689754538104),(250,1260136398396093835943508669747035071762915353),(251,262466260059102798556430442500),(252,9445872508401041989845),(253,84566322259472694372942767884441747489040233012650009),(255,589386673502175336411990920469667542777860),(256,968389381894430873),(258,470469204716153676760165302404),(259,48967362466157735038820404),(266,132506655137998),(267,968387732291444889),(270,1013430875927601297),(271,9445818456958840610975),(276,1139534415212593302),(278,72844901921767358175920288),(279,139103724740809),(280,1639378441399296044),(282,15089819494550180372486),(283,22065294554938933353062422),(284,9150621005580275163241),(285,126458870366263),(286,1040449725181534249),(287,11806425149669825126431),(288,1153054009718054952),(290,89464532510094128935411720),(291,14362288182),(292,64987621819906833163255861),(293,1315075283132653572),(294,16980582620),(295,846779546632224820),(296,123709488275657),(297,11611185192),(298,6936804518167793008680),(299,1002837821204430749560088313887),(300,11074052136),(301,589387837002651768096357378661672804204548),(302,11611185204),(303,138002468020357),(304,11074052148),(305,4103681523495894850068501014635214284526198825),(309,2150098843603716459575852614696964),(311,1711436584052023349),(312,136901613223976),(313,5903674262249538723981),(314,96218475716648),(315,127005338427432),(316,136353737015368),(317,1139543212379766984),(318,14429708435),(319,126455515504777),(320,1116998273119723561),(321,74961518351890469444583448),(324,122414069795498687861932036),(325,18610672720312785016853357644136726537),(326,138555176222775),(327,10330559527381406785553),(328,1135039063399112893),(329,563000534513197081),(330,20771155055677524580056668564432822276),(331,1080982122162962564),(332,9150670494044522881063),(333,15436791862),(334,828759099600830504),(335,792724804889280552),(336,1393940870750453478199875775019644083323002905),(337,563000535318700080),(338,828759099466383400),(339,74961518351890472397676664),(342,1080944184649654312),(343,163),(345,16644882552),(347,3791296842547661545400867877335815178665639940),(348,102266259734690),(349,139102651064521),(351,1265580220942393389),(353,72846303982416546102673448),(354,139104395894946),(360,4612122911576070422557),(364,1067454278367510568),(365,2535581006945450569919611258986521),(367,39881383643390443759082513017571754120),(371,3579051189256885346329),(375,20771337609743357579739415999789916185),(376,106390084321065885277790281),(377,69520835587228885513928863),(381,105014568730665),(382,8523413693780924285071),(383,58491711169031809867253138237641973785),(384,14429773959),(386,1040442024640192552),(391,1013430877068796064),(394,14610330271413866733609),(401,106114751782952),(402,97318524297256),(403,132503030849576),(406,1085469776657268881),(407,106114751766568),(409,129755525840936),(410,9335137989766125912128),(412,34155733486838724384227369),(413,106114751537192),(414,132504104607784),(415,132503030603816),(417,8855301943827497320489),(418,12550823988),(419,12013690932),(420,34155733486817281222803473),(421,279802257308586338092723707929),(422,123709689569481),(424,8053940326),(429,1265573624208392265),(430,103916265431092),(432,12544848943885073162265),(433,98417364869172),(435,8781690634857772212399),(436,136905305628891),(437,846777896962129972),(438,846777896961998900),(439,828760198978109492),(440,846774597487591476),(441,846777896022474804),(442,95668719894569),(445,106115287646248),(446,1139543210366345404),(447,69288544843961804434336991581724803076),(448,101715093651496),(449,106115556941876),(450,136901614051380),(451,279805582297348167637781389332),(452,136902151184424),(454,16711360552),(455,864792843481686057),(456,9798992004),(457,1116994422614433833),(458,1116998273120534569),(462,9445818463005751959728),(463,6789108968389319204997),(464,7564070381167729320071),(467,1085491220020060320),(468,8301958157964865118341),(470,138004213194956),(484,11363433064927097757716),(487,594276206368324641823946588292),(489,869298643609600157),(491,842263300809064500),(492,139100906020916),(493,623994323171292798251346698293),(494,16472635357610520508363116606157400818539708194265003578433561),(495,1153058960272392398),(496,139101174472756),(500,103915459944500),(501,139100905906228),(502,139100905775156),(503,1139514621251829917),(504,9298023808194401632309),(505,1441187618913329169),(515,35727302755264309595912663932559482932),(516,32038858770779428822024222),(518,106115691282594),(519,869299742987010207),(520,1585320401457307733),(522,5192923322088764118788450855149725),(533,1153052359444078753),(534,4095636594410358423596),(538,13577312601638340780073),(542,62870525909568882736169000),(543,77378373754336013234470952),(544,633893309312767021186458820648),(546,67),(548,633901168695811223512527069384),(549,16644833376),(551,950348591616016516),(557,1459212463857246212),(565,3394583755666615509017),(566,1153053461505999038),(571,12027736550504854511622),(573,136903896260808),(577,8892371085553717116968),(582,47525620728998080338900395145918824462),(584,202861573210120),(586,732891938021799531370334461990),(588,136896043286552),(591,1035946125889749192),(593,16644243480),(594,72544072527512889412976680),(595,124258908332084),(596,1878051627853062169),(597,1139534411655798836),(599,16980516927),(600,8855477605105497481256),(601,936859236700463144),(604,15053020595190753755202),(606,6896281736338511092680586571612185),(607,58337201673478512206553230),(608,828760198508224564),(609,932334193106534532),(610,1878069768452743188),(612,7708107968795214563182757821292597),(613,8486515702033475444889),(614,77380513806355788266602658),(616,102767402377213166832230452),(617,1085469776657268776),(621,72544072541028086879649945),(630,127008022716548),(632,5192923331761462150471320662720669),(637,74959156740740544735682582),(641,139101979771037),(642,8523364146485623144488),(644,522459663867091640850098307217),(646,126457260597391),(654,940933566386292390880713711624),(660,2271892346101135253292025345753104),(665,14429659283),(667,1139543210366091421),(674,4612100396326914007069),(676,2109610781212800345787967090106385),(682,1585335794821455903),(684,1085494518219284656),(685,227806659595640129534912806932),(688,132507057528994),(692,1085494518219284520),(695,124257967702056),(696,72846082373759442560811048),(699,139103321989175),(702,9335070435223771766837),(703,981897982155620454),(705,1753143),(706,968380033428332691),(715,990910129816969349),(719,120410818715796),(726,1071983719337214118),(733,1711436585461522509),(735,2515281262251981731506388558430236),(736,9445746396066267922592),(737,16980435169),(738,9150242665829321605160),(741,1153060607525929117),(746,2535581006945266016906080780754964),(748,10330505473188882989061),(754,1135030266232471708),(755,1080984321119551632),(759,479164098140114835557433659434000065962004),(763,262472003637517751443241058334),(774,9335133491666540036253),(776,77380403053817254934454392),(778,968386083560874137),(779,460569311695856328558663598120),(786,16711688345),(791,968391028141760564),(802,76171181978181916681084968),(803,62870599701049876713406504),(805,136349642842136),(806,1878047777884643353),(807,138000387637410),(809,5866753748655930482821),(810,563012082338471996),(820,139103388934184),(823,1135039063399170220),(827,118210990170247),(829,1013428127953821748),(830,77380587593332082232271010),(832,1153054010859233440),(837,1080995317645164718),(839,828752501658509364),(841,15385147560759206092853),(844,37782510914143668339417108),(847,37782068057164716215312404),(850,139104395993293),(851,1135023660840230966),(852,99136086640987943144570948),(869,1884247),(876,1589821251701121029),(879,140754199715892),(881,120410818732189),(885,8080642295316146831517),(888,16644735060),(891,563009332753899549),(892,126458535796936),(895,72544072541030836262379668),(898,77380144655277887897870399),(902,74962108719762272894812280),(903,8892060312989568761896),(906,16711942240),(914,4612068857383009550348),(920,15033368672),(923,279805581411868421654376161305),(925,828757449729155124),(926,954848889419833398),(929,544758000333796956032067608629),(930,34155954726160522683949078),(932,229252201357332),(934,1751958533056086060),(935,1823994134176776196),(936,270245116378267668),(937,1842008532686258180),(938,34154847844943360432480276),(939,8486331026406911295528),(940,64987510905215622763061273),(942,68725181423645),(943,3547445),(944,851275997957562420),(945,123708011643039),(947,127008761372879),(948,3350797),(949,3350799),(950,3481873),(952,2150175606465101724096830399414301),(953,846777894210412596),(956,212945636025492529259076435972),(961,3514649),(962,176478126571600),(966,3416349),(967,3394471154679204233236),(968,3514653),(969,3547421),(970,3383583),(971,3547423),(972,1085494518957334568),(973,3252517),(978,2629913),(979,163283987038288),(980,3481897),(982,3547433),(984,84122438541352),(985,2398346971949840908308),(986,14352044320389790793794),(990,99135754491495030840434713),(992,2398355979149095649300),(1000,3547447),(1001,14942340130748496445506),(1002,1787975236655292420),(1003,307041168527758110209454997532),(1012,3547457),(1013,3252551),(1015,67963434172373460583078148600001634325),(1016,9445872477611964604468),(1018,9445768911864508981407),(1020,12138466566639385706544),(1021,3481929),(1024,64987289931640292439728278),(1025,1711506409751666741),(1028,1139514621251829812),(1029,12986944727638216351775),(1032,563000536660877341),(1035,2398355982998929981462),(1037,15973441695),(1038,6789117975588439728263),(1040,5608481308422950846488),(1041,14227923028),(1045,1022420481855488052),(1049,435607954788799593032101026912852355833881),(1050,7674638256168252850309),(1053,1589824000480419869),(1057,1013430327111311517),(1058,3481969),(1059,1022418281489924148),(1062,7121172883013231869992),(1070,7121271961105254645893),(1071,968361341596360756),(1072,1117012568181407864),(1076,382841706011557917),(1078,1585329197751590943),(1080,4612122914324513988633),(1081,8117535783463230349364),(1087,1017926229218082952),(1088,1139542110049198132),(1096,4868310679848752855424879813697588),(1098,10330559517485802184729),(1101,8892235973167789916319),(1106,1135012671898640437),(1109,1153060606586691772),(1117,14430027955),(1125,72844311508854062303027252),(1127,5111711971772292256281481385705525),(1132,6789122479187865673780),(1133,7859209280796557885492),(1137,16711688244),(1141,1085471975814823988),(1146,1139534415213011092),(1147,623989487689469876100127727749),(1149,138554573168781),(1151,124258303909940),(1153,9445872477611091984436),(1154,1153054010859290831),(1155,900806791725064255),(1156,132506252443855),(1158,1153060609002791125),(1161,6420241645857945133108),(1162,37480722203628425615786028),(1164,1711436583582441549),(1169,563012082002829357),(1175,846777895552704564),(1176,16980582641),(1177,1139527816062410804),(1181,1139511871331786804),(1182,1013430876330582176),(1183,633900262296355693400549163060),(1185,139104395477044),(1186,12987070839973862776861),(1188,75566387090065758589608086),(1189,9150296695275450998807),(1191,7140101458947501073167453675315225),(1192,11806479192865823432752),(1197,127008023060519),(1201,14698602646),(1209,3579091739246523285552),(1225,990910129816969369),(1226,99136086640987943144554504),(1230,3579051193653321211912),(1232,31435650392705809278074888),(1233,139104395583647),(1234,17181941950),(1238,1116972980930379896),(1240,869296994543485073),(1243,959370087072161844),(1246,13614165527149926465544),(1259,16711860310),(1260,1062973770631782452),(1271,84627943648308485461057558),(1275,1387177409069359124),(1278,16980385982),(1280,186926976696405),(1284,1441187618913443871),(1286,176480005619772),(1287,1783483730447679532),(1288,2892057),(1289,1080950232232017972),(1291,140754468847806),(1295,3579082728199984422941),(1297,3383607),(1299,3416445),(1300,6936804515419081547828),(1304,131401304367238),(1307,9150490359409638965264),(1308,544759509646406076895413289100),(1309,34155733486834874482630676),(1311,118211594150041),(1313,9445818456958303461533),(1316,77682670870730423319306313),(1317,138548733771828),(1318,126456656355462),(1319,833231906056503320),(1321,138546787024920),(1322,9150310206077084893214),(1324,38386022452822518765463580648129372213),(1329,2072825),(1330,77378373754327766762922036),(1331,14430150806),(1332,959370085729984564),(1334,140754267152543),(1335,141295566651456),(1337,3416405),(1338,13023838211936606199833),(1340,127008023060646),(1341,3514721),(1342,34154847921514999659569172),(1343,34155733495842075348271145),(1344,2629941),(1347,229251731456020),(1360,61151627840759840220177423281523654704),(1361,1153060609002799292),(1362,262470492037476332793191841836),(1364,132506654711860),(1365,990909030104014900),(1367,7933005284632488460420),(1368,120960709206164),(1369,1013416029701980302),(1370,14647012062339038109700),(1372,175934678769712),(1375,116556286443604),(1378,3416373),(1379,9445872508949925167261),(1384,1265580220472336404),(1386,3514709),(1387,16980582584),(1389,446499651663900788226638423720145010892808),(1392,1139531666702352538),(1393,1080985420899664029),(1402,12581147876616525348872),(1403,563000534983155732),(1405,4612100382582011887636),(1406,84633957858870501090467860),(1407,1261037034399662085),(1408,14698602694),(1410,3449161),(1412,2398346975800010727444),(1413,29233155004771096251301176074476658078233057705990),(1414,1878125300434313308),(1415,7933032301282316247190),(1418,118211795386501),(1419,127008023109833),(1420,15973703870),(1423,8855455092055700259016),(1424,828754151395762311),(1425,118211795869897),(1427,126458064961591),(1428,123314344747336099095494722),(1430,119860593467525),(1431,563000535318773820),(1433,257513593465923043311625748505),(1437,77380144655275689210273949),(1438,138555176222816),(1439,66498779337604652276875317),(1441,1139543211977121980),(1443,1441220604597764125),(1444,1015895),(1453,99135754491495030840303621),(1455,208923115102268),(1456,1153054010859184288),(1457,229256563753020),(1458,194072191664188),(1459,563003285909930044),(1461,1139537712271302818),(1462,14021056844145768497237),(1463,228704928890960),(1465,1040449725517127830),(1467,477897147109524877472645136524),(1469,1139531116677685405),(1471,139103389196452),(1477,532377689667675874589113917465),(1480,229254349103124),(1482,34155733486834876093546556),(1483,3579091739246523301948),(1484,10330505474288394600455),(1489,14362280022),(1490,69823768085953089964859545),(1491,292768064666509332),(1493,1585329197751697481),(1500,414377896640167956),(1502,4612122918174146961461),(1503,3514697),(1505,279803768023161519357078847496),(1507,3547417),(1509,1753174),(1512,8338666980381257539604),(1513,4612100396326712680473),(1514,1787965337157812228),(1516,563000535318700052),(1519,124257968619629),(1520,208923115102300),(1521,842261101920100502),(1523,1153060609606951100),(1526,4612100385331260760081),(1529,127008760733831),(1532,99136086609449551411879961),(1537,14610298737421724516418),(1538,1878069767647240212),(1539,16643981415),(1541,202866405638224),(1542,34156139369260889183748144),(1547,99139185693982980500168729),(1548,8117414155484079988869),(1549,3579051200253008257044),(1550,562979092425809928),(1555,126456722620471),(1557,34155733401264832295149588),(1560,1139548159443697837),(1563,3579082725447514095624),(1564,139103388934308),(1565,186930197864468),(1567,7010483411371720622227),(1571,31433842382078812268707848),(1574,680094126972280852),(1575,154487558414356),(1576,5030552625516973389041000359534712),(1577,1261038134985170951),(1584,8781582534722819711121),(1585,1085494516742758562),(1589,1072087508416986776079123554312),(1590,1139543209829343394),(1591,562996686222499865),(1594,1134992872366907446),(1601,1441214007528095785),(1610,1585320401255964703),(1612,3394583745769534332948),(1613,16980123807),(1616,120410953269398),(1619,539799287967762446625228865678),(1620,14428987415),(1621,62871559003799854209179781),(1623,9445602263833278406813),(1627,1261048030589820950),(1628,1585335794821406800),(1629,89464311009554755215458329),(1630,9150553421901131186296),(1633,16980517102),(1636,1396146124343336982),(1638,1711436584052072507),(1647,990910129817288852),(1648,99139259480959275338375193),(1651,1441220604597854239),(1654,990910129816248341),(1655,1040449725718405270),(1656,279805883348067319445595521032),(1661,76170591758968490734878868),(1663,14647097636781151133702),(1665,72845418376549429549342860),(1666,8043748802220925706402),(1668,1085473623941308573),(1671,122113314174702019548758057),(1673,14430150854),(1675,118211795796118),(1676,34155991763780352061521928),(1677,34155733486834873408847880),(1678,9335169515514481582200),(1680,132504104566946),(1681,31435023117832309941911560),(1683,127008023158985),(1684,614066016483056349791312355348),(1686,968389379210018962),(1689,140753596367067),(1690,1153054007302045855),(1691,4612068860133533540381),(1692,563003284097843229),(1693,2287643984011888607240),(1694,2398324448454548594696),(1695,2040049),(1696,37780961243513094387474440),(1698,31433842382079911780335624),(1699,18777455051249496808386898365258080264),(1700,1387177410411536413),(1706,118211593429015),(1709,1040449724711485590),(1711,1040449725516685447),(1717,1085478024403624071),(1731,14430126151),(1733,11437274089914821238809),(1741,64985666478546918411731078),(1743,1035942826683719814),(1746,139102516682909),(1747,1878069769794920477),(1748,4612122919273994035229),(1750,6789122479188067098757),(1751,81304430810679363213336642),(1752,7785431311701242953865),(1755,34156213156237184021954608),(1757,828750302635262087),(1763,15839584420),(1767,120960709206212),(1768,477902286077402023408285507729),(1769,10478448742390829391892),(1771,9445818463006959935664),(1772,14020966716625669070893),(1774,1531276106215890964),(1775,137454457340082),(1776,1135024217307185224),(1777,120960574963845),(1780,1441187618577842207),(1781,12544222866020157857817),(1782,140753663148207),(1783,1153017722612998294),(1784,1153054010859290825),(1790,1085494518890553545),(1791,140754267545831),(1793,118211795476633),(1798,1387155418836803613),(1804,76473782525628771802038429),(1805,123709018349728),(1811,120960709206217),(1812,127008023134415),(1814,1441187619047546897),(1815,1013430876397641885),(1818,14430126215),(1819,118211392823431),(1820,14430150791),(1821,11363757346092111798297),(1822,16980517084),(1824,1441214007528095761),(1826,16712081633),(1827,139104396001444),(1829,1261048029516054545),(1832,1139528917520195737),(1837,16846086279),(1842,102764598314480282393870421),(1846,120960977617050),(1849,1013424279126270109),(1850,14698602631),(1853,1135039063399170237),(1854,132506655056073),(1855,111225344864159681416273961),(1856,1441220604597878837),(1869,140754468700322),(1870,1878069770264682541),(1871,131957436235919),(1874,16980582638),(1875,139104396042404),(1878,118211795820692),(1880,9335178530961348853917),(1882,1017930077441392789),(1883,8338666993577611722837),(1885,1585320401322975249),(1886,1753209),(1888,1017926229218066568),(1890,1585329197751640141),(1893,3394583751268568899604),(1894,237502900961340),(1895,137454457053343),(1896,136353804124215),(1897,16644751480),(1898,2031830),(1901,139103322210466),(1902,9150292209824074612856),(1904,3136239260595290284057),(1910,968361891083747463),(1916,130307229065376),(1921,1040449725516734599),(1922,93695551328666361425813529),(1924,954875284611965077),(1926,1139534415213011077),(1927,15089914069593136472110),(1928,4612122914324849532953),(1932,118210788843673),(1933,89464347903039054343864345),(1934,1072087508490764745174706987016),(1938,76473413541208803838730374),(1940,122113314174702019414540329),(1948,123622995615123215393153049),(1954,193528878342224),(1960,11363487112520941248532),(1967,139103724904623),(1970,4612122914325856165917),(1971,14905446628856175190060),(1978,1711436583985127484),(1980,105014904504479),(1984,14020088505352482988085),(1987,1878069769794723865),(1989,1153016073345556630),(1993,1080981019094589574),(2004,2213847999418284015624),(2006,9150287705672744869909),(2008,76171181955672715442585733),(2010,138553901154391),(2013,9150598491985956544632),(2014,9150598490336890331256),(2016,2031703),(2020,4612122914322164924436),(2023,34154847921516098097430545),(2025,137452846563503),(2026,2040033),(2027,76171182090807096301387908),(2029,139103724904655),(2030,132504910110884),(2034,4612172453920750608413),(2037,75566719199002082642485398),(2041,1013430876330262673),(2045,1585329197751697425),(2046,2150098845719631791801134525636612),(2047,34154847921514998585786385),(2048,9445818456958840709280),(2049,77380587431177754084917405),(2051,1878047778220187677),(2052,1265562078530674713),(2056,9335169517714511872120),(2058,2072769),(2059,99136086609449551411879953),(2069,62569327476838052316414088),(2070,1261055727171215367),(2073,122113314206249757130080309),(2074,1139523419156750481),(2075,74959046177398833338679416),(2076,137454054547615),(2077,1080990367828746281),(2089,4169401060404111065105),(2093,126454038192152),(2095,8486204919017993052181),(2096,136354877866039),(2107,137454457315518),(2108,16711360564),(2114,119861063303365),(2115,7268526131177983385617),(2116,9224362942036186472595),(2120,62870046294216368882516103),(2121,594279229051831100961706999952),(2126,1315075283132653581),(2128,9150485859658302169097),(2129,105565935476894),(2133,1261089810957910024),(2134,7342659913237203697799),(2136,1585320400316342301),(2142,122113314206249757130022941),(2146,15089733919008555704326),(2155,1013430875927584913),(2157,1157564208629350464),(2163,1261054628464893974),(2167,4612122903329061986333),(2168,10330424401798923231249),(2172,62871558931741709610090631),(2175,1585335794821341257),(2176,29319919473868719998050326),(2177,132506655056079),(2179,7637744768020833730696),(2180,4612194978517769330748),(2183,34156213124698790678741033),(2184,29319845655362830996938769),(2185,96718677764131257546350633),(2195,1121528813467697359),(2204,138553901154359),(2220,3579082725447514112020),(2221,8523382168584002486419),(2224,14647043593583743614985),(2228,140751918473423),(2231,623989487578789411657870393492),(2233,16980123810),(2234,1878069770600488980),(2235,16980517071),(2239,118211795427461),(2242,968391028745871492),(2244,990910129816895621),(2246,1010191112170186327141122588703),(2248,139104395952290),(2256,1062973771504853198),(2257,9298276022415904407605),(2258,139104865665144),(2267,139103321735325),(2269,9150598491986426708088),(2277,139103322210464),(2293,17181663422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136426f87f90f79 0x17cc320831b0b7e 0x79c50185fb0bda 0x27ec00b85a32322) (w 0x15940b68a071356 0xabc4f98d271382 0x194484388868553 0x3e4c70c81d919be)) (q (w 0x46443708a030272 0x349c4e085f90836 0x23c415785571e06 0x5c2d189f30552) (w 0xaa6469816d140e 0x3c7466f87ff182d 0x17ec18d838701ee 0x168c8c881e71406))) (q (q (w 0x18ec03a816d140e 0xaa44e082af002e 0x320c50141e7806a 0x90c3c18ea70fce) (w 0x270403a8fa902f2 0x33ba154c105077e 0x5bc1548ab10e86 0x280a154c1b50aae)) (q (w 0x27041c382ab9c7a 0x41415489f3006a 0x281c00b85a303ce 0x196c1b041e782da) (w 0xec413142a98c26 0xaa450186411906 0x1e0c53988450fce 0x270457e877d0f02)))) (q (q (q (w 0x2b82154c10d0bf2 0x1d9c005855d0afa 0xaa4117c613045e 0x281c0f389d113e6) (w 0x79e2d1801702da 0x79a154c2af0a6d 0x19cc48a41e7980e 0x21141e4869d1cfe)) (q (w 0x320c3f087e5158a 0x18ec1df831b0a42 0x27044d582ab0563 0x281c72888d3006a) (w 0x4742db85a913e6 0x15e46f188d301ee 0x168c4e885571ca2 0x22bc0b68a07002e))) (q (q (w 0x53441242ab83ce 0x29fc30183b1069e 0x270429086410aca 0x79c45782ab0ace) (w 0x5360b68a07002e 0x67440e839f0721 0x88405581d70502 0x1a1c1b3419d82c6)) (q (w 0x21840688ca7090a 0x76415a80c3033a 0xabc3098b7b02c6 0x1ffc0348f1c81a3) (w 0x17cc59487ef046a 0x221c06888f1029a 0x168c07b85670a92 0x281c4d589fb0836))))) (q (q (q (q (w 0x234c0f388af02da 0x1904155831b0b66 0x280c4e08521002e 0x20a4422826281a3) (w 0x17e453f86030762 0x53650185210c82 0x2b144228f510135 0x26e18d87e10fca)) (q (w 0x320c21184011e1d 0x5342f98b290136 0x16944d589fb0b46 0x1484320831b0b5e) (w 0xae204dca071406 0x4e45f183ef1862 0x106c2d182af0dc2 0x16cc4698a070bf2))) (q (q (w 0x26c478820d02c6 0x5b400b89c101a2 0x16cc46981e7115e 0x8bc4f9409b8556) (w 0x5b450385a30136 0x1e4503409b93e6 0x1e6603809b02da 0x1040b6817f13e9)) (q (w 0x9344e9409b80f2 0x5b42d180f71562 0x389c4e140d180f2 0x2ac409488b1070e) (w 0x168c1268a0513a6 0x16a41588de0829b 0x274c46a8dcf0b6e 0x5342d189af140a)))) (q (q (q (w 0x5c2d180d1049a 0x5e04d807902da 0x3460bf856500e1 0x7d420083fb03f5) (w 0x34400b414d8a32 0x1e40d1809b00f2 0x378c124401782da 0x11ea03cc5571562)) (q (w 0xf7a04dc7391be2 0x181c1a691690892 0x542068c72706d2 0x233c15c8f790186) (w 0x5b6157820f17c6 0x3420bfc0170e29 0x14f40b040d18082 0x344893809b0016))) (q (q (w 0x3462d1817f0137 0x2d0c39981cd0d01 0x3e4c2bc417f91ea 0x14f41d68dfe833b) (w 0x24240b0872b093e 0x155c2d18e35033a 0x3444f489d104a2 0x290c0054161802e)) (q (w 0x67610983a70e56 0x56a0d1c2af236d 0x19040ca83dd048a 0x221c10e89c100ea) (w 0x18844d589fb1c82 0x1fec3d485ab0782 0x1d7c43387c3108a 0x1f8488983fd07f2)))))) (q (q (q (q (q (w 0x68c5038e3b158a 0x67415989771406 0x22bc0b085a31086 0x56e068801713d2) (w 0x1c847ed8f5f0829 0x84c421860d13fa 0x2d7c2794195855e 0x7360058cbd165a)) (q (w 0x94c3358c3b0c3d 0x2b5443381cd02da 0x2ac71d87c50ebe 0x184c7de87670016) (w 0x106c1598fff110e 0xc3c4e083c1021a 0x6545038a030426 0x56c4578843033a))) (q (q (w 0x3444f481610b46 0x46dc4f4415b802e 0x5b615780d1002e 0x281c1e08b0912ed) (w 0x4340ad88f102da 0x56e06888af02c2 0x281c4fb8a8112a1 0xfdc07b81c51d62)) (q (w 0xbcc7768e5b0406 0xc7c52c8d9f0a1a 0x221c29e8ef91406 0x258c1a68fbd0016) (w 0x3c640b18609127a 0x58615782250836 0x56c112872b0c15 0x3442d1801713d2)))) (q (q (q (w 0x3b741408dac82db 0x3ef437c8e75015e 0x656112860921ae 0x23c01685e71471) (w 0x3dc4f98191015e 0xa044bb89f70d9a 0x221c1f987e1158a 0x472c50383c1032a)) (q (w 0x5b40b0841b0a66 0x27a40ad82250c12 0xb62d1801701a2 0x22941f880cd004d) (w 0x69c0578c19014a 0x157473686f91cea 0x182486b8ff31f7a 0x14cc3d882252396))) (q (q (w 0x184c3b3854e804f 0xea436689f300b6 0x2c2407b8eed0722 0x472c50383c1004e) (w 0x182401689770a66 0x8940b088f102da 0x27a420d85a302b6 0xb6157801701a2)) (q (w 0x1a940d589050015 0x1ccc00a408f8e66 0x56e70689d0819b 0x27420b6c2af1db5) (w 0x281c03cc5bd00f2 0x5c4f485a302da 0x646068802d11a6 0x281c2de81f313a1))))) (q (q (q (q (w 0xb4469819102da 0x168c00b80d113d2 0xb63668960802f 0x3462868d9f01ad) (w 0x272206bc04103d5 0xbfa0b6c9f50b62 0x1bb40c0419194f6 0x1c40b64181802e)) (q (w 0x1c540c08041036e 0xae015845a80e3 0x60600b9173131d 0x59a0cec2af00e2) (w 0x234a0b3c5571e06 0x16c44e885b90b2e 0x1c44f4819d140e 0x42b468b41a78b46))) (q (q (w 0x16141088cbd0722 0x4241ab41ab8826 0x28a015c45b0056 0x18d423b80010172) (w 0x1fec0158995093a 0x1df43c08ac50eda 0x124c44390a11c96 0x2b1401540018296)) (q (w 0x1764036877d1a46 0x1df41258a868147 0x43143a881730796 0x28c22d8d2300ce) (w 0x468437390888147 0x36c15688fb0156 0x1d9c17e8b1f05be 0xcec05182390c26)))) (q (q (q (w 0x16040a58001044e 0x280c4698a071356 0x124c3b489e911e2 0x1e743f687eb13a2) (w 0x1f4c25c87b51806 0x23c44d589fb0be6 0x64f48a030a42 0x168405b819303e1)) (q (w 0x13d443082df0dce 0x431466f84b908d2 0x18c03380f70676 0x392c0bb8173110e) (w 0x180c4178bc70f2e 0x234c4d589fb0002 0x23c40a589d10aae 0x27a450185210926))) (q (q (w 0x19603289c08003 0x169c2da85a30002 0x69c0d588af12ee 0x16c44e885b911a6) (w 0x263c4f4819d140e 0x1532000c071002e 0xb8405e85070152 0x197c12982410d5a)) (q (w 0xa9c690833d07c6 0x16e446982af0e5a 0x67450385b113a2 0x263c00085a313d2) (w 0x6aa000c071002e 0x1fb401540a38b2e 0x17cc3be87b5158a 0x52c8808cb71a46))))))) (q (q (q (q (q (q (w 0x28c478897700ea 0x26ac4fd86410a42 0x27440328a0313a2 0x16d400b898f0b46) (w 0x16c42dc88d30b4e 0x6144f9402b940e 0x25dc1c986cd0876 0x348419b83e30e5a)) (q (w 0xac00b898f055e 0x16e446988af0002 0x1c44f4819d140e 0xae2bb89768003) (w 0x155c2bc8e351f25 0x1c622b8b5a80cb 0x281c2d1807911a5 0x400b898f0056))) (q (q (w 0x1e4115860a80f3 0x5c4c785a30e5e 0x124434d40798002 0x28e03a831d0a4a) (w 0x1e043d487fb15b5 0x1494051867102f2 0x28e3208075063a 0x1e2055c3930ec5)) (q (w 0x600085a30136 0x1e61578181140d 0x16e44e8899311a5 0x168c4f480790b62) (w 0x47415940798002 0x281c2de89d1025a 0x5c4c78001027e 0x27442ab857900f2)))) (q (q (q (w 0x4fc50385a30b7a 0x1e400b898f0002 0x2de39f81828137 0x234c05b817d0565) (w 0x263c00080790136 0xb424c4079802e 0x1e404dc62502de 0x2702000c0170002)) (q (w 0x44e88e272212 0x36ba00bca03079a 0x8c0dd80a10b2a 0x1e4c28f8527058e) (w 0x3d943928da915f6 0x281c1e680171d9a 0x26ac4fd8001202a 0x234c08289e91406))) (q (q (w 0x2eac13c4017915e 0xf340828749104a 0x40542f28a070047 0x22bc00088d3002e) (w 0x34a200bca0313d2 0x274408680011936 0x25dc45780171b4a 0x2eac36c829480f3)) (q (w 0x16140b340a18a42 0xde4176848c816f 0x45843c38a0f080a 0x289c74e817704de) (w 0x3ec3e88bc70f2e 0x2eac8ac882f104a 0x270205cc14b0a42 0x2dc47880b91a4e))))) (q (q (q (q (w 0x280c4d589fb0002 0x15a05bc8af036a 0x2c3c1048d5b0192 0x1614209847f1942) (w 0x16141828c4d0422 0x2844e08d29021a 0x405b89d1021a 0x5c83088af1406)) (q (w 0x25dc4f48079140e 0x115c036899c802f 0x1e61d8837c80af 0x5c366856913e5) (w 0x1724005401792ee 0x148c61b40a18bb6 0x2de4e088872142 0x2e61dc83cb141d))) (q (q (w 0x2c8c37585db0015 0x2c2a05ec2af054e 0x53c0a287e9178e 0x2e548ac882f07fa) (w 0x2bfa064c5211756 0x2e44010877d0036 0x281a00dc105077e 0x6c4e880230576)) (q (w 0xefc08280c91382 0x22bc4d589fb0002 0x3d9c819401b9406 0x2e640a2806d0e9e) (w 0x14848ac804502f2 0x2eac4178bc70fd2 0x414c1bb8e4a8047 0x2eac4178bc7110e)))) (q (q (q (w 0x3264c78a031382 0x36e2ee80f10565 0x362c366831101b1 0x36c06440f19bd2) (w 0x42407d80f111e2 0x20bc3f487d1178e 0x8c08689d11756 0x27a44c78a031382)) (q (w 0x32600089fb1356 0x281c06dc3c12211 0x280c00089c10192 0x7fa064c9e9131e) (w 0x456441786d9029e 0x43482985271ff6 0x10f432382b881e3 0x18141398be30a26))) (q (q (w 0x83c00c86d9197a 0x53c12d4019855e 0x17dc6ee8bb91032 0x3b142ff86050a32) (w 0x53c144412d821a 0x1fa45e3903321ce 0x2ee2096c12d105e 0xff41de8a0f156a)) (q (w 0x64096802107f2 0x4344d5858103c2 0x27ec50180f1110e 0x3c451b8d290002) (w 0x32401a89d1021a 0x27ec000801b11a6 0x5c4c78a03115e 0x32540a6401993d2)))))) (q (q (q (q (q (w 0x25da00dcec50c0a 0x2bdc50340198032 0x263c1df8001058a 0xabc45788d3020a) (w 0x6ec0cd81bc8043 0x38340a587c50f22 0x401089d109f6 0x234c082898f077e)) (q (w 0x38c3c74021915e 0xb1450340c98ef2 0x38e157877d180a 0x26ac00085810191) (w 0x42c4405918c8193 0x3ff421040f18bfe 0x3c441787e9008a 0x1b406481430ea6))) (q (q (w 0x38c0b981790086 0xefc4d589fb0002 0x3b82021c98f020a 0x3c4450383bf095e) (w 0x234c010804313a2 0x27a44578017131e 0x38f2010c9c10032 0x1b8c03940438bba)) (q (w 0x1d24584877d11e2 0x132430240458782 0x289c3f3882f0bfe 0x1b63be8783178e) (w 0x2c65e82731a05 0x83c08b807d0112 0xa82039c33f0dc6 0x1cc47883ff0bda)))) (q (q (q (w 0x181487f88870a26 0x27ec0008ebb0bfe 0x2d940218a071356 0x281c1e0804501ee) (w 0x27a44c780010086 0x2b1c2a084f0808b 0x1b842e588610cc2 0x2dc503871f22ee)) (q (w 0x1144e8810d1e22 0x27044f4898f0002 0x7b40234045855e 0x202c2aa82a11806) (w 0x11e03685ff21fe 0x64010804512ed 0x2742010c8af002e 0x402c80459d96))) (q (q (w 0x234a02cc105131e 0x281a039c059017a 0x1cc4e88f110552 0x8402c88d3131e) (w 0x5c4f488af0032 0x6651d89c0802f 0x44698105006a 0x280c00b89e9115e)) (q (w 0x6467689a08043 0x2704320852100ea 0x27a445780010bba 0x1f5418a4073802e) (w 0x289c5828f1b0a3a 0x209c1dc834f0f5a 0x2d9c084882f104a 0x27ec00c8bab1342))))) (q (q (q (q (w 0x2704320852100ea 0x5c0008073140e 0x27a401085651406 0xbfa010c035115e) (w 0x4345c8883b0efa 0x1df441282fe80e7 0x326c03988f080fb 0x27ec000875d140e)) (q (w 0x27444f48a031356 0x27bc6548bf880e7 0x27045c8877d0fee 0x274400b8001021a) (w 0x29e2044c9e9115e 0x206c05f8e9f06ea 0x10e46e88329097e 0xabc20982270726))) (q (q (w 0x23c4254807c8193 0x21c41d880890192 0x1cc4699015140e 0x27440868349110e) (w 0x27ec000898f0042 0x5c4f488af1356 0x19040d240739406 0x270400c80751756)) (q (w 0xefc1a540198636 0x2a418183428113 0x1444815820901ba 0x218468280c50a5e) (w 0x40d45bd82af041e 0x439c0bc814100c6 0x221c00c841b189e 0x224469810d0692)))) (q (q (q (w 0x281c00b80011406 0x22bc01089d11e22 0x71a00cc9e900e6 0x20bc3f48bc70ebe) (w 0x43400c88f10036 0x280c039802113a2 0x22bc4d589fb0002 0x5e200cc01713d2)) (q (w 0x5c4e0807501c6 0xd445781050032 0x457b401b91a6 0xf8c1c984428043) (w 0xd041138d210e5a 0x27a44578001016e 0xabc00d8019002e 0x281a039c98f006a))) (q (q (w 0x1d40bc806d0086 0xd44d580011382 0x5c4f488af00e6 0x263a039c01b0032) (w 0xcd2044c2af1a12 0x34ea05bc5dd07ce 0x9bc0ea826b080a 0x2f1c5138e9d105e)) (q (w 0x4240a58cb70efa 0x25dc062c07501f6 0x22447880b7140e 0x26ac4fd80011382) (w 0x2de4f48035131e 0x2f8c1968d0301c9 0x221c10786e304e6 0xf0465b91110282)))))))) (q (q (q (q (q (q (q (w 0x40218a0700da 0x32615789c11356 0x1d3c06ecce71e51 0x32dc41781490fd2) (w 0x281c03683c1008e 0x270406488f10086 0x2f44d589fb0002 0x3dc08480fb016e)) (q (w 0x27a4457801b00e6 0x2bf200dc019002e 0x11e0868043989e 0x4023807905cd) (w 0x27a43ae8a07131e 0x6c4e88017115e 0x106c02c406d8032 0x5c000804700da))) (q (q (w 0x22bc00d89d10032 0x234c044801880b3 0x22544bb406d80b2 0x403688f12012) (w 0x1b6457801b13a2 0x281c00082a9008d 0x164469806d1e22 0x22bc00c801b13a2)) (q (w 0x1ad200bc01713d2 0x161a00cc2af0ac2 0x2f9c68e86b9073a 0xf9c32d8c6d1546) (w 0x414010401b855e 0xac50383cd115e 0x5c2010c8d3002e 0x192023c3cd020a)))) (q (q (q (w 0x16601080170ba2 0x19622b81c100e1 0x34a2036d0a102f1 0x2bdc1d8843f0826) (w 0x2744086872f12ee 0x281c457800100b2 0x263c010822b0056 0x156a010c2af002e)) (q (w 0x22bc08689770296 0x405588f100e3 0x1644e889c1002e 0x1912010c98f0042) (w 0xabc20640598122 0x1e615782b880e7 0x193a044c2af081d 0xabc3b040ab855e))) (q (q (w 0x2f615783d2816f 0x26c2064c2af1011 0xabc22740e3855e 0x3c615784c281cb) (w 0x318a07dc2af1a41 0xabc4654109855e 0x4b615788da822f 0x34220a1c2af1749)) (q (w 0xabc4894149855e 0x53e15784aa829b 0x400a0b3c2af16d5 0xabc8ad4171855e) (w 0x60e15791848303 0x36c20cdc2af1ef1 0xabc74d419d855e 0x6de1578b3a834f))))) (q (q (q (q (w 0x34d20e0c2af0a11 0xabc10341c5855e 0x7361578a58838f 0x8b20eac2af155d) (w 0xabc05941d7855e 0x76615782048167 0x21320f3c2af0e1d 0xabc22041ed855e)) (q (w 0x7ce157889a83e3 0x185a0fac2af09a5 0xabc26641fb855e 0x80e157867c83ff) (w 0x120a02dc2af00b5 0xabc1e74205855e 0x8761578228840f 0x250a0d0c2af0341))) (q (q (w 0x31bc4574227855e 0x8a600b802b140e 0x234c115872f0c21 0x5c12889d10452) (w 0x8b63ae89d08453 0x864c782290041 0x281c000829311a5 0x22bc00b898f0056)) (q (w 0x5d403185708453 0x23c4036814b0152 0xec40a481d72012 0x1a044e8810d15ee) (w 0x281c00082290456 0xcf400b873f0056 0x25dc457898f0042 0xac37b8a0680c7)))) (q (q (q (w 0x234c328825113a2 0xcf46eb860f0456 0x8403185430e7e 0x234a031c017131e) (w 0x1a04478822b1a82 0xac50388af043e 0x5c4c780210e7e 0x6dc60e88d280db)) (q (w 0x1b44e8807111e2 0x281c00089770726 0x263c010873f0056 0x22bc0318075002e) (w 0xcdc00c402b9382 0x8a4115861080c7 0x263c010873f0056 0x1ac0224021802e))) (q (q (w 0x22bc08280170002 0x2bea015c02111a6 0xe6c507879b213a 0x6f45a384210622) (w 0x248c3c887e10376 0xac50381c90e92 0x41450189fb0002 0x8446983bf115e)) (q (w 0x1160d180168057 0x2f4c4e8406d8056 0xf040008b3e80e3 0x5c2e885570042) (w 0x6de503817580e2 0x84000802b00da 0x173c047402b915e 0x1ad419f8886811f)))))) (q (q (q (q (q (w 0x40443be8531051e 0x23c4e880150c9a 0x22bc00b87330cb6 0x5a00ac02b1382) (w 0x545038071037e 0xefc01588af0002 0x33200ac02111a6 0x40db85d702fe)) (q (w 0xac4578021002e 0x10c4e84015802a 0x10e03580168057 0x281c5338141008d) (w 0x234c082802b0086 0x270400a80750002 0x5c0d18015915e 0x22bc00081748057))) (q (q (w 0xac50380150042 0x5c0d7806c802b 0x9426e81f68057 0x10840dd81bd0736) (w 0xc7c18887e10f22 0x21a42a28da70392 0xefc4fd8a031246 0x37f41594025940e)) (q (w 0x11e5ec8a068087 0x43401080010056 0x5c00a825113a2 0x401c3f0402b915e) (w 0x280c1df802b1906 0x5412889d111a6 0x540218021002e 0x4340238045002e)))) (q (q (q (w 0x8400a825113a2 0x5600088af002e 0x418200bc1810721 0x40544c740218c42) (w 0x1be447b80828057 0x45ba021c55714ce 0x52022c083023a 0x45fc02240438086)) (q (w 0x8b400a85570086 0xae469802b140e 0x136c27284e30e19 0x59c58088611156) (w 0xacc23f8a6f162e 0x54015898f0dda 0x13440889d08087 0x11600a88d30002))) (q (q (w 0x2c5c580823d10c1 0x10c0228a06808f 0x4bc4e8402b8056 0x14841598a1f0087) (w 0x280c00a80011382 0x82a022c9e911a6 0x1c6c0dd8e9f0326 0x1b841fb879102c6)) (q (w 0x945d387c511e2 0x27440888e0d1612 0xefc00a8001006a 0x234c015804512ee) (w 0xd62588014804b 0x1f840268ac502b5 0x9401a83bf1906 0x234c00a802b008a))))) (q (q (q (q (w 0x132c00a40259406 0x546a480428057 0x1bcc433875f006b 0x4fc50383cd0056) (w 0xae00a8001131e 0x3f9422986510331 0x281c0e989d10a8a 0x5400085c3015e)) (q (w 0x234c01282b30056 0x3c940b28a668087 0xd47068a0713a2 0x23c450487e1158a) (w 0x25dc14090610286 0x10c1df841b002a 0xae46980250056 0x94400a80112345))) (q (q (w 0x80a008c0250056 0x24340cf40258aca 0x436c012801113a2 0x5a012c98f0022) (w 0x155c6af819f22fe 0x8b40088015002f 0x234c1598025140e 0xae33c8cc2804b)) (q (w 0x23c201ac2b30022 0x281c00a8e0321de 0xd48d188d313d2 0xaca012c977004a) (w 0x44012803582f6 0x62c08c87b08023 0x1ec442e4025831e 0x88c012815f0106)))) (q (q (q (w 0x702012c0150022 0x2182021c5890abe 0x1c7c5bd89a302e2 0xe7c4d64045a2ee) (w 0x1f8406e404d903a 0x2f62035c3c116c6 0x1ec4503818901ee 0x58c5f1827d008a)) (q (w 0x4400a8001041a 0x5bc5278024808b 0x12ca012c98f002a 0x2f52036c52d08f2) (w 0x622038c15702aa 0x8342768125011a 0x1fa46f48976811f 0x3360008605105e))) (q (q (w 0x155c7148ae30505 0x4400a816f13a2 0x88473240dd8566 0x20944438a730126) (w 0x3740668605063e 0x54000808f11e2 0x280c29082b30022 0x23e4f480251382)) (q (w 0x37c883807b0a95 0x37a47408309140e 0x221c3f48221014a 0xffc3029053105e) (w 0x23c43d889771dba 0x58c0af81650106 0x280c2908025011e 0x270400880150002))))))) (q (q (q (q (q (q (w 0x15a44c7402593d2 0xffc597407b8566 0x11450388f10782 0x25dc03d80010056) (w 0x2a92012c2b3004a 0xae513826f0b76 0x70c18684950039 0x202c2f68aa50972)) (q (w 0x1ea43fd8a7b05e2 0x190429087cd0f9e 0xd3c3d38284803b 0xde403886f3062a) (w 0x44c080826b003a 0x3a7413785bb1722 0x763208521144e 0x400e852116dd))) (q (q (w 0x27a44e089fb1356 0x76503802513a2 0x3b417885ed0055 0xa1c3d58bbf14f6) (w 0x9ac03486f3069e 0x15b4089810119fe 0x29cc5138e9d141e 0x100c2028b6f0c82)) (q (w 0x27ec4d58001003a 0x27044f48521004a 0x1bfa00eca0713a2 0x4415981290aae) (w 0x194c065402b802a 0x85c20986b9000a 0x29cc5008a3f09da 0x58c00882230002)))) (q (q (q (w 0x221a022c2b3002a 0x4943298473202e 0x1143fb84ed0b1a 0x263c50182b30022) (w 0x72022c01502c6 0x274402288f1202a 0x280c4f489c10056 0x76012898f12ee)) (q (w 0x1fa421183f7023d 0x18146db882f0ce2 0x190429082b30002 0x280c18d89e90836) (w 0x10b441882308057 0x10041e083bd0e9a 0x1fa42118c8307f6 0x18146db8c0d105e))) (q (q (w 0x11618d86410a42 0x944e0802b0039 0x740a48010803b 0x7413d82b28057) (w 0x1a600a80111ca2 0xa040268185187d 0x58c008820d0566 0x444407b8887002a)) (q (w 0x1a450383c117b2 0x2704000802b131e 0xae00e802513d2 0x7400a80170565) (w 0x1360848558802f 0x1a600e898f0566 0x1ac349882504ad 0x27ec4d5827b140e))))) (q (q (q (q (w 0x400b89d11382 0x7401289e90566 0x5e034802b11e2 0x424a00ec4851f75) (w 0x2bc7dd83a9004e 0x106c0e686130ece 0x5400882250566 0x58400e8f18804b)) (q (w 0x761598011002a 0x5c159817d131d 0x179c3044027802a 0x5c01280268057) (w 0x1c6c17d85ac804b 0xaa034c683090a 0x1a47dd8861032a 0x2bc00283a9075a))) (q (q (w 0x9c20d801d004a 0x4400b82250566 0x4600b8035002a 0xacc008809d0029) (w 0x4423f8046802b 0x26f2008c0150566 0x5621a830d04d2 0x25a200bcaf50ad5)) (q (w 0x265c1c489810046 0xe44ba401d9396 0x9e0cd81d8804b 0x43407a8bbd1301) (w 0x35c008402b8a42 0xe641189c8806b 0x2eac1c3831b0349 0x27244e780479302)))) (q (q (q (w 0x346c4f8406b80ea 0x40ec235806a80e3 0x2ae450b406b8082 0x36dc41786710fd2) (w 0x2c3c345407b8c0a 0x23e2098def0e32 0x11e03a80471391 0x27bc05c8ab512c1)) (q (w 0x26244c88c4f10e2 0xe1c032801512f6 0x1d4023810d00e2 0x259a00ac3db0a42) (w 0x104023c9b90d9a 0x32bc37480e280cb 0x298c008407194da 0x261c06d89f48127))) (q (q (w 0x2e6020802d014b 0x111401184c512f1 0x1aa2011cbab104a 0x3dc2bd84531b0e) (w 0x289c58288030046 0x2e45d58825104e 0x3d405286350aae 0xac00e40b98082)) (q (w 0x8c016401d93a6 0x2e400e810d1492 0x1b6c07a86d5014a 0x24c00880410002) (w 0x7601a8011004a 0x2e2a011ce3701e1 0xae020903b0aae 0x1aa016c71d03f1)))))) (q (q (q (q (q (w 0x10437c802d202a 0x10437c802c806b 0x25a406288e6805b 0x28ec08689d31396) (w 0x5439487f5088a 0xac01a80412076 0x400e80d7004a 0x19400840158022)) (q (w 0x3f543984015802a 0x271a00ac011002a 0xe34008401d97a6 0x104613402b802a) (w 0x19c4887823a806b 0x1c744d28ea507ee 0x38e41c840658082 0x10a049d17f00d7))) (q (q (w 0x23b407b888302c6 0x1145ec9111119a 0x272429083c1143e 0x1b344f689e313ea) (w 0x10429980650126 0x148403d40438136 0xce2022c71d12da 0x11429089790782)) (q (w 0x26c81d831b0086 0x3f54021896d0082 0x5402080010266 0x104023802b0022) (w 0x35468940158022 0x4407a80348057 0x10e531828c806b 0x194430f82590305)))) (q (q (q (w 0x27dc3af88671f02 0x3ab423180f70086 0x44e47888b268087 0x1160218a630082) (w 0x3f54022801d13d5 0x10482d804314c6 0x4400a8001006a 0xd607a8960803b)) (q (w 0x1802021ca6312f1 0x102407c81e90a3e 0x10940dd83110736 0x7243f088250f22) (w 0x22f40828d39180a 0xf044b8802b088a 0x3c4401c80431246 0x3f544b680430082))) (q (q (w 0x400e8035112e 0x1040998011002a 0x157c072401d8022 0x1b54394838e8057) (w 0x76008801d0db6 0x157c0ce845f1d81 0xd651f86150d7a 0xc6c1e08a0d1bd1)) (q (w 0x27c44b789f511da 0x1b3415189788073 0x1c7401a80390636 0x1041c6809b0daa) (w 0x1c7401a80390206 0x26c1c680410daa 0x40088015003a 0xa7413f82a48003))))) (q (q (q (q (w 0x469f8010802b 0x2f2008ced30003 0x76200ec7190d0a 0x21c81b40358112) (w 0x11619780728073 0x139c0ef84270039 0x2c43978e2f0a9e 0x1864197866e803b)) (q (w 0x1b2c4eb4047854a 0x600880410002 0x3ed2008c52f0015 0x2141c840658082) (w 0x30c03c40878122 0x24e0018ebc8113 0x104c38c40018002 0x3c0c1c8409b8e5e))) (q (q (w 0x2e6001896a814b 0x275205ec0031305 0x14ec00840c58006 0xe4403f80c08023) (w 0x37fa008c0111956 0x1cac10a853103fe 0x40042e0800a8183 0xfa065c72b16c2)) (q (w 0x76c00086df070a 0x292c2ab862f0006 0xe1456b40038002 0x292c00180011daa) (w 0x40ac40038002 0x1e642b7908500f2 0x43098aa92206 0x26dc5f98390807f)))) (q (q (q (w 0x15bc2758e7b008e 0x3fc3098dc703a6 0x377a023c00106f6 0x41a38a690dfa) (w 0x3561918078819b 0x35e2ab846f0149 0x36e00082710db5 0x2812069c00101a5)) (q (w 0x22c42ab8d3f1716 0x270c31d8b3d0006 0x36c02089f501a6 0x2c5206ec093140e) (w 0x36c15940df826e 0x4f44d640e38126 0x129c61c80cd00f2 0x38c3098dc703a6))) (q (q (w 0x3fc06e85570126 0x26b2066c00101b6 0x23d478681231c6a 0x34c01640e393d2) (w 0xc457802d9262 0x372072c0dd0126 0x24ca076c001044e 0x3512078c001072a)) (q (w 0x1d41368bc31aaa 0x25dc07ac6410636 0x1744e0855713e6 0x73c62340f98002) (w 0xdcc51482430916 0x99c3b841018002 0x30dc1da83c309fa 0xc6c53e8c2b0eaa))))))))) (q (q (q (q (q (q (q (q (w 0x190429080751a8e 0x8dc09c894a8207 0x4041d880c9020b 0x25dc1ca810301ee) (w 0x190407888d301f2 0x17e40768a030636 0x26ac4fd80dd0006 0x1744e08075131e)) (q (w 0x407280cd0126 0x3742ab809301c6 0xe06e802d0002 0xe001901501b9) (w 0x1944eb402d9daa 0xb4531802d0006 0xb641586188007 0x1bb46e382910c35))) (q (q (w 0x19600080ff0006 0x2e8c2ab862f03b5 0x192c36486cf0002 0xd1c091836e819b) (w 0x37e00080de81bb 0x280c364803f20c1 0x4182071c6c9007f 0x428c8f540e58d92)) (q (w 0x29a4842866f01ae 0x1d9c032856f09d6 0xc37686131b8e 0x1d04072800101fe) (w 0xc34686ed0836 0x11c830406581c6 0x38c3468065131e 0x11e36480030dda)))) (q (q (q (w 0xfe364803f13bd 0x277c02380a720c1 0x401f868d0d92 0x11e00080dc807f) (w 0x163a01fc6cf007d 0x31ac0a087ff19c2 0x148c18c8d451666 0x34f44788009110e)) (q (w 0x270403a826d0c76 0x27a402e8557007e 0x436480cd0cf6 0x27cc2cf819e8013) (w 0x409a86c90012 0xd665e80348013 0x263c366804d13e5 0x2636488d30012))) (q (q (w 0x4041d88105016d 0xc6c1ca80f513e6 0x155c03a816f0836 0xfc32080cd026a) (w 0x1744e080091406 0x1b24469867b13d2 0x3d14439404d8002 0x348c5e38453105e)) (q (w 0x196000814b02ee 0xdc405086bb20ed 0x104c0d582612312 0x1b344f9806511e2) (w 0x1484026898f0706 0x27a40048a030c82 0x1d446981350cf6 0xfc364805d1382))))) (q (q (q (q (w 0x2c62004c001019a 0x1360cf8679030a 0x20bc2398bc702b9 0x280c3208bab1a32) (w 0x16e436689f3009a 0x1744e080750006 0x277c00480cd007e 0xe52004c0010d92)) (q (w 0x90c0238a690862 0xde43e687a91976 0x5bc06580e907ee 0x1cda023c00104da) (w 0x10ac70d404d87fe 0x1344c780b50e5e 0x142c47880471406 0x50465e816b1b3e))) (q (q (w 0x299c71a849f1a26 0xfc066816f0c42 0x37c2ab805d1382 0x1b244ef800913d2) (w 0x4b4580403f8002 0x46ec0c385791cea 0x27a401f89f31c52 0x1b244ef85570012)) (q (w 0x2e4004c6cf0002 0x2600489770d8e 0x33ea01fc53300d5 0xfc44c40478306) (w 0x2406f800111c6 0x22341ff8744807f 0x9f444b88a7115a 0x50471c83910a66)))) (q (q (q (w 0x36c01f8d3f14ce 0x1b440208ba301be 0x8c050403f8012 0x42ab8aab10be) (w 0x13669f80088047 0x241c472814b0e89 0x8e011804680bb 0x1bb44df86f900ba)) (q (w 0x23ba023c5570082 0x3d469e86f90046 0x1d413685570082 0x1b4437680470e62) (w 0x27c45c589e28047 0x25d2023d03b1372 0x8c4b3896d1716 0x10481d8557008e))) (q (q (w 0x36c06f804d1faa 0x275c004800301a6 0x1862001c009007e 0x238c4c340239cf6) (w 0xc02086cd007f 0x2582023c0010012 0x24023804d91c6 0x10436580010006)) (q (w 0xe0425140038012 0x144c60d40098002 0x46c0e588a11042 0x7ec14e83911102) (w 0xf6407b803b064e 0x20ac42384530192 0xc32d8e470666 0x8ca01dc00101fe)))))) (q (q (q (q (q (w 0x35ac0fa8b210352 0xa940c687570016 0x27404c8fdd00be 0x40f380ff00da) (w 0x3ad435e858e808f 0x17c0fa834506de 0xb0c0408165054a 0x79c2f2804701fe)) (q (w 0x400185f90836 0xe44046875680bb 0x11c161805d00bf 0xc0f3868f0bca) (w 0x42fc841b01fe 0x2f2c004803b0946 0x32412780788077 0xa940c687f104ea))) (q (q (w 0x322023c0010102 0x23412a818d04ee 0x1a3c023839100be 0xc040c640478002) (w 0x1a3c04e809900be 0x418202ec00101fe 0x4001802f0372 0x3ad4090804680bf)) (q (w 0x17c15986131b8e 0xc02e802f12ee 0x2f2c01d800901fe 0x4182004c4a30002) (w 0x7c113897701d6 0x106c00485f90006 0x39f4830403b8002 0xec75e89de808f)))) (q (q (q (w 0x11fc580857e8077 0x1b344f98b17047a 0x277c004897700bb 0x1b0451f405f8126) (w 0x58c1068f8b028e 0x196000812713be 0x19447887851bd1 0x1d042d882d111a6)) (q (w 0x22bc20d85f914a6 0x2704290800313a2 0x342032c0011406 0x221c1008b730072) (w 0xdc471680ad0d82 0x200413083f70336 0x15428183910016 0xfb45bd885f041a))) (q (q (w 0x44ef8163024e 0x16cc60580ba8073 0x37a4478803911a6 0x2744320831b13f6) (w 0x1bb44e085210006 0xfb446940398dc2 0x43028aa10b66 0x1f943f3884514f6)) (q (w 0x148403286e10072 0xc6c02f89c10c82 0x27444bb88af1406 0xc004803b0126) (w 0x22bc007898e8013 0x2600080090126 0xa9416782d90059 0x3dd2016c00101fe))))) (q (q (q (q (w 0x3f040044039944e 0x24bc3b983908013 0x35201dc0010706 0x2141a282a5005a) (w 0x3fc1c1810706d6 0x65a016c00106f6 0x16c4503865b07da 0x3fc00189d10b46)) (q (w 0x2f8426840558002 0x17e0008a73144e 0x1961b9882b1d6d 0x280c4e0820520c1) (w 0x83c059406b8002 0x3324552406d8002 0x1dec15f8ce71446 0x253c0f18c950846))) (q (q (w 0x32e427b814b07fe 0x1712040d0ff0bfe 0x23c4036820f0026 0x1ac75d88870102) (w 0xc4e88cb90a26 0x4501805513f6 0x17e1d8805e80d7 0xc4e880ff0052)) (q (w 0x17c08740298002 0x37640148f39106e 0x20943f48bc7144e 0x15407f806b105e) (w 0x400189d11406 0xec0428eb48053 0xdec1b9882b054a 0x3fc0018383067a)))) (q (q (q (w 0x89c503403b8002 0xec4c7802900ab 0x152014c0011406 0x400189d10b62) (w 0x17e00080648077 0x196063815106d9 0x66c1c88cbd11d6 0x17c12e8261029a)) (q (w 0x24bc478800313a2 0xec45f6405f8002 0x1bc69e8ed300be 0x106c1ca803b0532) (w 0x24049897702de 0x14a4513891880bf 0x32e46c58c950f96 0x83c0098c5080d7))) (q (q (w 0x221c03588f1022e 0x17fc28984f700be 0x27ec01d82991972 0x24014800313a2) (w 0x280c2498977088a 0x343a02fc0010126 0xa246668dd91ece 0x1fa45e38a2718a6)) (q (w 0x1ae41788250db2 0x83c0288273009d 0x1cec0fe88ea809f 0xe440e388350982) (w 0x83c009804f013e 0x23c4443811700da 0x144c4e082ef1d76 0x27440358cb900be))))))) (q (q (q (q (q (q (w 0xe5401d89fb0006 0x1114014816f0836 0x2404989771406 0x24c50180550002) (w 0x18c07d403b8002 0xc4e88cb90a26 0x281c501898f0e5a 0x3c143828886809f)) (q (w 0x39f447889f321e2 0x439683830292 0x27040a58cb680a3 0x3b540a4805111e2) (w 0x13c41787d1178e 0x2422289770052 0x24c501803b131e 0x469439a801a8053))) (q (q (w 0x13e19b80fa8037 0xec4c7801b0051 0x277a00dc0931406 0xc4e88077008e) (w 0xee00080548053 0xb040a28afd0515 0x2d1c0b9817907fa 0x1c943f0877d0842)) (q (w 0x270401d83c722ea 0x280c00189d10052 0x456428980188053 0x66396814b009e) (w 0x23c40e2833703e5 0x277a00cc72d0032 0x16cc00c404780ee 0x5bc7d68029131e)))) (q (q (q (w 0x244bb801b11a6 0x24c4e88a03088a 0x29346f640198006 0xa7402982c3002a) (w 0x3fc19e837b054a 0x5600080030e5a 0x6400a8ad115f9 0xa44c78a030076)) (q (w 0x5bc00189d11f5a 0x244bb801b11a6 0xa5a00ac093088a 0x217c35f86bd022a) (w 0x1bd450340198002 0x20ac32883b107c2 0x37ac229856f0c3e 0x3fec4128a73144e))) (q (q (w 0x234c04b85b3110e 0xc4e8802d06f6 0x6e00080ff0d1a 0xc7c1328a37053d) (w 0xffc3e080610612 0x3f4c00540298296 0x1b845bd819b029a 0x6b4830402d8002)) (q (w 0x16c45a48a0713be 0xb201dc00313a2 0xfb400c8b7f0cd2 0x3fc5a48a0713be) (w 0x3cc2c7402d8002 0x5045e886b70d7a 0x217c627850502e6 0x13e00080ff0d1a))))) (q (q (q (q (w 0x13c4ef81531f91 0x23c401686ed0e82 0xc4e885f90052 0x6c4c780ff0d1a) (w 0xa7a027c0010076 0xe4403c832504ea 0x23fc3348087110e 0xffc35f834720a6)) (q (w 0xb41f688f106e2 0x3fc1eb868d140e 0x17840ee40518002 0x117c47d8d330366) (w 0xd1c30d86190a0a 0xf5c00183710d7e 0xdfa029c00101fe 0x19543f085f30bda))) (q (q (w 0x14c1d88421172e 0x23c436783ff13be 0x124c34689fb0bf2 0x14e00189d10dda) (w 0x1af443f802306e1 0xa5c04381d50d82 0x402c80ff10be 0x1bb43a080531daa)) (q (w 0x13c07b810b00a2 0xc4e885f90076 0x5400d898f0d1a 0x8e049800912ee) (w 0x1b0a01dc6c10b11 0xae00088ff0056 0xec01586bd0b11 0x2d244ef8a070dc2)))) (q (q (q (w 0x119c28984b48057 0x50465e91590122 0x66c063820a8077 0xfac06483d90362) (w 0x340028407040e 0x281c4ef803b0056 0x5bc7d680ff1692 0xc4e888d30b66)) (q (w 0xa447885d50002 0x8c4698fad0b66 0x111407f801b131e 0xc4e8800902de) (w 0x1a34049897713f6 0x6200dc001002a 0xa5a011c0010706 0x27ca014c00111fe))) (q (q (w 0xffc366881712b6 0xae18d89df0296 0x1b040cd80650299 0x5a4448820704ba) (w 0x3bc002802b11e2 0x40544c783951276 0x2d2450389df07da 0x6c00a868d12ee)) (q (w 0x4049800902de 0xae367802a8077 0x2db2027c7830321 0x1f45138a730b62) (w 0x184c00189d113f6 0x25dc22286cd13e6 0xec004801b002a 0xbe449f40518126)))))) (q (q (q (q (q (w 0x83c87c80a9029a 0x24bc289888718a2 0x1d0465c8ffb01de 0x17e420d806b072a) (w 0x54346897713f6 0x1bb4004816f0036 0xc4e8803b0b62 0x4049805111e2)) (q (w 0x442ae802880a7 0x1c40118891086e 0x3b54000821110be 0x543468349110e) (w 0xec2d880090036 0x144478800313a2 0x8e0498053131e 0xd1c76a868d0051))) (q (q (w 0x3dc1b886bf0d82 0x8e00080150046 0x3b5401ac2110069 0x263c011825d04c2) (w 0x24c02888f100a6 0xe42fb40238002 0x25cc3f086cf0a32 0x1ac6418cb91d8a)) (q (w 0xec41c1898f0636 0xec2d880510046 0x27ec00189d1088a 0x2400d801512ee) (w 0x281a011c0010126 0x1a644c78039a02a 0xae00189d10056 0xdac36083470051)))) (q (q (q (w 0x2d244ef868d1056 0x3401e40298002 0x43468a2906da 0xebc044820a801b) (w 0x341b1813b01ce 0x974130819b197a 0x277c50386e10052 0x3600080031692)) (q (w 0x504105878d1ba5 0x1ecc0cd80c30fc2 0xec41f580c91906 0x263c1ca831b001a) (w 0xac4788349110e 0x8c7d688d30b66 0x25dc00a801b02de 0xc4e88a070012))) (q (q (w 0x281c64d80010126 0x8c7d6802b11e2 0x6c0b7800313a2 0x24c0048977002a) (w 0xa62d985d4801b 0x29e47f586b90b11 0x82406180bf06ea 0x313c20981730282)) (q (w 0xa44c7821b0d1a 0xac47889fb001a 0xd24443844512ee 0x8c46985b31f5a) (w 0x5bc00d800313a2 0x11c04980150012 0x2744004802311a6 0x3604989770006))))) (q (q (q (q (w 0x21b4024876b1651 0x2f1c3ca882f03de 0x52c0b980610ef6 0xd1c696401b87fe) (w 0x6c07b83710d82 0xffc0a58fcf02de 0x11140f18de90622 0x25dc478898f13f6)) (q (w 0x2400a800d1382 0xc4e88b4913be 0x36200dc0010126 0x1f445e38d8b0d9a) (w 0x456441786d901fa 0x1f5c1cc801b1756 0x28246f483170622 0x1114478814b03c6))) (q (q (w 0x25dc4fd800313a2 0x5400689c10a42 0x6d4004898f01fe 0x40498a0707da) (w 0x24c00a868d005a 0x1d3c3f490bc8037 0x2eac0338145105e 0x16cc02b8c3722b2)) (q (w 0x263c00d88d31f5a 0x2744004816f088a 0x14844bb89fb0006 0x54049800d1382) (w 0x6e0498a07202a 0xdb412180f719e1 0xfb43ac86c106d6 0x2d244ef8a070a42)))) (q (q (q (w 0x344e0864100ea 0x5bc00d8395002a 0x40048093131e 0x234c7d681028047) (w 0x2744222898f0046 0x27044bb89fb0006 0x5bc00d8015001a 0x24c01c80930012)) (q (w 0x1a640f688f08037 0xdec1c1837301ee 0x3e1c41240238002 0x3fc01188d3128a) (w 0x27ec4e082db131e 0x8e000800313a2 0xae0a5835b196d 0xd2016c0190c35))) (q (q (w 0xb401ac25d04c2 0x1484346801708a6 0x23c41c1864100ea 0x263c2d880230056) (w 0x27444fd89c105b6 0x1fda00bc0010006 0x22ec2398bf9161a 0x16c4346801906e2)) (q (w 0x5c07b80350002 0x16c4011802b11e2 0x270416d898f0706 0x400189d113f6) (w 0x3eb461b40179da2 0x5bc0118075002e 0x27442d889c10a42 0x54006801b0006)))))))) (q (q (q (q (w 0x26004809312ee 0x1040f5800120f2 0x23641c8400d8012 0x409382211b76) (w 0x5e0188372802b 0x2200ccd3f0011 0x2afa00cc019004a 0x6e36880030d9a)) (q (w 0x5e0008003002d 0x1c7412685a300f5 0x45d407b88468047 0x14843028825161a) (w 0x119c0458fb0804b 0x19dc1c88a1304c2 0x5a015c00110be 0x5e00080ff04e2))) (q (q (w 0x8fa016c001006d 0xa2018c04f0fce 0x23b401588cd20be 0x1ac7fd88830062) (w 0xd4438e89f502da 0x1b6c138801b0d9a 0x1b4402080030daa 0x6e000816f0d1a)) (q (w 0xa603f808b0721 0x11f463082f90299 0xe84848800b0152 0x410780130052) (w 0x284c01683908017 0x83c00980110016 0x6c2c1400b8002 0x3400c8009088a)))) (q (q (q (w 0x27d41388ad68023 0x1b441a889b905b6 0x402080031392 0x40ec18d80228027) (w 0x148416d89f50026 0x1b341a889c91372 0x1b4402080030022 0x64006868d0012)) (q (w 0x4e06d80088023 0x6e00480110085 0x108c4198ccd0811 0x19d43f48bc7144e) (w 0x32e46db882f104a 0x16c449186370636 0x38450888328047 0x248c18d804f0fce))) (q (q (w 0x2f1c2f740298b62 0x12f40d0881901ee 0x1a3420885eb0016 0x146428985b10926) (w 0xadc2b6400b8002 0x1b645e38a73205a 0x25ac005882f104a 0x1bb4249868d0056)) (q (w 0x21dc28f85190b62 0x1044b780230a4e 0x6c01488df0012 0xc4b489710026) (w 0x442228019001a 0x17 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,213),(4,2031713),(5,110511455477825),(6,794648),(7,12953264180),(8,6510092343),(10,828748653367804049),(11,136902620971048),(12,917601),(13,8322293825),(14,326709458266531466941893399822566209781904),(15,1736825),(16,136347495751735),(17,1393950400152372483056839522199101176031813657),(18,3732369449187894226754028312272948),(19,6346400624718176764036),(23,16107864185),(31,1121522757898076212),(32,2040039),(34,106115691323432),(37,7932816108158431928453),(38,136893493067828),(45,127008694264009),(46,9150553444988794363945),(52,9224412486580091011113),(57,12953575596),(65,9150553418602596302968),(71,633897844149762232438723174550),(73,121),(74,1261038134314082312),(77,130856984780959),(81,571996606627946859524589256721),(82,8523364151433089925252),(85,16845750444),(87,1080990918591586436),(88,1080987620459790493),(91,103915527053364),(92,8120877110),(94,105561237143616),(96,16175128801),(98,123153423269974),(103,702645110458204181),(109,2039848),(114,16644882487),(127,11073388584),(149,84122639835188),(152,1130498624762978356),(166,783720903834050612),(167,139103321710644),(209,16980385949),(211,17181941980),(216,116010960257179),(220,623994323872359171437967605800),(232,131956026753228),(236,57430322832319603975307396),(242,20771479608895619210494630798643372052),(248,77379554359468630515884072),(270,139103322169494),(287,11806425149669825126431),(291,14362288182),(302,11611185204),(303,138002468020357),(304,11074052148),(312,136901613223976),(333,15436791862),(335,792724804889280552),(419,12013690932),(430,103916265431092),(437,846777896962129972),(440,846774597487591476),(441,846777896022474804),(445,106115287646248),(448,101715093651496),(449,106115556941876),(458,1116998273120534569),(468,8301958157964865118341),(470,138004213194956),(500,103915459944500),(502,139100905775156),(546,67),(549,16644833376),(566,1153053461505999038),(594,72544072527512889412976680),(608,828760198508224564),(665,14429659283),(699,139103321989175),(703,981897982155620454),(705,1753143),(737,16980435169),(746,2535581006945266016906080780754964),(823,1135039063399170220),(847,37782068057164716215312404),(851,1135023660840230966),(888,16644735060),(925,828757449729155124),(926,954848889419833398),(947,127008761372879),(978,2629913),(1057,1013430327111311517),(1058,3481969),(1071,968361341596360756),(1153,9445872477611091984436),(1188,75566387090065758589608086),(1260,1062973770631782452),(1289,1080950232232017972),(1297,3383607),(1304,131401304367238),(1311,118211594150041),(1321,138546787024920),(1322,9150310206077084893214),(1330,77378373754327766762922036),(1338,13023838211936606199833),(1369,1013416029701980302),(1438,138555176222816),(1467,477897147109524877472645136524),(1493,1585329197751697481),(1512,8338666980381257539604),(1519,124257968619629),(1548,8117414155484079988869),(1594,1134992872366907446),(1612,3394583745769534332948),(1630,9150553421901131186296),(1691,4612068860133533540381),(1741,64985666478546918411731078),(1815,1013430876397641885),(1826,16712081633),(1849,1013424279126270109),(1895,137454457053343),(1921,1040449725516734599),(1924,954875284611965077),(2006,9150287705672744869909),(2026,2040033),(2027,76171182090807096301387908),(2076,137454054547615),(2096,136354877866039),(2129,105565935476894),(2133,1261089810957910024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598598 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x22f40678c7503c9 0x6c37685b10016 0x25c400c816f088a 0x34001801112d2) (w 0x2eac2298a748017 0x1c0445e873d0c3e 0x25a4006801907da 0x1b5c00b801112ce)) (q (w 0x9c4001800b01fe 0x92009c0010012 0x9c400989790d4e 0x25a400c800901fe) (w 0x4400589670006 0x8c00d40138002 0x2c4b385210026 0x444b4897112de))) (q (q (w 0x2402084450006 0xfa005c00d0032 0x2436680010082 0x24005804d0016) (w 0x41f440098002 0x36000836a8017 0xdc2008c0010e75 0x41b940138002)) (q (w 0x66000812a802f 0xd7200dc001068d 0x412e40238002 0xa60008260804b) (w 0x217a015c001016d 0x4260402d8002 0xd6000814c8063 0x53a01bc0011205)))) (q (q (q (w 0x44ec40398002 0xf60008a528077 0xe0a01fc00114c9 0x450940438002) (w 0x12600080fe808f 0xe02007c001001d 0x41bd404d8002 0x1460008130809f)) (q (w 0x1292029c0010371 0x7c4f440018002 0x2400189e30082 0x3044f940558d9a) (w 0x24c02a86cd1c8a 0x16660c80ae80af 0x14e001804d00a5 0x27c4020801f1405))) (q (q (w 0x15e00186cd00ae 0x3402386c11e05 0x39144bb400d802e 0x15c4ba896d003e) (w 0x281a02bc0090006 0x3144f4405f967a 0x270402d906080c3 0x16e00480610126)) (q (w 0x16c031c01f13bd 0x20a02dc6cf0006 0x1c8410e80370032 0xdc0299060806f) (w 0x15c34688af009a 0x18402d84930092 0xde04989df0012 0x428c0b58949053d))))) (q (q (q (q (w 0x210c2ae86e705a6 0x19bc00380050066 0x1d9c2758fd703a2 0x418430986190c36) (w 0x12402b868d0836 0xdc0b789df0926 0x1840d1800300b6 0x110a003c0090126)) (q (w 0x10c11581f1008a 0x1c4c7872f009e 0x1e049800900c2 0x69c47885a31931) (w 0x1752019c7210072 0x1114019805f0b7a 0x234c4fd80570012 0x5bc00186f11f5a))) (q (q (w 0x263c00090608067 0x24c01b80070066 0x15c346800900c2 0x1b3c02d84930006) (w 0x1744e0400181b6 0x162003c0010126 0x1b0c2a780150046 0x15fc058855d0c12)) (q (w 0x1429983ad00d2 0x39ca00ac225015e 0x541d4803b09ca 0x6c200ac0af0c26) (w 0x1b046cd80130746 0x28fc0b182190096 0x544698d3711e2 0xf400280190052)))) (q (q (q (w 0x844f985c3015e 0x1a3400384930126 0x112c00186f100ae 0x22ba002c0010012) (w 0x2f44c74015803e 0x6400280628033 0x1b3c0018015001e 0x940148026800b)) (q (w 0x5601789e8801f 0x6611f87a50129 0x1a0c5bb80a90039 0x6c38b871300e6) (w 0x1cbc00980170d76 0x2f7a009c0430456 0x144c29f86951e12 0x19c434180b11c5e))) (q (q (w 0x21141bc82650c62 0x1dec3c088871446 0x11c85580a30916 0x124c346801301ee) (w 0x644c7814b0c82 0x184c001807511e2 0x1c5c34280aa802f 0x221a00dc0730e32)) (q (w 0x3dc1fb80a3007e 0x6c0128013002e 0x124c11590610c26 0x23c400c898f0e5e) (w 0x4002800700ea 0x15c34680150126 0x17a009c0030012 0x15dc4698fad0d3e)))))) (q (q (q (w 0x1bc400c898f0026 0x15c346801502de 0x1c03a80030012 0x1404988f10002) (w 0x76435d8030800f 0xac00584171d9e 0x2c007800c8017 0x1aec76780348017)) (q (w 0x2c65e80310022 0x1ae402880a48017 0xe5439790390036 0x84c01680e50016) (w 0x24c002816f0002 0x2402b868d002a 0x32f2000c0070006 0x2e0478bd10052))) (q (q (w 0x97c5188cbd1565 0x6c2368f03007e 0x40e435b86b90016 0x2954397809b0826) (w 0x3eb401985bd131e 0x5bc378800111a6 0xe402f81e1000a 0x15c3468015000e)) (q (w 0x160c00480930006 0x47ea80548003 0x2e47ea89768003 0x1604004800112da) (w 0x25dc020829a8007 0x8003048e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h59 h64 h91 h108 h111 h114 h116 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2598598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z771,Z4159,Z771,Z771⟩,Z1561,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z175,Z3909,Z175,Z175⟩,Z989,Z1800,(R u127 Z2841 127)⟩,⟨⟨Z469,Z3988,Z469,Z469⟩,(R u85 Z1169 85),(R u37 Z1972 37),Z3199⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,Z1434,Z2170,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,Z814,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2594⟩,⟨⟨(R Z270 u5 5),Z3929,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1039 u116 116),(R Z1843 u44 44),Z2888⟩,⟨⟨Z492,Z4010,Z492,Z492⟩,Z1205,Z2028,(R u127 Z3293 127)⟩,⟨⟨Z648,Z4086,Z648,Z648⟩,(R u85 Z1478 85),(R Z2325 u111 111),Z3501⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,(R u85 (R u65 Z875 65) 85),Z1657,Z2666⟩,⟨⟨Z333,Z3947,Z333,Z333⟩,(R u21 Z1079 21),(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,Z1228,Z2053,Z3316⟩,⟨⟨Z700,Z4111,Z700,Z700⟩,Z1513,Z2356,Z3566⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,(R u114 Z929 114),Z1751,Z2793⟩,⟨⟨(R u1 Z408 1),Z3966,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1128,(R u101 Z1932 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z543,(R Z4050 u91 91),Z543,Z543⟩,Z1317,(R u121 Z2109 121),Z3341⟩,⟨⟨Z724,Z4131,Z724,Z724⟩,Z1539,Z2376,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z775 u111 111),(R Z1579 u63 63),(R (R Z2483 u108 108) u111 111)⟩,⟨⟨Z179,Z3916,Z179,Z179⟩,(R Z1014 u28 28),Z1810,(R u127 Z2852 127)⟩,⟨⟨Z473,Z3993,Z473,Z473⟩,Z1182,(R u101 Z1988 101),(R Z3207 u122 122)⟩,⟨⟨(R Z613 u108 108),Z4073,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1438,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,Z818,Z1635,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z287,Z3934,Z287,Z287⟩,(R u21 Z1046 21),Z1851,Z2900⟩,⟨⟨Z498,Z4014,Z498,Z498⟩,Z1216,Z2034,(R u127 Z3297 127)⟩,⟨⟨Z660,Z4096,Z660,Z660⟩,(R u85 Z1487 85),Z2333,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,Z900,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z344,Z3951,Z344,Z344⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z517,Z4036,Z517,Z517⟩,(R u121 Z1280 121),Z2057,Z3321⟩,⟨⟨Z707,Z4117,Z707,Z707⟩,Z1517,Z2362,Z3572⟩⟩,⟨⟨⟨Z151,Z3881,Z151,Z151⟩,Z943,(R u114 Z1755 114),(R u114 Z2797 114)⟩,⟨⟨(R u65 Z440 65),Z3971,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1132 21),(R u101 Z1936 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z556,(R Z4054 u91 91),Z556,Z556⟩,Z1331,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3380⟩,⟨⟨Z740,Z4138,Z740,Z740⟩,Z1543,Z2381,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,Z806,(R u127 Z1588 127),(R Z2487 u108 108)⟩,⟨⟨Z183,Z3921,Z183,Z183⟩,Z1020,Z1817,Z2871⟩,⟨⟨Z478,Z3997,Z478,Z478⟩,Z1191,(R Z2009 u111 111),(R u127 Z3246 127)⟩,⟨⟨(R Z617 u108 108),Z4077,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1442 u91 91),Z2276,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,Z823,Z1644,(R Z2646 u123 123)⟩,⟨⟨Z292,Z3938,Z292,Z292⟩,(R u85 Z1062 85),(R (R Z1868 u108 108) u116 116),Z2909⟩,⟨⟨Z502,Z4020,Z502,Z502⟩,Z1220,Z2045,Z3301⟩,⟨⟨(R Z669 u69 69),Z4100,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,Z2341,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,(R u101 (R u65 Z1704 65) 101),Z2753⟩,⟨⟨(R Z378 u16 16),Z3957,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1105 85),(R u37 Z1906 37),Z3052⟩,⟨⟨Z521,Z4040,Z521,Z521⟩,(R (R Z1309 u25 25) u28 28),Z2061,Z3326⟩,⟨⟨Z712,Z4121,Z712,Z712⟩,Z1527,Z2368,Z3579⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,Z959,Z1760,Z2806⟩,⟨⟨(R u65 Z449 65),Z3978,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1154,(R u101 Z1941 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4059 u91 91),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1339 u122 122),(R (R Z2142 u41 41) u58 58),Z3412⟩,⟨⟨(R Z746 u16 16),Z4150,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1548,Z2389,Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,Z810,(R Z1600 u91 91),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z187,Z3925,Z187,Z187⟩,Z1029,Z1831,(R Z2883 u64 64)⟩,⟨⟨Z486,Z4003,Z486,Z486⟩,Z1199,Z2019,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R Z643 u5 5),Z4082,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1455 21),(R u101 Z2310 101),Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z842 1) 21),Z1653,Z2656⟩,⟨⟨Z305,Z3943,Z305,Z305⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121)⟩,⟨⟨Z506,Z4025,Z506,Z506⟩,Z1224,Z2049,Z3307⟩,⟨⟨Z688,Z4107,Z688,Z688⟩,Z1507,Z2345,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u114 Z925 114),(R Z1735 u50 50),(R Z2778 u50 50)⟩,⟨⟨Z402,Z3962,Z402,Z402⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z534,Z4045,Z534,Z534⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2096 121),Z3333⟩,⟨⟨Z720,Z4127,Z720,Z720⟩,Z1533,Z2372,Z3604⟩⟩,⟨⟨⟨Z164,Z3903,Z164,Z164⟩,Z972,Z1796,(R u127 Z2837 127)⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4063 u91 91),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2166 u108 108) u122 122),Z3427⟩,⟨⟨Z755,Z4155,Z755,Z755⟩,Z1554,Z2435,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z772 u111 111),Z4162,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1565,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z176,Z3911,Z176,Z176⟩,(R Z1010 u28 28),Z1801,(R u127 Z2849 127)⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,(R u85 Z1170 85),Z1983,Z3200⟩,⟨⟨Z602,Z4069,Z602,Z602⟩,Z1435,(R (R Z2192 u41 41) u44 44),Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,Z815,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2613⟩,⟨⟨(R Z272 u5 5),Z3930,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1040 u116 116),(R Z1844 u44 44),Z2889⟩,⟨⟨Z495,Z4011,Z495,Z495⟩,Z1213,Z2029,(R u127 Z3294 127)⟩,⟨⟨Z650,Z4089,Z650,Z650⟩,(R u85 Z1481 85),Z2329,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3828,(R u1 Z90 1),(R u1 Z90 1)⟩,Z883,Z1658,Z2667⟩,⟨⟨Z334,Z3948,Z334,Z334⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z513,Z4032,Z513,Z513⟩,Z1230,Z2054,Z3317⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,Z1514,Z2358,Z3568⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,Z930,(R u114 Z1752 114),Z2794⟩,⟨⟨(R u1 Z417 1),Z3968,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,(R u101 Z1933 101),(R u121 Z3137 121)⟩,⟨⟨Z545,(R Z4051 u91 91),Z545,Z545⟩,Z1322,Z2112,Z3351⟩,⟨⟨Z735,Z4134,Z735,Z735⟩,Z1540,Z2377,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z776 u111 111),Z1582,(R (R Z2484 u108 108) u111 111)⟩,⟨⟨Z180,Z3918,Z180,Z180⟩,(R Z1015 u28 28),Z1811,Z2855⟩,⟨⟨Z474,Z3994,Z474,Z474⟩,Z1187,(R u101 Z1996 101),(R Z3209 u122 122)⟩,⟨⟨(R Z614 u108 108),Z4074,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1439,(R (R Z2220 u108 108) u123 123),Z3447⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,Z819,Z1638,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z288,Z3935,Z288,Z288⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1865 u108 108) u116 116),(R Z2906 u116 116)⟩,⟨⟨Z499,Z4017,Z499,Z499⟩,Z1217,Z2042,(R u127 Z3298 127)⟩,⟨⟨(R Z665 u69 69),Z4097,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1490 85),Z2335,Z3514⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z906 u50 50),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3952,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z518,Z4037,Z518,Z518⟩,(R Z1282 u91 91),Z2058,Z3322⟩,⟨⟨Z708,Z4118,Z708,Z708⟩,Z1518,Z2365,Z3574⟩⟩,⟨⟨⟨Z155,Z3895,Z155,Z155⟩,Z944,Z1756,(R u114 Z2798 114)⟩,⟨⟨(R u65 Z441 65),Z3972,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u121 Z3150 121)⟩,⟨⟨(R Z559 u91 91),(R Z4055 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1336 u122 122),(R (R Z2139 u41 41) u44 44),Z3390⟩,⟨⟨Z742,Z4139,Z742,Z742⟩,Z1544,Z2383,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,Z807,(R u127 Z1589 127),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z184,Z3922,Z184,Z184⟩,Z1023,Z1818,Z2875⟩,⟨⟨Z479,Z3998,Z479,Z479⟩,Z1193,Z2011,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,(R Z1444 u91 91),(R u37 Z2278 37),Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,Z827,Z1647,Z2652⟩,⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1065 85),(R (R Z1869 u108 108) u116 116),(R Z2910 u116 116)⟩,⟨⟨Z503,Z4022,Z503,Z503⟩,Z1221,Z2046,Z3304⟩,⟨⟨(R Z670 u69 69),Z4103,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1501,Z2342,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u114 Z922 114),Z1712,Z2767⟩,⟨⟨(R Z379 u16 16),Z3958,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1106 85),(R u37 Z1907 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2062,Z3327⟩,⟨⟨Z713,Z4122,Z713,Z713⟩,Z1529,Z2369,Z3589⟩⟩,⟨⟨⟨Z160,Z3900,Z160,Z160⟩,Z962,Z1765,Z2812⟩,⟨⟨(R u65 Z450 65),Z3979,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),Z1957,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4060 u91 91),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R Z1340 u122 122),(R (R Z2143 u44 44) u58 58),Z3417⟩,⟨⟨(R Z748 u16 16),Z4151,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1549,Z2391,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1606,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z188,Z3926,Z188,Z188⟩,Z1036,(R Z1839 u44 44),(R Z2884 u64 64)⟩,⟨⟨Z488,Z4004,Z488,Z488⟩,Z1200,Z2022,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R Z644 u5 5),Z4083,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1461 21),(R u101 Z2311 101),Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z862 65) 85),Z1654,Z2657⟩,⟨⟨Z320,Z3944,Z320,Z320⟩,Z1076,(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨⟨Z507,Z4027,Z507,Z507⟩,Z1225,Z2050,Z3308⟩,⟨⟨(R Z694 u16 16),Z4108,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1510,Z2346,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,(R Z1737 u50 50),(R u114 Z2790 114)⟩,⟨⟨Z403,Z3963,Z403,Z403⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z538,Z4046,Z538,Z538⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2100 121),Z3335⟩,⟨⟨Z721,Z4128,Z721,Z721⟩,Z1536,Z2373,Z3610⟩⟩,⟨⟨⟨Z172,Z3904,Z172,Z172⟩,Z981,Z1797,Z2838⟩,⟨⟨Z462,(R Z3985 u91 91),Z462,Z462⟩,(R u85 Z1166 85),(R u37 Z1962 37),Z3187⟩,⟨⟨Z592,Z4065,Z592,Z592⟩,Z1431,(R (R Z2167 u108 108) u122 122),Z3432⟩,⟨⟨Z756,Z4156,Z756,Z756⟩,Z1556,Z2437,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u111 111),Z4163,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1570,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z177,Z3914,Z177,Z177⟩,(R Z1011 u28 28),Z1808,(R u127 Z2850 127)⟩,⟨⟨Z471,Z3991,Z471,Z471⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R Z3205 u122 122)⟩,⟨⟨Z603,Z4070,Z603,Z603⟩,Z1436,Z2211,Z3439⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,Z816,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2636⟩,⟨⟨Z284,Z3931,Z284,Z284⟩,(R Z1041 u116 116),Z1845,Z2893⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,Z1214,Z2030,(R u127 Z3295 127)⟩,⟨⟨Z651,Z4090,Z651,Z651⟩,(R u85 Z1482 85),Z2330,Z3509⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,Z894,Z1659,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z335,Z3949,Z335,Z335⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z515,(R Z4034 u91 91),Z515,Z515⟩,(R u121 Z1268 121),Z2055,Z3318⟩,⟨⟨Z703,Z4114,Z703,Z703⟩,Z1515,Z2359,Z3569⟩⟩,⟨⟨⟨Z149,Z3878,Z149,Z149⟩,Z936,Z1753,Z2795⟩,⟨⟨(R u65 Z434 65),Z3969,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u121 Z3138 121)⟩,⟨⟨Z547,(R Z4052 u91 91),Z547,Z547⟩,Z1325,Z2117,Z3352⟩,⟨⟨Z736,Z4136,Z736,Z736⟩,Z1541,Z2378,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,(R u127 Z1583 127),(R Z2485 u111 111)⟩,⟨⟨Z181,Z3919,Z181,Z181⟩,Z1017,Z1813,Z2859⟩,⟨⟨Z475,Z3995,Z475,Z475⟩,Z1189,(R u101 Z1997 101),(R Z3210 u122 122)⟩,⟨⟨(R Z615 u108 108),Z4075,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1440,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,Z820,Z1641,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z290,Z3936,Z290,Z290⟩,(R u85 Z1060 85),(R Z1866 u108 108),(R Z2907 u116 116)⟩,⟨⟨Z500,(R Z4018 u91 91),Z500,Z500⟩,Z1218,Z2043,(R u127 Z3299 127)⟩,⟨⟨(R Z666 u69 69),Z4098,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),Z2339,Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z908 u50 50),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3954,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,Z1288,Z2059,Z3323⟩,⟨⟨Z709,Z4119,Z709,Z709⟩,Z1519,Z2366,Z3577⟩⟩,⟨⟨⟨Z156,Z3896,Z156,Z156⟩,Z945,(R u114 Z1757 114),Z2799⟩,⟨⟨(R u65 Z443 65),Z3974,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1141 21),(R u101 Z1938 101),Z3158⟩,⟨⟨(R Z562 u91 91),(R Z4056 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,(R Z1337 u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3395⟩,⟨⟨Z743,Z4148,Z743,Z743⟩,Z1545,Z2386,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,Z808,(R u127 Z1595 127),(R u114 Z2586 114)⟩,⟨⟨Z185,Z3923,Z185,Z185⟩,Z1026,Z1822,(R Z2880 u64 64)⟩,⟨⟨Z481,Z3999,Z481,Z481⟩,Z1195,Z2016,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,(R Z1445 u91 91),(R u37 Z2291 37),Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,Z830,Z1648,Z2653⟩,⟨⟨(R Z297 u69 69),Z3941,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1066 85),(R (R Z1870 u108 108) u116 116),(R Z2911 u116 116)⟩,⟨⟨Z504,Z4023,Z504,Z504⟩,Z1222,Z2047,Z3305⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,Z1503,Z2343,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,Z1723,Z2768⟩,⟨⟨Z400,Z3959,Z400,Z400⟩,(R u85 Z1107 85),(R u37 Z1908 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z524,Z4043,Z524,Z524⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2063,Z3328⟩,⟨⟨Z718,Z4124,Z718,Z718⟩,Z1530,Z2370,Z3591⟩⟩,⟨⟨⟨Z161,Z3901,Z161,Z161⟩,Z968,Z1772,Z2813⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,(R u85 Z1157 85),Z1958,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4061 u91 91),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1358,Z2148,Z3420⟩,⟨⟨(R Z749 u16 16),Z4152,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1550,(R Z2405 u63 63),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,Z812,Z1608,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z190,Z3927,Z190,Z190⟩,(R Z1037 u116 116),(R Z1840 u44 44),(R Z2885 u64 64)⟩,⟨⟨Z489,Z4008,Z489,Z489⟩,Z1201,Z2023,(R u127 Z3291 127)⟩,⟨⟨Z645,Z4084,Z645,Z645⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2320 101),Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R u65 Z868 65) 85),Z1655,Z2664⟩,⟨⟨(R Z323 u5 5),(R Z3945 u91 91),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R u121 Z2942 121)⟩,⟨⟨Z509,Z4029,Z509,Z509⟩,Z1226,Z2051,Z3309⟩,⟨⟨(R Z697 u16 16),Z4109,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1511,Z2348,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u114 Z927 114),Z1749,(R u114 Z2791 114)⟩,⟨⟨Z404,Z3964,Z404,Z404⟩,(R u85 Z1111 85),(R u37 Z1912 37),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z539,Z4047,Z539,Z539⟩,Z1315,(R u121 Z2102 121),Z3337⟩,⟨⟨Z722,Z4129,Z722,Z722⟩,Z1537,Z2374,Z3613⟩⟩,⟨⟨⟨Z173,Z3906,Z173,Z173⟩,(R Z983 u91 91),Z1798,Z2839⟩,⟨⟨Z463,(R Z3986 u91 91),Z463,Z463⟩,(R u85 Z1167 85),(R u37 Z1969 37),Z3193⟩,⟨⟨Z594,Z4066,Z594,Z594⟩,Z1432,(R Z2168 u122 122),Z3433⟩,⟨⟨Z764,Z4157,Z764,Z764⟩,Z1558,(R (R Z2456 u44 44) u64 64),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u111 111),Z4165,(R Z774 u111 111),(R Z774 u111 111)⟩,(R Z1575 u63 63),(R (R Z2482 u108 108) u111 111)⟩,⟨⟨Z178,Z3915,Z178,Z178⟩,(R Z1013 u28 28),Z1809,Z2851⟩,⟨⟨Z472,Z3992,Z472,Z472⟩,Z1180,(R u101 Z1987 101),(R Z3206 u122 122)⟩,⟨⟨Z612,Z4072,Z612,Z612⟩,Z1437,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,Z817,Z1633,Z2639⟩,⟨⟨Z285,Z3933,Z285,Z285⟩,(R u21 Z1044 21),Z1848,Z2899⟩,⟨⟨Z497,Z4013,Z497,Z497⟩,Z1215,Z2031,(R u127 Z3296 127)⟩,⟨⟨Z654,Z4095,Z654,Z654⟩,(R u85 Z1484 85),Z2332,Z3510⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,Z897,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z343,Z3950,Z343,Z343⟩,(R u21 Z1082 21),(R u101 Z1896 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z516,Z4035,Z516,Z516⟩,(R u121 Z1271 121),Z2056,Z3319⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,Z1516,Z2361,Z3570⟩⟩,⟨⟨⟨Z150,Z3879,Z150,Z150⟩,Z941,(R u114 Z1754 114),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z437 65),Z3970,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1131 21),(R u101 Z1935 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z551,(R Z4053 u91 91),Z551,Z551⟩,Z1328,Z2135,Z3378⟩,⟨⟨Z737,Z4137,Z737,Z737⟩,Z1542,Z2379,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,Z805,Z1587,(R (R Z2486 u108 108) u111 111)⟩,⟨⟨Z182,Z3920,Z182,Z182⟩,Z1018,Z1814,Z2860⟩,⟨⟨Z476,Z3996,Z476,Z476⟩,Z1190,(R u101 Z2000 101),(R u127 Z3239 127)⟩,⟨⟨(R Z616 u108 108),Z4076,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1441 u91 91),(R (R Z2222 u111 111) u123 123),Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,Z822,Z1642,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z291,Z3937,Z291,Z291⟩,(R u85 Z1061 85),(R Z1867 u116 116),(R Z2908 u116 116)⟩,⟨⟨Z501,Z4019,Z501,Z501⟩,Z1219,Z2044,(R u127 Z3300 127)⟩,⟨⟨(R Z668 u69 69),Z4099,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,Z2340,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,Z920,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z375 u16 16),Z3956,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1104 85),Z1905,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z520,Z4039,Z520,Z520⟩,Z1305,Z2060,Z3325⟩,⟨⟨Z710,Z4120,Z710,Z710⟩,Z1525,Z2367,Z3578⟩⟩,⟨⟨⟨Z158,Z3897,Z158,Z158⟩,Z946,(R u114 Z1758 114),Z2803⟩,⟨⟨(R u65 Z446 65),Z3977,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1142 21),(R u101 Z1939 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z565,(R Z4058 u91 91),Z565,Z565⟩,(R Z1338 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3399⟩,⟨⟨(R Z745 u16 16),Z4149,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1546,Z2387,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z809,(R u127 Z1599 127),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z186,(R Z3924 u91 91),Z186,Z186⟩,Z1027,Z1825,(R Z2881 u64 64)⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,Z1197,Z2017,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨Z622,Z4081,Z622,Z622⟩,(R u21 Z1449 21),(R u101 Z2307 101),Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z836 1) 21),Z1650,Z2654⟩,⟨⟨Z300,Z3942,Z300,Z300⟩,(R u85 Z1068 85),(R u37 Z1873 37),(R u121 Z2939 121)⟩,⟨⟨Z505,Z4024,Z505,Z505⟩,Z1223,Z2048,Z3306⟩,⟨⟨Z678,Z4105,Z678,Z678⟩,Z1504,Z2344,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u114 Z924 114),Z1727,(R Z2776 u50 50)⟩,⟨⟨Z401,Z3961,Z401,Z401⟩,(R u85 Z1108 85),(R u37 Z1909 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2093 121),Z3331⟩,⟨⟨Z719,Z4126,Z719,Z719⟩,Z1532,Z2371,Z3602⟩⟩,⟨⟨⟨Z162,(R Z3902 u91 91),Z162,Z162⟩,Z969,Z1791,(R Z2832 u63 63)⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R u85 Z1158 85),(R u37 Z1960 37),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4062 u91 91),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u59 Z1360 59),(R (R Z2164 u108 108) u122 122),Z3424⟩,⟨⟨Z751,Z4154,Z751,Z751⟩,Z1553,(R Z2408 u63 63),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,Z813,(R (R Z1628 u28 28) u64 64),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z191,Z3928,Z191,Z191⟩,(R Z1038 u116 116),(R Z1842 u44 44),Z2887⟩,⟨⟨Z491,Z4009,Z491,Z491⟩,Z1202,Z2025,(R u127 Z3292 127)⟩,⟨⟨Z647,Z4085,Z647,Z647⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3496⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,(R u85 (R u65 Z873 65) 85),Z1656,Z2665⟩,⟨⟨Z331,Z3946,Z331,Z331⟩,(R u21 Z1078 21),(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨⟨Z510,Z4030,Z510,Z510⟩,Z1227,Z2052,Z3310⟩,⟨⟨Z698,Z4110,Z698,Z698⟩,Z1512,Z2354,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u114 Z928 114),(R u114 Z1750 114),(R u114 Z2792 114)⟩,⟨⟨Z405,(R Z3965 u91 91),Z405,Z405⟩,(R u85 Z1112 85),(R u37 Z1913 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z542,Z4048,Z542,Z542⟩,Z1316,(R u121 Z2106 121),Z3339⟩,⟨⟨Z723,Z4130,Z723,Z723⟩,Z1538,Z2375,Z3614⟩⟩,⟨⟨⟨Z174,Z3908,Z174,Z174⟩,(R Z988 u91 91),Z1799,(R u127 Z2840 127)⟩,⟨⟨Z465,Z3987,Z465,Z465⟩,(R u85 Z1168 85),(R u37 Z1970 37),Z3198⟩,⟨⟨Z597,Z4067,Z597,Z597⟩,Z1433,(R (R Z2169 u108 108) u122 122),Z3434⟩,⟨⟨Z767,Z4158,Z767,Z767⟩,Z1559,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3660⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
