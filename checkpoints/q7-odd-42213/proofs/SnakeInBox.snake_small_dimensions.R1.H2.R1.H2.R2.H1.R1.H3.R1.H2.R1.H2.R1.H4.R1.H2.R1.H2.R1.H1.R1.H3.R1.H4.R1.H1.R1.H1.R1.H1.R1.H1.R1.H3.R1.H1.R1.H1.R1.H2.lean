import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2751260 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 136904835915945) (lf 116561118134336)) (node (lf 1812111379) (lf 1630403) (lf 8523849825) (lf 138555109113976)) (node (lf 50029859676187) (lf 15906480325) (lf 3457353) (lf 50029859676187)) (node (lf 100616656707719) (lf 14967070875) (lf 98966515908636) (lf 100616656707719))) (node (node (lf 13221666949) (lf 99517749035156) (lf 15906676941) (lf 15435874371)) (node (lf 99516071190675) (lf 7822338331541218279556) (lf 3326211) (lf 99516071190675)) (node (lf 52231030431767) (lf 53331750363153) (lf 3408225) (lf 52231030431767)) (node (lf 128104984289445) (lf 995415378645057692) (lf 136350046027806) (lf 128104984289445))) (node (node (lf 22541666164741) (lf 16845856923) (lf 129757943038128) (lf 14227865684)) (node (lf 7822230220957683957892) (lf 12101532530700077023300) (lf 3522845) (lf 7822230220957683957892)) (node (lf 106113677910161) (lf 186922681532436) (lf 3252619) (lf 106113677910161)) (node (lf 3288702989) (lf 1876069) (lf 1032227) (lf 3288702989))) (node (node (lf 110512261243017) (lf 106115691372703) (lf 843831) (lf 16643981408)) (node (lf 118209782210711) (lf 1925325) (lf 3309873) (lf 118209782210711)) (node (lf 125905424130181) (lf 999917328870719638) (lf 9664708624) (lf 125905424130181)) (node (lf 16040452263) (lf 1044962122311188646) (lf 136351522422836) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 16712016073) (lf 136352327729216)) (node (lf 10403111059) (lf 55530505183301) (lf 8523620417) (lf 10403111059)) (node (lf 120407194837147) (lf 5436465167) (lf 3195211) (lf 120407194837147)) (node (lf 127005875364007) (lf 53332555817045) (lf 116558702215196) (lf 127005875364007))) (node (node (lf 79187223900077411688054791) (lf 1396149973036613654) (lf 15906480301) (lf 16913031292)) (node (lf 117110136283283) (lf 56630151028807) (lf 3358983) (lf 117110136283283)) (node (lf 86441664369572614550765582) (lf 14027432137) (lf 3539297) (lf 86441664369572614550765582)) (node (lf 1044931881915941000) (lf 69825498701855) (lf 12214255651) (lf 1044931881915941000))) (node (node (lf 40134926016521) (lf 35738221977629) (lf 1859795) (lf 138552693194836)) (node (lf 17044108140551) (lf 114912455614601) (lf 3309863) (lf 17044108140551)) (node (lf 725166411895472272) (lf 121510330671253) (lf 3416479) (lf 725166411895472272)) (node (lf 11611185293) (lf 13134568226422339960868) (lf 11275075624) (lf 11611185293))) (node (node (lf 918820095555379332) (lf 860289795624386718) (lf 2040040) (lf 136354743648356)) (node (lf 1253401) (lf 1794243) (lf 3522869) (lf 1253401)) (node (lf 1026919682631073957) (lf 136903762043081) (lf 100065759117336) (lf 1026919682631073957)) (node (lf 35737416622121) (lf 57731273498697) (lf 13087719478) (lf 35737416622121)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 893035) (lf 13423370312)) (node (lf 46732801122323) (lf 55531042021381) (lf 8120967233) (lf 46732801122323)) (node (lf 121506840682651) (lf 14966972615) (lf 3244369) (lf 121506840682651)) (node (lf 1384489) (lf 53332555767837) (lf 126454307012636) (lf 1384489))) (node (node (lf 11208351879) (lf 104465887019174) (lf 16040714415) (lf 117661166649416)) (node (lf 117108257235077) (lf 127007486189767) (lf 3260687) (lf 117108257235077)) (node (lf 18144022470681) (lf 14430150867) (lf 3539301) (lf 18144022470681)) (node (lf 10994736881380318609442) (lf 6510338141) (lf 14227767331) (lf 10994736881380318609442))) (node (node (lf 110510650499207) (lf 1564735) (lf 1040505) (lf 126458199326806)) (node (lf 118208171548823) (lf 8560262142083443769480) (lf 3522857) (lf 118208171548823)) (node (lf 29140078370853) (lf 990909030104334484) (lf 98965710602256) (lf 29140078370853)) (node (lf 1433647) (lf 1062977070778040516) (lf 105565196386356) (lf 1433647))) (node (node (lf 9961593105863934074886) (lf 106115624206496) (lf 16980598971) (lf 138553901154406)) (node (lf 1261025489527685128) (lf 5436448781) (lf 3244351) (lf 1261025489527685128)) (node (lf 1368103) (lf 136903762026649) (lf 109961363914776) (lf 1368103)) (node (lf 11215908654132681342992) (lf 66527500738633) (lf 12214599734) (lf 11215908654132681342992)))) (node (node (node (lf 10000375941) (lf 1387141674136010772) (lf 2056427) (lf 14362894422)) (node (lf 46730922074117) (lf 125908377215173) (lf 3227907) (lf 46730922074117)) (node (lf 990879889489035404) (lf 1712209) (lf 3539285) (lf 990879889489035404)) (node (lf 10920940888539839889416) (lf 139103053766813) (lf 105563719991326) (lf 10920940888539839889416))) (node (node (lf 1122313) (lf 855784546461073558) (lf 130857723297968) (lf 136352864600136)) (node (lf 117110136348821) (lf 118211393151111) (lf 3473689) (lf 117110136348821)) (node (lf 53328528744465) (lf 14430134419) (lf 3309933) (lf 53328528744465)) (node (lf 128655344124076) (lf 6510321697) (lf 15435874339) (lf 128655344124076))) (node (node (lf 92918464454789) (lf 96114251527134608856891438) (lf 1040487) (lf 14362329174)) (node (lf 118208171532435) (lf 12175328519692063703106) (lf 3309867) (lf 118208171532435)) (node (lf 99517413531813) (lf 999917878962176198) (lf 117657408552976) (lf 99517413531813)) (node (lf 11879702695) (lf 1892455) (lf 117659824472116) (lf 11879702695))) (node (node (lf 44533509398543) (lf 12953452704) (lf 16980590812) (lf 16912449643)) (node (lf 119307817394313) (lf 14027432133) (lf 3211591) (lf 119307817394313)) (node (lf 88859811120685952352403462) (lf 1558297154291458074) (lf 126454038577176) (lf 88859811120685952352403462)) (node (lf 106114751766697) (lf 15638257893) (lf 138550679928886) (lf 106114751766697))))) (node (node (node (node (lf 1106053) (lf 12953460905) (lf 16712016101) (lf 117660629778496)) (node (lf 10134659219) (lf 1728707) (lf 8523849793) (lf 16644030584)) (node (lf 50031738740763) (lf 14832738445) (lf 3490121) (lf 50031738740763)) (node (lf 127005875314855) (lf 16846119067) (lf 100066027552796) (lf 127005875314855))) (node (node (lf 13221798021) (lf 12148048020) (lf 15906676909) (lf 16643981379)) (node (lf 117108257235091) (lf 8412634141899923931268) (lf 3350935) (lf 117108257235091)) (node (lf 86441664234464075638292494) (lf 12396576851988690042896) (lf 3440993) (lf 86441664234464075638292494)) (node (lf 792726454291169416) (lf 1826911) (lf 10604232734) (lf 792726454291169416))) (node (node (lf 40133852209157) (lf 1126004372998078618) (lf 2056419) (lf 125358553464916)) (node (lf 1237015) (lf 12101532526851584983048) (lf 3359007) (lf 1237015)) (node (lf 106113677893785) (lf 1531274456545656852) (lf 3449251) (lf 106113677893785)) (node (lf 7315267629) (lf 1603340847951945796) (lf 98967321215016) (lf 7315267629))) (node (node (lf 9887797121270329483268) (lf 106115691307167) (lf 712759) (lf 16912449632)) (node (lf 118209782145159) (lf 1695939) (lf 3391797) (lf 118209782145159)) (node (lf 125906229502117) (lf 119311441764553) (lf 85772107743256) (lf 125906229502117)) (node (lf 12819226767) (lf 1071984270166769830) (lf 138550545711156) (lf 12819226767)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 16712016041) (lf 138551351017536)) (node (lf 7748434236364146507923) (lf 55531042054213) (lf 8389599329) (lf 7748434236364146507923)) (node (lf 981871590655615122) (lf 14027448519) (lf 3244363) (lf 981871590655615122)) (node (lf 127005875298439) (lf 53332555816989) (lf 117658213859356) (lf 127005875298439))) (node (node (lf 10134560903) (lf 105015642841255) (lf 139104127590573) (lf 1032259)) (node (lf 99516339658901) (lf 98531217821735768226848834) (lf 3244301) (lf 99516339658901)) (node (lf 88521357615255) (lf 14027432081) (lf 3391845) (lf 88521357615255)) (node (lf 385069) (lf 105785658223678075989245982) (lf 12885426211) (lf 385069))) (node (node (lf 40134926082057) (lf 68723839311925) (lf 1859763) (lf 14228111444)) (node (lf 30238650343447) (lf 8560262142083443769540) (lf 3408169) (lf 30238650343447)) (node (lf 303139) (lf 990910679573217476) (lf 3383707) (lf 303139)) (node (lf 15906218149) (lf 130307766132933) (lf 126455112319016) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 1581121) (lf 2040024) (lf 138553766936676)) (node (lf 13745439023113) (lf 1925339) (lf 3359031) (lf 13745439023113)) (node (lf 1026915284316102788) (lf 119311441666201) (lf 105563317338136) (lf 1026915284316102788)) (node (lf 26941189333009) (lf 57731273498665) (lf 109963377180726) (lf 26941189333009)))) (node (node (node (lf 10000343173) (lf 169328817643556) (lf 1941739) (lf 14227767363)) (node (lf 29139004497941) (lf 97926090784102505085681668) (lf 3162371) (lf 29139004497941)) (node (lf 121506840682645) (lf 16040714439) (lf 3391829) (lf 121506840682645)) (node (lf 26940786663461) (lf 53332555702301) (lf 136349911810076) (lf 26940786663461))) (node (node (lf 11208417415) (lf 104465887019158) (lf 1076488969238724782) (lf 13422559304)) (node (lf 117110136316053) (lf 127008023060679) (lf 3375385) (lf 117110136316053)) (node (lf 53328528793625) (lf 14698586323) (lf 3178861) (lf 53328528793625)) (node (lf 1433773) (lf 6510338129) (lf 14362001443) (lf 1433773))) (node (node (lf 92919001325703) (lf 35738356244535) (lf 991335) (lf 15772336214)) (node (lf 100615582834823) (lf 647245) (lf 3162411) (lf 100615582834823)) (node (lf 55528357437477) (lf 990910679573102740) (lf 100065222246416) (lf 55528357437477)) (node (lf 3288719399) (lf 1062977070778040484) (lf 13087703092) (lf 3288719399))) (node (node (lf 113809185431687) (lf 12953567408) (lf 139105067180253) (lf 15436071014)) (node (lf 1261025489527668744) (lf 6241755205) (lf 3277119) (lf 1261025489527668744)) (node (lf 56628003282983) (lf 136903761928345) (lf 116558433779736) (lf 56628003282983)) (node (lf 106114751783081) (lf 66527500738601) (lf 125356540198966) (lf 106114751783081)))) (node (node (node (lf 11074117765) (lf 12148162724) (lf 1941613) (lf 786499)) (node (lf 46732801155093) (lf 117111478853765) (lf 3252619) (lf 46732801155093)) (node (lf 1302559) (lf 53331750412361) (lf 3539291) (lf 1302559)) (node (lf 10920940892388331929608) (lf 139103053717709) (lf 109961766567966) (lf 10920940892388331929608))) (node (node (lf 22541666164743) (lf 4228341787) (lf 1071986469257216176) (lf 138551887888456)) (node (lf 117110136283269) (lf 127008023044231) (lf 3490073) (lf 117110136283269)) (node (lf 53330676293657) (lf 1744981) (lf 3342701) (lf 53330676293657)) (node (lf 1417261) (lf 12986944728738600452128) (lf 1925155) (lf 1417261))) (node (node (lf 92919001325701) (lf 106115691405495) (lf 1040471) (lf 15301640288)) (node (lf 118209782145171) (lf 1695949) (lf 3178801) (lf 118209782145171)) (node (lf 95119098552453) (lf 999917878962176150) (lf 125353990062096) (lf 95119098552453)) (node (lf 12819243183) (lf 128108608413863) (lf 12080382004) (lf 12819243183))) (node (node (lf 7674638247921714299016) (lf 565315) (lf 139105000063196) (lf 16913358972)) (node (lf 972861642219094152) (lf 14832771277) (lf 3227975) (lf 972861642219094152)) (node (lf 100617059377319) (lf 14967087323) (lf 136349643374616) (lf 100617059377319)) (node (lf 106114751766673) (lf 16712016103) (lf 12214845494) (lf 106114751766673))))) (node (node (node (node (lf 1204357) (lf 12953460881) (lf 15638241481) (lf 12885688384)) (node (lf 12013707411) (lf 1859779) (lf 8523817057) (lf 16912466044)) (node (lf 10404369013426366930962) (lf 15906480269) (lf 3539273) (lf 10404369013426366930962)) (node (lf 127004935774343) (lf 9224371956933029675162) (lf 105563585773596) (lf 127004935774343))) (node (node (lf 2617434119) (lf 1499191) (lf 16980484301) (lf 16644595832)) (node (lf 99516339626131) (lf 8412670172895966150788) (lf 3416479) (lf 99516339626131)) (node (lf 86441664369572614550798358) (lf 14027448521) (lf 3473761) (lf 86441664369572614550798358)) (node (lf 1044931881915957412) (lf 53332690034719) (lf 11274616867) (lf 1044931881915957412))) (node (node (lf 22541666230281) (lf 35738222026805) (lf 2056403) (lf 126458065109076)) (node (lf 17044108140563) (lf 12101532530700077023240) (lf 3522847) (lf 17044108140563)) (node (lf 106113677893777) (lf 121510599237829) (lf 3187075) (lf 106113677893777)) (node (lf 11879686309) (lf 1603340847951945764) (lf 109962437656616) (lf 11879686309))) (node (node (lf 95117487743109) (lf 105015642808479) (lf 2039929) (lf 1032288)) (node (lf 6715326495144419672198) (lf 1794255) (lf 3473717) (lf 6715326495144419672198)) (node (lf 125906229436549) (lf 136903762043093) (lf 10200834072) (lf 125906229436549)) (node (lf 16040452239) (lf 1071983720075411622) (lf 12080627764) (lf 16040452239)))) (node (node (node (lf 1597587) (lf 12550856883) (lf 15638012073) (lf 12885934144)) (node (lf 1220629) (lf 46734143692805) (lf 8389599297) (lf 1220629)) (node (lf 981886983952621714) (lf 14966989007) (lf 3293515) (lf 981886983952621714)) (node (lf 1035923583082487942) (lf 53332555767885) (lf 10469769244) (lf 1035923583082487942))) (node (node (lf 11208302727) (lf 100617327796375) (lf 16040911055) (lf 1597566)) (node (lf 117108525703317) (lf 98531217821735768159698950) (lf 3162383) (lf 117108525703317)) (node (lf 122606352326807) (lf 14027399313) (lf 3457381) (lf 122606352326807)) (node (lf 483373) (lf 122610245099679) (lf 1597475) (lf 483373))) (node (node (lf 84122371432583) (lf 95509714830349899919687724) (lf 1728691) (lf 14362083414)) (node (lf 30238247673863) (lf 7969930299079227113608) (lf 3457321) (lf 30238247673863)) (node (lf 319523) (lf 990910679573217428) (lf 83572547584016) (lf 319523)) (node (lf 15906218125) (lf 128108474179749) (lf 136350717116456) (lf 15906218125))) (node (node (lf 17043571204103) (lf 4362592305) (lf 16712007896) (lf 15301853284)) (node (lf 10330320810210796666888) (lf 1053962173398220994) (lf 3522875) (lf 10330320810210796666888)) (node (lf 1026919682362613892) (lf 136903762043033) (lf 10201096216) (lf 1026919682362613892)) (node (lf 35737416605737) (lf 66527500755017) (lf 116560447045686) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 169328817643540) (lf 1958123) (lf 14228676692)) (node (lf 46731190542357) (lf 117111747322053) (lf 3187075) (lf 46731190542357)) (node (lf 121506840682637) (lf 16040845519) (lf 3473749) (lf 121506840682637)) (node (lf 26940786647049) (lf 68725718556701) (lf 10470015004) (lf 26940786647049))) (node (node (lf 13355901063) (lf 100617260679318) (lf 16040960177) (lf 125357748158536)) (node (lf 99516339626117) (lf 118210990497927) (lf 3408153) (lf 99516339626117)) (node (lf 35736342732825) (lf 14295916691) (lf 3195245) (lf 35736342732825)) (node (lf 1532077) (lf 6510338081) (lf 786467) (lf 1532077))) (node (node (lf 110511187370119) (lf 35738356211759) (lf 991319) (lf 136353804124246)) (node (lf 118207768879239) (lf 745549) (lf 3244331) (lf 118207768879239)) (node (lf 55528894308389) (lf 1761367) (lf 109960827043856) (lf 55528894308389)) (node (lf 4228259887) (lf 1044961022799544484) (lf 109963242962996) (lf 4228259887))) (node (node (lf 927837191354310790) (lf 12953567392) (lf 139105000063196) (lf 16643981419)) (node (lf 119307817394327) (lf 7315497029) (lf 3547567) (lf 119307817394327)) (node (lf 30239321546759) (lf 977398781112287384) (lf 117657945423896) (lf 30239321546759)) (node (lf 106114751783057) (lf 57731139051561) (lf 15772074038) (lf 106114751783057)))) (node (node (node (lf 13221601413) (lf 12148162708) (lf 13429788191944845393964) (lf 1597536)) (node (lf 46732801187861) (lf 125908377247941) (lf 3285391) (lf 46732801187861)) (node (lf 34636696870935) (lf 53331750412305) (lf 3211615) (lf 34636696870935)) (node (lf 10920940892388331913224) (lf 139103053717661) (lf 116558836432926) (lf 10920940892388331913224))) (node (node (lf 40133852209159) (lf 1414164371881811994) (lf 130857723101360) (lf 13422805064)) (node (lf 6641530511650192507012) (lf 8486430125394151096454) (lf 3522841) (lf 6641530511650192507012)) (node (lf 106113677910173) (lf 186923151433796) (lf 3285391) (lf 106113677910173)) (node (lf 3288703013) (lf 15504023779) (lf 16643981347) (lf 3288703013))) (node (node (lf 110511187370117) (lf 106115691405471) (lf 1040439) (lf 15435874400)) (node (lf 100615985488007) (lf 1679555) (lf 3211569) (lf 100615985488007)) (node (lf 99517145063557) (lf 972895731106496662) (lf 15771762704) (lf 99517145063557)) (node (lf 12819226791) (lf 1071984270166999238) (lf 125356405981236) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 581699) (lf 16980476124) (lf 1032299)) (node (lf 972865490711134344) (lf 15906513101) (lf 3342663) (lf 972865490711134344)) (node (lf 96218610196615) (lf 14967070931) (lf 138548666662936) (lf 96218610196615)) (node (lf 12953460909) (lf 15638257865) (lf 13087801408) (lf 12953460909))))) (node (node (node (node (lf 1597573) (lf 12282405043) (lf 15638241449) (lf 125357211287616)) (node (lf 14161191059) (lf 1613893) (lf 8523817025) (lf 14161191059)) (node (lf 87421711769747) (lf 1695823) (lf 3162443) (lf 87421711769747)) (node (lf 100617059360903) (lf 1810525) (lf 109961632350236) (lf 100617059360903))) (node (node (lf 4765048839) (lf 34638307581975) (lf 16980484269) (lf 16912449603)) (node (lf 117108525670547) (lf 1630279) (lf 3547567) (lf 117108525670547)) (node (lf 86441664369572614550798350) (lf 14027448465) (lf 3514795) (lf 86441664369572614550798350)) (node (lf 1044931881915957384) (lf 53332689936415) (lf 12080021539) (lf 1044931881915957384))) (node (node (lf 40133852274697) (lf 35738221977645) (lf 2056371) (lf 136353669906516)) (node (lf 30238247673875) (lf 12101532530700077006856) (lf 3162407) (lf 30238247673875)) (node (lf 106113677861009) (lf 121510599237781) (lf 3219847) (lf 106113677861009)) (node (lf 15906250925) (lf 1603338648727093284) (lf 117659019165736) (lf 15906250925))) (node (node (lf 95118293082253) (lf 864796144299262110) (lf 16712007896) (lf 126459138850916)) (node (lf 7895918115861830975622) (lf 1925327) (lf 3506485) (lf 7895918115861830975622)) (node (lf 810742502202318980) (lf 119311441764505) (lf 98966247473176) (lf 810742502202318980)) (node (lf 1450033) (lf 1908841) (lf 105565330604086) (lf 1450033)))) (node (node (node (lf 106662426886276) (lf 12282388627) (lf 9150634525732254580904) (lf 13422362691)) (node (lf 46730922074131) (lf 55531042086981) (lf 8389402689) (lf 46730922074131)) (node (lf 85837127663781805736230924) (lf 16040730831) (lf 3342667) (lf 85837127663781805736230924)) (node (lf 1035927981531652230) (lf 68725987057749) (lf 125354795368476) (lf 1035927981531652230))) (node (node (lf 13355786375) (lf 105015642742935) (lf 16040911023) (lf 116561655005256)) (node (lf 99516071190661) (lf 118211393167559) (lf 3244303) (lf 99516071190661)) (node (lf 1318945) (lf 941365585509941392) (lf 3506533) (lf 1318945)) (node (lf 483375) (lf 122610177917086) (lf 13422362659) (lf 483375))) (node (node (lf 92918464454791) (lf 95509714830349899516968988) (lf 137454121795762) (lf 125358687682646)) (node (lf 118207768879251) (lf 8560226109437932765320) (lf 3506473) (lf 118207768879251)) (node (lf 1351717) (lf 972894631594852500) (lf 86871082516496) (lf 1351717)) (node (lf 1062946280693858444) (lf 130307497435301) (lf 11275321384) (lf 1062946280693858444))) (node (node (lf 25840603750407) (lf 106115691323553) (lf 16980599003) (lf 136354877866086)) (node (lf 1261025489527685140) (lf 7315529805) (lf 3244349) (lf 1261025489527685140)) (node (lf 1026919682631049348) (lf 119311307448473) (lf 13087473688) (lf 1026919682631049348)) (node (lf 26941055115281) (lf 57731273269289) (lf 117659958689846) (lf 26941055115281)))) (node (node (node (lf 13221568645) (lf 169328347742228) (lf 1925347) (lf 14362001475)) (node (lf 29138736029701) (lf 125907840344261) (lf 3195139) (lf 29138736029701)) (node (lf 990878240020267148) (lf 16040714383) (lf 3490133) (lf 990878240020267148)) (node (lf 10920940892388331929636) (lf 139103053766869) (lf 98966650126366) (lf 10920940892388331929636))) (node (node (lf 13356032135) (lf 104465886920854) (lf 130857723298000) (lf 126457259802696)) (node (lf 117108525670533) (lf 127008023109831) (lf 3424537) (lf 117108525670533)) (node (lf 53328528777241) (lf 14698602707) (lf 3244397) (lf 53328528777241)) (node (lf 1532079) (lf 6510321745) (lf 15301640227) (lf 1532079))) (node (node (lf 110512261111943) (lf 69823350956087) (lf 991287) (lf 138552827412566)) (node (lf 118209782161559) (lf 745551) (lf 3260715) (lf 118209782161559)) (node (lf 55528088969221) (lf 119311441649815) (lf 116557896908816) (lf 55528088969221)) (node (lf 3288719375) (lf 1062975421309026468) (lf 116560312827956) (lf 3288719375))) (node (node (lf 1187857) (lf 106115624206496) (lf 16980590828) (lf 16644923512)) (node (lf 119307817394325) (lf 7315628109) (lf 3293509) (lf 119307817394325)) (node (lf 56628540153895) (lf 1117012018828214424) (lf 10201333784) (lf 56628540153895)) (node (lf 12953460911) (lf 66527500509225) (lf 136351656640566) (lf 12953460911)))) (node (node (node (lf 11074183301) (lf 99517749035156) (lf 16980484325) (lf 15302418532)) (node (lf 46732801122309) (lf 125908377182341) (lf 3293443) (lf 46732801122309)) (node (lf 52228882915351) (lf 53331750395977) (lf 3318163) (lf 52228882915351)) (node (lf 128104447402149) (lf 139103053652125) (lf 15771877406) (lf 128104447402149))) (node (node (lf 40134925950983) (lf 16845889723) (lf 130857454665904) (lf 117661971955796)) (node (lf 7822122132367603810436) (lf 1646665) (lf 3244315) (lf 7822122132367603810436)) (node (lf 106113677910169) (lf 186923151433748) (lf 3482023) (lf 106113677910169)) (node (lf 4094042157) (lf 1053968771944571074) (lf 16912449571) (lf 4094042157))) (node (node (lf 110512261177481) (lf 106115691372719) (lf 843863) (lf 1925216)) (node (lf 118208171532423) (lf 1794253) (lf 3244337) (lf 118208171532423)) (node (lf 125906229469349) (lf 999917878962077846) (lf 136349106503696) (lf 125906229469349)) (node (lf 11745419407) (lf 1071984270166999206) (lf 126455917625396) (lf 11745419407))) (node (node (lf 1543675923) (lf 1614019) (lf 8523849849) (lf 1925246)) (node (lf 17044376608787) (lf 14832738501) (lf 3408201) (lf 17044376608787)) (node (lf 127005338443943) (lf 16846151899) (lf 10201579544) (lf 127005338443943)) (node (lf 11879686289) (lf 15638257833) (lf 109964048269376) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14aa343c2070465 0x26c10a452b8a92 0x12cc2a584ea842b 0x1ac039807a89d7) (w 0x84151407385da 0x11d41a5834d083e 0xd3a344c33308de 0x6e2345c0bb0536)) (q (w 0x3f212ec25d04c6 0x151c284468d827e 0x1a462a485128d1f 0xd72349c41f07a1) (w 0xa541a546958566 0x127624e84b08d2f 0x6e2258c40908d9 0x107c23e41f983f2))) (q (q (w 0x1a6e22384768d33 0x1a762f280b30c95 0xb6426c851f0a19 0x11ac31c469f8362) (w 0x1a8e105821c8d43 0x80c13946a58152 0x1aa615a800e8d4f 0xd32355c45b0d05)) (q (w 0x7140dc46ad873a 0x1ac62a484e28d5f 0x11f2312c625001d 0x139a359c39f084a) (w 0x1ad610b85170a4e 0xdcc32a46b78682 0xdb431846b986d6 0x145a35cc6b90c72)))) (q (q (q (w 0xa0435445178a4e 0x113622682348d53 0x10ca26cc4d90361 0x81c10e46bb8626) (w 0x103410181a68d7b 0x1b060a182788d7f 0x1532361c5490995 0x150424c46c58092)) (q (w 0x1b1e16c80010a16 0x11a2364c207043d 0xe641c243db87b6 0x5541e341098212) (w 0x128625184a0870b 0x128e25285130679 0x29435144a589fe 0x65e0aa81968d47))) (q (q (w 0x1af2365c20d0371 0x27419f46cd816a 0x12242b546cf8722 0x5541fa83c68da3) (w 0x1b5612d82748da7 0x1b5e303828b0bfd 0x196236cc36508cd 0x149c28146db8902)) (q (w 0x12f2267c4cf0a07 0x1b7607984bd894e 0x160236fc13d04f1 0x126400046e1812a) (w 0x1b0c28944998936 0xa2c1fa83430332 0x7740ec82728937 0x12c1fa82c283b3))))) (q (q (q (q (w 0x175414585dc8a27 0x62436582328d87 0x1b8e103821a8d97 0x85a268c4a709a1) (w 0x129c27446e58136 0xa441468634894f 0x13a60b186e2851b 0xb6226ac4d50361)) (q (w 0x107c1e9450b8a16 0x138c2a484b48dcf 0x152629584fe89c7 0x872374c52b0995) (w 0x12242e846eb803e 0x140629f85008ddb 0x3c2370c09b0dc1 0x1a4425a44eb89d6))) (q (q (w 0x125424980008ddf 0x125629f84cc8927 0x98413a44cd8972 0xcfc37780ee8de3) (w 0x1bd60a586e48de7 0x12da37bc0cd01e1 0x83412144b78a86 0x1be6244864a8a87)) (q (w 0x1bee07984e3042d 0x119a37ec04b01e1 0xcc41ad46ff86e2 0xb64347851c8e03) (w 0x133c16143ab8756 0x133e025828b0336 0x10e228ec331069d 0x1d217ec43f05fa)))) (q (q (q (w 0x133407941df83be 0xadc15883748d1f 0x1c1604180be8e07 0x86a383c40308d1) (w 0x71c23b8447038a 0x1c261fd8468838f 0x1c2e0d981b504cd 0x1c36002800301cd)) (q (w 0x1bae10386eb0dc5 0x1c3e06d833906b9 0x1552388c0db0c49 0x86a389c04b008a) (w 0x1c560da820902d6 0x1c5e01a80370469 0x1b8c041801f0c49 0xb0a38cc207043a))) (q (q (w 0x1b540dc471b8a92 0x1b5613c81fd03ee 0x11da38ec5270a5d 0x7f412e471f8836) (w 0x14b2390c27504f2 0x111c10e452d8a7e 0xe1c046853f88f2 0xf22391c33d0682)) (q (w 0x8740a784470e3e 0x624118471f8446 0x1c9e12d81b88e4b 0x19ea394c41f08ed) (w 0x6e420c841308ee 0x1cae3718279038a 0x824357c1db0d5d 0x1cb613c821d0446)))))) (q (q (q (q (q (w 0x1cbe19880b3069d 0x2035c30500d5 0x12416343058942 0x1a1c0ee82348093) (w 0x12ea250c1b9040e 0x21c227471d8e3a 0x1cce01982308e63 0x131239ac3bd07b9)) (q (w 0x115435544c589ea 0x111c209847688ab 0x1aae13a821d0e5a 0x1cb631d828b0cd5) (w 0x6e00d81c902d5 0x10ca018c03103bd 0xa0415e41c9882a 0xaf614283be83bf))) (q (q (w 0xa82152c27f0549 0x9fc15142a184fe 0xefe20a86ba8547 0x107220ac3670e5d) (w 0x5340bc441d8822 0xab613e82ac82f3 0xa4a13ec27d0555 0xba4344429384f6)) (q (w 0x10ce1fa84ce8557 0x2039c00b00e5 0x125c000449f893e 0xa625480288003) (w 0x6c224bc4d30361 0x13b411e41b189ae 0x12a628382d8847b 0xb62267c50905b1)))) (q (q (q (w 0x143c16c44d38a1a 0xde628d837885b3 0xa2261c54b0985 0x149c25d40298a96) (w 0x130627a84c08977 0x12b211ec4f50479 0x151426344ad8a8a 0x125e2a28496898f)) (q (w 0x14d2254c5450951 0x151c00044d78a8e 0x133e2a384ce8003 0x6c2276c54109f5) (w 0x147c27b41b18a7a 0x127e28f849e89eb 0x3a269c51f09a5 0xa0c00742e385c6))) (q (q (w 0x9fe13f800e8507 0x3a27bc5ad001d 0xa1400742818502 0xb7616e800e850b) (w 0x3a174c2e9001d 0x184400744fb8c3e 0x142630a800e8a0f 0x3a286c5fd001d)) (q (w 0x18b4007450f8c52 0x147e30c800e8a37 0x3a293c5e9001d 0x187400745358ade) (w 0x3e2e9800e8a7b 0xbb2006c00d05d9 0x2c1764007800e 0xbb636582368017))))) (q (q (q (q (w 0x1ca155c2df0555 0x55410b40738006 0x15160aa83c88a83 0x1c005800d0c49) (w 0x60c1f045478cee 0x19b4145863c8a97 0x18f41f8866c8adf 0x123424386848b5b)) (q (w 0x139429683c4891b 0x7d40fd87268ba7 0x86a2f4c27904ea 0x1c5410485fd803e) (w 0x71c0ed81b90c23 0x76e355827904ea 0xd0a30ac4810d05 0x1bbc1a14619812a))) (q (q (w 0x18761c8809501e6 0x187e111814f078d 0x5aa314c36508d5 0x86c10e801f0396) (w 0x18b623e8479088e 0x184610486110439 0x7d60fd81f50371 0xd720fdc0c70931)) (q (w 0x89c0cd4677888a 0xcdc084422781e2 0x22a084c46f075a 0x41c105833901b2) (w 0x12f411340a5814a 0x5142c140d989a2 0x38c38c41078aa6 0x23c0668304844f)))) (q (q (q (w 0x154e07980f10132 0x81c07082610465 0x1a262fb85a10b07 0x168a35dc3890679) (w 0x1582365c5fb04c2 0x1bca377c595028a 0xbfc2a346f38196 0x1a5e1cd86968e2b)) (q (w 0x1c9e025828b058d 0x19fc003800b0a35 0x9c613082708e5f 0x1cde01d80c901e1) (w 0x146a0fdc0cd03f5 0x7c054873981c6 0xd8c10d821d06b6 0xcc42fd863d040e))) (q (q (w 0x1cf61b1834c8e77 0xcc42c285ff0172 0x1c4607187108e7f 0x1b1a13dc27b0679) (w 0x23407947418192 0x3c401281988e87 0x9626884bd0076 0x7c420e84d709b9)) (q (w 0x1d1e0e182ef0e8b 0x12a625485330839 0x1d2620881c305de 0x12a23a5c0410331) (w 0x53c0cc44a98822 0x1d3e0e1841c8e9b 0x1d46198836306b5 0xeaa008c01101e5))))))) (q (q (q (q (q (q (w 0x52c0cc43ab8e82 0x160c2d1414d829a 0x3ca3a0c5fb0c1a 0x1d0204cc0410132) (w 0x23c363475388ae 0x9ec19e833f051e 0x74c01484b284f7 0xec037873704fa)) (q (w 0x138418284f903e2 0x134c16c84cf0756 0xa2c1478291011e 0xeaa037c33d067e) (w 0x3141e283c705ea 0x133e07980ef032a 0xc1416c828f0c3d 0x1cdc267808d011e))) (q (q (w 0x145425e852d0132 0x18ac33e806f0a32 0x26413d406f88a6 0x14bc25e80250a2e) (w 0x70c0de83c50a62 0x42012c67d00de 0x1fc18240118082 0x6540ab80f301e2)) (q (w 0x1cbc15c835880df 0xe6c1cb83470a36 0x192c23e83310152 0x86c00f816b0396) (w 0x17ec10386850d7a 0x86c00f816a80ff 0x1fa13dc2070d7a 0xe9c01284570322)))) (q (q (q (w 0x17041da8753074a 0x124424584850746 0x8f428c833c804b 0x13bc26a828f049e) (w 0x47c04a84990756 0x3cc04c8121018a 0x47e022873701e2 0x64c13e806d0051)) (q (w 0xeac1e284ed0932 0xa4404784a90a16 0x114c19e833f051e 0x1a4429585010e4e) (w 0x47c25a84b30972 0x1fc0f581ef008a 0x644108867d0c56 0x115c3a983a30b82))) (q (q (w 0x943a983a5074e 0x122c24883b50766 0xbbc3a74025890a 0x1fe24586848053) (w 0x47e24284910ea5 0x1d2a090c4990a6d 0x14cc29d849300de 0x93e36485fa847b)) (q (w 0x3c4000c0c50001 0xbd41e3819502ae 0x7c426e84d70e9e 0x1cdc290852b0386) (w 0x137213ec529097a 0x55c0f880f10002 0x9f41e281bd032a 0x12f439b85210a56))))) (q (q (q (q (w 0x23412740018a52 0xf1c0a7819501e6 0x14a425e874f05ea 0x1b220dec5210a56) (w 0x6560a781950e86 0x31411e81bd078a 0x7540e981d70252 0x14ac26284d10002)) (q (w 0x14a425e87370a42 0x1b8a000c62b0b82 0x8f61e281bd829e 0x1cdc037424f8e8e) (w 0x314064849880df 0x1bc25984c30252 0x1be29b853b02ae 0x3bc025808f0525))) (q (q (w 0x4424980c501e2 0x10424c408f8e6e 0x4a40cc80c50192 0x12cc25c84c3092a) (w 0x13d403783c7011e 0xa429985390a6e 0x75c11e806f85de 0x18ac12781d503a6)) (q (w 0x23e09980010776 0x4a411ec30900e1 0x137c0f881ad04b2 0x962127c4f1095e) (w 0x136c27981f1035a 0xc2403884ad093a 0x126404081250246 0x3c40778041049e)))) (q (q (q (w 0xb5419140718e6e 0x8f4093408185ae 0x3ac0878081020a 0x6fc0cc82590096) (w 0x7c40bc81ad0382 0x12fc26f85110992 0x126424f84f1095e 0x5c411a41ad818a)) (q (w 0x30c0d680410332 0x1cdc2fd820700e2 0x43c178806280e3 0x14441268081020a) (w 0x126425584bf09de 0x12c02080eb018a 0x75c0cc8129024e 0x6bc0d581d503a6))) (q (q (w 0x17ec108819500e2 0x134426284c10e6e 0xeec0478531097a 0x17ec31581330002) (w 0x1322000c4530b82 0x6640088179093e 0x17ec371814f078e 0x3c431580c508a6)) (q (w 0x12f4268852b0e6e 0x8d2031c5290a42 0x4741bc4071840e 0xf14315874900de) (w 0x66426584d10a56 0x1b8c0a7807102e2 0x1be2fd80f10186 0x8ec0d884f304b1)))))) (q (q (q (q (q (w 0x17ea040c1290246 0x40c24b408f837a 0xa43a4853306f2 0x18ac04783c50822) (w 0x1bc25a84bd0a56 0x18c1dd8079063a 0x7ac0f780450266 0x47c22b85c10002)) (q (w 0x12442458485004a 0xbcc17b83c88003 0xa60e18744804b 0x11e2031c3310e79) (w 0x2037c221088e 0x1cfc30040798772 0x3ae37185fa811f 0x40e0ea81d70251))) (q (q (w 0x4160a7845701d5 0x3bc087c08d0d79 0x1b40bc8198823b 0x20401484c7008a) (w 0x70c3a781030a66 0x9422983c50e82 0x12e429584c3092a 0x47433e84b50966)) (q (w 0x43c07940298bf6 0x1834365823280db 0x1bbc13c4081840e 0xe241c5808f811e) (w 0xe4c0474103870e 0xc1408182d9071a 0x1b40258041008a 0x1cdc06283870cfa)))) (q (q (q (w 0x1d3a036c0c30102 0xf1c1e280110242 0x1ea008c4cb0a56 0x11431e8561065a) (w 0x440cc80390096 0x1b418382d30062 0x1c40b881e70e6e 0x30c04080c50236)) (q (w 0x14dc3a740118bf6 0x10424c83c50063 0x14ac24a80250332 0x4406484b50972) (w 0x1c40b88081018a 0xa406180eb0036 0xec408281910bf6 0x4242807908ae))) (q (q (w 0x624285c10c56 0xf22008c33106a1 0x124400040258e9e 0xa6011827e8003) (w 0x2020c321058d 0x121433640018916 0xee01d86f680db 0x1a52000c00100d9)) (q (w 0x3ba03cc33106c6 0x121430640818976 0x3cc266819c811f 0x1b8c046814f01d7) (w 0x11f434241038d7a 0x7c0b581cb090a 0x4160c886bd0dc6 0xf1a087c4850c95))))) (q (q (q (q (w 0x43208ec4cb0a56 0x7dc0dc410d827a 0x23e248808e823f 0x121424581050bf5) (w 0x115c2fd410588ae 0x48e20883c28243 0x160c2a7820504e5 0x1b52093c5fb0d96)) (q (w 0x16742cf80b90292 0x49c2c186bd00ee 0x3a404784570bf6 0xc543974077890a) (w 0xe5c39d80a9087a 0x1a14325832d0736 0x1cac08981490c7a 0x5ac0d981c50396))) (q (q (w 0x1b8c35e8611003e 0x46c04784570bf6 0x12140c880e900ee 0x40c09040778916) (w 0x424280770096 0xb6c03a4077820a 0xcb41d0800900f6 0x18f42b0846f017e)) (q (w 0x72c39584770226 0x7c0b581b3038e 0x1b8c35e86110036 0xe402580450d0a) (w 0x3a42fd85830206 0x122c24284570322 0x403b833b011e 0x18440dc4001820a)))) (q (q (q (w 0x4cc09d87528037 0xa02000c4850002 0xfcc0364077801a 0x7b426c40018002) (w 0x6241ef410383d2 0x2c28f4105885e 0x46e329800d000e 0x9ca093c25f04e5)) (q (w 0x121432c417984c2 0xf72000c001032b 0xd6a0d5c3610892 0x38c1ae41ad8e22) (w 0xabc38a41af856a 0x1c3c1a6834f0702 0x189406d80a90116 0x1a2c10381ad035e))) (q (q (w 0x151a0d6c3630662 0x1a0a0d8c39f0732 0x6fe30481bd8912 0xadc1f241c18002) (w 0x71e00086828387 0x5dc1e386e90331 0xea422e868883a7 0x40e081c70caa)) (q (w 0x5c4113823483ab 0x3cc25c84950332 0x1af4371808d029e 0x5dc0cc41d7840e) (w 0x7ae22e85f683d3 0xfd402581c703ae 0x432a86690c72 0x7be275822883db)))))))) (q (q (q (q (q (q (q (w 0xa9401080230445 0xacc16784410602 0x116433741f187fa 0x17dc0d681f1044f) (w 0x157c19682050072 0xe1c1dd41ad808a 0x110423e85230632 0x3cc0fe8427096e)) (q (w 0x1b8c046801f02d6 0xf9c24086810d7a 0x6442fb81ad03ae 0x71c32a81d508ba) (w 0x6b60f680010382 0xf841ee81e10371 0x11e4213844308e2 0xacc16841c188fa))) (q (q (w 0xca42a341c787fa 0x120434041d5864a 0x78622e868283af 0x4ec09986090d12) (w 0x60008655035a 0x17fc0d6c4890c79 0xa8a0f8c04b03db 0x8a61a6834f05fe)) (q (w 0x11da11dc0050152 0x1c74079423d88e2 0x9360a7808d078e 0x93e366816b0dc5) (w 0x9ea12cc6290df1 0x8c4071818d0366 0x11a41fd81910d0e 0x1c2c13d427d840e)))) (q (q (q (w 0x19b213dc19104fa 0x13340cc427d8912 0x1b8c046814f01e6 0xa4611a81710d7a) (w 0x109c23b4293840e 0xfd414942b98372 0x9ee13d827d01c2 0xd6c1ac803501c9)) (q (w 0xa4e19883650476 0x7b413d84890bf5 0xb0a13dc00103e2 0x2ec280834f050e) (w 0xa9c07882810972 0xd6c1ac80c301be 0x37e19883650476 0x2d424a874d0d91))) (q (q (w 0x5c4078850d0972 0x8c406180e301b6 0x93a05ac2070d0e 0x8ee30e85850e16) (w 0x2d411d80e10521 0x180436b861d0b0a 0x179c1fa8629040e 0x7b40c8827b0c0e)) (q (w 0xa205ac00103e2 0xfd406f41ed8016 0xa4c244866d0c7a 0x437c822501d2) (w 0xfd406f82928477 0x8ec30385ff0c02 0x8940f8800101d2 0x1aec26940df816a))))) (q (q (q (q (w 0x1c9c081831b063e 0x1a4424a85010336 0xa2c1fa84b50972 0xab418d87268477) (w 0x10cc06c81d30a0a 0x13f426a826d02a6 0xec04c855303f6 0xfd401dc23b01e2)) (q (w 0x26612a82530516 0x48c298826d01b1 0x1704315809881b3 0xa2c1fa825701b2) (w 0x1c0c21681aa8133 0xfec35984670e5e 0x168c3398109014a 0x123c23086850b2a))) (q (q (w 0xa2c30e833b01d2 0x12240f780cb0186 0x4740a640998132 0x3439740a58296) (w 0x11e415b846f01b3 0x3c6359867f0382 0xf8a06cc67f01b1 0xe6406c842d056e)) (q (w 0x19cc1fd86b301e2 0x123c24486850b2a 0x2640b881770c3a 0x7ba04cc1ad0516) (w 0x26413e40f18196 0x117430640998002 0x7c406f80990213 0xd941a64099816a)))) (q (q (q (w 0x96400040df8662 0x4743148600823b 0x1294289411d8002 0x13f416c82ad0712) (w 0x95401d41238516 0xa2c1fa80a504a6 0x66c3a783c28077 0x141427f84d10a56)) (q (w 0xfd4169831b0e4e 0x14941dd414d8516 0x48c280838d063e 0xa2c091c2ad0a26) (w 0x33429d814d09fa 0x12540cc414d83de 0x154c18284b902ae 0x7bc06380cd029a))) (q (q (w 0x294247803b08c2 0x9201dc28b07ea 0x53c03740258326 0xeec1c38025033a) (w 0x1404268852b0a4a 0xc6c393850509fe 0xfd4145848f05a6 0x23427e853b0246)) (q (w 0xfd405280f30aa6 0xec0ba81770516 0xb1c1db833c804b 0x12d425c86910a02) (w 0x1a1414583f5004a 0xe8c31e867d0c56 0x424244866d091e 0x7c405a8099023a)))))) (q (q (q (q (q (w 0x18dc22c863c804b 0x1be234803b87f6 0x204cc45d0c79 0x93435e406f80de) (w 0x17ec336856f0dc6 0x29602583e70c96 0xfec31484590c89 0x1a441a040b588d2)) (q (w 0x234063c0f3096a 0x7f408f40cd8d7a 0x3cc046871e8213 0x141427f84bd0a56) (w 0x76c0838321058e 0x120406685f50bf2 0xf9c0c8828b0c3a 0x199a066c04b08d2))) (q (q (w 0x29405a80cd08b2 0x29623483fb0c52 0x3c205ac13d0b29 0x2d433985a302ee) (w 0x424139827904a2 0x11a41fd864b0c3a 0x19fc0c886110c52 0x18a4025864b0516)) (q (w 0x120432440b58cda 0x29422e80b4819b 0x96000802500de 0xd72037c113017d) (w 0x53c24d40a58576 0x1af40b8808d0dc6 0x2d610380e1046a 0xf0a070c13b0c19)))) (q (q (q (w 0x18b430540f18a56 0x64405a8387071e 0x117407040b58c0e 0x180402580b50bce) (w 0x4cc09d85ff0b32 0x81413c40b58c52 0x1572083c54f01c3 0x41c13c8721040a)) (q (w 0x2d409c8133025e 0x1da012c001004a 0xaf203bc2af056a 0x17f410e40b5882e) (w 0x4761b484b0820f 0x1962012c001004a 0xd24110411f8912 0x53601286da8247))) (q (q (w 0x11ac1a3840906e9 0x17ba0a9c6bd08d2 0x18b432c815308ba 0x644074814d0cae) (w 0x102000c001004a 0xc041514025808e 0x11e1ed83de8083 0x11d20a6c36d08d5)) (q (w 0xb407d4153883e 0x109c23e4157846a 0x35c226835c82eb 0x15602a828282ef) (w 0xd6c0c9c31103bd 0x19e033807c8357 0xf4a023c04707b9 0x14b41e3407d877a))))) (q (q (q (q (w 0xcc41ae41ad8a2a 0x81c399868683b7 0x7c6145861883df 0x9e20fdc0330319) (w 0xd2a0fac14503ea 0x72c250423b8662 0x1b8c23c847d08e2 0x1b8c12d86ae849b)) (q (w 0x94e1458342849f 0xd32040c08109cd 0xa212ac34b0042 0xa6111821d0416) (w 0x95e04a83910685 0xd4a136c4850c55 0xf7213dc0b70536 0x72c0b342918562))) (q (q (w 0xab625385308527 0xac61ad831106b9 0xeba15ec36506b5 0xd3a168c35d0622) (w 0xd6a169c34d05fe 0xd9401ac359006a 0xcc1ae42d58662 0xcc41b186968067)) (q (w 0xd9c05686ac85af 0x80c22040ad8662 0x8f620f823c85df 0x11a2178c3390d29) (w 0x102c23442f38812 0x101414c82ca85eb 0x103a165c2af064a 0xa6411d42f78322)))) (q (q (q (w 0xc6e19b835a8477 0xa4e1ea829307a1 0x18820abc0d302ad 0x9b4311845f0e12) (w 0x9b40a68622863b 0x9b630d831d0c2e 0x5da18ec1830469 0xeba016c02d005e)) (q (w 0x2cc35e42df85be 0xcde20184668647 0xa920fcc1f303f1 0x11da19ec0210692) (w 0x49c0dc43418886 0x18b40d084710396 0x11ac1a3847908fa 0x16ec35e84690dc6))) (q (q (w 0x100422f85b88343 0x38c0d385b30687 0xd0c23443498056 0xd4e24485b48687) (w 0xde612f85ab0b82 0x9ac13383430c21 0x13dc07185b301ba 0x1bac103821d0106)) (q (w 0x44c31640dd86f2 0x93c13c80bf0692 0x8bc06e85ab0342 0x87404184f701a6) (w 0x2fe2dd86eb040e 0x13dc05a823f0e61 0x5640c081830372 0x632069c2070b76))))))) (q (q (q (q (q (q (w 0x2fc11a80d30e12 0xde410d86eb043a 0x3dc03740dd840e 0x11ac0d08279049a) (w 0x81c10e86eb0b76 0x1bc1a985aa80df 0x6c0e280dd0012 0x170405f823501a6)) (q (w 0xde410e86eb0436 0x6e38382070b76 0x1af404186eb09ed 0x6e00d868703de) (w 0x16fc2da84810b81 0x35c1ae401b8036 0x52c14583c680df 0x6c24285bc817f))) (q (q (w 0x12142e0401b8b82 0x16d206ec5bd01a7 0x114079401b8036 0x11a420085b8808b) (w 0x52e00d85a908c2 0x6e00d84630b51 0x5342b284030001 0x11a40a585a50b6a)) (q (w 0x16d406e801b0b66 0x37622d85c08037 0x16d20a5c0c306c1 0xd42069c5bd01a6) (w 0xe7423c41a1888a 0x2fe1fa80be83df 0x16c210ec14d0ac9 0x1bd42d3423f8c52)))) (q (q (q (w 0x14c4253821d0036 0x10242db85af017e 0x3742d984690806 0x16cc11f82f50b4a) (w 0x33c178401b81ba 0x110418781c8817f 0x6c06940dd8872 0x34e01182a08037)) (q (w 0x15b210ec36b0d29 0xbfc19e423f84da 0x93e19882bc849b 0x2fa11dc3630475) (w 0xd8c16540bf86d6 0x9b61cb82aa84cf 0x1b8a0e9c3eb03a5 0x340f642ab82b2))) (q (q (w 0xe7405c853e83db 0x1c4c3628570857b 0x109c0ff84408597 0x11bc1cc847883ff) (w 0xb6c17283a085e3 0xc3e180847c85cb 0xf1a069c2ff01a5 0xa8a10bc217055a)) (q (w 0x196a19ec023079a 0x33c28d406d80da 0xc060434381aa 0x120431e40c18012) (w 0xd4e22881208693 0x1a121bcc6150d01 0x11fc3324381890a 0xe4e23f86628717))))) (q (q (q (q (w 0x1262182c01b0609 0x6c34f43a38036 0x6e00d8102874b 0x40e2bd83670ca9) (w 0x40c1b283710ae9 0x18fc1b685728207 0xe9e1bd83ae86e3 0xdc6232810306e1)) (q (w 0x14f21d5c1c90875 0x197c00680070016 0xb6618282d88763 0xd6a182c14504ed) (w 0xc3a1d9c33901b6 0x11bc1d0430f85fe 0x6921dac47708fa 0x11d21dcc1a7002a))) (q (q (w 0x114c33943c7888e 0x16221e6c4510793 0xf0a1eac09b0126 0x35c38043db8e36) (w 0x61415d83e087cb 0x104c20c84768803 0xec4240867e8813 0x19ec17582e705c2)) (q (w 0x12141d842e18812 0x8c40fd823285cf 0x8601082a083f7 0x33e06780a301f5) (w 0xe12175c44d06b5 0x35c11b43b18516 0x676025819c8813 0x77a019c0370065)))) (q (q (q (w 0x13407e4037806e 0x77e0aa8212809b 0x3ea109c04b058d 0x27c1d140b18162) (w 0x103e1c38698813f 0x6e2208c4850b9d 0xb84119825b04be 0x54412382188827)) (q (w 0x105e21583d682a3 0x16542fd81430da9 0xf5a20cc2e10afe 0xfe41e844338682) (w 0xb840dc443b877a 0x1ce17080728373 0xbb212ec2e104b9 0xb8439042ed85c2))) (q (q (w 0x118e17086d4889b 0x17a2003c2e1000d 0xb84005447585c2 0x36170800c8017) (w 0xae20e0c2e10381 0xb8408442b985c2 0x1de17080768213 0x7e20fac2e103e9)) (q (w 0xb840f641f985c2 0x3e003800e83db 0xb86342848b0715 0x3a1c5c48b0cc9) (w 0x159a007c00d0016 0x11fe3708563013a 0x6e2249c20f0639 0x9cc093849784b6)))))) (q (q (q (q (q (w 0xaae15582030933 0x152a24dc3910b29 0xc7424ec44b07fe 0x124e249851a863b) (w 0x176a24bc25f092d 0xc940e4449f890a 0x164c04a857a8943 0x165404a857e894b)) (q (w 0xf7e21783de812b 0x198a1bdc37b0741 0x1a121d0c6650906 0x1c5c14044a9891e) (w 0x12b630a86608957 0x1102138c13f04e1 0x12b434044af8652 0x12ce36e8518895b))) (q (q (w 0x1a1225bc4890951 0x109c0dc44bb88b6 0x80c2138498897f 0xdce1b984b08983) (w 0x130e0aa828b0d6d 0x131e0aa86b5067d 0x19ca024c3210091 0x116c23483fb08be)) (q (w 0x1326179857088b7 0x11d2022c1390089 0x7640fd44cd8282 0x11bc23c41fb8462) (w 0x1356216843e899f 0xf4c011830f0541 0x4fc378430f87a2 0x115622d845489af)))) (q (q (q (w 0x110222dc3910b25 0x42414b81ed064a 0x7b61e983d108de 0x69a14bc20d0461) (w 0x110c0f641f983f2 0x7b620f8729047a 0x1502033c067092d 0x10140f643d38d62)) (q (w 0x1c005850683db 0x138c10c44d9801a 0x137611e810889b7 0x6e226ac32509a9) (w 0x110c2388047085e 0x10b406c44df884e 0x139e244857e89c3 0x1a0c275c4890cc1))) (q (q (w 0xa46216829089db 0x6e21e2c3eb0789 0x4162218471020a 0xc3a277c30b086d) (w 0x100c20f87290886 0x13c62448672861f 0x11f203ec3f900f9 0x5cc0cd44f38856)) (q (w 0xf961b383e482e7 0x33a1c2c3eb0709 0xff414840cf86ce 0xec61fa83b08523) (w 0x11da26fc3fb09bd 0x11c425f44f58396 0x1a4a25fc47908fa 0xa4406c4405880a))))) (q (q (q (q (w 0x110c23c44f788de 0x170c1fa85dc89f3 0x14160aa86fa89fb 0xcd435645078096) (w 0xe7423e4335814e 0x12fc0fb82768a23 0xe5c1cd85468a27 0x137e26f84788a2b)) (q (w 0x111423786970a8d 0x80c26084408a2f 0x29e05386248a47 0xa74005800d04fd) (w 0x62425f429d853e 0xe7426f85108313 0x12fc1318512853f 0x137e24b82ec84c7))) (q (q (w 0x144e28a851708f1 0xcce1cb83330695 0x98e1ce813d04c5 0xf5a0dfc08f037d) (w 0x6d413441238246 0x1402041b58366 0x9a62718540800b 0x24c09b80810a81)) (q (w 0xf5e09f844c8103 0x92404984db01e5 0x12c049850489b7 0x14ce38486728a2f) (w 0x10f210cc2ad0431 0x20c05e42ad862a 0x12fc0fb81268a73 0x43608681168a77)))) (q (q (q (w 0x4d609a815509b5 0x10f226dc7070cb5 0x1c24322453f8392 0x164409b85788a97) (w 0x13561fe84d48a9f 0x18f20c5c18b0461 0xa5a1f6c67307da 0x15fa0fcc1f904b6)) (q (w 0xca400342978d3a 0x96c2a14553864a 0x87606b821c8a87 0x1cd2058c05d0161) (w 0x26c077455d885a 0x9cc12181088acb 0x15b606686408487 0x1a042b7c4810cc1))) (q (q (w 0x161614583c28b07 0x15022ccc3130879 0x115408d45418ba6 0xd741be83ae8b3f) (w 0x36c13f437d86be 0x36c04545a581c6 0xd62045c339041e 0x146a19cc2810506)) (q (w 0x8340844487890e 0xb6c17c83aa8b4f 0x170c27e82128757 0x84e2eb86c30baa) (w 0x1f2149c4030525 0x64c1ae407d883e 0xd9c19880d707ca 0x246048809e8327))))))))) (q (q (q (q (q (q (q (q (w 0x130a04fc4850c49 0x4cc2b245a98136 0xb4c19e834e8b57 0xcf61c7868485a7) (w 0x14cc1b2845f0cb1 0x14ce15b855c88bf 0x6cc0e281cb01b9 0x71620186d881bb)) (q (w 0x192c341845f08d5 0x157622a865888bf 0x6e218dc3ad0635 0x173a1d6c413041a) (w 0xfb41fb83bd0802 0xf321f6c63d07ce 0x58428d4401814a 0x18f41fb83ed0b9e))) (q (q (w 0xe6c13380d882c3 0xd8c24586850666 0x117c332823b0532 0x9742d142678c96) (w 0x4bc09882750533 0x9cc24b83528263 0x3ae09880eb03ce 0x12c07581bf0cc9)) (q (w 0x2a42e7859502c2 0x192c0af81630172 0x18f40468465029e 0xac205cc45f04ce) (w 0xe6c1ce80d90a72 0x1994245868504da 0x1a12075c331068e 0x1994098c48b0d32)))) (q (q (q (w 0x15fc05c801f01d6 0x2e6133845f0c96 0x146c19883670801 0x7c05c80a30686) (w 0x10da05cc45f0c96 0x99c169830d062a 0xcc405c834f079e 0x192c19883590c96)) (q (w 0x5861c5845e81d7 0xa74075831309dd 0xf3c0b08685072e 0xcc41a7834d05a6) (w 0x2e632582670172 0x4c2075c04b03d1 0x2e4332845f068a 0x107c03f40b98c96))) (q (q (w 0x1a1203fc45f0cca 0x199422f848b0e52 0x2e403f83d10886 0x19cc229845e80ff) (w 0x1ce203fc07f07f2 0x7c1a740b981b6 0x15fc1b383430046 0x165428886848263)) (q (w 0x5a40e580810916 0x19b41aa80010bca 0xcc409880c30b9e 0x42bf40818cca) (w 0x3ea098c355082a 0x1a5433981d30072 0xc8c11482870bf6 0xa5c2bf8367082a))))) (q (q (q (q (w 0x53c0b682110002 0x173c336833106aa 0x192c22f807f0102 0x541b380fa82c3) (w 0x8c28e4169803e 0x4dc28241cb803e 0xe742ca809303a7 0x12c008848b0d0a)) (q (w 0x15fc0e583630c7a 0x7c09885e502d2 0x173c33681610046 0x192c22f807f0102) (w 0x16941a940818cca 0x58615d84928263 0xa8c17c83ff05dd 0x19940df83cd00f2))) (q (q (w 0x11941e680790082 0x117c03f80810046 0x117c01181310c96 0xd7401581a680ff) (w 0x4c61ff82bb030a 0xe6c05c82b101b1 0xccc1a7834b003e 0x123430641698662)) (q (w 0x2e4249416982d2 0x5a410181310772 0xd4c1e683ff0306 0x117c040807f0662) (w 0x58418e407f8c96 0x137a098c353079a 0xf34047813102b6 0x1274118413186a6)))) (q (q (q (w 0x2e40ad808f092e 0xf340c1813106ae 0x20403f866506a6 0x42203fc55d08be) (w 0x55410b40818c22 0x4c60f6830e811f 0x1a0b0c429095d 0x1d203bc077055e)) (q (w 0x11542ec407583ca 0x3e1cc800e82d3 0x5a62ea811d02d1 0xbd42e1804b0965) (w 0xc3c36141cb82d2 0xafc2f181cb04ae 0x11fc19d813702d2 0x2f20e5c58101d2))) (q (q (w 0x18a42eb41e58006 0x72e22a85d90396 0x17640e5814d0acd 0x1ba40cd41cb88aa) (w 0x106c0f381710786 0xfec21b843f07c6 0x12fc1cf800e8337 0x84a007c42d085e)) (q (w 0xa9c27f819b0632 0x106c1c383db0946 0x1b0c023834109f2 0x3c2eb85dd09fa) (w 0xafc14f83fb061e 0x5342b3804b0396 0x5a422a85d90bc6 0x1442007c2f50b86)))))) (q (q (q (q (q (w 0xd2c023c2550082 0x66e1b28331073a 0x1442098c1310bc5 0xe741a586d90796) (w 0x178c09883650662 0x1bb40e584550bb2 0x51407041318bca 0x1b7c1d4859681c3)) (q (w 0x11c41c381090776 0x161420d847708fa 0x13fc280852b0a4a 0x154409c83210092) (w 0x72c2f285d101c2 0x170c00785df07de 0xdb42b385e305ea 0x175c0b482bf0d86))) (q (q (w 0x177422a85d906ca 0x11ac2f284890262 0x169c139400f8bb6 0x1784240800e8263) (w 0x4f4226400f8bca 0x3e00785da8273 0x2141ad837f089d 0x108421d41698106)) (q (w 0xc5c03a41cb853a 0xd94198835880eb 0x15602e805483cf 0xc1202ec2db05bd) (w 0xfe429941e9840a 0x83c06d82348427 0x3e232800e8453 0xb5412780830501)))) (q (q (q (w 0x127c2f0408383ce 0x240f2400f801e 0x95404180de83cb 0xd32041c33106ca) (w 0x169403c41e78206 0x34434640798536 0x15d4049858a8463 0x31406483a2849f)) (q (w 0x120c240860484af 0xa5e274849684cf 0xf4214fc163082d 0x115432a429d853a) (w 0x2c61b780b0854f 0x107c21d80d300f9 0xaee22184f681a7 0x3aa169c3010755))) (q (q (w 0xa2c25140eb87de 0x23e1f5808e85bf 0xbbe2be809b0bc5 0xa04141806f0a4d) (w 0xbe620f843280df 0xb32182c3810cc5 0x28425543138aa6 0x1a02050c207015e)) (q (w 0x12ec32b8305029a 0x1764000864c815f 0x7e2182c3c10b52 0x3c2f241f98306) (w 0x1ae0e6806a801f 0x20610184dd0101 0x7ba0e6c6990c59 0x65432641a18342))))) (q (q (q (q (w 0xc16182863e832b 0x29218bc4550c61 0x115435c40a581aa 0x171218cc46b08ca) (w 0xd5417a87070002 0xc762b8863306ea 0x9e2199c4bb0cad 0x117432c43438102)) (q (w 0x96c22a83458bde 0xda413c810904ea 0x120433842758962 0x18c436c830e869b) (w 0x2642f5435b88aa 0x18da04cc27508c6 0x18ca13ac3fb08b2 0x7740c743498692))) (q (q (w 0x12d41e98634831f 0x24c022835b0703 0x161c319855504ea 0x171409e81410c7a) (w 0x26417a83490c76 0x26c1c08564827b 0x171436c862f06b6 0x32c01d84550c62)) (q (w 0xbd4097813d0b36 0xee1a4863b0132 0x4f604d82690ac9 0x6ec0b88497046d) (w 0x14dc3a7841d032e 0x125429683a3078a 0x85c272828d051e 0x30c06280c90dca)))) (q (q (q (w 0x3160aa809b027a 0x1b92064c629062d 0x13342aa804509c6 0x18bc04d80c50b36) (w 0xf9c31b81550192 0x11a438486330c6a 0xd2401d85eb0e0e 0x4bc30782f50b8a)) (q (w 0x1c24328403b8132 0x1204326409988c2 0xbcc01d40c58cb2 0x110425084388077) (w 0xc6401d84c88193 0x1a84314831c8077 0x115417984650c62 0xee18c803b001e))) (q (q (w 0x582098c13103f5 0x10a429f413d83fa 0x96c24b825f0212 0x1214319414185b6) (w 0xaac0e641718c7a 0xd44002810c832f 0x45c22283830482 0xb842428392800b)) (q (w 0x5841fe8140821b 0xb8c0e441178652 0x7fc16683fd00a2 0x524255832d087a) (w 0xed419186a5068e 0x9340b58427022e 0x9cc09381790226 0x2040cb810703da))))))) (q (q (q (q (q (q (w 0xaac37186bd0686 0x5c40078207021a 0xd8c386823480a3 0xc1a7818d06de) (w 0x7e0b6801f0046 0x5241a780f50469 0xa6c0328019031a 0x8a40ca40198006)) (q (w 0x652032c18d05c6 0x1d440ca40f581c6 0x72418a806501ea 0x64034832d087a) (w 0x9841fe801f039e 0x42424b811704be 0x66223844504b6 0xebc08d83e50291))) (q (q (w 0x642208325065a 0x45c0f6826108c6 0x11dc237825b0212 0x109c23e839d08aa) (w 0x13541e64019892e 0x4540e7816d000e 0x11bc00c83b508c6 0x42408b81ed08ee)) (q (w 0x125c213847d04b6 0x7e22a81948033 0x5c402882110031 0xb241a083e08033) (w 0x148c06481f90306 0x4242138019081a 0x97c12d8171092e 0x14635381308033)))) (q (q (q (w 0x35c00f40658032 0x1a613981fd05da 0x11f427c843507b9 0x52407381110566) (w 0x150c044818b0256 0x7f408482ed041a 0xff42318273040a 0x224085406980d2)) (q (w 0x4f417382ba8113 0x110c23781050522 0x6403283fd00d2 0x12142bf401982e2) (w 0x91410a40658aee 0x326240860a80d3 0x17fa073c4830c95 0x3d630386010b52))) (q (q (w 0x37a082c25f0e49 0x16a42c7410b873a 0x16a433541178b0e 0x6000800e8237) (w 0x15aa08bc1170ac5 0x16a42bf40f581ea 0x2a4110413d8c7a 0xd941a540a98416)) (q (w 0xb7c27f41418662 0xe5c23d41618092 0xc14327416b88de 0xccc1b4863a82db) (w 0x62e244860282e3 0x1c242e584590b9d 0x41e083800e832f 0x17320ddc4110b91))))) (q (q (q (q (w 0x3a0cbc1bb032e 0x56400740ab8156 0x6ee10d800e82b3 0x3a0e6c21f001d) (w 0x2cc00741f98d0e 0x7ee111800e8167 0x3a05ec2110179 0x57400740bb8176)) (q (w 0x7fe103800e82bb 0x3a103c209001d 0x58c007415f82be 0x5960b2800e82c7) (w 0x5ba0b3c21102cd 0x1af4007416f8422 0x82e371800e8413 0x3a106c6cd001d))) (q (q (w 0x1c8c0074215882a 0x86e38c800e842f 0x3a10fc6ab001d 0xa400742218d4a) (w 0x88e15e800e8053 0x11fa060c2110181 0x1a8c00742418422 0x48e091800e849b)) (q (w 0x14e212dc2110525 0xa5c00742618422 0xa3610882ee84eb 0x3a0f2c21103c9) (w 0x1c40074211853e 0x286050800e80e3 0x3a147c343001d 0x20400740a98152)))) (q (q (q (w 0x2062a58646801f 0x732053c27b014d 0xbe417f84470042 0x8634c872903da) (w 0xeec29086910d9d 0x1a0c1c883210752 0x164c0a3855f025e 0x17dc23186610286)) (q (w 0x9ee17a8654839b 0x1952149c2d30549 0x51c0c540998132 0x14bc28180490ab2) (w 0x193c14582090762 0xdc435c80f707ce 0x3a423584690e0e 0x17bc13d85c70c9a))) (q (q (w 0x12632c86550132 0x17ba08fc11f0c99 0x180c02484630132 0x2660ca8049823e) (w 0x10ca0c5c06b00f5 0x9dc12e842b02c6 0x594150419589ba 0x85a0b2c021032a)) (q (w 0x6b20cac6910516 0x6b6129828b07d2 0x38c0c382650471 0x85e18682ac830f) (w 0x15e2009c0130a39 0x1942bd870908b2 0x1a3c07540658afe 0x125c1a240eb8096)))))) (q (q (q (q (q (w 0x12fc0fb817504e6 0x193a11cc11f0c06 0x15d412787070a0e 0xec0cb84650092) (w 0xd1c1048344849f 0x4dc127846b06ea 0x180c01d82bf0b16 0x1242ba864d023e)) (q (w 0x93e17a823908ca 0x93c1ce830f02d9 0xafc11c82f5032e 0x15d408f86030076) (w 0xb0a08fc4650092 0xa410a4027804e 0xbc0ed40298166 0x2cc06a80fb005f))) (q (q (w 0x65a014c02906ce 0xdec23c40b38352 0x3ee1af867700ba 0x19940a684510cc1) (w 0x1a9c0cb416d8132 0x80e10181968353 0x5b20afc15f032d 0x3dc07d42158916)) (q (w 0x28610480a101ae 0x854057809908c6 0x3de1eb83530676 0x3dc0558143043d) (w 0x5b2055c215015e 0x3de04c8029021e 0x3da07dc4850791 0x2840f540ab8156)))) (q (q (q (w 0x3c360828f027e 0x5b424080af0052 0x3e05586830132 0xa61fa828b02c1) (w 0x3e04c814d001d 0x3a026c1470099 0x14c0cb400f88aa 0x266205819680a7)) (q (w 0x119422a814d0091 0x125c0ba86848143 0xac411b83a70916 0x17ec33283e50066) (w 0x2ae06a80a10d06 0x17c4245826d0bf1 0xefc211843c815f 0x8dc24b825f04de))) (q (q (w 0x1a02057c0fd015e 0x2bc330848108f2 0xcbc1bf834b0546 0x17435483af074e) (w 0xd401981db0562 0x35402680ab0142 0x29411880cf00de 0x19ba019c0cf00de)) (q (w 0x1afc0cb403588c2 0x29422b8034809b 0x73a019c0330142 0x414098403583fa) (w 0x5d425f84c1092e 0x90c095808880bb 0x11cc2138413092e 0xe9c267406f88c6))))) (q (q (q (q (w 0x101c3494089875e 0x2be243850c8157 0x682067c4550a3d 0x121429e40d5873a) (w 0x18a406740f78a36 0xba417180f70a8e 0xe7405e40cf85ba 0x189207ec34f0696)) (q (w 0xba42cf811d01ee 0x65a082c2e305ba 0x41426c410f881a 0x41617482dd05c6) (w 0x65a055c0ab04b5 0x14d42d4812b85ea 0x151c05584fb029a 0x9fc142810501ee))) (q (q (w 0xba4067859f0a12 0x2ae17182dd0a1e 0x14d422a80010a79 0x167c17a8197029a) (w 0x2ac17182dd05d2 0x41616d81ca81ef 0x5a2098c14508e9 0x1408c4087810e)) (q (w 0x4660ad8196800b 0x65a0a3c159032d 0x8040cb415983e6 0x5861ff819682b7) (w 0x65a02fc05f032d 0x16c0cb406180c2 0x16602c819680b7 0x65a027c04f032d)))) (q (q (q (w 0x5740cb405780ae 0x5a60bd819682bb 0x65a0b6c17d032d 0x6140cb417b82fe) (w 0x5fe0c1819682fb 0x65a0c1c19f032d 0x6940cb41818302 0x67e0d18196830b)) (q (w 0x6320cbc1a7032d 0x6440b3418d8322 0x146c07b809e82cf 0x4b40b2409f8a7a) (w 0xd7419c812701ca 0x137411e83770372 0x167c1418281001e 0xb7406782e305d2))) (q (q (w 0xf4420184050422 0x143c142827f083e 0x100c31280af0156 0xa1413f841f07a2) (w 0xf8204fc09f0a1e 0x120404f40ab82fe 0x11b204fc53d0a36 0x8a404f40af8132)) (q (w 0x33a00ac015019f 0x4742ff40cf80b6 0x15e2072c03b0c06 0x6fa050c7090142) (w 0x9c0cc40f784d6 0x9e27f84cb007e 0xd8c35681af014d 0x67a01fc331073a)))))))) (q (q (q (q (q (q (q (w 0x14c01940a78232 0x596051809e825b 0xca0c8c1ab03b5 0xb61988003005a) (w 0xce00183310259 0x61a01bc311006d 0xc041d784bf078e 0x3f415882a305fe)) (q (w 0x2400180e305aa 0x9b423384030662 0xcd405b809e8013 0xcc40c840b78216) (w 0x4e00b801281fb 0x33a00bc02b005d 0x7740c6402b82fe 0x83c06d82290466))) (q (q (w 0x36e04c86fe805f 0x42e0bf8161032d 0xfe4109816b0539 0xef434c81ed01a6) (w 0xc2c2cc412d883e 0xc9c156836082d7 0x1144332418782d6 0x60e0c180dc8323)) (q (w 0x6040bf81930769 0xd434d8303046a 0x9cc24b8175084e 0x1b0201ac0d70406) (w 0xe4426341998406 0x129c0ef41a1813a 0x9cc09f81b48347 0x7b4069413f84f2)))) (q (q (q (w 0x14c01540d38d32 0xae10181210216 0x27c38780370765 0x14c02d80f9019e) (w 0xeb40c18034806f 0xd606b819902d2 0x67c22384f5092d 0xdc01a82350812)) (q (w 0x6423180d7057e 0xae01581210406 0x68433680d30791 0x9b416840358676) (w 0x192c198836707ca 0x35c20c82bf006a 0xd4c112801909ae 0x7c074800f0056))) (q (q (w 0x64424284910c1a 0x1f4336402b821a 0xde02583cd0a0a 0x104002c01d0009) (w 0x14441ce80d5083e 0x234049859503de 0x165413185a2803b 0x72020c1370266)) (q (w 0x114c2a086730576 0x107c03683f302aa 0x7bc35985110836 0x15fc08684910c1a) (w 0x760c884850056 0xdc029c01906a5 0x1fc00e85950126 0xac2bf864b0082))))) (q (q (q (q (w 0x1214248860d021a 0x111c091401d8322 0x1ca420f86990886 0x43422a801d0002) (w 0x192c03f802b0afe 0x67a00ec191090a 0xae40b68347002e 0x111c103809f08f2)) (q (w 0x2a40fd81bb0176 0x8b409040178406 0xd1c00982b1033e 0xde1988085017a) (w 0x3bc2d680f10969 0x147406182870536 0x16e04983310562 0xd4c1e681610155))) (q (q (w 0x137c1e6407d86ae 0x16c03ec07d06a6 0x2e4090405b8b2a 0xdc02d807d0562) (w 0x15fc10183310896 0x1bc1a9403781b2 0x109c2128397006e 0x11dc23c806d0836)) (q (w 0x15fc0f780410e52 0x192c00e80170056 0x1834086801f00fe 0x5e0c884850922) (w 0x36427082b707b9 0xbf421784be806f 0x80c1e680370736 0x5c2378443003a)))) (q (q (q (w 0x1244306801f0c96 0x5e0c88485021a 0x7400b81610799 0x5840bd83de802f) (w 0x110c23881b9079a 0x76086842508ee 0x110421e81610391 0x740d9817505f6)) (q (w 0x1214248860d0406 0x43421282db0322 0x409683cc803b 0x1acc2ca801d006a) (w 0x1154248860d003e 0x1214015857f021a 0x48200ec0170322 0x1b400085a90032))) (q (q (w 0x43422a84910c1a 0x644242802b0afe 0x34c07d4035802e 0x1214248860d006a) (w 0x5c19d810d0322 0x2543798298806b 0x11dc1788387084e 0xaec2fd80d90382)) (q (w 0x18f400c84d50566 0x125c2fd40198afe 0x3841da8457084e 0x65427f80250ac2) (w 0x4bc00c828b07e2 0x80c2bf8273051e 0x31a00cc33b02c2 0x42c2318039025e)))))) (q (q (q (q (q (w 0x183414583530406 0x1b400c80530136 0x7401a83cd01a6 0xac2bf80170676) (w 0x1214306810d003e 0x27a00bc1910922 0x1e003800b001a 0x15f2005c02302cd)) (q (w 0x82a006c6490236 0x38c0384019828e 0x17c059401d8302 0x32c2d5401f82b6) (w 0x961cb80068047 0x1632015c307000d 0x92c1248663015a 0xde24d864a806b))) (q (q (w 0x10631e83b10cd9 0x14e2a685a90ab5 0x91c359802b0749 0x12fc0e88245099e) (w 0x9ac09581be8057 0x28c052809e80b7 0x122401b406d8662 0x1c05a8086806f)) (q (w 0xac416b823b00df 0x9840f280bd01fa 0xaa428540718662 0x84c082854680fb) (w 0x55410c838480ff 0x3dc38484f0810b 0x1b9c00583d0810f 0x2da005c1530886)))) (q (q (q (w 0x96407b40098012 0x4741b28008812b 0x37c12a80708013 0x28e384833106ca) (w 0x2e201841f0015 0xe1c25f81b304fa 0xe9400d8172814b 0xedc16282a909a6)) (q (w 0x1254280806902a2 0x3cc25a84b90d62 0x119c0b883ef0096 0x19ac2be84030276) (w 0x2943138679051a 0x4f200dc38d0712 0x6e00d811d0912 0x10401581a30a61))) (q (q (w 0x100c13e84890cfa 0xe241c3811d08ce 0x3a411f836d071a 0xdb419b402b8036) (w 0x24403e40418036 0x140c01383b70582 0xe14047852f0a56 0x3a411f872d0c76)) (q (w 0x19ac1f581550cf2 0x1041b98389071a 0xcec01b801b0056 0x123c07b8087012a) (w 0xd94023401b80b6 0x2c08e83310282 0x1904013c4bf0366 0x26436c86408057))))) (q (q (q (q (w 0xe8400d83870056 0x16a432d402b8036 0x4ac020c00b006f 0x47431984bf0366) (w 0x11c0a68576808f 0xe84015801b070e 0x28c320402b8036 0xa54037405b8cc6)) (q (w 0x2f407e82b10476 0x37c12a81e504c2 0x1c24198814106ca 0x1a4073805a80d3) (w 0x16a4279865a80b7 0x10608e86330082 0x15dc1ca80470cc5 0xe1c02d83870b1a))) (q (q (w 0x196a023c02b0036 0x1c2432e8085038a 0x23406d8287006a 0xd6320814101be) (w 0x18cc20184c30cb5 0x2741b6811d08ce 0xd41b6858d015e 0x6c1c3802b008e)) (q (w 0x17ca00dc01b0cc2 0xe3c305402b88ba 0xdc2bb40358c0a 0x3d201bc00d071e) (w 0x12fc0d9812b0016 0x11842f64047870e 0x1524163405b8102 0xac190828b0a8a)))) (q (q (q (w 0x174165805b00a6 0xc5421f83e703ea 0x106c0038447061a 0x11f435982f108f2) (w 0x7dc0db836906ca 0x16e0ba800b097e 0x74a02ec391022d 0x190c2c480930096)) (q (w 0x2c02d805d06e2 0x6c072836906ca 0x16e1c3817506aa 0x16c2bb80410c81) (w 0x6c1c380470256 0x106235836906ca 0x33201ac0350c01 0x1c1c006405b86ca))) (q (q (w 0xec1b2805b071e 0x19042d484da801b 0xd401d800d0aee 0x6c23583650082) (w 0x1164040400d8256 0x15e423085688083 0x1c2429d802b0b52 0x10409581750016)) (q (w 0x6c1aa80e5008e 0xda41c3800d0106 0x1c1c01b402b88d6 0x4ac01a803b0ada) (w 0xe1c00680830056 0x9c051400d8036 0x2c33685a90c96 0xe1c1aa80e502ea))))))) (q (q (q (q (q (q (w 0x2e2bf812b0036 0x2c314833d0c95 0x2e0068665001a 0xc34185814b0df9) (w 0xbdc298843f097a 0x70a006c3d9078a 0x10c4006866f0312 0x4242d085470266)) (q (w 0xcc425f82630d66 0x144420d84f905e2 0xfc31c81ef08e2 0x103c33481550cd2) (w 0x6c3048661070e 0x9e2838638801b 0xd2c12a807900e1 0x9c015c36300c6))) (q (q (w 0x4dc049840f0cd2 0x19841c3800d0b26 0x7ac00583310af6 0xcc4015400d8016) (w 0x17dc0ac81268057 0xe1c25f800d08ba 0x1a0c00d800b0c12 0x12642fb400d8016)) (q (w 0xd60ba820308ba 0x7a42af82690089 0xd422e85f7092e 0xe1c0ba86990cd2) (w 0xe442c9857b0136 0x1824330800d0c8e 0x2c341801b0016 0x2c341800b0b06)))) (q (q (q (w 0x95401981648017 0x191c198810303ce 0x66422d80e906aa 0x23c337400d870e) (w 0xd2c046806d050e 0xcc408181e704aa 0x3a41c383550c8e 0x7ac34140338016)) (q (w 0xde0a18463006b 0x19a401983910b26 0x2c340800d081e 0x1854330801b0c12) (w 0x2e005814d0cc2 0x5d421381870a29 0xcc41018273092e 0x125c11780a6801b))) (q (q (w 0x34388805904e6 0xcac1da400d8406 0x109c17281c9087a 0x9cc24b825f02ea) (w 0x80c0bc8149001a 0x11842fb837908c6 0x7aa006c6610cde 0x6e341820302f2)) (q (w 0x6140a4804f0029 0x80c0bf810b08c6 0x1a0c00d81eb02c2 0x60411a400d801a) (w 0x22c08c8711013e 0x454088869b039e 0x125c0ba84270226 0x7842fb846304e6))))) (q (q (q (q (w 0x6fc256800d0406 0x6fc330400d8cc2 0x7dc26a866e802b 0x17dc25f84610a26) (w 0xd8c304803f073a 0x7bc00282a28037 0xe7434c847d0022 0x1fc11340058d66)) (q (w 0x463418699072e 0x4dc00885070cd1 0xcfc32340118126 0x12d4348800b0022) (w 0x24c09b804b01e6 0xc4a008c63906f2 0xac4388829b0026 0xac1cb851500ee))) (q (q (w 0xb5c341845d0bee 0x19a2009c33106c6 0x4c32381ed098e 0x182400880930016) (w 0x15ec330800d0b26 0x198407b866106f2 0x19a409980268023 0xe7434c85a1011a)) (q (w 0x19842bd8139000a 0xde43048011001a 0x85c1ac40058cc2 0x1ca40d8844502d6) (w 0x4e20f84dd0d32 0xddc2d4866906f2 0x4430480050c8e 0x15ec00686390cc2)))) (q (q (q (w 0xde2002c66101ee 0x19c0f4401b8036 0x17dc1968205028a 0x3cc011855f0072) (w 0x4cc1e984b5008a 0x4e40f685a10cd2 0x6c323809b0c12 0x19840068011000a)) (q (w 0x3dc33083790af6 0x11842fb40058cc2 0xb40c9400d8cde 0x4607483550206) (w 0x191c0e684d70b41 0x1411286390022 0x12b428a81748023 0xd5419881030562))) (q (q (w 0x35c00884df01d2 0x9c42d0401b800a 0x7f400d8647039a 0x89406b801109be) (w 0x182431c8005006a 0x63a008c661037a 0x7b4139816f0006 0x65c2408681027e)) (q (w 0x1a0c08782030166 0x6e002801100c2 0x35c0b480dd0759 0x80c0cb80b30036) (w 0x140088061021e 0xbc312401b8c12 0x35c1b5802d0162 0xbac15780888047)))))) (q (q (q (q (w 0x9e06b836b02ee 0x8ac0c680c102ad 0x135c013805103b2 0x6c006802306d6) (w 0x1400886090cc2 0x3dc330868303ae 0x1540e3400d8cc2 0x34418d869503aa)) (q (w 0xa4200dc0bf06d6 0x35c10e837d0892 0x6c01a82b306d6 0xdc0028011001a) (w 0x162768609000a 0x145c2c8400d8256 0x66c1a640118a9e 0x28433986670022))) (q (q (w 0x1184201803b0e12 0x1912008c00d000a 0x1c2405086670b52 0x44011c4610037) (w 0x14201803b001a 0x9e31480048023 0xc2015c4590cd9 0x1b4c1e282570512)) (q (w 0x134429586fd033a 0xeec2948521097a 0x16742ab83a90642 0x25c1ea81390262) (w 0x554231812f0a0e 0x192c24085a90c26 0xec01585a90bda 0x14c0988240805b)))) (q (w 0x15cc2b48029035a 0xa60158155005a 0x100c00880270036 0xec006800b07ce) (w 0x11800a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412152194057900466201),(2,136353871233077),(3,14631420108),(4,626472923443732748796670705717),(5,118205553811509),(6,118205553483816),(7,12953264180),(8,576945045449358402203973066805),(9,626472621728800207596728590456),(10,16644571256),(11,121),(12,100616924201000),(13,75264044941127478675939369),(14,968374534258720808),(15,8560194579840212541480),(16,9335083942172886859828),(17,75264044941111534549377065),(18,1139532216055480524),(19,118211795157045),(20,22747161804506327013120890810049909189539470417961),(29,16711688264),(36,117658012811350),(38,905329639114735656),(39,79723788034088),(43,110510113611816),(47,110510650499112),(50,1245208),(53,130302598029444),(57,4422080338314117699579800034803847),(58,131402243891334),(79,9798992004),(93,117107988668468),(98,14362320982),(100,1135012667737251904),(105,1139537714687410369),(117,255037713018322819097787834388),(122,564564738362135384879714967593),(123,16643792961),(131,11946467380),(135,15638011944),(142,16711868617),(143,139104932773974),(145,584376917884796161216939851828),(147,106115154444463),(149,2039848),(154,30527775260712291088408584),(163,95118829191208),(166,16711868569),(174,90718635196456),(175,125905154768936),(177,125905692565556),(182,96218475716648),(190,127004801294376),(197,586846449257846766231025156228),(212,12953567272),(218,105015575683230),(220,12483674284),(221,11946721332),(226,136904567349461),(245,136351656697976),(246,139103590490305),(248,102762421323924269040902169),(252,104465886789684),(253,11007066164),(255,12282388532),(257,12953460776),(260,12282134580),(262,100615851122740),(269,9150409302313867870260),(272,14295392308),(273,139102516387892),(286,16980418747),(294,10537295924),(302,106115691282591),(307,12885942397),(314,1031430430359216180),(327,139101174235188),(329,574473699875714457777005248644),(339,16644751480),(364,262470492037476332790507159556),(391,1139547610292060360),(444,138555109081185),(521,869295345343234198),(554,87),(594,9150287705672744869909),(596,138546921611329),(603,16912228417),(606,3547417),(607,16980345006),(610,3547423),(622,139103590424753),(627,83569393803288),(629,136347965653057),(686,1753214),(695,136347965694072),(705,138555109138552),(724,3726625148993387438105),(778,136347831435361),(788,16711868629),(840,3416405),(844,16980418780),(845,16980476083),(872,864774699862466584),(876,136904768676053),(898,7822122132367738052740),(899,2040037),(900,2040039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2751260,get4 s2751260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2751260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1b6401d87070045 0x6c1f780288047 0x4436c80230e0e 0x1401d800d0016) (w 0x197422c86648017 0x16a432040118e12 0x2c008401b8cb6 0xc3c064400b800a)) (q (w 0x1834006802701ea 0x2c30280050016 0x12dc0e2830e8017 0xc3c1338662801b) (w 0x9ac0e2800d0cca 0x46244800a801b 0x17ec2ca80090951 0x19b40258461026a))) (q (q (w 0x1c2400886730c7a 0x2c002812b001a 0x192c2d4866c8013 0x3400480110c7a) (w 0x26002800b0256 0x18cc095800d0035 0x2c0028009004e 0x15dc00584e70013)) (q (w 0x534002811d0012 0x261538005800a 0x314005c11f0cad 0x1622a8009000a) (w 0x12003c32b000d 0xe6c0124005802e 0x5c0e286808013 0x4600b8014801b)))) (q (q (q (w 0x49c0f54015838a 0x110c09181630372 0x1a0c11e84770d36 0x1420f84dd0d32) (w 0x18a400a800d002e 0x363838017054e 0x3200ac0170d05 0x5c33080170c2a)) (q (w 0x3c304400d8e0e 0x1407b80170af6 0x7b41bb80128037 0x18241bc800d054e) (w 0x5c00d80e901ee 0x57c075866e8027 0x3401080d3029e 0x7b41bc4021800a))) (q (q (w 0x8e00b80f70c12 0x8c31c802106f1 0x129409b80f70c12 0x6c07480130b26) (w 0x5c2fb800d0c8e 0x1154005400d8e0e 0x4e00281ba8017 0x7ea00dc00503f1)) (q (w 0x1405d4021800a 0x9600281fe8047 0x832013c0050411 0x1410d4029800a) (w 0x600280008057 0x88a016c005020d 0x14126402f800a 0xce00282208063))))) (q (q (q (q (w 0xa3a01ac00504e9 0x140074037800a 0xe6002815c801f 0x6201dc005028d) (w 0x1400e4019800a 0x5c3838660800b 0x2c153400d801a 0x5400b84ea8017)) (q (w 0x1ec1938006803b 0x76383801c800f 0xd400d80e30055 0x3400b86090caa) (w 0x15bc005400d803a 0x540068355002e 0x11440f5400b8e0e 0xcc016809e801b))) (q (q (w 0xc4014809e8037 0x8601c8020803b 0xa602b816d0099 0x6e01280050035) (w 0x8604f80230041 0xb4209801d0e09 0x9400280270032 0xcc0104005801e)) (q (w 0x15c0be804c8033 0x109c34d8012803b 0x4e0d4825d0076 0x740148293059d) (w 0x80c0018057056a 0x160a00ec00b021e 0x140064021802e 0x8400b8655005e)))) (q (q (q (w 0xc9c039400d8022 0x26004839b072e 0x78c237806b000d 0x2425f847908fa) (w 0x640da8003009e 0x4c0d482030036 0xe403a818a8007 0x7c21f801d0882)) (q (w 0x80c087805f065a 0x3fc18f82d8800f 0xf402183090202 0x3b409481250776) (w 0x1a4425e84c50a42 0x1c31c81f10a32 0xe4425285f70196 0xea40018647000a))) (q (q (w 0xdc12885a10292 0x164c09b81a90026 0x19a433a8623001a 0x5c2bd86550cc2) (w 0x2c0108011001e 0x5c330857b0002 0xe0058011001e 0x436840058256)) (q (w 0xc002800b029a 0x1c0078064800f 0x1e00580050002 0x1c2400384590cb9) (w 0x42ba40078006 0x193400284650092 0x11540058003000e 0x4ac002c0150007)))))) (w 0x40a6857e800f 0x2c003800306aa 0x157400280030cca 0x6))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h81 h92 h94 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,Z2682,Z4068⟩,⟨(R u1 Z411 1),(R u101 (R u65 Z1698 65) 101),(R u64 Z3267 64),Z4165⟩,⟨Z622,(R u101 Z1937 101),Z3656,Z622⟩,⟨Z970,(R u101 Z2317 101),Z3944,Z970⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1339 u94 94) u122 122),(R u120 Z2791 120),Z4089⟩,⟨Z488,Z1760,Z3327,Z488⟩,⟨Z743,Z2029,Z3759,Z743⟩,⟨Z1028,(R Z2377 u112 112),Z3978,Z1028⟩⟩,⟨⟨Z155,(R u85 Z1493 85),(R (R u120 Z2911 120) u128 128),(R Z4115 u112 112)⟩,⟨Z510,(R Z1839 u44 44),Z3458,Z510⟩,⟨Z811,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3854,Z811⟩,⟨(R u21 Z1079 21),Z2541,(R Z4015 u127 127),(R u21 Z1079 21)⟩⟩,⟨⟨Z187,Z1585,(R u59 (R u57 Z3014 57) 59),(R Z4138 u112 112)⟩,⟨Z557,(R u101 Z1892 101),Z3550,Z557⟩,⟨Z925,(R Z2222 u123 123),(R Z3917 u127 127),Z925⟩,⟨(R u85 Z1168 85),(R Z2644 u123 123),Z4047,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R u120 Z2690 120),Z4076⟩,⟨(R u65 Z443 65),Z1724,(R u64 Z3274 64),(R u65 Z443 65)⟩,⟨Z648,(R u37 Z1962 37),Z3663,Z648⟩,⟨Z980,Z2330,Z3950,Z980⟩⟩,⟨⟨Z113,(R (R Z1362 u25 25) u28 28),(R u120 Z2795 120),Z4100⟩,⟨Z495,Z1771,Z3340,Z495⟩,⟨Z749,(R u120 Z2049 120),Z3764,Z749⟩,⟨(R Z1041 u92 92),Z2392,Z3985,(R Z1041 u92 92)⟩⟩,⟨⟨Z160,Z1512,(R u121 Z2942 121),Z4122⟩,⟨Z517,Z1851,Z3505,Z517⟩,⟨(R Z825 u112 112),Z2161,Z3875,(R Z825 u112 112)⟩,⟨(R u85 Z1108 85),(R Z2567 u58 58),(R Z4025 u112 112),(R u85 Z1108 85)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1605 u127 127),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4145⟩,⟨Z565,(R u101 Z1898 101),Z3570,Z565⟩,⟨(R Z931 u81 81),Z2257,Z3924,(R Z931 u81 81)⟩,⟨Z1187,Z2650,Z4052,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,(R u37 (R u21 Z2710 21) 37),Z4080⟩,⟨Z469,Z1732,(R u64 Z3283 64),Z469⟩,⟨Z701,(R u101 Z1995 101),Z3691,Z701⟩,⟨Z989,Z2342,Z3954,Z989⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1389 u92 92) u123 123),(R u120 Z2842 120),Z4104⟩,⟨Z500,Z1797,Z3386,Z500⟩,⟨Z778,(R u121 Z2093 121),Z3783,Z778⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u64 Z2438 64),Z3995,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z174,Z1553,(R u59 (R u57 Z3000 57) 59),Z4126⟩,⟨Z545,Z1869,Z3515,Z545⟩,⟨Z894,(R Z2168 u122 122),Z3901,Z894⟩,⟨Z1129,(R Z2588 u122 122),Z4035,Z1129⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1653 u92 92) u94 94),(R u121 Z3138 121),Z4152⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1909 37),Z3609,(R (R Z590 u28 28) u44 44)⟩,⟨Z936,Z2265,Z3928,Z936⟩,⟨(R Z1206 u56 56),Z2661,(R Z4056 u112 112),(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2746 85) 101),Z4084⟩,⟨Z474,Z1752,Z3321,Z474⟩,⟨(R Z723 u94 94),Z2011,Z3715,(R Z723 u94 94)⟩,⟨(R Z1013 u28 28),Z2365,Z3966,(R Z1013 u28 28)⟩⟩,⟨⟨Z141,(R Z1393 u123 123),(R (R u120 Z2907 120) u128 128),Z4111⟩,⟨Z504,Z1809,Z3436,Z504⟩,⟨Z795,(R u121 Z2106 121),Z3816,Z795⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u64 Z2451 64),Z4003,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z179,Z1575,(R u59 (R u57 Z3010 57) 59),(R Z4132 u127 127)⟩,⟨Z551,(R u37 (R Z1888 u5 5) 37),Z3524,Z551⟩,⟨Z920,(R Z2217 u123 123),Z3908,Z920⟩,⟨(R u85 Z1156 85),Z2594,Z4040,(R u85 Z1156 85)⟩⟩,⟨⟨Z363,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4158⟩,⟨Z609,(R u101 Z1932 101),Z3644,Z609⟩,⟨Z962,(R (R Z2299 u41 41) u61 61),Z3933,Z962⟩,⟨Z1219,(R u120 Z2674 120),Z4063,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1226 120),(R u120 Z2684 120),Z4069⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1703 65) 101),(R u64 Z3268 64),(R Z4166 u127 127)⟩,⟨Z634,(R u101 Z1940 101),Z3658,Z634⟩,⟨Z971,(R u101 Z2322 101),Z3945,Z971⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u120 Z2792 120),Z4097⟩,⟨Z489,Z1761,Z3328,Z489⟩,⟨Z746,(R Z2034 u56 56),Z3760,Z746⟩,⟨(R Z1036 u92 92),Z2382,(R Z3980 u127 127),(R Z1036 u92 92)⟩⟩,⟨⟨Z156,(R Z1496 u94 94),(R u121 Z2939 121),Z4116⟩,⟨Z512,(R Z1842 u44 44),Z3460,Z512⟩,⟨Z815,(R (R Z2143 u44 44) u58 58),Z3861,Z815⟩,⟨(R u21 Z1080 21),(R (R Z2562 u49 49) u58 58),Z4017,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1587,(R u59 (R u57 Z3015 57) 59),(R Z4139 u112 112)⟩,⟨Z558,(R u101 Z1894 101),Z3564,Z558⟩,⟨Z927,Z2251,Z3918,Z927⟩,⟨(R u85 Z1169 85),(R Z2645 u123 123),Z4048,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),(R u120 Z2691 120),Z4077⟩,⟨Z455,Z1726,(R u64 Z3276 64),Z455⟩,⟨(R Z666 u69 69),(R u101 Z1985 101),Z3665,(R Z666 u69 69)⟩,⟨Z982,Z2333,Z3951,Z982⟩⟩,⟨⟨(R u65 Z116 65),Z1378,Z2797,(R Z4101 u127 127)⟩,⟨Z497,Z1786,Z3375,Z497⟩,⟨Z751,(R u120 Z2053 120),Z3776,Z751⟩,⟨(R u21 Z1044 21),Z2408,Z3987,(R u21 Z1044 21)⟩⟩,⟨⟨Z161,Z1513,(R u121 Z2943 121),(R Z4123 u127 127)⟩,⟨Z518,Z1865,Z3509,Z518⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2164 u122 122),Z3881,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),Z2579,Z4027,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1606,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4146⟩,⟨Z567,(R u101 Z1901 101),Z3572,Z567⟩,⟨(R Z932 u81 81),Z2258,Z3925,(R Z932 u81 81)⟩,⟨Z1188,Z2651,Z4053,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z4081⟩,⟨Z471,Z1734,Z3317,Z471⟩,⟨Z710,(R u101 Z1996 101),Z3708,Z710⟩,⟨Z990,Z2344,Z3958,Z990⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u92 92) u123 123),(R Z2858 u127 127),(R Z4105 u112 112)⟩,⟨Z501,Z1799,Z3432,Z501⟩,⟨Z784,(R u121 Z2096 121),Z3810,Z784⟩,⟨(R u85 Z1060 85),(R u64 Z2443 64),Z3997,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,Z1554,(R u59 (R u57 Z3001 57) 59),Z4128⟩,⟨Z546,(R u37 Z1873 37),Z3517,Z546⟩,⟨Z896,(R Z2169 u122 122),Z3902,Z896⟩,⟨(R u21 Z1130 21),(R Z2589 u122 122),Z4037,(R u21 Z1130 21)⟩⟩,⟨⟨Z333,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3192,(R Z4153 u127 127)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1910 37),Z3610,(R (R Z591 u28 28) u44 44)⟩,⟨Z943,Z2269,Z3929,Z943⟩,⟨Z1213,Z2662,Z4057,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2753,(R Z4085 u112 112)⟩,⟨Z475,Z1753,Z3322,Z475⟩,⟨Z724,Z2016,Z3741,Z724⟩,⟨(R Z1014 u28 28),Z2372,Z3969,(R Z1014 u28 28)⟩⟩,⟨⟨Z149,(R u21 Z1461 21),(R u120 Z2908 120),Z4112⟩,⟨Z505,Z1811,Z3437,Z505⟩,⟨Z796,Z2117,Z3817,Z796⟩,⟨Z1076,(R Z2457 u44 44),Z4006,Z1076⟩⟩,⟨⟨Z181,Z1580,(R u59 (R u57 Z3011 57) 59),(R Z4133 u112 112)⟩,⟨Z554,(R u101 Z1889 101),Z3545,Z554⟩,⟨Z921,(R Z2219 u123 123),Z3910,Z921⟩,⟨(R u85 Z1157 85),Z2630,(R Z4041 u112 112),(R u85 Z1157 85)⟩⟩,⟨⟨Z402,(R u37 (R u1 Z1666 1) 37),(R (R Z3209 u94 94) u122 122),Z4159⟩,⟨(R Z615 u92 92),(R u101 Z1933 101),Z3645,(R Z615 u92 92)⟩,⟨Z967,(R u101 Z2304 101),Z3937,Z967⟩,⟨Z1222,(R u120 Z2678 120),(R Z4064 u127 127),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1228 120),(R u120 Z2685 120),(R Z4070 u112 112)⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),(R u64 Z3270 64),(R Z4167 u127 127)⟩,⟨(R Z643 u5 5),(R u101 Z1941 101),Z3660,(R Z643 u5 5)⟩,⟨Z972,Z2325,Z3946,Z972⟩⟩,⟨⟨(R u1 Z102 1),Z1341,(R u120 Z2793 120),Z4098⟩,⟨Z491,Z1763,Z3331,Z491⟩,⟨Z747,(R u120 Z2043 120),Z3761,Z747⟩,⟨(R Z1037 u92 92),Z2386,Z3981,(R Z1037 u92 92)⟩⟩,⟨⟨Z158,Z1501,(R u121 Z2940 121),Z4117⟩,⟨Z513,(R Z1843 u44 44),Z3467,Z513⟩,⟨Z817,Z2154,Z3866,Z817⟩,⟨(R u85 Z1103 85),(R (R Z2563 u49 49) u58 58),Z4022,(R u85 Z1103 85)⟩⟩,⟨⟨Z285,Z1596,Z3052,(R (R Z4140 u112 112) u127 127)⟩,⟨Z559,(R u101 Z1895 101),Z3568,Z559⟩,⟨Z929,Z2252,Z3920,Z929⟩,⟨(R u85 Z1171 85),(R Z2646 u123 123),(R Z4049 u127 127),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1274 121),(R u120 Z2692 120),(R Z4078 u127 127)⟩,⟨Z459,Z1727,(R u64 Z3277 64),Z459⟩,⟨(R Z670 u69 69),(R u101 Z1986 101),Z3668,(R Z670 u69 69)⟩,⟨(R Z985 u81 81),Z2340,(R Z3952 u112 112),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),Z1381,(R u120 Z2838 120),(R Z4102 u127 127)⟩,⟨Z498,Z1791,Z3382,Z498⟩,⟨Z757,(R u120 Z2056 120),Z3780,Z757⟩,⟨(R u21 Z1046 21),Z2421,Z3990,(R u21 Z1046 21)⟩⟩,⟨⟨Z172,Z1522,(R u121 Z2944 121),(R Z4124 u112 112)⟩,⟨Z520,Z1866,Z3512,Z520⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2166 u122 122),Z3895,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1112 85),Z2583,Z4031,(R u85 Z1112 85)⟩⟩,⟨⟨Z305,(R u64 Z1615 64),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4147 u127 127)⟩,⟨(R Z587 u44 44),(R u101 (R Z1904 u69 69) 101),Z3596,(R Z587 u44 44)⟩,⟨(R Z933 u81 81),Z2259,Z3926,(R Z933 u81 81)⟩,⟨Z1193,Z2655,Z4054,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z4082⟩,⟨Z472,Z1749,Z3318,Z472⟩,⟨Z712,(R u101 Z1998 101),Z3712,Z712⟩,⟨Z1001,Z2348,(R Z3960 u127 127),Z1001⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1391 u92 92) u123 123),(R u120 Z2889 120),Z4106⟩,⟨Z502,Z1800,Z3433,Z502⟩,⟨Z789,(R u121 Z2100 121),Z3811,Z789⟩,⟨(R u85 Z1062 85),(R u64 Z2445 64),(R Z3999 u112 112),(R u85 Z1062 85)⟩⟩,⟨⟨Z176,Z1558,(R u59 (R u57 Z3002 57) 59),Z4130⟩,⟨Z547,(R u37 Z1875 37),Z3521,Z547⟩,⟨Z898,Z2170,Z3906,Z898⟩,⟨(R u21 Z1131 21),(R Z2591 u122 122),Z4038,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z352 u69 69),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z3205 u122 122) u128 128),Z4156⟩,⟨Z598,(R u37 Z1911 37),Z3620,Z598⟩,⟨Z944,(R Z2271 u112 112),Z3930,Z944⟩,⟨Z1216,Z2663,Z4060,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2777 u56 56),(R Z4086 u112 112)⟩,⟨Z478,Z1755,Z3324,Z478⟩,⟨Z736,Z2020,Z3752,Z736⟩,⟨(R Z1015 u28 28),Z2374,Z3970,(R Z1015 u28 28)⟩⟩,⟨⟨Z150,(R (R Z1470 u25 25) u61 61),(R (R u120 Z2909 120) u128 128),(R Z4113 u127 127)⟩,⟨Z506,Z1814,Z3439,Z506⟩,⟨Z806,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3823,Z806⟩,⟨(R u21 Z1077 21),(R u121 Z2516 121),Z4011,(R u21 Z1077 21)⟩⟩,⟨⟨Z182,Z1582,(R u59 (R u57 Z3012 57) 59),(R Z4134 u112 112)⟩,⟨Z555,(R u101 Z1890 101),Z3546,Z555⟩,⟨Z923,(R Z2220 u123 123),Z3913,Z923⟩,⟨(R u85 Z1166 85),(R Z2641 u123 123),Z4042,(R u85 Z1166 85)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4160 u127 127)⟩,⟨(R Z616 u92 92),(R u101 Z1934 101),Z3651,(R Z616 u92 92)⟩,⟨Z968,(R u101 Z2313 101),Z3938,Z968⟩,⟨(R u120 Z1223 120),(R u120 Z2679 120),Z4066,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),(R u120 Z2686 120),Z4071⟩,⟨(R u65 Z441 65),Z1712,(R u64 Z3271 64),(R u65 Z441 65)⟩,⟨Z645,Z1958,Z3661,Z645⟩,⟨Z979,Z2329,Z3949,Z979⟩⟩,⟨⟨(R u1 Z104 1),Z1358,(R u120 Z2794 120),Z4099⟩,⟨Z492,Z1765,Z3339,Z492⟩,⟨Z748,(R u120 Z2047 120),Z3763,Z748⟩,⟨(R Z1040 u92 92),Z2391,Z3983,(R Z1040 u92 92)⟩⟩,⟨⟨Z159,Z1511,(R u121 Z2941 121),Z4121⟩,⟨Z515,(R Z1844 u44 44),Z3498,Z515⟩,⟨Z820,Z2156,Z3868,Z820⟩,⟨(R u85 Z1106 85),(R (R Z2565 u49 49) u58 58),Z4024,(R u85 Z1106 85)⟩⟩,⟨⟨Z287,(R Z1603 u127 127),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4141⟩,⟨Z560,(R u101 Z1896 101),Z3569,Z560⟩,⟨(R Z930 u81 81),Z2253,Z3923,(R Z930 u81 81)⟩,⟨Z1182,Z2647,Z4050,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u121 Z1277 121),Z2697,Z4079⟩,⟨Z463,Z1729,(R u64 Z3280 64),Z463⟩,⟨Z697,(R u101 Z1987 101),Z3670,Z697⟩,⟨(R Z988 u81 81),Z2341,Z3953,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),Z1384,(R u120 Z2839 120),Z4103⟩,⟨Z499,Z1796,Z3385,Z499⟩,⟨Z777,(R Z2059 u112 112),Z3782,Z777⟩,⟨(R u21 Z1050 21),(R (R Z2432 u112 112) u127 127),Z3993,(R u21 Z1050 21)⟩⟩,⟨⟨Z173,Z1526,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4125⟩,⟨Z542,Z1867,Z3514,Z542⟩,⟨Z883,(R Z2167 u122 122),Z3897,Z883⟩,⟨(R Z1128 u94 94),Z2586,(R Z4033 u127 127),(R Z1128 u94 94)⟩⟩,⟨⟨Z317,Z1640,(R u121 Z3137 121),Z4151⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1908 37),Z3601,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z934 u81 81),Z2264,Z3927,(R Z934 u81 81)⟩,⟨Z1194,Z2657,Z4055,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),Z4083⟩,⟨Z473,Z1750,Z3319,Z473⟩,⟨(R Z722 u94 94),(R u101 Z2000 101),Z3713,(R Z722 u94 94)⟩,⟨(R Z1011 u28 28),Z2361,Z3964,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u92 92) u123 123),(R (R u120 Z2906 120) u128 128),Z4107⟩,⟨Z503,Z1808,Z3434,Z503⟩,⟨Z790,(R u121 Z2102 121),Z3813,Z790⟩,⟨(R u85 Z1066 85),(R u64 Z2449 64),Z4001,(R u85 Z1066 85)⟩⟩,⟨⟨Z177,Z1560,(R u59 (R u57 Z3003 57) 59),Z4131⟩,⟨Z548,(R u37 Z1879 37),Z3522,Z548⟩,⟨Z899,Z2205,Z3907,Z899⟩,⟨(R u21 Z1132 21),(R Z2592 u122 122),Z4039,(R u21 Z1132 21)⟩⟩,⟨⟨Z353,(R (R Z1656 u94 94) u128 128),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4157⟩,⟨Z604,(R u37 Z1913 37),Z3639,Z604⟩,⟨Z945,(R Z2275 u112 112),(R Z3931 u112 112),Z945⟩,⟨(R u120 Z1217 120),Z2667,Z4062,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1338 u92 92) u122 122),(R u120 Z2790 120),Z4088⟩,⟨Z479,Z1758,Z3325,Z479⟩,⟨Z737,Z2022,Z3756,Z737⟩,⟨Z1019,Z2375,Z3976,Z1019⟩⟩,⟨⟨Z151,(R u85 Z1488 85),(R (R u120 Z2910 120) u128 128),Z4114⟩,⟨Z507,Z1818,Z3445,Z507⟩,⟨Z809,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3830,Z809⟩,⟨(R u21 Z1078 21),(R Z2537 u81 81),Z4013,(R u21 Z1078 21)⟩⟩,⟨⟨Z186,Z1584,(R u59 (R u57 Z3013 57) 59),(R Z4136 u112 112)⟩,⟨Z556,(R u101 Z1891 101),Z3547,Z556⟩,⟨Z924,(R Z2221 u123 123),Z3915,Z924⟩,⟨(R u85 Z1167 85),(R Z2642 u123 123),Z4043,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 (R u65 Z1692 65) 101),(R u64 Z3265 64),(R Z4161 u127 127)⟩,⟨Z619,(R u101 Z1936 101),Z3653,Z619⟩,⟨Z969,(R u101 Z2316 101),(R Z3939 u127 127),Z969⟩,⟨(R u120 Z1224 120),(R u120 Z2680 120),Z4067,(R u120 Z1224 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
