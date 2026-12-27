import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2611941 : Store4 := (node (node (node (node (node (lf 155653) (lf 106115691323553) (lf 1835104) (lf 155653)) (node (lf 46732801122309) (lf 114912858284177) (lf 46732801122309) (lf 46732801122309)) (node (lf 88521223381137) (lf 15839592644) (lf 88521223381137) (lf 88521223381137)) (node (lf 3557187603) (lf 3178813) (lf 3557187603) (lf 3557187603))) (node (node (lf 10134560903) (lf 14295801989) (lf 10134560903) (lf 10134560903)) (node (lf 117110136283269) (lf 118761551593620) (lf 117110136283269) (lf 117110136283269)) (node (lf 11342749829) (lf 200118431744044) (lf 11342749829) (lf 11342749829)) (node (lf 104466222637210) (lf 3178861) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 110510650499205) (lf 468418346611146760) (lf 110510650499205) (lf 110510650499205)) (node (lf 88520954929301) (lf 53332555817045) (lf 88520954929301) (lf 88520954929301)) (node (lf 1044928033423917192) (lf 68727664902204) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 68723570745373) (lf 123155503644696) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 10403094675) (lf 14832738445) (lf 10403094675) (lf 10403094675)) (node (lf 4228079639) (lf 123709890978005) (lf 4228079639) (lf 4228079639)) (node (lf 7449468967) (lf 3252619) (lf 7449468967) (lf 7449468967)) (node (lf 4362592315) (lf 138549740404776) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 1409359877) (lf 1153027620231151776) (lf 1409359877) (lf 1409359877)) (node (lf 99516071190675) (lf 1008921229322190992) (lf 99516071190675) (lf 99516071190675)) (node (lf 123708011454621) (lf 7449894983) (lf 123708011454621) (lf 123708011454621)) (node (lf 32988906012708) (lf 3293509) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 13356032135) (lf 4899528711) (lf 13356032135) (lf 13356032135)) (node (lf 204823) (lf 671766) (lf 204823) (lf 204823)) (node (lf 3154452519) (lf 1007715) (lf 3154452519) (lf 3154452519)) (node (lf 33539064504349) (lf 3187075) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 92919001391241) (lf 8560262142083443753096) (lf 92919001391241) (lf 92919001391241)) (node (lf 972865490711134356) (lf 51133398294557) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 163831125229612) (lf 140754468700348) (lf 163831125229612) (lf 163831125229612)) (node (lf 139101174472891) (lf 98966515908636) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 29138736029715) (lf 5302181903) (lf 29138736029715) (lf 29138736029715)) (node (lf 6509830173) (lf 123709890928797) (lf 6509830173) (lf 6509830173)) (node (lf 1450033) (lf 3350935) (lf 1450033) (lf 1450033)) (node (lf 516155) (lf 1474612) (lf 516155) (lf 516155)))) (node (node (node (lf 4630683653) (lf 46734412161093) (lf 4630683653) (lf 4630683653)) (node (lf 86321931657349) (lf 679955) (lf 86321931657349) (lf 86321931657349)) (node (lf 1008911880453062800) (lf 57181181886502) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 103915996881045) (lf 3293515) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 22541666230281) (lf 13826056326) (lf 22541666230281) (lf 22541666230281)) (node (lf 10268893331) (lf 123709622493337) (lf 10268893331) (lf 10268893331)) (node (lf 11342766215) (lf 679987) (lf 11342766215) (lf 11342766215)) (node (lf 35738221977629) (lf 109960827043856) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 86321394720901) (lf 14631420108) (lf 86321394720901) (lf 86321394720901)) (node (lf 102814874558611) (lf 53332555767837) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094042157) (lf 901182) (lf 4094042157) (lf 4094042157)) (node (lf 139101174472885) (lf 123155772080156) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 46732801122323) (lf 1712209) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362346513) (lf 9298167940976811278492) (lf 4362346513) (lf 4362346513)) (node (lf 26941055115281) (lf 3227941) (lf 26941055115281) (lf 26941055115281)) (node (lf 1581121) (lf 1572928) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13221666949) (lf 117111747322053) (lf 13221666949) (lf 13221666949)) (node (lf 117108257235077) (lf 50583239802900) (lf 117108257235077) (lf 117108257235077)) (node (lf 1315075283132653572) (lf 7047028777) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 103366241058964) (lf 3293521) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 92919001325703) (lf 44535120453641) (lf 92919001325703) (lf 92919001325703)) (node (lf 17593863946260) (lf 123159866572952) (lf 17593863946260) (lf 17593863946260)) (node (lf 468400752277372936) (lf 1007707) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 68723839311901) (lf 85772107743256) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7674566190327676371080) (lf 6241755205) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 88521223397525) (lf 51132995575837) (lf 88521223397525) (lf 88521223397525)) (node (lf 1433647) (lf 3162371) (lf 1433647) (lf 1433647)) (node (lf 139100905971885) (lf 105564391079976) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 46732801155093) (lf 101553310987325458780586000) (lf 46732801155093) (lf 46732801155093)) (node (lf 53328528777241) (lf 6510313504) (lf 53328528777241) (lf 53328528777241)) (node (lf 106114751783057) (lf 3162411) (lf 106114751783057) (lf 106114751783057)) (node (lf 35738289143840) (lf 138551887888456) (lf 35738289143840) (lf 35738289143840))))) (node (node (node (node (lf 141838207991812) (lf 141300197744817) (lf 138553498501216) (lf 141838207991812)) (node (lf 83417800140907063963435012) (lf 123709085556937) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106113677893785) (lf 129757942939812) (lf 106113677893785) (lf 106113677893785)) (node (lf 1378133375302656018) (lf 3350935) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 11208302727) (lf 1630279) (lf 11208302727) (lf 11208302727)) (node (lf 6641530511650192507012) (lf 120960574849172) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148121765) (lf 16980484269) (lf 12148121765) (lf 12148121765)) (node (lf 1548349) (lf 3309933) (lf 1548349) (lf 1548349))) (node (node (lf 92919001325701) (lf 7969930299079227113608) (lf 92919001325701) (lf 92919001325701)) (node (lf 119307280507017) (lf 68725987057755) (lf 119307280507017) (lf 119307280507017)) (node (lf 1044931881915957384) (lf 68727664771132) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 95509714830349899919622172) (lf 1245208) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 84672462880915) (lf 5436465223) (lf 84672462880915) (lf 84672462880915)) (node (lf 1318945) (lf 139103053766869) (lf 1318945) (lf 1318945)) (node (lf 7449600047) (lf 3260675) (lf 7449600047) (lf 7449600047)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 2483101701) (lf 1153027620231053472) (lf 2483101701) (lf 2483101701)) (node (lf 117108257235091) (lf 696403) (lf 117108257235091) (lf 117108257235091)) (node (lf 106113677861009) (lf 7449665575) (lf 106113677861009) (lf 106113677861009)) (node (lf 32988906012692) (lf 3162443) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 1122313) (lf 647239) (lf 1122313) (lf 1122313)) (node (lf 1677910023) (lf 5503500310) (lf 1677910023) (lf 1677910023)) (node (lf 1324083581899038726) (lf 1007699) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 68723570860085) (lf 3219847) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 110511187435657) (lf 181425459019852) (lf 110511187435657) (lf 110511187435657)) (node (lf 972861642219094152) (lf 68725718605853) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12483674284) (lf 999534) (lf 12483674284) (lf 12483674284)) (node (lf 139100906021045) (lf 105563585773596) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 46730922074131) (lf 7449731087) (lf 46730922074131) (lf 46730922074131)) (node (lf 2214797329) (lf 139103322218653) (lf 2214797329) (lf 2214797329)) (node (lf 35737416622121) (lf 3211529) (lf 35737416622121) (lf 35737416622121)) (node (lf 516143) (lf 109964048269376) (lf 516143) (lf 516143)))) (node (node (node (lf 4630814725) (lf 46734143692805) (lf 4630814725) (lf 4630814725)) (node (lf 99516339658901) (lf 1744981) (lf 99516339658901) (lf 99516339658901)) (node (lf 1351717) (lf 1908841) (lf 1351717) (lf 1351717)) (node (lf 12617949348) (lf 3342667) (lf 12617949348) (lf 12617949348))) (node (node (lf 40134926016521) (lf 1646665) (lf 40134926016521) (lf 40134926016521)) (node (lf 10268893319) (lf 119311307448473) (lf 10268893319) (lf 10268893319)) (node (lf 1384489) (lf 67076786634802) (lf 1384489) (lf 1384489)) (node (lf 68723839311925) (lf 116557896908816) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 918828892453707908) (lf 5436448837) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1286173) (lf 68725987057741) (lf 1286173) (lf 1286173)) (node (lf 7315267629) (lf 141304224555201) (lf 7315267629) (lf 7315267629)) (node (lf 106115557073053) (lf 1277980) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 15944596496389) (lf 53331750412361) (lf 15944596496389) (lf 15944596496389)) (node (lf 6509830161) (lf 1843297) (lf 6509830161) (lf 6509830161)) (node (lf 35737416605713) (lf 3309861) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356260913) (lf 138551351017536) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 4764803079) (lf 14295834821) (lf 4764803079) (lf 4764803079)) (node (lf 117110136316053) (lf 46734747664404) (lf 117110136316053) (lf 117110136316053)) (node (lf 1315079681447600132) (lf 7047028777) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12752044182) (lf 3342673) (lf 12752044182) (lf 12752044182))) (node (node (lf 110511187370119) (lf 468418346611163204) (lf 110511187370119) (lf 110511187370119)) (node (lf 13745371906056) (lf 8255152219) (lf 13745371906056) (lf 13745371906056)) (node (lf 468400752277356552) (lf 1007675) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 33538661785629) (lf 98966247473176) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 7674638256168252850312) (lf 7315497029) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 121506572181645) (lf 68725718556701) (lf 121506572181645) (lf 121506572181645)) (node (lf 3288719399) (lf 3187075) (lf 3288719399) (lf 3288719399)) (node (lf 139100905971869) (lf 109962437656616) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 29139004465157) (lf 12396576851988690042896) (lf 29139004465157) (lf 29139004465157)) (node (lf 53330676293661) (lf 6510215200) (lf 53330676293661) (lf 53330676293661)) (node (lf 106114751766697) (lf 3244331) (lf 106114751766697) (lf 106114751766697)) (node (lf 292768064666468384) (lf 123159530176596) (lf 292768064666468384) (lf 292768064666468384))))) (node (node (node (node (lf 9798992004) (lf 869299194305052832) (lf 2064508) (lf 9798992004)) (node (lf 83418980840616371454885892) (lf 114912724066449) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 123705863938201) (lf 15570862244) (lf 123705863938201) (lf 123705863938201)) (node (lf 1482805) (lf 3178821) (lf 1482805) (lf 1482805))) (node (node (lf 13355835527) (lf 5302198343) (lf 13355835527) (lf 13355835527)) (node (lf 1237015) (lf 990910679573102740) (lf 1237015) (lf 1237015)) (node (lf 12148056197) (lf 909391) (lf 12148056197) (lf 12148056197)) (node (lf 35738222026805) (lf 3285391) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 110511187370117) (lf 8560226109437932765320) (lf 110511187370117) (lf 110511187370117)) (node (lf 88520954912905) (lf 53332555816989) (lf 88520954912905) (lf 88520954912905)) (node (lf 1044931881915941000) (lf 68726725247036) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 106115557187765) (lf 138548666662936) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1220629) (lf 7449747535) (lf 1220629) (lf 1220629)) (node (lf 2214830105) (lf 123709890928845) (lf 2214830105) (lf 2214830105)) (node (lf 11879702695) (lf 3293443) (lf 11879702695) (lf 11879702695)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 4630585349) (lf 1153027620096835744) (lf 4630585349) (lf 4630585349)) (node (lf 117108525670547) (lf 6107603027) (lf 117108525670547) (lf 117108525670547)) (node (lf 123705863905425) (lf 60480119652422) (lf 123705863905425) (lf 123705863905425)) (node (lf 29140413874196) (lf 3244363) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 22541666164743) (lf 581639) (lf 22541666164743) (lf 22541666164743)) (node (lf 188435) (lf 573462) (lf 188435) (lf 188435)) (node (lf 11745435815) (lf 1007667) (lf 11745435815) (lf 11745435815)) (node (lf 68723570860061) (lf 83572547584016) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 110512261177481) (lf 1695949) (lf 110512261177481) (lf 110512261177481)) (node (lf 972865490711134344) (lf 53332555767885) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1417261) (lf 8188182590) (lf 1417261) (lf 1417261)) (node (lf 106115557138605) (lf 109961632350236) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 29139004465171) (lf 495439944778039310) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362346521) (lf 139103053717709) (lf 4362346521) (lf 4362346521)) (node (lf 35737416622097) (lf 3178773) (lf 35737416622097) (lf 35737416622097)) (node (lf 12953575611) (lf 116561118134336) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 13221568645) (lf 1459208065542299652) (lf 13221568645) (lf 13221568645)) (node (lf 117108525703317) (lf 51132995510293) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140078370853) (lf 860233) (lf 29140078370853) (lf 29140078370853)) (node (lf 12617949332) (lf 3178833) (lf 12617949332) (lf 12617949332))) (node (node (lf 40134926082057) (lf 44535120453701) (lf 40134926082057) (lf 40134926082057)) (node (lf 1253401) (lf 123709622395033) (lf 1253401) (lf 1253401)) (node (lf 468400752277372964) (lf 1024123) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 35738221912093) (lf 123154966773776) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 97316510998665) (lf 6241787981) (lf 97316510998665) (lf 97316510998665)) (node (lf 51129505521685) (lf 68725987057693) (lf 51129505521685) (lf 51129505521685)) (node (lf 7315234853) (lf 17249042656) (lf 7315234853) (lf 7315234853)) (node (lf 139101174472877) (lf 138548935098396) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 29139004497941) (lf 53331750395977) (lf 29139004497941) (lf 29139004497941)) (node (lf 6510092321) (lf 6510313552) (lf 6510092321) (lf 6510092321)) (node (lf 35737416572945) (lf 3227943) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356162593) (lf 123158724870216) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 2617434119) (lf 117111478853765) (lf 2617434119) (lf 2617434119)) (node (lf 117108525670533) (lf 120960776315076) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517413531813) (lf 15638012073) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358203) (lf 3277149) (lf 4228358203) (lf 4228358203))) (node (node (lf 110512261111943) (lf 468414498119122952) (lf 110512261111943) (lf 110512261111943)) (node (lf 17593863946248) (lf 549489738181656602) (lf 17593863946248) (lf 17593863946248)) (node (lf 97318121824421) (lf 2072701) (lf 97318121824421) (lf 97318121824421)) (node (lf 68723570810925) (lf 105563317338136) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1543675923) (lf 7315628109) (lf 1543675923) (lf 1543675923)) (node (lf 8117414157133615890572) (lf 105181121531399715726917660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228259887) (lf 3195139) (lf 4228259887) (lf 4228259887)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735))) (node (node (lf 46731190509573) (lf 12396644407632502292496) (lf 46731190509573) (lf 46731190509573)) (node (lf 53328528744465) (lf 53332488618016) (lf 53328528744465) (lf 53328528744465)) (node (lf 106114751766673) (lf 3309867) (lf 106114751766673) (lf 106114751766673)) (node (lf 35738289045536) (lf 1736788) (lf 35738289045536) (lf 35738289045536))))) (node (node (node (node (lf 1089541) (lf 1153027620231151792) (lf 1089541) (lf 1089541)) (node (lf 86321931657363) (lf 123709085524113) (lf 86321931657363) (lf 86321931657363)) (node (lf 106113677893777) (lf 7449944135) (lf 106113677893777) (lf 106113677893777)) (node (lf 33538661720085) (lf 3227973) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 13355901063) (lf 598087) (lf 13355901063) (lf 13355901063)) (node (lf 1677910035) (lf 671814) (lf 1677910035) (lf 1677910035)) (node (lf 1368103) (lf 909359) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 3252619) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 110512261111941) (lf 8560262138234951729288) (lf 110512261111941) (lf 110512261111941)) (node (lf 720660063086346376) (lf 68725718605909) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 483373) (lf 141304224653533) (lf 483373) (lf 483373)) (node (lf 106115557187741) (lf 92369446043676) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 15944596496403) (lf 7449731143) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362346525) (lf 139103322218709) (lf 4362346525) (lf 4362346525)) (node (lf 12819243183) (lf 3326211) (lf 12819243183) (lf 12819243183)) (node (lf 532543) (lf 123157382692916) (lf 532543) (lf 532543)))) (node (node (node (lf 2483200005) (lf 1613893) (lf 2483200005) (lf 2483200005)) (node (lf 117110136283283) (lf 745555) (lf 117110136283283) (lf 117110136283283)) (node (lf 123708011454617) (lf 60480119652390) (lf 123708011454617) (lf 123708011454617)) (node (lf 32988905898004) (lf 3260747) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 40133852209157) (lf 113812943986823) (lf 40133852209157) (lf 40133852209157)) (node (lf 188423) (lf 123709622493385) (lf 188423) (lf 188423)) (node (lf 96218610196615) (lf 811091) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738221977645) (lf 85771570872336) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 110512261243017) (lf 1794255) (lf 110512261243017) (lf 110512261243017)) (node (lf 972865490711117960) (lf 68725987057749) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3288703013) (lf 999486) (lf 3288703013) (lf 3288703013)) (node (lf 106115557138589) (lf 116558702215196) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 46731190509587) (lf 14027448519) (lf 46731190509587) (lf 46731190509587)) (node (lf 6509830169) (lf 139103053717661) (lf 6509830169) (lf 6509830169)) (node (lf 35737416605737) (lf 3277077) (lf 35737416605737) (lf 35737416605737)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 10000375941) (lf 1459212463857246212) (lf 10000375941) (lf 10000375941)) (node (lf 99516071190661) (lf 50583239802948) (lf 99516071190661) (lf 99516071190661)) (node (lf 29139809902597) (lf 860201) (lf 29139809902597) (lf 29139809902597)) (node (lf 12148048020) (lf 3211601) (lf 12148048020) (lf 12148048020))) (node (node (lf 79790579942186610048679940) (lf 40136939708425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 18143619768341) (lf 123159866671304) (lf 18143619768341) (lf 18143619768341)) (node (lf 468396903785332744) (lf 8389615675) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 68723839311917) (lf 1179664) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 114910844690577) (lf 7315529805) (lf 114910844690577) (lf 114910844690577)) (node (lf 51131384569877) (lf 68725718556749) (lf 51131384569877) (lf 51131384569877)) (node (lf 11879686285) (lf 17248813248) (lf 11879686285) (lf 11879686285)) (node (lf 139101174472861) (lf 98967321215016) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46731190542357) (lf 53331750363153) (lf 46731190542357) (lf 46731190542357)) (node (lf 35736342732825) (lf 53332488618016) (lf 35736342732825) (lf 35736342732825)) (node (lf 106114751783081) (lf 3326247) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738289143856) (lf 1638472) (lf 35738289143856) (lf 35738289143856)))) (node (node (node (lf 4764917767) (lf 13490495621) (lf 4764917767) (lf 4764917767)) (node (lf 117110136348821) (lf 120960776315028) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148088997) (lf 1941613) (lf 12148088997) (lf 12148088997)) (node (lf 4228341811) (lf 3318163) (lf 4228341811) (lf 4228341811))) (node (node (lf 84122371432581) (lf 468418346611163144) (lf 84122371432581) (lf 84122371432581)) (node (lf 17593863929864) (lf 1810525) (lf 17593863929864) (lf 17593863929864)) (node (lf 792726454291169416) (lf 68727664902236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 68723570810909) (lf 109961363914776) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10134659219) (lf 14832771277) (lf 10134659219) (lf 10134659219)) (node (lf 4228128791) (lf 105181121517887267174711324) (lf 4228128791) (lf 4228128791)) (node (lf 7449485359) (lf 3227907) (lf 7449485359) (lf 7449485359)) (node (lf 4362592315) (lf 1376296) (lf 4362592315) (lf 4362592315))) (node (node (lf 46732801187861) (lf 123709085573321) (lf 46732801187861) (lf 46732801187861)) (node (lf 53330676293657) (lf 9445746396616225063072) (lf 53330676293657) (lf 53330676293657)) (node (lf 3959857203) (lf 3309875) (lf 3959857203) (lf 3959857203)) (node (lf 35738154827808) (lf 138552693194836) (lf 35738154827808) (lf 35738154827808))))))
set_option maxRecDepth 65536 in
private def p2611941 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a203c227054d 0xcd41a744098456 0x103614582a88817 0x652207c32b069d) (w 0x47c0cc4411839e 0x104e14582988333 0xab220ac0750315 0x26c14f44178152)) (q (w 0xf6418e83ea8833 0xfac15983ec8837 0x107e195834a883b 0x86414e4421854e) (w 0xfac15a83ee8433 0x5ee0bd814a8847 0x10961f4809b07f9 0x92c1be839f0721))) (q (q (w 0x9ac21044278292 0x7441a4426984d2 0x1086098819a84d7 0x66a214c1db0329) (w 0x43c1f1442b825a 0x40c1f7442d87ce 0xa2c14d442f820a 0x10ce19c834e8863)) (q (w 0x121bec37d0291 0x10de05984358162 0x33a21cc21b0541 0x86c182443b8122) (w 0x10fe1d3835e887b 0x52a220c00306f6 0xe320e5c1cb03b2 0x7661258003087e)))) (q (q (q (w 0x8521b3c36906cd 0xe2c1b4c35b070a 0xcd419f43858496 0xb4403f8298887f) (w 0x111619a83428887 0x111e07780a90179 0xa03bc0770791 0x2f21afc36106be)) (q (w 0x96c19f43618062 0xe861d08320867f 0xf26125838b06b6 0x64a220c4410291) (w 0xdec0a441238246 0x112601a823c86f7 0x52a1c6c38d0495 0x1e403b444b838a))) (q (q (w 0x113607782fa80ef 0xa227c32d069d 0xd621adc35b06b2 0xbe21acc00306d2) (w 0x3e417c436985a2 0x114e0f381f888a3 0x62c22ac32d0685 0x116607783c288af)) (q (w 0x62a22dc21b0539 0x117e0df845d80fe 0x33a230c0e905f1 0x6fc1e54463809e) (w 0x112e0e6844a88cb 0x2f2092c125032d 0x3dc0ff446781da 0x79c1a740f78372))))) (q (q (q (q (w 0x11a616d84128373 0x52a235c2db0531 0x52a236c1ed03de 0x109a0e3c1c703a6) (w 0xc420e9c325064e 0x7bc0e3446f865e 0x10ea238c20b041a 0xafc1a4443b808a)) (q (w 0xab223ac29708e7 0xb6c2224477844e 0x11ee0f6814a88f3 0xa8223ec22707ed) (w 0xd9c001447f8136 0x1206019824086cf 0x66a241c0a50819 0xcd40dc448582ca))) (q (q (w 0x7540e4814a890f 0x11ae03f846a8913 0x12160f784850415 0x65200ac0150541) (w 0x24c208448b83a2 0x118616a84608823 0xa1b2c3650005 0xd8c001435d86ba)) (q (w 0x5261bc81488007 0x92a0c1c37f0305 0xe3c12543638716 0xdfe1c8824a86f3) (w 0x522125c3930495 0xea41b141498752 0xd761d5835c86c7 0xdd21b8c3a706e1)))) (q (q (q (w 0xe9c1c34375874e 0xe1d28002870f 0xe221bcc3a506f1 0xe7c1cc4389873e) (w 0xd961cf83648717 0xdda1bfc39f06fd 0x5fc22043778706 0x63c0c581170302)) (q (w 0xe3e08f81968707 0x22c1c8c0990009 0xe660d884528727 0xab4148822906bd) (w 0x5f423d439f8552 0x5f6106820902f2 0xa8a1d2c1ef0415 0x1cc05f43a7841e))) (q (q (w 0xeae16082968753 0xbe2001c00306dd 0xbb410c436f858a 0x11ee03383648433) (w 0xd0a0f4c1e9069d 0x6b60d6848d866e 0xd360ae815f0699 0x123e0ae815f06a1)) (q (w 0x9ec1b1c3630729 0x12460a88344872b 0x212249c1a70919 0x7c18840038006) (w 0x7440e783d4810b 0x21600e8084892b 0xb7a24bc1d10325 0xd7c1ce806b00ce)))))) (q (q (q (q (q (w 0xd3a033c38d06f2 0xd2a035c1e10676 0x7e224cc2fb04ca 0x12420d3c1a703be) (w 0x78c0fe415382a6 0x5ac0b7837c8923 0x127604784388937 0x127e0e7809f0329)) (q (w 0xbe2146c28d0755 0xcd41a543ab859e 0x5b60b684908943 0x124613282630619) (w 0xda2251c1b30681 0x36c02940fb81f6 0x16c0ab801704c2 0xec002401780b2))) (q (q (w 0x14e06480cd0112 0x1660228097019d 0x33a02dc31507b5 0x101a06dc0c90042) (w 0x66c093815788de 0x98623b81dd014a 0x11be11383150816 0x492252c0f505f5)) (q (w 0x86c15240a18142 0x29c0558366894f 0xe34125839f0953 0x9a6134826c873f) (w 0x116a136c20f0539 0x2a4206445b855e 0x12b616182f88957 0x12be0db815303fd)))) (q (q (q (w 0x1062258c0750171 0x87415244198562 0x75c1a4409d813a 0x12d607782f88967) (w 0x66225bc0650315 0x26c25344b983a2 0x9ae1a9826a894f 0x10e2253c2b3094d)) (q (w 0xec06644bb8116 0xb9c14e44bd8166 0x130604d8196897f 0x122a1ccc0e70731) (w 0x2240cb44c38136 0x13c06644c5823e 0x90a264c2b5098f 0x47c0c940418082))) (q (q (w 0x5ee0bb817a8997 0xf2a266c28b0555 0x58409541db83b6 0xd9a095c30d0622) (w 0x18a186c0710102 0xa0c128408f811e 0x394258427f84fe 0xc460de83428507)) (q (w 0x12c602782b3019d 0xaa2267c0a90551 0x111a268c1e7081e 0x47c24b4447806a) (w 0x134605484d089a7 0xaa226ac0ef0171 0xc405f441f883e 0x96e12d823a89af))))) (q (q (q (q (w 0x132a26cc2cf0825 0xacc21c41c5838a 0x137610d82a289b7 0xada231c2b508c5) (w 0x137e06480c7009e 0xa9a16fc25505bd 0x126624c82630656 0x31a270c02b026d)) (q (w 0x12ea271c1010092 0x3c40b644bb8566 0x125e08e849682db 0x139616082cd0495) (w 0x16a23dc07308f5 0x29c155405b862e 0xe9c11d44e78522 0x29e05382a889d3))) (q (q (w 0xa5a275c22b03b1 0x20a19fc2d7067e 0x46a041c35b06da 0x43c067411b829e) (w 0x1314002436d8562 0x3a407983ae898b 0x10610e804089db 0xbe2233c0a908cd)) (q (w 0x50a277c2fb04aa 0x120a1c0390262 0xe72278c0870122 0x7e216fc2df06f2) (w 0xaa2279c1e701ea 0xd941b944f5815e 0x11c00244f78232 0x62c00784f689f3)))) (q (q (q (w 0x89415344fb8312 0x20e02e808289fb 0x1172092c0970249 0x8440ec445d8362) (w 0x26415982a489ff 0x17c06742a5843a 0x3ac05e4501819a 0x11404c836c81d7)) (q (w 0x141604c80ce8a07 0x101a283c091018d 0x89c0ab4509881e 0x119e01a846682af) (w 0x13ca285c3350681 0x254064450d8366 0x14460bf81888a1f 0x4da289c3250695))) (q (q (w 0xd8c13e45158616 0x103405b841284fb 0xcdc0d58340816f 0xd8e16a8450866f) (w 0x7860f281e106f9 0x92a0f2c28b067d 0xca4187445184ce 0xca61328426861f)) (q (w 0xda2283c0430a0d 0x40c287436981d2 0xb405580ba8a1f 0x7fc0da81e08177) (w 0xa9c00f80828a2f 0x2e228cc28b081a 0xb7228dc0ed0152 0x76a16ec379073a))))))) (q (q (q (q (q (q (w 0x67c0c141db83a2 0xde624a81948307 0x46e09b811b0271 0xd621cec2110495) (w 0x7f211bc00d046e 0x1256035849b0a2e 0x109a28bc30b06a1 0x114228ec4a104ce)) (q (w 0x7841a783510576 0x58c28e42bb86ca 0xcca228c4a10816 0x2b41ac43098612) (w 0x10a604984288667 0x89c199451d8796 0xa9c206801f04b2 0x77428b43338516))) (q (q (w 0x294093c1270336 0x4c09b828b054e 0xcce2068333001a 0x147e109822503b1) (w 0xa2c14c83330535 0x7441a9820c8667 0xaee1b382ba8a43 0x109a28ec51d07e5)) (q (w 0x101a291c22b0252 0x14741de45258516 0xb2416c81d88a3b 0x12ac1e141d980fa) (w 0x24007813a85b3 0x147411581d88a4f 0x7c199805d067a 0x12ac206828b054e)))) (q (q (q (w 0x2400785148a53 0xfcc16d84a10a32 0xa9c19984ab0a52 0x79c28b45158516) (w 0x145e004800f026e 0x20c06a80d708a5 0xccc25585150a2e 0x103414582a7003e)) (q (w 0xde418584a081ab 0x24007813700ca 0xa9c0c283330a32 0x61406a84ab0516) (w 0x11d41a9840081af 0xde6145829503a2 0x32411282b507f1 0x100c1e2810f03b2))) (q (q (w 0x7c06b82db06f2 0x354052805d054e 0x194255828b081a 0x125206ac1850666) (w 0xde61de80d781ce 0x108c065812709c1 0x35c0cb8113044e 0xa9c00f8365014a)) (q (w 0x7c041836506f2 0x35414b8011054e 0xccc032840d00ba 0x49e14584ab030a) (w 0x7041bcc16306f5 0x11e4250840b035a 0xccc032848a8383 0x7041e24475824e))))) (q (q (q (q (w 0xc2c25083f8892b 0xad4015811b044e 0x29408780c9018e 0x46e206828b054e) (w 0x102c0d6815306f1 0x46e08d84030942 0xac09d8113032d 0x54e052810f018e)) (q (w 0x46c0a981c10805 0x12541b28373030a 0xa2c153801f06be 0x20c0938475081a) (w 0xa5c1538011003e 0x12ac145840d00ba 0x3540c2833300ca 0x4540d7818e81ab))) (q (q (w 0x4ec0f9844e8237 0x34009818d031e 0x4d40b0837a824f 0x7dc1a88187035e) (w 0xd7c1b2849b03ce 0xaea09ac08100e2 0xa6c08d8259024e 0x20c1b280d68237)) (q (w 0xf8c02e801f0a2e 0xa9c06a84ab0666 0x63a06bc40d0516 0x7a2093c11502a2) (w 0x123c1bd41538676 0xce41254161824e 0x61e1a8834f04ce 0xdec08a82370275)))) (q (q (q (w 0x54c0b0818703d6 0xd7c14c829b04b2 0xa2c153801f06ce 0x99c16e4161881a) (w 0x6b61a783510672 0x7841c482270429 0x5820e0c45d035a 0xfc20f4c40d015a)) (q (w 0xa640f480010236 0x103414582a7003e 0xfc403581348003 0x103414582a7003e) (w 0xf92000c0d70002 0x29406482b5044e 0x1941dd828b054e 0xeec1f3842d081a))) (q (q (w 0x7c406a84ab0666 0xd4c1a440d58002 0x62c0f9c1a301af 0xa6415f81610302) (w 0x7cc0c742158516 0xa6415f8215022e 0xbac06b41f38516 0x1fc06bc3d303ae)) (q (w 0x100406a800103e6 0xa9c0e083f28003 0xa2c14c829b04b2 0xb1c0d584508383) (w 0x5840c0818b0382 0x9641538117022a 0x70614582990536 0xfcc16381bd08a1)))))) (q (q (q (q (q (w 0x63c0c0817f0236 0xa9c00f81c1031a 0xa6414d8259081a 0xb240e141c18516) (w 0xe0418585230942 0x5fc0ad81270292 0x6340c781370276 0x9641538117001a)) (q (w 0x49e14582990536 0x5260e081f103d2 0x99c1c682c70579 0x102c250833f01c2) (w 0x4d41f980e1866a 0x204038835f02a6 0x89c1fc4135803e 0x43c064817f856a))) (q (q (w 0x4d40708403078a 0x194040807106be 0xa9c00f80a50292 0x406a840d0516) (w 0x14741f140018956 0x38624583ba81ab 0xd2c0c1826706fd 0x4da09ac32d089e)) (q (w 0x37c17d41498a46 0xc2c1ca83510307 0x60a0e0c409080e 0x7020c1c18704c6) (w 0xb340a9814902e2 0x149c09b8297051a 0x14640048011001e 0x103414582a706d2)))) (q (q (q (w 0x4de00084ab0666 0x52620484070709 0x5c619d819d069d 0xb0414d81170291) (w 0x5261458299059a 0x60408d812702c1 0x7c14c8149031a 0x46e206828b054e)) (q (w 0x49e166818309c9 0xbd406f8253030d 0xc34093829705f2 0xa2c153801f0236) (w 0x60008137081a 0x37e16b82c70719 0xdea08dc1ab0a21 0xa5a09bc1df03c6))) (q (q (w 0x94c17b4149873a 0x174113835901d2 0x4428c801f0022 0xa2c2068297054e) (w 0x844114851e82c3 0x4540dd818e8307 0x67603781d8831b 0x70612a80090481)) (q (w 0x70e081810f07a1 0xa620ecc19d0535 0x5dc0e341df80f2 0x78e032841282ef) (w 0x7a629081c502f5 0x83410481ed02f5 0x12240bd83a483e7 0x91a0e4c1f30392))))) (q (q (q (q (w 0x214095420d8836 0x12602483b0810b 0x62427d814f03ed 0x6940d7837c8257) (w 0x846082846283ef 0x8561e0807907cd 0xeea0f1c1e3071d 0x1de03b83b900fe)) (q (w 0x2e2114c10507a5 0x10dc064423781ca 0x32a146c2b500b2 0x108215dc04f056a) (w 0x2a414142bd8166 0x8de0548236859b 0xbae08781050795 0xbde21184c707d5))) (q (q (w 0x7ca185c4370199 0x582084c10903ae 0x2de26c83ab016e 0xbe40b0c0e309bd) (w 0xbcc149841300ca 0xd62199c40d014a 0x1740088253046a 0x7c20982f5052e)) (q (w 0x46206828b054e 0xcee1e3842907ad 0x1312122c31d0489 0x76219fc0390086) (w 0xb2414582250306 0xf4427884de8307 0x6941be41d98386 0x5cc09b41a589f6)))) (q (q (q (w 0x4de07881ff03f2 0x896082810d075d 0x4de0b681f7026d 0xcca0b6c4c907f1) (w 0xc740a141f7859e 0x7cc2428488869f 0x2de16780b686b3 0x2dc1ee810f0519)) (q (w 0xf5c16c848b07c2 0xf1a05bc0650002 0xa6416c82d10822 0x14a1b4c0010516) (w 0xad402c840d014a 0x2dc1b483dd021e 0x14e00083d705b2 0xf64029840707b5))) (q (q (w 0xf12029c0010516 0x65202cc3bd01c2 0x66c09680b78896 0x29420581dd00ca) (w 0x122c1ea40e1881a 0x1942558058825b 0xc2202cc05301c2 0x38619a834b033e)) (q (w 0xd2c05681350611 0xb5c163828b054e 0x4d619a8413081a 0x14c25584d30789) (w 0xef202cc059026a 0x42202cc0590956 0x12ac1dd410986a6 0xd9c0a4405980b2)))))))) (q (q (q (q (q (q (q (w 0x5ec0a24149833a 0x5ee08f81c5063a 0x1bc0a4419d856e 0xb44096406f80fa) (w 0x1f6081833303ee 0x4b623c81a30329 0x70c09684b90805 0xf4a03ec10f00fa)) (q (w 0x526081833305a2 0x100c24b846d0579 0x25c09a8149000a 0x43c03e80650112) (w 0x33203ec05900a6 0x120c2154149833a 0x14c0ca844b03de 0x10340528148833b))) (q (q (w 0x52600280390526 0x1401c817f0199 0xa2c20682a7014a 0x25c09a814903d2) (w 0x1f40ce80650112 0xf2a03ec05900a6 0x4d42178065025a 0x1f402c805303ee)) (q (w 0x4d61688332825b 0xa9c1f5818303c5 0x29405680af0576 0x4d41f7828b081a) (w 0x10aa057c19903b6 0x72c097813f02ce 0x30400284cb0322 0x2bc0448097018a)))) (q (q (q (w 0x164029812d07e6 0x4d406a40af80fa 0x30605a83ef03ee 0x1034052840705ed) (w 0x2bc06082f30516 0xfa402c805300fa 0x16615a84bc80a7 0xf8203ec21309fd)) (q (w 0x3ec00882cf0676 0x4602982d90002 0xf6c14680e308a5 0x2be0ca81a3044e) (w 0xd440fc81b503a5 0xb2412c81e701ce 0x24c209829b078e 0x441ee80af00ca))) (q (q (w 0xa2c16c806b054e 0x6b2008c0530002 0x1bc14b80830382 0x6e40f3833900fa) (w 0x17424382a7003e 0x2d414584fd081a 0xcfc065405d80a6 0xa4c02e82f3056e)) (q (w 0x8cc008840d014a 0x2b40c181ac80bb 0x1be00f848703ce 0x1bc179816105f5) (w 0x104c14d8259046a 0xa2c153829300ba 0x44029840d014a 0x103403782a680bb))))) (q (q (q (q (w 0x104c145829b04b2 0xa6c11a84a500ca 0xa2c153805d00ca 0xe3c008405d80a6) (w 0x1f615a847c80df 0x20e1fa834f0009 0xeda03ec07d0199 0x20c19f807d021a)) (q (w 0x6d40fd816902e6 0xd440d680e703a6 0x121c0dc81e70672 0xa2c15380a500d6) (w 0xf4a03ec259081a 0x104c14d807d01f6 0x1940498089012e 0xa2c008805d00de))) (q (q (w 0x13441e1401180a6 0x461f480530022 0xa6a029c1550311 0x46202ec185042a) (w 0xd040c781550026 0xd7c06f40138366 0xa6c14b80710102 0x21c068806280df)) (q (w 0x52c2648005079a 0x70c15e842b03b2 0x1c1f883c300fb 0x53405480ad06ce) (w 0xdc4070801306fa 0xb3c1bf824b044e 0xa4c14a82c701be 0xcd40f280a503ba)))) (q (q (q (w 0x99c037816308d6 0xa2c153801f0942 0x1c404084408027 0x111414c831102e2) (w 0x128400f81630026 0xcd4205840d054e 0x4e00880010516 0x95406382410091)) (q (w 0x4dc0c38037044a 0xde15d80b503ce 0x534113807d07d5 0xbcc0ee81eb06f6) (w 0x5b406b83ea80df 0x1bc0c382550482 0xbac063802b0086 0xd9c0a9836b006e))) (q (q (w 0xaec1ae836506be 0x1c403f8081003e 0x29414d82a700ca 0x41458293081a) (w 0xbda01bc0130022 0x1be179816d06b2 0x10bc08081370769 0xd7c1b3812707a2)) (q (w 0x20400f84df06ca 0xa9c032807100fe 0xa4c20680a50536 0xde01b80110516) (w 0x4ac0d783270349 0x6e40f3832d06a2 0xf141b28109077a 0x1c40408077003e)))))) (q (q (q (q (q (w 0x103414d82a700f2 0x440c280010516 0xef203ec0370026 0x1e403b83c50212) (w 0xd9c0934077830a 0xa9c0388081003e 0x44145840d0536 0x1e403e805c80f3)) (q (w 0xde008828b006e 0x9641cc81e70359 0x17614582a705e6 0x5b4037835305ed) (w 0x13c106406f85e6 0x1bc08783eb0846 0xa9c111805d044e 0x4145840d014a))) (q (q (w 0xdc10780130022 0x2a41e1405d85e6 0x17602e82d880f3 0x1f60f081d306a1) (w 0xdfc03e81af09e5 0x6e203ec25905ba 0x8ac03e40838672 0x1ae03583990106)) (q (w 0xd440a5814d03a5 0x7740f681ef02a6 0x2440438005057a 0x1f61e9810309be) (w 0xfc403e82c10801 0x100203ec2590526 0xa2c03e80838886 0x1034153806b014a)))) (q (q (q (w 0xdc00980110516 0x12201bc2d900ba 0x41403780c7026e 0xd7c1b28525079a) (w 0x29415d82a7003e 0x1c40328013081a 0xa2c14c808100fe 0x4da024c011006e)) (q (w 0x7c1da835f06ca 0xf441538101085e 0x1c403f808109be 0x104c19980a500ca) (w 0xa2c0088293081a 0x912024c0370092 0x4dc1d68287009a 0x136111820f00ee))) (q (q (w 0x3cc131825304f5 0x1341e082f905ea 0xd941cd8525077e 0xa9c00f830d06be) (w 0x104c0388081052e 0xdc0ef8013081a 0xf7c024828b0022 0x95411d40018002)) (q (w 0x4e04982108023 0x7e0f9817708e1 0x72c26540378206 0xc740a0814502ca) (w 0x942024c11f009e 0x9bc118404d845e 0xc1202ec2470492 0x13aa035c121043e))))) (q (q (q (q (w 0x80c0a1406f845a 0xc740354071857a 0x2e005818e80d7 0xfa203bc2770901) (w 0x3f41b0407d83a2 0x20607e84d680ff 0xfda044c18d0705 0x2c426f4091809e)) (q (w 0x2441e14097810e 0x43c04183d28123 0x1241f481c9006e 0xf0c1ef828b07ee) (w 0x142418506806f 0x110c1e98103012e 0x100402483e900e2 0xd4c1fb83df0786))) (q (q (w 0x41898317006e 0xde292828b0526 0xda024c3170001 0x2f201bc3f10956) (w 0x79c1a84071805a 0x25e14784ce8107 0x12056c2db08a9 0x2be05880b3024a)) (q (w 0x20a060c31707bd 0x414582a7060e 0x3460608000818b 0xa9a06ac2230999) (w 0x31401b40d7860e 0x31608f8304806f 0x37e17182ed04a1 0x8e41cf828f054d)))) (q (q (q (w 0xbea017c02f04e6 0x6ec1be40e18932 0x53c0ff40fb8352 0x7e207ec1af031e) (w 0x2ac038410181fe 0x99c147839480e3 0xab403f82a9083e 0x3e0078188821b)) (q (w 0xa9a08cc2e30539 0x4740c94125865e 0x49e17784b2823b 0x4ae03a80bb0111) (w 0x4aa096c2b30431 0x12241e983e902b2 0xd24093826b0346 0xfa2093c3df05ce))) (q (q (w 0x4be1e9812b859a 0x28a09ac31507ed 0xa3c203413780be 0x1ce03984a8827f) (w 0x2020a0c2b3053d 0x13d41af407380e6 0x62403d806d0662 0xe342138115031a)) (q (w 0xf4c244836f02b2 0x54c27781d70346 0x82a036c2fb0932 0x1b41f4407b8216) (w 0x1ea036c1d107be 0x13b41dc846d02f2 0x7540eb80e901de 0x1b61f8806d0912))))))) (q (q (q (q (q (q (w 0x1ee10d82b30539 0x1b4040c47305f1 0x5f417784ec8217 0x42c03680e30692) (w 0x4fc13d406d87e2 0x78424c838b06fe 0x5d40fc82fb09de 0xf7c0d181ff02de)) (q (w 0x3d4040806d01ea 0xe7a036c40100da 0xb7a017c02f0752 0x1cc1ca4081812e) (w 0x1264017824b021a 0x3e41b784ef05f6 0x3c044402f8786 0xcc414880fb06be))) (q (q (w 0x101c23b8129003a 0x130c1f4400f82ae 0xfda007c3f1001e 0xe341bf800f00f6) (w 0xbe416282bf01c2 0x760268242801f 0xb7a007c00f005d 0xbec17c80e1027e)) (q (w 0xcf401b83df001e 0x1ce04a8140809b 0x1341e983f700f2 0x38416f828f0552) (w 0xcf417c82fb057e 0x13bc1ef800f006e 0xeda007c3df062e 0x81403b80c700aa)))) (q (q (q (w 0x7741078221086e 0x374203840f0546 0xf4c17781d7012a 0xf7c00780e301d2) (w 0x9b411e404d87e2 0xf4c01a82ef044e 0xae41ef802f0786 0xbe1798233009a)) (q (w 0x3a41e982ef00e5 0xbe017800f07ee 0x1162026c28104a1 0x3e060800f005e) (w 0x89c19780850559 0x7c41ab402f880e 0x3e179806d001e 0x1560408263082d))) (q (q (w 0xa3c1ba85130719 0x1b6203802f0656 0x12c425e85010721 0x1ce1f5841d009e) (w 0x1de1fb84a707d1 0xa9404a84370195 0x2441fb83d30566 0x138c1e64079816a)) (q (w 0xddc01740818762 0x9cc162802f8496 0x4cc17d82f909de 0x13a2042c00f01d2) (w 0x254113806d04ea 0x3c09983d305de 0xc74124406d810a 0xfdc10d82b3010b))))) (q (q (q (q (w 0x212044c0b50122 0x21610d82b3009e 0xbbc17a83cd04e2 0x4640264091857e) (w 0x86c1598085050a 0x222026c3cd075e 0x3c03682fb04e2 0xec402884368113)) (q (w 0x75c0a0808101ba 0x244079804d012a 0x38c01b807301d2 0x3c036808901ea) (w 0x8ec0068216809b 0xb14033400d847e 0xbe427782ad04c6 0xf0a028c00905f6))) (q (q (w 0xb3402a404d809a 0xcf417d82f909de 0x1561f4804d006e 0xa033c03d09f1) (w 0x2400d80510522 0x2f405c82a9055a 0x6e01e817a8007 0x15400784d307e1)) (q (w 0x77421581ca807b 0x29426581a30202 0xdc19e803d0006 0x1540c2804d001e) (w 0xf618e843c8007 0xe02680ef0005 0x91c137812d04a1 0xacc02780850232)))) (q (q (q (w 0x4d41e1804d8436 0xc541f540518626 0x1ae035813480ab 0xd1c26e80610145) (w 0x52c09e82070342 0x10ac0cd803d0912 0x3e403a80b9014a 0x11b410d80c501a6)) (q (w 0x36426e406d8646 0x52c09e82050342 0x11b4215819b007a 0x1352039c1d705de) (w 0x1cc05284dd00ca 0xc8c03683d305de 0xfa4028806b009a 0xc4c09a821b018a))) (q (q (w 0xc02035c00f0006 0x1ac18981350436 0x2ac27b406b8006 0x2e407e818f0302) (w 0x1b60d880750316 0x2fa01ec1210079 0x6c403a806d0016 0x1374032851a8017)) (q (w 0x4cc00583d305de 0xfa403583f101fe 0xc4c028821b018a 0xe0078003026a) (w 0x101a005c2270891 0xfd4007c1b90656 0x1b6001840080d7 0x9c411d820f097d)))))) (q (q (q (q (q (w 0xb9c08782b105fe 0xfdc1e18073844e 0x1b41f8812700b6 0x2041a983f08103) (w 0x3c1fb408180da 0x1b4173845b0102 0x1dc1cc80788103 0xa44053400f801e)) (q (w 0x13618e804c80ef 0xfdc1f8835300e5 0x1b41e18081009a 0xf04026806a80e7) (w 0xe03980810006 0xc03982e7001d 0x20402883c30102 0xfc4084812e8007))) (q (q (w 0xfa2007c06d030a 0x1b417383f104d6 0x13440408003001e 0x39405e40038006) (w 0xc7c251400f8152 0x1460928490809b 0x1b601b800307f9 0x2e2039c03101d5)) (q (w 0xc0a004c0bd0012 0x62c089832d009a 0x442026c1b3031e 0x32c1008057012a) (w 0x9c15e8143097a 0x86c042824700ba 0x4202bc04f063a 0x264150401184b2)))) (q (q (q (w 0x1e604d819480bb 0x132040c179038d 0x42188313041e 0x17610e805c809b) (w 0x216126824f05e1 0x206238808102f9 0x8ea006c3870019 0x226139834b04ce)) (q (w 0x14200ac0990029 0xc202405184c6 0x11b422581228123 0x26607883b4812f) (w 0x109a051c0ad08bd 0x7e41a2815d04ae 0x29e257849303fe 0x4421f825704b5))) (q (q (w 0x102c0b184a08023 0x2b60f7842a8157 0x25a05fc1cd0239 0xc64005409783de) (w 0x28e0df80a28017 0x91a02bc2b300ad 0x4189801901aa 0x43c06680a5019e)) (q (w 0xad40668437056a 0x28c1e94019821e 0x2c420280c9010e 0x64022803b000a) (w 0xdc1f4810f056a 0x116027817a8033 0x1200cc01901a2 0x2b40a5401b8036))))) (q (q (q (q (w 0xe3c02f81c5017e 0x11c0bd401b8036 0x6416c401b8036 0x11e23180d08033) (w 0xfc41f4804d0809 0x64009804700ca 0x118a009c0d1006e 0xf4c202846900ca)) (q (w 0x4e00980d1006e 0x88c15580a50575 0x19414b820f048e 0xc4c145846905b6) (w 0x34402782b50002 0xdc0098229080a 0x6601b84048027 0x4e25580130785))) (q (q (w 0x201bc0d70941 0x4e0098047826a 0x6fc20a404d87da 0x21e0768452809f) (w 0x95412582c304f1 0x2fe13284a0814b 0x272062c0af07d1 0xb8422d409d85d2)) (q (w 0x89c13085088197 0x34e169837e81a3 0x1ba053c0a705f9 0x105c05480770012) (w 0xabc21c406f81de 0xbec0a8832880ef 0x123c219815309de 0x3d40fe84530106)))) (q (q (q (w 0x30c00a408383ce 0xff421284da802b 0xfa402280c10002 0x127c1b183d2808b) (w 0x1b4000840507fa 0x6e00d83c30182 0x10041fb83e9008a 0x6fc16a8454808b)) (q (w 0x2a403f404f809e 0x13c1e98107076e 0x11403683df080a 0x10e203fc4010786) (w 0xacc1a1832d096e 0x30405183fc8183 0x1b420281bf05aa 0xfdc03f810307a6))) (q (q (w 0x1012022c0450802 0x1fe200806d0756 0x15c1fe40a381c6 0x13bc03740578146) (w 0x1b4202806f895a 0x38c02280570786 0x1ba022c40107ee 0xd5400f405781de)) (q (w 0x101402783d3008a 0x994052401f8802 0xe5c25084b5089a 0x1a4016835d06ce) (w 0x1cc05c80bd0012 0x3bc00f83df0152 0x260368401080a 0xacc287843b086d))))))))) (q (q (q (q (q (q (w 0xedc07983ab07fa 0xd5423083d30102 0xf0c03684050802 0x2602283f70012) (w 0x121422580970411 0xfda00fc06d06aa 0xfa400f80af0036 0x2620080450012)) (q (w 0xacc25e83930191 0xd6c12e83a08037 0x2ec222818d0a16 0x2841f48075037e) (w 0xa1c020822309ce 0xf4c003806d080a 0x4c1fe82af013a 0xedc018800e800f))) (q (q (w 0xabc04e83d3000e 0x116a003c01307fa 0x4ac1e9801f85d2 0x90a016c01307fa) (w 0x90a011c0290046 0x8c0cd8021004e 0x25c065821b04fe 0xff4157849d000a)) (q (w 0x1e003802d0026 0x8620281dd0815 0x234011c28307a5 0x9e047806307d2) (w 0x2dc174802307d1 0x2a40138061053e 0x2b40cd8131000a 0x8400983fd055e)))) (q (q (q (w 0x17c21c402180da 0x8400983fd055e 0x1dc1fe402387be 0x7c1fe40278026) (w 0x5ec09b40298026 0x8c03380270052 0x861ef8021016a 0x84009803d07f9)) (q (w 0x10d2003c00707be 0x4c1fe801b0a06 0xf0a00dc10f00b2 0xfdc004801b000e) (w 0x2600983ce800f 0xd0200dc49f07d1 0xfa2010c1bd00a6 0x25426d4023839e))) (q (q (w 0xa623d837c804f 0xfa2016c233000d 0x24c1f44031813e 0x861988020807b) (w 0xfa2020c19707d1 0x47c1f440458136 0x14e23f83e8809f 0xfa202cc19507d1)) (q (w 0xe3c1f4405f8832 0x18e21483e880c3 0xfa2033c07907d1 0x1c1f840698982) (w 0xcdc12e832080df 0xb5422b4073828e 0x101420083d3037e 0xa24001808480eb))))) (q (q (q (q (w 0x37c03a407784be 0x1d603b8243045e 0x32c172827f0039 0x1401d807b0436) (w 0x76159805d0976 0x5a03bc0e305f1 0xbd200bc243004a 0x100403b801704e2)) (q (w 0xafc03282b300ea 0x7421c80530076 0xacc02e84bb000a 0x5e10d802700f6) (w 0x761a6815b061d 0x361c6827d0019 0x9605f832504d1 0xf4a013c04f07bd))) (q (q (w 0x8c0d1844505aa 0x100402c807d080a 0x1400a836c8047 0x32401180b10166) (w 0xff4011810f0562 0x8e21280230026 0x8e011802d008d 0x22016c03907bd)) (q (w 0xe6158800981ce 0x3c4002803f075d 0x36c06780b101ce 0x2201dc0e30192) (w 0x2601c803b008a 0x18201cc0130765 0x4ea01dc009007a 0xf7c20581f500b6)))) (q (q (q (w 0xad402081130076 0x101401e80e30192 0xae015800900c6 0xfc00a80f10071) (w 0x31a00ac02b086e 0xf40718015018a 0x3d404c40098012 0x31c025806a802b)) (q (w 0x3d400a83d1007a 0x38c00480c501ce 0xf7a004c0ed0786 0x57c00e401580c2) (w 0x961158024803b 0xfb2015c04307bd 0xc2a01cc3eb002e 0x9c034403b8a0a))) (q (q (w 0xb40158004804f 0xae00083ec800b 0x7fa016c1ab0919 0xcda01ec16f036e) (w 0x119201fc1470792 0x85c04440418366 0xe8c08b83c90712 0x51c19b80730236)) (q (w 0x10e16182d3066a 0x11620282cf07f9 0x4e2023c08b0009 0x1200ec129003a) (w 0x5c1fb40058162 0x13e18a80d08097 0xba029c06d07fd 0x841534059827e)))))) (q (q (q (q (q (w 0x10c0164021866a 0x4055837d0636 0x74213402d8636 0x44006803f0066) (w 0x441bf802d0636 0xc6c000813f004a 0x361138021044e 0x101200ec04f00dd)) (q (w 0x14417d402180da 0x740d98086805b 0x33200ec3c30042 0x1400e80c9008e) (w 0xfaa002c01d0076 0xba019c46f0106 0x4422282cb004a 0x1041f582eb044e))) (q (q (w 0x741588005020a 0x121c02a4005890e 0x5c0198401000a 0x11bc0034005803a) (w 0xe0018405000a 0xfb4015828b006d 0x132002c0030a1a 0xc0028401090e)) (q (w 0x9402c40058042 0x1c18a82270022 0x640294005800a 0x34001c003000a) (w 0x36025801c800b 0xff400680050121 0xc5c00140018002 0xf0c01380018002)))) (q (q (q (w 0x78406980a68007 0xf401684ad03f2 0x19c18b80090346 0x24414980230072) (w 0x13c00183c30002 0xafc22240038802 0x403381a300be 0xe04880030786)) (q (w 0xc4032823707a5 0x242002c001002a 0x1002006c00300ae 0x4600683f7003e) (w 0x5ac28d81a70051 0xf403883d301ee 0x400280090122 0x46001801100de))) (q (q (w 0xfbc00582e9074d 0x2e000801b0062 0x2c01a800f07a5 0x140088467001a) (w 0x401140038006 0x260008008800b 0xff2000c0010029 0x4c03f400b8006)) (q (w 0x104a004c0090016 0x1940018401008a 0x2c010833d0002 0xfc2000c00b0026) (w 0x161e18009000a 0xfb41fd8447000d 0x12400080090006 0x1a000c0050002))))) (w 0x402680a908ee 0x280090006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2611941 : (runProg 5 (evenMask 217) (s2611941,get4 s2611941 0) p2611941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h44 h56 h58 h59 h64 h91 h92 h114 h120 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u43 := (R (R (R Z4129 u56 56) u107 107) u120 120)
  have u51 := (R (R (R Z4150 u56 56) u115 115) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u63 := (R (R (R Z4164 u56 56) u120 120) u127 127)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611941 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1640,(R (R Z4137 u56 56) u120 120),(R u1 Z5 1)⟩,⟨Z479,Z2044,Z479,Z479⟩,⟨Z814,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z814,Z814⟩,⟨(R u57 Z1245 57),Z3598,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z116 65),(R u114 Z1758 114),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z505,(R (R Z2167 u105 105) u122 122),Z505,Z505⟩,⟨(R u114 Z925 114),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3810,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z180,(R (R Z1844 u44 44) u164 164),Z180,Z180⟩,⟨Z592,Z2330,Z592,Z592⟩,⟨(R Z1039 u92 92),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1520,Z3931,Z1520,Z1520⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1940 101),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u15 Z736 15),Z2356,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u21 Z1142 21),Z3322,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u63 Z1557 63),Z4032,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1655 u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z488,(R Z2061 u120 120),Z488,Z488⟩,⟨Z819,(R u51 Z2606 51),Z819,Z819⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3639,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z130 65),(R u43 Z1774 43),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u51 Z943 51),(R u57 Z2923 57),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1506,Z3866,Z1506,Z1506⟩⟩,⟨⟨Z184,Z1870,Z184,Z184⟩,⟨(R Z614 u92 92),Z2336,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3207 u122 122) u125 125),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1530,Z3944,Z1530,Z1530⟩⟩,⟨⟨Z462,(R u37 Z1971 37),Z462,Z462⟩,⟨(R u15 Z781 15),Z2368,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1182,Z3328,Z1182,Z1182⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4046 u56 56) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1723,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z496,(R u57 (R u43 Z2080 43) 57),Z496,Z496⟩,⟨(R Z827 u79 79),(R (R (R u51 Z2618 51) u59 59) u179 179),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1331,Z3668,Z1331,Z1331⟩⟩,⟨⟨Z158,(R (R (R Z1817 u97 97) u107 107) u115 115),Z158,Z158⟩,⟨(R u91 Z541 91),Z2262,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z970 91),(R u57 Z2928 57),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1512,Z3906,Z1512,Z1512⟩⟩,⟨⟨Z284,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z284,Z284⟩,⟨Z650,Z2342,Z650,Z650⟩,⟨(R u21 Z1078 21),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1539,Z3952,Z1539,Z1539⟩⟩,⟨⟨Z469,Z2011,Z469,Z469⟩,⟨(R u15 Z785 15),Z2379,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1194,Z3491,Z1194,Z1194⟩,⟨Z1606,(R (R Z4075 u56 56) u120 120),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z500,(R (R (R Z2140 u44 44) u58 58) u170 170),Z500,Z500⟩,⟨(R (R Z906 u17 17) u50 50),(R u51 Z2657 51),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3694,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z175,Z1825,Z175,Z175⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z2274 u107 107) u124 124),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u63 (R u57 Z3117 57) 63),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1516,Z3918,Z1516,Z1516⟩⟩,⟨⟨Z401,(R u37 Z1910 37),Z401,Z401⟩,⟨Z698,Z2347,Z698,Z698⟩,⟨Z1129,Z3317,Z1129,Z1129⟩,⟨Z1544,Z4019,Z1544,Z1544⟩⟩,⟨⟨Z475,Z2033,Z475,Z475⟩,⟨Z790,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z790,Z790⟩,⟨Z1216,Z3517,Z1216,Z1216⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z4112,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1641,Z4139,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z480,Z2048,Z480,Z480⟩,⟨Z815,(R u114 (R Z2590 u113 113) 114),Z815,Z815⟩,⟨(R (R Z1256 u17 17) u27 27),Z3613,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z117 65),Z1765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z506,(R (R Z2168 u105 105) u122 122),Z506,Z506⟩,⟨(R u114 Z927 114),(R u114 Z2797 114),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1500,Z3816,Z1500,Z1500⟩⟩,⟨⟨Z181,Z1866,Z181,Z181⟩,⟨Z600,Z2332,Z600,Z600⟩,⟨(R Z1040 u92 92),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1524,(R (R Z3936 u56 56) u120 120),Z1524,Z1524⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u37 Z1959 37),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z777,Z2361,Z777,Z777⟩,⟨(R u21 Z1144 21),Z3323,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u15 Z1561 15),Z4035,(R u15 Z1561 15),(R u15 Z1561 15)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1657 u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z489,(R u57 (R u43 Z2067 43) 57),Z489,Z489⟩,⟨Z820,(R u51 Z2613 51),Z820,Z820⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3661,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,(R u51 (R u43 Z1782 43) 51),Z141,Z141⟩,⟨(R u43 Z521 43),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z957 u17 17) u27 27),(R u57 Z2924 57),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨Z1507,Z3868,Z1507,Z1507⟩⟩,⟨⟨Z185,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z185,Z185⟩,⟨(R Z615 u92 92),Z2339,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1533,Z3946,Z1533,Z1533⟩⟩,⟨⟨Z463,(R u37 Z1974 37),Z463,Z463⟩,⟨(R u15 Z782 15),Z2371,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1187,Z3352,Z1187,Z1187⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4067,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1727,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z497,Z2117,Z497,Z497⟩,⟨Z883,Z2647,Z883,Z883⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3670,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z160,Z1818,Z160,Z160⟩,⟨(R u91 Z546 91),Z2264,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z989,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z989,Z989⟩,⟨Z1513,Z3907,Z1513,Z1513⟩⟩,⟨⟨(R Z298 u69 69),(R u37 Z1906 37),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z671,Z2343,Z671,Z671⟩,⟨(R u21 Z1080 21),Z3306,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1540,(R (R Z3957 u56 56) u120 120),Z1540,Z1540⟩⟩,⟨⟨Z470,Z2016,Z470,Z470⟩,⟨(R u15 Z786 15),Z2435,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1196,Z3495,Z1196,Z1196⟩,⟨Z1608,Z4077,Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u114 Z1752 114),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z501,(R (R (R Z2141 u44 44) u58 58) u170 170),Z501,Z501⟩,⟨(R (R Z908 u17 17) u50 50),(R u60 Z2667 60),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z3696,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨Z176,(R (R Z1839 u44 44) u164 164),Z176,Z176⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z2284 37),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u63 (R u57 Z3118 57) 63),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1517,Z3923,Z1517,Z1517⟩⟩,⟨⟨Z404,(R u37 Z1911 37),Z404,Z404⟩,⟨Z715,Z2348,Z715,Z715⟩,⟨(R u21 Z1130 21),Z3318,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1545,Z4022,Z1545,Z1545⟩⟩,⟨⟨Z476,(R Z2034 u56 56),Z476,Z476⟩,⟨Z793,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z793,Z793⟩,⟨Z1219,Z3521,Z1219,Z1219⟩,⟨(R (R Z1630 u64 64) u160 160),Z4115,(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1653 u92 92),(R (R Z4163 u56 56) u120 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z484,Z2050,Z484,Z484⟩,⟨Z816,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z816,Z816⟩,⟨Z1288,Z3632,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z127 65),(R u43 Z1770 43),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z512,(R Z2169 u122 122),Z512,Z512⟩,⟨(R u114 Z929 114),(R u63 (R u51 Z2823 51) 63),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1501,Z3823,Z1501,Z1501⟩⟩,⟨⟨Z182,Z1867,Z182,Z182⟩,⟨Z602,Z2333,Z602,Z602⟩,⟨(R Z1041 u92 92),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1527,Z3938,Z1527,Z1527⟩⟩,⟨⟨Z459,(R u37 Z1961 37),Z459,Z459⟩,⟨(R u15 Z778 15),Z2366,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u85 Z1156 85),Z3325,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u63 Z1562 63),Z4038,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1658 u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z492,(R u57 Z2070 57),Z492,Z492⟩,⟨Z821,(R (R (R u51 Z2615 51) u59 59) u179 179),Z821,Z821⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3665,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z149,(R u51 (R u43 Z1785 43) 51),Z149,Z149⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u91 Z967 91),(R u57 Z2925 57),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1510,Z3895,Z1510,Z1510⟩⟩,⟨⟨Z186,(R u101 Z1889 101),Z186,Z186⟩,⟨(R Z616 u92 92),Z2340,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1076,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z1076,Z1076⟩,⟨Z1537,Z3949,Z1537,Z1537⟩⟩,⟨⟨Z465,(R (R Z1983 u47 47) u167 167),Z465,Z465⟩,⟨(R u15 Z783 15),Z2372,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1190,Z3412,Z1190,Z1190⟩,⟨(R u91 Z1580 91),Z4068,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1735 u33 33) u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z498,Z2135,Z498,Z498⟩,⟨Z894,(R u60 (R u51 Z2655 51) 60),Z894,Z894⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3689,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z161,Z1819,Z161,Z161⟩,⟨Z565,Z2267,Z565,Z565⟩,⟨(R (R Z1011 u28 28) u148 148),(R u63 (R u57 Z3106 57) 63),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1514,Z3909,Z1514,Z1514⟩⟩,⟨⟨Z391,(R u37 Z1907 37),Z391,Z391⟩,⟨Z684,Z2345,Z684,Z684⟩,⟨(R u21 Z1083 21),(R (R (R Z3311 u120 120) u124 124) u127 127),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1541,Z3959,Z1541,Z1541⟩⟩,⟨⟨Z471,Z2022,Z471,Z471⟩,⟨(R u15 Z787 15),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1199,Z3501,Z1199,Z1199⟩,⟨Z1614,Z4105,Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1753,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z503,(R (R Z2164 u105 105) u122 122),Z503,Z503⟩,⟨Z920,(R u114 Z2689 114),Z920,Z920⟩,⟨(R u21 Z1449 21),Z3746,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z177,(R (R Z1842 u44 44) u164 164),Z177,Z177⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z2299 u47 47) u173 173),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1016,Z3158,Z1016,Z1016⟩,⟨Z1518,Z3925,Z1518,Z1518⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1913 37),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z723,Z2353,Z723,Z723⟩,⟨(R u21 Z1131 21),Z3319,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1553,Z4025,Z1553,Z1553⟩⟩,⟨⟨Z477,(R Z2035 u56 56),Z477,Z477⟩,⟨Z795,(R (R (R Z2461 u44 44) u64 64) u176 176),Z795,Z795⟩,⟨Z1222,Z3524,Z1222,Z1222⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z4120 u56 56) u120 120),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z1654 u92 92),Z35,Z35⟩,⟨Z486,Z2055,Z486,Z486⟩,⟨Z817,(R u51 Z2600 51),Z817,Z817⟩,⟨Z1305,Z3635,Z1305,Z1305⟩⟩,⟨⟨(R u65 Z129 65),(R u51 (R u43 Z1773 43) 51),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u43 Z516 43),(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z936,(R u63 (R u51 Z2824 51) 63),Z936,Z936⟩,⟨Z1504,Z3854,Z1504,Z1504⟩⟩,⟨⟨Z183,Z1868,Z183,Z183⟩,⟨(R Z612 u92 92),Z2335,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u21 Z1046 21),Z3198,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1529,Z3943,Z1529,Z1529⟩⟩,⟨⟨Z460,(R u37 Z1970 37),Z460,Z460⟩,⟨(R u15 Z780 15),Z2367,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u85 Z1157 85),Z3327,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4041,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z495,(R u57 (R u43 Z2076 43) 57),Z495,Z495⟩,⟨Z822,(R (R (R u51 Z2616 51) u59 59) u179 179),Z822,Z822⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3666,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z156,Z1798,Z156,Z156⟩,⟨(R u43 (R u15 Z530 15) 43),Z2260,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z968,(R u57 Z2926 57),Z968,Z968⟩,⟨Z1511,Z3896,Z1511,Z1511⟩⟩,⟨⟨Z187,(R u101 Z1895 101),Z187,Z187⟩,⟨(R Z617 u92 92),Z2341,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u21 Z1077 21),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1538,Z3950,Z1538,Z1538⟩⟩,⟨⟨Z466,(R u101 Z1985 101),Z466,Z466⟩,⟨(R u15 Z784 15),Z2374,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1193,Z3417,Z1193,Z1193⟩,⟨(R u91 Z1584 91),Z4070,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1737 u33 33) u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z499,(R (R (R Z2138 u44 44) u58 58) u170 170),Z499,Z499⟩,⟨Z897,(R u60 (R u51 Z2656 51) 60),Z897,Z897⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3690,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z162,Z1822,Z162,Z162⟩,⟨Z566,(R (R Z2270 u107 107) u124 124),Z566,Z566⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z3112 57),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1515,(R (R Z3914 u56 56) u120 120),Z1515,Z1515⟩⟩,⟨⟨Z399,(R u37 Z1908 37),Z399,Z399⟩,⟨Z690,Z2346,Z690,Z690⟩,⟨(R u85 Z1105 85),(R (R (R Z3315 u120 120) u124 124) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1542,Z4017,Z1542,Z1542⟩⟩,⟨⟨Z472,Z2029,Z472,Z472⟩,⟨Z789,(R (R (R Z2457 u44 44) u47 47) u176 176),Z789,Z789⟩,⟨Z1213,Z3506,Z1213,Z1213⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z4110 u56 56) u120 120),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u114 Z1754 114),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z504,(R (R Z2166 u105 105) u122 122),Z504,Z504⟩,⟨(R u114 Z924 114),Z2753,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u21 Z1458 21),Z3756,(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨Z178,(R (R Z1843 u44 44) u164 164),Z178,Z178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2329,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z1036 u92 92),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1519,Z3928,Z1519,Z1519⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1933 101),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u15 Z730 15),Z2354,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u21 Z1133 21),Z3321,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u15 Z1556 15),(R (R Z4030 u56 56) u120 120),(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩,⟨⟨Z478,Z2042,Z478,Z478⟩,⟨Z796,Z2487,Z796,Z796⟩,⟨(R u57 Z1242 57),Z3560,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z4122,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2611941 ok2611941)
