import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751783057) (lf 69825498701911) (lf 3506535)) (node (lf 5435957257) (lf 35738356211743) (lf 66527500738633) (lf 109961632350236)) (node (lf 121508719730843) (lf 7896134315035445444742) (lf 9445818464106941382832) (lf 123156577386536)) (node (lf 100617059360903) (lf 101553310987325458780586000) (lf 141303956250849) (lf 117661166649416))) (node (node (lf 13221798021) (lf 12148170899) (lf 122610245099679) (lf 3383707)) (node (lf 47830433718291) (lf 105015911309471) (lf 136904835670185) (lf 10603749406)) (node (lf 4362330141) (lf 936859236700815496) (lf 25233924200) (lf 126455917625396)) (node (lf 792726454291169416) (lf 132506252353681) (lf 3449251) (lf 139652339056726))) (node (node (lf 40133852274697) (lf 104465887019174) (lf 1153045214564942032) (lf 126453501706256)) (node (lf 100615985488019) (lf 1153027620231151792) (lf 110016824868412175078228012) (lf 12215148598)) (node (lf 1335331) (lf 6241755205) (lf 1153060609606910140) (lf 139650191573046)) (node (lf 15906250925) (lf 1761367) (lf 3473719) (lf 15435915366))) (node (node (lf 110512261177481) (lf 103916399665309) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 10268885128) (lf 13758931077) (lf 131407143362735) (lf 1925283)) (node (lf 774711505958748292) (lf 16040730831) (lf 141304359002361) (lf 14362001475)) (node (lf 16040452263) (lf 15101305051) (lf 3359063) (lf 139654620758136)))) (node (node (node (lf 1597573) (lf 97318390276241) (lf 69825364418639) (lf 3441009)) (node (lf 7674638247921714299016) (lf 69823216705591) (lf 66528037642281) (lf 126454307012636)) (node (lf 120958896808090) (lf 1646665) (lf 2056371) (lf 131952670539816)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 9482770506747171700960) (lf 15772221512))) (node (node (lf 13355786375) (lf 1482805) (lf 140202699579551) (lf 83572547584016)) (node (lf 47832447000599) (lf 140200551833775) (lf 1117020816129196200) (lf 123155906297886)) (node (lf 4362330129) (lf 12175328519692063703106) (lf 2040040) (lf 139650057355316)) (node (lf 1044931881915941000) (lf 8855446076609772716176) (lf 3383707) (lf 15772418144))) (node (node (lf 110510650499207) (lf 855784546461073558) (lf 59930162274341) (lf 138548129792016)) (node (lf 118208171532423) (lf 565315) (lf 139104127393965) (lf 1335363)) (node (lf 1368227) (lf 14027432077) (lf 2089087) (lf 117660629778496)) (node (lf 12684992653) (lf 1540282755446259734) (lf 3522881) (lf 139653412798566))) (node (node (lf 86321394720901) (lf 106115557138589) (lf 66527500755045) (lf 15771828248)) (node (lf 1253512) (lf 47833655336967) (lf 1974385) (lf 16644333688)) (node (lf 56628003282983) (lf 13893165199) (lf 141304358969585) (lf 819267)) (node (lf 8781505959783715618958) (lf 14832853149) (lf 3539287) (lf 8781505959783715618958)))) (node (node (node (lf 1335443) (lf 132503030833297) (lf 123710025195679) (lf 3252619)) (node (lf 10403111059) (lf 106115691405471) (lf 132506789404873) (lf 136349911810076)) (node (lf 122606218076311) (lf 12101532530700077023240) (lf 137454121795762) (lf 100067638165556)) (node (lf 10920940892388331929636) (lf 132505178579145) (lf 3162371) (lf 139651399532616))) (node (node (lf 11208417415) (lf 103366241173668) (lf 9371954918371161129118) (lf 92368640737296)) (node (lf 100615582834835) (lf 9371810785588751483038) (lf 1941739) (lf 131951999451166)) (node (lf 6509797401) (lf 1695939) (lf 16980598971) (lf 109963377180726)) (node (lf 1925293) (lf 14698602707) (lf 3309863) (lf 139653010145376))) (node (node (lf 84122371432581) (lf 9224227824150620029082) (lf 1612349146718330950) (lf 10200834072)) (node (lf 7895918115861830975622) (lf 1728707) (lf 140203907735783) (lf 14362632278)) (node (lf 29140078370853) (lf 15906611405) (lf 1720444884026638398) (lf 12885778496)) (node (lf 3288719399) (lf 122060220711062) (lf 3424585) (lf 16644923512))) (node (node (lf 112711552868493) (lf 139101174472861) (lf 62129454243913) (lf 139648178307096)) (node (lf 120409073885339) (lf 113812943986823) (lf 13577312605488510992432) (lf 17046986878)) (node (lf 88859811084653856798556166) (lf 8781650092566125265038) (lf 141304358904001) (lf 16107044931)) (node (lf 62125695672361) (lf 15101304989) (lf 3473761) (lf 62125695672361)))) (node (node (node (lf 11074084997) (lf 132504104607889) (lf 140202833862863) (lf 3506553)) (node (lf 29138736029715) (lf 140200686117047) (lf 128108608430249) (lf 10940039198)) (node (lf 999903581552459926) (lf 110514274869385) (lf 1024101) (lf 109963242962996)) (node (lf 92919941079177) (lf 132505178579089) (lf 3252619) (lf 15772336214))) (node (node (lf 1122313) (lf 170428463505430) (lf 141302345474257) (lf 109960827043856)) (node (lf 118208171548823) (lf 141300197728433) (lf 1941613) (lf 11275624488)) (node (lf 4362280977) (lf 1925339) (lf 141304224768189) (lf 126456051843126)) (node (lf 7315234853) (lf 1802450) (lf 3244331) (lf 16107044964))) (node (node (lf 110511187370117) (lf 68723839311901) (lf 131407143297191) (lf 105563317338136)) (node (lf 1677910037) (lf 55530236715013) (lf 140203907735727) (lf 1335396)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 1153061709118554302) (lf 138551351017536)) (node (lf 11879702671) (lf 14967070875) (lf 3195211) (lf 136355548954736))) (node (node (lf 96217938927759) (lf 139100905906333) (lf 57731273269289) (lf 98966515908636)) (node (lf 981886983818403986) (lf 127008023109831) (lf 141303419314353) (lf 11274838056)) (node (lf 127005338443943) (lf 62128917192777) (lf 141304224751809) (lf 16912449603)) (node (lf 62126769446929) (lf 14832738461) (lf 3506533) (lf 62126769446929))))) (node (node (node (node (lf 1106053) (lf 132504104607919) (lf 53332690001951) (lf 3539303)) (node (lf 114910844559501) (lf 69823350956087) (lf 66527500738601) (lf 117658213859356)) (node (lf 121508719730829) (lf 8486430125394151096454) (lf 9445818463007429755056) (lf 11275108392)) (node (lf 127005875364007) (lf 123709085573321) (lf 141303956250817) (lf 123158724870216))) (node (node (lf 1105927) (lf 12550856883) (lf 140202699612319) (lf 3441023)) (node (lf 30238650343447) (lf 140200551866551) (lf 1117024664621465800) (lf 13087522846)) (node (lf 6509813789) (lf 1044945627757707400) (lf 17181909224) (lf 131953475846196)) (node (lf 1044931881915957412) (lf 8855446076609906966728) (lf 3482023) (lf 15033204832))) (node (node (lf 40134926082057) (lf 104465887019158) (lf 140752589668560) (lf 15771762704)) (node (lf 118208171532435) (lf 140750441922736) (lf 139104396091597) (lf 12885426211)) (node (lf 303139) (lf 14027432133) (lf 1153060609606779068) (lf 12885450816)) (node (lf 12684992677) (lf 188022797295686) (lf 3506487) (lf 131956831289446))) (node (node (lf 110512261243017) (lf 139100906021045) (lf 1071983720075411622) (lf 123155503644696)) (node (lf 1253526) (lf 918844288368394372) (lf 9372026984762366017710) (lf 16107044899)) (node (lf 810742502000967812) (lf 14027448463) (lf 141304359002353) (lf 14362894422)) (node (lf 12819226767) (lf 139103322218715) (lf 3424599) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 69825364418591) (lf 3457393)) (node (lf 936845489248256140) (lf 69823216672815) (lf 62129453998121) (lf 10469859356)) (node (lf 990895282651873420) (lf 12101532530700077023300) (lf 1859795) (lf 136350717116456)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 9482770506746634698944) (lf 131954818023496))) (node (node (lf 10134610055) (lf 103366241173668) (lf 140202699514015) (lf 85771570872336)) (node (lf 47832446984211) (lf 140200551833759) (lf 1117024664621220008) (lf 10604019742)) (node (lf 6510092319) (lf 1695949) (lf 17181909224) (lf 105565330604086)) (node (lf 10994736881380318609442) (lf 1761491) (lf 3375385) (lf 131956428636256))) (node (node (lf 92919001325703) (lf 12819341499) (lf 13134568226422339960868) (lf 139647641436176)) (node (lf 118209782210711) (lf 581699) (lf 1080994218401956012) (lf 1597603)) (node (lf 1466531) (lf 14832738501) (lf 210015244632158) (lf 123158187999296)) (node (lf 15906349229) (lf 122060220809414) (lf 3547567) (lf 16107044971))) (node (node (lf 95117487743109) (lf 139101174472885) (lf 57731273498697) (lf 131951596797976)) (node (lf 87421711769747) (lf 56630687883271) (lf 62129856913457) (lf 16912449571)) (node (lf 56628540153895) (lf 16040845519) (lf 141304358969569) (lf 1597540)) (node (lf 1450033) (lf 139103053766813) (lf 3318163) (lf 1450033)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 123710025162959) (lf 3375481)) (node (lf 12013723795) (lf 140200686117051) (lf 132506789404841) (lf 138548935098396)) (node (lf 122606218076303) (lf 12101532530700077006856) (lf 1024121) (lf 105565196386356)) (node (lf 10920940888539839889416) (lf 114912724066449) (lf 3187075) (lf 123159664394326))) (node (node (lf 13355901063) (lf 12617949348) (lf 9371954918370892693662) (lf 98965710602256)) (node (lf 118207768879251) (lf 1581121) (lf 1958123) (lf 136350046027806)) (node (lf 4362313745) (lf 1794255) (lf 17114816731) (lf 117659958689846)) (node (lf 1532079) (lf 14430134419) (lf 3375401) (lf 15435874404))) (node (node (lf 92918464454789) (lf 1548349) (lf 1612349146718330918) (lf 10939990040)) (node (lf 7896026202252887867526) (lf 1859779) (lf 132507192058063) (lf 15033172003)) (node (lf 55528357437477) (lf 15906480269) (lf 1720444884026638398) (lf 15772155968)) (node (lf 7449468967) (lf 999917328870719638) (lf 3457353) (lf 16912449643))) (node (node (lf 918828891648401540) (lf 103915996946589) (lf 62129454243881) (lf 86871887822876)) (node (lf 102815008776339) (lf 127008023060679) (lf 13577312605488242360368) (lf 98967321215016)) (node (lf 88859811120685952352403462) (lf 1712209) (lf 141304358772929) (lf 16107724912)) (node (lf 35737416572945) (lf 123709890863261) (lf 3490145) (lf 35737416572945)))) (node (node (node (lf 13221568645) (lf 8855301943827497320616) (lf 123710025097375) (lf 3539321)) (node (lf 29139004497941) (lf 106115691307167) (lf 136905372803273) (lf 98966650126366)) (node (lf 999903581552459918) (lf 128107132035269) (lf 1024053) (lf 117659824472116)) (node (lf 128104447402121) (lf 132506252353737) (lf 3293443) (lf 131955757547606))) (node (node (lf 40133852209157) (lf 170427993604118) (lf 1153045214564942032) (lf 117657408552976)) (node (lf 100615582834823) (lf 106115624304816) (lf 68727060930661) (lf 12080021539)) (node (lf 6509764625) (lf 1053962173398220994) (lf 141304224522429) (lf 131953610063926)) (node (lf 11879686309) (lf 1720516) (lf 3309867) (lf 16643981412))) (node (node (lf 110512261111941) (lf 106115557187765) (lf 1071984270166999238) (lf 10201096216)) (node (lf 1677893641) (lf 11953940561512599404548) (lf 132507191861423) (lf 15435874339)) (node (lf 99517413531813) (lf 7449747535) (lf 1153061709118423230) (lf 139650862661696)) (node (lf 16040468655) (lf 16846119067) (lf 3293515) (lf 138554572243056))) (node (node (lf 113810124972175) (lf 9298023808194401632412) (lf 66528037642341) (lf 100066027552796)) (node (lf 981886983952621714) (lf 118211393151111) (lf 9445818464107210014928) (lf 13087604776)) (node (lf 100616656707719) (lf 53331750363153) (lf 141304224686305) (lf 16913031292)) (node (lf 106114751783081) (lf 16980353181) (lf 3359079) (lf 106114751783081))))) (node (node (node (node (lf 1204357) (lf 132503030849681) (lf 69825498701855) (lf 3309933)) (node (lf 792713258540826760) (lf 69823350956079) (lf 57731139051561) (lf 123155772080156)) (node (lf 103364630364300) (lf 8486466154191170060422) (lf 2056419) (lf 126455112319016)) (node (lf 127005338427527) (lf 132505178595529) (lf 141303956119745) (lf 13422592072))) (node (node (lf 10134560903) (lf 12282388627) (lf 140202699579599) (lf 3473791)) (node (lf 47830836387863) (lf 140200551866527) (lf 1117024664621465768) (lf 109961766567966)) (node (lf 4362330137) (lf 1044949476249747592) (lf 17181909224) (lf 136351522422836)) (node (lf 1044928033423917192) (lf 8855378520966094717072) (lf 3514795) (lf 126458870415456))) (node (node (lf 84122371432583) (lf 100617260679318) (lf 140752589652176) (lf 131951059927056)) (node (lf 118209782145171) (lf 140750441906352) (lf 139104396091565) (lf 12886237248)) (node (lf 319523) (lf 14832771277) (lf 1139548160517701820) (lf 13087801408)) (node (lf 11611185293) (lf 188022797295638) (lf 3522871) (lf 136354877866086))) (node (node (lf 7379454313395251101828) (lf 139100906021021) (lf 1908841) (lf 10201366552)) (node (lf 10268885128) (lf 1630279) (lf 8855513644349823500462) (lf 16107462768)) (node (lf 1368103) (lf 14966972615) (lf 141304359002337) (lf 15033172035)) (node (lf 16040583343) (lf 123709890977949) (lf 3473751) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 123710025195735) (lf 3482023)) (node (lf 936845489248256136) (lf 69823216672799) (lf 66527500509225) (lf 15771861020)) (node (lf 120958896808076) (lf 12101424440460528091144) (lf 1859763) (lf 138549740404776)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 9482770504547611443392) (lf 136352864600136))) (node (node (lf 11208351879) (lf 12617949362) (lf 8265145767599913156766) (lf 86871082516496)) (node (lf 47832447049751) (lf 140200551768223) (lf 893035) (lf 126454441230366)) (node (lf 1946361873) (lf 1679555) (lf 17114833147) (lf 12214362166)) (node (lf 1433773) (lf 1794259) (lf 3178789) (lf 136354475212896))) (node (node (lf 110511187370119) (lf 12685107355) (lf 1892455) (lf 85772107743256)) (node (lf 118209782145159) (lf 1614019) (lf 1957999) (lf 13423108168)) (node (lf 1859747) (lf 15906480325) (lf 210015244632126) (lf 12885721152)) (node (lf 15906218125) (lf 122060220809366) (lf 3178821) (lf 16108052592))) (node (node (lf 95118293082253) (lf 106115557073053) (lf 57731273498665) (lf 136349643374616)) (node (lf 102815008792731) (lf 118211393167559) (lf 62129856716849) (lf 16912769148)) (node (lf 56627600613383) (lf 14966972559) (lf 141304358969537) (lf 15435874371)) (node (lf 62125695688745) (lf 15101305037) (lf 3375457) (lf 62125695688745)))) (node (node (node (lf 873787397950718084) (lf 132504104607913) (lf 140202833862871) (lf 3449251)) (node (lf 14161207443) (lf 106115691372719) (lf 136904835915977) (lf 139648446742556)) (node (lf 105014031999119) (lf 114912455614661) (lf 991333) (lf 12080144436)) (node (lf 10920940892388331929608) (lf 132506252353741) (lf 3195139) (lf 14362116182))) (node (node (lf 13356032135) (lf 1499191) (lf 1843297) (lf 105562780467216)) (node (lf 87421443301511) (lf 4362592305) (lf 1925347) (lf 138549069316126)) (node (lf 6509797393) (lf 1925327) (lf 17114816699) (lf 123157516910646)) (node (lf 1925295) (lf 14832787653) (lf 3457321) (lf 876644))) (node (node (lf 110510650499205) (lf 35738222026805) (lf 1612345848116068390) (lf 98966247473176)) (node (lf 7896026205551422750854) (lf 1613893) (lf 132507192058031) (lf 15033720928)) (node (lf 29139809902597) (lf 1695823) (lf 141304358756543) (lf 131954281152576)) (node (lf 11879702695) (lf 14967087323) (lf 3490121) (lf 16913358972))) (node (node (lf 918828892453707908) (lf 139100905971885) (lf 66527500755017) (lf 10940022812)) (node (lf 837756402579759250) (lf 118210990497927) (lf 13577312604388730732592) (lf 100066832859176)) (node (lf 100617059377319) (lf 62127843434569) (lf 141304224751857) (lf 16643981379)) (node (lf 62126769446953) (lf 139103322218653) (lf 3514795) (lf 62126769446953)))) (node (node (node (lf 11074117765) (lf 12282405043) (lf 140202833862815) (lf 3219847)) (node (lf 29138736029701) (lf 140200686117039) (lf 136905372803241) (lf 100066161770526)) (node (lf 999903581552427150) (lf 128106595131529) (lf 827445) (lf 123157382692916)) (node (lf 97318121808009) (lf 123709085524113) (lf 3326211) (lf 136353804124246))) (node (node (lf 40134925950981) (lf 1396149973036613654) (lf 123709958095056) (lf 123154966773776)) (node (lf 118207768879239) (lf 1153027620231151792) (lf 62129722662989) (lf 12080930868)) (node (lf 6510092313) (lf 5436448837) (lf 139104127525053) (lf 136351656640566)) (node (lf 12685025453) (lf 14765670596) (lf 3359031) (lf 16912449636))) (node (node (lf 92919001391241) (lf 106115557187741) (lf 1071984270166999206) (lf 13087473688)) (node (lf 1261021641035644936) (lf 13758963909) (lf 140203773452495) (lf 15436374118)) (node (lf 99517145063557) (lf 14027448519) (lf 1153061708313116862) (lf 13422362691)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 3342667) (lf 139654083887216))) (node (node (lf 113811198713999) (lf 1564735) (lf 62129454227529) (lf 105563585773596)) (node (lf 1286173) (lf 127007486173319) (lf 9445818464107210014896) (lf 109962437656616)) (node (lf 127005875314855) (lf 62127843385361) (lf 141304224686273) (lf 17046683715)) (node (lf 97318524493969) (lf 9298167940976811278492) (lf 3424615) (lf 97318524493969))))) (node (node (node (node (lf 1335429) (lf 106114751766697) (lf 69825364451415) (lf 3375473)) (node (lf 936828446616682632) (lf 69823350956063) (lf 66528037642313) (lf 10469802012)) (node (lf 120956816408716) (lf 8486466157489704943750) (lf 2056403) (lf 15771959336)) (node (lf 127005875298439) (lf 114912858284177) (lf 141303419248833) (lf 126457259802696))) (node (node (lf 11208302727) (lf 12550824083) (lf 122609976598687) (lf 3539327)) (node (lf 47830433718279) (lf 105015642808479) (lf 1080992019110232232) (lf 117658348077086)) (node (lf 6509813785) (lf 1044949476249731208) (lf 2097401) (lf 138550545711156)) (node (lf 1044931881915957384) (lf 8855446076609906933904) (lf 3547567) (lf 15033262176))) (node (node (lf 92918464454791) (lf 104465886920854) (lf 1053968771877191842) (lf 136349106503696)) (node (lf 100615985488007) (lf 1597507) (lf 132507057627309) (lf 1597475)) (node (lf 1351843) (lf 15906513101) (lf 1153060608667254972) (lf 109964048269376)) (node (lf 15906218149) (lf 188022327394326) (lf 3375425) (lf 138553901154406))) (node (node (lf 7379454317793297612932) (lf 106115557138605) (lf 62129454243941) (lf 126454038577176)) (node (lf 10268885128) (lf 56630687899719) (lf 9372026984762365821102) (lf 16643981347)) (node (lf 30239724216359) (lf 16040714439) (lf 141304359002305) (lf 15033983072)) (node (lf 16040452239) (lf 16980353243) (lf 3490135) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 132504104607917) (lf 140202833862875) (lf 3539313)) (node (lf 936845489248239752) (lf 106115691405495) (lf 136905372803303) (lf 131951865233436)) (node (lf 1302559) (lf 12101532526851584983048) (lf 1728691) (lf 139649252048936)) (node (lf 1384489) (lf 123709085556937) (lf 9482761497348356702400) (lf 138551887888456))) (node (node (lf 13355835527) (lf 12148162724) (lf 9371954918371161194654) (lf 10939924496)) (node (lf 87421443301523) (lf 7084410014100092207262) (lf 909419) (lf 15771877406)) (node (lf 4362313753) (lf 1794253) (lf 16980599003) (lf 13087719478)) (node (lf 1532077) (lf 1728659) (lf 3211559) (lf 138553498501216))) (node (node (lf 110512261111943) (lf 12819325083) (lf 61029808136231) (lf 86871619387416)) (node (lf 6715326495144419672198) (lf 1630403) (lf 69826572574823) (lf 14362001443)) (node (lf 1351717) (lf 13758931085) (lf 210015244501054) (lf 126456722931776)) (node (lf 1433647) (lf 118211594469526) (lf 3375433) (lf 16643981419))) (node (node (lf 112710479126669) (lf 139101174472877) (lf 66528037642343) (lf 138548666662936)) (node (lf 120407194837147) (lf 127007486189767) (lf 13577312605488510992464) (lf 17046683683)) (node (lf 88858040197222780681601030) (lf 16040714383) (lf 141304358904033) (lf 1925187)) (node (lf 35737416605737) (lf 16980386013) (lf 3440993) (lf 35737416605737)))) (node (node (node (lf 9463472261) (lf 132503030800529) (lf 123710025162911) (lf 3473785)) (node (lf 945853788618670227) (lf 106115691372703) (lf 136904835915945) (lf 10603487262)) (node (lf 999886538786652302) (lf 128106595147973) (lf 991285) (lf 13087703092)) (node (lf 10920940892388331913224) (lf 123709085556881) (lf 3227907) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 170428463505446) (lf 1585320401457348688) (lf 13087408144)) (node (lf 100615985504407) (lf 1441187619047702576) (lf 2056427) (lf 139648580960286)) (node (lf 6510092317) (lf 1794243) (lf 2072701) (lf 12214632502)) (node (lf 1053944579064430754) (lf 14765670596) (lf 3522857) (lf 1925220))) (node (node (lf 92919001325701) (lf 35738221977645) (lf 128108608413863) (lf 100065759117336)) (node (lf 1253401) (lf 55530505183301) (lf 140203907735759) (lf 819235)) (node (lf 55528894308389) (lf 5436465223) (lf 1153061709118554334) (lf 136352327729216)) (node (lf 12819243183) (lf 14832853147) (lf 3539273) (lf 17047576702))) (node (node (lf 87420906365063) (lf 139100905971869) (lf 66527500754985) (lf 92369446043676)) (node (lf 981886983952629915) (lf 127007083520135) (lf 141303419347121) (lf 105564391079976)) (node (lf 96218610196615) (lf 62127843418185) (lf 141304224751841) (lf 16644595832)) (node (lf 62125695639569) (lf 16980353229) (lf 3375461) (lf 62125695639569)))) (node (node (node (lf 13221601413) (lf 12550840499) (lf 140202699612375) (lf 3359103)) (node (lf 1237015) (lf 140200686117023) (lf 132506789159081) (lf 105563719991326)) (node (lf 8191210140077751713934) (lf 1044949476249747652) (lf 2039929) (lf 12080414772)) (node (lf 128104447385737) (lf 132505178546321) (lf 3350935) (lf 138552827412566))) (node (node (lf 22541666230281) (lf 105015642742935) (lf 140752589668572) (lf 9664495632)) (node (lf 118209782161559) (lf 140750441922748) (lf 62129722662957) (lf 12214255651)) (node (lf 6510092305) (lf 7315529805) (lf 1153060609606910172) (lf 138550679928886)) (node (lf 11879686285) (lf 1802436) (lf 3424567) (lf 17046683748))) (node (node (lf 110511187435657) (lf 139101174472891) (lf 1044962122311188646) (lf 109961363914776)) (node (lf 10268885128) (lf 13490495621) (lf 140203773452463) (lf 1925155)) (node (lf 99517413499013) (lf 14966989007) (lf 1148555359906676926) (lf 13423370312)) (node (lf 11745419407) (lf 1810525) (lf 3211601) (lf 138555109113976))) (node (node (lf 113811198828687) (lf 69823350956091) (lf 62129454227497) (lf 13087506460)) (node (lf 121506572230797) (lf 127008023044231) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 127004935774343) (lf 62128917192721) (lf 141304224555201) (lf 17047249022)) (node (lf 132503030849705) (lf 1826911) (lf 3457383) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ca3f2c2e70785 0x90a3f3c15f04e6 0x57411947e9843a 0x1fb6146854e8fd7) (w 0xa4e149829d036d 0x8b2039c34f00e5 0x10941e5429d84d2 0x1fc631085e08fdf)) (q (w 0x17fc22a47f38b9e 0x16f22d1c5e50b46 0x10143f647f58c42 0xa2c0b382368fef) (w 0x16b42dc81590356 0x16442cb85930b32 0x143422e41598002 0xa2e267854c82cf))) (q (q (w 0xd34118815b0995 0x141c2ab45ad8a1e 0x1fee1d683b88ff3 0x41c086824d01f5) (w 0x1684311854e8ffb 0x141c1dc45a18bc6 0x14fa400c53f0fff 0x2e41e648038a5a)) (q (w 0x201e310861e900b 0x202605780b50029 0xeea405c5a10789 0x1584401480d85be) (w 0x15e42bb874a901f 0x1ebc2c287589023 0xa6c0db48139022 0x159c2a142918522)))) (q (q (q (w 0x15843ac48158a5a 0x15e43ad48178ada 0x150a40bc8170fc6 0x9ac40a48198a5a) (w 0x187c31085ec9037 0x207e24a8528903b 0x159429682750a85 0x208e15681b69043)) (q (w 0x13ca412c5610a45 0x159c3ab482788de 0x20a640b87df0fc2 0x20ae2ff860d0bc9) (w 0x117a416c2ab0485 0x17d42f9482f82fa 0x20c620b83cc8be7 0x1502419c2dd076d))) (q (q (w 0xa0c2a748358a5a 0x20e631085c6906f 0x1e8a41dc5651031 0x126c295483d88d2) (w 0x210610381b6907f 0x1112421c2dd077d 0x188430348458736 0x21262508528908f)) (q (w 0x212e25984d9036d 0x8b2426c17b0489 0x85415e484f8442 0x214e17a801490a3) (w 0x150a42ac15b0465 0xeac1dc485784d6 0x216e13b854290b3 0x201242ec531036d))))) (q (q (q (q (w 0xfec1dc48058852 0xc8c1a1832490bf 0x21860dd81b68647 0x1dde37487770029) (w 0xefa431c2f5079d 0x1992432c2dd07f2 0x8b2433c66b08f6 0x5d4123486984ee)) (q (w 0x21a610e886890d7 0x187a151c2a3036d 0xb3c42948399072 0x51c0a481a490a7) (w 0x21be31085fa90db 0x6aa438c50f0489 0xfbc41d45bb8b76 0x187e423861e90e7))) (q (q (w 0x211e24c817f034d 0xf1243ac3f510b5 0x522f0c5a90bc2 0x2cc351c6990d46) (w 0x1a9a43bc0b9017a 0x21dc36887631012 0x127c10a81a69013 0x21e628c878490ef)) (q (w 0x16f411d487b8f1e 0x14743c245a98b52 0x1e5243ec7190b7b 0x220638d887f8a3a) (w 0x1992441c3ab0799 0x221e33788858a32 0x8da444c51b0cdd 0x1474332488b8506)))) (q (q (q (w 0x193a447c655111b 0x179c1e148918256 0x100411b85c30b4a 0x18542f145a58506) (w 0x224e1e185e38c46 0x155a2e8c6150ba1 0x18542df48958a5a 0x153c11b85bf8c46)) (q (w 0x16e43088596912f 0x9d40db46118002 0x226e116889984c6 0xf0a44ec21d045d) (w 0x1bc043489f8802 0x99413c81b69143 0x207640e854e84f3 0x6da2cec59f0b39))) (q (q (w 0x8bc11682a10386 0x14422cfc21d0fd2 0x17d42f348a38446 0x1952452c5c30bcf) (w 0x131c19d48a78fd2 0xb3c28084fd06ba 0x13f629a81b6898f 0x1752452c8a50475)) (q (w 0x9b414845d58bea 0x22fac2c50586 0x8aa2cbc5990b2e 0x169c2db4599843a) (w 0x17162d385c48b6f 0xc42454c179036d 0x22ae02183790916 0xc2a308c6110355)))))) (q (q (q (q (q (w 0x16e40d548ad86f2 0x16e6021830e8357 0x6da457c4850f71 0x9840db48b184b6) (w 0x183430548b384e6 0x1ef42b087be8c17 0x15842b487da916b 0x1f8c2ba87dc916f)) (q (w 0x3bc1ee48b7916e 0x22ee29984231173 0x172427a85a70c1d 0x19e00c80668b4f) (w 0x174a307c1c30459 0x4c433e45d38c1a 0x164400048bd827a 0x18342da45918b26))) (q (q (w 0x16d645283c68b27 0x18ea25bc4b709f9 0x14b42ac44fd807e 0x22fe28e874c914b) (w 0x115c29448c18e26 0xd2c1f3833a9187 0xc041d583bb0772 0x146438148c5859e)) (q (w 0x2326155855e918f 0x22a465c0eb0211 0x14743de48cd80da 0xebc1128510919f) (w 0x234e075809691a3 0x1c7a46ac2a50abd 0x18842e748d78a32 0x236602880868c43)))) (q (q (q (w 0x217a46dc05d0119 0x3bc08448dd875e 0x23860ef808491bf 0x3a246ac53511a9) (w 0x99c45848e380c6 0x23960e1827a9163 0x1f8a10bc21711b5 0xeac1dd48db8a36)) (q (w 0x102c143854e91cf 0x4400680d091d3 0xafc10088b091d7 0x1e404648ed8586) (w 0x23c6267854a91df 0x188a30fc61f09e5 0x161429348f38c2a 0x123c2c0852491eb))) (q (q (w 0x6b40d782b091ef 0x1400180d091f3 0x23f6036810c91f7 0x9ea47fc4df036d) (w 0x104c1e549018496 0x241610e822c9207 0x18e2483c3ab079d 0x6da484c043007e)) (q (w 0x912136c25d04da 0x1822485c033006a 0x114c2fe84f10c2a 0x9c07346098976) (w 0x18262678608921b 0x243e0748019045d 0x154a3f6c40b0fd9 0x154e2fe86150c46))))) (q (q (q (q (w 0x114a30ac2030585 0xa3420585538aa6 0x24461c784448c47 0xa422fec8f30bf9) (w 0x23ce15f82c5041e 0x110a2ffc60d0bfd 0x104c221460d8712 0x2ec0c549138712)) (q (w 0x904121814903aa 0x245e02c80e8922b 0x115e1e784570489 0x14aa48cc01b0775) (w 0x92c472491b891e 0xb0a472c22f045a 0x99c458829103aa 0xb141068290923b))) (q (q (w 0x1e40f4491f857e 0x22c448e82910402 0x8b248ec91f04ce 0x83c0db49218a12) (w 0xafc162828f052a 0x60e0c182409247 0x942492c28f036d 0x64119492781da)) (q (w 0x24ae07681089253 0x622496c0311219 0x24be0ee823f0062 0x117a430c1d710c1) (w 0x87c43049318052 0x24ce162822d0466 0x22c22cec59d0001 0x120c3dc49358406)))) (q (q (q (w 0x61c12249378912 0xb0c14a88b09273 0x133c311493b858a 0x24f603b808c8c47) (w 0xa8a158c24b0561 0x6cc13d42a38552 0x25060f08240927f 0x250e29682a90ab2)) (q (w 0x8743f481dd0489 0xac63f482b1128b 0x13c2307c60f045d 0x13342af4947899e) (w 0x172c2e4494984fa 0x172e15187e88b93 0x11524a5c01d0219 0x178c1e2494d85ce))) (q (q (w 0x86a2f1c40b11d2 0x167c158494f8376 0xac610e822d128a 0x254631481f70cd5) (w 0x22624a9c2990fd1 0x15624a1c21d1286 0x5841174955896e 0x9c016808492af)) (q (w 0x1ee40fb863e92b3 0x256e14882c283ef 0x17ee2fd8621061d 0x8ba310c0310481) (w 0xee24aec1470296 0x97c0db495f87de 0x2dc071496184de 0x156c26c84b692c7))))))) (q (q (q (q (q (q (w 0x12243c549658aba 0x2dc4164967891a 0x208c4b2482d843a 0x248a411c4d111aa) (w 0xb12491c93b126a 0x150249ac267041e 0x8b449985090962 0x352499c26b057e)) (q (w 0x58206ac21d0442 0x1ca0e2c01d038a 0x5244974073803e 0x7160a381c4925f) (w 0x1392183c2cf060d 0x12cc27144e58966 0xc0e167830289c7 0xc02223c2d3088d))) (q (q (w 0xb341714301859e 0x6260a4818885c7 0x62a0c6c1490319 0xb3c182418b8292) (w 0x139e25984e6860b 0x582265c4b10995 0x51c0b14161828e 0x21860a3886082c7)) (q (w 0x130249dc581107d 0x5140b744c1895a 0x5ce0a2817282df 0xb6a0b8c14502e1) (w 0x13c42342db8592 0x2536235894c908f 0x18220d8c1b1098d 0x12c42d644c788ce)))) (q (q (q (w 0x167e4a2859e8b5b 0x20a1c14302b1 0x165400041598b36 0x16562ec83288003) (w 0xca22cdc5db0651 0x187400043298bba 0x165630e85948003 0x166a0acc5eb02b1)) (q (w 0xcc400a459b8bd6 0xb4616880148663 0x52166c2cd0029 0xb1c00a45d98d8e) (w 0xb3e1678014858f 0x52169c2d30029 0xcdc00a432d865a 0x176e37d8014866f))) (q (q (w 0x522eec76b0029 0x1d1400a45eb8ebe 0x18763bd80148c13 0x52363c77f0029) (w 0x1d8c00a46fb8ee6 0x1cbe39780148e8b 0x5232ec65d0029 0x1c5c00a475f8ece)) (q (w 0x18de31b80148e2f 0xcea00ac67f0029 0x1b2c19d40138026 0x26004833a8cff) (w 0x19fa007c00f0675 0x534223433b8dc2 0x17660a085d8888f 0xb4a163c6c9058d))))) (q (q (q (q (w 0x1ae42ed42d3829a 0x177636c85dc8bb7 0x18222f5c6cd0bd5 0x1bb430e46098d8a) (w 0x19fe37886c68c3b 0x1d12363c6e50df5 0x1b0439746cb8da2 0x1976329865c8d83)) (q (w 0x1c5a370c6d50ebd 0x18bc31b46fb8d7a 0x5633a80148c5f 0x18de007800905a1) (w 0x1c5e1d787f909ae 0x130c38b84190c6d 0x20041d783ad0962 0xb42258c3ef0772))) (q (q (w 0xee41df83af05be 0x120c3c2463787de 0x640b04717891a 0x1dda397c22f0c1e) (w 0x1f44004800f0026 0x2ec05882cc8e8b 0x1d8e2e282388ebf 0xa343f687678c4e)) (q (w 0x3a3b9c0ad0ed7 0x150a3bdc40f0832 0x1fb6265877f8396 0xefc3fcc34d0a0e) (w 0xfbc4b4c8010772 0x6940dd816292d7 0x58e0bf8499108e 0x14d4307827b0459)))) (q (q (q (w 0xa8c12145358a12 0x156c0f282ae908f 0x1c824b6c52d112a 0x8ba4b7c723099e) (w 0x25ce10e897182ba 0x25d623d84870f09 0x25de234847b0f85 0x1ef23f6c7ed0a7d)) (q (w 0xb324bcc5130a2a 0xefc1dc897b875e 0x25fe28b871e92fb 0xd343f649818a2a) (w 0x120438f4983876e 0x83449249858e32 0x249616282bf0402 0x4324c3c9590489))) (q (q (w 0xc4a4c4c233038a 0x71c265498b86f2 0x21724c7c351131b 0x7062a385430382) (w 0x5a60b4816d0c21 0x150a308c52d0ab5 0x87c116485d9242 0x83410081b69243)) (q (w 0x26460b58452841b 0x14242a24993899e 0x1b403782310996 0x15324cac10d038a) (w 0x87c49344ed89da 0x12b425784f0924f 0xecc0618096932f 0x266e07582211333)))))) (q (q (q (q (q (w 0x13062cd86050981 0x181606582970485 0x11fc3dd499d843a 0x107c3a2499f8912) (w 0x268e29885429343 0xef44ca81cd00e5 0x26961fd8545021a 0xfec08681c50461)) (q (w 0x1a1c1fd8994934f 0x4c409d85150c7e 0x26924cac18f09d2 0x217a4d2c9a70a12) (w 0x14543df49a78756 0x26ae28a87369353 0x1d324d6c2f30795 0x8417149af8a2a))) (q (q (w 0x26ce0b584549363 0x1e524dac5150ed1 0x269434849b78a2a 0xd442a149a58262) (w 0x26ee17687ee9373 0x150c1a883e70e89 0x20ca4dec52d106a 0xf9c1dc483387ee)) (q (w 0x13a41d589a4937f 0x10843a249a5831e 0x270e1e689c1884e 0x26564ca89a50f39) (w 0x18224d2c4cf08a1 0x2716004800f0026 0x265413582771179 0x24007867e932b)))) (q (q (q (w 0x15404749c78fae 0x12449e405580d2 0x24f614f82c08093 0x272603b806d0109) (w 0x1d024e5c0cb0d3d 0x28c11c49cd920a 0x27461358904939f 0xb8a4e9c8070a9d)) (q (w 0x4341de834f003e 0x218e0648862869f 0x25e24eac42707a1 0x1243bb49d7932a) (w 0xfa43a2404980aa 0x276628c87ba80ab 0x26544eb89db8fbe 0x275e2b38834932b))) (q (q (w 0x24f24eec9a71179 0x158c44a493d8ae2 0x2786155861093bf 0xa6415e826712c9) (w 0x10a43ad49e38ae2 0x9a434949e58d3e 0x9ac2cc49e784d6 0x27ae14c82bc93d3)) (q (w 0x153a4f6c4c50521 0x185c29049ef84fe 0xeac1de49f18b26 0x27d6021831093e7) (w 0xc4a4fbc0210599 0x3c2ee437b86f6 0x25e24fcc0090026 0x14540988687134e))))) (q (q (q (q (w 0x157c268858e93f7 0x175430c49fd8ab6 0x27de0a389f693ff 0xff24e2c7531389) (w 0x2252500c3bb0696 0x131441a4a0389ae 0x1d62503c275140b 0x3fc0454a098a26)) (q (w 0x3c213838d022e 0x22a07fc0c900ee 0x2062505c07b071a 0x4c16748198ac6) (w 0xb044f68502941b 0x27b62b18a068a07 0xa644f1820f12c9 0x3c36549658ae2))) (q (q (w 0x1e663cc80130012 0x157a4f1c9fb136d 0x183c4ab49fb8a0a 0xf3a4abc80d0442) (w 0xf4a507c2f5019a 0x1fd411c4a118756 0x9a41fc834e9427 0x80c1498954942b)) (q (w 0xeda4aac571041e 0xb641874a178a0e 0x286e13489049433 0x1f7a50ec3f70e89) (w 0xe7c2814a1f8a32 0x26b2281c57d0432 0xbb41e549ad8756 0x288e2df87f69443)))) (q (q (q (w 0xeac1a78a1500a9 0x1a4045405584d2 0x3fc03d838d0662 0xd3c02a8a1507d2) (w 0x9a43e886e90756 0x12202ac2191336 0x266c10c8055073e 0x1a443ab86b30c8e)) (q (w 0x4c409e81270276 0x26544f1879d0fb2 0x15624785288093 0xee41dd834b05c5) (w 0x149a198c00501ff 0x135423049958ad2 0x278e00482e289ab 0x1cdc50ac5190e7d))) (q (q (w 0x289e2ba8526944b 0xee41dd834b13c5 0x28ae14182389453 0x14162ab850508b5) (w 0x271a516c5c5046d 0x148a3ebc7d70026 0x109c4e249c78ad2 0x158441a4a2f8842)) (q (w 0x22be24588ae906b 0x22c2518c35d0745 0x247c48e88ed03ca 0x83c10181b691db) (w 0x52c0a3822a841f 0x281e5038292923b 0x149a519c509045d 0xbfc1e74a358b06)))))))) (q (q (q (q (q (q (q (w 0x1ec1ae8086946f 0x27141e580690036 0xd2c1f48a2f05c6 0x18d41d583bb10b2) (w 0x49c09e88bd0d3e 0x23c3154a2f8276 0x9a415c801f0036 0xd2c11982e31462)) (q (w 0xbfc1dd885913ee 0xae61d583310b06 0xff401082690465 0x21641a583d505c6) (w 0x129c15c83cb0776 0x15e42c183ab0a52 0x1240c78435145e 0x18e215cc13b0262))) (q (q (w 0x1b343c486a511da 0x1edc476863e8f13 0x12415c8526945f 0xbb417a8a0c8573) (w 0x283628c86b485eb 0x1b1a518c2050115 0x1b1e3e68013001e 0x22da51cca130b8d)) (q (w 0x1d6245bc7bf0a32 0x1eca51dc74d0a32 0x28fe3e38a3d8a32 0xf2a406c3ab1019) (w 0xbd2520c2ed084e 0x220c1e783d905ba 0x88406180970776 0xb321ecc80d0756)))) (q (q (q (w 0x30c1dd82dd0676 0x20341e583cf0842 0xcea521c3ab1482 0x291600a82cf07d2) (w 0x444cd868d07b1 0x216416e8a4487b3 0x29044068a430776 0x284a1ecc3d90756)) (q (w 0x7840c4468d8506 0x111a4cdc45f08b6 0x6c18f4447896a 0x794272431f864a) (w 0x290e30888951427 0x1efa41ac9b91069 0x14643f149b98a32 0x1d62523c7bf148b))) (q (q (w 0x4f43a6851913ba 0x283650686aa9493 0x28341d5886307b1 0x49c52485270af2) (w 0xae602482b90262 0x1e7a1ecc06f0219 0x200a431c7950a32 0x22a506c4c307ee)) (q (w 0x250c4824a4980f2 0x293615381829497 0x1e52527c8b30459 0x294e15c8a518a32) (w 0x149a52ac5750a49 0x1dc0424a578b16 0x292e2b08a4a94b3 0x296e0e2850f0461))))) (q (q (q (q (w 0x297615c813d0e91 0x149a52fc0a30d4d 0x298e3cf8a618af2 0xae40248a5d14a6) (w 0xae61b084e68093 0x8e21bdc04106f5 0xb8a140c0a30502 0xd5c22844e7869a)) (q (w 0xc2c3ae435b86b6 0x22a529c2cb0592 0x90200bc08d002e 0x107c1e54a5d82ea) (w 0x116c461845c94cb 0x126c2c1852a94cf 0x29a62bb85268a57 0x149a183c369060d))) (q (q (w 0x15ec29f4a6b8ad6 0x29be1f783be94db 0x6c538c50f0775 0x13444aa4a73921e) (w 0x24c6013893092ab 0x9122b6c56d0a4d 0x11ec384490d921a 0x159c4524a758e06)) (q (w 0x29e602880e894ef 0xc0a53dc04d05a1 0xf3c1e68a7d86ca 0x2d40734a7f8766) (w 0x1542022c0451503 0xa4c15f4a83899e 0x840b04a85926a 0x38c01280e8950f)))) (q (q (q (w 0x2a2e00d80e89513 0x582546c2df02c1 0xef2547c22f0c1e 0x121c3844a91875a) (w 0x1e40ea80849527 0x25060f28940952b 0x1fa2546ca8d077d 0x114a310c21d0c42)) (q (w 0xc40c54a978bfa 0x97410685f48063 0x9c41fd881484bb 0x97612e891e9533) (w 0x15742ad8941096d 0x83415d491f8546 0x2a36546822e9537 0x62a54ec7f1078d))) (q (q (w 0x17f42a64a9f83aa 0x2a8e06689069543 0xf1a088c111020d 0x8844fb4aa58152) (w 0xef4553c233045a 0x1da2555c2691553 0xa0c2d04aad8a32 0x1d8c2f44aaf8802)) (q (w 0x2ace26c855c9563 0xefa55ac39b0875 0x145c38a4ab785be 0x2aee1d084409573) (w 0x116a55ec52d0abd 0x2b0626e8abf85de 0x2012561c4d10aad 0x27fc18748058756)))))) (q (q (q (q (q (w 0x135c20c855c958b 0x4c00482c6958f 0xb2c246830e9593 0x9c42a3430f8592) (w 0x2b3616589b29597 0x123418789ff0a41 0x10ac2ae430f8086 0xfec2a249ff89ae)) (q (w 0x184c3f88aa4959f 0x21d6296887495a3 0x2b4e2678aa108a1 0x1da256ac51d0e29) (w 0xf3a56bc7150a3a 0x271a56cc3cd06ca 0xfdc42c49c78936 0x2b762b0861095b7))) (q (q (w 0xeea56fc4950a45 0xee2570c3b90696 0x2ab43bc4a019402 0x2b9617c87ee95c7) (w 0x1142566c4791599 0x17f42284ae7899a 0x2b4e1658ad295d3 0xb2c2678ae911e1)) (q (w 0x2bae2c0852695d3 0x273a576c5850a45 0xa0c1454aef851a 0x2bce28c877895e3) (w 0xf3257ac3ab0795 0x132a57bc3cb0066 0xeac57b4af9869a 0x2b4e2398ad295f7)))) (q (q (q (w 0x2b8a57ec0c907a5 0x284c2ad4aff8aee 0xa0c5694a138aae 0xa0c0b5889695a7) (w 0x2c0e20088369603 0x15a42c1877d0e86 0x2c1e02581a6960b 0xefc287853b0459)) (q (w 0x26d43ba4b098776 0x2c361d588329617 0x148217dc2fb07a5 0xecc04b4b0f8c26) (w 0xee204bc0b30442 0x3c5644b11875e 0x14cc1ee4ac98ede 0xd842ae43dd881e))) (q (q (w 0x141c29f4b1386be 0x2c561a18347076e 0x123c3ae8acd0ed9 0x2a45154acd8936) (w 0x26d42938774962f 0x26d43ba8aff95fe 0x2c661d88af6936b 0x2c6e2c0849d0a45)) (q (w 0x2c5258ec4970a51 0x7d42794b15868a 0x1fce3f98a52963f 0x1be2590c47d0ed1) (w 0x207c3b68ad31092 0x15843be85790e86 0x1cb455687790a4e 0x2c8e141854c95a7))))) (q (q (q (q (w 0x1d9409e80e30cb5 0x1de42bc8743136a 0x8e2592c527155a 0x17145928b27813e) (w 0x1d0c1418a530bae 0x1d943ae83790af2 0x1df43968ad3136a 0x149c55687790ac2)) (q (w 0x231617c88c4964b 0x2b4c3ae8b211649 0x2c8624d852895a7 0x1cba592cad30ee2) (w 0x15d441f4b2980c6 0x2b4c51a8770907f 0x1d8405c88829657 0x1fdc58283ff0d42))) (q (q (w 0x149c2b4877d106e 0x1be456685ff0c4a 0x26d43b2872d093a 0x2cac3a18ad30ee2) (w 0x5ac2d246a18a52 0x11942fd8acc8b4b 0xb2416580430a52 0x196c56987710e5a)) (q (w 0xb26592875d0d42 0xb2437c849d0a51 0xb265858ad30ee2 0xf3a2fdc5150ee9) (w 0xbbc19246a1817a 0x1cb618183ca8df3 0x220a4dac3b10799 0x8941224acd817e)))) (q (q (q (w 0x2c160be81a495a7 0x2432073c04d01cd 0x1584293490d8176 0x2ba2571cae31617) (w 0x2b8c3be840108ca 0x1fcc1e14ae98a52 0x1db424a875d06f2 0x2b8c3be840115d2)) (q (w 0x17ec165852908ca 0x15d4579475d8ed2 0x1dc428a87750a4e 0x1d823aec7690eba) (w 0x1d923aec75d11ce 0xeda3aec75d15fe 0x1594401477187de 0x5f412247f387de))) (q (q (w 0x1da43ae85fa95c7 0x1d7600d80e48bf7 0xb8c16383af15c1 0x11543b68495030e) (w 0x17ec16482cb02ca 0x7ac15b42c788ca 0x183c2e582b08edb 0x1b2428b8715043a)) (q (w 0x1b2615982c90ede 0x2b841b283e71591 0xeac1e683cf0772 0x2ae238acaad0ef2) (w 0x1de4364874313a2 0x2b5a364c2c9155a 0xb1a3b7c2c9043a 0xb2c44f85e50bfe))))))) (q (q (q (q (q (q (w 0x1c543b042c78a52 0x1d942fd875d058e 0x1de4585877d14d2 0xb1e3648775155a) (w 0xb24163876f0489 0x1da444e8ad4858f 0xb1c05d80b113ee 0x2952163c5fb0592)) (q (w 0x155421842cb891e 0x1b2659480e48bf7 0x92238ac4191405 0xc3c32d47618556) (w 0xa9449342c7858e 0xfcc0378106861f 0x1d960fd88408cb7 0x1dbe0bc81ff034d))) (q (q (w 0x5ba420c2770cf9 0x5be228845503a6 0x74e09f812b0c59 0x1482448c13d1121) (w 0x4c32e489f890e 0x249e3348009001e 0x3a127c24f01f1 0x1f0a501c383071e)) (q (w 0x2292243c475090e 0x2a411c4aad8546 0x6da564c7f51573 0x14fc0e58ad58496) (w 0xfec3474ad78a86 0x243634ae98136 0xec453246c78f9a 0x29962bc89328763)))) (q (q (q (w 0x79e0f3836f09c9 0x38a1b7c4010789 0x146436b4af38172 0x201c47446eb8dd6) (w 0x29a409586d291d3 0xa5415386c30d2e 0x8740a086df1136 0x2c448785d88283)) (q (w 0x1b4c361813d0ca2 0x87431085770af2 0x1bac29381410fd2 0x176614a8a5c8283) (w 0x1b5a328c0bf079d 0x226e37386978a2a 0x2942f141418282 0x243e1ff83c4814b))) (q (q (w 0x114a52ec3ef10b1 0x8ba57fc5c10bfe 0x11ec36b4b258a1e 0x222c3fa8b0e9653) (w 0x1bbc5948145161f 0x159437386e30d86 0x1afc2bb857b0afe 0x1a5c37385270282)) (q (w 0x1a5c29386e69653 0x2cae26888a48d2f 0x2cb634b85791135 0x2a5e14584cf152d) (w 0x158444d4b2f828a 0xeac46283ca9663 0x1004367881f15f6 0x1b7c0a2889707fe))))) (q (q (q (q (w 0x2ca436981410d7e 0x16341418b2f0db6 0x2ca40a086bf0dde 0x2cc436184e90d2e) (w 0x1bba367cb2d0d2e 0x158c37386c3161e 0x1b3c37185750afa 0x1a5c0a086bf028a)) (q (w 0x1194294889a8283 0x13520a0c6eb0282 0xebc4ab414582f2 0x22c4149861489ab) (w 0xc0230aca85126a 0x20bc34bc45d06ce 0x5fc17b845e8d7f 0x1b3e11182408d87))) (q (q (w 0x1b4e1a981cd0995 0x1aea36dc5770a45 0xdba0a0c1410a3a 0x1b7e05486bb955e) (w 0x23ba0a0c1410dad 0xd7c22246d783fa 0x1b9e2b18b2a8dc7 0x24f222ac46908a9)) (q (w 0x124c3b746eb8432 0x51624981448ddf 0x264a3b7c3e70ff5 0x119c4d2489b88e6) (w 0x14d62968534918b 0x29fa26ac01109a9 0x14b441a48ef8016 0x12c62b784b0906b)))) (q (q (q (w 0x13020b1c00302c5 0x1b6451744ad895a 0x18562b886148983 0x2a324abc571140d) (w 0xcac1d349938c1e 0xccc21943a78752 0x11b44c843a9885e 0xcc61d78330885f)) (q (w 0x58a219c5611069 0x120c3d94163809e 0x11a4320483588ee 0x56c4f446418c7e) (w 0xfec3ff885a9323 0x26964e5872a90b7 0x1b4e2a386d30219 0x2aea4e5c5651129))) (q (q (w 0x127452a4a078ade 0x29561ce8444945f 0x29fe17380a1078d 0x2a161dd8ae11361) (w 0x64397804b05a1 0x1142546c1470a1e 0x2a406e4abb85ce 0x27e63db89f8961f)) (q (w 0x2ca626282750a8d 0x2cae05e80b30cfd 0xf1a596c5150fc1 0x2cc07143c785ce) (w 0x2cc628c87ae965f 0x1eda599c05701d1 0x25e43ef4b358a32 0x14644bc87ba966f)))))) (q (q (q (q (q (w 0xb341fe83bc9673 0xef2196c32d066e 0x14643ea433785c6 0x101420187a09677) (w 0x1a9c20086b68807 0x12043c544038806 0xcb24bac9750f72 0x157a546c147151a)) (q (w 0x14543e84b3d89be 0x14543d147d18f6e 0x2b420583c4967f 0x2d0e59f87ac9683) (w 0x1eba5a2c1770341 0x2bc3704b478a26 0x238c1714b49816a 0x8b42878ae10776))) (q (q (w 0x2d360cf80e89697 0x2ccc0d38b071519 0x3a2546c26904d6 0x18c198419d833a) (w 0x6760ce81a7151a 0x2d340ce819901d1 0x6da0cccb331696 0xce40258765168a)) (q (w 0x143c1108a01065a 0x9a40cc822f0296 0x2d2c133826b04b6 0x2a2416641999666) (w 0xcb6289879e833b 0xce623184b311fd 0x2252371c6e3087d 0x28e415b48ff8ac2)))) (q (q (q (w 0x72456a4a398506 0x45c083810903c6 0x187c2a841198232 0xa34056823c83c7) (w 0x152e203854a8c3f 0x2a361cb838b0011 0xef256ac56513c1 0x5040b44b078a16)) (q (w 0x16460a0859082d3 0x1672000c1410001 0x5042cb459d8282 0x5660a081588b2f) (w 0x6aa2ddc1410b75 0x16c40b841418282 0x11a439c417182b2 0xf5421841ab8e6e))) (q (q (w 0x2cce1e783650863 0x154e26784670aa5 0x4c004800f0dc1 0x16741944b458f52) (w 0x2d361f786629697 0x2d3e1ea836b124d 0x18425a8c5150cd9 0xd442b38a77169e)) (q (w 0xd4613589d71036 0x193c0918a990c99 0x206c5a68351053e 0x2d36091864e86a3) (w 0x2d3e0d380190345 0x72e0e681cb0219 0x157a0e6c1491151 0xa418048a98546))))) (q (q (q (q (w 0x2d560ab819696a7 0x2a241168aa714e1 0x2bf617f8afc94e3 0x1cb211bc16b046d) (w 0x90257dcafb0756 0x5ac0ca4b578316 0x9040188242832b 0x188410e8b568063)) (q (w 0x16a605485a896af 0x1f525acc51513f1 0xf123eacb3514c2 0x2abc1e440ab8156) (w 0x8745474aaf8802 0x28b6516861a966b 0x1f925adc21d0481 0x5ac44547e58fe2))) (q (q (w 0x1542445c61b0b8a 0x100405482830ece 0x5bc0ac85b096bb 0x2abc227889682df) (w 0x2a41418b5d0802 0xde420084368b63 0x190c02e80e8912f 0x1d4c09e813f0cd2)) (q (w 0x149c2bb87a90faa 0x1c1e3db8b3b0e0e 0x1edc29385751675 0x17c07447cd8f9a) (w 0x2d7609f8643155f 0x2d7e3ea813d0ea5 0x1d4c5af8b5d0cd1 0x24b40c54b5d8faa)))) (q (q (q (w 0x118c4b18188925b 0x6d425980450602 0x1c1c0c784b5066a 0x190c5af866916ba) (w 0x1d4c09586af027e 0x2bcc33440458faa 0x1d4c09586af16be 0x11425341b58faa)) (q (w 0x13a4383818f0a52 0x1160da87cd16ba 0x2cea0dac7e50c0d 0x1edc02287a914d2) (w 0xb9c44988f0808b 0xa2c41c82b68603 0x12ce0178302866b 0x54e0a981ef032d))) (q (q (w 0xebc11280c111a5 0x5b4175845483df 0x11602287d082db 0xe02175c3570785) (w 0x29c2ce403f807e 0x105c44140a18142 0x9fc2dd40a78196 0x1cbc06f427f850a)) (q (w 0xa1640388f081bf 0x2b521abc379086d 0x77c0c54437883a 0x1d84155811d005a) (w 0xca420389ee896b 0x12d620e84b48c87 0x19a6155856f0ab9 0xfd613b83f51311))))))))) (q (q (q (q (q (q (q (q (w 0x5ca357c26b1081 0x5ce0c9819703a2 0x746135857f10b9 0x113e2a6844f0479) (w 0x21d20fcc1f909e9 0x19c4326866f0aca 0x1aa2383c6550cc6 0x265a3a9c735105a)) (q (w 0xd44338476183ea 0x6da1a8c6550cde 0x91414782950292 0x9123d4c0450486) (w 0x5440a147b7843a 0x1dc01b414382ae 0x2ab414c86c4806f 0x5020a8c045114a))) (q (q (w 0x1ec20a0c1f103da 0x52412041ed8afe 0x15943a541f18296 0x7b43ad47cd8ace) (w 0x13442ac41ed8f9a 0x1d4e3a986628f9b 0x6da149c0450525 0x11414841b7808a)) (q (w 0x167e022859e8523 0x9e22fac0450be9 0x1144594279808a 0x1f5602288b08fa3) (w 0x23ca136c04504d9 0x11441147e5808a 0x20e602289229047 0xa8a420c04510c1)))) (q (q (q (w 0x1144ad42a3808a 0x21d6022896090c3 0xac2449c0451131 0x1144a142b1808a) (w 0x172e02285ca9133 0x22423c045108d 0x1144924009808a 0x70602281c09163)) (q (w 0x3a106c0450419 0x114009400f808a 0x1dee022877a8027 0x28a2281c0450a05) (w 0x1144f148b3808a 0x23ce0228a4e91a7 0x83a476c04511d9 0x114525420f808a))) (q (q (w 0x185602286149247 0x2552492c04512ad 0x11417a4943808a 0x247e022891e85eb) (w 0x9724aac0451535 0x11456b425d808a 0x256e0228aac92af 0x280a3b2c0450ec9)) (q (w 0x1145464961808a 0x4660228118932f 0x732454c0451151 0x2bc30e4045808a) (w 0x1c743a987b0839b 0x278e00486fa8ea7 0x1a524f7c0c7048d 0x280e33d8673105a))))) (q (q (q (q (w 0x132a514c1f509e9 0x20642a283530396 0x4c30e4a4b821a 0x9dc2968a4a949f) (w 0x2a3613486949497 0x278e009800f13c5 0x214254dc09f01c5 0x4c2ed4aad924a)) (q (w 0x159c55645db8012 0x2aca556c26b123a 0x2b5e4498ad5855a 0x25b259dc2ad036d) (w 0x212c2af4b5d843e 0x293a425c509043e 0x16ea527c009001e 0x177212ac25504ae))) (q (q (w 0x4e431542578182 0xad615a84f48b77 0x206259ec2ad1679 0x91256bc56315ae) (w 0x2152475c14911d6 0x215615482a30fa2 0x2d7e0ff820b036d 0x1b4076c0ed036d)) (q (w 0x42613c810d0212 0x2d8615382a1036d 0x10b25b1c3510cb1 0x2d9630888a506d6) (w 0x24009800f0029 0x466075811896cf 0x2d12426c21d1099 0x14025b4c4230856)))) (q (q (q (w 0x2b8a5b5c39b093e 0x3c2ed4b6d844a 0x2dbe14781b68bb7 0x20ba5b8c21d15c5) (w 0x1bb25b9cae30a1a 0x27ba4f4c14713d2 0x12c54049ef82f6 0x466057811896eb)) (q (w 0x1b825b7c29516dd 0x4625bbc0c1018e 0x56c5b041198022 0x278a5bcc8930b32) (w 0x2dca5bdc4110836 0x83c1604b738926 0x125c34b845e96fb 0x20ae41583c68d2f))) (q (q (w 0xac25bfc2a912ad 0x1ea610e860f0f52 0x176610e85d90fa9 0x14925a9cb53034d) (w 0x2d43bb4b81892e 0x12dc1874b83815e 0x168c552430f836e 0x14fc1a384408b47)) (q (w 0x14b42b2841d0fda 0x272602389c8970b 0x6da5c3c7d10465 0x8b4119821f02b6) (w 0x1b8401181589713 0x272610489c882b3 0x2e2e1f283f30025 0x2e3633c82710e25)))))) (q (q (q (q (q (w 0x1d124f4c9e90d89 0xf1a5c7c40f0832 0x2d7c5a94ab19562 0x2dcc111816706ce) (w 0x7320b3c17d15c6 0x133423041cd816a 0x2d4e17388c495c7 0x2dce08e81e70abd)) (q (w 0x19fa5a5c2e91695 0xb3a5c8c0b5015e 0x7ac279490b9216 0x10041804b9386e6) (w 0x2e5e1ca8444972b 0x2b8a5ccc0ef020d 0xdfc2794ae385ca 0x169e2d382b69737))) (q (q (w 0x20a42bf84010f59 0x2c125cec5370eae 0xab44524b058932 0xa1c5414b9f89be) (w 0x2e8e0fd81c09743 0x50a5d2c2790a85 0x75c0e0414382aa 0x2e9e177845e82ab)) (q (w 0x116c0b282e50b69 0xdac308445d88ba 0x1a1a1b5c52d0ab2 0x1b6431f86ab04ba) (w 0xb0c12f820c8c23 0x1182106c2971162 0x18436b42c389a6 0xaf4262829080c3)))) (q (q (q (w 0x24dc53a44618a82 0x24de4b386fc8daf 0x1d964368765034d 0x21b253ac4df14ed) (w 0x902436c6cd00c6 0x5f44c88ba996de 0xa4c53a4bab843a 0x8ea53ac87504de)) (q (w 0x26445b74aff95fe 0x2dbe1488b7c9323 0x4c004800f0bd5 0x2e8e5d182c096fb) (w 0x1eca5d6c29703e1 0xb0a5d7c7b908de 0xa940db42c385de 0x123c248878c9763))) (q (q (w 0x134e2698abe9767 0x1a1227dc4db09f5 0xfac2a24abf825e 0x59457143eb8a5e) (w 0xa961528b3a95c7 0x176a59dc2e70b49 0x137c4ad45db8a5e 0xe0c20d843a976b)) (q (w 0x176e2ed87ec976f 0x23c04381d90435 0x2da65b489e083b3 0x8de11b85bf1505) (w 0x1c52161c4910585 0x12243b047158aca 0x124624884d28913 0x652269c46f128d))))) (q (q (q (q (w 0x52c475419588ee 0xc3e3e8830e8ec3 0x2da2475c91d1711 0x25742cf491d886e) (w 0x251e10e8b5c8b3f 0x59a158c95d0561 0xd6417541678926 0xd6628783b885d7)) (q (w 0x2d7613b83fb045a 0x212a235c46b1575 0x15dc56f484b8296 0x2c3e0218b0e96d3) (w 0x10ee20883e30875 0x2e2624584790f85 0x2dc5dcc12b0d55 0x2ef628482489777))) (q (q (w 0x2b5a5dfc04d0649 0x4f43264bc1883a 0x98c4904bc3826e 0x16fe2df823c978b) (w 0x37e10e80b701bd 0x69a030c39f00c1 0x98c4498b5f02ea 0x224c4754b5f920a)) (q (w 0x2f1e38b86fc91d7 0x20d438184690e09 0x11bc23b8708906b 0x2f1c24087029793) (w 0x2a4c49b4bc78e2e 0x2b8c2a8493792ce 0x10ec4fc4551945a 0xf8c208843e8877)))) (q (q (q (w 0x1efc23487c887c7 0x1c7c234872092cf 0x20f641e87a4945b 0x2a4e33284690ccd) (w 0x23aa571c8690c99 0x6da377c0630dde 0x1b724d1c8931346 0x1e1a5e5c6d908d2)) (q (w 0x1eca5e6c48108d2 0x11d65e6878508ea 0x21b25e6c0130d45 0x2f3e23286d90902) (w 0x1b624bbc977175d 0x1e1a5d7c6e508f6 0x1eea237c78b08de 0x2f4e3928bd18a3a))) (q (q (w 0x1e8a5eac51d0e51 0x14743df4bd78a3a 0x2f6e28e870297b3 0x1e8a5eec51d0f71) (w 0x2f7e28e87bb0db6 0x2f8638586db0e01 0x2e7c48e82790865 0x158436a86a90d0a)) (q (w 0x2c541f189f884f3 0xf8e22286e30d56 0x1e8c2bb83ef024a 0x247609e8bd10a3a) (w 0x10fc34d8b1516f5 0x15dc1f78125088a 0x4f448e87250e3a 0xe2c21e491d911e))))))) (q (q (q (q (q (q (w 0xe4c3fd89c4962b 0x1254291857906c2 0x15e428e86108ff7 0x49c09d8131117e) (w 0x1a6c10686328c23 0x1c4c2bc81270276 0x247430886bd0e22 0x18465348bd6841b)) (q (w 0x184448eca690e39 0x2b2a106c20d16f7 0x29d440a4acb87f6 0x2f4c106888e97c7) (w 0xb0410081c0841b 0x14b43bf88028383 0x8364c0820c8403 0x9122eec51d0bb9))) (q (q (w 0x1c8a3bfc14b0292 0xfdc493480397ba 0x15ec2b187b0924f 0x2f9e034810c97cb) (w 0x1c725f4c1570f45 0x5541624beb8a2e 0xf9c50e4155857e 0x75e0eb81b6943b)) (q (w 0x1afa5f6c43517bd 0xddc27746bf82fa 0x2fc62bc8b8097df 0x2fce1f383f716cd) (w 0xb4e16982cf105d 0x152c19484bd17dd 0x12f63f8836e8653 0x29b23b0cbad0ec1)))) (q (q (q (w 0x20be26188330a0e 0x26045f6849717a1 0x1eb424b8bde975b 0x2a42f04bdf827a) (w 0x2eb45ef88be97db 0x4f43d64bad9302 0x243e4878adc97bf 0x10045f64add8f62)) (q (w 0x1714313854e97df 0x15fc5c08bd097eb 0x7a4076811a9703 0xfaa076c36106be) (w 0x15f4076800f0996 0x2140468ba300de 0x5fc4e480770522 0x2f9c46582130eee))) (q (q (w 0x191c359827107f6 0x4c409d81270d22 0x1ba405480dd0072 0x16aa0f4cb810f5a) (w 0x1eb40f483eb97de 0x4c43d641e99702 0x2a645f1869107de 0x2fc437481e90fc2)) (q (w 0x7a61068981175a 0x1c4c265c13d0e39 0x1c9424b8bf10db6 0x2b720f4c98103d2) (w 0x1fc455c8a2b04fa 0x2b7605485ab0fea 0x2c3c5c0c81f0f05 0x29a409e870115ba))))) (q (q (q (q (w 0x26040f4820d17a2 0x26045e84add917e 0x1b8c1cb85da9747 0x18c41f7848f088a) (w 0x374587804117c2 0xf8a247c4350152 0x2d042bc83ef0a3a 0x16ac3f88ba315ba)) (q (w 0x1b645f143e3841a 0xf8c28e83ef0f7e 0x123c2de43e395ba 0x7a44c0820d07c6) (w 0x2e8c5b48add0af2 0x9f45fa8ab887c7 0x19dc13883fb0382 0x37402081310c62))) (q (q (w 0xfac20086b90152 0x4c433b40418af2 0x1c04020870f1532 0xdbc48787be8083) (w 0x147455c827d0f46 0x2c3c2d587f50fe2 0x8340f480a90082 0x1061f18ba315ba)) (q (w 0x1e0a1f5cadf0df9 0x974352448f95be 0x2b7c36689090d02 0x37409881270af2) (w 0x16aa12ec0a901bb 0x976054825d097a 0xdac1f383f716f9 0x2b7c366879117c6)))) (q (q (q (w 0x1fd455c827d0af2 0x123c12e80dd0b56 0x7a4054804107d6 0x2b745d18579041a) (w 0x29a4265404187c6 0x1044c087250e26 0x2604020872514c2 0x37658186708083)) (q (w 0x2e92020c041111d 0x265c17141e987f6 0x8361a1835d074a 0x217c1df87f91001) (w 0x145c3d6425d87f6 0x147428b87ba87c7 0x123e28b869087d7 0x123a265c3ef1089))) (q (q (w 0xb441de448f8136 0x3c00488d30026 0x2fa40cb45ab8676 0x18c628e86868bb7) (w 0x2d2a35cc2d5160d 0xb5e189831105ae 0x1c920abc15702e5 0xc461f581739302)) (q (w 0xfec29783ad1171 0xdbe054836e87d7 0x25aa297cb1d0621 0x1fe65eb87f58aee) (w 0x176e380848b0bb5 0xc4416587f90621 0x1e2c23f87848ff3 0x36425e447f915e)))))) (q (q (q (q (q (w 0xeb419d82ce915f 0xbdc16f82dd075e 0xc9419383b905de 0x55c16d42f7892a) (w 0x164400085cd0b5e 0x262c44b82e90682 0x16cc021848b1156 0xbda000c5ed0b9e)) (q (w 0x299c16887fb1262 0xefc46e850b05be 0x43a384950772 0x1bdc1fd813b0c6a) (w 0x1d0c362867d0eaa 0x27404d844d027a 0xb420abc8af0132 0xebc22f89310292))) (q (q (w 0xefc00d83190a16 0xb6e24a82f70772 0x10217bc13d0e55 0x1fe4297831102ae) (w 0x5520abc3110596 0x1b541a0c27107f6 0x117e3fa85790d0a 0x36604d80d9097a)) (q (w 0x9c452980010ced 0x1d84292815508ca 0x173c2bc844d0782 0x17b444b83df06f2) (w 0xb2400086f48b23 0x22c2000c44d0b22 0x1b94347864504e2 0x15e409d80010e76)))) (q (q (q (w 0x1b341a086808003 0x26c22f80d90002 0x15e456f8099013a 0x10418881570596) (w 0xb5c3d140018a5e 0x13ac2a640d98f4e 0x55c27680d882af 0x56206cc409080e)) (q (w 0x94c12a8be71196 0x36c06c41578f4e 0x4240e781571472 0x26404e81390c7a) (w 0xfec36a82350592 0x17042e9809b0d0a 0x189c1e28b410d52 0x28ac2e185e70b8a))) (q (q (w 0x2a45f8874b0506 0x11741b08b4481b3 0x217c1df850b05ba 0xfac06c878305b6) (w 0x2d0435483c507fe 0x1d2c51585c30bce 0xfec054849717e2 0x176a06cc09b0d0a)) (q (w 0x28ac0fa85c10b26 0x1ca0abc7010086 0x4340e582910382 0x1a1413886d50d52) (w 0x150c28383bd0ed6 0x1d2c40982711596 0xfec054853702ae 0x406c809b0d0a))))) (q (q (q (q (w 0x1eac5c080410622 0xc32039c3110fea 0x8c17486970d72 0x17a42e2823b02e2) (w 0x4240e7817906de 0x49c36286350d3e 0xf7c06d88bd027a 0x2a41e08379112e)) (q (w 0x173c5f882350592 0x2fbc2f6813b0612 0x1d5206cc44d031e 0x26404e80d90d76) (w 0xae206ccbf10152 0xb7422d89c509c2 0xefc18a850b075a 0x1d1c1fd82db10be))) (q (q (w 0x2fc406c80db8cfa 0x1aec04d8549092e 0x5040cb40d98152 0x16842e282890286) (w 0xba41e285970bd2 0x10c24581099156 0x12f437b85b30b9e 0x26404e87510eaa)) (q (w 0x1aec20082350592 0x4220a0c0d90152 0xb2405485b30b9e 0x10c2458401046a) (w 0x1a2c20080a90bc2 0x9c436941098cee 0x26c084814387f6 0x15e406c8099013a)))) (q (q (q (w 0xa4435840998282 0x191409381c10396 0x2ba41388acb0276 0x15e404c86e50d1e) (w 0x1d1a04cc09b0282 0x1a0204ec0db092a 0x2742bc8adf0286 0x152403986bb0132)) (q (w 0x2a4020809b0622 0x618882cb0002 0x552039c2cb0fe9 0x1c4c2bc809984e2) (w 0x1af433c83fb027a 0x1c7409880730e3a 0x6000831100e6 0x1a5434284370ce5))) (q (q (w 0x145c3f0409d8cf6 0x36e2b2896a81b3 0x362084c6950d0a 0x2e7c0f441418002) (w 0x2ed40f441438a5a 0x55629683fb0402 0xf8c06c856504b9 0x104000809b0212)) (q (w 0x130c2078b6681b3 0x14b43f98ac30e2a 0x4265f286950d0a 0x1c54261840f0b55) (w 0x50429687f31586 0x36408483fb17ca 0xc2400080410136 0x566265879082af)))))))) (q (q (q (q (q (q (q (w 0x3c2d5833b0c6d 0x2b0c38a84c3081e 0x55c0ac852d0fe6 0x26c08483fb07c6) (w 0x406c8be50082 0x42609e875681b3 0x3642478a990a2e 0x1aca06cc1410082)) (q (w 0x2643ad4141824a 0x1ec429b813d102e 0x26c34a83fb00e6 0x2c7438740998de2) (w 0x10404c80d882af 0x3b41d140998002 0x56609e87b081db 0x4f42198a750cf9))) (q (q (w 0x5c604d867516ce 0x5540bcc13d0d89 0x108c0b881cb9532 0xaac4f0827906d6) (w 0x1584039809b021e 0x1a1436a815482e3 0x73e093867282ab 0x5c40aa809b0396)) (q (w 0x5562b080730136 0x5c634286d50285 0x72e26e842b11fd 0x19d45f98be31179) (w 0x5e40a142558136 0x15840b882551532 0x5c60e5809b00e6 0x10b20bcc1cf0d09)))) (q (q (q (w 0x1fb20e5c32b065e 0x9944b681cb0596 0x5e41fd8a990a86 0x14b42b0815502e2) (w 0x26c1e080730132 0x5cc020c0d90082 0x50c09886788133 0x26e39485610d7a)) (q (w 0x404d81270d35 0x10404c80730e3a 0x7c00d80868003 0x1ce000888e8083) (w 0x16ac46c836d0879 0xefc170801f132e 0x2db204cc3b9075a 0x2b4405409b8162))) (q (q (w 0xb343b840ad851a 0x24009833b05a2 0x1b8c3b78395001e 0x3662bd83ef088a) (w 0x151c29884c516dd 0x2dec18841438a86 0x5c61f38a9082ab 0x283440a83e713f1)) (q (w 0x5e6031887682e7 0x50a0e5c4010159 0x9ac4c0414387f6 0xf9c1498b64839f) (w 0x73c4eb84c5102a 0x1b620e7c3c1086a 0x73e0e782558a2a 0x1aaa12ec5150f65))))) (q (q (q (q (w 0x108c56a42658a2a 0x97c35e89e3036e 0xa7c4ff826b04de 0x97c28a817284bf) (w 0x5ce14f8a0d13fe 0xf9c1fb836b0d8d 0xa7c0b987231036 0x14240ad822a82e7)) (q (w 0x85442884610522 0xeb4288425f84d6 0x9e60a5814d0676 0xd7c26281bd09fd) (w 0x6b40d782ae8513 0xae60e586ac855f 0x1eca0e5c1cb0d55 0x5ac2da42c98a3a))) (q (q (w 0x26342a042d785ce 0x225216dc2330a12 0xa2626b895b0512 0x2532174c40f1585) (w 0x10ac56a430d82d6 0xc5628a87028623 0x2cd45378021045d 0x26c41174341843a)) (q (w 0x29bc28784c31326 0xdb61f7895f1002 0x8aa1f1c29f13fd 0x51e0a3814b04d6) (w 0xf7407a8005066d 0x28345e08b59075a 0x2ca44d181b310b6 0x26a2002c9a907de)))) (q (q (q (w 0x7fc0028b6b09b2 0x161f78b291346 0x29bc287897105c5 0x260407ac3ef0772) (w 0x6ce1f788450656 0xcde1f7881b1301 0x101e0b582e70b45 0x118a216c5150f71)) (q (w 0x10ce270818505fa 0x257a222c48708dd 0xcec168445d8a0e 0x1e2c23987868677) (w 0x11c4382445f9712 0x117e22f87090dfa 0x101a230cb291345 0x5cc0e7440788f2))) (q (q (w 0x27fc1888bb082e7 0x50e1388142839f 0xc4634481310ccd 0x11be09381230c99) (w 0x24ca23cc1310cc9 0x1d32243c71f0db2 0x216c3438487026e 0x145c28a87a30e3e)) (q (w 0x3841d78a7a890f 0x13a40b9448f8772 0x123a0b9c229135e 0x2bc166448f956e) (w 0x2adc24783bf016a 0x1a1c24ac3fb091f 0x4ac09b86650d56 0x6da25ec6d9027a)))))) (q (q (q (q (q (w 0x4d43144205840a 0x1abc5c641358c9a 0x13860de821a8997 0x2bfa219c433001d) (w 0xb6c11644eb82d6 0x13b605b87a885b7 0x432297c3fb1495 0x26ba2a0c34f14b6)) (q (w 0x150e21a84870afa 0x145c38f826b14e1 0x1efa2c8c5150e9a 0x100428a874d0ace) (w 0xf416c898a8b2f 0x16864e88980807b 0x1eca23cc51508f1 0x2d743df8073050a))) (q (q (w 0x1ee43a686870ace 0x1b5c29086130a2a 0x121c2a1859108f2 0x10d42438597086a) (w 0x122624487ca88f3 0x150e1fd82771311 0x25fa2c8c13708f1 0x11e441b873710d2)) (q (w 0x121c2b187bf0802 0x14542c88687086a 0x165e2908613100e 0xc542cb84bd0e2d) (w 0x25fa2cbc51508f2 0x16342c886870a5e 0x10d4243851f0566 0x11e628a859708f2)))) (q (q (q (w 0xe1e1c983870fad 0x1ac437284950d1d 0x121e02885ea8727 0x11e421a81991301) (w 0x14543c24591935e 0xaec13e89d28b2f 0x16be0cc874c8b47 0x19f22dacb5d0d0d)) (q (w 0x6643a345c387f6 0x11ac3e045cd8e32 0xfdc4e244af895e 0x14542da871e8b9f) (w 0x176e28b8591026e 0x178638c8b5d0d01 0x19ca2f3c1370d29 0x193c34f81311532))) (q (q (w 0xb04109862a8bd7 0x19d614f85671532 0xfec42f85ad077d 0x1c4c1fd8acf1032) (w 0x132c2f586750cfa 0x2d8c09881270276 0x176c23c85370a2e 0x1932265c52d0a92)) (q (w 0x4f409b86550a5e 0x132e2ed84cb0a2e 0x168a12fc57d04bd 0x21d428145a38426) (w 0x127c0a1813500c2 0x4d2030c6530afa 0x19541358b5d0b46 0x11e429086130a2e))))) (q (q (q (q (w 0x132c33884010cb2 0x2fb430941358bb6 0x3b20a1c1350a42 0x2142be83870692) (w 0x1dc0b281c1011a 0x8ec13e80471392 0x84c5f38ab90cfe 0x9c41fd88cb07d6)) (q (w 0x1bc43ad86950c96 0x50c1ff84010806 0x4ec290861b0b8a 0xf0409a80a90262) (w 0x3b62658479086a 0x184c40384cb01b9 0x3762ed80ed0a42 0x1fc406e836f1351))) (q (q (w 0x37626585210c26 0x176c076c5150cc9 0x26442be8850826b 0xa142f6414384d6) (w 0x37606e89aa8383 0x4f406e85a1135d 0x11ec3a640dd826a 0x9c628b8a2c826b)) (q (w 0x19920b9c56302e5 0x97c0e542858b5e 0x11e43a686d90f7e 0x11a422681730356) (w 0x173432f41cb81ba 0xe1e43686ee86df 0x1b743e4825f0571 0xc241c342b98e9e)))) (q (q (q (w 0x4d609a8754870f 0xfae3a784690e99 0xae2138c27101b9 0x11e413881730396) (w 0x1d1a0b9c0dd0356 0x19320d5c74d0902 0xe1c32c8061169a 0xa142408b5d06de)) (q (w 0x260423284350452 0x1860b9847901ba 0x1aac3a686d904bd 0x35c00081270a2a) (w 0x18623c817300c2 0x85c192802f060d 0x2a4c3208063073e 0x11e41e0846508ea))) (q (q (w 0xbe09f813d01ba 0x1204343417380c2 0x11941c38b5d0bc2 0x5cc4c080ed0452) (w 0x11e4030813d026e 0x25dc06e406181ba 0x16d20e5c06102e7 0x1cc43381310a2a)) (q (w 0x72c03080dd0b22 0x12f423d83928397 0x72c095813712ea 0x4f443380dd00c2) (w 0x18606e80610396 0x2f2c1f581431301 0x72e03080dd08f2 0xb4c5a782150355))))))) (q (q (q (q (q (q (w 0x5f423281670176 0x173a0b3cbcf0136 0x18244fb8ab702e2 0xb0c0bc8b0502c6) (w 0x26c0b38063070e 0x196204dc17d08ca 0x27a40a1867d0262 0x14dc04d807316ba)) (q (w 0x1840e580dd0782 0x27bc12b409b88f2 0x11845b0886b0287 0x5d447541639652) (w 0xbe017809a82cf 0x1cc47185171309 0x26e23c802f01ba 0x2dc4169802516bd))) (q (q (w 0x340a686be82e3 0x5e64b9833102e2 0x23ac0a283190775 0x25cc0b883af16be) (w 0xf0404d817904aa 0x18401780dd08ca 0x26e0b9802f88f2 0x18c3b2828f0d9d)) (q (w 0x5f42328867026a 0x2eac09a414592ea 0x11e40a280d70002 0x3745d7809b00c2) (w 0x4f44334001805e 0xbc06e80010bb6 0xfbc22e88568003 0x1860008b3e805f)))) (q (q (q (w 0x18404dc57b06d9 0xb9c2dc40dd9302 0x5160008bea826b 0xd6c0b4859d0c85) (w 0x2534257815305b2 0x20ba0a9c33d02da 0x21bc55d416987de 0xf1c04f87b682db)) (q (w 0xc3422a873502ca 0x5143d282e70f46 0x148430987f110de 0x24dc00087010f06) (w 0x133c55d414581ba 0x184c267816c82e3 0x1d3c3aa87470a42 0x5120b6c57f03da))) (q (q (w 0x542017c981005e 0x1d6c39584cd1042 0x1d345a9830d08d6 0x1d1c290861310de) (w 0xbc37b874f0eaa 0x5141f780dd126e 0x24dc000816d1302 0x25aa017c14501ba)) (q (w 0x1c3a0b6c14501ba 0x5ce3848703118a 0x10c09a815313e9 0x1ac406f866b14fe) (w 0x1f7418688e90e76 0x1fc430d85b70f72 0xb1c30c85d5100e 0x1484309886f02e6))))) (q (q (q (q (w 0xd043a040df85ce 0x5cc4c087bf061a 0x24dc290861310de 0x5140b6856505ce) (w 0xd0439b413581ba 0x37c09a888b16a6 0x1484309886f02e6 0xbc06e893705ce)) (q (w 0x26040a2816d0aca 0x2040cb402f8b2e 0x12b42ef81b90702 0x2c7c19f82eb0b2a) (w 0x201c305854b09a6 0x184c30b85b70fe2 0x133c0fa85210c36 0xbe017825c8103))) (q (q (w 0x6e42ef803f032d 0xcfc17584ad0b2a 0x186c2db84d309e6 0x152c30b860b0fe2) (w 0x14843098807099e 0x37e1d688ba807f 0x27e209ac57f135d 0x258416e8bbf05e2)) (q (w 0xee44be8a6f075a 0x145436c8665156e 0x1294017806107de 0x7da0a2c51f01ba) (w 0xcdc3df803f14aa 0x14543b487b50e9a 0xc240008537085a 0x5141f78315005e)))) (q (q (q (w 0x4d406e8bc900c2 0x374216403f80c2 0x1da404087be826b 0x25ac2b281350a2a) (w 0x185c305803f0912 0xc2400085370a42 0xc5406e8bc9005e 0x31c124402f80c2)) (q (w 0xbe017825c807f 0x25aa040c0d900c1 0x20403089af0afe 0x1ee457887be81bb) (w 0x18428a80d901b6 0x3742908613100e 0x15ec0d98004826b 0x24344be40059302))) (q (q (w 0x1b6439b821d12e6 0xfbc01785151302 0x4d609a806101da 0x18409a80d912ed) (w 0xa0c2278ad0826b 0x201c30d85c50152 0xa9c5bc41458c26 0x145436c800482a7)) (q (w 0x2862002c02f00c2 0x2edc21d403b8076 0x15ec1f781690736 0x1b644b9816282d3) (w 0x1454355873712fe 0x15ec00280a5028a 0xbc290806107de 0x259a002c0dd026a)))))) (q (q (q (q (q (w 0x5a435580a50962 0x20f423484751796 0x4d406e8001000a 0xb9c53f816e800b) (w 0x494097809c82c7 0x5a60978686813b 0x159428b871f10b6 0x428a87a30f7e)) (q (w 0x91a0b6c0dd026a 0x25cc0b381530286 0x1aac39b85170e3e 0x2940a285150db2) (w 0x144bb852102da 0x97401780dd026a 0xd941b4811a800b 0xc0af899b0522))) (q (q (w 0x4d61418ac8805f 0x50e28584990d85 0x26a2070c93101c1 0x184040896b0aca) (w 0x8341b2843c828b 0xc170899b0b56 0x12ac1dc83ad0a16 0x15441e141538a3e)) (q (w 0x1fc4403843d07fe 0xd0c14185210c26 0x140a2815305c6 0x26041f78a6f0682) (w 0x20425580dd00c2 0x26041a089ab0a3e 0x2634118408180c2 0x224a0a9c545028b)))) (q (q (q (w 0x54c12a86370866 0xeb404082dd01b2 0x29bc283850f0a16 0x26041f780050772) (w 0x4bc33d408180c2 0x59e1f781d082bf 0x3d201fc187007d 0x1ffc1f78a6d0986)) (q (w 0x5b64c0806107de 0xb840ce416f8102 0x3d41988a6f12ba 0x1844c0808101da) (w 0x5ce097867281eb 0x2e1434a417984ee 0x9dc0928179025e 0x5e441d89a882f3))) (q (q (w 0x5bc4c0806107de 0x184c09a80f501ba 0x4d607a80dd0a42 0x273204ec2770139) (w 0x5ca04ec09d1076 0x57c5ad895d16c2 0x9d41318277008a 0x24144d54045814a)) (q (w 0x409a809d008a 0x260403083ef000a 0x607a80dd0102 0x18da022c17d16b5) (w 0x2764af814312ba 0x18dc0a48ba704f1 0x141c285814305ba 0x37624c895f14de))))) (q (q (q (q (w 0x2604040809d0001 0x25d2000c061000a 0x2060008bc702da 0x260406e809b0dad) (w 0x1403080010102 0x15d42be87568003 0x1861808754800b 0xc02040c00117a5)) (q (w 0x1e343e287d9173a 0x26e00285371052 0x10043a780610e8d 0x26c408857900c3) (w 0x26e00285371052 0x2f4204ec283046d 0x14a404040dd8002 0x12a451384a681eb))) (q (q (w 0x129c29240f581ea 0x50e5348756826b 0x24ca0a4ca6917a1 0x1a420afc0010dd2) (w 0x216c000816d826e 0x1eb40afc15f0eae 0x5be513800101ea 0x21720b9c1310d21)) (q (w 0x5e613582db07ee 0x5e40cec1370ead 0x1eb442d80010d22 0x3d40b785270002) (w 0x4434816c82df 0x1f842d2873d02f3 0x15d42b187ad0e16 0x5bc04d82e701ea)))) (q (q (q (w 0x112451441ab8002 0x175430381910616 0x180c300886f0b6e 0x7d4173816b061a) (w 0x1f641bc81790e7a 0x3d43d687bb0e16 0x117c000816f0136 0x6ac25385290356)) (q (w 0x451387c48137 0x26c00087c5026a 0x4d6253852881eb 0x1f1407a81798aea) (w 0x5ba04dc0010136 0x404d878d02f2 0x26c4b580d90137 0x166c13f854c81eb))) (q (q (w 0x152c1bb8375097e 0x181c3128b1f09e2 0x133c5a9886f0bfe 0x117c3ec87e103ea) (w 0x1eec38587c50eae 0x15943ba87cf0f1a 0x3d42bb857f0af6 0x19b204dc0010136)) (q (w 0x40af40f58262 0x20600087ad0102 0x20a43f0852f02d9 0x57e00087ad0a6e) (w 0x2ac01e859d0651 0x201c2e8860b099a 0x17bc2f8845b0fe2 0x225c1aa82fd0bda)))))))))) (q (q (q (q (q (q (w 0x71c2a283df143a 0x1dd43bb81610046 0x1c2c3dd84850f9e 0xba01ec4010002) (w 0xf9c50e86b301f2 0xf40018aa9015a 0x1424286850f0442 0x8b439e8bc50466)) (q (w 0x100400086e913a2 0x15242c68b5d04d6 0x43d687d902be 0xbc06e8724805f) (w 0x43c6809b0956 0x9dc2a0402f8102 0x1c94000816d07f6 0x204017800501ba))) (q (q (w 0x26a002c0010f5a 0xbe00285751236 0x262c5148449032d 0x174c2c9837903ea) (w 0x149c002403d8c16 0x2ae09b86788103 0xefa056c1370d0d 0x143c54240dd8a76)) (q (w 0x8ba07cc233045a 0xee41df850f150e 0x57e07c82750a76 0x54a0b7c08102aa) (w 0x141c2878acf069a 0xfec13b885f077e 0x26c0398bc302a7 0xf401c80e882f3)))) (q (q (q (w 0x2a6c20083c50bca 0xb445dd875c8073 0xf636c850f121a 0xf439b8a9b0d75) (w 0x23740a988030072 0xe61fd83bf10be 0x54c01c8bd51169 0x2b201cc5610a6e)) (q (w 0x11fc01c80ab0a3a 0xe45ed86f28073 0xbc0b7817902be 0x57c43e80050102) (w 0x57c460402f8102 0x149c01780050af2 0xbe5348005800a 0x1201cc96b0009))) (q (q (w 0x1a4201cc03901b2 0x1cc336812f0a86 0xe42bf87570136 0xf6000802f000a) (w 0x2644be8b8301c1 0x48409986b30c8e 0x142c37483f50d22 0x12ac04d83ef0772)) (q (w 0xe42bd857f0eae 0x1401e8001005e 0xbe002843502aa 0x78422c836709c9) (w 0x15742838bbd07a6 0xd7457a40398ab6 0x1ce28d87bc807b 0x16043ed40818a3a))))) (q (q (q (q (w 0x96c10740998f5e 0x26e49a87e510c2 0x1442055c0010e91 0x18b2070c14b029a) (w 0x9220a5c139024a 0x9bc2a34035806a 0x29a43ce414d898a 0x5be534869082ab)) (q (w 0x1c920bcca690cd9 0x1eec28e891d0002 0x7445348001086a 0x2974440419787de) (w 0x1e720b3c167032e 0x1e5453481978a2a 0x6ce2098a208357 0x1bfc3ce84830f29))) (q (q (w 0xf2c28584628373 0xd7400783028397 0x37e1f480de83a3 0x151c2a2852d0b19) (w 0x18b4057862e83c3 0x121a02fc05f00b2 0x17c3528639015e 0x17e07480e31512)) (q (w 0xcd20f6c50f15c1 0x12437f41f783ea 0x14b41d580e0841b 0x257428e86fa81c3) (w 0x1b64008800d000e 0x85e28986ec800f 0xf3a114c6d10002 0xeac05f8acd14fa)))) (q (q (q (w 0x95e1ae8302846f 0x1af212dc3ed1221 0x1894145425d92ba 0x2af42c7425f8506) (w 0xfc41df42638aba 0x9c61f0843e84df 0xeea13cc3f110b1 0x9fe00382d1059a)) (q (w 0xa1610e87d50459 0xa3e2e2862711e1 0x41215cc7670a9d 0x5ec0d042c780da) (w 0xb66289866e85a7 0x2ec42642db8002 0x2c405d86ca85c7 0x12c02b86ca85d7))) (q (q (w 0xc1e542823285fb 0xc2e28485390459 0x1f8453481370f61 0x14ec42c87a10002) (w 0x9dc34a826b0eb6 0xc3642480f90a4e 0xac18cc3a906e1 0x138c0728b2b1722)) (q (w 0xc5c18e83e7001e 0x2a9c0f6881f0636 0x71c307815f0a8a 0x2a1c01081ad04ea) (w 0xc2c2ba85291612 0x291c534830d0a4e 0xec0b1415f8e52 0x1fc443785d5154a)))))) (q (q (w 0x58e17385f70bf2 0x146416a80dd0fc5 0x29a40ac40dd8896 0x37425d87e3102e) (w 0xeac11687a102c6 0x3fc293877d0a1e 0x1e44198867f0046 0x119424e84a10fba)) (w 0x2c743e487bf031e 0x8e0ae814f0a52 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(2,1139533864450195543),(3,163),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,936845489248256133),(17,76775976839322112311148569),(23,139101644062807),(24,8486358058452854882472),(26,7342659925882862485639),(27,59847953106111429574983815),(28,633902377990552206066352316566),(29,99135754586070623149301765),(30,122060220801231),(31,8523251546600273862791),(32,936857034120347781),(34,1040435979809628329),(36,815204864639705113),(42,16712081639),(47,84117471608848),(48,594280739471172763566899650624),(51,7379454324941129851014),(57,16912252981),(64,2064437),(75,968373436022988947),(76,9482761497890326970464),(77,9445818439364506828959),(78,38387564200847577683779625),(80,15089828501747556081668),(82,572004985794191385),(83,123709488029855),(85,1139528366354800704),(86,85768618647617),(106,7896021713497137275014),(108,16980517089),(109,140204713050337),(111,140202430685341),(112,140204712845475),(115,110511187476615),(118,10201538584),(122,1116976278525452317),(124,13423313077),(127,14094499972),(132,1116998268758007833),(136,8228238736214193266828),(140,8191345248066774179987),(154,1121528264047263912),(160,1116979577060073497),(161,1139534413668745280),(162,8855504620655075565746),(163,139101174407331),(164,139103321391157),(165,86871082803225),(166,9445872508950931841197),(168,77380661434355418943291456),(169,139104328523933),(170,1139534415145140310),(171,1144051210052943912),(172,1144037459110666265),(175,9372067476471645454388),(176,94569275629700),(179,16980385985),(180,85768618385433),(182,1116978477548707905),(183,1139534411252826140),(184,108203546837467972772749385),(185,1116978477548707865),(188,1139534410984390680),(193,1040435979809603759),(196,819750800968704134),(197,1035923583082487942),(198,1035927981531652230),(202,89464975227449398050234376),(203,136353803968598),(204,1008912431551160473),(206,1116998268758007837),(213,139103322161238),(216,633898146676441616215547707565),(217,1013428127752904905),(218,1661884893657489481),(219,102266259734690),(220,1117010366607204438),(224,1589840495034294366),(226,11275640973),(229,8781690632659889864870),(230,9297875169613139968124),(231,77380661380295180246335647),(232,8486484173537817460935),(233,86871083065409),(235,860289795288826018),(236,594274090083926928477748560008),(240,626472622134718654160500687036),(241,314470926191642825358326612016),(243,131957436235919),(244,9445872513895646904477),(247,100615985537171),(248,12752183459),(251,38387564200831634563891241),(252,111225344855152482161532945),(256,1153061709319733421),(258,8892168410377017901201),(262,7896021707445729148953),(263,1085473625552068770),(267,16912769145),(276,14362632313),(283,8486470657789723353222),(295,981889732597473426),(298,1335417),(299,1035942826683719814),(301,140752589529289),(302,1335348),(303,15643410993787695538231),(305,631424382291869182459486142654),(306,10604191774),(310,869298643609600157),(311,15101100189),(312,140752589668571),(316,15101255837),(319,9798992004),(320,1396151622303997977),(322,869295345544577186),(324,633902378470253115977607078050),(325,1720444884228038718),(327,1400689310684733534),(328,869299742987010207),(329,1148524020670759074),(334,106115020243101),(337,1148522920622260386),(338,1148522919883980959),(343,864796144030818462),(344,1144019870750777494),(346,111225344855152482161532991),(348,572008833883758614),(353,1085494517682479270),(355,846771848238809233),(356,15435874357),(357,139104932995303),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,6752301057431852613767),(363,3800421132487614603286),(364,138548666638360),(365,83571004596248),(369,824258248953766023),(372,77380661420846272550281435),(373,7896030706402270937174),(378,65894390187793823386845316),(379,864791190523265049),(381,8191322758109539254407),(382,7895967656007152246870),(384,4685981958111276752969),(385,1035941177416278150),(386,1035945575462789254),(387,115462144229557),(391,77075699505508196780597405),(392,1035913686403563617),(394,11275280424),(396,5152321366493966170438770516803726),(399,1044949476249747589),(401,1044947826982305928),(404,37272551695187691657453164375678201947836954255426),(406,138552827387990),(408,1638547),(412,631419243840446821342454792354),(413,65894242622850078675615876),(423,990907380165738653),(424,7121127828872801714200),(427,12987016787982040137801),(428,1802419),(437,1153061709319626942),(445,99135754568056224505602065),(467,1080987069898621072),(472,140202431144134),(492,990904630581108881),(494,9408852908469007302810),(497,9445881516149314166943),(515,3800421132487614603289),(534,16107118704),(535,13208364209366676987945),(536,9371954918371362455710),(539,1148557008301383839),(546,1080990367828877417),(547,1884387),(555,70428452356703584127434902),(560,77380587593326032837787810),(565,13208364209366677250121),(567,85772108308511),(575,131954817966121),(583,990902429813039257),(584,1085494518957596873),(586,9334957813893248032921),(600,1148557009375469730),(601,1035941177416278159),(602,631418941572030871145016451222),(603,1148555905367113890),(608,9445602259983846375440),(611,38388006967746293204910118),(618,110513066672275),(624,8855301950424768430248),(626,1080995317645164718),(627,130305551278212),(629,4058752127205888040982),(630,9371770247692936274073),(637,77380144848956864553672879),(638,7895855029175781105673),(642,77380661366798129219485894),(661,136905372541121),(663,140204712566941),(666,1148555906575147164),(672,8117468215723917901981),(681,38387564200851427920691238),(694,17114800321),(713,3481897),(716,103366375415972),(719,100617461948566),(723,279807093712908628154984661040),(724,1860034478551121945),(725,990911778615034056),(728,38387195238940657437827097),(731,3547433),(733,702640711069302809),(734,13422362677),(735,1724912745834659862),(737,1139532214645030940),(738,3547447),(740,3547457),(741,9408663735841026490518),(746,3514697),(748,7121294493398921978018),(750,80273342496821),(753,572004985794191382),(755,1144000075715584065),(761,3514721),(762,9445602257235269116061),(765,77681749056007523851034782),(766,3137895),(767,3481959),(770,968380035039117471),(772,864771401797632064),(773,3481969),(774,1153054010859307215),(775,12148162733),(776,139104931807285),(778,1148550409084117154),(782,1134987379439861884),(783,11437553330685045162015),(784,104465887043719),(785,314470925970277389024216006687),(792,10469416988),(795,1139534414273069190),(808,968389381894627481),(813,1013422626637562001),(814,684627416702812184),(820,77077913403056559163367583),(838,1860056469454905366),(848,968389381894381703),(849,711649014467035166),(861,4685909891719199383574),(864,819735405523927094),(868,905323042850414742),(877,139104932921569),(879,4685909891719199383577),(880,1008886589873487968),(883,1148557009375518910),(885,9408924951217557463185),(892,8560329696078257004680),(899,45943830283361617287807000),(918,69521425950599287018160262),(919,99517749067913),(930,1117012568181407864),(937,67704494910301063121977368),(942,108312164221061),(943,7268841412844082880644),(944,963876435411624088),(945,238048428613654),(950,1441249191900201020),(953,69824827285535),(957,1148541615004549255),(959,12282257558),(964,77378632022259989718745104),(972,981902380337037398),(980,1144014922814079126),(987,100617462005910),(998,9445881521099398504638),(1000,851279847053607069),(1002,869298644079460514),(1011,99517413433477),(1012,104465887043734),(1013,103366241099909),(1015,1148536116574019782),(1018,139104932987105),(1019,1720444883153903647),(1022,8117549264022925361292),(1023,2056412),(1024,140754468831452),(1026,140202162249881),(1027,3383679),(1028,689133764974657566),(1030,14430052485),(1031,1148557009912430812),(1033,1157562001754161216),(1035,1157562001888608320),(1037,1148557007965921461),(1038,194072325898302),(1039,16711999689),(1041,633902378027486230457500319903),(1042,140204713124072),(1043,111225640025578959729721392),(1044,1157494381789249600),(1045,1616848896913907734),(1046,1148518522441425049),(1048,1013428127752511638),(1049,139102315454665),(1050,126455112474729),(1052,9445818439364641202338),(1055,139104932995273),(1056,105015844151461),(1057,14765629641),(1058,1153054010859290825),(1059,9408663734191759048854),(1060,16711753897),(1061,77077913330979720920457388),(1063,12617949331),(1065,7933005284632488460420),(1066,77076068480927015890075805),(1068,1802455),(1069,140754468380829),(1071,16980263069),(1073,16913186902),(1074,13758963869),(1076,139100503318685),(1079,3383655),(1080,116010759012502),(1081,140204712927420),(1084,13422796872),(1085,16913072200),(1087,14362001461),(1089,14899929238),(1090,10201571352),(1091,16912678936),(1092,138548666081304),(1094,10200981528),(1096,86871619936321),(1097,1139514621721690274),(1098,1153061709319880926),(1099,106390158108042179981795401),(1100,77380661434328480908484770),(1101,13208440776058034642985),(1102,12282405028),(1103,206716307120201),(1104,7674768858908179153032),(1105,1126024165750956215),(1106,1153061709319880894),(1107,7010586990314388881432),(1108,77078245444448234050519202),(1110,99136086640987943144570948),(1113,119860861976776),(1115,1157564758922084464),(1118,105563586043929),(1119,12885426229),(1121,136904701436071),(1122,13208440776058035019846),(1123,11275313192),(1124,9408965508355497320607),(1126,7674638263315883761806),(1127,16912449589),(1128,137454121574547),(1129,981897982156275909),(1130,1148548761762881695),(1131,12080619572),(1133,139654889193525),(1134,16979828883),(1135,990912327162519709),(1136,6494042135699504857224),(1137,13490266265),(1138,9298023809293577765020),(1139,1761476),(1142,9445602259984048185489),(1143,1035946125218201747),(1145,815249400767201437),(1146,16711950529),(1147,136905372786913),(1148,1144019871287582878),(1149,963857191877664901),(1150,990895283725639825),(1152,9298023809294114586780),(1153,1013428127752904902),(1154,12617965749),(1155,14430027926),(1156,900799093062967305),(1157,7342628397935618048132),(1158,100617260572807),(1161,1153054010859249871),(1162,69520245214845787398537369),(1163,13490135173),(1164,14093983877),(1165,140754200436967),(1166,1139547607002775604),(1167,77380661294713593589498018),(1168,12617998517),(1169,9408979025199076122786),(1170,77078356138407532808282274),(1171,9335047916675275096088),(1172,103366240837765),(1173,990895284665180317),(1174,1035923583082487961),(1175,105014636109975),(1180,1040432131183132807),(1181,136905372737737),(1182,9408924951217557602463),(1183,9298023808193663434908),(1184,131403921899695),(1185,9408924972108614082722),(1186,100617462079638),(1187,633902378470167539337812926622),(1188,1148555358832025663),(1189,990895283188768901),(1190,13208332683068834390054),(1191,8855301943827497287845),(1192,8855121781692070961176),(1193,1148524020133961878),(1194,7121298999747663904913),(1195,77380587633858430155210914),(1196,792725353370058887),(1198,1482915),(1201,12282224793),(1202,77077913330981370322133154),(1204,140754468864220),(1207,8855473082259450224692),(1209,100617462030469),(1210,131954818097257),(1212,2064505),(1213,950367834143244420),(1216,1474681),(1217,77380587633869428358873298),(1219,55314924080975532864405639),(1220,990895284262600861),(1223,131957301944485),(1225,990902431088263336),(1226,17114800369),(1227,1013429776952729733),(1228,968371787091099795),(1230,968380035039142047),(1231,136347026006057),(1232,77078171589914098054824056),(1234,7932964725840985636894),(1235,16980304029),(1236,17046683769),(1237,12214804534),(1238,127008492937417),(1241,13208337187766832390185),(1242,122060489285782),(1243,14362288214),(1244,17046683773),(1245,1148536116574019785),(1246,77380661434360918045065336),(1247,16980336850),(1248,9150589481488032718968),(1249,74961333861926786544353400),(1250,981897982156210240),(1251,140204444623049),(1253,1148557009174143198),(1254,1144017671592853558),(1255,1396149973036556313),(1258,968387732626989206),(1259,1148557009039663292),(1260,16644022392),(1261,16913465464),(1262,1139528916110417945),(1263,1148557009375576286),(1266,8228216236355917185054),(1267,869298644079050780),(1269,9445881489759759950000),(1270,1148557009375109293),(1272,19932323944),(1273,14765711556),(1275,108312969494662),(1276,119860593524836),(1277,1148548762098712766),(1278,5172638446277990141194655717916862),(1280,1135030266031128732),(1281,54709649410832983379918876),(1282,9445881522748665594029),(1283,9408924968812025708689),(1284,138551350992960),(1285,8892262985418564313228),(1286,1153061709319905485),(1287,968389382095954055),(1288,122060220711062),(1289,77380661420845722727334094),(1290,138550679740470),(1291,16846127300),(1293,106115154485405),(1294,1139547059999326328),(1295,138555109081189),(1297,1400689309610598431),(1298,16912924726),(1299,16980582641),(1300,111225344855152482161532969),(1303,139104932995241),(1304,8892267488467496321164),(1305,16845807780),(1306,16712081601),(1307,1040449725516660871),(1309,16913006656),(1310,15436062822),(1311,16913317990),(1312,968389382498754719),(1313,77380661434356521609445582),(1314,139654889193573),(1315,17047715966),(1316,7674638264415529607308),(1318,1040432131183337631),(1319,1135026966690889852),(1320,14362320982),(1323,9372081033455855206592),(1324,6493970066010503446663),(1326,16980386007),(1327,7895918079571503816727),(1328,16980582593),(1329,1121513967912452182),(1330,1139547607875887266),(1332,16980582625),(1333,17114800353),(1335,16980385988),(1336,12617949337),(1337,99516071092357),(1339,1148557009173881022),(1340,10268844165),(1344,87421443178631),(1345,14093884491596093440062),(1346,14094500005),(1347,108313439436965),(1348,1253511),(1349,13221699717),(1350,9371815288088531288092),(1351,99517749067908),(1354,6457112614357020278920),(1355,4685981958661636341798),(1357,1253399),(1358,227054990180374),(1359,1035925232349929606),(1360,197370860912702),(1361,118210789040263),(1363,108314513285254),(1365,8117513254468970586246),(1366,9408979020801700700329),(1367,13490135185),(1368,3800421132488084480022),(1369,9445881516150320775343),(1370,9445818456959444811977),(1371,14765596805),(1372,1396163717401862169),(1375,1008892084880941081),(1376,9408884439714182586569),(1378,13909313446075121041416),(1379,9445881516150522241214),(1380,1860034479021023257),(1382,122060220588185),(1383,1139548160517439645),(1385,100616455241875),(1387,631425893485965129097560735903),(1388,118211594543254),(1389,16980304077),(1392,1720525),(1393,9334876759544845008920),(1394,1148544913002610895),(1395,1612420065218322502),(1397,16712081633),(1398,136904768757953),(1399,1396185707164459033),(1401,14429708441),(1402,14899929286),(1403,122060220809351),(1404,131957301747884),(1405,1035949974515990728),(1406,8523395679382683246727),(1407,4058752127205888016406),(1408,4685936917165254303785),(1409,14093884482798926438455),(1413,17114833145),(1414,139102650998985),(1416,1802387),(1417,1153061706366836926),(1418,1013431976714690705),(1419,11437553330685716389913),(1420,122060489285767),(1421,136905372737705),(1422,16711999657),(1424,16712081609),(1425,1720444884026400823),(1426,14161453220),(1427,170434436251703),(1428,9445872508950931742893),(1430,139654620758117),(1431,14429659283),(1432,138553498312800),(1433,628941248031114869486241693846),(1435,16913465468),(1436,16913465469),(1437,314467903397401870129397424169),(1438,9408965504507206557855),(1439,15033376864),(1441,16644833376),(1442,1008926177124515936),(1443,138553498476640),(1444,8264857501485405077600),(1448,136349643218968),(1449,108203546837467422882717769),(1450,89464348029142593159110664),(1451,8486358058453056209064),(1454,16980025501),(1456,860288145685758111),(1457,5608377720134768689176),(1459,981897982155915292),(1465,631424986754742959875395149974),(1466,92919404109959),(1467,8264965591174996852832),(1471,633902378470293655521213210786),(1475,815247201072857245),(1477,1013431426018943123),(1479,9408956494009484279928),(1481,13577744987886713684072),(1482,4685981958111478079561),(1483,1153054010859290829),(1484,990912325216346252),(1485,111225344864159682556985361),(1488,115457101755155197461012511),(1492,7121267469051774681250),(1497,1085495618804056136),(1500,86868130275393),(1503,8560226109437932413063),(1505,85772108308545),(1510,65894058146376852752597022),(1512,16643981365),(1515,15033172021),(1516,17046683701),(1517,11274723368),(1518,16107044917),(1519,1117015860943790105),(1521,9408979015305954599074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca206ec5191051 0x1f840af86710046 0x58e0028a468047 0x4bc543826f0d29) (w 0x1d6a0e3c5850eb6 0x7b609e8131151a 0x7b43d881c70a4d 0x70e3f086710386)) (q (w 0x16ca0e3c4070f21 0x11cc0fa81910b52 0x126c18341ed82d6 0x1f7411685290a1e) (w 0x1efc0f680dc8617 0x1f84394830b0a4e 0x1f2440f816283db 0x10d438787e103da))) (q (q (w 0x19c40a78049139a 0x57c01181c30e1e 0x291a011c7e10e52 0x1f8401187b114d2) (w 0x57e01083be8047 0x58e04783630109 0x3a20e1c4211369 0x841dd41ed8032)) (q (w 0x2f64011430b8756 0xf841f681d08047 0x220e8c43f0886 0x240a186c3f907d2) (w 0xf84004431785f2 0x8a18dc15f07da 0xfb45cb40239352 0xcde0488104866b)))) (q (q (q (w 0xeea07dc3d701f5 0xfa41dc433d875e 0x2c2c53587ae867f 0xd0e54583ba8683) (w 0x25ea1a6c8130a4d 0x2a2407483b90036 0x233a1aac3f104de 0x2a14117435b94d2)) (q (w 0x3a4166831d0126 0x24e1dd80e31512 0x24c1d78a8905a1 0x7b459283428127) (w 0x24e294809303db 0x29a4376835b0e4e 0xcac19983fc859b 0xbd41768008863b))) (q (q (w 0xcae550842e85eb 0xb321adc8d70599 0x2dc388435d8a32 0x78c14382830d36) (w 0x119c557863306fe 0x38c0fa84cf0802 0xd6c38e85790e26 0xd8e2938b0b0e52)) (q (w 0x1c9c1b188490de5 0xd8c180871886c7 0x1c7458587290802 0x121b1c72706b6) (w 0xd8c3908b1d103e 0xcaa002c72706b6 0xd8e267835b8506 0x1c9a1b2cb0b0e4d))))) (q (q (q (q (w 0xbd41e7436d94c2 0xeac58688830842 0xa3c11d436f8196 0x4f432a423b82d6) (w 0xa3c002871e851f 0x29a438e836d0e26 0x4ac34d40058e4e 0x1c42147c6bd06de)) (q (w 0x1c6c38f828f06b6 0x20fc391896f000a 0x1c74390836d0e26 0x1c9c3798a69103e) (w 0x212438c83650e52 0x28bc39140058e32 0x1458e8721172a 0xbc39383650e52))) (q (q (w 0x1639380050612 0x1c9c53081370e25 0x269c393428f8cf2 0x247414780050e36) (w 0x1c9446b80058e4e 0xec458c8302851f 0xa3e4c0828e8607 0x2bea1adc0b91369)) (q (w 0xa2a1b2c333081a 0xb7c190436d900e 0x135c21289de85bf 0xdd62b18a0c86df) (w 0xdde11280c50489 0x2e62079c0f31331 0x14cc509437f87d2 0x14843b1861a8703)))) (q (q (q (w 0x255c0f28894870f 0x158c0f2c52d0ab6 0xe7e1418a968727 0xea65d085fd1189) (w 0x75e12581bd03ad 0x1ef2125c48d0a41 0x92a1ddc5150002 0xf0e021848d158a)) (q (w 0x19821e2c3970119 0x144c35a43c785b6 0xfd6092867287d7 0xac2201c0bb1271) (w 0xac610e860f108e 0x103603d838b0111 0x104e31e81290d51 0x13b2111c2231081))) (q (q (w 0xe44193442f905a 0x38410b432785ba 0x1d12070c2930452 0xf8a10bc3e107da) (w 0x2fc17542298ae2 0xbae210835a8527 0x2992079c22701e5 0x158c5024147828e)) (q (w 0xa262b18288844f 0xf20b8c47102e1 0x25743d4403d86be 0x26e2c3809a86b7) (w 0xca2158c95d0561 0x14cc174432988fa 0x95415142e98ade 0xd7e004827e84ab)))))) (q (q (q (q (q (w 0x24fa1c8c0ef01d6 0x194436043e3835a 0x21ea167c2cf05a2 0x2bda219c5270aee) (w 0x146439b443b882a 0x112e1d08a308893 0x1c9a138c41104e1 0x105c35a444f919e)) (q (w 0x171458b8aef0f3e 0x2c743e38a830c4e 0xffc58d87db0506 0x9ee157827a882f) (w 0xca2157c8310d69 0xec18080a10812 0x17fc2ea86070c4a 0x2d4c267860110de))) (q (q (w 0xb341a0866f0fc6 0x1ef421a87790fa6 0x19ba01dc78f05ce 0xec3ed40a1859a) (w 0x128424b849d0f8e 0x1e7c386852908ca 0x1ef4415846a8077 0xd043f184cf0f3e)) (q (w 0x2ac2194cb1d0f8e 0x189459144098506 0x21243c744558bfe 0x10d458d87db0652) (w 0x114201dc03b0e1a 0x105c1e582e508aa 0x1f6c53587e3099e 0x1a4a194c3ab1636)))) (q (q (q (w 0xeac1dc83f10242 0x10d440980a70d6a 0x149c40983290e7e 0x2c743e38465086a) (w 0x284386803b0a52 0x2862428b548077 0x44c129876d0115 0x1bc32d83f3021a)) (q (w 0x293c3248693072e 0x104420d8139025e 0x2b2409285c70d6a 0x1f8c14182cd0cde) (w 0x94c4c4411394d6 0x1a4c2e483f1056e 0x63c189812f0bae 0x4bc34943138086))) (q (q (w 0x10f4208c3f10653 0x1a4a089c11306e6 0xc4c16a812f04de 0xa0c0fa848b0226) (w 0x101c3e388f70fb6 0x44e166866f0076 0x1ef43ed81f50141 0x1f1c2e088f70b26)) (q (w 0x1c9c20380431572 0xec16681130cde 0x5ac1cf41138506 0xaba1cfc4730627) (w 0xb34337809f0146 0x24ec1b28a4e8147 0x1f6c48d83351226 0x1ef204cc4350132))))) (q (q (q (q (w 0x1f6c3e384cf0656 0xa0c01d893b103e 0x12157ca6b0fc6 0xadc0508253060e) (w 0x1e3c02185c70b66 0xeac166866f0076 0x28c0fa87bd0d1a 0x44c3cf83ab0132)) (q (w 0x1f8c14182af0f1e 0x10d41a6803b14d6 0x2a3c208815e8087 0x1cfc0c7821d113a) (w 0xec166866f0086 0xd343de851d000a 0xfc455b4005886a 0x2660028b368077))) (q (q (w 0x8ea050c13b0c91 0x156a051c0a90802 0x1d62089c5330846 0x143d78199026e) (w 0x1cba0cccb370d26 0x38c1e0810f01aa 0x6660748a890332 0x66435a8a730399)) (q (w 0x18720ccc0e301d2 0x2a3a11dc0bd0166 0xade07f82af8a1e 0xf841dc42cd903e) (w 0x2643d74365875a 0x1d6414e81988133 0x1e7c06a86b50256 0x3a4539823b039a)))) (q (q (q (w 0x35604c80e31512 0x66648c80191649 0x2b3a073c0bd01cd 0x2194283850f028a) (w 0x5161fd82770772 0xefa0e6c56f1569 0x2504018423b85c2 0x8161088204853b)) (q (w 0x295a208c3af01fd 0x9c0c6441780aa 0xe061998380831b 0x83a1b4c3690965) (w 0x183221ec26b1242 0x273c35344518832 0xa3a22cc27d053e 0x13f40ca445b8c2a))) (q (q (w 0xa3a0cac1eb0432 0x9ac14742198faa 0x117e28d828e88bb 0x118e20784190f31) (w 0xb940d38b930649 0x182c22988c502ca 0x18c250825f0bfe 0x133c141832b0dfe)) (q (w 0x1474147425f88ce 0x12ec5ae879e8657 0x147414781370d06 0x44bc44538f26) (w 0x1409887ae88cf 0x286c34980d50cde 0x11a639f89790fbe 0xf7c13e881d112d))))))) (q (q (q (q (q (q (w 0x1a4c490854112aa 0x4ec324813113ce 0x160c41487db0802 0x10c3d786ed0566) (w 0x11a44bc87df0f1e 0x282235c0d50cde 0x35433786ed11da 0x11e609386b488eb)) (q (w 0x354337846b08ea 0x25e43ef80430f5e 0x28c3f1446b88d2 0x14ac2b687c70fb6) (w 0x19bc386846b103e 0x1f7c02187af01aa 0x1ebc024846912f2 0x11a44bc87df0086))) (q (q (w 0x10e06a870d0cde 0x237a234c4d10cd1 0x43c0446b87d2 0x226034808888eb) (w 0x9fa23dc4251341 0x14d4147447d946e 0x120e28c874c8903 0x9fa242c04d1501)) (q (w 0x12162428487815e 0x28d43ed85190f71 0x10f4162448994c2 0x107c1c042c584d6) (w 0x10f65118aee8703 0x9fa245c3ed1085 0x245c59780e781ce 0x129655388e6892f)))) (q (q (q (w 0x1224254c42d0fb1 0x206c4c782328957 0xa3a135c26b13ae 0x2fc07144ad92e6) (w 0x12ce00087da895f 0x12ee06680c504fd 0xa3a25ec839051d 0x144c3c744bf92ca)) (q (w 0x134e50d828e8997 0x80c107826d1255 0x2c440af82d08407 0x3441ad420f8772) (w 0x35433740d1875e 0x138e000879284db 0xe8a276c0010f29 0x143d744f186c2))) (q (q (w 0x13c227ec51b09e7 0xd0c16743498692 0xeac00380bd0166 0xd0e1d580fe859f) (w 0x207c1a1875d11cd 0xbc50a42cf859e 0x2c7439b82cf0e66 0x15e417b44f1903e)) (q (w 0x195c29384490e7e 0x289217bc73509e2 0x1aaa17bc2f714d2 0x1a1c17b812112c6) (w 0x140e09086aa89e3 0x1d34003835509e1 0x13c628c866511ea 0x22741f8815f151d))))) (q (q (q (q (w 0xbdc28d828f043a 0x23d42414525963a 0x23e448089048a57 0x8743108939018e) (w 0x103409c863e8a6b 0xc2c18d80d10a32 0x2a14397894f038a 0x9fc48283e3113a)) (q (w 0x14dc1988a6b0a6a 0xacc40f821d01ae 0x14942788b1d0a56 0x12068c45f05ee) (w 0x346068831b94d2 0x60a206c2a90305 0x207c0174183852a 0x11f625d847c852b))) (q (q (w 0x12ec23e822508ad 0x13c628c870c88af 0x230c1e745258e06 0x21c2295c2470a1e) (w 0x61e23e827f030e 0xee412383d50bf5 0x220c1e78ad91186 0xbdc1e7c3ab0a4e)) (q (w 0x19621eac10f01a2 0x22143378a610256 0xf5617b83d5017e 0x193c065899d0561) (w 0x251414282b088fb 0xa16003847d017e 0xeac1dc8ad9124d 0xa14147851b0cde)))) (q (q (q (w 0x193c17b80cb0386 0x14aa142c3d5059e 0xa5e0658605052e 0x61e0c383b308ad) (w 0x34417b8297079d 0x2b641fb8008852f 0x14a40c383ab0772 0x220c214858a830f)) (q (w 0x12414742cf8a4e 0x70c0c382ce87ab 0xa5c06882f7079e 0x4f409389a4830f) (w 0xa5e185889c8387 0xa12167c12b0d49 0x1f520e1c1870386 0x60e10e89050306))) (q (q (w 0x32c530851b08f1 0x70c0c1828f050a 0x61e00382f7030e 0x14743ca802f00e5) (w 0x1ce40f8187163a 0x1c0c40f802f09e1 0x60c20b41c38dfe 0xa1640f802f000e)) (q (w 0x149c20b853b041d 0x1984201889d045a 0xa140c1821d0092 0x60e14781c3000e) (w 0x23cc28c80ad0e99 0x1c2b6821d081a 0x70e09e8758815b 0x248c2b680ad04da)))))) (q (q (q (q (q (w 0x1cc1478183000e 0x34417b8b1d030e 0x2b628c87a280e7 0x1e4c05682950f5d) (w 0x14a414b84568307 0x1e8c19581830756 0x1cc0688b1d05ee 0x34607d810480e7)) (q (w 0x43202ac05500e5 0xc341dc40738fa2 0x41628c868681f7 0x8c20c1c45f0fc5) (w 0xbc0c141878442 0x63c40f88590f42 0x2c941dc415782ae 0x236a0abc1570046))) (q (q (w 0xcaa0c1c18f005e 0x2a2c33840498092 0x161438787b10092 0x55c1da80ff163a) (w 0x179a107c81f0f7e 0x55c21a858b07f6 0xc5c45942318eb6 0x8c43d8428587c2)) (q (w 0x55c40f83b5050a 0x29120abc3c1041e 0x1e8458e820f805e 0x149c40f87bf02ae) (w 0x13a445b891a82af 0x63c107415782ae 0x55c473420f8f7e 0x2c74107870e82af)))) (q (q (q (w 0x55e40f81570f42 0x8ea07dc0fb01fd 0x221a107c009061a 0x8ee331823194d2) (w 0x13ca142c5190d55 0xbde3d182978a32 0x14ec18343b59616 0x1e4c29388590756)) (q (w 0x1474147881f005e 0x2c7405684f30f46 0xf3c53484fc879f 0xf3c049828e879f) (w 0x1a7a049c0070476 0xa543a4423b8246 0xf3e3ac8b1d10b2 0x8ea20bc4a5051d))) (q (q (w 0x1d241d58ad90172 0xf9c1fb802f138a 0x170c049881f163a 0xf3e2418759079e) (w 0x113a22bc0b913a9 0x11e6530844f81aa 0x7b416643cf879e 0xf3c0f6cb1d08be)) (q (w 0xf3e13480f8859b 0xb3432c8a610cdd 0xb3616686650a32 0x221219fc3ad067d) (w 0x8b414741ed83da 0xbe422b8bb8845b 0x2c743de802f0f2a 0x199404982cd03da))))) (q (q (q (q (w 0xbc56d879488bf 0x7b458e87bd13f2 0x2ee222fc81f08be 0x199422f809305d6) (w 0xa543ca445f859a 0x7b458e87bd08be 0xa5406a832a852b 0x61419c40d583da)) (q (w 0x7962b081e4830b 0xcae09581370ce5 0xf9c46982f908ae 0x239c42c8adb10be) (w 0x35416680930756 0xa3c12980f888bf 0xa0c28e84530b4e 0x7d4293856102ae))) (q (q (w 0x1e043cd847f06f2 0xb2c22f802f0dfe 0xb34049843501aa 0x35614a8055163a) (w 0x2c7401788590cc1 0x3e606a81ed0cde 0xb3407c83fb1785 0x35404981ed0cde)) (q (w 0xab408d4093903e 0x1f4416340d580f2 0x3ac06a80f9861e 0x3bc59e80f881ab) (w 0x2a452f40eb8a66 0x3e6004833a81df 0x2c920abc33f001d 0x9fc0afc3b902be)))) (q (q (q (w 0xbc14b41ed9622 0x61214ac7930f46 0x343e8827304c2 0xb1e0988104830b) (w 0x143c0018b1d151d 0x4120f6c3b903da 0x7b414742cd825e 0x21c0df807483db)) (q (w 0xb342414075811a 0xfbc27983f10126 0x3c1af41bf886a 0x6fe47a81be8677) (w 0x24a106c20d0f25 0x2c7402180ad058e 0x10e0df83cf14c2 0x22f4342812f0e95))) (q (q (w 0xc07f42c78126 0x2b6457a8427019e 0xb1a067c3ab05f2 0x207c0f68043037e) (w 0xffc57a42c7851e 0xf3e09e809286bf 0x28ea229c1250d51 0x24c14a845f827a)) (q (w 0xfe4198833b019e 0x10c16383fb07d2 0x15411a81ed037e 0xa3c58e809301ae) (w 0xf9419d4043903e 0xcea02ac3f31716 0x1a41d240138026 0x33e0018391020e)))))))) (q (q (q (q (q (q (q (w 0x6fe26e84251129 0x10a07cc00f01f1 0x15e44b441ed8a3a 0x4a14ac3fb0596) (w 0x2f8c163c3e707ee 0x149c2bb87a28597 0xe4609886868677 0x24e19d8093052a)) (q (w 0x24c3a683cf0675 0x146c021409383da 0x10c0f687bc8087 0xe3c00940438126) (w 0x7b624487468127 0x29a4002884910f1 0xcee28c8004852b 0xf321c7c3f11621))) (q (q (w 0x16ea1d2c3b30186 0x32430443b3825e 0xfec55b43cd8186 0x138402a810c879f) (w 0x104047807900f6 0xa3a020c0690036 0x29c4147426984d2 0x231c530870c87cb)) (q (w 0x1fbc1b3889487e7 0xbb422b43f7884a 0x214014825688af 0x95e1b4806d119a) (w 0x27cc170837f0b55 0x2b821bfc30d00d2 0x126c2c5447d8756 0x12963f4828e88ff)))) (q (q (q (w 0xc0e199841f0605 0xee2110c221051d 0xabe147815f055e 0x532199c905051d) (w 0x9cc147414d8afa 0x56e0ad828e84e7 0xa3a115c22b051d 0x1f9c147422f845e)) (q (w 0x99e133828e89c3 0xa3a119c233051d 0x57414744f18fd6 0x87610e828e82bb) (w 0xa3a10fc21f051d 0x9dc147426184c2 0x9d613a828e84ef 0xa3a295c599051d))) (q (q (w 0x21a414745358b3e 0x15063e8828e8a73 0xa3a2a1c89d051d 0x24a4147454792a6) (w 0x1536416828e8a97 0xa3a2a7c60f051d 0x224c147455191ca 0x15fe44c828e8aef)) (q (w 0xa3a2c1c5cb051d 0x1cbc1474587928a 0x164e4f6828e8b23 0xa3a26ac4d5051d) (w 0x23cc147459593ce 0x1666476828e8b2f 0xa3a2cdc621051d 0x248c14744c18982))))) (q (q (q (q (w 0x167e3c4828e8b3b 0xa3a2d0c989051d 0x264c14745a3924a 0x25e04b828e8b4b) (w 0xa3a2d3caab051d 0x1b241474147828e 0x16ae594828e8b53 0xa3a2d6c85b051d)) (q (w 0x1edc14745af96ae 0xd6e1ad828e8b6b 0xa3a2dcc947051d 0x2b5c14745bb9096) (w 0x170e2ec828e8b83 0xa3a187c30f051d 0x215414745c7909e 0x172e501828e8b93))) (q (q (w 0xa3a2e6caad051d 0x2d7414745cf970e 0x174e571828e8ba3 0xa3a022c045051d) (w 0x1184147452f8a5e 0x26e04d828e88c3 0xa3a0a9c153051d 0xb8c1474307860e)) (q (w 0xac6158828e85c7 0xa3a217c42f051d 0x2c9414745d79466 0x5160a2828e8bb3) (w 0xa3a0ccc199051d 0xb14147426d84da 0x61e0c3828e858b 0xa3a2edca73051d)))) (q (q (q (w 0x354147426b84d6 0x3ae075828e81ab 0xa3a0c2c185051d 0x57c14742b7856e) (w 0x836106828e82bf 0x4a039c073051d 0x2f32147c3e907f2 0x12004c00f0012)) (q (w 0x36c3ef43e98fea 0xfa653589d907d2 0xc3a049c3830125 0x1121c1c54111fa) (w 0xf5c07b45df8b92 0xf5e43789b281ef 0x12640e5892f0abd 0x141c1e88ac109ba))) (q (q (w 0x72e17983cb0a16 0x19b22f0c3ab1375 0x12ac3aa45e781da 0xeac0d980128bd7) (w 0x6ce42c83ed07c2 0xfb648b848501c5 0x1216299841f0aad 0xa36202828d0aa5)) (q (w 0x27aa068c0d10219 0x1e52202c2150ae2 0x3a21aec79d06ba 0xbf6184833105fa) (w 0xbf43c0825f0f29 0x28bc585879b0f42 0x10c3cb8a510f3e 0xac212fc7490f3a)))))) (q (q (q (q (q (w 0x1ccc43f84ad0526 0x294453142fd84be 0x1e0217ec2fd0f3a 0xc622a9c79d138e) (w 0x282c1c6807d09b6 0x1941828799040a 0x15041fc81030bb6 0x3a4544856904c2)) (q (w 0x149c1f2833f055e 0xbf41ae80430da2 0xc243cd887f0f3a 0x40e09b868280fb) (w 0x1f61ae879300fa 0xa1c3fb816b0b7d 0x27c14988090e66 0x154c07189170f42))) (q (q (w 0x1e5c3cd807d0f02 0x1bfc1ae87930086 0x202203ec79d05fa 0x1e0407189170256) (w 0x4d2102c35d0f26 0x814184807d09d2 0x1f617e879d0086 0x1e7403e81470e91)) (q (w 0x1d24531851b10c6 0x6e203ec79d00fa 0x87c19c41358a3e 0x6e64db807c828f) (w 0x8163cd85cd0659 0x1e6409384230d4d 0x812130c3991626 0x832102c7490a2e)))) (q (q (q (w 0x8363308517086a 0x157423184c312f1 0x8343c9857109fe 0x148430d85c508b2) (w 0x140423286610e66 0x4ec31d420d8ae2 0xe54231426184c2 0x9862ae82610f26)) (q (w 0xa7c0778135070d 0x1ccc2b8826104fa 0x27c40ca42618cc2 0x1b444a181350f2e) (w 0x8320cac6ff0e66 0x836330819504c2 0xa7c28b82190581 0x4d40b58aff01de))) (q (q (w 0x133426884d90f2e 0x81437f8195041a 0x1d242b886d10e66 0x3be0dc86610f36) (w 0xa6426885170b5d 0x4d453b832c826b 0x54419641358532 0x15c409a81ad09b2)) (q (w 0x4d607787490f36 0x4d420285170b85 0x1e6c3a486d101de 0x3bc293879c81df) (w 0x3be3cd87490ae2 0xff209ac9b70f39 0x2843374151868a 0xebc1d680f88143))))) (q (q (q (q (w 0x6562718b4681f3 0x144201ac0330069 0x29435942058442 0x8361518558814b) (w 0x98629d84fb0aed 0xa4e296855516fd 0xf6214cc56f158d 0x26fc00942af87f2)) (q (w 0xb061d588331482 0x1bda17ec3f10771 0xc5438583f3026e 0xc165ed85d10cee) (w 0x1c2c1828a690e01 0x26da182c525062a 0xd6411643158002 0x4bc0bc431987de))) (q (q (w 0xc6413b800102de 0x6ac0b380010286 0x1e5428a825e8287 0xb420b7c1670286) (w 0x57c3598b1116ea 0x5e61f78a690772 0x29a43f084b101b5 0x50c00381790ee6)) (q (w 0x50e0b7800102de 0x50e0a185170292 0x5520a4c40b0751 0xc540a18309005e) (w 0x50e0548408805f 0x55610e85c90481 0x2e6a0b7c5130cd9 0x5e6335862912a2)))) (q (q (q (w 0xc12024c0490f29 0x12433041ab945e 0x1a0a024c51f00fa 0x29a42e887930262) (w 0x21fc28f807d0cc2 0x7e61be81f884bf 0x394014c029120d 0x6a41824315817a)) (q (w 0xc6613482328353 0x8ba196c50d0459 0x15f416243398442 0xc5618a8416858b) (w 0x9421acc04b04fd 0x14241164251843e 0xdf60b5862286bb 0x2a24074801904fd))) (q (q (w 0x26e12e809a870f 0x2a2448b84d504fd 0x2a24032438d91c6 0x1961c680e90332) (w 0x1940748051056d 0x6641ac4065871a 0x1941c680e90662 0xade289869080cb)) (q (w 0x1f821acc47306f9 0x12c182437d8a26 0x10c05988ee8097 0xe664c1853e871b) (w 0xf66032851b08f1 0xc121f2c51700c9 0xf945e841a5834a 0x13fa1f2c3d900ca))))))) (q (q (q (q (q (q (w 0x2d14264814d068a 0x1eb453b836f01c2 0x121436a89430086 0x1eb45a384d10ae2) (w 0x6543d6414d8086 0x14aa0a6c14d0086 0x26fc17a434582b6 0x150217ac3ab161a)) (q (w 0x8740f8824102ea 0x1a4028808487e7 0x2ec05881df0d46 0xa8c1f989150482) (w 0x8b42a782b10a82 0x8d42a685cb0c5a 0xfe60038549043a 0xc3c03480191529))) (q (q (w 0x3042a1854f0cba 0x8742cd84a50482 0x164404240198556 0x442202c1d507fb) (w 0x2f0a088c42b061a 0xfe444886290032 0x1c09b812b027e 0xf8c01840198566)) (q (w 0x5ba1fcc21d045a 0x198c21b826d14d6 0x62c122416f8032 0x102610e88a70552) (w 0x1b429581bb130d 0x6ee10e82a304e6 0x1dec08583db0abd 0xe5c02a84e5001e)))) (q (q (q (w 0x256404382110716 0x42e016802700da 0xa641d088a1001d 0x2341c5800e8423) (w 0x3c4108821b078a 0x42c25b81b704a2 0x9c01681810a82 0x87420481bb0492)) (q (w 0x3c632682b3000e 0xf14046838b02ad 0x76c1ed88a88217 0x41c3fe877b035a) (w 0x2c041839700e6 0x14cc007408387e2 0x86c0ed83711152 0x1b4037877b140e))) (q (q (w 0xfc40858083010e 0xac0198025001f 0x193415980070057 0x484094862901e2) (w 0x64331816f0c9e 0x1b419b80d08107 0x1972043c1af04e6 0x23ea068c663071e)) (q (w 0x20c33180d104f2 0x193400c866301e2 0x193c09486290242 0x244128408382de) (w 0x13c41ae81b70cba 0x12941f98175010e 0x34632685c902aa 0xa8c104815b05a5))))) (q (q (q (q (w 0x3440bd80470482 0x48409486290106 0x1c10e816f0c9e 0x8740ad822e8107) (w 0x2c4256827e81a3 0xb8c00380d10b06 0x24b42da40d18106 0x29e435140f18b0e)) (q (w 0x18b407880bb0162 0x20c2a681330242 0xa14136410781a2 0x42e2a686730a72) (w 0x2ec00a875f04dd 0x3a40abc5db0162 0x20c083800702df 0x90447080308303))) (q (q (w 0x21c02882a3122a 0x1a1431e86e100d2 0x87405d80b10302 0x42c094854d000e) (w 0x6404180d1020e 0x6604180d101e2 0x19cc041c2ab0949 0x34600c812f024a)) (q (w 0x3c60c582a90949 0x9cc03683f10219 0x3c4124806d8546 0x34425a86990296) (w 0x3c600c8125043a 0x87425a869900d9 0x9c016800e80db 0x3c40368249006a)))) (q (q (q (w 0x87425a814b0d32 0x34400c81250566 0x12943bf85c8801f 0x1aa2007c0d1001e) (w 0x49409e800f0106 0x1e41fe400f8032 0x31c10e8a9f0316 0x8741208b7700d2)) (q (w 0xfcc278402d8556 0x1aa45bb82ab005a 0xc3a016c6850c7a 0x7c41208175068a) (w 0xd6155821d07e6 0x46c4fb81010779 0x77c28385d706ba 0x90414e80311192))) (q (q (w 0xaac06380c1006a 0x3c016821d083a 0x4e409e8125025e 0x106458a40318032) (w 0x25432d83dd0012 0xac47d86a30122 0x5d40aa40098d32 0x8741f880090b2e)) (q (w 0x52c13c86990566 0x4bc007802d0062 0x35c09c813d024a 0x29ac15b40098032) (w 0x2433984370d26 0x494097800f005a 0x2600c8139027a 0x4bc34885130d25)))))) (q (q (q (q (q (w 0x3e0048043086e 0x19b400cc51304d9 0x10c21b800f0057 0x285c59e400f8012) (w 0x265c02083f100e6 0x2ce2016c0eb00d2 0x1922018c4370086 0xc4003841d005a)) (q (w 0x107423482ab008a 0xac09c82b3086e 0x10dc060827f001e 0x87405b82ab007e) (w 0x1a9a007c0090086 0x10c09286b308ce 0x1c1a015c00f0012 0xac016c66d0a26))) (q (q (w 0x10d400480430a92 0xe1c2e7402b81fa 0x874003802b081a 0x1c2cb402b8012) (w 0x8ca01ac40d0063 0x10342a08337038a 0xac00885df043a 0x484327402b8012)) (q (w 0xfd4326403f825e 0x4840b74041807e 0x116007802b0082 0x1a8c0998a790c59) (w 0x112036c0410b96 0x100c058806d000e 0x87411a802b0082 0xae00780090a92)))) (q (q (q (w 0x16842a5843903b1 0x103448f85410ade 0x11603485df043a 0x10c2a481250059) (w 0x2fc01f84350012 0x112016c00f0056 0x1a64351814b010e 0x334020802d0c9e)) (q (w 0xac05f8415018a 0x3e00482b3001e 0x224435481250cc5 0x2410e80348057) (w 0x1d4c09086848013 0x8d406b854d0656 0xb6004800f0a92 0xd65e18abf0cc5))) (q (q (w 0xac40078009005a 0x14431640098566 0x3e33986a30266 0x4a400a80510c55) (w 0x3a4058800f0242 0x3e4b180e31512 0x3f4003815701c5 0x1a8a007c0e9001e)) (q (w 0x104a00ac6e10256 0x2c400a8a7903a6 0x3e00780b70176 0x3c00ac00906b5) (w 0xb6c13c8660801f 0x3c08781250056 0x144c2e886b4805b 0x24240c9402d805a))))) (q (q (q (q (w 0x186c00e85b7010a 0x7541de852105a2 0x20d4033816503be 0x9044fb83050b4a) (w 0xa9c0a780c707e6 0x8bc29a822d149a 0xfc412e859703de 0xb4007821d078e)) (q (w 0x4f431e402d84f2 0x4fc331403f8c52 0x161c2cb40458272 0xac10e80cb0efe) (w 0x1012028c00f005a 0x9042cb84ad00f2 0x19e270806916c2 0x1441e3813d0329))) (q (q (w 0x1972016c02d001e 0x14610e800700ce 0x4f436a806716ed 0x5406380c100a2) (w 0x8740158045007e 0x1540674051801e 0x112c1c58397073a 0x9fc03c8069002e)) (q (w 0x90406080c703aa 0x165a00bc21d054e 0x5e00b8007043a 0x15635981250cd9) (w 0xccc13b82850009 0x14400b8055024a 0x19aa033c00f005a 0x8b412981f715d6)))) (q (q (q (w 0xa1c0218667043a 0x193c3388055060a 0xb4028801700ce 0xc02034c009001e) (w 0x10c333806d8816 0x198425684ba80e7 0xa5458d866b00e6 0x19c327867100d2)) (q (w 0x3c004801700aa 0x197a00bc051005a 0x16cc49d886f129a 0x59426381910cd6) (w 0xc14120846d03e6 0x12b45b0814f0cca 0x19742a78543000a 0x31c06086610ba6))) (q (q (w 0x4a4333864f0196 0x19b433886290086 0x3c004821d000e 0x5c028802d01fa) (w 0x14e419d863e80ab 0x5c02a81390c8e 0x5600a8051005a 0x5e348812f0cd9)) (q (w 0x1c404588410a55 0x93c08b841b16ce 0x345b080c70016 0x912016c0770542) (w 0xb41978075004e 0x1dc0638003043a 0x227c1b68612804f 0xe841ce868f0d02))))))))) (q (q (q (q (q (q (q (q (w 0x6f40e4808a805b 0x1a2403b802d004e 0xd409783b30d2a 0x240068b6104fa) (w 0x104063821d1272 0xf1a006c00f002a 0xd40068027814e 0x3600780150082)) (q (w 0x199c335825903ed 0x1416686710c9a 0x149c53483050b02 0x3400b824502f6) (w 0x24e401a800904fa 0x5402080c7043a 0x10406384a5001e 0x1a0a006c00f002a))) (q (q (w 0x32c252402d8002 0x1042898693005a 0x146097800f002a 0x144053802d0aa1) (w 0x104159821d025e 0x9c0078015006a 0x3c00a80350082 0x29a42a883f8804f)) (q (w 0x19742568043043a 0x24159835b0182 0x5c00680350082 0x260078015004e) (w 0x4bc53481050009 0xd401380170012 0xf52004c00f002a 0x4399400d8782)))) (q (q (q (w 0x107c2128012801f 0x9e4248304802b 0xd42016c49f0609 0x11401f404180ca) (w 0x1160218afa807f 0x2ea2028c4250395 0x10c4fe4055843a 0x4600880d480cf)) (q (w 0x982034c04304c5 0x127418240718a7a 0x1d6103830480e7 0xc1203bc2090609) (w 0x56c18240838416 0x22e0fd8304810f 0xc12048c2130609 0x12841824095842a))) (q (q (w 0x3062498304814f 0xc12063c4990609 0x7f418240cf83fe 0x17602e830481a3) (w 0xc12031c0630609 0x14c182405780ae 0x11e023830480a7 0xc12027c04f0609)) (q (w 0x66c18240d582ba 0x3c60ba830481d7 0xc1207ec1770609 0x5f4182410582fe) (w 0x16e02d8304820f 0xc12085c19f0609 0x68c182410d82f6 0x45e0d08304821f))))) (q (q (q (q (w 0x62208dc1a70609 0x63c0c54129831e 0x52e0c781608267 0x12f20a7c18f094d) (w 0x23a0aac5710ec2 0x55e035807700a6 0x56e15684df00d1 0x10c33383d90e9d)) (q (w 0x20c06781b682bb 0x18c01683248107 0x3ac569827e82c3 0x132a075c0570096) (w 0x29220b2c7810002 0x433740d181a2 0x5d61f0801282df 0x1d2a0bbc30d156d))) (q (q (w 0x2c413f414d829a 0x2d4243417b8176 0x5f62b6874a816b 0x13cc2b08bd70b59) (w 0xebc486827e82ff 0x3542a141818a1e 0x62e28c83408313 0x28d40c7c14f0a51)) (q (w 0x64e172835e8323 0x8ca0a4c2e70291 0x604542419b81aa 0x2a8c13f419f8a86) (w 0xc2c2a141a19216 0x69e00d88e68347 0x4ca014c0250051 0xddc0ddc24303ba)))) (q (q (q (w 0x9120dec225018a 0x1b8405882250376 0x6ee021804d00b2 0x1b8405880eb0a51) (w 0x3ae072804b00ae 0x5240e2c18b0f61 0x1eac07580b70d52 0x1e943d1852900e6)) (q (w 0x3ae1ec874b0086 0x1ec40b884cf08a9 0x1cd41ec874b0316 0x10c3d2878301d6) (w 0x1eac0d58b3081d7 0x3a2075c7a301d6 0x88c08d414980ae 0x3aa0b8c247048a))) (q (q (w 0x2c2c59840eb804e 0x1eac1b181c48317 0x3ac1ec874b0936 0x71602187a50f46) (w 0xea41b982e505bd 0x133c205828703c6 0x1b84354818b0f62 0x1cd405d80b1016e)) (q (w 0x119402187a5038a 0x126c3d581f50f46 0x3ac1ec874b0a52 0x8842d440b181ca) (w 0x1aa45a487a30a3a 0x9fc1da87b10ee6 0x1340dd80590e6a 0x53a026c0eb0162)))))) (q (q (q (q (q (w 0x3ac0218529132a 0x27c2f14059809a 0x1b54217835b0d52 0x1643d883d90e96) (w 0x38c04f82d680b3 0x1e0c07580590e6a 0x146c02187a5009a 0x14a42ba814e80b3)) (q (w 0x1643d780b18a4e 0x13602180eb009a 0x1eb402cc3c10329 0xce413f404d809a) (w 0x2de02580570216 0x21c5bb8b610949 0x1aa42a186d501aa 0x16743d883010816))) (q (q (w 0x1eac02187a50daa 0x2f5c01387830356 0x3960238a588177 0x152075c1710349) (w 0x156133821901e2 0x8ca085c41f1401 0x6fc165417188ba 0x105421d872c8317)) (q (w 0x10540e88af4832b 0x1f1c203873e834b 0xee457081748377 0xf84207844082eb) (w 0x7161c48012837f 0x726138841b0025 0x110c21f83e10125 0x106420780128397)))) (q (q (q (w 0x2120e8c25b0396 0x209c0f5808d0692 0x1772046c4cd03ce 0x14aa025c04b00ae) (w 0x3342da41d3810e 0x9d40e940cd821a 0x756026879283a7 0x10a415580cb0071)) (q (w 0x32e02983cc8073 0x1d3c2af8b73011a 0x22c18741d98eaa 0x22e14f82bb00ea) (w 0x90411680f10aed 0x74e10e81d304aa 0x45e11f81d7022d 0x75e35a81270cdd))) (q (q (w 0x198a045c2690115 0xc8c00941d583aa 0x31c03183b100a2 0x2bc025405185e6) (w 0x16c13f40af81d2 0x32401b405b809e 0xde17f8105008e 0x208c28280830361)) (q (w 0x304268841d11aa 0xf5a041c56f05d2 0x30604f83d105ca 0x171411e894909d5) (w 0x6c60b585210c36 0x76e4f281270cb1 0x6c20eec94b0455 0xe0a060c4770182))))) (q (q (q (q (w 0x19433241b1855a 0x216429d831483bf 0x147c2c7851703c7 0x4c1fb801883e3) (w 0x145c47388590696 0x7c418180d70756 0x5417a8af483e3 0x25e400ac007161a)) (q (w 0x32417d41f183e2 0x145c29780348193 0x7ce0f8851f0b1e 0xfec34f81b103b1) (w 0x22f409381db0c6a 0x148430b860b0276 0x1d2c3a3865906f2 0x14b428b81f30eaa))) (q (q (w 0x1c2a4851f0b1e 0x2f0a0d8c44503e2 0x7c40d885170b5a 0xa9403b88cc83b3) (w 0x156c2ab807b06c2 0x9fa03dc0071426 0xb62023c04700a6 0x76609e81f103b2)) (q (w 0x2d1a0f9cb271421 0xd401f807b0a5a 0x198c14086a90852 0x186c2e281d90e6a) (w 0x6c422281f10a42 0x234065811c80f7 0xde43a7855d03ce 0x2363a587470eaa)))) (q (q (q (w 0xa9403b825703e5 0x18d434f808d04fa 0x4ec45e812703b6 0x186c30b85c50c16) (w 0x1d2c39586590a42 0x152422281b100f6 0xc8203dc1f1000e 0x544429827f009e)) (q (w 0x20341db833d051e 0x4c16e80070756 0x32e2c78381011b 0x147c03d85e1002a) (w 0x1c28b81d280f7 0x1ec28f858f02a3 0x43425180ea8363 0x147c11b80bf0052))) (q (q (w 0x1ec0d880390056 0x28240a8807a8053 0x147c06540298052 0xa601480150bc2) (w 0xdbc1c983e70025 0x1bc072403986ea 0x1be1bf801304fe 0x272c03dc5170031)) (q (w 0xa40ca8af506ce 0x159c52140cb8756 0x145c289804081cb 0x692065c5490196) (w 0xca43ac40eb8ae6 0xd9c4e582790a26 0xeac014819515ea 0x49c06540298196))))))) (q (q (q (q (q (q (w 0x159c1fb80e482a3 0x54435a40e58756 0xa407280eb0f5e 0x386070855e82a3) (w 0x1a4a0a8c51302a1 0x32c3d781958262 0x54404580e501d6 0x144c00380290a2e)) (q (w 0x14cc22382048053 0x145c406808d10a6 0x6cc2f080150796 0xa600383ab0052) (w 0xeac57282c70771 0x1c2b3818a8117 0x640458028811b 0x35c01540cb8a2e))) (q (q (w 0x6da075c0cb01cb 0x1c0798187010e 0x1e0c0fc863c81e7 0x148430b860b027a) (w 0x1eac1bd878a82a3 0xe8c0ab81510c8a 0xef417082d515f2 0x78425c80f304fe)) (q (w 0x3ac0ad8afd0aee 0xa44d683ab0a3e 0x148430c85d50a2e 0x54600382c70196) (w 0x7ac1d1808f0c69 0xb8400f801b0276 0x12e413f84f5077a 0x2bf42bb81e101e6)))) (q (q (q (w 0xde4093869f02b6 0x5443a387550e96 0x26b41d5851f058e 0x185c30585170052) (w 0x6e00380cb0a42 0x2824065813d168d 0x1dc042401b8036 0x9fc1d3805300d6)) (q (w 0x45415280c306e2 0xbe41e984dd0192 0x1a40758053800e 0xa44d6801b09ba) (w 0x49c3a5406b8756 0x1a4029806b0d3e 0x26b41d5801b09ba 0x51a00dc0cb0052))) (q (q (w 0x8b4196810505fe 0x9a414785a7010e 0x14e00383ab0632 0x21c1ae84dd01c1) (w 0xa418c826900a6 0x144c0ca40538a2e 0xa4029808d00d3 0x6c04680cb168e)) (q (w 0xc5c0ba401b8052 0x25d400d40538756 0x6e01489ad00a6 0x1c00d803912f1) (w 0x1cec06087c28037 0x239c17282d5115a 0x1754309848d15ea 0x14b400d824b0c32))))) (q (q (q (q (w 0x6a014c51704da 0x3628b8029001a 0xa628b808b04d9 0x4f43ac85d11179) (w 0x3628b800d0052 0x3401c81c304d9 0xcaa006c0070a2e 0x197a014c805134e)) (q (w 0x1e3c3a3802907aa 0x145c00d83c1001a 0x15240048b62801b 0x6c56683c107aa) (w 0x1ae1ea826c8073 0x3628b80390019 0xf0400683d50081 0x3628b801b0a92))) (q (q (w 0x341e582f500d5 0x145c00d83ab0782 0x3659f8513000e 0x239c16a83c30031) (w 0x2bd428b8a5d05ca 0x6cc265801b001a 0x4a006c00d14ba 0x34212841f15b6)) (q (w 0x18c193400d92f2 0x8ec33e4019805a 0xdd423d401b8656 0xb2201cc0070726) (w 0x10c0c740418086 0x1de0a7852280d7 0x2e021800b0379 0x22fa042c51b03ad)))) (q (q (q (w 0x287401c408b87b2 0x5dc13f403986de 0xeac0f78a0f1482 0x23e00381b6811b) (w 0x17d2060c0070521 0x1c2a040c3800e 0x32e00384bc8193 0x15da070c0070545)) (q (w 0x1c2bf40eb800e 0x416003863681e7 0x116a08ac007097d 0x1c2d14147800e) (w 0x55e00385c082a3 0x7a20adc007061d 0x1c1444175800e 0x62e003849482ef))) (q (q (w 0x11820c7c007091d 0x1c2ce41a5800e 0x6de00382a48363 0xb120dec0070725) (w 0x1c10141c3800e 0x75e003859883a7 0xe0a0ecc00706a9 0x1c10641db800e)) (q (w 0x79e003829283c3 0x1c20f2c00703c9 0x1c4294071800e 0x73e00381ce83d3) (w 0x45a0d0c0070341 0x1c02a4117800e 0x1e003808280ab 0xeac1cc83f7058d)))))) (q (q (q (q (q (w 0x30415f40838a5a 0xe14176816083d7 0x30c03a81ea83df 0x3fc023808880eb) (w 0x1141d2803d06d2 0x2441d580430796 0xa3c588806e807b 0x24401e84270842)) (q (w 0x146c53080a10d26 0x2f445308131010a 0xf65e88a611112 0x10d452b404793ba) (w 0x11e01e8bd1008e 0x269c037c1370c99 0x2224023803d0cb2 0x1584041403d808e))) (q (q (w 0x2f42023c03d17a2 0x11c22f803d0ada 0xf40238888807b 0x2f4201ecbd100d6) (w 0xf427e803d0c22 0x2c2c040403d97a2 0x12e02580e8808f 0xf601e8bd1071a)) (q (w 0xf2041c39f17b1 0x9c01ecbd100d6 0x9c5e8408597a2 0x1ef4530874c8113) (w 0x2f4428d80a18a3a 0x2f741cf82c88187 0x7c602181eb97b2 0x1cfc09582c10d39)))) (q (q (q (w 0x269c33941f38a36 0x23434941f78582 0x146c09781f70d6a 0xb04337408d8256) (w 0x4ac046864f0a36 0xf404281f103e6 0x114a042c0c317a2 0x30c04281b30582)) (q (w 0x2145e884fd007a 0x2340d98662811b 0x202042c085007a 0x5601e8085002a) (w 0x20c2248b0d0e7d 0x115c1758013095e 0x21604580270082 0x214257812b0d39))) (q (q (w 0x22c01380410106 0x20c0d98734810b 0x214013808b0082 0x12bc5e8803d002a) (w 0x2f440238bdd002a 0xf60398528802b 0x6a2020c43d0d3d 0x52023c10f031a)) (q (w 0x560408bd1144e 0x26f2039c167143d 0xa3c0e9408386d6 0x2872042c93d0452) (w 0x14b40de855709ae 0x228c047408b8ac6 0x3e426c8201088e 0x1b9c1b588a5143a))))) (q (q (q (q (w 0x2361ba85630a5a 0x79c11381771439 0x22e045808d01c2 0x2363ef81670ead) (w 0x1a2434a8b950d01 0x50c39a40c38d1e 0x192c02e80e8821f 0x29c291405d8ce2)) (q (w 0x19941ec874c814f 0x2f4409881370a3a 0x2860508bd08287 0x50e5eb81430c61) (w 0x50a0bbca6909e5 0x50e28d8bd10636 0x29a03ec07d0cc1 0x97c3cf40a78b0a))) (q (q (w 0x6a646e804a831b 0x1e943e3813d0cce 0x2e542de41bd8086 0x1e0c05d810e83a7) (w 0x282087c1bd03a6 0x2b9c45241d3827a 0x1aa42f281b70bfe 0xffc05481250792)) (q (w 0x15840f282010e6a 0x1ec405d82e708e2 0xfec08781d30f06 0x6340a180a1037a) (w 0x224467801517a2 0x1adc08c804a8113 0x12e1fd81e50ce2 0x203c11c84b90569)))) (q (q (q (w 0x179402e85c50c16 0xffc1e4813f0bd2 0xb9c1fd812b0096 0x2a61bc8b9508e2) (w 0x22940f081b70d39 0x12e430384ef099a 0x15844078a9d0402 0x4ac09f805d0a5a)) (q (w 0x11c45ca83790152 0x197a054c3fb05ce 0x2ee04481430352 0xd4c06880e3007d) (w 0x37c2158013068e 0x15840ba83fb101e 0x38c01540d18a5a 0x4fc025805d01a2))) (q (q (w 0x2e54054809f0256 0xac01380ba8057 0x2f440a1818d037a 0x28400a808903aa) (w 0x12e05780e28057 0x19bc025812b0d69 0x5404481d50056 0x2c2c0f5402b8142)) (q (w 0x15844b4404b8086 0x2260e98bd680bb 0x1aec35689630e71 0x1f2454d80430256) (w 0x10c33389690ac2 0xfec00a81d517a2 0x258c352409f8286 0x2232054c65f0e62)))))))) (q (q (q (q (q (q (q (w 0x75409580a90316 0x2be0a1839f002a 0x1a7405dc18110bd 0x2a41e780af0c9e) (w 0x7540a1839f0256 0x634050802b013e 0x2a6044801517a2 0x2be1fd805d0f21)) (q (w 0x17433880bb0e81 0x2a405783cf0096 0xac044814307f6 0x13d2025cbd10142) (w 0x203c1ff84b9036a 0x2e541bc818303ca 0x27c239804b0612 0x2f440c6814307f6))) (q (q (w 0x2240ea802b03ea 0x2f7446780a1002a 0x5628d8bd10636 0x193a015c1c70f91) (w 0x1cd2025c69f07b2 0x289c00a405d82ee 0x9fa00ac08117a2 0x9c32f40818822)) (q (w 0x27e07882408113 0x1e7a050c0ef0f41 0x1ec2054c7e3001a 0x712057c793001a) (w 0x43d740bb872a 0x3e007873e81a3 0x1e5206fc0ab0eb1 0x1f72077c7bf001a)))) (q (q (q (w 0x722078c79b001a 0x52087c1cb04b6 0x15bc0e840158a2e 0x7e00f81628233) (w 0x50e23582af0025 0x114419a81bf0025 0x2fc1ad41638ade 0x540f18526817f)) (q (w 0x16342d6810282eb 0x5de00a84350a92 0x60600a8277159d 0x5dc3d0852d0206) (w 0x185c3058a290972 0x123428f83790a42 0x2ac000879b08ea 0x16342d686848207))) (q (q (w 0x4bc09e8a5d002a 0x5de159800d0a3e 0x9dc42f850f0455 0x1ffc0c04183802a) (w 0x4f405541a987f6 0x5c2055c0010cc2 0x1843a54171802a 0x19600a806480c3)) (q (w 0xd7406980330309 0xab403c8b3d023a 0x10741f8801103b6 0x5418c4011802a) (w 0x1e600a83388067 0x1ec205fc015017d 0x17c32f411d82fa 0x17e0b58b3b0c3e))))) (q (q (q (q (w 0x17c3338a9b0571 0x100409f82830086 0x17e58186270b8a 0x1a220bec1370d01) (w 0x101c3d24185826e 0x9fc0f486a0836b 0x6e60dc8660837b 0x49c32386eb0d65)) (q (w 0x29e413f41bf8276 0x5411541c59512 0x72600a822e838f 0x8b20e5c01509c1) (w 0x5411941d1802a 0x76e00a821c83a7 0x11720f0c015043d 0x5413b41e5802a))) (q (q (w 0x7a600a852a83cf 0x150a064c0150191 0x5419941eb802a 0x7ce00a854683e3) (w 0x153a065c0150195 0x542a841f5802a 0x3ae00a80ea83ef 0x161a079c01501e5)) (q (w 0x5424041f9802a 0x7f600a859283f7 0x165208ac0150229 0x541ea41ff802a) (w 0xc600a80308403 0x1302101c0150b35 0x542cf4205802a 0x51e00a8146840f)))) (q (q (q (w 0x25a0a8c01502a1 0x542d54097802a 0x82e00a85ac8413 0x16ea106c0150b71) (w 0x540ab4211802a 0x56e00a815a82af 0x14ba109c0150b8d 0x540d24215802a)) (q (w 0x6c600a81b0834b 0xc1a0a9c01502a5 0x541584219802a 0x87600a85d88437) (w 0x6620a2c0150289 0x541364199802a 0x70e00a81c2843f 0x176a0c3c015030d))) (q (q (w 0x541354221802a 0x89600a84d28447 0x75a113c0150ba1 0x540af41d7802a) (w 0x8a600a826882bf 0x1c204dc0150135 0x540044071802a 0x35600a80d48013)) (q (w 0x67a043c015010d 0x5405b419f802a 0x66e00a819a816f 0x3320aac01502a9) (w 0x5402a40cd802a 0x68e00a81a280ab 0x77a0c4c0150311 0x540ee41df802a)))))) (q (q (q (q (q (w 0x5600a81e283bb 0x78e3ce84070f19 0x1e32115c22903a1 0x13cc3ef422d8866) (w 0x8ce05787ac845f 0x4ca11bc663009a 0x52c0c3413387c6 0x25c07b81af049a)) (q (w 0x2034073809790b2 0x1cdc28a873c81cf 0x3fc0cc80e881ef 0xb1c1d581ef030f) (w 0x39c0c3419990b2 0x1d5a073c3ab0332 0xa120c3c74d0a2a 0x87c0c381998256))) (q (q (w 0x6bc42f80e6835f 0x39e25485e70756 0x6e20d7c4910025 0x2762073cb4301ce) (w 0x10f44d541ef8a26 0x104395423984ca 0x1065a180e7027a 0x3ec47381a7003d)) (q (w 0x3b200fc3ab01fe 0x270444140e795e6 0x39c336847d0172 0xb044bc40e78372) (w 0x10409e80e681f7 0x8ee1fd834e8083 0x8ea020c041030d 0x1045a1423b83ce)))) (q (q (q (w 0x35606a81c88083 0x86a11ec0090081 0x33406a827f018a 0x80432c40c583b6) (w 0x1d2c3a480bf018a 0x1062a48041047a 0x2f4059814904fd 0x21641d5828f15b2)) (q (w 0x6e579801b019b 0x21641d58b331105 0x203416741498a92 0x52405e80b304fe) (w 0xd5a059c0ed15e6 0x17542f988ad0326 0x267c059824b0c32 0x239c00d83df05aa))) (q (q (w 0x4f402080ed10b2 0x1acc05c89c28037 0xeac336847d0256 0x2d0c09a801b027a) (w 0x30415d401b830e 0x15f415e40418452 0x302059c1e5012a 0x2e60b880b3010e)) (q (w 0x84c05ec19b04fd 0x76c02a81d081db 0x52628a81de80ab 0x1020b8c0550471) (w 0x1d40438589012a 0xce0ff86930066 0xa6c0608087008d 0x24401b82bb0946))))) (q (q (q (q (w 0x2e405e813b0c56 0x7fc1098033044e 0x152407d813100aa 0x144c00d814902e2) (w 0x840a54033967e 0xcc10081488043 0x276c019c9b7167e 0xcc4d3879c806f)) (q (w 0xf9407a4037806e 0xdc348801b0f5a 0xce01e801b8066 0xde3ca85190319) (w 0x6c2a4803314ad 0xeac29d82188067 0x97c42c80270a4e 0x112019c0330036))) (q (q (w 0xd0a020c859063a 0x8a410980bd0006 0x11600d8033004e 0x21641ef81c106ad) (w 0x21ec51f804107fe 0xcc24480270086 0x6c17b80450036 0xdc019801b14c2)) (q (w 0x11fc29440338036 0x217c01bc5490a4e 0x197a022c01b0756 0xd0c10081a701d2) (w 0x1962022c033008a 0x6a023c20100de 0x8043354055806e 0xcc02a8175107e)))) (q (q (q (w 0x1d1a02ac01b0912 0x1224022805502fa 0xfc32c40458036 0x13e400f80e90402) (w 0x69c29385290b16 0xcc2a4885f0686 0x114184801b0756 0x216418e8430803f)) (q (w 0x68c0d0403f95e6 0x10401f804680ab 0x2c400d80330a92 0x6c0198043003e) (w 0xc240c880450612 0xcc00d8043008a 0x76c0058054803f 0x146451387ae8017))) (q (q (w 0x7c00d87ab0f46 0x19941b18666803f 0x2c32b403f8cb2 0x14a424b814e808b) (w 0x11e2748043007e 0x152429381750b15 0x11400d801f09d2 0x6c019801f008e)) (q (w 0x87a022c0330402 0x75c2bc80478a32 0xa34303864f02f2 0x226c267816b10de) (w 0x8040ef815d08da 0x1561f282b309d2 0x11402a800b0e6d 0x1be00f801b0066))))))) (q (q (q (q (q (q (w 0x154037800b1429 0xcc00f804514c2 0x2439a40458036 0x1e8c00f803306c6) (w 0x6c02180450f4a 0x1d2c5308296803f 0x6c02287a3003e 0x1e4c0248032803f)) (q (w 0x1ea00dc01b003e 0x9fa00fc7bb0002 0xee458880f905e2 0x6600c8ab702c2) (w 0x89c000819d0d21 0x1464019c21f0036 0x37a00fc01b003e 0x42428983c10dbe))) (q (q (w 0x87a00fc01b003e 0x7e407540458002 0x1cf40c481f102f6 0x6c10f80450cda) (w 0x46a00fc1ef003e 0x3b42a2804f09ee 0x14c401680eb034a 0x2c4402d4045811e)) (q (w 0xb402280cf0236 0x1161dd8108805b 0x144c00fc01b003e 0x1a3a00fc01f13b2) (w 0x89c0d58755026e 0x1f1a024c01f043e 0x1d52027c7590b62 0x13c51387c30b62)))) (q (q (q (w 0x7c021801b0092 0x1560d5821e8093 0x1cec0c48027033d 0x1cfa02ac0550cd6) (w 0x16e0d587590012 0x15402d813d0ea9 0x295a024c01f0092 0x14dc00f8549007a)) (q (w 0x6b40a5401f8092 0x2efc0388129038e 0x126262814a807b 0x142c1d682dd035d) (w 0xf202ac3b9077e 0x12441c2850d063e 0x15416382c305de 0xc2458087c51766))) (q (q (w 0x1314010403d846a 0xfec0d48183077e 0x71c0ee80488043 0x8ec283850f0302) (w 0xf40b681e707f6 0x6c00087d90802 0xf4004873c807b 0x87c00087570cda)) (q (w 0x1d6201ec01b003e 0xf2024c7570002 0xf60f7801b008a 0x1a3a010c02102a5) (w 0x7d40a54045907e 0x16e287821d00ab 0x112037cab70772 0x2c2010c021026e))))) (q (q (q (q (w 0x7c10f80210086 0x14ec0af4021807a 0x7ac0fa81d10296 0x82022c52703b6) (w 0x289c3ac4021827a 0x8601e80210eaa 0x8429b80370079 0x17e02f801a806f)) (q (w 0xdc02f80090891 0x4f4010803d003e 0x19b200fc0210906 0x70c59b402182de) (w 0xf6007873c806f 0xde00f80370955 0x2cdc000822702e5 0x12cc3ec405f8042))) (q (q (w 0x1d628780fe80e3 0x7c24481ef006d 0xde113816c803f 0x6c024813d0065) (w 0x1eec27687bc8067 0x23e28987ba80f7 0x9a019c1ef0065 0x1d343d98785013a)) (q (w 0xd8c0c240918086 0xa341f6804a812b 0x2543a7806102d6 0x1ecc5ca80908097) (w 0x5f2048c0430802 0x2e542748153004e 0x10c0c2801f0036 0x25600f84e902a6)))) (q (q (q (w 0x87c04a802700c1 0x10c00f84e90036 0x54c45e40618066 0x6c030804f012b) (w 0xcc021801f09d2 0x54c0258090809f 0x13a400d821f007e 0x13c0198043003e)) (q (w 0x4f4051874e807f 0x7c00d804f007e 0x1e1201fc0330086 0x10c3d98027172a) (w 0x13e0c4819e8097 0x18604480270e62 0x2e54333804f0e71 0x13e02180610612))) (q (q (w 0x11439581370cf5 0x87c02784e902a6 0x152404a8a56808b 0xcc01f804509d2) (w 0xca01fc01b003e 0xfc29b858b0a4e 0xce2a4801f09d2 0x6a01fc5190095)) (q (w 0x11601983e500be 0x1e3a025ca61043d 0x30a027cb95004e 0x54c01382070246) (w 0x2e5409d804f0af2 0x12c02184e90a92 0x1f1c0a98310809f 0x10c1f284e9009e)))))) (q (q (q (w 0xcc00f801b008a 0x54c0988688809f 0x13c27480a30f8e 0xcc022804b0086) (w 0x652027c01b003e 0x2984025873f044a 0x1160198045009e 0x14640ef404b83de)) (q (w 0xfc0518a3c809f 0xe4201fc04f0086 0xfc28c8737044a 0x6c022804b009e) (w 0xd200fc033003e 0x15d41058033809a 0x1ebc00d80d10f5a 0x12243a5403f803e))) (q (w 0x3443d687ab007e 0xca01fc01f0036 0x1ebc01f84e902a6 0x1eb41a6801f0036) (w 0x146400f801b01a2 0x297400dc01f0f46 0x152405f401f8f2a 0x7e00f87bc8067)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(2,138555177050236),(3,9408924972110761418792),(4,1499201),(5,136903627563049),(6,17114521721),(7,963870384137904182),(8,42373828161879544715048195108545691793),(9,14631420108),(10,141304224473241),(11,1116978479696379969),(12,8892321549808724811816),(13,1835135),(15,69827310682198),(16,1116976278793805848),(17,17047003262),(19,16711753768),(20,9408979006505364496449),(21,628943060570866151695617171481),(22,76473450412171253788229672),(23,1139534415144755255),(24,11946803357),(25,118209782161535),(26,123155772538945),(27,1139547053220438081),(28,9408979024653212901496),(29,123708548292741),(30,1117010367546884150),(32,76171514123198722114912412),(33,2040039),(35,16912261144),(36,1116998269026361408),(39,1024024),(40,9408879927316784029736),(41,15503990999),(42,97867608916009),(43,84121834528808),(44,123153423269975),(45,14161051689),(46,1121496371095666742),(49,110511187370024),(50,153),(51,631425591586592153365460287678),(52,1134992876125298713),(53,136905305423913),(54,4685981958110806876191),(55,14765596713),(56,1117024657305632855),(57,1117016415599001701),(58,13423239300),(59,9445854494003337691177),(60,1343635),(61,136353804157028),(62,117655797940248),(64,13422870660),(65,77380661434360916971323512),(66,9408924951217557463197),(67,11611185192),(69,9408979024653212639352),(70,1117016410968490048),(71,16644022372),(73,123709689569481),(75,64985592678059274734174249),(76,16912449632),(77,132506252222623),(79,855784546461147176),(80,963839597006733376),(82,74959230559257430262816793),(83,1121520015763841064),(84,1134976383652405334),(85,9335016377180608208993),(86,15033409632),(87,1008875593884500054),(89,1139543209829449768),(90,87421443301508),(91,128103373414440),(93,132506252427473),(98,118210386386984),(99,128108608430120),(100,12685000861),(101,140753663172791),(102,118208037330984),(106,11946467368),(108,16980517089),(109,140204713050337),(110,1157494381520658496),(112,140200551833772),(114,123155906043929),(115,136350112858136),(119,69277353541718),(120,1080933187922559062),(121,1153061709319479479),(123,16644489270),(126,96218475716648),(127,14094499972),(129,626470203323686585883838652457),(130,139103322054790),(131,127005875298344),(133,77078319168374686009147548),(134,100616522227752),(135,140752589496479),(136,77077248964448146896814213),(137,1153061707037786271),(138,1148550411030372535),(139,57733181580107307199561768),(140,140203907621065),(142,1121519460974067776),(153,623991300118860496180436058153),(154,16644751446),(160,1116979577060073497),(161,927844888002928785),(162,139104328687773),(163,17114734785),(164,991256),(166,9408924972110693793856),(167,1080992019110232105),(168,1148557009375207615),(169,16980508829),(170,9408924962762765295768),(171,9408979020803647176863),(172,1144037459110666265),(173,1148513574035120285),(175,1802373),(177,140203907621072),(178,117661166936136),(179,16980385985),(180,85768618385433),(182,1116978477548707905),(187,9335133483413222727705),(189,100615582834820),(191,9408960997054925996128),(197,1139521217314922649),(198,136903559970902),(199,120959769239705),(203,136353803968598),(204,86869807996993),(205,12617556008),(210,1153060609002799278),(216,140204713124023),(217,15101255881),(218,569520121459340061143061569561),(219,140200551743647),(220,14362001432),(221,623991299749632836744430034969),(222,7933045818128042442884),(223,631424382328559988825618391065),(226,10268852369),(227,12617924772),(228,1458340),(229,11611119749),(230,9408924968812025708745),(231,9445881516149313994911),(232,1540274),(233,1540260),(234,123159664394264),(236,15100780697),(237,1499315),(239,819224),(240,1532083),(241,614082944396136117078457655321),(242,16980123837),(244,12617965732),(245,1499300),(246,1121506265894813760),(247,2031741),(249,140200686051478),(251,1135012672032882844),(253,140204578439324),(254,140204713058477),(256,53332085645337),(257,12752183431),(258,1153027618150055952),(260,1153060609002799277),(261,17181941917),(262,77380661434346623454306462),(263,119860593139845),(264,9408924967160610447532),(266,17114833053),(267,1117016417478754424),(269,12886401174),(271,16912449560),(272,10268778629),(273,140204713050305),(274,12953510045),(275,2072733),(276,12953559197),(277,12953469085),(278,123708480880712),(279,138546787582048),(280,136904298397720),(281,1117015861346697302),(283,1117015861346697240),(298,1148522920622260345),(303,139104932773974),(316,15101255837),(317,623979815286680679502962737308),(319,9798992004),(325,1720444884228038718),(327,14832746653),(355,16980353230),(379,138555177042016),(382,15101214877),(393,38387564205356125113475113),(397,16711950460),(405,86871888371777),(408,1638547),(413,138555177050213),(415,1794205),(416,140204443664480),(423,990907380165738653),(428,38387564200843728721879071),(434,1843419),(442,140204713058509),(446,139654620758141),(463,4685981958109330333737),(498,1581209),(500,140203840512120),(501,138549069291550),(502,13490184345),(515,3800421132487614603289),(534,16107118704),(547,1884387),(551,16912687228),(563,991319),(567,85772108308511),(570,1139528366891671624),(573,9408956492909435781240),(574,1761485),(577,12885925952),(581,15101173961),(627,130305551278212),(633,138555176222816),(641,86868130013213),(694,17114800321),(738,3547447),(752,140202162643145),(755,16644243480),(757,16107044928),(877,139104932921569),(892,8560329696078257004680),(998,9445881521099398504638),(1018,139104932987105),(1024,140754468831452),(1026,140202162249881),(1030,14430052485),(1035,1157562001888608320),(1042,140204713124072),(1044,1157494381789249600),(1058,1153054010859290825),(1068,1802455),(1081,140204712927420),(1090,10201571352),(1091,16912678936),(1128,137454121574547),(1146,16711950529),(1149,963857191877664901),(1212,2064505),(1226,17114800369),(1236,17046683769),(1243,14362288214),(1244,17046683773),(1251,140204444623049),(1260,16644022392),(1261,16913465464),(1277,1148548762098712766),(1280,1135030266031128732),(1294,1139547059999326328),(1295,138555109081189),(1299,16980582641),(1310,15436062822),(1323,9372081033455855206592),(1326,16980386007),(1328,16980582593),(1332,16980582625),(1333,17114800353),(1335,16980385988),(1348,1253511),(1369,9445881516150320775343),(1394,1148544913002610895),(1397,16712081633),(1398,136904768757953),(1401,14429708441),(1413,17114833145),(1419,11437553330685716389913),(1424,16712081609),(1430,139654620758117),(1439,15033376864),(1448,136349643218968),(1479,9408956494009484279928),(1519,1117015860943790105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7c1e08a6900f5 0x1eec289801b0f7a 0x7e00d87b915d6 0x38c07480570169) (w 0x11628a801e807f 0x8ba025c519003d 0x13600d843514ba 0x97c3ce405f808a)) (q (w 0x6c21a822f00be 0x17e00f8519008a 0x18600f8a690675 0x62044c0b701d1) (w 0x20040af84e70736 0x662bd83ef14de 0x24634881210d65 0xb2025c04b0fbd))) (q (q (w 0x8240d2810501fa 0x884040402d8af6 0x2060748a8907da 0x6a04ac50f069d) (w 0x27600f804701b2 0xfbc01788450f19 0x25401840a38af6 0x28c02540958192)) (q (w 0x11439e83c10036 0x2943ab404b80be 0x15602a81c88147 0x7c00d80730145) (w 0x7e04e804500be 0x7c04d80090ead 0x2bac022804b0036 0xfbc016401f8036)))) (q (q (q (w 0x1d5c1f2866c805b 0x7c02287d88097 0x7c030801a803f 0x90409981d0803f) (w 0x1160ed80430406 0x6e202fc8f50035 0x7a030c01b0366 0xbc3c040738626)) (q (w 0x3dc00d8a5d0137 0x63a030c21f00c2 0x7bc030409d87de 0x18401989b680c3) (w 0x179c030803300fa 0x1cdc03987b280c3 0x113c02180270a32 0x14a4232801b14d2))) (q (q (w 0x53c044402780c2 0x7c2748529004e 0x18411880610086 0xcc44240278036) (w 0x1f40138a69000a 0x1600d80610a3e 0x7c27481770f79 0x9e02680050a2a)) (q (w 0x9e01389d90a26 0x12019c31b0035 0x146400d827902d2 0x1eca002c0270066) (w 0x9e00f8737073e 0x143ca818d032d 0x1600287950a32 0x1363de81670e99))))) (q (q (q (q (w 0x6c02685150119 0x13600d831b000a 0x1861178a690119 0x1d32039c5130099) (w 0x1428c87bb11ea 0x1602680730036 0x1ea026c50f05f9 0x141e080738a2a)) (q (w 0x8aa03dc5130a3e 0x10c013404d809a 0x1a1a013c07b0f76 0x6c0ec803f0a06) (w 0xfc58b8664807f 0x9c14586270b8a 0x1cdc02182830f66 0x1ec002801f0f76))) (q (q (w 0x29a41138016804f 0x8bc28c8026807f 0x28e28c822e8113 0x8b40a2809d0121) (w 0x13a439e866d005e 0x6c03d80050782 0x1ec21a80a3003e 0x28a048c01b004e)) (q (w 0x1ec21a809114d2 0xfa013c0270036 0x9c06b801b00f6 0x6c21a807b0112) (w 0x6c21a8060804f 0x1ec4ec403f80f6 0x226013803f00c3 0xfa048c04f007d)))) (q (q (q (w 0x81204ec0270906 0x1a1c03686ab025a 0x1464002801f0f0a 0x2740538585009a) (w 0x224048801b007e 0x9c01f8a3d004e 0xfa026c0890086 0xd643554027804e)) (q (w 0x1464002801f0f66 0x13a4576814f021e 0x6c04e8585003e 0x13401380890086) (w 0x1cdc28c805c800b 0x6c21a80050e7a 0x234002c00900f6 0x6e030801b00f6))) (q (q (w 0x17c00d401f8066 0x1600f80050906 0x143dd846701dd 0x1f6401c87e08037) (w 0x6c28a800500fa 0x89c1958236803f 0x7c01080710032 0x6a00cc005043e)) (q (w 0x54106401f8a2a 0x11f4296847b0a22 0x1f43f0866d0756 0x113422382b3003e) (w 0x4ac11b4015800a 0x5400080278d66 0x43f080db000a 0x87c00c84e9002a)))))) (q (q (q (q (q (w 0x66c03a4015800a 0x204010401983a2 0x55a00ac01501ce 0x73c16380130846) (w 0x861ba856303fa 0x5452e813d0465 0x1400f879d0fbe 0x49c01687ac8067)) (q (w 0x143f080210d66 0xe609e8014805b 0xb401c83e90f59 0x7c3ef87e1002a) (w 0xbc5ef402d800a 0xcc1e0802d0f1a 0x5400f873d0fbe 0xa3c42c40158a32))) (q (q (w 0x5600a801a805b 0x6e13f81fb11a1 0x5415980c500e5 0x76c154809e8067) (w 0xce28980328073 0x384043811703d1 0x4341228241004a 0x76c06a80310036)) (q (w 0xcc3f0801b8072 0xacc2268447002a 0x144d44015800a 0x1428a80ee8067) (w 0x4c04986f88073 0xe623380388027 0x287403381e104f5 0x2b9423d81fb01aa)))) (q (q (q (w 0x11f442c801901fe 0x1f8457980cd0756 0x10d4002866d0f3a 0x543e280510566) (w 0xe433687e10f3a 0x14c1194019800a 0x1e7400a87c50032 0xb200cc0050072)) (q (w 0x8543f0402d8bc2 0x1eec50f80050072 0x35c00b803f8072 0x5b200bc0390032) (w 0x4a00cc039007e 0xd9406380630916 0x1e340178a1e8027 0x1cf43dd866d0026))) (q (q (w 0x5c1e080150f8a 0x4e01c80190f5a 0x543e280070281 0xe400c87ad0fc2) (w 0x1f82003c0050026 0x643d6801387d2 0x1e0028039000e 0x14223801b0f91)) (q (w 0x95404381c8802f 0x5c08382410066 0x1c0ed80150566 0x15c08b819a802f) (w 0x9408b401982f6 0x76c03c81c704fe 0x21c00c80c511f6 0x91412080e10556))))) (q (q (q (q (w 0x5c3f087c5020e 0xacc00a800703b6 0x3a43384007800a 0x2dc2944015800a) (w 0x1c3388015002f 0x5c0744015800a 0x2c2c0034017800e 0x5600a8017110e)) (q (w 0x29a406b82270069 0x5400380050fc6 0x5e00287bf0a32 0xd0400ac13d0029) (w 0x2b200cc007002e 0x1c00b801514d6 0x26a43f040078032 0x119c0504015800a))) (q (q (w 0x140038015001a 0x5411187de802f 0x1eec28c80070eae 0x276c0a880b28033) (w 0x1c00b87570fb2 0xe400c4017802a 0x2ba00bc01709d2 0x205c293401980b2)) (q (w 0x1400380170037 0x1e003874d0a32 0x1c00b8a610fc5 0x143df8519000a) (w 0x1c2b68016804b 0x2c845964007804a 0x143df87910fba 0x961148084802f)))) (q (q (q (w 0x203440280970379 0xfe00383ab005a 0x16a026c0bb02c5 0xee00382fd0076) (w 0x199433589c716a1 0x14600b80650cbe 0x1c02884670401 0x8040034053967e)) (q (w 0x16609e805080af 0x16e4e38229037d 0x1f7c010846f0d65 0x1d5c02d80d713b2) (w 0x1640288017138e 0x16409e85ea80b3 0x1eaa02cc05300a2 0x14c02c87ad138e))) (q (q (w 0x4f40f64059802e 0x14c3c6878300a2 0x44447d405180b2 0x86c1548ab3003a) (w 0x15a40f5803100aa 0x4d200ec00703b6 0xc64e384670366 0x73410b84d70aad)) (q (w 0x15bc24581fb171e 0x5c01d8031138e 0xfa2018c2b300a2 0x14400b8031085a) (w 0xc408c85ea8063 0x592018c051002e 0x14400b822d001a 0x3240a140178062))))))) (q (q (q (q (q (q (w 0x4fc0e2864a8063 0x1ec4011867100f2 0x10c596403b800a 0xec015c2010056) (w 0x1d043d887bf0612 0x19c201dc007000a 0xec3ad83e50056 0x1efc3d883090e82)) (q (w 0x8c0f58007000a 0x26da015c005002e 0xee0158467001a 0x9a028c5630415) (w 0x102013c005132a 0x13c10f40418852 0xac01d80270042 0x13e02387ba804f))) (q (q (w 0x14e003807500a9 0x74403f8101023d 0x10ac0db821102b6 0x57c10781cb01a6) (w 0xcc419f80530006 0x39401089788007 0x8041e0800280a7 0x16600380d70612)) (q (w 0x39402c82f70f59 0xac013805300a2 0x3940134051802e 0x1e94203879280b3) (w 0x1cd43d680430082 0x14402c8021027a 0xac00b830900a6 0x112013c007004e)))) (q (q (q (w 0x6c4045404183ee 0x9e004802680a3 0xac0a489950095 0x340014053804e) (w 0x35c09383eb00d2 0x6d2001c3090002 0x1c0018735029a 0xe002800d0142)) (q (w 0x1a7202cc1270d65 0x101c51e405b824e 0x164021805b000e 0x16c51381ba80b7) (w 0x16600380590086 0x1f3408985071401 0x1f142b8829f004a 0xf0439e81e30eae))) (q (q (w 0x86003802100ae 0x1c39584070e9d 0x1640108043028e 0x86001830900ae) (w 0xc010811d0f59 0x9c015801700a6 0x144c0244003800a 0x28428f80d702aa)) (q (w 0x452010c005001a 0x961d582250216 0x943ab800b000d 0x15c4065400b80a2) (w 0x89400e40258eae 0x1c0ed8040803b 0x7cc47d80548083 0x1c0ed80d70082))))) (q (q (q (q (w 0xaac0a380448083 0x9400e8041000e 0x35c01080510016 0xac013800300a6) (w 0x1c20382008007 0x7603587d88017 0x8626e84df0061 0x5c184803b0039)) (q (w 0x2cb2001c0070006 0xc00287bf15d6 0x741b2804c803b 0x1454025401d8006) (w 0x9e15689fa804b 0x1c021856b00ed 0x1f6423380f08057 0x7418487dd0056))) (q (q (w 0xe0028003002e 0x74c293853b14ad 0x8c00184e900de 0xcc3f08007000a) (w 0x5e00282b30f22 0x76016803f0069 0x8e003806b0f19 0x5b200ec4e9003a)) (q (w 0x13c09586b30316 0xfb40cc402d83aa 0xb42938561043e 0x54c01a402d83aa) (w 0x13a40168885043e 0x13a401c8023003a 0x25e200ec0170006 0xacc06b800d0156)))) (q (q (q (w 0x1cd200cc0050032 0x4f400e4023827a 0x13a406d8978805b 0xc6019801d0006) (w 0x1efc3f087f5008d 0xce002800309d2 0x276201cc0db043d 0xc4019803914d6)) (q (w 0x7600184e9003a 0x140038201015d 0xd2018c01d08ce 0x35c01687ad02fe) (w 0x5e00e80170062 0x5e00b802d0159 0x4a00ec1b300e5 0xc6c274801d000a))) (q (q (w 0x2974000809a8027 0xac3c787310f1a 0x1427480130f22 0x7600e80168027) (w 0x8bc2b280f310e5 0x7400284350fc2 0x4e00180170026 0x1e3c3c68a5d08e9)) (q (w 0x4e00b831b0026 0x29ac4dc401d83de 0x140098017003a 0x1407787ba8027) (w 0x1c0068102802f 0x19b4014879c803b 0x13a410f82b3003a 0x410a816c803b)))))) (q (q (q (q (w 0xc11b8015003a 0x1410f80130612 0xc2400184e900d6 0x562000c0070026) (w 0xdc3ef4015800a 0x5600a80190f5a 0x1ec43a0800b0f91 0x20943d7400b800a)) (q (w 0x1e9200cc0070402 0x8c0038407027a 0x10c0a7800b0032 0xc2748001002a) (w 0x600380130612 0x1c00282010465 0x7bc00480008017 0x4c18484e900d6))) (q (q (w 0xf2000c0070006 0x87c52e8015805e 0x1459680168033 0x5e28c8016803b) (w 0x4c000808f0031 0x4401380948047 0x8a008c41d07e2 0x400980190a32)) (q (w 0x3c01780a88033 0x1e72006c005001a 0x7400687df14ba 0x3e0108010801b) (w 0x341e080150131 0x4600b800d886a 0x191a00ac00506f9 0x4e43598691001e)))) (q (q (q (w 0x78c09287c5025e 0xf0400a85130e7a 0x6406b800d0022 0x1c00080130612) (w 0x1b6c27940098012 0xac4dc400d886a 0x13a4021814f001a 0xc240018007000a)) (q (w 0x600480010026 0xe000802503bd 0x1e00184670015 0x20a43ef81e50105) (w 0x146400287e10eae 0x1eec09386b3053e 0x1c3ab87e10f5a 0xe00280030002))) (q (q (w 0xc00089d90119 0x3742934003803e 0x4001874d0a3e 0x400d4007800a) (w 0x1efc28c80050006 0x15b40034001800a 0x10006 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h74 h92 h106 h108 h114 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1216,Z2388,Z3791⟩,⟨(R u16 Z371 16),Z1559,Z2661,Z3949⟩,⟨Z707,Z1813,Z2910,Z4025⟩,⟨Z979,Z2033,Z3307,Z4104⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2421,Z3881⟩,⟨Z516,Z1591,Z2693,Z3967⟩,⟨(R u16 Z780 16),(R Z1866 u108 108),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4043⟩,⟨(R Z1036 u92 92),Z2057,Z3333,Z4132⟩⟩,⟨⟨Z159,(R (R Z1389 u92 92) u123 123),(R Z2485 u80 80),Z3911⟩,⟨Z550,(R Z1656 u80 80),Z2778,Z3986⟩,⟨Z830,(R u37 Z1910 37),(R Z3206 u122 122),Z4064⟩,⟨(R u85 Z1106 85),Z2170,Z3577,Z4148⟩⟩,⟨⟨Z186,Z1532,(R Z2645 u123 123),Z3930⟩,⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R u106 Z1756 106),Z2851,Z4008⟩,⟨(R Z932 u114 114),(R u101 Z1987 101),Z3291,Z4083⟩,⟨(R u85 Z1168 85),(R u106 Z2356 106),Z3716,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1220,Z2399,Z3828⟩,⟨Z402,Z1566,Z2665,Z3954⟩,⟨(R (R Z720 u74 74) u80 80),Z1818,(R u121 Z2941 121),Z4030⟩,⟨Z983,Z2045,Z3311,Z4109⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2427,Z3895⟩,⟨Z522,Z1597,(R Z2697 u114 114),Z3972⟩,⟨(R u16 Z785 16),(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4049⟩,⟨(R Z1041 u92 92),Z2063,Z3341,Z4136⟩⟩,⟨⟨Z174,(R Z1393 u123 123),Z2560,Z3916⟩,⟨Z556,(R u37 (R u1 Z1666 1) 37),Z2799,Z3991⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1935 101),Z3211,Z4069⟩,⟨(R u85 Z1110 85),(R (R Z2195 u44 44) u59 59),Z3619,Z4153⟩⟩,⟨⟨Z284,Z1538,Z2649,Z3935⟩,⟨(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),Z1774,Z2859,Z4012⟩,⟨Z943,(R u101 Z1997 101),Z3295,(R Z4087 u114 114)⟩,⟨Z1180,(R u106 Z2362 106),Z3724,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1224,Z2412,Z3854⟩,⟨(R u65 Z443 65),Z1582,Z2679,Z3958⟩,⟨Z763,(R Z1843 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4034⟩,⟨(R Z1011 u28 28),Z2049,Z3317,Z4113⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1339 u74 74) u122 122),Z2432,Z3900⟩,⟨Z541,Z1603,(R u101 (R u85 Z2736 85) 101),Z3977⟩,⟨(R u16 Z790 16),(R u101 Z1894 101),(R u121 Z3138 121),Z4053⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3505,Z4140⟩⟩,⟨⟨Z178,Z1496,(R (R Z2615 u49 49) u59 59),Z3920⟩,⟨Z560,(R u101 (R u65 Z1703 65) 101),Z2837,Z3998⟩,⟨Z894,(R u101 Z1939 101),(R (R Z3236 u59 59) u64 64),Z4073⟩,⟨(R u21 Z1130 21),(R (R Z2221 u108 108) u123 123),Z3654,Z4157⟩⟩,⟨⟨Z289,Z1542,Z2653,Z3939⟩,⟨Z654,Z1798,(R Z2881 u64 64),Z4016⟩,⟨Z959,Z2009,Z3299,Z4095⟩,⟨Z1195,(R u106 Z2368 106),Z3761,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1228,Z2416,Z3863⟩,⟨Z462,Z1586,Z2683,Z3962⟩,⟨(R Z773 u80 80),Z1848,(R u58 (R u57 Z2951 57) 58),Z4038⟩,⟨Z1018,Z2053,Z3322,Z4128⟩⟩,⟨⟨Z141,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2475,Z3906⟩,⟨Z545,Z1647,Z2753,Z3982⟩,⟨(R u16 Z794 16),(R u101 Z1901 101),Z3188,Z4058⟩,⟨(R u21 Z1083 21),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3521,(R Z4144 u114 114)⟩⟩,⟨⟨Z182,Z1516,Z2639,Z3925⟩,⟨(R u16 Z566 16),Z1728,Z2841,(R Z4002 u114 114)⟩,⟨Z906,(R u37 Z1960 37),(R Z3259 u123 123),Z4077⟩,⟨(R u85 Z1158 85),(R u101 Z2317 101),Z3663,Z4162⟩⟩,⟨⟨Z334,Z1546,Z2657,Z3944⟩,⟨(R Z669 u69 69),Z1808,Z2903,Z4020⟩,⟨Z969,Z2028,Z3303,Z4099⟩,⟨Z1202,(R u106 Z2373 106),Z3782,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1217,Z2389,Z3792⟩,⟨Z395,Z1560,Z2662,Z3951⟩,⟨Z717,Z1814,Z2911,(R Z4026 u114 114)⟩,⟨Z980,Z2042,Z3308,Z4105⟩⟩,⟨⟨Z88,(R u121 Z1274 121),Z2424,Z3883⟩,⟨Z518,Z1592,(R Z2694 u114 114),Z3968⟩,⟨(R u16 Z781 16),(R Z1868 u108 108),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4046⟩,⟨(R Z1037 u92 92),Z2058,Z3335,(R Z4133 u114 114)⟩⟩,⟨⟨Z161,(R (R Z1390 u92 92) u123 123),(R (R Z2486 u80 80) u108 108),Z3913⟩,⟨Z551,(R (R Z1657 u80 80) u92 92),Z2793,Z3987⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R Z3207 u122 122),Z4065⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3578,Z4150⟩⟩,⟨⟨Z187,Z1533,(R Z2646 u123 123),Z3931⟩,⟨(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),(R Z1761 u114 114),Z2854,Z4009⟩,⟨(R Z934 u114 114),(R u101 Z1988 101),Z3292,Z4084⟩,⟨(R u85 Z1169 85),Z2358,Z3719,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,Z2401,Z3829⟩,⟨(R Z403 u80 80),Z1571,Z2666,Z3955⟩,⟨(R Z721 u80 80),(R Z1839 u44 44),(R u121 Z2942 121),Z4031⟩,⟨Z985,Z2046,Z3314,Z4110⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1336 u92 92) u122 122),Z2428,Z3896⟩,⟨Z528,Z1598,(R Z2699 u114 114),(R Z3973 u114 114)⟩,⟨(R u16 Z787 16),(R u101 Z1889 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4050⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2093 106) 121),Z3432,Z4137⟩⟩,⟨⟨Z175,(R u85 Z1475 85),(R Z2564 u49 49),Z3917⟩,⟨Z557,(R u37 (R u1 Z1672 1) 37),(R Z2802 u114 114),Z3992⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4070⟩,⟨(R u85 Z1111 85),(R (R Z2217 u108 108) u123 123),Z3620,Z4154⟩⟩,⟨⟨Z285,Z1539,Z2650,Z3936⟩,⟨Z645,Z1785,Z2866,Z4013⟩,⟨Z945,(R u101 Z1998 101),Z3296,(R Z4088 u114 114)⟩,⟨Z1182,Z2365,Z3756,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,Z2413,Z3858⟩,⟨(R u65 Z446 65),Z1583,Z2680,Z3959⟩,⟨Z765,(R Z1844 u44 44),(R u58 (R u57 Z2947 57) 58),Z4035⟩,⟨(R Z1013 u28 28),Z2050,Z3318,Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2433,Z3901⟩,⟨Z542,Z1606,(R u101 (R u85 Z2742 85) 101),Z3978⟩,⟨(R u16 Z791 16),(R u101 Z1895 101),(R u121 Z3143 121),Z4055⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3508,(R Z4141 u114 114)⟩⟩,⟨⟨Z179,Z1500,(R (R Z2616 u49 49) u59 59),Z3921⟩,⟨Z562,(R u101 (R u65 Z1704 65) 101),Z2838,Z3999⟩,⟨Z896,(R u101 Z1941 101),(R (R Z3237 u59 59) u61 61),Z4074⟩,⟨(R u21 Z1142 21),(R Z2222 u123 123),Z3656,Z4158⟩⟩,⟨⟨(R Z296 u69 69),Z1543,Z2654,Z3940⟩,⟨Z656,Z1799,(R Z2884 u64 64),Z4017⟩,⟨Z962,Z2011,Z3300,Z4096⟩,⟨Z1199,Z2370,Z3762,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1230,Z2417,Z3864⟩,⟨Z471,Z1587,Z2690,Z3964⟩,⟨(R Z774 u80 80),Z1856,(R u58 (R u57 Z2953 57) 58),Z4040⟩,⟨Z1025,Z2054,Z3325,Z4129⟩⟩,⟨⟨Z156,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2482 u108 108),Z3908⟩,⟨Z546,(R (R Z1653 u80 80) u92 92),Z2764,Z3983⟩,⟨(R u16 Z795 16),(R u101 (R Z1904 u69 69) 101),Z3200,Z4061⟩,⟨(R u85 Z1103 85),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3524,(R Z4145 u114 114)⟩⟩,⟨⟨Z183,Z1527,(R Z2641 u123 123),Z3926⟩,⟨(R u16 Z576 16),(R Z1737 u42 42),Z2842,Z4003⟩,⟨Z920,(R u37 Z1961 37),(R Z3260 u123 123),Z4078⟩,⟨(R u85 Z1159 85),(R u101 Z2322 101),Z3668,Z4163⟩⟩,⟨⟨Z335,Z1550,Z2658,Z3945⟩,⟨(R Z670 u69 69),Z1809,Z2906,Z4021⟩,⟨Z970,Z2029,Z3304,Z4100⟩,⟨Z1213,(R u106 Z2374 106),Z3784,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1218,Z2392,Z3816⟩,⟨(R Z400 u80 80),Z1562,Z2663,Z3952⟩,⟨(R (R Z718 u74 74) u80 80),Z1815,(R u121 Z2939 121),Z4027⟩,⟨Z981,Z2043,Z3309,(R Z4106 u114 114)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1277 121),Z2425,Z3884⟩,⟨Z519,Z1595,(R Z2695 u114 114),Z3969⟩,⟨(R u16 Z783 16),(R Z1869 u108 108),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4047⟩,⟨(R Z1039 u92 92),Z2060,Z3337,Z4134⟩⟩,⟨⟨Z172,(R (R Z1391 u92 92) u123 123),(R (R Z2487 u80 80) u108 108),Z3914⟩,⟨Z554,(R (R Z1658 u80 80) u92 92),Z2794,Z3988⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R Z3209 u122 122),Z4066⟩,⟨(R u85 Z1108 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3579,Z4151⟩⟩,⟨⟨Z190,Z1536,Z2647,(R Z3932 u114 114)⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z1765,Z2855,Z4010⟩,⟨Z936,(R u101 Z1995 101),Z3293,Z4085⟩,⟨(R u85 Z1170 85),Z2359,Z3721,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,Z2409,Z3830⟩,⟨(R Z404 u80 80),Z1572,Z2667,Z3956⟩,⟨(R (R Z723 u74 74) u80 80),(R Z1840 u44 44),(R u121 Z2943 121),Z4032⟩,⟨Z988,Z2047,Z3315,Z4111⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2430,Z3897⟩,⟨Z531,Z1599,(R u37 (R u21 Z2710 21) 37),Z3974⟩,⟨(R u16 Z788 16),(R u101 Z1890 101),(R u121 Z3132 121),Z4051⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),Z3488,Z4138⟩⟩,⟨⟨Z176,(R u85 Z1481 85),Z2594,Z3918⟩,⟨Z558,(R u101 (R u65 Z1692 65) 101),Z2806,Z3994⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4071 u114 114)⟩,⟨(R u85 Z1112 85),(R (R Z2219 u108 108) u123 123),Z3632,Z4155⟩⟩,⟨⟨Z287,Z1540,Z2651,Z3937⟩,⟨Z647,Z1796,Z2869,Z4014⟩,⟨Z946,(R u101 Z1999 101),Z3297,Z4089⟩,⟨Z1189,(R u106 Z2366 106),Z3758,Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1226,Z2414,Z3861⟩,⟨(R u65 Z447 65),Z1584,Z2681,Z3960⟩,⟨Z767,Z1845,(R u58 (R u57 Z2948 57) 58),Z4036⟩,⟨(R Z1014 u28 28),Z2051,Z3319,(R Z4125 u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1341,Z2435,Z3903⟩,⟨Z543,(R u16 Z1614 16),(R u101 (R u85 Z2745 85) 101),Z3979⟩,⟨(R u16 Z792 16),(R u101 Z1896 101),(R u121 Z3144 121),Z4056⟩,⟨(R u85 Z1068 85),(R u106 Z2148 106),Z3512,(R Z4142 u114 114)⟩⟩,⟨⟨Z180,Z1501,(R (R Z2618 u49 49) u59 59),Z3923⟩,⟨Z564,Z1712,Z2839,Z4000⟩,⟨Z897,Z1958,Z3247,Z4075⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3658,Z4159⟩⟩,⟨⟨(R Z298 u69 69),Z1544,Z2655,Z3942⟩,⟨(R Z665 u69 69),Z1800,(R Z2885 u64 64),Z4018⟩,⟨Z967,Z2017,Z3301,Z4097⟩,⟨Z1200,Z2371,Z3763,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1265 121),Z2418,Z3868⟩,⟨Z473,Z1588,Z2691,Z3965⟩,⟨(R Z775 u80 80),Z1860,(R u58 (R u57 Z2955 57) 58),Z4041⟩,⟨Z1027,Z2055,Z3327,Z4130⟩⟩,⟨⟨Z157,(R (R Z1366 u28 28) u59 59),(R (R Z2483 u80 80) u108 108),Z3909⟩,⟨Z547,(R Z1654 u92 92),Z2765,Z3984⟩,⟨(R u16 Z796 16),(R u37 Z1906 37),Z3204,Z4062⟩,⟨(R u85 Z1104 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3572,(R Z4146 u114 114)⟩⟩,⟨⟨Z184,Z1529,(R Z2642 u123 123),Z3927⟩,⟨(R (R Z589 u28 28) u44 44),(R u106 Z1749 106),Z2849,Z4004⟩,⟨Z923,(R u101 Z1985 101),(R Z3262 u123 123),Z4079⟩,⟨(R u85 Z1166 85),Z2325,Z3670,Z4164⟩⟩,⟨⟨Z336,Z1553,Z2659,Z3946⟩,⟨Z671,Z1810,Z2907,Z4022⟩,⟨Z971,Z2030,Z3305,Z4101⟩,⟨Z1214,Z2379,Z3787,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1219,Z2394,Z3826⟩,⟨(R Z401 u80 80),Z1563,Z2664,(R Z3953 u114 114)⟩,⟨(R (R Z719 u74 74) u80 80),Z1817,(R u121 Z2940 121),Z4029⟩,⟨Z982,Z2044,Z3310,Z4107⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),Z2426,Z3886⟩,⟨Z521,Z1596,(R Z2696 u114 114),Z3971⟩,⟨(R u16 Z784 16),(R Z1870 u108 108),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4048⟩,⟨(R Z1040 u92 92),Z2062,Z3339,Z4135⟩⟩,⟨⟨Z173,(R (R Z1392 u92 92) u123 123),(R Z2537 u114 114),Z3915⟩,⟨Z555,Z1659,Z2795,Z3990⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),(R Z3210 u122 122),Z4067⟩,⟨(R u85 Z1109 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3614,Z4152⟩⟩,⟨⟨Z191,Z1537,Z2648,Z3933⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1773,Z2856,Z4011⟩,⟨Z941,(R u101 Z1996 101),Z3294,Z4086⟩,⟨(R u85 Z1171 85),(R u106 Z2361 106),Z3722,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1223,Z2411,Z3832⟩,⟨(R Z405 u80 80),Z1580,Z2678,Z3957⟩,⟨Z724,(R Z1842 u44 44),(R u121 Z2944 121),Z4033⟩,⟨Z989,Z2048,Z3316,Z4112⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2431,Z3899⟩,⟨Z539,Z1600,(R u37 (R u21 Z2716 21) 37),Z3976⟩,⟨(R u16 Z789 16),(R u101 Z1891 101),(R u121 Z3137 121),Z4052⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),Z3500,Z4139⟩⟩,⟨⟨Z177,(R u85 Z1487 85),Z2613,Z3919⟩,⟨Z559,(R u101 (R u65 Z1698 65) 101),Z2811,Z3997⟩,⟨Z883,(R u101 Z1938 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4072⟩,⟨Z1129,(R (R Z2220 u108 108) u123 123),Z3652,Z4156⟩⟩,⟨⟨Z288,Z1541,Z2652,Z3938⟩,⟨Z648,Z1797,(R Z2880 u64 64),Z4015⟩,⟨Z957,(R u101 Z2000 101),Z3298,Z4092⟩,⟨Z1193,(R u106 Z2367 106),Z3760,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1227,Z2415,Z3862⟩,⟨(R Z455 u74 74),Z1585,Z2682,Z3961⟩,⟨(R Z772 u80 80),Z1847,(R u58 (R u57 Z2950 57) 58),Z4037⟩,⟨(R Z1015 u28 28),Z2052,Z3321,Z4126⟩⟩,⟨⟨Z139,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3905⟩,⟨Z544,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3980⟩,⟨(R u16 Z793 16),(R u101 Z1898 101),Z3158,(R Z4057 u114 114)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3515,(R Z4143 u114 114)⟩⟩,⟨⟨Z181,Z1511,Z2630,Z3924⟩,⟨Z565,Z1724,Z2840,(R Z4001 u114 114)⟩,⟨Z898,(R u37 Z1959 37),(R Z3258 u123 123),Z4076⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3660,Z4161⟩⟩,⟨⟨Z331,Z1545,Z2656,Z3943⟩,⟨(R Z668 u69 69),Z1801,Z2900,Z4019⟩,⟨Z968,Z2023,Z3302,Z4098⟩,⟨Z1201,(R u106 Z2372 106),Z3775,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1268 121),Z2420,Z3880⟩,⟨Z512,Z1589,Z2692,Z3966⟩,⟨Z776,(R Z1865 u108 108),Z3052,(R Z4042 u114 114)⟩,⟨Z1031,Z2056,Z3328,Z4131⟩⟩,⟨⟨Z158,Z1384,(R (R Z2484 u80 80) u108 108),(R Z3910 u114 114)⟩,⟨Z548,(R (R Z1655 u80 80) u92 92),Z2766,Z3985⟩,⟨(R u16 Z797 16),(R u37 Z1908 37),(R Z3205 u122 122),Z4063⟩,⟨(R u85 Z1105 85),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3575,(R Z4147 u114 114)⟩⟩,⟨⟨Z185,Z1530,(R Z2644 u123 123),Z3928⟩,⟨(R (R (R Z612 u74 74) u80 80) u92 92),(R u106 Z1753 106),Z2850,Z4006⟩,⟨Z926,(R u101 Z1986 101),(R Z3263 u123 123),Z4080⟩,⟨(R u85 Z1167 85),Z2329,Z3690,Z4165⟩⟩,⟨⟨Z346,Z1557,Z2660,Z3948⟩,⟨Z706,Z1811,Z2909,Z4024⟩,⟨Z972,Z2031,Z3306,Z4102⟩,⟨Z1215,Z2382,Z3789,Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
