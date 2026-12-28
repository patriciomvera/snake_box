import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1969566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953610063926) (lf 57349) (lf 57349)) (lf 1315079681447600132) (lf 869298094524989600) (lf 1085498367919390896)) (node (lf 918820095555379332) (lf 15906250925) (lf 1695823) (lf 137455464071358)) (node (lf 47832446984199) (lf 12282388627) (lf 119311441666201) (lf 3277107)) (node (lf 8117414157133615890572) (lf 68723839311925) (lf 123709890961617) (lf 100065222246416))) (node (node (node (lf 9463472261) (lf 131955757547606) (lf 9463472261) (lf 9463472261)) (lf 10847144907794660253702) (lf 127008023060679) (lf 2007219)) (node (lf 7674638256168252850312) (lf 7449600047) (lf 1712209) (lf 3260675)) (node (lf 1253401) (lf 1499191) (lf 1810525) (lf 3162439)) (node (lf 122606352326807) (lf 106115557073053) (lf 4353927054535982366758) (lf 1245208))) (node (node (lf 10134610055) (lf 468400752277372964) (lf 119311039013063) (lf 7986798647)) (node (lf 1677893637) (lf 62125695688745) (lf 8265082710607389065360) (lf 3293461)) (node (lf 7969822190145161576584) (lf 101717107974313) (lf 139103322218653) (lf 3277149)) (node (lf 35736342732817) (lf 11732417495893935570990) (lf 128108608430249) (lf 98966650126366))) (node (node (lf 92919001325703) (lf 483375) (lf 1679437) (lf 2056411)) (node (lf 810733705035423876) (lf 106114751766673) (lf 52232641372183) (lf 3309861)) (node (lf 981886983818403986) (lf 4228341787) (lf 123710025097375) (lf 3260783)) (node (lf 123708011454623) (lf 12819226783) (lf 16175194319) (lf 131952670539816)))) (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 5167947781) (lf 974931)) (node (lf 96217938927759) (lf 12684992653) (lf 7449731143) (lf 1024113)) (node (lf 118207768879251) (lf 33538661720085) (lf 119311374549144) (lf 3277117)) (node (lf 17044242358287) (lf 68723570810909) (lf 1013431976714698912) (lf 126453501706256))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 127008023044231) (lf 2023603)) (node (lf 3422740499) (lf 11879702671) (lf 132505178595529) (lf 3350935)) (node (lf 13745371906056) (lf 531458844581576742) (lf 6510321741) (lf 3342663)) (node (lf 8191210140627843072142) (lf 139100905971885) (lf 9076870068535266394278) (lf 86871887822876))) (node (node (lf 13356032135) (lf 128105521160357) (lf 8560226109437932765320) (lf 2023607)) (node (lf 3556941829) (lf 62125695672361) (lf 745555) (lf 3326231)) (node (lf 50029859676187) (lf 101717107875993) (lf 53332690034775) (lf 3277151)) (node (lf 87045020344130017658339344) (lf 106115691405471) (lf 1639378441399271468) (lf 123155906297886))) (node (node (lf 92919001325701) (lf 1532079) (lf 7315497029) (lf 8389615677)) (node (lf 47830433718291) (lf 8855234388183685070992) (lf 531472590289027094) (lf 3227943)) (node (lf 51131384569883) (lf 12819341499) (lf 14967038159) (lf 3162491)) (node (lf 123705863938193) (lf 35738221944865) (lf 1080995317645164718) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1630279) (lf 811091)) (node (lf 1187857) (lf 1433647) (lf 14027448519) (lf 925761)) (node (lf 118207768879239) (lf 32988905898004) (lf 8255152219) (lf 3244351)) (node (lf 52228882882575) (lf 106115557187741) (lf 1884387) (lf 86871619387416))) (node (node (node (lf 1543577607) (lf 131956831289446) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 44535120453701) (lf 1859795)) (node (lf 10403111059) (lf 16040452263) (lf 132505178579145) (lf 3178765)) (node (lf 101715631349911) (lf 101717107859607) (lf 6241755165) (lf 3260747)) (node (lf 35736342749213) (lf 1564735) (lf 7584161895) (lf 105563585773596))) (node (node (lf 40133852209159) (lf 6789194545579406164104) (lf 647245) (lf 2056315)) (node (lf 99516339626131) (lf 62125695639569) (lf 14430134419) (lf 3326235)) (node (lf 87421711769747) (lf 106115288604825) (lf 52232641437727) (lf 3162467)) (node (lf 88521357631641) (lf 12953575607) (lf 131957301805228) (lf 138549069316126))) (node (node (lf 110511187435657) (lf 4094042157) (lf 14832771277) (lf 1139548161054703836)) (node (lf 47830433718279) (lf 3557187603) (lf 122609976533143) (lf 3162411)) (node (lf 51131384569877) (lf 1548349) (lf 1843297) (lf 3309947)) (node (lf 123708011454617) (lf 106115691421873) (lf 132507192107241) (lf 131953475846196)))) (node (node (node (node (lf 4630618117) (lf 131954818023496) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 47833655336967) (lf 2023669)) (node (lf 2951695242168969052172) (lf 4228243495) (lf 16040714439) (lf 3187075)) (node (lf 118209782145159) (lf 9002857885867424759956) (lf 8255135771) (lf 3227973)) (node (lf 88521357615255) (lf 139100906021021) (lf 61029808136231) (lf 105563317338136))) (node (node (lf 4764917767) (lf 1384489) (lf 468414498119122952) (lf 974951)) (node (lf 1946329107) (lf 8781505959783715618958) (lf 132506252353737) (lf 3326223)) (node (lf 6789122479188201341064) (lf 9076626847213796245654) (lf 123709890977949) (lf 3211601)) (node (lf 53328528793625) (lf 35738356211743) (lf 7584161833) (lf 126454307012636))) (node (node (lf 40133852274697) (lf 8560118009301034123400) (lf 1695949) (lf 1702428837122097210)) (node (lf 99516339626117) (lf 106114751783057) (lf 6174687252) (lf 3178789)) (node (lf 120409073885339) (lf 864792845361676440) (lf 123710025162959) (lf 3342691)) (node (lf 106113677910169) (lf 12819325111) (lf 1648379043718479918) (lf 109962437656616))) (node (node (lf 1155085) (lf 7315234853) (lf 15906611405) (lf 1139544861982818492)) (node (lf 47832446984211) (lf 12282405043) (lf 9076798002144061472918) (lf 3309867)) (node (lf 103914654638235) (lf 68723570860085) (lf 6510321697) (lf 85771570872336)) (node (lf 1351717) (lf 869299194305118384) (lf 132507057856721) (lf 117659958689846))))) (node (node (node (node (node (lf 155653) (lf 138550679928886) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 1613893) (lf 1085498367650955440)) (node (lf 9961593105863934074886) (lf 12684992677) (lf 5436465223) (lf 137454927200446)) (node (lf 84022336846697872777953286) (lf 1482805) (lf 123709622395033) (lf 3309875)) (node (lf 1302559) (lf 35738221912093) (lf 123709890961569) (lf 109960827043856))) (node (node (node (lf 10000343173) (lf 1835104) (lf 10000343173) (lf 10000343173)) (lf 10847144912192706764806) (lf 118210990497927) (lf 2056439)) (node (lf 1204243) (lf 4058562945784431820814) (lf 53331750363153) (lf 3293443)) (node (lf 18143619768341) (lf 34638307680279) (lf 6510321755) (lf 3211591)) (node (lf 8191075032088930599054) (lf 139101174472877) (lf 131407277777095) (lf 126454038577176))) (node (node (lf 11208351879) (lf 468396903785332744) (lf 114912455614601) (lf 7986667575)) (node (lf 3556974613) (lf 35737416622097) (lf 8855378520966094717072) (lf 3227927)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 139103053652125) (lf 3342685)) (node (lf 53328528777233) (lf 11732417495893935505438) (lf 132506789159081) (lf 100066161770526))) (node (node (lf 110511187370119) (lf 163831125229612) (lf 5436448837) (lf 2056379)) (node (lf 1237015) (lf 132504104607917) (lf 531476438915366982) (lf 3326245)) (node (lf 981886983952621714) (lf 8254906427) (lf 15101321375) (lf 3285391)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 16175194287) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 1572928) (lf 1204357) (lf 1204357)) (lf 94569275629700) (lf 1459208065542299652) (lf 974899)) (node (lf 113810124972175) (lf 15906349229) (lf 5302181903) (lf 1024097)) (node (lf 87421443301511) (lf 32988906012708) (lf 123159866572952) (lf 3326269)) (node (lf 34636696870935) (lf 68723570745373) (lf 1013431976446263456) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 1884262) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 963883583378350214) (lf 2056419)) (node (lf 3025491222364862709779) (lf 16040468655) (lf 132506252353743) (lf 3178761)) (node (lf 17593863946248) (lf 531458844581576726) (lf 8389402717) (lf 3162443)) (node (lf 1318945) (lf 139100905971869) (lf 9076870068535266164902) (lf 92369446043676))) (node (node (lf 7305658333200028598407) (lf 101716705222793) (lf 8560262138234951729288) (lf 16577781975)) (node (lf 83417800140907063963435012) (lf 35737416605713) (lf 679955) (lf 3162395)) (node (lf 10404369013426501156891) (lf 106115288703145) (lf 53332690001999) (lf 3293535)) (node (lf 87046201075363972919820312) (lf 12953575611) (lf 139104396091597) (lf 1294366))) (node (node (lf 110511187370117) (lf 12483674284) (lf 5167947789) (lf 68727731888189)) (node (lf 30238650343447) (lf 1466419) (lf 531476438915268630) (lf 3260711)) (node (lf 51129505521685) (lf 12685107355) (lf 14967038111) (lf 3187075)) (node (lf 123708011454621) (lf 4362575921) (lf 1974385) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 123158724870216) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 47834058006599) (lf 811059)) (node (lf 26940249612297) (lf 3288719399) (lf 14966989007) (lf 794689)) (node (lf 100615985488019) (lf 103915996881045) (lf 6376087635) (lf 3326271)) (node (lf 52231030431767) (lf 139101174472891) (lf 1892455) (lf 92369177608216))) (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 819750800968704134) (lf 57729259987013) (lf 1859763)) (node (lf 7748434236364146507923) (lf 12819226767) (lf 114912724066449) (lf 3244301)) (node (lf 119307817394327) (lf 7010591510958326464662) (lf 8389369885) (lf 3293515)) (node (lf 53328528793629) (lf 35738356244535) (lf 7047274569) (lf 109961632350236))) (node (node (lf 40134925950983) (lf 8560118009301034123428) (lf 745549) (lf 8389615707)) (node (lf 86321931657349) (lf 91882494649641645491191824) (lf 14698569875) (lf 3178785)) (node (lf 102815008792731) (lf 864792845495992488) (lf 12913153249393756454942) (lf 3195235)) (node (lf 106113677910173) (lf 106115691307167) (lf 138554371571884) (lf 98967321215016))) (node (node (lf 110512261243017) (lf 7315267629) (lf 15906513101) (lf 1139548161054703804)) (node (lf 47832447000599) (lf 3959873587) (lf 9076798002144061571270) (lf 3195179)) (node (lf 2213753419977885646860) (lf 35738222026805) (lf 53332690051153) (lf 3342715)) (node (lf 123708011454609) (lf 106115691389089) (lf 132507192107217) (lf 138550545711156)))) (node (node (node (node (lf 2483200005) (lf 138551887888456) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 56630687948871) (lf 2056437)) (node (lf 2951695242168969035784) (lf 3154436111) (lf 16040845519) (lf 3195139)) (node (lf 6715326495144419672198) (lf 9002839869819446395028) (lf 14967087323) (lf 3260741)) (node (lf 88521357615247) (lf 106115557138605) (lf 4353927054535982596166) (lf 109961363914776))) (node (node (lf 4765048839) (lf 26940786663461) (lf 468418346611163144) (lf 974935)) (node (lf 3556941843) (lf 1450033) (lf 123709085524113) (lf 3178773)) (node (lf 7969714099905612644488) (lf 9076653869361651826838) (lf 139103053766813) (lf 3178845)) (node (lf 53328528793617) (lf 35738356146207) (lf 7047028777) (lf 131951865233436))) (node (node (lf 40134926016521) (lf 8560118009301034107016) (lf 1794253) (lf 2072827)) (node (lf 702645114753925252) (lf 132504104607919) (lf 5503483924) (lf 3195173)) (node (lf 120409073901723) (lf 4228358203) (lf 15101321431) (lf 3244397)) (node (lf 123705863954585) (lf 12819325087) (lf 1648378493358686254) (lf 123156577386536))) (node (node (lf 9887797121270329483268) (lf 11879686309) (lf 14832738445) (lf 16040845503)) (node (lf 30238650327047) (lf 12550840499) (lf 9076798001593970114710) (lf 3326251)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 436900847076114464) (lf 86871082516496)) (node (lf 29140078370853) (lf 869299194305118368) (lf 132507057660081) (lf 123157516910646))))) (node (node (node (node (node (lf 155655) (lf 109964048269376) (lf 155655) (lf 155655)) (lf 95119098552453) (lf 5167980613) (lf 1085497268139327664)) (node (lf 9961593105864873598982) (lf 11611185293) (lf 6376005711) (lf 135255903944894)) (node (lf 84023517438318590189256710) (lf 33538661834789) (lf 123159866687688) (lf 3178813)) (node (lf 52229017165847) (lf 33538661785629) (lf 1013431976714764496) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 126458870415456) (lf 11074084997) (lf 11074084997)) (lf 10847144912193109417990) (lf 127007083520135) (lf 2023651)) (node (lf 1543675923) (lf 11879702695) (lf 101553901350691461298487312) (lf 3318163)) (node (lf 13745439023113) (lf 30239992635415) (lf 8389369947) (lf 3227975)) (node (lf 8191210140627843104918) (lf 139101174472861) (lf 131407277777063) (lf 131951596797976))) (node (node (lf 11208417415) (lf 468400752277372936) (lf 8560262142083443769540) (lf 2023655)) (node (lf 1946329093) (lf 35737416605737) (lf 1728595) (lf 3277079)) (node (lf 17044376608787) (lf 106115288719529) (lf 1008927827197264028) (lf 3211615)) (node (lf 35736342700049) (lf 11732412989545260630046) (lf 128108541313192) (lf 105563719991326))) (node (node (lf 110512261111943) (lf 1433773) (lf 6241787981) (lf 2072701)) (node (lf 17044108140563) (lf 132504104607913) (lf 423386199232135190) (lf 3162407)) (node (lf 1286173) (lf 3959840795) (lf 14967070935) (lf 3342703)) (node (lf 123705863938201) (lf 1581121) (lf 16040911055) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 98967322140804) (lf 112713432342661) (lf 1007715)) (node (lf 927837190414786694) (lf 15906218125) (lf 7449862223) (lf 1024065)) (node (lf 100615985504407) (lf 32988906012692) (lf 1794139) (lf 3162431)) (node (lf 52231030431771) (lf 95509714830349899919622172) (lf 1013430876934635680) (lf 138548129792016))) (node (node (node (lf 7231862348606289805445) (lf 1966192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707719) (lf 1035941177416278150) (lf 2056403)) (node (lf 10134659219) (lf 12819226791) (lf 123709085573265) (lf 3211529)) (node (lf 17593863929864) (lf 531454995955236886) (lf 6510321693) (lf 3195211)) (node (lf 18144022470681) (lf 139100905906333) (lf 9076870067985174806694) (lf 98966515908636))) (node (node (lf 1122313) (lf 128105521225897) (lf 8560262142083443769480) (lf 16577781943)) (node (lf 86321931657363) (lf 35737416572945) (lf 5839151123) (lf 3244315)) (node (lf 10404369013426366930962) (lf 106115288703129) (lf 53332690001951) (lf 3318163)) (node (lf 87046201075363972919820304) (lf 106115691372719) (lf 139104396091565) (lf 126454441230366))) (node (node (lf 110512261111941) (lf 1417261) (lf 7315628109) (lf 8389369917)) (node (lf 47830836387863) (lf 3691421747) (lf 122610110881991) (lf 3309863)) (node (lf 51131384602653) (lf 12819325083) (lf 14966972575) (lf 3219847)) (node (lf 106113677861009) (lf 4362477601) (lf 7583965233) (lf 1474612)))) (node (node (node (node (lf 2483101701) (lf 1638472) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 56630151028807) (lf 679987)) (node (lf 2951623176328392572936) (lf 4228259887) (lf 16040730831) (lf 1729450434148171840)) (node (lf 118209782145171) (lf 6936804533563976614036) (lf 8255168603) (lf 3350935)) (node (lf 52231030431759) (lf 103916399665309) (lf 61029808365639) (lf 98966247473176))) (node (node (node (lf 4764803079) (lf 138554572243056) (lf 4764803079) (lf 4764803079)) (lf 1035923583082487942) (lf 40136939708425) (lf 9224480056518695862450)) (node (lf 1220629) (lf 16040583343) (lf 132506252353741) (lf 3211535)) (node (lf 88520954912905) (lf 9076653869361651925158) (lf 105181121531399715726917660) (lf 3342667)) (node (lf 18144022437905) (lf 35738356244511) (lf 7047274537) (lf 123155772080156))) (node (node (lf 22541666164741) (lf 8560081976655523119240) (lf 745551) (lf 8389615675)) (node (lf 99516339658901) (lf 106114751783081) (lf 6241689621) (lf 3211553)) (node (lf 120407194837147) (lf 833265998702641304) (lf 123710025195735) (lf 3228003)) (node (lf 123705863954589) (lf 12953575599) (lf 1957999) (lf 100066832859176))) (node (node (lf 7379382255801213173892) (lf 4094009381) (lf 14832738501) (lf 1139548161054572732)) (node (lf 30238650327059) (lf 3691405331) (lf 8191327264458147414166) (lf 3244331)) (node (lf 3394471143134332141580) (lf 35738222026781) (lf 6510338141) (lf 3342721)) (node (lf 7084274890716363292816) (lf 106115557105825) (lf 132507192107185) (lf 105565330604086)))) (node (node (node (node (lf 4630683653) (lf 1753174) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 56630687883271) (lf 2007267)) (node (lf 7674638247921714299016) (lf 7449468967) (lf 14966972559) (lf 3227907)) (node (lf 7895918115861830975622) (lf 9002857884217955877012) (lf 14832853147) (lf 3293509)) (node (lf 105014166282395) (lf 106115557138589) (lf 4353927054535982596134) (lf 117657945423896))) (node (node (lf 10134560903) (lf 22542605918217) (lf 468418346611146760) (lf 974903)) (node (lf 29139004497941) (lf 35737416622121) (lf 132505178546321) (lf 3195157)) (node (lf 7969822190145161576596) (lf 9076653868811560468630) (lf 139103322218701) (lf 3195229)) (node (lf 18143888220177) (lf 34638576148511) (lf 132506789404873) (lf 138548935098396))) (node (node (lf 40134926082057) (lf 385069) (lf 1794255) (lf 16980599003)) (node (lf 810733705035423890) (lf 106114751766697) (lf 6174572564) (lf 3227941)) (node (lf 837756402579759250) (lf 4094124083) (lf 123710025162911) (lf 3342701)) (node (lf 106113677910161) (lf 12819292335) (lf 16175194343) (lf 1376296))) (node (node (lf 9887797121271134789636) (lf 12685025453) (lf 15906480269) (lf 137455464202462)) (node (lf 47830836371463) (lf 12148170899) (lf 123709622509769) (lf 3178801)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 123710025212121) (lf 92368640737296)) (node (lf 29139809902597) (lf 869299194305052832) (lf 1085498367919587536) (lf 1490998))))) (node (node (node (node (node (lf 141838207991812) (lf 117660629778496) (lf 141838207991812) (lf 141838207991812)) (lf 99517145063557) (lf 4899512325) (lf 1007735)) (node (lf 87420906365063) (lf 15906218149) (lf 6375989319) (lf 1126035162746568894)) (node (lf 100615582834835) (lf 29140480991253) (lf 123159866687640) (lf 3244349)) (node (lf 52231030448159) (lf 68723570810925) (lf 1013431976714764448) (lf 1179664))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 127008023109831) (lf 2023635)) (node (lf 3422724115) (lf 12819243183) (lf 123709085573321) (lf 3326211)) (node (lf 17593863946260) (lf 279253416822489110) (lf 6241869853) (lf 3260743)) (node (lf 8191210140627843104910) (lf 103915996946589) (lf 9076870068535266394310) (lf 138548666662936))) (node (node (lf 13355901063) (lf 468400752277356552) (lf 7969930299079227113608) (lf 2023639)) (node (lf 3557007381) (lf 26941055115281) (lf 712787) (lf 3293463)) (node (lf 32437673631771) (lf 106115288719513) (lf 1826911) (lf 3244383)) (node (lf 53330676293657) (lf 106115691405495) (lf 1639371844329504812) (lf 109961766567966))) (node (node (lf 110510650499205) (lf 1532077) (lf 6241755205) (lf 8389615709)) (node (lf 30238247673875) (lf 132504104607889) (lf 531476438915366934) (lf 3211559)) (node (lf 51129237069845) (lf 8254873627) (lf 14967070879) (lf 3252619)) (node (lf 106113677893777) (lf 35738356260897) (lf 16040911023) (lf 105565196386356)))) (node (node (node (node (lf 9798992004) (lf 131954281152576) (lf 9798992004) (lf 9798992004)) (lf 98967590576260) (lf 13691822212) (lf 1007667)) (node (lf 927837191354310790) (lf 8707709976289488437388) (lf 6375989263) (lf 925793)) (node (lf 100615582834823) (lf 29140413874196) (lf 6376104027) (lf 3211583)) (node (lf 34636696838159) (lf 106115557187765) (lf 23757373539) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 2064508) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 1646665) (lf 2056371)) (node (lf 10403094675) (lf 11745419407) (lf 123709085556937) (lf 3326217)) (node (lf 119307280507029) (lf 531458844581478422) (lf 8389369933) (lf 3244363)) (node (lf 18144022470673) (lf 9298010295745849426076) (lf 1908841) (lf 100066027552796))) (node (node (lf 22541666164743) (lf 128105521160329) (lf 8560262142083443753096) (lf 16577650871)) (node (lf 99516071190675) (lf 62126769446953) (lf 14698602707) (lf 3277083)) (node (lf 10404369013426501148690) (lf 101716973658265) (lf 52232909938719) (lf 3342687)) (node (lf 87046201075363972919787536) (lf 106115691372703) (lf 132507057627309) (lf 131951999451166))) (node (node (lf 92919001391241) (lf 3288703013) (lf 14027432133) (lf 563017030879117372)) (node (lf 30238247673863) (lf 3959857203) (lf 122610110881943) (lf 3326247)) (node (lf 51129237020685) (lf 9224227824150620029082) (lf 8265145767599913156766) (lf 3277179)) (node (lf 123705863905425) (lf 292768064666468384) (lf 4169459615997977296944) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 126457259802696) (lf 4630585349) (lf 4630585349)) (lf 30239321546759) (lf 56630687899719) (lf 549504032302579762)) (node (lf 2951695233922430500872) (lf 3288719375) (lf 14966972615) (lf 3162371)) (node (lf 100615985488007) (lf 9002857885867424759972) (lf 6376087579) (lf 3178821)) (node (lf 3468267126628559306766) (lf 139100906021045) (lf 56631493189671) (lf 100065759117336))) (node (node (lf 2617434119) (lf 1035927981531652230) (lf 468418346611163204) (lf 16980549813)) (node (lf 1677893651) (lf 16040452239) (lf 123709085556881) (lf 3244303)) (node (lf 119307817394325) (lf 9076653869361651925142) (lf 139103322218715) (lf 3178833)) (node (lf 35736342749209) (lf 35738356211759) (lf 7584161865) (lf 1277980))) (node (node (lf 22541666230281) (lf 8560118005452542083208) (lf 181425459019852) (lf 8255135803)) (node (lf 99516071190661) (lf 132503030849705) (lf 6174687300) (lf 3326241)) (node (lf 120407060603027) (lf 864792845495894168) (lf 15101321435) (lf 3309923)) (node (lf 88521357598865) (lf 12953575583) (lf 1648379043718676558) (lf 105564391079976))) (node (node (lf 7379454317793297612932) (lf 3020201997) (lf 15906480325) (lf 1139548160517701820)) (node (lf 47830836371475) (lf 11289668611578937106450) (lf 9076798002144061571222) (lf 3260715)) (node (lf 88521223397525) (lf 33539064504349) (lf 53332690051105) (lf 83572547584016)) (node (lf 8264866511433774596240) (lf 7121298999747529801888) (lf 132507192074417) (lf 109963377180726)))) (node (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 12027736546106405347334) (lf 2007251)) (node (lf 7674638256168252850316) (lf 4228243471) (lf 16040714383) (lf 3252619)) (node (lf 7896026205551422750854) (lf 9002857885867424645268) (lf 9224371956933029675162) (lf 3342661)) (node (lf 105014166282391) (lf 139101174472885) (lf 4353900032388126785574) (lf 123155503644696))) (node (node (lf 13355786375) (lf 26940786647049) (lf 114912455614661) (lf 7986798679)) (node (lf 1946361877) (lf 26941189333009) (lf 132506252353681) (lf 3227925)) (node (lf 7969822186296669536392) (lf 106115288719541) (lf 123709890863261) (lf 3244381)) (node (lf 35736342732825) (lf 34638307647519) (lf 132506789404841) (lf 92369580261406))) (node (node (lf 79791760533807327459983364) (lf 483373) (lf 14631420108) (lf 16980598971)) (node (lf 810733704834072708) (lf 132503030833321) (lf 1761367) (lf 3260709)) (node (lf 981871590655615122) (lf 8254890043) (lf 15101321423) (lf 3211631)) (node (lf 123705863954577) (lf 12819292319) (lf 132507192058031) (lf 126455112319016))) (node (node (lf 112710479093893) (lf 11879686285) (lf 8707854109071898083468) (lf 137455464202430)) (node (lf 47832447049751) (lf 12550856883) (lf 123709622509721) (lf 3211569)) (node (lf 8117414157133615939724) (lf 35738221977629) (lf 123710025179297) (lf 98965710602256)) (node (lf 1315075283132653572) (lf 869299194036617376) (lf 1085498367919587504) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138a41bc41709c5 0xcea41cc41b0a96 0xc7a199c3330c52 0xcda18ac3150c42) (w 0x81c18a433b85f2 0x131c273483b81b2 0xf2c1ea826a907b 0x13ac30484e48797)) (q (w 0x19e430d867689cb 0x1826061830c89d7 0x15a4279467785da 0x30c09346798c8e) (w 0x19fc158833c907f 0xe641d6826b07ba 0xadc046484189d6 0x18a431985a89087))) (q (q (w 0x211e0798126908b 0x2126313862d0cf9 0x2be0bb80af02b9 0x5ec0c0836b02c5) (w 0x212e2ab845e82ef 0x3fc426c2ed0655 0x214632384f6909f 0x13d627a862709f1)) (q (w 0x1f4227cc7630dd5 0x1bae414881103c2 0x1f5a429c1db0281 0x9aa42ac34f069a) (w 0x19d21e9c3c907a6 0x7643e448578cb6 0x12e42c2485983e2 0x217631b885690b7)))) (q (q (q (w 0xea433a485f873e 0xf8413548618cb6 0xf442ee867e90c7 0x1f443e7864d0cb6) (w 0xcca432c7c30f9a 0xf7c19b486787be 0xd243fa48698c92 0xd443ea486b8fae)) (q (w 0x1e62435c86b068e 0x21ac3cb8793068a 0x14641b3814e90db 0x21be43487f48a33) (w 0x21543c9834b0f31 0x2014281880890e3 0x21d632d867290e7 0x21de2ad842309e9))) (q (q (w 0x9aa43cc1e30f51 0x18a418c487b8406 0x21fe16e826a90fb 0x22063d883510f55) (w 0x220e14f829b0651 0x68a442c2e50801 0x12e42c6488783a2 0x1ecc28187b49113)) (q (w 0x2236176830e9117 0x19ca352c6a50d8d 0x1f4a363c6210c5e 0x215642a87e706a2) (w 0x115c37c874d0e65 0xb941fc488f84c6 0x108e211800e9123 0x19d2449c2030629))))) (q (q (q (q (w 0xffa44ac637073e 0x1bea44bc1d907ae 0xcda37dc2630d52 0x8b419948998c92) (w 0x22761eb81a89137 0xe7c10183cb07f1 0xeac31b8674913f 0x228e32f826a9143)) (q (w 0x1f92361c7670d85 0x1f52452c7d30692 0x2296452834f0686 0x229e3d583490f5d) (w 0x11be225846f0899 0x9aa364c6a90d91 0x172c27548a984f6 0xeac18c45438a86))) (q (q (w 0x22b61ec826a9157 0x22be3f581f10fcd 0x22c60f281e31011 0x22ce0f281d10f91) (w 0x147a45ac4c709b5 0x14f42c248b78cba 0x22ee32483389173 0x98a45ec61509b5)) (q (w 0x158c2c546f98df2 0x150445048bf83b6 0x146c23a845e9183 0x11d62c5858d092e) (w 0x210642086210ce1 0x55e26981570a3d 0x134e16e820304b5 0x230e2e682df0c09)))) (q (q (q (w 0x22760f085631139 0x22ae17c86371155 0x23160878107001d 0x231e0f183a50801) (w 0xc32464c0710275 0x196c33e48cb8c2a 0x233e02d8776919b 0x1bd4468c7670d39)) (q (w 0xea413548d3800e 0x234439748d5872e 0x1cba468c457000e 0xbb419448d78ece) (w 0xe641d6826a91b3 0x1a9e35486a68733 0x22aa354c2ff0c69 0xbfc13548db81a2))) (q (q (w 0x237e06c88aa91bb 0x136231ac65d0c69 0xfea470c52d018e 0x190c27148e3878e) (w 0x239e1b883fc91cb 0x117a472c4c711c9 0x180c2ff84910b9e 0x23ae26384d891d3)) (q (w 0x23b630182810bf9 0x174a427c643109d 0x9aa477c5fd11da 0xe841e948f18cc6) (w 0x23ce0e9840107fe 0x1a47ac0bf0f59 0xfe234ec69f0d3a 0x136234fc2ad054a)))))) (q (q (q (q (q (w 0x174a47bc30f0c2a 0x23e62ff860308e6 0x9aa47dc2f9062d 0x234c13148fd8456) (w 0x1bd637a826291a7 0x115a47fc6130651 0xe3c135472f8e5e 0xe9c1ca826a9203)) (q (w 0x240e05f87b2872b 0xc3a141c2830631 0x30c47a49058186 0x17402c877c91eb) (w 0x1a6434b80068efb 0x1a6629684d88d2f 0x1392483c3d10cfd 0x3bc095490981c6))) (q (q (w 0x24360aa845e9217 0xcba487c2ff06dd 0x19fa488c6430772 0x182c19349138cb6) (w 0xcbe1d88327865e 0x1b2a305c0ed0f85 0xf6c34346cb8ed6 0x245e063830c922b)) (q (w 0x2466071804d0271 0x50a48ac6631229 0x38c274491b80e6 0x24061cd8900923b) (w 0x247e30184730bfd 0x166a490c05d0489 0x2402491c4e90c22 0x24961ff83fb05b2)))) (q (q (q (w 0xc5a493c0bf0f5d 0xa04339862f04f6 0x24ae29984d89253 0x5260a38149111d) (w 0xfec13e839104d5 0x1554279492d87fe 0x9ec18a492f899e 0x156c34049318802)) (q (w 0x1e0a499c64f07a2 0x9aa49ac05d00ae 0x1a0249bc3910742 0x21bc3e249398ac6) (w 0x1002437c0e301da 0x18442cf493b83d6 0x24fe16d83fe927b 0xffc20083cd126d))) (q (q (w 0x9ac49b88e29283 0x238e4a082e305b6 0x250629e84af0b19 0x162a2aec55d0b15) (w 0x161a4a1c4ab0ab2 0xc524a2c5550a72 0xa941ff494781aa 0x240417084009293)) (q (w 0x249649283d50796 0x10024a5c62f0631 0x9aa4a6c5d10502 0x10041e383cd05c6) (w 0x24f4274494f87f6 0x25460a9836e927b 0x254e32483d10669 0x8e01180250629))))) (q (q (q (q (w 0x205a4aac6490675 0x22a24abc5bb0b6a 0xc7c17d88a9854e 0x20f218fc4010632) (w 0xaac33f49598c76 0x16324adc3cb07fe 0x1a9c003495d88e6 0x257e2ad84f48d4f)) (q (w 0x24024b0c05b0879 0x252419a496385b6 0x18644834949879a 0x16e441649078c36) (w 0xffc1e6890092cb 0x3fc3e749678802 0x2240d449699002 0x22b61ee88ac8113))) (q (q (w 0x19fc4b5c2b10669 0x25b6324865b07ba 0x2142141c2830635 0x2408f48518ab6) (w 0xa94199411f8016 0x1924456833a92df 0x25561e8895492e3 0x25b617c896d11a9)) (q (w 0x36a4b9c8f10cfd 0x24aa06dc00d0012 0x19244894975898e 0xe8c1c9826a92ef) (w 0x25ee063892a92f3 0xebe1328269075d 0x25f64bc82ab1225 0x25be1e6896f07fd)))) (q (q (q (w 0x1f424bfc3cf0665 0x178c47849818d1a 0x117a4c1c6850d02 0xec434049858cc2) (w 0x183e30786510656 0x102c22b88d70e31 0x1a34348883491af 0x16ec2dc8818930f)) (q (w 0xbe408688689313 0x245443189829317 0x200a431c6450bba 0x253a48ac7d101fe) (w 0x10024b1c96712c6 0x1a024b3c39b05c6 0x2636478826b07b6 0xc7e1cf831f07f5))) (q (q (w 0x1a0e34186230d09 0x1a163e680ff0ffd 0x82a4c7c8a30ce9 0x210a014c029050a) (w 0xcfc4aa420b893e 0x210e1a1898a850b 0x21da430c63710c1 0xd2c269487789fa)) (q (w 0x20de31f883689a7 0x244241cc63f1071 0xea4494491181fe 0x21be079886e9253) (w 0x2102303c6070c1d 0x1a8c003460f8cb6 0x1a6e34d80068d47 0x98a003c6a1000d))))))) (q (q (q (q (q (q (w 0x1bcc13146a18de2 0x98e37b82628de3 0xbda379c70105ed 0x1cac22b42f78e06) (w 0x1c0639684568def 0x115a381c73108ad 0x1cd422b472b8e66 0x1cb63aa858e88af)) (q (w 0x163a398c7590b1d 0x1d5c2c747338ea6 0x163e3a8858e8e6b 0x19623a8c76f0cb1) (w 0x1dc432c47538ee6 0x19663b486588eab 0x1b92386c76b0e19 0x1dac39046e58ed6))) (q (q (w 0x1a863b586a08e43 0x163a37bc76b0ded 0x1dac32c458f8ed6 0x1af63b686bc8cb3) (w 0x1cf236dc76d0db5 0x1db434d473d8eda 0x1bc63b686f08d37 0x1cca380c76d0e01)) (q (w 0x1d9c35f47338eda 0x1b763b386dc8d7f 0x1c62374c7670dd1 0x1d9c39247198ece) (w 0x1cb63b3872c8e4b 0x1d8236fc7630dbd 0x1d8c38d47578ec6 0x1c9e3b187268e37)))) (q (q (q (w 0x98a003c763000d 0x1d8c38142638ec6 0x1b063a686c08e07 0x1d2a38ec74d0e39) (w 0x1d34351474b8e9a 0x1cae3a6872a8d47 0x1ae2389c7150e25 0x1c5437146b98e2a)) (q (w 0x1b4638a86d08dc7 0x1aba377c7150ddd 0x1c5438546af8e2a 0x1b5e38a86d68e17) (w 0x25f238ac6371251 0xd2c44f43f187e2 0x183e324860e8e9b 0xe061bf83810f79))) (q (q (w 0x234a3acc5bb1029 0xcaa3b0c2f105de 0x19d23b1c3b901fe 0xc323b3c5d10516) (w 0x22b444c476985da 0x1db606384da8ed7 0x1dbe25c85c30899 0x1dc63f484170fdd)) (q (w 0x1dce2df85dd0bfd 0x233434082b507c5 0x106434e43e38cb6 0x133627384e5099a) (w 0x21062a8854f0e55 0x18dc17c82070635 0x24a62db8814913f 0x19c24aac22d001d))))) (q (q (q (q (w 0xf6445447678ece 0x211412c8257066a 0x8bc32485dd0b7e 0xfc41ea83fe92fb) (w 0xf341ff43f192f2 0xfc61f883fa9317 0xa618a80290301 0x264623c82870ba1)) (q (w 0x18a43398675062e 0x22f418646238c46 0x19d414088a2917b 0x86c46948a389d6) (w 0x196c340421b842a 0xb8416c826a9327 0xb86073869c85b3 0xb6432f82fb12a1))) (q (q (w 0x151c33e495187fa 0x7743c349958baa 0x1c36249978f96 0x266e17a832a9333) (w 0x89412040e781ce 0x191c2b58992933b 0x264a4d0c7cb133f 0xf5c3e149a38c8e)) (q (w 0x39409349a587a2 0xcfc47d40e5816e 0x26a60758126934f 0x268a131c2630e11) (w 0x167a384c56b07ae 0x11e433a49ab8432 0x26be10b832c935b 0x26824d8c3d707f9)))) (q (q (q (w 0xfda4d0c7cb07ae 0xb824d9c3cf067e 0x74c3bd42e181de 0x3ac19541e783ce) (w 0x58e0b1817e936b 0x8040bfc6a30dc1 0x26e62e683ca936f 0x1bf24ddc1d31361)) (q (w 0x1cda37ec2d30d42 0xcfc18c49bd8dee 0xf7c4c949bf85f2 0x270e2ee88cc9383) (w 0xf441fc839b1305 0x45400749c5867e 0xa4c19349c78232 0x7744d849c9852a))) (q (q (w 0xc761cf831c83bb 0x26c602a80c10259 0x272e1cf839d0f79 0x273631b839f137d) (w 0xf0a4e7c3b10651 0x177430149d186c6 0x27562ee868293a7 0x17742de84210b4d)) (q (w 0x27661ba817293af 0x242a4edc05d0875 0x6c121490b809e 0x277e05f87b693bb) (w 0x2786349868b1021 0x278e40082e70f01 0x23324f2c0eb0659 0x173443a49e78bc2)))))) (q (q (q (q (q (w 0x202a4f4c6370752 0xb1437c49eb8d26 0x8c42d442bd857a 0xb8c4c149ed8bbe) (w 0x271632483d1138a 0x90a4f7c8ad0d01 0x132426b49f18422 0x27d61e5898293e7)) (q (w 0xb8c16d83cb12e5 0x233415a898c92e7 0x16aa4fbc9e91346 0xb6c13545df8bbe) (w 0x27a41e549f985c6 0x27f6317831a93f7 0x27fe071841109f5 0x113a4d5c6411355))) (q (q (w 0x103c2254a01881a 0x9c222446f88de 0xad42f4444d889a 0x28164d188cd1407) (w 0x19c20684b3088d 0x12ce268800e80cf 0x19fa503c40f088d 0xf8433f4a098bc6)) (q (w 0x2fc4954a0b8bc6 0xb7c16b826a941b 0xedc10e832885af 0x87c19642df8c82) (w 0x1be437a86a305c2 0x284010809e843f 0x27e11383348043 0x275a170c56509e5)))) (q (q (q (w 0x190410f49d78c8e 0x168c24c842c843f 0x125c278842a8b47 0x1b14081442b808e) (w 0x35418c4497800e 0x1584253858a941f 0x68c159808c8ac3 0x104047408d834a)) (q (w 0x18c0074041893a 0x1ac06b8142893b 0xf2c1cd89309423 0xc7e31b831e9263) (w 0x284e1ff82ab1201 0xfc250ac54709c5 0x262a1f8c3d10c92 0x253c1c9897913f2))) (q (q (w 0x285e0f883f0929f 0x24b61e8896f1259 0x25be32285dd12e5 0x25e41fc85f510e9) (w 0x24da50cc9130bc6 0xba24adc3a112b6 0xf2c1fd42e98556 0x256250ec9671437)) (q (w 0x1c5c2054a1f81fe 0x82c3434a218d2e 0x288e1e883368417 0xf441d281e307f5) (w 0x82a512c7e30f56 0xe841fb420b8c5e 0x16de2db87e0944f 0x3a4b5c2b512d5))))) (q (q (q (q (w 0x18fc41e40d181a2 0x47401e809c9453 0x68427781f70082 0x13be4fd8a188083) (w 0x1a9a515c0450469 0x1334516c0e901e2 0x24da266c72f08ae 0xf5c1fd86830556)) (q (w 0x23c2479c8f303a6 0x22b4341868112d6 0x28c642f87e2945f 0x1812519c2a50469) (w 0x3640684a358972 0x36625c858a81a3 0x144c26c4a3789fa 0x3cc27445138a1e))) (q (q (w 0x22161a588849473 0x10041fd836d1151 0xbb431e832a86db 0x28f62f186829477) (w 0x28fe34182b70351 0x290625c84fd0b09 0x19f2521c4bf0b11 0x5da522c6450bba)) (q (w 0x157c341407f80fe 0xb9446341778bc2 0x29261728896948f 0x23021b6c36d0629) (w 0x196c5054a4b8cb6 0x12b6256858a949b 0x2322527c1f107f5 0xbb44da48c983ae)))) (q (q (q (w 0x75c037813894a3 0x29560f5858894a7 0x11e279804709ed 0x280e33e8a030d01) (w 0x13aa1e9c3d307ed 0x7c42c3495d92ba 0x29662b1858894af 0x4ea52dc2a70c01)) (q (w 0x155445b4a5d816a 0x297e026813a916f 0x29862ab86610a3d 0x124e24984950d05) (w 0x180a531c4cf008d 0x8e42e24a658952 0x299e21684f28b8b 0x29a60f180d502f9))) (q (q (w 0x13da535c2110489 0x196c4994a6d899e 0x29c625c844e94df 0x502539c22f04ad) (w 0x253a031c10f00c6 0xf44199494f868e 0x29de117833894eb 0x9e013802b027d)) (q (w 0xfba53cc2eb0619 0x1cc0a04a7b859a 0x157c4f34a7d8a06 0x19241ef833c93cf) (w 0x2a061a0831894ff 0x11142268477081d 0x13dc21484b288ef 0x234a214c64b09ea)))))))) (q (q (q (q (q (q (q (w 0xb7c19683b3014a 0xb5443f42df8652 0x21fe32683348967 0x169a469c4c709d1) (w 0x19343544a838c8a 0x16ae32285aa8d53 0xeac3d84a858bba 0x2ec06486a6950f)) (q (w 0x14dc26788b69513 0x18b43138938916f 0x129c257845e9517 0x25de4568976895f) (w 0xa2c546c36904d5 0xc32547c6750ce2 0x133c17047618ec2 0x1c428242e18c8e))) (q (q (w 0x125a548c139027a 0xc4417682f1003e 0x7fa549c4d5061a 0x1a8c36e8101135e) (w 0x17a24d7c6f90dea 0x252215bc2b7093e 0xfec49b895b0c5e 0x256e324834707a2)) (q (w 0x404196803b09d1 0x2a5e241841e952b 0x227e1a080d7113d 0x2a6611680b10239) (w 0x19ca54dc0570259 0x24e254ec53d0ba2 0x7641fd4a9f8c8a 0x177432289129543)))) (q (q (q (w 0x2a961cd83ca9547 0x1a02553c52b11d5 0x8ac2ef4aa98c8a 0xf4e0ec83d28bbf) (w 0x259c48083cb127d 0x18409c493f943a 0x17845324967821e 0x2996102825a943b)) (q (w 0x2222555c2ff0669 0xa342e848898a06 0x11f6275818108fa 0x141248dc5031235) (w 0x2ab609e813900e6 0x161a557c3511541 0x25e2558c1db0ac6 0x1cc09d4ab38bc6))) (q (q (w 0x2ade208844a956b 0x2ae62e685dd12ed 0x231a55dc5cd09d5 0x14f44ae4abd8576) (w 0x2afe25f858a92bb 0x772560c3a50a85 0xe7453441dd85ce 0x177e2df85de85cf)) (q (w 0x1d8a4b3c34912cd 0x190c51c47638c86 0x258e19f89629473 0x2812311c6190c45) (w 0x18fc4914a058c8e 0x256e0f1895a9247 0x2a52469c63b11a5 0x7ac4964a698c86))))) (q (q (q (q (w 0x28be3248a2e925b 0x1024a8c1d312a1 0x2c07040418afe 0x191c4fb40dd81ba) (w 0x13be31b84ee81c3 0x1022bfc3a512a1 0xac23740418266 0x16d4415402b8896)) (q (w 0x148c294845688df 0x24d4467879a92a3 0x24d62a087b0919f 0x161c2c484b90a11) (w 0x270632489c093ef 0x2a561ad835d0651 0x4a247fc8ff0b39 0x196c5544ac381e6))) (q (q (w 0x17341d484ea9553 0x14dc29e845e958b 0xa2c5478982958f 0x117c2ab88cd0bc6) (w 0x2b1c42b86710b96 0x11f2564c65b13ce 0x20bc41183a50a82 0x1a24347880b1162)) (q (w 0x1f42565c5eb0d22 0x1fcc3d388031086 0x2b3e309830e959b 0x1742507c34f141d) (w 0x106c4684ad188e6 0x28a651484e301d2 0x2b4e38087450aa5 0x18fe31f841709d1)))) (q (q (q (w 0x2b5632384cf09f5 0x2b5e22b852509ad 0xcb256cc6a71442 0x176a56dc0f905ea) (w 0x1aec0654add853a 0xd3c5564adf8d2e 0x2394242843a955b 0x9bc10048e58826)) (q (w 0xb2416384a495c3 0x30c05b89b695c7 0x90c094826f0182 0x4f24dbc05d048a) (w 0x20b2572c109019e 0x179c34349299252 0x1a2c347883495cf 0x3e40808ade95d3))) (q (q (w 0x156c27d4aeb81e6 0x14fc2c44aed8c8e 0xd141994aef896a 0x157c2c44af1879e) (w 0xf5c49c4af3894e 0x161c4a0884a95eb 0xd1411789529283 0x2a0617c8a8095ef)) (q (w 0x5f415982891519 0x5ee0d2888702f6 0xcac19480370209 0xf401f84f48567) (w 0x192c210892e807f 0x68e0ef81a2910f 0x24be076854f09cd 0x2a363538729083d)))))) (q (q (q (q (q (w 0x4ac09380350182 0x102426d4af981ca 0x1c8c380869b0182 0xc9c073803b083e) (w 0x153c51c8af9030e 0x102607684c712b2 0x4aa304c2ef0c11 0x200a57cc0ed036e)) (q (w 0x1e3257dc7a70692 0x1aaa251c81b0946 0x5fc0ff46ab8d2e 0x2bf63a8861682ff) (w 0x2bfe2e584b10bf9 0x167249dc9371275 0x1e42580c32d0c26 0xf441eb8797109e))) (q (q (w 0x2acc4894b038762 0x96401282529567 0x18a42e085a8960b 0xa2c0c04b078c66) (w 0x23f42d54b09851a 0x2c361a68a109617 0x105c20c8a890e61 0x6dc0768126961f)) (q (w 0x23ee1a088fa9623 0x1cba589c0a515bd 0x237258ac54b0a92 0x1dae199876b044e) (w 0x245a343c8ad0d0d 0x1a244084b1786fe 0x10144684b198d22 0x135c06280b91637)))) (q (q (q (w 0x106420984c712ea 0x29de3268a76963b 0xbb432180f30655 0x1cbc392841e963f) (w 0x50405681428e4b 0x2c8610c88d8815b 0x2c8e10c80eb064d 0x912592c1b50255)) (q (w 0x28ac19b4b278432 0x191433f4a2b866a 0xcf420889089653 0x28e2484c64d0b5a) (w 0x299a595c32d0c2a 0x7f41234b2d808e 0x1aae355805e965f 0x24f620e81011279))) (q (q (w 0x256426c80e314b9 0x1242164a5d898e 0x26f64de84a49663 0x2cce37a82170d39) (w 0x2caa59ac3410675 0xce07980350066 0x52a595c03b0d4d 0x18342ce4b3786c2)) (q (w 0x2cee02d843a9673 0xc2a038c0710141 0xaca59ec8d90476 0x3c409442b39332) (w 0xec1224999809e 0x2d0620f8035167f 0x138c5a1c0391625 0x2d16263863b12b2))))) (q (q (q (q (w 0x13a25a3c5631381 0x288426b4b49890e 0x1a9c20e84e89697 0x143c4f94b4d945a) (w 0x27ce38f84570816 0x6a402182af0469 0xabe0ea8a7f07be 0x2d3e3d78a7f0f51)) (q (w 0x209c3dd8a4b130d 0x18dc3248ac896a3 0x2d4e3fe8823105e 0x2b5e38f840b15ad) (w 0x185a5aac5d90b39 0x158c1574b578a22 0x1c0c3a08534855f 0x144c3a1853496b3))) (q (q (w 0x119c27484e3145a 0x2d6e26384d909b6 0x14d24e1c64d1385 0x2d1c3e74b5d88aa) (w 0x1a444c388271002 0x2d862b18a4296bf 0x1a9c274804f167d 0x1d242a94b3f945a)) (q (w 0xccc15d8a6a96c7 0xcfc4e589b3079e 0x26ce40188110fa2 0x1ec2535c39f150d) (w 0x26ca543c7af050a 0x20443e887bd03a6 0x2d9632d88a09367 0x20243fa8b470f89)))) (q (q (q (w 0x2d9c1cf885696cf 0x5542574b698c6e 0x7842b181a50b12 0x91c149822496d7) (w 0x14fc22f4b6d8486 0x1fec25d85888a7f 0x1fea5b7c7f70f02 0x26fc5b8c7af1496)) (q (w 0x26fe31b8a6b16ce 0x2d6c39d84870ded 0x136c23385130a6a 0x25425adc4c709b2) (w 0x15dc2a58127145a 0x4a25b9c4c709b2 0x2dd651686a7009e 0x26fa5bbc55116d1))) (q (q (w 0x90a5bcc549125e 0x13c2748b7b8076 0x27dc23e4b7d81e2 0x2aa25bfc1eb0a82) (w 0x97c17b4b8187ae 0x2db430b8b838402 0x133437386e10a22 0x1a8c398805d0826)) (q (w 0x3cc5168a210d36 0x119c27180f101d2 0x2e1e17c8a7e970b 0x91a5c4c8030fa2) (w 0x5c00f89b107da 0x119c20b8a211717 0x2e345c58b84971b 0xc0c26c84db1016))))))) (q (q (q (q (q (q (w 0x3a4263863b09c6 0x8925c5c95901e2 0x2b84100824504ba 0xf141f74b8d96da) (w 0x80412f825d04ea 0x15043e443c595c2 0x2d3c1d5885d14fe 0x2e225a7c7fd05f2)) (q (w 0x90c1088b4f0d1a 0x1b844058693078a 0x49434d86a30e1e 0x2e2c05f80c10246) (w 0x3a407980e30606 0x2d3e4ac80ed01e2 0x2e261cf833f0801 0x13645c5c52110bd))) (q (q (w 0x105c5104b8f898e 0x138c07880e9170a 0xe741fe4b8588ce 0x2e461f28a87134a) (w 0x200c3e8833f12fd 0x2e4e3778b6c92ff 0xaec4bf89751721 0x90c12381ab0422)) (q (w 0x2e1400b801f1362 0xc0c26c84db171e 0x256407680f301c6 0x26fa5c7c4c70c76) (w 0x135c51084630af6 0x2e3420b83e51716 0x1a6c37386a30dc2 0x131c31d84e30606)))) (q (q (q (w 0x17bc0ee8800937f 0xcfc2cc87810f86 0x2b8418a82450136 0xff25c5c30303f2) (w 0xaec042809503ce 0x2e2c12182470526 0x11ac54389a5073a 0x14bc26b846308d2)) (q (w 0x106c4df89b315b2 0x1b9c3708b8d082e 0x49434d86a30d6a 0x2d405f80c10246) (w 0x3b45a783e5171e 0x38c07980e901e2 0x131c31d895909c6 0x121422b40958606))) (q (q (w 0x3a45168a2113b6 0xbe415741e789c2 0x1fd43e288090f62 0x1fd45c387c4855f) (w 0x3cc07183ed137f 0x90c10889b101da 0x79c00b801f048e 0x144c4cc84d908ce)) (q (w 0x2d3e26384db012a 0x91c15d81ab1721 0x25fc5c48b6e970f 0x2d3c5c3892b037a) (w 0x6ac2bb82110576 0x7c4d88243048e 0x3b40f38407002e 0x144c2a380e301e6))))) (q (q (q (q (w 0x119c2908999012a 0x25fe26384d909b6 0x121c02e805511ad 0x119c4bf84e90252) (w 0x18ec26c84db0a26 0x26fa4bfc095098e 0x12342d082110d1a 0x2fc58a89f30a6a)) (q (w 0x1a7435380ed01c6 0x2e3431d86970e76 0x1a6c37386a30dc2 0x3cc07880c1016e) (w 0x135421c850f0606 0x154a4dfc4e1024a 0x143c4df84510a52 0x1a6c3a280ed012a))) (q (q (w 0x3c44bf80c1016e 0xb3416784a4937f 0x276c15783c5048e 0x79c58a8a2108aa) (w 0x1a7427080ed01c6 0x2e342c987390e1e 0x1a6c37386a30dc2 0xabe18180f301e2)) (q (w 0x1a6c3a280ed0aa5 0x27043e244a581e2 0x129434989e10fea 0x135c157845108a6) (w 0x2542a384c7137e 0x3cc05b80c1017e 0x25fc092812301da 0x74c0f587c8855f)))) (q (q (q (w 0x17bc19f89e2894b 0x7e41008279062a 0xaec03c82470136 0xe742528b910302) (w 0x115c242848d150e 0xf9418185210a1e 0x9e413a866e80f3 0x2e4415d82470402)) (q (w 0x2de454389b3094a 0x1e426b81e70a2a 0x38c18184c7162a 0xf9407680f101e6) (w 0x114c228855280f3 0x26cc4e687fc8137 0xf9403c809b0d16 0x1a743a286e1055e))) (q (q (w 0x18ec34d86a30d4e 0x30405f80b5012a 0x3c407980e3016e 0x25fc092812301da) (w 0x1a9c5708b7c80f3 0x154a091c6e3167e 0x30405b81230e9e 0x1e427484870606)) (q (w 0x25428784c70c76 0x13a4243895112fe 0x2dc03c8123012a 0x131c181897f0182) (w 0x2d4c5a842af8c76 0x26ce3aa86168e1f 0x14bc40586910e1d 0x2dc09180bf08ae)))))) (q (q (q (q (q (w 0x18ec26383030182 0x1745918a8c8e1f 0x6dc57c83b91216 0xabc2a6870f1016) (w 0x25427484870a1e 0x25fc06080b700f2 0x2e320dbc63b098e 0x1a6c35186e70dc2)) (q (w 0x17420b8419055f 0x121c2a9845313e6 0x2dc091874f09d2 0x1c3e31d84c70182) (w 0x19bc485c637105d 0x7e413c82750636 0xbcc37c82bd048e 0x26dc30b821305d6))) (q (q (w 0x105c20c87310d46 0x114c28a89f300ba 0x1c3c19083570aa6 0x121c05a81211016) (w 0x48c3a7809509d2 0x25fc06080b700f2 0x131c0db863b0606 0x2c9c5708242836f)) (q (w 0x1a8c54686e10432 0x6de4f581b686af 0x2fc5a8868d16a5 0x864488470f8d22) (w 0x1740278a8d0e1e 0x6dc2a6880b15f2 0x121c4bf80b70182 0x131c31d807909d2)))) (q (q (q (w 0x2dfc417404f812a 0x154a0dbc7b71046 0x1d3c27484870a1e 0xc0c06080b70246) (w 0x154a387c63b098e 0x13a4243840b08a6 0xc0c091874f0e3e 0x26fe26384d70c76)) (q (w 0xb1c1238277012d 0x145430b82f30df2 0x2e3410980850aa6 0x1b5437386e1039a) (w 0x1a6c35189b70d6a 0x10c420c812b0e62 0x135c4df805d082e 0x13a424380bf0e1e))) (q (q (w 0x30405b81230e9e 0xf9431d84c70606 0x26de42f88028e1f 0x14bc4dfc9cb036d) (w 0x48c09084df08ae 0x131c31d892f0606 0x2dc06080bf016a 0x7ac1e883fa93b7)) (q (w 0x1ff4411839d067e 0x2b8412249e38f6e 0x1a244df4b278486 0xefc309859d0bb2) (w 0x102410c8b23065a 0x1d9409084df13c6 0x131c31d83030246 0x26fe20284568813))))) (q (q (q (q (w 0x24bc4ed84d70812 0x2fc05a85470e1e 0x2dc09184e9090e 0x18ec26383030182) (w 0xa042fa82e88247 0x21d41fe86830afe 0x20bc0e983d70c6e 0xba64e587b70f96)) (q (w 0x13c091854d0d16 0x151c4bf80bf00f2 0x10d4510404f812a 0x10d446b4079802e) (w 0x13a40948487002e 0x15dc00b812c812b 0x131c26d84d916e6 0x20f428980948247))) (q (q (w 0x131c26c84db08ce 0x13e02787dc8813 0x248410888bb0ff9 0xbac177880b057a) (w 0x38c29a85110c2e 0x1cd40b28b750e86 0x3a451084170d46 0x3cc23384e301e2)) (q (w 0x256426d84d9170a 0x13322bbc63b098e 0x288420985770a4a 0x138c4ac80f101d2) (w 0x136426d84670c76 0x2d1c3f54577898e 0x15fe3f287c10fe6 0x1ed22fac37f0621)))) (q (q (q (w 0x1ebc3d487bd168e 0x248629384cc8e1f 0x24be26384e30826 0x24bc387852508ad) (w 0x2dd42bb8a210826 0x3b407880e901e6 0x119c31d84e312b2 0x15de26384d909b6)) (q (w 0x9c4131c2630719 0x1fd443387c48e1f 0x1dfc5b087f0925f 0xfa418887c10fd6) (w 0x84449781c5059e 0x26c412182470356 0x14842bb8017003e 0x38c26384d909b6))) (q (q (w 0x7164ac80ed01e6 0x1f9c2bbc68d0afd 0x3cc1ac81c50186 0x484027895901da) (w 0x91414d8096838b 0x185c17786f9057e 0x14d403e81cd0a22 0x1cd45b681fb1242)) (q (w 0x4b420b84310826 0x3cc5c280791442 0x1d0c35183e501da 0x1a6c37386d5145a) (w 0x138c07486970d62 0x119c4ac80f10c76 0xd6626384d909b6 0x149451084130999))))))))) (q (q (q (q (q (q (q (q (w 0x136426d846706b2 0x138c4ac80f101d2 0x29fa1acc4c70c76 0x8443248af50c5e) (w 0x1f943e087eb164e 0x1b841ac80c3024a 0x3a407980e30d46 0x4964ac80ed01e2)) (q (w 0xc44177816d0e1d 0x5b61f287ed120a 0x1fa43d683cf16d5 0x38c3f287c10fd6) (w 0xcf21acc52112b2 0xfdc1aa84cd8c92 0xc441758371134a 0x5b44ba8359120a))) (q (q (w 0x91c10882bb0526 0x6ac203801f0486 0x1544d884d909b6 0x3b40e281250182) (w 0x131c4ac80e301e6 0x252092c121009e 0x119c289899903ce 0x18ec26384d909b6)) (q (w 0xe945bf4095824a 0x71606187ec82db 0x1fb204ac04f012a 0x166c5b641e7809e) (w 0x223c378848d0dce 0x9c412182470526 0x2414188861305de 0x7c270824703ce)))) (q (q (q (w 0x144c561812908ce 0x30402a84d909b6 0x18ec09280950002 0x104c22b4095898e) (w 0x3c40748a2d1442 0x9c41498262824b 0xc44121824705de 0x71c092801f120a)) (q (w 0x14a42958079025a 0x30c26c84db0a46 0x3a407887ed11c2 0x131c31d895909c6) (w 0xfec4e08354824b 0x79e1eb81d3074a 0x1f9c0f3868b0fe5 0x1f0409188f50d26))) (q (q (w 0x484092854d0a8e 0x48a0f3c095009e 0x25409281e70186 0x2563ee804f809e) (w 0x76c5088063001d 0x3dc3fa87c50686 0x1e9a031c0a301f2 0x1e543cf878f1496)) (q (w 0x1e5c5a387908247 0x79e07c80f7024b 0xf843cb8a1f0f21 0x19142f3891312ee) (w 0x1a9c22b841b0f46 0x218442b88d503ce 0x18ec27180390c6e 0x2d1c3e341e7898e))))) (q (q (q (q (w 0x210c3e443598fee 0x21844b8470f8ff6 0x248640887f50686 0x1112497c34312e1) (w 0x1eba4bfc5bd0972 0x196c43088c1125e 0x1f12497c52101c6 0x1f324ccc8731562)) (q (w 0x12e40ed84450b7a 0x22fa222c5031112 0x11144b4876708e6 0x22fe32d86710a06) (w 0x19142ee85631199 0x22fc40b87c71032 0x209c50588d4917f 0x18dc32d86910cea))) (q (q (w 0x276e1eb8b6a9363 0xa143cb8a1f0f22 0x1e6c3ca879f0f1e 0x3541ce80289423) (w 0x1ea2516c34d0053 0x222c50f85870ac6 0xf940f88a2d150e 0x1ed445880289117)) (q (w 0xa61f2834d1116 0x2e322cac5950c2d 0x1bdc39786d90dd2 0x1a9c07c8b8c9117) (w 0x29fe22b86e30dde 0x2ac65b585090b0d 0x2884402887300c5 0x3541a188aa80c7)))) (q (q (q (w 0x185c1928b269587 0x1a8c39886e11647 0x2b0c3fa80f90d4e 0x131c28885270f62) (w 0x10d420b8a7f0fce 0x1f9c40880630826 0x2e32031c03908ce 0x163c39886d90dde)) (q (w 0x18e031880894ff 0x1ebc3d4834310a5 0x215c59383ab009a 0x144429386170b2e) (w 0x1484263841b11ae 0x119c205871f0dc6 0x2cfe1ac85030c6e 0x19641e282611339))) (q (q (w 0x185c49782cd0382 0x2e3439a845500be 0x38c2638b3f083e 0x2b342bf871d0152) (w 0xe451080f901ee 0x1c5c39086e50e1a 0x102c38f86af0dc6 0x3dc2bf870f08ce)) (q (w 0xe42338a2101f2 0x185c288888a878b 0x196615780a914fe 0x1cc437085111645) (w 0x1a9c35184570d5f 0x10d420b865901f2 0x131c03183c50826 0x2482031c03908ce)))))) (q (q (q (q (q (w 0x1f9c404899901fe 0xd0c45d43c581c6 0x185c17587fd0cb3 0xed40cb470d8a22) (w 0x40c04181b10292 0x1cec36186b90a6a 0x1bdc3978457111e 0x165c5c987308107)) (q (w 0x51c0cb46b98486 0x14d408181b1076a 0x1bb439e86f10d4a 0x122c20d8b6d0dce) (w 0x131c35c870d0106 0x844149803901c6 0x91c16282cd0486 0xb3c31b88be8107))) (q (q (w 0x206c22288348d4b 0x86441182cf0d4a 0x1fb40418321143e 0x7c1238243078a) (w 0x18c0018407002e 0x119c201852112b2 0x131c31d84e30822 0x20e346880a80c7)) (q (w 0x864510801f0485 0x23421e2c079082e 0x2322222c4070826 0x20c03146a58a06) (w 0x1e8426384d909b6 0x1a8c3574063812a 0x131c20384450d4e 0xe407c83c500f2)))) (q (q (q (w 0xa144db46af88ce 0x1f941a38a748d73 0x2da42bf46b98d72 0x1b6434b80f7159a) (w 0x914121801f15c2 0x217c2bf46c38072 0x1b0c03c80f7159a 0x148407186b90422)) (q (w 0x1ae61f2803908ce 0x1f42361c39f0801 0xd340f886c3112e 0x1bc442f88288de3) (w 0x140c2b18a568de3 0x1bc43f587e90f82 0x288400f82470576 0x287c07c86af00f2))) (q (q (w 0xe423385210d72 0x2564263863b09c6 0x1eb41a3892c8d73 0x1c364f187eb0fca) (w 0x1cf62008aa507fd 0x1fa2445c34d03e2 0x1fac3d687c113b6 0x287c35780298052)) (q (w 0x138c29080e30e1a 0x25d44ac84c70c76 0x2543d080630d72 0x18e26384d909b6) (w 0x20443d88ac30fe9 0x106c10a888e8d5f 0x22fe5b287b08d73 0xd7c30b48c99022))))) (q (q (q (q (w 0x1b240018102925b 0x148c233895111ae 0x196c45087b68d93 0x28b24cec82f125f) (w 0xd1c51149db83c6 0x276c42f87bc93c7 0x1fb4296852b0a42 0x18c04a89eb0f42)) (q (w 0x1e62031c4c709b2 0xa1440146af8d5e 0x276e4ed87b693d7 0xf361e383cd04d5) (w 0x14c44684a23866e 0x2772516c0c50a4e 0x6c12349dd8026 0x6c4f84a758026))) (q (q (w 0xbe45a286590026 0x148449087f50a66 0x24863cc895901c6 0x215c2098a2d14d5) (w 0x202429086371332 0x128421e88729333 0x4c40485890b0e 0x26644088533168a)) (q (w 0x287c3e281db0ac6 0x148440487991242 0x138c01c80a509aa 0x24864ac84c70c76) (w 0x2dc432cc2f90cb1 0x18024ccc6650246 0xcf433d88ad1612 0x192425f81e91486)))) (q (q (q (w 0x1e3c3bb87a505f2 0x200a4f8c79f0f2e 0x84432c4aa58cb2 0x104c4de843c9587) (w 0x79444487f7137b 0x2b0c3fd87af1002 0x27c4552852f0a4a 0xb3416782111332)) (q (w 0x6c53a82430576 0x148405a8b450026 0x138c4ac80e309aa 0x17a4ccc4c70c76) (w 0x89415e82450132 0x106c0cb83bb076a 0x28b4241848b0826 0x1a6c35186ad0dce))) (q (q (w 0x5ac0b78167092e 0xe40528999018a 0x2564263863b09c6 0x5be0ed8b6080bf) (w 0x1ed43d487790f76 0x19940918b65076b 0x1e440f48b608777 0x1e7c3c787770f4a)) (q (w 0x1e340b788348d5b 0x1e0a4ccc7d11052 0x27c644487c716c2 0x1e2c4b486a51031) (w 0x1a9607181e513e2 0x204c561c5bd1509 0x26f43528825104e 0xed44cc852f0a4a))))))) (q (q (q (q (q (q (w 0x84410c83bb0d5a 0x29d412182cd059e 0x2d45a280130036 0x10444ac84d50a42) (w 0xc84263863b09c6 0x1e7a1dac05f143e 0x7bc3bd41e783ce 0x104c51646a583b6)) (q (w 0x26f6352852113e2 0x23542b183e10111 0x1a944de878b12d2 0x29407182cd059e) (w 0x148431b88570072 0x28b420d87308113 0xecc19187550c2e 0x5c40b584c707de))) (q (q (w 0x1a8c35385330a4e 0x5c601c80a5018a 0x106c4d886451049 0x79c04487c9145a) (w 0x149c50f83210a42 0xe405280c50a62 0x256426384e302e2 0x26643d340898c76)) (q (w 0x5c416682cf0112 0x17c50f83b50a66 0x148403180951242 0x131c31d84e312b2) (w 0x226281881a80bf 0x13421a887314b9 0x131c31d84e309ae 0xd340f8831e83cf)))) (q (q (q (w 0x27343cb87fb0647 0xafe15f86f48eab 0x26661a681f10d85 0x4e4104849d0a09) (w 0x1f240ec83d3027a 0xc6417e83151332 0xbf631b839f069a 0xf4e0fd82710621)) (q (w 0xaba139c273048d 0x2af453a449d803a 0x135c5168b450f5a 0x1fa42098417093a) (w 0x4f409c8503009a 0xe407187e5068e 0x1e54263863b09c6 0x26664ac80a5016a))) (q (q (w 0x253e3fe894f1059 0x10d44d8c41716d9 0x27c604c86aa937b 0x13421a80890281) (w 0xccc15d8211048a 0x1bac1a383cf07ee 0xf943d388030fa2 0xf3e293838c8113)) (q (w 0x140c02689b11035 0x7c41a3813d0272 0x26c641487a71006 0x2db2357c6af0fcd) (w 0x90c37a86b90dd2 0x20e441b88d68d73 0x20b455c860e906f 0x2ae63fe87b71056))))) (q (q (q (q (w 0xb04122829d0bdd 0xa7455c882e853b 0x185c2e482ef0df2 0x1cd428885270a4a) (w 0x288420b84450862 0x131c31d81fb00f2 0x1d7435184670a42 0x26f45104abd8d4e)) (q (w 0x38c34d86e7157a 0xe426c84db08ce 0x2564263863b09c6 0x208c5a387ca957b) (w 0x12d422f4b238ffa 0x76c2c48b3f8956 0x204434089870cc2 0x224324856307be))) (q (q (w 0x20a440187a70fa2 0xc341b8866d1646 0x148407182f101ee 0x1ae438283ce8113) (w 0xf4c14983eb0d42 0x90c12382ef0cda 0x7f400b830f0622 0x22401c8467157a)) (q (w 0x136426d863b09c6 0x20ba044c959098e 0x104c20543cf9646 0x1cec3a086f70e36) (w 0x1cd2382c4670a6a 0x1c6e20984170e56 0x235c38b841b0b1d 0x19ac30b871b0816)))) (q (q (q (w 0x26ca55ec4670e0a 0x2d3e209871b0e56 0x22604a808900c5 0x1e8440a88891059) (w 0x140c2c64b519046 0x20643d288270976 0x7945a844bb8f16 0x1e2e41187a10f6e)) (q (w 0x10f42ed823f0bdd 0x1d4c236846504c2 0x199c28886950a6a 0x104c20b8b0f0c2e) (w 0x1d943a180c7098e 0x2d4618384d50eea 0x2b5c30b841b0e69 0x199e263852f0cce))) (q (q (w 0x2b2e3d08acb0f6d 0x4f256bc3470279 0x206c0f883470a06 0x20a440187a71632) (w 0x16662cc85ee96c3 0x199c565cacb0d29 0xb2416086f48ccf 0x11b623685c896d3)) (q (w 0x2dbe29785250e5d 0xafa5b9c8ad0999 0x1a3441742bf858e 0x208c2a087b6858f) (w 0xb1c3488ab916eb 0x1e2a55cc0c7082e 0x31c55c882f16ea 0x138c348868d01c6)))))) (q (q (q (q (q (w 0x1e2e26389590c76 0x1a542e4829d0de9 0x1cbc30b86530cae 0x10d42188b0f080a) (w 0xc1c0fd84c70826 0x24d649a8808853b 0x1e843db895b1015 0x31c3c58ab98ffa)) (q (w 0x79e0f387988f17 0xafc14986ab0485 0x2db25bcc69d0dea 0x2543c54b7d8d56) (w 0x17c3f6478b8112 0xfbc0c5817480bf 0x804570838304ee 0xdd410d418b8362))) (q (q (w 0x2640c783ef0706 0x6c412382410d56 0xaf40a38174831f 0x11ac546818f07d6) (w 0x26f4510845108c6 0x6c437386e10316 0x2c4c24b869b0d46 0x25402f84d7003a)) (q (w 0x22405283e50f16 0x131c31d84e30072 0x122c0cb414792b2 0x59e0b58167145a) (w 0x1fb43fe89631059 0xccc1a3879482d7 0x202c3fe88ad050a 0x2a342ec859d0422)))) (q (q (q (w 0x194c58e8a2108a2 0x18ec34a866f0c1a 0x135c35387750eca 0x10d424e418b898e) (w 0x16542f7418f882e 0x114c2318a8d0ea6 0x1a240c78a2108a2 0xf040b384d70316)) (q (w 0x97413a827905ee 0x804570826d04be 0x1a7435187110dc2 0x6c58984970d4e) (w 0x138c01c80a501c6 0x59e4ac84c70c76 0x1ba43ba8b6f0d29 0x10f45b685ed0dde))) (q (q (w 0x1f9a1bac413082e 0x1c3450843c19242 0x2d140098a7506ea 0x18ec271803901c6) (w 0x14840b38959098e 0x26621bac3c109aa 0x12763aa87eb115e 0x1a6c3d086e71362)) (q (w 0xf041ba80c50a66 0xe405280e3016a 0x2564263863b09c6 0x1664120437582ce) (w 0x1fd432c87988b2b 0x12743d045998fce 0x1aac59382110b32 0x1a545b0859505a2))))) (q (q (q (q (w 0x1dd405a80e302ce 0x118c35186e10d4e 0x28842288a8d08d2 0xdd426b818f003a) (w 0x131c31d84e30072 0x1bd224ec959014a 0x6240ba838b06f6 0x1aac10a81af0132)) (q (w 0x62634e82470482 0x6be32a837b0cdd 0x1bd4136838b0315 0x62e0d786890d3a) (w 0x6bc0c5825d16f1 0x11ac546849d0312 0x2884228846308d2 0x740c78b13092e))) (q (q (w 0x38c0b3837509ae 0x18ec2718039014a 0xc620b3c959098e 0x6261a182f912da) (w 0x2014406887312fd 0x62e4048799101e 0x1e2c044809502cd 0x11445ae4089828e)) (q (w 0xa6414d8196828f 0xa5c14a819682cf 0x9120b3c1670482 0x2de4120429793e2) (w 0x28b426b421b8436 0x115c37782248537 0x2d5a1bac413082e 0x136c23384450e6a)))) (q (q (q (w 0x18ec26382ed09b2 0x8f421e437b882e 0xecc232849d91b2 0x185c28887530a6a) (w 0x1d0c17684c7161e 0x84c37a459589aa 0xdf41b985998482 0x17b6176830b07d6)) (q (w 0xedc10988830545 0x111432b89af057a 0x2c3c26b8617080a 0x105c2eb837b0b2a) (w 0x1a8c31d84c70826 0xbb458b86a70eca 0x119c510459583f6 0xb7a2ebc4d909b6))) (q (q (w 0x51c5a542df8432 0x1ba6546865988a2 0x7ec2ca85d705be 0x1a343488b170bda) (w 0x1a7431d84c705da 0x1d4a2cac6a70e86 0x1bbe28885ed86be 0xc2c3778b0f0c2d)) (q (w 0x131c1768b6f16a2 0x1bd2386c4130c76 0x185c109827106be 0x1cd412182470616) (w 0x1c3426b8435053a 0x131c176841706f6 0x1d74351869d0c76 0xa762ca86a70eea)))))))) (q (q (q (q (q (q (q (w 0x1a8c31d82ed0ccd 0x2d42ca86a70eea 0x25414e85d7018e 0x1dd45654667898e) (w 0xa844d7470d8d4e 0x19bc30686550b3a 0x2a3410c8b210e1a 0x135c510845108d2)) (q (w 0xbb40fd83090cce 0x31c05a85950c76 0x3e4080829d0bae 0x9022cec4c7012a) (w 0x1ba2306ca9516d2 0x1a7434a860d0432 0x183635387750e86 0xe1c30b821b0e69))) (q (q (w 0xbb4306866906f2 0x31c2ce830b0d46 0x2542ca829d0bae 0x131c176810101f2) (w 0x7f4446421b8c76 0xaf42cc429d8192 0xbb4185837d06e6 0x166611e88d88b2b)) (q (w 0x1d4c23283630939 0x1d0c26a85110a6a 0xa54122449d818e 0x195c4d7821311b2) (w 0x135c21a840508ae 0xbb426381fb093a 0x10d4123449d8826 0x1bbc1c684d704e2)))) (q (q (q (w 0x131c24e830b06be 0x135a24ec0c705da 0x12745b78653137e 0x131c1768b0f0c2e) (w 0x196224ec4130e0e 0x2122cec6a70e86 0xa7410d429f853e 0x1f2c2b188628437)) (q (w 0x208c306c82d1056 0x135c21885ef0cb3 0x97413c85db145a 0x131c1008ae104da) (w 0x1b84353876501fe 0x40407c86a30826 0x10d414d4667882e 0x146430b429b848e))) (q (q (w 0x90c03d832502ea 0x17c26b8435080a 0xf941f582cd07da 0x1a7436686b301fe) (w 0xa6c20b86a30e6a 0x18c5a284130cce 0x3e408084e30436 0x131c04a808912b2)) (q (w 0x195c22b43eb8c76 0x135c17984050c2e 0x1a541608a2d0dea 0x1a9c3ba869d07d6) (w 0xa6c20b86a30e6a 0x18c5a284130cce 0x3e408084e30436 0x131c04a808912b2))))) (q (q (q (q (w 0xb2434a42c18c76 0x199c14d82c1058a 0x1dd410d8063168a 0x3e404a81010d4e) (w 0x224271841312b2 0x2c7214dc4c70c76 0x2c9c19286170ca6 0xa6c29984d7086a)) (q (w 0x86c0318b450e6a 0x25407c86a30dc2 0x138c20b89590202 0xa6e263863b0112) (w 0x135c2f781710d29 0x11442448a210b92 0x90410c8a8d152e 0x1d7439484c70402))) (q (q (w 0x1a8c37086a70eea 0x5d2160c10101f2 0xd5c0a786ab0382 0x135c510845108a6) (w 0x3fc263863b02e2 0x40407c869d0d9a 0x1fac281877082e3 0x1e8409c8a5d069a)) (q (w 0x118c14b81ab03ce 0x86402684d71442 0xd5c0428a2d0b26 0x138c07f80e3151a) (w 0x2d1405a84c70c76 0x40407c869d0d6e 0x12242f741c192b2 0x5c434a81c10906)))) (q (q (q (w 0x1dd413a827904ee 0x97c07c81010d4e 0x138c5a282c104ba 0x5c631d8959098e) (w 0x1cd422a87530c2d 0x90410c8325151a 0x138c160825f02e2 0x1a9c5a284c70c76)) (q (w 0x256408080f90d46 0xb34168869482e3 0x17e1f2805e8383 0x131c31d84e30436) (w 0x2bd20f3c08912b2 0x1fac3e087ef0c8a 0x79c1e087a10de2 0x185c26b86510a42))) (q (q (w 0xc9422887351442 0x1aac59383570432 0x3fc0b882bb0382 0x18ec271821b00c6) (w 0x1b843538775098e 0x40404a80f90d46 0x5c614d808912b2 0x97433785d91671)) (q (w 0xafc120820104ea 0xd5c0d782190d56 0x28842288469151a 0x5c4344853309ae) (w 0x138c10d8063168a 0x1d9434e84c70c76 0x3e435186e10d4e 0x2244ac8101012a)))))) (q (q (q (q (q (w 0xd8c30b41718536 0x20a20f3c3290383 0x1e7c40487eb05fa 0xca41b0817484bb) (w 0x24c15f82f3152a 0x2a341ab82190d56 0x1354510845108d6 0x17c26b40938d3a)) (q (w 0x86c0318171003a 0x2244ac863b09c6 0x29643e0405f898e 0xf0412e88590de2) (w 0x25426f812300be 0x31405a80ff01c6 0x135c2908a750576 0x86c0318171003a))) (q (q (w 0x2244ac863b09c6 0x2b8c37d405f898e 0x1c0430b87390caa 0x2dbc292872d08ae) (w 0x10f4250846500be 0x7426b8a750826 0x90c19282190426 0x18c0b8801b0026)) (q (w 0x2244ac84e30436 0x1fc200dc63b098e 0x1ab441187c102de 0xb3416783b50efe) (w 0xa4508405f8a42 0x25400d805f0782 0x29d406280ff01c6 0x5c400e84d70a42)))) (q (q (q (w 0x18ec271821b00c6 0x6e263808912b2 0x135c26d8a8912a1 0xbc41308b4e8053) (w 0x1014263844506ea 0x17c07c844480bf 0x1e8202fc4050072 0x22640587fd15ae)) (q (w 0x185c32b86f50426 0x2c3c18381ab0d3a 0x13642bd80b5014a 0x91c0fd805f0a46) (w 0x101c21a8431048a 0x18ec271803901c6 0x10bc28284c712b2 0xa434984df0ae2))) (q (q (w 0x138c20989590072 0xc32014c4c70c76 0x11141788b4f125a 0x136c02fc4c70e36) (w 0x148c29489511512 0x2220b7c413098e 0x2260d580b501c6 0x185c0e48657057d)) (q (w 0x1b5404482ed01fe 0x111434d869d0af6 0x3245878431080a 0x5bc26c84d7014a) (w 0xe447080290d26 0x131c4ac863b09c6 0x137c2b8842f0a0a 0x1e459740298d16))))) (q (q (q (q (w 0x20dc39a40899442 0x1c2c1c6835f0c2e 0xc3c38f871d03f6 0xc178840b061a) (w 0xbbc14986b882df 0xa741e9830f0486 0x288403c808903fa 0x238426a869302de)) (q (w 0x131c31d84e30072 0x14a4291802912b2 0x9040b3822482df 0x5361778307029a) (w 0x1d4c1b38363032d 0x2bf20a6c14d0c2e 0x91c112830704c2 0x5340dd86ab048a))) (q (q (w 0x1a743668007092e 0x536052869b0dce 0x20b440a8ac31055 0x236423682110bde) (w 0x185c3a9836304be 0x122c39a814d05da 0x104441c84830912 0xe4052875d0d46)) (q (w 0x2df20a6c63b09c6 0x1a741778307057e 0x65a0b3c69b0dce 0x1d4c1b383630af2) (w 0x1cd424b81670c2e 0x2cf20b3c0a50d46 0x185c3a986ef06c6 0x53439a816705da)))) (q (q (q (w 0x1a8c4a888390916 0x136c05280c91512 0xe4470852302de 0x2564263863b09c6) (w 0x253c3d0414d8052 0xd1c54841679016 0x278448a87a70f1a 0x59c071857109be)) (q (w 0xe424b81830376 0x1a4c06480a5016a 0x117a0b7c1ab0d1e 0x69429d81718ada) (w 0xff44fc815302fa 0x1edc3e5880b074a 0x20bc0718197905a 0x5bc07f8b210762))) (q (q (w 0x2a3423080b511c2 0x6ac347869308a2 0x32451084630af6 0xa431d84e30072) (w 0x135c4ac84d9014a 0x25400d814d098e 0x1fb2014c01b0d16 0x14b42958521133a)) (q (w 0x1fb20a6c0290036 0x118c2bd416f90be 0x63c24b8a210366 0x6ee01c801d014a) (w 0x7263f688951015 0x4f410dc34d0fd9 0x38c05a880b0f42 0x10c4282857b0356))))))) (q (q (q (q (q (w 0x1a4c2b884df085e 0x131c26b863b09c6 0xa4031814d12b2 0x1aaa09ec0950036) (w 0x118c1ab857b0386 0x6ec09e8a2108a2 0x138c00e8039168a 0x18ec4ac80a509ae)) (q (w 0x18c00d8095098e 0x1eb200dc14d0052 0x745a14029950e 0x18ec4ac84d709c6) (w 0xf5c5514063898e 0x4f63f787f10f82 0x14d20a6c34d0629 0x1a9c3a081fd0bea))) (q (q (w 0x3dc07e84570e06 0x2cea0ddcb230aa2 0x16243c6881b0942 0x29ea112ca431112) (w 0x26041c0878d0326 0x6ac0f281ef03b6 0x20a43d38835044a 0x14842a384e10376)) (q (w 0x6ee17782bc8327 0xdfc58b81b107de 0x1d044c985350762 0x1ff439587030c92) (w 0x106402f425d9646 0x20ba149c81b00bf 0x64c274848704ba 0x119c28985470c76)))) (q (q (q (w 0x64e26384db09b2 0x9763fe89c10f95 0x177426680430469 0x1a04341862f0bc6) (w 0x2cec3c640438c92 0x1f4401780870d92 0x10ec2828a5e805f 0x44069840b085e)) (q (w 0x6a40a8802f001e 0xf7c0e88719034a 0x200c3e887bd0e5e 0x38c270825d0f4e) (w 0x15c4233854709be 0xbe2b9854b0a9a 0x7f404481bb061d 0x17c46b80030002))) (q (q (w 0x238401784e90e56 0x144c31d81930a96 0x131c26d84d908ce 0x17cc1cc84ea805f) (w 0x79446685890bc6 0x20b43db8b750c92 0x21e41187a10ffa 0x22620284190889)) (q (w 0x64e0638547010d 0x151c0c9854d04b9 0x13a407e8a888327 0x131c202808908ae) (w 0x140c06c41bb8176 0x15442a781ba81b3 0xf7c02181a88537 0x12844b04043821a))))) (q (q (q (w 0x148452185890f1a 0x10c3e8829b09ae 0x131c0f280d91036 0xb0606387bd0a8e) (w 0x6c0178193105d 0x76c3d4402f812a 0xb2601a8b7a8327 0xb3e3e189c30f99)) (q (w 0x13a401b80310485 0x7c440542c98592 0x1e840b3882305fb 0x364149822482cf) (w 0x20443d3882903e2 0x764021416782ce 0x20443d388030fa2 0x20b40b3854d04ba))) (q (w 0x136c289852108ce 0x59e2a384c709b2 0x1e9c40182c11051 0x20044ad87ba8527) (w 0xa4a160c7a5101e 0x31c2a382c1010e 0x9762a3825c8527 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,756661918311833641),(16,7674638256168252850309),(17,846777897163235461),(19,7969880750134456926341),(20,5756059726129482072092),(21,8560262138234951344264),(23,3407751856396983669357167010816041),(25,4353823444801282973703),(31,999917878961578119),(32,37056632180424777868648959363538632844),(33,72845971810401236341219481),(35,9076798002144061571207),(39,756661917841694745),(47,20605427481854930939298003890332934164),(49,28413151353695104925892629),(51,7969916788280344584325),(56,62871559003799853940744334),(60,2804224892711754342406),(63,4462669916623847844076646281920645),(65,1572989),(67,76472748949449960788819992),(68,3320805786572240232466),(70,549707643026093256057979797638),(73,723415723905433275434412043119691795342333051117833863172),(74,92365956767769),(77,1576312652513779742),(79,74355948497810652570968233),(86,7969822190145161552008),(87,837758051981418645),(104,99516339626118),(108,8892344075503443116185),(109,85772108734599),(110,98966516727957),(112,9335137990867449979039),(114,17594266624019),(115,531458844581371923),(143,963870386419851397),(145,5608368697541545656344),(146,9335065894779699314712),(158,76471679344547259610464286),(163,12839492374438441771036),(164,23576857594774246954082331),(166,7121289988698641997972),(171,9224371956933029240979),(177,4462669911486872350414054800638092),(179,15347149998808678028003243218723293337323210735636),(181,869282696529362996),(182,626465670147073987150741700756),(183,139102986444852),(184,122610177900703),(187,132506252337342),(189,4503239673990855957787666187206804),(191,1623493642813708484612),(196,9335151480223573418132),(197,4016402432051002484603970919071768),(199,141571921474356271168995001462617060556806),(201,8301759998481479745564),(203,42040973448722686917268289583946383388),(209,68010268423848631332905102),(215,563009333223710749),(219,4503224828685092433680034624700444),(221,2393547188734983075969650240249877),(224,4353872999243141570610),(226,12079800341),(228,1139548159442681908),(238,1085473625686139025),(243,35666927609797616454746150),(261,74357129116450766441275526),(269,106115288473652),(271,2089231806845254059076751080964100),(274,343044673413770864457645111736211406897193),(302,139094596698142),(305,37479061866046405432672284),(313,4021858607171692167176),(321,9002839869819446468756),(322,106115154485398),(329,125723852790240690405422870671377191658035877767217173),(331,9500652770468108066127486679072313332726499426308),(333,292182564469627861854060797973),(334,30240126869509),(335,9961593115210722435078),(343,2109623154870205152505234070749188),(345,19607857378574612615203997396513112068),(347,131957436235919),(350,1819489987478298665),(351,1783457341564592145),(355,2064449),(356,35667148993257142550298631),(359,76473450421154808844435486),(363,132503634845865),(364,106115355779217),(367,19608202186965514929376545890013069316),(368,120411020517574),(371,8117436686676624883865),(372,67102504247068270935654428),(379,14905230450026009223186),(382,123705863905344),(394,846777897163456660),(398,76473560971027511392895124),(399,9334921797192333394068),(401,9335065917328211517588),(403,34088551759894),(407,105007051751446),(409,855785096552431766),(413,9076653869361651949718),(428,9335065921169186537502),(438,58337607600939420448153748),(445,8194308903507626400795089067720710),(458,103915996954781),(460,139100905914525),(471,1135011022027219100),(477,42041297944978915534342101634434400272),(482,17282053248817621515780441217660239878),(485,12953575596),(486,106115691372716),(487,68176163815454),(497,76473634888614243275817118),(504,1139516820946346144),(516,531472586463428628),(529,968384434159108228),(532,8523395679932774531204),(533,122608969900183),(546,222855504012178968680335556614),(550,8560262142083443769477),(555,224306412503116),(567,15435898921),(570,8302007725051375820960),(571,8744801644813093511366),(574,76473413518675958738165908),(585,14027448510),(587,16321605477540953080250372),(590,2501329055852837076817912328858281805159986010060461588484),(593,9298059812248247607377),(594,869283249305419806),(598,8302034751047723122833),(599,123709689569481),(601,106115355779241),(605,594277715680523896082900647952),(617,8560158544446727987336),(626,51682885550102),(629,139104060407996),(631,9335160519309470924981),(634,999917878962077846),(636,3285287),(649,6376087572),(652,1270082716897075218),(671,1013431426824650909),(673,1139543210634739869),(686,8302007728900270194847),(688,8302007724501753921695),(699,6641260247837418356766),(703,6641386365669414961182),(711,26106183779),(714,1000375239235944641954280972324),(716,35665599322623819953512457),(718,2515256500126244137520351523422212),(721,1076488417469587590),(725,1071984270166769830),(731,1080956276592681000),(738,128108541313065),(747,3025590298257861427204),(751,9076883578782177681577),(758,1837536825943212093),(771,1108007562378666006),(772,32989308690457),(773,6715326459403781218327),(774,1013404481675378718),(775,9335115471767653818518),(785,9335165022359006937269),(794,76473634987712128990462130),(799,463918595878494230),(812,774680715404771358),(827,32989040255001),(828,972895731106570438),(833,15973728446),(834,8486322015906839584791),(835,9224480053219892322476),(843,213856219611140),(844,53331817111572),(845,216055242866692),(846,218254266122244),(847,869298094524981415),(848,213858904293420),(849,222652312633348),(850,1013398437112299536),(851,224851335888900),(852,75566866777478066511241399),(853,21761550277852453192908804),(855,58033014422292546810249240),(862,3219733),(863,3252501),(864,3318037),(865,9334921797192333525152),(867,139104060145843),(869,3186971),(872,3350811),(875,3350817),(877,3219749),(878,3252517),(879,3285285),(881,3350821),(882,3186983),(885,9297884160865784561694),(888,544751954634877799151530934302),(889,14757656497436332810258),(890,217707194990636),(891,213861052039244),(892,222105241501740),(894,33852284393686771224117264),(896,216060075294796),(897,220458121805900),(898,2515256503451196037407840697286660),(900,139102650900639),(901,3350845),(903,8264956580673515601950),(905,3350847),(906,1139511872942645421),(909,3652860698394811244615),(910,3318085),(912,3187015),(914,30830929165428868883472390),(915,3285319),(917,222657145061452),(918,26643054691),(919,217709342736460),(920,27381252195),(921,26374619235),(922,27112816739),(926,869295895300407456),(933,3318111),(934,9334921795542730481829),(936,1801508028924248122),(937,1837536825943212090),(938,76471679349070650044497944),(939,3285359),(940,13422633001),(944,18135842856281024290144260),(945,391848905400533023),(947,9335178535360402260172),(948,32989040254996),(949,7010591510957923836054),(950,45084540575773),(951,72846082639502610793832584),(952,8486403092793753395252),(953,1085497268071956649),(958,756683907134595081),(1053,6936804533563372576901),(1054,64877494984726),(1055,29139205824534),(1056,1824010081726464031),(1057,100617461948569),(1058,1071984270166614182),(1059,391843406298685460),(1060,15973728467),(1061,123710025089228),(1062,531458844581601302),(1063,391847256133115935),(1064,1013428677844287638),(1065,68010047175512486482985096),(1066,833250047998459944),(1067,139104597278908),(1068,869283249036984350),(1069,8892344075504718643401),(1070,139102986404021),(1071,139102986444981),(1072,139102986346669),(1074,58336500526041083188527134),(1075,828762947891486870),(1076,828762948696793238),(1077,833250047998476328),(1078,833201119059836952),(1079,58035228545009892223819799),(1080,833265441161150488),(1082,139104597409980),(1083,1013428127148458119),(1084,7121168378863580069916),(1085,837769048171552933),(1086,9113790554088039424148),(1087,8523251547150365376678),(1088,6825997952931338715164),(1090,8892199941622327484576),(1091,8523409192380991725769),(1093,1013416031178588313),(1094,30240126828564),(1095,3320765255823988736044),(1096,8892199942722308997289),(1097,6936804533563641110676),(1098,1139548159443738805),(1099,869295894964723865),(1100,855785096552530070),(1101,7010591510957722353799),(1102,1013416029701980302),(1103,9334876759545986883717),(1104,1139548159443640477),(1105,9335151500565008490670),(1106,833250047327371304),(1107,6825997952930667626524),(1108,105015844151461),(1109,9334881264245931221140),(1110,12819292332),(1111,6641553030194527731764),(1112,725165861937872960),(1113,725165861937872926),(1114,5839028244),(1115,1139534415481462938),(1116,9335065933273479381197),(1117,828762948696850582),(1118,37387422310420),(1119,9335043398780318122012),(1120,1139548159779184797),(1121,9335137996364538290345),(1122,100615582834820),(1123,9334921797191997825177),(1124,8117432183074782183452),(1125,45633759518740),(1126,139104731644126),(1127,900803498021822473),(1128,3320765255821304053764),(1129,5839044630),(1130,139100905971886),(1131,3320765255824928448516),(1132,531458844581601318),(1133,9334881264245931221139),(1134,100617327853740),(1135,9334881264245931221125),(1136,53331817308189),(1137,8892199939423438373021),(1138,3837314623934776664072),(1139,869299193499615293),(1140,72846562326915467196104877),(1141,6174728212),(1142,1085498367650955437),(1143,9298244511517264969932),(1144,16845750444),(1145,999905232497664157),(1146,98966515687445),(1147,50581091942420),(1148,9298244511517264707756),(1149,9002857885317668872356),(1150,1040433780048076967),(1151,35667370430758767011749926),(1152,106115557138606),(1153,900805692213108757),(1154,29140413874201),(1155,134706147893431),(1156,4827785482278566801817606686490711),(1157,16443154556),(1158,927853684095951003),(1159,9224227824150620070042),(1160,391848905400434719),(1161,139104731644094),(1162,9297978755151536250903),(1163,32988906012701),(1164,6789122479188066099209),(1165,68009493773195773224362132),(1166,680108420758126662),(1167,1085498367650930864),(1169,4058752127208035762198),(1170,869295895300276369),(1171,819740897712480277),(1172,16107765865),(1173,68724979900436),(1175,139102986346524),(1176,7121303501147932459156),(1177,1126023616330735799),(1178,9335047902374241239068),(1179,106115557081245),(1180,1126035161873891487),(1181,8301904129064263073949),(1182,35667149065317486306836487),(1183,1085473625417883808),(1184,76472860116369143701774496),(1185,8892344072205848141984),(1186,8302021240249377882269),(1187,6936804533563037032601),(1188,74356059178275094828277920),(1189,9261364506677715837076),(1190,72544293852409128283472032),(1192,224306882388046),(1193,869295895434641574),(1194,824251651749724292),(1195,126457259827241),(1196,6308945942),(1197,106115154288793),(1198,9335065929974206136480),(1199,1013428677844189334),(1202,16106987561),(1203,6752269527285920596103),(1204,8855256897381701705751),(1205,9076874545743393079471),(1206,1139514621923090613),(1207,132506654875825),(1208,828762948898226326),(1209,1108018015457779889),(1210,68725315444756),(1211,139104194322604),(1212,139101174472878),(1213,68724980097053),(1214,8892371076209278525576),(1217,1108018014384013484),(1218,16846012620),(1219,16913399873),(1220,131954817966121),(1221,7121271975400449630368),(1222,1108007565802176671),(1223,9335151500565008466092),(1224,131957301944485),(1225,139104731513022),(1226,137455463161951),(1227,106113676853264),(1229,531458844581347347),(1231,139102650876063),(1232,139102650900510),(1233,139103120842942),(1234,106115690315806),(1235,9002880406064719110308),(1236,247715573772001300),(1237,3837386691973973729321),(1238,9335178535360200810684),(1239,19607877651080695952663447735000776708),(1241,1000293032796868319265371406386),(1242,4353710854812276613145),(1243,8117436687227991064630),(1244,1139543212782264511),(1245,869298093987979421),(1248,139103120580767),(1250,1085489568940482741),(1251,118209782145156),(1252,30239858483222),(1253,869298644079050780),(1254,1139516820879220884),(1255,860252403705200678),(1256,11732683208822041722910),(1257,1085495069048963248),(1258,132506655113406),(1259,1085494518957662409),(1260,19647221428669554555518988),(1261,8117436686677363073052),(1262,468396903785209861),(1263,10469187605),(1265,9076667379610442473622),(1266,4353679326865300643865),(1267,1139545961830031567),(1268,139104395632813),(1269,9298028307393566179382),(1270,74357830281905344559374511),(1271,1126035161672507564),(1273,15052971048997648662532),(1274,1108018014384038060),(1275,72846082666534654992187544),(1276,132504104681649),(1277,1139543209829458101),(1278,9261364504478491115668),(1279,9076798001593969074199),(1280,70125667467949770584162437),(1281,9224480054319941140686),(1282,9335133491666339160270),(1283,65289669023569476798447748),(1284,1126035162947633327),(1285,1126035162947510431),(1286,68724979900441),(1287,73751411787513494880100505),(1289,72240439020974390474350752),(1290,1004367593928802374),(1291,9335065917328413089945),(1292,76473634987720373582676152),(1293,869298094524956832),(1294,1085495067438293168),(1295,51682885427231),(1296,2804229396311381688324),(1297,74356059178275094828253334),(1298,477900472504124078889153921052),(1299,58337681387912967379746973),(1300,19608202258776616674080447321509773316),(1301,609136019573626447386241253544),(1302,3431445694425239535622),(1303,999900284628385964),(1304,8117436686677362835496),(1305,1035925232349929606),(1306,8892393620598513279152),(1307,8892344075504382976160),(1308,391858252256043033),(1309,34088551882774),(1310,132506050871471),(1311,8191210148874247463062),(1312,8892344075504718635209),(1313,8892344075504718184593),(1314,137455128600798),(1315,76473450290564717798989977),(1316,8892199939422498840729),(1317,139103321890973),(1318,1139545961829621919),(1319,8301904132363603345561),(1320,4353710854812477939737),(1321,55616823417926319323906193),(1322,8302034753246813757597),(1323,8302034753247350628505),(1325,8892402629995650343087),(1328,1013430877135978650),(1329,9076798003793396162695),(1330,70124486732196270763475077),(1331,4990042282019735149658621567631494),(1332,391858251249369095),(1333,1139514621720789020),(1334,9076798003793396162710),(1335,1139534415212847287),(1336,72846340934460285912645768),(1337,70126220762173494038659208),(1338,468400752277233669),(1339,8523224525002509721750),(1340,98410317651988),(1342,68009493773195773224362134),(1343,2109623168470694459698347409195012),(1344,9002857885317668872340),(1345,1071984270166999238),(1346,1085495069048881318),(1348,224853684822022),(1349,123709219651743),(1350,30830486416546749686530052),(1351,9335178535359059845294),(1353,230277703491317079604182835206),(1356,529893651406141811864989008023),(1357,184665178586120209),(1358,626473226745220429013096825004),(1359,1126026915536683167),(1360,7121298999747529662617),(1361,139104396042430),(1362,76169005104757981714546742),(1363,68725987008532),(1364,139103724880062),(1365,9076653871010986516646),(1366,554661821809682296806736838804),(1367,7121298999746523029657),(1368,306291020768387658010373143177795678175382),(1369,9335160519309470974141),(1370,65289410611503914898604180),(1371,8560262138234817019975),(1372,35187996196888),(1373,1139543211641372845),(1374,1315874650596305489010905421487127566255095812),(1375,8892344075504449749137),(1376,1139543210634780829),(1378,1139543211641315501),(1379,139103322218702),(1380,1139545962031489249),(1382,9297717489193711812632),(1383,54429382639636),(1384,131957301846188),(1385,3542202753600092471326),(1386,999919528229519510),(1388,309509795678681557276859351044),(1389,531472588476825619),(1390,1648378493358686247),(1391,15717068780756244143063044),(1392,1315079681783144452),(1393,831924723608170158329017245737),(1394,65289927187903518518485139),(1395,9224480049371601682607),(1396,16913399905),(1397,26296165952668867930267652),(1398,1013428127752831126),(1399,8892344075503711551645),(1400,7121267464103569645718),(1401,1013430876330598560),(1402,1126035161873916063),(1403,1040437629077045417),(1404,391848903789715464),(1405,9297992271997732044824),(1407,9335137999664684048585),(1408,35667370430758766541848598),(1409,7121303483549437304856),(1410,8560118009301034123397),(1411,8781690621112601616550),(1412,8744747577974843482260),(1413,71939646596761015184359593),(1414,65289410719601851297374341),(1415,3652847179899012030485),(1416,391848903789715476),(1417,15717068780757343856017412),(1418,1783478785128718412),(1419,35737685082141),(1420,16913006705),(1421,27203708962205362278154244),(1423,391847256133115929),(1424,4353895506245625225257),(1425,139094663807006),(1426,139625333820366856),(1427,88255421988844984502124548),(1428,137454927274174),(1429,1842011282874712068),(1430,609136020754362200886062203080),(1432,1035941177416278183),(1433,143617668984422448746939432964),(1434,9076653868811761819798),(1435,10404369016175280226331),(1439,132506252427473),(1440,807168341448865030987638505513),(1443,139103321907359),(1444,4353859491194313760790),(1446,1012670619247540833861540921348),(1447,20605427481854931160672444673375551538),(1449,1085467024320888886),(1450,7423654102639543060811161566298150),(1452,37480242601799905253621788),(1453,2515310973719803426268002782445572),(1455,1080916691489570846),(1457,14757827656764711616542),(1458,139102986346653),(1459,9334917245206341795870),(1460,1783487578738401321),(1461,557139516014960345132813230230),(1462,727940178934492589958258294790),(1463,217711691669582),(1464,9334872255941459755036),(1465,824256599887757462),(1466,139103052759068),(1467,5131994378048593724893531237515318),(1472,1139537714217492639),(1473,1000343805319901705229530447876),(1478,48855051566222282389220541967431155716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969566,get4 s1969566 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969566 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef43e881e30085 0x20443d38803106a 0x31c149854d04ba 0x18ec017854702ce) (w 0x1a44017c01b012a 0x9761e8899282cf 0x1ff440582938c92 0x17c07e84e88583)) (q (w 0x7f417888d70d4e 0x115c2638311061a 0xf441a38a4e860f 0x20443d388031052) (w 0x154418383710582 0xb02183c4670a8e 0x18bc4f143578a8e 0x1f44324810d15ea))) (q (q (w 0x20443d388031052 0x136c289830706ae 0x161a183c4c709b2 0x256c3de43578a82) (w 0xd8640887a71006 0x1a3c18380c71571 0xbc00d80950c76 0x14c21d402f82ce)) (q (w 0xc1e17886a682cf 0x1cec27480f90d2d 0xd9e23385350e0a 0x1cd21bac0f90155) (w 0x84c30b848d0b42 0x26bc3a8837b08ae 0x1c35185d70d4e 0xa741bb816906ea)))) (q (q (q (w 0xc342898a690c76 0x136426d846705da 0xdde44681fb098e 0x1a7402f80f909d1) (w 0xd9c2a58b1511ae 0x136c289846706ee 0x29a431d829d09b2 0x10ea02fc4c705da)) (q (w 0x12142ce83b30b32 0x1d3c2a98753090e 0xb7c39886170a2a 0x18ec3b1859503f6) (w 0x1a743518a89018e 0xbb4534805f0176 0x2a3216fc29d098e 0xdde19683678432))) (q (q (w 0x3fc2a8829b09d2 0xdee05d82ed098e 0x2c842d082a10bb1 0x185c58787350432) (w 0x1154229851513e6 0xe063b284c705da 0xd4c40486a50271 0xd8c3a943538f32)) (q (w 0x23642d087310c2e 0x17b430b43b585da 0x86411e87310616 0x12342ce843b076a) (w 0xbb42a98487090a 0x175434143b58e9e 0x2c842d083b10783 0x185c58787350432))))) (q (q (q (q (w 0x1154229851513e6 0x2a240638547076a 0xbb41bd80bb0d46 0x12741b343d3898e) (w 0xed407f84e9065a 0x2a2406382ed098e 0x143c0a380bb0d3a 0x18ec16f83d309ae)) (q (w 0x17c5448743018e 0xbb4534829d0036 0xdda16fc02f098e 0xf5c0cb436789c2) (w 0x38c40587cb132e 0xdde2ee8b28832f 0x20d448a883307ae 0x25c2f781971022))) (q (q (w 0xc2c46c823d0476 0xd7c1b185db010a 0x185c328875304c2 0x1d9417683210e62) (w 0xa8434785d8832f 0x65c10c8b210b42 0x11ac349836709d2 0x135c202846308d2)) (q (w 0x152458a895108c2 0x1ad416f854d0a96 0x2a2434d869d0eca 0x17c05a80c70176) (w 0x29a431d829d0036 0xbe01784c705da 0x19d43dc85411049 0x196c34086190c8a)))) (q (q (q (w 0x1d1407b855280bf 0x65e22b87010d4e 0x102c2d0823d0875 0x1a0211dc71f0e62) (w 0x2ae2130c64907a2 0xbc263897b0d1a 0x40c27442df812a 0x115c36284870aa2)) (q (w 0x3242638a89000e 0x1a9c11d43638176 0x65c07c8485091a 0x19ac55e861709d2) (w 0x144c186852b0a5e 0x25ec26c84db111a 0xbb4534863b053a 0x8642d04197898e))) (q (q (w 0x236414a82968477 0x7ec03e89af0426 0x1f634b86b105da 0x195403e866b0615) (w 0x72c11d87310c2e 0x12342a884370d1a 0x2dbc2438485091e 0x25ec29584d50a5e)) (q (w 0x1b4c34e8a890c76 0x29a40cb80bb0d2e 0x1f614e84c705da 0x2ec35186890701) (w 0x29a40cb8a89053a 0x72e31d84c705da 0xd9e3a7868b0aa5 0x20c43c4893703b9)))))) (q (q (q (q (q (w 0x1a0432287b90d0a 0xa8c14883b10d12 0x7ec11f823d135e 0xc842a3863b0616) (w 0x776246848f05da 0x84c46c82950481 0x77418483870df2 0xd4c30b86510caa)) (q (w 0x38c026805b0e62 0x102c274843b0476 0x152c2438485091a 0xdec0e5836708a2) (w 0x1c7c03e84d70d1a 0x2d405d8a890d46 0xc0c00d8095032e 0xa74190802f12f6))) (q (q (w 0x131c1768a690c76 0x10d45c6402f85be 0x2a403ec4e90c7e 0x154a0cbc40b0d4e) (w 0x231445d41cb8362 0x1f9c3fa87990686 0x8f61a3895283bb 0x1e8411e89b70fc9)) (q (w 0x27dc3d241dd83ba 0x72c0ee423d8f3e 0x1d14290853502e6 0x84438187410e02) (w 0xd941ae85750486 0x7c00b801905ee 0x1c5c0cb80110006 0x1bdc22b86e10dda)))) (q (q (q (w 0x144c175863b0e56 0x131c26c84db08ce 0x5c27c8b6c832f 0x40c24b86c5003e) (w 0x1544274859b0152 0x18ec0cb8487091a 0x2a626384db0c26 0x59a081c6e11705)) (q (w 0x1cac2058487090a 0x416481030e3a 0x144c23380a9000a 0x131c31d84d909b6) (w 0x202442f87ea8153 0x25405441679052 0x2aa054c02f0036 0x27620a2c14501ee))) (q (q (w 0x85416282bd0292 0x645b68243048e 0x514353801f002e 0x1bb43a285530362) (w 0x1cac380845716b2 0x2c8c566414988ce 0x91a0a4c1490aa2 0x2540a4419784f2)) (q (w 0x6c28980a9005e 0x52626384d909b6 0x2c9c205871d0dc1 0x13a401880370876) (w 0x72e0008487090a 0x14c593803709d1 0x1cac46b86e10832 0x1f9a10ac0010396))))) (q (q (q (q (w 0x1fd211fc7e504ba 0x18a411f82f9112a 0xbe4401423f8c5e 0x8440ee823f0fe6) (w 0x4400f80170486 0x151c2a981450d4e 0x1c0422b8b590e8a 0x119c10a81490a42)) (q (w 0x2a426d851309b2 0x131c04a801b005e 0x2ddc56640a98c76 0x52405485510afe) (w 0x144c2908467042a 0x131c31d84d909b6 0x2a6017801b012a 0x131c0a4c57509b1))) (q (q (w 0x2342054c01b0152 0x7762a78551042a 0x1f2108cb531059 0x1f605286e10dda) (w 0x774420821511ae 0x8fe2a78551003a 0x8463f686910421 0x131c24b818f09d1)) (q (w 0x1c3c3cf418f803a 0x1f9414987e684bb 0x1fd40c48798852b 0x84414a86370eaa) (w 0x62605a8547105e 0x854395807d031d 0x235c263801d080a 0x3643fb407d803a)))) (q (q (q (w 0xa7605c8a2c8423 0xbc00d80950311 0x27043e041898152 0xb162a685470fca) (w 0xb7e3cc88430f89 0xe7c55042f7939a 0x1f0c3fa834d134a 0xb1434982f70f2e)) (q (w 0x1534566854d016a 0x6c04a80a90312 0xbd40a240a9805e 0x175411d414583ba) (w 0x191434187ef0ee2 0x62632d8af507ae 0xc20383c5083d 0x2d6438081450e46))) (q (q (w 0x3fc2a884e9042a 0x136c23385130c76 0x23320a2c4c709b2 0x2354162c6450bce) (w 0x19c4145860c85ef 0x208c31b865b0cea 0x123411d86910613 0x2b4c1a9c4870617)) (q (w 0xd9e07c899a86cb 0x20321b2c63b06c9 0x18dc42f885705ee 0x121c246823b05ef) (w 0x90a1bdc54715a6 0x2b6c353801f002e 0x1fb41b2837a8487 0x119c29085130c76))))))) (q (q (q (q (q (q (w 0x51426384d909b6 0xfec154890086cb 0x1bc41a683d7113a 0x89407189871022) (w 0x18ec569848709d2 0x20a43e881db0a8e 0xd94112c7f30f4e 0x144c2908467028a)) (q (w 0x51626384d909b6 0xd9600e80891519 0x135c290829d125d 0x85c10c87ed06ca) (w 0x13a41dc891106ce 0xdee263863b01fe 0xd340f8893107f5 0x202c19187a08703))) (q (q (w 0x153c1bd87ed1046 0x20bc0a280b50aa2 0xed601a8b2686f7 0xed427443c5842e) (w 0x1b6c34d8101042e 0xf4e01787ec876b 0x90c3908219083d 0x102c3718717078a)) (q (w 0x18321f5c45313e6 0x1be434883ed84da 0x185c59382f30426 0x1a5c35187310db2) (w 0x115600e863b0d4e 0x1ea43dc83b1153d 0x230422a80b906ce 0x18fc20c863b0cb6)))) (q (q (q (w 0xfac4118435098e 0x145400e863b09c2 0x184c4e7868288ab 0x86411d859f0baa) (w 0x9041f6820088c3 0xbcc19282bd0d22 0x1a9c23087310c2e 0x29434b86d90d46)) (q (w 0x6c2a38823003a 0x18ec2748101005e 0x6c28a8455098e 0x101420f42bd805e) (w 0x2b6c274821915a6 0xed4393800501f2 0xaf42a987450e92 0xbc00d84c70c76))) (q (q (w 0x75c09d42bd803a 0x1e7c3e485050f0a 0x13402d8ac70277 0x294510842f11ca) (w 0x72c1a984e901c6 0xaf42408451090e 0x131c31d84df003a 0x2a41bd8145016a)) (q (w 0xf4c04a801b005e 0x184c1db8b5483af 0xc2410c832d064e 0x154c3a487570d22) (w 0x148431d848709c2 0xb341dd42bd8a1e 0x1d141da80c514ea 0x143c29085530d22))))) (q (q (q (q (w 0x135c15e84e9014a 0x514263863b06f6 0x135c29082bd0616 0xdec263863b03ae) (w 0x25400d802f0152 0x117a0ebc82f07a6 0xc8c40642bd8bca 0x65c2f742cd8f46)) (q (w 0x1bd4136865916d2 0x2c9c179821315ba 0x1a5c39886d90c2e 0x10c421a86a70d3a) (w 0x154c28a83eb0832 0x131c1da87450ebe 0x191453587ee832f 0xd9c1d8899300be))) (q (q (w 0x742a381970172 0x1c1f58b6280bf 0x86420e863f15b6 0x7426384e100be) (w 0x4f609e87e680bf 0xb3432282bd1199 0x196c0e4853d027a 0x9dc13a8174827b)) (q (w 0x4f45b482410402 0x13402d813b039e 0x10bc1798325164e 0x145428b8a210c2e) (w 0x1b642a984530a1a 0x1a5c36a87450e62 0x2bac1da86a70d3a 0x118407180a50202)))) (q (q (q (w 0x131c26f805f09d2 0x2d400e84d50a8e 0x1f040c487e680bf 0x4f456382f6827b) (w 0x2394026805b0276 0x38c0528a21085e 0x121c0e584e908c2 0x137c02f848108a2)) (q (w 0x7405a8547098e 0xafc13786fc80bf 0x2d0417986dd1392 0x22453482c9078a) (w 0x131c1da872306ca 0x1b745b4413d803a 0x29a41e28b4105e6 0xed41b280890e46))) (q (q (w 0x7220c4c01d098e 0x17c32d84d70a42 0x75c1bd863b098e 0xbc33280a9028a) (w 0x17e11c804f0036 0x202a0cbc2f30c2d 0xc9412081f9063a 0x1fc20e4c63705d6)) (q (w 0xbcc0f340d981b2 0xafc0e48616839f 0x2c9c35581cf0ea6 0x1b6434e86a70cca) (w 0xb4c12341c98d2e 0x8040ba81c30d56 0x1d4c28c825f06be 0x72410983250c2e)))))) (q (q (q (q (q (w 0x1c36786a70cca 0x11ac34786970db2 0x1cc422b84e9080a 0x153456f86a706ca) (w 0x6c02f85490a96 0xed437f84d5016a 0xbc33280a9003a 0x18ec2638239009e)) (q (w 0x13a40c4813c82eb 0x18ec26381750202 0x152c33280a9005e 0x8e400d805f0a92) (w 0x1f9c5c087ee82eb 0x274430b41898f82 0x1ca439987130393 0x7045a741cf8e46))) (q (q (w 0x73c20f84050e36 0x2b6c1b384e90426 0x5d400280f9014e 0xbc31d84c70312) (w 0x153433280a90a8e 0x6c02f85490a96 0xa8419441758472 0x8ec2cf85d90c26)) (q (w 0xa7c14b41c18432 0x7042708093064e 0x11ac35581c30d1e 0x153422b8463080a) (w 0x6c02f85490a96 0x1ad4121876515be 0x1b6459384c7076a 0x18ec56d893d0d2e)))) (q (q (q (w 0x7410c802f009e 0x5d411c86650152 0x199417488c882eb 0x2b6c4ee80ca8383) (w 0x8640e08188839f 0x1bdc35d81cf0313 0x135c290852d0a52 0xbc31d84c702ea)) (q (w 0x19940548547009e 0x17c2a4854b0a9a 0x90a0bac2390036 0x14a410a89510312) (w 0x136426d85210a5a 0xbc31d84c702ea 0x153433280a90a8e 0x6c02f85490a96))) (q (q (w 0x17e02f86930472 0x84c05381c906cd 0x1c4c00e82430d4e 0x17c345882e82eb) (w 0x171c0d786f28313 0x1b043ae86170196 0x1b8c36f826f0b1e 0x2c9c12286d90dc2)) (q (w 0x106402984e9006e 0x185a029c2c9000a 0x1c5c38e858f0206 0x1400e80530816) (w 0x145403e40538592 0x131c0e5868900a6 0xbc00d804f0c76 0x14e26a82390152))))) (q (q (q (q (w 0x13a430b843514fd 0x131c0c780a5014e 0x8e4017804f0c76 0x163c30b4103803a) (w 0x2b6420580a70e2e 0x131c03e85150206 0x13c017801b0c76 0x14c00e82390152)) (q (w 0x40e052849680fb 0x6c029807d1692 0x18ec11c804f003a 0xc45934053898e) (w 0x2b845a084e9006e 0x107c27440318592 0x1b6c39380310206 0x10142a987450e92))) (q (q (w 0x131c029845108a6 0xbc00d804f0c76 0x1e5a029c01d0472 0xc5403ec33f069a) (w 0x3643f441039202 0x3663f58795115e 0x2da4148818b0206 0x1b0406581af0d42)) (q (w 0x1b6437086dd04de 0xd401d8b27048a 0x3f40fc84e90822 0x40e05a80050592) (w 0x6bc35582bf0131 0x64458982af0d3a 0x2ae20c2c0a5030a 0x61427483650172)))) (q (q (q (w 0x1014234846b0206 0x15442a7823f08c6 0x100c26a801d00a6 0x6c2a3863b098e) (w 0x13c01781890152 0x14cc55c40538472 0x131c054805309ae 0xfaa029c239009e)) (q (w 0x40410a84e90832 0xbc00d863b098e 0x216409c41038472 0x78455f4185869a) (w 0x1e443d287770a12 0x4ec40581850317 0xf5c4ea418f89be 0x6463e087ef0fe2))) (q (q (w 0x16c344880b031e 0x38c1928b27009a 0x10bc2a3802f009e 0x9ca0c7c2390036) (w 0x1be41c5866f04f2 0x13a403c8b270426 0x145430b82f3031e 0x288439884570db2)) (q (w 0x40c35386970d46 0x131c11c802f0036 0x6140c8418f8c76 0x1a2409d880b0316) (w 0x10bc472804d00b6 0x72c2748a2101c6 0x137c05c818f090e 0x13c017863b098e)))))))) (q (q (q (q (q (q (q (w 0x2d411c801b0a8e 0x7426a80530312 0x19bc34485c68173 0x1d6c1e1825f06b6) (w 0x185c398872d0e26 0xd9c1098ad30a2a 0x40c56f80a715b6 0x2e457584e9090e)) (q (w 0xbc00d863b098e 0x14c0c48239009e 0x240205cc01d09aa 0xf5c34183fb0bce) (w 0x20cc3e886eb069a 0x1fcc3d381039022 0x151c027802f0172 0x62402f82390036))) (q (q (w 0x1c9c01881748173 0x1d243a786db0e66 0x101400e85530e8a 0x131c05c845108a6) (w 0x8e4017801b0c76 0xe02018c0530312 0x2e61a681f11426 0x1a0c30386450f46)) (q (w 0x202c3f6813b9046 0x29c1b386170762 0x151c42081dd0e6a 0xbc0c4801d016a) (w 0x3fc11c804f0036 0x131c31d80530062 0x4ec399861682eb 0xd9c20f83b10e46)))) (q (q (q (w 0x151c09e8005014e 0x1014405854f0aa2 0x13a405a801b02ea 0x18ec029803101fe) (w 0x13c0178189098e 0x1a241bd413d8472 0x14c00d81890062 0xc611c804f005e)) (q (w 0xbc018813d0fd9 0x40c3f940318472 0x2b4c298852f0246 0x6c027850f0a8e) (w 0x62402f8239005e 0x40e263803109ae 0x1fb43d0888b1045 0x2bac53a82bb1016))) (q (q (w 0x624027802f0a66 0x121c274803109ae 0x14c11c801b0206 0x114411284c70c76) (w 0x17c027802f0206 0x135c28785210312 0x8e400d84c70062 0x185c1d8813a8207)) (q (w 0x4ee05a80a706ce 0x10f209ec655032d 0x5d60098a7515c6 0x32c3f6813b1015) (w 0x1c9409e86f902ea 0x1cdc0e782170426 0x210437b86bf0e5a 0x13a4299852f16de))))) (q (q (q (q (w 0x40c07f855106f6 0x151c027802f0c76 0xc426b850f0312 0x8e400d84c700a6) (w 0x7e415d82408063 0x262029c31507ee 0x1aac41a81c305a2 0x1014235893f010a)) (q (w 0x115c1488b2708c6 0x240435a86d909ae 0x2b7c34b8a2d0d4e 0x24f44ee8053076a) (w 0xd340ec83d715b6 0x1e9c40887d10432 0x152434580a90fe6 0x18ec263854d0a96))) (q (q (w 0x8e4027802f0036 0x14e01880b500be 0x5aa042c2df0fe9 0x26642c8239005e) (w 0x40e3cb89c50f49 0x13c00d85470132 0x7843c840998472 0x26209dc8590f3e)) (q (w 0x13c02980850d12 0x10c15b40998472 0x4341ef86830352 0x1e543f287c1115e) (w 0x151c017804f0132 0xc42c982390036 0x2714413404380a6 0x252451540998ff6)))) (q (q (q (w 0x4f617c864907a2 0x7c409e82111001 0x202c081807d0132 0x8fc202868901b2) (w 0x13c017863b0086 0x164c11c801b0a8e 0x14cc26b80530062 0x7c43da4043898e)) (q (w 0x2e4341407d83c6 0x10c55c40999262 0x1182021c239009e 0xfac2a940b98a8e) (w 0x14c05c8487082e 0x135c00d83b50e8a 0x13c4ee8adf0a66 0x2b6c49e8239005e))) (q (q (w 0x18ec02180310432 0x24c14b40b9898e 0x118c2358187032a 0x774193863f09d2) (w 0x2b7c00d84c701fe 0x8e4017804f13ba 0x18ec10c8adb127a 0x2b7c29984d70172)) (q (w 0x86456d893d13ba 0xbc31d84c70086 0x10e0188239009e 0x140c071863f1035) (w 0x2c9c02681430272 0x277449e86970db2 0x1bac10c834d15b6 0x1e9c408882906f6)))))) (q (q (q (q (q (w 0x14c02180a90fe6 0x18ec26380b50062 0x8e4027802f0036 0x25d455c403180be) (w 0x10e0188239009e 0xbd41ba818d06cd 0x8e44ed880a80a7 0x131c26c852112ea)) (q (w 0x8e402787a10062 0x69425b890c8127 0x13a402d80e30efe 0x120424388e507ae) (w 0x18ec2638ad30f82 0xbc3f5801b0a8e 0x14c0ee405b8472 0x140c3f4840700b6))) (q (q (w 0x22bc3d685890b0e 0x14bc04987eb0f2a 0x136c28989750a42 0x131c553804309b2) (w 0x151c027802f0c76 0x202c01882390036 0x2a40a481448087 0xbc00d84c70086)) (q (w 0x1a340188239009e 0x6c02f882e8037 0xbe1ce83fa8037 0x2b4a018c96b0d0d) (w 0x1fca021c88f077a 0xa7426d404f852a 0x76c2b0845e80a7 0x235202dc5030f86)))) (q (q (q (w 0xa0c18c868712d6 0x27ba02fc6490cb6 0x1e5c32d88610c92 0x28ba049c7950f4e) (w 0xd0c054c2f910c2 0x36628183568173 0x25600d80950f25 0x40e40781d30f75)) (q (w 0xba09ec5e31201 0xbe0ea834b07ae 0xfec0a2c38f0965 0x1e4409d83d707fe) (w 0x1ef20a4c8710f32 0x20443e88829005e 0xe6c30d89a6805f 0xbe451782610406))) (q (q (w 0xe740f5888482d7 0x5ae1a5816a82eb 0x61611785bf1509 0x13620c4c41109d1) (w 0x1f9c3cc818b8186 0xfec16a8936831b 0x63e1a283d107fe 0x514557419183d6)) (q (w 0x5163e783d7112e 0x1eea0cac2ed14d1 0x1fc43e780c711e6 0x1f0452487f0832f) (w 0x121c2428436835f 0x70e0ca8a888383 0xf2c47c813d07f1 0xb9403985c309a6))))) (q (q (q (q (w 0xb744808a1a827b 0x29c20e4c73d05aa 0x24720e5c0730b86 0x1cc3b7813f0822) (w 0x74c3db41cf8a06 0x1e843e580bf0392 0x13642a680950696 0x7843d441d7898e)) (q (w 0x1e820eec4a50f6a 0x20b40ba81e793be 0x20bc04a88230d12 0x75e26384d903ae) (w 0x1a0c4dd85e3126d 0xf2a100c3d705ca 0x8461fd840105ba 0x75c10ac1c50f41))) (q (q (w 0x1f720ebc4c709b2 0x15343e542258036 0x24fc0f88822847f 0x7c404c424386a2) (w 0x26434788228133 0x9162a38351016a 0xb941218897047d 0x8fe1a88245105a)) (q (w 0x246c40c829b09ad 0x78c5748827032e 0x131c3f880c70f76 0x2d41a885470c76) (w 0x153434587d0832f 0x1f2121c351112e 0x1eda03ec8af018e 0x1fb406383d5126e)))) (q (q (q (w 0x90c03e840107fe 0x8fc1a8819705ca 0x1a3c0cbc1d7044a 0x91634487f28487) (w 0x1a243e888f30f79 0x135a123c3510a8e 0x20a448d881b0376 0x91c2a8854f0d12)) (q (w 0x31c1a8863b098e 0x65c121807d048a 0x75c11280b5047e 0x22b44c1419791d6) (w 0x82c0d441bb8c92 0x4341ef886914a6 0x202a0ebc64912ce 0x5b447a4197832e))) (q (q (w 0x1eda0b6c0b50fd6 0x1fb41a587cb11e6 0x151c3d080bf0186 0x131c26c854d012a) (w 0x7141cf81b68417 0x199405a87a1017e 0x131c26f820b09b2 0x12ca0dbc1970a8e)) (q (w 0xc5418c874d05f6 0x12ca0e2c637073e 0x76444b82110726 0x8fe1a887c10417) (w 0x514121c9fb1121 0x12cc1ff4145873e 0xe8c1c982458796 0xe7c12142478422))))))) (q (q (q (q (q (q (w 0x17a42d282508487 0x99416e820309a6 0x90c31185d10cfa 0x7c409a854508ba) (w 0x21d406a821108f2 0x18dc1cf885f038a 0x91a09ac3510cb6 0x2d4475424383e2)) (q (w 0x9be1a881c504bf 0xd4412381d910f1 0x9bc11f88e103b3 0x6dc263854d044a) (w 0x1f4123426f832e 0x89409a84d906a2 0x65c2a384c704de 0x197c54e407d836e))) (q (q (w 0xb5438a84b31146 0x18dc1cf86c3110a 0xfec1e384b2832f 0x12cc4c541b78802) (w 0x9be0db839312f2 0x263203ec07d1015 0xf8451e42739416 0x18a418c827991aa)) (q (w 0x18dc32d89e904e6 0x18dc4b68a8084e7 0x18a417d83e28523 0x1744526898c852b) (w 0x18a414a820308f2 0xc6418a88750cea 0xa5e14886370cb6 0x186446685f308f9)))) (q (q (q (w 0x162432d867509d6 0x4bc53b85e88537 0x161c27584950be6 0x186443e412f8b12) (w 0xa7e0618796853b 0xdbc19a81991531 0x19243b5826b05fe 0xabe06187a08543)) (q (w 0x13a20e1c4c70385 0x1f215fc6a7006a 0xd0404a42c98d26 0xafc57c42cd8686) (w 0x18ec26380b701da 0xd9c59584e8857f 0x115c1dc80ff1222 0x239440d42d195a6))) (q (q (w 0x76c09c891b009a 0x154427487d101c6 0x1f8c31d84c7090e 0x140c55a42d38036) (w 0x8862cb822085bf 0x1384195832d076e 0xb1e163807c85d3 0xafe56982bf08ad)) (q (w 0xbde3cf80c30fd5 0x89c00783951075 0x21a419a81170226 0x44e17c864907be) (w 0x104420b81851065 0x140c039876e822f 0xec19789388613 0xc2e3dc8a8d0c8a))))) (q (q (q (q (w 0x196c41188c10f6d 0x136405f8693058e 0xc763d084c700fa 0x13a417483b31365) (w 0x2bac00280a706ce 0x106427440058196 0x15442a782d0814f 0xb460ed891a8197)) (q (w 0x1eca174c273104d 0x1f22168c7a905a2 0x140c0e542e985d2 0x1a0c15b81a88397) (w 0x2634135864507b6 0xc8e1f08a3e8353 0x18fa192c63f1055 0x20543e5882b01fe))) (q (q (w 0x2b240e782730c8a 0x18dc1a78823105a 0x136405a86910fba 0x18ec26382c90ffa) (w 0xb1c03e85470036 0x2d402f41cf863a 0xbe431b854711d6 0x17e16381cf059a)) (q (w 0x73e3d280c30fe1 0x23d43c780c70f29 0x17c10a84d8863b 0xf84573432f898e) (w 0x79406c43438c8a 0xc9206cc7db0fb2 0xe64191834301c6 0x2dd43e5840b0536)))) (q (q (q (w 0x1d8c04d88b31046 0x70c176871f0e9e 0x2d42a381650fda 0x17c26c84d7003a) (w 0x196c19784c700fa 0x26e3fe82c9058e 0x1fb4164c0c70f6d 0x131c02f84d90136)) (q (w 0x6a619181a88137 0x1ed2192c101014d 0x1f3a0c9c8b30326 0xe6455d42cf859e) (w 0xbdc0e78541115a 0x264c1ee84d9063a 0x73e3488649098e 0x1fb426c80c7010d))) (q (q (w 0x73c0908321098e 0xb1c02f809b0d26 0xa6a02fc54700fa 0x3643d5409b8732) (w 0x1f4348805e81b3 0x1f642f88be80bf 0x21720e7c57500bd 0x44c3de427984f2)) (q (w 0x8b419a429b8fa2 0x23ec10188ad001e 0xbe41d588db11be 0x28e2163c6370c92) (w 0x28e43d042f7898e 0x131c56984870ffa 0xcbe02f852f0a1e 0x143c58880c1057d)))))) (q (q (q (q (q (w 0x72215fc55100be 0x1fd41a1c34b03d6 0x2543cb87fb057e 0x30401986a686a7) (w 0x18ec423812b01ca 0x30420440e581fe 0xd9c193803b0d3a 0x18ec17b80e5030e)) (q (w 0x1a343cc40e581fe 0x1a2411e418783d6 0x3943cf8187047b 0x14842a384df06a6) (w 0x14bc2a884570e5e 0x1e3a0c3c05f0a1e 0x115c0c387af01ca 0x14bc19785510e5e))) (q (q (w 0x61e417805f0a1e 0x49c24381ad15a5 0x1e9c05f82f701e6 0x61c29985311006) (w 0x2d7a0c3c05f0a1e 0x2d9c3e1832f84f2 0x14840c3885f0a8e 0x1484450435380be)) (q (w 0xc2a1abc65b00be 0x2dc34e8b4d064a 0x1d3c3a384db0182 0x121c5ac855308ce) (w 0x1ed43d482f701e6 0x143c31d84c70246 0x48e32d866500be 0x1e4413c86910f49)))) (q (q (q (w 0x2b4c24382f70292 0xd4c1ab81230a62 0x143c29085470036 0x73c0c3809500be) (w 0x1fd429882be8247 0x61c42f879716e2 0x24ba0a4c05f0a42 0x1e8215fc05f0a42)) (q (w 0x14c4397845701ca 0x48c2a88149057e 0x73c02f850f030e 0x13a448c843a8247) (w 0x2b4c3fb8487090a 0x2b3406a852f1236 0x18ec2638b710f5e 0x22943ea805f0a1e))) (q (q (w 0x9743e181db0036 0x5260e781230242 0x200c4db832f16cd 0x151c3e181490a66) (w 0x5260e7805f0a42 0xbe03e802f0fc5 0x20a440d834f1235 0xb443da407d8fc6)) (q (w 0x1f406c8b65069e 0x2d40028013087a 0x1af427c802f09b6 0x119c3a287490e96) (w 0x2b4c2a9852f08ca 0x151c00d863b098e 0x48402f850f0a42 0x48c0e781930292))))) (q (q (q (q (w 0xb9c1ce836c800b 0x1484405802f81aa 0x6c42a819300fb 0x1eac0e487b081b3) (w 0x64c00d885501b2 0x61e55687da81b3 0x1a443f08aef08bd 0x6c3df817b02aa)) (q (w 0x38c24085210a8e 0x2320bdc48711a6 0x239400787c702a2 0x134034806f00c2) (w 0x5ec1a7891b0272 0x6c26f80d5030e 0x234c07184810326 0x1edc2a3848701b2))) (q (q (w 0x48c0e7805f000a 0x1a4441340058292 0x20a40b387c904f2 0x76c3e5406f8a8e) (w 0x36651887d6811b 0x235204cc0991021 0x217c33a87c50646 0x38c04c865b0c6e)) (q (w 0x215431d84c709d2 0x72440840998036 0x2354085832282a3 0x217c33a87c5001e) (w 0x35c0a8865b0c6e 0x215406c8099019e 0x21840d440998036 0x3663f187bf04f2)))) (q (q (q (w 0x239446a83230f8d 0x4e431b804d10ae 0x3641a7891b05a6 0x18ec24384e901c6) (w 0x36600d8547098e 0xf8c22f862714c1 0xe5c46a832302ba 0x19c433a858908e6)) (q (w 0x33c417865b0c6e 0xf9427480e301b2 0x121c037808d0132 0x14cc2988ad30902) (w 0x131c0a4800502ca 0x143c29085470c76 0x1609181cf00be 0x1ec2037c1cf1045))) (q (q (w 0x7c40f2808d8d1a 0xd3c03e40998a66 0x1bc04c82250d1a 0x23203ec05f0246) (w 0xd3c04c807d0392 0x48c02f8533044a 0x24bc3de407d80de 0xb2c3c3408d8a42)) (q (w 0x874447838307de 0x31426d80890e4a 0x32c274803b05e6 0xee4488876306ce) (w 0x7bc046853105fa 0x18ec26381ab03ca 0x3fc2a8805f0a1e 0xbc5b28810811b))))))))) (q (q (q (q (q (q (q (q (w 0x217c3d8402f869e 0x2052017c02f0f7a 0x2d4009891b087a 0x136c274803b15be) (w 0xbc1dc891106ce 0x131c5ac846508ce 0x3fc09085210c76 0x7244054013869e)) (q (w 0x290c3c1402f869e 0xb2c2c384bb0a06 0x223c1c183ef0d22 0x136c0448725043a) (w 0x13a401d82f3018a 0x24443b180cb06ce 0x14c401783b90362 0x3fc112808d0026))) (q (q (w 0x1544037807d0ffa 0x131c0918121000a 0x143c29085470c76 0x25c2002c1cf00be) (w 0x4e1018207118a 0x80c45680310541 0xbe454083150c36 0x22b404f402f8c92)) (q (w 0xbe401783a7072a 0x5ac405402f8c92 0xc62a38005044a 0xf7445683951125) (w 0xe54058817c80fb 0xcd41168227023a 0xbe4324807d166a 0xc63468030811b)))) (q (q (q (w 0x6c3f180b90129 0x2d4017808c8133 0xa6c0b588111622 0x137c0b282c70226) (w 0x18dc4b68856805f 0x38c434408d8f7a 0x204458887d1024e 0xbe40d5816b013f)) (q (w 0x20440df809e818b 0x2fc05480c50392 0xc84049802f011a 0xbe04c82cd05f2) (w 0x2360398503027d 0xc401780b9105d 0x142a3805f0a42 0x115c0728ad2800b))) (q (q (w 0x143c295852f16de 0xbe17b848700be 0x912002c0050fd9 0xc610883910742) (w 0x26a049c22f056d 0x18844668399025e 0x196c34083dd151e 0x10a04cc3490c92)) (q (w 0x213c3b483bf070e 0x226a021c4570386 0x34c007409f821e 0xd9c59b83748153) (w 0xc3c26d801f0d3a 0x131c0ca82ed0386 0x102205cc6d10c76 0x1f42062c63b01e6))))) (q (q (q (q (w 0x1f8c57d87e303ae 0x7643d840cb8242 0xc0405440d98f7a 0xf7c43480cb013e) (w 0x1f4457d810d03a2 0x136a04fc1210fc6 0x154c233874f1512 0x1cfa054c50f15a6)) (q (w 0x2a40a387430172 0x2e626381950a1e 0x1fd40ea83d71561 0x1f12065c7c30f5e) (w 0x202a072c1d503d6 0x1bc072810b831e 0x18bc13040e5812a 0x1ea43d8834510d2))) (q (q (w 0x13a407180cb01ca 0x151c31d84c709be 0x2b4c24380950a42 0x15c402f850f0a5e) (w 0x1b640ff40cb80de 0x32e34680ca81cb 0xbbc04b82710719 0xc4438586d7039a)) (q (w 0x643a1812d061e 0x123c0a38017003e 0x405484db090a 0x18ec26380c316b6) (w 0x1bc2b8800500be 0x25e09287a68033 0x1b9435082230545 0x166c1f483e706fa)))) (q (q (q (w 0x123c246873b05de 0xc3c5678311090e 0x45ac8535025a 0x2d6c2338017003e) (w 0x25c06184db0032 0x6c31d84c70196 0x15c4002805f0a1e 0x6443cc400180de)) (q (w 0x102200cc78f0f2e 0x1431d80c301da 0x1f0a000c0010f42 0x2d9c13080cb83c2) (w 0x43e2b886eb0cb6 0x264c3418645056d 0x200c3fa83d7113a 0x24c34141138f86))) (q (q (w 0x20441ef8af1113a 0xa4c5b340938fa2 0x43c4fb81130126 0x2d1c41940938ae2) (w 0x1a0c0fa85dd0ffe 0xfbc5af83b113ee 0x1d8403d82c30122 0x1b340a7817304ee)) (q (w 0x7c2cd869d0d66 0x6fc30483110c26 0x24c1f2837f162e 0x13a407180f101d2) (w 0x136c5698487091a 0x18ec26384df012e 0x15c428785210a8e 0x31c0b2809500de)))))) (q (q (q (q (q (w 0x42988533000a 0x6b4093407b80be 0x31c03d87a101da 0x1fd2000c0050002) (w 0x1ee3ea87af0062 0x2463d5895b0fad 0x15c43d788b100f5 0x7943d8409790d6)) (q (w 0x42c048410f83e2 0x43c00d810b812e 0xebc16e88f08227 0xf440db826107fe) (w 0x199408987b1023b 0x151c43580050606 0x43c00d80970122 0x1ec2089c06f0002))) (q (q (w 0x44c1b082930132 0x6c04b8091021e 0x1bc02f85210a8e 0x21a089c0010242) (w 0x79434687bd0d22 0x21e09085710a8e 0x10f421b80350151 0x3f405340358382)) (q (w 0xc342038306814f 0x131c053836309b6 0x29e2a884570c76 0x1efa054c68d0225) (w 0x48e04f8b470132 0x1f8c4c983dd0135 0x26440d41258c92 0x45e08b8986825f)))) (q (q (q (w 0x246c09784370132 0x136c05a81250692 0x15445ac846508ce 0x131c3fe80a90246) (w 0x143c29085470036 0x408980870ae2 0x29e2043c05f00de 0x4340eb8869016a)) (q (w 0x21e04387b68153 0x14cc2a382c11021 0x1bc0f8805f010e 0x140c42d410d8002) (w 0x29c34887d90fc2 0x4842a3801b0f7e 0x1a44167411386fe 0x2b4c243848d0b36))) (q (q (w 0x76c2b885470fa2 0x154405388d68247 0xc44309801f0246 0x4341bf876d162e) (w 0x1bc287863b098e 0x1406380010242 0x17c04385310a66 0x1fd41238802821b)) (q (w 0x1f5414987d68247 0x47440841258fc6 0x21ac09281230582 0x418185470036) (w 0x21c299800502ca 0x44a08ec10d00be 0x6c3f187d5168e 0x38c53b87cc8227))))) (q (q (q (q (w 0x121c24684e90b36 0x177440b412f95a6 0x206c40c841d119a 0x161c07e850309d2) (w 0x29c39786910d3a 0xd24054812f0aa2 0x7c08987fd0c92 0xc44175861305e2)) (q (w 0x4741bf876d162e 0x31c2998531021a 0x131c0008121010e 0x143c29085470c76) (w 0x1bc2b8800500be 0x1e640f5823c8003 0x15c429084df0f1e 0x136c00f8a20810f))) (q (q (w 0x10bc16f80b5111a 0x2a61a88030814f 0xe1c07240fd900a 0x101c549888d0d2e) (w 0x2b4c242803509aa 0x1eca01ac52f0a1e 0x29c01a80e581fa 0x121c27480e301f2)) (q (w 0x143c00d863b15a6 0x14bc26381950ae2 0x40178087021e 0x1bc2a3805f000a) (w 0x1544021402f844a 0xba01ac52f0a1e 0x402f80350d1a 0xbe002806f0ae2)))) (q (q (q (w 0x1d4c37382210c2d 0x32405d81c30d36 0xefc1de846709b6 0x213c5ac832d09d2) (w 0xbc05c855101fe 0x17c287801b0c76 0x131c0ca806f0ae2 0xbe002800105da)) (q (w 0x5a41c2837502fd 0x223418684db003e 0x654176802f018e 0x6c26380050002) (w 0xa6c401400180be 0x71454087f4800b 0x29ac12f802f8c6e 0x38c4ac4035800a))) (q (q (w 0xd405f88ea8087 0xd634587a1012a 0x9941178a190bd1 0xcdc3b58af10c42) (w 0x19241e881a11226 0x6343e087f30ada 0x131c01a804f0fca 0x1fd201ac68b012a)) (q (w 0x63202fc2cd0696 0x131c02f87e5068a 0x272c448406f812a 0x1ef44088ae900fa) (w 0x29ac01740879006 0x3b44ac402f810e 0x1e840378035010f 0x21c00240358d26))))))) (q (q (q (q (q (q (w 0x21e142886e800b 0x48c17c895901c6 0x2e612387f2814f 0x1bc3d080a7031a) (w 0x1a2c01a8095098e 0xb1c3d840358d26 0x254002885f0fea 0x16296852b0a42)) (q (w 0xb541728af70bd1 0x215c1fc849b0c42 0x19241e883a51226 0x1f943f387f30f5a) (w 0x148404a8005009e 0xd429587a10a5a 0x1f941a287e6800b 0x254002803580be))) (q (q (w 0xa82002c0010d26 0xf441fc82d505ba 0xe8c021876a809f 0x1e9c1e8865b009e) (w 0x1e9c12384df0f2e 0x634345818b10da 0xc0c04a801b098e 0xfc41d2804e80bf)) (q (w 0x1e643d3878f0cb6 0x25f43dc406f8f2e 0x219408181d30f5e 0x20344be880e814f) (w 0x28a434780a70fea 0x6ac096804d002e 0x131c31d80f101da 0x12cc51387bc809b)))) (q (q (q (w 0x226417f82470ed6 0x7c51440a7934a 0xbac1178905101a 0x29c3e2886f10ce) (w 0x3c426d804d0246 0x30c4ac80e301da 0x18ec26384df00de 0x14b42958523012a)) (q (w 0x4002805f0a52 0x6ac03c812c809b 0x138c43680e901e2 0x11f2037c4c70c76) (w 0xb94126824b0056 0x200c3fb83a507fa 0x202c4d283450f5e 0x138c044841100de))) (q (q (w 0x30c07680e909b6 0x14a4026886d12b2 0x1484291852b0a5a 0x6c31d84c700be) (w 0x137c28380950002 0x1634980050ae2 0x1e84026c0f312b1 0x16000800500bf)) (q (w 0x1fcc3f88a470f59 0x1a3c09086af005e 0x4840a28084805f 0x1bc11f87e680df) (w 0x128a037c121159a 0x1e63f98ae9027a 0xf441728ab307f1 0x1f943f880858c92))))) (q (q (q (q (w 0x1a3c0f68079038a 0x1fd414887e680f3 0x72405c40a79022 0x29c0d9857b00f2) (w 0x6c43680b5005e 0xbe090868b044a 0x48435781e30051 0x29e4f587f280f3)) (q (w 0x1a3c037802f09b1 0x6c43684c70d16 0x29a017c2250242 0x25640718079048e) (w 0xbc295852d0d5e 0x48400d886d044a 0x1ef404287ba805f 0x238c574406f8f5e))) (q (q (w 0x1bc0f182470246 0x19f2037c68f0d16 0x238403740798932 0x22b43b5406f898e) (w 0x894037880a810b 0x1be090801b10da 0x21b43ea8a250fad 0x1bc01740a78242)) (q (w 0x2ba45248914805f 0x6ba037c68b06a2 0x1bc0a281d911c2 0x131c347895901fe) (w 0x175a037c3510642 0x1bc11240b9803e 0x160008005005e 0x202a017c56702e1)))) (q (q (q (w 0x178c3004005800a 0x11c41cb88d505ae 0x196c2e586710ce6 0x1f459a406f8c6e) (w 0x16349800481fb 0x40e037802f04f1 0x1fec3fa81eb00f5 0x643cf407b82ca)) (q (w 0x44e0c887e6821b 0x256208ec9270f2d 0xbe4043412f8002 0x44c3f5408781c6) (w 0x59403d810d010e 0x32e07680ca8227 0x1e5c3fa87e50392 0xa143cc413d8ff6))) (q (q (w 0x1e6209fc31d017e 0x21e0718285010e 0xa409e813f11d5 0x6c09780e30226) (w 0x4be04a8035000a 0x14cc3ca80ed0afd 0x44c09e8029010e 0xd4097895901c6)) (q (w 0x25400280010036 0x722014c00100be 0x2154405882303e2 0x1401482250036) (w 0x21a43e440298fda 0x1e7c3fd80ed05f2 0x192407e403581c6 0x18c07687c30f52)))))) (q (q (q (q (q (w 0x23ac05a895901c6 0x18c05f87a080c7 0x2543fe82f910d2 0x44ac80e311d6) (w 0xd601a895880c7 0x1e9a043c56304e5 0x136207ec7d101da 0x3b43d44113816a)) (q (w 0x21a419d807d0f1e 0x2543fe864905f2 0x1e3a03ec95901c6 0x3443d4412f81a2) (w 0xce4116812f01da 0x1ff432482f910d2 0x2564071809500fa 0x28a43ff407d8a66))) (q (q (w 0x4b446a8017058a 0x6fc33a856309b6 0x1f0c2988527017e 0x3b432d8b710c6e) (w 0xe429087971006 0x346263863b09c6 0x214434886101f9 0x38c03e80d105f2)) (q (w 0x148401a809512b2 0xa4002800100c6 0x25640768576806b 0x1400080350f2a) (w 0xb343fe40358052 0x402f80350fda 0x18e2818852806b 0x25c400983a9062d)))) (q (q (q (w 0x4e31b834f05f2 0x209c174806f005d 0x136405a86910f92 0x38c00987fb01fe) (w 0x1f6c414834f12b2 0xa0a009c01b098e 0x1ff417c89711216 0x44c00d88a501c6)) (q (w 0x6a2017c959098e 0x158c0ed82970752 0x158c139807d869e 0x1f741a7882f0f96) (w 0xbc07f84d9016a 0x131c009895901c6 0xd434683e50036 0x1fb400080050052))) (q (q (w 0x12e42e186028027 0x89414887fc805f 0x2294014868d105e 0x2a92068c01b006a) (w 0x138a07ec80312aa 0xaa4025812f8822 0x3c030822904a2 0x18dc42b831311aa)) (q (w 0x34406780d701fa 0x2294112895901c6 0x148400d863b098e 0xa401a868d0026) (w 0x9e40d4404b8002 0x1efc430856303b6 0x21c3e540cf8fc6 0x104c2228052810f))))) (q (q (q (q (w 0x1ea43e385310a4e 0x131c046808700fa 0x1f632d88c1069e 0x222043c5210205) (w 0x3463d487c70a4e 0x196c46081cb010e 0x2b4422340878806 0x6a207ec0730a06)) (q (w 0x3f4068856303b6 0x2d426d8403010e 0x218433888c100fa 0x33c417865b0c6e) (w 0x3e408084e30822 0x12c4ac80e301fe 0x6c31d84c71046 0xa401a868d07ca))) (q (q (w 0x4c2908001000a 0x104c04480528027 0x1fb2014c527098e 0x1441140138026) (w 0x7c2928abc806b 0x25ec26c84db09c6 0x175a025c88d061a 0xc3a029c01f0112)) (q (w 0x6203ec4db0172 0x1eba00cc0c3018e 0x269444c407b80f6 0x21e07680e310de) (w 0xc34187801f1579 0x21c03d40b98c76 0x1f0c4d28b6a80f7 0x202a067c7f50f5e)))) (q (q (q (w 0x1fda067c0cf068a 0x1ec0678805068a 0x3a404480b905d6 0x25ec292810d01da) (w 0x136429080050036 0x44ac80e309b6 0xd404a8019098e 0x7740c7407b8026)) (q (w 0x158c3e287c30f52 0x137c08680ed0126 0x32c09140b981c6 0x1f2065c7970fea) (w 0x3a4043802905d6 0x21e26384d90072 0x196c12383a3009d 0x21404387990f4e))) (q (q (w 0x38c00c84df0196 0x1f141a287c2810f 0x21b407680930ac6 0x148403d80b9010e) (w 0x6c26384df09b2 0x44ac80e3000a 0x4c01a80950032 0x431d84c709c6)) (q (w 0x54c25983fc8033 0xa426c407b926e 0x1ec3c7831d00fa 0x138c2b181a50646) (w 0x3e43c8813b1606 0x1e644ac80e301fe 0x6402682ed032a 0x14000863b098e)))))))) (q (q (q (q (w 0x25401a80130606 0x3b434683ce8033 0x1400c87a112b2 0xc8c04d40198002) (w 0x17c00c40298a82 0x48455c40198002 0x17e00c8013018e 0x9ac13f853f0301)) (q (w 0x24dc0a9815507fa 0xc8c0d28683093e 0x1eac2b183d7113a 0x392043c7d70f7e) (w 0x194c30b4093821e 0x2dbc26b8089161e 0x21c16f80930826 0x1a7407180ff09c6))) (q (q (w 0x17c176819512b2 0x400d863b098e 0x43c06480bb016a 0xd400c8013018e) (w 0x41c03f88c480bf 0x183c584808480ff 0x157c2ab845f00fe 0x2d1c49a87b10132)) (q (w 0x21ac04b836107e2 0x1fe0878121014e 0x158c49a82c50135 0x2a43e28811101a) (w 0x24c20b80d9021e 0x3fc04384e305be 0x17c03f895901c6 0x131c05a80c7021e)))) (q (q (q (w 0x14000801b0c76 0x17e00c80350026 0xffa03fc10f0215 0x1ec2043c3d105ba) (w 0x10c042808700fe 0x21ac08780970122 0x4263897b0036 0x10e00c80350026)) (q (w 0x131c02182ed0095 0x4c00280010c76 0x285c3f1404380be 0x12e43587d70faa) (w 0x250203fc53d0579 0x202a048c50315e6 0x25640718085010e 0x21ac02582fd0246))) (q (q (w 0x9d40bf404b8036 0x223418684db003e 0xbb40ca895901f2 0x131c02f80430096) (w 0xd400980010036 0x6143dd40438032 0x1ecc20b86910f72 0x79445387af011a)) (w 0x4b8822 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980100183),(2,6980116567),(3,220453289377796),(9,6980034612),(12,10201399383),(13,6980034601),(16,7674638256168252850309),(17,846777897163235461),(19,7969880750134456926341),(20,626465670146830774079166005396),(21,8560262138234951344264),(23,8892402623947866505385),(24,869295894494970013),(25,4353823444801282973703),(26,15033237591),(31,999917878961578119),(32,37056632180424777868648959363538632844),(33,6980034624),(35,9076798002144061571207),(37,2509063892468550653091605445664629448281227292),(38,51682885427225),(39,5071132297587339349684990210482328),(41,1825632290681085044850166497165318),(45,557138911662767026659052142622),(49,68009493773190275196436616),(51,7969916788280344584325),(55,1139543210634682537),(56,62871559003799853940744334),(60,1126035161672704199),(61,477902285560816614956411887771),(62,24785635871964781640564742),(63,9335128988616668979418),(65,1572989),(66,828762948294221974),(68,3320805786572240232466),(72,9335065932172960727193),(76,5132006769845051418638361860219033),(79,5111716920811812869804108410060830),(86,7969822190145161552008),(87,837758051981418645),(98,47832447000596),(109,85772108734599),(110,98966516727957),(112,9335137990867449979039),(115,531458844581371923),(137,9999974482),(139,623977094391637018935179141185),(142,819740904289386517),(143,963870386419851397),(146,8191111041638455492648),(151,896281203341713490),(154,9335052406529329537177),(166,7121289988698641997972),(171,9224371956933029240979),(177,4462669911486872350414054800638092),(182,42041338591526649277868644544503029781),(183,139102986444852),(186,8892344059559182409885),(187,132506252337342),(191,1623493642813708484612),(196,896281202871910422),(200,1013416031312748701),(201,725163659088871452),(202,391858251249393671),(203,76472859994754359898742944),(209,68010268423848631332905102),(221,132506050814124),(226,9334921797192333467796),(228,869295895300350112),(229,8892344063958235553945),(243,10470227989),(256,8892330548759494910109),(261,9334921797191528079513),(264,869298094524932256),(266,12080840725),(269,106115288473652),(271,2089231806845254059076751080964100),(274,11275141207),(285,35667370430758767548620841),(289,9335065917328412975257),(291,1139516820946231456),(304,137453853221047),(305,37479061866046405432672284),(311,9334921797192467685536),(322,106115154485398),(329,139103120662711),(330,76472749309785218502516894),(334,1112492474403037332),(335,819738698689454101),(343,10200981525),(345,19607857378574612615203997396513112068),(347,131957436235919),(352,139103119605814),(356,10469416981),(363,132503634845865),(364,106115355779217),(367,68009493705636830541693076),(368,120411020517574),(388,8892344063958369771673),(394,846777897163456660),(398,98966516727829),(399,9334921797192333394068),(403,34088551759894),(409,855785096552431766),(417,1013416031178530973),(428,9335065921169186537502),(435,531472588946726931),(442,26297162090371741957390355),(443,137455128600766),(448,8301904131263621701780),(460,139100905914525),(471,1135011022027219100),(480,14899724399),(485,12953575596),(486,106115691372716),(529,968384434159108228),(532,8523395679932774531204),(533,122608969900183),(550,8560262142083443769477),(567,15435898921),(570,8302007725051375820960),(571,8744801644813093511366),(585,14027448510),(598,8302034751047723122833),(599,123709689569481),(601,106115355779241),(626,51682885550102),(629,139104060407996),(631,9335160519309470924981),(634,999917878962077846),(671,1013431426824650909),(673,1139543210634739869),(686,8302007728900270194847),(721,1076488417469587590),(725,1071984270166769830),(731,1080956276592681000),(738,128108541313065),(751,9076883578782177681577),(773,6715326459403781218327),(775,9335115471767653818518),(794,76473634987712128990462130),(827,32989040255001),(828,972895731106570438),(833,15973728446),(844,53331817111572),(846,218254266122244),(847,869298094524981415),(849,222652312633348),(852,75566866777478066511241399),(867,139104060145843),(869,3186971),(892,222105241501740),(900,139102650900639),(919,217709342736460),(922,27112816739),(940,13422633001),(945,391848905400533023),(947,9335178535360402260172),(948,32989040254996),(953,1085497268071956649),(958,756683907134595081),(1054,64877494984726),(1055,29139205824534),(1058,1071984270166614182),(1059,391843406298685460),(1060,15973728467),(1061,123710025089228),(1062,531458844581601302),(1064,1013428677844287638),(1071,139102986444981),(1078,833201119059836952),(1082,139104597409980),(1083,1013428127148458119),(1085,837769048171552933),(1087,8523251547150365376678),(1088,6825997952931338715164),(1091,8523409192380991725769),(1094,30240126828564),(1098,1139548159443738805),(1103,9334876759545986883717),(1108,105015844151461),(1109,9334881264245931221140),(1110,12819292332),(1114,5839028244),(1115,1139534415481462938),(1116,9335065933273479381197),(1118,37387422310420),(1120,1139548159779184797),(1121,9335137996364538290345),(1122,100615582834820),(1123,9334921797191997825177),(1125,45633759518740),(1126,139104731644126),(1127,900803498021822473),(1129,5839044630),(1130,139100905971886),(1132,531458844581601318),(1134,100617327853740),(1136,53331817308189),(1137,8892199939423438373021),(1139,869299193499615293),(1140,72846562326915467196104877),(1142,1085498367650955437),(1143,9298244511517264969932),(1144,16845750444),(1146,98966515687445),(1147,50581091942420),(1148,9298244511517264707756),(1150,1040433780048076967),(1151,35667370430758767011749926),(1152,106115557138606),(1153,900805692213108757),(1154,29140413874201),(1155,134706147893431),(1156,4827785482278566801817606686490711),(1159,9224227824150620070042),(1161,139104731644094),(1163,32988906012701),(1165,68009493773195773224362132),(1167,1085498367650930864),(1169,4058752127208035762198),(1170,869295895300276369),(1172,16107765865),(1173,68724979900436),(1176,7121303501147932459156),(1177,1126023616330735799),(1179,106115557081245),(1181,8301904129064263073949),(1183,1085473625417883808),(1185,8892344072205848141984),(1186,8302021240249377882269),(1187,6936804533563037032601),(1189,9261364506677715837076),(1190,72544293852409128283472032),(1193,869295895434641574),(1195,126457259827241),(1196,6308945942),(1198,9335065929974206136480),(1199,1013428677844189334),(1202,16106987561),(1203,6752269527285920596103),(1204,8855256897381701705751),(1205,9076874545743393079471),(1207,132506654875825),(1209,1108018015457779889),(1210,68725315444756),(1211,139104194322604),(1212,139101174472878),(1213,68724980097053),(1217,1108018014384013484),(1218,16846012620),(1219,16913399873),(1220,131954817966121),(1223,9335151500565008466092),(1224,131957301944485),(1225,139104731513022),(1226,137455463161951),(1231,139102650876063),(1232,139102650900510),(1233,139103120842942),(1234,106115690315806),(1236,247715573772001300),(1237,3837386691973973729321),(1238,9335178535360200810684),(1242,4353710854812276613145),(1244,1139543212782264511),(1251,118209782145156),(1257,1085495069048963248),(1258,132506655113406),(1259,1085494518957662409),(1266,4353679326865300643865),(1267,1139545961830031567),(1268,139104395632813),(1270,74357830281905344559374511),(1274,1108018014384038060),(1276,132504104681649),(1277,1139543209829458101),(1278,9261364504478491115668),(1279,9076798001593969074199),(1280,70125667467949770584162437),(1281,9224480054319941140686),(1282,9335133491666339160270),(1283,65289669023569476798447748),(1284,1126035162947633327),(1286,68724979900441),(1287,73751411787513494880100505),(1290,1004367593928802374),(1294,1085495067438293168),(1295,51682885427231),(1296,2804229396311381688324),(1297,74356059178275094828253334),(1301,609136019573626447386241253544),(1305,1035925232349929606),(1306,8892393620598513279152),(1307,8892344075504382976160),(1308,391858252256043033),(1309,34088551882774),(1310,132506050871471),(1312,8892344075504718635209),(1313,8892344075504718184593),(1314,137455128600798),(1317,139103321890973),(1318,1139545961829621919),(1320,4353710854812477939737),(1322,8302034753246813757597),(1323,8302034753247350628505),(1325,8892402629995650343087),(1329,9076798003793396162695),(1330,70124486732196270763475077),(1331,4990042282019735149658621567631494),(1334,9076798003793396162710),(1335,1139534415212847287),(1337,70126220762173494038659208),(1339,8523224525002509721750),(1342,68009493773195773224362134),(1345,1071984270166999238),(1349,123709219651743),(1350,30830486416546749686530052),(1351,9335178535359059845294),(1353,230277703491317079604182835206),(1357,184665178586120209),(1361,139104396042430),(1364,139103724880062),(1365,9076653871010986516646),(1369,9335160519309470974141),(1371,8560262138234817019975),(1376,1139543210634780829),(1378,1139543211641315501),(1379,139103322218702),(1386,999919528229519510),(1394,65289927187903518518485139),(1398,1013428127752831126),(1399,8892344075503711551645),(1405,9297992271997732044824),(1407,9335137999664684048585),(1408,35667370430758766541848598),(1410,8560118009301034123397),(1411,8781690621112601616550),(1412,8744747577974843482260),(1413,71939646596761015184359593),(1414,65289410719601851297374341),(1416,391848903789715476),(1419,35737685082141),(1420,16913006705),(1421,27203708962205362278154244),(1423,391847256133115929),(1424,4353895506245625225257),(1425,139094663807006),(1426,139625333820366856),(1428,137454927274174),(1430,609136020754362200886062203080),(1432,1035941177416278183),(1433,143617668984422448746939432964),(1439,132506252427473),(1443,139103321907359),(1449,1085467024320888886),(1452,37480242601799905253621788),(1465,824256599887757462),(1466,139103052759068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969566 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e2a08b090c1d 0x1ee2043c1171035 0x3c20b830114ee 0x1a4043805f0f66) (w 0xd244b380850272 0x1f7402582df0ffa 0x2d434680e30036 0x158c014404b818e)) (q (w 0x1f8c3df87ab0053 0x20bc01487ca810f 0x64c05a80e30d1a 0x18ec271804b01fe) (w 0x10c4ac8035098e 0x1400980c70002 0x1a443dd40298032 0x158c20b87b9148a))) (q (q (w 0x1ef43d487b30cb6 0x64c04382df0052 0x2d4063804b01fe 0x138c34680e30036) (w 0x44ac84c70c76 0x4c01a80190086 0x7943db4029800a 0xbc402983108097)) (q (w 0x12c58b837f0a4e 0x131c26d84d90072 0x27c2b187d08097 0xd2402d40539006) (w 0x161c4ae81410aae 0x14c1ac80730a06 0x38c0908a9306e2 0x29f440d40538a42)))) (q (q (q (w 0x58a02dc12115f6 0xeb41468557019a 0xf64307809900be 0x3dc03e82eb066e) (w 0x192426d80530306 0x2443fb8349010a 0x131c26c852100b6 0x16c04887b301c6)) (q (w 0x131c26c852101c6 0xd2453b882a80a7 0x1cd430b82eb0ffa 0x20bc59180f70d46) (w 0x104c2038b590a22 0xe40718053082e 0x131c26d84d908ce 0xd2453b881680a7))) (q (q (w 0x24439787f70836 0x22400f805b0d3a 0x149c17582f10622 0x8940298b1706fe) (w 0xe4071801b0096 0x256431d84e30d1a 0x1401a80190002 0x136c26c84670a42)) (q (w 0x4c02184c70052 0x7c1be817e800b 0x3e4446830d0033 0xa426d800505da) (w 0x10c4ac84e30072 0x6c31d84c70026 0x2fc4ba40018002 0x4e17c8a76800b))))) (q (q (q (q (w 0x1e5200dc4070871 0x252c44a401f82da 0x2c6a014c637073e 0x22ac3db4035880e) (w 0x1cc0314043905e 0x2c1410782528097 0x16e4fc83fc80a7 0x17e3d480bf0f21)) (q (w 0x65a031c3ab128d 0x1094015408783e2 0x1bc207402b8b82 0xec546406f8396) (w 0xc5417d887a8077 0xad41cc40898632 0x9e08f8026811b 0x11e4048c51b0a89))) (q (q (w 0x2562f188f88127 0xea028c0510251 0x13a441e832d090e 0x11d40e54097898e) (w 0x181204cc4b90612 0x1ec0d3409b8962 0x27e176876280f7 0x842018c1eb0061)) (q (w 0xffa053c1e3126e 0x78c05383d505aa 0x52c36586d8814f 0xdf41b981ff0a46) (w 0x136400180f90156 0xbb403e830d061e 0x2412001c4c711c2 0x66061830d0032)))) (q (q (q (w 0x98a054c3b111cd 0x196c02740ab84ea 0x1ea027c34504de 0x8041fe82b705aa) (w 0x191434181d3074a 0x25ca03dc3d71326 0x1a7c51540b98bee 0xa041e540cb866a)) (q (w 0x78c463887507f6 0x103c22440cd874a 0xfec0d58846819f 0xc3458f83710762) (w 0xc7a068c0c305da 0x17fa06cc1e301aa 0x25bc2ee8aa31372 0x3de3ac87d881cb))) (q (q (w 0x1f7207ec3a50f6d 0x26243ec410192ca 0x41e25982588207 0x404072c5af01c9) (w 0x131c47087b68217 0x29c12381f11046 0x90c413410d86a2 0x179c2d4410f86a2)) (q (w 0x436086810a822f 0x1ee40f888e11049 0x1f7c1a880a7048e 0x131c3d0810d08de) (w 0x11bc3ef40a78002 0x24c43a410d8216 0x21c06c885f026a 0x21e1a887ed0c6e)))))) (q (q (q (q (q (w 0x23f43f4807304b1 0xe8c1c9839f0966 0x4341a8882b010e 0x42d780a70f42) (w 0x20ac0728928810f 0x21e0008087085e 0x1f4186816906e9 0xbb426380c709b2)) (q (w 0x1cc47e81068127 0x7e444640a786a2 0x1fb43fe825b018e 0x1edc4fd83d100e6) (w 0xb9446383f9102a 0x1e843ee882d06a2 0x16d42d880010b5e 0x1e3a06cc0870002))) (q (q (w 0xbc41140e59102 0xbe03981070562 0x245a08fc3510fb9 0xdc443680e505da) (w 0x42da80d9074a 0x131c47040e5810e 0xbc12188128247 0x16bc4fc87dd0246)) (q (w 0x2562017c0010b6a 0x1f3c113854d12d2 0x1cc105810f020e 0x25e401788190fc2) (w 0x16c42da85af0726 0x3943d080fd0002 0xe7c3f6808701b2 0x16cc000402f81b2)))) (q (q (q (w 0x11ba017c087005e 0x21e00082390216 0x20f206cc1ab07f9 0x137c02787fd01e6) (w 0x3963ee863b0242 0x392027c04f0ff9 0x30c00f40e5810e 0xd54068401f8242)) (q (w 0x19943e981250526 0x3942a380870242 0x1a643db40d1805e 0x1f2c03d88f501fb) (w 0x3942a384c70a9a 0x31203dc02f01a2 0x3942a3807b003e 0x137c027802f09be))) (q (q (w 0x7e068802f0242 0x217c0e285210225 0x7c26387dd0696 0x89c029401f810e) (w 0x1fb2027c7fd068a 0x14e1b8839f0cee 0x16c44bb85e30fc1 0x13a03dc10d0faa)) (q (w 0x25e4029807b0966 0xe8c04380010b5e 0xbc00f839f0726 0x20b42d8882a803f) (w 0x7e00f880a805f 0x191413588fd022d 0xae032802a809f 0xe641d685e312ed))))) (q (q (q (q (w 0x19c4239876680a7 0x1ee27e888680cb 0x4a043c56515a9 0x190c1b340138682) (w 0x39632689ec81a3 0x2c82070c56b01c1 0x190411d41078c82 0x4361a581c88217)) (q (w 0x238a087c34b032d 0x140c04c411383d6 0x29e2e080a68133 0xca08bc2f90529) (w 0x190c04b40338c86 0x48e02c812c812f 0x21d2092c94d0ce5 0x9c0e54135935a))) (q (q (w 0xbec027402780de 0x18c50782030c66 0x9a031c6370756 0x240c3cd4027869e) (w 0x4e60ea858880df 0x3cc51c803b064d 0xee06884c70182 0x3463d180bf0f71)) (q (w 0x1f72044c8d50111 0x16ec3ee413b88de 0x4fe3ac87dc827b 0x40e4c485b70205) (w 0x4be2a3812f1505 0x212a0a2c693003d 0x2bfc0a2882313ce 0x196c2ee8a450c8a)))) (q (q (q (w 0x4f407b813b0b5e 0x3de00081010002 0x4f616b88e9009d 0x196c2ee812f1489) (w 0x18ec00085af098e 0x9ac2e68772825f 0x2a8c52683db05ae 0x516097862501ee)) (q (w 0x10cc00e84811519 0x136426b856f014a 0x177c54785210a36 0x139c27184110072) (w 0x5145518a450a8e 0x4bc312862b0c3a 0x3dc00084c709be 0x2a3a00ec63b0b26))) (q (q (w 0x2a0c2ef861d158e 0x279c2a384e30822 0x2a8c2ee8a450c8a 0x18ec263801d0cb6) (w 0x7607b80010b5e 0x212052c6931045 0x29400f40858692 0x2dd409c87b6825f)) (q (w 0x65440a80930972 0x158c4158b230b66 0x4bc2b884c70306 0x24e000801d0fda) (w 0x38c07680850f41 0x22b44c1854709ce 0x16cc40a84b91186 0xc84324882b1646))))))) (q (q (q (q (q (q (w 0x3dc2d7863b098e 0x1ff2042c5710002 0x24c04287cb013e 0x4bc00f801d0fda) (w 0x24e0ed8098810b 0x4ac2a580331519 0x71c02680f31472 0xce26380b70182)) (q (w 0x2d4a044c6370111 0x4bc2b880850cca 0x23544c7409f8642 0x16cc41540b78c6e) (w 0x6fc42340ed902a 0x21432d88c10f6e 0x27c3fe801f025e 0x292c3db41398f42))) (q (q (w 0x2143d08139017e 0x24c0134139825e 0x7407640278a06 0x137c04f8139004e) (w 0x4bc04280f70002 0x3a400b8a20803b 0x119c093812d01e2 0x10bc26384db09b2)) (q (w 0x9e0e380011252 0x1fb4021c3410085 0x2d406180bf0ffa 0x19942c980270066) (w 0x24a421780f7003e 0x9e00e80010f42 0xbc0138b111645 0x7400087a10642)))) (q (q (q (w 0x187433a4027803e 0x3143fe40338c56 0x9e3d08027010b 0x2fc05a86650085) (w 0x10e3d080c30fda 0x121c01d83b11551 0x1ff40268a390a8e 0x131c3d080270086)) (q (w 0x164c494842f01ee 0x9e000801d005e 0x22b418782eb10fd 0x96413d81f90fda) (w 0x24a403985af14e6 0xd2400e802f045e 0xee07b8001004e 0xec009889f1189))) (q (q (w 0x400e802f01ee 0x6540014013804e 0xe17684c70ec6 0x1f422580f90311) (w 0x131c45a81950806 0x10bc00085af0c76 0xc411850305da 0x1cc21782390fda)) (q (w 0x1ff401380f71252 0x7c000801d0026 0x131c03180fc8007 0xd3c00e802f0b5e) (w 0x407b80270006 0x3fc02587ca8077 0x2ada021c92901c6 0x16bc45a88d30806))))) (q (q (q (q (w 0x208c28180430002 0x1ff4001834f0076 0x24a401380730026 0xe07b801d0002) (w 0x21fc31982ff009d 0x96413d822f115a 0x16bc117834904ae 0x44948073005e)) (q (w 0x64c07182de8027 0x15c42178763012e 0x4c3fe82ed025e 0x1fb406380bb0192) (w 0x164c49480f7003e 0x9c000801d005e 0x234a009c003016a 0x21fc3fe80a50086))) (q (q (w 0xaac5858b070822 0x8ac12b82591152 0xd3c044826504d2 0x1cc00180b50026) (w 0x7c494802f004e 0x7407b80010b5e 0x4e02e812c8007 0x9aa00ec0570ef5)) (q (w 0xbbc186401f854e 0xee0298542804f 0xcb2021c0f30c15 0xfe2025c2ed0432) (w 0x12a026c2e506a2 0xd2c1fc404b81e6 0xf2c559404f85ca 0xf8454740538746)))) (q (q (q (w 0x155c52240578cb6 0x1f605e876880c7 0x262044cac5016d 0x15c545409383e2) (w 0x12a4258845e80af 0x2661e3890e812f 0x13d204fc61f09e5 0x232c26c40a58a16)) (q (w 0xfe41b789f8816f 0x3161098b32817b 0x2c41b5817902b9 0x2bc01640e98332) (w 0x3c133828d050e 0x11c2e8843f0886 0x19d4275861909e6 0xb6058819901d2))) (q (q (w 0x14dc2c284b900c9 0xae413540658cba 0x29b427a864b1662 0x17ec2f9881d08ba) (w 0x6740cd80650986 0x116c22e815b0332 0x16142c381df0006 0x14dc33886750516)) (q (w 0x15c28f40658cba 0x15e29b865d00ca 0x147c0cc84f71039 0xc02b86190c3e) (w 0x15e29b85870cba 0x147c40e802d14d9 0x116c3b386190c3e 0x161425c865d0006)))))) (q (q (q (q (q (w 0x2072016c5370b0e 0x99c2e840658006 0x2c4074815d09d6 0x13d4006842c815f) (w 0x3c61b580e902ba 0x2cb207bc0470859 0x3c607886750c32 0x15c26788b7148a)) (q (w 0x161c0f784c303ca 0x14dc32e845d0b0a 0xc40e802d08b6 0x10b4072826a81f3) (w 0x29b427980470236 0x13ac30c85cd0bf2 0x5640bc80330cea 0x161c22e84cf116e))) (q (q (w 0x19740ab80570b0a 0x161c0fa80650a6e 0x12fc07c802d00ae 0x16a2072c5370b0a) (w 0x17e42f983f90662 0xcc27583c70bf6 0x2c4074811b02ba 0x3c43258a6d008e)) (q (w 0x197422e84cf116e 0x161c0f580570b0a 0xc072881d0a6e 0x2082019c02d01f2) (w 0x39600188070d22 0x3c432580af14d9 0x7a407284cf116e 0xb401984c303e6)))) (q (q (q (w 0x161432e845b08ba 0xb602b85370b0e 0xce09589ff0875 0x15e2e683a309d5) (w 0x1f62057c55704c1 0x396096877d119e 0x13ca074ca6f00c9 0x191c46640f18c62)) (q (w 0x15642c5849501f3 0x14f427f81f108be 0x156c2c340fd8a6e 0x3f627f81f101fa) (w 0xb207fc5590959 0x186404f412f8aaa 0x1f61c4807c813f 0x4e6323855b1325))) (q (q (w 0x13920a2c2ff13f1 0x162a0a3c923132a 0x156c07c414989fe 0x2ec06482b28297) (w 0x10b427d40bb85da 0x1a0c31685e10193 0x5220a7c6470d02 0x7842ae41498ab6)) (q (w 0x54e2dc800082a3 0x1984331813d1505 0x29142ee85bf0c56 0xa140228952827b) (w 0x288a0aac2f9067e 0x126c27a415791ba 0x173c04d41598932 0x56e15a826a8137))))) (q (q (q (q (w 0x56a0b1c19f0b15 0xda430286030516 0x31617980c482b7 0x10b20a2c14507f1) (w 0x19e20b2c2e114c6 0x59e24a84911092 0x3e20b4c55b1409 0x13ca07cc5e10ad2)) (q (w 0x27d2099c4fb0266 0x1984501416b8c8e 0x2a3c15a88cc82db 0x7a0b8c65b0d02) (w 0x46a00fc36904fa 0x156c279895f09a2 0x10ac19e41738c8e 0x16fc11788450b56))) (q (q (w 0x133c31a41798c9a 0x2c644c3880e82f7 0x3fe0f980fe82fb 0xb20bfc1e91485) (w 0x7c40a4402d8aae 0x2be33080ae8293 0x12a0b3c56902cd 0x7c0ad404b8c86)) (q (w 0x56e3208b00803f 0x37a072c12101c9 0x25ec3db40318062 0xc4069882f0fda) (w 0x1cc1a880ad0286 0x7c428184c70006 0x2018c0010202 0xac00740d38202)))) (q (q (q (w 0x1cc48d80ad005e 0xc41a68b0d01a6 0xae000850303e2 0x20bc1a18a0d0f6d) (w 0xac26380030f42 0xac04287a08063 0x1ce018802b042a 0x1eda042c1910639)) (q (w 0x21441789750322 0xc015803100e6 0x1e9c34487a48057 0x401581008063) (w 0x20ba015c00302fa 0x198403140738006 0x21629c8a5480c7 0x20ba056c8ad1555))) (q (q (w 0x24c3d08003000a 0x16000802b0276 0xbb433b80a90655 0x5d43fe87ed01e6) (w 0x143db81eb0322 0x18ec04982e50f42 0x20c000813b0056 0x1612002c003105e)) (q (w 0x11dc23c8411142a 0x140c2ee88ef0bfa 0x131c001863b0f42 0xac25c80010b5e) (w 0x25bc4e94083800a 0x23c415285a88127 0x2562054c6450c56 0x151c2b188ad0086)))))))) (q (q (q (q (q (q (q (w 0x274c0548a451652 0x12e400085af0bba 0x10e00280830056 0x1402185dd11d9) (w 0x42d7802b0972 0x18c59f88ec800b 0xae07685af0bba 0x3b42ee8179027d)) (q (w 0x1401581bb115a 0x287c3fe40438002 0x10c2a385630f96 0x3b409e813e8087) (w 0x24a400280010086 0x322002c0050002 0x10e327800d022a 0x2a619f83cd0669))) (q (q (w 0x326005800d00ed 0xcaa069c111001d 0x53206fc35d06b6 0x156c02340f381ae) (w 0x30409440478c8e 0x3dc04f405580aa 0x4060368a6481ef 0xd208ac61b13f9)) (q (w 0x137426c84c90996 0x4a62688850806b 0x3da09dc96b1455 0x1b450040f78c3e) (w 0x9ac47886a8827b 0x5362088aec827f 0x14601a80ef00a1 0x5b202cc0591649)))) (q (q (q (w 0xd3449f40ef88ba 0xe243b4416d8fda 0x24043f64175818e 0x12e42de809282f3) (w 0x5f61cf87ec8127 0x208a0c0c0051039 0x3120c1c82f0d16 0x159407740c585ea)) (q (w 0x61e1568236830b 0xcac06f82990155 0x159453640ab865a 0x23c41b740df8c8e) (w 0xc520c4c26b0796 0xe7c43a885f1322 0x63619f87ec8317 0x3a094c4fd0251))) (q (q (w 0x4a64e3812910ee 0x28d409e81010ba5 0x3a41a282e50b86 0x156c0dd40e98972) (w 0x32e0a280ca8203 0x4f62de84210899 0x24cc341862f0275 0x3a432783d10ab6)) (q (w 0x3a625c84fd027a 0x25144a1853f0b19 0x23d4093413b83d6 0x6ac42880e30f42) (w 0x156c4998a370c5a 0x3a419f83470276 0x26a074c4b909fa 0x3a40c0409b85c6))))) (q (q (q (q (w 0x20e041879c81d3 0x207a074c0e91059 0x4a40c04127800a 0x3ca074c81501d2) (w 0x25bc51940f38412 0x2ea027c3f9009e 0xbb41958329006e 0xcac06283268177)) (q (w 0x34e0698428818b 0x34e06981090851 0x56202ac0550189 0x5a40a5816702c6) (w 0x1e407b40c58ab6 0x3ba03cc61b013e 0x8403b409f8c8e 0x296c33f40218142))) (q (q (w 0x3543f640778bc6 0x11742b2816481ab 0x4a60b3814881df 0x1fb209dc2030fd9) (w 0xc643f6413d8636 0x5661c787ec828b 0x1fb20b1c39b0fd9 0x35c3f64165862a)) (q (w 0x63e31b87ec81af 0x1fb20c8c34b0fd9 0xc0c1aa419385f2 0x65e181820c832b) (w 0x1fb2011c0230fd9 0xc0c1d7419991aa 0x6764f487ec8337 0x1fb2070c0e10fd9)))) (q (q (q (w 0x13bc3f6419f9262 0x6964fd87ec8343 0x3720d3cae50fd9 0xe043f640dd8606) (w 0x45e08b87ec8353 0x1fb20d7c3030639 0x43c3f6410d821a 0xa601487ec821f)) (q (w 0x1fb20d8c29d0fd9 0x5543f640898112 0x2a605487ec82ab 0x1fb208ac1150fd9) (w 0x13c3f640f381e6 0x62e0c587ec809f 0x24120dbc9250fd9 0x5c00a84db0c2a))) (q (q (w 0x5e27f80ee802b 0x1be20dfc3cb07f9 0x1b1408283bd077e 0x4a003c0070d46) (w 0xfc5034105835a 0x3142ad81730012 0x5a424c84a708b2 0x31609c814b09fa)) (q (w 0x28dc257807b013d 0x5fa03dc55b0b16 0x54204fc5570a72 0x26aa0a8c4fd0972) (w 0x5b20b4c3290c26 0x159433e416d83da 0x4f20b9c6470cc2 0x5a209ec6190c52)))))) (q (q (q (q (q (w 0x42a0b4c2190c82 0x5a60b483b10782 0x3ee10b80fb0659 0x156c0a4847114ad) (w 0x70616d83f882ff 0x1361a3804d0195 0x32e3d783891005 0x161207bc61901ed)) (q (w 0x30c05d41c3895e 0x236401b884c8177 0x4e404684ea806f 0x70a046c5410296) (w 0xb627e855b005a 0x4b44d4805d0fed 0x6f43c141c3835a 0x1fc06240e581ca))) (q (q (w 0x2aa016c02d0296 0x22344d4830d035a 0x117a03fc2ed01d6 0xb425c80f91172) (w 0x3f427e855b025e 0x192016c32100ca 0x109c27d40ab81fa 0x2ac3d040c58c96)) (q (w 0x1fc4d0806481fb 0x3f41f286650186 0x48c3bd407f8c7a 0x5ba07ec9a90f8e) (w 0x3f43d0412380fe 0x3ac02f41bd816a 0x233c3d0812b025a 0x1f740b3858b0356)))) (q (q (q (w 0x15642a080ab005a 0x14f4097845f01fe 0x1de2095c7090246 0x1bc05f80eb00b2) (w 0x6ac3d080fd00be 0x3fc384812b021e 0x48c2a0853d08be 0xb4055807f025e)) (q (w 0x160c0de802880b3 0x6440d581f303c2 0xb4055807f021e 0x5840d1402980b2) (w 0x28401080c9007a 0x861e4808b05b2 0x1e843db80bf00a1 0x1bc07287b280a3))) (q (q (w 0x148401080510f36 0x16042be85830a6e 0x2ac2a0848100b2 0x1362010c02d0052) (w 0x314068405183ce 0x38c10c8217006a 0x1854262832b0652 0x1eca028c48100a2)) (q (w 0x1e6c03787c70386 0xc841d8802100a2 0x15f42a085210fba 0xa4055863d00b2) (w 0x14dc22f8139005a 0x19403f816f0a7a 0xa60f680708043 0xb63fd80050ff1))))) (q (q (q (q (w 0x14622c845d0a89 0x1660c781a10315 0x1a0202fc097088d 0x45409e855b033e) (w 0x7c427f8143004a 0x207410d80d71046 0x7c40d3800e804b 0x512032c4ff0436)) (q (w 0x208a037c18f02fa 0x9640e802500ca 0x5f40b7847910e9 0x156c01f4065831e) (w 0x208c0f884ff0282 0x207410d80250222 0x3ca01fc68b004b 0x4dc069407182c6))) (q (q (w 0xf2c02c812500e2 0x117c04881851346 0x196c03280cd00a2 0x5f432381a102de) (w 0x86c01f882f031e 0x960128571103a 0xfe2b5856502bd 0x1bc028c1a90305)) (q (w 0x6840c140598436 0x1be0d4821b0362 0x1884037818b00a1 0x92028c21b00b2) (w 0x2544944005800a 0x5f401280010b5e 0xfd40bc805102c6 0x130202cc051021a)))) (q (q (q (w 0x178c48f86030926 0x16bc081816d13f2 0x16400083cb02f2 0x1440ac8163004a) (w 0xbc0004005800a 0x5640b18025014e 0xbc0a987dc805f 0x5e2017c025105a)) (q (w 0x58c2d7817d012a 0x14017800113f2 0x60288159004a 0x1eda002c21902b5) (w 0x406a80b51256 0x60128073098e 0x1802012c0610fb9 0x1084078402f88e2))) (q (q (w 0xa3a028c64513ae 0x13fc094405985c6 0x1be32d813480c3 0x1e82038c5c30fb9) (w 0x191c07740738002 0x1ee27e807a80ff 0x702045c4ff02fd 0xf54504409187aa)) (q (w 0x2860c980a8812b 0x5a021c4d10085 0x18f401b40178c8e 0x29e31e88d8806f) (w 0x5203cc61900f1 0x8143ee40158182 0x2ae09d87dc8153 0x1f7205ac2e50fb9))))))) (q (q (q (q (q (q (w 0xd143ee40bf8b7e 0x3160c887dc8183 0x1f72034c0690fb9 0x9243ee40c9849e) (w 0x34e11387dc819b 0x1f72036c06d0fb9 0x94c3ee40d5845a 0x39612887dc81af)) (q (w 0x8ca077c2550fb9 0x8e411a40f18472 0x3f611c819681e7 0x13207fc2390329) (w 0x5400d404d87a2 0x16b407880be802b 0x29142ee862b0b4e 0x2fe06283f88037))) (q (q (w 0x35606a81190665 0x9a078c47109d5 0x1924056402786f2 0x113c2768448815b) (w 0x14e32380528207 0x3ee08380fb000d 0x64c0aa804f0669 0x3ca027c3d1031a)) (q (w 0xb8c0568157008a 0xfe404880b513f2 0x34c05040ad87a2 0x1da050c16302f2) (w 0x1bc338819908e2 0x1de0c7865b0b96 0x10b42858109010d 0x2b043db407f80fe)))) (q (q (q (w 0x1e4099850a81a7 0x191c1fc84010cf6 0x2740fb81be80f3 0x47c06680c900b2) (w 0x177403885a300f2 0x1e605a86010c0a 0xc144d480fb0009 0xe1447b87fd03fa)) (q (w 0x6cc4158639016e 0x28c06980c70f96 0x11bc48985d50a42 0xf2c55180f316e6) (w 0x3f402c81890162 0x1b1c275847b00ca 0x3c32d80950b96 0x13ac238847b00f2))) (q (q (w 0x13442e58ac100de 0x2540478053001e 0x202c38486470cb6 0x20fc3d1406581f2) (w 0x38c0d587fd000a 0x37407f80b30802 0x16404084bd0052 0xa617180fd08de)) (q (w 0x27606f8441010d 0x4240d7888d0ff9 0x20402c81f9013a 0xa40388605097a) (w 0x14ec28e86c700fe 0x69402b82e30b9a 0x29140b582610baa 0x117c2b281731346))))) (q (q (q (q (w 0x254029808f00ca 0x3c268880b0e12 0x3e07c86470cb6 0x2f41b7813100b5) (w 0x14c56086c7007e 0x202c2e589a30cb6 0x267c2b2811b08be 0x3e419583b11346)) (q (w 0x38c176863d0016 0xa6001881d0d26 0xfe038806d0205 0x1960dc80c31351) (w 0x1e203fc7cd0f46 0x13ac30f847108f6 0x172c0298ac110ea 0x1f14032879880f3))) (q (q (w 0x1f2c4f287a080cb 0x25404780790432 0x191c32d807f00ca 0x117c176863d01f2) (w 0x19607c85650ad6 0x5ac05a80a901dd 0x1b6405806d00e2 0x20aa03fc42d0149)) (q (w 0x1b4040c0a70432 0x268c1d8818700fe 0x202a032c0f900ca 0x117c30f806f00a6) (w 0x268c1d8808080db 0x21c03684fa80df 0x1b607c8647085a 0x29b422f80971401)))) (q (q (q (w 0x1a4036850100e2 0x1a607c864700de 0x19ec30080b91015 0x1754085882a80db) (w 0x11bc208806d1226 0x103401f805f089e 0x191c0358501012e 0x3e42b2845f0b96)) (q (w 0x7ec07a8006807f 0x42c00282410072 0x17f430285d50576 0x3c2003c1070432) (w 0x1f2c405800700a6 0x3b42e585c51056 0x2540478078800f 0xe607c86470cb6))) (q (q (w 0x117c01f80071016 0x48403485650ad6 0x4407c802900ca 0x1a4c001881d001e) (w 0xb02003c7fd1046 0x1712008c3210aca 0x7dc02084f100ce 0x27e402d833d0c0a)) (q (w 0x264079847108f6 0xe40af84eb0d8e 0x14c14983d1009a 0xec4058709012a) (w 0x1c008845f0b96 0x2c07c86470cb6 0x1a4c001881d001e 0x5ac08b40079046)))))) (q (q (q (q (q (w 0x1dc22f856502f6 0x1c070818f033a 0x207407c86470b22 0xbc27540078006) (w 0x172c405805312de 0x2e2ee817308be 0xc40e80f9000e 0x2a003c8230d26)) (q (w 0xb24446400b81f2 0x2f433d800f8582 0x3f43008605019a 0x62402c82e303f2) (w 0x1b1c0af847108f6 0x172c03b8ac109d6 0x196c04a870908b6 0x392008c0530c8e))) (q (q (w 0x21c007804903f2 0x1e840888025023e 0xb243db81b31352 0xb8c38487cb0582) (w 0x15c29d89a3034a 0xb02007c56502d6 0x694007882b020e 0x117c2b289a30762)) (q (w 0x2400680f90022 0xc40e80070016 0x1a4c40588230d26 0x208c345882f1046) (w 0x21c01e80ce800f 0x34004842308be 0x247a004c5f30be2 0x30406a400b8b8a)))) (q (q (q (w 0x66c048400d87a2 0x1c347882c801f 0x1a4441640079046 0x9610c88fe8023) (w 0x1e8426d80e70031 0x10442cd8611055e 0x28ec01b80e309f6 0x20ac31c87fd05da)) (q (w 0x660768003103a 0x100c22f8b3f08fd 0xdc414488b7117a 0x23427581af02ba) (w 0x2d1c1ec80430b9a 0x4e41d880190376 0x178c044861f0baa 0x5c407b84ff0296))) (q (q (w 0x290432d8a450c8e 0x1c07c855b158e 0x1ff200cc003103a 0x3b44158639004a) (w 0x7c45b8b3e8053 0x173404684eb02ba 0x6ec5a383d90086 0x290400c85c50052)) (q (w 0xec452285d5158e 0x156c32d814b01f2 0xc40e80070272 0x8416040118022) (w 0x2074008855b1016 0x20bc001c0070006 0x66405868d0023 0x191c2ad804714cd))))) (q (q (q (q (w 0x860c08006803f 0xc41786891059 0x5a4071814c8053 0x19b401a4005800a) (w 0x6da017c0c30ed2 0xc018403583e6 0xe607580548063 0x1edc01dc1eb15dd)) (q (w 0x117c3d087fd00fa 0x18b4330801f09fe 0x642ad86470d02 0x1c01481770022) (w 0x117a00fc0070302 0x1e8400bc061002e 0x87a01ec0070032 0x8740138415002a))) (q (q (w 0x39c3e680bb005e 0xbb40538037136a 0x4401e87fd0c7a 0xac13683d70762) (w 0xa400c801f0796 0x1f2a008c4df000e 0x1ff431e82ed136a 0xec4008808b0f42)) (q (w 0x1c00c801f07ae 0x56528879a8023 0x18e400a808b002d 0x4440b87f70f8e) (w 0x7c1d883d70042 0x2da008c019000e 0x24ec06587af0a66 0xa7c0b5826505c6)))) (q (q (q (w 0x156c00c80031006 0x1a0200ac0ff000e 0x191c2ad8177130a 0x5d449d878e802f) (w 0xc00387a713f2 0x18b4002401f8032 0x1a0c2ea86470d02 0xec4002c0070ab6)) (q (w 0x28f40bc80be804f 0x39401180748057 0x24ec0b280db046e 0xf540558163006a) (w 0x2d400080070796 0x4400c80c50052 0x4401480b50056 0x8e003855b0032))) (q (q (w 0xca015c017000d 0x133c3c084a1036a 0x191c2ad809f010a 0x17842e28602805f) (w 0x4143d740338956 0x17422f802f023a 0xcc3cb87f7134a 0x255c01583cb05c6)) (q (w 0x8c00c80110002 0x2bb2017c0070052 0x10442ea80e31092 0x8640b48025064e) (w 0xe43e640258ab6 0x18f413680250f46 0xbc1d883cb07ae 0x4400080290056))))))))) (q (q (q (q (q (w 0x8c4ab80070032 0x6b44d283fc8057 0x4c17181630356 0x1fdc08e87af02d6) (w 0x8c00880010f2e 0xa42ad802b0076 0x4a017c0070032 0x3444fc817901b2)) (q (w 0x1433188170f46 0x156c0148a3d0d02 0x255c00c80010c8e 0x4143dc4005800e) (w 0x1f3440b87a301a2 0x141d883d7004a 0xac01d802f0c7a 0x1c2ad802312ae))) (q (q (w 0x6400880010052 0x602002c0070302 0xa400289d50ab6 0x1145764011800e) (w 0x2124322801b0b5a 0x156c522862b0bba 0x12d42e786008027 0x4c213845f0037)) (q (w 0xf2c1ea82e30042 0x1c03180190022 0x1601480050bba 0x198c0ab80e3028d) (w 0x27e417185b3082e 0xffc40e81270336 0x7c40a480ad0226 0x17ac0748003068e)))) (q (q (q (w 0x5dc22f84b50c92 0x6400280af07a2 0x1e82008c029000e 0x340a780e3107e) (w 0xa41e880110ab6 0x6ac00c8007000a 0xf4406083ff0302 0x3600c8007000a)) (q (w 0x4042e785c50c09 0xf440bb845f096a 0x140068181015e 0x3601480070032) (w 0x3417181010301 0x1c0148019000a 0x27e42f1800a801b 0x13c0ac80a102f2))) (q (q (w 0x5dc22f800d0c92 0x6400280af07a2 0x2422005c029000e 0x25bc00d813f0462) (w 0x18ac316862f103a 0xddc48385470ab6 0x117c00585dd13aa 0x141e880af02ee)) (q (w 0x160148019000e 0x1c002807b0301 0x49c025802c8017 0x8dc1f980d6801b) (w 0x26c1438009002e 0x28d4049855b02d6 0x2d430185e3143a 0x3a40c080710972))))) (q (q (q (q (w 0x1421780290bd6 0x2600380190016 0x1a240618a9b0f19 0x6ac001882d0062) (w 0x6400581f303e2 0x52008c0070012 0x3a4004800b03e2 0x10bc00380110bd6)) (q (w 0x7a009c019000a 0x10bc2f580e901fe 0x1c00c81f1000a 0x26a400e40158016) (w 0x4c00a80c3025a 0x6ac2ad816b04ce 0x3fc00781f303c2 0x1421785eb01d2))) (q (q (w 0x2c0f5800903e2 0x440018019000e 0x207400680828007 0x17ac04980e90006) (w 0x1421785710022 0x1c00c800b03e2 0x2a6c3c040038012 0x92005c797023a)) (q (w 0x16d431e8007004e 0x640018072801b 0x1f3406889a8801f 0x7cc0058151001a) (w 0x14403d81ab03d6 0x17ac07484fd0ab6 0x1c002842f0052 0x6400180010012)))) (q (w 0x38181001e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h50 h63 h64 h106 h114 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u60 := (R (R (R Z4145 u50 50) u114 114) u124 124)
  have u127 := (R (R (R Z4147 u50 50) u63 63) u114 114)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z908 u17 17) u50 50),(R Z1658 u128 128),(R Z2909 u128 128)⟩,⟨(R Z295 u69 69),(R u85 Z1106 85),Z1958,(R (R u127 Z3260 127) u128 128)⟩,⟨Z532,(R u121 Z1277 121),Z2258,Z3559⟩,⟨Z723,Z1513,Z2472,Z3902⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4129,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z959 u17 17),Z1799,(R u121 Z2934 121)⟩,⟨Z404,(R u21 Z1144 21),Z2011,Z3323⟩,⟨Z565,Z1341,Z2329,Z3642⟩,⟨Z757,Z1540,(R Z2619 u179 179),(R (R Z3932 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1011 u28 28) u148 148),Z1849,(R u57 Z3014 57)⟩,⟨(R u42 Z474 42),Z1189,Z2059,Z3418⟩,⟨Z616,Z1422,Z2371,Z3746⟩,⟨Z791,(R Z1575 u63 63),Z2683,Z3964⟩⟩,⟨⟨Z175,(R u21 Z1050 21),Z1905,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z511 u106 106),Z1222,Z2188,Z3495⟩,⟨(R Z669 u69 69),(R u21 Z1461 21),Z2417,Z3822⟩,⟨Z813,(R u127 Z1599 127),(R u127 Z2840 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u42 Z1730 42),(R u57 Z2921 57)⟩,⟨Z334,(R u85 Z1110 85),(R u37 Z1970 37),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z542,Z1305,(R (R Z2273 u106 106) u124 124),Z3602⟩,⟨Z735,Z1519,(R Z2485 u128 128),Z3911⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4139,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,Z1811,(R u121 Z2938 121)⟩,⟨(R u1 Z420 1),(R u85 Z1158 85),Z2043,Z3328⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1363 u28 28) u155 155),(R u42 Z2340 42),Z3651⟩,⟨Z775,Z1544,Z2642,Z3940⟩⟩,⟨⟨(R u65 Z130 65),Z1030,Z1867,(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u42 Z479 42),Z1195,(R u57 (R u42 Z2070 42) 57),Z3430⟩,⟨Z622,Z1428,Z2383,Z3754⟩,⟨Z798,Z1582,(R (R Z2778 u50 50) u53 53),Z3972⟩⟩,⟨⟨Z181,(R u85 Z1066 85),(R u37 Z1911 37),(R u64 Z3162 64)⟩,⟨Z516,Z1231,(R (R Z2194 u44 44) u171 171),Z3501⟩,⟨Z681,(R u85 Z1475 85),(R u127 Z2425 127),Z3865⟩,⟨Z818,Z1620,(R Z2855 u117 117),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,Z936,Z1765,(R u57 Z2926 57)⟩,⟨Z353,Z1129,(R u101 Z1985 101),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z547,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3609⟩,⟨Z742,Z1529,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3919⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4150,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,Z1819,(R u121 Z2942 121)⟩,⟨(R u65 Z443 65),(R u85 Z1168 85),Z2049,Z3372⟩,⟨Z597,Z1375,(R u42 Z2347 42),Z3666⟩,⟨Z780,Z1553,(R u60 Z2652 60),Z3946⟩⟩,⟨⟨Z150,Z1036,(R u37 Z1873 37),Z3105⟩,⟨Z491,Z1201,(R u121 Z2106 121),Z3449⟩,⟨Z645,Z1437,Z2400,Z3765⟩,⟨Z804,(R u127 Z1586 127),(R (R Z2802 u114 114) u117 117),Z3979⟩⟩,⟨⟨Z185,(R u21 Z1078 21),(R u101 Z1933 101),(R Z3205 u128 128)⟩,⟨Z521,(R u57 Z1245 57),Z2214,Z3517⟩,⟨Z690,Z1500,Z2435,Z3871⟩,⟨Z822,Z1634,Z2886,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4110,(R u1 Z42 1),(R u1 Z42 1)⟩,Z945,Z1774,(R u121 Z2930 121)⟩,⟨(R Z377 u136 136),(R u21 Z1140 21),(R u101 Z1996 101),Z3318⟩,⟨Z558,Z1337,(R u37 Z2296 37),Z3635⟩,⟨Z751,Z1536,Z2613,Z3925⟩⟩,⟨⟨(R u1 Z103 1),Z989,(R (R Z1842 u44 44) u164 164),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u42 Z466 42),Z1180,Z2054,Z3390⟩,⟨Z612,Z1391,Z2359,Z3690⟩,⟨Z784,Z1559,(R u60 Z2665 60),Z3954⟩⟩,⟨⟨Z159,Z1040,(R u101 Z1889 101),(R (R Z3129 u53 53) u63 63)⟩,⟨Z502,Z1216,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3488⟩,⟨Z654,(R Z1446 u124 124),Z2413,Z3774⟩,⟨Z809,(R u127 Z1592 127),(R (R Z2830 u53 53) u63 63),Z4022⟩⟩,⟨⟨Z247,(R u21 Z1083 21),(R u101 Z1939 101),(R Z3210 u128 128)⟩,⟨Z528,(R u121 Z1265 121),Z2221,Z3524⟩,⟨Z700,Z1507,(R u64 Z2451 64),Z3896⟩,⟨Z883,(R Z1654 u128 128),Z2897,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4063,(R u1 Z5 1),(R u1 Z5 1)⟩,Z920,Z1712,(R Z2910 u128 128)⟩,⟨(R Z323 u5 5),(R u85 Z1107 85),(R u37 Z1959 37),(R (R u127 Z3261 127) u128 128)⟩,⟨Z533,Z1288,Z2267,Z3560⟩,⟨Z724,Z1514,Z2474,Z3906⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4133 u50 50) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z960 u17 17),Z1800,(R u121 Z2935 121)⟩,⟨Z406,(R Z1154 u151 151),Z2029,Z3325⟩,⟨Z566,Z1353,(R u42 Z2330 42),Z3644⟩,⟨Z772,Z1541,Z2626,Z3933⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1013 u28 28) u148 148),Z1851,(R u57 Z3015 57)⟩,⟨(R u42 Z475 42),Z1190,Z2060,Z3425⟩,⟨Z617,Z1423,Z2375,Z3749⟩,⟨Z792,(R Z1577 u63 63),Z2692,Z3965⟩⟩,⟨⟨Z176,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1906 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z512,Z1223,(R (R Z2191 u44 44) u171 171),Z3496⟩,⟨(R Z670 u69 69),(R u21 Z1462 21),(R u127 Z2418 127),Z3823⟩,⟨Z815,Z1600,(R u127 Z2841 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4071 u50 50) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z932 u81 81) u114 114),(R (R Z1735 u33 33) u50 50),(R u57 Z2922 57)⟩,⟨Z335,(R u85 Z1111 85),(R u37 Z1971 37),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z543,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2275 u106 106) u124 124),Z3604⟩,⟨Z736,Z1520,(R Z2486 u128 128),Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4141 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R Z1813 u97 97),(R u121 Z2939 121)⟩,⟨(R Z429 u137 137),(R u85 Z1159 85),Z2045,Z3351⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1364 u28 28) u155 155),(R u42 Z2341 42),Z3661⟩,⟨Z777,Z1545,Z2645,Z3943⟩⟩,⟨⟨Z139,Z1032,Z1868,(R u121 Z3039 121)⟩,⟨Z480,Z1196,(R u57 (R u42 Z2074 42) 57),Z3441⟩,⟨(R Z642 u5 5),Z1431,Z2387,Z3755⟩,⟨Z800,(R u127 Z1583 127),Z2793,(R (R Z3973 u50 50) u114 114)⟩⟩,⟨⟨Z182,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1912 37),Z3168⟩,⟨Z518,Z1235,(R (R Z2195 u44 44) u171 171),Z3503⟩,⟨Z684,(R u85 Z1481 85),(R u127 Z2427 127),Z3866⟩,⟨Z819,(R u64 Z1621 64),Z2859,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4105,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,Z1770,(R u57 Z2927 57)⟩,⟨Z370,(R u21 Z1130 21),(R u101 Z1986 101),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z550,Z1331,(R u37 Z2287 37),Z3612⟩,⟨Z743,Z1530,Z2594,Z3922⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z983 u81 81),Z1821,(R u121 Z2943 121)⟩,⟨Z455,(R u85 Z1169 85),Z2050,Z3375⟩,⟨Z598,Z1388,(R u42 Z2348 42),Z3668⟩,⟨Z781,Z1554,(R u60 Z2655 60),Z3949⟩⟩,⟨⟨Z151,Z1037,(R u37 Z1875 37),(R u57 Z3111 57)⟩,⟨Z496,Z1206,(R u121 Z2109 121),Z3469⟩,⟨Z647,(R Z1442 u124 124),(R Z2406 u63 63),Z3767⟩,⟨Z806,Z1587,(R (R Z2804 u114 114) u117 117),Z4017⟩⟩,⟨⟨Z187,(R u21 Z1080 21),(R u101 Z1934 101),(R Z3206 u128 128)⟩,⟨Z522,(R u57 Z1248 57),Z2217,Z3519⟩,⟨(R Z692 u142 142),Z1501,Z2437,Z3872⟩,⟨Z823,Z1638,Z2888,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4112,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,Z1782,(R u121 Z2931 121)⟩,⟨(R Z379 u136 136),(R u21 Z1141 21),(R u101 Z1998 101),Z3319⟩,⟨Z559,Z1338,(R u101 Z2304 101),Z3637⟩,⟨Z752,Z1537,(R Z2615 u179 179),Z3928⟩⟩,⟨⟨(R u1 Z104 1),Z990,(R (R Z1843 u44 44) u164 164),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u42 Z469 42),Z1182,Z2055,Z3412⟩,⟨Z613,Z1392,Z2365,Z3742⟩,⟨Z786,Z1561,(R u60 Z2667 60),Z3957⟩⟩,⟨⟨Z160,Z1041,(R u101 Z1891 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z507 u106 106),Z1217,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3489⟩,⟨Z660,(R u21 Z1449 21),(R u127 Z2414 127),Z3813⟩,⟨Z810,(R u127 Z1595 127),(R (R Z2832 u53 53) u63 63),Z4025⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1103 85),(R u101 Z1940 101),(R u127 Z3257 127)⟩,⟨Z529,(R u121 Z1268 121),Z2222,Z3525⟩,⟨Z719,Z1510,(R (R Z2457 u44 44) u176 176),Z3897⟩,⟨Z894,(R Z1655 u128 128),Z2901,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4067,(R u1 Z9 1),(R u1 Z9 1)⟩,Z921,(R u42 Z1723 42),(R Z2911 u128 128)⟩,⟨(R Z326 u5 5),(R u85 Z1108 85),(R u37 Z1960 37),(R (R u127 Z3262 127) u128 128)⟩,⟨Z534,Z1293,(R (R Z2270 u106 106) u124 124),Z3598⟩,⟨Z731,Z1517,(R Z2482 u128 128),Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z962 u17 17),Z1801,(R u121 Z2936 121)⟩,⟨(R u1 Z408 1),(R u85 Z1156 85),Z2035,Z3326⟩,⟨Z567,Z1355,(R u42 Z2335 42),Z3645⟩,⟨Z773,Z1542,Z2627,Z3936⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1014 u28 28) u148 148),Z1865,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u42 Z477 42),Z1193,Z2064,Z3427⟩,⟨Z619,Z1425,(R Z2377 u106 106),Z3752⟩,⟨Z794,(R Z1579 u63 63),(R (R Z2697 u114 114) u124 124),Z3966⟩⟩,⟨⟨Z177,(R u85 Z1060 85),(R u37 Z1907 37),Z3158⟩,⟨Z513,Z1226,(R (R Z2192 u44 44) u171 171),Z3498⟩,⟨Z671,(R u21 Z1464 21),(R u127 Z2420 127),Z3825⟩,⟨Z816,Z1606,(R u127 Z2849 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z933 u81 81) u114 114),Z1751,(R u57 Z2923 57)⟩,⟨(R Z349 u69 69),(R u85 Z1112 85),(R u37 Z1972 37),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z544,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3606⟩,⟨Z740,Z1524,(R Z2487 u128 128),Z3916⟩⟩,⟨⟨⟨Z87,(R (R Z4144 u50 50) u114 114),Z87,Z87⟩,Z970,(R Z1814 u97 97),(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),(R u85 Z1166 85),Z2046,Z3352⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1365 u28 28) u155 155),(R u42 Z2342 42),Z3663⟩,⟨Z778,Z1546,Z2646,Z3944⟩⟩,⟨⟨Z141,Z1033,Z1869,(R u121 Z3040 121)⟩,⟨Z486,Z1199,(R u57 Z2080 57),Z3445⟩,⟨(R Z643 u5 5),Z1432,Z2389,Z3756⟩,⟨Z801,Z1584,Z2794,Z3974⟩⟩,⟨⟨Z183,Z1076,(R u37 Z1913 37),(R u64 Z3174 64)⟩,⟨Z519,(R u57 Z1239 57),Z2201,Z3505⟩,⟨Z687,(R u85 Z1487 85),(R u127 Z2428 127),Z3868⟩,⟨Z820,(R u64 Z1626 64),(R u64 Z2879 64),(R (R Z4042 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4106 u50 50) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,Z1771,(R u57 Z2928 57)⟩,⟨(R Z375 u136 136),(R u21 Z1131 21),(R u101 Z1987 101),(R u64 (R Z3288 u63 63) 64)⟩,⟨Z554,Z1335,(R u37 Z2290 37),Z3613⟩,⟨Z744,Z1532,Z2606,Z3923⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4163,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z985 u81 81),Z1822,(R u121 Z2945 121)⟩,⟨Z459,(R u85 Z1170 85),Z2051,Z3384⟩,⟨Z602,Z1389,Z2353,Z3670⟩,⟨Z782,Z1556,(R u60 Z2656 60),Z3952⟩⟩,⟨⟨Z155,Z1038,(R u37 Z1879 37),(R u57 Z3112 57)⟩,⟨Z497,Z1213,(R u42 Z2135 42),Z3470⟩,⟨Z648,(R Z1444 u124 124),Z2409,Z3769⟩,⟨Z807,(R u127 Z1588 127),Z2806,Z4018⟩⟩,⟨⟨Z189,(R u21 Z1081 21),(R u101 Z1936 101),(R Z3207 u128 128)⟩,⟨Z524,(R u57 Z1251 57),Z2218,Z3521⟩,⟨(R Z695 u142 142),Z1503,(R u64 Z2438 64),Z3892⟩,⟨Z824,Z1646,Z2889,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4125 u50 50) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,Z1785,(R u121 Z2932 121)⟩,⟨Z402,(R u21 Z1142 21),(R u101 Z1999 101),Z3321⟩,⟨Z560,Z1339,(R u101 Z2311 101),Z3639⟩,⟨Z753,Z1538,(R Z2616 u179 179),Z3930⟩⟩,⟨⟨(R u65 Z116 65),Z992,(R (R Z1844 u44 44) u164 164),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z471,Z1187,Z2056,Z3413⟩,⟨Z614,Z1393,Z2369,Z3743⟩,⟨Z788,Z1565,Z2679,Z3959⟩⟩,⟨⟨Z161,(R u21 Z1044 21),(R u101 Z1895 101),(R u121 Z3137 121)⟩,⟨(R Z508 u106 106),Z1219,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3491⟩,⟨(R Z665 u69 69),(R u21 Z1452 21),Z2415,Z3817⟩,⟨Z811,(R u127 Z1597 127),(R u127 Z2837 127),(R (R Z4026 u50 50) u114 114)⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1104 85),(R u101 Z1941 101),(R (R u127 Z3258 127) u128 128)⟩,⟨Z530,(R u121 Z1271 121),Z2254,Z3545⟩,⟨Z720,Z1511,Z2462,Z3900⟩,⟨Z897,(R Z1656 u128 128),(R Z2906 u128 128),(R (R Z4057 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4069,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z923,(R u42 Z1727 42),(R u57 Z2919 57)⟩,⟨Z331,(R u85 Z1109 85),(R u37 Z1969 37),(R u127 Z3263 127)⟩,⟨Z541,Z1296,(R (R Z2272 u106 106) u124 124),Z3601⟩,⟨Z734,Z1518,(R Z2484 u128 128),(R (R Z3910 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4137,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,Z1808,(R u121 Z2937 121)⟩,⟨(R u1 Z414 1),(R u85 Z1157 85),Z2042,Z3327⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1362 u28 28) u155 155),(R u42 Z2336 42),Z3647⟩,⟨Z774,Z1543,Z2641,Z3938⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1015 u28 28) u148 148),Z1866,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u42 Z478 42),Z1194,(R u57 (R u42 Z2067 42) 57),Z3428⟩,⟨Z621,Z1426,Z2382,Z3753⟩,⟨Z796,Z1580,(R (R Z2776 u50 50) u53 53),Z3969⟩⟩,⟨⟨Z180,(R u85 Z1062 85),(R u37 Z1910 37),(R u64 Z3161 64)⟩,⟨Z515,Z1228,(R (R Z2193 u44 44) u171 171),Z3500⟩,⟨Z678,(R u21 Z1467 21),(R u127 Z2424 127),Z3854⟩,⟨Z817,Z1609,(R u127 Z2850 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4075,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z934 u81 81) u114 114),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z2925 57)⟩,⟨(R Z352 u69 69),Z1128,(R u37 Z1973 37),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z546,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3608⟩,⟨Z741,Z1527,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3918⟩⟩,⟨⟨⟨Z88,(R (R Z4146 u50 50) u114 114),Z88,Z88⟩,Z971,Z1818,(R u121 Z2941 121)⟩,⟨(R u65 Z437 65),(R u85 Z1167 85),Z2048,Z3359⟩,⟨Z595,(R (R Z1366 u28 28) u155 155),(R u42 Z2346 42),Z3665⟩,⟨Z779,Z1551,Z2647,Z3945⟩⟩,⟨⟨Z149,Z1035,Z1870,(R u121 Z3041 121)⟩,⟨Z488,Z1200,(R u121 Z2102 121),Z3446⟩,⟨(R Z644 u5 5),Z1434,Z2395,Z3757⟩,⟨Z802,Z1585,Z2795,Z3977⟩⟩,⟨⟨Z184,(R u21 Z1077 21),(R u101 Z1932 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z520,(R u57 Z1242 57),Z2203,Z3506⟩,⟨Z689,Z1496,Z2430,Z3870⟩,⟨Z821,(R (R Z1627 u28 28) u160 160),(R Z2882 u184 184),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,Z1773,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z376 u136 136),(R u21 Z1132 21),(R u101 Z1995 101),Z3317⟩,⟨Z555,Z1336,(R u37 Z2291 37),Z3632⟩,⟨(R Z748 u143 143),Z1533,Z2610,Z3924⟩⟩,⟨⟨(R u1 Z102 1),(R Z988 u81 81),(R (R Z1839 u44 44) u164 164),(R u121 Z2979 121)⟩,⟨(R u42 Z463 42),(R u85 Z1171 85),Z2052,Z3385⟩,⟨Z604,Z1390,Z2358,Z3689⟩,⟨Z783,Z1558,(R u60 Z2664 60),(R (R Z3953 u50 50) u114 114)⟩⟩,⟨⟨Z158,Z1039,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3124 57)⟩,⟨Z499,Z1215,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3475⟩,⟨Z651,(R Z1445 u124 124),(R u127 Z2411 127),Z3773⟩,⟨Z808,(R u127 Z1589 127),(R (R Z2827 u53 53) u63 63),Z4019⟩⟩,⟨⟨Z191,(R u21 Z1082 21),(R u101 Z1937 101),(R Z3208 u128 128)⟩,⟨Z525,(R Z1256 u17 17),Z2219,Z3522⟩,⟨Z698,Z1506,Z2439,Z3895⟩,⟨Z825,Z1653,Z2892,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4126,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R Z1788 u33 33),(R u121 Z2933 121)⟩,⟨Z403,(R u21 Z1143 21),(R u101 Z2000 101),Z3322⟩,⟨Z564,Z1340,Z2325,Z3641⟩,⟨Z756,Z1539,(R Z2618 u179 179),Z3931⟩⟩,⟨⟨(R u65 Z118 65),Z1001,Z1845,(R u57 Z3013 57)⟩,⟨(R u42 Z472 42),Z1188,Z2057,Z3415⟩,⟨Z615,Z1421,Z2370,Z3745⟩,⟨Z789,Z1570,Z2680,Z3963⟩⟩,⟨⟨Z163,(R u21 Z1046 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3138 121)⟩,⟨(R Z510 u106 106),Z1221,Z2170,Z3493⟩,⟨(R Z666 u69 69),(R u21 Z1456 21),(R u127 Z2416 127),Z3820⟩,⟨Z812,(R u127 Z1598 127),Z2839,Z4027⟩⟩,⟨⟨Z291,(R u85 Z1105 85),Z1957,(R (R u127 Z3259 127) u128 128)⟩,⟨Z531,(R u121 Z1274 121),Z2256,Z3546⟩,⟨Z721,Z1512,Z2468,Z3901⟩,⟨(R (R Z906 u17 17) u50 50),(R Z1657 u128 128),(R Z2907 u128 128),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
