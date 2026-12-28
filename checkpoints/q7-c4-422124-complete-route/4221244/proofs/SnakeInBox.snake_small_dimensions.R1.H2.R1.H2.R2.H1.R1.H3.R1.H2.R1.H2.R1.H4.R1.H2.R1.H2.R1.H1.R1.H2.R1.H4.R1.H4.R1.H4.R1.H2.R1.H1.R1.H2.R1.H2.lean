import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s1882747 : Store4 := (node (node (node (node (node (lf 57349) (lf 7047274537) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 576529479968325692) (lf 106113677861009) (lf 106113677861009)) (node (lf 6778593349) (lf 138548666662936) (lf 6778593349) (lf 6778593349)) (lf 123709622509721)) (node (node (lf 1677893651) (lf 132506789159081) (lf 1677893651) (lf 1677893651)) (node (lf 7449600047) (lf 8657969249) (lf 7449600047) (lf 7449600047)) (node (lf 468414498119122952) (lf 131951999451166) (lf 468414498119122952) (lf 468414498119122952)) (lf 8389369933)) (node (node (lf 47830836371463) (lf 4722875450107926216784) (lf 47830836371463) (lf 47830836371463)) (node (lf 16510337207) (lf 3178773) (lf 16510337207) (lf 16510337207)) (node (lf 6376005711) (lf 131952670539816) (lf 6376005711) (lf 6376005711)) (lf 15101321375)) (node (node (lf 972865490711134344) (lf 16443547829) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 68723839311925) (lf 3318163) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698602707) (lf 123158187999296) (lf 14698602707) (lf 14698602707)) (lf 134155989721284))) (node (node (node (lf 4764803079) (lf 7047258185) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012546469894) (lf 9445872513900345000124) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1630279) (lf 100066027552796) (lf 1630279) (lf 1630279)) (lf 123159866687640)) (node (node (lf 3556974613) (lf 68727060930637) (lf 3556974613) (lf 3556974613)) (node (lf 132504104607889) (lf 17249050849) (lf 132504104607889) (lf 132504104607889)) (node (lf 7969930299079227113608) (lf 1490998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1826911)) (node (node (lf 118208171548823) (lf 1007699) (lf 118208171548823) (lf 118208171548823)) (node (lf 450613) (lf 3309863) (lf 450613) (lf 450613)) (node (lf 14027448519) (lf 123157382692916) (lf 14027448519) (lf 14027448519)) (lf 53332690051153)) (node (node (lf 53328528793629) (lf 7986798647) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 3219847) (lf 139101174472885) (lf 139101174472885)) (node (lf 5503483924) (lf 138551351017536) (lf 5503483924) (lf 5503483924)) (lf 4353927054535982596134))) (node (node (node (lf 92919001391241) (lf 132506789404901) (lf 92919001391241) (lf 92919001391241)) (node (lf 15570641032) (lf 1153058959534047422) (lf 15570641032) (lf 15570641032)) (node (lf 56630687883271) (lf 138548935098396) (lf 56630687883271) (lf 56630687883271)) (lf 8255168603)) (node (node (lf 99516339658901) (lf 139104127590605) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 3162371) (lf 134702859460757) (lf 134702859460757)) (node (lf 745551) (lf 1835104) (lf 745551) (lf 745551)) (lf 53332690001951)) (node (node (lf 18143619768341) (lf 2023669) (lf 18143619768341) (lf 18143619768341)) (node (lf 450585) (lf 3227973) (lf 450585) (lf 450585)) (node (lf 62128917192777) (lf 138550545711156) (lf 62128917192777) (lf 62128917192777)) (lf 9445746397716005191840)) (node (node (lf 53330676293661) (lf 16577781975) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 86871619387416) (lf 12953575583) (lf 12953575583)) (node (lf 531476438915366982) (lf 131956428636256) (lf 531476438915366982) (lf 531476438915366982)) (lf 135255904026855))) (node (node (node (lf 7674638256168252850312) (lf 132506789404841) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7315267629) (lf 8658067569) (lf 7315267629) (lf 7315267629)) (node (lf 117661570236615) (lf 105563719991326) (lf 117661570236615) (lf 117661570236615)) (lf 6510321755)) (node (node (lf 47830836387863) (lf 1648379043718479918) (lf 47830836387863) (lf 47830836387863)) (node (lf 16376045716) (lf 3252619) (lf 16376045716) (lf 16376045716)) (node (lf 14832771277) (lf 2064508) (lf 14832771277) (lf 14832771277)) (lf 12913153249393756454942)) (node (node (lf 119307280507029) (lf 2023635) (lf 119307280507029) (lf 119307280507029)) (node (lf 532521) (lf 3244363) (lf 532521) (lf 532521)) (node (lf 132506252353737) (lf 125356540198966) (lf 132506252353737) (lf 132506252353737)) (lf 486445941139456068)) (node (node (lf 123708011454623) (lf 8389615675) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231053472) (lf 105563317338136) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9076798002144061571222) (lf 138554572243056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1908841)))) (node (node (node (node (lf 141838207991812) (lf 7584161893) (lf 141838207991812) (lf 141838207991812)) (node (lf 123708011454617) (lf 576529479968194620) (lf 123708011454617) (lf 123708011454617)) (node (lf 6778626117) (lf 86871887822876) (lf 6778626117) (lf 6778626117)) (lf 119311441666201)) (node (node (lf 1946329107) (lf 1941613) (lf 1946329107) (lf 1946329107)) (node (lf 1450033) (lf 8657969217) (lf 1450033) (lf 1450033)) (node (lf 468418346611163144) (lf 138549069316126) (lf 468418346611163144) (lf 468418346611163144)) (lf 8389369885)) (node (node (lf 47832447049751) (lf 4722875450107926216752) (lf 47832447049751) (lf 47832447049751)) (node (lf 135252682399894) (lf 3326229) (lf 135252682399894) (lf 135252682399894)) (node (lf 7449747535) (lf 100067638165556) (lf 7449747535) (lf 7449747535)) (lf 14967070935)) (node (node (lf 972865490711117960) (lf 974951) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 68723839311901) (lf 3309933) (lf 68723839311901) (lf 68723839311901)) (node (lf 14631485651) (lf 125357211287616) (lf 14631485651) (lf 14631485651)) (lf 134156258156740))) (node (node (node (lf 4764917767) (lf 7047258153) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 9335178535360133824700) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 105563585773596) (lf 56630151028807) (lf 56630151028807)) (lf 123159866572952)) (node (node (lf 1946329093) (lf 68726792429645) (lf 1946329093) (lf 1946329093)) (node (lf 11289668611578937106450) (lf 17249050817) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8560262138234951729288) (lf 1572928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 53332690034775)) (node (node (lf 118209782161559) (lf 811091) (lf 118209782161559) (lf 118209782161559)) (node (lf 532535) (lf 3309867) (lf 532535) (lf 532535)) (node (lf 16040714439) (lf 125356405981236) (lf 16040714439) (lf 16040714439)) (lf 576514084926357584)) (node (node (lf 53328528793625) (lf 2023655) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 1179664) (lf 139101174472861) (lf 139101174472861)) (node (lf 6174572564) (lf 126457259802696) (lf 6174572564) (lf 6174572564)) (lf 4353900032388126785574))) (node (node (node (lf 110512261177481) (lf 128108608659657) (lf 110512261177481) (lf 110512261177481)) (node (lf 127555161366664) (lf 1153056760510791870) (lf 127555161366664) (lf 127555161366664)) (node (lf 12027736550504854511622) (lf 1294366) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 14832853203)) (node (node (lf 10470228117) (lf 138554573168844) (lf 10470228117) (lf 10470228117)) (node (lf 12617949332) (lf 3187075) (lf 12617949332) (lf 12617949332)) (node (lf 181425459019852) (lf 1867876) (lf 181425459019852) (lf 181425459019852)) (lf 53332689936415)) (node (node (lf 18143619751945) (lf 2056437) (lf 18143619751945) (lf 18143619751945)) (node (lf 532533) (lf 3211591) (lf 532533) (lf 532533)) (node (lf 53331750363153) (lf 105565330604086) (lf 53331750363153) (lf 53331750363153)) (lf 9445746397715736690848)) (node (node (lf 106113677910173) (lf 16577781943) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292319) (lf 1245208) (lf 12819292319) (lf 12819292319)) (node (lf 531476438915366934) (lf 138553498501216) (lf 531476438915366934) (lf 531476438915366934)) (lf 135255501365446))) (node (node (node (lf 1543675923) (lf 128108608430249) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 8658067553) (lf 4094009381) (lf 4094009381)) (node (lf 126457663258823) (lf 109961766567966) (lf 126457663258823) (lf 126457663258823)) (lf 6510321741)) (node (node (lf 47830433718279) (lf 16175194343) (lf 47830433718279) (lf 47830433718279)) (node (lf 1499191) (lf 3293443) (lf 1499191) (lf 1499191)) (node (lf 15906480325) (lf 100066832859176) (lf 15906480325) (lf 15906480325)) (lf 12913148743045081579550)) (node (node (lf 720660063086346376) (lf 137455464251602) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532505) (lf 3293515) (lf 532505) (lf 532505)) (node (lf 712787) (lf 131953610063926) (lf 712787) (lf 712787)) (lf 486445941139456036)) (node (node (lf 106113677893785) (lf 2072827) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 123155503644696) (lf 1613893) (lf 1613893)) (lf 9076770979996205891734) (lf 7047274597)))) (node (node (node (node (lf 1409359877) (lf 62129454227529) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418941878276) (lf 576529479028670524) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 6778560517) (lf 1277980) (lf 6778560517) (lf 6778560517)) (lf 123709622395033)) (node (node (lf 1946361877) (lf 68727060930661) (lf 1946361877) (lf 1946361877)) (node (lf 62126769446953) (lf 8657838145) (lf 62126769446953) (lf 62126769446953)) (node (lf 468418346611146760) (lf 1376296) (lf 468418346611146760) (lf 468418346611146760)) (lf 139103322218653)) (node (node (lf 84022336846697872777953286) (lf 4722875450107657584688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16510279830) (lf 3211543) (lf 16510279830) (lf 16510279830)) (node (lf 6375989319) (lf 105565196386356) (lf 6375989319) (lf 6375989319)) (lf 14967038111)) (node (node (lf 1302559) (lf 974935) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 3342703) (lf 68723570745373) (lf 68723570745373)) (node (lf 6174687300) (lf 126456722931776) (lf 6174687300) (lf 6174687300)) (lf 1892455))) (node (node (node (lf 1122313) (lf 7584161865) (lf 1122313) (lf 1122313)) (node (lf 11812544648) (lf 1153058960071049438) (lf 11812544648) (lf 11812544648)) (node (lf 56630687899719) (lf 123155772080156) (lf 56630687899719) (lf 56630687899719)) (lf 6376104027)) (node (node (lf 3557007381) (lf 13429788191944442740780) (lf 3557007381) (lf 3557007381)) (node (lf 1482805) (lf 17248952513) (lf 1482805) (lf 1482805)) (node (lf 8560262142083443769480) (lf 1638472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 53332690034719)) (node (node (lf 117658348617879) (lf 679987) (lf 117658348617879) (lf 117658348617879)) (node (lf 3691323417) (lf 3309875) (lf 3691323417) (lf 3691323417)) (node (lf 1712209) (lf 126455917625396) (lf 1712209) (lf 1712209)) (lf 576514084926357536)) (node (node (lf 53328528793617) (lf 2023639) (lf 53328528793617) (lf 53328528793617)) (node (lf 139100905971869) (lf 126453501706256) (lf 139100905971869) (lf 139100905971869)) (node (lf 1761367) (lf 131954818023496) (lf 1761367) (lf 1761367)) (lf 131407277777095))) (node (node (node (lf 110512261243017) (lf 128108608659625) (lf 110512261243017) (lf 110512261243017)) (node (lf 483375) (lf 1126035162746568894) (lf 483375) (lf 483375)) (node (lf 127008023060679) (lf 98966650126366) (lf 127008023060679) (lf 127008023060679)) (lf 16846135515)) (node (node (lf 1237015) (lf 1957999) (lf 1237015) (lf 1237015)) (node (lf 16376103093) (lf 3195139) (lf 16376103093) (lf 16376103093)) (node (lf 14631420108) (lf 1884262) (lf 14631420108) (lf 14631420108)) (lf 52232909938719)) (node (node (lf 2214797333) (lf 2007251) (lf 2214797333) (lf 2214797333)) (node (lf 434217) (lf 3227975) (lf 434217) (lf 434217)) (node (lf 62128917192721) (lf 109963377180726) (lf 62128917192721) (lf 62128917192721)) (lf 6913040483)) (node (node (lf 106113677910169) (lf 16577650871) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 98966247473176) (lf 1581121) (lf 1581121)) (node (lf 531472590289027094) (lf 131956697071716) (lf 531472590289027094) (lf 531472590289027094)) (lf 1108016365787996358))) (node (node (node (lf 3422724115) (lf 132506789388457) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 8658067521) (lf 4228243495) (lf 4228243495)) (node (lf 1646665) (lf 123155906297886) (lf 1646665) (lf 1646665)) (lf 8389402717)) (node (node (lf 47832447000599) (lf 131957436235982) (lf 47832447000599) (lf 47832447000599)) (node (lf 4353710854812276670486) (lf 3326211) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 1695823) (lf 105564391079976) (lf 1695823) (lf 1695823)) (lf 123710025162959)) (node (node (lf 972865490711134356) (lf 16980549861) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1548349) (lf 3342667) (lf 1548349) (lf 1548349)) (node (lf 745555) (lf 138550679928886) (lf 745555) (lf 745555)) (lf 134156258181349)) (node (node (lf 123705863938201) (lf 16980599003) (lf 123705863938201) (lf 123705863938201)) (node (lf 5167980613) (lf 125354526933016) (lf 5167980613) (lf 5167980613)) (lf 9076798001593970114710) (lf 7584161895)))) (node (node (node (node (lf 4630683653) (lf 62129454227497) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137479) (lf 9445872513900345131228) (lf 56628540137479) (lf 56628540137479)) (node (lf 11953940561512800755716) (lf 98966515908636) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 123159866687688)) (node (node (lf 1677893637) (lf 62129722662989) (lf 1677893637) (lf 1677893637)) (node (lf 132504104607913) (lf 17249050865) (lf 132504104607913) (lf 132504104607913)) (node (lf 8560262142083443769540) (lf 1474612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135028616763637916)) (node (node (lf 100615985504407) (lf 1007715) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421721) (lf 3227941) (lf 3691421721) (lf 3691421721)) (node (lf 7449862223) (lf 109963242962996) (lf 7449862223) (lf 7449862223)) (lf 1843297)) (node (node (lf 1318945) (lf 7986798679) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 3252619) (lf 106115557138589) (lf 106115557138589)) (node (lf 6174687252) (lf 131954281152576) (lf 6174687252) (lf 6174687252)) (lf 4353927054535982596166))) (node (node (node (lf 40134926016521) (lf 7584161833) (lf 40134926016521) (lf 40134926016521)) (node (lf 15570698409) (lf 1153058960070918334) (lf 15570698409) (lf 15570698409)) (node (lf 47833655336967) (lf 131951865233436) (lf 47833655336967) (lf 47833655336967)) (lf 6376087635)) (node (node (lf 83417800140907063963435012) (lf 139104396091621) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 17248821441) (lf 33538661720085) (lf 33538661720085)) (node (lf 8560262142083443753096) (lf 1753174) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 53332690001999)) (node (node (lf 1253401) (lf 549504032302579762) (lf 1253401) (lf 1253401)) (node (lf 450601) (lf 3350935) (lf 450601) (lf 450601)) (node (lf 53331750412361) (lf 131953475846196) (lf 53331750412361) (lf 53331750412361)) (lf 576514084792041504)) (node (node (lf 53330676293663) (lf 2023607) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575607) (lf 85772107743256) (lf 12953575607) (lf 12953575607)) (node (lf 52232641372183) (lf 138551887888456) (lf 52232641372183) (lf 52232641372183)) (lf 1108016365787996358))) (node (node (node (lf 13825720463) (lf 132506789404873) (lf 13825720463) (lf 13825720463)) (node (lf 163831125229612) (lf 2105473) (lf 163831125229612) (lf 163831125229612)) (node (lf 127008023109831) (lf 100066161770526) (lf 127008023109831) (lf 127008023109831)) (lf 1810525)) (node (node (lf 47830433718291) (lf 62129856897103) (lf 47830433718291) (lf 47830433718291)) (node (lf 134153036538004) (lf 3227907) (lf 134153036538004) (lf 134153036538004)) (node (lf 7315497029) (lf 1966192) (lf 7315497029) (lf 7315497029)) (lf 52232641437727)) (node (node (lf 88520954929301) (lf 2056439) (lf 88520954929301) (lf 88520954929301)) (node (lf 434201) (lf 3195211) (lf 434201) (lf 434201)) (node (lf 123709085573321) (lf 123157516910646) (lf 123709085573321) (lf 123709085573321)) (lf 1876069)) (node (node (lf 123705863954585) (lf 8389615707) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231151776) (lf 100065759117336) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076798002144061571270) (lf 131956831289446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135255904018630))) (node (node (node (lf 1220629) (lf 128108474212521) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 70926889525345) (lf 7449468967) (lf 7449468967)) (node (lf 468418346611163204) (lf 125354929586206) (lf 468418346611163204) (lf 468418346611163204)) (lf 6510321693)) (node (node (lf 30238650327047) (lf 1974385) (lf 30238650327047) (lf 30238650327047)) (node (lf 12752183446) (lf 3350935) (lf 12752183446) (lf 12752183446)) (node (lf 5436465223) (lf 125355600674856) (lf 5436465223) (lf 5436465223)) (lf 15101321431)) (node (node (lf 972861642219094152) (lf 16980549813) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860061) (lf 3211615) (lf 68723570860061) (lf 68723570860061)) (node (lf 679955) (lf 109964048269376) (lf 679955) (lf 679955)) (lf 129757943210180)) (node (node (lf 123708011454621) (lf 576529479968325724) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 131951596797976) (lf 55530505183301) (lf 55530505183301)) (lf 123709622509769) (lf 7047274569)))))
set_option maxRecDepth 65536 in
private def p1882747 : Prog := (q (q (q (q (q (q (q (q (w 0x5921bdc15b02e5 0x2da1bec27f0492 0x56c0b3437f81ce 0x12413681788703) (w 0xda403c832282f3 0x7540f3438386e6 0x9ec1558288870b 0xe2617482d6870f)) (q (w 0xe2e04180750639 0xe1a1c6c27b0511 0x9121c7c0e904be 0x3cc05f439183fa) (w 0xd821c9c353017f 0xc0a1cac35f030a 0xb14022439780f6 0xb2c17082da808b))) (q (q (w 0x3e204bc0970266 0x30a162c07501e2 0x97c14440c384de 0x7140bc42cb81da) (w 0xbfc10182fc82f3 0xbfe07680b685fb 0xe661a480830689 0xd82049c0a70125)) (q (w 0x3121cdc07d00f6 0x88419b425984b2 0x9bc062439d8122 0xe860d282ca873f) (w 0x12619780490625 0xe8e19482750189 0x24a17fc25f05fd 0x89414240938442)))) (q (q (q (w 0xe9e07d811e874b 0xc16c82e7056d 0xb9c16c43a98266 0xaf615f82bc8757) (w 0xafe0b2824b03b1 0x59a13ec27d04b5 0xd7a1d6c19f005a 0x5921b1c3630202)) (q (w 0x1cc07b43af8202 0xae415b80028763 0xd1c080834a856f 0xd6408083548573) (w 0x59c124827e8767 0xede12381d8876b 0xa0a16cc2d90265 0xeee0b283b98492))) (q (q (w 0xef60808205023d 0xa0b4c0fb02d1 0xa52158c2b30562 0x7c0b342b381e6) (w 0xf06112827e877f 0x6ec099838905bd 0x18e00a80628713 0x7721e1c03502e9)) (q (w 0xc6209dc1e10276 0xd401c83938726 0xe8e02583a2878b 0xf1e13780ef0181) (w 0xdea1e4c10d02e9 0x9c40fb437b84ca 0xaf615e80028797 0xdd21e6c26b03e1))))) (q (q (q (q (w 0x2ca1bac20f0416 0x4341b243cf81ba 0x7ae0ea81ea821b 0xe8a061c0ef0185) (w 0x33c19443658176 0x36419583c70747 0x4cc1d582d087a3 0x11c05f4107820e)) (q (w 0xc8c021835c817f 0xa4412b829285a3 0xa46018837e84af 0xf22149c03d0789) (w 0xaec001426784ce 0xe15a80028577 0x4ca055c2cd0155 0xb6c09942b585ae))) (q (q (w 0x4ce16e8132859b 0xad2001c2e90005 0xb9c16342b585d2 0xb5617382d4858f) (w 0xb3215dc2e10575 0xb3c16142cd85c2 0xb3e11181e28587 0x9cc0f942d7850a)) (q (w 0x564110812c85b7 0x32c0698342825b 0x384071830685bb 0xb8611d81f081c3) (w 0x76e0ed824704fd 0x91e0af815d0751 0xb9e0b5801f0165 0x8b2174c27b051d)))) (q (q (q (w 0x592116c2cd05c6 0x9b417441998332 0x3bc0788316859b 0x71407882cc85c7) (w 0xaac17441c58556 0xc1e1118240859b 0x76a1bfc1470481 0xa0a0edc225033a)) (q (w 0xba206fc0df04f2 0x40c15f427981e6 0x3a405a422b8456 0xd9a1d5c25f05d3) (w 0xda21e2c2a70556 0xf161e28379055a 0x7aa1e4c23b04ad 0xedc14041eb84c6))) (q (q (w 0xede07483388503 0x7d6136823b03e9 0xe3612f82a70719 0x7d610b811503e9) (w 0x44a0ccc15d0331 0x3741dd42d385a6 0x89415f43bb85ce 0x39c05942bf833a)) (q (w 0x9f613e813487a7 0x4fe0a1813f03cd 0xb820a1c1c302ed 0x9c0b541c38432) (w 0x52c08d4027820a 0x55c0e941e783da 0x7b608083ba82af 0x77a090c1010241)))))) (q (q (q (q (q (w 0x80c1a042e18446 0x9640bd433f867e 0xa7c0ed404b8096 0x76e01883d282f7) (w 0x59a12cc01f0701 0x4040b5429f8052 0xeee0ac81d28683 0x63c0b343d582fe)) (q (w 0xa9c143418f831a 0xa9e05382c4850f 0xf5e0538221011d 0x621ecc22f03b9) (w 0x6740b240198102 0x4be0ac812e8103 0x97413d822f050d 0xa1e13080b882b3))) (q (q (w 0xaca030c01500c1 0x9cc06042b384de 0xf6e0ad817484e7 0x7be11d826b03dd) (w 0x7321eec0ed0615 0x5840a142a5854a 0xe40b9414384da 0xb6a01cc15b04ca)) (q (w 0x1d407b4173842a 0x7c40a5811885b7 0x52e08481728233 0x61a031c18500c5) (w 0x17602e805b002a 0x70a0b9c1fb03d5 0x9d4025418784d6 0x70e13283da8097)))) (q (q (q (w 0x8aa0f5c0d90649 0x9bc13c422b8342 0xd7405f832284f3 0xb7c0dc43db8602) (w 0x89c0ec43df856a 0xba07fc24b01fe 0xde20ecc2b10582 0x8b2113c29b0542)) (q (w 0x26612082450132 0x112116c2a904f1 0x6c0ec40458006 0x6bc0d582d883b3) (w 0xa8c14c8368848b 0x84610881f08547 0x7b2158c3d10649 0x4440b942c1833a))) (q (q (w 0x9dc0c6827e82e7 0xdec028838084ef 0xdc01d82bc80a3 0xee01e837a806f) (w 0x7a201ec03100b9 0x76204ec09d0142 0x9941bd81710016 0x70411640a182b6)) (q (w 0xaf408881748383 0x3a41ee41d9806e 0xc24061830a845b 0xd9c14b8306857b) (w 0x9ec1c682cb0516 0x9e418c428b84be 0x1fc18e427986a6 0xaec055407380e6))))) (q (q (q (q (w 0x974075838680ff 0xd5c05f831c8157 0xd5405f831a8597 0xbfe01882fe860f) (w 0xa2c185438d8616 0xe82116c369045a 0x9ec1ab83090552 0xc2407583528517)) (q (w 0xf76077832a8743 0xa9400380710141 0x112038c15b02ca 0x6141dd404580de) (w 0x106020817480df 0xaac1a982b30631 0x8ec10840a184f6 0x3bc147421184d6))) (q (q (w 0x1040dc428f84de 0xad408382df021e 0xb2c17d40018002 0xcdc10883348083) (w 0xe2c02d410f8666 0x3c41db80f68373 0x6c0174211855e 0x4cc08382c304ce)) (q (w 0x2fc18a402f800e 0xbec03c82f0820f 0x20c18640798716 0x98414842b380f6) (w 0xc2405f83028587 0xbee1e383288597 0xc3611283cf0509 0x3da1c5c23b06b5)))) (q (q (q (w 0x84419140f781ce 0x1640e8421186e6 0xaa405c839f00ae 0x764099405784be) (w 0x59c0b280210206 0x86132815b004e 0xd6a02cc21903dd 0xcd402c8367078e)) (q (w 0xbb4009812880b3 0x86c093401386d6 0xd541e3835e824f 0x5340aa8013024e) (w 0x15402c82a1039e 0xa1404d80848027 0x4a02ac22502f6 0x4cc01b81750212))) (q (q (w 0x59401080fb0206 0x56c0138167075e 0xbcc0d581af04ca 0x5b40e381890562) (w 0x8606882f28027 0x1cc07b40138026 0xcc41c982af05c6 0xde0128035057a)) (q (w 0xb8c1e3838b04ad 0x1ce079827280b3 0x5d2042c3830421 0x40c1ef8145006e) (w 0x9940ad816702ca 0xb2404a8088806f 0x7a408882bb00fe 0x1fa044c1d5070a))))))) (q (q (q (q (q (q (w 0x8e404a809f02e6 0x740ec82e50112 0x56c127802702ce 0x1fe0ea83d104ca) (w 0x2260ea8089049d 0xdca03fc0ad00fd 0x95c14b82af0782 0xa8c1e0409585c6)) (q (w 0x22411a809506d2 0x93c0138167003a 0x7541e8826502b6 0x16200ec0ad00fe) (w 0x1cc1a94027855e 0xcc419a80270632 0x16614c83c0804f 0x9c02c808506d1))) (q (q (w 0xdc0988191003a 0x4e00982f30352 0x7615782ad06e1 0xada009c0210025) (w 0x5d401580230222 0x56c115816705b2 0x134061402784ca 0x941e983088057)) (q (w 0x5b40158381003e 0x34419582f300ca 0xa12009c01305e6 0x32417a402b815e) (w 0xf1c1a1403781a2 0xbcc0b380598052 0xde009803702b6 0xdc1a2829f05f1)))) (q (q (q (w 0x24a009c15b0026 0xb1418d8037802a 0xb0419b82ad014e 0xa9c1bc40738536) (w 0x1ce0398323078a 0x91416380550671 0xa840b281050206 0xac4056815b00e6)) (q (w 0xc4a039c01307a2 0x7419b80a7058a 0x21614c830c80ff 0x1e4192807f0422) (w 0x56c03983bf009e 0xd6a039c01307a2 0x5402d80470192 0xc84080807506da))) (q (q (w 0xf141568081069e 0xb8a03fc01f02b6 0xc0c03d80f90192 0x29c1628315005a) (w 0x15203dc07f066e 0xae112817b0056 0x16c02380c906b9 0xc8c1b78075002a)) (q (w 0x914163802b06a2 0xebc0b281050206 0x56c158807b0542 0x7c039801307a2) (w 0xebc18d402b8702 0x29c162831d00c6 0x13c03c801d066e 0x5041bf401d803e))))) (q (q (q (q (w 0xa64112827707be 0xdcc031836e808f 0xebc0b28103008e 0xf440ad8325003a) (w 0x4c027802b00f2 0xa9c1a7401d803e 0x740b3402b862a 0x50408f401d82b6)) (q (w 0xebc1af4047828a 0xcaa02ac15b00c6 0x20c198401d803a 0x18c1d7832c80b7) (w 0x56c02d80738662 0x6c41c0801f0562 0x4ba02dc013003a 0xe5407d80150442))) (q (q (w 0xd841d7816506be 0x17c08483c280f3 0x17e0c28015025a 0x56c042807906cd) (w 0xefc1e88369067a 0xe6c02a407982b6 0xcf400f802d0616 0xd140b3836107a2)) (q (w 0x740d8805b00f2 0xcca009c15b0026 0x15600f801d850e 0x16e1cc802d0565) (w 0x1e61e380c90651 0x4c02a807b864e 0x15606e82d68027 0x2ca009c0130701)))) (q (q (q (w 0xa1a02ac26100aa 0x4c195407f803e 0xc5c1d083b08027 0x344040c30905c6) (w 0x94155827b051e 0x56c0d8816705e6 0x162044c1a90026 0xaac13d828f0516)) (q (w 0x6a417980d1004a 0x4c0ad808902ce 0xb4064808080b3 0x9ec14783ab064e) (w 0x6c40d480130556 0x1ca040c15b02ce 0x59c00f83ab00b6 0x1640ad80810562))) (q (q (w 0x1d41cb40598026 0x3ac07882da80b7 0x1ce15583050626 0x97407581a5070d) (w 0xb41988333060a 0x2041d58167064e 0xcac009815b00b2 0xbc401483148027)) (q (w 0x16607980c0805b 0x541ce407584de 0x22606981068103 0x24e06d80cb05ed) (w 0x4c04ac0db05e5 0x4c06583288137 0xd7402a8358813f 0x214040830680ab)))))) (q (q (q (q (q (w 0xa1c1ed831f075e 0x13c04f80bb017e 0x6c40ad82b10136 0xb74040c381003e) (w 0x164016409f8026 0x27c044826f0702 0xb600981b10102 0xd6a02cc0930025)) (q (w 0x75c04283b300be 0xf4419d835700aa 0x59407d8381003e 0x4c065815b04ca) (w 0x32c1ae4055805a 0x4c02c80550103 0x16610a81e080ab 0x4c02a829d0101))) (q (q (w 0xdda02ac01305ba 0x1f410d830f004e 0x54031805f0256 0x59407d8265030a) (w 0x5bc198832d02b6 0xac40168109028a 0x2140ad83af0136 0xe7a013c381003e)) (q (w 0x56c0138175006a 0x7c00e826500aa 0x7b418f40278702 0x1f403180bf060e) (w 0x13c15882cb0082 0x38c05b8261012a 0x6d40c8828301ba 0x15405d802d004e)))) (q (q (q (w 0x4c14e8381003e 0x36c06982f4804f 0xe92020c0270026 0x17c03e834f01c2) (w 0x56c1a482b900c6 0x34c0eb829d04ca 0x52c1a6405f864a 0x8c00d802f02ea)) (q (w 0x56c16c8001056e 0x61a5800704ca 0xa14031807d01c1 0x407e8137068e) (w 0xd2408381b7036a 0x594013805f009e 0xa741c0801f02b6 0xac41e88013005a))) (q (q (w 0x4c06980550082 0x8bc0ef40018672 0x97c05c4023843a 0x34c193800104b2) (w 0x34418040018026 0x34417c401386ba 0x4c1c7809306a6 0x4e000819d032e)) (q (w 0x9e17f80cb0611 0xce4013838f0719 0x67c0ce81970026 0x1d419140138002) (w 0x9e411a80a0804f 0x2d2016c38f045a 0xbba017c25f01da 0x9c016802f01b6))))) (q (q (q (q (w 0x6740d881970352 0x2ec00081c9033e 0xb2c17f83da805b 0x4c05d802d009e) (w 0x40d8819d033e 0x8601083288027 0xb619c838f0655 0x3ec1b1826100b1)) (q (w 0x32c0ed832a8083 0x68c18280210652 0xe3c19c40218002 0xca4065802c80ab) (w 0x8600081970042 0x312016c0130661 0xf7c0a281c3006a 0x9bc00081a1031a))) (q (q (w 0x13602680c480b3 0x4c0b6805900ca 0xcda009c02104de 0x99c1128335030e) (w 0x40406e80350502 0x7419680b3073e 0x76c031832b053a 0xc140ad803100fa)) (q (w 0x40d182b10026 0xda2009c02d0042 0x704026405981b6 0x15402c404d84de) (w 0x1360b682f3009a 0x4c02680570671 0x6a40008197005a 0x36c1a240018042)))) (q (q (q (w 0x600083268027 0xd7a010c2fb0655 0x82016c39500c2 0x4064800101a6) (w 0xe4013835c8003 0xd40618292804f 0xbcc194837b0073 0x2c0288044809b)) (q (w 0x5940b882a5000e 0x1341bd83810036 0xc2a003c26502b6 0x65c013838f005e) (w 0xd12005c19f033a 0xbcc0058343078e 0xbc177400b800e 0x2c06d82f50602))) (q (q (w 0x4003819d033e 0x1c06b82f2800f 0x2e01d82f2800f 0x6e0ad807102cd) (w 0x1e000800b000d 0x7c0e6806700b9 0xd40e3816d0702 0xa9c168402786f6)) (q (w 0xee14d8297044e 0xeac03983ad0055 0xa841bd80430076 0x2ec0ad8027052e) (w 0xf40648350804f 0x10c039805b0622 0x71c0b6837b006a 0xac4013819f033a)))))))) (q (q (q (q (q (q (q (w 0xcac00080070042 0x6e069801a804f 0xce4182802f064d 0x9c00d819f033a) (w 0x34c0008007009e 0x41bd4007804e 0xca401c82f28037 0x2e000800b0036)) (q (w 0x5400e81010659 0xe0400f81b902ca 0x104086401b82b6 0x9940ad816502e2) (w 0xc6403b802d023a 0xd4021801b06c2 0x68c182401b86f6 0xcac0cb81db00aa))) (q (q (w 0x2c01082b10036 0x1e1938001000e 0xdec01a839f0651 0x32c00340018002) (w 0x32400040078002 0x4640f94001800e 0x2e07d82e0800f 0xf6200dc0d50649)) (q (w 0xc94105833304ba 0xdd419f402183f2 0xc94107810e804f 0x9e010802703ae) (w 0xcb400ac0150121 0xbcc0fc80270057 0xac17940278002 0x834104810e805b)))) (q (q (q (w 0xd6053808e805f 0x9e000802f004d 0x7e4016c02d0649 0x9c00082010002) (w 0xe60158324805f 0xbc01dc1ff0001 0x8419b4027804e 0x86000820f0116)) (q (w 0x40fc80350649 0x64c0b1402f866e 0x9ac12e828904b6 0x80c19a833304f6) (w 0x40b6802f03fa 0x31c17d40218042 0x9c01080e9064e 0x35c19340218556))) (q (q (w 0xcaa013c027005f 0x81407f40218042 0x5610d8014806b 0xc1201ec29b0581) (w 0x82012c2f3004a 0x65c0ac404183d6 0xcca021c15b02ca 0x1160c3833503f6)) (q (w 0x2026c23b0799 0x10a022c041008a 0x104022802301f6 0xccc104802a8047) (w 0x36c17e404383f2 0x8600080230042 0x8400080430081 0xcdc10183328043))))) (q (q (q (q (w 0x5a412e81e08047 0x401081f902b6 0x86010802700fe 0xc9a009c0d70025) (w 0xdc1964027816a 0x1061748326806f 0x1161028101057d 0x1460df817f02ed)) (q (w 0x90a02ac25502ed 0x55a02bc225040e 0x46a02cc17f037a 0x94402a405b8292) (w 0x9c408a81f280ab 0xd94194405d865e 0x47c005833280bf 0x2e0a880450482))) (q (q (w 0x1a02fc0cb00bd 0xcd4195805f04d6 0x7e4000832e800f 0x1e195805f000e) (w 0x74c0e881390269 0xc94052805680c3 0x85c10d8333066e 0x17202bc29d0426)) (q (w 0x15e02b80638002 0x7e4015c02b03d5 0x47419a832b00ae 0x17c1974057800e) (w 0xce4195802100bf 0xf2a02bc23500ae 0x7e40004065822a 0x194197826b03e2)))) (q (q (q (w 0x1e19a800700ae 0xac10f80430001 0xae195811d03d6 0x1c015803b0659) (w 0x80401c400785e6 0x4d2015c1f903fe 0x1c02f403982c2 0x25a003c2f30656)) (q (w 0xee125815d013a 0xcca021c1ff0245 0x80401640578202 0x40fc81ff005b) (w 0xb60fc802c80bf 0x8f409a81950519 0x19e02f832e80cb 0x69a038c079000d))) (q (q (w 0x16c0a180550522 0x6fc0e981d10272 0x1c0c08083055e 0x3741dc405b85e6) (w 0x1ce00f802702ce 0xf4199801d04c2 0x16c198819d0536 0x7619c8327023a)) (q (w 0xf619380730171 0xcdc06780370649 0xd9419480b1010a 0xccc0ce805f065e) (w 0x16e179800704c2 0xfc072803b0179 0x9341dc80df010e 0x4140b38305048e)))))) (q (q (q (q (q (w 0x2cc173801f0062 0xccc189822b00b6 0xf412a826102f2 0xd94194819d0536) (w 0xce400e832d0306 0xcbc0f282630056 0xbcc038832700be 0xc609c80648057)) (q (w 0x74c1ea805903a2 0xcc404182af037e 0x7419681830056 0x17c19781e504da) (w 0xae03882f3000e 0xc9c074825f004d 0x1c038802b0077 0x6cc09f81ca8057))) (q (q (w 0x5e4199831303aa 0x60c01e825504c2 0xa6c0ce805f065e 0xac193803b0672) (w 0xbcc17d8269065a 0xc4a016c02d000e 0x6a40d982cd01e2 0xbec064802c807f)) (q (w 0x8dc1c8402d800e 0x28c05383370542 0x10c006801b011a 0xac016810b029e) (w 0x740334043800e 0x1c021803b03ca 0xc40e9401d805a 0x9b40df806f03a2)))) (q (q (q (w 0x614157805f065e 0xac09e81e5065a 0x1c00e83310106 0x50c030402d85e6) (w 0xabc0338181037e 0x1c00e83310106 0xb408e811b05e6 0x760f2802b027a)) (q (w 0xae0ee813b0465 0xb607a80db000d 0x7dc08b803904f9 0xe613a80c08063) (w 0xcbc021c20d0001 0xb419483dd0072 0x4241d381e28073 0x2ac18240598462))) (q (q (w 0x65c0ce819f0672 0xcac0a881cb00b7 0xc9a02fc2a1005a 0xe1c12f80618192) (w 0x67c19c830501d6 0x65c016832b008a 0xe402f83330396 0xea2022c2a102a2)) (q (w 0xd040af8035000a 0x1140238199075e 0x81409283bd0012 0xd60a883330202) (w 0xb5408980d10039 0x2401a819b05b2 0x6641de8047024a 0xccc10281010002))))) (q (q (q (q (w 0xd6022803902a2 0xc60fb80590061 0xd4016805b0655 0xc612e803080b3) (w 0xcd400e806b0375 0xad411a82df0062 0x75c02281510132 0xc619c832f006a)) (q (w 0x14001801d05a5 0x5ac004815f00a6 0xc407e811f02ca 0x54402c81cf0002) (w 0xc4a001c20d0542 0xa002c1ad038a 0xcbc19c8005007e 0xcac022820d0002))) (q (q (w 0x4197826d005a 0xb0c0304003841a 0x1ac03482f3060a 0x8a41be4009839e) (w 0x41c4403181fa 0x62a018c20d0062 0x5dc01fc17d0092 0x94c12a829503ce)) (q (w 0x3ec11180f103c6 0x51402382410016 0x54408e81c7028e 0x1140d4802d0656) (w 0xa84000832f006a 0x5f2005c313041a 0x954024829503ce 0x78c0ef82f304a6)))) (q (q (q (w 0x88c07d805301e2 0xc413b8199031e 0x9b400483130016 0x40e7832f0006) (w 0x54408e82a1041a 0x6a401c802d0656 0xe02c8035008a 0x152005c2770711)) (q (w 0x88c0f18255007e 0x67413680090016 0xb4195811d038e 0x10c19780350352) (w 0x42409280fd01f6 0xe41508123028a 0x1140a8820d0006 0x7406380408013))) (q (q (w 0x26411a83cb066a 0x2419c825d000a 0x48c07e8109028a 0x544150820d024a) (w 0x11401c802d0656 0xcbc001803503ae 0xec19540038086 0x2606d80d7000b)) (q (w 0x12c1d1400b803a 0xc9400482f30306 0xcd402e81150436 0xcb4010832f0016) (w 0x84c031400b8006 0xc9c0ce80848043 0x83c01083330036 0x7419a8015064a))))))) (q (q (q (q (q (w 0xce4001832d05e6 0x9200dc01f0016 0x13c00f80b301ce 0x9406d832a804b) (w 0x6c01483270036 0x3ec167827e8037 0x6740b3816b0492 0x2c19c82a104c2)) (q (w 0x96199802f0036 0x54010820f0649 0x94179801d066a 0xe001832d0666) (w 0xc112819d0769 0xa8400583390036 0x2e06882fa8007 0x1407a8009000d))) (q (q (w 0xac0114005815a 0x2b401e400983f2 0xce418281a30532 0x4540284015800a) (w 0xcca00dc25504a2 0x68c00a8261074a 0x1419c8299060a 0x984004401581ba)) (q (w 0x8fc00280010046 0x13c01980b28013 0x15c1964021802a 0x6c13081a302d6) (w 0x2cc19a8027003e 0xc1988021003a 0x1419c8305015a 0xe004832f002a)))) (q (q (q (w 0x1606d800b0655 0x1417981db000d 0x4c00340038006 0x24001807a8013) (w 0xab41e440038006 0x2e00183368013 0x53417580a90031 0x48408f800d001e)) (q (w 0xcb419280170202 0x7e410c8109022e 0x13411d83cb03ea 0xbcc00e8335021e) (w 0xc92006c003066e 0xc19b80cd07ae 0x344006400f865a 0x36077832901e2))) (q (q (w 0xc19b82170099 0x740ff800e8027 0x40fc804d066a 0xc19b800d065e) (w 0x43a006c0ef0652 0xe001820903fe 0xcb2007c0370015 0x1b40e740038006)) (q (w 0xcd200ac19d02a6 0x340048017803a 0x26005804f037e 0xcc2006c0cf0649) (w 0xbea004c32f0012 0x474007400d801a 0x2c053808c801f 0x541894019801a))))) (q (q (w 0x4414d832d05d6 0xab405382c50032 0x2c007803b0672 0x2004c00d0012) (w 0x5a000c0090006 0x602780010026 0xc92001c0a70649 0x23c19240098432)) (q (w 0x364000832a801b 0x24006400181aa 0x1c001804f002e 0x60058001009e) (w 0x800505e5 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1882747 : (runProg 5 (evenMask 217) (s1882747,get4 s1882747 0) p1882747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h81 h106 h127 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u42 := (R (R u81 Z3996 81) u106 106)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1882747 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z2656 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,(R (R Z3180 u58 58) u190 190),Z820,Z820⟩,⟨(R u42 Z1726 42),Z3938,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2256⟩,⟨⟨(R u42 Z463 42),Z2692,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u21 Z1144 21),(R u60 Z3281 60),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3977,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩,(R u42 Z2346 42)⟩,⟨⟨Z530,(R Z2880 u184 184),Z530,Z530⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z3412,(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1960 37),Z4030,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u127 Z2418 127)⟩,⟨⟨(R Z616 u92 92),(R u121 Z2981 121),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1513,Z3756,Z1513,Z1513⟩,⟨(R u121 Z2102 121),Z4070,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2591 u82 82) u113 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u60 Z2661 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u17 17),Z3207,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1765,Z3945,Z1765,Z1765⟩,(R (R Z2272 u106 106) u124 124)⟩,⟨⟨(R u42 Z475 42),Z2767,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1228,(R u127 Z3293 127),Z1228,Z1228⟩,⟨Z1866,(R u81 Z3986 81),Z1866,Z1866⟩,Z2382⟩,⟨⟨Z545,(R u57 Z2924 57),Z545,Z545⟩,⟨(R u60 (R u28 Z1398 28) 60),Z3505,(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,⟨(R u101 Z1985 101),Z4041,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2437⟩,⟨⟨Z781,(R u57 Z3014 57),Z781,Z781⟩,⟨Z1539,Z3868,Z1539,Z1539⟩,⟨(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z4077,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,(R Z2616 u179 179)⟩⟩,⟨⟨⟨Z184,Z2674,Z184,Z184⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u127 Z3261 127),(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1785,Z3959,Z1785,Z1785⟩,(R u37 Z2290 37)⟩,⟨⟨Z497,Z2796,Z497,Z497⟩,⟨Z1333,Z3317,Z1333,Z1333⟩,⟨(R u37 Z1879 37),(R u81 Z4000 81),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2389⟩,⟨⟨Z566,(R u121 Z2930 121),Z566,Z566⟩,⟨(R u60 (R u28 Z1404 28) 60),Z3635,(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩,⟨Z2028,Z4048,Z2028,Z2028⟩,Z2484⟩,⟨⟨Z793,(R u121 Z3039 121),Z793,Z793⟩,⟨(R u127 Z1589 127),Z3919,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2191 u44 44) u171 171),Z4137,(R (R Z2191 u44 44) u171 171),(R (R Z2191 u44 44) u171 171)⟩,(R (R Z2642 u83 83) u113 113)⟩⟩,⟨⟨⟨Z404,Z2680,Z404,Z404⟩,⟨(R u21 Z1080 21),(R u60 Z3275 60),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3966,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u42 Z2330 42)⟩,⟨⟨Z519,(R (R Z2830 u53 53) u63 63),Z519,Z519⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z3322,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R u101 Z1933 101),(R u81 Z4014 81),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z2406 u63 63)⟩,⟨⟨Z595,(R u121 Z2937 121),Z595,Z595⟩,⟨(R u60 (R u28 Z1412 28) 60),Z3665,(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩,⟨Z2054,Z4057,Z2054,Z2054⟩,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z813,(R u57 Z3112 57),Z813,Z813⟩,⟨(R Z1657 u92 92),Z3925,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2219,Z4163,Z2219,Z2219⟩,Z2647⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u60 Z2658 60),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z822,(R (R Z3181 u58 58) u190 190),Z822,Z822⟩,⟨(R u42 Z1729 42),Z3940,(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2258⟩,⟨⟨(R u42 Z466 42),Z2753,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1182,(R u60 Z3282 60),Z1182,Z1182⟩,⟨(R (R Z1843 u44 44) u164 164),Z3979,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩,(R u42 Z2348 42)⟩,⟨⟨Z531,(R Z2881 u184 184),Z531,Z531⟩,⟨(R (R Z1390 u89 89) u92 92),Z3420,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u37 Z1961 37),Z4034,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u127 Z2420 127)⟩,⟨⟨(R Z617 u92 92),(R u60 (R u57 Z3001 57) 60),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1516,Z3816,Z1516,Z1516⟩,⟨(R (R (R Z2112 u73 73) u97 97) u106 106),Z4071,(R (R (R Z2112 u73 73) u97 97) u106 106),(R (R (R Z2112 u73 73) u97 97) u106 106)⟩,(R (R Z2592 u82 82) u113 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 Z2662 60),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,Z3209,Z989,Z989⟩,⟨Z1771,Z3946,Z1771,Z1771⟩,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨(R u42 Z477 42),Z2770,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R Z1256 u17 17),(R u127 Z3294 127),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1868,(R u81 Z3988 81),Z1868,Z1868⟩,Z2383⟩,⟨⟨Z548,(R u57 Z2926 57),Z548,Z548⟩,⟨(R u60 (R u28 Z1401 28) 60),Z3524,(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩,⟨(R u101 Z1996 101),Z4042,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨Z784,(R u127 (R u121 Z3036 121) 127),Z784,Z784⟩,⟨Z1542,(R u81 Z3899 81),Z1542,Z1542⟩,⟨(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z4107,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,(R Z2618 u179 179)⟩⟩,⟨⟨⟨Z186,Z2676,Z186,Z186⟩,⟨(R (R Z1041 u82 82) u92 92),(R u127 Z3262 127),(R (R Z1041 u82 82) u92 92),(R (R Z1041 u82 82) u92 92)⟩,⟨(R Z1791 u33 33),(R u81 Z3962 81),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u101 Z2307 101)⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R Z2803 u86 86) u117 117),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z3318,(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u81 Z4002 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,Z2391⟩,⟨⟨Z576,(R u121 Z2931 121),Z576,Z576⟩,⟨(R u60 (R u28 Z1407 28) 60),Z3644,(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩,⟨Z2029,Z4050,Z2029,Z2029⟩,Z2486⟩,⟨⟨Z806,(R u121 Z3040 121),Z806,Z806⟩,⟨(R u127 Z1598 127),(R u81 Z3921 81),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2193 u44 44) u171 171),Z4139,(R (R Z2193 u44 44) u171 171),(R (R Z2193 u44 44) u171 171)⟩,(R (R Z2644 u83 83) u113 113)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z2683,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1081 21),(R u60 Z3276 60),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3969,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u42 Z2340 42)⟩,⟨⟨Z521,(R u127 Z2837 127),Z521,Z521⟩,⟨Z1341,Z3325,Z1341,Z1341⟩,⟨(R u101 Z1937 101),Z4018,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2408 u63 63)⟩,⟨⟨(R Z612 u92 92),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z3668,(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩,⟨(R u57 (R u42 Z2067 42) 57),Z4061,(R u57 (R u42 Z2067 42) 57),(R u57 (R u42 Z2067 42) 57)⟩,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z815,(R u127 (R u121 Z3132 121) 127),Z815,Z815⟩,⟨Z1712,Z3931,Z1712,Z1712⟩,Z2220,(R u60 Z2649 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2659,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z904 u17 17),(R (R Z3184 u58 58) u190 190),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u42 Z1732 42),(R u81 Z3942 81),(R u42 Z1732 42),(R u42 Z1732 42)⟩,Z2267⟩,⟨⟨(R u42 Z472 42),Z2764,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1200,(R u60 Z3283 60),Z1200,Z1200⟩,⟨(R (R Z1844 u44 44) u164 164),(R u81 Z3982 81),(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩,Z2371⟩,⟨⟨Z533,(R Z2884 u184 184),Z533,Z533⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z3424,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1969 37),Z4035,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u127 Z2427 127)⟩,⟨⟨Z724,(R u60 (R u57 Z3002 57) 60),Z724,Z724⟩,⟨Z1520,Z3825,Z1520,Z1520⟩,⟨(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z4072,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,Z2594⟩⟩,⟨⟨⟨Z141,(R u60 Z2664 60),Z141,Z141⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R u127 Z3258 127),(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1773,Z3952,Z1773,Z1773⟩,(R u37 Z2278 37)⟩,⟨⟨(R u42 Z478 42),(R Z2778 u53 53),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1288,(R u127 Z3299 127),Z1288,Z1288⟩,⟨Z1869,(R u81 Z3994 81),Z1869,Z1869⟩,Z2386⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u57 Z2928 57),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u28 Z1402 28),Z3560,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2011,Z4043,Z2011,Z2011⟩,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨Z786,(R u127 (R u121 Z3037 121) 127),Z786,Z786⟩,⟨Z1545,Z3911,Z1545,Z1545⟩,⟨Z2170,Z4110,Z2170,Z2170⟩,Z2626⟩⟩,⟨⟨⟨Z187,Z2677,Z187,Z187⟩,⟨(R u21 Z1050 21),(R u127 Z3263 127),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1799,Z3964,Z1799,Z1799⟩,(R u101 Z2310 101)⟩,⟨⟨Z512,Z2806,Z512,Z512⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z3319,(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u81 Z4004 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2395⟩,⟨⟨(R u28 Z577 28),(R u121 Z2933 121),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R u60 (R u28 Z1409 28) 60),Z3645,(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,⟨Z2031,Z4053,Z2031,Z2031⟩,(R u57 Z2490 57)⟩,⟨⟨Z809,(R u121 Z3041 121),Z809,Z809⟩,⟨Z1606,Z3923,Z1606,Z1606⟩,⟨(R (R Z2194 u44 44) u171 171),Z4144,(R (R Z2194 u44 44) u171 171),(R (R Z2194 u44 44) u171 171)⟩,(R Z2645 u83 83)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z2686,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u21 Z1140 21),(R u60 Z3277 60),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1818,Z3972,Z1818,Z1818⟩,(R u42 Z2341 42)⟩,⟨⟨Z522,(R (R Z2855 u87 87) u117 117),Z522,Z522⟩,⟨(R Z1367 u155 155),Z3327,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨Z1958,Z4019,Z1958,Z1958⟩,Z2413⟩,⟨⟨(R Z614 u92 92),(R u121 Z2977 121),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1500,Z3670,Z1500,Z1500⟩,⟨(R u57 (R u42 Z2070 42) 57),Z4063,(R u57 (R u42 Z2070 42) 57),(R u57 (R u42 Z2070 42) 57)⟩,(R (R Z2589 u82 82) u113 113)⟩,⟨⟨Z816,(R u121 Z3137 121),Z816,Z816⟩,⟨(R u42 Z1723 42),Z3932,(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2222,(R u60 Z2652 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z956,Z3205,Z956,Z956⟩,⟨(R Z1735 u33 33),Z3944,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R Z2270 u106 106) u124 124)⟩,⟨⟨(R u42 Z474 42),Z2765,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1226,(R u127 Z3292 127),Z1226,Z1226⟩,⟨Z1865,(R u81 Z3984 81),Z1865,Z1865⟩,(R Z2380 u106 106)⟩,⟨⟨Z544,(R u57 Z2923 57),Z544,Z544⟩,⟨(R u28 Z1397 28),Z3491,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u37 Z1972 37),Z4038,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2435⟩,⟨⟨Z777,(R u57 Z3013 57),Z777,Z777⟩,⟨Z1538,Z3854,Z1538,Z1538⟩,⟨(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z4075,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,(R Z2615 u179 179)⟩⟩,⟨⟨⟨Z160,(R u60 Z2665 60),Z160,Z160⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u127 Z3260 127),(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1774,Z3957,Z1774,Z1774⟩,(R u37 Z2287 37)⟩,⟨⟨Z480,Z2790,Z480,Z480⟩,⟨Z1305,(R u127 Z3300 127),Z1305,Z1305⟩,⟨Z1870,(R u81 Z3998 81),Z1870,Z1870⟩,Z2387⟩,⟨⟨Z565,(R (R (R u57 Z2929 57) u58 58) u185 185),Z565,Z565⟩,⟨(R u60 (R u28 Z1403 28) 60),Z3613,(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩,⟨Z2016,Z4046,Z2016,Z2016⟩,(R (R Z2461 u44 44) u176 176)⟩,⟨⟨Z787,(R u127 (R u121 Z3038 121) 127),Z787,Z787⟩,⟨(R u127 Z1586 127),Z3918,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2188,Z4112,Z2188,Z2188⟩,(R Z2641 u113 113)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z2679,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3264,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1808,Z3965,Z1808,Z1808⟩,Z2329⟩,⟨⟨Z516,Z2812,Z516,Z516⟩,⟨(R (R Z1337 u89 89) u92 92),Z3321,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u37 Z1911 37),(R u81 Z4010 81),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2400⟩,⟨⟨Z592,(R u121 Z2935 121),Z592,Z592⟩,⟨(R u60 (R u28 Z1410 28) 60),Z3663,(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩,⟨Z2042,Z4056,Z2042,Z2042⟩,Z2541⟩,⟨⟨Z810,(R u57 Z3111 57),Z810,Z810⟩,⟨(R Z1655 u92 92),Z3924,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2217,Z4150,Z2217,Z2217⟩,(R (R Z2646 u83 83) u113 113)⟩⟩,⟨⟨⟨Z459,Z2689,Z459,Z459⟩,⟨(R u21 Z1142 21),Z3278,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1839 u44 44) u164 164),Z3973,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,(R u42 Z2342 42)⟩,⟨⟨Z529,Z2859,Z529,Z529⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z3328,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1959 37),Z4026,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u127 Z2414 127)⟩,⟨⟨(R Z615 u92 92),(R u121 Z2979 121),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1510,Z3752,Z1510,Z1510⟩,⟨(R u57 (R u42 Z2074 42) 57),Z4067,(R u57 (R u42 Z2074 42) 57),(R u57 (R u42 Z2074 42) 57)⟩,(R (R Z2590 u82 82) u113 113)⟩,⟨⟨Z819,(R (R Z3179 u58 58) u190 190),Z819,Z819⟩,⟨Z1724,Z3936,Z1724,Z1724⟩,Z2254,(R u60 Z2655 60)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1882747 ok1882747)
