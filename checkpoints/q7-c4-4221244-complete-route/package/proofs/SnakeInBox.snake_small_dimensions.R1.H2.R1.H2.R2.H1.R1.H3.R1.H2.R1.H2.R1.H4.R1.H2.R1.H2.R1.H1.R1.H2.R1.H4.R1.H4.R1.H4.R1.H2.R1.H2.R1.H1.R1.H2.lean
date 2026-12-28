import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2081021 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 581699) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87421443301511) (lf 139103322218701) (lf 87421443301511) (lf 87421443301511)) (node (lf 3837174991453258285064) (lf 4722875450107657584688) (lf 3837174991453258285064) (lf 3837174991453258285064)) (node (lf 4362543145) (lf 3293515) (lf 4362543145) (lf 4362543145))) (node (node (lf 7231862348606289805445) (lf 1679555) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88521357615255) (lf 4280113054993776934948) (lf 88521357615255) (lf 88521357615255)) (node (lf 15906349229) (lf 958517) (lf 15906349229) (lf 15906349229)) (node (lf 33539064504349) (lf 1335380) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 92919001325703) (lf 5436465223) (lf 92919001325703) (lf 92919001325703)) (node (lf 123708011454623) (lf 7047028777) (lf 123708011454623) (lf 123708011454623)) (node (lf 106114751766697) (lf 140754468831452) (lf 106114751766697) (lf 106114751766697)) (node (lf 139101174472885) (lf 1597526) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 29139004465171) (lf 4280059003001081724948) (lf 29139004465171) (lf 29139004465171)) (node (lf 88255274414894044026257412) (lf 139104396091597) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103366241058964) (lf 141304224686305) (lf 103366241058964) (lf 103366241058964)) (node (lf 12953575599) (lf 1925206) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 1597573) (lf 125907840344261) (lf 1597573) (lf 1597573)) (node (lf 720660063086346376) (lf 52232641437727) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8560118005452542083208) (lf 9445818464107209818288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115288703129) (lf 3252619) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 4764917767) (lf 1925327) (lf 4764917767) (lf 4764917767)) (node (lf 35736342749213) (lf 495453140528414758) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819243183) (lf 7852564565) (lf 12819243183) (lf 12819243183)) (node (lf 68723839311925) (lf 11274993704) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 110511187370117) (lf 1712209) (lf 110511187370117) (lf 110511187370117)) (node (lf 123708011454621) (lf 132506789159081) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607913) (lf 2105473) (lf 132504104607913) (lf 132504104607913)) (node (lf 139100905971885) (lf 704596) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 29139004465157) (lf 712777) (lf 29139004465157) (lf 29139004465157)) (node (lf 125906229502117) (lf 9298240007368015970476) (lf 125906229502117) (lf 125906229502117)) (node (lf 279253966913847318) (lf 3252619) (lf 279253966913847318) (lf 279253966913847318)) (lf 1581121))) (node (node (node (lf 1597587) (lf 56630687899719) (lf 1597587) (lf 1597587)) (node (lf 828750302635262088) (lf 140752589652128) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1417261) (lf 958515) (lf 1417261) (lf 1417261)) (node (lf 105565532782744) (lf 109961363914776) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 10134610055) (lf 5436448837) (lf 10134610055) (lf 10134610055)) (node (lf 35736342700049) (lf 7047274597) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737416572945) (lf 8389615675) (lf 35737416572945) (lf 35737416572945)) (node (lf 68723570810909) (lf 12080300084) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 86321394720901) (lf 132506252353743) (lf 86321394720901) (lf 86321394720901)) (node (lf 303139) (lf 1941613) (lf 303139) (lf 303139)) (node (lf 3691405331) (lf 8657969217) (lf 3691405331) (lf 3691405331)) (node (lf 35738356244535) (lf 876628) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 99516071190661) (lf 696345) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239321546759) (lf 62129856897071) (lf 30239321546759) (lf 30239321546759)) (node (lf 3825655861) (lf 3178789) (lf 3825655861) (lf 3825655861)) (lf 4722659250934311747632))) (node (node (node (lf 2483200005) (lf 8560226109437932765320) (lf 2483200005) (lf 2483200005)) (node (lf 837756402579759250) (lf 6913040483) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7315234853) (lf 679987) (lf 7315234853) (lf 7315234853)) (node (lf 12685107355) (lf 10469687324) (lf 12685107355) (lf 12685107355))) (node (node (lf 22541129293831) (lf 15906480325) (lf 22541129293831) (lf 22541129293831)) (node (lf 88521357598865) (lf 7047274569) (lf 88521357598865) (lf 88521357598865)) (node (lf 106114751783081) (lf 4722929499901061333052) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472891) (lf 12885606464) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1543675923) (lf 123709085524113) (lf 1543675923) (lf 1543675923)) (node (lf 29140078370853) (lf 68726792429645) (lf 29140078370853) (lf 29140078370853)) (node (lf 4279896855820162596884) (lf 17249050817) (lf 4279896855820162596884) (lf 4279896855820162596884)) (node (lf 34638307647519) (lf 15033172054) (lf 34638307647519) (lf 34638307647519))) (node (node (lf 47832446984211) (lf 68725718605909) (lf 47832446984211) (lf 47832446984211)) (node (lf 95668720124038) (lf 132507191861423) (lf 95668720124038) (lf 95668720124038)) (node (lf 3825655849) (lf 3244331) (lf 3825655849) (lf 3825655849)) (lf 106115557171361)))) (node (node (node (node (lf 1106053) (lf 1614019) (lf 1106053) (lf 1106053)) (node (lf 86871553228934) (lf 123709890863261) (lf 86871553228934) (lf 86871553228934)) (node (lf 3837174995301750325256) (lf 4722875449008145956912) (lf 3837174995301750325256) (lf 3837174995301750325256)) (node (lf 4362543129) (lf 3178833) (lf 4362543129) (lf 4362543129))) (node (node (lf 1105927) (lf 1794253) (lf 1105927) (lf 1105927)) (node (lf 855771900802187414) (lf 129757943210148) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15906218125) (lf 8389566565) (lf 15906218125) (lf 15906218125)) (node (lf 68723570860061) (lf 704547) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 110511187370119) (lf 7449747535) (lf 110511187370119) (lf 110511187370119)) (node (lf 106113677893785) (lf 132506789388489) (lf 106113677893785) (lf 106113677893785)) (node (lf 132503030833321) (lf 140754468831420) (lf 132503030833321) (lf 132503030833321)) (node (lf 106115557073053) (lf 13422461000) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 46732801122323) (lf 423386199232135190) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517413531813) (lf 139104396091565) (lf 99517413531813) (lf 99517413531813)) (node (lf 279253966913945638) (lf 141304224555201) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 12953575583) (lf 16107044950) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 1335431) (lf 125907571875973) (lf 1335431) (lf 1335431)) (node (lf 828750302635278484) (lf 1843297) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8560118009301034107016) (lf 9445818464106941382832) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 101716973658265) (lf 3187075) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 4765048839) (lf 1794243) (lf 4765048839) (lf 4765048839)) (node (lf 35736342749201) (lf 468430992672604198) (lf 35736342749201) (lf 35736342749201)) (node (lf 1450033) (lf 7852564533) (lf 1450033) (lf 1450033)) (node (lf 68723839311917) (lf 11275124776) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 110511187435657) (lf 101553310987325458780586000) (lf 110511187435657) (lf 110511187435657)) (node (lf 123705863905425) (lf 893035) (lf 123705863905425) (lf 123705863905425)) (node (lf 132503030800529) (lf 8658067569) (lf 132503030800529) (lf 132503030800529)) (node (lf 139100905971869) (lf 15033172052) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 46732801187861) (lf 712729) (lf 46732801187861) (lf 46732801187861)) (node (lf 125906229436549) (lf 9298226494919463764140) (lf 125906229436549) (lf 125906229436549)) (node (lf 1515577) (lf 3293443) (lf 1515577) (lf 1515577)) (lf 35738356260897))) (node (node (node (lf 873787397950718084) (lf 98530627489893313900199942) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815008792731) (lf 1153045214430625952) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288703013) (lf 1007715) (lf 3288703013) (lf 3288703013)) (node (lf 1531963) (lf 10201235480) (lf 1531963) (lf 1531963))) (node (node (lf 11208417415) (lf 6241787981) (lf 11208417415) (lf 11208417415)) (node (lf 87046200935750735069642768) (lf 57731273498665) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 62126769446953) (lf 2072701) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723570745373) (lf 688182) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 87420906365063) (lf 123709085556937) (lf 87420906365063) (lf 87420906365063)) (node (lf 1351843) (lf 68727060930661) (lf 1351843) (lf 1351843)) (node (lf 1482805) (lf 8657838145) (lf 1482805) (lf 1482805)) (node (lf 35738356211759) (lf 1925204) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1237015) (lf 598041) (lf 1237015) (lf 1237015)) (node (lf 56628540153895) (lf 13503516619794991923246) (lf 56628540153895) (lf 56628540153895)) (node (lf 35737953558569) (lf 3227941) (lf 35737953558569) (lf 35737953558569)) (lf 4722659250934311747616))) (node (node (node (lf 13221568645) (lf 1044949476249747592) (lf 13221568645) (lf 13221568645)) (node (lf 88521223397525) (lf 1876069) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685025453) (lf 1024117) (lf 12685025453) (lf 12685025453)) (node (lf 104466222637210) (lf 10603888670) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 22541129293829) (lf 15906611405) (lf 22541129293829) (lf 22541129293829)) (node (lf 106113677910169) (lf 7047274537) (lf 106113677910169) (lf 106113677910169)) (node (lf 132503030849705) (lf 4722929499901061201980) (lf 132503030849705) (lf 132503030849705)) (node (lf 103916399665309) (lf 688195) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 10403094675) (lf 132505178546321) (lf 10403094675) (lf 10403094675)) (node (lf 55528894308389) (lf 139104396091621) (lf 55528894308389) (lf 55528894308389)) (node (lf 103366442524836) (lf 17248952545) (lf 103366442524836) (lf 103366442524836)) (node (lf 106115691405471) (lf 15301640278) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 47832447049751) (lf 68725718556701) (lf 47832447049751) (lf 47832447049751)) (node (lf 1384489) (lf 1974385) (lf 1384489) (lf 1384489)) (node (lf 35737953542185) (lf 3309867) (lf 35737953542185) (lf 35737953542185)) (lf 9445602264933595545760)))) (node (node (node (node (lf 1204357) (lf 1613893) (lf 1204357) (lf 1204357)) (node (lf 101715631349909) (lf 139103322218653) (lf 101715631349909) (lf 101715631349909)) (node (lf 3837174995301750308872) (lf 132507192107185) (lf 3837174995301750308872) (lf 3837174995301750308872)) (node (lf 3825541145) (lf 3318163) (lf 3825541145) (lf 3825541145))) (node (node (lf 4764803079) (lf 1925325) (lf 4764803079) (lf 4764803079)) (node (lf 855771900802154638) (lf 1062977070777794724) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228259887) (lf 8389566549) (lf 4228259887) (lf 4228259887)) (node (lf 35738221977645) (lf 1335382) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 110510650499205) (lf 7449731143) (lf 110510650499205) (lf 110510650499205)) (node (lf 123705863938201) (lf 132506789388457) (lf 123705863938201) (lf 123705863938201)) (node (lf 106114751766673) (lf 140754468700348) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472877) (lf 13422477384) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 29139004497941) (lf 712789) (lf 29139004497941) (lf 29139004497941)) (node (lf 125906229469349) (lf 139104127590573) (lf 125906229469349) (lf 125906229469349)) (node (lf 279253966913945622) (lf 141303419248833) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 12819325087) (lf 16912449622) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1597575) (lf 1026932878448541828) (lf 1597575) (lf 1597575)) (node (lf 828746454143238280) (lf 140752589652176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 10994736881380318609442) (lf 9445818463007429755056) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 106115288604825) (lf 9664364560) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 10134560903) (lf 1925339) (lf 10134560903) (lf 10134560903)) (node (lf 53330676293663) (lf 495453140528185382) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737416622097) (lf 7852433461) (lf 35737416622097) (lf 35737416622097)) (node (lf 68723839311901) (lf 131952670539816) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 110512261177481) (lf 123709085573321) (lf 110512261177481) (lf 110512261177481)) (node (lf 123708011454617) (lf 909419) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084346957107568115856) (lf 8658067521) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7084401006900703232156) (lf 15301640276) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 99516071190675) (lf 794709) (lf 99516071190675) (lf 99516071190675)) (node (lf 8412490009117514285188) (lf 1957999) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953558581) (lf 3350935) (lf 35737953558581) (lf 35737953558581)) (lf 35738356162593))) (node (node (node (lf 1409359877) (lf 98531217785703672605851654) (lf 1409359877) (lf 1409359877)) (node (lf 120407194837147) (lf 140752589553824) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094042157) (lf 1007667) (lf 4094042157) (lf 4094042157)) (node (lf 4228358203) (lf 10201251864) (lf 4228358203) (lf 4228358203))) (node (node (lf 13356032135) (lf 14832771277) (lf 13356032135) (lf 13356032135)) (node (lf 88521357631641) (lf 7584161895) (lf 88521357631641) (lf 88521357631641)) (node (lf 62125695639569) (lf 68726792364093) (lf 62125695639569) (lf 62125695639569)) (node (lf 106115557187765) (lf 704566) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 7674638256168252850312) (lf 132505178579145) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1368227) (lf 68727060930637) (lf 1368227) (lf 1368227)) (node (lf 4279914871868140961828) (lf 17249050865) (lf 4279914871868140961828) (lf 4279914871868140961828)) (node (lf 35738356211743) (lf 16107044948) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 30238650343447) (lf 14765744282) (lf 30238650343447) (lf 30238650343447)) (node (lf 56628540203047) (lf 16175194319) (lf 56628540203047) (lf 56628540203047)) (node (lf 35737953558553) (lf 3309861) (lf 35737953558553) (lf 35737953558553)) (lf 4722659250934043246624))) (node (node (node (lf 11074183301) (lf 1044949476249731208) (lf 11074183301) (lf 11074183301)) (node (lf 103914654638235) (lf 4280131071041755430980) (lf 103914654638235) (lf 103914654638235)) (node (lf 15906250925) (lf 958565) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 10603905054) (lf 1548349) (lf 1548349))) (node (node (lf 40134926016521) (lf 15906480269) (lf 40134926016521) (lf 40134926016521)) (node (lf 123705863954585) (lf 7047258153) (lf 123705863954585) (lf 123705863954585)) (node (lf 106114751783057) (lf 4722929499900524331068) (lf 106114751783057) (lf 106114751783057)) (node (lf 139100906021045) (lf 1597524) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10403111059) (lf 132506252353681) (lf 10403111059) (lf 10403111059)) (node (lf 55528894341157) (lf 132507057823949) (lf 55528894341157) (lf 55528894341157)) (node (lf 103366442524820) (lf 17248952513) (lf 103366442524820) (lf 103366442524820)) (node (lf 12953575611) (lf 835670) (lf 12953575611) (lf 12953575611))) (node (node (lf 47832446984199) (lf 139103322218715) (lf 47832446984199) (lf 47832446984199)) (node (lf 22542605918217) (lf 4722875450107926216784) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362543157) (lf 3326251) (lf 4362543157) (lf 4362543157)) (lf 9445602264933327044768)))) (node (node (node (node (lf 1335429) (lf 55531042054213) (lf 1335429) (lf 1335429)) (node (lf 6789122479188201341064) (lf 52232909938719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6789194545579406164104) (lf 9445818464107210014928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288703145) (lf 3342703) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 2617434119) (lf 1695939) (lf 2617434119) (lf 2617434119)) (node (lf 1318945) (lf 495453140528414790) (lf 1318945) (lf 1318945)) (node (lf 11879702695) (lf 8389566517) (lf 11879702695) (lf 11879702695)) (node (lf 35738221977629) (lf 11274977320) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 92919001325701) (lf 16040714439) (lf 92919001325701) (lf 92919001325701)) (node (lf 123705863938193) (lf 128108474212521) (lf 123705863938193) (lf 123705863938193)) (node (lf 132504104607917) (lf 17181819070) (lf 132504104607917) (lf 132504104607917)) (node (lf 103915996946589) (lf 13422608456) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 46732801155093) (lf 794711) (lf 46732801155093) (lf 46732801155093)) (node (lf 125905424130181) (lf 8855504637150434525356) (lf 125905424130181) (lf 125905424130181)) (node (lf 252231819058266134) (lf 3227907) (lf 252231819058266134) (lf 252231819058266134)) (node (lf 12819226783) (lf 16107044966) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 1335443) (lf 1630279) (lf 1335443) (lf 1335443)) (node (lf 828750302635278472) (lf 123709823778976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1053944579064430754) (lf 1007733) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 105565532881064) (lf 9664380944) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 11208302727) (lf 1053962173398220994) (lf 11208302727) (lf 11208302727)) (node (lf 35736342732817) (lf 1908841) (lf 35736342732817) (lf 35736342732817)) (node (lf 62126769446957) (lf 8389615707) (lf 62126769446957) (lf 62126769446957)) (node (lf 33538661785629) (lf 12080283700) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 110512261243017) (lf 132505178595529) (lf 110512261243017) (lf 110512261243017)) (node (lf 7084274890716363292816) (lf 1941739) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 3691421747) (lf 70926889525313) (lf 3691421747) (lf 3691421747)) (node (lf 1564735) (lf 835668) (lf 1564735) (lf 1564735))) (node (node (lf 99516339658901) (lf 696393) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239724216359) (lf 62129856897103) (lf 30239724216359) (lf 30239724216359)) (node (lf 31339772813353) (lf 3293473) (lf 31339772813353) (lf 31339772813353)) (lf 2398355985748246003744))) (node (node (node (lf 2483101701) (lf 1646665) (lf 2483101701) (lf 2483101701)) (node (lf 120409073901723) (lf 1153045214430625952) (lf 120409073901723) (lf 120409073901723)) (node (lf 7315267629) (lf 811059) (lf 7315267629) (lf 7315267629)) (node (lf 12819341499) (lf 10469670940) (lf 12819341499) (lf 12819341499))) (node (node (lf 1122313) (lf 15906513101) (lf 1122313) (lf 1122313)) (node (lf 123705863954589) (lf 62129454243881) (lf 123705863954589) (lf 123705863954589)) (node (lf 62126769446929) (lf 4722929499901061333084) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115557187741) (lf 12885590080) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638256168252833928) (lf 132506252353737) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351717) (lf 68727060930605) (lf 1351717) (lf 1351717)) (node (lf 4279914871868140961812) (lf 17249050849) (lf 4279914871868140961812) (lf 4279914871868140961812)) (node (lf 34638576148511) (lf 16912449620) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 47832447000599) (lf 1810525) (lf 47832447000599) (lf 47832447000599)) (node (lf 56628540137479) (lf 16175194287) (lf 56628540137479) (lf 56628540137479)) (node (lf 4362543159) (lf 3162411) (lf 4362543159) (lf 4362543159)) (lf 4722659249834531618848))) (node (node (node (lf 13221666949) (lf 12175328519692063703106) (lf 13221666949) (lf 13221666949)) (node (lf 1302559) (lf 4280131071041755430948) (lf 1302559) (lf 1302559)) (node (lf 15906218149) (lf 958549) (lf 15906218149) (lf 15906218149)) (node (lf 68723839311931) (lf 688163) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 84122371432583) (lf 1695823) (lf 84122371432583) (lf 84122371432583)) (node (lf 123705863954577) (lf 7584161833) (lf 123705863954577) (lf 123705863954577)) (node (lf 132504104607919) (lf 4722929496601989447740) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557138605) (lf 704579) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1220629) (lf 51132995510293) (lf 1220629) (lf 1220629)) (node (lf 88255274378863047984037892) (lf 132507057823917) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101167217803412) (lf 17248821441) (lf 101167217803412) (lf 101167217803412)) (node (lf 106115691307167) (lf 876630) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 87421443301523) (lf 123709890977949) (lf 87421443301523) (lf 87421443301523)) (node (lf 3837174995301750325284) (lf 4722875450107926216752) (lf 3837174995301750325284) (lf 3837174995301750325284)) (node (lf 3825639465) (lf 3342663) (lf 3825639465) (lf 3825639465)) (lf 9445602263833815416992)))))
set_option maxRecDepth 65536 in
private def p2081021 : Prog := (q (q (q (q (q (q (q (q (w 0xfa605481d503e5 0xf241f5c2670795 0x9b413283d887db 0x784087426d87da) (w 0x16c04c41dd83ba 0x53c0b2405b8136 0x4a1f6c07b0137 0xf321f7c07f0102)) (q (w 0xfc61ea83d705b6 0x43a1f9c0bd011d 0xa9a0edc1db03be 0xd7c14841df8532) (w 0xfde0b8815887eb 0x43a1fcc3570689 0xf4c0ee43fb8282 0x53c1fb43fd8742))) (q (q (w 0xdec1c2838087ef 0xdf21ffc10d043e 0xd121b6c10d06da 0x62c1d841cb8396) (w 0xc841fb437d8752 0xf2c06683b687ef 0x100e06683b88803 0x432202c2db060d)) (q (w 0x2f414a437b86f6 0x72e14281ca880f 0xc3211cc239060d 0xe72204c2e30286) (w 0x102e1d283c107de 0xef41d083ef0735 0xde41c4836687df 0x724087440d8002)))) (q (q (q (w 0x53c0aa440f837a 0x104e0a781628823 0x474183441582da 0x47618382eb0616) (w 0xbae1b483670001 0x4321b3c40d0219 0xc5c0b1436986f2 0x1036189829c86f3)) (q (w 0x43a20bc1b5021d 0x5a20ddc1c70376 0xc5419d41c783aa 0x75420a441982ae) (w 0x106e0278090882b 0x4f420bc1bf082d 0x77209ec1fd03f6 0x5160fd81ff028a))) (q (q (w 0x6de0db81c3021d 0x7f2017c02f011d 0x94c14b41c3827e 0x51c0ed441d8502) (w 0xce220fc1fb03fe 0x9941c9442185a6 0x24c0cd4423872a 0xb0415d83c68127)) (q (w 0xf1e16d83428337 0xecc212c2650769 0xeda214c179084f 0xa64154442b84ca) (w 0x10ae21583b8885b 0x1600280030105 0x10be1c6813507a9 0x76e06081db03f9))))) (q (q (q (q (w 0x10c60e281b9021d 0x10ce0df814703fd 0x3e2101c2030419 0xb3c17340d581aa) (w 0x83616782e881f3 0x84a069c0d301d9 0x80410a40ed8402 0x84e16682f28403)) (q (w 0x38206fc0d101bd 0x1ec0e340d181a2 0x61b5800081c3 0x87a086c3770219) (w 0xe2c08642158702 0x87e1c48372821b 0x2167c38506dd 0xe1410a4001870a))) (q (q (w 0x89e1138012842b 0x4a110c2210025 0xef4009422b8456 0x4e1e0801285cf) (w 0x8ba008c011045d 0x3411740098012 0x8be1d082e6801b 0xfb2009c3a50025)) (q (w 0x1ec0b242e783aa 0xc8c21042e983aa 0x3e4090834485e7 0x5c40a781568243) (w 0x99413483c286d7 0xc7c18e83cc86df 0xa24143821486e7 0xd4409b81f4842b)))) (q (q (q (w 0xdde0bb83e8850f 0xb9a090c1210681 0x7840fe438182da 0x7600e815a83c3) (w 0x56c11d811f01f1 0x10b208fc343068a 0x4cc0fb438581e6 0x5960a881648713)) (q (w 0xc0207cc23b01f1 0x14c052423b85da 0xe2e07982aa814b 0x15a1dec0f102cd) (w 0xcea022c051008a 0x58a028c1a30662 0x103419b4057824a 0xaaa0d1c2d90462))) (q (q (w 0xa6414f40298052 0xa2155c31d0463 0xa6414e4027804e 0xb6620683388053) (w 0xd0a069c2e301a5 0x7260e482e385c6 0xcea198c3550689 0xd540e443c1865e)) (q (w 0x2400680128393 0xb8a1f0c3e10022 0x43a206c10f081e 0x5720a3c147027e) (w 0x34c0ad401d803a 0x3b200ec343003a 0x3d40b1402b8056 0x6b41cb40d383a6)))))) (q (q (q (q (q (w 0x1d603a81c681db 0x24207ac24d0529 0xea20e3c04900e2 0xd02210c3a704ca) (w 0xb74186442d85b6 0x206040808e886b 0x7ea01fc03f0172 0x47a21bc43303ba)) (q (w 0xb4048401d803a 0x95c14a44398116 0x10f617b83468877 0xa321fac0cd07e9) (w 0xd541a0443f84ae 0x110e1ab83408883 0x11161df82650775 0x55a223c2f5068d))) (q (q (w 0x53c0d3c06b034e 0x112e18f81770893 0xd0a226c04f0119 0xfe2227c2e5038a) (w 0x4c40fa43f9850a 0x92413b828e88a3 0x114e0a5830a851f 0x53c193816d02ad)) (q (w 0xd8c066829082db 0x48e091820c88ab 0x83603980370111 0x55222bc1330601) (w 0x93c18544598352 0x117617a830688b7 0x87222fc07302cd 0xb6c220421d84ae)))) (q (q (q (w 0x6c00f808c8883 0x394036815e8037 0x24008822e803f 0x24a046c3d3001a) (w 0x1c4117409383ca 0x1641b3446180da 0x58c069816703a2 0x118e072815a81a7)) (q (w 0x8021fdc13907f5 0x2a40f942418482 0x9941cf4465835a 0x32c02a439f8746) (w 0x97414a43a384ba 0x3340fe425d8196 0x105c0ee81c288cf 0x116a0e1c4370866))) (q (q (w 0x13c044443785ea 0x31c12c804488b7 0x48e11e8122808b 0x1d211ec359089d) (w 0x62c00f407582ea 0x5d615882aa803f 0xb620e1c35d0385 0xc8c0d142ab8646)) (q (w 0xb6615983848347 0x68a191c32106d5 0x9c1b341a38466 0x554092819500b2) (w 0x104c0b380ff02b2 0x9e1cf80f3029e 0x9c07f811502a9 0x562013c0f3029e))))) (q (q (q (q (w 0x11140a78027002a 0x9e1bc82a8802b 0x16603c815102cd 0xd0208ac37101a1) (w 0xbaa092c12105ca 0xe7c0004151873e 0x5661cf837a8003 0xda20cac39f06d9)) (q (w 0xe7c08642e5873e 0xbae1cf83fe821b 0xdd2069c39f01a5 0xaa21b3c0df0002) (w 0xe5a1b4c167062e 0xd9a032c06700ca 0x19e0aa81570032 0xd9e13d806b0831))) (q (q (w 0xf220d3c32d034d 0xdae1b783c504de 0x40a1b6c26507a5 0xdb41f0437581e6) (w 0x8961168229044a 0x5fc0a780f302c5 0x26e0b8809a8453 0x1082116c17906e9)) (q (w 0xcc017436d8852 0x87e10f82e4805f 0xbaa1bac195070d 0x6740f742eb85e2) (w 0xb94078815083df 0xdee09981f086f3 0xe160d5812f03e1 0xb5419b823305f9)))) (q (q (q (w 0xc4e18982a885fb 0x36c14c80150201 0xc7c13c83c0802b 0xe1e07980e081b7) (w 0xe7e16d82c30619 0xab219bc315066d 0x1e40b242ad81e6 0x59611281dc80f3)) (q (w 0x6ea087c225021d 0x89420b41bb844a 0x6de11281b683bb 0x107a08ec2250239) (w 0x8940ed43c1844a 0xf4e112843083b7 0x4f21ffc225081d 0x894004413d844a))) (q (q (w 0x51611281448013 0x42006c2250019 0x8942064011844a 0x51e1128146881b) (w 0xfea0e1c2250385 0x4640684225844a 0x35c09580fe87f7 0x104e0e98158881f)) (q (w 0x7fc20bc1bf02c9 0x5940fd441983fa 0x106409c814103ba 0x13c164821c83bb) (w 0x7fc0a081648833 0xb7c151441f83f6 0x59411281fc8547 0xd6420f81c50372))))))) (q (q (q (q (q (q (w 0x79c21e41b9819a 0x43a0fec3ff038b 0x6a419f41e783ce 0x19c08981f0844b) (w 0xa64150406782aa 0xd6617683468543 0x7f61aa81fd0661 0x43a198c35f03b9)) (q (w 0x37a20fc13b0286 0xbb40ef40df86e2 0x107c17b830883bf 0xd0c11a81bd07fe) (w 0xc2a0dec2e10682 0x55211ac2570592 0x8206ec1a501ba 0x43a010c2a50246))) (q (q (w 0xd8421640938126 0x10640de82028247 0xffc231415586ae 0xb1c084810b024e) (w 0x420d2c0e5009e 0xbfa008c27f0506 0x6a101c3030486 0x8241524005800a)) (q (w 0x79420f401b85ba 0x35609380d48413 0x562093c037011d 0x6dc0ff4243859e) (w 0x74420941ff8186 0x8f611e8164854b 0xb3e1d582bf07cd 0x43a16ec257073d)))) (q (q (q (w 0xacc118439f83ca 0x79e0f281e68463 0xa5a090c2370241 0x4841a04237818a) (w 0xa5e17782ea8243 0xb7200dc2c30035 0xaec11642dd86c2 0xbae1a78384845b)) (q (w 0x24a06ec32b01b9 0x61c19840938376 0x61e0c381dc8377 0x6f20eec3270449) (w 0x62c0d241bd86aa 0x8961938366834b 0x89214bc2cd052d 0xbe418542258362))) (q (q (w 0x8241a3424f849e 0x3fa104c2f5086e 0xdd410942b7856e 0x55400284188427) (w 0x25604a80a2800b 0x160c581a50009 0xeb205bc0b70525 0x10ea0aac2b50576)) (q (w 0xffc1a241a5817a 0xd840d280048527 0x1c005822e800b 0xa0404641a5801e) (w 0x4a408742ef84fa 0xc2e142839685f3 0x6860d081af02b1 0x9940d7c26b0725))))) (q (q (q (q (w 0x1f603e83bc8657 0x68403080690001 0x53c079816680d3 0xcc60b883ec8343) (w 0x111a0bac0d702e9 0xf4c1a241e583ca 0xdd60f1844686cf 0x520dcc18d0371)) (q (w 0x70400e401581e6 0x7040c481ae8383 0xf440bc8015075e 0xe9c1e682bd06e6) (w 0x7061328349079e 0xeca15ec26507d5 0xf4a0e0c2650382 0x7041e382dd027e))) (q (q (w 0xdbc13283a10692 0xbbc22a413f857a 0xda216ec0cd01ea 0xb741c9807706b2) (w 0xafc11e83cf01e6 0xe9c1b783a10692 0x4fc1ea82bd06da 0x9941d981c104ca)) (q (w 0x101c173839a80ef 0xf5412b836d0692 0x99403b83b706a2 0x9940d782bd06de) (w 0xbbc0f2840c827f 0xe1c1cd81fd038a 0xf5409f83af079e 0xe9c1d0834906a2)))) (q (q (q (w 0x1dc1db82bd06da 0x1de13283b304ca 0xc1c09fc2f505dd 0xfc422082570586) (w 0xd24199835107aa 0xbbc1b341c18536 0x52411a843705ee 0xe6a0f2c2c90742)) (q (w 0x10fc15e423d8702 0x8f214dc34906de 0xe8414d82ef0412 0x1dc0f283b70592) (w 0x9941a4836f057a 0x6ba0f2c2650766 0xe840f283af000a 0x99403b82bd06de))) (q (q (w 0xedc0dc81ae800b 0xe8400283d506a2 0x161328077057a 0x1de22381c5073d) (w 0x7dc0f9812f0549 0x6e60778378825f 0xf040ed81b5028d 0x27404c41478866)) (q (w 0x176050805d0332 0x2861e182730725 0x60c09b835103ed 0xe3c0c1c39507c6) (w 0x2f419582570772 0x67414680bf014e 0x9f41a282910182 0x6740c140bf86d6)))))) (q (q (q (q (q (w 0x95c13280a7068a 0x60e13e8291051a 0x7c0dac36d03ed 0x6740cc8099039a) (w 0x7a41a28121024a 0x9f411183e306a2 0x95c13280c5014e 0x60c1f1813704ea)) (q (w 0x95c13280bf0522 0xa4204cc27d051a 0xe52092c27d0806 0x736132818384e2) (w 0xe3c1328099024a 0x99413e828d04b2 0x9bc1c8409986d6 0x66402d412584e2))) (q (q (w 0x4dc0e081f680b7 0x29c0b581f9076e 0x6d20b5c19d071a 0xedc22681370382) (w 0x6661c680a7019e 0x6d61c9826b0791 0x16c0b5819908aa 0xa4413a805d013a)) (q (w 0x26412c83d5017e 0xa341b582570242 0x16e13e8345033a 0x1761d782650761) (w 0xe9404cc265045d 0x1e00780070016 0x232005c2070051 0xcda014c3e104ca)))) (q (q (q (w 0xc3c19f408d8622 0x6dc0fd409d867a 0x9941e540bf8192 0xc6c0be84588193) (w 0x6a41a781f08243 0x66613281a482d7 0x63a0d2c355078d 0x16a0dbc08b08b6)) (q (w 0x9941d2405b86ae 0x76e1af82948383 0xae154802b054d 0x884113809907c1) (w 0xce204cc0070456 0x1c400941b38366 0x5dc1da406d80da 0x104023801283cb))) (q (q (w 0x4c405581f68027 0x11e09982b68083 0xbca0b5c13302d5 0x53c09041f9862a) (w 0x3f422f80888243 0x2ac22840fd806e 0x30c0f081fe83f7 0x78612a84348187)) (q (w 0x7fe12d82c908a5 0x46e0cb811b05f1 0xf8a076c0ed076d 0x81e1ea819784ca) (w 0x8261f183510771 0xff2050c1250141 0xb3a092c1650382 0xd741ba415582aa))))) (q (q (q (q (w 0x7061aa82e282cb 0x2a0f0c2c303c1 0xd940a3400b8652 0x561598014828f) (w 0x8861b280cd0875 0x47205bc27f016d 0x2404c411d8472 0x88e1ad84068013)) (q (w 0x3fa089c113053d 0x9941e7405780ae 0xd34112422787ba 0x25605a8094844b) (w 0xc84208806907ed 0x9941eb406982e2 0x4a40a640b587ca 0x5360ea81fa8253))) (q (q (w 0x4720fdc2570445 0x43208ec20f03be 0x2ac143410d83a6 0x7540fa40ab83aa) (w 0x83e1b0840483bf 0x70a02bc0ef00ad 0xc8c1da41c38312 0x9b41a4843a8457)) (q (w 0x3d4014422f86d6 0xf9407ac41d00b6 0x9b411783e30696 0xdaa117c34906d6) (w 0x9c41e442398876 0xc1c17a83e0847b 0xb6c12b827d0502 0xae41ed83c50246)))) (q (q (q (w 0xc2212ac2af0562 0xbd412883470236 0xf1c13e828107c2 0x48e1d2812305b6) (w 0xc8a0e1c1c300b9 0x103c0f0426f8362 0x3340c141e18036 0x9ce13683c9045e)) (q (w 0xf9414082e10681 0xee41a983d9069a 0x9d61a482730412 0x9f41a383050681) (w 0x56a143c44707c2 0xf6c02e837d02ea 0xd0c16883dd0246 0x79c0a580cf01f6))) (q (q (w 0xa1c08d83f90382 0x8241a683e504ea 0xd4c1ec83a50692 0x33e11782730772) (w 0x74094825d0321 0xe64224805d019e 0xf241fc81c1076a 0xe9413a82870236)) (q (w 0x48c1ed831d03ca 0xd341f2835307b2 0xd2413982090772 0x5840428190819f) (w 0xb4411880d7003a 0xf7409183db0686 0xee405381ef0752 0x9f414083e0803b)))))))) (q (q (q (q (q (q (q (w 0x79c0fe8447010b 0x7208dc1c9074a 0xf6c117831d03ca 0x46c1ce81d50246) (w 0xd341f2835307b2 0x9cc1dc83490412 0x4a60f78344803b 0xf8417a823506d5)) (q (w 0x6f4094814b84fa 0x79405383a5003a 0xe740ea80cf045e 0xf941a983d90236) (w 0xee41a48209069a 0x52c1f2401d84e6 0xee41a983d9069a 0x33c1a482730412))) (q (q (w 0x8d400583c48253 0xa4c1a082f705a2 0x95409183db0252 0xd241a983d907ba) (w 0xf941d281bd019e 0x9cc10483b9069a 0xe52005c05d0792 0x3cc1c780cb00ea)) (q (w 0x7400583a90262 0x46c1ce822f07ba 0xf941a983d900ba 0x9cc10483b9069a) (w 0x69a005c3b50692 0x53c13983b903ca 0x3140c1400b8016 0xd4c1ec800b0732)))) (q (q (q (w 0xf2411782730772 0x10c040400b876a 0x7403f8098803b 0x1d6135823c803b) (w 0x1fe1cc8265072d 0x4f2040c1ab0329 0xe6204cc145082e 0x22067c3b9035a)) (q (w 0xa0c008827f001a 0x3612980288013 0xaac0ab825f0139 0x8cc14b4011864e) (w 0x4208dc2ff0606 0x11a008c2d303f2 0x744086404781e6 0x3a40df815a821b))) (q (q (w 0x4a602f826e81d3 0x172037c06f00b9 0x38c02e413d8312 0x5160ad805c81c7) (w 0x1720a5c15f00b9 0x58402e415b82ba 0x1c6038805c82bb 0x1720afc18b00b9)) (q (w 0x3ac02e40e581ca 0x5860a9818e81d7 0x17208fc11f00b9 0x71c02e41758396) (w 0x62e230805c8313 0x17200fc01f00b9 0x6ec02e40938126 0x61e0c3805c831f))))) (q (q (q (q (w 0x6da0a3c14700b9 0x1b402e415382a6 0x26604c805c80db 0x1b202ec0e900b9) (w 0x3a6045808f0086 0x64615f81350209 0xb4c092805d07b5 0x21417680b5068e)) (q (w 0x92412683030602 0xe3c09a83f5052a 0x4f41d482bf0132 0xf8c1af818706d6) (w 0x9c41ca80cd074a 0x8aa02ec2730792 0x1fc05a81b100d6 0xa541268009010a))) (q (q (w 0x3341b5835f07ea 0x1741e48271072a 0x9c41ca836b0442 0xcb41e440098792) (w 0x3202ec05f02ae 0x67c040400d849a 0xb5c10f83fa8103 0x4ec127413585a6)) (q (w 0xc941a7833a8277 0xc5c1c54157835a 0x45c089416382c6 0x53c0b881668227) (w 0x58e0798162822f 0x58c0e783590559 0x26609e809882c7 0xe720b8c00904d9)))) (q (q (q (w 0x43406f41b183aa 0x6de14b831281bf 0x5120ddc0d70295 0x6941f141bd81ca) (w 0x2c0ea81f50266 0xed41cc80a903ca 0x33c1f281bd0752 0x6740f4815b00de)) (q (w 0x6f60378090834b 0x102c1ce83f304d9 0x1b402181a500e2 0x10e1b5819d02b6) (w 0xf8a0adc03f071d 0x4ac09b810b058a 0x73c052838e834b 0x7dc0f880a7015e))) (q (q (w 0x56a052c1e50016 0xe6420580a5034a 0x10c037807100da 0x27c00f801301ca) (w 0xe6204fc0e50296 0x29c054808700de 0x7cc0ea83b4814b 0x10c0f2800b014a)) (q (w 0x27c1ce801f0026 0x4ac0ea81f0814b 0x20c0198107076a 0x4c04f839d014a) (w 0x79400580e5003e 0xe8c1ec40138086 0xe3c09580ad07c6 0x1040f881f306f6)))))) (q (q (q (q (q (w 0xc4016840b03aa 0xe0f2800b0006 0xed4001806d0295 0xe00983a90086) (w 0xea41da80f307b9 0x1cc0f281690026 0xc075840b03aa 0x3a41b54003876a)) (q (w 0x21c029806c803f 0x2e412d804b00aa 0xdc0dd8100805b 0xfc0364031810e) (w 0xb041ee80f30062 0xe7405c802d078a 0x4c41f181d5071e 0x7dc1c481f30256))) (q (q (w 0xea402181e50016 0x7a009c0030026 0xed40018013014e 0x4e0b883b88007) (w 0x3040a340038006 0xb618a8338803f 0xc60e7835b088d 0x69a01fc27b02ad)) (q (w 0x22020c2610632 0x9ac004404384ca 0xe4c06680f480a7 0x14e029804306c6) (w 0xdaa02ac18d0841 0x6c40fa405380a6 0x19a036c0a7017a 0x5dc222814f0642)))) (q (q (q (w 0xd0c07c834480cf 0x27e13d809c810f 0x42052c34d08c9 0x9941c740118352) (w 0x1ac02040ad871a 0x1ae1b081228083 0xb24128836108b9 0x79401881f4815f)) (q (w 0x241dc80b10016 0xbb41bf802a8063 0x4b411a8195044e 0xf7c018812b0226) (w 0x43c0c98217047e 0xb2409d82510812 0x10641ca83a506c2 0xb4418e829d040a))) (q (q (w 0xee403583db015e 0x91c10c40098012 0x241c781ff009a 0xc741b0829d040a) (w 0xb2403583db04a2 0x89a004c0af05a2 0x1ac1ed80090532 0xf8417084428013)) (q (w 0x1082015c05b010a 0xe3c158814d0012 0xac12e8227076a 0x7940058223073a) (w 0x95c03583db06c2 0x42c210400986d6 0xc607284208057 0x5c4064826702e1))))) (q (q (q (q (w 0x20c00781c2809b 0x1c00f400f819a 0x412007c13d001e 0x99415f842f0376) (w 0x5c400fc36d0842 0x81c048804b006e 0x106c21c808b001e 0x5c2007c13d019a)) (q (w 0xe8404c404b84ca 0xf52041c0cd0096 0xf0c01e81c3003e 0x33409e83a1071a) (w 0x9940b88421001e 0x3e1af808302e2 0x3340078199031d 0x72007c04d02e2))) (q (q (w 0x6cc172401d8312 0x75c0ec8315026a 0x1cc1f7816902ce 0xdc01d8151011e) (w 0x3cc02c822d01fe 0x5541c6842f0696 0x2641ea842106da 0xc6c1af81c3030e)) (q (w 0x8c1d98053016a 0x99403f818b07a2 0x1bc038813d088a 0x3340b88007001e) (w 0x12c1e7400f809a 0x424210400f801e 0x8e1648420803f 0x84a01bc17b02d5)))) (q (q (q (w 0x5cc023403d859a 0x1360bb80aa808f 0x4d2038c0c70521 0x5bc00a40838596) (w 0x2160a08420802b 0x1082045c1430841 0x4e4210408f81c6 0x2ae0a484208133)) (q (w 0x1082057c2c50841 0x13c21040b1858e 0x2e60738420809f 0x582060c15f0841) (w 0x6a40b640c781f6 0x2e410580208193 0x13c011821a8043 0xac06a801e8173))) (q (q (w 0xf601e82fc8057 0x6b40cf82430165 0x16002800a8167 0xeda013c0f3004d) (w 0x22c186405380a6 0x10aa045c0af05be 0x2be00280b5069a 0x2d4132834b07a9)) (q (w 0x119a002c0050016 0x1405580a100aa 0x2ae1a4826d015e 0x109c13283310735) (w 0x2ac0e781e30016 0x8440b140ab815e 0x89c21382650786 0x2ac214819b0016))))))) (q (q (q (q (q (q (w 0x3c05040ab8692 0x12050c0af0156 0x9b405083490876 0x334195800a800b) (w 0x1613680af000a 0x10540ea80f700cd 0xa14038400b800a 0x304001406786ae)) (q (w 0x26409280be8007 0x1541af80c3010a 0x216062807e80e3 0x84044800b0815) (w 0x53c191805d00c6 0x19c056400b884e 0x109c225804d00fe 0x16c0068407073a))) (q (q (w 0xd5c13283e306d6 0x314058800a80bb 0x894008807f07b6 0x13c02e80b50352) (w 0xdac1f180750846 0x5f40028265044e 0x10ec11280848017 0x9940be8009016a)) (q (w 0xdac005835b0306 0x9dc020400b84ca 0x814062828d00fe 0xc84027821d0876) (w 0x60c1ad825702fa 0x2c15782b507c6 0xdac136822704ca 0xe041d9400b8856)))) (q (q (q (w 0x16c00684070736 0xe5a008c3c906ae 0x41c68061008a 0x7dc097812b026e) (w 0x104400c83bb07a2 0x1060be8321000a 0xbcc0ee832f0235 0x7440d480df05a6)) (q (w 0xf340588020808b 0x1040f6804501ba 0xfbc04d811701ee 0x7ec0a983d500e6) (w 0x17c1cd8019017a 0x53c06483810822 0x441eb83b30352 0x9b403a8423009e))) (q (q (w 0xf44190836b000a 0x5f41e483cf0776 0x83a008c00b076e 0x19200cc441027e) (w 0x1dc1c98029016e 0xe04064839b03f6 0x1c09080d70036 0xf5c1d9835b04ae)) (q (w 0x95c1ad808b0032 0xac41ea83cd04da 0xf2400882af056a 0xdac00583b7079e) (w 0x9e419a811a8017 0xfa40ce811e8023 0x3403f8407073a 0xd5c02d8175084e))))) (q (q (q (q (w 0x30421581e5000a 0x33c04f40198006 0x6f200dc00500fe 0xb4c00d4021818a) (w 0xf6c17d8019016a 0x30401082650006 0x47410d4019809e 0x95c1ad8009043a)) (q (w 0xf6c00c83e30046 0x994215804f0006 0x99413683dd0306 0x732004c00b06d6) (w 0x89c15883db0006 0xe005800904ca 0x6bc02780c10041 0xf24005836b04da))) (q (q (w 0x13405640098006 0xbc1f980cb0736 0xc400f802b0066 0x30402783b70162) (w 0xc1d9836b0016 0x2f400e83f28033 0xd5c0478086803b 0x2940ce83d7028a)) (q (w 0x5dc00c81d506ee 0xf541db80050766 0x741cd8009072e 0x2c02780c104da) (w 0xf240d7800306d6 0xd401540098006 0xac41504019803e 0x35c0188373079a)))) (q (q (q (w 0x87405c82050032 0xc1e7826d04ae 0xdac02780090046 0xf240d7800b0182) (w 0x2602580038006 0x1c40488129072d 0x1c0278055019a 0x240f4805307ae)) (q (w 0x9b40da836b0006 0x2e00483b30012 0xc005800f0369 0x1cc09340038012) (w 0x684116806d018e 0xe541dc8133084e 0x9b4021822707c6 0x5fc002827104ca))) (q (q (w 0xd5c07a40098006 0x3f4041808c8017 0x11c1168011002e 0x6ac00282bf0266) (w 0x1bc1ee8011833e 0x7dc0fa80cf03a6 0x1b400580b5077e 0xee40998429000a)) (q (w 0x6600182650086 0x5c07e80830059 0x74c1138047045a 0x2c05a837b03a2) (w 0x10a4002831f00da 0x99402183b90266 0x4200ec06f0006 0xf7415f802705e2)))))) (q (q (q (q (q (w 0xefc037801d03d6 0x14036800b016a 0x10c1dc81330852 0x9941ca836b0032) (w 0x2413684250006 0xf7407981b68013 0x36c16a82d700a2 0x33c00d827b007e)) (q (w 0x2c05a80090732 0xefc1ca806d06d6 0x99402183b90266 0x10a400282bf084a) (w 0x2618f800304da 0x22005c24508ad 0x1a2004c19704e2 0x460bc814f00ae))) (q (q (w 0x661cb830b046d 0x6405481df0765 0xe4c00684070736 0x4cc03a836f00b6) (w 0x141eb835700a6 0x10a400483c907aa 0xf3a006c00304da 0x241d9401981e6)) (q (w 0x24402483ee803b 0x324063805f02a6 0x2c100401f83d2 0x68c125400b8482) (w 0x34401c82030606 0x40c00b80010106 0xe0c00c805901fe 0xf4408682a506e2)))) (q (q (q (w 0x10a414583d50776 0x272000c1d303a2 0xb5c0d58303051e 0xe6c05e801f0002) (w 0x3415f800503aa 0x9a400183d504da 0x1d41c983c906de 0xf3a000c01d0012)) (q (w 0xf2400e807b0342 0xedc00780030852 0x2403a83930002 0xd1c124823a8033) (w 0xd7c00c839b080e 0x140e78001076e 0xc1ea826d057e 0x600480750726))) (q (q (w 0x98c144803d0429 0x2040ac837f0016 0xc6407780f301e2 0x1ec17480e1062a) (w 0x35c0ae400b833e 0x6e4059803b0322 0xf541dd83d101de 0x3b4037819f033a)) (q (w 0x40a00cc39303d2 0x2c00c8169041a 0x7c405380ed00de 0x7a4175803703ea) (w 0xafc1dd83d1000a 0xf5403c83930636 0x3c11483ce8017 0xa2c000800b076e))))) (q (q (q (q (w 0xc1368429001a 0x1d41c983c904d2 0x76a000c01d0012 0x10bc1db840104b2) (w 0xdbc1c980010266 0xf24136828b00ea 0x6001800907aa 0x2d2004c10d0229)) (q (w 0x34c03580090192 0x9418b83db002e 0x58c15482d901fe 0xbb4113822d01e6) (w 0xd6c0e783df068e 0xc21484450002 0x9b413284250026 0xc15d82268013))) (q (q (w 0x2d4049801a8017 0x3fc03580d90232 0x89c16c80f307b6 0xe741a381c505da) (w 0x4c021842703aa 0x10a400580090222 0x73c136826506b6 0x260008003000e)) (q (w 0x140fa80a70471 0x10a4000835b0012 0x994009800304da 0x9c412e8394800b) (w 0x4c4056835b04ca 0x413680050006 0xf22002c2650026 0x7ec1cd80f301c2)))) (q (q (q (w 0x60403a836b0726 0xecc000826d0006 0x2600283cf000a 0x5fc0c2800f0725) (w 0x35c151810e8017 0x10f40518011012e 0x2ec0148095072e 0x784161839b02ca)) (q (w 0x73c1e6807300f6 0xc8411480150342 0xeec1e88007001e 0xedc005800106ba) (w 0x3cc15d80050012 0x53c03e40018006 0x1d41c9800f0002 0xedc00583c906d6))) (w 0xecc00180050012 0x5079e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2081021 : (runProg 5 (evenMask 217) (s2081021,get4 s2081021 0) p2081021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h44 h60 h106 h111 h123 h127 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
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
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2081021 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1672 1) 37),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z543,Z2369,Z543,Z543⟩,⟨(R Z1013 u148 148),(R Z2884 u184 184),(R Z1013 u148 148),(R Z1013 u148 148)⟩,⟨(R u60 Z1412 60),Z3668,(R u60 Z1412 60),(R u60 Z1412 60)⟩⟩,⟨⟨Z87,(R u101 Z1890 101),Z87,Z87⟩,⟨Z751,(R Z2565 u178 178),Z751,Z751⟩,⟨(R u85 Z1111 85),(R u60 (R u57 Z2950 57) 60),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1506,(R Z3996 u106 106),Z1506,Z1506⟩⟩,⟨⟨Z175,(R u37 Z1959 37),Z175,Z175⟩,⟨Z813,(R u60 Z2667 60),Z813,Z813⟩,⟨Z1219,(R (R Z3205 u122 122) u125 125),Z1219,Z1219⟩,⟨Z1539,(R Z4084 u107 107),Z1539,Z1539⟩⟩,⟨⟨Z465,(R Z2142 u170 170),Z465,Z465⟩,⟨Z908,Z2793,Z908,Z908⟩,⟨(R (R Z1339 u89 89) u122 122),Z3304,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u127 Z1588 127),(R Z4128 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z613 u108 108),Z2400,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1039,Z2909,Z1039,Z1039⟩,⟨Z1432,Z3854,Z1432,Z1432⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1896 101),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z780,(R (R Z2616 u59 59) u179 179),Z780,Z780⟩,⟨(R u85 Z1157 85),(R u57 Z2954 57),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1513,(R Z4024 u107 107),Z1513,Z1513⟩⟩,⟨⟨Z182,Z2011,Z182,Z182⟩,⟨Z819,Z2692,Z819,Z819⟩,⟨Z1226,Z3264,Z1226,Z1226⟩,⟨Z1544,(R (R Z4114 u106 106) u107 107),Z1544,Z1544⟩⟩,⟨⟨Z476,(R u60 (R u44 Z2231 44) 60),Z476,Z476⟩,⟨Z927,Z2803,Z927,Z927⟩,⟨(R (R Z1366 u59 59) u155 155),Z3322,(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,Z1606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z617 u108 108),(R (R Z2484 u108 108) u111 111),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1076,(R u57 Z2918 57),Z1076,Z1076⟩,⟨(R (R Z1445 u91 91) u124 124),Z3928,(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 Z1906 37),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z794,(R u60 Z2649 60),Z794,Z794⟩,⟨Z1199,(R u57 Z3112 57),Z1199,Z1199⟩,⟨Z1519,(R Z4040 u107 107),Z1519,Z1519⟩⟩,⟨⟨Z284,Z2045,Z284,Z284⟩,⟨(R u21 (R u1 Z836 1) 21),Z2753,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 Z1251 57),(R u60 Z3282 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1554,(R Z4118 u106 106),Z1554,Z1554⟩⟩,⟨⟨Z499,(R u60 (R u44 Z2239 44) 60),Z499,Z499⟩,⟨Z944,Z2813,Z944,Z944⟩,⟨(R u60 Z1398 60),Z3488,(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R Z1628 u160 160)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1867,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z665 u69 69),(R u57 Z2490 57),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u21 Z1083 21),(R u57 Z2928 57),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u85 Z1481 85),(R Z3951 u107 107),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z147,(R u101 Z1937 101),Z147,Z147⟩,⟨Z808,(R u60 Z2655 60),Z808,Z808⟩,⟨Z1213,(R Z3180 u190 190),Z1213,Z1213⟩,⟨Z1530,(R Z4069 u107 107),Z1530,Z1530⟩⟩,⟨⟨(R u1 Z408 1),Z2055,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z894,Z2770,Z894,Z894⟩,⟨(R Z1312 u154 154),(R u127 Z3294 127),(R Z1312 u154 154),(R Z1312 u154 154)⟩,⟨Z1570,(R Z4124 u107 107),Z1570,Z1570⟩⟩,⟨⟨Z528,Z2335,Z528,Z528⟩,⟨(R (R Z988 u91 91) u115 115),Z2842,(R (R Z988 u91 91) u115 115),(R (R Z988 u91 91) u115 115)⟩,⟨(R u60 Z1403 60),Z3521,(R u60 Z1403 60),(R u60 Z1403 60)⟩,Z1644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1692 65) 101),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z564 u91 91) u107 107),Z2370,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,⟨(R Z1014 u148 148),(R Z2885 u184 184),(R Z1014 u148 148),(R Z1014 u148 148)⟩,⟨(R u60 Z1413 60),Z3689,(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨Z88,(R u101 Z1891 101),Z88,Z88⟩,⟨(R Z773 u111 111),(R (R Z2589 u113 113) u122 122),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u85 Z1112 85),(R u57 Z2951 57),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1510,(R Z3997 u107 107),Z1510,Z1510⟩⟩,⟨⟨Z176,(R u37 Z1961 37),Z176,Z176⟩,⟨Z815,Z2685,Z815,Z815⟩,⟨Z1221,(R (R Z3206 u122 122) u125 125),Z1221,Z1221⟩,⟨Z1540,(R Z4103 u106 106),Z1540,Z1540⟩⟩,⟨⟨Z469,(R (R Z2196 u59 59) u171 171),Z469,Z469⟩,⟨Z920,Z2794,Z920,Z920⟩,⟨(R (R Z1363 u59 59) u155 155),Z3306,(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,⟨(R u127 Z1589 127),(R Z4129 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z614 u108 108),Z2435,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1041,Z2910,Z1041,Z1041⟩,⟨Z1434,Z3866,Z1434,Z1434⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1898 101),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z785,(R (R Z2618 u59 59) u179 179),Z785,Z785⟩,⟨Z1182,(R u57 Z2955 57),Z1182,Z1182⟩,⟨Z1515,(R Z4027 u115 115),Z1515,Z1515⟩⟩,⟨⟨Z185,Z2033,Z185,Z185⟩,⟨Z821,(R u37 (R u21 Z2710 21) 37),Z821,Z821⟩,⟨Z1227,(R u60 Z3275 60),Z1227,Z1227⟩,⟨Z1545,(R Z4115 u106 106),Z1545,Z1545⟩⟩,⟨⟨Z478,(R u60 (R u44 Z2233 44) 60),Z478,Z478⟩,⟨Z929,Z2804,Z929,Z929⟩,⟨Z1394,Z3325,Z1394,Z1394⟩,Z1609⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z647,(R Z2485 u111 111),Z647,Z647⟩,⟨(R u21 Z1077 21),(R u57 Z2923 57),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1447,(R Z3929 u106 106),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1907 37),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z799,Z2651,Z799,Z799⟩,⟨Z1200,Z3158,Z1200,Z1200⟩,⟨Z1520,(R (R Z4054 u91 91) u106 106),Z1520,Z1520⟩⟩,⟨⟨Z331,Z2048,Z331,Z331⟩,⟨(R u85 (R u65 Z862 65) 85),Z2764,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1288,(R u60 Z3283 60),Z1288,Z1288⟩,⟨Z1558,(R Z4119 u106 106),Z1558,Z1558⟩⟩,⟨⟨Z512,(R u60 (R u44 Z2243 44) 60),Z512,Z512⟩,⟨Z945,(R Z2832 u63 63),Z945,Z945⟩,⟨Z1399,Z3491,Z1399,Z1399⟩,(R Z1629 u160 160)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1869 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z698,Z2541,Z698,Z698⟩,⟨(R u85 Z1104 85),(R u60 (R u57 Z2947 57) 60),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z3970 u106 106),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z153,(R u101 Z1939 101),Z153,Z153⟩,⟨Z809,(R u60 Z2656 60),Z809,Z809⟩,⟨Z1215,(R Z3181 u190 190),Z1215,Z1215⟩,⟨Z1532,(R Z4081 u106 106),Z1532,Z1532⟩⟩,⟨⟨(R u65 Z437 65),Z2056,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z898,Z2790,Z898,Z898⟩,⟨(R (R Z1336 u89 89) u122 122),(R u127 Z3298 127),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z1582,(R Z4125 u107 107),Z1582,Z1582⟩⟩,⟨⟨Z531,Z2348,Z531,Z531⟩,⟨Z989,Z2859,Z989,Z989⟩,⟨Z1405,Z3524,Z1405,Z1405⟩,Z1655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z603,Z2371,Z603,Z603⟩,⟨(R Z1015 u148 148),Z2889,(R Z1015 u148 148),(R Z1015 u148 148)⟩,⟨(R u60 Z1414 60),Z3756,(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1892 101),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z775 u111 111),(R Z2590 u113 113),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u21 Z1131 21),(R u57 Z2952 57),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1511,(R Z3998 u107 107),Z1511,Z1511⟩⟩,⟨⟨Z180,(R u37 Z1970 37),Z180,Z180⟩,⟨Z816,Z2686,Z816,Z816⟩,⟨Z1222,(R (R Z3207 u122 122) u125 125),Z1222,Z1222⟩,⟨Z1541,(R Z4104 u107 107),Z1541,Z1541⟩⟩,⟨⟨Z471,(R u60 (R u44 Z2226 44) 60),Z471,Z471⟩,⟨Z924,Z2797,Z924,Z924⟩,⟨(R (R Z1364 u59 59) u155 155),Z3310,(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨(R u127 Z1595 127),(R Z4131 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1763 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z615 u108 108),(R (R Z2482 u108 108) u111 111),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2911,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1437,(R Z3907 u106 106),Z1437,Z1437⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1901 101),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z787,(R (R Z2619 u59 59) u179 179),Z787,Z787⟩,⟨Z1190,(R u57 Z2956 57),Z1190,Z1190⟩,⟨Z1516,Z4030,Z1516,Z1516⟩⟩,⟨⟨Z186,Z2042,Z186,Z186⟩,⟨Z822,(R u37 (R u21 Z2716 21) 37),Z822,Z822⟩,⟨Z1229,(R u60 Z3277 60),Z1229,Z1229⟩,⟨Z1547,(R Z4116 u106 106),Z1547,Z1547⟩⟩,⟨⟨Z488,(R u60 (R u44 Z2235 44) 60),Z488,Z488⟩,⟨Z932,Z2806,Z932,Z932⟩,⟨Z1395,Z3328,Z1395,Z1395⟩,Z1614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1788,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z648,(R (R Z2486 u108 108) u111 111),Z648,Z648⟩,⟨(R u21 Z1078 21),(R u57 Z2925 57),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),(R Z3930 u107 107),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1933 101),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z804,(R u60 Z2652 60),Z804,Z804⟩,⟨Z1201,Z3178,Z1201,Z1201⟩,⟨Z1527,(R (R Z4055 u91 91) u107 107),Z1527,Z1527⟩⟩,⟨⟨Z404,Z2049,Z404,Z404⟩,⟨(R u85 (R u65 Z868 65) 85),Z2767,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1310 u154 154),(R u127 Z3292 127),(R Z1310 u154 154),(R Z1310 u154 154)⟩,⟨Z1559,(R Z4120 u106 106),Z1559,Z1559⟩⟩,⟨⟨Z518,(R (R (R Z2325 u105 105) u111 111) u125 125),Z518,Z518⟩,⟨Z954,(R u127 Z2840 127),Z954,Z954⟩,⟨Z1400,Z3495,Z1400,Z1400⟩,(R Z1631 u160 160)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1870 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z700,(R Z2562 u178 178),Z700,Z700⟩,⟨(R u85 Z1106 85),(R u60 (R u57 Z2948 57) 60),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1500,(R Z3971 u107 107),Z1500,Z1500⟩⟩,⟨⟨Z160,(R u101 Z1941 101),Z160,Z160⟩,⟨Z810,(R u60 Z2662 60),Z810,Z810⟩,⟨Z1216,(R Z3182 u190 190),Z1216,Z1216⟩,⟨Z1533,(R Z4082 u106 106),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z443 65),Z2057,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z901,Z2791,Z901,Z901⟩,⟨(R (R Z1337 u89 89) u122 122),(R u127 Z3299 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u127 Z1583 127),(R (R Z4126 u107 107) u115 115),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z532,Z2358,Z532,Z532⟩,⟨Z992,(R Z2880 u184 184),Z992,Z992⟩,⟨(R u60 Z1407 60),Z3525,(R u60 Z1407 60),(R u60 Z1407 60)⟩,Z1657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z612,Z2395,Z612,Z612⟩,⟨Z1036,Z2906,Z1036,Z1036⟩,⟨Z1431,Z3825,Z1431,Z1431⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1894 101),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z777,(R (R Z2615 u59 59) u179 179),Z777,Z777⟩,⟨(R u85 Z1156 85),(R u57 Z2953 57),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1512,(R Z4023 u106 106),Z1512,Z1512⟩⟩,⟨⟨Z181,(R u101 Z1996 101),Z181,Z181⟩,⟨Z818,Z2689,Z818,Z818⟩,⟨Z1223,(R u127 (R (R Z3261 u111 111) u125 125) 127),Z1223,Z1223⟩,⟨Z1543,(R Z4107 u115 115),Z1543,Z1543⟩⟩,⟨⟨Z475,(R u60 (R u44 Z2229 44) 60),Z475,Z475⟩,⟨Z925,Z2802,Z925,Z925⟩,⟨(R (R Z1365 u59 59) u155 155),Z3321,(R (R Z1365 u59 59) u155 155),(R (R Z1365 u59 59) u155 155)⟩,⟨(R u127 Z1599 127),(R Z4150 u115 115),(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z616 u108 108),(R (R Z2483 u108 108) u111 111),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2915 57),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1442 u91 91) u124 124),(R Z3908 u107 107),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R Z1904 u69 69) 101),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z791,Z2647,Z791,Z791⟩,⟨Z1197,(R u57 Z3111 57),Z1197,Z1197⟩,⟨Z1517,(R Z4039 u106 106),Z1517,Z1517⟩⟩,⟨⟨Z187,Z2043,Z187,Z187⟩,⟨Z824,(R u101 (R u85 Z2736 85) 101),Z824,Z824⟩,⟨(R u57 Z1239 57),Z3279,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1553,(R (R Z4117 u106 106) u115 115),Z1553,Z1553⟩⟩,⟨⟨Z497,(R u60 (R u44 Z2237 44) 60),Z497,Z497⟩,⟨Z941,Z2812,Z941,Z941⟩,⟨Z1396,Z3473,Z1396,Z1396⟩,(R Z1627 u160 160)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z660,(R Z2487 u108 108),Z660,Z660⟩,⟨(R u21 Z1080 21),(R u57 Z2927 57),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),(R Z3950 u106 106),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z141,(R u101 Z1934 101),Z141,Z141⟩,⟨Z807,Z2654,Z807,Z807⟩,⟨Z1202,(R Z3179 u190 190),Z1202,Z1202⟩,⟨Z1529,(R Z4068 u106 106),Z1529,Z1529⟩⟩,⟨⟨Z405,Z2054,Z405,Z405⟩,⟨Z883,Z2768,Z883,Z883⟩,⟨(R Z1311 u154 154),(R u127 Z3293 127),(R Z1311 u154 154),(R Z1311 u154 154)⟩,⟨Z1565,(R Z4122 u106 106),Z1565,Z1565⟩⟩,⟨⟨Z522,Z2329,Z522,Z522⟩,⟨Z956,(R u127 Z2841 127),Z956,Z956⟩,⟨(R u60 Z1401 60),Z3517,(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R Z1632 u160 160)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 (R Z1888 u5 5) 37),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z724,(R Z2563 u178 178),Z724,Z724⟩,⟨(R u85 Z1109 85),(R u60 (R u57 Z2949 57) 60),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1504,(R Z3995 u106 106),Z1504,Z1504⟩⟩,⟨⟨Z172,Z1958,Z172,Z172⟩,⟨Z812,(R u60 Z2665 60),Z812,Z812⟩,⟨Z1217,(R Z3184 u190 190),Z1217,Z1217⟩,⟨Z1537,(R Z4083 u107 107),Z1537,Z1537⟩⟩,⟨⟨Z459,Z2135,Z459,Z459⟩,⟨Z906,Z2792,Z906,Z906⟩,⟨(R (R Z1338 u89 89) u122 122),(R u127 Z3300 127),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z1587,(R Z4127 u107 107),Z1587,Z1587⟩⟩,⟨⟨Z539,Z2359,Z539,Z539⟩,⟨(R Z1011 u148 148),(R Z2881 u184 184),(R Z1011 u148 148),(R Z1011 u148 148)⟩,⟨(R u60 Z1409 60),Z3651,(R u60 Z1409 60),(R u60 Z1409 60)⟩,Z1658⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2081021 ok2081021)
