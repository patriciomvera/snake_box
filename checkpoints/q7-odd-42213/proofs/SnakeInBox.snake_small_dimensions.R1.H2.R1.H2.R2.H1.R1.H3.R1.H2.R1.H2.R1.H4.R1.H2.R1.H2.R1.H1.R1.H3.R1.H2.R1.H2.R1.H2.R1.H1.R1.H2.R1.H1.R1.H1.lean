import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1581945 : Store4 := (node (node (node (node (node (lf 155655) (lf 104466222547104) (lf 1013431976446263456) (lf 3473719)) (node (lf 1220629) (lf 5436448837) (lf 132507057823917) (lf 3441009)) (node (lf 2214846493) (lf 14295916691) (lf 2007157) (lf 123159664394326)) (node (lf 16040452263) (lf 68725718556749) (lf 1148553160883421374) (lf 16040452263))) (node (node (lf 11074183301) (lf 125908377247941) (lf 130307766132933) (lf 3424585)) (node (lf 1237015) (lf 7449747535) (lf 69826438291535) (lf 3473789)) (node (lf 15100813469) (lf 9003002018649834291348) (lf 17114783975) (lf 15100813469)) (node (lf 4228177943) (lf 139103053717661) (lf 3449251) (lf 4228177943))) (node (node (lf 13356032135) (lf 127007486189767) (lf 131407143297191) (lf 3473751)) (node (lf 1543675913) (lf 62127843434569) (lf 1974385) (lf 125353990062096)) (node (lf 1433773) (lf 9076798002144061472918) (lf 17114816731) (lf 1433773)) (node (lf 8389107771) (lf 105785658228184424664121374) (lf 3244315) (lf 8389107771))) (node (node (lf 113810124972175) (lf 12101532526851584983048) (lf 16175145189) (lf 3391845)) (node (lf 85837127663780156267462668) (lf 132506252353741) (lf 1007699) (lf 139648580960286)) (node (lf 15906349229) (lf 8255135771) (lf 1139548161054703804) (lf 15906349229)) (node (lf 4228243487) (lf 140202699514015) (lf 3309867) (lf 4228243487)))) (node (node (node (lf 1204359) (lf 55531042054213) (lf 194620404039779) (lf 3309885)) (node (lf 1946329093) (lf 7315496973) (lf 139104127590573) (lf 3539313)) (node (lf 53328528793617) (lf 1744981) (lf 7852564565) (lf 139653412798566)) (node (lf 1450033) (lf 123709890977949) (lf 70927023743073) (lf 1450033))) (node (node (lf 2617319431) (lf 1026937276964839556) (lf 9003074083391570215076) (lf 3244363)) (node (lf 5838725143) (lf 14027448519) (lf 132507192058063) (lf 3383707)) (node (lf 6778298373) (lf 1540282755446358086) (lf 2023641) (lf 6778298373)) (node (lf 170428463366166) (lf 9298154428528259072156) (lf 3383707) (lf 170428463366166))) (node (node (lf 4899086345) (lf 127008023109831) (lf 9076843046387410583718) (lf 3318163)) (node (lf 153933775552532) (lf 62128917192777) (lf 111225344864161882050265136) (lf 1277980)) (node (lf 1417261) (lf 14564384981) (lf 68727732019293) (lf 1417261)) (node (lf 68723570745373) (lf 123710025162959) (lf 3490079) (lf 68723570745373))) (node (node (lf 6493974569610265067656) (lf 128107132035269) (lf 1941613) (lf 3539301)) (node (lf 8117414157133615939724) (lf 123709085524113) (lf 2056437) (lf 1835104)) (node (lf 4228259887) (lf 16846151899) (lf 2089087) (lf 4228259887)) (node (lf 12819325087) (lf 1843297) (lf 3211569) (lf 12819325087)))) (node (node (node (lf 4630585349) (lf 55531042021381) (lf 55531981545509) (lf 3178821)) (node (lf 5704425477) (lf 14832738501) (lf 1135039063399170220) (lf 3252619)) (node (lf 6509830161) (lf 12544308434414017740820) (lf 2007269) (lf 6509830161)) (node (lf 11879686289) (lf 123709890928845) (lf 3195139) (lf 11879686289))) (node (node (lf 4765048839) (lf 56630687899719) (lf 61029808136231) (lf 3391829)) (node (lf 5838659603) (lf 16040714439) (lf 132507191861423) (lf 3506559)) (node (lf 1368103) (lf 119311441748167) (lf 8523849851) (lf 1368103)) (node (lf 8254873627) (lf 53332690001999) (lf 3522833) (lf 8254873627))) (node (node (lf 109960357789828) (lf 1035945575865442438) (lf 62129454243941) (lf 3473761)) (node (lf 1269787) (lf 123709085573321) (lf 132507192074417) (lf 125354795368476)) (node (lf 4094009381) (lf 123709622493385) (lf 114852675792889672658419804) (lf 4094009381)) (node (lf 139100906021021) (lf 123710025097375) (lf 3309861) (lf 139100906021021))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 68727060930637) (lf 3457383)) (node (lf 86441664369572614550798358) (lf 1728595) (lf 2056439) (lf 2064508)) (node (lf 7449468967) (lf 53332555817045) (lf 14093889002893577273406) (lf 7449468967)) (node (lf 17114325151) (lf 12986944728738600452128) (lf 3391797) (lf 17114325151)))) (node (node (node (lf 9463472261) (lf 117111747322053) (lf 107598678076773038304280644) (lf 3227975)) (node (lf 117108525670547) (lf 15906480269) (lf 62129856897103) (lf 3375485)) (node (lf 10805829777) (lf 8117540287063797563540) (lf 16443547861) (lf 10805829777)) (node (lf 4093943829) (lf 123709890863261) (lf 3293443) (lf 4093943829))) (node (node (lf 11208351879) (lf 56630687883271) (lf 13208364209916567142438) (lf 3539285)) (node (lf 118208171532423) (lf 16040714383) (lf 1144046262788341934) (lf 1179664)) (node (lf 127005338427527) (lf 9076798002144061571270) (lf 8523833403) (lf 127005338427527)) (node (lf 16845856923) (lf 69825498701855) (lf 3424537) (lf 16845856923))) (node (node (lf 112710479126669) (lf 57729259986953) (lf 132506789404901) (lf 3195235)) (node (lf 120407194837147) (lf 123709085573265) (lf 1085497268139327664) (lf 116558836432926)) (node (lf 11879686309) (lf 1008925627905638600) (lf 114852565098911132447113276) (lf 11879686309)) (node (lf 139100905906333) (lf 140202699612319) (lf 3162411) (lf 139100905906333))) (node (node (lf 14161191059) (lf 1794253) (lf 13429788193594314162220) (lf 3285391)) (node (lf 8191210140627843104910) (lf 6107619411) (lf 2056419) (lf 117661971955796)) (node (lf 11879702695) (lf 68725987057749) (lf 1148555360443678942) (lf 11879702695)) (node (lf 1564833) (lf 123710025179345) (lf 3522869) (lf 1564833))))) (node (node (node (node (lf 141838207991812) (lf 1613893) (lf 1013430876934635680) (lf 3506487)) (node (lf 1946329107) (lf 6241787981) (lf 139104396091597) (lf 3457393)) (node (lf 53328528793629) (lf 14698602707) (lf 8389566565) (lf 138552827412566)) (node (lf 16040583343) (lf 68725718556701) (lf 9408965512754617893054) (lf 16040583343))) (node (node (lf 13221666949) (lf 125908377182341) (lf 9003074085041039229124) (lf 3457353)) (node (lf 188435) (lf 6375989319) (lf 69826438291503) (lf 3506557)) (node (lf 15100813457) (lf 1761367) (lf 17114783959) (lf 15100813457)) (node (lf 20804255782) (lf 139103053652125) (lf 3482023) (lf 20804255782))) (node (node (lf 1122313) (lf 127008023060679) (lf 9076870068535266394310) (lf 3490135)) (node (lf 2214780937) (lf 62128917192783) (lf 62129856946257) (lf 126453501706256)) (node (lf 1532077) (lf 9076798001593970114710) (lf 17114816699) (lf 1532077)) (node (lf 4094009373) (lf 123710025195735) (lf 3277083) (lf 4094009373))) (node (node (lf 113811198713999) (lf 12101532530700077023240) (lf 15638241481) (lf 3424613)) (node (lf 85837127663781805736230924) (lf 123709085556881) (lf 811091) (lf 1638472)) (node (lf 15906218125) (lf 14967087323) (lf 1139548161054572732) (lf 15906218125)) (node (lf 8523341871) (lf 8265145767599913156766) (lf 3326251) (lf 8523341871)))) (node (node (node (lf 9798992004) (lf 46734143692805) (lf 15504023779) (lf 3277119)) (node (lf 237589) (lf 14027432133) (lf 130307497500845) (lf 3359091)) (node (lf 2214830097) (lf 12544308438262509879364) (lf 958565) (lf 139654889193596)) (node (lf 1369121227842879504) (lf 139103053766869) (lf 70926889525345) (lf 1369121227842879504))) (node (node (lf 4764803079) (lf 1630279) (lf 1892455) (lf 3293515)) (node (lf 188423) (lf 14966989007) (lf 132507192058031) (lf 3408255)) (node (lf 1315106069726666756) (lf 1540282755446358038) (lf 1908953) (lf 1315106069726666756)) (node (lf 1531963) (lf 1826911) (lf 3178761) (lf 1531963))) (node (node (lf 9740205138888510980100) (lf 127008023044231) (lf 9076870068535266164902) (lf 3375457)) (node (lf 153933104447496) (lf 53331750363153) (lf 111225898279995991998988336) (lf 116558702215196)) (node (lf 3288703013) (lf 123709622509769) (lf 68727731888189) (lf 3288703013)) (node (lf 11658900734477227884572) (lf 140202833862871) (lf 3522847) (lf 11658900734477227884572))) (node (node (lf 7674566190327676371080) (lf 8560262142083443769540) (lf 68727060930661) (lf 3359079)) (node (lf 8117414157133615890572) (lf 132506252353681) (lf 2007267) (lf 1867876)) (node (lf 7449485359) (lf 16846119067) (lf 69827243532351) (lf 7449485359)) (node (lf 17114325179) (lf 53332690051105) (lf 3244337) (lf 17114325179)))) (node (node (node (lf 2483200005) (lf 11953868503918762827780) (lf 59930430971941) (lf 3227973)) (node (lf 696341) (lf 15906480325) (lf 1135037413527748780) (lf 3449251)) (node (lf 88521357631633) (lf 12544308438262509764628) (lf 2007253) (lf 88521357631633)) (node (lf 16174686381) (lf 139103322218709) (lf 3227907) (lf 16174686381))) (node (node (lf 10134560903) (lf 47833655336967) (lf 13208364209916567371846) (lf 3424597)) (node (lf 5838725143) (lf 13893165199) (lf 140203773452495) (lf 3539327)) (node (lf 6912598055) (lf 122610110881991) (lf 8389615707) (lf 6912598055)) (node (lf 12819341499) (lf 69825498701911) (lf 3391763) (lf 12819341499))) (node (node (lf 9887797121270329483268) (lf 1646665) (lf 57731273498697) (lf 3490145)) (node (lf 10404369013426501156891) (lf 132505178595529) (lf 1085498367919587536) (lf 126454307012636)) (node (lf 7315234853) (lf 15101272277) (lf 114852675792889672658419772) (lf 7315234853)) (node (lf 12684992669) (lf 140202833862815) (lf 3211559) (lf 12684992669))) (node (node (lf 10109185061857406386195) (lf 8560262142083443753096) (lf 68727060930605) (lf 3539303)) (node (lf 122608365592727) (lf 5839167571) (lf 2023651) (lf 2080894)) (node (lf 4228243471) (lf 68725987057755) (lf 14093889002892771967038) (lf 4228243471)) (node (lf 140200551768223) (lf 12987084341976450695200) (lf 3424565) (lf 140200551768223)))) (node (node (node (lf 10000343173) (lf 125907840344261) (lf 107598678076773038304280612) (lf 3342663)) (node (lf 117108525670533) (lf 8707854109071898083468) (lf 62129856897071) (lf 3391869)) (node (lf 15100813471) (lf 9003002018649834406036) (lf 2089207) (lf 15100813471)) (node (lf 169332575797284) (lf 139103322218653) (lf 3326211) (lf 169332575797284))) (node (node (lf 13355835527) (lf 12027664488512367419398) (lf 131407277777095) (lf 3359063)) (node (lf 86871553228934) (lf 8781650092566125265038) (lf 1080995317645164718) (lf 109960827043856)) (node (lf 11678310534) (lf 8191327264458147414166) (lf 17114833147) (lf 11678310534)) (node (lf 9224227824150620029082) (lf 69825364451415) (lf 3473689) (lf 9224227824150620029082))) (node (node (lf 1171471) (lf 44535120437257) (lf 15638257893) (lf 3228003)) (node (lf 1286173) (lf 132505178595473) (lf 1007733) (lf 117658348077086)) (node (lf 15906250925) (lf 6376104027) (lf 114852675792886373586534460) (lf 15906250925)) (node (lf 1564735) (lf 140202699579599) (lf 3195179) (lf 1564735))) (node (node (lf 10403111059) (lf 1794255) (lf 13429788191944442740780) (lf 3342703)) (node (lf 8191210140627843072142) (lf 5839151123) (lf 2056403) (lf 123159530176596)) (node (lf 16040468655) (lf 53332555767837) (lf 1148555360443678910) (lf 16040468655)) (node (lf 1548465) (lf 1013431976714764496) (lf 3359031) (lf 1548465))))) (node (node (node (node (lf 1106053) (lf 46734412161093) (lf 1859683) (lf 3522871)) (node (lf 172051) (lf 7315529805) (lf 139104396091565) (lf 3482023)) (node (lf 2214846481) (lf 14430134419) (lf 8389566549) (lf 139652339056726)) (node (lf 16040452239) (lf 123709890978005) (lf 70927023841393) (lf 16040452239))) (node (node (lf 13221798021) (lf 954875284611965060) (lf 9003074085041039229092) (lf 3539273)) (node (lf 5838659603) (lf 7449731143) (lf 13503521126143398363182) (lf 3539325)) (node (lf 1351717) (lf 52232641470535) (lf 16577781975) (lf 1351717)) (node (lf 20804255766) (lf 9298167940976811344076) (lf 3514795) (lf 20804255766))) (node (node (lf 4899020807) (lf 118210990497927) (lf 9076870068535266394278) (lf 3539287)) (node (lf 2214764553) (lf 53331750395977) (lf 111225898279995991999184976) (lf 131951059927056)) (node (lf 1532079) (lf 123709622509781) (lf 1144052860663316666) (lf 1532079)) (node (lf 8389107757) (lf 140202833862875) (lf 3326235) (lf 8389107757))) (node (node (lf 1187857) (lf 12101532530700077006856) (lf 16175145161) (lf 3457381)) (node (lf 121506572230797) (lf 132505178579089) (lf 1666398940121808978) (lf 1736788)) (node (lf 8707709976289488437388) (lf 16846135515) (lf 1139548160517701820) (lf 8707709976289488437388)) (node (lf 8523341855) (lf 9371954918371161129118) (lf 3457327) (lf 8523341855)))) (node (node (node (lf 872488965) (lf 55530236715013) (lf 15436906723) (lf 3350935)) (node (lf 5704491029) (lf 14832771277) (lf 139104127393965) (lf 3391859)) (node (lf 6509830173) (lf 12544200348022960848916) (lf 958549) (lf 6509830173)) (node (lf 11879702673) (lf 121510733455517) (lf 3162371) (lf 11879702673))) (node (node (lf 2617434119) (lf 47834058006599) (lf 57731273482279) (lf 3342667)) (node (lf 5838659591) (lf 16040730831) (lf 140203907735759) (lf 3441023)) (node (lf 11544076420) (lf 1540278906820018198) (lf 135256306680024) (lf 11544076420)) (node (lf 4228358203) (lf 53332690034775) (lf 3178765) (lf 4228358203))) (node (node (lf 110510650499207) (lf 963883583378350214) (lf 9076870067985174806694) (lf 3408225)) (node (lf 153933775552520) (lf 62127843385361) (lf 111225898279995991730552880) (lf 117658213859356)) (node (lf 4094042157) (lf 15101272279) (lf 70926889361469) (lf 4094042157)) (node (lf 12685107357) (lf 123710025162911) (lf 3178789) (lf 12685107357))) (node (node (lf 7674638256168252850316) (lf 7969930299079227113608) (lf 62129722662989) (lf 3408231)) (node (lf 52231030448159) (lf 8855446076609906966728) (lf 2007251) (lf 1884262)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 14093889002893577404510) (lf 4228243495)) (node (lf 12819226783) (lf 70925010313249) (lf 3309873) (lf 12819226783)))) (node (node (node (lf 4630683653) (lf 11953940561512800755716) (lf 57731139018789) (lf 3293509)) (node (lf 5704491029) (lf 13758931085) (lf 1957999) (lf 3187075)) (node (lf 10805829789) (lf 121510599237829) (lf 16980549861) (lf 10805829789)) (node (lf 16174686353) (lf 123709890928797) (lf 3252619) (lf 16174686353))) (node (node (lf 11208302727) (lf 56629748359175) (lf 13208364209916567371814) (lf 3473749)) (node (lf 5838659591) (lf 16040845519) (lf 140203773452463) (lf 85771570872336)) (node (lf 6912532487) (lf 119311441649815) (lf 8389615675) (lf 6912532487)) (node (lf 12819325107) (lf 53332690001951) (lf 3375385) (lf 12819325107))) (node (node (lf 86321394720901) (lf 40136939708425) (lf 62129454243913) (lf 3514795)) (node (lf 10404369013426501148690) (lf 114912858284177) (lf 1085498367919587504) (lf 131951865233436)) (node (lf 7315365933) (lf 14564368585) (lf 114852675792889672658288700) (lf 7315365933)) (node (lf 16980091053) (lf 140202699612375) (lf 3227943) (lf 16980091053))) (node (node (lf 10134659219) (lf 181425459019852) (lf 68726792429645) (lf 3244397)) (node (lf 7010483411371519295630) (lf 6107603027) (lf 2023635) (lf 125357748158536)) (node (lf 7449600047) (lf 68725718605909) (lf 14093884496544365527102) (lf 7449600047)) (node (lf 1564861) (lf 12987084341976450596896) (lf 3473717) (lf 1564861)))) (node (node (node (lf 13221568645) (lf 125908377215173) (lf 107598678058756990325784612) (lf 3375433)) (node (lf 85771907383428) (lf 1695823) (lf 69826572574799) (lf 3416479)) (node (lf 10805813393) (lf 9002984002601856041108) (lf 2023655) (lf 10805813393)) (node (lf 169332575797268) (lf 139103053717709) (lf 3350935) (lf 169332575797268))) (node (node (lf 11208417415) (lf 12027736546106405347334) (lf 128108608413863) (lf 3408215)) (node (lf 117657878806662) (lf 1712209) (lf 1144046262788145326) (lf 116557896908816)) (node (lf 483375) (lf 9076798002144061571222) (lf 16980599003) (lf 483375)) (node (lf 1548349) (lf 69825364418639) (lf 3490073) (lf 1548349))) (node (node (lf 87420906365063) (lf 12101532530700077023300) (lf 16175145191) (lf 3342691)) (node (lf 51131384569883) (lf 123709085556937) (lf 958547) (lf 125354929586206)) (node (lf 12684992677) (lf 6241869907) (lf 139104127525053) (lf 12684992677)) (node (lf 4228341791) (lf 122609976598687) (lf 3244331) (lf 4228341791))) (node (node (lf 12013723795) (lf 14631420108) (lf 139104396091621) (lf 3375473)) (node (lf 8191210140077751713934) (lf 14430150867) (lf 1859795) (lf 138552693194836)) (node (lf 12819226791) (lf 68725987057741) (lf 1148555360443547838) (lf 12819226791)) (node (lf 1548449) (lf 1013431976714764448) (lf 3408183) (lf 1548449))))) (node (node (node (node (lf 1204357) (lf 55530505183301) (lf 6913040483) (lf 3277117)) (node (lf 5704425491) (lf 6241755205) (lf 139104127590605) (lf 3506545)) (node (lf 6509830175) (lf 981902380739747986) (lf 1024117) (lf 131956697071716)) (node (lf 8781505959783715618958) (lf 139103322218715) (lf 70927023841377) (lf 8781505959783715618958))) (node (node (lf 1105927) (lf 1026932878649892996) (lf 9003056068993060733092) (lf 3195211)) (node (lf 253975) (lf 7449862223) (lf 140203907735783) (lf 3359103)) (node (lf 6778363941) (lf 52232641372183) (lf 2023657) (lf 6778363941)) (node (lf 20804059158) (lf 8265136760400524181660) (lf 3547567) (lf 20804059158))) (node (node (lf 4899020805) (lf 127007083520135) (lf 8781695141208057757862) (lf 3211615)) (node (lf 1261025489326342152) (lf 62128917192781) (lf 111225898279995991999184944) (lf 86871887822876)) (node (lf 12483674284) (lf 119311441764553) (lf 2072701) (lf 12483674284)) (node (lf 8389107741) (lf 123710025195679) (lf 3490077) (lf 8389107741))) (node (node (lf 82209907429036952849072136) (lf 128107132035271) (lf 1080992019110461640) (lf 3506533)) (node (lf 121508719730829) (lf 132506252353737) (lf 2023669) (lf 1753174)) (node (lf 3288719399) (lf 14832853147) (lf 1139544861982818492) (lf 3288719399)) (node (lf 11732696719070832476190) (lf 9371950412022486253726) (lf 3178801) (lf 11732696719070832476190)))) (node (node (node (lf 1409359877) (lf 55531042086981) (lf 1876069) (lf 3547567)) (node (lf 172037) (lf 15906513101) (lf 1080994217999302828) (lf 3506547)) (node (lf 53328528777233) (lf 12544308438262509879316) (lf 2072821) (lf 53328528777233)) (node (lf 16174686383) (lf 139103053766813) (lf 3187075) (lf 16174686383))) (node (node (lf 4764917767) (lf 56630151028807) (lf 57731273252903) (lf 3375445)) (node (lf 712727) (lf 14966972615) (lf 140203907735727) (lf 3473791)) (node (lf 15302230181) (lf 1540282755446259734) (lf 2056315) (lf 15302230181)) (node (lf 4228341787) (lf 69825498701915) (lf 3244301) (lf 4228341787))) (node (node (lf 110510650499205) (lf 1035941177416278150) (lf 1908841) (lf 3440993)) (node (lf 153933775536136) (lf 62128917192721) (lf 111225898279994892218925104) (lf 123155772080156)) (node (lf 7315267629) (lf 14564384969) (lf 68726792364093) (lf 7315267629)) (node (lf 16980091067) (lf 140202833862863) (lf 3227941) (lf 16980091067))) (node (node (lf 7674638256168252850312) (lf 8560262138234951729288) (lf 62129722662957) (lf 3424615)) (node (lf 52231030431767) (lf 8265082710607389065360) (lf 2007219) (lf 1966192)) (node (lf 3154436111) (lf 1810525) (lf 14093889002893577404478) (lf 3154436111)) (node (lf 17114325167) (lf 12987084341976450695248) (lf 3375413) (lf 17114325167)))) (node (node (node (lf 4630814725) (lf 11953940565911115702276) (lf 59930162274341) (lf 3342661)) (node (lf 5704425477) (lf 15906611405) (lf 69826572574823) (lf 3219847)) (node (lf 123705863954589) (lf 9003002018649834406084) (lf 16980549845) (lf 123705863954589)) (node (lf 12483715218) (lf 139103322218701) (lf 3260675) (lf 12483715218))) (node (node (lf 13355786375) (lf 56630687948871) (lf 13208337187768711561254) (lf 3490133)) (node (lf 118208171532435) (lf 14966972559) (lf 131407143362735) (lf 86871082516496)) (node (lf 1324114368627269638) (lf 118211661586583) (lf 8523833435) (lf 1324114368627269638)) (node (lf 12550824091) (lf 69825498701903) (lf 3408153) (lf 12550824091))) (node (node (lf 95118293082253) (lf 44535120453641) (lf 62129454227529) (lf 3539297)) (node (lf 102815008792731) (lf 132506252353743) (lf 1085498367650955440) (lf 1294366)) (node (lf 7315234829) (lf 15101272265) (lf 114852675792889672121417788) (lf 7315234829)) (node (lf 16980091037) (lf 122610245099679) (lf 3309863) (lf 16980091037))) (node (node (lf 12013707411) (lf 1695949) (lf 68726792429613) (lf 3309933)) (node (lf 8191210140627843104918) (lf 5704933395) (lf 2023603) (lf 131954818023496)) (node (lf 91277957943850287122137102) (lf 53332555767885) (lf 140204578824415) (lf 91277957943850287122137102)) (node (lf 1564849) (lf 12987084341976316379168) (lf 3506485) (lf 1564849)))) (node (node (node (lf 11074117765) (lf 117111478853765) (lf 107598678076773038304034852) (lf 3408201)) (node (lf 116558232961156) (lf 5436465223) (lf 69826572574767) (lf 3441021)) (node (lf 123705863938193) (lf 9003002017000365523092) (lf 2023639) (lf 123705863938193)) (node (lf 169332575600660) (lf 121510330736797) (lf 3416479) (lf 169332575600660))) (node (node (lf 13355901063) (lf 118211393167559) (lf 127008828350631) (lf 3424599)) (node (lf 2214780949) (lf 53331750412361) (lf 1144045712428351662) (lf 117657408552976)) (node (lf 163831125229612) (lf 9076770979996205891734) (lf 16980598971) (lf 163831125229612)) (node (lf 4094124061) (lf 69825364418591) (lf 3522841) (lf 4094124061))) (node (node (lf 96217938927759) (lf 12101424440460528091144) (lf 15638257865) (lf 3375461)) (node (lf 85837127663781805736280084) (lf 114912724066449) (lf 1007715) (lf 131951999451166)) (node (lf 15906218149) (lf 6376087635) (lf 1139548161054703836) (lf 15906218149)) (node (lf 8523341883) (lf 140202699579551) (lf 3260715) (lf 8523341883))) (node (node (lf 12013756563) (lf 1679437) (lf 132507057823949) (lf 3408241)) (node (lf 1318945) (lf 14698586323) (lf 9224480056518695862450) (lf 139652204838996)) (node (lf 11745419407) (lf 68725987057693) (lf 1148555359906676926) (lf 11745419407)) (node (lf 1450145) (lf 1013431976714698912) (lf 3424567) (lf 1450145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a386c2310651 0xfcc387c5b90d26 0x1c4e29885708e23 0xbcc195471583ca) (w 0x1544270830a8e2f 0x16842d1869f0c6a 0x115c20f86630cca 0x51a38cc46b0412)) (q (w 0x15c238dc1eb03de 0x1a74330471d89c2 0x16a431d832e8e3f 0x13a42b247218b6a) (w 0xed419745658ace 0x1434049819c8acf 0x148c1ed83388e47 0x1c9e354863a8e4b))) (q (q (w 0x1aa42fd47298c3a 0x694396c5b50e57 0x1cc6049872f8192 0x1cce1dc85870e29) (w 0x193434dc69d0d35 0xfcc39bc5510e6b 0x163c2e6812a8e73 0x32239dc0030b1a)) (q (w 0x125c2b7473d815e 0x13d427d85788e7f 0x11f401182268e83 0x14f42af83170636) (w 0x16d23a1c2ff0a2e 0x1d1e19587458e4e 0x1d2e0248749819a 0x190c2d286030349)))) (q (q (q (w 0xc8427683188e9b 0x157c27d831a8633 0x2cc0d243218a2e 0x1d4629d855e8e9f) (w 0xbcc18747538a2e 0x1d5e35486a68eab 0xcee19d84f50681 0x15441a0c69b0cfd)) (q (w 0x22c0ce4759898a 0x159e05485668eb7 0x157a3a8c50f0ea1 0x7b40a3475d89e2) (w 0x14ec2b1475f83d2 0x18ec354862e8ec3 0x1d96354864a8ec7 0x1da61fa87678d4e))) (q (q (w 0x13923b5c7630621 0x14b2345c5a90d16 0x144c296476d8a1e 0x46c1e983fc8edf) (w 0x147422f852c8ee3 0x1dd634985f28ee7 0x1dde33886850c81 0x18c23bcc72b0bdd)) (q (w 0x1df6326877b8d3a 0x194a31dc7650c75 0x6c406a46538caa 0x17c40cf41b186c2) (w 0x1a4c31943618b3e 0x1dfe270856c8ecb 0x15823c0c219062d 0x5bc0d147838a76))))) (q (q (q (q (w 0x86418c416f82e6 0x1e16354867c82e7 0x171a3c3c47d0ac9 0x192431545c78b4a) (w 0x1e2609f82750bc2 0xc3618684dd0625 0x1e2e1b781bd0ac5 0x178e09f859d0bc5)) (q (w 0x51a3c6c4ed067d 0x145c18d478f8a7e 0xa2c13847918742 0x1a742f8479384de) (w 0xe8c24185648f2b 0x18dc32a85f68f2f 0x1e6e188819f0f33 0x1e7633286850c69))) (q (q (w 0xfda3cfc41d0622 0x91419f477d8efa 0xc4e3be83128f43 0x1e6a3bec6550c6d) (w 0x1aa4335479b8a1a 0x1e8e1c7827c8cd7 0x1a9a2f0c5e1027d 0xa4c26947858f0a)) (q (w 0x1e9e148827c8f4b 0x100420182af06c6 0x1eae38e832a8f53 0x65a071c37f01c5) (w 0x1a7a3d6c13b028a 0x15540ce87af8eea 0x141c045837f038e 0x1ece349869e8f63)))) (q (q (q (w 0x109a3dac39f02e5 0xd5429647b7843a 0x1eee28e852c8f73 0x1ab431fc6930c7d) (w 0x1a4c31047bd8652 0x1f06131864f0f7f 0x14ec2bc47c387ea 0x17fe34985fe8f8b)) (q (w 0x15c40d187c78d5a 0x1f2e34885928f93 0x108c213815f0921 0xc3e586288f9b) (w 0x1cdc1f747cb84ea 0xfdc39a85548f9f 0x1f4634886288e6b 0xca23e9c4df0835))) (q (q (w 0xe3c1b647d58766 0x7640a347d781b2 0xe8c3d141d183a2 0x1876395861c83b3) (w 0x10622cdc59d0b35 0x1984185859d89c6 0x1512330c59f0c62 0xcdc3d684ff06d6)) (q (w 0x10407c80fb00f6 0x1ac432983ee80f7 0xdae32a8642866f 0x14f427f47a38c06) (w 0xdec04a830e8fb3 0x45403d47db8a1a 0xee40f287c880f7 0x4ea3e4c5310b0e)))))) (q (q (q (q (q (w 0x5f409d47dd82f2 0x13a43f0c57b0fbf 0x1f7c2c047e38082 0x1f8c29683330fcb) (w 0x1f9e020813a8fc7 0x14ec3f047e982fa 0x45439e86cc8fc3 0x4ec0bc820101fe)) (q (w 0x6740de81c70126 0x167c2d285b70bee 0x141418786310c6e 0xbcc37347eb8126) (w 0xccc1f183790fd6 0x15ec27485410a5a 0xfa428e82af0fd2 0x1fa6220843d0082))) (q (q (w 0x1f923f5c2c907ed 0x1104020851d0fd2 0x135c0ad84d28fd3 0x93415787e48fdb) (w 0x1be4289852d06aa 0x13a429647ef8082 0x1fc62c0857b0666 0x1fbe02087e30fdd)) (q (w 0x1fce28983490a59 0xcbc1d581f10b01 0x6a430185a50c86 0x69a3fac0af0262) (w 0x190e32185a50c06 0x16041d587f7865e 0x4c405787f503b6 0x10f422087ef0456)))) (q (q (q (w 0x1e8c19747f58a3a 0x1fee2a083e28ff3 0x1f7c2c0857b055e 0x14743f783230fea) (w 0x110421e804107d2 0x134c3f684928fbf 0x1f7e3f487de8fdb 0xcba3f4c543028d)) (q (w 0x2bc3fb47ef815e 0x8ac3fbc3b30feb 0x1b9c09887fd8de6 0x16fe2d385be8fff) (w 0x1ec436c807b0d95 0x5140bf817d0f92 0x1bfc2c385310276 0x14b43ff87f30666))) (q (q (w 0x10f402081310a3a 0x1b923ffc547087e 0x1ffe3ef87ff0a26 0xc2a400c2cf07e9) (w 0x1d9434f48038412 0x80c2a8830d100b 0x1414212842708d2 0x1554270830e900f)) (q (w 0x16842d2869f0c6e 0xa2d2c5f30bee 0x16922c9c5950b26 0x144440345958a0a) (w 0x16562ca819c8b4b 0x144421145f38a0a 0x20263ef86f28c6f 0xbcc18787630fa9))))) (q (q (q (q (w 0x5f40bc82008fab 0x97415e84d29017 0x11a423584130dde 0x168430f869f0aa2) (w 0xc3431886330b3e 0x4942d286eb0412 0x4441fb44138a0a 0x134c0ca82bd0d72)) (q (w 0x1a7c2a8846909aa 0x18cc2cf85a10c9a 0x1c6418686ef0c62 0x24c1bc85050412) (w 0x1f2403d86d68b4b 0x4ec0a2817f02fa 0xccc2f981c70d92 0x169437585110a5a))) (q (q (w 0x1b9c12186e30826 0x20242c385310faa 0x4c428e822b0126 0x10fc220843d0082) (w 0x1ffc1bc85050a8e 0xa3c249407b8fbe 0x1812209c4d509ae 0x76c2b745a58b4e)) (q (w 0x3a606b80e88c0b 0x17e2319c093033d 0x82c37a45a78b4e 0x177409f45f98422) (w 0x1544402830e8bbb 0xc3c27085508deb 0x1c66282862f0d32 0x9d23e4c4df0831)))) (q (q (q (w 0x1a1434146298c52 0x9723eac6510d07 0xdb23efc20908ae 0x1ffe2a083d901b2) (w 0x10428e87e30de5 0x16da3f1c441087a 0x4b22f8c5f10d3a 0x894148856502ba)) (q (w 0x4ea404c637004a 0x2024097c12f0282 0x1c3d648098612 0x9f429e84ff025a) (w 0x20240af812f090e 0x14b4198850f0082 0x90c21f843d0a3a 0x18ca097c50f0492))) (q (q (w 0x79439846338a1a 0x1a1431147ad814e 0x1b42406c5bb1013 0x97c1bd8203084e) (w 0x193c16487df07ee 0x168c31185b90b42 0x1fc0cb425f8b76 0x168608387ac80ff)) (q (w 0x168e16482cf0d75 0x1ae212fc25f019d 0x45412f85b98092 0x1b5a12fc0fb0232) (w 0x162412f86238f5a 0x75c363425f8126 0x434083880b01f6 0x5fc0be825f01fe))))))) (q (q (q (q (q (q (w 0x14b419983350276 0x10f4020851d0456 0x4bc28787e3087e 0x188a097c2430dc6) (w 0x3f42ae880b01fe 0x5fc0a2807f06da 0x14f4020813b02fa 0x120c13e853d09fe)) (q (w 0xccc19a86ef09aa 0x143c12484410a3a 0x4bc020813b02f2 0x14b421e843f0fc6) (w 0x3f6287843d0a3a 0x143c07e83310a59 0x16da07ec43d0a3a 0x1634001412f8ef6))) (q (q (w 0x3f437841798b1e 0x18c418740fd80f6 0x1c9c2f7417f8b3e 0x1cf43a2832c84bf) (w 0xcb2198c2f3015e 0xbcc05783338c86 0xc3c09780c8866b 0x10fe097830e86db)) (q (w 0x1bc22aec3ab07e5 0x14ec2bd458d80f6 0xcd43f087048b1f 0x45440543358262) (w 0x4c43fb459f83ae 0x3f42c683350dce 0x1104020851d0456 0xcd61aa824c81fb)))) (q (q (q (w 0x1b9a2c6c047019d 0x143c29683490ffa 0x4ec0be86e50b1e 0x10f402081310a3a) (w 0x33a318c0fd0882 0x1ec37e46bb811e 0x69a07ec63101fa 0x1c0a2d4c5a90bf6)) (q (w 0x15c03645fb8fee 0xcbc31d83f48dfb 0x1f8640680cc8e07 0x1bca111c2230631) (w 0x1c2a3f1c6e70766 0x1ec09885fb0fca 0x8ac28e82af0492 0x1ee31884410082))) (q (q (w 0x144c29687f30669 0x10421e80fd00f6 0x2542ca407b8a3a 0x154207ec507038e) (w 0x6dc27f433588d6 0x7142a941b98372 0x18ec1f7459588e6 0xd5c3fa87008bf7)) (q (w 0xeac157852d049a 0x1fc42bd858109d2 0x8ac098813b02fa 0x1de40ce46318082) (w 0x10f428e86308e17 0x10f6379807b0882 0xc2a220c2930849 0xe0c07e4631900a))))) (q (q (q (q (w 0x1aa6354865e81fb 0x1de626b828f09a9 0x1f96124824106b1 0x1fc611883bf065d) (w 0xc3a3fbc4970ad9 0x1aa435347fd8706 0x1aa634986ac8d4f 0x147422d840b0891)) (q (w 0x1ece3d986629017 0xce2407c3c90671 0x15f2408c3030786 0x1d8c18748138796) (w 0x74c0a348158e2e 0xf4c2be41cd839a 0x20662848310902f 0x1e2240dc2b10979))) (q (q (w 0x98240ec4a10946 0x1a4c34047298e52 0x10d433784c7103f 0x1d543b1832c9043) (w 0x1c523b1c2f30462 0xb742014823877e 0x198a413c397104b 0x1e7420c46638d26)) (q (w 0x1aa6354866e8f3b 0x1002338c6850ce1 0xf242004829879a 0xe64201482b85ae) (w 0xf0c1c483fc905b 0x20c62358552905f 0x199220fc25b083d 0x207c31046658d0a)))) (q (q (q (w 0x4c411584488c43 0x20ce06b81ba903f 0x112241ac47d0ac1 0xd042674837806e) (w 0xb3413243418aa2 0x20ee14784029073 0x1ba2cdc59b0005 0x101c21a483d80ba)) (q (w 0x8c42038436907f 0x210e03082ba9083 0x1a2422c7e90af5 0x19ba01cc0350072) (w 0xe4c18d466f8d26 0x7540e781468d27 0x143404a87fc839f 0x205617988148ffb))) (q (q (w 0x157a2e5c60f0b95 0x12bc3f448478842 0x184a424c5810afa 0x85610a82750fa2) (w 0x184e2af84f90851 0x15fe2bf84f10b01 0x1fa2c0c51f0fe5 0x14643db407f836e)) (q (w 0x1ede2298840836f 0x184a3e8c0a90fe1 0x141437a46138a2a 0x16662cc80028deb) (w 0xa2c8c5910005 0x16cc03940038b2e 0x165e2ec813e80e7 0x4fa2d9c5db027d)))))) (q (q (q (q (q (w 0x17940bb413f8bbe 0x1766313827482ef 0x9d22edc62b04e9 0x196c20442758c5a) (w 0x179632e84088bbf 0x1392204c6590811 0x1a3c27246278d1a 0x1ce34e807289cb)) (q (w 0x5da313c69d0c4d 0x19542de41778d0a 0x172632a85c88b7b 0x165a2d8c60f0b61) (w 0x1a5c2c845978d2a 0x16ce34b85b28b23 0x10222ecc6970bb1 0x1a442e744098d2e))) (q (q (w 0x175634885d48b9f 0x177a307c6910c31 0x19e400145df8d22 0x4fe33c813e8007) (w 0x166230ac6490c29 0x19242ed45998c92 0x171630685c48bb7 0x20c2306c2790e85)) (q (w 0x16940d246198a06 0x158a316c6b30c57 0x13ec324c48f02c2 0x145c18d83190526) (w 0x154232ac3930642 0x1a6c078861901ba 0x208c35986ab0b96 0x11ac29883bf03ca)))) (q (q (q (w 0xbec119859281bb 0x157a2e5c32b065e 0x140c06e46498c92 0x19663a6871681bb) (w 0x1a6c20d84df0aa1 0x1f2a32dc5030e3e 0xc3232ec2f705ea 0xb241324679811a)) (q (w 0xdec04683128d0b 0x4be097830c8d1b 0xdec046868f819e 0x1a563ca819c8d23) (w 0x15942b1815b0f1d 0x1a7629d857c8d2f 0x1d0e0c8818d028d 0x9d23c7c0a30b25))) (q (q (w 0xcfa3f8c2c3058e 0xc0c3eb47f389f6 0x11ea3ebc53d07ae 0x69223dc5db0cee) (w 0xebc1f946778146 0x148c34e482386e2 0x2106053872e9063 0x212e1ef81f11061)) (q (w 0x21360f283b90ae5 0x1c92427c2970ac5 0xe743c04851847e 0x20e041859890a7) (w 0x13e02a804f00e1 0x80202ac04d1079 0x125c219483d83e2 0xb1c1fb4855880e))))) (q (q (q (q (w 0x1e3e055878e90af 0x216608e81150d6d 0x195a42dc0a70349 0x11ac20c462b8c56) (w 0x217e1bc83f690bb 0x6b40f3813f0c15 0x182e05c87a083cf 0x1e860b4816b0add)) (q (w 0x185a41ec1151079 0x5600a82130b36 0x10ca017c02f086d 0xba153c2a3054e) (w 0xa04109402d805a 0x84e2038418805f 0x157a430c4850ebd 0x5342a9486388d2))) (q (q (w 0x1f242a9414d88ee 0x219e15f826290cb 0x532434c2cb04c9 0xcea0a6c4770fa6) (w 0xa1433044778142 0x29c0d3486b8502 0x21be242878290db 0x1812072c0e500d9)) (q (w 0x92415d4605892a 0xf7403082db0952 0x21240c982008577 0x59216dc1f1022a) (w 0xfda0b2c057090a 0x1c6c42447c18f82 0x16ec404826490e3 0x21d606682cb10e7)))) (q (q (q (w 0x64c0c7871b1089 0x21de1068260908b 0x8023d9c7b30831 0x15b243cc1950232) (w 0x6040a3487b892a 0x13e429f84490886 0x21f62b28563090a 0x89a399c7c70e65)) (q (w 0x21fe18d831d0522 0xc72440c53f0ac1 0x19ca3d3c31b0f4e 0xebc2ed48838b4a) (w 0x1cb40d44885876e 0xebc31441a9819a 0xd2418d4887876e 0x16f4063488985fa))) (q (q (w 0x223615482ec9117 0x64e0c9818f028d 0x14241bc846b0cc1 0x223e11f827c8cc3) (w 0xce2448c5330aa1 0x9ba449c23f07ba 0x4ea137c7930452 0x225622484430302)) (q (w 0x76138801d04d5 0x12ea44bc22904d5 0x20c43e284bb8306 0x213e42787829133) (w 0x2a44dc3650a89 0x1d9c2b6489d860a 0x14c42b6476787e6 0x120c1ce8752913f)))))))) (q (q (q (q (q (q (q (w 0x228e28d852c9143 0x21a2452c2ad0979 0x11d420c48698092 0x89a453c503040e) (w 0xa9c1fa48a98526 0x8ee018823a854f 0x1e3c455c135034d 0x22b62f085dd0b32)) (q (w 0xa86150829f0865 0x6403642a7854e 0xf5419c401980de 0x10f621e8444915f) (w 0x22c628d85690886 0x10ee21d82b1049d 0x22ce1c8838504f9 0x22d608882cb07e9))) (q (q (w 0xf4445bc2d10801 0x125c29887589173 0x161406e47598b0a 0xabc12840dd8166) (w 0x22f6289831c9177 0x211245fc4210c91 0x15e2460c521094e 0xd441b48c38876)) (q (w 0xfcc31d832a906f 0xcf4157824e8c77 0x231628f8305067e 0x231e24c822f0865) (w 0xfda464c4970ae5 0x18ea465c4cd0faa 0x75c36448cd89c2 0x110c03d8444919f)))) (q (q (q (w 0x200e284880291a3 0x18da469c40b0849 0x19e246ac45b0816 0xe843b046798412) (w 0x102c46848d783ae 0x15b246cc51d08b6 0x2b42cd48db893a 0x9d42e580ad814a)) (q (w 0x1ddc21948dd8c52 0x217246fc32f0eef 0x131242ec4070a06 0x125c3fb87858f0a) (w 0x238e28d869c91c3 0xc5a472c0d101bd 0x23a61a888e7843a 0x159241cc0491071))) (q (q (w 0xb9c26c48eb8726 0x1aa6354856e91db 0x106a477c2090619 0x18ea478c40708a2) (w 0x23ce1b983ad05f2 0xc3a47ac2e70801 0xcb247bc35b06be 0x102c27f48f9815e)) (q (w 0x8c18d48fb8a22 0x23f62898023862e 0x322348c10d0d21 0x4341bd812f825e) (w 0x22c06448ff811a 0x1e663cc819c9203 0x240e29084a70af1 0xcfa482c3cf0afd))))) (q (q (q (q (w 0x57c09649078a4a 0x242e0eb85649213 0xc72486c1d70ac5 0xf842bf490f843a) (w 0x7444b4911895a 0x14ec0ea8560912f 0x1a4a489c4890a2a 0xb6420046938a2e)) (q (w 0x19a62d38668922b 0x245e19e82af067d 0x246628f83490679 0x14b248dc58b0fd5) (w 0x1eea48ec51d08ba 0x79442d491f88b6 0x248e2d3819e9243 0xfe19c803f0679))) (q (q (w 0x249628f82fd0692 0xcec155830304f9 0xd3c1388793067e 0xd601a803d0a3e) (w 0x1e4e28f834d0a59 0x249e224803d067d 0x4b2494c12107f9 0x20dc137448b8916)) (q (w 0x14b427585130a22 0x1474002845f048e 0x9be08b83fc848f 0x332495c4f91161) (w 0x12ec2be492d8092 0x146448744bb8af2 0x214e28b8852921f 0xfa1a3c2fd068e)))) (q (q (q (w 0x1592497c4f109f6 0xc0418d483b9076 0x220623e88809263 0xc4241ac5151069) (w 0x145c46b49338f32 0xaac156857e91af 0x24de27d855e926b 0x145c145828f062e)) (q (w 0x24ee181803e9273 0x132a49ec1fd0ac5 0xd422444cb8d06 0x117c121851f112a) (w 0x24fe3b48572806b 0xce24a0c21d04d5 0xc0c19e4943849e 0x109c4848422928b))) (q (q (w 0x251e17382729213 0x218e20c836f10c5 0x25261c98517062d 0x8a21f2c27907c9) (w 0x76135801d0526 0xcec19e824b1139 0x5ec25e489d8a4a 0x253629084429297)) (q (w 0x253e25385210895 0x25460ef81e30f11 0x20023b7c3530edd 0x9409648018b12) (w 0x109431b815d12a7 0x11f43c3855f09f2 0x1e1e16a884282bb 0x166a421c455118d)))))) (q (q (q (q (q (w 0x9f2043c087012e 0x231e168809785ba 0x1cac4aac0af0349 0x5840d9814692af) (w 0x65a0b0c5630abe 0x40448041b380ee 0x148c18188ae92b3 0x1e061c88780915f)) (q (w 0x7140cd81530ab5 0x1f024adc69b0f2a 0xeac195495d8592 0x1dfe3bf832a92bf) (w 0x163a4b0c4dd0655 0x259625389638a42 0x259e24a83ab0afd 0x15b24b4c7c70add))) (q (q (w 0x1d524b5c5310766 0x42c067496d86f2 0x25c6158824c92df 0x25ce28983551145) (w 0x14b24bac4a71161 0x58c247497786ae 0xddc42b448f8532 0xe6e1cd856290af)) (q (w 0x100a4bcc4af039d 0xd44201497b8556 0x11744ba497d85ce 0x25fe1bc85f292eb) (w 0x135426c82ad097d 0x260e01282249303 0x100241dc3971075 0x75c3cb498585d6)))) (q (q (q (w 0x3642a284fe8f2f 0x1e0a03fc1b900fe 0x144c44440d98a1e 0x222617e89188373) (w 0x23a2468c51d11a1 0xa3449c48e98a32 0x24e628d857c9233 0x23ea440c5151101)) (q (w 0xe2c30648fb8a3a 0x215622888548c1b 0x213a462c0091189 0x161c4b5484f8a76) (w 0x1a56286869492d7 0x2262435c50910d5 0x14440ae48998a46 0x1a36086868c82bb))) (q (q (w 0x532432c50310c9 0x13cc225414d8296 0xa0c4354447888e 0x576230815c8897) (w 0x9d20a6c5030299 0x20a435c37106ee 0x123c07540838112 0x4a40cf40898aca)) (q (w 0x261e1498564891f 0x8c4065874511f1 0x262e14889829313 0x8c417d80a50659) (w 0x67c334841c931b 0x1d1438b441d8a16 0x2bc3b146698192 0x263e0b481a28e8b))))) (q (q (q (q (w 0xcaa4c8c2310865 0x191c1e04993814a 0x8c419643c18bb2 0x81c23684188bb3) (w 0x69a236c4e309ba 0x69a323c7b71106 0xed438247b78162 0xecc37047058772)) (q (w 0x1eaa370c7050db6 0x1c1605983bf03ca 0x1b1a3e9c7d30c31 0x1ad2087c6b7021e) (w 0x40e08781030212 0x42616782cb0ded 0xfba087c97b07f9 0x13321aec35d06be))) (q (q (w 0x236a0b8c16702e2 0x7c440b435f89c2 0x13340a7847a8d6f 0x1da43fb414f898a) (w 0xcc01b833a88f7 0x149412188108def 0x186e30d823c8ed3 0xa0e1fa828307e5)) (q (w 0x1e223b6c51f0ed9 0x175c09b4817857e 0x16642f048db8b32 0x12c0bc85aa92f7) (w 0x265e28d87c4932b 0x1c22266c2c90999 0x19a2384c51b0a3a 0x4741004669815e)))) (q (q (q (w 0x266e2d281a69333 0x128c0f189690345 0xa444c349698266 0x159429e83a6930f) (w 0x25e42c7499d8ac2 0x267e23a878892f3 0x2686082810b0d8d 0x66c0ce80130e75)) (q (w 0xec41d686288e77 0x269604a819c9347 0x8143e549a78f2a 0xc6400d826c9353) (w 0x1164222401b843e 0x18a4307823c843f 0x1cfe298873e847b 0x26ae31b89530849))) (q (q (w 0x32a4d6c19709fd 0xbf44a149af8b7e 0x1e224d8c51f124a 0x146c2bd49b388e6) (w 0x26de2de8958936b 0x16a24dcc5210af5 0x166c30d49bb815e 0x26f609284248c37)) (q (w 0x4ea4dfc2fb0c4d 0xbf401149c1807a 0x250a4e1c3930a2e 0x173c2ee4943807e) (w 0x14cc1ba85508b9f 0x271e24d8788938b 0x192c26f866b1321 0xb2422a83f508f6))))))) (q (q (q (q (q (q (w 0x26424e4c3b3092e 0x18fc337870d09c6 0x1c361d9896b0d5a 0x272e1dc810708f5) (w 0x200a073c0e700d9 0x1fda401c551100a 0x19bc4c847bd8f7a 0x1fdc3de86ad09c6)) (q (w 0x10e2402c231092e 0x2bc11881a71106 0xee01d824e9323 0x22b24e6c0470f1d) (w 0xecc3f749cf810a 0x274605180c88fdf 0x12861db84a10ad9 0x9d234ac0930d29))) (q (q (w 0xd6c2a849d3877a 0xdcc3f8435b8a66 0x154a4eac3f307ea 0x1fda4ebc5350382) (w 0x16cc2e949d98a62 0x4da4eec13713b7 0x26c11149df8ba6 0x1fdc26f84348447)) (q (w 0x8e419649e1892e 0x15b2056c0ad0b36 0x95410a49e38a5e 0xcb406582a30022) (w 0x95606b80f4842b 0xa1c38b88f70429 0x856179830f0622 0x4fe0e5813f0c0d)))) (q (q (q (w 0xa1e16d81d31091 0xa9614f82a50989 0x253216dc53704e9 0x14de22c84a70816) (w 0x181e1c083750c51 0x148420584a7043d 0x23de2b5868a843f 0x6924a6c4590845)) (q (w 0x23de47b80b18162 0x25324f2c4890259 0x7741e0494d8816 0x15e21e0c9510f12) (w 0x45435a49e789f2 0x178c2f241198232 0x2d4119832c93d3 0x27ae1588578816b))) (q (q (w 0xf8a128c251055e 0x27b634e858f056a 0x2c44f7c16d026d 0x82c4d440b18f6e) (w 0xc4410482148f6f 0x54e0a9819a9353 0x4aa4f8c2d3097d 0x64c10049f382a2)) (q (w 0x27de40d844493eb 0x111205ec0330179 0x18f447c49f98956 0x16f41b5821493f7) (w 0x27f62fe86030ef6 0x51a204c40913bd 0x1f2419a44898912 0x277e11888f88f93))))) (q (q (q (q (w 0x1c0a4d7c9af0c89 0x8de1d882c3046e 0x27fe282837906d9 0x280624d81330869) (w 0x9f24d9c4711365 0xc2a501c3890732 0x7c449c479d8f3a 0x1424431830a940b)) (q (w 0x2d411987288617 0x218e43980cc8e53 0xdb2439c2250f99 0x8243ce4a078216) (w 0x34606880f08f3b 0xbcc2ec86270c79 0x8f2078c4070a1a 0x1c5c19683bd0056))) (q (q (w 0xbcc2db863d0196 0x282602280ca847b 0x8f438b80ad13a5 0x125422340ad85e6) (w 0x274e11987ca847b 0x1c9c2de877d0429 0x1c8c10ac5ef0bee 0x187c3ef4a0b815e)) (q (w 0x28362f880c88fbf 0xcca354c6a9107d 0x1ca611987290052 0x79a41fc131034d) (w 0x130c37a4a0f82da 0xde4179853112d6 0x1dec3ab864d07de 0xde4179830f0c5e)))) (q (q (q (w 0x1dde26f87768987 0xfda261c3b30985 0x24ca508c111059e 0xb8420149338a1a) (w 0x28560de87229427 0x1c8c49982090429 0x23d61ab88f4942f 0x24c28682f3142d)) (q (w 0xf4c1374a17815e 0x24c2868a0a84df 0x28660e28a0e9417 0x8f250dc5d51345) (w 0x4a44bd423d8456 0x4ae2e7812a92f7 0x148425a81f30b1d 0x14862d3872283e7))) (q (q (w 0xdb22c7c151027d 0x98a2e7c37b021a 0x5fc2fe4a1d8596 0x287e33e84c482ff) (w 0x8c43de87770651 0x1c7c1854329892e 0x3c431e852f0ef6 0x101c10482f30bb2)) (q (w 0xc2e3c5819c81e3 0x1dde26287d507e9 0x5442b1881d13c5 0x1ac43918633037a) (w 0xddc322836b0b4e 0xfb40ef836f06e2 0x19a432c88150656 0x24c28682f30766)))))) (q (q (q (q (q (w 0x158c2d38a148f17 0x2054195836f0c8a 0x1f56049850d05e6 0x1cc44aa83eb02fd) (w 0x1f541d5857d03b6 0x143c179853b0a36 0x23420bfc0930a1a 0x2b240ec6b110f6)) (q (w 0x844395872711ee 0x24cc2f78795041e 0x24c28682f30e46 0x190c19540ad8776) (w 0x143418587628c87 0xe6e0eb839a8617 0x110c098822b0665 0x244c38d4763888a))) (q (q (w 0x1346268884490f7 0x14ec2bd82b50d39 0x21164b888948d3b 0x205247bc6830999) (w 0xecc057866907da 0x20721f6c0930a1a 0x1c5c27c852f06d6 0xecc28780af0faa)) (q (w 0x1baa1f6c45f07da 0x1dec31983110822 0x18f41b584e50b4e 0x1f5438b852f0c8a) (w 0x24c28682f3015e 0xd64296845b0823 0x143c191830907da 0x8021acc3b307d2)))) (q (q (q (w 0x1b0c0eb83ed8e86 0x1e2c29f81db0da6 0x19642e780ff0222 0xbcc05786690faa) (w 0x173e049850d0766 0x276a1acc50f06b2 0x77c0f18137024e 0x169c4aa81a70c66)) (q (w 0xc4439486390b4a 0x24c28682f30412 0x26f431946c3815e 0x1bac10a840b08fa) (w 0xd5c05786e30d86 0x143c22e852d0dd2 0x1b4e21580930a1a 0x2292394c9af0e2d))) (q (q (w 0xffc40584430302 0x1d54196836f0456 0x16dc2da877b0e4e 0x14342b482f30196) (w 0x13920c0c40b0126 0xdac01481e30812 0x190c32c840f0a5e 0x10443ea87170e52)) (q (w 0x2bc049850d05e6 0x190e22f89768813 0x77c0f181510255 0x6044aa8633008e) (w 0x1bac4fe821508b6 0x190c3718a170d86 0xeac1df86d70236 0x143c37480af0812))))) (q (q (q (q (w 0x1b4c21580930a1a 0x6061c3827c8257 0x46c45c883b07fa 0x101c05686d7037a) (w 0x104437583ab077e 0x94c1ab852d08c6 0xfb2208c0af0a1e 0x255435c853f03b6)) (q (w 0x27f4024856301fe 0x26241b78331037a 0x1d141188a1701e2 0x1ba405784110dc6) (w 0x143428782f30dda 0x4ae1ac812b0126 0x18dc21281d512a5 0x143c2e74359906a))) (q (q (w 0x158a1f6c12b0a3a 0xd5c41388b90302 0x3c405686e3037a 0x1f541df86d7080e) (w 0x9f2056c50f015e 0xe5c1c385291172 0x6f418585630dc6 0x46c0568a0b042a)) (q (w 0x2bc3ea83bf0dae 0x143404986e90dda 0x4ac28e84f10a1e 0x2bc0bf40ad87da) (w 0x4ae05680f18de6 0x1d820bfc50f0735 0x1434187836f142a 0x1dec3ca850f05e6)))) (q (q (q (w 0x23408080c90b6e 0x1b5c054817f0d92 0x1ba429d851b0d6e 0x2b4095839b8de6) (w 0x4ae2318976815b 0x10221f6c50d0c4d 0x173a208c50f0766 0x104628784110856)) (q (w 0x3c2294c4850e35 0x105418840f18822 0x18f42d3877b0c66 0xbcc05787170c8a) (w 0x23e2208c0930a1a 0x16fc39380cb04b2 0x82418886390c5e 0x1ba41ab80af0dc6))) (q (q (w 0x96628482f30126 0x10940bd847d1035 0x49408d82011016 0x18cc36b81db0262) (w 0xefc0de8955034e 0x102c4fe82150ec6 0x1bac05784091416 0x24c12c86e90dda)) (q (w 0x3c429682f30a1a 0x15a4056844f0a1e 0x1ba41ab86e284b3 0x10b41f6440988a6) (w 0xc2c0d3863d0a5e 0x1b8c4fe82150bb2 0xd5c2868093015e 0xbcc12c84090dd2))))))))) (q (q (q (q (q (q (q (q (w 0x113c28780f10a5a 0x17c40654215815a 0x854078839a84b3 0x856093897a81e3) (w 0x3c4185c51d0dd9 0x102608d86d68737 0xeac1df86e911ea 0x1b8c37784110b9e)) (q (w 0x147428d850f0de6 0x2b41cd845308a2 0xfb44fd439b81e2 0x69c2b5842f085a) (w 0x24c3ea89fd12aa 0xbcc37980af0a1a 0xc2c28d84f10a1e 0x2b607880ad0736))) (q (q (w 0x3c64b285290f05 0xc2e10088330325 0x145421189e5084d 0x104616583f08737) (w 0xfba20ac4b512c5 0x1d5c4f0442d8c9a 0x27dc224442f8cd6 0x75438d84148a53)) (q (w 0x1d7c4fa4415839e 0x18cc4f987228ad7 0x64a2e6c5cd0b9f 0x120c26c46599102) (w 0x1b4e1c785628d87 0x14fc46884ab028d 0x51a394c48509f2 0x13cc1ac4147890a)))) (q (q (q (w 0x118423e851509e2 0x26ac0ac842486b3 0x8f6098823c82b3 0x260a0c0c8270301) (w 0x13e431b8425130e 0x118423e850f106a 0x1d5629e827c8e8b 0x190a22cc45911a5)) (q (w 0x1d5432446438a3a 0x122629f84888f07 0x21123c5c4f91355 0xa3c32447d5800a) (w 0x158c2448564903b 0x20742af448983a2 0xe6e112839a903b 0x12644e34881800a))) (q (q (w 0x213e287884e914b 0x270a3b4c34b0ed1 0x144448f48d3868a 0x11b622b846c9227) (w 0x4aa48fc58513b1 0x142c247412b8a22 0x24ce2c489c8891f 0x16524a9c3491361)) (q (w 0x140c19a45958a0e 0x1ca622e8728866b 0x256a244c5150911 0x141c4d3495b8a0e) (w 0x11ee2c4847a92c7 0x1e7a4b2c133131d 0x16244e5479f8a12 0xa1e0f8828692e3))))) (q (q (q (q (w 0x2c2402c4551009 0x115419440b18002 0x1cfe2c2873e8653 0x190a4b1c1c712c5) (w 0x82440c49778a1e 0xa7e14f861a9033 0x51a30dc77b1031 0x7442b185650a7e)) (q (w 0xb4c25884d6828f 0x10de441843685a7 0x22da258c5a90b69 0x12cc458497b879e) (w 0x1b224c1c40b08b6 0x14ec0bf408d811a 0x269e28788a29313 0x26be1c383c707f9))) (q (q (w 0x26c627c84eb0ac5 0xbec05287470191 0x1c8639080c8814b 0x1ba23a3c4690ea5) (w 0x19223a9c6e50ede 0x25dc37149bd8a7a 0xe7413e49c38dd2 0xc043c849c78716)) (q (w 0x1c3c06443018132 0x242a4e4c3f50f23 0x10543b0490b8742 0x8040c686969397) (w 0x1ca639485628d2f 0x17824ecc24d088d 0x18a24edc1bf0386 0xcac2e582f908da)))) (q (q (q (w 0x278e145822693c3 0x1dfa4f2c2fb11b5 0x8f63f785a9047a 0x27924f9c51d0edd) (w 0x255c2d4832b03c6 0x8f24f2c0af0e4e 0xecc05787270eae 0x16943598570847b)) (q (w 0x43c171878293eb 0xe4c22d845d0806 0x1b943a986b906a6 0x32c064804901fe) (w 0x1474056850f015e 0x246413e475387d2 0x26bc3c1c403021e 0x1b5c1a983930236))) (q (q (w 0x2b438289af8dca 0x1c162da87570e4e 0x1b9437983931395 0x1c16056850f0e0a) (w 0xfa438287531385 0x76c4fa89548e0b 0xe842b186970a5e 0x43435c86c903ae)) (q (w 0x32c064804901fe 0xecc05686e5015e 0x1bac24789e48ea7 0x16a43f7845b0062) (w 0x16d43ca8727047a 0x10ac1d987530b6e 0x1c3c3f54753815e 0x3c408686ef0192)))))) (q (q (q (q (q (w 0x272c20a86c906de 0x1ba43a986f311ae 0x143c05780ad0dca 0x117c3dc40f18e0a) (w 0x147437286e30e0b 0x1c1628e87048ea7 0x1d4a4e1c36304f9 0x3c6056850f01e2)) (q (w 0x274a4fac22104f9 0x274e1328263040e 0x1fba2d8c5b10cad 0x1c9c2d489e50062) (w 0xcba4fbc3b3015e 0x2bc2d489e50062 0x244c32a49e58e4e 0x3c404086e906a6))) (q (q (w 0x27ee21589f68cab 0x23644fa84b70911 0x192c1fa80ff0112 0x13ec29e831f13f6) (w 0x1b241d081d70ac6 0x22c28780810592 0x1d4c37783b3011e 0x3c428780ad0caa)) (q (w 0x135c15487548113 0x75c0c7856310fa 0xe840a384ab0f2e 0xd4c22e851d0d9e) (w 0x242a18fc50f123a 0x143c1d081d70e52 0x22418f86c90913 0x2b437280f10116)))) (q (q (q (w 0xc7e369827c8113 0x265a32ac0890de5 0x272a369c4b307c2 0x235c3644729938e) (w 0x1956078808b0caa 0x1b4c0e8884f063d 0x74629d850f03e6 0x76c4f6838f1395)) (q (w 0xa7a0f9c32312aa 0x159c1fa802b04ae 0x16f41b58653019a 0x41c1da81f30c06) (w 0x1b6405489890df6 0x195437f86cb03a2 0x22c044842b015a 0x143c0788085011e))) (q (q (w 0xbec4c9402b8a3a 0x1ae02e806a8113 0xa2c078c2ad04f9 0x14fc242856a83a3) (w 0x25220f9c5630aca 0x145422c4257844e 0xbee17f8316853f 0x79a18fc5170716)) (q (w 0x6744aa8a010386 0x16d43ca872b0cd6 0x22c05780c90b6e 0x79e20384510a16) (w 0x1e5439389610339 0x22c06485b70b6a 0x180a22cc0af021a 0x14560598955136e))))) (q (q (q (q (w 0x79405987f90e9d 0x75438d89788ad7 0x1b4e17f84fe8cab 0xe2c38d83e31091) (w 0x195406c8761090a 0x36237fc51b0a2e 0x146c32a871b090a 0xc8c37f869d090b)) (q (w 0x1b2237fc51b07d2 0x1d840de875388b2 0x238c4f683ab0716 0x235c1f485170646) (w 0x42435c47558a36 0x1d3c301865307e2 0x7e403681030dae 0x73c06c816302b6))) (q (q (w 0x1fe60ed871b03de 0x106438382cf0d81 0x13fc0d988bd0406 0xfc426e82f109c6) (w 0x1c7c1b586530656 0x2cc3a785fd0c06 0x7e403681030dae 0x1fe41aa8973089e)) (q (w 0x7ac29d8517081a 0x58c0ad846910f6 0x1c6c0f781cf01b2 0x6ce46b851b03b6) (w 0xfc408485150d69 0x7e403641038206 0x1d3c30186530206 0x6cc38286d703b6)))) (q (q (q (w 0x3640b1815b06de 0xadc155871b039e 0x5841c5832307c6 0x7bc28b853b11ae) (w 0x6ca06cc3e90eaa 0x265c25982b9055a 0xe2c13e836f01b2 0x213c28b853b02c2)) (q (w 0x3663aa81ef039e 0x36606c83b50dad 0x40e2da87270acd 0x1d4a06cc6ff01b1) (w 0x145c3b081bd11ae 0x9f2084c8e30756 0x7c408441b3890e 0x7c428d869d138e))) (q (q (w 0x8c42b540d981b2 0x42637986d70dc6 0x7ae0de81d70ea5 0x145215bc3230dc2) (w 0x1bcc36b86c903ca 0x42423282d28573 0x64c376827d028e 0x1e5c2b1853f0a7a)) (q (w 0xadc15c83a10912 0x42619186e10a2e 0x27da15bc4650f71 0x255c247816d115a) (w 0x16d43ca872b0b52 0x2bc05280c90b6e 0x22c08681c3037e 0x1f8c36486eb0ea6))))))) (q (q (q (q (q (q (w 0x7ca0dfc3230de6 0x6fc1d0811503ae 0x3c426a41bf8a2e 0x13e441a81fb09b2) (w 0xe7429683150846 0x11f423083590716 0x422078c51702ba 0x364078c0f1037e)) (q (w 0x145c1d0890c8213 0x70e3f08262837f 0xccc0d384e3086d 0xb4e41f844883e7) (w 0x1bba06cc0d90de5 0x42406c83158b12 0x32408181e681b3 0x40e057808b021a))) (q (q (w 0x8c0fe897d1151 0x13d42af85631292 0x4261c9851709e2 0x43c30682e104f9) (w 0xe4c0fe897d0806 0xe7627d831683cf 0x95a1f1c1f11221 0x95e1c985170046)) (q (w 0x2720f9c0af03e5 0xb741fd43f180ea 0x1c2c4aa443786a2 0x36606c86e88893) (w 0x158c24184fb04ad 0xe4c28b81e711d6 0x120e0fe840283cf 0x261a244c563103a)))) (q (q (q (w 0x95c18b89190906 0x145c0f3848909f6 0x95e1a981e78726 0x13ec4a4448381b2) (w 0x9f41e382b88a2b 0x7f424383fd021e 0x13c42b1855f02fe 0xd4c1c9876f1146)) (q (w 0x211c18f417f8a2e 0x145215cc5170a7a 0x145c47585630842 0x7f43c144218726) (w 0xe4c0bf82b90842 0x24dc4a4417f86a6 0xe4c28b89f50366 0x3640bf84828367))) (q (q (w 0x1b8c22a86ec82ff 0x42432444218dde 0x145c27884f510a6 0x1452084c3530726) (w 0x209c201864904d2 0x15d2241c3930a2e 0x125c0f284190d4e 0x1bcc4d7850b080e)) (q (w 0xeac37586ef0dda 0x11a4101826907f6 0x14bc29d88eb062e 0x2b424481fd09f6) (w 0x1ee424189770726 0xd4c28b8109056e 0x1ee422780d902fe 0x5fc06c85170212))))) (q (q (q (q (w 0x23a427a812a8213 0x3641c9817f0212 0x42605686e481b3 0xf4420040d981b2) (w 0x18b43d5417f85ae 0xb5e0f280b30e9a 0x1cf2241c1f10dad 0x13841944515821a)) (q (w 0xe742b14329900a 0x154005439d8a2e 0x1292027c113009e 0x9f202ac56d02ea) (w 0x27820bac2df05aa 0x4410b44a5845a 0xb4a10bc26304ba 0x2402131c22b064e))) (q (q (w 0xc9421942d3815e 0xa2c211432589c6 0x4b2193c2ed051e 0xbfc3ff401f803e) (w 0x15ae02388768a7f 0x15b605481010199 0x1662252c4a5065d 0x1bca041c0830b1a)) (q (w 0x1bb43f186ef0652 0x24e22c6c3230dd2 0x1bbc39084850756 0x1b24081810d0116) (w 0x2bc2b4853b11ae 0x40c078858c8207 0x1bb437586e30462 0x179a078c0d90dd2)))) (q (q (q (w 0x95c07841038b2e 0xae06c802a81e3 0xefc16b40f181e2 0x14e40ef857084af) (w 0x115c104866085af 0x12161a688a2877f 0x3222c6c4ed0671 0x11ea076c0ed01de)) (q (w 0x24c06440ef8592 0x14e14480528bcf 0xcf419f83dd049d 0x78c09986a88513) (w 0x11143f384428cc3 0x13c427b88328d4f 0x1b063d785588d53 0x141c04a8383033a))) (q (q (w 0xdac4d446e1838e 0x1bfe17985bd0efa 0x141404a87990ff9 0x1c1e01f824e812b) (w 0x14f41c3850f1279 0x15921c3c38707fa 0x8fc19c453d83aa 0x184c0ea801e847f)) (q (w 0x86c243829b0aca 0x1c7c109401f85ba 0x86e104821283ab 0x8fe1e4834b047d) (w 0x7a14dc5b90dc5 0xf2445b401f872e 0x148c3e246138696 0x1cf6154827c8e17)))))) (q (q (q (q (q (w 0x1d723a6c3c91229 0xf0c1c3474f89ce 0x139e273858c870f 0xe1c13e851f047d) (w 0x118c114458d8696 0xf2437b826d04e2 0xbf400588c704fa 0xd2c1c3888f0b1a)) (q (w 0x9b40fe89868453 0xd2c41382dd0066 0x13ec2444033848a 0x143c28f8465067e) (w 0x9141a58397003e 0x122627887f2803f 0x12243a7878d0abd 0x121c00f801c8913))) (q (q (w 0xd2c1cb8489068e 0x2c019824505ba 0x136c2ad401d8452 0x12742b9401f8aae) (w 0xc32019c3b70b12 0x16fc04880cf0022 0x246326877b0cae 0x322114c38d0a7d)) (q (w 0x7ca007c0cd001e 0x110a0f9c1350472 0x91628e840b08b6 0x87e29b8041043d) (w 0x12261d985890651 0x3aa213c45b084d 0x144448440eb839a 0x11f414f453f88c2)))) (q (q (q (w 0xc641b7801e853f 0x97220bc203082e 0x10e212ec2a1045e 0x93a150c135046a) (w 0xe4441245578552 0x15ce0f2873e8ab7 0x10b22c6c22d065d 0x62a216c379077e)) (q (w 0xb2421641038206 0x1bde0f189b2885b 0x8ee21a823b0865 0x123a3a7c3731121) (w 0x97c47c47538f2a 0x1d5608d882884bf 0xff23aec28d07f9 0xd3419c4783870a))) (q (q (w 0x183c11d478d8a3e 0x1143db423b8c52 0xc3c18680cb05ee 0x180c1f5877b0b7a) (w 0x24c0d287310bfa 0xf2c3c6460f8a1a 0x118c28887cc8f1b 0x144c1ca83168f33)) (q (w 0x714093819a8f73 0x141440147cd8a16 0xb241df87de8fc3 0x1f9e1e1803e8fbf) (w 0x1b4a196c4e10659 0x136c3ce46d38a82 0x23423cec4e109be 0x8d432e47f389fa))))) (q (q (q (q (w 0x82413282610896 0x1fe604285908897 0x43c20183c5012d 0x1aa3ffc35707fa) (w 0x97c391406b809a 0x71c04a425f85e6 0x2c450d8088812b 0xa4c45f852c8163)) (q (w 0xc6419084f509f6 0xfda149c5170636 0x226c27f432186fa 0x118423f84228a2f) (w 0x200e1eb894488ff 0x1c0e1d882bf0e05 0x11409a84b10199 0xe141c8873c8963))) (q (q (w 0x27d2402c3fd0802 0x227419f8363055e 0xce240ec52505fa 0x20962928443056a) (w 0x20ce1cf838d04f9 0x203e2928249101d 0x7a41ac3911425 0x79a0e4c1c908e6)) (q (w 0x741c3810f0366 0x234c1f883930242 0x7617e869300ea 0x109a349c3c31289) (w 0x1db2213c5110816 0x9123b6c34f08ca 0x9162058709087a 0x1d9a21ec4631281)))) (q (q (q (w 0x207c1974709919a 0x207e05787271376 0x113217dc51305f5 0x21ec34e444d93ce) (w 0x215c153823a907f 0xb9617286c28477 0x21fa361c0050139 0x22a448543f187e2)) (q (w 0xbf41d083170046 0x7448b48478692 0x761c382fd0366 0x25d2424c3951251) (w 0x1e32429c91d09d6 0x10ee27d892f0876 0x12fa3c6c1f90801 0x2052269c4d3031e))) (q (q (w 0x84a43bc3b30a0a 0x266c352421388a2 0xade28982b69123 0x1f82382c5130e09) (w 0x1184296479d8f3a 0x134e26984d88fc3 0x7340e984ab0825 0x1c4e31687128957)) (q (w 0x1c4a44dc22d0fdd 0x1eca389c3b3015e 0x1043ee47b389c6 0x1962020c443088a) (w 0x13fa0c7c18f039e 0x1d403b833d06d2 0x207403e84fe80ef 0x1dc18d831d06ca)))))))) (q (q (q (q (q (q (q (w 0x102c292851905fa 0x11c022859280ef 0x14dc10f824c80fb 0x87e3a08724839f) (w 0xce21b4c2ad0552 0x13fe28f834905fa 0x243c10e84fd0f31 0x13fc1d2452586aa)) (q (w 0xbb4446827b074b 0xaa41d242ed851a 0x22aa1d2c28d04f6 0x148c41f402d805a) (w 0xee408383f48a6f 0xce411584328cb3 0x22623a0c2f109c6 0x208c11d47998796))) (q (q (w 0xf9613b83e48477 0x26623eec1111001 0xf6c3854801832a 0x1542b844ad895a) (w 0xedc15f83ee80ab 0x15c62918870857f 0x148c2b8865510dd 0x1c2e12589068ae3)) (q (w 0x2a0eac1d50cfd 0x1d6492888900ea 0x24b2361c0090d85 0x734074481d8222) (w 0x12ea074c18d0e86 0x60c3e2418d8a82 0x58629d857d02c2 0xd2447e80750371)))) (q (q (q (w 0x169c4d244bb85fa 0x1a6c43248238cae 0x60c25e48658e3e 0x11440ea84c690df) (w 0x11ac2ce881883ab 0x167638f877b0412 0x1aa3fcc08f0ff1 0x7a412a406b85be)) (q (w 0x32a089c1130e86 0x22c36642558536 0x1d3e281874e8537 0x1f62446c4e30839) (w 0x1b4c13e47d98606 0x2b437346d38966 0x108a44ec6e51133 0x3f4364442393ea))) (q (q (w 0x108a07ec6e50de2 0xe3436144238a32 0xc7617f831d062e 0x27d4211848b084d) (w 0x2352245c45b0816 0x1d3228cc299052a 0x22c4b7474d8246 0x1236246853c9157)) (q (w 0x11f44a6898b053d 0x91622d8244853f 0xfcc1fa8373102d 0x27bc0d342838506) (w 0x35c07c453d834a 0x22de287891c902f 0x912029c15700a5 0xe4421b41578856))))) (q (q (q (q (w 0x10de1a88780848b 0x1f9a3c0c50713ad 0x14443f047e78606 0x1ee61a987b88fc3) (w 0x10f223fc51108fd 0xf6c1b4443d86aa 0x22f628289c486d3 0x86a15cc38b0571)) (q (w 0x162c216421b8a12 0x20961248824885b 0xe9210fc3db043d 0x8b438143a58556) (w 0x211e28988468e07 0x12c2074c11d01d1 0xd1400e44b18156 0xd163d287ec803b))) (q (q (w 0x19ec13a83bb00a9 0x161430c405585b6 0x18fc19542db8a62 0x1fdc3b386ad017e) (w 0x21a05fc3b3092e 0xeee06780cd0156 0x1142cd808713a1 0x18ea1ddc3bb008e)) (q (w 0x52c20d463b815e 0x1a0c34f8663099e 0x52e27184dd0d42 0xcd220dc5070339) (w 0x1d6a26ec5310b0a 0x69233dc507038e 0x164035475b835a 0x1e9604c893080d7)))) (q (q (q (w 0xf023c9c4610f25 0x69c19582a302da 0x1cac39388f912aa 0x1d7441442a3815e) (w 0xb7412743c1879a 0x9dc1fd892f0672 0x1e0a127c4fb09e2 0x222c2fb475d878e)) (q (w 0x1e361b4878c8f07 0x20e4406c80d0195 0x1dac2ec48298092 0x1c1c27345d985e6) (w 0x9ac14888968e0f 0xbfc1c288e88ed7 0x10c6218877e9073 0x15f23bfc24d1129))) (q (q (w 0x19a21ecc54107b2 0xcc64fe833104c6 0xc3c17a82f70f6d 0x1fc41904669861a) (w 0x27541d883ad04ea 0x58c14c84928643 0x185445e802e82c7 0xbe14085e10f12)) (q (w 0x100a116c22d10cd 0x45c416428185c6 0xa662888792822f 0x2ea249c4ed0e0d) (w 0xefc32644ed800e 0x1d443f43bf9236 0x974225407585fa 0x73e4c181ce8897)))))) (q (q (q (q (q (w 0x59e0b3816b0871 0xdf41f782850aa1 0x63613d818c850b 0xea21cc1890031) (w 0x129201dc88f0566 0x9f2159c71f0e4e 0x205230ac3dd07ae 0x2bc4fe47078126)) (q (w 0x19a23c9c50d12aa 0xd7c4a84815857e 0x1d7c40b435f8e3a 0x13220c8c7430322) (w 0x1bac37882c908d6 0x13ac44a44c98dde 0x117c12386430486 0x25a321c51f06ae))) (q (q (w 0x25e1fe84030786 0x14b238ec3d50319 0xc3a40bc51108c6 0x24c4bf482d86f2) (w 0xcac0768a0e90cf 0x25540e28877034e 0xbcc1bc841b015e 0x18e42d385bf0b4a)) (q (w 0x24c4b6862f0e4e 0x222e37388778a1a 0x1b94445889d0de1 0x6dc010853e9117) (w 0xd54232821d121e 0x1acc218832e8043 0x1aa40c941b78c8a 0x6f404582010d92)))) (q (q (q (w 0x1bc2218c19b033e 0x12a29fc58701b2 0x21405280cb0222 0x4a42cb88ad0b56) (w 0x16fc2d38431024e 0x78c0ef86d7036e 0x255449081a703b6 0x14fc28580af0766)) (q (w 0x78c10a84308097 0x2243d582d703b6 0x16943ca836b0d66 0xecc02585fd0c06) (w 0x95c36b850b015e 0x4d43fa404b8a7e 0x1bac376804b0472 0x1c144b986f30766))) (q (q (w 0x13cc27a802108ca 0x1b9c377888b056e 0x13bc274830a8097 0x13640c189f08113) (w 0x2812052c1f709aa 0x71445641b787be 0x16d43ca872b0e46 0x77417b82110b6e)) (q (w 0xdb409785e703c2 0x24c08380a71082 0x123c456421586f2 0x1a9417b872b0b4e) (w 0x24c2a886f50e32 0x22405284690473 0x3f40de81c50382 0x14c42c3896910ce))))) (q (q (q (q (w 0x85436b81b70de6 0x1bac37686f106f2 0x13ac28080350dca 0x160429687e109d2) (w 0x12c28f834f0eda 0x2602025c6ef08ca 0x7dc3af81ed0902 0x7b60fd84aa814b)) (q (w 0xb5e33d85f11155 0x1b9a025c04b0dc5 0x251a185c6e50b02 0xb9c3d488bb006e) (w 0xdb645186f2806f 0x214c37944318a22 0x10c43b588f5006e 0x10c623282e70806))) (q (q (w 0x23d421883cb0de5 0xd5c37444318dd2 0x1bca218c6e30862 0x10c4371846512e6) (w 0x9f2218c6ef0096 0x9ac21e8345056a 0x11943828393006e 0xd5c173840306c6)) (q (w 0x3440dd426b91ea 0x13c427b85c9020a 0x64c09586030d7a 0x24840fb819503f6) (w 0x1b6426b87ed03ca 0x1c1c13e88b9056a 0xeac23286f10a0e 0xb9c201836306de)))) (q (q (q (w 0x34605788f506ae 0x14b401b8359112d 0x9ac068850f12ee 0x23d4173835708ca) (w 0x42c3c1867a806f 0x1c1c35e86cb0116 0x13642838043032a 0xa4414b86f1128e)) (q (w 0xdc41383910732 0x23d41d58465015e 0xd5c173840306de 0x42c47281ba806f) (w 0x1afc27484ef0b8e 0x7ec0c9891d0bee 0x71c33d81f7032a 0x1b3414d84d909a6))) (q (q (w 0x209c1cc82970de2 0x100c1b7846504ee 0x31a068c35705ce 0x180c35f85bd020a) (w 0x29c49081950086 0x1b6c26b82710126 0x22e415a82af0df2 0xdc068827d04d6)) (q (w 0x100c1b184650ad2 0xde47a835705ce 0x1dac2698297111d 0x184c14c86430b02) (w 0x23d42018363006e 0x11942b4835705ce 0x10c4377804b0dd2 0xeac2ba40378dc6))))))) (q (q (q (q (q (q (w 0x12e39989208087 0x31e0458a0d0cf5 0xb4a068c76d1131 0x1f8c364853f0e22) (w 0xdbc1c986e90616 0x13c43798563037e 0x1b9415b897303fa 0x1db423280ff01a2)) (q (w 0x21dc37240d18a1e 0x1bc4085c6e90dce 0x4ac296834f0377 0x6fe2888465056e) (w 0x1bcc3d684090215 0x146c01086f10dca 0x6fc27984f50a3e 0xdc37180d101fe))) (q (q (w 0x6fe387885e8043 0x6dc07e85870de5 0x1b9410a86d7022a 0x14b4274850b0de2) (w 0x9ae1a784650a3e 0x1b8429888130de5 0x48447686c908d2 0x7fc0fc826b0dd2)) (q (w 0x147c1a7852d09d2 0x7fe37886e508ca 0x42c04a81210d91 0x9ae37286e705e6) (w 0x14b437684eb0069 0x9ac28f834f03fe 0x34423286eb0de2 0x8601080370dc6)))) (q (q (q (w 0x24c2f383610b6d 0x95c08a86d6806b 0x1b9c0ffc5870d92 0x71c36481210dd2) (w 0x11942c089730de6 0x7fc09086e884e3 0x1b9c4b986f30d92 0x1ba20ffc4650b02)) (q (w 0x7942de84090a2a 0x22c33d84490bee 0x141c13886e703fe 0x25cc2c086f30de2) (w 0x119401b80d10042 0x13ac3b940218dc6 0x34601086ee806f 0x128c099896502ed))) (q (q (w 0x1c520b7c1e302de 0x163a0bbc9210f8e 0x69c0d2875b02da 0x9c6064810d03ff) (w 0x3ea0b9c39102e5 0xb543af827d07ae 0x44c034806f00ae 0x2e4026805d00d6)) (q (w 0x3344d086b480af 0x100a034c0a90ada 0x5ca035c40106c6 0x1e043c440a986a2) (w 0x1094110849082e7 0x116c2058511084e 0x92c4934297825a 0xa6e0cb87d88497))))) (q (q (q (q (w 0x26aa14fc29f02b9 0x4e412682770922 0x1a9c22284430282 0x136425e41398816) (w 0x50411282770516 0x18dc0ac89ab004a 0x144414f40258a22 0x674042873a844b)) (q (w 0x14344918688849b 0xad63ab896a853f 0x1b2215bc34d070d 0xd1637282d5812a) (w 0xd4623584570f39 0x23c3a9861f0d09 0xd6622b8047041a 0xce21b0c2f306a1))) (q (q (w 0x10c611583ab05e2 0x87e2598249043d 0x11162c5837906a1 0x10b621687df0862) (w 0x25aa218c0b90e15 0x8b44e944498f0a 0x1f43818628845b 0x6e2060c0850182)) (q (w 0xeac3e144918742 0xcfe19f833d0456 0x130a1dfc379077d 0x1a6c3e944a38a0a) (w 0x12ae23585030e3e 0x25d425384f91371 0x134e41980228987 0x111e2548249088d)))) (q (q (q (w 0x220214dc0070535 0x206c25e889504ee 0x1a6c3e444ef8816 0x13ce23585030e3e) (w 0x144c17e8349062d 0x14062d3867a89ef 0x1c9c40480b113a5 0x16d42dd82070e56)) (q (w 0x1c0c47980cd10c6 0x24ac2c140b1815e 0x13140ed83ab092a 0x193433f895507de) (w 0x8b228ac51d0bfa 0x34c039807d101a 0xec44d182750b8a 0xcaa039c10d020e))) (q (q (w 0x81c27080730bf6 0x1d3c19a801f0332 0x1a6c32d84f30f02 0x11ac22b83590a2a) (w 0x7e05782c90b16 0x234440f8495143d 0xacc33e40738a3a 0x163446e40d38cfe)) (q (w 0x5343c081028567 0xacc31e871f0d36 0x34c26784c502d6 0x40e235845706b2) (w 0x175c064872d0a79 0x2bc38185db0182 0x28640ce42b3808a 0x180c2fb8955034e)))))) (q (q (q (q (q (w 0x2a195c507015e 0xc0624883010136 0x5ca224c5870891 0x52c1af41738b2a) (w 0x5cc34c87570d16 0x127c24e88d1080a 0xdcc1be8449092a 0x141c16484570f9e)) (q (w 0x11ac2c383b30a62 0x1f640da88e28297 0x19a20dac50f07aa 0x17942ef80870c0e) (w 0x21e282877b07da 0x24121afc4bd0d4d 0xaa422643ed8966 0x50420942a98966))) (q (q (w 0x1112020c0410d4e 0x9e4245444585e6 0xf7427f44498da6 0x12dc277444d8492) (w 0x122e22d851d1306 0x51c4d8807b13f1 0x147428781d710fa 0x105c255407b88ba)) (q (w 0x51e34d846b10ca 0x109a0acc15b02b1 0x2114458415b8882 0x11ac37544178a3a) (w 0xf5449d88c2884f 0x8243724441915e 0x3fc3a444918dc6 0x127e1fd84030756)))) (q (q (q (w 0x1bbc44e84450de1 0x1ba437186e50dd6 0x47e08f8280888b 0x142426e87b306a1) (w 0x1f54439428188d6 0x1baa09cc40b0272 0x24fa255c6ef08ae 0x12de4438629093a)) (q (w 0x56e22d840b02b5 0xe0410786310669 0xf6c3e2420f8a12 0x115c14044dd8966) (w 0x1f3a277c3790412 0xeb61d683730a66 0xfca28ac5870e25 0xb14326807d110e))) (q (q (w 0x1a3c189877b0146 0x142410488ef025e 0x154437b856e8627 0xfce29886a30d62) (w 0x1426371834f0dcd 0x213c13e453f8056 0x213c4e185628adb 0xe6a2bac53b0a1e)) (q (w 0x1d7c34b429b8536 0x1b9a1cdc3a3091a 0x122c22143a38056 0x14fc12982248887) (w 0x9f2112c3a30692 0x1d441af429b8536 0x23544d582910282 0x143c28e829b090e))))) (q (q (q (q (w 0xe8c1a4853f04a6 0xa46112845b0816 0x121c25e81b504f9 0x143c28e89ab0d4e) (w 0x5140a1845b0816 0x51611283a30522 0x8940a287e50885 0x94c28e840b08b6)) (q (w 0xe8c1a4834d0a7e 0xe8c1a486e4828b 0x26744308878836b 0x65439182e5037a) (w 0x1a4431c85b90b4e 0x24c10488ef0dae 0x1eb4375837b01b6 0x27041a140db821a))) (q (q (w 0x12a43f986150b3e 0x1f5c13e87e5088e 0x147436886dd0f2e 0x5141d18349069a) (w 0x444347422588ba 0xdbc15d85b90d72 0x1f5c3cb807b04fa 0x89410486d70d92)) (q (w 0x14fc28780db0b42 0x5141d18349069a 0x1ba422e81b50126 0x123a03dc3a3069a) (w 0x1f406dc6bb0be2 0x12dc05180ab0b26 0xdc41bb82c90e62 0x36a112c0930626)))) (q (q (q (w 0xa7c26240db808e 0x177424e846f024e 0x180c29e42918c52 0x179c43185bd008a) (w 0x36c14885d50f1e 0xdc411281df03c6 0xb24049831306ee 0x186c2fe422588ae)) (q (w 0x1e3c2c9853d05ee 0x22343cd42918baa 0xa442db8a088537 0x163c2ee86950f1e) (w 0x49c04981df03c6 0x69430e82648523 0x197214fc0ab008a 0x1acc40c803308da))) (q (q (w 0x17f42d2877b0e3e 0x99431081708067 0x6940d180c311b6 0xa4414f80330cee) (w 0x89428682c90d1a 0x4a404984570536 0x1bbc37584910536 0xce12984ab0126)) (q (w 0xd240a281b500f6 0x10ac2a3853f0746 0xd34374807b062a 0xd34374407b8746) (w 0x212c37941b58746 0x2562112c3a300f6 0x16fc36b86c9014e 0x24c1b788ef0c72)))))))))) (q (q (q (q (w 0x143c2b182250a7e 0x76403d86f30a76 0x137429d850f0ac6 0x14741d1807b0de6) (w 0x76603d86f3082a 0x76c420884b0db9 0xf5436888e3021a 0x1054427827d071e)) (q (w 0x24c0da81d91396 0x1bcc26e81450a1e 0x1b9428e83a300f6 0x36a03dc3a30692) (w 0x26c45440db811e 0x1dcc149890b073a 0x1ec45b850f03ae 0x51620786e50742))) (q (q (w 0xfd20dac10d0d91 0x1bcc0da85890b46 0x1c425d83ab1096 0x10c402889e303f6) (w 0x194c0fe8227052a 0x15940de819d0bee 0xbf401184f71152 0x142c207850f0ee6)) (q (w 0x11344e381b90102 0x21a406841d980f6 0x17d440481d90d8a 0x7f40fd819d00e2) (w 0x89c2b28295037a 0x80c4f188a900a2 0x6e427b80230102 0x22dc218844d138e)))) (q (q (q (w 0x113c3b9850b081e 0xbf4287807b0f76 0x14610f87288047 0x29c0f2862b0cb1) (w 0x1b8c2c482c90dae 0x8c37780510de6 0x143c03d8773116e 0x1b940a2802b0dce)) (q (w 0x1dcc0f386e88047 0xae207807b0a1e 0x14635985a51241 0x8e011802b0dc9) (w 0x8c03d89130dd5 0xae03d89128047 0x151c21580330dc5 0x8c184807b116e))) (w 0x1dca015c5890056 0x19c07b0a1e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(7,153933775552517),(10,25390246441303524251942918),(12,7674638256168252850309),(13,66498890031625530464845957),(14,9335160512714548895957),(15,347126566556781132902194606301602277564449),(16,16174153800),(17,16980435028),(18,5152323846001486377415899858141349),(21,9335092942770642231393),(22,13209264929842041470983),(23,4237315833064060052331447688485982051433283588),(25,16980435145),(26,522464288435339286),(27,127008828489929),(28,6494006103054195196039),(29,8486484176836352336015),(31,9076798002144061571207),(32,623996137630140586041573933282),(33,14094316844858177601598),(37,69827377766431),(39,62871559003799304453374097),(40,25703735327),(41,1207024624592855044),(42,8276168943170207768622596469932108),(43,64987179116067311471173767),(52,84630637246792046993465352),(53,1013430327178821792),(57,315820422545150700771315675548888779645008),(58,604183656134310872472079630468),(59,571997517233665424539738333316),(61,16980435161),(62,218257957208073),(63,5152356035465265054677790669119643),(65,122414069741442848218300422),(67,69288544883577397217678562338313674758),(68,74055598637826858986758301),(70,10469679125),(72,1589821251701178373),(74,68725181661213),(75,68010194893611054118019232),(82,76775681921134053354365087),(84,1013427027905683604),(86,16979255381),(88,1427417851171453351366704071752212640847429636),(90,1540278906820042759),(94,117657878806665),(95,21270224100669843269107833546367189013),(96,2596388616839076195150266489806857),(99,68721624457238),(104,917576),(105,913633904873680445237696315396),(108,16979599447),(109,55530236411909),(110,314474553079768619037713752093),(113,703187724824897537175839735820),(114,547232368000732618430704918670),(115,547232368480420023590592848014),(116,8117364616987958976652),(117,8117351106738832703628),(118,1261060126694170644),(119,314473646385412920766806695968),(120,1139536064346128471),(126,138552693457024),(129,11693407049046544828913286178101755545439688638480),(132,16980279383),(133,123159665344637),(135,1013430876934627488),(137,6530863560755663478926),(139,8302007725051778162845),(140,88521356574736),(143,8302025743848334139537),(149,135255299989705),(151,3394583752916426997780),(156,343045504566678581970258927185929457729736),(159,4575067281746162974748),(163,69290390808170320349749748962335432764),(165,4706090994733344351787959118913609),(166,940942028977764200924332826669),(167,500916914270852575423036924143193675120716),(169,1387172464219881517),(171,130857387729022),(172,9003056068993060577453),(173,1099005318041018532),(174,139104396026076),(176,9408979023553902657756),(177,138554371768461),(178,626470504595802700874704461969),(179,13208337187766832341039),(183,1914200274458435631),(184,111225898279992691584786471),(185,63140926257734657605039014427463614510),(186,119860794826897),(187,576530579681165343),(188,213856219611140),(191,8892344072205310886047),(192,76472860120872743329144992),(198,9408947495057036656859),(199,139104396026033),(200,67101913856677374468432014),(201,16174760113),(212,279244069765562376),(216,1270082716897075218),(217,76473007712840831697854670),(218,10469777441),(219,140204511518879),(220,120960709206164),(221,138553499238612),(223,84931761757413854608490528),(225,31435023117833409923301384),(228,114852675792884723244965917),(230,12685000861),(231,9408924972111030304968),(232,131406270963909),(234,2596435665512741196743906431631408),(243,9335079445721628975304),(245,1139514616083890263),(246,76171219011327288455700637),(249,57181517570055),(255,11437539805591303847958),(263,316950433490434823809950957645),(265,107598678099293235598630980),(266,37783211971508555792162847),(267,6653432566578965862614287772098630),(269,107598382910852910686052425),(273,8449599696438547423365),(276,1148538315798208669),(278,446467747412980025510776346160351812845572),(283,316946806011927639830441492502),(284,1427417854162500312950190364459343438556807212),(285,267919558579647036085195577002608950073174416547184672),(286,124830151204862554710745175),(287,9076811512392852299977),(290,1013431976244912329),(291,127008090169479),(293,609136625549358438073786581127),(294,11363716821941467054086),(295,621515421257923492424256774349),(296,77078245480481431196590214),(298,1261117856490373140),(299,70377267716127),(300,169876023050248),(302,886464203882927368394676707396),(303,47834460635196),(305,767597181855171776098045976647),(309,117661972570237),(311,9408852908468805558429),(312,767607453739538207461098045460),(314,224306412503116),(320,21270224108097483541731617741556228164),(321,58488628272479895562369179901885775904),(322,7708187197865530132002978174582861),(323,9408947495606255083677),(324,4990042280206309504225031536951430),(329,9335133486168378351764),(331,76171182113334440890826884),(332,132506520920279),(333,3837377677627759034388),(336,13208364209916567166983),(337,124825133055444415245025324),(338,111225898279994892218916935),(339,7261974186584418533846754320310304),(340,77078097838970448727629990),(345,2596400998355199963284306714165257),(346,15237582630763625193559),(347,139103322202327),(348,9335101965918990434517),(351,106390195064580722184020041),(361,153937466621981),(362,85770296270930),(363,68721423032328),(365,14020097521898996146236),(374,623994323614149801949261340872),(381,990912329042010308),(384,9335025397028340605062),(389,15569961044),(390,1531274456545656852),(396,990910679573102740),(398,9002997515050206920839),(399,1139531116745236676),(400,1010265462251925886637043277856),(402,108202919607636519708975187),(403,4949502224636011730346007116497096),(404,38690312209626244867350601),(405,15790980449373740318740),(406,1540298698364862486),(408,334876401347877413012106193432564451164180),(409,391858252255903766),(410,114852675792889672457035868),(411,14130782474546442895440),(413,999917878962077846),(415,2743285699111548401398407887476824264908472328),(416,21270183535851543029116124291243049008),(418,116558702551122),(419,1139528917520589001),(424,316950433158339382339848257609),(428,508962289740226565),(429,114852675792886373586559067),(430,12987084341976249294928),(432,316950433158339382339982499913),(436,1148536666665394383),(437,3514711),(438,134155989614718),(451,1139534415481471191),(461,626471411917410746401077567633),(462,9335043411976606220476),(465,16980435158),(466,9298167940976609992911),(470,316950433269051374728678924368),(477,1842126184927272992),(479,37783101282034714451451936),(480,8302007728900068868255),(492,1148553159608090783),(497,140203907473567),(498,1144037465621373086),(502,1148544913673674942),(504,4949472509238775234879742398357636),(505,582584682392754747839865506177624369119290),(516,15100813342),(520,106389051217826614434070545),(521,76171219038349435975631020),(522,140204712976573),(523,77077581330138584218927238),(525,169333179777044),(526,3837377684774584614932),(527,7220825053633943386419414843031561),(528,131956832010345),(529,71335183677961896652873934),(531,125352715100269),(534,4990007617579657207836815506710601),(535,1022577162761933733861903810598),(536,8523368657784919023751),(539,9003024534998502449353),(540,7674566190327676313649),(541,5172635967072812137148966724362440),(542,1031441426616492230),(543,10367592637564782788628),(544,631424986976117397911269728456),(546,72543961901099340541788247),(548,347128892969727367349435596323259705344132),(549,38094378702794941740780621502410766070703569567748),(550,1040449725718454431),(556,436900846740406301),(566,13134590742770001485897),(571,999917878962077719),(573,314473646385412920766806753312),(575,1085493419445952708),(577,17114325022),(578,1148552060969165015),(580,4685981958111478079561),(583,169331568836613),(584,116561655144517),(585,609140554521360683072675758280),(591,557139516568430164708493017096),(592,115457138711704185628008527),(593,316951038064025093367906607124),(594,7221384604042746940835614601428996),(597,131956697014345),(598,1148557009375387855),(600,56629748039687),(605,122060556394709),(609,140203907670206),(612,7464550728467575935299639795327024),(613,128453091209504457738551344),(614,911162558709727164257830248496),(616,1148553161084838065),(617,73752444949314405359919237),(622,9408979023553030185167),(626,1927607718509297746),(627,1103503968993730758),(630,86871553130629),(631,316951038064025095567600951369),(633,1032480683002429799766124363844),(635,120960709206212),(639,122060220833990),(640,29059162141),(644,14563328072),(650,572025878663061566),(651,5152356035465265054683841405862066),(652,127008962617485),(656,29058834492),(658,76171182104318444939321492),(660,628947897750361596845895303334),(667,1148557008570081487),(670,1396277519539421190),(683,1035942826683719814),(685,8302007727800557576352),(686,12987512200983682449440),(690,139104060407996),(691,1540284404713701407),(693,12101532542244949114885),(694,1148557007831810236),(696,9408979022454189703383),(697,14093884498193834369055),(698,1148557008167354556),(703,140203706269886),(704,15571017941),(712,216055242866692),(713,218254266122244),(714,14020102025499227594797),(715,213858904293420),(716,222652312633348),(717,224851335888900),(718,8458074324795586113269525281054740),(720,69825498619935),(722,3547447),(723,3547445),(724,27716272150),(728,2892049),(729,216057927548972),(732,9664274441),(734,3514649),(735,3547417),(739,3514653),(741,119998505593084561550655492),(742,1747565986922012676),(743,1387269220639350788),(748,287233222164179615408371974164),(749,222657145061452),(750,217707194990636),(752,222105241501740),(753,224854020571180),(755,153937332404246),(760,2531609),(761,4722929483406306148372),(764,1026930671908069381),(767,3449143),(770,14094388937636990410874),(773,74356907868128918866485383),(774,9335137989218249908424),(775,240189082930376402895228092438),(777,1013428127551529120),(780,114852675792889672457035836),(785,86869942116384),(787,1878068122608222290),(788,217709342736460),(790,25703202838),(793,20670226468),(797,38689205319407381590458400),(799,3449175),(801,127008694264009),(803,3800484190580187119638),(804,76473782561672415852331212),(809,3514721),(810,1148557009711145149),(814,3136320334185749331972),(816,316951037953331121976131756079),(817,3449189),(818,3481957),(820,841834288957411169594207535110),(821,3383655),(823,3449191),(824,3481959),(827,20804255763),(828,12544240884268099248157),(829,20670554141),(833,3481969),(834,99136086640987943144554504),(837,1860053724098740306),(838,38689906309189132674957341),(840,436895897662758920),(841,9076811514592278274198),(842,27985092668),(845,3416445),(846,1148557009710866622),(851,9076870068535266394286),(852,9113547359708362563741),(859,1148555360443572383),(864,93394131800751464596078652),(865,10470203527),(880,563017030879059997),(890,316950433490412300864011780116),(894,62870636653085369849487502),(895,129661574190153981327753236),(898,15503892681),(900,2596462899286431431996622846033942),(901,8523368657784918950023),(902,314474552969101674194794111049),(907,1540282755446382614),(908,124524082349799007863873556),(909,17114325164),(910,9408947495057036632279),(911,3416421),(912,3468379737510031573012),(913,20670226492),(914,9408812373322977894598),(915,3383639),(917,3383607),(919,34087008124948),(920,46733405192214),(922,2596457951153752739105010149195808),(923,106692426510490925729153116),(924,2596457951153752788647355769126944),(926,119860794851527),(927,14093884498193834369086),(928,7261711771709979369254528056352851),(929,12483698833),(930,9335137994715539505340),(931,1148557007966085229),(933,28412966863747914834034705),(934,1013428677844263057),(938,1013428677844271263),(939,3383679),(940,2576175539736601708340871393149008),(942,8302021240249243664543),(943,12819202207),(944,1148557009576755388),(945,609138438975003871652071751702),(946,3449173),(947,316951037953331118127237005344),(948,1040455223679312073),(951,135255501316309),(952,1148541614803320991),(953,134155922505929),(954,3449141),(955,2596428236965737314757292803620896),(956,1085498367650930864),(957,3416405),(958,3514709),(959,609136625549358436973670891654),(960,1711438235534458939),(963,71939277553794800009076881),(964,3320765255823988736044),(965,9261364533069216522412),(966,77077323035183658147897535),(967,26642407428),(968,194065949966356),(969,450407797197619220),(970,3416373),(972,77078356133924276428005582),(975,257522057164249056065618214932),(976,14093889002893576904751),(977,2810167),(978,9003002018649833971859),(979,73752518749803148616515732),(983,3121461),(984,576529479968235549),(986,7969952819276588228756),(987,27203967239142594794635270),(988,1013427028241186973),(990,2596462902913799227184365234176070),(991,3449161),(992,2596405950115430860254854288506888),(997,3320765255821304053764),(998,169333180112941),(999,2596457951153752788647355769126992),(1000,12618144960200697258015),(1003,1139531116677685405),(1005,1531277205324840989),(1006,12987079847173117689873),(1009,139652338819167),(1011,9076811514592278274183),(1012,140204578291884),(1013,106390195001530327400783904),(1015,1540300898059345990),(1016,1837530776884428881),(1018,51682885550118),(1019,115457138711704186299146334),(1020,26373955590),(1021,77078282274886538522902686),(1022,1531292598487629853),(1023,1148541614803198112),(1024,1085471976418680977),(1025,9076784491345179041942),(1026,8302034751048126095520),(1027,332154142371945100605238879926024466505748),(1028,3481929),(1029,127008962560166),(1031,8523409190731657134287),(1032,9076811514592278274246),(1034,479174067410965116580850011471509679407110),(1035,135255299915977),(1036,12544240880419607224340),(1038,1261061226876813329),(1039,124830667718256849698144343),(1040,2596428236965737314760591606677542),(1041,1589834445840941085),(1042,70126220951342823417462991),(1044,34155991655680763442135057),(1045,8892344072205848141984),(1046,102763306875732796031778836),(1047,8302021240249377882269),(1048,1148557008100319422),(1050,8892344072205713907872),(1051,9076843046387410083975),(1052,1031448024424554697),(1053,9335065929974206136480),(1054,1148521270884950173),(1055,1148557009711046863),(1056,34087008198676),(1057,13208377720165357969481),(1058,609138741206458775317889220742),(1059,9335079440223869403293),(1060,1013431976446304413),(1061,140204712845471),(1062,14093889002892771991583),(1063,140204712763580),(1064,9408812373322977894601),(1065,140203907670232),(1066,13208440776058035019846),(1067,106390195001530326931054624),(1068,88521222373392),(1069,20804255775),(1070,107599010140684363347304516),(1071,106390195055573522459525152),(1073,31435023117832310411673608),(1074,1032480683002407281767987314748),(1075,576529478290415676),(1077,1837521980522930254),(1078,20804059167),(1079,1144046262788145343),(1080,1148553161084747948),(1081,41875631369449486008200261808541991044),(1082,257520847316015649066422771720),(1083,68725987008597),(1084,1085471976418697361),(1085,140204712960191),(1087,604183655912936430039030988932),(1089,2941239),(1090,1824027674583752780),(1091,1783495277937418316),(1092,122060220833942),(1095,981902929958609095),(1096,25568788502),(1097,74356907868128919269482655),(1098,9076843046387410583686),(1101,12618144956902162423881),(1102,16980295892),(1103,14093889002893778731102),(1104,1148557009375371469),(1105,140204109005016),(1106,34156250045217882449068076),(1107,107599010100150317097787465),(1113,123709890928846),(1114,12987084341976450539537),(1115,139104396042456),(1116,8302007724501753921695),(1120,140203907670193),(1122,8486475169636828758163),(1124,115457138711699237825658942),(1125,2596428236965589709276756016758816),(1127,16980090908),(1128,1071984270166999137),(1130,129757876101316),(1131,140204712829085),(1132,130857387728993),(1133,3763342978061292322820),(1135,272378244514564324466885181462),(1136,2596462902913799249707862003007568),(1137,140204712902846),(1139,73752924596188818204934345),(1143,12544240884268099248148),(1144,107598678099293235598630948),(1145,38690238350585758451236886),(1147,1052287723188260515596330410032),(1148,188022327492678),(1149,1126026915805282482),(1150,990910679573217413),(1151,436895897662758934),(1153,1148555360108077278),(1161,15504023768),(1163,9076770979996205965462),(1164,1139529467276435661),(1165,106390084321065885143474208),(1166,134156593717464),(1167,14093884498193834369118),(1168,20804788255),(1169,238052052336660),(1170,122060220833927),(1177,38387564200849228427763744),(1178,140201759989950),(1180,140204511576254),(1183,316951037510550711912844738592),(1185,609136020754362200886062203080),(1189,1144046262788145329),(1191,9408924972660920205478),(1192,4685878361574743728172),(1193,8486502191235465855176),(1194,20804460606),(1197,1878071421747036205),(1198,2596428235151942702909336152440840),(1199,1540353673946349590),(1201,229256563695645),(1203,140200484135007),(1204,576530579479912495),(1205,14093884498193632993367),(1208,38387896287281850679427103),(1210,140203907670242),(1213,9408852906269178667168),(1217,140203236565199),(1218,8892344075504449749137),(1222,1540287703248609299),(1223,170427591024678),(1224,4058752127208035786790),(1226,2656412220204165152772),(1231,309517956776577237110430744620),(1235,140204712984792),(1237,9003074085041039229100),(1238,75566940623001156505256082),(1241,37783101318059662709833774),(1242,140204511707326),(1246,76473561182722535221584076),(1247,15385134060406557040659),(1251,139103053717710),(1252,38689205319400780829212692),(1254,218257957249033),(1255,93695551310647015315251204),(1260,589329584920738304981307015302),(1261,222105442828317),(1262,3763397025106856566790),(1263,1540287703248683081),(1265,1026935627428962436),(1266,15237582618118167650308),(1268,3763586205429203845164),(1269,9408965512753544028359),(1273,127558852813013),(1274,1031444175731146949),(1279,37782510914158511813476372),(1280,13208377720715449483311),(1281,123709890871453),(1282,140204511576223),(1283,287229897544375163892078379025),(1287,4648863266889389105182),(1288,12987084350772745043985),(1290,20671078485),(1294,99135754568056224639754248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1581945,get4 s1581945 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1581945 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc019802b0ddd 0x15b2015c07b116e 0x137422f8441082a 0xe8c01589a70a76) (w 0x15b2015c07b0a3a 0x227420a84dd0882 0x1ec28e89a70a76 0x952019c0230612)) (q (w 0x5161b78071887e 0xbc419d86490142 0x9241e4874d09f6 0x1434049827d101e) (w 0x46c1e041d9870e 0x6f407f883a843f 0x1e542de87230192 0x29c49085fd0c06))) (q (q (w 0x76410f80930dae 0x143c48983a30dd2 0xac011807b116e 0x1ec3b980330de6) (w 0x91c44a40238a1e 0x6ea015c45f0a3a 0x1dcc289802b0486 0x207a015c0370046)) (q (w 0x1c8c2f7872b04c6 0x21bc100403384be 0x97c3b181bd1296 0x1b9c37280af05e6) (w 0x190c01186f104d6 0x94c06884c10e0a 0x91c44a82410456 0xac3b984eb0a3a)))) (q (q (q (w 0x280c3ff403788be 0x97c373407b8242 0x1bc40e381bb8dca 0x8ac38286430046) (w 0x13ac28e8247112a 0x1b2422f802b0ee6 0x2254120803700f6 0xac3b9824709d6)) (q (w 0x42a015c45f0a3a 0x1bc41a7835506ae 0x342015c0230056 0x15642c580530092) (w 0x170c2d681b10f62 0x2ac006800302f2 0x38c06f80a70146 0x171c35280cf0192))) (q (q (w 0xdfc2fb85a70b7a 0x22c283867b038e 0x8c3784003821a 0x9f2001c003001b) (w 0xd3434983c10e9a 0x1bec37c86d90d7a 0x6bc09b81a2806f 0x14c07080d5027a)) (q (w 0x16442d785c10ba6 0x11a446a85f90f1e 0x138417a82030dc2 0xdc1c18095061a) (w 0x29c05180ab01fe 0xb5c06580cf0142 0x22c015851d0856 0x16f42f7872b038e))))) (q (q (q (q (w 0x19ec2fb877d0b8e 0xde01180030de2 0x4f40d788db0345 0x1e3c06f85c101aa) (w 0x22c05380ab0186 0x171c2f7872b038e 0x236a029c67b0bee 0x69c0d2802902da)) (q (w 0xbd417b801100a6 0x10ac1c18095061a 0x1df42f7872b0116 0xdc372867b0bee) (w 0x12ea008c0230de2 0xa617e880f1166 0x1b7c11082db0db9 0x1bcc1c88921062e))) (q (q (w 0xf341e183cb04fa 0x247417e880f0052 0x169c35286e70a26 0x71c33d85ef0e56) (w 0x8c37886e90022 0xd4c1a48700806f 0x244a008c011006e 0xc00840378692)) (q (w 0x245c22680ba8007 0x1474003800509a6 0x4617e83490a26 0x217a029c1590401) (w 0x78c4cf40958f22 0x227c2b78551075e 0x12543798531057e 0x35628388d112ea)))) (q (q (q (w 0x18a44a8878f0349 0x1544272847505ea 0x16942838531057e 0x1df4351877b0c9a) (w 0x169c3198127091e 0xde404988ef0c72 0x1e941cf827c81bf 0x2474377407780ee)) (q (w 0x2722070c5130692 0x1b8c16486d7020e 0x38e218870b0142 0x38c00580990d91) (w 0x1d443f83ab0102 0xbf41a485130056 0x4436440998b16 0xdc04c80e081c7))) (q (q (w 0x1b9201bc0e3001a 0x3428e86e3085a 0x181204cc02b006e 0x10429885870eae) (w 0x13ac379862f0112 0x247442988ef03da 0x24c1bc811508ba 0x1b9436486d70dde)) (q (w 0x10606880230a3a 0x12440498379025d 0x29c08380898dca 0xdc00680990082) (w 0x1b8a020c6eb0056 0xd743c440998056 0x1edc404868481c3 0xfbc33483af0c6a)))))) (q (q (q (q (q (w 0x1baa071c2c9057e 0x1b942c386ef09de 0x1a8c20280d4826f 0x1df406f87570c9a) (w 0x24c477862f0ef6 0x219c0e081c506f2 0x4dc37286eb0b0e 0x3437980990a56)) (q (w 0x1b1a020c041006e 0x29c02488590232 0x35607f80c9019e 0x12ac0c484950991) (w 0xf7c26182010afe 0x4ba08cc02303e2 0x46436b80a7020e 0x1a0c20d81bd01aa))) (q (q (w 0x18e431a85bf0b4e 0x24c1bc820911de 0x1b943758041001a 0x10601586e3006e) (w 0x7c40e680530fd1 0x102c28884b5036e 0x1092029c11508b6 0x102c288802b004a)) (q (w 0x248c352402588b6 0x11a44038551024a 0x1bcc01285310b0e 0x116c20585110a0e) (w 0x961bc809311b2 0x1b5c05381070129 0x1bbc029858b0592 0x10446c800d0d92)))) (q (q (q (w 0xdc00680250126 0x14e01b86e50082 0x14c4ba80250dc9 0x1042058037001a) (w 0x96001802b0dc6 0x1d3408782f10289 0x12ac4314037901e 0xaf417080a7020a)) (q (w 0x100c36b85b90d72 0x8241cc83c1023e 0x11dc01b40418dd6 0x10413e83c90492) (w 0x24c0158121105e 0x141c37486c9069a 0xde04c80230de2 0x1ba4020c34d1225))) (q (q (w 0x1dc0054037806e 0xbf4008824b104a 0x10437d86cf0692 0x1474288840b08b6) (w 0x278c2014041806e 0xbf41ca87b90022 0x5da008c34d0056 0x4437240538b0a)) (q (w 0x14c37940118242 0xf341e586d50d8e 0x144c014891d0756 0x1ba41a680110d96) (w 0x8c37880370082 0xe3738003004a 0x141c2a987af0835 0x16d401885a88023))))) (q (q (q (q (w 0x2ac02280cd0386 0x133c0b585e0804b 0x1a0c3e68781098a 0x17f430087950d36) (w 0xacc058402988d6 0xc605788f301b6 0x81c3f584f30c99 0xc201bc45706fa)) (q (w 0xb2422b80030856 0x96c4324031806e 0x174c29e85fd0052 0x32402287f90b32) (w 0x36c22b846b019a 0x138429982a2806f 0x21943e68619040e 0x16dc2da87950d36))) (q (q (w 0xda020c45708d6 0x2bc02080c9010a 0x69c0b689dc806f 0x1cbc06485b50e56) (w 0x5ca000c001010a 0x94196846d0582 0xd6c46d8233016a 0x25540d384a502da)) (q (w 0x1c7c34d872b0e4e 0x141c05785b70b6a 0x10606d845708d6 0x17f4014871f083d) (w 0x1fe42cc85d30a7a 0x33406480450332 0x7140e080010082 0x115c06d8031006e)))) (q (q (q (w 0x141c00180af0856 0x601586e308d6 0x1122014c45b13e5 0x144440585290562) (w 0xa5c0a181970282 0x21140048023000a 0xc191802b08b6 0x302018c51d0816)) (q (w 0x334064891b06fa 0x69c30185bd0ca6 0x1b9446c80310262 0x2bc47988770dd6) (w 0xc04c80010982 0x1b940498330806f 0x1ba4205845b0052 0xc057851d0dd6))) (q (q (w 0x3242f8841a8083 0x141c01b804080a7 0x96433d40018002 0x18fc44d40378116) (w 0x1ab42ca83730f12 0x192c1f7828503be 0x14540f1896b0d32 0x141c298823d0766)) (q (w 0x44c03740418592 0x20dc02e8327007a 0x1b9436b86b90062 0x1bcc20b89830d92) (w 0x116c46c84950082 0xac28e85110816 0xfa426080ff0646 0x41c0018877021a))))))) (q (q (q (q (q (q (w 0xc637580010222 0x7140e081e313d1 0x1bfc019879309ca 0x2bc215809305e6) (w 0x1ba201ec5310a0e 0x147401e86e50052 0xa622d840b0006 0x3f41cc851901d5)) (q (w 0x141a98873013e 0x12d448986e90012 0xa43798157082e 0xc191802b0046) (w 0x1bac22d840b0a22 0x407f84c10062 0xdd40e282a28053 0xd44019862f0702))) (q (q (w 0xc604982f31032 0xc4019c76f0dc9 0xa4001851d07d2 0xfac00f87e28063) (w 0xc437482c900e6 0x11ac00080030646 0x40a018c02908ae 0x7c1d5803d86fa)) (q (w 0xeb436b86f3140a 0xb2408381110296 0xc0008507015e 0xc427c802908d6) (w 0x24c37f8666803f 0x1dbc24886e50832 0xac28e801f0dd2 0x11ac2838003015e)))) (q (q (q (w 0xc4202802908ae 0xc60e38010803f 0xfb42958a0304dd 0xf1413e404183e2) (w 0x47c1fe810f00e7 0xe541b086e480ef 0x41435c807706de 0x14ac00180410dae)) (q (w 0x407f8029003e 0x1b5c29786b68083 0x22c0e381010022 0x428e80410d92) (w 0xc2020c02908d6 0xeac42440318116 0x24c04789e50dca 0x1b2416d80110d32))) (q (q (w 0x27e23585310062 0xc64058c28b04f9 0xe543ae8403021e 0x30604080930dca) (w 0x20a42da820d13c9 0x9f417186b904aa 0x1d74201810f0756 0x115c05783951092)) (q (w 0xdd4151862e819b 0xa041798819041e 0x30406684910dca 0xc4364809f038a) (w 0x1bcc29882570dae 0x10ac1f4852b0082 0xc00080ff0056 0x7c014845708d6))))) (q (q (q (q (w 0xecc01e87ce8063 0x141c16483ad0a62 0xfac069403d88d6 0x8040c484cf0682) (w 0x141c0578011037a 0xd64164845701fe 0x257c502401188d6 0xc057852f09c2)) (q (w 0x7c4195836b0022 0xf437981070dae 0xc437480010222 0x4600180af0052) (w 0x25540d387cd141d 0x187c2d285a7028e 0x314295822d0c4a 0xf40088081010a))) (q (q (w 0xd640838111075a 0xc437484450592 0x2bc191802b003e 0xc00085070982) (w 0xa422b846b081e 0x69a000c02b0dc6 0x7840e2872b13ba 0x1cbc02985b503ba)) (q (w 0xb340828255004a 0xb8c039401180ca 0x7e091840307fa 0x2bc36b80110d71) (w 0xbfc058849e8023 0x20418c831b05e2 0x2bc00f85b90022 0x7e41f6401f8ee2)))) (q (q (q (w 0x7e215801f021e 0x16e433d80690d8d 0x180c16c87950b7a 0x7e44aa84010bfa) (w 0xf3c1f681db03e2 0xe541c8838504fa 0xd4c3b7844f003e 0x1bcc015851d0a26)) (q (w 0xc04c80010b0a 0x24c08286bc803f 0x4c42dc80110352 0x2bc21582a905b2) (w 0x76c26084ab079e 0x461f681f10dae 0x1a9c008852b0801 0x15e40f7812109f2))) (q (q (w 0xf3c25983ed0752 0x147413b827b1306 0x1614379802b0046 0x7c00180990002) (w 0x1b9417982d48023 0x7c00180111406 0x255407687168023 0x17f42db863d0656)) (q (w 0x1b94375859d0dfe 0x1b92012c507015e 0x12ac01280298126 0xffa012c5850982) (w 0x74447d857704d6 0xc1c0a188d5032e 0x24002812d02be 0x4e43bf827902b6)))))) (q (q (q (q (q (w 0x102c22d81571306 0x147400880250a22 0xc191802b0046 0x42c286f30982) (w 0x162c374801f0132 0x601186f10002 0x26000845d0ddd 0x1142e587a30a79)) (q (w 0x2762008c0af008e 0x1540988495053a 0x8cc35887f512d6 0x172c2c9836b004e) (w 0xc8c21585e30bba 0x14540f181df015e 0xecc2988699050a 0x141c2c3823d0c96))) (q (q (w 0x154a00fc08f010a 0x9628381c502a6 0x10ac00f80110195 0x17742da83b3015e) (w 0x17bc01285b30ba6 0x14c42c3823d0d32 0x34428a81df03c6 0x4001802b0012)) (q (w 0x14740194011801a 0x78c0e289dc803f 0x25540d3872303be 0x7c37f86030bee) (w 0x2bc21580cb008a 0xa400680030a0e 0x7e28e876f0de6 0x1c5c05a83bd010d)))) (q (q (q (w 0x1b9404982f31032 0x16dc2da877b0e4e 0x2bc215876f003e 0x147400686f30a62) (w 0x1bcc00886e90006 0x3600080d10012 0xaac17781630071 0x135c3bc84d507f2)) (q (w 0x5f409d88c103f2 0xdac197822b129e 0x76c1d589550c06 0x129c27c84c31206) (w 0x8c0e7897510a6 0x3405783230056 0x437780090006 0x1ffc4bd8a028003))) (q (q (w 0x10ec2bf400386ae 0xf2c1a6851b0afa 0x139c4f584928013 0xba006c3cb09d2) (w 0x84c3c082a50252 0x2154478866111c2 0x19bc38f849708d6 0x141c35786830d5a)) (q (w 0x1a6c2c285310b2a 0xbea008c91f0d56 0x1acc39f401f870a 0x8e49081e50b4a) (w 0xde417980bf0945 0x80c10940278a62 0x1aac15e871f04e6 0x14c4228891f11c2))))) (q (q (q (q (w 0x25ec459402988d6 0x147c408402b8ffe 0xf3419486e6805f 0xd2c04b40318756) (w 0x8c37640338c26 0xf600080d10073 0x100436b83cb0de6 0x60437882dd043e)) (q (w 0x1b8c1a586130066 0x148c0c6404183f2 0x1cfc4b186aa80ab 0x1bb437780550de6) (w 0xf0c3b486c905ce 0x10413e838900d6 0x22cc0c086e50de2 0x76c1a586130066))) (q (q (w 0x2872019c6e303f2 0x2052020c6b90b72 0x1dec33586530542 0x131433f867d0d0e) (w 0x10842c484970592 0x1ba202ac6ed0dde 0x1b9424886c911fe 0x7c44a982870012)) (q (w 0x147c00083df07c6 0x19623086eb08ca 0x1a635c85b910e9 0x1a440081db0e61) (w 0x23fc08386c903a6 0x1ae2034c4c10042 0x1cc4200810505d6 0xd3400481db03f2)))) (q (q (q (w 0x113c10480690dd2 0x1bac260802108ca 0x21c403286d708c2 0x249427640698a3e) (w 0x144c1a4888900ea 0x119423080690dca 0x104435c406980ca 0x1b24141811d0a9a)) (q (w 0x71c0e286570402 0x77402985bf037a 0x1bc406481db03c2 0x41c45080810e5e) (w 0x1b5c374827d0f4e 0x1941e583d507b6 0x130401082fd0692 0xeac28d84d10a26))) (q (q (w 0x80c1cf831680cb 0x9d414e825d04fa 0x189c4df82f90b36 0x26d427d852f0a82) (w 0x255433d81db0d92 0x437681f30a26 0x19c4453856b0a56 0x16942d3871f1012)) (q (w 0x1254322863d0c82 0x1bc446f832f0a06 0x19437380f10462 0x13040108465089e) (w 0x1bb423086eb080e 0x1b22032c3ab0002 0x18e41ef82870a02 0x143410a88ef0dae)))))))) (q (q (q (q (q (q (q (w 0x1362035c3790126 0x64c240847f0516 0x13e42a1887104fa 0xf7c1f181f107b2) (w 0x1782039c51b036e 0x77417b8599038a 0x14c097801703c2 0xd439889ff0962)) (q (w 0x1cc36b80a7020e 0x1bb41bc806b0dd6 0x143426080210002 0xc8c185851b0126) (w 0xd340068484802f 0x9f2006c51b0002 0x19542b8884f07aa 0xd628d850f095a))) (q (q (w 0x5e01a80170de1 0x1bac05380650111 0x94c083801708c2 0xd437884c10042) (w 0xf7c36b83cb0dd2 0x3400b86e8806b 0x5e260802104a6 0x82c2fb85970b99)) (q (w 0x176437f81330922 0x24c0e081c50666 0x6ec17986f10a0a 0x2bc12986e5113a) (w 0xa1a035c6e70462 0x159c19786d70756 0x17c03187fa80e7 0x21c42578187136a)))) (q (q (q (w 0x4c440081d3039a 0x146c4aa81a703b6 0x207435c8195015e 0x1cc32285a50b7e) (w 0x437682310a36 0x1b9c05784c10042 0xcac37840638dd2 0xeac1da81db11c6)) (q (w 0xb4c390872f0b7a 0x18c364810d0116 0x1bb411885690dd2 0x2bc26080210002) (w 0x3fc4c240638dce 0x71c01b80530b72 0x118403281e70de2 0x1ac045876f06a6))) (q (q (w 0x146c12980010dda 0x1b9c05784c10042 0x194424403780c6 0x1b24035876f06a6) (w 0x1bb40578063006e 0x84373851b0002 0x14ac19e40378982 0x29c36b81b709f6)) (q (w 0xd400b80690142 0x177200bc51b006e 0x1694345816f0a72 0x18e431786350f1e) (w 0x1e7c40c81270252 0x94c20384530922 0xd6372850d0126 0x19ac404844b1031))))) (q (q (q (q (w 0x16dc2da85bb0ef6 0x197201bc453080e 0x984132822f058a 0xde41bb847880c7) (w 0x1dec38f88ef0436 0x1e3c33a80630c3e 0xdc06580350156 0x101c20e8129024e)) (q (w 0x1b9404982530922 0x1594378403588a6 0x6f41b784690a9e 0x1c7c34a830d0436) (w 0xde04984530ef6 0x1bcc2c385310f61 0x18e36486e9002e 0x1c8c041816f13b5))) (q (q (w 0x16942df85a70146 0x23fc02286390c6a 0x12441bd86910cf2 0x5c37982530dca) (w 0x130401080010dda 0xfc41444065821a 0x271c1f286c311fa 0x413e89530f4e)) (q (w 0xd2417e851f0a1e 0x102034c0f10dce 0x13fc0de822b10f2 0x1e5440483dd033a) (w 0x76c2db85bb0176 0x1cbc0648007000a 0x1a448b80a107e2 0x1834086850b0116)))) (q (q (q (w 0x211c17e83490d92 0x94c07886e70a3e 0x1bc428786e9002e 0x43768453081e) (w 0x1d7a002c4c10042 0x4940ca887902ca 0x24c14d85b90dae 0x5c37980350b42)) (q (w 0x124400086ed08a6 0x130401086e504a6 0x1403286c903ae 0x188a002c6f10dd2) (w 0x1b240fe810d01f2 0x1b943a28183030a 0x12fc1b1838f06ce 0xa34156827d138e))) (q (q (w 0x11f40c784d909aa 0x14375846102ba 0x8412980010de2 0x1ba400b86f30982) (w 0x4440df80ce800b 0x200435c85b90596 0x17cc36b81bd014a 0x41bc804b0126)) (q (w 0x1bcc2c384c10042 0x1403186e9002e 0x6f4126400788c2 0x1fd40128879026a) (w 0x1a6c40e86b90a0e 0x18f405285bf0b4e 0x1fbc36b80af0c8a 0xc2c1d9823104ae)))))) (q (q (q (q (q (w 0x1bb43758461000e 0x14c426080210002 0x1ba400b86f30b0e 0x12543864007800a) (w 0x437684130616 0x17c02040358a8e 0x4c432081871012 0x2bc32387ef092a)) (q (w 0x10622982310e1a 0x2dc1b788fd0015 0x44419f87350172 0xbf435c85b90596) (w 0x2dc269800a80cb 0x3e407a83dd0172 0xbf403f806500be 0x14ac29380410dce))) (q (q (w 0x7d40e981cd006a 0x14c42a381bd03f6 0x8437684530b0e 0x103c20685030982) (w 0x144c1848001000e 0x1ba402586d7022a 0x1403180170de6 0x12ec0cb8516806b)) (q (w 0x1b9c28f82fd016e 0x76c0f480f30a2a 0x12c36b85130a8e 0x9407040418de6) (w 0x1e5434d86270cae 0x16dc2df8207045e 0x207443181ab0386 0x16e40c982cb0222)))) (q (q (q (w 0x10440082010d72 0x140c22984070142 0x84003840f081a 0x437689690982) (w 0x1b5c08a85870a62 0x5c37986e90096 0x9601a800500c6 0xeac03385b11169)) (q (w 0x3dc165811100b6 0x35c35c85b901ea 0x6240c9819503ee 0x15144d64041822a) (w 0xd2444483d7118a 0x1454373851f05fa 0x10410081db03d2 0x1b5c08a8035004a))) (q (q (w 0x130401082530096 0x5c37985870a8e 0x103400280630dd2 0x144c0008007081e) (w 0x9406f86e4804b 0x142c38007080e 0x8400086ed0dd2 0x1600b86f30982)) (q (w 0xd4c1c9815d03cd 0x1e260802104a6 0x102410f882b04f9 0xdc2fe89210dae) (w 0xa6415b86eb0412 0x1c372889d069a 0x130401080010dda 0x1e00280170de6))))) (q (q (q (q (w 0xaf417585b904c9 0x187c49086d70eaa 0x114c10480370bfa 0x1ac1a682990dd6) (w 0x8400086ed0612 0x1400b86f30982 0x20d40bf827c804b 0xd636b84090eba)) (q (w 0x20bc415883504f9 0x1f4436486e70242 0x180c3ca836b0cf6 0xd4c01a89210bfa) (w 0x1c37880250dca 0x130401080010dda 0x1600280170de6 0x1e45989f5062d))) (q (q (w 0x1bc435c85b905ad 0x22cc1c982d90d92 0x5e1fe84011092 0xc448c85850de1) (w 0x22cc13e86f30806 0x1d7400b83d107a6 0x1bb4191806b06a6 0x46c00286ef0002)) (q (w 0xd3440284fe802f 0xbc43a680708043 0xcec19c827d0142 0xd34049850d005e) (w 0x1f9c2ab40258a3e 0x8437280250e7a 0xf3410f83fd06de 0x1b9c28f834d0eaa)))) (q (q (q (w 0x46c0008253002e 0x258c3368854802f 0xbc095822b0dd6 0xd5c00086ed0a3e) (w 0x1ff2010c0050dde 0x76c39f86ab0ef6 0x1bbc00086ed01ee 0x1b9417986c9000a)) (q (w 0x2840468a06804b 0xbcc28286c9004a 0x1bcc01086e70dca 0x1ae41b38365140a) (w 0xba413e86f10d92 0xdbc14681811406 0xd5c45c83fd0802 0x1b9400b86e30236))) (q (q (w 0x1aac4b186c88043 0x1bc416e891f022e 0xf1c379889d04fa 0x841d583d3079a) (w 0x1bbc00086ed0dca 0x46c1ab88b9000a 0x9f2010c0170dc6 0x22e4010875d0ab6)) (q (w 0x46c00b86e306ae 0x1b0c128801a802f 0x1e41f38121013a 0x2a427a84fb05fa) (w 0xb7421b82450ab6 0x5c00088b304fa 0x232200dc3530a26 0x37437880d900a2))))))) (q (q (q (q (q (q (w 0x1bcc21e81e50dd6 0x1bb41d583cf055e 0x1b5c00286ef0002 0x1b2407f82d1002e) (w 0xf436b40218242 0x19ea012c253002e 0x140c0e3852f0d82 0x7e4375893908d6)) (q (w 0x94379836d08c6 0xfec1b783930de2 0x144c00286ef0042 0x48436482d106a6) (w 0x147c17e823e8043 0xe4c01286f0805f 0x8401584030de6 0xd4c168802f0dce))) (q (q (w 0x9613c89bc8043 0x428d83c50319 0xac2b986f28057 0x140c109865f0eae) (w 0x1bac01286f108d6 0x6c00f88390406 0x437680211166 0x5c36b80050dde)) (q (w 0x1cfa00dc3530a26 0x36412b401f8c5a 0x1bb4059801f0de2 0x1bc200fc1e50002) (w 0x147c233801d0046 0x1bcc00f86e70616 0x1437780010dda 0x6c18480170dae)))) (q (q (q (w 0x7e41f81b2803b 0x860538101018d 0x1b9c08282f10e95 0xeac1e586b9000e) (w 0xe544248077021e 0x1bc401086c90242 0xac23380a7003e 0x1b8c00e851b1146)) (q (w 0x428983530036 0x1e00b86d7000a 0x10041fe83691405 0x2401081f90d92) (w 0x1ac1a683cb001a 0x5c36b80010dda 0xd12004c6e3000e 0xbcc004826b0006))) (q (q (w 0xe00386e50dce 0x2144370807b0d91 0xcc49c84fb0a5e 0x1bac23580030796) (w 0x2412983570256 0x1c37280050dde 0x1e3441840038a36 0x22741a687990796)) (q (w 0x1400080030de2 0x4140644003800e 0x93a004c74d0d72 0xe5c2b1852f0086) (w 0x1c8c0de800904fa 0x16943ca85bd0d66 0x216c04985fd0c06 0xd3415b81e5014e))))) (q (q (q (q (w 0x1b5c378850f113a 0x125c00386e5002e 0x437680030de6 0xe2003c0050dde) (w 0x1b5c00286ef0002 0x1c00186f3002e 0x1bb416489708007 0x9c37240078002)) (q (w 0x1bb4371850906aa 0x247a004c5890002 0x19a2006c589066e 0x62c0b382350126) (w 0x1a0c32984cd1422 0x1abc358877b0cde 0x162424b86ab0d5a 0x1154282875908e6))) (q (q (w 0xb241bc800d076e 0x5c4a8873e802f 0xedc1d788850bda 0x1d642398471001a) (w 0xd2437283790a0a 0x122422a82c90dce 0x1ba400086ed0012 0x2600286ef0006)) (q (w 0x72c3d0810d1195 0x15bc0d686090bc2 0x1e8447b40178b12 0x1a34186813f0c6a) (w 0xb2400b85db040a 0x15bc0d680930a1a 0x55402a40178b12 0x128422a8253002e)))) (q (q (q (w 0x1ba42c487f7075e 0x437684970006 0x24c28680050dde 0x13342908688802f) (w 0x75c08a82010312 0x1bbc22a80030dd2 0x6e00086ed000a 0x1b2408688230fd5)) (q (w 0x1bc428680170036 0x1ba42c4856f03b6 0x437684970006 0x1b5c00bc0050dde) (w 0xd243728009000e 0xc37484890dce 0x1437780010dda 0x5c4086813e800f))) (q (q (w 0x67421a83f702a2 0x19ac341864d033e 0x18bc31a877b0b4e 0x14e4049830f0c72) (w 0x1c26d84df09c2 0x11540048589092e 0x1b9c1a486e50592 0x1bb400186e90912)) (q (w 0x1e00286ef0002 0xfac34485bf0775 0x12843fb84c510d6 0x158c2b2852f08d2) (w 0xdbc1bd86c903ae 0x143c2c48497000e 0xb2422a80090de2 0x122437383490dca)))))) (q (q (q (q (q (w 0x437680030dd2 0x1592003c0050dde 0x6e1b7837b119e 0x143404980c301c5) (w 0x76c30786770542 0x43436481d70402 0xfdc15f83af01fe 0x624234801b07de)) (q (w 0x1a0c32984cd098a 0x1abc35885a50cde 0x1b9400386b30d5a 0x115416486e70692) (w 0x437684970912 0x1bbc00186e90b12 0x1e00486f1000a 0x1b8c28483550211))) (q (q (w 0x1e00486f1000e 0x12544e387470eed 0x24e42bd869d0756 0x3c4364887b021a) (w 0x146c29d88d701b2 0x421080070de6 0x1b8c16483490dce 0x1bbc00186e906aa)) (q (w 0x11c410b4009800a 0x126c0c5401d88d6 0x184400e84c5099e 0x263403e81790bd6) (w 0x1c9c3df86830392 0x12402380450d36 0x1934325864f0ca2 0xdfc08683f712ba)))) (q (q (q (w 0x7e2c582310592 0x23e419789670649 0x159c36b81f1015e 0x1c379863f0cde) (w 0x10841a486e70462 0x1ba437283550dc6 0x437680050006 0xed4241857e8043)) (q (w 0x14bc0b940238756 0xdf436b81f1136a 0xfd41f7810706e6 0x125424d84990046) (w 0xb2400386f3098a 0x1b9c00486f10b16 0xd5437184210692 0x1bbc00186e90dca))) (q (q (w 0x1a7c00086ed000a 0x9e01086810c9e 0x14ac1f084f90845 0x7c41ec857f136a) (w 0x8c1fa81070dae 0xb2400386f30a36 0x1b8c1a486e70b16 0x193c00186e906aa)) (q (w 0x11ac37584690042 0x1b9400486f1004e 0x237a011c0050dde 0x74c4d580af080a) (w 0x41c36b883d0a56 0x144c00386f307ea 0x7c36482310592 0x193c37683490dce))))) (q (q (q (q (w 0x9c23586eb08d2 0x8c24a84cd0312 0x24378858b0dc6 0x8434080030dd2) (w 0x437283550842 0x1e2a015c0050dde 0x20f4502852b03a6 0xac1d583b50dae)) (q (w 0x8c24a84cd0312 0x9c234846b0dd6 0x7c36480210d02 0x1b9c00486f10b16) (w 0xd541a486e30842 0x437686e50a26 0xc37480050dde 0x42a004c0070de6))) (q (q (w 0x1bc419183090006 0x210200fc009015a 0x76c0f886d7020e 0x6740de85748043) (w 0x76c3ca88e30d3a 0x29c2f3872f0b6e 0x1ba442586d7020e 0x1c379851b0006)) (q (w 0x7c37380930a1a 0x17442e740238012 0x24405185a70b32 0xefc25880950cae) (w 0x162c04982c910be 0x150c3a1402786f2 0x1b5c35c802b836e 0x3fc08381110402)))) (q (q (q (w 0x219c01081bd004e 0x24c01186f10b16 0x2400f86e70a12 0x437680070de6) (w 0xc37480050dde 0x26015883c800f 0x7e282846b0471 0xbd435087f10995)) (q (w 0xde42c586f50aa2 0xbd441640218a0a 0x3435587f10ef6 0x842388885123e) (w 0x17842d985e90316 0x125c29889690bc6 0x1bb408580090de6 0x14141bc83090002))) (q (q (w 0x7140de80930d72 0x1bbc2c588670382 0x1b5c00186e9000a 0x43408381110d92) (w 0x215a004c0030dd2 0xebc3c483f30ca6 0x14c43b38969076e 0x14141bc858b092e)) (q (w 0x2804297801e8043 0x1c6436b866b036e 0x1144203846b042a 0x8437988170dd6) (w 0x1b8c28f81c50382 0x9c085809310ce 0xc241bc85050012 0x162c00380010dda))))))))) (q (q (q (q (q (q (q (w 0x1437780030dd2 0x246c44786e28013 0x12ec27f8653073e 0x1ce42a883ab0d46) (w 0xe7c27b401f8b16 0x8ac39289f504fa 0x246c32787bf003a 0x1bac23186e30592)) (q (w 0xbf438e801f08d6 0x14b422786ef0002 0x7628d86e50a26 0x23cc19089b30e6d) (w 0x7437380af046e 0x1bbc2c585e30c2e 0x1baa00ec0010dda 0x1b8c19a8021902e))) (q (q (w 0x1bb405789911122 0x16940d140238002 0x246c465865702d2 0x1bac23186e30592) (w 0x1b9c38e801f08d6 0x7424d81330046 0x14b422786ef0b16 0x1bb428d86e50a26)) (q (w 0x7040e285070002 0x21b200ec1c70d92 0x7e0998a011106 0x16fc064800f139d) (w 0x1fc41fb86570b4a 0x3e053801f0bc6 0x281437383ab0c75 0x3c36b801f836e)))) (q (q (q (w 0x14bc26f84e10a66 0x162c0e281c1003a 0x1437780030dd2 0x1c28d852d089e) (w 0x1bb400486e50a26 0x7c374401d8002 0x7e270852f0006 0x1c6c326855d1271)) (q (w 0x1b5c007814912b6 0x137c2998535003e 0x162c00086ed0a5e 0x1437780030dd2) (w 0x144c28d852d089e 0x3e00380090dca 0x11ac20c802d0029 0x6743758085080e))) (q (q (w 0x169c3358663102e 0x1a6434f86e30b4a 0x155416482c70d4a 0x1bb400e800f0e6a) (w 0xc374858b0002 0x14b422780050dde 0x1b9428985070a36 0x1f2a007c0070012)) (q (w 0x1b9c057823703e6 0x4c04080850372 0x4376819b033a 0x33c4e686e28027) (w 0x1bac040846300a6 0xa9c30c831b0c52 0x16f432986a505e2 0x17dc2d3866b0d16))))) (q (q (q (q (w 0x144c2c580130bde 0x141c00086ed089e 0xa9c5008172802b 0x162c32b86730d4a) (w 0x4cc4c78820803b 0xec425d86e6803f 0x1e2416187770756 0x229400e85a5003e)) (q (w 0x542a781c50382 0x113c2c580010dda 0x561be837306de 0x7625d89df0dcd) (w 0x1ddc33e83ab0e4e 0x7140e088a5098a 0x162c00086ed0a9e 0xb241be837306de))) (q (q (w 0xfd41d5801c803f 0x17bc2fb87270ca6 0x1b8c164801f0026 0x138c20386eb08c6) (w 0x113c2c580010dda 0xdf41b9836f0a0e 0x1b8c21e86ea803b 0xaf4164814d0456)) (q (w 0x12541fa84c70866 0x1c6c49c857b0756 0x280415387890292 0x199434186530d4a) (w 0x17d42fb85a70cd6 0x15242a580130bde 0x7400a852f0a6a 0x3c1b7837306fa)))) (q (q (q (w 0x1bbc00186e90b16 0x146c296844f000a 0x144c28380010dda 0x3e00380090dca) (w 0x88c27e812d0851 0xa3c1458467062e 0x73402f806d05be 0x164074820103a6)) (q (w 0x64405e806e8027 0x18449a84bb01f6 0x1e94009827d07c2 0x146c29680050002) (w 0x8a40f880070a26 0x3e40c880e48027 0x9f41f08061126a 0x7c41148013073e))) (q (q (w 0x44436486d70d72 0x3c07f810d020e 0x2437280030dd2 0x4e0738200801f) (w 0xb2400880210dc5 0xeac296800d089e 0x7ec3a181910d52 0x1bb435c80610026)) (q (w 0x1ba400286ef0002 0xdbc00786f30006 0xe7c13e8513000e 0x4600486e5071a) (w 0x4e00181110dd1 0xc37480110369 0x1ba2008c01301fe 0xbb200ac003020e)))))) (q (q (q (q (q (w 0x1f8c2c084ff04ce 0x1bb415e800d0756 0x151c37486ef0002 0x9f2006c36f0de6) (w 0xe7c1c686fd00c2 0x7a43af8743036a 0x5436b800d0022 0xc37480130d72)) (q (w 0x3c00486e5000a 0x114442e400d81fe 0x1ed4292871f0dd6 0x12244b586e30d56) (w 0x6e418c86e70406 0x437684970a8e 0x62402740118dde 0xa423581d504d2))) (q (q (w 0x87402687e30dd6 0x1ba42c5800700ae 0x125c00486e50006 0x4376800f0de6) (w 0x4e10180050dde 0xf5c47089f5084d 0x1b9c25d83ab07ba 0x1b8c21082c90912)) (q (w 0x162c00086ed0026 0x41c36b85310dde 0x2c07f81110d72 0x141c28987a50136) (w 0x3c379800d0022 0x1400186e9000e 0x9b2009c0090dca 0x1b8c115804d02ea)))) (q (q (q (w 0x1f8c17884890f7a 0x13dc18e83170dce 0x4404d800b0026 0x1bb43d281110d72) (w 0x1ba42c580070002 0x144c00286ef0006 0x1bcc29880090dca 0x1ba40da800d001e)) (q (w 0x1ec4364400d8006 0x1bcc29886e90b16 0x232c21c85b88027 0x2dc16487c10016) (w 0xec3718421022a 0xfc44786d70456 0x222427f851f05fa 0xeac3f183b9074a))) (q (q (w 0xe7c1c6876704fa 0x1ba42c5854706de 0x14c400086ed092e 0x3c00680130de6) (w 0xc00380090dca 0x16d200ac0050dde 0x2e406486e7056a 0x44c027401d8142)) (q (w 0xaf416786b900ba 0x1f8c499847b0dc6 0x1bbc00086ed0dce 0x1bcc00186e9000a) (w 0xeac07786e2803f 0x147c17e84bb0c16 0x1bb424b801d003e 0x2c04085310002))))) (q (q (q (q (w 0x1ba437980110136 0x3400980150f4a 0x143778003001e 0x1c00486e50a26) (w 0x2402586d68013 0xc374800f0de6 0x1e5450a85748013 0x76c2db88e30d3a)) (q (w 0x41c053872f0bce 0x1ba428f884b0dae 0x2437880930006 0x19ac32b823a801b) (w 0x162424b85b50b7e 0x192c0d0842e801f 0x125c16787dd127e 0x4a420e40118b12))) (q (q (w 0x9fc44740138422 0x441d588870676 0x28c401878f132a 0x179c06780a10156) (w 0x24c1298323001e 0x12e40bd8018801f 0x1e1c03083050016 0x9f444783dd1126)) (q (w 0x1f5c02b839b02ea 0x44436486b903ae 0x4c00780ff021a 0x3437985a10dae) (w 0xc37486ef0126 0x147c2968467089e 0x24378850f000e 0x1bb43758407000a)))) (q (q (q (w 0xe2c012400b8002 0x46028884c801f 0x162400888930dad 0x9f442886f3092e) (w 0x1b9417e8347001e 0x437684670016 0xc37480050dde 0x143c003851f0a5a)) (q (w 0x13da005c0090de2 0x1b94007c9c713ea 0x438e800d0a6e 0x147c00486f1000a) (w 0x1e441fb400d8016 0xdbc364810d0116 0x28405c84bb0602 0xae4007891707ba))) (q (q (w 0xb24287852d05fa 0x147c40b86e30dde 0x19bc1508668801f 0x5c35586ad0ef6) (w 0x75c23485610a5e 0x113c1b783a700aa 0x205c371850f0a5a 0x1b94049850d0a3e)) (q (w 0x125c00886d7001e 0x1bcc2c480010dda 0x1ba400586ef001a 0x1bc400380050006) (w 0x4e14e82770012 0x7fc1b880a30f6d 0x1c8c33487db0622 0x17fc15087410c66))))))) (q (q (q (q (q (w 0x14343b2866f0eea 0x14bc00b40158126 0x1314234801b0abe 0x4c00a86810d5a) (w 0x14b4227829d07ba 0x205c37182c90a1e 0x1b5c00786e50a3e 0x437684970022)) (q (w 0x1bbc00686f30b12 0x1c00486f10016 0x4e00280030dd2 0xafc1f783af029d) (w 0x1624164864f0d02 0x138c4218668802b 0x1d94337830f0542 0x9fc243801b002a))) (q (q (w 0x103c287852d089e 0x143428f88170dc6 0x1b5c00786e50126 0x437684970022) (w 0x1bbc00686f30b12 0x1400186e90016 0x3e00486f1000e 0x3e007801304f9)) (q (w 0x9ec18183d71285 0x162400886d7001e 0x205c00686f3092e 0x4376851f0016) (w 0xc37480050dde 0x1224379400b800e 0x87415c86e3134e 0x4376831f004a)))) (q (q (q (w 0x1162006c50f0dde 0x1d8436483ab037a 0x1ba428d88d702c2 0x2274373850f0006) (w 0x3e00486f10016 0x1b8c10c81eb0739 0x3c37987e30912 0x1bb44e3800d04fa)) (q (w 0x1ba400286ef0002 0x227437380070006 0x3600486f10016 0x16fc2d382710339) (w 0x80c359841d0b4a 0x13ec29783170fee 0x192405784070a16 0x14b440b844f0dd6))) (q (q (w 0x1b8c1d980d90a1e 0x1bbc00086ed0912 0x3e37882930102 0x13c427a88e70c91) (w 0x1b8c378850f001e 0x1bbc00086ed0912 0x2bc0868708801f 0xdbc1d086c90766)) (q (w 0x143778497001e 0x1bb400380030dd2 0x1b9c06c889d0002 0x9dc00486f10016) (w 0x4343974001801a 0x1b240ed80af0116 0x1bcc28d88d70d3a 0x1b9c44e800d0002))))) (w 0x1ba400486f10016 0x6 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h44 h59 h92 h96 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3981 u20 20) u84 84)
  have u81 := (R (R Z3982 u20 20) u84 84)
  have u26 := (R (R (R Z4017 u20 20) u84 84) u90 90)
  have u33 := (R (R Z4020 u20 20) u84 84)
  have u97 := (R (R Z4021 u20 20) u84 84)
  have u53 := (R (R Z4028 u20 20) u84 84)
  have u117 := (R (R Z4029 u20 20) u84 84)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s1581945 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u96 Z1656 96) u128 128),(R Z2486 u128 128),Z3577⟩,⟨Z459,(R u37 Z1906 37),Z2792,Z3828⟩,⟨(R u12 Z778 12),(R u121 Z2100 121),Z2946,Z4124⟩,⟨(R u85 Z1168 85),Z2346,(R Z3262 u128 128),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1755,Z2579,Z3654⟩,⟨Z512,(R u37 Z1961 37),Z2823,Z3877⟩,⟨(R u96 Z819 96),Z2169,(R u121 Z3036 121),(R u96 Z819 96)⟩,⟨(R u27 Z1358 27),Z2374,Z3333,(R u27 Z1358 27)⟩⟩,⟨⟨(R u65 Z130 65),Z1797,Z2639,Z3721⟩,⟨(R u12 Z567 12),Z2017,Z2859,Z3910⟩,⟨(R u85 Z1060 85),Z2221,(R u121 Z3143 121),(R u85 Z1060 85)⟩,⟨(R u26 Z1507 26),Z2406,Z3445,(R u26 Z1507 26)⟩⟩,⟨⟨Z335,(R Z1842 u44 44),(R u124 Z2684 124),Z3776⟩,⟨Z696,Z2051,(R u57 Z2924 57),Z3980⟩,⟨(R u85 Z1111 85),(R u37 Z2296 37),(R Z3206 u128 128),(R u85 Z1111 85)⟩,⟨(R u27 Z1570 27),Z2428,Z3524,(R u27 Z1570 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1726,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3603⟩,⟨(R u12 Z470 12),(R u37 Z1915 37),Z2797,Z3832⟩,⟨Z786,Z2117,(R u57 Z2954 57),Z4153⟩,⟨Z1182,Z2359,Z3272,Z1182⟩⟩,⟨⟨(R u1 Z91 1),(R Z1763 u97 97),Z2592,Z3665⟩,⟨(R u12 Z519 12),(R u101 Z1985 101),Z2838,Z3881⟩,⟨(R u26 Z903 26),(R (R Z2191 u44 44) u59 59),(R u124 (R u92 Z3088 92) 124),(R u26 Z903 26)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2380,Z3341,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z159 12),Z1808,Z2644,Z3756⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z2028,Z2882,(R (R Z3943 u20 20) u84 84)⟩,⟨Z1076,(R u124 Z2252 124),Z3166,Z1076⟩,⟨Z1520,Z2413,Z3465,Z1520⟩⟩,⟨⟨Z400,Z1856,Z2753,Z3783⟩,⟨Z721,Z2055,(R u121 Z2931 121),(R (R Z4025 u20 20) u84 84)⟩,⟨(R u21 Z1131 21),(R u101 Z2316 101),Z3211,(R u21 Z1131 21)⟩,⟨(R u96 Z1582 96),Z2435,Z3546,(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1732,Z2551,Z3632⟩,⟨(R u12 Z474 12),(R u101 Z1936 101),(R Z2803 u117 117),Z3854⟩,⟨(R u12 Z795 12),(R Z2141 u44 44),(R u124 (R u121 Z2974 121) 124),(R u12 Z795 12)⟩,⟨(R u96 Z1222 96),Z2366,Z3319,(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z104 1),Z1773,Z2613,Z3708⟩,⟨(R u27 Z528 27),(R u101 Z1996 101),Z2842,Z3885⟩,⟨Z936,Z2198,(R u57 Z3106 57),Z936⟩,⟨(R u21 Z1467 21),Z2387,Z3399,(R u21 Z1467 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z1817 u97 97),Z2648,Z3761⟩,⟨Z618,Z2042,Z2892,Z3953⟩,⟨(R u21 Z1081 21),Z2260,Z3179,(R u21 Z1081 21)⟩,⟨Z1536,Z2417,Z3495,Z1536⟩⟩,⟨⟨Z405,Z1869,Z2767,Z3789⟩,⟨Z747,Z2064,(R u121 Z2935 121),(R (R Z4032 u20 20) u84 84)⟩,⟨(R u21 Z1142 21),Z2330,(R Z3234 u59 59),(R u21 Z1142 21)⟩,⟨(R u96 Z1589 96),(R Z2457 u44 44),Z3564,(R u96 Z1589 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1749,Z2562,Z3645⟩,⟨Z492,(R u101 Z1941 101),Z2812,Z3873⟩,⟨(R u96 Z811 96),Z2165,(R u121 Z2980 121),(R u96 Z811 96)⟩,⟨(R u26 Z1305 26),Z2370,Z3325,(R u26 Z1305 26)⟩⟩,⟨⟨(R u65 Z126 65),Z1785,(R Z2619 u59 59),Z3715⟩,⟨Z556,(R u101 Z2000 101),(R Z2854 u117 117),(R (R Z3900 u20 20) u84 84)⟩,⟨Z981,Z2217,(R u57 Z3118 57),Z981⟩,⟨(R u85 Z1493 85),Z2392,Z3434,(R u85 Z1493 85)⟩⟩,⟨⟨Z288,Z1828,Z2674,Z3767⟩,⟨Z648,Z2046,(R Z2911 u128 128),Z3970⟩,⟨(R u85 Z1103 85),(R Z2271 u76 76),Z3183,(R u85 Z1103 85)⟩,⟨Z1546,Z2424,Z3517,Z1546⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1891 101),(R Z2777 u53 53),Z3823⟩,⟨Z774,(R u57 Z2076 57),(R u121 Z2939 121),Z4114⟩,⟨(R u85 Z1156 85),Z2341,(R Z3258 u128 128),(R u85 Z1156 85)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z2466,Z3570,(R u96 (R u92 Z1638 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1712,(R Z2487 u128 128),Z3578⟩,⟨(R u12 Z460 12),(R u37 Z1907 37),Z2793,Z3829⟩,⟨Z781,(R u121 Z2102 121),(R u57 Z2951 57),Z4131⟩,⟨(R u85 Z1170 85),Z2348,Z3263,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1758,Z2588,Z3656⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 Z1969 37),Z2824,Z3878⟩,⟨(R u96 Z823 96),Z2170,(R u121 Z3037 121),(R u96 Z823 96)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2375,Z3335,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨Z141,Z1799,Z2641,Z3722⟩,⟨(R u12 Z570 12),Z2019,Z2862,Z3911⟩,⟨(R u85 Z1062 85),Z2222,(R u121 Z3144 121),(R u85 Z1062 85)⟩,⟨(R u26 Z1517 26),Z2409,Z3446,(R u26 Z1517 26)⟩⟩,⟨⟨Z336,(R Z1843 u44 44),(R u124 Z2687 124),Z3778⟩,⟨Z697,Z2052,(R u57 Z2926 57),(R (R Z4022 u20 20) u84 84)⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),(R Z3207 u128 128),(R u85 Z1112 85)⟩,⟨(R u27 Z1571 27),Z2430,Z3525,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1727,(R u121 Z2516 121),Z3610⟩,⟨(R u26 (R u12 Z471 12) 26),(R u101 Z1932 101),Z2798,Z3833⟩,⟨(R u12 Z788 12),(R Z2138 u44 44),(R u57 (R u26 Z2955 26) 57),Z4167⟩,⟨(R (R Z1203 u20 20) u32 32),Z2361,Z3278,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u1 Z92 1),Z1765,Z2594,Z3668⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 Z1986 101),Z2839,Z3882⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2193 u44 44) u59 59),(R u124 (R u92 Z3098 92) 124),(R (R Z906 u17 17) u20 20)⟩,⟨Z1447,Z2382,Z3351,Z1447⟩⟩,⟨⟨(R Z164 u20 20),Z1811,Z2645,Z3758⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2029,Z2883,Z3950⟩,⟨(R u21 Z1077 21),Z2254,Z3168,(R u21 Z1077 21)⟩,⟨(R Z1524 u32 32),Z2414,Z3467,(R Z1524 u32 32)⟩⟩,⟨⟨Z401,Z1865,Z2764,Z3784⟩,⟨Z723,Z2057,(R u121 Z2932 121),(R (R Z4026 u20 20) u84 84)⟩,⟨(R u21 Z1133 21),(R u101 Z2322 101),Z3227,(R u21 Z1133 21)⟩,⟨(R u96 Z1583 96),Z2439,Z3547,(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1734 u33 33),Z2554,Z3635⟩,⟨(R u26 (R u12 Z475 12) 26),(R u101 Z1937 101),(R Z2804 u117 117),Z3861⟩,⟨Z805,(R Z2143 u44 44),(R u124 (R u121 Z2975 121) 124),Z805⟩,⟨(R u96 Z1223 96),Z2367,Z3321,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z116 65),Z1774,(R Z2615 u59 59),Z3710⟩,⟨(R u27 Z531 27),(R u101 Z1997 101),Z2849,Z3886⟩,⟨(R u27 Z954 27),Z2201,(R u57 Z3111 57),(R u27 Z954 27)⟩,⟨(R u85 Z1475 85),Z2388,Z3403,(R u85 Z1475 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1818,Z2650,Z3762⟩,⟨(R Z642 u5 5),Z2043,(R Z2906 u128 128),Z3954⟩,⟨(R u21 Z1083 21),(R u124 Z2261 124),Z3180,(R u21 Z1083 21)⟩,⟨(R u96 Z1540 96),Z2418,Z3500,(R u96 Z1540 96)⟩⟩,⟨⟨(R Z429 u25 25),Z1870,Z2768,Z3792⟩,⟨Z769,(R u57 Z2067 57),(R u121 Z2936 121),(R (R Z4033 u20 20) u84 84)⟩,⟨(R u21 Z1143 21),Z2332,(R Z3236 u59 59),(R u21 Z1143 21)⟩,⟨Z1599,(R Z2458 u44 44),Z3566,Z1599⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1750,Z2563,Z3651⟩,⟨Z503,Z1957,Z2813,Z3874⟩,⟨(R u96 Z813 96),Z2166,(R u124 (R u121 Z3026 121) 124),(R u96 Z813 96)⟩,⟨(R (R u26 (R Z1310 u25 25) 26) u28 28),Z2371,Z3327,(R (R u26 (R Z1310 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1787 u33 33),Z2626,Z3716⟩,⟨(R (R Z559 u76 76) u91 91),Z2009,(R Z2855 u117 117),Z3906⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),Z2218,(R u121 Z3132 121),(R (R (R Z983 u81 81) u84 84) u91 91)⟩,⟨Z1496,Z2394,Z3436,Z1496⟩⟩,⟨⟨Z300,Z1831,(R u124 Z2675 124),Z3769⟩,⟨Z671,Z2047,(R u57 Z2915 57),Z3971⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3184,(R u85 Z1106 85)⟩,⟨Z1553,Z2425,Z3519,Z1553⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1895 101),(R Z2778 u53 53),Z3825⟩,⟨Z775,(R u57 Z2080 57),(R u121 Z2940 121),Z4115⟩,⟨(R u85 Z1159 85),Z2342,(R Z3259 u128 128),(R u85 Z1159 85)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z2482 u128 128),Z3572,(R u96 (R u92 Z1643 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1723,Z2488,Z3579⟩,⟨(R u26 (R u12 Z462 12) 26),(R u37 Z1908 37),Z2794,Z3830⟩,⟨(R u12 Z782 12),(R u121 Z2106 121),(R u57 Z2952 57),Z4132⟩,⟨(R u85 Z1171 85),Z2356,Z3266,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1760 u97 97),Z2589,Z3660⟩,⟨(R u12 Z516 12),(R u37 Z1970 37),(R Z2829 u53 53),Z3879⟩,⟨Z883,Z2181,(R u121 Z3039 121),Z883⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2376,Z3337,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z150 12),Z1800,Z2642,Z3724⟩,⟨(R u12 Z576 12),Z2022,Z2880,Z3914⟩,⟨(R u85 Z1066 85),Z2250,(R Z3155 u117 117),(R u85 Z1066 85)⟩,⟨(R u26 Z1518 26),Z2411,Z3449,(R u26 Z1518 26)⟩⟩,⟨⟨Z353,(R Z1844 u44 44),(R u124 Z2690 124),Z3780⟩,⟨Z706,Z2053,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4023 u20 20) u84 84)⟩,⟨Z1128,(R u101 Z2310 101),(R Z3208 u128 128),Z1128⟩,⟨(R u27 Z1572 27),Z2432,Z3540,(R u27 Z1572 27)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1728,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3613⟩,⟨(R u12 Z472 12),(R u101 Z1933 101),Z2799,Z3835⟩,⟨(R u12 Z790 12),(R Z2139 u44 44),(R u57 (R u26 Z2956 26) 57),(R u12 Z790 12)⟩,⟨(R u96 Z1216 96),Z2362,Z3317,(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z102 1),Z1770,Z2598,Z3670⟩,⟨(R u12 Z521 12),(R u101 Z1987 101),Z2840,Z3883⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),(R (R Z2194 u44 44) u59 59),(R (R u124 Z3099 124) u128 128),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨(R u21 Z1449 21),Z2383,Z3372,(R u21 Z1449 21)⟩⟩,⟨⟨Z174,(R Z1813 u97 97),Z2646,Z3759⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z2030,Z2884,Z3951⟩,⟨(R u21 Z1078 21),(R u124 Z2255 124),Z3174,(R u21 Z1078 21)⟩,⟨(R u96 Z1529 96),Z2415,Z3488,(R u96 Z1529 96)⟩⟩,⟨⟨Z403,Z1866,Z2765,Z3786⟩,⟨Z734,Z2058,(R u121 Z2933 121),(R (R Z4027 u20 20) u84 84)⟩,⟨(R u21 Z1140 21),Z2325,(R Z3232 u59 59),(R u21 Z1140 21)⟩,⟨(R u96 Z1587 96),Z2451,Z3550,(R u96 Z1587 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1735 u33 33),Z2557,Z3639⟩,⟨(R u26 Z478 26),(R u101 Z1938 101),Z2806,Z3866⟩,⟨(R u96 Z806 96),Z2154,(R u121 Z2977 121),(R u96 Z806 96)⟩,⟨(R u96 Z1228 96),Z2368,Z3322,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1775,(R Z2616 u59 59),Z3712⟩,⟨(R u27 Z532 27),(R u101 Z1998 101),Z2850,Z3896⟩,⟨(R u27 Z956 27),Z2205,(R u57 Z3112 57),(R u27 Z956 27)⟩,⟨(R u85 Z1484 85),Z2389,Z3432,(R u85 Z1484 85)⟩⟩,⟨⟨Z284,Z1822,Z2653,Z3763⟩,⟨(R Z644 u5 5),Z2044,(R Z2907 u128 128),Z3957⟩,⟨(R u21 Z1085 21),(R u124 Z2263 124),Z3181,(R u21 Z1085 21)⟩,⟨(R u96 Z1541 96),Z2420,Z3501,(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z434 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770,Z3813⟩,⟨Z771,(R u57 Z2070 57),(R u121 Z2937 121),Z4106⟩,⟨(R u21 Z1144 21),Z2335,(R Z3237 u59 59),(R u21 Z1144 21)⟩,⟨(R u96 (R u92 Z1633 92) 96),(R Z2460 u44 44),Z3568,(R u96 (R u92 Z1633 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1752,Z2565,Z3652⟩,⟨(R (R Z506 u76 76) u90 90),Z1958,Z2814,Z3875⟩,⟨(R u96 Z817 96),Z2167,(R u124 (R u121 Z3027 121) 124),(R u96 Z817 96)⟩,⟨(R (R u26 (R Z1311 u25 25) 26) u28 28),Z2372,Z3328,(R (R u26 (R Z1311 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1788 u33 33),Z2630,Z3718⟩,⟨(R (R Z562 u76 76) u91 91),Z2011,(R Z2856 u117 117),Z3907⟩,⟨(R u21 Z1050 21),Z2219,(R u121 Z3137 121),(R u21 Z1050 21)⟩,⟨Z1500,Z2399,Z3437,Z1500⟩⟩,⟨⟨Z331,(R Z1839 u44 44),(R u124 Z2678 124),Z3774⟩,⟨Z681,Z2048,(R u57 Z2917 57),Z3973⟩,⟨(R u85 Z1107 85),(R u37 Z2281 37),Z3204,(R u85 Z1107 85)⟩,⟨(R u27 Z1565 27),Z2426,Z3521,(R u27 Z1565 27)⟩⟩,⟨⟨(R u65 Z446 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2790,Z3826⟩,⟨Z776,(R u121 Z2093 121),(R u121 Z2942 121),Z4122⟩,⟨(R u85 Z1166 85),Z2343,(R Z3260 u128 128),(R u85 Z1166 85)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z2484 u128 128),Z3574,(R u96 (R u92 Z1644 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1724,(R u57 Z2490 57),Z3602⟩,⟨(R u26 Z469 26),(R u37 Z1910 37),Z2796,Z3831⟩,⟨(R u12 Z784 12),(R Z2112 u97 97),(R u57 (R u26 Z2953 26) 57),Z4144⟩,⟨Z1180,Z2358,Z3267,Z1180⟩⟩,⟨⟨Z88,(R Z1761 u97 97),Z2591,Z3663⟩,⟨(R u27 (R u12 Z518 12) 27),(R u37 Z1972 37),Z2837,Z3880⟩,⟨(R u26 Z901 26),Z2188,(R u124 (R u92 Z3087 92) 124),(R u26 Z901 26)⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2377,Z3339,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z156 12),Z1801,Z2643,Z3752⟩,⟨(R (R u12 Z586 12) u28 28),Z2025,Z2881,Z3940⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2251,Z3158,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u26 Z1519 26),Z2412,Z3456,(R u26 Z1519 26)⟩⟩,⟨⟨Z378,Z1850,(R Z2696 u84 84),Z3782⟩,⟨Z717,Z2054,(R u121 Z2930 121),(R (R Z4024 u20 20) u84 84)⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),(R Z3210 u128 128),(R u21 Z1130 21)⟩,⟨(R Z1577 u32 32),Z2434,Z3545,(R Z1577 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1729,Z2541,Z3620⟩,⟨(R u26 (R u12 Z473 12) 26),(R u101 Z1934 101),(R Z2802 u117 117),Z3840⟩,⟨Z792,(R Z2140 u44 44),(R u124 (R u121 Z2973 121) 124),Z792⟩,⟨(R u96 Z1217 96),Z2365,Z3318,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1771,Z2604,Z3707⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 Z1995 101),Z2841,Z3884⟩,⟨(R (R (R Z931 u81 81) u84 84) u90 90),(R (R Z2195 u44 44) u59 59),Z3105,(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨(R u21 Z1461 21),Z2385,Z3375,(R u21 Z1461 21)⟩⟩,⟨⟨Z180,(R Z1814 u97 97),Z2647,Z3760⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z2031,Z2885,Z3952⟩,⟨(R u21 Z1080 21),(R u124 Z2257 124),Z3178,(R u21 Z1080 21)⟩,⟨(R u96 Z1530 96),Z2416,Z3491,(R u96 Z1530 96)⟩⟩,⟨⟨Z404,Z1868,Z2766,Z3787⟩,⟨Z743,Z2059,(R u121 Z2934 121),(R (R Z4030 u20 20) u84 84)⟩,⟨(R u21 Z1141 21),Z2329,(R Z3233 u59 59),(R u21 Z1141 21)⟩,⟨(R u96 Z1588 96),(R Z2456 u44 44),Z3563,(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1737 u33 33),Z2560,Z3641⟩,⟨(R u26 Z479 26),(R u101 Z1939 101),Z2811,Z3868⟩,⟨Z807,Z2164,(R u121 Z2978 121),Z807⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),Z2369,Z3323,(R (R (R Z1282 u81 81) u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1782,(R Z2618 u59 59),Z3713⟩,⟨Z551,(R u101 Z1999 101),Z2851,Z3897⟩,⟨(R (R Z959 u17 17) u20 20),Z2211,(R u57 Z3117 57),(R (R Z959 u17 17) u20 20)⟩,⟨(R u85 Z1490 85),Z2390,Z3433,(R u85 Z1490 85)⟩⟩,⟨⟨Z287,Z1825,Z2659,Z3764⟩,⟨Z647,Z2045,(R Z2910 u128 128),(R (R Z3963 u20 20) u84 84)⟩,⟨(R u21 Z1086 21),(R u124 Z2266 124),Z3182,(R u21 Z1086 21)⟩,⟨(R u96 Z1542 96),Z2421,Z3505,(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1889 101),Z2771,Z3816⟩,⟨Z773,(R u57 Z2074 57),(R u121 Z2938 121),Z4110⟩,⟨Z1154,Z2340,Z3251,Z1154⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z2461 u44 44),Z3569,(R u96 (R u92 Z1637 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1753,Z2567,Z3653⟩,⟨(R (R Z509 u76 76) u90 90),(R u37 Z1959 37),Z2815,Z3876⟩,⟨Z818,Z2168,(R u124 (R u121 Z3028 121) 124),Z818⟩,⟨(R (R u26 (R Z1312 u25 25) 26) u28 28),Z2373,Z3331,(R (R u26 (R Z1312 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u65 Z129 65),Z1796,Z2636,Z3719⟩,⟨(R u12 Z566 12),Z2016,(R Z2858 u117 117),Z3908⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2220,(R u121 Z3138 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u26 Z1506 26),Z2401,Z3439,(R u26 Z1506 26)⟩⟩,⟨⟨Z334,(R Z1840 u44 44),(R u124 Z2681 124),Z3775⟩,⟨Z694,Z2050,(R u57 Z2923 57),Z3977⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),(R Z3205 u128 128),(R u85 Z1109 85)⟩,⟨(R u27 Z1566 27),Z2427,Z3522,(R u27 Z1566 27)⟩⟩,⟨⟨(R u65 Z449 65),Z1905,Z2791,Z3827⟩,⟨Z777,(R u121 Z2096 121),(R u121 Z2945 121),Z4123⟩,⟨(R u85 Z1167 85),Z2345,(R Z3261 u128 128),(R u85 Z1167 85)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z2485 u128 128),Z3575,(R u96 (R u92 Z1649 92) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
