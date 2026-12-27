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
private def s2569906 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723570860085) (lf 7047274597) (lf 10469408796)) (node (lf 10403111059) (lf 7896134315035445444742) (lf 1007715) (lf 15435874371)) (node (lf 86441664234464075638292494) (lf 132506252353743) (lf 3375401) (lf 86441664234464075638292494)) (node (lf 1053944579064430754) (lf 53332690034719) (lf 3490145) (lf 1053944579064430754))) (node (node (lf 4630683653) (lf 17114325179) (lf 68727060930661) (lf 117658348077086)) (node (lf 5838659603) (lf 876621) (lf 14020102025499227553852) (lf 139651399532616)) (node (lf 6509830173) (lf 6107619411) (lf 3506485) (lf 6509830173)) (node (lf 7449485359) (lf 123710025162959) (lf 3178861) (lf 7449485359))) (node (node (lf 1122313) (lf 1614019) (lf 62129856897071) (lf 14362001443)) (node (lf 1261025489326342152) (lf 14027432077) (lf 70927023841377) (lf 139652339056726)) (node (lf 1351843) (lf 122609976533143) (lf 3211591) (lf 1351843)) (node (lf 7583703057) (lf 12987084341976450695248) (lf 3539315) (lf 7583703057))) (node (node (lf 112711552966797) (lf 1630279) (lf 1974385) (lf 819252)) (node (lf 981886983952621714) (lf 14966972615) (lf 3383707) (lf 15436054630)) (node (lf 6912598055) (lf 68725987057755) (lf 3473749) (lf 6912598055)) (node (lf 1387137825643986964) (lf 13134568226422340206628) (lf 3473791) (lf 1387137825643986964)))) (node (node (node (lf 1597573) (lf 11658617006051033448476) (lf 62129454227529) (lf 117658213859356)) (node (lf 46732801122323) (lf 44535120453701) (lf 811059) (lf 16107724912)) (node (lf 122606352326811) (lf 114912724066449) (lf 3506473) (lf 122606352326811)) (node (lf 4094009381) (lf 69825498701903) (lf 3342691) (lf 4094009381))) (node (node (lf 1105927) (lf 140200551768223) (lf 62129722466349) (lf 10604077086)) (node (lf 188423) (lf 1794255) (lf 2089087) (lf 15435874388)) (node (lf 10805829789) (lf 1531274456545771588) (lf 3424567) (lf 10805829789)) (node (lf 11879702695) (lf 123710025097375) (lf 3342703) (lf 11879702695))) (node (node (lf 4899020805) (lf 55530505183301) (lf 69826438291503) (lf 15435874339)) (node (lf 153933775552520) (lf 14832738445) (lf 3187075) (lf 131956428636256)) (node (lf 6778363941) (lf 14430027926) (lf 3424585) (lf 6778363941)) (node (lf 11879686289) (lf 12987084341976450596896) (lf 3219847) (lf 11879686289))) (node (node (lf 113810124955783) (lf 47833655336967) (lf 70926084202545) (lf 16107044916)) (node (lf 121506840682651) (lf 1712209) (lf 3408153) (lf 1015915)) (node (lf 2617548809) (lf 53332555767837) (lf 3408215) (lf 2617548809)) (node (lf 170428463464470) (lf 13208364209916567371846) (lf 9664102416) (lf 170428463464470)))) (node (node (node (lf 1335443) (lf 1564735) (lf 1925227) (lf 10469859356)) (node (lf 5704425477) (lf 99135754491495030974873608) (lf 8389615707) (lf 13422461000)) (node (lf 8191075032088930599054) (lf 132506252353737) (lf 3260715) (lf 8191075032088930599054)) (node (lf 12685025453) (lf 69825364418639) (lf 3457381) (lf 12685025453))) (node (node (lf 4764917767) (lf 1548465) (lf 110016824881924623630434348) (lf 426019)) (node (lf 5838725143) (lf 6241787981) (lf 14093889002892771967038) (lf 1015892)) (node (lf 10805813393) (lf 1531274456545656852) (lf 3178813) (lf 10805813393)) (node (lf 16040452263) (lf 140202699612319) (lf 3457393) (lf 16040452263))) (node (node (lf 4899086345) (lf 55531042086981) (lf 132507192058063) (lf 1015843)) (node (lf 10404369013426501148690) (lf 6376005711) (lf 3260675) (lf 876644)) (node (lf 55528894275589) (lf 6376087579) (lf 3162443) (lf 55528894275589)) (node (lf 434227) (lf 123709958095008) (lf 3441021) (lf 434227))) (node (node (lf 7674638256168252850316) (lf 98531217785703672605851654) (lf 111225898279995991999184944) (lf 13423370312)) (node (lf 8117414157133615939732) (lf 53331750395977) (lf 3522841) (lf 139654083887216)) (node (lf 1333122667527847944) (lf 68725718556701) (lf 3539287) (lf 1333122667527847944)) (node (lf 4094124083) (lf 13208364209366475784230) (lf 117657408552976) (lf 4094124083)))) (node (node (node (lf 872488965) (lf 8523341871) (lf 1007723) (lf 10603626526)) (node (lf 10000416900) (lf 114362699792580) (lf 8255135803) (lf 126457259802696)) (node (lf 2214846493) (lf 8855378520966094717072) (lf 3375413) (lf 2214846493)) (node (lf 8707709976289488437388) (lf 105785658228184424664121374) (lf 3424615) (lf 8707709976289488437388))) (node (node (lf 13355786375) (lf 565315) (lf 130307833036972) (lf 13422362659)) (node (lf 86871553228934) (lf 7315496973) (lf 17114710206) (lf 126458199326806)) (node (lf 303139) (lf 1540282755446358038) (lf 3178821) (lf 303139)) (node (lf 1450033) (lf 140202699514015) (lf 3359091) (lf 1450033))) (node (node (lf 9887797121270329483268) (lf 97926681115943859833552900) (lf 140203773452463) (lf 13422362676)) (node (lf 837756402579759250) (lf 14027448519) (lf 3416479) (lf 17046683748)) (node (lf 6912598055) (lf 14967070875) (lf 3342667) (lf 6912598055)) (node (lf 417811) (lf 6913040483) (lf 3359103) (lf 417811))) (node (node (lf 1543675923) (lf 118210990497927) (lf 132507124990160) (lf 14362894422)) (node (lf 1302559) (lf 53331750363153) (lf 3490077) (lf 1302559)) (node (lf 1433773) (lf 123160135155916) (lf 3318163) (lf 1433773)) (node (lf 12685107355) (lf 130857387475110) (lf 131951059927056) (lf 12685107355))))) (node (node (node (node (lf 1106053) (lf 68723570810925) (lf 62129454243913) (lf 10469531676)) (node (lf 1220629) (lf 8486430125394151096454) (lf 1007699) (lf 15436636262)) (node (lf 86441664369572614550798358) (lf 123709085573265) (lf 3408169) (lf 86441664369572614550798358)) (node (lf 1417261) (lf 53332690001999) (lf 3514795) (lf 1417261))) (node (node (lf 4630814725) (lf 12819226783) (lf 62129722662989) (lf 123155906297886)) (node (lf 2080563207) (lf 876635) (lf 14020102025499227422780) (lf 14362001492)) (node (lf 6509830161) (lf 5839151123) (lf 3522869) (lf 6509830161)) (node (lf 4228243495) (lf 140202833862871) (lf 3309933) (lf 4228243495))) (node (node (lf 73735) (lf 1630403) (lf 69826572574799) (lf 14362632278)) (node (lf 1261025489326342152) (lf 14832738501) (lf 70927023743073) (lf 15033204832)) (node (lf 1368227) (lf 14899929286) (lf 3227975) (lf 1368227)) (node (lf 11216124826914795126800) (lf 12986944728738600452128) (lf 3252619) (lf 11216124826914795126800))) (node (node (lf 87420906365063) (lf 47834058006599) (lf 70926084202605) (lf 15435874356)) (node (lf 1286173) (lf 16040714439) (lf 3178765) (lf 139653412798566)) (node (lf 6912532487) (lf 68725718605909) (lf 3490133) (lf 6912532487)) (node (lf 1387141674136010772) (lf 13134550210374361710628) (lf 3506559) (lf 1387141674136010772)))) (node (node (node (lf 1204359) (lf 11658900734477227884572) (lf 7584161893) (lf 123155772080156)) (node (lf 3557007381) (lf 40136939708425) (lf 679987) (lf 1015875)) (node (lf 105014032031895) (lf 132506252353741) (lf 3522857) (lf 105014032031895)) (node (lf 7315234853) (lf 53332689936415) (lf 3375461) (lf 7315234853))) (node (node (lf 1543577607) (lf 1564861) (lf 68726792429645) (lf 131951999451166)) (node (lf 5838659591) (lf 1053962173398220994) (lf 14093889002893577404510) (lf 876628)) (node (lf 123705863954589) (lf 1531274456545771540) (lf 3473719) (lf 123705863954589)) (node (lf 12819243183) (lf 140202833862815) (lf 3375473) (lf 12819243183))) (node (node (lf 4899020805) (lf 55531042054213) (lf 110620845065368920025317422) (lf 15436374118)) (node (lf 153933775536136) (lf 15906480269) (lf 3195139) (lf 15033401440)) (node (lf 3557072901) (lf 1794139) (lf 3457353) (lf 3557072901)) (node (lf 16174686381) (lf 12987084341976316379168) (lf 3375485) (lf 16174686381))) (node (node (lf 927837191354310790) (lf 56629748359175) (lf 70926084186161) (lf 1015860)) (node (lf 121508719730837) (lf 53331750412361) (lf 3424537) (lf 1925244)) (node (lf 1333091880531165192) (lf 68725987057741) (lf 3424599) (lf 1333091880531165192)) (node (lf 170427658059798) (lf 13208364209916567371814) (lf 9664225296) (lf 170427658059798)))) (node (node (node (lf 1597587) (lf 4228341791) (lf 893035) (lf 131951865233436)) (node (lf 5704687637) (lf 12101532526851584983048) (lf 8389615675) (lf 117661166649416)) (node (lf 8191210140627843104910) (lf 123709085524113) (lf 3309867) (lf 8191210140627843104910)) (node (lf 15906250925) (lf 69825364418591) (lf 3539301) (lf 15906250925))) (node (node (lf 4765048839) (lf 1450145) (lf 110016824868412175078228012) (lf 1335348)) (node (lf 5838659591) (lf 7315529805) (lf 14093884496544365527102) (lf 17046683732)) (node (lf 123705863938193) (lf 1761367) (lf 3277117) (lf 123705863938193)) (node (lf 16040583343) (lf 140202699579599) (lf 3482023) (lf 16040583343))) (node (node (lf 598025) (lf 55531042021381) (lf 132507192058031) (lf 1335420)) (node (lf 87421711769747) (lf 7449747535) (lf 3293443) (lf 1925220)) (node (lf 11074289796) (lf 8255135771) (lf 3195211) (lf 11074289796)) (node (lf 3959857203) (lf 1013431976714698912) (lf 3473789) (lf 3959857203))) (node (node (lf 7674638256168252850312) (lf 118211393167559) (lf 111225344864161882050265136) (lf 688195)) (node (lf 8117414157133615939724) (lf 62127843418185) (lf 3277083) (lf 17046683772)) (node (lf 1333122667527831560) (lf 105180088500219139439820828) (lf 3178845) (lf 1333122667527831560)) (node (lf 8254890043) (lf 131407143297191) (lf 123154966773776) (lf 8254890043)))) (node (node (node (lf 1409359877) (lf 8523341855) (lf 1941739) (lf 10603749406)) (node (lf 1237015) (lf 110514207752328) (lf 70926889492541) (lf 13422649416)) (node (lf 2214846481) (lf 5839167571) (lf 3391797) (lf 2214846481)) (node (lf 1433647) (lf 123710025195735) (lf 3457383) (lf 1433647))) (node (node (lf 11208417415) (lf 581699) (lf 1957999) (lf 13423108168)) (node (lf 117658348609682) (lf 14027432133) (lf 17114579134) (lf 15772336214)) (node (lf 319523) (lf 1540278906820018198) (lf 3227973) (lf 319523)) (node (lf 7583703087) (lf 9371954918371161129118) (lf 3391859) (lf 7583703087))) (node (node (lf 86321394720901) (lf 112713432342661) (lf 8855513644349823500462) (lf 688180)) (node (lf 981871590655615122) (lf 14966989007) (lf 3449251) (lf 15435915366)) (node (lf 319495) (lf 122060556427418) (lf 3375445) (lf 319495)) (node (lf 33538661834773) (lf 106993846205060452603936802) (lf 3383707) (lf 33538661834773))) (node (node (lf 5570224147) (lf 127007083520135) (lf 132507124990128) (lf 15033172035)) (node (lf 52231030448159) (lf 62127843385361) (lf 3490079) (lf 52231030448159)) (node (lf 1532077) (lf 1826911) (lf 3375457) (lf 1532077)) (node (lf 12819325083) (lf 15503769766) (lf 9664692240) (lf 12819325083))))) (node (node (node (node (lf 1204357) (lf 68723570810909) (lf 7584161895) (lf 109961632350236)) (node (lf 3556941843) (lf 8486466157489704943750) (lf 1007667) (lf 1925187)) (node (lf 88521357615255) (lf 123709085556937) (lf 3424553) (lf 88521357615255)) (node (lf 4094042157) (lf 69825498701911) (lf 3539297) (lf 4094042157))) (node (node (lf 13221568645) (lf 17114325167) (lf 68727060930637) (lf 10604019742)) (node (lf 253975) (lf 12175328519692063703106) (lf 14020088513050138345532) (lf 15033172052)) (node (lf 10625756950164884652048) (lf 6107586579) (lf 3359031) (lf 10625756950164884652048)) (node (lf 7449468967) (lf 123710025162911) (lf 3211631) (lf 7449468967))) (node (node (lf 4899020807) (lf 1613893) (lf 69826572574767) (lf 819235)) (node (lf 153933775552532) (lf 15906480325) (lf 70926889525345) (lf 126458870415456)) (node (lf 1351717) (lf 122060220711062) (lf 3375433) (lf 1351717)) (node (lf 11879702673) (lf 12987084341976450695200) (lf 3449251) (lf 11879702673))) (node (node (lf 96217938927759) (lf 56630151028807) (lf 62129856946257) (lf 876596)) (node (lf 85837127663781805736280084) (lf 16040845519) (lf 3358995) (lf 16107044971)) (node (lf 95668720124038) (lf 53332555767885) (lf 3539285) (lf 95668720124038)) (node (lf 4228177943) (lf 13134568226422339960868) (lf 3539327) (lf 4228177943)))) (node (node (node (lf 1335431) (lf 12685107357) (lf 7047258185) (lf 10469802012)) (node (lf 5704491029) (lf 12101532530700077023300) (lf 1666398938913718322) (lf 1597564)) (node (lf 122606218076311) (lf 123709085556881) (lf 3162411) (lf 122606218076311)) (node (lf 7315365933) (lf 69825498701855) (lf 3391845) (lf 7315365933))) (node (node (lf 4764803079) (lf 1564849) (lf 68726792429613) (lf 10604216350)) (node (lf 712727) (lf 1679437) (lf 14093889002893577404478) (lf 1925204)) (node (lf 10805829777) (lf 1531270608053633044) (lf 3506487) (lf 10805829777)) (node (lf 16040468655) (lf 140202699612375) (lf 3408241) (lf 16040468655))) (node (node (lf 139273) (lf 46734143692805) (lf 110621361574202983892762670) (lf 1925283)) (node (lf 1269787) (lf 8707854109071898083468) (lf 3227907) (lf 139653010145376)) (node (lf 6778429477) (lf 6376104027) (lf 3490121) (lf 6778429477)) (node (lf 16174686353) (lf 123709958095056) (lf 3391869) (lf 16174686353))) (node (node (lf 44531361898505) (lf 56630687883271) (lf 62129722499121) (lf 17046683700)) (node (lf 6936696433977169445004) (lf 62127843434569) (lf 3473689) (lf 17046683755)) (node (lf 1333122667527847972) (lf 68725987057693) (lf 3473751) (lf 1333122667527847972)) (node (lf 170428463366166) (lf 13208337187768711561254) (lf 109960827043856) (lf 170428463366166)))) (node (node (node (lf 873787397950718084) (lf 8523341883) (lf 909419) (lf 10469998620)) (node (lf 46732801187861) (lf 12101532530700077023240) (lf 8523833435) (lf 123158724870216)) (node (lf 8191210140627843072142) (lf 132505178546321) (lf 3326251) (lf 8191210140627843072142)) (node (lf 15906349229) (lf 69825364353055) (lf 3359079) (lf 15906349229))) (node (node (lf 10134560903) (lf 104466222547104) (lf 131957302051020) (lf 1335363)) (node (lf 118208171532435) (lf 6241755205) (lf 140203773386943) (lf 123159664394326)) (node (lf 15100813469) (lf 52232641372183) (lf 3277119) (lf 15100813469)) (node (lf 16040452239) (lf 122609976598687) (lf 3506545) (lf 16040452239))) (node (node (lf 110510650499207) (lf 97926090784102505085681668) (lf 140203907735727) (lf 548916)) (node (lf 102815008792731) (lf 6375989319) (lf 3326211) (lf 16107044964)) (node (lf 1368103) (lf 14967087323) (lf 3244363) (lf 1368103)) (node (lf 3557187603) (lf 123709957996704) (lf 3506557) (lf 3557187603))) (node (node (lf 7674638256168252833928) (lf 127007486189767) (lf 111225898279995991730552880) (lf 1597524)) (node (lf 8117414155484147122316) (lf 62128917192781) (lf 3293467) (lf 8117414155484147122316)) (node (lf 483375) (lf 123709890977949) (lf 3244381) (lf 483375)) (node (lf 8254873627) (lf 15973802182) (lf 9664495632) (lf 8254873627)))) (node (node (node (lf 4630585349) (lf 11732696719070832476190) (lf 1958123) (lf 109961766567966)) (node (lf 2080563219) (lf 114362699792520) (lf 68726792364093) (lf 131954818023496)) (node (lf 6509830175) (lf 6107603027) (lf 3424565) (lf 6509830175)) (node (lf 3288719399) (lf 140202833862875) (lf 3506535) (lf 3288719399))) (node (node (lf 13355901063) (lf 680003) (lf 69826572574823) (lf 688163)) (node (lf 117658348609670) (lf 14832771277) (lf 140203706269886) (lf 131955757547606)) (node (lf 417827) (lf 1540282755446259734) (lf 3293509) (lf 417827)) (node (lf 3288702993) (lf 1843297) (lf 3424627) (lf 3288702993))) (node (node (lf 95118293082253) (lf 109964384813188) (lf 9372026984762365821102) (lf 14362001460)) (node (lf 981886983952629915) (lf 16040730831) (lf 3514795) (lf 15772467302)) (node (lf 843815) (lf 1810525) (lf 3391829) (lf 843815)) (node (lf 1387141674136125476) (lf 59930162274341) (lf 3408255) (lf 1387141674136125476))) (node (node (lf 82814444134824463330082835) (lf 127008023109831) (lf 132507124760752) (lf 819267)) (node (lf 52231030431771) (lf 62128917192721) (lf 3522847) (lf 52231030431771)) (node (lf 1532079) (lf 53332690034775) (lf 3408225) (lf 1532079)) (node (lf 104466222637210) (lf 130857387475110) (lf 139647641436176) (lf 104466222637210))))) (node (node (node (node (lf 1335429) (lf 68723570745373) (lf 7047274569) (lf 10469670940)) (node (lf 5704425491) (lf 1646665) (lf 811091) (lf 16107044931)) (node (lf 105014166282395) (lf 132505178579145) (lf 3457321) (lf 105014166282395)) (node (lf 7315267629) (lf 53332690001951) (lf 3309923) (lf 7315267629))) (node (node (lf 13221666949) (lf 17114325151) (lf 68727060930605) (lf 126454441230366)) (node (lf 5838725143) (lf 1695949) (lf 14020102025498287898684) (lf 819284)) (node (lf 88521357631633) (lf 51132995510293) (lf 3408183) (lf 88521357631633)) (node (lf 7449600047) (lf 140202833862863) (lf 3285391) (lf 7449600047))) (node (node (lf 73733) (lf 46734412161093) (lf 69826438291535) (lf 1335396)) (node (lf 153933104447496) (lf 15906611405) (lf 3162371) (lf 15033262176)) (node (lf 3557138469) (lf 14899929238) (lf 3408201) (lf 3557138469)) (node (lf 16174686383) (lf 106390194929471084095471648) (lf 3187075) (lf 16174686383))) (node (node (lf 113810124972175) (lf 56630687899719) (lf 62129856946225) (lf 1925172)) (node (lf 85837127663781805736230924) (lf 16040714383) (lf 3375385) (lf 16108052592)) (node (lf 3288653861) (lf 68725987057749) (lf 3359063) (lf 3288653861)) (node (lf 170428463464486) (lf 1892455) (lf 85771570872336) (lf 170428463464486)))) (node (node (node (lf 1597575) (lf 12684992669) (lf 7584161865) (lf 126454307012636)) (node (lf 3556941829) (lf 12101424440460528091144) (lf 8523849851) (lf 17046683715)) (node (lf 7010483411371519295630) (lf 132505178579089) (lf 3244331) (lf 7010483411371519295630)) (node (lf 7315234829) (lf 69825364451415) (lf 3424613) (lf 7315234829))) (node (node (lf 2617434119) (lf 1564833) (lf 110016382146554406048989228) (lf 139648580960286)) (node (lf 5838659603) (lf 5436448837) (lf 14093889002893577273406) (lf 16107044948)) (node (lf 15100813471) (lf 12544200348022960848916) (lf 3522871) (lf 15100813471)) (node (lf 12819226791) (lf 122610245099679) (lf 3441009) (lf 12819226791))) (node (node (lf 4899086345) (lf 55530236715013) (lf 140203907735783) (lf 16107462768)) (node (lf 10404369013426501156891) (lf 5436465223) (lf 3252619) (lf 15435874404)) (node (lf 6778298373) (lf 6376087635) (lf 3539273) (lf 6778298373)) (node (lf 1080961229026328720) (lf 1013431976714698912) (lf 3416479) (lf 1080961229026328720))) (node (node (lf 7674566190327676371080) (lf 98530627489893313900199942) (lf 111225898279995991999184976) (lf 13422362691)) (node (lf 8117288054694580748428) (lf 62128917192783) (lf 3490073) (lf 16107143280)) (node (lf 1333122666856742920) (lf 68725718556749) (lf 3490135) (lf 1333122666856742920)) (node (lf 4228358203) (lf 13208364209916567142438) (lf 9664364560) (lf 4228358203)))) (node (node (node (lf 1089541) (lf 4228243487) (lf 876643) (lf 139648446742556)) (node (lf 46732801122309) (lf 12101532530700077006856) (lf 8523833403) (lf 13422592072)) (node (lf 1318945) (lf 132506252353681) (lf 3178801) (lf 1318945)) (node (lf 15906218125) (lf 105784551419033653416149022) (lf 3408231) (lf 15906218125))) (node (node (lf 11208302727) (lf 1597507) (lf 131957302050988) (lf 1597603)) (node (lf 118208171532423) (lf 7315497029) (lf 17114710238) (lf 14362116182)) (node (lf 15100813457) (lf 1540282755446358086) (lf 3547567) (lf 15100813457)) (node (lf 8781505959783715618958) (lf 140202699579551) (lf 3539313) (lf 8781505959783715618958))) (node (node (lf 110510650499205) (lf 97926681079912863791333380) (lf 140203773452495) (lf 1597492)) (node (lf 120407194837147) (lf 7449731143) (lf 3350935) (lf 1015908)) (node (lf 385063) (lf 14832853147) (lf 3293515) (lf 385063)) (node (lf 483379) (lf 123709823778976) (lf 3539325) (lf 483379))) (node (node (lf 1204243) (lf 127008023060679) (lf 111225898279994892218925104) (lf 14362001475)) (node (lf 8117414157133615890572) (lf 62128917192777) (lf 3440925) (lf 8117414157133615890572)) (node (lf 10994736881380318609442) (lf 123709890863261) (lf 3211615) (lf 10994736881380318609442)) (node (lf 12819341499) (lf 15973802150) (lf 126453501706256) (lf 12819341499)))) (node (node (node (lf 2483200005) (lf 12819325087) (lf 1941613) (lf 10603888670)) (node (lf 188435) (lf 114362699776136) (lf 14020102025499227553884) (lf 13422788680)) (node (lf 2214830097) (lf 5704933395) (lf 3473717) (lf 2214830097)) (node (lf 4228259887) (lf 123710025195679) (lf 3539303) (lf 4228259887))) (node (node (lf 13356032135) (lf 811075) (lf 62129856897103) (lf 1335380)) (node (lf 2214780949) (lf 15906513101) (lf 70927023841393) (lf 14362312790)) (node (lf 811043) (lf 12617996332616565440534) (lf 3342661) (lf 811043)) (node (lf 7583703085) (lf 53332690051153) (lf 3506547) (lf 7583703085))) (node (node (lf 112710479126669) (lf 112163408068740) (lf 9372022478413690945710) (lf 15033172020)) (node (lf 981886983818403986) (lf 14027448463) (lf 3547567) (lf 131956831289446)) (node (lf 6912532487) (lf 53332555817045) (lf 3424597) (lf 6912532487)) (node (lf 1387141674136125460) (lf 13134568226422340206660) (lf 3441023) (lf 1387141674136125460))) (node (node (lf 10134659219) (lf 127008023044231) (lf 132506990543024) (lf 1597540)) (node (lf 52231030431767) (lf 123709085573321) (lf 3211553) (lf 52231030431767)) (node (lf 1925295) (lf 69825498701915) (lf 3440993) (lf 1925295)) (node (lf 1548349) (lf 62129454243941) (lf 86871887822876) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd627585c50afd 0x123c25746f7878a 0xce237dc21b0df3 0x120c19446fd8636) (w 0x8940c046ff893e 0x120c25747018442 0x1c162e7858c8e07 0x139c27085670679)) (q (w 0xe1c19e47078192 0x1c2e04981de8e13 0xecc1a1470d83a2 0x1c462ed85668e1f) (w 0x1c5619e87138a8a 0x139c38bc5db0a49 0x74406281e90e33 0x1bea38ec0930e37))) (q (q (w 0x173238fc38d0982 0x1c8e2be87218b9e 0x1c9e1e28725893e 0x5dc10c815703cd) (w 0x426684cf0a1e 0x1cae05680c48e53 0x139a396c43d0959 0x12140f4472f8e22)) (q (w 0x13742ef852d095e 0x1cc62b5856f09b6 0x1cce1d4839f0555 0x7a239ac48b0671) (w 0xcaa39bc0b103a2 0x176c2ec47398636 0xcea39ec5cb0e77 0x16b239fc31b0162)))) (q (q (q (w 0x11bc24f87418e42 0x1d1604581de8e87 0x18b2384c0a70e11 0x6023a3c6cb025e) (w 0x156a3a4c21f0446 0x13da3a5c5670bb6 0x154a27bc51d0b8a 0x176c2bd474d8b92)) (q (w 0xcb23a8c5d90e9f 0x16e424647538e96 0x8a40c045b989c2 0x1d562e2851c8453) (w 0x15b23abc2270975 0x14622b6c59b0b66 0x121c1f147598e2e 0x1d762e7855c8eb7))) (q (q (w 0x1d3c2b3475f8afa 0x16062c185808e9f 0x3461a981f501a1 0x7d626c851b03c1) (w 0xd1a1a9c5c50abd 0x120c2554761874a 0x1d9629281e68ec7 0x16aa030c06101e5)) (q (w 0x1da62ca87678bb6 0x155a27cc4dd09f1 0x5dc15285130af2 0x5dc26b85148ed7) (w 0x1db611381148a2b 0xf1e1e387510df5 0xaee14d82bb0539 0x14823b7c5cf0a35))))) (q (q (q (q (w 0x7843b8c5630b06 0x15823bac32d0ee7 0xf8c19685910b66 0x1de62c185628eef) (w 0x162c3bdc5db0b29 0x1dfe24a84ae8efb 0x5da3c0c48b0659 0x1d9c2ec45138a26)) (q (w 0xd5416182aa8bb3 0x1d9e1ea83d705c2 0x1db609783ab0ed9 0x39a381c7030671) (w 0x1d542e840e786da 0x81425181df0eab 0x128a3c1c08b06da 0xdb425147858eaa))) (q (q (w 0x146c2e785028f0f 0xdb43c281dc8f13 0x17142a4478b840a 0xa543c7c57f0f1b) (w 0x171429447918792 0x12bc0f385298bbe 0x1e562e184cc8f27 0x14123cbc0010a1e)) (q (w 0x5b4282c5af0b8a 0x43ca85548f33 0x1c941e04795854a 0x1c8e39184a28e4b) (w 0x7440ee479b8796 0x1e7e2e185548f3b 0x151a3d0c385066d 0x79a3d1c55d0b9e)))) (q (q (q (w 0x5341f147a583a2 0x135626b84d48f4f 0x1634194848707bd 0xf0226bc4d90aba) (w 0x15ba3d4c5e30b02 0x1eb629687ab8b06 0xcaa3d7c14d02d9 0x1e4a3d8c369012a)) (q (w 0x123c260838d0436 0x1ed60d481648f67 0x6bc0b247b788f6 0xfc0a184b90f73) (w 0x1ef60a181648f77 0x7440f047bf807e 0x45c0ff82348f83 0x1f1618d83368f87))) (q (q (w 0xf2a3e3c3f30f75 0x1c8c1e247c985ee 0x11f40c984788f97 0x1c243a783c48327) (w 0x1eb419e47cd823a 0x11e40c984388f9f 0x1f4e056833c8fa3 0x13a23eac7ad03d5)) (q (w 0x160c2a647d78e42 0x137c27847d98a12 0x175c3edc0cb09e3 0x108423d86ae8fbb) (w 0x136c2e884a1083e 0x8d40ff81dd0a3a 0x1e0c30f86070252 0x6bc0d481d10f66)))))) (q (q (q (q (q (w 0x13040aa814302ca 0x1acc353814d091e 0x1f1c1f9803f0cb6 0x108423d86688f67) (w 0x92c19447df883e 0x1f8e04686008fc3 0xcc41a9c3530ba1 0x120c19547e5893e)) (q (w 0x13742e885630946 0x1f9e28e852109b6 0x133626784cd0001 0x1b62267c4e10ec9) (w 0x157c1954765829a 0x77c2e8848b09b6 0x1b623f4c7e70946 0x1b0413b86a10496))) (q (q (w 0x158c198832b0636 0x1d940f0852109ba 0xa3a2b1c09303a2 0x158a147c3310f46) (w 0x158e3d987c706ce 0x1d9601f81430f6d 0x127c21087a10d6d 0x138426d85670ba2)) (q (w 0xd9c195855b0abe 0x1ada2afc48f0982 0x53435b47b78842 0x136c28e81e10fd7) (w 0xc6c3db849f0ba2 0x123c26083670abe 0xcac3a587a08abf 0x157c35e47b78636)))) (q (q (q (w 0x174424f841f0eca 0x1fac0f0851d09b6 0x1edc1f9827703a2 0xd9c260848f04c2) (w 0x127c08b87dc8a3b 0x6a423d841f046a 0x1ee411a455f835e 0x784245832a8ecb)) (q (w 0x1d923dcc51b0aba 0x32c0b581170372 0x8d20b5c1550286 0x5940d4c1af0352) (w 0x14c30285ed0262 0x13a4281816b009a 0xfc0a187b909b2 0x123c3f4820503fe))) (q (q (w 0x158c28e83670982 0x32a0b5c7b30126 0xbdc36a41af8dee 0x13ac26d857f0796) (w 0xd9c029855f0196 0x1a5c0b281a9022e 0x7fc28e816b029a 0xfcc01f81430fd2)) (q (w 0x13043d9809306ce 0x10e20b5c563091e 0x136e23d847d057e 0xf7a275c40d0525) (w 0x5c424381b90fbe 0x15742c685090652 0x151c2a684d909ba 0x92c029840d0526))))) (q (q (q (q (w 0x9841b381550cc2 0x13760b587b307e6 0x5940d481ff0945 0x180427081290b96) (w 0x1f3404685670c32 0xc6c1c287b70f42 0x98432c82770cba 0x13041b3803f0286)) (q (w 0x108434e4509891e 0x1374284451d8d2e 0x5ac33687b302d6 0x134064416b8f8e) (w 0x13ae02984ea89bb 0x142632c824b0cc1 0x127a2afc5150b51 0x137c2854563856e))) (q (q (w 0x14be26f852e8a17 0x15fe17b840f0529 0x24c3e0458d80a6 0x137e26f85228b53) (w 0x1bde129824d0d2d 0x77a3b2c79702ed 0x143c0bb47978fce 0x1ece24481e68a1f)) (q (w 0x1ee624f83530655 0x172c1958483093d 0x103436a47c18ab6 0x15562aa82a48f9b) (w 0x173419484830945 0x16c22e6c4d90aba 0x102414645b18b66 0x1eec379428d8496)))) (q (q (q (w 0x173c27447bb87e6 0x32c3efc51b0fbb 0x5960bc81648fcf 0x146c2ae878103c1) (w 0x1fb604981e08f03 0x1fbe052821b0e39 0x13b42a5c5b30a95 0x1f8e04987e28fe3)) (q (w 0x157626c855d0661 0x1fce06586f50795 0x1ca23fac0a503d9 0x1d7427447f78296) (w 0x132426380008ff3 0x32c3ee8780898f 0x1b5c049824b029a 0x136a264c0530cd6))) (q (q (w 0x48c2fd81cd02ca 0x1a7c26486eb0286 0x1bbc13b83f3007e 0xfce10d87f482cb) (w 0x27c05481890fed 0x7ac38685a9042a 0x1364292851b03ce 0x7442a2854709c2)) (q (w 0x98433580530afe 0x1ba413b869f02aa 0x1eec0b2868b0ca2 0x19ac0a686d682cb) (w 0x5960b581648993 0xcec26cc7110a31 0x146e18d80ad0b52 0x13b4283c5b30a0d))))))) (q (q (q (q (q (q (w 0x17ee3ea833a8aff 0x19ac328c0ad03a2 0x55413086bf0636 0x1fe4062416582ca) (w 0x5ac0b247818656 0x1ed60a187b482cb 0x7823d0c31b0f41 0x7440f547bb8fbe)) (q (w 0x1fde04780ca8fbb 0x5960b2816b0d61 0x5ae0a6840d02dd 0x1386270852503d5) (w 0x1fc406447fb814a 0x13ac3ec816a8ffb 0x1f6c2c247d980a6 0x1ffe2ed85008fb7))) (q (q (w 0x2543cb45258a4a 0x108424f4801840a 0x112c09f855e9007 0x76c16981a7091a) (w 0x104c0c684650402 0x128c1e084ab0df2 0x15ec2ef85bf093e 0x176c2e285830b96)) (q (w 0x1edc2b3856b0ade 0xd9c247831b0f42 0x80c25041db870a 0x1d342bb42d3884e) (w 0x1764238455f854a 0x11140dd856b8956 0x1d363ac81de8adf 0x1acc18d86510cd9)))) (q (q (q (w 0x1e8613082770d82 0x1b64359824b0fb1 0x19b43d086a104c2 0x5c23d0c7c702aa) (w 0x142c0b647b78a0a 0x1f661b888008f8f 0x662400c3b7068d 0x12241f04805883e)) (q (w 0x163c404c1e1100f 0x174429b85c50a46 0xc9c0f045238bae 0x127c1f083e50912) (w 0x5342e585190b16 0x11ea405c4210816 0x5c215fc47d057e 0x12aa406c40f00a6))) (q (q (w 0xdc4195480f887a 0x12ac2ec84749023 0x1fe406145d9897e 0x20563d182969027) (w 0x46404688130659 0x205e1d083429027 0xcaa40cc39b0685 0x17b240dc6fd0e96)) (q (w 0x167240ec053009a 0x156c195459d8b06 0x1f8c2b383710bb6 0x180432d831b0dfa) (w 0x83410781808acf 0x207e1d584ba841b 0x30a2a6c59d0a99 0xa4a061c2950fe2))))) (q (q (q (q (w 0x17142d7459d8e26 0x163e2e2858e8b5f 0x18622ecc48f0bb1 0x1c4e32b86670e66) (w 0xf522cdc5b30b35 0xe841ea4733874a 0xdd41e847f18602 0x1ffc2ca48218736)) (q (w 0x1ffe21084a08b2b 0x1642197c771065d 0x16bc2a445918b66 0x55413083fa8a93) (w 0x16ce13083ec8b5f 0x1aa2411c0d503f9 0xfea412c6af087a 0x1d0423b48278072))) (q (q (w 0xbec14b4741893e 0x135626a80009053 0x1d0624784bf0e81 0x12e2415c3710945) (w 0xf641f5482d8876 0x20c61d18346905f 0x1aba419c43d08e1 0x2ea41ac5ef0382)) (q (w 0xcb205dc0bd0016 0x17142cc40bd8516 0x20de04a88108b33 0x13f240dc31b1035) (w 0x84425d44fd8a6e 0x14ea29bc48503d2 0x1e7e12b82a50f3e 0x12ea41cc421084a)))) (q (q (q (w 0x92c36b42298452 0x107422f483b8d3e 0xa16121828488bf 0xa0a22dc41d08b5) (w 0x90c14042838486 0x97e120825e8503 0x117212ec24104b9 0x106c21a445d883a)) (q (w 0x10de20d8436886b 0x54a21cc41b0871 0x104c21941418282 0x10c6209843082a7) (w 0x962217c413085d 0x8e412b42598472 0x9be11d826e84af 0x952138c23b04e1))) (q (q (w 0x105422642558472 0x112e20a844a8867 0x1d9a1edc41707b5 0x104c41c42418482) (w 0x1ca609c8728889b 0x2269c4d30001 0x134400044cb8996 0x1f6272807c8003)) (q (w 0x5da268c50d02ed 0x154415241778a22 0x14362a982a489cb 0xa92288c5570549) (w 0x16241ed42a58ab2 0xf6e2c383da8aa3 0x12322a9c5bb0919 0x170424645578b7a)))))) (q (q (q (q (q (w 0x12362df848c8ab3 0x154a03ec5db00f9 0x17142ab45538b9e 0x13be2c184ee8aaf) (w 0x134227dc58309f5 0x171c27244d18b8e 0x132e2e484ca89cb 0x14ea286c5c90a19)) (q (w 0x170c2a1453b8b86 0x62d380008a87 0x13d20bbc5a702ed 0x15e429e44f58af2) (w 0x134e2bc84d28a7b 0x52288c5790a21 0x90c00a4237846e 0x15e633f80148487))) (q (q (w 0x522c1c6710029 0x1a3400a45878cea 0x169e34480148b13 0x522ddc6790029) (w 0x195c00a45bd8d06 0x4e00982aa802b 0xaaa2dfc6370555 0x3c15540098012)) (q (w 0xaae32685be801f 0x154211bc635046d 0x4fc1ed4551827e 0x15e6323857887b7) (w 0x161a2c1c63b0b05 0x194c2c445878c7e 0x169e32785a68b13 0x16f22ddc6430b75)))) (q (q (q (w 0x18cc00a45bd8c96 0x76e26081da802b 0x19aa226c2390899 0x53440445678ace) (w 0x7540e987648b7f 0x170e38283e08b83 0x137c2c7880703b9 0x108425085d70ba2)) (q (w 0x7a22e2c14d0816 0x17262f285c78a5e 0x173e1ce83a7001d 0x104c0c382b70ed5) (w 0x13322edc3e107c6 0xce419e832304d2 0x19a421e86628c6f 0x192e39886fc8c77))) (q (q (w 0xf82282c50508ed 0x193e28f864d8b22 0x17140ee86578902 0x1214210814d0816) (w 0x14e412a45c58b8a 0xf84240849e8ce3 0x1e5233ac7050e42 0xcc233cc31f063a)) (q (w 0xbdc14b467f811a 0x32c3fc83308d07 0x1a361b4808d0d13 0x1d9e3f484850f2d) (w 0x1e560ac815f0ec9 0x1e5e0e481c50301 0xfaa3f4c09f0999 0x20261ec843d02ba))))) (q (q (q (q (w 0xa923bfc37f0efd 0x20ba41cc2ef05ea 0xe041e2483d82ba 0x14442d18152907f) (w 0x14460ec81e882a7 0x168e1af837f0789 0x31241fc35f107d 0x7a204ec087013a)) (q (w 0x1c5c19588418916 0x31427484e70eba 0x2940644843814a 0x211e0ae83ec908b) (w 0x7aa424c2730e1d 0x15c03a484b82b6 0x89c11a484d80b6 0x10c05180c8909f))) (q (q (w 0x1fa605487e890a3 0x7a2429c0530191 0x13f40814855814a 0x1a2c21083de90af) (w 0x216611c823f0cfa 0x82242dc3670795 0x5dc29a42098a62 0x127a10ec1ef043a)) (q (w 0x124c25145318832 0x8f411c83288a6b 0x217e094884e90bb 0x104c27285a10861) (w 0x70c268851690c3 0x10c60c384308387 0x8412a84d50a7d 0x105c1f045178472)))) (q (q (q (w 0x218e0cf81e68a7f 0x213a298c4130a61 0xc41f6484f825a 0x6840ce882e8063) (w 0x11c04880ca833b 0xcc4128867890cb 0xc2433c85d0656 0x113c23e4031805e)) (q (w 0xc9e193851690d3 0x14fa28bc0530529 0xbac14a453f8826 0x7e00f816e90d7) (w 0x1ee043807b0655 0x24009800f0af1 0x53c023817290db 0x32c2bf817290df))) (q (q (w 0x9841bd834490e3 0xe2425748738136 0x21de05281ea90eb 0x16ea43cc0130485) (w 0x1aec0098009001e 0x1aee3c782968b77 0xa5a3c7c15f07d9 0x129243dc4ed0a96)) (q (w 0x12e243ec3e10902 0x5ba43fc1cb0e02 0x4b411a488182ba 0xb5c1f64883839a) (w 0x5741ec8401107a 0x2216294871e85af 0x1dec2d9488787e6 0xd0c01e80b88b67)))))))) (q (q (q (q (q (q (q (w 0x27443284cc9113 0x113c25b409d90a2 0x2196297859e90a3 0x222e064871903d9) (w 0x22361c4837f0aa9 0x187a267c4cf0a01 0x186a447c6b3076e 0x302448c68f076e)) (q (w 0x2256296889389de 0x3223e6c40f0f99 0xd9c1e2457f8afe 0x72c0e38180912f) (w 0x1fee3fd84e68397 0x135a35dc6bb0781 0x21e226bc3670842 0x169a43cc27304f2))) (q (q (w 0x169e3738013001e 0xa7a44cc8390795 0xd0a12dc30904b6 0xa6a44dc273076a) (w 0x1ef215dc2bb04be 0x22761fd83f50362 0xcc202bc05704b5 0x9414c425b8ebe)) (q (w 0x97c14c4025853a 0x227e0ff84a68ebf 0xd1a450c1b308b5 0x59c23848899112) (w 0x228e2d883e1105e 0xa72452c48f0955 0x29431048a784c2 0x22ae13083429153)))) (q (q (q (w 0x1bfa456c03304dd 0x1c843ae842b04a2 0x1fa40b181ea915f 0x22c6289850f09a6) (w 0xd0a1c5c38b0791 0x1e841fb48b3875a 0xa0a3d0c4a907ea 0xd0414048b585c6)) (q (w 0x3821a0c03d05c2 0xbfc1ea48b78102 0x1d0a45dc3a91173 0x22f625f843d091e) (w 0x10f425f848f0ad5 0xa1617082848ad7 0x21fa45fc5b108e9 0xdc413487f889e))) (q (q (w 0xf143a78338806f 0x10fc13283e88e9f 0x131c29c8256904f 0xfd40b283f684af) (w 0x19fe125867e82cb 0xfb2460c4430955 0x334072456d8ada 0x20a602788289187)) (q (w 0xf82462c31108fd 0xf52463c3d907fe 0xd3c19548c98622 0x2b419d434f869a) (w 0xd6404083469197 0x4841e8867a919b 0xcb42b284f1018a 0x19cc0458239047a))))) (q (q (q (q (w 0x2e408280d70c06 0xd6446683470136 0x1a32466c65506ae 0xd9c42e468d8242) (w 0x7fc3868654919f 0x1d74467868a91a3 0x8ec11e88cb0ad2 0x35c30d48d38cee)) (q (w 0x22c06248d58c06 0x47409088d491af 0x234e469867291ab 0xf4246cc0930ce5) (w 0x195446c80c5022e 0x15c427888d30cf6 0xd6411e823b1196 0x236633b80ad06ae))) (q (q (w 0x236e04683690661 0x232a466c8cd11b1 0x195246cc23d0476 0xdc442e48dd83a2) (w 0x237e3b881de90bb 0x186a470c3110799 0x12ec29b8227014a 0x15c229bc48f0d1e)) (q (w 0x8f411d833f10ae 0x238e1d384bc90af 0x23960098009046d 0x2540ef48e78602) (w 0x8fc11d884691d3 0x239e18588e6908f 0x15c23afc0250ebd 0xe1c42b45c78b8e)))) (q (q (q (w 0x8e43d348578162 0x1f1c2c947a7847e 0x23ae18183d48f8f 0x784476c4df0b25) (w 0x77c27b80e491df 0x23c60e8885489ef 0xcfc2b8852f0e6d 0x25419781de91e7)) (q (w 0x13da197c239047a 0x19540e882050116 0x23d6203884689ef 0x16e247bc3b3068d) (w 0x233c2ad88dd91ba 0x1a3c247823f047a 0x226c05c48f791ee 0x1c7c30d48f98102))) (q (q (w 0x1c3c1a1868f021a 0x8f424788dc821b 0x42c25e48dd847e 0x1a3a444c0811112) (w 0xd04171888911ba 0x233c2ad873b021a 0x19cc33d88f711f2 0x42c25d410d8d16)) (q (w 0x43433b40b98172 0x156c46e868a821b 0x22260fd84ba8683 0x15c2f548dd81be) (w 0x15e17b82fd0cde 0x8a634286350451 0x1a0433e8401108d 0x1e5c11a48f790a2)))))) (q (q (q (q (q (w 0xf2c09185eb041e 0x23dc34384c500ae 0x8a434586850c6a 0x35446e405781be) (w 0x42c11b800900ae 0x1a3c1a38081020a 0x19dc1b386850682 0x1d742be855b0ef6)) (q (w 0x19cc345867b119e 0x222445b834680af 0x15c30d871f0d1e 0x233c2ad873b0cee) (w 0x15e339868b0cf6 0x322114c8d10469 0x8a409885eb00da 0x29408181010422))) (q (q (w 0x131434381cb019a 0x37408e83c50786 0x13c41b386850c6a 0x15f42b284df09fa) (w 0x1b630d88cf0eba 0x113c340815d07e1 0x4741e284c50d0e 0x1b40fd84b90876)) (q (w 0x8fc11d861b0776 0x15f42ad877b06ce 0x1a2c33d88cf0eba 0xd04448406d86f6) (w 0x233c02b806d01f2 0x19dc34586730cf6 0x236202bc8cd021a 0x15c467855b0e22)))) (q (q (q (w 0x15e345867b0ce6 0x154a036c68511cd 0x1eac24640dd83a2 0x16e42c587a68203) (w 0x8f432a867d03a2 0x180a086c48f047e 0x45c074835d09ee 0x3a606683d5079a)) (q (w 0xcfa086c10d0d15 0x8a611e823b015a 0x186c11bc21b11e1 0x14bc1148677074a) (w 0x74424685590f56 0xdec247823f047a 0xf4a1a0c655067f 0x74424643bb826a))) (q (q (w 0xfc6247823f047a 0x19f2074c06d01d1 0x3a434384f78816 0x1a2c466810d0682) (w 0x20405c40e980ae 0x236205cc8310746 0x24c05c86770ea6 0x1a3c11c823d0ce6)) (q (w 0x23ba02bc05701d2 0x195205cc7a7029a 0xf41a3405780ae 0x12fc37d403d8686) (w 0x43627d852c81d3 0x19f404984010171 0x19540e880b98ce6 0x9fc01d83488683))))) (q (q (q (q (w 0x9fe13f84fb87f6 0xd0602b83410d02 0x3a27ec3ab0175 0x12f41ab82bd05ba) (w 0x41408583d107aa 0x15c34284fd0176 0x1a43b640bb8682 0x4ac1e88377001e)) (q (w 0x2224005868501be 0x12ec08383d080d3 0xf42034c06906ae 0x3641ab80df826a) (w 0x2c444806901c2 0x73c11a406980ae 0x113c09a83d7061a 0x5f40fc81fb0972))) (q (q (w 0x38406d837702f6 0x1a141ac83ab0b9e 0x2ec03440d98016 0x215a034c05701b2) (w 0x84430d80e111aa 0x33444484bb0eae 0xd0433b80570016 0x233a005c0690cf6)) (q (w 0x19cc34587c50e96 0x2c1bd80578476 0xd0433b80690cf6 0x9ec01b82ba8017) (w 0x4ac1e840378006 0x180c1ae837b0c36 0x217419487c50e7e 0xfc433d87790f56)))) (q (q (q (w 0x1954339868b03b6 0x8f411d800b0d1e 0xf9c1a086770472 0x8f4049832c8017) (w 0x2ee32a80698472 0x12ea06cc0ad03d5 0x194206dc4b71142 0x8f411d865502ba)) (q (w 0x2c34083410cee 0x41617483c08017 0x7a2083c11d0789 0xf3a081c103021a) (w 0x2ec339410b860a 0x1b6007806c8177 0x1b2086c00f11c9 0x432036c3010d0a))) (q (q (w 0xe6c1d0810d8d0a 0x5f61ce835a82f7 0x76e16d82dd0979 0x7e63018205065d) (w 0x7ee1ae83770d16 0x8a42b4875d0175 0xcfc34783a30cee 0x19ca05dc68b06f6)) (q (w 0x2ec1e641fb83f6 0x2ee32a81d103f6 0x7ee3bd83ff108d 0x7e61ae837503f1) (w 0x1e8422b810d02fa 0x1a3c24785b882fb 0x7440fd868102fa 0x1954339868b0cfa))))))) (q (q (q (q (q (q (w 0x2ec005823f047a 0x162c27b885882fb 0x86c30d417d82fa 0xf341bd839f0966) (w 0x123c2ab85df03f2 0x1144227810d0d1e 0x1a2c3e881d10876 0x8f434286550ce6)) (q (w 0x2c447941fb847e 0x9ee347861b0436 0x8f411d839d073e 0xe9c13d42bb86f6) (w 0x8ec15d810d0752 0x5ec33b837b047a 0x29444a427b8caa 0x186c045804d10ee))) (q (q (w 0x4dc09786030bd6 0x74408b813502ba 0x1a0413d83d50caa 0x2ec0be868703f6) (w 0x151c38288588177 0x14620780510522 0xc0c343866f0bd6 0x8ec086806d05fe)) (q (w 0x7e2036c2e90472 0xd6c32a867303a2 0x1a2c05d800b00da 0x43415d86548017) (w 0x2c0bd82db0cee 0x8ec028400b8176 0xc1433782e90472 0xc342f5830b0d0e)))) (q (q (q (w 0x2242005c0bb0016 0x15f429b837b020e 0x1ee43ae8717091e 0x8f404983310f82) (w 0x2c33d83670472 0x19f421084c50caa 0x19cc005867b0d16 0x1a3c3ab861a80a3)) (q (w 0x15c1bd8385070e 0x19ec02888d280af 0x13ec44e40518016 0x2e4340406d84ee) (w 0x2e632a81d100da 0x2e00580570cf5 0x31a02bc0b90cee 0x2e604980690ff2))) (q (q (w 0x1a43bc83f10d15 0x1a0205dc6730caa 0x1dec44888f510a2 0x1a405c855b014a) (w 0x19cc05d868f0caa 0x2c33b80510d0e 0x2e02b866f00a6 0x97a028c311053d)) (q (w 0x9614c8025058a 0x7aa02bc0930e55 0x4c2c340698e6a 0x2e6356800f0012) (w 0x1daa05dc1ad08b9 0x1c9a083c2150432 0x4362608367091e 0x1f220bdc4c1112d))))) (q (q (q (q (w 0x100c413417d8986 0x22404b84d4835b 0xbfc182800e8113 0x2b439a81e8812f) (w 0x169a0fcc7110e2e 0x235a0fdc6e70012 0x17040ef427b8232 0x123c10287868523)) (q (w 0xb1610184a28577 0x134c197c0b31095 0x62c253433f8a26 0x6d4173845a8683) (w 0x80c1a081dc86af 0xf821a0c7210ede 0x92c1f143598842 0xa7a1e7c13f0272))) (q (q (w 0x1d8c19c43f1862a 0x13de02680ca88b7 0x203a27dc5290959 0x170c28144fd86f6) (w 0x123c1c284aa8a6f 0x169e1b387388aaf 0xa022e0c11f0195 0x362140c3f705c6)) (q (w 0x1e8209ec13d0276 0x1d6409e45c3889e 0x18f431881390b52 0x17ae26f859e827b) (w 0xf3a31ac2db07ad 0x98414d43cf881a 0x5bc1f682450082 0x1b4324840107c6)))) (q (q (q (w 0x164432283cf0c72 0x146428f877b0a0e 0x4fc09c813b0b52 0x18f4318813d0c82) (w 0x4ee1b387668273 0x146209ec3170e65 0x8fc1ed413f89c2 0x8fe11f85508537)) (q (w 0x20221e7c1cd109d 0xdbc45743db880a 0x155e26085568aa3 0x20f20a9c41302a5) (w 0x130415d46318802 0xd7c1b282a48577 0x80410181c286bf 0xe9c25b46398272))) (q (q (w 0xc43b2463d88ae 0x7740cf81ef00f2 0x1e940f5816d03c2 0x744297850b09be) (w 0x7720cfc13902ba 0x137c0cf816d030a 0x6160ae81d10a16 0x6740d384cf02d9)) (q (w 0x676318815d0802 0x84018807909a5 0x1c5c0f083e303d6 0x140c280876f0e0a) (w 0x5341ec800b03a2 0x8609c815d0802 0x137c0c2801b03c1 0x1562018c00b03a2)))))) (q (q (q (q (q (w 0x134c12a8491063e 0xa2c15b84670862 0xf8c1f085db003a 0x5b401680310b26) (w 0x14f42d0802102de 0xb5c005851309a2 0xf640ae840107da 0x10540a681d1033a)) (q (w 0x156203cc1390c62 0x15620c2c499064a 0x14ec24982550cf2 0x4e415b855510c2) (w 0x131c18e8670833f 0x67c24c81850ab2 0xadc233818700f2 0x164c1f183e10516))) (q (q (w 0x105416b800b0062 0x5bc016816d0c62 0xf640ae840107da 0x5440f040318272) (w 0x92c40a8328830b 0x10c0b7419f8636 0x4e412b415f82be 0x1c5c388806884ab)) (q (w 0x95e050833a80d3 0xc960f088ed07c5 0x10c6062872f0df9 0x122c25183531021) (w 0x7c40f34467890a 0x1ecc1f541e783de 0x121605680c683e3 0x15f224cc6d310d9)))) (q (q (q (w 0x133e21087c90cea 0xe6628685770731 0x121c124842307bd 0x2bc0ec81ea87bf) (w 0x14f631a83d083b3 0x15de185837707a5 0x207a2edc4831181 0x1c142df4635844e)) (q (w 0x11d40c381528c83 0x9dc40c415388de 0x86c05881ec8c8b 0x19460e9870a8c93) (w 0xac61e482b10789 0x131a338c1390f29 0x4e400044c78272 0x132e09c84ca8003))) (q (q (w 0x135233bc1390cf1 0x4e426644d58272 0x134e09c84d2899b 0x1452289c1390a25) (w 0x4e428745158272 0x134609c84d08a1f 0x18da0bbc13902ed 0x4e443346378272)) (q (w 0x1a0609c876a8cf3 0x2720e1c1390385 0x4e4193409d8272 0x87609c821c864f) (w 0x22c2342c1390fd1 0x4e4083468f8272 0xa4609c8290820f 0xcfa044c1390111))))) (q (q (q (q (w 0xbac34041398272 0x1ab613583ec867f 0xfaa385c4d50549 0x14bc3bd81eb0912) (w 0x86427d87a48e3f 0x3da0b0c1610892 0x78207ac0f50212 0x22c3034109829a)) (q (w 0x65407b44fb8126 0x15cc1b94195832e 0x684225472789ca 0x112e123870a8343) (w 0x1cae0e880ad03d1 0xfd2397c14d02e5 0x1cfe20e83f7007e 0x1d2e2aa854304e1))) (q (q (w 0x1fd23a9c15d0f49 0x123c396476382ba 0x1d9608d80c88e5b 0x1a023b5c093018d) (w 0x5740b8476d884e 0x63410085128f0f 0x7741f08021033a 0x14043b787050ef6)) (q (w 0x1bac0a6816d0a06 0x6e4333815d03a2 0x1b4c20083d90822 0x8540c680788043) (w 0x1dbc0e8875303ba 0xf84280877b0e2e 0xf640a685030e0a 0x1f1c1f0419d8802)))) (q (q (q (w 0x9ee277827a8823 0x7723cac19d02d9 0x5340e881730f12 0xfdc39f87b48f43) (w 0x8601086dd083a 0x232a3d3c0ad00d1 0x5343ca47b39082 0x19c23cac40102ba)) (q (w 0x22323e2c1d303aa 0x14c0b947c7899a 0x1fa622086808f93 0x16563d78595105d) (w 0x1cfe1fb873f0f79 0x534463877d00f1 0x5fc20e873e80f3 0x80c100807882ff))) (q (q (w 0x18c203cc4210b8a 0x1044234858b0ef6 0x10841ec8079118e 0x57420286d3029a) (w 0x1bac333817f0dba 0x1074010847b0dce 0x163c45140218836 0x172c2e885d30ef6)) (q (w 0xe141e0417f87b2 0x1cd42e4441b85ee 0x1f82234c731083b 0x7721a9c49f06a6) (w 0x5341ac458f829a 0x1a14287435987b2 0x199e1c287d28b93 0x70c369c1d303b9))))))))) (q (q (q (q (q (q (q (q (w 0x111c25546398c72 0x13442d044ab8712 0x53c12983e28b43 0x1b76029829687c7) (w 0x1b9e287815b0999 0xf141e483611071 0x28405584d48dd7 0x124c10084a08e6b)) (q (w 0x1df6222850e8e7f 0x13323d7c48f101d 0x12041f547bd84d2 0x1fd621e880f0fa7) (w 0x69e0d181a707d5 0x31a3adc24b0eb5 0xca2021c0430156 0x2ae1af82a504a2))) (q (q (w 0x5ba404c04d02e5 0x11bc37240338066 0x4a409a86229023 0x74145879e903f) (w 0xa2e19d80c705aa 0xa2a3cfc0d5021d 0xcb415a86fd069e 0x14ca145c31b0656)) (q (w 0x20ba0bbc20b02ee 0xc140fd420b82ce 0x7ce0f985b8869f 0x16e200fc01b003d) (w 0x1ca2299c419082e 0x143a413c1d1028e 0x1552417c1bf0376 0x1b4a418c36f06c6)))) (q (q (q (w 0xb401946d38402 0xbc015816e805b 0xfba015c02d0676 0x2bc288402d82ba) (w 0xce0108700805f 0x902057c0210301 0x843a441818042 0x136e01084da8483)) (q (w 0x1f42106c0210419 0x8400445118042 0x1c0601087968013 0x4a007c021001d) (w 0x842e740138042 0x72e01081ca8b9f 0x21e23a4c02110fd 0x8404b47978042))) (q (q (w 0x25e0eb85b88043 0x25a0f9c1d703e5 0x2400a40978926 0x82626882088fa3) (w 0x41c34082130731 0x2400985888733 0x134618282ff0042 0x179a41ec1290c25)) (q (w 0x18322f3c12d0252 0x4bc2ff48418252 0x1f4240fc81f0c16 0x212e0098847801e) (w 0x197a427c3d907c1 0xd5c08a48578126 0x24c3304357897a 0x217621083e490b3))))) (q (q (q (q (w 0x11f2430c0d5015d 0x17c12f486788aa 0x21b6220847484bf 0xac439a82cf0549) (w 0x2fc04883c90b46 0x112a167c23b070a 0x24426a444b849a 0x111425645a3810e)) (q (w 0x62e0c581dc888b 0xcda140c28107f5 0x1eac2c086fd059e 0x15b446542cf8636) (w 0x13bc3d5828a866f 0xa2e293852d0eba 0x1e022b6c7111195 0x4743a7473586ce))) (q (q (w 0x1db6212876c8e9f 0x21e61ba83770025 0x1d3a43fc7570c31 0x694256474f870e) (w 0x16762ce88ca9113 0x1a7243dc87b0191 0x1b22448c69f097e 0x21fa44ac6cb097e)) (q (w 0x1f4243fc37b070e 0xddc1ba88790b9e 0xdd443c88468b9f 0x31a423c3770fa3) (w 0x10ec1fc48a1808a 0x1c2e134870a9147 0x312146c5470519 0x6e423a48af8fbe)))) (q (q (q (w 0xd8c34048b185d2 0x68c10e48b786de 0x10be2d0842e9183 0x228a2d0c1190f01) (w 0x171c37e48a384c2 0x58c13685fa8b8f 0xd7e044835e84db 0x5da463c1ff01ed)) (q (w 0x8fa0bbc1ef0312 0x1dec018418989aa 0xc9428c8253047f 0x5341ec819d03c2) (w 0x52c41348cd83a2 0x1f563ea8338904f 0x209a059c0b304d9 0x15942ad852f03e6))) (q (q (w 0x5343b9832a83e7 0x52c0c481f284db 0x159426f81df03c2 0x9842fd418983a2) (w 0x7ce1fb83f502aa 0x164c2c5850b047d 0x7441ec814d07c2 0x137609184dc847f)) (q (w 0x5a42d447738bd2 0x15c427884df018e 0x2b40e886fd0faa 0x13da3eac0930636) (w 0x8e422544f78246 0xe4c08c84308897 0x86c2e348cf814e 0x16442df45c78726)))))) (q (q (q (q (q (w 0x16fe2b2856109be 0xf4206ec0dd0cc9 0x209c0f048d1825e 0x23563ef80c691a7) (w 0x236611a88230395 0x6622e3c0b10b8d 0xec1fd48dd8282 0x239e2be83c091cb)) (q (w 0x141c2cd83e30061 0xf64293852b0e0a 0x1fd21f1c1d1029a 0x160a476c77b0e76) (w 0x23be0098009001e 0x228a427c401109d 0x100446648a382aa 0x140c2b4802a919b))) (q (q (w 0x23c63d683388057 0x1fa2067c351019d 0x51c0ee4351887e 0xc9e15a83268fd3) (w 0x1eba1efc40907bd 0x8f433b47af897e 0x95611c82548cef 0xd6220dc4c30835)) (q (w 0x103c414435987fe 0x119e1b8846691e7 0x1db211dc23b0e95 0x10541a8474b8826) (w 0x1656200859486a3 0xc211fc401047d 0x10242674031829a 0x5fe202817e899f)))) (q (q (q (w 0x233a396c4bf0e59 0x10041f1476d811a 0x1d3e053874e87c7 0x1212267c4c5099d) (w 0x92c196448580a6 0x103c20386de919f 0x1dec283803091eb 0x229e02088a691ef)) (q (w 0x139a47cc86507d9 0x52c0f044e189c2 0x23f61d388b891f7 0x2b419b84890bf5) (w 0x2c44788648866f 0xe740fd46498726 0x23fe206866091e3 0x75405088af03c1))) (q (q (w 0x19063b786408143 0x2ba480c6f50189 0xf7c2aa49038356 0xf7e19c86370642) (w 0x116a482c1d303bd 0x116e33380691146 0x116a333c3030171 0xe1405687110e76)) (q (w 0x6dc430811288b7 0x234a0dbc2dd05b6 0xe1410a83390646 0x7440f5815b0016) (w 0xa54124870a90c3 0x14e412c470b852e 0x16c06985869147 0x4e2078c0f101ee))))) (q (q (q (q (w 0x102c34b4139828e 0x1b723e6c7cd0d3a 0x74409c48d3881e 0xc8419c41398016) (w 0x11d4214877c920f 0x155441782f308ee 0x8640ab87a485e7 0x1be031806e8853)) (q (w 0x104223ac1d10b1d 0xf640a6859508c6 0x13a43b781de8823 0x2b4090808b018a) (w 0x9ec296446383a2 0x1cda13dc0b10e56 0x1cde10d80b10f9e 0x4223bec0ad09b9))) (q (q (w 0x164c28584df003e 0x10040a6823f109e 0x42200fc15d03a2 0x8fe0458121115e) (w 0x1c5c388886103f1 0x7e627484e70ede 0x10423e7c7fd0529 0x10460ae801f08d6)) (q (w 0x17ec0f5848711f1 0xe140fc848488d7 0x122c23541f9815a 0x21943184337866e) (w 0x1cde1c9873688d7 0xcde0ae80ad066d 0x12123a6c74d0e55 0x101434c47bb8f76)))) (q (q (q (w 0xcda3fec8f50d3a 0x1042133c40704ce 0x107438144118816 0x2c610d80b10e62) (w 0x1a0a20ec15d11d9 0xf7a025c04b049e 0x105440843df84c6 0x2b446b44158826)) (q (w 0x23c04284d48e07 0x213e1d388f09023 0xcf2404c1c11011 0x99c32c43df87be) (w 0x2c61c980b090c3 0x125e24b8215095d 0x135e204824b09ad 0x105637282f70829))) (q (q (w 0x92c192848b0eed 0x312432c14d081a 0x14fa07dc0fb01fe 0x24c06240ff8e0a) (w 0x1b9e0ab86e6915f 0x11c202cc2b900b1 0x7aa15cc4210816 0x21404786e70d0a)) (q (w 0x1efc1fa447183a2 0x1d5425247bf87ee 0x81404a837103be 0x25446f883691af) (w 0xf9620583e4906f 0x22e2327c64f0211 0x1343b248df8742 0x1f163e2816e8ecb))))))) (q (q (q (q (q (q (w 0x23b616c800f0505 0x12c2475c3a111d5 0x110e1c484c30886 0x1c142cc820b07c1) (w 0x10f42b585dd0bbe 0x82e21083d90f5e 0x1d2a258c2030fd1 0x1d322b5c4930922)) (q (w 0x121c46745dd83a2 0x50c1fd474d90ca 0x212a3f4c64304ee 0xa021d9c3b3075a) (w 0xe5a0a1c143001a 0xddc08542818abe 0xe5e18f832a8217 0x1e22afc37b1155))) (q (q (w 0x135c47348ab8822 0xf02478c2f706ce 0x24c3a6425b84b6 0x91c21286fe91eb) (w 0xfac45683e88dff 0x1936240864c915b 0x1dbc38288070309 0x23dc28f415182a2)) (q (w 0x232a47bc1d10a32 0x146c31f48f989b2 0x343f4889d04c2 0x104403c86528a37) (w 0x540a6851b0b7a 0x146e008800d000e 0x53447a87710b51 0x160c00a85870ca7)))) (q (q (q (w 0x1c00885790a36 0x4bc399400d801a 0x146e15e83d08023 0x1bfa2c1c83f1131) (w 0x6b434046ff86de 0x21c04884d2835b 0x1fa63a5849e8ee3 0xfec1fa81b108b9)) (q (w 0xfee202841c8363 0x14bc2cd85e50fe9 0x14c3b5441d8a56 0x1fd608e88ae8ed7) (w 0x5400f889d0b79 0x162412185790842 0x19342b0400d801a 0x233a00ac32b0f72))) (q (q (w 0x90e18d84850ff2 0xa3617b84d70519 0x25a26bc39b0079 0x29426e45898642) (w 0x132e04284ca8c9b 0x360fd80090019 0x8618280210026 0xf4429e83d7073a)) (q (w 0x226602a806e860b 0x233e18d88f90e19 0x20da47ac2750ebd 0x5340504837840a) (w 0xd9c37940a1810a 0x1c143ad83289213 0x15fc0b943298eba 0x242e1b583ca8eb7))))) (q (q (q (q (w 0x5743ee42f185e2 0x1eee0e887ba8fbb 0x322486c3af068d 0x116022816309c2) (w 0x58e17182e50689 0x2272171c0531101 0x15fc0b544e191ca 0x9f440b457f80a6)) (q (w 0x22061ec8324902f 0x20603f808101d9 0x2396045820503c5 0x8ea487c2010dcd) (w 0x109c253491185aa 0xabc12c4207840e 0x109e0a68880855f 0xf32440c39b068d))) (q (q (w 0x9cc00449138602 0xb7447a47978f2e 0x6c61fa81b1054e 0xa9e1e486f510a5) (w 0x1c443d385af0679 0xc2c38942dd815a 0x212a19ec3d107ae 0x1aa2d7c30d0606)) (q (w 0x1cf440141b5836a 0x1e9e24784bf01d2 0x1a3247ac19f0cb5 0x1254407491580a6) (w 0x15042a1850d111a 0x5f63ed817c892b 0x143611a81b90f0d 0x7c6297859903e1)))) (q (q (q (w 0xc06180830b1095 0xf441eb839b0b5d 0x1e1e1bb884a8a83 0x4cc2a0837511d6) (w 0x15dc3e883d08a83 0xe6c18047d18fe2 0x196a3edc3d107ae 0x245e300866b06e2)) (q (w 0x4430c81191089 0x17a2180c8810602 0x46408f8619027a 0xc0404d80c9022e) (w 0x1f6c1cd8786827b 0xc0609a87f10fa2 0x1d74330867f0cb5 0xc04300813d09d2))) (q (q (w 0x4f6180891700a6 0x2942f284f10191 0x19b430c80e90236 0x17a41bd83a3074a) (w 0xd7448b854101be 0x3a633480530cd6 0x19b430c87a70cc1 0x19ac1bd83a3074a)) (q (w 0xb641a1467f8cd2 0xf5406f83770632 0xa1c09a85410cfe 0x1424147431981d2) (w 0xd0c32d82610fc6 0x17a22a0c053050e 0xba417d83d5026e 0x19fc18c85408cff)))))) (q (q (q (q (q (w 0xe8c25b45418cd2 0x1e1e1ae88f4896f 0xf5a3e8c13707a2 0x1f441ce85af0f0e) (w 0x46c43d4787826e 0x173c1eb47d185f6 0x1e1c174867f0b9f 0x180409a87d10bd2)) (q (w 0x18d430c80a71026 0x170c33484090c7a 0xc6c02986610496 0x1f8c14747878cb6) (w 0x98418c80e90cfe 0x1e1c32e83a30686 0x92c2e1866900a6 0x36a147c6610cb6))) (q (q (w 0xe8c1a1827304ee 0x118413b81b084e7 0x14bc3b141b18cb2 0x198c335872d0bca) (w 0x3a42a043198436 0x12a423083190362 0x198407487a68633 0x19ac25484610362)) (q (w 0x3a61d2861906f6 0x19fe1ae88d10c31 0x5fc1bd88030632 0x123c20284210416) (w 0x18ec330866b097e 0x22d23c3c66308c2 0x19641478343007a 0x1d8a147c4b70746)))) (q (q (q (w 0x84430c866308d6 0xe8c25d863500da 0xa3c33084b70876 0x89c3b18618851f) (w 0x229c060446b8422 0x14b42cd84ef07da 0x4641f980a50a56 0x196418880110c32)) (q (w 0xc0409e86010fc6 0x1e1c0ae84010cd2 0x198c33083d90cb6 0x4bc161833c8233) (w 0x98430c82990ebe 0xc440ae83370c92 0x1984200865b0636 0x19fc401430190c2))) (q (q (w 0x82c0bf837b0726 0x19a431d8421097e 0x1974200866b091e 0xc0433186610232) (w 0x46608c865d0cc6 0x71e23c81c708bd 0x101c2c6854d07dd 0xcde1c2881a8603)) (q (w 0xfbe1b387230781 0x16ac388887f0df9 0x6e433584c50572 0x12de106823488f3) (w 0x59421d845908f2 0x89c05686330cc2 0xd9c3a786190252 0x197418d866b098a))))) (q (q (q (q (w 0x227c11a454d8cb6 0x89c210847902fe 0x13141b3874f0c32 0x172a0bfc31b0cd6) (w 0x128a23cc5d70e3e 0x8340cd84a70ad6 0x5fc33044a783fe 0x186409480ad0876)) (q (w 0x19ac26283670e9e 0x1534331865b0636 0x186411384b90cba 0x19ac26283670e9e) (w 0x5fe32d865d0636 0x9722a6c40b0cc1 0xb3418280f7004e 0x212c2d7837700be))) (q (q (w 0x73c21b84bb073a 0x20a42a48472804f 0x73e32c850905f6 0x17a40e788470609) (w 0x10ec22b80270392 0x1984210854d08c2 0x4d411a81b90cd6 0x5fc32f84b90cb6)) (q (w 0x186408d8706804f 0x1341bd83ab04c2 0x6a42f484bd07fa 0x8d401381c508b2) (w 0x197c09a865d015a 0x116425c402782fe 0x9e3198027041a 0xbc0d4c1d70dcd)))) (q (q (q (w 0x139c0a7871710aa 0x46c3b2875b1116 0x73e05681c1009a 0x75e0f681a910a9) (w 0x12240a7853710dd 0x2b442a802f03ae 0x1d41898658805f 0x23720a7c04100a6)) (q (w 0xddc0708435000a 0x1607b80ed06ea 0x21540178167100d 0x139c382871703da) (w 0x1404180c709d2 0x73c2f4805d029e 0x89c01986190306 0x844115822d0442))) (q (q (w 0x2b431986650caa 0x10842a681350cba 0x11840bf865f0cc2 0x76c1ea40058cd6) (w 0xdd41bb884b074e 0x198c1338659060a 0x197c09a8005004e 0x16230865d02fe)) (q (w 0x232418883a70b9d 0x99c2e18662804f 0x197409a80270cb2 0x12da013c0050cd2) (w 0x17a425c81cd08aa 0x139c29784dd08d6 0x21fc37e80690ae2 0x57432f80ad0c66)))))))) (q (q (q (q (q (q (q (w 0x9c2e186630cb6 0xbe32e80050cd2 0x1a409884e70ee5 0x198c0ae887f005e) (w 0x19a4013865f0b86 0x1632e80ad000a 0x113c33186310cc1 0x8443bd84b90876)) (q (w 0x13426e888b09ce 0x4c430c85e9014a 0xa3c32f81170252 0xedc3ab4027800a) (w 0x198c203850c805f 0x12e422a820d089e 0x222c27682110a0e 0x197c08e805310a6))) (q (q (w 0xbc30c80a5051e 0x3860138633000a 0x1dec235882d0c61 0x97c14f40f78e2e) (w 0x73418a884d00ea 0x137406485e90082 0x198c33080f709ce 0x9c07086590b86)) (q (w 0x294147865f023a 0x9e002802f0c32 0x21443a482bf0765 0x9a070c633089e) (w 0x14070866302ba 0x160444b865a804f 0x19820a7c66b0b6a 0x186408e814f0572)))) (q (q (q (w 0x10ec25d837b076e 0x9c33484c50972 0x19ac002828f0cbe 0x1bd4326414f8372) (w 0x53e116814e82cf 0x59e08e816710b5 0x196a0bfc1451009 0x19a426282fd02ce)) (q (w 0xa3c32f866b004e 0x3dc3314167800a 0x216c03686610af6 0x9c33484c50cb6) (w 0x47442986590cd6 0x14052828f0cbe 0x154424806a839f 0x73c174807500e2))) (q (q (w 0x3e40a788530cb2 0x14147865f023a 0x1740988225014a 0x18cc01981670bd2) (w 0xbdc036865880ab 0x59e42d865a80d7 0x1614235866300d6 0x15427384f10e2e)) (q (w 0x19ac0138669098a 0x14147865f023a 0x13c42c2816680ab 0x19a408e866b098a) (w 0x14147865f004e 0x160441f4167839e 0x27425385550baa 0x27608e84c506ce))))) (q (q (q (q (w 0xd9c04e87d7094d 0x17a409882350cb6 0x59c17782f505fa 0x18cc332865500aa) (w 0x197c0138669098a 0x53c3358005051e 0x1560178618804f 0x160a002c005004e)) (q (w 0x1c842c282070a2a 0x84c10b84e909e2 0x1540528843018a 0xdb433286550fc6) (w 0x131400286010242 0x196c335828f0cbe 0x9141f88508804f 0x13dc46d80410bd2))) (q (q (w 0x3dc273855b0196 0x48432d87e30cc2 0xa3c32f80050c02 0x9c33480e10cc6) (w 0xc6c3f185a0804f 0x18d432d861906e2 0x197400286010cd6 0x1f8c3c04055804e)) (q (w 0x27632e865b0636 0x9c32e80ad00a9 0x48404e40558cbe 0x197402a836d015a) (w 0x19ac0028601004e 0x128c2168208800b 0x85410c85d5093e 0xd9c40d864b059e)))) (q (q (q (w 0x159c330865b01c6 0x123c3328385015a 0x14336866b0982 0x85410c8208804f) (w 0x7b40d481e880ab 0x15437c85e50a5e 0x195424f84a3085a 0x136a04ec48f0cca)) (q (w 0x59431d81cd0326 0xf042f4843b05d2 0x1cec2c084dd114a 0x175c2e585d509e2) (w 0x19b433584c1013a 0x12ba04ec661000a 0x15ec216873b00aa 0x2fc0bd810d0f96))) (q (q (w 0x2340438091013a 0x123c33286610cb6 0x14336866b0982 0x1c940358662813b) (w 0x123c20584210416 0x1f02035c66b0982 0x196c20f88a50e76 0x19ac23e847f0876)) (q (w 0x17a40e680050cda 0x19b426082e905f2 0x386335809d000a 0x31c0b781e5095d) (w 0xf74278850b0e76 0x1aec39285850af6 0x14c47f80e10782 0x1433684c1091e)))))) (q (q (q (q (q (w 0x19da070c66b013a 0x1dec0af832b05ae 0xf74129850b0eba 0x16142be857b0856) (w 0x10041e0872504b6 0x4360e3847e81ef 0x107c01285b30f81 0x226c07b82e9021a)) (q (w 0x10041ec88870c32 0x196c036866302ba 0x123c33280e10cb2 0x14336866b0982) (w 0x27604e80270cba 0x19b404e806b0cd1 0x1984013865d000a 0x19ac1b3865a80d7))) (q (q (w 0x196428484ea813b 0x386330826104ee 0x1cec0a480550959 0x23fc48a83290b9a) (w 0x142421d85470a8a 0x19840b280e10cb2 0x199432d834300da 0xdec33584c1091e)) (q (w 0x9c32e809d00d6 0x41a070c0050cda 0x15440f6849f085a 0x167c2cb852f0e42) (w 0x26c20083d907da 0xd1c330865b04c2 0x123c33286550686 0x57404e866b0982)))) (q (q (q (w 0x17940f885de81ef 0x3dc3314149895a 0xdec1bf838901c2 0x9c32e809d00d6) (w 0x22b2013c0050cda 0x1dec39d806b892a 0x83c22984da813b 0x11a437c40e1841a)) (q (w 0x53e1c280ad01ef 0x128c046842d00a9 0x172c40d864b093e 0x199433082dd015a) (w 0x143368119091e 0x156013865f0cd6 0x18cc3ff80e10cd1 0x197c08c866b091e))) (q (q (w 0x7fc002866d004e 0x1ed2046c2310cc2 0xfe1fa83f7007e 0x229421d808d046a) (w 0x1eac10887210bc6 0x2b437e864b0ad2 0x1541b88601026a 0x9c32f81190cd6)) (q (w 0x15632d80050cda 0x1f8438988c90cb1 0x19842b3835d06ee 0x15a43ae831b067a) (w 0x6a2046c65b0dfa 0x9040f481ed0306 0x234334415f8422 0x19b43358055097e))))) (q (q (q (q (w 0x3e4013865f000a 0x10ec1fb4055815a 0x86c1f984b302aa 0x15c43d5852f0bc6) (w 0x15430c80a70dfa 0x464335865b091e 0x9c32f80050cda 0x236228884a80ab)) (q (w 0x4bc300876d0c31 0x197c32d8055026a 0x156002866d004e 0x464036813d0cb1) (w 0x1433680270cbe 0xf441ae8540827b 0x3a418c8619025e 0x46409e86690362))) (q (q (w 0x1433680270cbe 0x2443de859c81d3 0x90c1258831010e 0xc6c029842106a6) (w 0x123c33286550cc2 0x3a432e80550722 0x19a42a6866b097e 0x1d02043c0050cda)) (q (w 0x24621085e90382 0x242043c0870cb5 0x19841ae82e90626 0x21c32c83d107aa) (w 0xdec33586690a9a 0x1541c98619025e 0x1433680e90cba 0x1442043c0270cbe)))) (q (q (q (w 0x1f8c2bb8375011a 0x152c1498335018e 0x15942b083d309e2 0xdec0cf87e105d2) (w 0x14c330840d0636 0x167413485a2811b 0x2341b782a50486 0x199432a840d00a6)) (q (w 0x19641c8838f0cd6 0x232428486610636 0xdec1c98619025e 0x196c074865d00aa) (w 0x143368119010e 0x1ce2002c0270cbe 0xa0a013c4850ff2 0xd1201ec8b3007a))) (q (q (w 0xb9c0da405591da 0xc7c37381ea810f 0xe341e3408d8916 0x3a616c870e8123) (w 0x121c1a1826107d1 0xe2417583c08233 0x59e1c08680827b 0xe2a0bdc76908dd)) (q (w 0x6cc22e419385d6 0x6a604784ca833f 0x6460fb81911205 0x1e7a0d8c3091131) (w 0x6ce0938701043e 0x18220dac81d018d 0x9520e3c65d0116 0x73e196832b056a))))))) (q (q (q (q (q (q (w 0x2563ec809508cd 0x1af40ebc31b106d 0x76e35786ef0c26 0x17020f6c13711d5) (w 0xd8419f41f18116 0x7de15883c50792 0x16206ac0d50225 0x13144784059831e)) (q (w 0x2561028094831f 0x12a018c1d10061 0x101c171404b881a 0x8262008426840f) (w 0x18da048c4c10121 0x49c078420b8452 0x6de16f81b681e3 0xf7a022c0a90089))) (q (q (w 0x103c179420f8452 0x23611e808c8443 0x37620c841701b9 0x7aa112c0930cd5) (w 0x21a2114c1d10516 0xd34251422b8e92 0x7440ef423d8922 0x123c25f88028487)) (q (w 0x5b6431816c848b 0x6c212dc2050e89 0x17407941b180be 0x97e1118241041a) (w 0x23dc00e801b0649 0x5740ce879d02de 0x6e0a683d903a2 0xce416a81a30731)))) (q (q (q (w 0x1c44465872b03d6 0x68e05681d10e2e 0xdbc1b1815d1221 0xcbc0f588cb0672) (w 0x1d7438b87110656 0x2b418d84e909ce 0x19e2147c09303a2 0x150c34b87791062)) (q (w 0xb542d482710a42 0x232c19c815d02d2 0x19bc38b871103d6 0x11c02181d10636) (w 0x1a6c34f828f018e 0x762138c093015a 0x4240e781690516 0x9c428c855b0b52))) (q (q (w 0xa3c02180c7008e 0x19bc34d81d10126 0x10e34f80ad0636 0x146c39941698cb2) (w 0x1f0c3864271874a 0x24c2738519018a 0xa5415782928517 0xa5644985208527)) (q (w 0xf5214fc4c90b51 0xaf41ea42af81d2 0x1f143f642b187a2 0x13a4276876f0a0e) (w 0x103439742b98182 0xa64161875e857f 0x4413880548533 0x18b43a383a500ab))))) (q (q (q (q (w 0xef404d80a51102 0x141c2648206859f 0x74416781eb0a56 0xa1c13386bf0cd6) (w 0xc2167c15d07ce 0x149c3b78109011e 0xc6295859b0a0e 0x19ac0e882d783d6)) (q (w 0x4216ec15d0dae 0x1afc316888109a2 0xb7404d80ad014a 0x15b2167c2cf0d3e) (w 0x98435f85190636 0x1ac444e806d0b52 0x1b8401b866b0992 0x194c35842cf859e))) (q (q (w 0x1a7c33582dd8dae 0x12243bb42cf859e 0x101441942df8eea 0x35c1ba835a85c7) (w 0xbce08e862c85cf 0x3cc088835506f1 0xbe60ae859481e7 0x1bbc17ec44f02c9)) (q (w 0xb3c36586d70816 0x2b40ae82288613 0x19ac18cc2250453 0x1ba418486e10802) (w 0x136408443098d16 0x2b40e886fd064b 0x1bcc1c2866b044a 0x1b5c16786cb0612)))) (q (q (q (w 0x1f841af874c8613 0x135411d82568653 0x2243ba825304a2 0xca405581d10636) (w 0x1dbc38887790056 0x53414f85190a42 0x1f541c1837d0dae 0x1b2c18d868b0dd2)) (q (w 0xae3358309059e 0x362044c25311ed 0x2ae0e8815d07c6 0x7640b7801d039d) (w 0x148438b85070ef2 0x1dd40f085190a3e 0xc6c0e880b302ba 0xac18480ab044a))) (q (q (w 0x7601582670cd6 0xac00e814d0631 0x76335868b0dd2 0xae04980a70861) (w 0xcac18e831f0895 0x194c32e40a78662 0x2ce02981ae8157 0xdf415288391215)) (q (w 0x10e206cc6eb0706 0xfaa0d7c1970596 0x21aa0e7c44102b2 0x1c443d941d984c6) (w 0xc341eb42258e2e 0xf04159849e8477 0x12414b425386d6 0xa5e05488a084af)))))) (q (q (q (q (q (w 0x1e5a14fc2a901b5 0x123c3c542ab8556 0x14bc285816c8567 0x2154310416d82ae) (w 0xb2e11a8211044e 0x158a115c3110455 0x2ac35142b5856a 0x1c14388820e8157)) (q (w 0xc661b486b08613 0xca61cf83a90931 0xcb61da83af0931 0xd401d81b700e5) (w 0x216440d403b8af2 0xdec36b8367015a 0xca4361832d0d6e 0x1262039c6a700be))) (q (q (w 0x35c06987010076 0x49c08980d5022a 0x904039805b00be 0x208a01dc64700ba) (w 0xec03280af041a 0xee02e86470482 0x16a202dc6470481 0x1c5c3b787c102fe)) (q (w 0xad4340405f8a4e 0x12b443a8331034a 0x137c39d87790bae 0x123c26085190a42) (w 0x8c20f87e480e7 0x16a40a287290332 0x7a43d280a900e6 0x7443b3820100be)))) (q (q (q (w 0x89c36c84c1091e 0x3ac36b86c30392 0x19f4368835d10f2 0x20c10880770076) (w 0x60c1a586a7000a 0x191c24c805b04be 0x16e03380d3024e 0x83438082c711b9)) (q (w 0x191c120821f04be 0x16c033c03b024e 0x3b202dc06501a6 0x191c032805b041a) (w 0x16e069803b024e 0x1c415e82db0931 0x3b4077819106aa 0xca407940738c8e))) (q (q (w 0x1de09381110076 0xaf403881ab00cd 0x44403980eb00ee 0x16c12f81270076) (w 0x16e06981270c8e 0x16c04082230419 0x16e01d81270c8e 0x3bc1aa82bd0931)) (q (w 0x43c038807f05b6 0x83403281c50226 0x34c01d81270c8e 0x208c380406580b6) (w 0x191c02d8065046a 0x2164195405b824e 0x1961e0857d0eba 0x12fc1bd836705ee))))) (q (q (q (q (w 0x49c0d886970db2 0x2640ca843680cf 0x1b0c1bb830d059a 0x49c0d8825d00ce) (w 0x118402d85790076 0x1d7423288e680cf 0x21641b3832b0f72 0xcb436186b70aae)) (q (w 0xdec25f80670652 0x1c2039c6d9091e 0x7342be8077820a 0x130442c832b0eba) (w 0x18c01d812706ce 0x1fe1bd805b0af2 0xc5c040c1cd00e1 0x1b5403f86c30133))) (q (q (w 0x18c01d812700e6 0x1ce36c805b0af2 0x18c01d81270131 0x1da03fc05b0af2) (w 0x1b0c1b384c1039a 0x18c01d812700fe 0x1de1bd805b0af2 0x1a5c1e082e91131)) (q (w 0x1b0c35b83670836 0x12fc0338329065a 0x178c2c080770daa 0x15e401d812700e6) (w 0x1b5c36c837b00b6 0x20c2ed80a680cf 0x15ec07a875d0e76 0xfbc1e081ff0afa)))) (q (q (w 0xd9c241837b05ee 0xc3c04040738982 0xec36880730daa 0x1b0c36c80630052) (w 0xcb40d88697074a 0x49c033831b0d6e 0xa636b805b0af2 0xa415e81b300e1)) (q (w 0xc6c35b832d016e 0xec093864700ce 0xa602d857900c6 0x1bc03880350365) (w 0x18c01d81270c8e 0x6b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(2,52),(4,119860593524869),(5,67),(6,8855419053362740609158),(7,119860593524871),(8,123709488234655),(9,119860593524883),(10,21270183501185594708872706897444372500),(13,4685941425715099959349),(14,8322211925),(15,59380540940341),(16,8855450585157538005193),(18,130306088181958),(19,414379000178745364),(20,628940943438188455529831759957),(21,3468379745757778149407),(22,1612349146718330950),(23,17114521759),(24,1400676115739484210),(25,140200551743650),(26,7674561693325320052836),(27,15503794311),(30,77077507502626044510847176),(31,15973802161),(33,900767759934750773),(34,463910897149280263),(37,12101573074643206086661),(40,1085491218744901768),(42,4665511348960989356043510748536982),(43,1261055730124234784),(44,1207024624592855044),(45,5866771761404971090020),(47,423342504877680853884864603296294987276308),(48,66498484090646673965162650),(50,316942876781639455351409098832),(52,1860038328989302806),(53,19185017532748789600633554892381428970491161101379034101121090),(54,15503909065),(60,4722929494952386535477),(61,1531274456545288211),(62,124824616366432827151122451),(67,131402243891334),(68,11400551763845164081205),(70,767554864027475881299072434180),(72,38388006895682650443612191),(74,576529477484847133),(75,1860055372158091323),(78,2531778426083681900221251404773470902758985703825022189634),(80,454911394677260307),(83,841831266642862133021270769670),(85,117654522871881),(88,70377267716127),(89,38689205319407380650524692),(92,119860593524820),(93,1144046262788145329),(94,102761830983071316857487369),(97,257515709381291294091685036040),(103,10404391531424638009371),(104,1270082716897075218),(108,67797767510161628064445292593648517152),(109,1148549861811667150),(110,27985272914),(111,123709958095005),(112,8892371078957587775645),(115,703187724824897537175839735820),(116,140202162659535),(120,544750442665860970481552769108),(123,38690312263664492123504662),(125,1261060126694170644),(127,1878059875465732132),(128,1544801748974714930),(129,28412044382406501225152534),(131,314468809833471633322033012780),(132,1387164214124494868),(133,8302034745000006516893),(134,9372031486712457330894),(140,108207052178212438181470291),(156,6287809446716622969688732872097796),(157,38690238350582458104586260),(158,106390195064580722184020041),(159,169877902245910),(160,1351812),(161,127007955943587),(164,316951037953331121976131436582),(167,4722938508748308275262),(168,126034501659974902866935813),(169,4103511361706824297865518482581042586588905538),(175,6288019919194387083114426438664196),(176,4722938507099443208239),(177,131406069620886),(178,15973802081),(179,17614238573113873849913672600012554271),(180,109957001945160),(181,10920927395334150471688),(182,1950115816611897380),(187,37480611401557445557133340),(189,108505815185863076356096080),(190,314470925711973424698256162824),(192,1013424278723928224),(194,11363649242107861958661),(196,464166252124781137684787648649033389588486),(197,11363685274753373192237),(199,37783101282034715055530057),(201,106390194929462836482801695),(206,1337638915230441525),(207,1144046262788145343),(208,13503521126143398363185),(209,68623545455525960599561125613449682988),(211,13208337187768711503919),(212,1769950940997263366),(214,3991987215781190081523141789265487285484634156),(215,1941645),(218,1261117856490373140),(225,33853833920188962826453008),(227,117658213859349),(229,132503634845858),(231,13208377720715449483311),(235,4612077878327770497053),(236,99135754568063921825587208),(237,8855401011470265655346),(243,170428396429350),(246,123709488226449),(248,1261037034668171272),(249,8781690558433928298518),(250,1878030185027371028),(251,3925105400284590803149657326618661757854777376),(252,38387305919405100231991316),(253,1080983771162443888),(259,162734633721892),(260,3800484180133484576788),(261,119998505593084561550655492),(262,103915527094429),(263,59157582676319694354885823030704128004),(270,38085074311364760144543774),(272,539068416287035532449596773375519211667514),(274,1860034479557951510),(276,262474421858096369623028375572),(277,9408924972110761762978),(283,170432825565215),(285,1013430876196044945),(286,14020102025497415475260),(287,3726679181193598181398),(288,105014904504479),(289,169328817643540),(290,14020097521898996146268),(297,940940820051944596190494703693),(298,30225949719762040749342724),(299,12101532530700077006853),(300,11953940565911115702276),(301,1387177408264028189),(307,6912925769),(310,30528771529030001079238676),(311,12027664488512367419398),(312,1013428127416975519),(313,1148549861476065481),(317,391847255998717981),(319,15503908999),(320,2150173131189928875084353894891550),(321,1035941177416278150),(322,1035950524204638342),(325,15200972897428598857750),(326,37783101282034714451451974),(327,84931650991375521872937013),(328,51177427936563469212387987540404125700),(329,6653432566578965862610439078215684),(330,1391629878520086536),(331,153936526999559),(332,121509995159750),(333,222108194734179),(335,1148549861811667163),(338,15053020595190753755202),(339,38689205319400783580758038),(341,8043748803320638677191),(343,9408852909568250470560),(344,123709957972128),(345,316951038063953011582129438749),(346,14020102025499227299909),(348,9683608126278014983154902336842317683092793393156),(349,14020097521897922011165),(351,10920927395334150553608),(354,114852675792889671047356461),(357,767599901273989440092739649586),(359,1843324),(361,114852675792889672456642605),(363,3800484171886945943574),(366,8322097205),(367,257522056684620191652699734036),(369,111225898343048036049805360),(371,1013431976647188637),(376,106390195055573521922596896),(377,86869740888097),(380,495452590638014512),(382,140203907670113),(384,34156213151733583119433766),(386,9408920465212263964832),(388,69294386195261537154377452120183062532),(396,68176231243805),(402,1544790201082462228),(403,3431418694817707868166),(407,170430141186055),(411,38386973855493776128262164),(416,126035239624308495621701677),(423,72543851193610551338541168),(424,279808000370424893023302664236),(427,631421964071222995437049077910),(428,13134644792563942072373),(459,1531274456545263635),(477,1013431976714698909),(487,1148550408748392593),(493,1612358493171146853),(498,13134590746619500068900),(509,15237587135462965567582),(520,581026481250803765),(522,111230030418220847813369929),(526,770037394747716157782482468902),(532,170432825565231),(535,277331515939669825596911108140),(537,13503584176538181550126),(545,14093884491595690663998),(546,115457138711704186298810415),(550,309519165997544756919897989124),(557,15238051006775280017495),(559,1144045712428351662),(561,436896996637712413),(568,983018086854619085122170093589),(570,169331569164341),(572,14056914437307206254614),(578,153937466957844),(582,1927607717301207090),(587,1720445434923302971),(588,119860593524836),(597,115457138711704185628008527),(600,1387177408264028205),(611,1751936540138848260),(614,1787965337157812228),(615,309519165702428384634584989728),(617,1823994134176776196),(618,1842008532686258180),(619,123709756727431),(621,132507124498604),(622,153938137628689),(623,3547445),(624,15503769751),(626,14352044320389790793794),(631,3514649),(632,3547417),(634,3318043),(635,153938137612305),(636,3514653),(637,10469416981),(638,115460643597584540124455015),(642,89767464981835224367890480),(643,3481897),(645,3547433),(647,1783483730447679532),(648,132507124760780),(649,1819512527466643500),(651,1477237857751474246),(654,1080973870121197640),(657,115154169283443240294711316),(658,2548009),(660,3137847),(663,3547447),(664,1711438235534450780),(665,227056332455986),(666,14020102025497213894715),(669,3252549),(670,123709823770784),(671,1603340298196131876),(673,3252551),(677,3481929),(681,1878068121400131634),(682,14610298737421724516418),(684,1945622115810689074),(686,1878051627853185044),(687,14429184071),(695,316951037953344634974104174639),(700,80273342496868),(703,3726571094801736007702),(707,80273342496852),(708,15237573608719688327227),(710,1477242806694649926),(711,1387164214594281522),(712,3481957),(716,3449191),(717,3481959),(723,12544348973408069525524),(724,169330495365156),(728,3481969),(732,1860053722890649650),(733,981902380337037398),(734,1035908187637710950),(735,12581165904211053289492),(737,17114734823),(738,4722929494952251981877),(739,572004987136524319),(740,32038969451239472898433028),(748,314474553079809160784370073648),(750,391847256468660244),(755,88521356574736),(757,2941237),(765,3210102802481169088534),(794,17114603679),(796,51177813416250324855320107964411707408),(798,140203236532431),(800,15385071003414905135124),(802,1040455223679312073),(806,153938137702417),(807,267426484283635804529978802196),(808,1387155418501308469),(809,55531042054197),(811,11400641839687277518884),(819,8302016732800721494100),(824,262474420603587145679784525828),(826,1032480683002407281767987511332),(832,262470492037476332793191841836),(833,99136086640987943144554504),(834,218257487486980),(836,3394583752916426981384),(838,436895897662758920),(839,51509735027119074660946957828498800644),(854,108202698242201285311119367),(873,1387177408666705956),(878,1477237857751474244),(883,32038969451238373051219972),(891,109956867596293),(893,14093889002893778599967),(895,940937193274485747354362814537),(897,1261055727976579101),(898,3416421),(900,1540284404713701407),(901,29961965646353279914391515904291907012083186728964),(902,169330495422517),(904,3383639),(906,1481735960290443286),(907,3383607),(908,2547993),(909,279252316102770708),(910,382840056743985174),(912,3416445),(915,2150173130585465956269840052797468),(917,170430141284405),(918,14093884498193834369086),(920,12655042965142352936982),(921,1013428127618302111),(922,37782510914158511813476372),(923,572004986129915935),(925,3383679),(926,3137917),(927,14020102025498287628341),(929,2596457951153642117196160751599696),(933,309519165997544756919495245870),(936,3137889),(937,170431215026229),(938,3121461),(939,17114579103),(940,2548021),(942,3416405),(944,123709487833238),(947,38690238328064459967733780),(949,1261054629807300630),(951,3416373),(952,1824004582758588422),(956,3514709),(957,3383655),(958,153938138161169),(959,14093889002891899527230),(960,3394583760613008392212),(961,38690238463179045388828701),(962,11400664367032471093308),(964,2531625),(966,3449161),(967,13208337187768711561223),(968,2596405950115504647231149126713352),(969,38690312250153691563573286),(970,572013784303312944),(972,1661885440325894180),(973,316950433490362761267774980128),(976,3837377663882857152520),(977,2793801),(978,170428463489062),(980,14130782474546442895440),(982,2810167),(983,14093884498193834369118),(984,12544222866021097578525),(987,1661885440325894152),(989,391853303312711700),(991,15973802158),(992,124524082349799007863873556),(995,2576128492272046993798198600974340),(996,1333122669205651492),(998,16107765865),(999,31435023117833409923301384),(1001,13208422760010325221414),(1002,51682885673013),(1006,170431214952470),(1007,2531609),(1011,169876694138888),(1012,517250467903362315099889310379422553423918),(1013,117653515968549),(1014,1387155418031472676),(1015,572003885477265439),(1016,1085491219684516000),(1017,38689205310393581574455304),(1018,10330613577174005047318),(1019,1261037034869424133),(1021,154484739457055),(1022,131956832010345),(1024,140202162249878),(1025,114852675792889672457035868),(1028,1333127619088252945),(1029,1020101282609616534361581723701),(1030,1333127617007976486),(1031,115457138711704186299146334),(1032,1842008535035191302),(1034,12581147876616525348872),(1035,127008694264015),(1036,123709756727494),(1037,3468402264857574031380),(1038,13422952457),(1039,88517128732700),(1040,1013430327111319709),(1042,1080990362929848404),(1043,6287861445940965769256792995545094),(1045,114852675792889670577651741),(1047,1783487581959700529),(1050,131951059697713),(1051,4612068869479248314397),(1053,109959484973125),(1054,1080952431926181916),(1056,88521357164572),(1057,3394583749617892188180),(1060,140202162643145),(1063,9408920465212465315952),(1065,153936527097878),(1067,123151745458197),(1070,107599010140684363212816420),(1071,1148521270884950173),(1074,3726683702386955296788),(1075,1148550410090709167),(1078,911162558709700142109169156143),(1080,3837138959907057467400),(1081,118203875909655),(1083,170427658059807),(1084,1013431426018943123),(1086,7708197100478522779962659396091940),(1088,123709756727446),(1089,1085471976418697361),(1090,1400689311489990687),(1091,572025878662660127),(1092,115457138711704182876135463),(1093,279244069765562376),(1094,119688342092277903713206338),(1095,1004420922860011550),(1096,1080973870389780552),(1097,1932061833804546056),(1098,1080987064529313888),(1101,118211393167519),(1102,15503769734),(1105,14315123807345938309124),(1106,14093889002893778731102),(1108,117658348077079),(1109,563012082741321781),(1111,1261054628464951318),(1112,111228886940776205038501992),(1115,2535563671855448907461402672087084),(1116,1013431975842226336),(1117,1013423729102028959),(1118,314474553079800153585719410768),(1119,128453091209504457470115888),(1120,38085074311364760010285086),(1121,85839452097665674579779604),(1122,1085497267669508272),(1123,8117288054694178029629),(1124,1085491220154228896),(1126,4685936921014887161876),(1127,391859901523525685),(1129,1477242805553799236),(1130,169876023050248),(1131,37783433354946639397535773),(1132,72844791241295218531885213),(1135,1013428127551529120),(1136,1085491220154384585),(1137,1148548761964372158),(1138,1387177408263913501),(1140,11363577188362316300317),(1141,1013428127551193233),(1143,981897982156275784),(1145,1477242805083996177),(1148,169880385634374),(1149,1387137825643855877),(1150,1148541613930782880),(1152,194065949966356),(1154,1387141674538803220),(1155,1540282755714834454),(1156,1143983581094977621),(1158,120410952949910),(1159,2535563663694314068745031096877060),(1161,1085491220154384591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569906,get4 s2569906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c36a84c500c9 0x1b5c1b3803505d2 0x1b0c35b800f0636 0xeac1db83b90762) (w 0xdec02d85790052 0x1ec4241879a8053 0xf2c2be875d040a 0x74358403586ce)) (q (w 0x7440ed403b8d7e 0x18e002805b8666 0x42c032c37503f5 0x18ac1bd88bb07a2) (w 0x1abc0e885c70faa 0x18e34e800500c6 0xdd442788b903f5 0x1bc4182805b06ee))) (q (q (w 0x18e34e800500c6 0x1bc436a88cd0d5d 0xd3a033c08b04e6 0x237c1e883d70736) (w 0x184c1bb806480df 0x1b436f806f00ce 0x1403186bd11be 0x22410440638d3a)) (q (w 0x18aa032c1d10212 0xc443b8067805e 0x70a037c1d102ba 0x5bc2148073809a) (w 0x1e5401881e7031a 0x57400f801b033a 0x100403786f103a2 0x1b7a037c14d0dca)))) (q (q (q (w 0x1be36a806f00da 0x24c18d836704d9 0x74435786d50dde 0x1de364806f0d7a) (w 0x1da03fc3670655 0x18e002869d00c6 0x230203bc0930275 0x7ac19c853301f6)) (q (w 0x2b43958203066e 0xc6c1b381d10486 0x159426f84f10a5e 0x24c2d3855b0e22) (w 0x2263f585a88103 0x13040ff82cb0d81 0x11fc20f849f094a 0x17c424181cd062a))) (q (q (w 0x1de42eb84f70656 0x148426f871709de 0x2040e880890a32 0x22601d809306ce) (w 0x1a422d815d0d51 0x10ba034c385015a 0x128412984b10b1e 0x1a42e585190af6)) (q (w 0x123c26080f7042a 0x181c106803b0336 0x18fc35581ff08c6 0x1a8c1c280ad03a2) (w 0x220c26e85ee8133 0x1a4108861f09ce 0x2b426080f70162 0x57416b4069870a))))) (q (q (q (q (w 0x264034803a815f 0x1c643be40698d46 0x7340ae85ef03d6 0x2b417e82350d52) (w 0x3b402e85ee8133 0x181c06684dd0106 0x9ec08184ef018a 0x187c296811d070e)) (q (w 0x84401982270e56 0x2b40e8863f0132 0x83418a88668067 0x96c26e86070bde) (w 0x149c296876f09de 0xbf4354815d03d6 0x1acc01d80330462 0x1a8c0e880ad00d2))) (q (q (w 0x18e2019c0890c7e 0x137c26e81730962 0x18a02ec4f10a16 0x1ca019c0050066) (w 0x104c0c3842903ce 0x674018801b02de 0x534200801f0f2a 0x11ea00dc15d03a2)) (q (w 0x1e9402f845f032e 0x84411682410446 0x18940ff889b11b2 0x25444387670c1a) (w 0x1b5c04983670982 0x57400d86a70c8e 0x148c24f405f8952 0x226049806480e7)))) (q (q (q (w 0xbe204ac6b30db2 0x1fec32640998372 0x17d431281d102ba 0x126204cc1cd0132) (w 0x11fc18380b90112 0xeb41db843b0132 0x26642484bb0972 0x2c60e880310ea5)) (q (w 0x1a9c2fa81230e39 0xc541a3809b0162 0x8b423d847f096a 0x1892058c0990422) (w 0x7ac43b809b1002 0x1d401c8086816f 0xf3c038847d004a 0x7fc2fa81cd062a))) (q (q (w 0x1dbc277870d09ee 0x24c05b85270a5a 0x7c35381d102ba 0x254058841f035e) (w 0x1b8a02fc06d00be 0x183c0ff808710be 0x235c25280710982 0x107c0d78279093e)) (q (w 0xc5423e847f004a 0x1fc2fb8483039a 0x13bc3bc85d709ee 0xd9c084852109be) (w 0x1b3c370809303a2 0xcc036805f0d52 0x41a012c063000a 0xc7412882c50712)))))) (q (q (q (q (q (w 0x123c26084ad114a 0x1a8421d807f0662 0x59439d87790bae 0x146429084df0b86) (w 0x19bc03285a90d32 0x5341b380930d36 0xce348869f0d2e 0x7c202fc23101c1)) (q (w 0xca038c25b0fbe 0x960318005004a 0xce354806d0d45 0x1d625887550589) (w 0x604142803900a1 0x1f5436040398622 0xdec01c85c30d66 0xc441eb82991192))) (q (q (w 0xe8c04a86e28073 0xf5c14c803904ee 0x1b0a01cc3111192 0x24c043c6c500ca) (w 0xe436686a50b86 0x1a6403286968073 0x1a4435080930b86 0x1403180250072)) (q (w 0x2c6049881a8073 0x2c405c82e50a21 0xf5c1aa835d06f6 0x33605688c90622) (w 0x22c08f829504b5 0x73405885ef0c0e 0xb3c028847f0082 0x3341bb82c3058e)))) (q (q (q (w 0x23241bd81d1015a 0x14618883d706ba 0x13e408f88c303f9 0x8c40e585210be2) (w 0x81412d822d039a 0xb3c30481c708fe 0xf5c1ae8377058e 0x302058c6430622)) (q (w 0x14b42f884ef0236 0x29411b81cd0082 0x188423e829d0126 0x22ec17282e10d46) (w 0x74402880b10b76 0x232418883d706aa 0x43416382aa8083 0x10446f806d0532))) (q (q (w 0xc4446483d706aa 0x1b436240418952 0x1b0a028c6c30036 0x7440ae81eb0062) (w 0x23e408440b1815a 0x2274049831b04c2 0x1b1401b86a50d86 0x74402886b50162)) (q (w 0x1403180250082 0x5a434840418072 0x1812058c04100a3 0x207441080c1023e) (w 0xc5c477809b0bda 0x187400882710ec2 0x148438b84ef046e 0x1fc434b81090a32))))) (q (q (q (q (w 0x2c434886930126 0xe4002806303a2 0x9601280410d2a 0x19c201cc14d11c9) (w 0xae4369816f00f6 0x6f43b7875d0a0e 0x21c437b84e909da 0x24c1b3868909ee)) (q (w 0x1a542f6881d0d22 0x21dc30e812f025a 0x45c200815d0062 0x5340e8869b0cde) (w 0x221411b40418d2e 0x1814094861d00c7 0x1ee0e884c10566 0x187401c8759046d))) (q (q (w 0x1a5409a812f0c0a 0x1a642e186a100f6 0xe634b814d0082 0x22c12d80a50529) (w 0x4dc302861d103a 0x74408b8135025e 0x1a7c01c80248083 0x13a406e828e8073)) (q (w 0x45c049831b018a 0x86c2ee407b815a 0x181c30f808b040a 0x1a943598135025e) (w 0x1a4359407b80f6 0x1a6012807b0102 0x4bc30482bb0d69 0x2c611b86210252)))) (q (q (q (w 0x1ae405885c30d81 0x137c03287170bae 0x7443f680930a32 0x2c63f586b70d46) (w 0xc6c02b8533051d 0xbf435240c183a2 0x18fc35486b30456 0x15c06084e6819b)) (q (w 0x1a943be85ee80af 0x96c30381350262 0x3060e884e70a32 0x57406684a900d1) (w 0x15c060871703d6 0x2c408b81d1015a 0x1a601280390076 0x6c20f80990129))) (q (q (w 0xd442040b1803e 0x1b6404884c10c4a 0x45c23f809905d2 0xd61b3822f0466) (w 0x1fbc46b88410c49 0x2460e88117091e 0x189438b80a50515 0x24404a802f016e)) (q (w 0x2c43538035083e 0x744117823302ba 0x17dc0968626806b 0x13bc45784f7014a) (w 0x1b3c04981090a42 0xccc08b80350066 0x224a01ac1d100da 0x17dc29080a5009a))))))) (q (q (q (q (q (q (w 0x4bc09b81090c4e 0xcc36786c50126 0x188a019c1d1022e 0x25443b88c5005e) (w 0x7c00d8031083e 0x21da018c15d03a2 0x1834312825b0eb2 0xc43618135025e)) (q (w 0xccc01a803302ba 0xc60e8806d0466 0x1ac436b80890dc1 0x1a403680310067) (w 0x7d2018c0250072 0x22bc39a84e90916 0xc400240358126 0xe609a805a8063))) (q (q (w 0x13a43b7825b0ddd 0x16e00281d10e06 0x18ac1c3802b0d5d 0xe4364805b107a) (w 0xc40128005022e 0xae0e880ae804b 0x14012806f0d79 0xb9a012c0310d3a)) (q (w 0x14a437d4031873e 0x13ec0024039846e 0x1a61cd88e080b7 0x1be1b3836d0c0d) (w 0xcc2048c085064d 0xb3c36540958f46 0x5442a386828133 0x1024024824f011e)))) (q (q (q (w 0x7042828808815f 0x63c2af828c8163 0x30632b84a4816f 0x1832066c6530d25) (w 0x1e4206ac6050ca6 0xd241a3826106f6 0xa9c2af87ce81af 0x35e02980d70136)) (q (w 0x5206ec6530dad 0x42200ac0730906 0x47442940e18fce 0xb7a075c69f0c5a) (w 0x1bca076c865090e 0x302077c4c3098a 0x30610288e506e2 0x1872066c0cd0d6d))) (q (q (w 0x1a82079c6250ca6 0xa1c01240f58ca6 0x10340a680ec81ef 0x20400e40ed8496) (w 0xdbc1b181a281f7 0x1eec01384e7028e 0x7418d800b0ed6 0xf52081c093015a)) (q (w 0x45c02685fd0626 0x1a841478057018e 0x1f54366837b0206 0x1bb4056809301f6) (w 0x13600286c1003a 0x1b400280f50db1 0x241a026c6b3009a 0x5b402e405786fa))))) (q (q (q (q (w 0x81443e405d83a2 0xc242d540f58842 0x115c47141058b5a 0x115c16c83fc8217) (w 0x1efc0bc84da821b 0x80c487403f807e 0x4460ee810f8016 0x44e30e80b70c3d)) (q (w 0x3208ac0ad1151 0x21e41ba800d801e 0x2ac35b411f86ee 0x36009800c8157) (w 0x32093c1330475 0x4cc093882111d6 0x9f42708162824f 0x98c38a81d88263))) (q (q (w 0x29407541338706 0x516260814e8277 0x6120a7c6530d85 0x12602487f70fbe) (w 0x54629684ef018d 0x122070c05301c1 0x2fc0f54049811e 0x14043b787170212)) (q (w 0x14c0e8816b0a06 0x1334124855482c7 0x1dfc221804b11a6 0x146428f873b0a96) (w 0x27c05f81e50212 0x130c17b81d10016 0x2354084404b82c6 0x7ac38c876a817f)))) (q (q (q (w 0x2c28786e70d0a 0x194c34a416583a2 0xdc44e41698d86 0xc6c192833a82d7) (w 0x1a94056809302df 0x5ce0e886b50d86 0x190433a809110b9 0x17ec2b4815b0e0a)) (q (w 0x108405681d10676 0x872048c14d0816 0x1c44112870908b6 0xf842c9858b02da) (w 0x17141018091090e 0x2b40e8840b029a 0x1a9c01284c50842 0x5cc14380810d56))) (q (q (w 0x1413082770076 0x5620580148123 0x9421084c50fd6 0x1a8c35b809306ce) (w 0x9dc01d81730122 0xa1c002816b04c2 0x108429180c08123 0x1adc3f586090816)) (q (w 0x4d402d807b0d46 0x202c35b407b877a 0x8dc1c987170d46 0x5ae25f848f0072) (w 0x20241eb83130be1 0x1904039850306ba 0x1fac049840b0842 0x8d20b9c6a30d6e)))))) (q (q (q (q (q (w 0x7cc0ff80bb033e 0x2b40e8831b119e 0xc401083d68177 0x17141028607023e) (w 0x5cc05d86a70c3e 0x123c25f807b02d6 0x1b41678005009a 0x984143802508c2)) (q (w 0x24401b889d04ea 0x4d408f83048063 0x1ee143802508c2 0x17bc1ae81370609) (w 0x102c40480f50182 0x141c0188461029a 0x137c2eb851f0b22 0x108400281d104b6))) (q (q (w 0xa1c0128091059e 0x1a9c46786b68177 0xb3c00282050176 0xdc44e826100da) (w 0x5bc30640bb8122 0x16c05d86070c12 0xc431a811500f6 0xdc44e826104ea)) (q (w 0x140e8809100da 0xde21080248063 0x11e0478047017d 0x14bc26f811103d5) (w 0x13c012406d83a2 0x1e0c25284c500b2 0x131c27984e301a2 0x27c05480190002)))) (q (q (q (w 0x31407380e5014a 0x13bc27c85d70196 0x8141b6852109be 0x22c0e8800b04b6) (w 0x1a7a000c121000a 0x1a3200cc03100a6 0x435880191076 0x7b405c40198062)) (q (w 0x187c2f7888104e2 0x3ca027c6a50d46 0x13c06681690ec2 0x32c04d80a5022e) (w 0x22c0188071018e 0x26412d852109de 0x13e00281d10032 0x235c02980370d2d))) (q (q (w 0x74401888370906 0x14c3484037800a 0x264018804f006e 0x37434f40198032) (w 0xde00286b10062 0x1d5a027c053017d 0x1ee0268059911e 0x43c0258085009d)) (q (w 0x1ec025c16302b6 0x2dc35585c501ae 0x140e882f70812 0x2460188113098a) (w 0x24c1b3814d0029 0x5621084c50d22 0x1314048811d01ad 0xc400a840905ee))))) (q (q (q (q (w 0x2140874091800a 0x29408e804f0afe 0x20c07840bb83a2 0x7fc26780e106ba) (w 0x53405885ef0b8a 0x102417b84c50842 0x2ec089807b0096 0x2dc35586070b8a)) (q (w 0x140e884c5002a 0x5c0018031006e 0x17436985c88007 0x60c2f284df02da) (w 0x10ec1088241095a 0xfc46c848f0982 0x170c094805f009a 0x1aac30386af0c3e))) (q (q (w 0x14c329840d029a 0x1c00281d10016 0x11d2003c025002e 0x1aac27480bb0ede) (w 0x29408e865310a6 0x140018025000e 0x592001c017006e 0x84c10b831f028e)) (q (w 0x4744218781006a 0x1e1b38093014a 0x12c403f82010119 0x1dbc3ae87170e1a) (w 0x7443b584e909ce 0x8643c940358126 0xdec1db804d0982 0x140e88483068e)))) (q (q (q (w 0x12c03a850e8097 0x130403b8201021e 0x120c1a383b7009a 0x12e1b3800503a2) (w 0xcac0c4802f0099 0x27c05486850096 0x1c31280350136 0x1a9c368809306ce)) (q (w 0xf9c00b80030d2e 0xc400280370016 0x48c26080b28007 0xa41db85f5009a) (w 0x2941a3862506f6 0x24c01886970136 0x1572003c367000a 0x1dac01a84e90dee))) (q (q (w 0x18340498367000e 0x1434b86a70da2 0x92003c031006e 0x560188005002a) (w 0x5421080af0121 0x1841204017800a 0x243446c80d30026 0x662014c0b50252)) (q (w 0x90411682c70592 0x243446c80290026 0x18c30f80b50252 0xfc098827f0b0e) (w 0x1abc2e1805f009a 0x194c31f8607002e 0x1c00a80050282 0x187a001c0370006)))))))) (q (q (q (q (q (q (q (w 0xbc312400781e6 0x5e0178006802b 0x49a001c0190005 0x20242f681ed023e) (w 0x1a5c0a686410a06 0x9423087cd0a3a 0xc400286950c0a 0xb6424c40298132)) (q (w 0xe941388733068a 0xd604d80a50c4a 0x18941d182370099 0x12641bb827101be) (w 0x1dac2738717102e 0x20840028653006a 0xc40b480d5026a 0xa600280930052))) (q (q (w 0x12fc01c40358d4a 0xc2c02686af007f 0xf5c30f837b0746 0x2e41bb827101be) (w 0x1409a8821102e 0x26401480350c0e 0x1a4a001c0190006 0xe01880030156)) (q (w 0x80437380ff09d1 0x15fc05080c90406 0x2c029814d0b8a 0x7440248409015a) (w 0x1a4200cc0050006 0xc400280190086 0xc434b40198006 0x1f7c12140298032)))) (q (q (q (w 0x3f40674035818a 0x4e4105832300fa 0x11c427a87bb0296 0x1c44005850f0a26) (w 0x1c5c0f581570e56 0xdca024c1d1015a 0x15d414d80d90b12 0x21426684d309aa)) (q (w 0xd40a584a3084a 0x1b4c24986510e7e 0xcbc36880490402 0x1c5c2c2825b0962) (w 0x139c278876f0e42 0xa402980c909d2 0x74400583e70032 0x660028003015a))) (q (q (w 0xc8434182630e4d 0x14e404b82590526 0x21426984c70536 0x90c0a584a3084a) (w 0x1b4c24986510e7e 0x12c419780490402 0x1dbc39087170a96 0x2c27484e709da)) (q (w 0xa6207805303a2 0x23cc23b82b704b1 0xbec207854b0b62 0x10941b9404b8382) (w 0x12c2e9873f0946 0x12e2498201024a 0x15541b584250e85 0x12c17b81330866))))) (q (q (q (q (w 0xa6c29c80970642 0x131c27f85a50aea 0x84c0d484cd09a6 0x1c5c395832f042a) (w 0x103c02981d10016 0x23c04280ad0ed6 0x124c0ba8029090a 0x1a0c27288a28097)) (q (w 0x40202ec13306c2 0x8f426983390536 0xa4c1b982690642 0x18625185390ae6) (w 0x56c28b846d02e1 0x17403084c704d2 0x151439f84a3084a 0x124c02585cb0a02))) (q (q (w 0x14c0e8800b0402 0x214056876b081e 0x12e0148485011e 0x14ec26682690525) (w 0x14042a28171105e 0x14c00580490dce 0x1e243e4405d881e 0x103c0df81470962)) (q (w 0x22c46a825a80c3 0x1dac042805c80ef 0xa40258485011e 0x2b4029807700c2) (w 0xc1f386d103a2 0x14c2014c019000a 0x16b42e9841506e6 0xa8c29f87050b22)))) (q (q (q (w 0x133437385750542 0x1dc100815b010a 0x58c0308047009e 0x14c329814d0b8a) (w 0x74400580290812 0x142308003015a 0xc402840198032 0x6600c80298006)) (q (w 0x126c32086d10091 0x1dbc12182030402 0x1dc0da84e909ce 0x12e0e880ad00a6) (w 0x222c049811b0bdd 0xc0c0aa80530096 0x11843e680ad021a 0x42c11380070422))) (q (q (w 0x12fc31e804c800f 0x13c353404b8032 0x47c02d802700a3 0x2b40e8835d0096) (w 0xc014800508c2 0x194c3688102804f 0x12e05681d100a2 0x3425282c1118d)) (q (w 0x98c385834b069a 0xeec19d82e9000e 0xf841bd8481090e 0x15c42c985d7041e) (w 0x14c0a6806d0a9e 0x1a9c35581350842 0x24c042808f00b6 0x2c3e6804b0106)))))) (q (q (q (q (q (w 0x9c2628461015a 0x13400280030062 0x1e0148019097e 0x1a92006c1630afd) (w 0xa400386c70206 0xc0028019098a 0x20bc0f78730800f 0x162c15f8475041e)) (q (w 0x88200cc5010a32 0x1c4439d8057092e 0x58c0ad84cd0032 0x3bc1c282a7020a) (w 0xbdc374800b009a 0x10240298133008e 0xc056804f010a 0x1c34f80990dae))) (q (q (w 0x6600281d10062 0x9242a3870507c9 0x13342aa870b0846 0x1c5c388832f00ae) (w 0x102409982f70016 0x7fc42f80ea804f 0x146415f84750372 0x6401384e70a02)) (q (w 0x53411f80850c2a 0x1b5c029804f008e 0x1c04c869f0dd2 0x2b4018800503a2) (w 0x17c46c40078006 0xc19980310286 0x11c43d6820a8033 0x23c056800b0a1e)))) (q (q (q (w 0x1b9400c8610804f 0x1c0128485004e 0xc00280370002 0x146426e84b10bce) (w 0x2b400281d109ce 0x116c01b80030002 0x85410883850982 0xdc00181450432)) (q (w 0x80c0c584a08003 0x31c05e833a8033 0x123427885690ef2 0x24c18d85590aa6) (w 0x2b40e884170d56 0xa014c003000a 0x57c11a4047890a 0x1e8428c81b90e2e))) (q (q (w 0x1a9c02f840d08ea 0x43c0b1404b8016 0x14c06486a70096 0x214047805b0256) (w 0x2b400280470126 0xdc026848f0052 0xc19980310286 0x96c2588048808f)) (q (w 0x1c5c395821503a2 0x11c27484e70ede 0x1342478029000a 0xa023c003006e) (w 0x123c01480050206 0x402386a5006e 0x40c3574047809a 0xa400180050093))))) (q (q (q (q (w 0x11c0038037091e 0x1c012804d0002 0x18742e386908003 0x1a9c0aa800c808f) (w 0x1794259843b07f2 0xe4c39b852f04c2 0x2b430f82370436 0x7440188047091e)) (q (w 0xc01b804d0002 0x11c0148103000a 0xc01881d1077a 0xdc026848f000a) (w 0x9c0fc400d8002 0x8642e585190032 0x51422d8629042a 0x744260838500c6))) (q (q (w 0xafc3614019891e 0x12cc0d485a50342 0x13bc2f28053090a 0x14bc13482630a0e) (w 0xe4c39b852b0a5a 0x6431182370436 0xc002800b07ce 0xdc026848f000e)) (q (w 0x1c012800d0002 0x20400386ae8003 0x170c0018037000a 0x170c000400d8002) (w 0x437280488003 0x140038003001a 0x47a000c007004a 0xa02001c30511fa)))) (q (q (q (w 0x1794396400785aa 0x3611b821b0a5e 0x1d0c2e582f50139 0x10f421083ff1006) (w 0x1aa00cc48f07b2 0x641b583bf02f6 0xffc1ec87af0956 0x6621e8421091e)) (q (w 0x9e26187a90f5d 0x131400c873d0489 0xa648083ca8033 0xf2018c3a11225) (w 0x199a01bc2a9075a 0x4354403d861a 0x1260e888e8808f 0x1722025c14703c5))) (q (q (w 0x1360e881eb0852 0x13e195848707d5 0x81c01283590d6d 0x147c2c885070d7e) (w 0x1fac00086b9000a 0x5440f54051800a 0x16e04788fa80af 0x14400285a90d45)) (q (w 0x132028c0050fd6 0x52c0a387a5042a 0x1c5c2838207009b 0x8202ec5190a3e) (w 0x191414f402185fe 0xe8c1ea88c90042 0x294015800480bf 0x18635380010d52))))))) (q (q (q (q (q (q (w 0x16630f80590d65 0xaba031c2051055 0x166c3e9406b8746 0x5743a9852b0292) (w 0x12240e7829080db 0x78c0ef81470296 0x1ee0dd886c80ef 0x81404580ad0069)) (q (w 0xbb4237407d8242 0x206426b828280ff 0x6b2040c0010552 0x13f408c4083834e) (w 0x16a2046c43d0906 0x99c0234091809a 0x1cec44487a4812f 0x59a04ec2190e2e))) (q (q (w 0x1ab2050c1f70326 0x7540a580770ce2 0x77c0f1848903a6 0xc6430a4077880e) (w 0x12fc031406f80de 0x20c3964063891e 0x1dec39d873f05a6 0xd842d685ab0e42)) (q (w 0xf6445e846f06d6 0xbdc25f848f0842 0x22f2041c403087a 0x82055c42506d6) (w 0x406d40218622 0x1ee202807a815f 0x16f2044c0890af1 0x142c380890002)))) (q (q (q (w 0x1dc41cb84d28113 0x122c243864e8163 0x2ce0a685bf0656 0x4c00780090111) (w 0x3e21f807e8013 0x1dec1fd80070059 0x101421e86c70cf6 0x11bc168841c800f)) (q (w 0x1fb445b849d009a 0x14642d582d30e1a 0xdbc1b180070b96 0x7440ae86c70cf6) (w 0x8542478161001a 0x1e202843d00da 0x1dec39d808d0b71 0x1fe10089048027))) (q (q (w 0x21dc38c80f90275 0x81402440898c5a 0x23605287f48093 0x43a05ac30b0011) (w 0x2de3b5880d013e 0x1dac05b8685105d 0x1ac00440b78016 0xbc4050406b8562)) (q (w 0x2e60e884b08143 0x78205dc2010a69 0x20205ec1df02ee 0x2d605a806980d2) (w 0xe8c1e680e9015d 0xf3448980b4815f 0x1a9a057c3a3015e 0x2d623080470036))))) (q (q (q (q (w 0x9416e8367029d 0x17205ac461016a 0x2334307405d82ba 0x1e6417140bf8c1a) (w 0x1b408381bf028e 0x31621e840502ba 0x31e37783670d5d 0x32637083670d51)) (q (w 0xdac3a586ab0189 0x1b410c821506ce 0x31621e84050986 0x1ac437480930179) (w 0x16c355868e819b 0x27c06683670172 0xfec20e85190fba 0x5740e8806f01c6))) (q (q (w 0x130c0368219042a 0x54a067c43d080a 0x24c28f85b1119a 0x31435880cd06ca) (w 0x33c1bf83bf0712 0x2c0e8806d0432 0x10f4261806f01c6 0x1be00080c9080a)) (q (w 0x90c03f82030d01 0x1be03780c6818b 0x1a025c2030095 0x225400086c50666) (w 0x1bc35280990d92 0x24243594007816a 0x166030805880df 0xbc02c83670111)))) (q (q (q (w 0x9414381d102ba 0x1bc00080c908c2 0x1ac445586a680b3 0xd9c03286d680df) (w 0x164063806f0126 0x1e00380010192 0x1a940498001010d 0x8c12c4007800e)) (q (w 0x8c04781e08047 0x85c340402384b2 0x204401a871b0402 0xd202cc0a5054a) (w 0xa9402c88110406 0x11140624035814a 0x149c297876f0bca 0xe411b821b072a))) (q (q (w 0x95a01cc4bf091e 0x99401a4059849a 0x46c05280450186 0x15bc45b403583a2) (w 0x1fc03b849d001e 0x137c2cc85b10096 0x203c2f285df0bc2 0x3e20284bf091e)) (q (w 0x1162ff83710c3d 0x1acc023800d0d5d 0x185c3088038808f 0xdc41b1836f0c26) (w 0x11400584fb008e 0x2bc1e8812f0073 0x12e003835d059e 0x2bc02583a50071)))))) (q (q (q (q (q (w 0xe6003835d059e 0x1abc41288350bb1 0x18a4007404b8d66 0x186c31786270c3a) (w 0xd42fc400f8c56 0xfc01286df0dca 0x24c1b187fd0016 0x1a8401a85fc807f)) (q (w 0x3c01f86e30dda 0x2c1b187fd0126 0xab43fe881d0096 0xe9400482e90042) (w 0x14f41eb882106f6 0xe409a80df024e 0xd740578001059e 0x184022400f800e))) (q (q (w 0x4d416783cd074a 0x1a4004830b07ae 0xd74003800f0062 0xd41b880d4806b) (w 0x9409a8287059e 0x2418583d708c2 0x3c1ae803100d2 0x1e141214007800e)) (q (w 0x804101850e8013 0xf02018c685001f 0x15f43b5858d10e6 0xd617b84e90a8e) (w 0xa201cc4210165 0x113412a82ef0146 0xc7402d849f056a 0xcc42458483063e)))) (q (q (q (w 0x1dbc3ae87210656 0x5c2014c11d0126 0x1c8428380bb0386 0x58420385270a56) (w 0x74403a815d0fba 0x85c445403f891e 0x161405d80a10dce 0x13a427887210682)) (q (w 0x23c0e880a510a6 0x11608e8053010a 0x166126809500b1 0x144c198824d0161) (w 0x1464290809d0ef2 0xc7c0b240618126 0x1d7404e805b0656 0x24c27484e70ede))) (q (q (w 0x149405b406583a2 0x1842d4805b104e 0x1943b58297013e 0x1d9c101820103a2) (w 0x1f72030c48f0126 0x29402480658eb2 0xf6c2f5810880d3 0x2160e8810880ef)) (q (w 0x21e25587510279 0x1c8405d86ff0d01 0x195c04240898eba 0x1eda039c14d00e6) (w 0x1ee03d81bb02b2 0x137c3c680230db9 0x2ec0e985d70ba2 0x223429d807b0e96))))) (q (q (q (q (w 0x2ac45e808706fe 0x1ac42478083004e 0x1a4402984c305ee 0x1aa433986ab0d5e) (w 0x1b2011c0010ffa 0x9e0e8805d017a 0x436d80610dc1 0x48437480268107)) (q (w 0x20c03d843d02fa 0x14c17b84c30126 0xc7c13587c6804f 0x161419585170786) (w 0x13b4278875d0a96 0x1a24065824709d2 0x1e3a042c05900a6 0x1dec19580a7090e))) (q (q (w 0x13a427382eb0eba 0x1a2406580850512 0x2054198408580a6 0x14bc0ae8090810f) (w 0x3c3b3408f89be 0xd5a048c2f30c52 0x24204ac3b7044e 0x25417984c500f6)) (q (w 0x57402b809b0d0a 0x47408b809303a2 0x13a4046409180b2 0x1c42f940298052) (w 0x26404a812d103e 0x15c04d80a50c46 0x436281d102ba 0x8c359407190ae)))) (q (q (q (w 0x23605480a68047 0x20e00080830dc5 0x19c41a882650601 0x1c84298807f0112) (w 0x7840a3831f063a 0x1dbc3ae832b0916 0x9c37940898126 0x91c041807b0112)) (q (w 0x24c02c80870472 0x1ff40778023006a 0x8e17b80530002 0x47430f80910c4d) (w 0x9e00582f700a6 0x18b401ac0a50fb9 0x139c26287170dc2 0x14c01380cb0fe6))) (q (q (w 0x1314022402785ee 0x24c35886ab0c3e 0x8c017800b004e 0xc2011c0010ffa) (w 0x90c0b0803f00b6 0x123c02981d100ba 0x47403340278246 0xbc01a862a8063)) (q (w 0x14c06584e70e2e 0xc601880010dbe 0x1bc404284c1004d 0x1bbc35780930062) (w 0x8c36f86870dca 0x8e00380010ffa 0xccc35080190d2d 0x434c869b0cde))))))))) (q (q (q (q (q (q (w 0xa2013c69f0d3a 0x1a44017861d00f2 0x1a7434f84c5004e 0x400380230d32) (w 0x15942cf804e8047 0x215c013c08f02ba 0x1b2436686a5087a 0x1ff433d86c70d8a)) (q (w 0x12fc030402f8002 0x2c36d86e30d52 0x20d445f852a8063 0x1a14174803d0fba) (w 0x143c097873300b6 0x744355861f00ba 0xd621e806d042a 0x104c20b80130f81))) (q (q (w 0x1d401a8093004e 0x12fc0e8800d02c2 0x2c3fe843d091e 0xe940978054806b) (w 0x15c04d80a50c5e 0x1acc04981d102ba 0x14c0008031006a 0x27c0b240318102)) (q (w 0x112405c807f00b6 0x574013805d00ae 0x1abc049805303a2 0x1b7c34386e50de2) (w 0x1c01780990062 0xbe00087fd0046 0x7fc00888b10469 0x1b4251861d0422)))) (q (q (q (w 0x175c2478041001a 0x23c34f88910b6e 0x10f434d866f0ffa 0x1a4400086990d3a) (w 0x1c01786950d42 0x1c4352402f8046 0xc6017802300a6 0xe8c25d822f00d5)) (q (w 0x1a5201ac001006e 0x8c01780350062 0x1acc00c86a68047 0x1d5402440198d56) (w 0x4c2e5402f80c6 0x6633980188027 0x74431780770c49 0x1b4401386a68063))) (q (q (w 0x24c01340358016 0x1ba421e84050d62 0x9400086f30dc2 0x8c003800b050e) (w 0x1b3c2058038806f 0x1fa201cc0010d52 0x107423c838906fe 0x78402d804d0d0a)) (q (w 0x8540ae800b03a2 0x3c202843d00da 0xf624781610012 0xb425580a904dd) (w 0x1c5c3bd873b0fba 0x3c2a1803d0a32 0x240b0843d080a 0x4c2984009891e))))) (q (q (q (q (w 0xccc2478009082e 0xa1c36c840503a2 0xa1c012803900f2 0x24c00c86a88013) (w 0x400383330012 0xdc0118287004a 0x102c21080728013 0x435480930d9e)) (q (w 0x2c3638026801f 0x208401040138126 0x2fc01881350022 0x10f4006802f0026) (w 0x1b6404984050002 0x94007807900de 0x1c01b8009050e 0x104436c40098046))) (q (q (w 0x12fc04c400d8dc6 0x4004800d0986 0x260118287004a 0x1e4354809300e5) (w 0x36262840b0842 0x3435380290029 0x940008033098a 0x1a4306400d850e)) (q (w 0x17c09781350c4a 0x3e36786c30d4e 0x4d429180c10c1d 0x1b14354805f0126) (w 0x1084205814d003e 0x940008099001e 0x1c004800d050e 0x194c35440098046)))) (q (q (q (w 0x232006c0010d9e 0xd402b8565088e 0x1a9c0298093011e 0x2c0e886d10db2) (w 0x6c359400b82ba 0x34203800b0ca6 0x240038461004a 0x2e0528016800f)) (q (w 0xac02b80930d4d 0x14c0e8815d0016 0x940068461004a 0x3dc004800708c2) (w 0x144003c00908c2 0x7ac0ae86e08013 0x2b438184e70e2e 0x24090800103a2))) (q (q (w 0x181a005c00900fa 0x2c003860901f6 0x3e00e86a48017 0x2b4007806504b5) (w 0x182c00086c503a2 0xb3c003800b0d6a 0x90c056813e8017 0x75a007c1d102ba)) (q (w 0x22c00786a903a2 0x2c0048001040a 0x3e45582288017 0x182430a860709f6) (w 0x180c000860f000e 0x2e00586130c22 0x1aa2008c0070075 0x2407d800100de)))))) (q (q (q (w 0x1a9442b800e8027 0x4c362867b0d8e 0x3e00880010012 0x1abc00380fb0d79) (w 0x12a007c00f0d92 0xf5c1bd82e90626 0x187a009c00107a2 0x4c08f88bb008e)) (q (w 0x25c20286910006 0x1c35186a9026a 0x3c008800b0002 0x1b6c08186988007) (w 0x10a008c001077a 0xc004801104ce 0xdd40104011801e 0x1f541bd83d107aa))) (q (w 0x44001800b026a 0x8a2001c009001e 0x1b7c372868701da 0x1abc01280930002) (w 0x600380030d7a 0x9400482670019 0x2800108c2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h44 h59 h92 h96 h122 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569906 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1507,(R u20 Z2651 20),(R Z3944 u90 90)⟩,⟨(R u65 Z443 65),Z1813,(R u57 Z2923 57),Z4089⟩,⟨Z746,Z2045,Z3508,Z746⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2386,Z3762,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1583 96),Z2764,Z3971⟩,⟨(R u12 Z516 12),(R u37 Z1876 37),(R Z3180 u58 58),Z4113⟩,⟨(R u12 Z790 12),(R u57 Z2076 57),Z3569,(R u12 Z790 12)⟩,⟨(R u21 Z1133 21),Z2413,Z3810,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1692 65) 101),Z2813,Z3997⟩,⟨(R (R u12 Z586 12) u28 28),(R u101 Z1935 101),Z3267,Z4132⟩,⟨(R u85 (R u65 Z862 65) 85),Z2214,Z3644,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u20 Z1201 20),(R Z2456 u44 44),Z3841,(R u20 Z1201 20)⟩⟩,⟨⟨Z293,Z1765,Z2859,(R (R Z4042 u90 90) u114 114)⟩,⟨(R Z670 u69 69),(R u101 Z1995 101),Z3341,(R Z4152 u126 126)⟩,⟨(R u27 Z954 27),Z2332,Z3712,(R u27 Z954 27)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2563 u58 58),Z3884,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1521 u32 32),Z2659,Z3951⟩,⟨Z469,Z1819,(R u57 Z2927 57),Z4096⟩,⟨Z754,Z2050,Z3514,Z754⟩,⟨(R u21 Z1081 21),Z2390,Z3774,(R u21 Z1081 21)⟩⟩,⟨⟨Z88,Z1599,Z2769,Z3975⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 Z1895 101),Z3211,(R Z4117 u106 106)⟩,⟨(R u96 Z806 96),(R (R Z2138 u44 44) u58 58),Z3575,(R u96 Z806 96)⟩,⟨(R u85 Z1156 85),Z2417,Z3825,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1724,Z2824,Z4003⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u101 Z1940 101),Z3318,Z4137⟩,⟨(R u20 Z896 20),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3654,(R u20 Z896 20)⟩,⟨(R u96 Z1222 96),(R Z2460 u44 44),Z3868,(R u96 Z1222 96)⟩⟩,⟨⟨Z344,Z1774,Z2868,(R Z4046 u90 90)⟩,⟨Z701,Z2011,Z3433,(R Z4158 u126 126)⟩,⟨(R u20 Z992 20),Z2342,Z3718,(R u20 Z992 20)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2615 u59 59),(R Z3901 u90 90),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1553,Z2700,Z3955⟩,⟨(R u12 Z474 12),Z1841,(R u57 Z3111 57),(R Z4103 u106 106)⟩,⟨Z772,Z2054,Z3522,Z772⟩,⟨(R u85 Z1104 85),Z2399,Z3780,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u92 Z1643 92) 96),Z2777,(R Z3983 u90 90)⟩,⟨(R u27 Z531 27),(R u37 Z1907 37),(R Z3236 u59 59),(R (R Z4122 u106 106) u126 126)⟩,⟨(R u96 Z817 96),(R (R Z2143 u44 44) u58 58),Z3598,(R u96 Z817 96)⟩,⟨(R u85 Z1168 85),Z2424,Z3829,(R u85 Z1168 85)⟩⟩,⟨⟨(R u20 Z160 20),Z1729,Z2838,(R Z4013 u126 126)⟩,⟨(R Z644 u5 5),(R u37 Z1960 37),Z3323,(R Z4142 u114 114)⟩,⟨Z903,(R u37 Z2291 37),Z3661,Z903⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2484 u108 108) u128 128),Z3876,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z403,Z1788,Z2881,Z4080⟩,⟨Z720,Z2022,Z3439,Z4164⟩,⟨(R (R u20 Z1014 20) u28 28),Z2348,Z3724,(R (R u20 Z1014 20) u28 28)⟩,⟨(R u21 Z1452 21),(R Z2620 u59 59),Z3908,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u27 Z1571 27),(R u37 (R u21 Z2720 21) 37),(R Z3964 u90 90)⟩,⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z1865 u108 108) u116 116),(R u57 Z3124 57),Z4107⟩,⟨(R u12 Z778 12),Z2060,Z3563,(R u12 Z778 12)⟩,⟨Z1128,Z2406,Z3787,Z1128⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1666 1) 37),(R (R Z2804 u114 114) u126 126),Z3993⟩,⟨(R (R Z559 u76 76) u91 91),(R u37 Z1915 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4126⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2193 u44 44) u59 59),Z3632,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,Z2428,Z3833,Z1182⟩⟩,⟨⟨(R Z270 u5 5),Z1737,Z2850,(R Z4038 u90 90)⟩,⟨(R Z665 u69 69),(R u101 Z1985 101),Z3331,(R Z4147 u114 114)⟩,⟨(R u20 Z943 20),(R u101 Z2317 101),Z3670,(R u20 Z943 20)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2490 57),Z3880,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1800,(R (R Z2906 u116 116) u128 128),Z4084⟩,⟨Z724,Z2029,Z3456,Z724⟩,⟨(R u85 Z1060 85),(R (R Z2376 u106 106) u126 126),Z3756,(R u85 Z1060 85)⟩,⟨(R u85 Z1481 85),(R (R Z2643 u113 113) u116 116),Z3914,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1518,Z2653,Z3947⟩,⟨Z459,Z1814,(R u57 Z2924 57),Z4090⟩,⟨Z747,Z2046,Z3509,Z747⟩,⟨Z1076,Z2387,Z3763,Z1076⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1587 96),Z2765,Z3972⟩,⟨(R u12 Z517 12),(R u37 Z1885 37),(R Z3181 u58 58),(R Z4114 u106 106)⟩,⟨(R u12 Z795 12),(R u57 Z2080 57),Z3570,(R u12 Z795 12)⟩,⟨(R u21 Z1140 21),Z2414,Z3816,(R u21 Z1140 21)⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),(R u101 (R u65 Z1698 65) 101),Z2814,Z3998⟩,⟨(R (R u12 Z587 12) u44 44),(R u101 Z1936 101),Z3272,(R Z4133 u114 114)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3645,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1206 u32 32),(R Z2457 u44 44),Z3854,(R Z1206 u32 32)⟩⟩,⟨⟨Z331,Z1770,Z2861,(R Z4043 u90 90)⟩,⟨Z671,(R u101 Z1996 101),Z3372,Z4153⟩,⟨(R u27 Z956 27),Z2335,Z3713,(R u27 Z956 27)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2565 u58 58),Z3885,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1524 u32 32),(R u20 Z2660 20),Z3952⟩,⟨(R u12 Z471 12),Z1822,(R u57 Z2928 57),(R Z4099 u126 126)⟩,⟨Z762,Z2051,Z3515,Z762⟩,⟨(R u21 Z1083 21),Z2391,Z3775,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u92 Z1633 92) 96),Z2770,Z3977⟩,⟨(R u12 Z521 12),(R u101 (R Z1904 u69 69) 101),(R Z3232 u59 59),(R Z4118 u106 106)⟩,⟨Z807,(R (R Z2140 u44 44) u58 58),Z3577,Z807⟩,⟨(R u85 Z1157 85),Z2418,Z3826,(R u85 Z1157 85)⟩⟩,⟨⟨(R u20 Z157 20),Z1726,Z2829,Z4004⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u101 Z1941 101),Z3319,(R Z4139 u126 126)⟩,⟨(R u20 Z897 20),Z2276,Z3656,(R u20 Z897 20)⟩,⟨(R u96 Z1223 96),(R Z2461 u44 44),Z3873,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z352 u69 69),Z1775,Z2874,(R (R Z4048 u90 90) u126 126)⟩,⟨Z716,Z2016,Z3434,(R Z4159 u126 126)⟩,⟨(R (R u20 Z1010 20) u28 28),Z2343,Z3719,(R (R u20 Z1010 20) u28 28)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2616 u59 59),Z3904,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1565 27),(R u37 (R u21 Z2710 21) 37),Z3957⟩,⟨(R u12 Z475 12),(R Z1842 u44 44),(R u57 Z3112 57),Z4104⟩,⟨Z774,Z2055,Z3524,Z774⟩,⟨(R u85 Z1106 85),Z2401,Z3783,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u92 Z1649 92) 96),Z2778,(R Z3984 u90 90)⟩,⟨(R u27 Z532 27),(R u37 Z1908 37),(R Z3237 u59 59),(R Z4123 u106 106)⟩,⟨Z818,Z2170,Z3602,Z818⟩,⟨(R u85 Z1170 85),Z2425,Z3830,(R u85 Z1170 85)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z1732,Z2839,(R Z4014 u126 126)⟩,⟨Z645,(R u37 Z1961 37),Z3325,(R Z4143 u114 114)⟩,⟨(R (R (R Z933 u84 84) u90 90) u114 114),(R u37 Z2296 37),Z3663,(R (R (R Z933 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z1242 57),(R Z2485 u128 128),Z3877,(R u57 Z1242 57)⟩⟩,⟨⟨Z404,Z1796,Z2882,(R Z4081 u106 106)⟩,⟨Z721,Z2023,Z3446,(R Z4167 u126 126)⟩,⟨(R (R u20 Z1015 20) u28 28),Z2351,Z3742,(R (R u20 Z1015 20) u28 28)⟩,⟨(R u21 Z1456 21),Z2639,Z3909,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u27 Z1572 27),(R u101 (R u85 Z2736 85) 101),Z3967⟩,⟨Z512,(R (R Z1868 u108 108) u116 116),Z3173,Z4108⟩,⟨(R u12 Z782 12),(R u57 Z2067 57),Z3564,(R u12 Z782 12)⟩,⟨Z1129,Z2409,Z3789,Z1129⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1672 1) 37),Z2806,Z3994⟩,⟨(R (R Z561 u76 76) u91 91),(R u101 Z1932 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4128⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2194 u44 44) u59 59),Z3635,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u20 Z1189 20),Z2432,Z3835,(R u20 Z1189 20)⟩⟩,⟨⟨Z284,Z1751,Z2855,(R (R Z4039 u90 90) u106 106)⟩,⟨(R Z666 u69 69),(R u101 Z1986 101),Z3333,Z4148⟩,⟨(R u27 (R u20 Z944 20) 27),(R (R Z2325 u105 105) u125 125),Z3707,(R u27 (R u20 Z944 20) 27)⟩,⟨Z1294,Z2511,Z3881,Z1294⟩⟩,⟨⟨(R u1 Z421 1),Z1801,(R (R Z2907 u116 116) u128 128),Z4085⟩,⟨Z734,Z2030,Z3465,Z734⟩,⟨(R u85 Z1062 85),Z2382,Z3758,(R u85 Z1062 85)⟩,⟨(R u85 Z1487 85),(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3916 u126 126),(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1519,(R u20 Z2654 20),Z3949⟩,⟨(R u12 Z462 12),Z1817,(R u57 Z2925 57),Z4092⟩,⟨Z751,Z2048,Z3510,Z751⟩,⟨(R u21 Z1078 21),Z2388,Z3764,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1588 96),Z2767,(R Z3973 u114 114)⟩,⟨(R u27 (R u12 Z518 12) 27),(R u37 (R Z1888 u5 5) 37),(R Z3183 u58 58),(R Z4115 u106 106)⟩,⟨(R Z801 u32 32),(R u57 Z2083 57),Z3572,(R Z801 u32 32)⟩,⟨(R u21 Z1142 21),Z2415,Z3820,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z150 12),Z1712,Z2815,(R Z4001 u114 114)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u101 Z1937 101),Z3278,Z4134⟩,⟨Z883,(R (R Z2218 u105 105) u108 108),Z3652,Z883⟩,⟨(R u96 Z1216 96),(R Z2458 u44 44),Z3861,(R u96 Z1216 96)⟩⟩,⟨⟨Z334,Z1771,Z2862,(R Z4044 u90 90)⟩,⟨Z694,(R u101 Z1998 101),Z3401,Z4154⟩,⟨(R (R Z983 u84 84) u91 91),Z2340,Z3715,(R (R Z983 u84 84) u91 91)⟩,⟨(R u27 Z1358 27),(R Z2567 u58 58),Z3886,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1529 96),(R u20 Z2663 20),(R Z3953 u114 114)⟩,⟨(R u12 Z472 12),(R Z1839 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4100 u126 126)⟩,⟨Z763,Z2052,Z3517,Z763⟩,⟨(R u21 Z1085 21),Z2392,Z3776,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u92 Z1637 92) 96),Z2771,(R Z3979 u126 126)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1905,(R Z3233 u59 59),(R Z4119 u106 106)⟩,⟨(R u96 Z811 96),(R (R Z2141 u44 44) u58 58),Z3578,(R u96 Z811 96)⟩,⟨(R u85 Z1159 85),Z2420,Z3827,(R u85 Z1159 85)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1727,Z2832,Z4008⟩,⟨Z618,Z1957,Z3321,Z4140⟩,⟨(R u20 Z898 20),(R u37 Z2278 37),Z3658,(R u20 Z898 20)⟩,⟨(R u96 Z1228 96),(R (R Z2482 u108 108) u128 128),Z3874,(R u96 Z1228 96)⟩⟩,⟨⟨Z360,Z1785,Z2875,(R Z4049 u90 90)⟩,⟨Z718,Z2017,Z3436,Z4160⟩,⟨(R (R u20 Z1011 20) u28 28),Z2345,Z3721,(R (R u20 Z1011 20) u28 28)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2618 u59 59),Z3906,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u27 Z1566 27),(R u37 (R u21 Z2716 21) 37),(R Z3959 u126 126)⟩,⟨Z478,(R Z1843 u44 44),(R u57 Z3117 57),Z4105⟩,⟨Z775,Z2056,Z3525,Z775⟩,⟨(R u85 Z1111 85),Z2402,Z3784,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u96 Z1656 96) u128 128),(R (R Z2800 u114 114) u126 126),Z3991⟩,⟨Z551,(R u37 Z1910 37),Z3257,Z4124⟩,⟨(R u96 Z819 96),Z2188,Z3610,(R u96 Z819 96)⟩,⟨(R u85 Z1171 85),Z2426,Z3831,(R u85 Z1171 85)⟩⟩,⟨⟨Z174,Z1734,Z2841,(R Z4036 u90 90)⟩,⟨Z647,(R u37 Z1969 37),Z3327,(R Z4144 u114 114)⟩,⟨Z936,(R u101 Z2304 101),Z3665,Z936⟩,⟨(R u57 Z1245 57),(R (R Z2486 u108 108) u128 128),Z3878,(R u57 Z1245 57)⟩⟩,⟨⟨Z405,Z1797,Z2884,(R Z4082 u106 106)⟩,⟨Z722,Z2025,Z3447,Z722⟩,⟨(R u21 Z1050 21),Z2359,Z3745,(R u21 Z1050 21)⟩,⟨(R u21 Z1467 21),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3910 u114 114),(R u21 Z1467 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1577 u32 32),(R u101 (R u85 Z2742 85) 101),Z3969⟩,⟨(R u12 Z513 12),(R (R Z1869 u108 108) u116 116),Z3178,Z4110⟩,⟨(R u12 Z784 12),(R u57 Z2070 57),Z3566,(R u12 Z784 12)⟩,⟨(R u21 Z1130 21),Z2411,Z3791,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1677 1) 37),Z2811,(R Z3995 u106 106)⟩,⟨(R (R Z563 u76 76) u91 91),(R u101 Z1933 101),(R (R Z3261 u125 125) u128 128),Z4129⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2195 u44 44) u59 59),Z3639,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u20 Z1194 20),Z2435,Z3837,(R u20 Z1194 20)⟩⟩,⟨⟨Z287,(R (R Z1762 u106 106) u114 114),Z2856,(R Z4040 u90 90)⟩,⟨(R Z668 u69 69),(R u101 Z1987 101),Z3337,Z4149⟩,⟨(R u27 (R u20 Z945 20) 27),Z2329,Z3708,(R u27 (R u20 Z945 20) 27)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2560,Z3882,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z429,Z1808,(R (R Z2910 u116 116) u128 128),(R Z4087 u114 114)⟩,⟨Z740,Z2031,Z3467,Z740⟩,⟨(R u85 Z1066 85),Z2383,Z3759,(R u85 Z1066 85)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3917,(R (R Z1496 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1520,(R u20 Z2657 20),(R Z3950 u106 106)⟩,⟨(R u12 Z463 12),Z1818,(R u57 Z2926 57),Z4095⟩,⟨Z753,Z2049,Z3512,Z753⟩,⟨(R u21 Z1080 21),Z2389,Z3773,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1589 96),Z2768,Z3974⟩,⟨(R u12 Z519 12),(R u101 Z1889 101),(R Z3184 u58 58),(R (R Z4116 u106 106) u114 114)⟩,⟨Z805,Z2135,Z3574,Z805⟩,⟨(R u21 Z1144 21),Z2416,Z3823,(R u21 Z1144 21)⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z1723,Z2823,(R Z4002 u114 114)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1939 101),Z3317,Z4135⟩,⟨(R u20 Z894 20),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3653,(R u20 Z894 20)⟩,⟨(R u96 Z1217 96),Z2459,Z3866,(R u96 Z1217 96)⟩⟩,⟨⟨Z335,Z1773,Z2863,(R Z4045 u90 90)⟩,⟨Z697,(R u101 Z2000 101),Z3432,Z4155⟩,⟨(R u20 Z990 20),Z2341,Z3716,(R u20 Z990 20)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2594,Z3896,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1540 96),(R u20 Z2666 20),Z3954⟩,⟨(R u12 Z473 12),(R Z1840 u44 44),(R u57 Z3106 57),Z4101⟩,⟨Z771,Z2053,Z3521,Z771⟩,⟨(R u21 Z1086 21),Z2394,Z3778,(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1638 92) 96),Z2776,Z3980⟩,⟨(R u27 Z528 27),(R u37 Z1906 37),(R Z3234 u59 59),(R Z4120 u106 106)⟩,⟨(R u96 Z813 96),(R Z2142 u58 58),Z3579,(R u96 Z813 96)⟩,⟨(R u85 Z1166 85),Z2421,Z3828,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1728,Z2837,Z4010⟩,⟨(R Z642 u5 5),(R u37 Z1959 37),Z3322,(R Z4141 u114 114)⟩,⟨(R u20 Z899 20),(R u37 Z2287 37),Z3660,(R u20 Z899 20)⟩,⟨(R Z1231 u84 84),(R Z2483 u108 108),Z3875,(R Z1231 u84 84)⟩⟩,⟨⟨Z401,Z1787,Z2880,Z4079⟩,⟨Z719,Z2019,Z3437,(R Z4163 u126 126)⟩,⟨(R (R u20 Z1013 20) u28 28),Z2346,Z3722,(R (R u20 Z1013 20) u28 28)⟩,⟨(R u21 Z1449 21),(R Z2619 u59 59),(R Z3907 u106 106),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨Z35,(R u27 Z1570 27),(R u37 (R u21 Z2719 21) 37),Z3960⟩,⟨Z479,(R Z1844 u44 44),(R u57 Z3118 57),(R Z4106 u114 114)⟩,⟨Z777,Z2057,Z3545,Z777⟩,⟨(R u85 Z1112 85),Z2404,Z3786,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1659,(R (R Z2801 u114 114) u126 126),Z3992⟩,⟨Z556,(R u37 Z1911 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4125 u114 114)⟩,⟨(R u96 Z823 96),(R (R Z2191 u44 44) u59 59),Z3620,(R u96 Z823 96)⟩,⟨Z1180,Z2427,Z3832,Z1180⟩⟩,⟨⟨Z180,Z1735,Z2849,(R Z4037 u90 90)⟩,⟨Z648,(R u37 Z1970 37),Z3328,(R (R Z4146 u114 114) u126 126)⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z2311 101),Z3668,(R u27 (R u20 Z941 20) 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2487 u108 108) u128 128),Z3879,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z406,Z1799,Z2885,Z4083⟩,⟨Z723,Z2028,Z3454,Z723⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2370,Z3752,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1475 85),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3911,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1582 96),Z2753,(R Z3970 u106 106)⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R Z1870 u108 108) u116 116),(R Z3179 u58 58),(R Z4112 u126 126)⟩,⟨(R u12 Z788 12),(R u57 Z2074 57),Z3568,(R u12 Z788 12)⟩,⟨(R u21 Z1131 21),Z2412,Z3792,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1678 1) 37),Z2812,(R Z3996 u106 106)⟩,⟨(R u12 Z566 12),(R u101 Z1934 101),Z3266,(R Z4131 u126 126)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2196 u59 59),Z3641,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u20 Z1195 20),Z2437,Z3840,(R u20 Z1195 20)⟩⟩,⟨⟨Z288,(R (R Z1763 u106 106) u114 114),Z2858,(R Z4041 u90 90)⟩,⟨(R Z669 u69 69),(R u101 Z1988 101),Z3339,Z4150⟩,⟨(R u20 Z946 20),Z2330,Z3710,(R u20 Z946 20)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2562 u58 58),Z3883,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z1811,(R (R Z2911 u116 116) u128 128),(R Z4088 u114 114)⟩,⟨Z743,Z2042,Z3470,Z743⟩,⟨(R u85 Z1068 85),Z2385,Z3760,(R u85 Z1068 85)⟩,⟨Z1500,Z2648,Z3940,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
