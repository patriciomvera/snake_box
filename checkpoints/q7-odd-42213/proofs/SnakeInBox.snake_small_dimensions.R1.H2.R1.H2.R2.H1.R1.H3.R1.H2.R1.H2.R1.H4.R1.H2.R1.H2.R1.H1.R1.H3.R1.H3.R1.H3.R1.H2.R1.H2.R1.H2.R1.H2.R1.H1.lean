import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3490145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766245) (lf 876640) (lf 11342766245) (lf 11342766245)) (lf 8486430125394151096454) (lf 909419)) (node (node (lf 918820095555379332) (lf 10939990040) (lf 918820095555379332) (lf 918820095555379332)) (lf 132504104607919) (lf 14027448519) (lf 2056439)) (node (node (lf 47832447000599) (lf 1335363) (lf 47832447000599) (lf 47832447000599)) (lf 16711688361) (lf 9076798002144061571270) (lf 8389615677)) (node (node (lf 18144022470681) (lf 15772074038) (lf 18144022470681) (lf 18144022470681)) (lf 12819325087) (lf 138553096503452) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 1925295) (lf 16107044971) (lf 1925295) (lf 1925295)) (lf 119311039013063) (lf 139104396091565)) (node (node (lf 7674638256168252850316) (lf 136349643374616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959873587) (lf 62128917192777) (lf 8389566549)) (node (node (lf 10330573015638421454868) (lf 1925283) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 16845856923) (lf 66526426882073) (lf 8389533793)) (node (node (lf 53328528744465) (lf 138551351017536) (lf 53328528744465) (lf 53328528744465)) (lf 1597507) (lf 1004422578034032798) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3162491) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 12175328519692063703106) (lf 132507191861423)) (node (node (lf 46732801122323) (lf 10469859356) (lf 46732801122323) (lf 46732801122323)) (lf 12685058213) (lf 14698586323) (lf 8121147479)) (node (node (lf 102815008792731) (lf 15302197348) (lf 102815008792731) (lf 102815008792731)) (lf 95509714830349899919622172) (lf 136903762043033) (lf 3326211)) (node (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (lf 55531042021381) (lf 130307497435301) (lf 3211591))) (node (node (node (lf 110511187370119) (lf 85771570872336) (lf 110511187370119) (lf 110511187370119)) (lf 11879702695) (lf 7315496973) (lf 974965)) (node (node (lf 117108257235077) (lf 125354929586206) (lf 117108257235077) (lf 117108257235077)) (lf 12282405033) (lf 14564368533) (lf 8121147497)) (node (node (lf 12684861595) (lf 126455917625396) (lf 12684861595) (lf 12684861595)) (lf 139100905906333) (lf 1794259) (lf 3490073)) (node (node (lf 125906229436549) (lf 126458065109076) (lf 125906229436549) (lf 125906229436549)) (lf 56630687899719) (lf 1108016365720846534) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 16912449632) (lf 97318121808009) (lf 97318121808009)) (lf 44535120453641) (lf 1958123)) (node (node (lf 96217938927759) (lf 105563317338136) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 16040714439) (lf 2056419)) (node (node (lf 118207768879251) (lf 14227767331) (lf 118207768879251) (lf 118207768879251)) (lf 1116998272919437464) (lf 9076798002144061472918) (lf 1139548161054703804)) (node (node (lf 18144022437905) (lf 12885450816) (lf 18144022437905) (lf 18144022437905)) (lf 7084410014100092207262) (lf 53332690001999) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 16912449643) (lf 1417261) (lf 1417261)) (lf 119311039013001) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 10940022812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 132505178595529) (lf 7852433461)) (node (node (lf 10805780631) (lf 16644333688) (lf 10805780631) (lf 10805780631)) (lf 35738222026781) (lf 66526426865737) (lf 8121098305)) (node (node (lf 88521357631633) (lf 14228676692) (lf 88521357631633) (lf 88521357631633)) (lf 811075) (lf 1859683) (lf 3178813))) (node (node (node (lf 13355786375) (lf 3309947) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 1925325) (lf 16040714415)) (node (node (lf 29138736029701) (lf 10603487262) (lf 29138736029701) (lf 29138736029701)) (lf 34638307680295) (lf 14698569875) (lf 7986667575)) (node (node (lf 102815008776339) (lf 16107503728) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 136903761928345) (lf 3547567)) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (lf 125907840344261) (lf 1099004218327990436) (lf 3375433))) (node (node (node (lf 110512261111941) (lf 98965710602256) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 1679557) (lf 974931)) (node (node (lf 6641530511650192507012) (lf 136350046027806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953510041) (lf 65427317907527) (lf 16712130777)) (node (node (lf 34636696870935) (lf 136351522422836) (lf 34636696870935) (lf 34636696870935)) (lf 1564735) (lf 14967070875) (lf 3391773)) (node (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 56630687883271) (lf 9076870067985174806694) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 483373) (lf 131956697071716) (lf 483373) (lf 483373)) (lf 57729796874249) (lf 68727060930661)) (node (node (lf 927837190414786694) (lf 116558433779736) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030800529) (lf 16040714383) (lf 1859763)) (node (node (lf 118208171532435) (lf 786467) (lf 118208171532435) (lf 118208171532435)) (lf 8254890043) (lf 48934106603593) (lf 137455464202430)) (node (node (lf 53328528793617) (lf 117660629778496) (lf 53328528793617) (lf 53328528793617)) (lf 4362592289) (lf 52232641437727) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 4094009381) (lf 138555109113976) (lf 4094009381) (lf 4094009381)) (lf 972888033719779464) (lf 1957999)) (node (node (lf 12013723795) (lf 105563585773596) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 132505178546321) (lf 16712114357)) (node (node (lf 1269787) (lf 12215189558) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 53332287234073) (lf 1729450434148171840)) (node (node (lf 106113677893785) (lf 1597536) (lf 106113677893785) (lf 106113677893785)) (lf 1859779) (lf 1876069) (lf 3277119))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (lf 3288719375) (lf 1794243) (lf 132507192107217)) (node (node (lf 46732801187861) (lf 100066161770526) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503578646) (lf 12544308436063486623812) (lf 16712130743)) (node (node (lf 981886983818403986) (lf 105565196386356) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138589) (lf 1117012018962432152) (lf 3244301)) (node (node (lf 55528894275589) (lf 125357748158536) (lf 55528894275589) (lf 55528894275589)) (lf 125907571875973) (lf 57731273252903) (lf 3162443))) (node (node (node (lf 7379454317793297612932) (lf 9664462864) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1450033) (lf 1679501) (lf 811059)) (node (node (lf 17044108140563) (lf 12080021539) (lf 17044108140563) (lf 17044108140563)) (lf 16711606425) (lf 103367511432038939215151126) (lf 13946297033705294348346)) (node (node (lf 86441664369572614550798358) (lf 13087719478) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148511) (lf 14698586269) (lf 3490079)) (node (node (lf 127005338443943) (lf 126458199326806) (lf 127005338443943) (lf 127005338443943)) (lf 127007486189767) (lf 66528037642343) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3506535) (lf 872488965) (lf 872488965)) (node (lf 1417379) (lf 15772467302) (lf 1417379) (lf 1417379)) (lf 99135754527527676485877768) (lf 139104396091621)) (node (node (lf 44531361882121) (lf 126454038577176) (lf 44531361882121) (lf 44531361882121)) (lf 1466419) (lf 62128917192783) (lf 8121131109)) (node (node (lf 1253401) (lf 15435874339) (lf 1253401) (lf 1253401)) (lf 12685107379) (lf 66526963769431) (lf 1126035162746568894)) (node (node (lf 53328528777241) (lf 12885778496) (lf 53328528777241) (lf 53328528777241)) (lf 12953575601) (lf 14967038159) (lf 3473717))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 745549) (lf 132507192058063)) (node (node (lf 15944596496403) (lf 117658213859356) (lf 15944596496403) (lf 15944596496403)) (lf 11363716799950764785684) (lf 5704933395) (lf 16443547861)) (node (node (lf 10404369013426501156891) (lf 13423149128) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661785629) (lf 136903762043093) (lf 3227907)) (node (node (lf 864779649611399312) (lf 15436636262) (lf 864779649611399312) (lf 864779649611399312)) (lf 55531042054213) (lf 107598678058756990325784612) (lf 3522881))) (node (node (node (lf 40133852209157) (lf 3178881) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 5436448837) (lf 132507124990128)) (node (node (lf 117108525670547) (lf 109961766567966) (lf 117108525670547) (lf 117108525670547)) (lf 12819292327) (lf 12544308434414017740820) (lf 16577781975)) (node (node (lf 10478020867438799962132) (lf 116560312827956) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139101174472861) (lf 6376087579) (lf 3375385)) (node (node (lf 125905692598437) (lf 138551887888456) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172895966150788) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 9887797121270329483268) (lf 138548129792016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11216124826914795126800) (lf 7449747535) (lf 2056437)) (node (node (lf 30238650343447) (lf 12885426211) (lf 30238650343447) (lf 30238650343447)) (lf 12148088985) (lf 122610110881991) (lf 2056411)) (node (node (lf 8191075032088930599054) (lf 12214599734) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953575607) (lf 16980287645) (lf 3309861)) (node (node (lf 6715398561535624495238) (lf 136353804124246) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007083520135) (lf 62129454227529) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 1925216) (lf 11879653543) (lf 11879653543)) (lf 8486466154191170060422) (lf 876643)) (node (node (lf 17043571204103) (lf 11275534360) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766697) (lf 14966989007) (lf 2023651)) (node (node (lf 47832446984211) (lf 1597603) (lf 47832446984211) (lf 47832446984211)) (lf 16711688345) (lf 8191327264458147414166) (lf 14020088513050675347516)) (node (node (lf 18144022470673) (lf 131953610063926) (lf 18144022470673) (lf 18144022470673)) (lf 12819292335) (lf 138552693850268) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 1532067) (lf 16108052592) (lf 1532067) (lf 1532067)) (lf 114912455614601) (lf 132507057627309)) (node (node (lf 7674638256168252850312) (lf 138548666662936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691405331) (lf 53331750363153) (lf 8389566517)) (node (node (lf 10330573011789929414664) (lf 16107044899) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9224227824150620029082) (lf 53332287332425) (lf 8389533761)) (node (node (lf 53330676293657) (lf 13422362691) (lf 53330676293657) (lf 53330676293657)) (lf 565315) (lf 6510338081) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 1695949) (lf 16040911055)) (node (node (lf 15944596496389) (lf 131951865233436) (lf 15944596496389) (lf 15944596496389)) (lf 12148056213) (lf 14295916691) (lf 8121147447)) (node (node (lf 120407194837147) (lf 15436415078) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 136903762026697) (lf 3350935)) (node (node (lf 811043) (lf 16643981379) (lf 811043) (lf 811043)) (lf 97926090784102505085681668) (lf 1099008066820260036) (lf 3227975))) (node (node (node (lf 110512261111943) (lf 86871082516496) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 14027432133) (lf 958563)) (node (node (lf 117110136316053) (lf 126454441230366) (lf 117110136316053) (lf 117110136316053)) (lf 12282405017) (lf 9002984002601856041108) (lf 8121131113)) (node (node (lf 6936696433977169445004) (lf 12080472116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7084401006900703232156) (lf 2056411) (lf 3522841)) (node (node (lf 6641602578041397330052) (lf 14227955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47833655336967) (lf 1108016365720846502) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 126459138850916) (lf 11342749833) (lf 11342749833)) (lf 57729259986953) (lf 1925347)) (node (node (lf 113810124972175) (lf 10201096216) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607917) (lf 13893165199) (lf 2056403)) (node (node (lf 118208171548823) (lf 14228414548) (lf 118208171548823) (lf 118208171548823)) (lf 1116992775226982552) (lf 9076798001593970114710) (lf 16577847519)) (node (node (lf 35736342749209) (lf 13087801408) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 53332690001951) (lf 3440943))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 3288703013) (lf 16913358972) (lf 3288703013) (lf 3288703013)) (lf 972891882211819716) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 11275567132) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 132505178595473) (lf 16980582645)) (node (node (lf 14563877015) (lf 16912449571) (lf 14563877015) (lf 14563877015)) (lf 33539064504349) (lf 48933972287513) (lf 8120967233)) (node (node (lf 106113677910173) (lf 14362001475) (lf 106113677910173) (lf 106113677910173)) (lf 1614019) (lf 6913040483) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3342715) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 1695939) (lf 8855513644349823500462)) (node (node (lf 46730922074117) (lf 10940039198) (lf 46730922074117) (lf 46730922074117)) (lf 34638307581975) (lf 8043744303020015894674) (lf 2040055)) (node (node (lf 120409073868947) (lf 16644374648) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 1117012018962530504) (lf 3383707)) (node (node (lf 1859747) (lf 116561655005256) (lf 1859747) (lf 1859747)) (lf 112713432342661) (lf 9003074083391570215076) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 100065222246416) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 15906480325) (lf 974899)) (node (node (lf 7822230220957885309074) (lf 138549069316126) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16711688375) (lf 52232641372183) (lf 136905708437720)) (node (node (lf 52228882915351) (lf 138550545711156) (lf 52228882915351) (lf 52228882915351)) (lf 35738356244535) (lf 14698569883) (lf 3440925)) (node (node (lf 56628540137479) (lf 138552693194836) (lf 56628540137479) (lf 56628540137479)) (lf 98531217785703672605851654) (lf 62129454243941) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 483375) (lf 136354743648356) (lf 483375) (lf 483375)) (lf 99135754527527676485877828) (lf 68726792429645)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 8781650092566125265038) (lf 9224480056518695862450)) (node (node (lf 118208171532423) (lf 1335392) (lf 118208171532423) (lf 118208171532423)) (lf 4228341787) (lf 66526426882133) (lf 137455464071358)) (node (node (lf 53330676293663) (lf 12885688384) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 12913153249393756454942) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 972891882211819656) (lf 62129856897071)) (node (node (lf 14161240211) (lf 10469531676) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 941365585509941392) (lf 16980549861)) (node (node (lf 17044376608787) (lf 12886278208) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311925) (lf 66526963769369) (lf 3162371)) (node (node (lf 106113677893777) (lf 15301640259) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 57731139018789) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 1925339) (lf 132507192107185)) (node (node (lf 46732801122309) (lf 105563719991326) (lf 46732801122309) (lf 46732801122309)) (lf 11437512780695877238806) (lf 12544182333624451366932) (lf 2023655)) (node (node (lf 981886983952621714) (lf 12080144436) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472885) (lf 1117012018828214424) (lf 3326221)) (node (node (lf 10773132750418740527108) (lf 126457259802696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 125908377247941) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 15944059559941) (lf 125353990062096) (lf 15944059559941) (lf 15944059559941)) (lf 35737416622097) (lf 15906480269) (lf 679987)) (node (node (lf 30238247673875) (lf 12080930868) (lf 30238247673875) (lf 30238247673875)) (lf 12953493673) (lf 103367511405016791359471638) (lf 2072827)) (node (node (lf 86441664369572614550765582) (lf 109963377180726) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 34638307647519) (lf 16980336797) (lf 3522847)) (node (node (lf 127005875314855) (lf 14362173526) (lf 127005875314855) (lf 127005875314855)) (lf 113812943986823) (lf 62129454243913) (lf 3539287)))) (node (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (node (lf 1532077) (lf 131956831289446) (lf 1532077) (lf 1532077)) (lf 99135754527527676485861384) (lf 132507057823949)) (node (node (lf 82209907429036952849072136) (lf 10201423896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3691421747) (lf 53331750412305) (lf 8121131093)) (node (node (lf 18143619768329) (lf 15436374118) (lf 18143619768329) (lf 18143619768329)) (lf 12685107355) (lf 53332287348761) (lf 8389599345)) (node (node (lf 53328528777233) (lf 15772155968) (lf 53328528777233) (lf 53328528777233)) (lf 12953575585) (lf 122609976598687) (lf 3506485))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 745551) (lf 132507192058031)) (node (node (lf 29138736029715) (lf 10469769244) (lf 29138736029715) (lf 29138736029715)) (lf 11363716796102272647188) (lf 6107619411) (lf 16443547829)) (node (node (lf 10404369013426366930962) (lf 14228455508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810925) (lf 119311441764505) (lf 3252619)) (node (node (lf 1335331) (lf 876611) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 130307497681093) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 3211649) (lf 40133852274697) (lf 40133852274697)) (lf 4228243471) (lf 5436448781) (lf 1085498367919390896)) (node (node (lf 117110136283283) (lf 116558836432926) (lf 117110136283283) (lf 117110136283283)) (lf 12819292311) (lf 12544308436063486509076) (lf 16577781943)) (node (node (lf 10478020865789331144716) (lf 117659824472116) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 103915996946589) (lf 6107586587) (lf 3408153)) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 1630279) (lf 108203214782563297027211302) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 6375989319) (lf 2007267)) (node (node (lf 47830836387863) (lf 12886237248) (lf 47830836387863) (lf 47830836387863)) (lf 16711590057) (lf 135804653084887) (lf 2056379)) (node (node (lf 8191210140627843104918) (lf 125356540198966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575599) (lf 16980222109) (lf 3211559)) (node (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023109831) (lf 66527500738633) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 16107044960) (lf 11342766217) (lf 11342766217)) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 25840603766799) (lf 98966247473176) (lf 25840603766799) (lf 25840603766799)) (lf 97318390276241) (lf 16040730831) (lf 2023635)) (node (node (lf 47832447049751) (lf 13422362659) (lf 47832447049751) (lf 47832447049751)) (lf 16711491737) (lf 9076798002144061571222) (lf 16980549869)) (node (node (lf 35736342749213) (lf 136351656640566) (lf 35736342749213) (lf 35736342749213)) (lf 12819292319) (lf 1826911) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 1925307) (lf 16643981419) (lf 1925307) (lf 1925307)) (lf 119311039013061) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 62128917192721) (lf 7852564565)) (node (node (lf 10330573015638421454856) (lf 16107462768) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1548349) (lf 66526963769429) (lf 8389402689)) (node (node (lf 53330676293649) (lf 13423370312) (lf 53330676293649) (lf 53330676293649)) (lf 581699) (lf 6510288929) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 1679555) (lf 16040911023)) (node (node (lf 29139004497941) (lf 136349911810076) (lf 29139004497941) (lf 29139004497941)) (lf 9002857884217955877012) (lf 14698602707) (lf 7986798679)) (node (node (lf 102814874558611) (lf 1376363) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 119311307448473) (lf 3416479)) (node (node (lf 1351843) (lf 16644595832) (lf 1351843) (lf 1351843)) (lf 97926681079912863791333380) (lf 1099008066820260004) (lf 3293511))) (node (node (node (lf 92919001325701) (lf 9663963152) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 1712333) (lf 958547)) (node (node (lf 117110136348821) (lf 10604077086) (lf 117110136348821) (lf 117110136348821)) (lf 16711606453) (lf 1761367) (lf 8121032793)) (node (node (lf 1302559) (lf 15772057652) (lf 1302559) (lf 1302559)) (lf 9298023808194401697948) (lf 1794203) (lf 3244315)) (node (node (lf 8412490009117514285188) (lf 15772319828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56629748359175) (lf 1108012517094375590) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (node (lf 11879653513) (lf 15301697636) (lf 11879653513) (lf 11879653513)) (lf 44535120437257) (lf 2056427)) (node (node (lf 113811198713999) (lf 13087473688) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 16040845519) (lf 2056371)) (node (node (lf 118207768879239) (lf 14362001443) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 1777753) (lf 16040845503)) (node (node (lf 53328528793625) (lf 109964048269376) (lf 53328528793625) (lf 53328528793625)) (lf 35738356260897) (lf 53332689936415) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 3288702989) (lf 136355548954736) (lf 3288702989) (lf 3288702989)) (lf 7969930299079227113608) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 98966515908636) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 132505178579145) (lf 16712114405)) (node (node (lf 14563942553) (lf 16912769148) (lf 14563942553) (lf 14563942553)) (lf 68723570860085) (lf 66526426865689) (lf 7584096321)) (node (node (lf 106113677910169) (lf 14362894422) (lf 106113677910169) (lf 106113677910169)) (lf 1630403) (lf 15504023779) (lf 3326269))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 1794255) (lf 1974385)) (node (node (lf 46732801155093) (lf 11275583518) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579116744491030) (lf 1744981) (lf 16712130791)) (node (node (lf 981871590655615122) (lf 16912810108) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 977398781112287384) (lf 3178761)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 125908377215173) (lf 1099008066820014244) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (lf 16040452239) (lf 13758931085) (lf 1007699)) (node (node (lf 7822230220957885309060) (lf 1376291) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12282306713) (lf 103367511432038939215151174) (lf 2056315)) (node (node (lf 52231030431767) (lf 105565330604086) (lf 52231030431767) (lf 52231030431767)) (lf 35738356211759) (lf 16846119067) (lf 3490077)) (node (node (lf 10847144907794593103878) (lf 14362083414) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 98531217821735768159698950) (lf 66527500755045) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736881380318609442) (lf 138553766936676) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 99135164195684672269221896) (lf 68726792429613)) (node (node (lf 44531361898505) (lf 10201333784) (lf 44531361898505) (lf 44531361898505)) (lf 7084346957107568115856) (lf 1712209) (lf 2007157)) (node (node (lf 6715326495144419672198) (lf 15301640227) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8254873627) (lf 48934106603545) (lf 137454927200446)) (node (node (lf 18143888220177) (lf 125357211287616) (lf 18143888220177) (lf 18143888220177)) (lf 12953575613) (lf 14967070935) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 972891882211803272) (lf 13503521126143666798638)) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464594523139899412) (lf 5839167571) (lf 16980549845)) (node (node (lf 32437673631771) (lf 1376323) (lf 32437673631771) (lf 32437673631771)) (lf 35738221912093) (lf 66526426767385) (lf 3187075)) (node (node (lf 864779649745649816) (lf 15302418532) (lf 864779649745649816) (lf 864779649745649816)) (lf 46734412161093) (lf 107598678076773038304280644) (lf 3375425))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 1053962173398220994) (lf 132507191877809)) (node (node (lf 86321931657363) (lf 10603749406) (lf 86321931657363) (lf 86321931657363)) (lf 11437512784544503480342) (lf 12544308436063486623764) (lf 2023639)) (node (node (lf 1286173) (lf 13087703092) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 1794139) (lf 3457297)) (node (node (lf 10773348923200854310916) (lf 131954818023496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125908377182341) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 126453501706256) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446959) (lf 1695823) (lf 111830139851395718072385586)) (node (node (lf 47830433718291) (lf 12214255651) (lf 47830433718291) (lf 47830433718291)) (lf 12953493657) (lf 103367511432038939215052822) (lf 16980599003)) (node (node (lf 122606218076311) (lf 116560447045686) (lf 122606218076311) (lf 122606218076311)) (lf 11732417495893935505438) (lf 16980287693) (lf 3178789)) (node (node (lf 127004935774343) (lf 15772336214) (lf 127004935774343) (lf 127004935774343)) (lf 127008023060679) (lf 66527500755017) (lf 3211615)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 1925293) (lf 136354877866086) (lf 1925293) (lf 1925293)) (lf 114912455614661) (lf 132507057823917)) (node (node (lf 6493974569610265067656) (lf 15771828248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 62128917192781) (lf 8121131061)) (node (node (lf 10330320810210796666888) (lf 1925155) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325107) (lf 66526426882121) (lf 8389599329)) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (lf 12953559217) (lf 14967038111) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 745539) (lf 16175194319)) (node (node (lf 46730922074131) (lf 125354795368476) (lf 46730922074131) (lf 46730922074131)) (lf 93091568025196665124454420) (lf 5839151123) (lf 16443416757)) (node (node (lf 10404369013426501148690) (lf 14362673238) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570810909) (lf 136903762043081) (lf 3260675)) (node (node (lf 303139) (lf 1925187) (lf 303139) (lf 303139)) (lf 55531042086981) (lf 130307497681061) (lf 3178821))) (node (node (node (lf 9740205138888510980100) (lf 3342721) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449600047) (lf 7315497029) (lf 132507124760752)) (node (node (lf 86321931657349) (lf 117658348077086) (lf 86321931657349) (lf 86321931657349)) (lf 9076653868811560468630) (lf 14564368595) (lf 16577650871)) (node (node (lf 10478020867438799912972) (lf 12080382004) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 139100905971885) (lf 8255135771) (lf 3424537)) (node (node (lf 125905424130181) (lf 14227865684) (lf 125905424130181) (lf 125905424130181)) (lf 47834058006599) (lf 127008828350631) (lf 3342673))) (node (node (node (lf 112710479126669) (lf 86871619387416) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 7449731143) (lf 2007251)) (node (node (lf 30238247673863) (lf 548899) (lf 30238247673863) (lf 30238247673863)) (lf 16711590041) (lf 122610110881943) (lf 2072701)) (node (node (lf 8191210140627843104910) (lf 126456051843126) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953575583) (lf 119860996178076) (lf 3309863)) (node (node (lf 8486322024707295297670) (lf 15301640288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023044231) (lf 66528037642313) (lf 3408225))))) (node (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 16643981408) (lf 11879653541) (lf 11879653541)) (lf 1646665) (lf 1941739)) (node (node (lf 87420906365063) (lf 100065759117336) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833321) (lf 14966972615) (lf 2023603)) (node (node (lf 47832446984199) (lf 13423108168) (lf 47832446984199) (lf 47832446984199)) (lf 864791196094234776) (lf 9076770979996205891734) (lf 16980484285)) (node (node (lf 53328528793629) (lf 138550679928886) (lf 53328528793629) (lf 53328528793629)) (lf 12819226783) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064430754) (lf 16644923512) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 114912455598217) (lf 139104127590573)) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 101553901283135817486237712) (lf 7852564533)) (node (node (lf 10330573015638421438472) (lf 16643981347) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 35738222026805) (lf 53332287332377) (lf 8121098337)) (node (node (lf 88521357631641) (lf 14227767363) (lf 88521357631641) (lf 88521357631641)) (lf 680003) (lf 12986944728738332016672) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3277179) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 1794253) (lf 131407143362735)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 14430134419) (lf 7986798647)) (node (node (lf 120409073885339) (lf 1925288) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 136903762026649) (lf 3514795)) (node (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (lf 117111747322053) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 11275468816) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 15906513101) (lf 958515)) (node (node (lf 117110136283269) (lf 131951999451166) (lf 117110136283269) (lf 117110136283269)) (lf 12953510057) (lf 52232641470487) (lf 13872496543863466164312)) (node (node (lf 52231030448159) (lf 131953475846196) (lf 52231030448159) (lf 52231030448159)) (lf 9298023808193998979228) (lf 14967070931) (lf 3277083)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 56630687948871) (lf 1108016365720617126) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 15772450916) (lf 792726454291169416) (lf 792726454291169416)) (lf 57729259970569) (lf 1941613)) (node (node (lf 113811198828687) (lf 109961363914776) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607913) (lf 14966972559) (lf 1859795)) (node (node (lf 118209782161559) (lf 14362632278) (lf 118209782161559) (lf 118209782161559)) (lf 4228358203) (lf 53332287348821) (lf 137455464202462)) (node (node (lf 35736342749201) (lf 116561118134336) (lf 35736342749201) (lf 35736342749201)) (lf 4362592317) (lf 52232909938719) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 936859236700815496) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 132505178579089) (lf 16712114389)) (node (node (lf 7969714099905612644488) (lf 12080971828) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221977645) (lf 66526963769417) (lf 1729450434685173824)) (node (node (lf 106113677910161) (lf 786499) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 8634112179769926238370) (lf 3162431))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 1925327) (lf 111225344864161882050265136)) (node (node (lf 29139004465157) (lf 98966650126366) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544503578662) (lf 48933972254741) (lf 16712130775)) (node (node (lf 981886983952629915) (lf 100067638165556) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138605) (lf 1117012018962530456) (lf 3178765)) (node (node (lf 55528894341157) (lf 13422559304) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853765) (lf 1892455) (lf 3490121))) (node (node (node (lf 6198790635083801870468) (lf 9664225296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715618958) (lf 1941709) (lf 811091)) (node (node (lf 1237015) (lf 1376419) (lf 1237015) (lf 1237015)) (lf 16711606441) (lf 103366625961301253300994070) (lf 8255135803)) (node (node (lf 52231030431759) (lf 12214362166) (lf 52231030431759) (lf 52231030431759)) (lf 35738356211743) (lf 16980336853) (lf 3522845)) (node (node (lf 96218610196615) (lf 125358687682646) (lf 96218610196615) (lf 96218610196615)) (lf 118211393167559) (lf 57731273498697) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 1433773) (lf 15435915366) (lf 1433773) (lf 1433773)) (lf 99135754527523827993837576) (lf 110016824881924623630434348)) (node (node (lf 26939175837705) (lf 125354526933016) (lf 26939175837705) (lf 26939175837705)) (lf 8855234388183685070992) (lf 53331750412361) (lf 8389599349)) (node (node (lf 7895918115861830975622) (lf 15302156388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819341499) (lf 53332287348809) (lf 135255903944894)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421857) (lf 14967070879) (lf 3424565))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (lf 7315234829) (lf 647245) (lf 16175194343)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (lf 11363716799950764785700) (lf 6107603027) (lf 16980549813)) (node (node (lf 50029859676187) (lf 1597608) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311901) (lf 119311441764553) (lf 3195139)) (node (node (lf 864779649745617040) (lf 15435874371) (lf 864779649745617040) (lf 864779649745617040)) (lf 55530505183301) (lf 107598678076773038304280612) (lf 3408193))) (node (node (node (lf 40133852209159) (lf 3383707) (lf 40133852209159) (lf 40133852209159)) (lf 3154436111) (lf 1679437) (lf 132507124990160)) (node (node (lf 117108257235091) (lf 13087522846) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730988573316399126) (lf 102762974708232082422267924) (lf 2023607)) (node (node (lf 85835946946058649289785356) (lf 109963242962996) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472877) (lf 8255168603) (lf 3522835)) (node (node (lf 95119098552453) (lf 136352864600136) (lf 95119098552453) (lf 95119098552453)) (lf 7822338331541218279556) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 42333143965709) (lf 136349106503696) (lf 42333143965709) (lf 42333143965709)) (lf 11216124835161333678124) (lf 5436465223) (lf 2023669)) (node (node (lf 17044108140551) (lf 12215148598) (lf 17044108140551) (lf 17044108140551)) (lf 16711688373) (lf 103367511432038389123694614) (lf 16980598971)) (node (node (lf 7010483411371519295630) (lf 117659958689846) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12953575611) (lf 14295867549) (lf 3195173)) (node (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (lf 118210990497927) (lf 66528037642341) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 1532079) (lf 138553901154406) (lf 1532079) (lf 1532079)) (lf 110514274869385) (lf 139104396091597)) (node (node (lf 7674638247921714299016) (lf 131951596797976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 53331750395921) (lf 8389566565)) (node (node (lf 84628054144109948558278664) (lf 1335403) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819325083) (lf 48934106505241) (lf 8389599297)) (node (node (lf 35736342700049) (lf 136352327729216) (lf 35736342700049) (lf 35736342700049)) (lf 869299194305052832) (lf 14966972575) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 876635) (lf 16175194287)) (node (node (lf 29139004465171) (lf 126454307012636) (lf 29139004465171) (lf 29139004465171)) (lf 11363716799950764670996) (lf 14430150867) (lf 8121147495)) (node (node (lf 87421711769747) (lf 1376352) (lf 87421711769747) (lf 87421711769747)) (lf 95507501207548606221221916) (lf 119311441666201) (lf 3293443)) (node (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (lf 46734412128261) (lf 134706081079493) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 83572547584016) (lf 92918464454791) (lf 92918464454791)) (lf 91277957943850287122137102) (lf 5167947789) (lf 132506990543024)) (node (node (lf 117108525703317) (lf 10603986974) (lf 117108525703317) (lf 117108525703317)) (lf 12953510069) (lf 14564368581) (lf 2039929)) (node (node (lf 10537361549) (lf 125356405981236) (lf 10537361549) (lf 10537361549)) (lf 139100905971869) (lf 1827035) (lf 3473689)) (node (node (lf 125905692565637) (lf 125358553464916) (lf 125905692565637) (lf 125905692565637)) (lf 56630151028807) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 112711552835717) (lf 10200834072) (lf 112711552835717) (lf 112711552835717)) (lf 106114751783057) (lf 7449862223) (lf 2007219)) (node (node (lf 47830433718279) (lf 1597475) (lf 47830433718279) (lf 47830433718279)) (lf 12953395353) (lf 122609976533143) (lf 8389615725)) (node (node (lf 1318945) (lf 12214689846) (lf 1318945) (lf 1318945)) (lf 12819325111) (lf 138553096568988) (lf 3162411)) (node (node (lf 97318121824421) (lf 15435874400) (lf 97318121824421) (lf 97318121824421)) (lf 7896134315035445444742) (lf 893035) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x272a378c6050de1 0x13b2519c52f0a4a 0x13b251ac3e10a2e 0x260a51bc3e70b12) (w 0x277251cc97d0be2 0x27b251dc9db0a32 0x28ee51d85250a26 0x1ffa51ec5791189)) (q (w 0x13c23aec75d1072 0x9040b147ff896a 0xdec1134241847e 0x21444044a3f86ee) (w 0x13d433484ee9483 0x1d643a587eb09df 0x146c521c12509eb 0x146c2774a458b16))) (q (q (w 0x33415c4a478b16 0x1402524c29b0d52 0x1faa525c6d50b32 0x1f263e48a4d90ae) (w 0x1d64527c8570f3d 0xa6c09082d114a3 0x213a52ac0cd14a7 0x19ec2e6484f90a2)) (q (w 0x1dd40ea45c78b8e 0x173600087330e6a 0x1dd608085150241 0x295e342868b0e1d) (w 0x13c452cca4d0eb1 0x19ac33984f094b7 0x297e14d82d094bb 0x144426a4a61820a)))) (q (q (q (w 0x1b542824a63896a 0xb12533c10b14cb 0x4142794a698416 0x12d4364851114d7) (w 0x140c342850894db 0x39c1e784e28a07 0x29c606282b894df 0x29ce33986650662)) (q (w 0x7f2523c0fb148d 0x24ca53ac26705b2 0x257a53bc99f060a 0x29e64b3896b0c32) (w 0x279c4f5861913bd 0x1ac435b8a3094f7 0xbe417a893294fb 0x2a062d585d494ff))) (q (q (w 0x25a44ab854312b1 0x26342a1898e9507 0x15244e54a85933e 0x15144f44a878a8e) (w 0x2242543ca8713ae 0x2a1c450888f0a86 0x1da64288768950f 0x2a264b48305125d)) (q (w 0x2a2e3f588570fbd 0x2a363cb88390ed5 0x29da547c8510f6d 0x18fc1374a918606) (w 0x2a5617f894a9527 0x5da53bca771522 0x2a2c26b4a9186fa 0x1a6c28984ed152f))))) (q (q (q (q (w 0x20b433a4a99896a 0x1aac375482d8e96 0x2a7635786ea9537 0x2a7e17c82fd1295) (w 0x2a864e7854513b9 0x281c551c6cd0dd5 0x20e43cb4aa593fe 0x273c29f89ec8f2f)) (q (w 0x2aa61be8712954f 0x2aae40b882b0fdd 0xb3c556ca4f0f25 0xde431b8710955f) (w 0x16e2558c6db0de6 0x21443f04ab38cde 0x170a55bc7fd156b 0x15144c74ab98c32))) (q (q (w 0xbb44b64abb931a 0xbfc4984abd9266 0x2b0655e8abf85d2 0x221c44182e71111) (w 0x2a3415e4ac39582 0xfd42f242bd82ba 0x20064018800951b 0x2a3e1c98a8f0f29)) (q (w 0xc562ae83150279 0x15763a287950575 0x2282562c3f50a0d 0x29dc44188890602) (w 0x1dac41c87e2958f 0x2b260ae84d90fc7 0x169a548c1ad1521 0x149426d8ab7956e)))) (q (q (q (w 0xbcc4444acb8d36 0x2a22566ca7f1106 0x1bcc3844a89953e 0x16741fb8508959f) (w 0x15144ba45098daa 0x1b0454c4ad192e6 0x2b4e2f689fc9533 0x1ed256ac1b11149)) (q (w 0x15642d34ad7949e 0xa0e14182268ab3 0x22c456cc2ff1155 0x2b7617f88cc95b7) (w 0x2b7e48589e5147d 0x95e12d8257059d 0xad212dc29b0575 0x25aa15ac2bf0cce))) (q (q (w 0x1c2215fc6b10d56 0x1db2346c67f0d1a 0xbfc497476d8e8e 0x1f62570ca7f12a2) (w 0x85422087870fee 0x2b9631f822695c7 0xd1c1ab8ae78c12 0x2bae3848ae98cb2)) (q (w 0x1962576c3f70029 0x136a577c6190c7e 0x1e22269c4d30cca 0x96a26dc2150e86) (w 0x214441b4789955e 0x1b0c3c44aaf8f2a 0x167453347898536 0x10c4231843294cf)))))) (q (q (q (q (q (w 0x2bce428879495e3 0x271649489c50029 0x2bd617683051309 0x1f9c57bc8030f35) (w 0x135c57dc2bb15f3 0x2bfe354829b15fb 0x2c06405882b0fc9 0x2a6a1bfc37f044d)) (q (w 0x1c944518a9b8d96 0x1f9a581c8a1158e 0x1aa457e4b059006 0x2bb61d68aec95fb) (w 0x20da583c1a711bd 0x2c2e26b8b09956a 0x195a586c8571021 0x186432c4b0f8c32))) (q (q (w 0x2c4e2b984549623 0x85258ac67309ad 0xc1450347878f0e 0x20442ea4b17927e) (w 0xa1c32f48118e96 0x1d143d04b198c42 0x96c14d879505a2 0x5258dc6c30d3a)) (q (w 0x13ba46bc8cb11ae 0x1e5c4294b1d8a32 0x1b3454e89ca90a7 0x2c863668a9c963f) (w 0x276a591c5630d25 0x149c58f83f51642 0x24f258fc50d0a62 0x7cc49e4b25860a)))) (q (q (q (w 0xfd45928892964f 0x148c4f54b29963e 0x148c4ac4b2b93b2 0x148c4484b2d92ae) (w 0x148c49d4b2f911e 0x2cce392898e9663 0x2ccc29187251319 0x1abc5958b2f0606)) (q (w 0x2c7c59486eb0d56 0x27aa58fc50d0d9a 0x1bac18186ab1666 0x143c28d88910a1a) (w 0x1b3454e86cd163e 0xf342e44b1f8a1a 0x221c17788829653 0x2cd633982b89657))) (q (q (w 0x1b3459bc5430dd5 0x1e5415a4b398d5e 0x21f259dc745039a 0x1bcc3874b3d8326) (w 0x1b3439288a3167f 0x1ce25a0c6df158e 0x43c18b439066 0x1724121862c968b)) (q (w 0xd74113462d8b86 0x2d0c3ea4b478696 0xada5a1c4410002 0x121c5a04b498536) (w 0x2ce4590853907fe 0x2d062ef8053075a 0x2d2e3f088510f95 0xb3a5a6c6250b85))))) (q (q (q (q (w 0xd841134b4f8536 0x15ec5894b51869a 0x1d063a187409627 0x2024268866f0b69) (w 0x1a4a3a1c7450fc2 0x200c3f848098556 0x1a4a5aac7a516a7 0x34426a4b578dea)) (q (w 0x10841ff4b598d52 0x19742438b5b89f2 0x7e413382610e2e 0x222444f830105d6) (w 0xeb437587250e42 0x177c02981c70d9a 0x19745ad8b0296bb 0x222444f8a3f0516))) (q (q (w 0x71c1d687250e42 0x2c0e243889d00a6 0x1fc43a387a5169d 0x2d6e1b486c909da) (w 0x19e43878b030e21 0x1b7c2ef86cd16ba 0x2d6c17d88849607 0x224c44381f9096a)) (q (w 0x13e416c858504ce 0x1bcc375870f0e22 0x79c0e383db0d56 0x2c0c4514b5b80a6) (w 0x1b345a0889116b6 0x2542581cb1f0bbe 0x2d0617d83010e4a 0x14c0e3826703f2)))) (q (q (q (w 0x26541dc898c96b7 0x2924269833316bb 0x1e7c3a587930fbe 0x19cc33480cd059e) (w 0x2d86392896c96bf 0x292407c833311a5 0x1d1c3cf879b059a 0x13543ef87e70e96)) (q (w 0xc045b0829b16be 0x2c7c0f383f50b3a 0x99c0fc83690d42 0x2d6c0668053038e) (w 0x26441be88dc96bf 0xb34364833301f2 0xda414d82cf1492 0x1e6c3ef874b0f3e))) (q (q (w 0x2d825b1c7e70e8e 0x25dc52388d106fa 0x1f7c3a587eb16c6 0xccc180899096c7) (w 0x1e7c3a587931492 0x19cc25a8977059e 0xf6c5b184d50cd2 0x2d8e06683690d42)) (q (w 0x2d7c5b2c6ad0dd5 0x7e45ad8b6309f2 0x79c0e386cd04ce 0x25da5adcb1f00a6) (w 0x2d7e335829b09da 0x25b45b1c3011261 0x6ac3ba88b896cf 0xc1c130839f02fe))))))) (q (q (q (q (q (q (w 0x33415881c703f2 0x2dae36484ec96d3 0x2d9c5b483011322 0xae41928333067a) (w 0x1fac3ad879b16be 0x1f9c3a587450e8e 0x1a8426a87df0fc2 0xc0449e47e7819a)) (q (w 0x1c945b3c99116bf 0x1f9e3f384b516d3 0x2db617b872112cd 0x2daa5b7c7211339) (w 0x1c945b74b6b896a 0x98432e8b6d16e3 0x16843f38b4103f2 0x1bac27c854d0842))) (q (q (w 0x2d6c38886790df2 0x1b341ed8585090e 0x2c7c2ef8053038e 0x26723f3c4cd1606) (w 0x188c22a4b418e4a 0xeb432e86590902 0xc041018b7116b7 0x1bec13381f9044e)) (q (w 0x1c3c38b860d0df2 0x14c0e386cd0fce 0x12d426a47e78bbe 0x2d04311865696db) (w 0x13e42a684210e42 0x1bec22a86eb044e 0x121c30686790df2 0xb6417587170e22)))) (q (q (q (w 0x2dc626681c7075a 0x2dce32e823d0cad 0x2dc25bac7211291 0x177c36687e703ee) (w 0x2dc618083888fcf 0x1baa5bbc4f90e1d 0x1c5c38884f90cf2 0x1abc29c86ea96f3)) (q (w 0x27e03d809e96f7 0x29825becb5509dd 0x1be42d04a618d92 0x1c5c388848716ff) (w 0x279c31786589703 0xc7434986af0d5a 0xc0410183890436 0x111c229856704ce))) (q (q (w 0x7e438784870b42 0x114e02981c704ce 0x7e422986fb16e1 0x114e02981c704ce) (w 0x89c1018b5b1681 0x71c0fc860d0df2 0x19744f34b4180a6 0x89a5b8c5430842)) (q (w 0x27944f38b8396b6 0x2e165b886eb0d5e 0x121c2cb83ff0406 0xdf41c08b410e1e) (w 0xeb413381f908a6 0x139437e8053038e 0x98410181f888a7 0xffc3758b711683))))) (q (q (q (q (w 0x1c5c38884870cf2 0x14c0e383ad08a6 0x195c4f3445389ca 0x2e1411e85430842) (w 0x1bec1ff82270dd6 0x121c2cb860d0cf2 0xeb438b87111702 0x139422981f705b2)) (q (w 0x177c02981c70d9a 0x114e3f387210bba 0xb640fc83011665 0x19e4357871104ce) (w 0x2e0a599c053038e 0x7e437c86fb0406 0xb644f289e70e1e 0x2de45bd84f904ce))) (q (q (w 0x89a5c0c053038e 0x1c3c1308b838df6 0x1204243865d16e6 0x27d44fb854307fe) (w 0x2ccc3758b8113b6 0xeb43f3872108a6 0x177c02981c70d9a 0x1f9e5aa82d288a7)) (q (w 0x2cce080829b09de 0x29125c0c5431271 0x6a44594a4581f6 0x200c3e74b8590de) (w 0x1d8e3a487628f9f 0x22b25c3c3b909a1 0x1ce40004b89818e 0x1ab42e147398e76)))) (q (q (q (w 0x2e2e3ad81268e77 0x13525c6c26703f1 0x18ba5c7c2bb0ce6 0x2e4632c865d08ce) (w 0x2e4e4ab83b912bd 0x2e564bd83b912e5 0x89a3d3c7490f4d 0x33412d4b9783e2)) (q (w 0x1d263a4879c9733 0x1e761e083bb13a1 0x24ba5a2cb450429 0x12842094b9b8602) (w 0x1e0e3c18214973b 0x89a3eac7d50881 0xd2411343438686 0x20ac414434986b6))) (q (q (w 0xee42fc841286b7 0x1bcc5bb86ea9053 0xbec4a64b778d56 0x177c3668b76973f) (w 0x1be42cb870e9743 0x2e4410d8b5b0712 0x80c4d0872d145e 0x99c16c81f90602)) (q (w 0x1b345d08a2b16f2 0x2e862ef8053038e 0x115411386290b89 0x7e437c86fb0402) (w 0x13e413382d90e1e 0x71c1d686eb16f2 0x1b3451586ad00a6 0x17761fd85dd0bbe)))))) (q (q (q (q (q (w 0x18a63ca88510eb5 0x1b345d08b770bb9 0x33415d45dd8bbe 0x2c4c46147958d52) (w 0x1f3641587cc9627 0x3345c44ba18ebe 0x2e8e03d82489713 0x22c25d2c6270b89)) (q (w 0x17725d3c1a30332 0x2ad43ad45dd88a6 0x1cd439980009753 0x1cd60f9894c8e67) (w 0x2eae4d083011299 0x135239ac735130d 0x1e4a3a2c7450fc2 0x296427947e1949a))) (q (q (w 0x12d436481010eea 0xf6c0d18735175b 0x2e7c4b580cd163e 0x2eac58185dd13f6) (w 0x1f9e3f384f28e6b 0x2e7e36481010536 0x4825c1c60d1705 0x2ebe26a8bab9752)) (q (w 0x1e525d8cba909a9 0x13425d9c1bd0382 0x114c39a4bb58766 0x29160c68a448e6b) (w 0xb525dbc2ab0645 0x1c425dcc6c906de 0x71c5a04bbb8de6 0x27dc08089829683)))) (q (q (q (w 0x14c3968b410cba 0x15342108b030bbe 0x1b3439a86ab0dd6 0x2eea5dec4cd0bba) (w 0x177c5de8bbf85b2 0xb325dec6cd0e6a 0xda4166c2d50cd6 0x2c9c5dd897705ab)) (q (w 0x2cfa593c1e70d9a 0x2ef459384ef0b0a 0x177c1ed879f0fd6 0x17743668735163e) (w 0x2ef63668bbe964f 0x19745e0c72d1305 0x177c0298bbd1682 0x1aac375854d0842))) (q (q (w 0x13342ee86cd0e6a 0x1dd40638b12977b 0x197439689f71446 0x1d645de82c71682) (w 0xeb40d18b270e96 0x108458185df00a6 0x1aac375854d07e2 0x13342ee86cd0e6a)) (q (w 0xb341b48bba9627 0x13cc3f887470f4a 0x1d1e25a81010d92 0xc04593cb8d1775) (w 0x71c16387471322 0x99c5dd474783ce 0xc041758b26971b 0x25b25dec1c7164f))))) (q (q (q (q (w 0x1d1e3a38bbd177e 0x24ca5dec0fb11a1 0x2c4c3a34bc385f6 0x1b341ed85dd0e6a) (w 0x2c0c58f85df00a6 0x1cd62a183fe8bbb 0x1d1e36685df1719 0x7e2589c72d1265)) (q (w 0x1d1c02981c7177e 0xffa3a3c6cd0bbe 0x193432e8b710902 0x121c59f4b8d875a) (w 0xeb45b88bbf87fe 0x2dc635586eb09ca 0x2efe27283ad177d 0x2efc203872d1509))) (q (q (w 0x1b7c3a3820316e2 0x1bac2ee85df00a6 0x263a3a3c6ab0d9a 0x26425b8c5dd0e5a) (w 0x2dc429c8bbf8e5a 0x1aac36686eb0e8e 0x2ddc5c689f696e3 0x177c029820316e2)) (q (w 0x1aac36686eb0bba 0x14e449e4b718e8e 0x17743a38b711276 0x2c9c35586cd0dd6) (w 0x177c02981c70d9a 0x2c9e3648b328e8f 0x2cce279867305a5 0x1d1c17d84531299)))) (q (q (q (w 0x2e3633984f296e3 0x1b243cf87eb1665 0x2cce22989ea8fd7 0xb4a5e2c0c9024d) (w 0x2cca3a5c74b0f3e 0x2822eec7470bba 0x2bdc15c479f80f6 0x2cce3308af78ec2)) (q (w 0x25325e3c3810e31 0x27c43c4bc985de 0x29cc09288c700b6 0xdf410289a10346) (w 0x89c0fc87590f26 0x1bec133885711d6 0x1c3c38b87eb0b16 0x2d040808b9f164e))) (q (q (w 0x27ec0e381e7130e 0x114c4b589d91792 0x120424583fb07e2 0xf6c366844f090e) (w 0x2c0c58f85df00a6 0x1cd204fcb710e8e 0x1abc1d686eb16f6 0x1b342ee809f089f)) (q (w 0x1cb44b3409f80a6 0x1776178809e88a7 0x7e239ac6c90fcd 0x15241ff4747860a) (w 0x1fae37d8bc68fcf 0x1b2416b8b5509e5 0xd0e1a7834285af 0xd961b2821b06cd)))))))) (q (q (q (q (q (q (q (w 0x27c02981c70e8d 0x215e2a38a9c86cf 0x19e424387e70dd5 0xeb45bc87110e2e) (w 0x17741b382670fcf 0x177c02986cd013e 0x99c1788746813f 0xd9e02981c70fce)) (q (w 0x281450487231325 0x1bcc2eecb8316b6 0x1d1e0e3860d0df2 0x22144ac851512b5) (w 0x2a7655682b88fcf 0x25744ee8515164d 0x113c44a897913da 0x1d1c3878585090e))) (q (q (w 0x14c5a083db03ce 0x24fc18081f105f6 0x113e36685df013e 0x27743a3c52b139d) (w 0x482581cb7b112a 0x62c06682cd14a2 0x25744c989dd01f2 0x2c7e2ce88df12f2)) (q (w 0x1c3c30686f90bb9 0x2dec0e381e7163e 0x22545bc836916ee 0xc0422783f51606) (w 0x2d0449f82fb03e2 0x27c2ef80530d9a 0x113c0f9893e889f 0x177c3668367013e)))) (q (q (q (w 0x113e23585c486cf 0x19622eec6710b6d 0x15322efc65d08ce 0x2eb2581c3fb07e2) (w 0x3408b4b1f8a2a 0x19bc2ea41178022 0x16b42f24b7189e6 0x2d2c20d4b778d9a)) (q (w 0x1ffc54584d496f3 0xd141aa8226975b 0x2f2631b8966978f 0x135a5d8cbb1023d) (w 0x2e8408f4bcb8d4a 0x19bc2ec4ba18832 0x105e3e48416979b 0x175a3e4c5ad0bc5))) (q (q (w 0x2a2c2794bcf83ce 0x1b141f0851114c6 0x20642ec4a63896a 0xb5c3f886711006) (w 0x16d216bc6c509e6 0x20ac40b47f19602 0x20c0428b44902f 0x5c40b981350266)) (q (w 0x18c438740838306 0x60e57c84d8810b 0x179226cc82b1015 0x13ca405c1e707b6) (w 0x293441a4819979a 0xc8a5e8c4ef179b 0x2c2426a4bd38282 0x2f5630c87089613))))) (q (q (q (q (w 0x138a5ebc0490bc9 0x1a2438840e381c6 0x2f6e36985e497b3 0x178a3a0c7410001) (w 0xe0c1bf4bdd8da6 0xe0e2d585d686ff 0x17623dcc7bb0f71 0x1b141f08bdf8b56)) (q (w 0x124e045849297c3 0x2725f1cb830e21 0x275a025c0470096 0x14443ff4be58a3e) (w 0x205641c881497cf 0x20e61ab8347044d 0x1dca5d6c4b51759 0x18fc5c147738f76))) (q (q (w 0x1c4a5f4c7170e26 0x2fae5c182270702 0x1c5638a86810e2d 0x1c5e4ec83b91429) (w 0x1012157c1c9055d 0x18243254405875a 0x10061d684008c97 0xffa2d7c3b10b5d)) (q (w 0xebc26543ff875a 0xf661d583d88997 0x7e21ebc3ab07ad 0x71c0fe41f9838e) (w 0x7ee0e381fa83fb 0x18aa201c3ad0805 0x181c317462b8c0e 0x7960e281e48c5f)))) (q (q (q (w 0x29d20f1c1c503c5 0x1b3c5bd4a75838e 0x185e2ff861696f7 0xf120f6c1bf03d9) (w 0xe941f643c58746 0xfae1d283ea87db 0x18d20e9c1bd03a5 0xe8c1e146018c02)) (q (w 0x7560de81d48787 0x142212dc69d04b5 0x1aa45cc45098226 0x2ca635c8b288c6b) (w 0x38a5ccc6b31749 0x17bc5f040e38d7a 0x28d63628a34974b 0x1e2251bc6c5146d))) (q (q (w 0x4145dc47898d3a 0x2f8635084d49773 0x17325adc21d16b5 0x1cfc00045cd837a) (w 0x1cde39b80008e7f 0x2a2000c73d0001 0x1dfc10a40a98eae 0x1d5e3c082148e7b)) (q (w 0x97a10ac7850429 0x1f44220425f8f16 0x1e063e984408eff 0x11023c2c7d70881) (w 0x1f6c220478b8fb2 0x1f4641786748883 0x1bc233ac8310ce9 0x212c37847d3908e)))))) (q (q (q (q (q (w 0x1f6642486f08faf 0x1f42378c8410de1 0x20ac3aa47d190a2 0x1d8640187608eab) (w 0x1dba3b8c8030ee1 0x1eec054476f8f76 0x1ebe42187ae8153 0x1dfa39ec8430e79)) (q (w 0x210c378477f9086 0x1dde42287768de3 0x1d5a39bc8450e6d 0x21143c04757908a) (w 0x1eee41987c28f03 0x852000c8230001 0x208c3c242159046 0x1f0e3fb87c48f0b))) (q (q (w 0x1e2a39fc7f70e7d 0x1ecc3d6478b8fee 0x1d4e3d987528f5b 0x52225c44b0029) (w 0xeac00a43af875e 0x1ece47f80148757 0x521d0c3a10029 0xec400a43ad875a)) (q (w 0x111622280148763 0x52228c4510029 0x26d400a47c5926e 0x1fde4d280148fb7) (w 0x52401c9a90029 0x272400a48239316 0x20be4e080149057 0x52418c9ad0029)))) (q (q (q (w 0x26e400a483392e2 0x210e44680149083 0x52422c9b10029 0x22d400a484792aa) (w 0x4e0098454802b 0x1152424c90308a9 0x3c22a40098012 0x11564908848801f)) (q (w 0x1eca2d7c1cb0b5d 0x24041d047b38376 0xec60e583b08743 0x1f6a3e2c8ef0f89) (w 0x241c3fb47db922e 0x200e48588028fef 0x20aa411c8fb1045 0x2494417482b925a))) (q (q (w 0x20c64878830905f 0x2102419c8f71065 0x220442148419236 0x211648988449087) (w 0x52423c8f3108d 0x2b5c1c940159152 0x2d12424c36f14c2 0x10d214ec29f053a)) (q (w 0x4c4e2429f879a 0x212e5138009001e 0x21461b7810505a1 0x22360f986db0bc9) (w 0xae245ac7a705a1 0x2c2c37348ff955e 0x8bc22e8ae29207 0x8be2db85b90bfe))))) (q (q (q (q (w 0xe22490c6370cb1 0x1bcc59f871304d6 0x259c2fb895e926f 0x25ec2fb898292ab) (w 0x17dc2fe89d092e3 0x1b0428987fe9317 0x17b42fb8a1a934b 0x1a5c34c8a149353)) (q (w 0x1a6434e895e935b 0x255c2fd895e9363 0x28542fd89d8936b 0x212619888489373) (w 0xdbc14d8a9d14c1 0x18740f88b829383 0x18dc49087110bc6 0x178a4e4c5ad0da6))) (q (q (w 0x27a256bc63703e6 0x12dc5a14b0b8a4e 0x31c2694b438972 0x2ea65d484d297db) (w 0x2fc60638bef824e 0x2bcc55a8b150571 0x2fce3798712962b 0x9fe144827f044d)) (q (w 0x1102144c0f30e71 0x2f4a24cc499093a 0x9fc37b849d854e 0x11bc2be427f873e) (w 0x2fd61508b4497a7 0x3cc5fbc2a305a1 0x1b542ce8bf297f3 0x2ff636a8bf297f7)))) (q (q (q (w 0x26cc2da860f159d 0x23425ffc3a30752 0x482600c37906fa 0x212a601c0bd01e2) (w 0x2ff42468c058b2a 0xb42603c6d51776 0x293c26a86730cd2 0x4843ad8759156a)) (q (w 0x19cc1684c0981f2 0x16741be8bfc9817 0x21b40d488b0981b 0x2b3c2378c06981f) (w 0x304e1f78a4a9823 0x2b3c237856f1095 0x2e605c873e982b 0x2400780131045))) (q (q (w 0x30661be839e982f 0x218a144c0fd0511 0xb4260dc1b30356 0x1dcc0b84c1d81f2) (w 0x308630885b4983f 0xc3c1ba82150f61 0x308e1b4839e8f63 0x1c62612c59b0a05)) (q (w 0x1af45374c278daa 0xe9c1d184d094df 0x30ae3108ace9853 0x185a616c1ab1831) (w 0x1dfe2ff877f103a 0x140240ec73d0f19 0x1efa617c6d907ea 0xe8c01283c30e82))))))) (q (q (q (q (q (q (w 0x12fc29b85049863 0x30d61c28bf29867 0x2d1a61bc6030b6d 0x30e60e3860904d2) (w 0x30ee30983bd0e85 0x234a61ec1af1831 0x1042ec4c3f8b3a 0x94c12683828bb3)) (q (w 0x16dc26c883a849b 0x1a6435f85ab0dce 0x134c1de8b4284a7 0x1752620cc2909aa) (w 0x1762621c47b08fe 0x1d8c41f403f807e 0x311637381250bb3 0x1b54623c59d0e25))) (q (q (w 0x25b4624c6f3070a 0x1e42625c9a111a6 0x16744754c4d8e72 0x314631b865c989f) (w 0x2b3a629c5ab0b69 0x5ca62ac6b706a6 0x1c52127c24f04a2 0xfd42f042518c6e)) (q (w 0x1afc5ef4c578c6e 0x17fe2ff8c3697bf 0x106a61bc0350755 0x3c3ed4c598946) (w 0xe0a62dc0090026 0x18dc2f34c5d8d7e 0x71461b4c5f8daa 0x305e4cd8c16986f)))) (q (q (q (w 0x3186395871d1341 0x318e4758c4f1551 0x1e425387530fb9 0x3e416944a788b6) (w 0x138c23485808ea7 0x20ee40b883a8fbb 0xd746154c658dce 0x11bc567435d8d6e)) (q (w 0x31a61d584e298cf 0x12ac0bc815f0141 0x44c043800f0b36 0x57e00983ac8227) (w 0x6ac5f4828b073d 0x243ed4c6b86fa 0x31be24a843298db 0x178a638c6370bc5))) (q (q (w 0x20c2639c63b03ee 0x27d40098009001e 0x142c34785e098eb 0x1c4a63bc3f50c6e) (w 0x31e6379835d06fe 0x134263dc4bf0a15 0x15cc4254c7d896e 0x28fc5f44c7f8af6)) (q (w 0xa0451f8be29903 0x6bc1cf4be38516 0x18dc2ef4c838526 0x169a642c63717c6) (w 0x12fc6174c8788ee 0x12b44254c2f8a6e 0x1bdc3844c898952 0x2cfc1358bea9917))))) (q (q (q (q (w 0x179a646c35d17fa 0x1884384463b8c76 0x30da647c227168e 0x1a242f14c91801e) (w 0x325631b870f1927 0x325e38786890bc1 0x325664a8637013e 0xb3264cc38717d1)) (q (w 0x31b2528c12514a2 0x236a636ca0f001e 0x167446a4c9b8b3a 0xa2c1408226993b) (w 0x32861ae8a3e993f 0x169a651c3db0a15 0x29042da4ca58ffa 0xfbc1fb815e994f))) (q (q (w 0x4c007882e82bf 0x11642da4ca99446 0x32b606d83ac9957 0x10d2657c4bf14dd) (w 0xf642184cb18796 0x9a40fc4cb395e2 0x16ba65ac5e50bc2 0xbc21545af8c16)) (q (w 0xf64215402f8866 0x32e606d84e2996f 0x32ee3968725145d 0x32ec5b7cb6f1341) (w 0x32fe135864a997b 0x1c42660cbfd167e 0x1dbc0ac4cc38c7e 0x18fc1c38710998b)))) (q (q (q (w 0x332636586ea998f 0x3022665c0f911b9 0x16c62c4ccd8d4a 0x333e0638be098b3) (w 0x3346299853113ad 0x334e07c836f05a1 0x106c209805707d9 0x203458284d087db)) (q (w 0x3e41b78172901b 0x207640e827882e7 0xb3a66aca75041d 0x335e363836d03d2) (w 0xa2466cc1eb05a5 0x336e3c387830e7e 0x11e623c84770ba9 0xa605180290141))) (q (q (w 0x7ce1fa81f318bd 0x178266ec5950a01 0x1b5462b4cdf8c6e 0x3e41b782cc98af) (w 0xf0406584d299c3 0x336e3638cda99c7 0x178a672c69b1759 0xd9e36585e106ce)) (q (w 0x15fe2c184470afd 0x2aa22c1c58b1199 0x1abc2714aa98d96 0x33a638d894899cf) (w 0x2f8a675c6d71775 0x2f5a676c6d30c6e 0x186c32f4bd7808e 0x33c638e894c99df)))))) (q (q (q (q (q (w 0x2522679c10f0a09 0xeba67ac9410bee 0x1c744a54cf780c2 0x33ee33484d499f3) (w 0x269214bc265052d 0x17d44a14cfd820a 0x1ef41e24cff9272 0x17c44a443c58e66)) (q (w 0x3406390894c8f7b 0x178a681c72d1291 0x2e1a04fc5e1013e 0x16b42e24b878d4a) (w 0x341e2d6873a9a0b 0x141a684c7251299 0x14f449c4d0b897e 0x39c06d87c49a1b))) (q (q (w 0x344624a865a9a1f 0x13ba689c3b917d9 0x16b404f4d1587c2 0x8cc3bf4d178d9a) (w 0x13bc55585d48467 0x16ac34f8c209a33 0x346e221857c9843 0x2dc268ec6cb17e5)) (q (w 0x7ea5b8ca4d161a 0x14ac689426184c2 0x347e1dc84d29a27 0x7a45fa4d218a46) (w 0x2fd616682d117f2 0x348e0df81c1059d 0x20d2692c10109e5 0x16b43494d27949e)))) (q (q (q (w 0x24d2695c6ad1a53 0xc0449a4d2d860a 0x24d2698c9891a5f 0x34d64a98d3385f6) (w 0x4825f8c19917e1 0x6642938ba99752 0x1a846144d37818e 0x22cc0a188d49a73)) (q (w 0xa6c06288510287 0xbec4a94d3b8d92 0x48449a8d3b1a7b 0x3140904d3b8346) (w 0x35060d181209a7f 0x350e0c681990285 0x222a6a2c7251311 0x14546924d479a5a))) (q (q (w 0x352636483a7074a 0x1e9c168829b1a69 0x353657c82b89a97 0x1c526a7c0d116b2) (w 0x26fc1bd8d518c7e 0xbfc49a4d538e4e 0x355e17989349aab 0x50a6accd251355)) (q (w 0x29aa0a1c193033a 0x1782535c3a7074a 0x356e369864307e2 0x357636986370e1d) (w 0x1fca6afc72b1311 0x14ec5334c1f983e 0x1cac4d74d61897e 0x13da6b2c9891ac7))))) (q (q (q (q (w 0x13de1d383a5183e 0x24842e281ff0bc5 0x1acc2d686d30c6e 0x307e5458c2883ff) (w 0x1a6c361851314d6 0x4c00483a094d7 0x35a606882b89acf 0x78a6b5c619159d)) (q (w 0x35546b24d6d8486 0x35c609f88b29adf 0x26fa562c6d91589 0x138a6b5c7271ad6) (w 0x167c38a4d73879a 0x2642534d758c7a 0x2bc0ba8114894f 0x26dc29b8c2f158a))) (q (q (w 0x35bc2fd85ed1346 0x1c744d74175897e 0x30bc2bc89c6985f 0xae41928bfe9aef) (w 0x20fc41b87491482 0x2eea5ffc69d0dce 0x248431b8621147e 0x17b44db8ced0da6)) (q (w 0x26fc4d7853317fe 0xa6c36189bd1202 0x26ba5ffc6b51366 0x35625ffcbff0e4e) (w 0x1bfc2da86e502ea 0x1e64526882d09b2 0x271c19e82b90f26 0x35dc45980c517fe)))) (q (q (q (w 0xea41d183a7074a 0xa6c6b7888b0d86 0x355c4a9869d12de 0xbc65b41759366) (w 0x3e464e8c768b6b 0xd0237fc6d901de 0x1bc43d486ff1a6e 0x26fc4d189b7135e)) (q (w 0x26ac2fb85fb0bda 0x1b9c0e783110e02 0x20dc31a8a491a92 0x2ad43a48a4d105a) (w 0x33426b87e90fbe 0x26cc0ba89a70a5a 0x10f41d483a3074e 0xe2c6b7888b0d86))) (q (q (w 0x254c34e896f0536 0x331c0a741759aae 0x35ac18d83591072 0x26fc35986f30daa) (w 0x240438e8727138e 0xd5c38446f1937a 0x189c35986f30f33 0x159437889ae97ff)) (q (w 0x15e445946f182ea 0x292415c89a7018a 0x35ac4d74c778536 0x271c3598c77064a) (w 0x34943f98749185e 0xe9437889ab0a42 0x35bc44586c3074e 0x355c4a9869d12de))))))))) (q (q (q (q (q (q (q (q (w 0x22d43f9417582ea 0x22d66b888d48de3 0x220bac1751ac9 0xc6c5f58c670b3e) (w 0x5440a6821b043e 0x1b2c35589bd1202 0x31de1d08579185f 0x13de082858b09ed)) (q (w 0x331c1928c2b044d 0x1d2446a8a490282 0x13445d487e901f2 0x26f448086a9019a) (w 0x1b2c35583a3074e 0x149c69a8cb78de6 0x26fc696888b0346 0x30be61789890e5a))) (q (q (w 0x1b2c6acc6f3198d 0xe826b2c72d137e 0x270c63b89a7185e 0x26bc4b7856502ea) (w 0xe860ba89c31a5e 0x482407c749101d 0x222a617cd2514b2 0x14e42824c778606)) (q (w 0x33458f4d6b8d9e 0x35c62448b3e9adf 0x2cc36785990a16 0x35de4de8013015e) (w 0x1aac6bcc46f0e11 0x1aac6bc8d769af7 0x1b2c2cf87129aef 0x35e61b4836f11aa)))) (q (q (q (w 0x22d60c9819d1169 0x254a27bc6c909ed 0x151c17e89a716b2 0x2ad46a581011116) (w 0x1b241d387f30fda 0x15f26a5c8b30a1a 0x352c692888b0a8e 0x22d427b88d5027e)) (q (w 0x4c41d383a5135e 0x2a6c2868d790d92 0x26ac4de8d7b0026 0x352e69789891aee) (w 0x29826bbc29b1839 0x1bcc6a54d798f4e 0x3440c182b89a97 0x60e1d183a70d52))) (q (q (w 0x35ee0a781651939 0x1e6a6bec52717d9 0x62c52481710ee2 0x23544a9836f01f2) (w 0x269c6bd813f06be 0x161424380130aea 0x4c44de85050a0e 0xc6c19280af0166)) (q (w 0x33143f4413f8d9e 0x58445980c717da 0x14e44d789a7116a 0x4c41d1813f0a1a) (w 0x2d1c4a9413f864a 0x1d8c6a080c51aca 0x146c08089bd1202 0x26bc28d8d250fe6))))) (q (q (q (q (w 0xe9c1d288b3029e 0x26ac0b086c90636 0x146c617413f827e 0x1b241d383a50332) (w 0x3144d788b58202 0x15d42cd8012985f 0x26ac0c189a71ad6 0x53c4a9829b185e)) (q (w 0x26241ac83531166 0xc6c696888b027e 0x2cc0578d4b064a 0x15944b789bd0742) (w 0x138a09fc1751386 0x1c944e3414f88d2 0x270c69889af027e 0x34bc6a2413f82ea))) (q (q (w 0x60e18f871282eb 0xe86396837d1311 0x60a2cdc721138d 0x31dc4c441838642) (w 0x30be1fa8af08643 0x1f7c5268d491a8d 0x21263bc50f1a72 0x2c3441685d50dda)) (q (w 0x2161d483a7074a 0x14628080510a09 0x2e72662c575001d 0x2e761d183a50a46) (w 0x222a6a2c3051115 0x15044a984d7019a 0xe9c37582fb0a1a 0x26fa6a4c6cf0746)))) (q (q (q (w 0x5440428cb70be6 0x68c6a485650fbe 0x268c4c4829b0d52 0xc044a989af1116) (w 0xbec28685410a7a 0x1b3c00581830dd6 0x14e402840858d56 0x24d265bc6cf097e)) (q (w 0x21665b89a7010a 0x26246a5c3331491 0x1d2417d830112a6 0x143469c89350fd2) (w 0x1baa6b2c5411116 0x359436780510cfa 0x32dc4d38085138e 0x35963b887a4810b))) (q (q (w 0x3e4669836f02e2 0xa6c4d781a3193a 0x24d46a28d3d0b0a 0x21669880850262) (w 0x1aac6bdc6cf0dd5 0x4fc042896e9aff 0x36060fa8934810b 0x7d462f4d838bca)) (q (w 0x36161fe8c5f926a 0x17e44d1853d0dd5 0x17945bb867b1366 0x36044df83fd0d9e) (w 0x120c262800e9b03 0x10cc57885070a06 0x11c02786cf0a7a 0xff462f8d809b0f)))))) (q (q (q (q (q (w 0x1f2c55a8d4898bf 0x268c3528b9d126a 0x19ec29c853d134e 0x36144df86eb1366) (w 0x16b433d86cf135e 0x352630c85c4973b 0x2e7662f8b9d1b05 0x4fc04289b707fa)) (q (w 0x13c28340858d9e 0xff43678b9c98bf 0x25bc04286c7136e 0x15940a94085827e) (w 0x26fc68e859a973b 0x26222cdc6cd192a 0xe842cd4d818e5a 0xe863668c95137e))) (q (q (w 0x13dc6a181430641 0xe841b488d502a6 0x4c44b781830b36 0x2144d5813f0016) (w 0x34e20a1c9af0d9a 0x271c2878b6b1516 0xe9435786ab134e 0x26bc0a185850dd6)) (q (w 0x1b3404289ab12de 0x1ab45eb8cb28287 0xfe4375867b0d5e 0x135a0a9c6cd0006) (w 0xe8c1d386a9019a 0xc861808d808307 0xe8631b89bf126a 0xe84388868906cd)))) (q (q (q (w 0x1e9c1688369135e 0x222c0808d250fe6 0x34cc4a9829b1a5a 0x26ac36483a7074a) (w 0x2140a1850d0d9a 0x60c69a414392de 0x4921d0c7ed156a 0x32fc38944f780b6)) (q (w 0x34ce365859b8e1e 0x33243578c77134d 0x349269ac9c718ef 0x1b241d383a50a36) (w 0x26ac54d8d349a87 0x34d64d7896f010a 0x222c4d383a11a49 0x34d428685490a86))) (q (q (w 0x26ac36483a7074a 0x35121d0c96f010a 0xa4432e4d359a86 0x1284318886f137e) (w 0x104c2ea84950946 0x35161d483a3074a 0x222c0d181010249 0x104469783051312)) (q (w 0x205c6a287f30ec6 0x145c69a87ef0f9a 0x5d44e344118d92 0x351a0bac65f0c32) (w 0x26fc148886f00b6 0x34ec4c44d2f8be6 0x12bc255800f0602 0x222c080805b10de))))) (q (q (q (q (w 0x10546978175060a 0x17cc4d989bf0822 0x1f3440b8d450bde 0x1fcc3f787a70ec6) (w 0x268c28b89351a6a 0xe8c4de83a50742 0x2144d586c9027e 0x26bc0a189b712de)) (q (w 0xa6c35182b8810b 0x5d635c8d728287 0x54637b856d02a1 0x2144e18d551abd) (w 0x15a42cf8cc48743 0x15e42b2814c8823 0x1c5220ac71d138e 0xdf400784110c7a))) (q (q (w 0x26fc4e385650aea 0x26f4393871d082a 0x307c6a144118016 0x320220ac69b0a66) (w 0x1594310800f0b32 0x26fc2bd86d5159e 0xd644de89010e4e 0x10544d5871d138e)) (q (w 0x1c242b28bd2882b 0x1fa43b78159064a 0x5445f68199018e 0x4c41d184151166) (w 0x1c744e385330016 0x315c4db4151934e 0x26ac2fd85ed1346 0x293441b8d430dce)))) (q (q (q (w 0x1c9c3ef8ab5137e 0x1acc4a989b30306 0x271c0a8867b0d6e 0x10444d3869b0e3a) (w 0x357c44585330d86 0x2144e1813f0742 0xfe4218408592de 0x16b40fa8bda827f)) (q (w 0x1b54646415187f2 0x5c46b282d08743 0x105614d87d08823 0x26ba2b4c29b0571) (w 0xa3c32f4085810a 0x2f4e1478c508adb 0x26225edc6c30dcd 0x3c6b34bed9aae))) (q (q (w 0x322e30c8c8a983f 0x196a60fc9bd183d 0x144c3734c8d84c6 0x130c0ba4cc58d36) (w 0x34d62d685c89a5f 0xe8c1d3852d1205 0x1acc5ea49038d86 0x17ec4df89b317ab)) (q (w 0x353426b4d3b8bfa 0x351e1d183a71a8b 0x1c526a6caf30571 0x10ca6afc483090a) (w 0x1abc6644d6580da 0x14626280509acf 0x26ba699c44d1a65 0x68c6b743218642))))))) (q (q (q (q (q (q (w 0x150c4458989134e 0x1bac182830112a6 0x26bc4b783a505f6 0xc8619089349adf) (w 0x350a6b9c333056d 0x269c4458d391516 0x36062638ac49a73 0x1b3c65a8d870bc9)) (q (w 0x1c944d74d8387ea 0x1b3c37586ab138e 0x34e2698cd310a7a 0x25bc28685490a86) (w 0x31dc69889ab135e 0x25bc69889ab135e 0x1ba46b7893498ef 0x31dc4e386ab1536))) (q (q (w 0x34f2374cd311356 0x1f40524c778306 0x165c60f807d895e 0x83c1208be90b3e) (w 0x22cc4378b850522 0x31446a805500b6 0x334c3658125016e 0xc044c481a31a82)) (q (w 0x2e7c16881e706d2 0xe9417d89530536 0x26fc04283a71202 0x1d8c3d381010642) (w 0x14c43648d430fe6 0x1ba44d18d2d1116 0x21649a896f135e 0x906379835f17a9)))) (q (q (q (w 0x2e7e0428b7b1355 0x49c0d183011311 0x31dc3f48763019a 0x222c2988b9f134e) (w 0x26bc37489a31a5a 0x34c649a8d3d126a 0x15cc6ac811303f9 0x32545c286ab18ce)) (q (w 0x327446a88b3138e 0x262467083310666 0xc94107830103ce 0x254c31a8a49039a) (w 0x16c437829105f6 0x1e9c3a48d3100aa 0x2e7c4d38c770fd2 0x2144d586cf126a))) (q (q (w 0x268c696888b0a62 0x26f419089bf0dd2 0x34da042c9af12de 0x17b41a089b70dfe) (w 0x1f5c4d189b30f5a 0x34ec5ea82311356 0xc9431a8d430622 0x1cac3a48a4d105a)) (q (w 0x1fa43ef8d471206 0xa6c0c180cd0de6 0x10f41d483a3074e 0x1c744e3869b0a66) (w 0x270c4d7896f0d86 0x355c4a94113810a 0x358c4e141138226 0x44c4c44183810a))))) (q (q (q (q (w 0x329c3f641138306 0x26ac4db84ed0bda 0x1c5436a86d30b0a 0x28fc34c863d1776) (w 0x183c31089b3183e 0x2b3c5ea85750ade 0x26f448083a50de6 0x1b0c1d483a3074e)) (q (w 0x1ad44b780851386 0xc46254865c8307 0x14cc0898183134d 0x44e04289c3135e) (w 0x60e32f84850cb1 0x48407c8c9d1aa5 0x22d43cd89ab0ec2 0x1a7406281990572))) (q (q (w 0xd644a988b30536 0x44c19283531072 0x25bc4de8901138e 0x2144e189af0a66) (w 0x270c4d7871d1312 0x1b546ac4113810a 0x26ec47e881c8643 0x21439589c28753)) (q (w 0x26fa089c9af0226 0x270c4d781130e4e 0xf342154113810a 0x171a21ec3ef0952) (w 0x190432c46e9839a 0x1eb631e865c8dff 0x196a3ebc4010a01 0x3554445481d9abe)))) (q (q (q (w 0x26bc39589890226 0x1412042c0851386 0xbb449a4113898a 0x22ce34785c290df) (w 0x1a3c2e48d6d0b85 0x35c69748b58cfa 0x23563598ab881af 0x21247ec6dd05b9)) (q (w 0xe1416e486f90de 0xd7c16249018dae 0xbc23583d89207 0x3343ba496f8856) (w 0x196414088389347 0xb4a4d3c61917aa 0x4c40149b394ba 0x26de4f2800f0012))) (q (q (w 0x2d1224ec3810939 0x335c169836b014e 0x9ec14140a7859e 0x122402484048507) (w 0x17824dec42b086a 0x1b6c40449bf8da6 0x179e36985e69013 0xd40f14ab98c6e)) (q (w 0x22362d6888c968b 0x2e160d2819310c5 0xb4259ec1a31679 0x1d02330c6670cc2) (w 0x311a5cfc0c101a6 0x210a60fc6f3070e 0x2274004800f0026 0x17d42fe8a1a98ef)))))) (q (q (q (q (q (w 0x329e1bf8cea993b 0xb42675c69d0dcd 0x4043648d2d94ba 0x279a697ca4d149e) (w 0x31406688c30af2 0x288c0048ca89a63 0x34e60c08d3e9953 0x337214ec29d0571)) (q (w 0x192a66ec6d5098a 0x13ca136c26d0922 0x1e9c52682d30086 0x34ee083883f106a) (w 0x35ca69ec2fb11d9 0x2f9a6a1c1bd0382 0x298408287a516a6 0xc144764be78d92))) (q (q (w 0x350e3518d429a8f 0x354e09085d90dcd 0xf845d28aab09dd 0x35561ed84ee9557) (w 0x32ba6abc7251221 0xee42dc4caf8a6e 0x35be39588f89ac7 0x1f222ecc5d9024d)) (q (w 0x16b462b41f783ee 0x1e8c40b85d68f93 0x3c00987b29ae7 0x40416947b38012) (w 0x23b41798d6e9b0b 0x34f669e89271222 0x5d26b7c7271245 0x2fea6c3c4bf0a6e)))) (q (q (q (w 0x1d4c69188c906d2 0x13c2691c1c1037e 0x1b4c5dd4d898cca 0x36126c6c6371b17) (w 0x1c4a6c7c1c1037e 0x328c2ed4d918da6 0x1c5438986310d16 0x70e36a81c3037e)) (q (w 0x2e422edc1f10c75 0x654093463b8c6e 0x364e17f88ec9947 0x1c744884d9591f2) (w 0x34f46a188f09b2f 0x366617388ec9a87 0x249a6cdc30111d9 0x23b41808d979b2e))) (q (q (w 0x350e5798d4311f2 0x3322188c63d0621 0x23b26cec6af0a86 0x36864938d9f85de) (w 0x36666cc88f90e3e 0x6fc6cc8d8511e9 0x350e6a187a10382 0x21fc6c98d5711f1)) (q (w 0x18dc1b34d439a86 0x18d45568d8e9b0b 0x364e69e88f1037a 0x13526cccd9f11e9) (w 0x23e26cfc79b160a 0x1352558c72b1562 0x1aa42898da3819a 0x369625a8d3d11e2))))) (q (q (q (q (w 0x23e447a838f169d 0x23c40df82ff05da 0x1cac4884da79a7a 0x23b417f88f91b53) (w 0x36964938da510fe 0xadc43f8da711d9 0x1aa40de81c11766 0x1e9c3a48d3d11e2)) (q (w 0x21fa6d2cda50fd2 0x36646d28d931a8e 0x15e44534d479b4a 0x1d846a08d93818a) (w 0x23c46c781010f4a 0x24ac6a389091a7a 0x21fc2868d991a86 0x1ad436588570dd6))) (q (q (w 0x350c4958d471212 0x36666cd88f91222 0x249a6c9cd930575 0x36966cc8d9b9b52) (w 0x2f546d3c63f1071 0x1c9c49186f3134e 0x36524d3c91d0376 0x7da6d2c87f1b4a)) (q (w 0x17b448c41f78db6 0x248c4d38637122a 0x1c9c36b83791776 0x1cac37388f511f2) (w 0x2bcc52788371b1e 0x1a746a1892b0f26 0x36942908d3d11e2 0x364c4888d99124e)))) (q (q (q (w 0x24240de81c11b4a 0x1a746a1892b1a8e 0x34f44788d99124e 0x1b5c1bc8bba9a87) (w 0x1b046d088f49a8f 0x24aa6a1cd430d92 0x70a6abc6ab1aae 0x24643638b4f06d2)) (q (w 0x2324077859d192a 0x2c343b08ce10242 0x23d43c9879b149e 0x14340668bb30346) (w 0xc14375887f05de 0x34f447881bf1222 0x355c6a1890d0d9e 0x2dec48441c391da))) (q (q (w 0x70e6a1890d0386 0x70c464c30111f1 0x1cb448841c391da 0x23b446481c31246) (w 0x23266ca8d9b0387 0x36023d9c91d0f65 0x1c9c4934ce18212 0x36064888d578386)) (q (w 0x2dcc2cc84650f65 0x18dc653870f0b2a 0x6ec35f89190de6 0x1b740e18927123a) (w 0x24620ddcd43121a 0x1b0c35f88f51562 0x247601a83d68f67 0x23c45d985791211)))))))) (q (q (q (q (q (q (q (w 0x6ec47a49099a7a 0x6ee0e189270d86 0x70c49385331221 0x24140f988ec9767) (w 0x24342fb85fb1246 0x7ce0e189271a86 0x1afc48a85ed19d5 0x2ac447c8919134e)) (q (w 0x360449189110e56 0x2ecc4848af3106e 0x70c4938d3d11e2 0x2422558c8c910fe) (w 0x23d43618d23155a 0x21fc6a1890d1562 0x24260e189271192 0x246448a86191241))) (q (q (w 0x70c49385f50bf6 0x2ac40dd8cea9563 0x248c43288ed0522 0x2bcc41b8d5700b6) (w 0x1e6c3b08199024e 0x6f40e0869d0576 0x23c448488a7018a 0x21fc48885331a7a)) (q (w 0x6ee0e189271192 0x34f447887b319d5 0x1ece0e189270a66 0x24543c481f311e9) (w 0x6fc6c687c906d2 0x6ec4828d43121a 0x2bcc41b89110f66 0x242445380c50576)))) (q (q (q (w 0x7040e189270d3a 0x21fc0de8d3d11e2 0x269c47c41bb9192 0x24642f689150e56) (w 0x2bcc41b87b30376 0x242445380c50576 0x34f447881c10d3a 0x232443f8911037a)) (q (w 0x24446b781c3124e 0x2b120ddc1c3124e 0xd645ea41bd8a7e 0x6ee0dd892a837f) (w 0x365a0e0c23f0b89 0x222a0ddc1bb0386 0x1aac56741c390de 0x1e2625f8d6a83e7))) (q (q (w 0x338206bc54501ad 0x17b45ef47b38a7e 0x21962f68c5c8f93 0x3252437c2931879) (w 0x1b3404f487f8da6 0x222e3698ad6813f 0x30ba453c6c11989 0x1acc64548c98a7a)) (q (w 0x23c63668d2a91db 0x10f247ac6d5183d 0x149c5f8443d8a6e 0x2146364885091f3) (w 0x94a424c1851091 0x62c0b942538bda 0x24162988c5882e7 0x2c52484c6c91a49))))) (q (q (q (q (w 0x1ad460a490d8d52 0x245636b8c789223 0x1d0a48cc6d31909 0x1a8461d47438d4a) (w 0x249e36a8cc09247 0x2dc2495c6c119c9 0x1b2469d49a78d8a 0x2b1635b8c8e9563)) (q (w 0x9fa4d9c6c91365 0x14076427f8356 0x112448c40eb81d6 0x1126289892a81db) (w 0x271213fc35904fd 0x2e248cc94b00c6 0x324205cc1bb0186 0x243441b40c38026))) (q (q (w 0x23fc675492b99d6 0x74415d48ff8d3a 0xee45bc84d095af 0xf12288c4b50a22) (w 0x2be415a43c58376 0x2c56384832509aa 0x1a4a5b8c4250cad 0x29344d94b798b5e)) (q (w 0x11a448e49b3949e 0x16e25d9c5c5123b 0x203e35382bb101e 0x1ffa5efc6d71869) (w 0x313252cc12114b2 0xea60dd82790752 0x2fc636086c51439 0x30562d583e10ba9)))) (q (q (q (w 0x316a60fc6f31b21 0x1b5c3494a0f941e 0x3d42784c2f8de6 0x1b9c69382d0986b) (w 0x1fd42c94c3b81f2 0x13ca61ec7810feb 0x32b2626c6c507c2 0x131428540e781ce)) (q (w 0x2f344534c598daa 0x28ba4d2c9a5179b 0x1c845184a2f8e4e 0x28442fd89d498b7) (w 0x1c74517498b9316 0x1b043618976945f 0x31e6322871898bb 0x31744c286c913f1))) (q (q (w 0x218c0cd88a4990b 0x61c0c888609917 0x128c4ea41919916 0x163c27844a5894a) (w 0x1f1c1f54c8b81f6 0xf40658741191f 0x6ec60181250242 0x32c1df84d69923)) (q (w 0xfac3e087810e6e 0x59c1668bf90086 0x2ad452689091922 0x20d42c787a70ec6) (w 0x229c4d2883f106e 0x6ec07d869b096a 0x3ec0c58124877f 0x20e0dd80828f03)))))) (q (q (q (q (q (w 0x1cca117c1bb045d 0x6ec00047338376 0x1cde0dd87368003 0x1d025a1c1bb1685) (w 0x6ec39c47418376 0x1cfe0dd873e8e73 0x136a3c3c1bb0f0d 0x6ec3c144db8376)) (q (w 0x1cf60dd873c8f07 0x8523abc1bb0ead 0x6ec62042158376 0x2b8e0dd8ae297f3) (w 0x1ec2618c1bb1861 0x6ec14447b18376 0x31060dd8cda8513 0x29a5fac1bb17e9))) (q (q (w 0x6ec14e40a78376 0x6ee0dd8b9e853b 0x27e25cfc55f0b41 0x224a648c8a10a76) (w 0x324664885390a8e 0x325639f877d03d9 0x32b64bd85ed12f9 0x1102660c73f0f0d)) (q (w 0x1ccc3a64cc58376 0x1b2c59f4cdb80ba 0x339655a8bf899c3 0x348e364810114b1) (w 0x3c4224d25818e 0x34ae50180130012 0x34ee30f84ad0cad 0x31da69ec7410881)))) (q (q (q (w 0x227a6a1c57b0ae6 0x6cc1cf4d578e4e 0xb4c33885d69ad7 0x20fc41a87a7161a) (w 0x36061c58acc9adf 0x21f26c7cd270dcd 0xde41be888714c2 0x186432f4d9386d2)) (q (w 0x1c2437a857c9b2b 0x36666d38bba9b2f 0x366e49d852b1271 0x3346d0c0c5116d) (w 0x2e5e0e38b969b4b 0x17326d3c5150ffd 0x173615b82b90046 0x29620efc1df0b8d))) (q (q (w 0xd8a6d4c18b01f6 0x17926d5c217043e 0xff636c81f507fa 0x36b62c485870fa9) (w 0x35a26d7c37f0e31 0x34f26d8c6a90662 0x4041684db3876a 0x2e3a6dac29b0d92)) (q (w 0x20fc41b8749156a 0x36de0f385e8971f 0xfaa6dcc71b1455 0x1c223ddc7d50f76) (w 0x1c9c6954dbb8d56 0x36fe07c81209b7b 0x36ee303860d1b75 0x48a6e0c3b309a5))))) (q (q (q (q (w 0x12fc3eb4dc38ec6 0x1c423ebc6cf196e 0x1d8469c4cb78d96 0x36e26e3c79b1b8b) (w 0x289c38886770e12 0x1824306839d0602 0xa3c51183990c0e 0x1b4c3884399928e)) (q (w 0x36e608089b2873b 0x2422647c741191d 0x170a6e4c2d30ce6 0x24225a2c5c5168a) (w 0x1e9c0808c0b9816 0x372e41a8a4d107e 0x18245ee8203128d 0x81c162460b8c16))) (q (q (w 0x8c411a85b69b9b 0x266c3958a02846b 0x68c52a4dcf8732 0x280c4fa89e50202) (w 0x1b1c2ce8579113a 0x25941b183050a1a 0x1bac1b489810712 0x2cfc5dd82ef05f6)) (q (w 0x182410e86ab03e6 0x266c30382250442 0x1b2c3058a190732 0xe64392899a843b) (w 0x373c513821d1456 0x41c40c421d9406 0x8744a3422187d2 0x8960858502843b)))) (q (q (q (w 0x10021ccc05318bd 0x73415b460b80a6 0x280c396899a9033 0x288c3658711072a) (w 0x36ec304821d0cb2 0x251a1cac60d0c0e 0xe54515460d8602 0x1834391899a872b)) (q (w 0x87432c8a23072a 0x10021cac6070c12 0x182432c460d809a 0x36d210ec21d0c0e) (w 0x874511460786d2 0x182619282b8843b 0x243244ec0f30241 0x31f24a3c0cd0772))) (q (q (w 0x33449549658772 0x3d407f87409257 0x289c3938a029303 0x372210ec21d072a) (w 0xe56080803d0076 0x266e0f687570ef5 0x21424f2c67d0a09 0x27d62c5810514ba)) (q (w 0x882501c1070e71 0x9742eb422183d6 0xee45594a1984aa 0x36c43398b589447) (w 0x2d3a513c749156a 0x354a515c36903ce 0x2ace360818b01f6 0x26043a083e909e5))))))) (q (q (q (q (q (q (w 0x36ee1de84d098bf 0x28c24580870809 0x153c2184087885e 0x18dc3698b3e9b93) (w 0x37463948a049b9f 0x12d4289869b09a9 0x229c41b8ab51ba7 0x375e55a8b6c9bab)) (q (w 0x1f1c220896507d5 0x36ec22049658e82 0x376e395893e9bb3 0x24cc6eec2df1261) (w 0x161c49f4ddf9bb6 0x24d462f8dbb0882 0x12d4484847b128a 0x378652681011b4e))) (q (q (w 0x233460fc37d183d 0x378e2c2893f0b16 0x23bc3698c6b19d1 0x25941f183bf119a) (w 0x161425a890908f6 0x37844a18de3129a 0x1a6c28980cb017a 0x2ad46e980c71156)) (q (w 0x369c49a8945106e 0x229c41a8a4d0202 0x378c4a689230d82 0x22ac1a88de11286) (w 0x374c06380cb017a 0x29346ef81011b4e 0x229c41b8835156a 0x1b0434d8ddb1266)))) (q (q (q (w 0x6ac46f49658a26 0x37760808ddc9bbf 0x10de21b84390b25 0x377421ccddb1265) (w 0x11ec39b87f48b27 0x1c5414b839e8feb 0xd441208bff04fe 0x33c410e81ab06fa)) (q (w 0x10e449f858b119a 0x22ac2c98da70b0a 0x20d45268dd5018e 0x25944778941114e) (w 0x8543d5427f8d82 0xd545f442978682 0xf74220434198d6 0x3fc07a8981078a))) (q (q (w 0x73c15a4351874a 0x1c9c4a44439865e 0x2ad46d1892e8b27 0x1a6c13f88a7106e) (w 0xe0a13fc513096a 0xf7469e438384ba 0x360444243dd8776 0x1814301882c8f57)) (q (w 0x18dc2d689be905b 0x31ae36b82dc92cb 0x2eec653837911f5 0xdfa6eec21d0dae) (w 0x378610e837911f6 0x18642e34c6b98d6 0x15cc2cf8c6c9bc7 0x504191817b055a))))) (q (q (q (q (w 0x1bcc1ac839f193e 0x284445e88e1132a 0x259a636c21d122e 0xf720dfc8ad037e) (w 0x2b921dac3b507c6 0x1a0c5f48b3f062e 0x378c2e181c5047e 0x1bcc5ea86190d66)) (q (w 0xde45f943dd843a 0x25ec4ca8ae58dae 0x25b45ef88d29bcb 0x1b4c2d68c709bcf) (w 0x1b5c1bc871298e3 0x253c57289509bd3 0x37b634185c29bd7 0x78a5fbc10317ed))) (q (q (w 0x16b42e14def8c4e 0x28fe10e8a3e9be3 0x2e42113c21d044d 0x8745a84b91843a) (w 0xd2610e834896a3 0xd0a316c21d0c59 0x8745e34343843a 0xdfe10e837e978f)) (q (w 0x2d1a41cc21d1071 0x8745f54b47843a 0x2610e800897d7 0x4a007c21d001d) (w 0x87448a4013843a 0xe8610e83a0922b 0x2b125f1c21d17c5 0x8746404ac5843a)))) (q (q (q (w 0x327e10e8c9e9903 0x33b2650c21d1941 0x8740af4ced843a 0x360e10e8d8282bf) (w 0xa0a653c21d194d 0x8740614283843a 0x18ee10e863a8187 0x2e5a6d7c21d1b5d)) (q (w 0x8746cc4b97843a 0x254460f8960843b 0x31c448d4c1f919e 0x36660e38917124a) (w 0x37ce16f82f5110d 0x1e1a423c009108d 0xba44194df586da 0xcfe11a833e9bef))) (q (q (w 0x20ca6fccc1f12d5 0x25826fdc0090026 0x4c4154bc99792 0x4c00788409bfb) (w 0x9fc4414dff8012 0x380638e88a284ff 0x2f41de8c5f0881 0x338c26a84d11852)) (q (w 0x144c360869b096a 0x25f416f89969853 0x1b4c31b8c9698bf 0x380e1738982992f) (w 0x317e62f8c97133a 0x303c0d781ab10c1 0x317e3938c5e981f 0x317a64bc5a30249)))))) (q (q (q (q (q (w 0x11044c084f307b6 0x338c2688c29077a 0x20d455a8bed149a 0x1a6c25a88a7106e) (w 0x16242c285130d82 0x2fb613f8e010b0e 0xef43dd803d192d 0x2e1c2688c291212)) (q (w 0x20d43b18ab5149a 0x404453883f106e 0x2fb416380851c02 0x1a6c25a85890b0e) (w 0xb241c1403d8a26 0x1c0c30a8bf50f0e 0x1cfc15087a9067e 0x16ac1f487d10e66))) (q (q (w 0x290408082c7010a 0xbcc4c9433f909e 0x30a201ec27f007a 0x20dc41a8ab5149a) (w 0x1ea6179827e8707 0x29345c38c29077d 0x229c41b8835156a 0x144c36084b514d6)) (q (w 0x1eee38e896a877f 0x38046ea8a6b819a 0xb9c4a74bed807a 0x20dc4534bf5819a) (w 0x2fd4614c4d5156a 0x1a6c25a8ac317eb 0x2f2262fc27f0a26 0x155c38a871b067e)))) (q (q (q (w 0x25ac4678c3d06fa 0x31c05e83bd08f6 0x13542688909019a 0x2ad45268b0d19c6) (w 0x20fc41b88350f4e 0xb1c0428895114e 0x1b0434d84b518be 0x2fb401e85850a26)) (q (w 0x3345848cea867f 0x1a6c4a888891613 0x248c66284d49793 0x2f6c5588837156a) (w 0x228c4428ac30536 0x12d4289869b0386 0x248c1df8bf49247 0x2f2419f85910b1e))) (q (q (w 0x1a6c25a827f007a 0x2ac201ec5130d82 0xbfc4a6433f8536 0x24fa2c8c03d0e3a) (w 0xf42c8892385fe 0x16466308992807b 0xcfc0dd403d807a 0x2a2e5458c4c9563)) (q (w 0x1c54616863f178d 0x38025f6c37d051e 0x1ea444a8a6b94d6 0x4c007884697eb) (w 0x317e066895c908f 0x30a43d48a6b17ea 0x1ea6289869b096a 0x2f1c60c86530b85))))) (q (q (q (q (w 0x1c5433b86830c7e 0x24fa535c37d0682 0x161453588cd0b16 0x22ac0d883b311de) (w 0x24bc67481b181a2 0x2ad426a84d114fe 0x25344a088a7106e 0xf4289869b096a)) (q (w 0x18742e3403d8f52 0x20fa5fac1d914d7 0x346fb4c979af2 0xf2662c011000e) (w 0xf62c887a905fe 0xbcc4538383183d 0x37621c1c27f0f56 0xcfc41b81bb156a))) (q (q (w 0xe0c066888717b6 0x214289869b096a 0x161c61486f31bd2 0x1a6c25a858b0b12) (w 0xe0e2c2803d0a26 0x25721dfc58f077d 0x164613f858f85e6 0x16443d4c0cd1129)) (q (w 0x355a1c1c3831baa 0x21f4068887b17da 0x161413f88810f56 0x1c9c0df45918b16) (w 0x31c06682f312be 0x30a4379827f0b22 0xe0c289869b096a 0xbcc62f41bf807a)))) (q (q (q (w 0x12d40df8c29112a 0x6fe13f85130d36 0xfa422081bb15c1 0x13444a18a81077a) (w 0x2ad458686d30c62 0x20dc41a8bf30e2a 0x12d446688a706fa 0x161428986c10d36)) (q (w 0x16242c581190386 0xf40df82ff0b0e 0x144c34d84b51852 0x2400987c48707) (w 0x6fc1c189228b23 0x24bc0d885928707 0x2ad426a84d114fe 0x12d44a088a7106e))) (q (q (w 0x2b520d8c5130d36 0xbfc0d84ad5835a 0x6fc4918383037e 0xecc02a84308363) (w 0x24241da898d07b6 0x144c34d84b509a2 0x10c20dfc989017a 0x4940d0886d00d6)) (q (w 0xf6c1da898d037e 0x293426889090766 0x20d40808763156a 0x229c4b6883f106e) (w 0x153c6ea80bd05c2 0x1b7c27284cd0b0e 0x222449989890d36 0x12d436085131792)))))))))) (q (q (w 0x2faa0dfc1b11326 0xe1c6a84383998e 0x248e393899c876b 0x248a5e4c387044d) (w 0x11041de899507ba 0x135426881bb0766 0x229c41b833f156a 0x16242c38ae11586)) (q (w 0x1614289869b096a 0x4640d88989007a 0xa9c49b403d837e 0xf44c941bf8d0e) (w 0x3d8362 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(20,7674638256168252850309),(23,972891882211819653),(30,36573917221512752847822912),(31,108203214755541699262603271),(37,6494006103054195196039),(40,9076798003793396162695),(62,72845344589573134576918664),(65,389300641935207681905832873525591345864708),(66,1491011),(67,38219645829515324900525405569062936712),(79,1121527164602957921),(83,28317910111549796070685366212282779530186689921028),(84,130869245464505973024653331),(92,14942159953224739758086),(97,981897982156251301),(107,1031441426146336915),(113,7969952822025031950489),(115,7859209291242790887558),(117,954862087519273109),(118,1085494517548196002),(137,9076798003793396162710),(139,963859941059395735),(159,8523368650087397916807),(161,11363757332347545362452),(167,9002984002601856114836),(168,1040457421494231175),(169,1121523315305422983),(175,65894390187793823386845316),(185,86441664383096057816621070),(186,8449581680390569533588),(193,132506990534832),(200,711654512695975969),(221,15089819494550180372486),(222,8523364151435908554902),(223,76472749309785218502516894),(224,9003074083391570157741),(225,548888),(233,1315079681447600132),(234,1315106069726666756),(239,1062975419295572101),(241,810742502202318980),(242,1026915284316102788),(246,1324114368627269638),(249,139104932954300),(251,1071983720276615343),(252,819750800968704134),(253,1035923583082487942),(254,1035927981531652230),(255,9335137998565105508521),(266,1806001728584532012),(270,76473634974183186220163234),(272,7261949424761318277199185171636231),(274,8191327264457341788313),(275,102266259734690),(279,3969690553638714945877731433676775144420655140),(281,307042983687519092713074475045),(282,107598678058756990325727277),(288,1139543212245295261),(294,108203214755541699464142895),(295,86441664311034065799340054),(296,132506655113406),(297,4464598511229095051300),(299,11437512780695877312527),(301,11363739315200122454036),(303,126941269622481847775969294),(304,1035925232349929606),(310,131957436235919),(319,6198790622437203173461),(321,869296994543542434),(324,14647012062339038109700),(331,307041168638452088749129302044),(334,419247152002633912475140212974032112369668),(335,8449581680390435315848),(343,837769598330101906),(346,1387141674136010772),(350,2352908082848419961259257281806348),(351,136905640345652),(358,1396149973036613654),(362,1396220891536605206),(363,17282053251296826546188019068156821526),(392,132505044328624),(394,1270082716897075218),(400,1139543211305722015),(416,609139345300262544577746165917),(417,869298644079460514),(420,851279847053607069),(424,17614299407966004495187798652459606020),(429,3481969),(430,139104395632813),(434,1135012671898681500),(435,136905171460322),(447,105015642783906),(449,75566940609488156049555615),(458,6937351642939786918192336760545287),(460,9076770979996205637767),(462,137454927274174),(464,76473450421186150228312223),(468,2271773491464582780496249394085892),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(474,132506050748575),(479,164714279970299057834496988511689618219033),(481,11953868503918762827780),(482,247610980104290664207699984388),(491,954875284611965060),(492,1026937276964839556),(494,1139543212245631172),(501,12027736546106405347334),(502,446504633550722664533097488588155801600025),(510,1040455773166313607),(511,963883583378350214),(512,1035941177416278150),(513,1035945575462789254),(514,1035945575865442438),(520,2393557084698662332589892580884502),(522,1032478869355459468289500438581),(523,103669226351078687398985736),(539,1576312652513779742),(540,11363649248705133256724),(542,8892362086054467592393),(544,15053020595190753755202),(546,923326993851793540),(548,4464535452037144559636),(549,932334193106534532),(551,9003042556543501901988),(552,986377388634980484),(553,1080962873125511220),(554,119860593524899),(572,108203214755541699263078479),(585,71939277558301698171330705),(588,123314603042287727034376258),(590,9224218816401206665373),(594,1080973868241920017),(595,277323052425788736680180654084),(613,981902380739747986),(617,1531272257522401300),(620,3481957),(621,1842030525603495980),(631,12617996333166656798742),(634,10367493556174091501590),(635,84628054328761381772509201),(641,999917878962077846),(644,972895730502197383),(648,287233524912152366926663327752),(684,106389051204313616998465563),(686,15385107004170954899476),(692,11363716799950899027988),(694,1085497266528592041),(703,16913170588),(705,756691605327175767),(711,106114214264884),(712,981897982156013702),(713,131952670613601),(717,9224480054319941140686),(727,15436906723),(730,68916741666351189388239046),(739,129757741613220),(742,51177630844841242047513453179290402822),(748,13909241365938074451976),(749,9076883578782177681577),(750,107598678076773038303895588),(751,132507124736176),(755,130857387475110),(767,13134604256868827963428),(768,1648379043718479918),(771,11437841561061196996633),(772,11364045593509888409620),(773,1035941177416278183),(774,1035941177416278159),(779,13429788193594314162220),(788,2531609),(789,1080994217999302828),(790,76171329727819428086251716),(791,1135037413527748780),(794,11363577185613537116185),(797,9298244507668705575084),(805,1080995317645164718),(816,1396180210076278806),(826,130568490055422470280331314),(838,139104060145843),(884,129757741613093),(888,12654997893409333985302),(895,1085497266461343919),(906,15973728446),(907,9298185943824139460677),(921,1751936540138848260),(922,217903744076384856869003640854),(923,1769950938648330244),(924,1787965337157812228),(925,1121526064957112516),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,126034501659974905216278596),(930,15385107023414757572628),(931,900772708005617689),(932,3547445),(933,15237542059880044871702),(937,93696104699460626340372505),(938,3481873),(939,1769972931565568044),(942,2892057),(944,3514649),(945,3547417),(948,3416349),(950,3514653),(951,3547421),(952,3514655),(953,3547423),(954,84628017489329074735357972),(955,3219749),(959,307042983687519092713074475052),(960,84628054391829918900232200),(961,1783483730447679532),(962,14794766178158820032578),(963,1819512527466643500),(964,1121518367436087446),(965,14942340130748496445506),(970,11363577184513824161817),(971,3449141),(972,9335178535360133603501),(974,1026930671908069381),(975,62870636653085369849487502),(979,3547447),(980,684599925623136277),(981,106113073053720),(982,132505111486640),(983,3187007),(984,32038895686789422668677150),(985,1040449724912705683),(988,3547457),(989,1135006070264832052),(990,1080956277666685031),(993,3318087),(994,92368775725188),(996,13208413748962578186278),(998,3481929),(999,3514697),(1000,126035018231867610875183154),(1001,1801508028924248122),(1002,14610298737421724516418),(1003,616563660990074482535658275016),(1004,1819522427433730106),(1005,1026900988382969956),(1006,623995532318581461697774715028),(1008,2810165),(1009,2793757),(1011,7896161325634938413108),(1013,1108016365116547231),(1016,103065206253218178899132484),(1018,1947346557761475259192859433156612),(1019,900800198816596040),(1023,103367511432038939215175702),(1024,3514721),(1025,954843394345042004),(1028,75566866777478066511241399),(1029,1108012517093335079),(1030,13171497734569611378756),(1031,257522057164172478927826354196),(1032,124825944802264998271008838),(1034,3449191),(1035,3481959),(1036,11363937507119301304370),(1038,8892402629995583226032),(1041,864771401797632064),(1044,812122821652252239999162458182),(1045,1134987379439861884),(1046,15237542093418975084594),(1047,1080944183911415920),(1048,963850593599782998),(1049,819735405523927094),(1052,1139516821281816738),(1053,3088743),(1056,1035908187637710950),(1057,684627416702812184),(1058,80273342496864),(1059,981897982156111924),(1060,26296534901074886576562205),(1061,1117012568181407864),(1063,3416445),(1064,11437373174605322534943),(1065,3121461),(1067,136905708183705),(1074,13208413752811003355174),(1079,1085473625686139025),(1087,1121528813870366817),(1093,1085494518957400233),(1094,1040457421293019305),(1102,84628054247696588479823891),(1107,1693419987324821589),(1113,1099008066820137156),(1114,8449559153044570308740),(1124,9187518998432538239112),(1130,1139543212245663940),(1131,711649014467035166),(1142,1139543212245352635),(1144,9224493560170953719986),(1146,139102650753183),(1148,3579051193653321211912),(1150,7932955736241568268438),(1151,299617156656059775173943246868),(1152,824256599485046934),(1153,76473560916982665657426068),(1154,99135754568056224505602065),(1156,103366404595866019574505497),(1158,126033763704625420093005844),(1160,9335169511116435325048),(1162,9335137990865302495394),(1164,9150490364358582894712),(1166,116561655931045),(1168,132506990731440),(1171,9335133491666339160270),(1173,2454463747326441790823180771172377),(1179,76473634888614243275817118),(1187,1032472521387962221729939890201),(1194,8855464075059792781364),(1202,132506655170758),(1207,71637267500358471861739718),(1208,8855464076159304409142),(1216,15089828501747556081668),(1221,1080989268317249641),(1229,32040297616812779986280454),(1233,84628017489329076144701465),(1234,4464580491881843695638),(1235,1022571721747150195846537592854),(1236,1080990362527146085),(1238,138553766912117),(1240,125356406153333),(1241,124825059259460919339827222),(1242,8412616116501197168692),(1243,981901280825409620),(1244,9298185943824139755625),(1246,72241804197143180798927044),(1247,130857387704518),(1248,287228385649131817761157406740),(1250,1116972980930379896),(1252,72846304058972241673920674),(1266,9076901588234093125782),(1274,846844682201284956692020650015),(1281,119989097627488584571437060),(1287,1026940575633997924),(1292,108203214755541699262930991),(1297,881448370657337257603008897060),(1299,130881604954204582743285789),(1301,11437841605045889982517),(1303,138554572218465),(1305,954873080286290009),(1306,103366958043230825345597513),(1307,103366958043227526810714191),(1308,8855473083358559150134),(1309,117661972242521),(1310,1139547059461750812),(1311,106115691282594),(1312,3416421),(1313,232759326963731751916120752136),(1314,3579060201952221798408),(1315,12618009843414641926169),(1316,11363577188362450542617),(1317,972895731106570438),(1318,3383639),(1319,3383607),(1320,217896187293743957622208512008),(1321,2393542229418190921537392270819348),(1322,2393542236369772647757286555721750),(1323,15973728467),(1324,2393557092557860909331686183059476),(1325,84931392682915844300881942),(1326,12617996333166656643094),(1327,11437512784544503603222),(1328,11437373172956055117855),(1329,35062649189963331958652948),(1330,999917878962176150),(1331,972895731106177177),(1332,73751411787513494880026761),(1333,1085493417432424612),(1334,103366367693365725098336287),(1335,7969952822025367494789),(1336,93091568025196665124397081),(1337,11363568183911840456729),(1338,126456656355462),(1339,10268639296),(1340,8744567407048492089396),(1341,8744711522236567945300),(1342,134702322122872),(1343,12147957824),(1344,108203214782563847118823494),(1345,8006697641899207491636),(1346,8006751685094735937600),(1347,977347095474798616),(1348,10268639284),(1349,103064726547790922779271190),(1350,9076838540038265970854),(1351,11400380605617169367072),(1352,7121159369465303056526),(1353,8892186424225972928654),(1354,136352395108472),(1355,103669669072943054303297556),(1356,36573474423088291454156820),(1357,16980582616),(1358,11474397264393022095380),(1359,12147957880),(1360,977365238222061640),(1361,136905574113496),(1362,1098997064388100192),(1363,977365238222078024),(1364,1126036810940031135),(1365,255046176938117856474140295190),(1366,2548021),(1367,3088693),(1368,67964427970828144869076334625006460949),(1369,2454458795566284658307629215588372),(1370,3416405),(1371,12581116359116721881120),(1372,132506654916774),(1373,8006751703236677795904),(1374,105563384447030),(1375,12953264182),(1376,10268180534),(1377,4295409688),(1378,76473782548131927001776290),(1379,8053587992),(1380,2352969988615760613352108355387404),(1381,299610809426558417093825658900),(1382,12147228696),(1383,139104597409980),(1384,8006706667240404090934),(1385,1026887242541228128),(1386,869283249036443676),(1387,93091568209844249846513669),(1388,106113342316572),(1389,85772175147036),(1390,106113476534302),(1391,954869236693827668),(1392,10268180532),(1393,262470492037476332793191841836),(1394,139103120662711),(1395,1085498914319466658),(1396,76473450484224450920579234),(1397,626473226745224938658159001762),(1398,7933005284632488460420),(1399,1139543212245254319),(1400,972890232944377992),(1401,3416373),(1402,92919001186358),(1403,10367592619970448998420),(1404,2793781),(1405,12581201904967103053844),(1406,217903139613466041255649902612),(1407,217903139613466042355362856980),(1408,2924885),(1409,8523373159735077953688),(1410,3514709),(1411,725165861937872926),(1412,2454463750953809558997573208285209),(1413,9150539889658148102169),(1414,3383655),(1415,1139543212849668304),(1416,1139543212849668272),(1417,105564391481441),(1418,344407298648350289697609408256735699042324),(1419,10268639328),(1420,1139543210835943593),(1421,36572293687334791498874900),(1422,103367622126017478889357334),(1423,26297272838392927807021076),(1424,136904701575381),(1425,9076897086833690296498),(1426,136903560208470),(1427,232759326963731764562383650841),(1428,1031448573777617060),(1429,136899398647832),(1430,7822320306140880773172),(1431,7822320290747717984280),(1432,954855486489567305),(1433,10367606130769331109908),(1434,11363716812595618291732),(1435,1121531563521777865),(1436,136904701550793),(1437,1878091758349754388),(1438,711652310518341665),(1439,139104731644126),(1440,100067437764742),(1441,262468981064678267941168398340),(1442,73753182891143742128226472),(1443,1139514621721690274),(1444,11363716799950899028004),(1445,2793801),(1446,9335151505515361181892),(1447,11437512784544503603238),(1448,1139514621251829917),(1449,3514711),(1450,2810167),(1451,76473634987712128990462130),(1452,12544182333624451244061),(1453,8892402620099441590445),(1454,8412616123095850721344),(1455,136903560536150),(1456,864791192402665526),(1457,136902151159862),(1458,136905708314840),(1459,136903559659584),(1460,1121513963348828246),(1461,103366625961301253502320695),(1462,12544308436063620866068),(1463,1135039060378394688),(1464,8892402629996254404805),(1465,132507124760749),(1466,131952670646369),(1467,1121523316177813670),(1468,75566940623003356736667826),(1469,16711868629),(1470,11474298200596664598550),(1471,1130526116379476126),(1472,1121515618522431560),(1473,138000387637410),(1474,711647912471830561),(1475,12544240882069076066377),(1476,810733700538114069),(1477,15348087403687419478024),(1478,103367511405016790554009622),(1479,113945538539667400341880852),(1480,9298244511516996272300),(1481,8412616116498780954676),(1482,8412616117598292582454),(1483,1040433780048076967),(1484,1139536614974136484),(1485,136902151143476),(1486,102265185853586),(1487,122609909481630),(1488,17281748995341499459303909360840900616),(1489,71333560125763489279221905),(1490,13208332683068834390054),(1491,864776896871931929),(1492,26599504284276740992450580),(1493,12581075792630986752020),(1494,292188911588502819581324345364),(1495,287228688618555550912372457492),(1496,2352977417163207073074155171774472),(1497,73753182891143744275939525),(1498,12544673243026667774034),(1499,9224227824150620070042),(1500,11437373174605322436639),(1501,139104731644094),(1502,6715326459403781218327),(1503,963875880957648982),(1504,1080963972637138998),(1505,136902084042816),(1506,84628054238689389224984581),(1507,869298643609600157),(1508,860289794953199775),(1509,102762421305909871135719444),(1510,1544801199621595221),(1511,108205022599515166275854434),(1512,13909268418326325411862),(1513,1085494517749522601),(1514,1139548160853319868),(1515,1108012517093875847),(1516,135255903985854),(1517,13872496542763149099063),(1518,130857387704486),(1519,139103120580767),(1520,12544348968460132958228),(1521,9076883582630132850850),(1522,9150485846462082768921),(1523,232759024658503399257558917151),(1524,9076883573833838461090),(1525,9076797979051431313567),(1526,72845971855437782504956061),(1527,26599504284276740992434184),(1528,136354877857879),(1529,139104731513022),(1530,1085493417432424617),(1531,11437512798288868728851),(1532,56494542842846765144636671431842775044),(1533,139102650876063),(1534,139103120842942),(1535,139103590424749),(1536,106115690315806),(1537,84628054382804577703632915),(1538,9150589481488167305336),(1539,9335169512215812751480),(1540,2352977417162469306897847113949204),(1541,56830784658962734433899197080849817622),(1542,139102650900639),(1543,725166955476254736),(1544,76473708774682374568378488),(1545,972895731106570441),(1546,886400735498763035597402202185),(1547,981897982156210240),(1548,869298093987987615),(1549,869283249304879120),(1550,93696104730988573316341785),(1552,107599010140684363347304516),(1553,869298093987987519),(1554,7969961827575153287318),(1555,1126030763626258622),(1557,1139544862318100653),(1558,869298093987979421),(1559,9335151503865019818162),(1560,25390246441303524251942918),(1561,9076798001594171465878),(1562,846786653651262990050518048787),(1563,108312969494662),(1564,1139542110049312935),(1565,20106967047813607907204522087234658329),(1566,262472306053458110236139733022),(1567,1004420927289032734),(1568,3456759802610970293228846808983953707041439748),(1569,108203214755541699263193167),(1570,2454463750953809558968432324689928),(1571,1126035161202802847),(1572,139102650818719),(1573,7932964710997578661918),(1574,103366958002694580072947734),(1575,1135029716073283614),(1576,132506654998704),(1577,107598678076773038438522948),(1578,139104060186805),(1579,1085494518957662409),(1580,999919528229519510),(1581,1135043453593198689),(1582,117659958976631),(1583,810700715189280789),(1584,138551350992993),(1585,76171551115762211568451614),(1586,13245307245357341409368),(1587,139104597156028),(1588,4949442797771027124376360593703044),(1589,6752310066280509128768),(1590,344403642459951619849749384477286345195548),(1591,972888033719287889),(1592,132506655170726),(1593,9076883578784056795311),(1594,981902380337037398),(1595,981897982155882520),(1596,9224480049371601682607),(1597,9076798001594171441302),(1598,12544308437712955416644),(1599,1139547058992291960),(1600,9076883573834039787682),(1601,8892199942722308792465),(1602,136353804632183),(1603,106389051217824415813787680),(1604,9150670547930928717944),(1605,846786653540582525608260788249),(1606,8892402629995650343087),(1607,252563344724350999821138575364),(1608,977398225181523992),(1609,1130538762374013094),(1610,30830043577577798159613956),(1611,13909236878833135034399),(1612,74357830236838558336041119),(1613,1004420928631373854),(1614,1080990362527146057),(1615,1085473625552068770),(1616,9335137974922920763554),(1617,84628054130599149541924872),(1618,15348127970173154623520),(1619,1139541559890772130),(1620,1080983771162443888),(1621,881448370804924729788667142221),(1622,8486529194685113376822),(1623,968391031363379333),(1624,7969930301278451204229),(1625,68916741666347340694356100),(1626,74357461319984127709347974),(1627,137455665529022),(1628,73752444949314404689027219),(1629,138554572021825),(1630,138554572800097),(1631,1080995317645164735),(1632,262463237744553761983627837444),(1633,1126035162947633327),(1634,106113812078646),(1635,1126035162947510431),(1636,16712106200),(1637,7895918079571503816727),(1638,2048741273107694250538638344658964),(1639,102763306749625409193877529),(1640,1117002665260949529),(1641,93696104744499372198453273),(1642,69520282076803788751044742),(1643,11437445232199360462895),(1644,93696104915636158038458375),(1645,21763099804354644795244548),(1646,120411020517574),(1647,1108018014988288198),(1648,139104932970718),(1649,12544240882069075599365),(1650,69288362302276580421335814387041091588),(1651,9187451443338951557268),(1653,13872496543862660726837),(1654,1085494516742758562),(1655,1085493418237993136),(1656,138549740380257),(1657,74357129233564152391721113),(1658,1080989266169765993),(1659,63778253305456582278062212),(1660,136350717157473),(1661,12544321962255732875284),(1662,103367622112502831582208031),(1663,1035937876733272169),(1664,138549740314721),(1665,131952670416961),(1666,1099008066954502308),(1667,1121526065091354820),(1668,138549740183617),(1669,9076770979996407218326),(1670,1121515618656649288),(1671,959366237707739270),(1672,1085498367919128657),(1673,12544240880419002884121),(1674,103366958029716727928528918),(1675,1121527164602982497),(1676,19608344260406572436277187413438677014),(1677,119860996202652),(1678,139104932839614),(1679,12544240882069075992596),(1680,12544240887016878317588),(1681,232759326963799318555384815636),(1682,232759326963799318555384848409),(1683,3088695),(1684,75566940623003906559590578),(1685,119860593524832),(1686,6937351642940008283642415571984406),(1687,124825059259460919809728537),(1688,9335133426783810166805),(1689,9224493565118823252187),(1690,1099005318040944804),(1691,3579051193653321211926),(1692,84628054238688839737745430),(1693,1139543212849471689),(1694,262470492037476332790507159556),(1695,84628054238689389493559318),(1696,84628386437726844896854036),(1697,1139523965959733272),(1698,2352977417163207235222985291218964),(1699,139104194404535),(1700,9335151512112632447140),(1701,93091900179186579986096153),(1702,15385107008019447037972),(1703,287228688618555566307414523933),(1704,132506050871471),(1705,2454463750953809558968432324689940),(1706,12618469214426132832278),(1707,1080947481573597208),(1708,1139545961829621919),(1709,127008761307337),(1710,137455128600798),(1711,14027448510),(1712,118211795476633),(1713,881448370657337264749968695332),(1714,7969930299079226892441),(1715,16711876821),(1716,93091568137790504300855325),(1717,7121298999746992775313),(1718,1067452079008948356),(1719,933442456991607486040481513494),(1720,1139545960554815687),(1721,93998336402091954316001318),(1722,132505044238495),(1723,93696104730988573517668377),(1724,15975272215088604815391),(1725,136905573990615),(1726,12544222866020157857817),(1727,139104932790487),(1728,12953493528),(1729,75264155684704446714396840),(1730,136905372786914),(1731,1031442526463664276),(1732,103367511535625029246705686),(1733,139104194715838),(1734,139104396042430),(1735,11474419814281224454232),(1736,137454457438398),(1737,93698872323617310477033496),(1738,1139543212245516464),(1739,76473561164699339545084060),(1740,89617714692196),(1741,954873083440341017),(1742,16711852233),(1743,11400610303493494423572),(1744,7822122094977765023765),(1745,102762974708232082422145049),(1746,954848886466486293),(1747,103367511432038389324652566),(1748,2393557092557860909349828527595540),(1749,864795044384989340),(1750,119687567288493311217205314),(1751,75566940595977357905723554),(1752,11363577191111095369757),(1753,17614096571487847391846150224063021060),(1754,11437373172956055117849),(1755,9076870067985174806567),(1756,124825059259460919339827225),(1757,102762974766780527046967373),(1758,981897982155628657),(1759,84628054247696588882518036),(1760,1531332181107580948),(1761,15975276698345052209160),(1762,129660541019333776495550486),(1763,93392766430894901254365206),(1764,614082944839222818653569482888),(1765,933442456179874167462123986969),(1766,73751411787513495417069716),(1767,139104396042462),(1768,131949516292161),(1769,1531290399598616596),(1771,15385107023414891814932),(1773,11275280449),(1774,1139541559890772032),(1775,869283249305419806),(1776,105015642783808),(1777,1139543212245418148),(1778,9335079444064575684662),(1779,9335052405971721043998),(1780,137453853221047),(1781,9335052399374651277364),(1782,1112523264218669252),(1783,76473302878739515617616004),(1784,1099008066954502340),(1785,106115019227160),(1786,122105418783589787358388268),(1788,67102024374980887817125918),(1789,8043708269823003770934),(1790,76170370343991457789018236),(1791,1035947774888738918),(1792,1134990677102043160),(1793,1080970024783314998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c64a780cd110d 0xcfe43e80cd119d 0x248e28984b51561 0xb8e17182e104fd) (w 0x37f2558c72b0079 0x282260fc009001e 0x2ac401e8c298e3e 0xc9c197878699d3)) (q (w 0x376662f88949bab 0x22526fbc63f168d 0x381601e8dfd8e56 0xd7c3438a691b91) (w 0x273c46f88bb0706 0xd7437986b71226 0x24241ed847b077e 0x1b7c27284cd12f2))) (q (q (w 0x20d4526827f0b0a 0x135406380b7170e 0x20dc55a84d10766 0x144c34d84b5114e) (w 0x38143958dd10e56 0x31da1dfcce9007a 0xf744fe4a698c4a 0x1cac67485851ba2)) (q (w 0x20dc55a84d10766 0x1a6c25a803d114e 0xefe17183bf0a26 0xefc17c8ab1127d) (w 0x38162d585b8877f 0x259a703c3870e29 0x2212704c89f019a 0x382e5c4887b01a2)))) (q (q (q (w 0x38364af80cd112d 0x31e6369838718f1 0x27fa707cab112f1 0x2a04708ca051b9e) (w 0x11fe2c2847b08fe 0x155c3e885ab1c21 0x21442c2847f187a 0x2c3467486c10e52)) (q (w 0x248c3fc8437106a 0x20dc55a84d5010a 0x214425a85130d36 0x20fc3d38e0f0536) (w 0x27f4558803d114e 0x10de55883bf12ba 0x257223fc6310e29 0x22ea2abcab1077e))) (q (q (w 0x37b41c147f9960e 0x1bcc502861917ea 0x248e46f89130d66 0xa6c428893f0e52) (w 0x2ac470784370aae 0x20fc3d38ce90b0a 0x20dc55a84d10766 0x144c34d803d114e)) (q (w 0x15cc6954437896a 0x22ec31e857b0aaf 0x13540688ab1940a 0x25744538837156a) (w 0x144c34d84b5167e 0xefc21b872b0dae 0x1ca42c2803d19d2 0xbcc4b6403d807a))))) (q (q (q (q (w 0x12d45e68908877f 0xbe449f44378a26 0x2f3638f8992960f 0x30f606a80dd1089) (w 0x33a613e8287044d 0x3ec69c4e0f841e 0x2b540d388d29c23 0x135c1e08ce495ab)) (q (w 0xbb44bc4ce5956a 0xbfc4c94e13927e 0x3ec0c08d529c2b 0xba44994e178d82) (w 0x1eac4444e1985da 0xefe17183be8f57 0x253c70dc2e712a1 0xefe395827f077e))) (q (q (w 0x2b0c584c69b1611 0xefc28986c1096a 0x4044d243bf8e56 0xe7c1478d569c3b) (w 0x9fc38e88a306b2 0x2d6443d887d0356 0x364c44484b50a26 0x26943d38ab5020a)) (q (w 0x1eac5ed883f106e 0x3874289869b1112 0x9fe01e83bf0e56 0x101424384890e1d) (w 0x2eec24685a0877f 0x15cc60b4d5797e6 0x123c00780909b27 0x1f54548817b0aaa)))) (q (q (q (w 0xa0464f83bd0282 0x21bc1cf8bd518da 0x28dc45583590af6 0x3634497894316b2) (w 0x25344a486f314fe 0x9439c871d0e4e 0x1a6c25a84d509a2 0x23bc08c81c30a26)) (q (w 0x23340d6837d149a 0x40c0838ab51266 0x20dc41a80ef020a 0x9fc56088a7134a) (w 0xbfc13f4025807a 0x9945a34091804a 0x12b469d87090cbe 0x305a0d6c6b70c3e))) (q (q (w 0x196a3eac5970b3e 0xd2c5a38ce90c7e 0x1bcc30f870908ca 0x12b46c94a7f8d6e) (w 0x2a46036842f0952 0x2d74097820b1bc5 0xf6c56a8a910a96 0x13b405b83b31162)) (q (w 0x293426a84d116b2 0x229c41b8835156a 0x2694077810515c2 0x13343938c61133a) (w 0x1a6c36f84b509ca 0x9fc56085130d82 0x960488025007a 0x24009800f0029)))))) (q (q (q (q (q (w 0x2ae45158d8c8123 0x96395802484ff 0x28ae36986451775 0x944ae82e312f1) (w 0x2a4470e88949523 0x34aa548c025007a 0x2a42560c5970b3e 0x944ae8025160e)) (q (w 0x24fc17389929523 0x12d4584889495ab 0x9454885130d82 0x2c2670a893e960f) (w 0x31b60128e13160d 0x11043e886ef0f0d 0x1bbe1f385ab19ae 0x384e19781cf056d))) (q (q (w 0x1bbc4ff827f1ba1 0x1a6c25a83bd1c26 0x1d243d388370d82 0xa6c1ed88a7107e) (w 0x26bc069873f0376 0x12a42cb8d2a84ff 0x1ca446f8a051246 0x27f41e28457085e)) (q (w 0x24fc4d783b304fe 0x101c0698a0907b6 0x1bbe193878684ff 0x12d4036827f09a1) (w 0x2ad449f85130d36 0x374213fc8a7106e 0xf8410289ff1572 0x9fc2a589cf025e)))) (q (q (q (w 0x1b7c27284cd016e 0x36c43fc83db127e 0x229c41f87490536 0x31b4082810309aa) (w 0x293427680410e3e 0x20dc41a80ef156a 0x2c1c58488a7134a 0x144c360869b096a)) (q (w 0x965488025007a 0x2f1c0a08283073d 0x18dc1438658807b 0x50600785908083) (w 0x7b213fc00f1bf5 0x29e432c459184aa 0xeec6d9472992ce 0x2f406587408ff3))) (q (q (w 0x269655a8dba9247 0x105e1f0841709d9 0xe7a53cc23103a9 0xb8c4bf4a91993e) (w 0x1fd2171c02512c6 0x48c5598395003e 0x17fc50647f589ae 0x23022ffc1cd03b6)) (q (w 0x2dc06382c506be 0x1cac51487f50d6e 0xa6415185ff0e3e 0x2ad452087d1149a) (w 0x40421b87a70ec6 0x266441f8837106a 0xbe417988a71136 0x144c360869b096a))))) (q (q (q (q (w 0x26ec301843f0c0a 0xb8c0128963128a 0x387417c889a8547 0x25144b182e30546) (w 0x20b441a42a3804a 0x2802171c29b17b6 0xb9c4cc80250e56 0x251415182e312fe)) (q (w 0x1a6c3608513004a 0x31c4504025896a 0x31c44a42a3918a 0x1dc56442e39176) (w 0x19542174437877a 0x2e6221fc711077e 0x2e0c24e45ff83b2 0x1914649449d844e))) (q (q (w 0x7c60f886d318f2 0x2f823fac28d10ed 0x190432d48a79756 0x2d1c383827d1377) (w 0xa8c0cb8bae9567 0x212a583c8a1118a 0x2a2c5c34b998b2e 0x375c3d04a8b896a)) (q (w 0x31b623483d69757 0x1d0263cc64506cd 0x1b2451b84410442 0x319c31581f29927) (w 0x1a9440685b88c57 0x20360218c8e8b73 0x1fca647c7a105a1 0x7ac16b4db39b86)))) (q (q (q (w 0x2c3464942d787d2 0x7a42eb4dc3949a 0x1fc426846338c66 0x37ee35284d08fe3) (w 0x1c6270ac63d1095 0xec64a47198c92 0x31e663c8bea9c3b 0x261264ccc9917d5)) (q (w 0x281270fc02505c2 0xbec70f4e218e46 0x16146ae8a1c9c3f 0x186c1e485c69c47) (w 0x389e0128a069c4b 0x1c94714c2f3133d 0x16146ae4e2b804a 0x2a2c71187fe9c5b))) (q (q (w 0x12d45c387df149a 0x2e1e2cf8b989517 0x34da5ccc38119d1 0x9046f188c50766) (w 0x1a1c6e64e2383b6 0x18f41888487167e 0x2b3c644884b12de 0x275c1af8573016e)) (q (w 0x1a945458b07175e 0x4040d18e231426 0x1bcc17c88a10a9e 0x13343968a2d14fe) (w 0x24a436484b509ca 0x38ac5188a7d0a1e 0x29f60128e1f1c4e 0x38a270fc55f0af9))))))) (q (q (q (q (q (q (w 0x29f617d802514fa 0x2542711c72113a9 0x18fc5c84e298602 0x38be5e383551c57) (w 0x38c64a8872512b9 0x944b4896b0602 0x16b46c24e3394fa 0x18fc38386589c6b)) (q (w 0x38de1a68b5119d2 0x16142c58383119d 0xfcc0074e3991e6 0x15424a842f077e) (w 0x1d8c3fd81250b4e 0x38e46d387f3149a 0x183c31087f10766 0x38dc3848c670ae6))) (q (q (w 0x1f9c36488f3096a 0xbbc4a788850202 0x153437986cb12ba 0x944b486ab1992) (w 0x16ac35284cd09ca 0x2eba1dfc95f12c2 0xe042d04e399712 0x79c2178e0f1606)) (q (w 0xb3402a8495039a 0x1e9c09285a70b6e 0x1fcc3ac87fb100e 0x1fc46d38d2f0766) (w 0x183c2c285a906d2 0x21fc6c28d8d0ae6 0x38e471b83bf0e12 0x23cc25a895f0d4a)))) (q (q (q (w 0x221408087e70d92 0x1bcc4ae82ef129e 0x25a43558cc90a9a 0xefe26684e5004a) (w 0x2d44674863f0e51 0x193437e88f3069a 0xecc2c283dc8e53 0x1ca44568d371a4a)) (q (w 0x1bcc1df85b117aa 0x1f9c080895d0346 0x13942668a89110a 0x25a471982ef129e) (w 0x25a47148a7d004a 0x25721dfc02514fa 0x25a471489670e5a 0xefe53e83bf004a))) (q (q (w 0x48a394c1d115fd 0x120420247e780aa 0x2db23f8c431086a 0x292453ec79b160a) (w 0x19dc34185c895ff 0x34960ee83d11607 0x1ffc169847b1019 0x203614d84b509e6)) (q (w 0xa6c5ac8af91b61 0xee454b8a349c53 0x79c1694a35896a 0x162c1b78be6952f) (w 0x38ce12a87b097cf 0x1aa46a24e3985a6 0x38ee101865c9a8b 0x28c44cf87251c4d))))) (q (q (q (q (w 0x62c5d74e3d804a 0x38f41c58ac69c7f 0x1c845034e41804a 0x26141928a489c87) (w 0x306614782e71832 0x47c28883510831 0x241403b80730ab2 0x5740ac805b0946)) (q (w 0x6bc4628877067a 0x1d8c60c817f0356 0x1f343f4876f0e92 0x135455a87fd0fca) (w 0x1aa450384b5019a 0x169a03bc025077e 0x291c5d883518812 0x23a407d858b031a))) (q (q (w 0x2ad452687fd00ee 0x12d450384d50fbe 0xefc06686a9004a 0x1066173898480ef) (w 0x1062288c4ad0cbd 0x1d8c60c817f1346 0x33426a87e90e92 0x31ba20cc6a9096a)) (q (w 0x2ec42d383db00aa 0x3ec2c5818d148e 0x29343fe841911d2 0x153c26a87df156a) (w 0x133403b89d7140e 0x28c435484b509ca 0x33408c8e3d004a 0x5f203bc3bf1c82)))) (q (q (q (w 0x59c6bc403d807a 0x13545d68baf0fd2 0x3ec06686a9096a 0x1dc7218a2c82fb) (w 0x281a03bc0251462 0x9403b84198a1e 0x2bfa5d8c2ef00ef 0x48260cc0cd0d52)) (q (w 0xbbc4b64c6f8316 0x38f60808bae9af3 0x2344720c0fb175d 0x39161ed842e9c87) (w 0x36d43a2c7450f41 0x1b14364897c9c8f 0x29b45aa88509c93 0x392e18288a294db))) (q (q (w 0x39360c5836f14a9 0x2252727c725139d 0x1dc3928e51860a 0x39563568cc89ca7) (w 0x3343928aff12f1 0xefc35483331ca6 0x36145b74aff9762 0x2bfc0128ac696df)) (q (w 0x395e19d8e329ca7 0x40445385a31759 0x264c3648e53019a 0x12d45d88aff12da) (w 0x1da57fc3bf0d52 0x261a5d8caff1c96 0x162c6d44e5385de 0xbbc71e89869cb3)))))) (q (q (q (q (q (w 0x26845d880cd0346 0x1aa425a8aff1412 0x1ec257fc077077e 0x2ec616982550462) (w 0x2bfe03b830115fd 0x396e1f483e71a79 0x397628a850f1129 0x1de57f8077060a)) (q (w 0xc9c16b81bb0571 0x11043c287d306d6 0x12d457989a50fa2 0xa6c03b86fd0d52) (w 0x1ffa16bc5ab077e 0x26962c5885116aa 0xefc14d82d7191d 0x1aa425a8ce485af))) (q (q (w 0x375a57fc589077e 0x26925aac3bf0d52 0x1d1416849a5820a 0x1d1614d86a9096a) (w 0x1d04394c3c10e51 0x1bc43ff4c8f8376 0x22345268d548de3 0x4844c28bf10eb2)) (q (w 0x3340d18d2314b2 0x33966cf8db0911b 0x35560f583e90e69 0x8841b5836d1981) (w 0x2c341688e13101a 0x1f7c3d38749149a 0x270c35484d10fd2 0x261414d84e5190a)))) (q (q (q (w 0x9425a807717be 0x20361df80d30182 0x2a2c660c72d1459 0x1dc5ef8c850de6) (w 0x1614012858b11d2 0x190c63f4d9f89ca 0x28743698b3f1baf 0xef46d687391aaa)) (q (w 0x3040698d9f101a 0x38a4462829b1386 0x23a403b8bdf130a 0x12d41df85850b16) (w 0xe3c168480d804a 0x135c6a287e90f4e 0x321414d86a9096a 0x23a45ef898509ca))) (q (q (w 0xefc03b85850b16 0x2a433a438f804a 0xdac39c87d90272 0x12d42d582d71aaa) (w 0xa6c03b86fd0d52 0x357466040a9877e 0x1e143b380a9143a 0xef41e08dad0f16)) (q (w 0x12d4714880d071e 0x1bcc2c385891386 0x2f7c4c284e5190a 0x16142c588e900ee) (w 0x1802054c3bf004a 0x287409cca8119ae 0x2c343968a2d1aba 0x13443f487df0f4e))))) (q (q (q (q (w 0x1aa44138441077a 0x40c647829b1386 0x2b1c05484eb020e 0x1bcc5ef8985190a) (w 0x162c2c4858711d2 0x12d427285851c4e 0x944e18077077e 0x23a40828af48153)) (q (w 0xe3e2bd8b8685af 0x355450e86d317e6 0x12d406080d30e7e 0x1e1c5d6829b1386) (w 0xdb447487491c26 0x23143f9836906d6 0x38a43ff86f1134a 0xbb44c28c850536))) (q (q (w 0x1aa401284b509ca 0x22845638077077e 0x19d671380a9004a 0x357431b8d3b170d) (w 0xdac6fa47858de6 0x19141c38bba8f17 0x190c59f47d98da6 0x18dc2ef8b86901b)) (q (w 0x83420b8a1d1aba 0x152c1dc812f00aa 0x321401284b513ae 0x4be27284cd05da) (w 0x1e1c0f3830d1c1d 0x73c3d38cd7014e 0x13442dc87e9039a 0x30439f829b0d52)))) (q (q (q (w 0x383a20bc5ab01a6 0x16dc0f3830d039a 0x1f4430b80a70fa6 0x1fcc3f68e130f4e) (w 0x370c51b8793100e 0x207c000829b0882 0x205c09c40a78b56 0x2dac3f987ef0f4e)) (q (w 0x1554644842f07b6 0xecc1de80a70876 0x1b43c28a1d082e 0x209c3968a2d025e) (w 0x41408388e90376 0xbb457a8c850536 0x1bf435484b509ca 0x3bc01289291386))) (q (q (w 0x30405b80770de6 0xb5a053c3bf01a6 0x34446280a7034e 0x3572053c025077e) (w 0x28d4060ca1d071e 0x2bd2097c6f30d52 0x10e43774139804a 0x13543f487490572)) (q (w 0x28745aa87a119ae 0x1cfc09789d70f0a 0x40c39488e9118a 0xa6c0828e29020e) (w 0xefc35484b50272 0x29c01289c300ee 0x19d456380251982 0x9445080a91c4e)))))))) (q (q (q (q (q (q (q (w 0x1b241b78744814f 0x9457a88a08153 0x69e0688ce48273 0x355a0ddc627159d) (w 0xc362b982d786fe 0xd345a88ce90dfd 0x23b46748182877b 0x330420bc619077a)) (q (w 0x10ee2bd85731096 0x12d409c8e29118a 0x284c4948077077e 0x29e7138025014e) (w 0x2b1a09cc28f1b29 0x2f7a053c025014e 0x261403b838f871e 0x10242534555804a))) (q (q (w 0x13b42d3872d08ee 0x5742c280190cd6 0x2f7c09384391b62 0x1d243b78a4d0ffa) (w 0x1fa43ef8ab50ec6 0x1554462833116b2 0xefc0668077096a 0x944c28e270346)) (q (w 0x39044744409814e 0x12d471381a30812 0xefc05380cd0d52 0x16145ef4409804a) (w 0x10ee494843a88ef 0x162c44644a79426 0x11a42e3455581f6 0x185e30c81cd0b73)))) (q (q (q (w 0x2f7c51682b5170e 0x2d643f4872d0e92 0x23a425388c50662 0x10245098e270aaa) (w 0x1dc01284b5130a 0x10261df80a7019a 0xe343f987491491 0x3346918da70de2)) (q (w 0xe36080829b0d92 0x65c6d886291345 0x68c5d744a78536 0x10240808a070aab) (w 0x33401286a9096a 0xa5a204c3bf014e 0x19d618782318462 0x11de2c5847711d1))) (q (q (w 0xe7c136827b0079 0x1c540d5835917da 0xf61be8bf30da6 0x23a2136c199175d) (w 0x24a42c2858b007a 0xda43fa839e84f7 0x348c378817f0342 0x9b4462835904f6)) (q (w 0x2614642829b0202 0x10244cf8e2705ce 0x12d427280a7019a 0x1dc1df86a9004a) (w 0xc9c66b8786814f 0x1ac0434327865e 0xcbe1828886810f 0x1532377c2ef12f9))))) (q (q (q (q (w 0xbbc1974745860a 0x1f4e3ac8120865f 0x1fbe07f83e9134e 0x260a3facab51bf5) (w 0x1bbe37782ef1b9e 0x31ba403c2ef12f1 0x3ec71f481f81f6 0x22362a686ea904f)) (q (w 0x1334365832f0232 0x29c20386ab09ca 0xcbc05349a380ee 0x165c2cf827e865f) (w 0x18dc69d8e43146b 0x68c25a86ef1306 0x1bbe39682ef12fa 0x33440382ef12e6))) (q (q (w 0x1aa403b80a71346 0x2a0251bc32f077e 0x2ebc57f84eb1026 0x161459f86310fde) (w 0x1b2c40381a3096a 0xcbc0668a370d8a 0x1dc1df86a9014e 0x125455b84d48fdf)) (q (w 0x2ade37983831632 0x6e4217804d02ed 0x834234843f0636 0x197c38683630522) (w 0x187c69d8b511632 0x2adc51a8c67095a 0x331c3f78a5901de 0xe2c15884b509ca)))) (q (q (q (w 0x23442e781a30232 0x1b2c47b88071cb2 0x1b1417789730de6 0x1aa419780cd146e) (w 0x29c35589a3077e 0xbbc4038bc100ee 0x13ac408404d814e 0x16a426a8baf0fbe)) (q (w 0xe1c31882270bfe 0x16145f98b3f0702 0x5de36586c5096a 0x2c5451a81cd1c49) (w 0x23dc3548619156e 0x25ec0bb8bc10de6 0x23dc4b986cb009a 0x1b1472c82ef11a2))) (q (q (w 0x33440381a3146e 0x1aa425a89a3065e 0x1dc05386ab077e 0x16143188b3e809b) (w 0x1fb44098b6b182a 0x1b2425a83b90fea 0x20320bbc3e10d96 0x21ec43e8d430b3e)) (q (w 0xc6e2cf8bea8373 0x2d443848d430c42 0xcbe44086f3198e 0xcbc21fc72d113d) (w 0xc6a3f7c6ab0d96 0x2d443848d430c4e 0x350a18dc8810de6 0xc6c1c38d1d0b3e)))))) (q (q (q (q (q (w 0x21f218dc6cb0d56 0x2694182887b0fde 0x1dc25a8e511c52 0x13414d86c9014e) (w 0x12d42aa47ef877e 0x155608080cd0d52 0x2fcc3fac3691c8d 0x201e1c685850d96)) (q (w 0x12d402687ef019a 0x29c03b83bf0d52 0x1de2bd8d92809b 0x1fbe0e28d491249) (w 0x2eb2406c6df158d 0x1b2406688118d52 0x16143fa87129027 0x12d437986cb1026))) (q (q (w 0x35523fac0cd0d52 0x2bec26a49a3820e 0x2bee2a48938946f 0x1c4c57fcbff147d) (w 0x1c442468bf296ab 0x63452c4b6b8de6 0x4044094bc181f6 0x1534258865e9027)) (q (w 0x36cc3ff4bed8dd6 0x1fe61d187f898df 0x9fa5e0c58b1781 0x4043fa4c8f8abe) (w 0x3556175893099cb 0x1a945d64d9399ca 0x2d1c0dd8bea9b3f 0x10520ddcbf3070e)))) (q (q (q (w 0x18e42f344158d52 0x11c1ec842e9b4f 0xc0444140478006 0x373e3108a3e9b67) (w 0xc041818d931105 0x364e17b8301125e 0x2ad431a85b309ad 0x1ffc3f987ed0e92)) (q (w 0x33435484b50202 0x1ffe6bc893289af 0x1ffa5e1cbc312a1 0x364c4068bc319ca) (w 0x2bee57d8882901b 0x2b3a672c23f03c5 0x364e6c68d799b9e 0x212a6fac6390cb9))) (q (q (w 0x2ecc2e14e278abe 0x38fe2d686b30c32 0x203401280a71295 0x170c6f785c89c83) (w 0x373c32c4def8d66 0x373e67686371b1a 0x7861e881e10b91 0x2b3a721c2f31295)) (q (w 0x191441c855f14d2 0x28fc5f98d8b16d6 0x17dc44b86b317fe 0x22643698dcf113e) (w 0x29a65638e411102 0xf2406184a90cbd 0x17142e186f5193e 0x362e3598d488187))))) (q (q (q (q (w 0x2f5447686890185 0x250a061c6190d66 0x23bc6e74e4785fe 0x241d58dee9cbf) (w 0x2dac2af800f0026 0x11bc4778aff17e6 0x1acc2d686d3159e 0x20e2730ce5f19ea)) (q (w 0x33d44778aff1456 0x27f272fce611cbe 0x1bc2730ca050bee 0x355a731c29b020a) (w 0x1b4c57f8bf30abe 0x399e32285e29ccb 0x391c15882ff1cbd 0x29a65638e4114d2))) (q (q (w 0x39065348ae11105 0x29a456682ff1109 0xbfc4404a699c82 0x252471f89409c83) (w 0x31b42e14e3f99fe 0x16b46a4861903ba 0xbcc4b34c6d8d66 0xf440ee8d349a93)) (q (w 0x226c17f89449cd3 0x30c44b4a6994d2 0x39ae440888f113e 0x23bc4a480c31281) (w 0x30c4704e6d9272 0x119432f4e6f91b2 0x39c635986191b2e 0x17b473582ff1cd9)))) (q (q (q (w 0x29a456380250be2 0x353c56d887a9cd7 0x1a6c1928ac30536 0x2b1c7358359096a) (w 0x39ce577894095b7 0xd4c56d8ae11109 0x17d40124adb9cd6 0x29a65348adb158e)) (q (w 0x281c13d826d1189 0x2b6e721896884f7 0x20e41ab8a3f1455 0x198c6b982d29457) (w 0xbcc4b446638cce 0x33413d88129ae7 0x35cc08084b50d52 0x29a44a582e7130a))) (q (q (w 0x30c4bd427b901a 0x35ce47b89731306 0x39ae4e780c313f9 0x39d63698aff17e5) (w 0x1fda72fce5f1285 0x39de0098009001e 0x250a73cc2f31291 0x39b46e78e7b8bda)) (q (w 0x373c4b04e7d91de 0x3a066e7897c9cff 0x39fc26b8e8385ce 0x3a1601286c10bda) (w 0x348c378817f1845 0x257c70681010536 0x1bcc1738bd51ae6 0xa3c36081191d0a))))))) (q (q (q (q (q (q (w 0x135c48b4c2385e6 0xb9c5ea88f311ee 0x39f461186f305e6 0x3522611c0250d82) (w 0x252417389831026 0x29e452448139846 0x317c2244a798c6a 0x308e40981010e4e)) (q (w 0x1c4c5b5846f191d 0x1b4c3598aff159e 0xb9c51c89710de6 0x193472f8c23191f) (w 0x308e01288130be2 0x308c39382f3127d 0x15842654c239026 0x1bcc36986b30d26))) (q (q (w 0x7240e5891b122e 0x17c42fb8c230022 0x9427284cd1026 0x105620a89628ac3) (w 0xc2a409c2e711ed 0x15842c2811915ca 0x258e4068a6904f6 0x37e406685a3175d)) (q (w 0x161434d84b50b16 0x373c4ff45a38202 0x158437e85a3140a 0x942fb85ed14d2) (w 0xb9c4b84c2384f6 0x16c42f68c231d06 0x308e4b1827b004a 0x39c45c4826d1179)))) (q (q (q (w 0x13341478e6f007a 0xf413688c29a93 0x17c46a48e0911ce 0x1bf425a858b0b46) (w 0x1614012869b0232 0x9ec61189630ac2 0x39aa01eca690202 0x36d22d1c03d1846)) (q (w 0x2eac60c86351762 0x40434d86c114fa 0x39d45064a7d8536 0x29f46fc4bb1942e) (w 0x258457f8d909833 0x3064379817d12aa 0x9436086fd1762 0x29f26a4ca690b0a))) (q (q (w 0x28844b38a7d82fa 0x317c2d18d490be2 0x158401286c1007a 0xf66118a6904f6) (w 0x35ca2d1ce83191d 0x17c42d14c5f85ce 0x94611803d18be 0x23da01ec96304f6)) (q (w 0x23cc57280cd14fa 0x1614360803d123e 0xf6534827b0ac2 0x17dc2d88e7d19e9) (w 0x250a2d1c02505e6 0x1bcc2f88aff1b22 0x168c1798e6d1282 0x23ba2d1c585004a))))) (q (q (q (q (w 0xf42d1896385e6 0xf6534827b0ac2 0x25522b0c2e712f5 0x168e2f685b11cfe) (w 0x29243cd8b051ba5 0x2554740897092ab 0x17b472f82e70b46 0x25722d1c0250b62)) (q (w 0x4044aa88ad04da 0xd645c4869b096a 0x2522136c32506a6 0x24c42f88ddd0c7e) (w 0x28ac51c49719cbe 0xa0c2b08aef05ce 0x20e42d1826d12e2 0xd1c1ab8325004a))) (q (q (w 0xf41a983591712 0x204a136ca6904f6 0x9b447788f312aa 0xc941ac83531712) (w 0xf613d8a69007a 0x9b650885f11415 0x31bc207840b1531 0x2582141c101004a)) (q (w 0x102e4da896718da 0xb9c4bd8c6d12f9 0x327a2d1ce03081f 0x5f460c48ed91da) (w 0x1b0414185851762 0x17d420580cd1b32 0x942fe85fb1c7e 0xf420386fd04f6)))) (q (q (q (w 0x323a0beca69099a 0x17d46cc817d081e 0x101c2fe85fb1c7e 0x133413d8025007a) (w 0xa0e066895482fb 0x102c0be83250b46 0x17ec71f85f514d2 0x9401e84070bfa)) (q (w 0x38fc17984cd04f6 0x9ec01285fd0bf6 0xf6266803d080e 0x265a0bec3f11b4d) (w 0x17d44ce899518da 0x9ee20385fd0bf6 0x1d2448685b30569 0x24ca205c7f30fda))) (q (q (w 0x1b04731427b84f6 0xda43ea88d31586 0x18dc6c685851a76 0x263437989511aba) (w 0x20344cf802504f6 0x1da207c03d099a 0x2b0a1dec8fb077a 0x13543f487490ad2)) (q (w 0xc941de88b101a2 0x17b44ca861917aa 0x1a6c25a840f132e 0x94379893312a2) (w 0x103e01e880d133e 0x3774020c6210081 0x18dc2c284d712da 0x1b042f689971aba)))))) (q (q (q (q (q (w 0x94379893312a2 0x103c01e880d133e 0x234c3ea8de689af 0x1fa471287631c22) (w 0x13540e682831162 0x2f5458a8325077a 0x135c4ca86b30c32 0x1a6c25a840f019a)) (q (w 0x1bcc4c6893312a2 0x20344cf802504f6 0x399a141c03d099a 0xef63698227172e) (w 0x305c207c3c91699 0xef415686930992 0x39a441185ff1ab6 0x1acc0a886d30b5a))) (q (q (w 0x17dc2f88995132e 0x26343798283133a 0x23ec266893304f6 0x203401e899f004a) (w 0x18e471d817c82a3 0x15cc2bd8c170952 0x37d213dc0c71162 0x187c32f42838952)) (q (w 0x305c2d1c4ad09af 0x1bd437b8ce90506 0x9ec22445f791f6 0x169a13dc933159a) (w 0x9ea224c495030e 0x3774469896d020a 0x357431b85850faa 0x265c2fb81ad06ba)))) (q (q (q (w 0x17ec2f68933131a 0xf44cf802511f6 0x383a13dc151101a 0x196432f8c39084e) (w 0xd2c2fa827d131a 0x16b45ea8997168e 0x76c6f185c50d12 0x9ec4ca86191266)) (q (w 0xf44cf802511f6 0x5460a886b7101a 0x5444ce87271325 0xf6406803d133e) (w 0x5463108381044d 0x9ee0f98d8d0fb2 0x2ae22fbc4210cb9 0x329c5b982d90842))) (q (q (w 0x196231cc6371b1a 0x398a37ac6210476 0x1bd46538985190a 0x1e142c2836911d2) (w 0x1bcc6ae86371b1a 0xc32406c92909ca 0x382c197888106c2 0x13943838b15019a)) (q (w 0x329a186c6a9096a 0xd865a883610c7e 0xdfc31e8e270e25 0x2b3c310861f194e) (w 0x243636b86f31252 0x197a4aacb8717bd 0x171421289718472 0x16b46838a39968a))))) (q (q (q (q (w 0x16b46838aa31766 0x2f540e08b4494d3 0x186435986810d06 0x1a0651c873a8383) (w 0x2d4251cc1971175 0x1acc3798acf198e 0xc0f14a7d8c32 0x240411f81fb1533)) (q (w 0x29642be80ef1c4a 0x331c5ef85850abe 0x7ee5ea84cd06c2 0x1d343b1805d024d) (w 0xa5439987e90126 0x22ac11d81d116b2 0x187c5a8865f162a 0x3fc07a8c67095a))) (q (q (w 0x165c2cf8a590282 0x23345ef8d590b0a 0x18e44a186c51782 0x23bc1c584b50de6) (w 0x68c06686a9126a 0x1aac36886eb15f6 0x3322049c03d1272 0x24c498855515f6)) (q (w 0x2504355892f007a 0x1a440fd88cc8127 0x68c5e083070d12 0x152434086c5019a) (w 0x29a4375894315f6 0x24fc04986190382 0x24e449788ef0d56 0xf41c584cd1296)))) (q (q (q (w 0x1bac178854c8127 0xe045e441fb8da2 0x1a245d9873a852b 0xbc630c86ab17aa) (w 0x133435584e503f5 0x139426681fa8a93 0x9ea0fdc6ab080e 0xf45f388cd11de)) (q (w 0x2d4231cc1fb1262 0x23bc36686391ab2 0x233425a8e291156 0x7ec498803d17ce) (w 0x5de2f781768c73 0x24c40bb86391285 0x5de497893f03f6 0x23c32b848302f1))) (q (q (w 0x15cc5a881410c82 0x233445581610af6 0xa6c1f08a6d1c52 0x250c183812d0256) (w 0x152453486eb1262 0x250430c81c105e2 0x1aac49788ef02ee 0xf41c584b5099a)) (q (w 0x23e4a58093080e 0x2eea049ce4509d9 0x1cb401e41618c96 0x1ba458a41779292) (w 0x5e6354862508d2 0x348a0e0cac117bd 0x19ac6a641fb8346 0x1aa46d4881f0eb6))))))))) (q (q (q (q (q (q (q (q (w 0x5865b581608a93 0x24fa31cc31706c5 0xa6c6d8417782ee 0x1a0669787588c83) (w 0x7da047c08f02ed 0x15ac26541778c8a 0xaac40483230166 0x7de3558c668167)) (q (w 0x2a8a2b5c59518b1 0x1a745ed46458d5a 0x1ba63958dd08da3 0x1fba404c6c917ed) (w 0x1aec0f047ef8396 0x15a634e856883c3 0x2d0a480c6db18e5 0x16741d043a7874e))) (q (q (w 0x29a625d8c8a8743 0x305256bc6a715ad 0xe8c1e24afb8d8a 0xf1636b8dae8747) (w 0x384a3ebc5390fad 0xd2424e4b438d4e 0x1276355862a8693 0x24aa315c6c70c65)) (q (w 0x1aa45c746338a5a 0x2d363648dca9257 0x251a110c6c90441 0xa940df49478a56) (w 0xe961d28e5a837f 0x198a5b9c0f91c99 0x1b1468c46638d8e 0x296628a8a589713)))) (q (q (q (w 0xe525c7c5151b51 0x1a946dd43958d92 0xd061be8340972f 0x26925d8c0c51c2d) (w 0x149c45349a58a1e 0x1bc636486f0914f 0x2c525d9c6a517f1 0x1acc3f74b158d52)) (q (w 0x2bee2f78afa8fdf 0x26925d8c5211761 0xd6471749a58d92 0x2f26172808e9783) (w 0xc440be80471681 0x9ec2d084a907e2 0x36146ae854d0396 0x7dc37986ab1992))) (q (q (w 0x9ee3528bae808f 0x1bcc6ae855f008d 0x98c2fb8ab8808f 0x72c0238b4704ce) (w 0x18dc6c28d8d0a9a 0x11e17e86ab1992 0x293c1b48661175d 0x1dd42c2875917e6)) (q (w 0x220c0d181fb0202 0x12d449882fd127e 0x2f2a2fbc6cd007a 0xbf444147758772) (w 0x23c5e485f69683 0x2fcc52782d48bef 0x7ec6a085850eb2 0x31da16ac101007a))))) (q (q (q (q (w 0x2eb25e5c59f0b2e 0xf046494bad8cce 0x25046fd8b971012 0x293c5268b0d06d2) (w 0x1d645f981bb156a 0x2c7c46685d10eb6 0xb546a085850b0e 0x12d40fd81a31cb2)) (q (w 0x4044778945007a 0x250c4988883127e 0x1b2c72480850d56 0x6ee04785f71792) (w 0x6ea2fbc3811589 0x24c20ddc08f05fa 0x1aa43774b9785ca 0x253c4b9888712f2))) (q (q (w 0x173c01e830505de 0x83423480928ddf 0x187c192865f0816 0x2adc51a81f7095a) (w 0x1b2c35488f7096a 0x23440d1897f009a 0xf418288871cb2 0x10dc220409385de)) (q (w 0x74443588af1302 0x2fb45d7832516a2 0xa1c31081f3162a 0x16142c4858717d6) (w 0x17ac4c18cc70126 0x1aac25a84e5099a 0x1b2c35488f7010a 0x68c4bf804d0de6)))) (q (q (q (w 0x221c4bc8e5911a2 0x24e177803d060a 0x10942be8b191a65 0x189c0f985c716a2) (w 0x2fcc1c38beb03b2 0x24c4bd8179146a 0x1b2c37988d10dd6 0x221c4bc897d1cb2)) (q (w 0x253c72488f712e6 0x12d4266830505de 0x6ec377803d0d56 0x68c25a827a8127) (w 0x257a13dc101007a 0x24c13d81010fea 0x2d440fb855684f7 0x237c67081f10c86))) (q (q (w 0xe345b988bb0b0a 0xf44ae8913094e 0x79c16a41f18d92 0x2c7c2d683db0bca) (w 0xf40f881a304f6 0x7c60dd86cd0126 0xa6c71489a50371 0x1b340f88885112a)) (q (w 0xc14049803d096a 0x17441df41b98376 0x15544b086cb05aa 0x7c601e81a3163e) (w 0x7c44ae86a9100d 0x225a0f8c03d096a 0xcbc18d889f0bd6 0x1344d2887b10fa)))))) (q (q (q (q (q (w 0x226414d8e290d96 0x7c4442889b112a 0x1aac25a83050372 0x13604981bb007a) (w 0x132049c1db1b15 0x2232026c1bb05f6 0x1aac27284cd0d96 0x6ec0268305080e)) (q (w 0x67c02d8126809b 0x6ee3da83928373 0x136026850d1535 0x2eec25684691379) (w 0x1524474838512aa 0x243423b8325101a 0x15544c284e50dae 0x33040268515007a))) (q (q (w 0x7c60268515007a 0x2614198838f1189 0x13428a803d0aaa 0x197c106843284f7) (w 0x13b4256861f07b6 0x222c5f8847712aa 0x102425a827b0816 0xf45128555130a)) (q (w 0x1acc509867b0a2a 0xf4660804d03e2 0x28b213dc04d0a2a 0x2fc439682d59116) (w 0x19ec13d88e91cb2 0x153c2aa898503e2 0xf427284cd140e 0x23c02688a10a2a)))) (q (q (q (w 0x1344b488a10a2a 0xe146c68cc083e3 0xc3430b895484f7 0x17cc5098a2d121a) (w 0x1b5c13d8a1d0bde 0xf420489690de6 0x281c51288a10a2a 0x275c4508515011e)) (q (w 0x281a13dc04d03e2 0x145401e804d0aaa 0x9ec41388e8861b 0x145401e86a9096a) (w 0x25a4450830d130a 0xb5450e427b809a 0x1acc50985ef0bf2 0xc344c2827b0cf6))) (q (q (w 0x23c20481f113ae 0x28944508515007a 0xbb40f8c04d12d2 0x1e14660427b811e) (w 0xb5601e804d140e 0x28b43798e2d025d 0x102416a89d70bf2 0x38a44628a25011e)) (q (w 0xf413d8985140e 0x4be02684b512d2 0x16cc3d383271a89 0x1cfc26a8a370fd2) (w 0xa6c4d187290d52 0x2e6438a42d5896a 0x31fc186c63d0622 0x24a440885850637))))) (q (q (q (q (w 0x2e1c18d4327809a 0x40c193431b8af6 0x17bc51689d705aa 0x270c0978a1d0bd6) (w 0x3214512808f0812 0x261471488c509ca 0x12d44b4803d04f6 0x11a42e1412f809a)) (q (w 0x1faa16ac6b30c4a 0xef416a8b871bae 0x24a42d686d30bfe 0x24a420b8c7e85ab) (w 0x284c21d808e864f 0x12d471488c5025e 0x25a413d8985140e 0x1bc2097c04d007a))) (q (q (w 0x9ee14d836f020a 0x23a457a81050151 0x25a404781f1025e 0x329a054c03d009a) (w 0x1adc494890d1bee 0x2eb44d2412f86ba 0x4142728c85007a 0x134054812f130a)) (q (w 0x2d1c5c383b483e3 0x1bcc4948bd5035a 0x1f642fb8d8c835b 0x2a7c450438d8de6) (w 0x4bc4c28101071f 0x6b46cf8a12877f 0xefc272812f190a 0x1340548a2d13ae)))) (q (q (q (w 0x23a40f88a068817 0x7c60268a2d0816 0x31fc35282f9160d 0x12d40d6830d1426) (w 0x252c4eb83bf1252 0x13401e80a9145a 0x281a0d6c1f10b0a 0x7c40d688e90b16)) (q (w 0xbe445041ad809a 0x7c609789850202 0x1a0c2f780931425 0xe345c38383143a) (w 0x24a453f835d0de6 0x32145c7838e8127 0x24c47484e5025e 0x289401e8409035a))) (q (q (w 0x1340548a2d1296 0x29b43338a62871f 0x16146ae8a1d07c2 0x7c404988e9071e) (w 0x26144a58409035a 0x1345128a2d025e 0x24e37980a9007a 0x482054cc6712a9)) (q (w 0x1cb404941ad832e 0x1d2c3ac4093807a 0x1340498a06871f 0xefe1b486608127) (w 0xf62204c2a70779 0x1064049440b8062 0x31c455404d809a 0x6740d1887a8127))))))) (q (q (q (q (q (q (w 0x3c5f588d6886f 0x18fc22a80090026 0x10ee3658b3f0c7a 0x10ec1a4859f08a9) (w 0xd7436581651ab2 0x10ea253c57b0ae6 0x132a276c5850b16 0xb1434981e5000a)) (q (w 0xda427686f10532 0x15cc2bd84a71aae 0x1bcc26684e506be 0xd7436586b70a1e) (w 0x220406388a8894f 0x153431f8b708997 0x1bac2658ac50b8e 0x2f54120834b0582))) (q (q (w 0x1adc37984cd0c32 0x11c2d745498d96 0x340c26684e5094e 0x11e498850f007a) (w 0x22ac02385491a05 0x220c49880c70202 0x13405b84e505ca 0xbf4287808f007a)) (q (w 0x89a023c50f011e 0xdfc2d680b302ee 0xd245c38e06811f 0xe1c38c40b39252) (w 0x11c4a541778b3e 0x16b43218366808f 0x11e023893e85cb 0x22ba049c0931105)))) (q (q (q (w 0x34445f42fd81a2 0xd9e06888bc8693 0x211a253c3170711 0x15cc31083830b3e) (w 0x23cc71b81f303ee 0x1aac023832f019a 0x1b2c379804d1c16 0xcbc3968e08865f)) (q (w 0xcbe01e804d1bb2 0x4ec02e80950ab1 0x1ce439987650e9a 0x2ee40b981710076) (w 0x1fec3d387730f02 0x34bc15087f30eb2 0x1b241b789a509e2 0x55425a82ef0362))) (q (q (w 0x162c01e8b3d1c16 0x3ec05e80cb1bb2 0x11c4a9832f067e 0x6c202ec04d019a) (w 0x11c442827b05de 0xcbc19f858b007a 0x17204ac04d1bb2 0x2a6a02ec095080e)) (q (w 0x139402e80958a9a 0x11c1828e5d099a 0xc3202ec04705f6 0x24a418d413b970e) (w 0xa6c4d288e913ae 0x23140238af5007a 0x13406688a101a2 0x281c01e8cc100ba))))) (q (q (q (q (w 0xb120b8c05d12d2 0x2cc1038487037e 0x322431e831112de 0x29fc2b98c7f159e) (w 0x153c1af824106ba 0x13342728a9f0546 0xe2c494804d016e 0x1744eb8047007a)) (q (w 0xf466081710d6e 0x302059c05d140e 0x1bcc1938a130bde 0xf457a8be711d2) (w 0x281c5128047014e 0x228406888c50166 0x30602e804d019a 0x284c17c83270545))) (q (q (w 0xb840f88c851516 0x139406089690de6 0x2cc02e8047009a 0xb545f388e88183) (w 0xef41a6808f130a 0x25a406888c50de6 0x24a402684cd09ca 0x17fc3598a07007a)) (q (w 0x284c2f98a1d0b5a 0x2cc0608a2d0bf2 0x1745128047014e 0xd7c20482c4811f) (w 0x23c0ed8a9f0546 0x287435985ad0bfe 0x28b42fc85f31426 0x13405b80b30182)))) (q (q (q (w 0x289402380a71252 0x11e02e841900ba 0x1c22026ce7b1281 0x188437a85e30cf6) (w 0x363431b837f05b2 0x17647786db0de6 0x11c2898ddb0079 0x144c395803c811f)) (q (w 0x1041bf40a7808e 0x2b0446f40419b1a 0x16144bc8d3b04f6 0x18dc6ae8041139e) (w 0x244c4fe85fb0de6 0x23c395802512ba 0x2ce0238513007a 0x10602081cb1115))) (q (q (w 0x1cac060cad313fd 0x144c01e802502e3 0x7fa059c0b3008e 0xb8c0bc41738c32) (w 0x2b3c0e0836105da 0x1acc25a80a70de6 0x193405987ef0c32 0x5e60238513011e)) (q (w 0xecc15b8af909a1 0x1acc6c585c3039a 0x69c45d41b18c32 0xc940d8868314fa) (w 0x29c4bc8acf0536 0x1acc34d84b502f2 0x193405987ef0c32 0x5e60238513007a)))))) (q (q (q (q (q (w 0x1d8c70882ed1129 0x22ec06884d50fd2 0x29c46f8acf06c2 0x1864359869b096a) (w 0x23c32680b30fde 0x69e0bc80470a26 0x1a0c49b831717e5 0x9ec19281b10b0a)) (q (w 0x25e446f8acf0536 0x12d40bc81a7014e 0x144c01e838b0d36 0x2cc30c86b3008e) (w 0x2ce395895c814f 0x11c289803d014e 0x12342b38dfe814f 0x246c48a8a7f194e))) (q (q (w 0x159c507417986ba 0x245453f8ca7091a 0xd740bc85ed122e 0xa9402085af185e) (w 0xe3446841798d6e 0xe3446f41a791ee 0x2e3c0d381fb1226 0x11c289803d0d82)) (q (w 0x1bcc6ae8585014e 0x11c289803d1bfa 0x69e053808f05f2 0x6c60e381cb0bc5) (w 0x23c0538179034d 0x37220d3c047004a 0x2ed42d0805507e2 0x273c3ac87df024a)))) (q (q (q (w 0x34bc080818b0ae6 0x25e446f88bb0bf6 0x1394063872b13fa 0x9436f84b5099a) (w 0x144c01e85850d36 0x144c01e8dfd008e 0x23c1c682f9008e 0xda43798d5d014e)) (q (w 0x18dc36981b11b1a 0x23c0538179034e 0x940b88047004a 0x5c60238513007a) (w 0xd2c6748aef168d 0x76c6c5868917aa 0x19340b887ef014e 0x17b448d408f811e))) (q (q (w 0x17b44e940a7922e 0x17d450541718bf6 0x2f720b8c17113a2 0x5e60e381cb0c6e) (w 0x3c00980090761 0x6c64d4826c834f 0x11c28986e90079 0x17c44e9403d811e)) (q (w 0x3ec52d404793aa 0xf449d408f903e 0x3d452d812083e3 0x13d409040f5897a) (w 0xad40e8829c83f7 0x5020ffc6a70872 0x2daa120c56f0aea 0xa6416e426d86f2))))) (q (q (q (q (w 0xa962d68b2884f7 0xb562b785751095 0x24216cc263044d 0x7fa170c56f0aea) (w 0xcd43c3431b9baa 0xce43c343278652 0x18240fb43298656 0x165c2788d2b0cca)) (q (w 0x237c68e8b6b0b0a 0x29346da885106d2 0x1d6c3ac8af3149e 0xcbe14d81010d92) (w 0x2c7219ac45715c5 0x1b2408382d30086 0xcfe2908be4820f 0x115400780130755))) (q (q (w 0x290a1c6c3d507a6 0x3fc1e9c05707c6 0x10260cf84f687ab 0x2ef220cc29b19a5) (w 0x167c67044f58202 0x15262b989b68a27 0x15562b78575108d 0x3412194c73f0651)) (q (w 0xc4416a45598d66 0x28f22fbc39304e2 0x1cb456346098662 0x1cb44c64617945a) (w 0x293c3da85f68db7 0x17de4c2836f14c2 0x24a42ba813b05a9 0x4ec2fb88e88277)))) (q (q (q (w 0x30ba09dc94b0c12 0xbb44a545f78982 0x22842d2813b0ddf 0x146428b89d70a36) (w 0x169628c851b158e 0x2bfc1e68d5f0869 0x1c6636b826c8de3 0x146428d85a50c2d)) (q (w 0x143435a8cc88b4b 0x22cc0ba45a58b4a 0x185e35a8619079a 0x22820f2c1e50589) (w 0x169428c851b1512 0x169635a850d1992 0x355a394c0cf15ad 0x1b5c1bc874b8ade))) (q (q (w 0x1dce17f89488e9b 0x33023c2c727133a 0x1fec2d347d98e56 0x1f6453b47eb949a) (w 0x201e2cf82d48feb 0x1e163ec87850fe9 0xae4110862b0651 0x2bcc5268b0d15ae)) (q (w 0x384407a875b0eb2 0x17ac2d589850536 0x1394509874d0d4e 0x3145168a251386) (w 0x2fc450e8579118a 0x121c38a432991d2 0x212c6af842b137a 0x15bc6ab8683081e)))))))) (q (q (q (q (q (q (w 0x162c1948aff079a 0x24a435a84e511d2 0x1fd62bc88c50332 0x18ac3d8c3390f61) (w 0x293c58682b91b6a 0x4843ad875915e6 0x1a9c06281010536 0x212a406c5ab0bd6)) (q (w 0x1a0c4de840f1abe 0x201c2b78bf30e2a 0x26144068a13079a 0x1fd40b2837d05ce) (w 0x28b451286b509ca 0x267c2bc88c50332 0x1fac52347f5943a 0x23140cc88e90b16))) (q (q (w 0xf8451684a10af2 0x11fc4d347eb943a 0x4040908759100e 0x1fac1be82e7130a) (w 0x1fd44eb85f307c2 0x6640628a2d143a 0x1fae4cf8579118a 0x1fd609085850d01)) (q (w 0x2dac0808b3f06d2 0xb9c48889850c86 0x24a43f586d31456 0x15e44628199018a) (w 0x16944a588a1133e 0x317a3f5c7850fb2 0x174415c8753064a 0x293c5268a4714ba)))) (q (q (q (w 0x1ef44d485f515e6 0x38445d8875b0eb2 0x1a7436080fb0b16 0x1ef650d889f018a) (w 0x201e16983391c65 0x2bcc52785691b6a 0xa6c090875b0eb2 0x204606286c10202)) (q (w 0x209e4c182e71291 0x66451087bd1022 0x227c4ce85791186 0x260c27a87f48f7b) (w 0x9b459f836906fa 0x15d4654864316d6 0x6643de86d30ade 0x26742bc88c3018a))) (q (q (w 0x1e143f58727113e 0xae23c2c5a50fb2 0xdc433284db0672 0x293469784f106e6) (w 0x38443ad875915e6 0x1fae07d80c50536 0x1b5c48683790439 0x162c3f547f59252)) (q (w 0x1a9c01081d48fd7 0xc4c15c82b502ae 0x1fac1ba8211061e 0x293c6da82d304aa) (w 0x1d6c3ac876915e6 0x2614080829b0242 0x228406281990fea 0x21743bb87af152a))))) (q (q (q (q (w 0x1cbc462885b10b2 0x1ad437e838b0af2 0x28943c2864d0b4a 0xf344eb402197e2) (w 0x7346268a131bc6 0xae415a8a730d4e 0x1d6c3ac8af3149a 0xa6c08080c5035a)) (q (w 0x29ca0abc609147a 0x3844047875b15e6 0x28ac6c9408f818a 0x1e1435a802103ab) (w 0x23c46240219252 0x11dc4aa836111d2 0x1ad40ab8985121a 0x28744cf89290aea))) (q (q (w 0x4ec4eb415797e2 0x1e945a984ef07c2 0x162c0c9810510a2 0x196209dc29b058e) (w 0xe0467482270c42 0x18f438a83870423 0x2e1c494856f1096 0x28742ba813b11d2)) (q (w 0x844cf87850b4a 0x120c32d413b9296 0xb5431e8b3f061f 0x24a41bf86210476) (w 0xdd635a890d0dae 0x4ec1c3c6ef1309 0x1e142d281571142 0x120c32e413b8042)))) (q (q (q (w 0xe4c2b782711096 0x18245308a4f0f6a 0x64c6c683690c6e 0x1bcc6ae8b8711d2) (w 0xdd44c241578aea 0x4ec6c6815708ef 0x863c28021133e 0xc942e88a471cdd)) (q (w 0x293c526856905a6 0x1d642f685f515e6 0x6640908d530eb6 0xa6c34e86c1018a) (w 0x354a09dc2c709ea 0x183c2f682530566 0xc945ea8acf117a 0x15a20abc69d0de6))) (q (q (w 0xb82377c1210c52 0x31020c1c6190306 0xadc50c8371039e 0x1e9c3a48b0d1a5e) (w 0x16ac675883f106a 0x2ec0c188bd0bda 0x6340ab86ef0192 0x4ec46088a50b16)) (q (w 0xa6c34e86c10d6a 0xb1c27a8579010a 0xdcc4cd4777851e 0x26cc19c832b020e) (w 0x1bbc5278a4d1a5e 0x61c70880c50eb2 0x285c47188bf0b16 0x41e16384f50536)))))) (q (q (q (w 0x41c09d87771155 0x357c32e47778af2 0x188463b8a3f0c7a 0x15d435a8acf0ade) (w 0x174436847af851e 0x29344d9883709de 0x31da42cc79315e6 0x18fc2b78707103a)) (q (w 0x1ebc1ab8839147e 0x1ddc4418575051e 0x2ec43f780a68f5f 0x1ebc44088cb1152) (w 0x1ebe2bc869d0c9a 0x285c5ea85ed1419 0x354c3778811064a 0x1a7436080c50332))) (q (w 0x73410748118202 0x55c09282b700aa 0x1d243b1869d0d6a 0x20fc3d382d303ce) (w 0x60c45e85ed19d6 0x4043608579051e 0x1578536 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,626472621249171298648152793141),(18,66527433515093),(20,7674638256168252850309),(23,972891882211819653),(30,16979255381),(31,108203214755541699262603271),(32,1139543212379529385),(35,8855473093254163800136),(37,6494006103054195196039),(38,1035953269896061033),(40,9076798003793396162695),(46,1139543212379529384),(59,1139523968308584512),(62,72845344589573134576918664),(65,389300641935207681905832873525591345864708),(66,1491011),(67,38219645829515324900525410516932485265),(71,2393557092557860819271238910451737),(72,981897982155915292),(73,756690509506453525),(74,9335174015266221260952),(79,1121527164602957921),(83,1035953269560516713),(84,76473708774667530691403896),(89,98964167204916),(92,14942159953224739758086),(96,1035953266741813344),(97,76473450452703651844030626),(107,1031441426146336915),(113,7969952822025031950489),(115,7859209291242790887558),(117,954862087519273109),(118,1085494517548196002),(122,292182262275129476396125159443),(131,313086032984535648965149602076907343880217),(137,9076798003793396162710),(139,963859941059395735),(151,9335169526508054552696),(156,9335137994715271012521),(157,189339092113950578024315206135148439207595941736718361),(159,8523368650087397916807),(160,119860593524904),(161,11363757332347545362452),(167,9002984002601856114836),(168,76473450488726950029574303),(169,1121523315305422983),(171,189339092337000226850808128121514285496398451881246745),(175,65894390187793823386845316),(176,9335160518762198188206),(184,1035953272043544681),(185,1139543212379906217),(186,8449581680390569533588),(187,1126035160665809055),(188,16175128739),(190,1085494517682479270),(193,76473450452710247772684316),(200,711654512695975969),(211,124809201172684),(214,84628054292730935486103572),(216,1080990369707925609),(220,84628054328779523714351121),(221,15200409884801336999968),(222,8523364151435908554902),(223,9335052405979573805214),(224,1139522868192993376),(225,548888),(233,1315079681447600132),(234,9335151512112766394530),(239,1062975419295572101),(240,1031448572972146821),(241,810742502202318980),(242,4949472500775113761826040330748036),(246,1324114368627269638),(248,139102449369175),(249,139104932954300),(251,139104932700348),(252,819750800968704134),(253,232759326963731751916120752148),(254,1035927981531652230),(255,51177428023221085793878941840464576518),(264,626470506440544662790161580191),(266,1806001728584532012),(270,76473634974183186220163234),(272,886468435123296014099766763527),(274,8191327264457341788313),(275,102266259734690),(279,3969690553638714945877731433676775144420655140),(280,307041168638452088749129244700),(281,307042983687519092713074475045),(282,107598678058756990325727277),(288,139102516789416),(294,108203214755541699464142895),(295,86441664311034065799340054),(296,132506655113406),(297,4464598511229095051300),(299,11437512780695877312527),(301,11363739315200122454036),(303,126941269622481847775969294),(304,1035925232349929606),(310,1139545959548068023),(317,9076653868810755031091),(319,981897982156128310),(321,1085494517682479280),(324,14647012062339038109700),(330,105014904504479),(331,307041168638452088749129302044),(334,419247152002633912475140212974032112369668),(335,8449581680390435315848),(337,9150287705672744869909),(338,1040457422299799716),(343,837769598330101906),(346,1387141674136010772),(350,2352908082848419961259257281806348),(351,136905640345652),(358,1396149973036613654),(362,1139547059462455416),(363,626472016860053005867681071262),(364,860289795288826018),(368,1139527817538797596),(369,702645111196655637),(370,136904701681871),(376,76473745654667421163258044),(382,6715317451105015078933),(390,72845971918505769943974047),(391,8892402629996657107120),(392,132505044328624),(394,1270082716897075218),(397,67132261031769992436841700808414363654),(400,1139543211305722015),(403,14905446628856040898589),(404,1551071084913270709421877059457911867063718198524911026201),(407,3133599107526087620389885328315869179905515540),(410,507587455961990950708201242668),(415,1117002664724062233),(416,74357830236848453269577885),(417,869298644079460514),(420,8486204891529061244949),(424,871539107576417611048013791241),(429,3481969),(430,139104395632813),(432,9335137972723360481437),(434,1135012671898681500),(435,8412417914134711410709),(442,76473708761170476241707128),(447,105015642783906),(449,75566940609488156049555615),(451,136349710483510),(454,1031444175731146949),(455,10367601624420723245078),(458,846844681869239042170750574599),(460,9076770979996205637767),(462,137454927274174),(464,9335137987016877424799),(465,30225949719762040749342724),(466,262474421489161483201370275844),(467,32039670540121858879045636),(468,2271773491464582780496249394085892),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(474,132506050748575),(478,8523413677835724071074),(479,1396220895697494038),(481,11953868503918762827780),(482,9224444015624163000482),(489,232759326963745262715002863623),(490,28413003779754060390014983),(491,954875284611965060),(492,1026937276964839556),(494,1139543212245631172),(501,12027736546106405347334),(502,446504633550722664533097488588155801600025),(510,1040455773166313607),(511,963883583378350214),(512,1035941177416278150),(513,1035945575462789254),(514,1035945575865442438),(516,84628054328779523714367505),(517,1026937276964839565),(519,9335151505515361181897),(520,2393557084698662332589892580884502),(522,8458210500013480715471594657038391),(523,76473450452706948768088221),(524,93696104744499372399779865),(539,702645111263600673),(540,11363649248705133256724),(541,626472924403003992270821490718),(542,8892362086054467592393),(543,1080947479962722328),(544,15053020595190753755202),(546,923326993851793540),(548,106393183302011024773996573),(549,932334193106534532),(551,9003042556543501901988),(552,986377388634980484),(553,1080962873125511220),(554,119860593524899),(571,76473708761170476241190966),(572,108203214755541699263078479),(575,14899724399),(585,71939277558301698171330705),(588,123314603042287727034376258),(590,9335174029560946065580),(594,1080973868241920017),(595,7084410015749359648926),(613,734172511369601045),(617,1531272257522401300),(619,1139543210836205744),(620,3481957),(621,1842030525603495980),(630,5132066196709261067661987973685335),(631,12617996333166656798742),(634,819741999438700567),(635,84628054328761381772509201),(641,999917878962077846),(644,972895730502197383),(648,1085497266327330992),(649,1139547610895999135),(676,9335007377681424818260),(682,1139527817538994228),(683,1139523969113890912),(684,1139540463600836772),(686,15385107004170954899476),(688,1026926829254770742),(692,11363739317949035880468),(693,120410953269398),(694,1085497266528592041),(703,16913170588),(705,756691605327175767),(711,106114214264884),(712,1324114369768120326),(713,131952670613601),(717,9224480054319941140686),(721,1139543210634846384),(722,1139527810223382615),(727,15436906723),(730,68916741666351189388239046),(732,129757741686948),(739,129757741613220),(742,51177630844841242047513453179290402822),(748,13909241365938074451976),(749,9076883578782177681577),(750,107598678076773038303895588),(751,132507124736176),(755,130857387475110),(763,76473561119667192166015154),(767,1139536614974136489),(768,1648379043718479918),(771,11437841561061196996633),(772,76473708635018550927925301),(773,1035941177416278183),(774,1035941177416278159),(779,76473450452711899523522708),(788,2531609),(789,108203030288100962167349295),(790,76171329727819428086251716),(791,1135037413527748780),(793,299617156656046268773577433113),(794,11363577185613537116185),(796,7084410015749225414812),(797,9298244507668705575084),(800,11363577191111229612061),(802,136904701681880),(805,1080995317645164718),(816,1396180210076278806),(817,35365138975855109248172054),(826,307041168638461097597651427356),(832,84930507212178157044424729),(838,139104060145843),(872,13872496536165005320245),(877,900825486174462024),(884,16107118657),(887,2454389457624683023001919437324308),(888,5132016671551718825945570815000712),(890,1139543212849340589),(895,1085497266461343919),(906,15973728446),(907,9298185943824139460677),(908,139102114029751),(916,11363649242107862032389),(921,1751936540138848260),(922,217903744076384856869003640854),(923,1769950938648330244),(924,1787965337157812228),(925,1121526064957112516),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,126034501659974905216278596),(930,9187455947488468992169),(931,900772708005617689),(932,3547445),(933,9335160504467406176414),(934,9335016388728232272030),(937,93696104699460626340372505),(938,3481873),(939,1769972931565568044),(942,2892057),(944,3514649),(945,3547417),(948,3416349),(950,3514653),(951,3547421),(952,3514655),(953,131954348597360),(954,102762421305909871135760404),(955,189339092526583787616187802233520626468476969013387289),(959,307042983687519092713074475052),(960,84628054391829918900232200),(961,1783483730447679532),(962,626472622134628576112384073781),(963,1819512527466643500),(964,1121518367436087446),(965,14905446628856175190060),(970,11363577184513824161817),(971,3449141),(972,9335178535360133603501),(974,1026930671908069381),(975,62870636653085369849487502),(979,3547447),(980,684599925623136277),(981,83567179104280),(982,132505111486640),(983,23112682193186497511731769743631048384059799953461),(984,262462633466178954350228127773),(985,1040449724912705683),(988,3547457),(989,1135006070264832052),(990,2821370976905993336761448434204422136587092021),(993,3318087),(994,92368775725188),(996,13208413748962578186278),(998,3481929),(999,3514697),(1000,126035018231867610875183154),(1001,15200513451097743081492),(1002,1004414879975858240),(1003,75264118773201901591314632),(1004,136355548766273),(1005,1026900988382969956),(1006,623995532318581461697774715028),(1008,2810165),(1009,2793757),(1011,10330793722806488186900),(1013,556721560545768758689482630342036945084441),(1015,139103590178928),(1016,69521204585161854402232454),(1018,76473708774696668420825208),(1019,900800198816596040),(1020,262470492295739760873408970758),(1023,136902083084342),(1024,3514721),(1025,954843394345042004),(1027,3456776136663002444256443166045384111129075734),(1028,1396163717401862163),(1029,1108012517093335079),(1030,10323037393358142442780923066958095881244239962137),(1031,257522057164172478927826354196),(1032,189339914743932012077577850889838187585017580368404505),(1033,106114214813750),(1034,3449191),(1035,3481959),(1036,11363937507119301304370),(1038,8892402629995583226032),(1039,84628054391829918900232212),(1041,864771401797632064),(1043,131954348261430),(1044,812122821652252239999162458182),(1045,1134987379439861884),(1046,15237542093418975084594),(1047,1080944183911415920),(1048,963850593599782998),(1049,819735405523927094),(1052,1139516821281816738),(1053,3088743),(1056,1035908187637710950),(1057,684627416702812184),(1058,80273342496864),(1059,981897982156111924),(1060,26296534901074886576562205),(1061,1117012568181407864),(1063,3416445),(1064,11437373174605322534943),(1065,3121461),(1067,136905708183705),(1068,6267564180151181462353384535662614),(1074,13208413752811003355174),(1079,1085473625686139025),(1087,1121528813870366817),(1102,84628054247696588479823891),(1107,309514329408786528776199782420),(1114,8449559153044570308740),(1124,9187518998432538239112),(1130,1139543212245663940),(1131,711649014467035166),(1142,76473450452699253461885090),(1144,9224493560170953719986),(1146,139102650753183),(1148,3579051193653321211912),(1150,7932955736241568268438),(1151,299617156656059775173943246868),(1152,1085494518957400239),(1153,76473560916982665657426068),(1154,99135754568056224505602065),(1156,103366404595866019574505497),(1158,76473708774696668085280888),(1160,9335169511116435325048),(1162,9335137990865302495394),(1164,9150490364358582894712),(1166,116561655931045),(1168,132506990731440),(1169,15089819494548301324294),(1171,9335133491666339160270),(1173,13909241395077011767316),(1179,76473634888614243275817118),(1187,126034243319974085320417305),(1201,12953493667),(1202,132506655170758),(1208,1085497266528428197),(1221,1080989268317249641),(1229,32040297616812779986280454),(1235,1022571721747150195846537592854),(1238,138553766912117),(1240,125356406153333),(1241,124825059259460919339827222),(1242,8412616116501197168692),(1243,981901280825409620),(1244,9298185943824139755625),(1245,8892393607403165581487),(1246,72241804197143180798927044),(1247,130857387704518),(1248,287228385649131817761157406740),(1250,1116972980930379896),(1252,72846304058972241673920674),(1266,9076901588234093125782),(1274,846844682201284956692020650015),(1281,119989097627488584571437060),(1287,1026940575633997924),(1292,108203214755541699262930991),(1297,881448370657337257603008897060),(1299,130881604954204582743285789),(1301,1139537712271302818),(1303,138554572218465),(1305,954873080286290009),(1308,702614322790277145),(1309,117661972242521),(1310,1139547059461750812),(1311,106115691282594),(1312,3416421),(1313,232759326963731751916120752136),(1314,3579060201952221798408),(1315,12618009843414641926169),(1316,11363577188362450542617),(1317,972895731106570438),(1318,3383639),(1319,3383607),(1320,217896187293743957622208512008),(1321,2393542229418190921537392270819348),(1322,2393542236369772647757286555721750),(1323,15973728467),(1324,292182262238226981049451331604),(1326,12617996333166656643094),(1327,11437512784544503603222),(1328,11437373172956055117855),(1330,999917878962176150),(1331,972895731106177177),(1332,103367511418528140332621849),(1333,1085493417432424612),(1335,7969952822025367494789),(1336,93091568025196665124397081),(1337,11363568183911840456729),(1338,126456656355462),(1339,10268639296),(1340,762659319474357768217977626628),(1341,8744711522236567945300),(1344,108203214782563847118823494),(1345,8006697641899207491636),(1346,8006751685094735937600),(1347,977347095474798616),(1348,10268639284),(1350,9076838540038265970854),(1351,11400380605617169367072),(1352,72844901930781155439952032),(1353,8892186424225972928654),(1355,11437733491712570310678),(1356,810742502202318983),(1357,16980582616),(1358,11474397264393022095380),(1360,977365238222061640),(1361,136905574113496),(1362,1098997064388100192),(1363,977365238222078024),(1364,1126036810940031135),(1365,255046176938117856474140295190),(1366,2548021),(1367,3088693),(1368,1139542104881233948),(1369,626470505333812084208768983202),(1370,3416405),(1372,132506654916774),(1373,8006751703236677795904),(1374,105563384447030),(1375,12953264182),(1376,122609238007904),(1377,4295409688),(1378,76473782548131927001776290),(1379,8053587992),(1380,2352969988615760613352108355387404),(1381,299610809426558417093825658900),(1382,12147228696),(1383,139104597409980),(1384,8006706667240404090934),(1386,12281708608),(1387,11363649242107861958661),(1388,106113342316572),(1389,136352394838068),(1390,106113476534302),(1391,954869236693827668),(1392,10268180532),(1393,262470492037476332793191841836),(1394,139103120662711),(1395,1085498914319466658),(1396,76473450484224450920579234),(1397,626473226745224938658159001762),(1398,7933005284632488460420),(1400,972890232944377992),(1401,3416373),(1403,10367592619970448998420),(1404,2793781),(1405,13208364209366677250121),(1406,217903139613466041255649902612),(1407,1139536612759691426),(1408,2924885),(1409,135805055565988),(1410,3514709),(1412,10268442688),(1413,9150539889658148102169),(1414,3383655),(1415,1139543212849668304),(1416,1139543212849668272),(1417,105564391481441),(1419,10268639328),(1421,36572293687334791498874900),(1422,103367622126017478889357334),(1424,136904701575381),(1425,9076897086833690296498),(1426,136903560208470),(1427,232759326963731764562383650841),(1428,1031448573777617060),(1429,136899398647832),(1430,7822320306140880773172),(1431,7822320290747717984280),(1432,954855486489567305),(1433,10367606130769331109908),(1434,11363716812595618291732),(1435,1121531563521777865),(1436,136904701550793),(1437,1878091758349754388),(1438,711652310518341665),(1439,139104731644126),(1440,136901345738776),(1441,11363649248705133297709),(1442,73753182891143742128226472),(1443,1139514621721690274),(1444,11363716799950899028004),(1445,2793801),(1446,113944505517487427246546969),(1447,11437512784544503603238),(1448,1139514621251829917),(1449,3514711),(1450,76473782570673567390245026),(1451,76473634987712128990462130),(1452,12544182333624451244061),(1453,8892402620099441590445),(1454,8412616123095850721344),(1455,136903560536150),(1456,864791192402665526),(1457,136902151159862),(1458,136905708314840),(1459,136903559659584),(1460,1121513963348828246),(1461,139104731390142),(1462,12544308436063620866068),(1463,76171514154726116985413696),(1465,292180448775620523464566497305),(1466,131952670646369),(1467,1121523316177813670),(1468,75566940623003356736667826),(1469,16711868629),(1470,11474298200596664598550),(1471,1130526116379476126),(1472,1121515618522431560),(1473,138000387637410),(1474,711647912471830561),(1475,1117015316825890936),(1476,2231322579063310946033274303594518),(1477,15348087403687419478024),(1478,103367511405016790554009622),(1480,9298244511516996272300),(1481,8412616116498780954676),(1482,8412616117598292582454),(1483,136901345738806),(1485,136902151143476),(1486,102265185853586),(1487,122609909481630),(1488,17281748995341499459303909360840900616),(1489,71333560125763489279221905),(1490,13208332683068834390054),(1491,864776896871931929),(1492,26599504284276740992450580),(1493,11474397279788466872340),(1495,287228688618555550912372457492),(1496,299616552193145460409961259033),(1497,6896281739058520399835554216198148),(1499,9224227824150620070042),(1501,139104731644094),(1503,963875880957648982),(1504,72846193216377663075401885),(1505,136902083084340),(1506,84628054238689389224984581),(1507,869298643609600157),(1509,1004414877761208344),(1510,105561505865824),(1511,108205022599515166275854434),(1512,13909268418326325411862),(1513,1085494517749522601),(1514,1139548160853319868),(1515,1108012517093875847),(1516,135255903985854),(1519,139103120580767),(1520,12544348968460132958228),(1521,9076883582630132850850),(1524,9076883573833838461090),(1525,9076797979051431313567),(1527,26599504284276740992434184),(1528,136354877857879),(1529,139104731513022),(1530,1085493417432424617),(1533,139102650876063),(1534,139103120842942),(1535,139103590424749),(1536,106115690315806),(1537,84628054382804577703632915),(1538,9150589481488167305336),(1539,9335169512215812751480),(1540,2352977417162469306897847113949204),(1541,56830784658962734433899197080849817622),(1542,139102650900639),(1543,725166955476254736),(1544,76473708774682374568378488),(1545,972895731106570441),(1547,981897982156210240),(1549,869283249304879120),(1550,93696104730988573316341785),(1551,1135026966690889852),(1552,107599010140684363347304516),(1554,7969961827575153287318),(1555,1126030763626258622),(1556,138546586058817),(1557,1139544862318100653),(1558,869298093987979421),(1559,9335151503865019818162),(1560,25390246441303524251942918),(1561,9076798001594171465878),(1562,846786653651262990050518048787),(1563,108312969494662),(1565,20106967047813607907204522087234658329),(1566,707149264137011296),(1567,1004420927289032734),(1568,3456759802610970293228846808983953707041439748),(1569,108203214755541699263193167),(1570,2454463750953809558968432324689928),(1571,1126035161202802847),(1572,139102650818719),(1573,7932964710997578661918),(1574,103366958002694580072947734),(1575,1135029716073283614),(1576,132506654998704),(1577,107598678076773038438522948),(1578,139104060186805),(1579,1085494518957662409),(1581,1135043453593198689),(1582,117659958976631),(1583,626455997485935766587816083510),(1584,138551350992993),(1585,76171551115762211568451614),(1586,13245307245357341409368),(1587,139104597156028),(1588,4949442797771027124376360593703044),(1589,6752310066280509128768),(1592,132506655170726),(1594,981902380337037398),(1595,981897982155882520),(1596,616568497025439374220941607071),(1597,9076798001594171441302),(1598,12544308437712955416644),(1599,1139547058992291960),(1600,9076883573834039787682),(1601,8892199942722308792465),(1602,136353804632183),(1603,106389051217824415813787680),(1604,9150670547930928717944),(1606,8892402629995650343087),(1608,977398225181523992),(1610,30830043577577798159613956),(1611,13909236878833135034399),(1612,9076883573832630419615),(1613,1004420928631373854),(1614,1080990362527146057),(1615,1085473625552068770),(1616,9335137974922920763554),(1617,84628054130599149541924872),(1618,15348127970173154623520),(1619,1139541559890772130),(1620,1080983771162443888),(1621,881448370804924729788667142221),(1622,8486529194685113376822),(1623,968391031363379333),(1624,7969930301278451204229),(1625,68916741666347340694356100),(1626,74357461319984127709347974),(1627,137455665529022),(1628,73752444949314404689027219),(1629,138554572021825),(1630,138554572800097),(1631,1080995317645164735),(1633,1126035162947633327),(1634,106113812078646),(1635,1126035162947510431),(1636,16712106200),(1637,7895918079571503816727),(1638,2048741273107694250538638344658964),(1639,102763306749625409193877529),(1640,1117002665260949529),(1641,93696104744499372198453273),(1642,69520282076803788751044742),(1643,11437445232199360462895),(1644,93696104915636158038458375),(1645,21763099804354644795244548),(1646,120411020517574),(1647,1108018014988288198),(1648,139104932970718),(1649,12544240882069075599365),(1650,851279296895164548),(1651,9187451443338951557268),(1652,1085469776657326242),(1653,13872496543862660726837),(1654,1085494516742758562),(1655,1085493418237993136),(1656,138549740380257),(1657,74357129233564152391721113),(1659,63778253305456582278062212),(1660,136350717157473),(1661,12544321962255732875284),(1662,103367622112502831582208031),(1663,1035937876733272169),(1664,138549740314721),(1665,131952670416961),(1667,1121526065091354820),(1668,138549740183617),(1669,9076770979996407218326),(1670,1121515618656649288),(1671,959366237707739270),(1672,1085498367919128657),(1673,12544240880419002884121),(1674,103366958029716727928528918),(1675,1121527164602982497),(1677,119860996202652),(1678,139104932839614),(1679,12544240882069075992596),(1680,12544240887016878317588),(1682,1112515015532159109),(1683,3088695),(1684,75566940623003906559590578),(1685,119860593524832),(1686,6937351642940008283642415571984406),(1687,124825059259460919809728537),(1688,9335133426783810166805),(1690,1099005318040944804),(1691,3579051193653321211926),(1692,84628054238688839737745430),(1693,1139543212849471689),(1694,262470492037476332790507159556),(1695,84628054238689389493559318),(1696,84628386437726844896854036),(1697,1139523965959733272),(1699,139104194404535),(1701,93091900179186579986096153),(1703,287228688618555566307414523933),(1704,132506050871471),(1705,2454463750953809558968432324689940),(1706,136902151045174),(1707,9335160506666496540830),(1708,1139545961829621919),(1710,137455128600798),(1711,14027448510),(1712,118211795476633),(1713,881448370657337264749968695332),(1714,7969930299079226892441),(1715,16711876821),(1716,93091568137790504300855325),(1717,7121298999746992775313),(1718,1067452079008948356),(1719,933442456991607486040481513494),(1720,1139545960554815687),(1722,132505044238495),(1723,93696104730988573517668377),(1724,76473561187206891449057442),(1725,136905573990615),(1726,12544222866020157857817),(1727,139104932790487),(1728,12953493528),(1729,75264155684704446714396840),(1730,136905372786914),(1731,1031442526463664276),(1732,103367511535625029246705686),(1733,1139543212245663908),(1734,139104396042430),(1735,11474419814281224454232),(1738,1139543212245516464),(1739,76473561164699339545084060),(1740,89617714692196),(1741,954873083440341017),(1742,16711852233),(1744,7822122094977765023765),(1745,102762974708232082422145049),(1746,954848886466486293),(1749,864795044384989340),(1750,119687567288493311217205314),(1752,11363577191111095369757),(1753,136902150914072),(1754,11437373172956055117849),(1755,9076870067985174806567),(1756,124825059259460919339827225),(1758,981897982155628657),(1759,84628054247696588882518036),(1760,1531332181107580948),(1761,309052973831569687480990393065853033804047152106848260),(1762,129660541019333776495550486),(1763,93392766430894901254365206),(1766,73751411787513495417069716),(1767,1139543212379611298),(1775,869283249305419806),(1776,105015642783808),(1777,1139543212245418148),(1778,9335079444064575684662),(1779,9335052405971721043998),(1780,137453853221047),(1781,9335052399374651277364),(1782,1112523264218669252),(1783,76473007717332334281031812),(1784,1099008066954502340),(1785,106115019227160),(1791,1035947774888738918),(1792,1134990677102043160),(1794,107598678058758090038738980),(1797,810733705034899477),(1800,84628054391823321830498329),(1802,9150670559476404813944),(1804,12282175552),(1805,824257699197222964),(1806,30830043577577798159638532),(1807,122609775247516),(1808,131949784727617),(1809,1080973870121099336),(1810,1085493418036633764),(1813,9298244506015948464300),(1816,105565196886068),(1817,32038895686789422534418462),(1818,136905372786917),(1820,421969743244995415558647847415999757533206),(1821,1085498366040023207),(1822,2352977417767780888542386730508308),(1824,106114214813720),(1825,136352395337848),(1827,126456790458470),(1828,126456051982423),(1829,1135044006637436952),(1831,109959551975489),(1832,136900539842584),(1833,1135044006637436982),(1834,16711983320),(1835,309517048717031858147919454238),(1838,83568857112661),(1840,1080989263015518304),(1842,76473081517829324478365854),(1849,9335137965575998079076),(1851,981897982156275784),(1852,131954348826736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218441c80891525 0x55c0bf81a1073e 0x20fc3d382d303ce 0x60c45e85ed19d6) (w 0x15e414d86c1051e 0x22a4455810106fa 0x15e43798811117e 0x15bc63b415782ca)) (q (w 0x2f2c38a41838c7a 0x1ebc1be81570306 0x32ac57141578aea 0x174c25d89451282) (w 0x13c40f485a707ce 0x29344d9880109de 0x20dc41a883d1482 0x2b3c026860f0dce))) (q (q (w 0xc9419c832b17aa 0x21434e86c10de6 0x185c4a04183858e 0x25143c38939039e) (w 0x7a41b8873f07c2 0x26cc530822109de 0x20d43d38a4d161a 0x1a7436086e7107e)) (q (w 0x12ee08282c7010a 0x12ec67f86170099 0xadc05b80bf019e 0x216417f81830ad2) (w 0x1ad42c58187020a 0x391c56e829b0d3a 0x90205fc57915b2 0x12ee1be81839aea)))) (q (q (q (w 0x23ba05fc0bf05fe 0x2fc0ab45d39c82 0x55e2bc88b0817f 0x1bba3d7c69d1762) (w 0x2f5430b8325016e 0x17b42fa8995131a 0x2186082818d0f5e 0x1b445884490865)) (q (w 0xf6c1f0898d0af2 0x20f4526880109de 0x162c36086e7106a 0x2dc2b44449820a) (w 0x26345ea8617064a 0x222e2f685f5132a 0x222444584491265 0x162c082885910c2))) (q (q (w 0x15bc60b44498d3a 0x2b3a42cc5751aea 0x305c310863d0dea 0x21641c0856f044e) (w 0x112446987d5076a 0x1ad405f88fb132e 0x22ba05fc5750de6 0x1a741738ac31762)) (q (w 0x18fc58885608893 0x17b42fa8c5f1072 0x1126224828f0c9a 0x71c47b811718d5) (w 0x90208bc2190392 0x112449886d704da 0x112627281170af2 0x300446886d70e95))))) (q (q (q (q (w 0x169a224c4e50892 0x16822b0c7071a22 0x1c542b78707103a 0x218655f8448903b) (w 0x1394430874d12f9 0x3a46344861817e 0x2400982e9075e 0x1ad42b7827f001e)) (q (w 0xdf46ba85790aea 0x23dc2fb84549117 0x35d444581c90396 0xac435a886106fa) (w 0xb5a2fbc0bf0aea 0x26341e6856f17ea 0x17b42fa8933132a 0xc3a16bc6d711f6))) (q (q (w 0x2cfc430c7070476 0x355c31e8de11117 0x24ca446c6d7182e 0xb5c3d7888905da) (w 0x25b44cb84e511a6 0x216216bc0bf0bee 0x17dc4b682d7070a 0x12546b240bf817e)) (q (w 0x61c70885a71112 0x17ec2bc898d1162 0xf6c4b28933132a 0x200441a84ef0da2) (w 0x1e94527876116a6 0x36341b48a61020a 0x15d43ea88d30b0a 0x1bcc6ae817903aa)))) (q (q (q (w 0x223216bc0bf0d6a 0x188456785f78ade 0x1f5416b896d1bc2 0x36346ae817903aa) (w 0x15d4010872b017e 0x169435a84e50de6 0x362415c40218f0a 0x1d6c3ac8af3149a)) (q (w 0x4040cc80c50242 0x199415c40bf8536 0x2bcc52684f114ba 0x252a16bc75b0eb2) (w 0xb5c090478585ce 0x1e163c2898485af 0x1ebe07d80c505ad 0x2b1a446cc970da1))) (q (q (w 0x2314512838b0fd6 0x26142728c850af2 0x24423fac6b50fea 0x2e1c6ba83b51072) (w 0x22ce2ba892906fa 0x217445987f511d1 0x169437e864d0e5e 0x1ebc45047f58716)) (q (w 0x231447481870b16 0x22ce17f83250af2 0x2bcc5268d890575 0x2c0c3ad8759039a) (w 0x2bfc14d8b6b1a72 0x3ec0628329130a 0x231449488a105ce 0x137c48888e90af2)))))) (q (q (q (q (q (w 0x23a40c3858b05fe 0x1fd44598579118a 0x1e92194c5a50042 0x23060828db51b8a) (w 0x9b41b48985158e 0x244419486d316d6 0x23a41c585a51166 0x3212194c579118a)) (q (w 0xca627283290e9a 0x2fcc3ad8b3b1605 0x284c2c28121079a 0x26144068101017e) (w 0xc945158a1d05ce 0x5945168929144a 0x2b1c0cc80c506fa 0x22ce2bc88c50716))) (q (q (w 0x10bc19181491231 0x284c5ff8d25044e 0x19242448a1d101a 0x261438a86870da6) (w 0x137c2cf8b6b1abe 0x1bcc35a89110152 0x15e44628929144a 0xe2c563837d02ca)) (q (w 0x28ac5f888b28153 0xbfc0cc85510152 0x16942728329158e 0x2314494838b0042) (w 0x252c3fa8a2d0af2 0x52631f881c8153 0xd5c2728839147e 0x31dc09d84488653)))) (q (q (q (w 0xa3c18884551bfe 0xe2c27287bd0aa2 0x4ee17f85750ade 0xe2c43d87770891) (w 0xbfc2bc88a9117e 0x4ee2bc813b1186 0xca61a38c9f0651 0x28fc6ab86d70615)) (q (w 0xca4567856f0c42 0x23bc27282b10d6a 0xc2e09d838b0f7a 0x20e451f8c9f0291) (w 0x28fc096839e8293 0x24e2096cacf0c42 0x293408284ef07c2 0x21d425189d28893))) (q (q (w 0x218c25188d88aa3 0x21ac2518ad08eef 0x169c2a887770892 0x194c0c887150b0a) (w 0x188451f812d0526 0xf41748329159e 0x200441a85790d6a 0x151467f86e7107a)) (q (w 0x1122096c69d0d82 0x246c4658cc50b16 0x1b9c41a8949025a 0x4ec185854519fe) (w 0x752096c69d0d82 0x151444f413b82f2 0x260c44688c11316 0x39946ab874d06d2))))) (q (q (q (q (w 0x230c49288e70ade 0x139409686d30276 0x31da096c5790d6a 0x15bc170827f1022) (w 0x1bcc1c582ff05ce 0x35d42ba81650af2 0x1ef2174c4bb06fa 0xba61c582e90ee6)) (q (w 0x2dac2b785751951 0xdf417486d30276 0x1ad40548727025a 0x1b42054c0210b4a) (w 0x25b2096c10517a2 0xf842fa812d0bee 0x234c2ba84e5132e 0x25b42fd888c85d3))) (q (q (w 0x5cc0208369132a 0x10646982e91b1a 0x22240c687af02ad 0xc9449980411576) (w 0x162c4ce86c1007a 0x36344cb404191a6 0x2234096836907c2 0x363408341578bf6)) (q (w 0x2ec446085ed06d2 0x25b40ab8abb1112 0x22c460b863d194e 0x18842bc856f132a) (w 0x162c0208acf17aa 0x1bcc35a803d11a6 0x26742ba88fb0d3a 0xedc2c38dc28083)))) (q (q (q (w 0x104c2d384e70046 0xb4440482b70ad2 0x1e9c3a487cf1002 0x20d441e89950336) (w 0x1b9c2e5886d107e 0x17d434184950956 0x2aec59f865b07c2 0x18f4192823b047e)) (q (w 0x204460b8acf1112 0x22c42b784df0c42 0x265c14d8579044e 0x379c1da83690702) (w 0x5943ea88591aba 0x26644c485750082 0x1cac393899d11f6 0x1ad401e86c10d3a))) (q (q (w 0x2a437980210b4a 0x4145be88508047 0xdd43a540418536 0xf8402089850dae) (w 0x23a44cf84e5143a 0xf6c2ed894a820f 0x267c16380410712 0x11dc6c686d311d2)) (q (w 0x28f20abcd8d062e 0x2fc40838a87011e 0x23a44cf803d02ae 0x20c1f183a8820f) (w 0x2a1c12780cf1686 0x4d44e08af30ee2 0x1e9404788490266 0x104446286a70f42))))))) (q (q (q (q (q (q (w 0x4141b7804114c2 0x26142bc8a130536 0x41c4868bd5190a 0x1394474858b0326) (w 0x28944e186b5007a 0x20e379899f0c12 0x35d41c086f5044d 0x24a41da82d50c7a)) (q (w 0x35d2067c575170e 0x33c4888acf02a2 0x15d40418b87076a 0x24a44cf872d0fb2) (w 0x1ad401080a90046 0x23cc0a440218b4a 0x8e1a98357068e 0x2b3c31082f303c9))) (q (q (w 0x20e0e4800711e6 0x25ec16281cd04a5 0x2a6343894f12fa 0x357c497828f0cb9) (w 0x28fc2ba88470c7a 0x8c2b78acf0c42 0x354a067c4e50d6a 0x2334162818d016e)) (q (w 0x1b0434c8253039a 0x1eac4a082c709ea 0x33c179804d05ea 0x4ec51f8d570d0e) (w 0x183c2b786f317aa 0x13940118acf0c42 0xbcc68740cf8d6a 0x33c00688f30106)))) (q (q (q (w 0x13940118bd50d6a 0xbcc4a140838de6 0x1ad409d808312c2 0x37cc27a8d528107) (w 0x25ec05b81870d32 0x2a446888af195a 0x4ec36086d7129e 0x2b3c30786f317aa)) (q (w 0xde447b8a3e8153 0x188404180a91aae 0x13940118acf0ade 0x259a011c5790d6a) (w 0x8c39380839cf2 0x8e39580210b4a 0x9f431f84e51039 0x23ec5a380a99266))) (q (q (w 0x1e9c5268d2c819f 0x1b04373883f106a 0x33c0a4c369020f 0x4142c586990bda) (w 0x33e4ce895111a6 0x186405482630cb1 0x2d1c31f80cf132a 0x2a64ce88fb12a2)) (q (w 0x98c067c7071241 0x2d1c05489971b1a 0x2a64a8899d11f6 0xb1405b8d531599) (w 0x17b434c8253039a 0x5245dd41518d0e 0x41436085ed02a2 0x1a6435a8acf0c1e))))) (q (q (q (q (w 0x18f43798bd5132a 0x15d44a8856f182e 0x24cc71d85e68293 0x265c6ae84870906) (w 0x15bc60b863d0292 0x26742ba86f30152 0x15e445881870b16 0x37843a540a991a6)) (q (w 0xd74054896d0dae 0x13940118951133a 0x1c9c39580210b4a 0x211c17984ba8047) (w 0xdf42ba8d750ade 0x198c6b786e68153 0x8405480828293 0x35d2054c0230e4e))) (q (q (w 0x2b1460b81518702 0x15d43ea83b50ade 0x25444ce88fb0de6 0x1cac39380230152) (w 0x29344fa40238042 0x34544eb40a9949e 0x2acc3fd84a9149a 0x61c2c582d50ac2)) (q (w 0xd2c6748579118a 0x16c4eb41579252 0x4140ab417390ee 0x252c31f812f130a) (w 0x24a44b48b4711d2 0x55c0678a1c82af 0x25a4494834b19d2 0xa9c6e640cf9296)))) (q (q (q (w 0x2dc24a865d19d2 0x1d643fd881f0b4e 0x1ad454488a11a5e 0x23140c3858b1252) (w 0x4bc4c2836f0af2 0x33c4b489110c7a 0x1694721899f1296 0x8c010896911d2)) (q (w 0xbcc011894a819f 0x25a406787d9133e 0x89a067c0230042 0x2e1c1da82d502a2) (w 0x4be494857506ba 0x4bc3ec8e43133d 0x33c010802312d2 0xd5c51f821c8043))) (q (q (w 0x33e26086928047 0x4be0e481cb08aa 0x15bc51f85a117d1 0x4bc01181f30c42) (w 0x15d436586f30d6a 0x45c3f5888082a3 0x139448f88cb1152 0x28fc31081f282af)) (q (w 0x23ca0cdc6cb0046 0x2dac724819b02ae 0x2174181815104da 0xe2c09d85790e5e) (w 0x169435a84e50dfa 0x193401086cb0dbe 0x55e365885682a3 0x1d2a0cdc2ab185d)))))) (q (q (q (q (q (w 0xbbc2bc8dab094e 0x87636584e50482 0xdfc21d88c11065 0x240078c7706d2) (w 0xb846ab85a10026 0x7cc31085790ade 0x1ad4272812f043a 0x55c2ba86cb0de6)) (q (w 0x188411d865a825f 0xe24131865c843b 0xbbc4778360849f 0xc5c10e8363049e) (w 0x338424186cb16d6 0x22ba10ec12f0c7a 0xc1a127c96d0662 0x9b60a8802102ae))) (q (q (w 0x5e448d86c5011d 0xdfc46588a91102 0x2dac0ab826d1bc2 0x18f467085850d96) (w 0x15e40f98621025e 0x16940108151043a 0x2ae418e8b78811f 0x137413e82030712)) (q (w 0x23c1778cc90cba 0x121c241821d17aa 0x4bc31e8b6b19c2 0x1b2c37985a50d6a) (w 0x3382047c1510042 0x15bc423863d10c2 0x7cc18b857506c6 0x23cc1bf86210af2)))) (q (q (q (w 0x211c24a87ac825f 0x21a4148856f0b4e 0x33243c08a8300b6 0x24bc05487590ff6) (w 0x64c3a5812f129e 0x233c44289510b16 0x15d40a88157011e 0x169435a803d09ca)) (q (w 0x23e01086cb0dbe 0x4be36584e50e95 0x22a408b88c11101 0x219a08bc4e51196) (w 0x1e9440085a7094a 0x2840c888cd14c2 0x7cc123823d0736 0x45c51f837b1072))) (q (q (w 0xc0c6ce838b06d2 0x123c24180a18af2 0x4bc2b784e50b42 0x2444608c7682a3) (w 0x124424280a08123 0x235a050c3791262 0x4c004800f0122 0x5440508ce08123)) (q (w 0x15bc1bc89310122 0xe2c08b883903ee 0xc0c097836906f6 0x169a048c5830af2) (w 0xc0404840a18eba 0x10fc44440919736 0x234c39688e6822f 0x4be097802082a3))))) (q (q (q (q (w 0x64e10b821b0711 0x85e4c1872d12d9 0x22c210ec1570041 0x9b6062823d8e5a) (w 0xb5c090866b1665 0x32a43968c168557 0x34c419882aa85af 0x2c4c174c99d1186)) (q (w 0x5442c580fb031a 0x24410e81170af2 0xc2e04785a50042 0x85c17488c10479) (w 0x634185857905de 0xda410e811701f6 0x2440a8858b025e 0x4be04785a50042))) (q (q (w 0x4bc0a8c45312a1 0x842d2808f0122 0x2461808240811f 0x3382097c37d1aea) (w 0x1f5460b821d8c7a 0xba631e8512847b 0xc2e1c08385055d 0x215c13f80bf18ed)) (q (w 0x8f4198818305de 0x37fc362857905c2 0xc2c68e85851b0a 0x1b2c22a83af0d26) (w 0x1ad4004800f0762 0x15bc17480130de6 0x15bc17488470aea 0x842d28575025e)))) (q (q (q (w 0x2dac048412f811e 0x2652048c37d0d96 0x340c49941838e5a 0x840478091047b) (w 0x9b469842e1825e 0x4043d287610242 0xc1408b8ba71b6a 0x2f7c1b4821705c2)) (q (w 0x15d416b859f16d6 0x2440a885790ade 0x1694365808f025e 0x26cc3e9408f8042) (w 0x31457b8d408123 0x1792097c29b0662 0xc0f2426d952e 0x99c5a381f909c2))) (q (q (w 0x33c0a041e58d6a 0x180416884750532 0x1e9c5dd882506d2 0x1fcc31882590172) (w 0x13bc5c481fb1556 0x1b2437986b507a6 0xf8416380850202 0x16ac2f785cf0b5e)) (q (w 0xe0c46640cf9282 0xb8647785850b16 0x2d1c5b582631ce5 0x33c2d88bd50482) (w 0x193447788ab05c2 0xd742ba86cb0de6 0x2d0417b8579174e 0x1ad43658b371272)))))))) (q (q (q (q (q (q (q (w 0x2ae42438240819f 0x2a8c6c6869103ca 0xd744a1887f1b0a 0x171a0f2c2c70d6a) (w 0x2f5466482c109be 0xb0637986b50c32 0xb860e58d851235 0x2e5c16080cf03ca)) (q (w 0x33e010808f0b4a 0x23c01082f70479 0x8404782fb019e 0x23e28e89ce8043) (w 0x26ea067c021127d 0x7961a38839193e 0x1b5c0e0837f0e95 0x329a0e0c5751226))) (q (q (w 0x8f631e86d71116 0x25e2160c59f0769 0xa0c4e7430b85ce 0xca64fe85fb0182) (w 0x237c1a3c37d1ae9 0x257417f88951762 0x15e445d89fd0d32 0x15d42b78d2b0652)) (q (w 0x33c1798021051e 0x35d21a5c021140e 0x214446f82c10422 0x1e9c31e89130536) (w 0x8f46154211907e 0x70648986b50382 0xfc403684a90865 0x17ec06089cf1542)))) (q (q (q (w 0xc3446f423d93fa 0x10cc13884871092 0x273c03684a90622 0x844373850d0a3a) (w 0x13944ae81c112f2 0x264c34c86c11226 0x22ec695823d05f2 0x27f401e85790ade)) (q (w 0x40437742118aea 0x70419880c512f2 0x65c29084e512ba 0x8ac3c341c19326) (w 0xe4c33882a1045e 0x237c1b78cd314d2 0x26bc12582c1064e 0x8be23a81971402))) (q (q (w 0x19744ff84831ab9 0xb140e6820704a6 0x2b1456782a70c1e 0xe5405c822f168e) (w 0x1d8c5208a4d024a 0x20d405b87b90f4e 0x1b9c6a9883f106e 0x1bcc34c86c1135e)) (q (w 0x25e408081970a42 0x18f4489835d194e 0x273c101817c8173 0x2e42fd80c10652) (w 0x15bc45d8d2b0382 0x15d410888950af2 0x1ad44fe834b1326 0x2e60108a07019e))))) (q (q (q (q (w 0x15bc0bec5751a55 0x33a437f82268383 0x186434486f70bfe 0x357c18b8ce88423) (w 0x2f5431e86570cb2 0x2e430c81c10422 0x2e606780211226 0x223a108c0c50ad1)) (q (w 0x23fa117c5210a3a 0x25e429080c50536 0x1b0417f82e7112a 0x92e17f8894847b) (w 0x39842bc88bb1762 0x1ba44c989fd0d32 0x1ec46da42a18042 0xa8417f823d112a))) (q (q (w 0x20d43d38b0d0c56 0x1b0450086e7107e 0x1a6473085791176 0x70438c8979127e) (w 0x2e450286e91326 0x27f44ff85ab140e 0x1484125423d8042 0x1ba44c9893f047a)) (q (w 0x8f60108a070172 0x143428e8d65139d 0x237c5d8888d112a 0xda41be8483090e) (w 0x1b4c3218b6b167e 0x39842bc88bb047a 0x1c644bc89fd0d32 0x2e437489930382)))) (q (q (q (w 0x163c010893f140e 0x2e43748993127e 0x23fa11ec021140e 0x3140808db5100e) (w 0x1e9c17f88951762 0x1a7414d86d1107e 0x15e445d86c11402 0x92e4c9871912f2)) (q (w 0x22544e7806d0de1 0x92c28685210a3a 0x27fc2f882f312ba 0x24fc0e08b6b0da6) (w 0x1ba44c9823d15fe 0x844898a07140a 0x327402340b98172 0x269c1b4847e808f))) (q (q (w 0x8f60808835169a 0x36d2125c0ab01d1 0xc0449f42a1953a 0x25e4177893e8583) (w 0x2e418280ce858b 0x3141978120819f 0x264a186c101032e 0x8405c83278582)) (q (w 0x2574365830c8653 0x33c44a851f0172 0x2e449f82fb0042 0xb1401085791176) (w 0x273c01080b90652 0xc940dd40218042 0x150c54d40cf949e 0x264a010c0b90042)))))) (q (q (q (q (q (w 0x11541d740b98602 0xdbc340881e8377 0x26342f98996861b 0x840f84329933a) (w 0x8f42c28b1c83e3 0x293417f88910202 0x25642fd86d1106a 0xf8428b81f105e6)) (q (w 0x1c9c4f3813b13c2 0x8401e872b131e 0x4ec17389748277 0xf4395898f03e2) (w 0x4b446d413b8042 0x2cfc5dd858506fa 0x20d45868afb0c62 0x17ec010803d0da2))) (q (q (w 0x373c4f0412d87c2 0x19dc1738975025a 0x7c417989590276 0x1cac393898f13ce) (w 0x145c01e80211216 0x4ee3a28a9a825b 0x277409689e909ca 0xf401089cb13be)) (q (w 0xf6c605412d83e2 0x1d642f38a4f149a 0x1b24528812503ce 0x1bcc575432f8202) (w 0x263c4f38a7b051e 0x242c37e872b0e4e 0x27a21a5c6b30b62 0x27a21abc34b0602)))) (q (q (q (w 0x27740f8834b0276 0x4b4010803d09ca 0x29342c284ee825b 0x4ee0808835047a) (w 0x23fa11ec2ff03e1 0xd2e19283591b42 0x83c21880351965 0xe7c0bf812500aa)) (q (w 0xf6c1b481e70696 0x40409d8db505a6 0x1d8c11e88910a9e 0x17b4368883f0f4e) (w 0x25644ba89e10536 0xbcc173828f1b9e 0x1b0428c872713ce 0x4b448584e513d2))) (q (q (w 0x844ef81f113ba 0xd5c0f88301007a 0x7c4010803d13ba 0x83c3c98818847b) (w 0x236c13384290152 0x18fc6ac8bbb0cba 0xc941a68b5119d2 0xa6c36589e71216)) (q (w 0x2a6c286812f116e 0x25d418288910202 0x1cb417d895905de 0x263c39589e9025a) (w 0xf44ee81f1047a 0x102c0b140a98042 0xc3424380b7085e 0x236c67081b7063e))))) (q (q (q (q (w 0x2dac1488ce9041a 0x12a418882e90c7a 0x18842b984ed136e 0x22dc05481f303ee) (w 0x242c4ef86a7025e 0xbec4ac86cb13ce 0x22440808a9b0a1a 0x1cb41778975060a)) (q (w 0x1cac0f889e9025a 0xf44ee823d131e 0x293c1df412d8042 0x35042c287591a3a) (w 0x1b2408080c5017e 0x6de2bd8548817f 0x2a405f88b7082e 0x14340968bd5064a))) (q (q (w 0x2a6c448897512b2 0xc1417786f305f6 0x1cac39689e913ce 0x27740f8823d131e) (w 0x8601e80211216 0x2262047c519011d 0x34aa054c8bf0332 0x15140ba40bf878e)) (q (w 0x1cfc66b831a825b 0x40e0818a0283e3 0x8361ed84eb04d9 0x34fa11ec3e10275) (w 0x2ec3a0426d8202 0x1f0c3be430d8192 0xd2e1e6842e8637 0x29344d985d109dd)))) (q (q (q (w 0x265c2f68994869b 0x10d4024842a86af 0xdd60628d5286c3 0x1e0c39f810319b1) (w 0x221c0c36b0f16 0x13ba1c4c4a9095a 0x30d207fc0ff07d2 0x17ec4834395897a)) (q (w 0x2d6c11343a9922e 0x1be437d89010bc2 0x18dc676839d0d12 0xbbc4a243b786f2) (w 0xf4e16d8712877f 0x1cac4cc82e71289 0x28044bf83bf144a 0xf8e2ec86e6877f))) (q (q (w 0x4821f4c67d0a01 0xeaa0b3c16702da 0x2cd426a402f805e 0x149c066812082db) (w 0x1e623080788817 0x178c2f0805303f1 0xae442987028823 0x10a619e86a301a2)) (q (w 0x18b221dc6a11a9d 0x354a21fc6770d06 0x2c944fc444981f2 0x25dc173893c88a7) (w 0x1b0c07c837488c3 0x7240e5869288ef 0x256401e895a88ff 0x1246010893c891f))))))) (q (q (q (q (q (q (w 0x314a252c021121d 0x18644f744a78772 0x137601e893c8977 0xb7e17382df125d) (w 0x26da26ec4dd1275 0x2d3a270cc75007a 0x1b5459f44e79a4e 0xfa633b83e889d7)) (q (w 0x13b634d869d12b1 0x1b9a27ac52d1aa5 0xc08a45138a5a 0x15261e685c68a33) (w 0x154632183fb137d 0x482108c33d0421 0x2c2a2b0c1250036 0xe45d945838a66))) (q (q (w 0x163e6718121024e 0x167e4b2805318e1 0x135401c801f074d 0x1686090812709a6) (w 0x1f122d2c3010f89 0x1c944f545d1860a 0x176e39689e68bb3 0x3132150c29b0541)) (q (w 0x1d645798a4d14e6 0x147c06281ad0eb6 0x48407c8930835b 0x72c2f245e3831a) (w 0x243c36c83f5038e 0x16642ca88468bef 0x10ac1cc802e8c13 0xfd436c87b30a7e)))) (q (q (q (w 0x18ae010895a805f 0x1ab42e48d6d0e75 0x1c00885d08b93 0x17464948881001a) (w 0x11fa2acc6190ab1 0x11fe37984bf0d6a 0xf7e23c83df0825 0x2f52209c6d508fd)) (q (w 0x18642e5447f8de6 0x172e0e581c50d66 0x44411872b1225 0x1744316c00d000e) (w 0x194e25c84d48ba3 0x196e0e581c51651 0x142a331c71d1225 0x1c54345863d0802))) (q (q (w 0x1002340c6d50e26 0x174c2e8468b8902 0x23ec18088ee8ba3 0x174e39389290e5a) (w 0x23ca378c4130949 0x2dc06684cb1206 0x132e08c81c50392 0x33426586b711e5)) (q (w 0x29042ee8ad68997 0x17760e886a715e6 0x244a37ac7e11211 0x1b6454645d38ba6) (w 0xb5e16b8d2a8dff 0xb5a397c53d1535 0x1144222844b0716 0x1cfa16bc64d0ba6))))) (q (q (q (q (w 0x102a05ec0bd0196 0x112c6de40cb831a 0x1d162e98451088a 0x192a3a5c7211055) (w 0x87c1bb8cb7196a 0xbdc18082eb055e 0xec432686930daa 0xb5c60b83af075a)) (q (w 0x174c22284510896 0x1bcc3a542d78daa 0x1aac3a542d785ae 0x11442258d2b05ae) (w 0x271216bc5d3088a 0x45216bc2d70e8a 0x305a325cc0d15ca 0x1c6c42587230b4a))) (q (q (w 0xb5c63a80211056 0x174c22884450896 0xf43508a3085af 0x1d160108a308b4b) (w 0x1cda070c0e109c5 0x205412f474b8176 0x2416b425f8bae 0x1bd452445d79952)) (q (w 0x10ea37ac515096a 0x288c268443b867a 0x13463528ab51482 0x4923a6c61b0b85) (w 0xe3e02b81eb071e 0x371a3aec3731929 0x1dc6062825b01f2 0x1dde244848d0a05)))) (q (q (q (w 0x58a3bec6bd1971 0x1df2057c0ab015e 0x38e4168477d8986 0x1eae3568d348f03) (w 0x1ff2070c3cf01c1 0xe8a1e7c805144e 0x2b41d643a388be 0xbbc49740ad8066)) (q (w 0x1eb6311851088bf 0x141a3d7cc651501 0x11342c047b18212 0xfbc00447b38886) (w 0x1194423415f82be 0x13ba3dec55f0906 0x4045268db91016 0x25ac5bd862a8f87))) (q (q (w 0x117e22f894e8f8b 0x1f4e3758541060d 0xf5c02a800319a9 0x16b41d9846911f2) (w 0xc142ff85c7110a 0x256431c823b125e 0x123c0f981550e5e 0x211a3f0c96b0f8a)) (q (w 0x34745b585950b72 0x1f1424786cb0fc2 0x128405045b992d6 0x34744b385e30b0a) (w 0x8c4428e0b119e 0xc0c6068aff0602 0x256436588f30b72 0x123c3978b2d12ae)))))) (q (q (q (q (q (w 0x117c163815503e6 0x2212050c96b0f8a 0x6740cc89510606 0x192467040a18142) (w 0x2d442b988470b32 0x7cc05088ad0af6 0x25ac3e2848f11e6 0x347457f81508143)) (q (w 0x23cc30c86250c12 0x16e64b587c5091e 0xc5c2f1c26b044d 0x197a324cd1d19c2) (w 0x58416387d3040e 0xafc41c863908be 0x341c2bd87bd0d96 0x8fc324860908d2))) (q (q (w 0x123c47981f30142 0xafe2dc896b0f8a 0x15ec15f8b9b1b55 0x28411f86490c12) (w 0x123c47985b903e6 0x2864ae896b0f8a 0x24dc30485df02a1 0x87c47a826b04c6)) (q (w 0x1b2c3e2848f12ba 0x5444ae421f92d6 0x182410e884684c7 0x358a10ec57b0ae6) (w 0x74c4b085ab0bde 0x2fac3bc887f0452 0x233c26c873f0b3a 0x1f9401c80f300b2)))) (q (q (q (w 0x344c69b88f91812 0x98c10e88ad1c16 0x254c479894f043e 0xda44af86a50d96) (w 0x2844ac8b9312ae 0x22140d1872f165a 0x25ac3e2848f060a 0x24bc177895d12a2)) (q (w 0x18fc0a841d39736 0x34dc07c845e82a3 0x233c050895f0772 0x123c0e9895d17f6) (w 0x22143e2895912d6 0x18240fb8b51115a 0x1cbc4ab88f31a3a 0x25ac3e2848f03a6))) (q (q (w 0x2e6c0a886df1512 0x1b2c0e98bbb12ba 0x12bc26b40a192d6 0x3a600180e882a3) (w 0x74e551867b1b09 0x197c32e82450bc5 0x2e6c4b4421d862e 0x1b2c5ec809e843f)) (q (w 0x98e3578b36848b 0x15aa15fc59d0681 0x11e42d3445f87b6 0x135e2568cee891f) (w 0x16e6140883911d9 0x37c22f1c2ad0169 0x1c9c4ae46498c36 0x337402884008f8b))))) (q (q (q (q (w 0x16402b87388fc3 0x12143de84ea8fd7 0x1cac57047f58c56 0x1b74679480792ba) (w 0xda460488ce8dbb 0x254436a8bf3181a 0x1494315872b1bd6 0x2214404ce0b0332)) (q (w 0x13b44ae88ad100e 0x211c2aa857312b2 0x13b623287bd0fea 0xffa36ec53f0db9) (w 0x25721ffc9650b3e 0x13b6276896b0e3a 0x292a3dec6d71901 0x121424087f594ae))) (q (q (w 0x14e425f85009017 0x38c4050480d8d9e 0xfc66c4811843e 0x2ce0598968807f) (w 0x259a40ac6fd0142 0x2bfc5b548198e4e 0x1b545aa481d8daa 0x20960338cf6903f)) (q (w 0x1bf405087c512d1 0x212639589508f8b 0x1bf405089690ada 0x1f144b3861f095a) (w 0x18ac304895d125e 0x13b42b6892e90a3 0x254436a8c810c42 0x259c4798851102a)))) (q (q (q (w 0x2844b4862b0f8a 0x15cc42344ed8dfa 0xa4c6b547c58af6 0x18f42cc84ea902b) (w 0x2844038968908f 0x22b2428c6fd100f 0x25a444287c51012 0x25744ac86fd0142)) (q (w 0x25a442889b10aaa 0x1eea3e2c6fd0142 0x16b41fe462b8c56 0x18ae272862a87fb) (w 0x30aa3ddc6d51901 0x202636a87bb0046 0xd2e03183f30695 0x2146393884712cd))) (q (q (w 0x2c07445558aaa 0x13de0d084f681d3 0xf12429c6f90b35 0x2cd45ac43c595ce) (w 0x2ad4402874901a2 0x14cc61d48578ffa 0x17fe2d685fe90b3 0x11b6018846d07ad)) (q (w 0x1d2a42ece4b1299 0x8ec16c474b8192 0x31445c423b862e 0x21864ad82d99126) (w 0x1ce21e1c01f0785 0x2c8a431c0f101ee 0x156449244c98992 0x20ba434c1c50ba6))))))))) (q (q (q (q (q (q (q (q (w 0x174c49242d785ae 0x21ae2628b56905f 0x27e411785351399 0xf4449422f867e) (w 0x63c46f433f9122 0xe342e1418f90e2 0xf44fc438d8d72 0x15c4074487593d2)) (q (w 0x10c2271c4c109c6 0x10d2440c3ad0756 0x22a61e3888b895a 0xc6e1f5831b0b21) (w 0x1562456c0c51945 0x156630c8df1123a 0x22ce2e885331225 0x2492460c1791235))) (q (q (w 0x23ca0bcc5d302f2 0x1e9c476ca5f12c6 0x23d62fa86e7107e 0x1a6c36181791236) (w 0x3e447648fb81f2 0x1fbc331892c91db 0x293c41a8513014e 0x23ec3fb8c5711da)) (q (w 0x441b4869b0ba2 0x232c0e5800d000e 0x1b0c2e9892506fa 0x198e459837911ee) (w 0x23ee0538d8f11d9 0x24940e58c570cb6 0x24b434b86c30ba6 0x1b0c47a49018826)))) (q (q (q (w 0x1a5c46088f581f2 0x104c480892d120e 0x2d32460c5d3124a 0x17ec2f486e707b6) (w 0x246c6cc86d30c6e 0x24940e581c711ea 0x24b434b86c30ba6 0x5e447d41cb8042)) (q (w 0x1a5c0e587f70cb6 0x23044878021125a 0x1b0c00680070022 0x232c1b48adf0ba2) (w 0xde451f88f706fa 0x2eac06688f282f3 0x174447788ed05e6 0x5e434d8663121e))) (q (q (w 0x1b0c1be88cb06d2 0x22cc1bc8a3f11ee 0x1ae46944179947e 0xb442c882d28397) (w 0x17a620085068b23 0x20ba2e9c5d30fdd 0x172c41742e185c2 0x169634d85a48b97)) (q (w 0x1e2331c6ab1545 0x7140564079846e 0x71608c822e815b 0x1782117c6b3081d) (w 0x1ab43a6440f8d9a 0x1ec626387b08bc3 0x105a3f7c5991015 0x1a9425344178ba6))))) (q (q (q (q (w 0xede36b83b6894f 0x872289c69b0a25 0x16643fa421d8476 0x13de29884f68ba7) (w 0xba18dc0430635 0xee4268402f838e 0x5263638148838f 0x2421bac69d06e9)) (q (w 0x1a6c27a40918202 0xfe363803e89a3 0x8321c7c0fd071d 0x14545d5420d89d2) (w 0xe06362838089d3 0x13d64ec85f5143d 0x1fd647185ed11c1 0x1fde50f85ed1429))) (q (q (w 0x1814301841512fd 0x228c066896a882b 0x18161e486488c07 0x2fa2324c2f31299) (w 0x248a405c6d706fe 0x22ce093812501fa 0x15c3a089231139 0x29c244ec8b300b2)) (q (w 0x2112459c6a3067a 0x36c2460c109021a 0x844f848cb8e92 0x23d6010894c91db) (w 0x36da47bc3011341 0x68443c48fb8d12 0x240e0cc83749203 0x192608c86490c05)))) (q (q (q (w 0x241e28784b5175d 0x24264c382e71299 0x318432489070202 0x169651885a51412) (w 0xed42ef8597183d 0xa4c1a38bc70c7e 0x28bc1be892d1906 0x68c4d081a110f2)) (q (w 0x6344758199118e 0x16965188a090b4a 0x28c450482ff18c1 0x5e22d2c5a51146) (w 0xa3c49089c90c3a 0x16962d2894c8c93 0x9121c0ccd70701 0x165c38942458c6e))) (q (q (w 0x3ec52c49078df2 0x21742d2490d819a 0x143c25a8e3c922f 0x394c0d180cd0d52) (w 0x245c4a685a51412 0x143e4a685a511ee 0x253428782fb0141 0x161456540a18b4a)) (q (w 0x12dc25c87f88a1f 0x387a2d2c4d309aa 0x11cc31747f983ee 0x1c7410f4473848e) (w 0x18bc2aa896a8c5f 0x11bc3044555843e 0x23cc0118809159e 0x87e10f88190daa)))))) (q (q (q (q (q (w 0x293c5268b8d05a1 0x1b7c408462f8d92 0x20662568cb09023 0x1a3c45a802d1651) (w 0x23de17283fe91e7 0x922059c8110165 0x15841d2446d88da 0x63452380fb072a)) (q (w 0x2cc70d43a58b16 0x3ec27740b3925e 0x246607784d0922f 0x257210fc6b3043d) (w 0x18ae40889690c56 0x20444b4871d100d 0x15ec705480792ba 0x3e40c6860909a2))) (q (q (w 0x21444da88cf0f8a 0x25ac276821f181a 0x22144a786c30e3a 0x2564059881112d2) (w 0x18ac4ad895d0aaa 0x25a44ae8849100e 0x16420d40b39022 0x106e0c084d0843f)) (q (w 0x134602d81891889 0x1832276c44d10a5 0x794384448b8916 0x155617f893c83cb) (w 0x18264c8872b13d9 0x14cc4f645558aaa 0x27b22aac5551126 0x2ca306c9f70e4e)))) (q (q (q (w 0x16b420842f585ea 0x2ca208c6d30c6e 0x17b442c43438686 0xbfc490889313e2) (w 0xdf446e8c5d06d2 0x27bc4d88377193e 0xa6c51f862115fe 0x25dc4878ca10166)) (q (w 0x1b42315c93d06f2 0x12ec32c44e789ce 0x18fc43088ff0bda 0xa6c192883906b2) (w 0xa3c0598977073e 0x24f417f82f305ce 0x18ac6c689f10d7e 0x1cac38e899113f6))) (q (q (w 0x18342aa890f13da 0x14cc07c83748977 0x1c141878b9e8aab 0x18dc6768d5d06fa) (w 0xc3e3798d8d03aa 0x169a315c0d11a41 0x20042c784791886 0x20f43b18ab5161a)) (q (w 0x33441f8837106a 0xbfc05988930da2 0x17b42d5893d05e6 0x27c425d817f13e6) (w 0x1b0c48789ed061e 0x2f523e2ca3b13b6 0x27bc30c85b915d2 0x16e6379890f0f8a))))) (q (q (q (q (w 0xbfc05985551125 0x1b0c25d817f05e6 0xd1c46e85791172 0x79430c89ef0bda) (w 0x15bc63a86f31abe 0x27c42dc86b50aea 0x24f448789ed061e 0x7941cb8d7883cb)) (q (w 0x12ec48785b90d6a 0x2ca0f2c60d08c2 0x1c744f642f385e6 0xae2187c1e513f6) (w 0xe5e14d8331151e 0xc3c304446181a2 0xd4e1a980b2861f 0x12ee36986f90e25))) (q (q (w 0x30122aac0211399 0x184432745b98b32 0x25244a0894d0942 0x183618089488c13) (w 0x18464fd80a113d5 0x13b2327c2f70165 0x59c71947c58b2a 0xcec16984f1105a)) (q (w 0x50c08086c91b6a 0x1d8c3d384b50536 0x1f7c52687e90e92 0x201e35480cd16da) (w 0xc0449e838b1262 0x1374308481185d6 0x24ec1808811105b 0x127c2d348118602)))) (q (q (q (w 0x193c6ce88109073 0x21262ce8aa89023 0x293c524833b1881 0xf043ad875915e6) (w 0x102c1b983710972 0x3e46048baf1752 0x2146066829b031a 0x253442888491199)) (q (w 0x24c449d89411286 0x19ec34a8d83128a 0x2dec3758b650cf2 0x2044367853d0e5e) (w 0x193c18082eb010a 0x22cc31488ac8d2b 0xc0434a89389023 0x24ec5bd893c8d2b))) (q (q (w 0xc04293851b10a7 0xb041818db30d2a 0x218613381fc8d2b 0x24f449888071275) (w 0x1d6c339855c910b 0x1576066840b114e 0x2074567846f1951 0x354c19281b10d66)) (q (w 0x20bc502818d0dde 0x1b543e2869d0d86 0x27dc60688e701f2 0x14cc50241b18042) (w 0x28120d8cd310362 0x1a5451681b1145e 0x32a433d8c668363 0x2fcc5b585e50b2a))))))) (q (q (q (q (q (q (w 0x30743a9836903ce 0x6340908759149e 0x34c41fa88e701f2 0x8451589f7181a) (w 0x27544178533145e 0xa6c34a8a2d0d86 0x6c650281b10da6 0x44a3bbc7770ba5)) (q (w 0x227a467c6d50b2a 0x10aa0d8c1b10ee6 0x6c404143f387e6 0x5e45c183228107) (w 0x20c41341b1844e 0x1dce14587ac8107 0x792487cac50165 0x149444841e58042))) (q (q (w 0x844f6491b8a66 0x381422e83c2923b 0x1174618425384a6 0x11765a584d28787) (w 0x156248fc6fd16dd 0x3345b645598d5a 0x2222356c51b0d46 0xf44f649238e46)) (q (w 0x25e41808216924b 0xfec2e9421785de 0x85c49843fb8c86 0x24be10b89488ba7) (w 0xbac49782171625 0x2e740b145d38ba6 0x273c29e8aa4929f 0x254650486ab0dbe)))) (q (q (q (w 0x85e10b85d3127d 0x361431b86890739 0xb145b18b608ba7 0x254c010898692a7) (w 0xb142ca887e92ab 0x255e10b895512ee 0x9fc4acc2030bbd 0x18dc2cc84f90bce)) (q (w 0x25544bb893110fe 0xb144a989870cc6 0x179a4a9c957042e 0xbbc4a9495592b2) (w 0x2566392893292af 0x85c4a9895700b9 0x276202ec957129a 0x256416242178aaa))) (q (q (w 0x254c02e82eb12ae 0x1556392880680bb 0x34824a9c2fb0165 0x255e524879b160a) (w 0x25663cd8b0509a5 0x1d24459495b9492 0xa442ef87d492bb 0x32f24afc63710fe)) (q (w 0x257e436895f0042 0x91414881931721 0x8465e88f70c6e 0x174163886d12be) (w 0x181c122495f89ca 0x8417d8cbd0166 0x1d64527860780ba 0x4044c6895f09ee))))) (q (q (q (q (w 0x201c4a9495f80ba 0x101c542803d0142 0x146c02e86df12be 0xb4c72b82b8900f) (w 0x1b243d2879b1b6a 0x257e351829b0202 0x201c0e98a9b1979 0x13bc1a8832e900f)) (q (w 0x16141b48b531002 0x21fc12287a513b2 0x32ec3038b390c6e 0x40427287250c22) (w 0x201c0d1851b00ba 0x95470e432f8042 0xcbe180832e86a3 0x181e36f8725158d))) (q (q (w 0x217433180211921 0xc1444886df0c0e 0x228a303c305112a 0x222419f88078e4a) (w 0x13341808e51060a 0x1c9444a433f8c0e 0x21ac18e8d1c8c0f 0x23c242ec6ab0b2a)) (q (w 0x225237bc6f7055a 0x255463b48f18e5a 0x21fc42384f90b2a 0x23c444f86630c6e) (w 0xcfc30388a3112a 0xcfe36f8ac7060a 0x24944ee4607927e 0x249619f893291e3)))) (q (q (q (w 0x24924b0c10b1849 0x12ac32e49258606 0xcfc492888292c7 0x113e22787aa924b) (w 0x181e30387251249 0x20b2492c1cd1691 0xcfc4a645478a8e 0x22e2416c6630c0e)) (q (w 0x15042a349678af2 0x220c303833f105a 0x404665433f867e 0xfe45eb84308a8f) (w 0x6ee00481ba8c0f 0x175a416c2fb127d 0x25022ebc013001e 0x2a8a4b4c9490bf2))) (q (q (w 0x272a358c0b30d62 0x113a4b5c5270a62 0xda42e9444f8b5a 0x2cc17d893a92df) (w 0x20b641680b292ff 0x190e3218599167d 0x24ca4c0ce211325 0x15e4327882d1a12)) (q (w 0xcfc08c84e50a9a 0x268e4a984070d62 0xd7c2b981f70281 0x24f4392894d0c86) (w 0x268c41680b30d9a 0x2cc17d864f1266 0x6ee00781ba86bf 0x193c499872511e9)))))) (q (q (q (q (q (w 0x23324d1c93d105a 0x25bc1d08941199a 0x1cb44a689490ab2 0x22ac49d80c70e4a) (w 0x268c29c893311de 0x1ac428680b300ba 0x193c1af8ba7080e 0x2cc17d882d067e)) (q (w 0x254c5c0897e86bf 0x85a4bfc6b106be 0x24f24d1c5430a72 0xd7c35889a59a1a) (w 0x275429e89f6934f 0xf417d89a69353 0x276217dc97f0166 0x1c944d3c6110a7a))) (q (q (w 0x1ac41af84cd05f6 0x1a545e1882d12fe 0x14e44e642fb86be 0x14f44ed435f8a86) (w 0x2762358c35f1396 0x2692416c9a70a86 0x157c2eb497f8042 0x845df49a583ee)) (q (w 0x269c29e86da934f 0x39da4bfc97f0602 0x211c27c859512aa 0x23724d3c6370a7a) (w 0x302427089b185d2 0x264469d81a30abe 0xc1c1b489a7042e 0x26a431b824510fe)))) (q (q (q (w 0x174163897f0d2a 0x3341af850d0dfa 0xac401086b10d52 0x85e17d833f0232) (w 0x173c10b89511239 0x845af42178dfa 0x1ac60668d1e86bf 0x1cb463a82e913ed)) (q (w 0x4bc2a3856f0aea 0x1a9c286805d1172 0xd7c4c889ed13de 0x15e419f82fb0042) (w 0x46410b84070a9a 0x4642a6435f867e 0x151e10b8407067e 0x2ddc1008a9903f1))) (q (q (w 0x31d431384890c8e 0x15bc2ba8d070f56 0x345c02e82c709be 0xac4010854713da) (w 0x175a100c35f05f6 0xef21afc5730af6 0xef643485ad0bfe 0x17416386cd0fa5)) (q (w 0x151e35582fb0562 0x1bcc40f8a2b0ff1 0x14e41af83bd0a8e 0x15621dec8690402) (w 0x80429c8217080e 0x175a1dec3bd0a8f 0x1b345a2862510ba 0x16b435582fb0562))))) (q (q (q (q (w 0x1b3442e45598436 0x17fe10083bd0b5a 0x7741d584c70ded 0x175c312844f1a0e) (w 0xef42ac83fd0bfe 0x151c43482010d56 0xc0449d42e585ca 0x2f143148ad6877b)) (q (w 0x155c45d43fd80b2 0x256c192833103ee 0xee449f83011326 0x85c286805d13fa) (w 0x1b34100864305ca 0x113e17d833f019a 0xbec22780cd12ad 0x151e10b833f00ba))) (q (q (w 0x239c2b981a71b09 0x1b341008643114a 0x21fc1af88c28aaf 0x3e439685570b3a) (w 0xc9419881f71752 0x143402e81a30a8e 0x33436682010c86 0xee422782fb067e)) (q (w 0x11ec2d34547842e 0x17e43e383ed1052 0x2e9c4ce889d0942 0x30342ce807710fe) (w 0x17416380850b9e 0x804321850d0042 0x1d8c2a383b90d9a 0x1ff43f287cd0fd2)))) (q (q (q (w 0x3342278d21156a 0xfb610b82fb067e 0x233445580f91a71 0x347424e81930602) (w 0x14341638e1f10fe 0x17417282010a72 0x34843f4876303ee 0xbec19f80cd089e)) (q (w 0xd7a1f6c3ed042e 0x1aac1f6807703aa 0x80432185cf05c2 0x255a1f6c5470d9a) (w 0x85c02e83ed064a 0x113c17d833f019a 0x2504148892087db 0x6e439688731422))) (q (q (w 0x29244ca879b0ec2 0x3341928a2b0e0e 0x238460681828373 0x66450883691812) (w 0x165445e887f1a3a 0x6e40fb8a0f0ae6 0x334354844f07da 0x143419f805d05f6)) (q (w 0x173c17082e5042e 0x60e36682010c86 0x3e464d887f0bb5 0x24ec180898f025e) (w 0xcfc02e81b7116e 0x277436686430a1a 0xb940c189df0d4e 0x60e17d82010a72)))))))) (q (q (q (q (q (q (w 0x198a0dcc0c907f9 0x15d42eb41838306 0x85e1fd82018ade 0x32d2172c60d1339) (w 0x174163830102a6 0xf6430341538d9a 0x8142f243ed8006 0x2a8c35783ed196a)) (q (w 0x1b3402e82c70c8a 0x32f44c0861087db 0x74c0a9818319ba 0x12141f68cb30012) (w 0x2a8c357840f0b6a 0x32f44c041538c8a 0x18441f6c18303a6 0xec4cd43fb8306))) (q (q (w 0x1d8c52f812304aa 0xcec19687f30f4e 0x145437a84f30e6a 0x1b2408080cd096a) (w 0xa6c4f68a0113ba 0xff61c583fa8077 0x263c207c3011109 0xb1c28d855507fa)) (q (w 0xfd40c186110076 0x17419f82fb07b6 0x103c4c843fd8b9e 0xff44ed87250a4e) (w 0xf6c1fa86110076 0x173c55186af02a6 0xcfc02e82fb058e 0x19ec55141538306)))) (q (q (q (w 0x814464415382a6 0x19ec35783fb0dfe 0xc040c1894c840b 0xc04102815287f7) (w 0x101c34a41539546 0xac402e82c7060e 0xcfc08c815305f6 0x293c10687c282a7)) (q (w 0xa6c37a8a490f26 0x1c0415042058a2a 0x1f043d0874b0fa2 0xc6c1f585a905a2) (w 0x13c41ed847b0bca 0x21436685cf09e6 0x1a8c286829b058e 0x101c0c18153105a))) (q (q (w 0x40436481e705f6 0x266a106c05d067e 0xaec0a181cf065a 0x164412a877b0e96) (w 0x1fcc3d387491b6a 0xb1c04285cf041a 0x54c41686a30536 0x1b2417d84070306)) (q (w 0xc6e02e833f0202 0x15541f5c32f1275 0x143419f85cf0076 0x54c416853d0a86) (w 0x17417d84070306 0x1fb420a89e28077 0xec021820d0636 0xac402e82c70d92))))) (q (q (q (q (w 0xee0a9854305f6 0x27b439286951321 0x60c0a9882d0a7a 0x1a8c6d14043880e) (w 0xfac4ee420d956a 0xb4c3d0820d0637 0x10c36481010076 0xcfc02e82fb0536)) (q (w 0x54c41685430a1a 0xc6a01dc4070306 0xcfc01d8043096a 0xc6a01dc1530a86) (w 0x83619f81530a86 0x16b410283330171 0x8342aa893f13fa 0x143419f805d0d9a))) (q (q (w 0x101c0c18153105a 0xee021803b05f6 0x1e402d86951319 0x1d3c18a87030e4a) (w 0x6400087330ece 0x56407c80f301fa 0x2154093812102ba 0x1e6c3a487610eda)) (q (w 0x21435188b3067a 0xec02e829b058e 0xcfc0cc82fb018a 0x16141218c788003) (w 0x23ac2d68d070f56 0x3e450a83b30b4e 0x48469084d3081a 0x1d845828801024e)))) (q (q (q (w 0x24b419f805d0d9a 0x10e0c1803b13b2 0x1e6c6d883fb1341 0x25ac00089eb0086) (w 0x60c02e829b0332 0xbec19f80c50076 0xc4c0f68b4e8087 0x1e40ad813d0426)) (q (w 0x1cdc3a887650ef6 0x183c683879d0512 0x19b425b83b30852 0x277421d84d30cd2) (w 0x48c07c80f301fa 0xb1c04285cf1022 0x293c19e80c50076 0x2c143b687610f26))) (q (q (w 0x10c50488b30f36 0x17417d829b0306 0x32545a740b9867e 0x1d9409e82130626) (w 0x3f408d828902b2 0x314163808501f2 0x1db43c98a4f067a 0x46e14d88b30f36)) (q (w 0x46c169835114bd 0x19a425b84b9003e 0x2142e7843b09a6 0x1e4c52780c5058e) (w 0xa6c459879b160a 0x277419f805d05f6 0x60c0218a090172 0x74c39189e68173)))))) (q (q (q (q (w 0xec6cd8301131e 0xcfc28681831412 0xcfc021803b0e8e 0xef44c740438172) (w 0x46e6b380428173 0x10c08d853913d9 0x27ec29880008237 0xec0c1833f139a)) (q (w 0x74c71141538236 0xec19f80010a62 0x14e432240018a72 0x3e4627878882b7) (w 0xc044d0812f01de 0x56c50a86a7129a 0x276429882fb00ba 0xcfc0c1803b0002))) (q (q (w 0x6021811b02a6 0x1c3a021c5391641 0x48407c811b989e 0x1b343ba87e90ec6) (w 0xec4ec8a15019a 0x60c19f805d05f6 0x19a45b9811a82a7 0x1b3404f868902a6)) (q (w 0xec4ec85310346 0x17419f82fb0306 0x27c31b8cbc813f 0x253418081831342) (w 0x27e021818313d6 0x27c1fd8e351979 0x25540d3409f8306 0x21fc27c85990b2a)))) (w 0x1c941f6891f0c6e 0x60c3928933197a 0x11b813e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136904700510237),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,2072663),(17,9335160519309470965922),(18,66527433515093),(20,7674638256168252850309),(23,69823399128566814393819289),(29,16711999689),(30,16979255381),(31,886458763716739102561779728391),(32,232759326963731770060076130335),(33,136904701567189),(35,1080990367828877417),(37,6494006103054195196039),(38,1035953269896061033),(40,9076798003793396162695),(46,16711999542),(59,1139523968308584512),(60,1207024624592855044),(62,72845344589573134576918664),(65,131954348261448),(66,1491011),(67,38219645829515324900525410516932485265),(71,109959283679319),(72,232759326963664201220714864660),(73,756690509506453525),(74,9335174015266221260952),(79,1121523315237683297),(80,138546787311701),(83,1035953269560516713),(84,8486204919017993150497),(86,896314743211597958),(87,6936696433976968110220),(89,1474612),(92,136903425425472),(94,14942245541958624911366),(95,8043739796121182576736),(96,1035953266741813344),(97,76473450452703651844030626),(101,84628386424209449347653654),(103,11474726029915203174432),(107,1031441426146336915),(112,73752444949314405024342149),(113,7969952822025031950489),(115,7859209291242790887558),(116,810733705035423879),(117,954862087519273109),(118,1085494517548196002),(122,292182262275129476396125159443),(127,103366958029716727928135687),(129,14647106643980540108804),(131,2454458795566506023752210066104342),(137,9076798003793396162710),(139,1080969473886527512),(141,1121523315238240353),(150,8449568167941815607444),(151,2352999700989981488929754174398486),(156,9335137994715271012521),(157,933438225492912351417312141337),(159,8523368650087397916807),(160,119860593524904),(161,11363757332347545362452),(164,299614738804488115303301300246),(167,9002984002601856114836),(168,1139543210634641553),(171,16711852185),(175,8043748802220925706402),(176,9335160518762198188206),(179,84628312650749450949697556),(182,841892318282209901978952572948),(184,1035953272043544681),(185,9150485859658302169097),(186,8449581680390569533588),(187,1126035160665809055),(188,106115691282553),(190,1139530566788038752),(193,16980582631),(199,711647912404721697),(200,711654512695975969),(201,864796144030818462),(205,9335151503865019850935),(211,124809201172684),(214,255041944922882352690147565590),(216,477901681245503284826908868729),(219,1139527267782991956),(220,250090486997141690403250184197),(221,981900731069595794),(222,8523364151435908554902),(223,9335052405979573805214),(224,139102516789344),(225,548888),(226,1117010368754556953),(227,126034354072504369630748708),(229,75566940564456010818404530),(233,136905372786904),(234,9335151512112766394530),(239,1062975419295572101),(240,1031448572972146821),(241,810742502202318980),(242,139102583791737),(248,231997674965759239698600977497331906474287371810553860),(249,139104932954300),(251,139104932700348),(252,819750800968704134),(253,232759326963731751916120752148),(254,1035927981531652230),(255,51177428023221085793878941840464576518),(256,139104328786126),(264,93091900341310668878880793),(266,1806001728584532012),(267,9335133492215692320981),(270,1085481872224919714),(271,812120101089506725772176596997),(272,886468435123296014099766763527),(274,8191327264457341788313),(275,102266259734690),(279,1139536614974398665),(280,307041168638452088749129244700),(281,307042983687519092713074475045),(282,107598678058756990325727277),(285,105016045478050),(286,933438225492912351417513467929),(288,139102516789416),(290,1121528813870104673),(293,6641530511650326749316),(294,108203214755541699464142895),(295,7084369465202650300469),(296,132506655113406),(297,3969973671392906908725544295314739308681003017),(299,11437512780695877312527),(301,11363739315200122454036),(303,19608344260406572436133050232445648910),(304,1035925232349929606),(305,136905708183753),(310,693273021577825671729526317081),(317,9076653868810755031091),(319,981897982156128310),(321,1085494517682479280),(324,14647012062339038109700),(330,105014904504479),(331,307041168638452088749129302044),(334,419247152002633912475140212974032112369668),(335,8449581680390435315848),(336,287228385538451353318900047892),(337,9150287705672744869909),(338,1040457422299799716),(341,1906764406486521671394827677384724),(343,837769598330101906),(346,1387141674136010772),(350,2352908082848419961259257281806348),(351,74357830205323255877984413),(352,16711688288),(354,16710893622),(358,1396149973036613654),(362,1139547059462455416),(363,131951194325124),(364,7895909108658213396501),(367,12953509940),(368,16711442534),(369,702645111196655637),(370,136905304703040),(372,1139547611097325727),(376,76473745654667421163258044),(377,12953395252),(378,12953264180),(381,16711999540),(382,6715317451105015078933),(389,106114214264886),(390,15089733919008555704326),(391,14362288214),(392,132505044328624),(400,1139543211305722015),(403,16710893632),(404,8855473093258928529472),(407,9187518973136522108953),(410,507587455961990950708201242668),(415,16711999512),(416,74357830236848453269577885),(417,869298643609600052),(419,132505044263071),(420,8486204891529061244949),(421,69218862422775455957721223),(422,1022570210552941657016003649558),(425,139101174472756),(427,8486529200182671515712),(429,3481969),(430,139104395632813),(431,139104328728733),(432,972891882211803271),(434,1135012671898681500),(435,8412417914134711410709),(442,2454463747326441646688199405412374),(447,105015642783906),(448,3456759802611396243640586916833859183545827332),(449,75566940609488156049555615),(451,136349710483510),(452,1085487370991116421),(454,8707894651365021622478),(455,2393579375478051402244477753171975),(458,103367511432038939214684179),(459,2352920464969080453205648971374612),(460,9076770979996205637767),(462,137454927274174),(464,9335137987016877424799),(465,30225802132270614308765700),(466,3813808564807951136572150871303575201181327385),(467,32039670540121858879045636),(468,1026930677142986857),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(474,132506050748575),(475,1085494516742807714),(478,136903426318420),(479,876598),(481,32946327961800135946682374),(482,75566756056459235562979490),(487,13023797679539758735389),(489,1126035161672507543),(490,28413003779754060390014983),(491,954875284611965060),(492,1026937276964839556),(494,1139543212245631172),(495,59489605733910268203474826212166672452),(497,2454463750953809558968432324673544),(500,1103503968993730758),(502,1121523315305349245),(505,7969930302377963323527),(511,8892371100950370828488),(512,1035941177416278150),(513,1035945575462789254),(514,1035945575865442438),(516,84628054328779523714367505),(517,84628386424209449414762518),(520,8892371100948223082664),(521,139102651064483),(523,9335137994715203707037),(524,93696104744499372399779865),(525,2454463747326330867142915810050068),(539,702645111263600673),(540,11363649248705133256724),(542,8892362086054467592393),(543,9298271534214339461316),(544,15053020595190753755202),(546,923326993851793540),(548,20106967047813607907172984244184227860),(549,932334193106534532),(552,986377388634980484),(553,117658012811350),(554,119860593524899),(558,1481732661621325844),(559,120410952876103),(560,2352969983477604496554597858672669),(566,584371778990724007074964283556),(569,138554371768461),(571,20106926453279002740210435171318734873),(572,108203214755541699263078479),(575,139104396026044),(581,126457260597391),(583,487342837856180271870484528291894212026400),(584,16980295848),(585,71939277558301698171330705),(588,123314603042287727034376258),(594,16980295843),(595,107598382910852910686052425),(605,127008492970174),(612,9076897086833690034323),(613,1139500321626857493),(616,20106967047813607907254048487318405137),(617,1531272257522401300),(619,1085493418036633776),(620,3481957),(621,1842030525603495980),(622,139102583947432),(624,9335034403677772824780),(625,604180935829842289425464361095),(627,299617156656059776273589116966),(628,11474397279238576349204),(629,139104194642135),(630,1108017465165332699),(631,12617996333166656798742),(634,9298194951023394496617),(635,10330613570575056158737),(641,999917878962077846),(644,972895730502197383),(647,552157831106374145390552547348),(648,1085497266327330992),(649,13872496543862660702233),(652,6715326495144419672197),(676,1062975420436652196),(680,127008761372879),(682,309514329519489540355665600537),(686,2535588431865160322075044725596182),(688,10330573015638421454853),(692,11363739317949035880468),(693,120410953269398),(694,1085497266528592041),(703,16913170588),(705,1117009262330716185),(711,56497869158021764018586198781859143700),(712,767611684758568444479169282054),(713,131952670613601),(717,9224480054319941140686),(719,132506655170695),(720,462830544345350766277167698487401334906900),(721,1139543210634846384),(722,6896306499370463381959342223949830),(727,15436906723),(732,1117015317564457080),(739,129757741613220),(740,75264081897717705106325636),(741,139103590449315),(742,51177630844841242047513453179290402822),(744,1335320),(745,136905372786878),(747,131956026753228),(748,1135023660840157249),(750,126034501659974902866935813),(751,132507124736176),(752,9187564042126802657476),(753,7748474768760792842387),(755,130857387475110),(756,4990042280206309504228332823298182),(763,127007083225174),(768,1648379043718479918),(769,9297969744653746610197),(770,9003096602489420095689),(772,61149599567606384201823987201292705840),(773,1035941177416278183),(776,138552828133500),(779,76473450452711899523522708),(788,2531609),(789,102762421346442267177951261),(790,12886237305),(791,124824837894019089818902550),(793,299617156656046268773577433113),(794,11363577185613537116185),(796,7084410015749225414812),(797,9298244507668705575084),(800,11363577191111229612061),(801,1139545961158861007),(804,72846304058973890471542905),(805,626464763194360261014361096326),(807,16711688244),(809,12544308436063486115859),(813,125908377215139),(816,1396180210076278806),(826,307041168638461097597651427356),(832,596756620361503886289763745926),(837,1035942826683719814),(838,139104060145843),(842,16711688264),(854,102763306790158905553362969),(856,102762421305909870531616793),(872,13872496536165005320245),(877,900825486174462024),(878,8191322758109136871577),(884,16107118657),(887,2454389457624683023001919437324308),(888,16980287651),(906,15973728446),(907,9298185943824139460677),(908,139102114029751),(916,11363649242107862032389),(919,139104932782281),(924,1787965337157812228),(925,1121526064957112516),(926,1751958533056086060),(927,1823994134176776196),(928,1842008532686258180),(929,126034501659974905216278596),(930,136347764326487),(932,3547445),(933,14499438108649850052614),(934,9003096601389707141316),(937,93696104699460626340372505),(938,3481873),(939,1769972931565568044),(942,2068969206700267029874852973559812),(944,3514649),(945,3547417),(948,3416349),(950,3514653),(951,3547421),(952,299608087904474107049022824473),(953,1085480223628599469),(954,102762421305909871135760404),(955,972895730905170070),(958,972894630655205523),(959,307042983687519092713074475052),(960,51509978423461354364497504169739141142),(961,1783483730447679532),(962,136352394838070),(963,1819512527466643500),(965,14905446628856175190060),(970,11363577184513824161817),(971,3449141),(972,9335178535360133603501),(975,62870636653085369849487502),(979,3547447),(980,684599925623136277),(982,1085480223628460205),(983,2454463750954030991993948640837702),(984,9076770979995400216723),(985,16913129628),(988,3547457),(989,8892330560855733534882),(990,8892330548760434540706),(994,1108017465165308119),(996,13208413748962578186278),(998,3481929),(999,3514697),(1001,616568497505005164049485693096),(1002,1004414879975858240),(1003,75264118773201901591314632),(1004,136355548766273),(1005,1026900988382969956),(1006,623995532318581461697774715028),(1008,609136020754375712235035672776),(1009,2793757),(1011,10330793722806488186900),(1013,14647043593583743614985),(1015,118761685917903),(1016,69521204585161854402232454),(1018,8486529181490973843486),(1019,9298194966416557285481),(1023,136902083084342),(1024,3514721),(1025,954843394345042004),(1027,1134990675491168280),(1028,76473561187222835978313890),(1029,1085489568269303970),(1030,1121518367436087494),(1031,257522057164172478927826354196),(1033,106114214813750),(1034,8892199942722308776081),(1035,3481959),(1036,8892303533760947748997),(1038,9335083943823094063266),(1039,76473782494108524964487330),(1041,864771401797632064),(1042,7785431311701242953865),(1043,131954348261430),(1045,1134987379439861884),(1047,1966243),(1048,963850593599782998),(1049,819735405523927094),(1052,106389051217824415679250449),(1053,3088743),(1056,1035908187637710950),(1057,684627416702812184),(1058,80273342496864),(1059,139104395911375),(1060,1126036810470269087),(1061,1117012568181407864),(1063,3416445),(1064,11419275129166033258295693063534596637190961487897),(1065,136900472651860),(1067,106691983621979625763545117),(1068,20106967047813608239245915414006587417),(1070,76473745677183770502553787),(1072,1035932929870848134),(1073,14647012049144898576388),(1074,13208413752811003355174),(1077,76473634987712128990503090),(1079,1085473625686139025),(1082,1139547059529613432),(1087,1121528813870366817),(1088,65289410579971019784634500),(1093,8892303533760948240520),(1094,299612924825390811113144623135),(1107,309514329408786528776199782420),(1108,8892303538159263228040),(1110,84628054238687739957616648),(1113,11363757328498918924313),(1114,8449559153044570308740),(1120,968358042658701408),(1125,15975263209538483273757),(1127,120411020517526),(1130,1139543212245663940),(1131,711649014467035166),(1142,139103657705574),(1144,139102583947360),(1145,567040921078029975302104744073),(1146,11275305047),(1147,9187564043226515685576),(1148,3579051193653321211912),(1149,9261373541367915528231),(1150,7932955736241568268438),(1151,299617156656059775173943246868),(1152,9297807599672186118169),(1153,2454463747326773845719058007400470),(1154,99135754568056224505602065),(1155,135254628614303),(1156,138551418126390),(1158,292182262238226992594793259033),(1159,76473782548131926531915828),(1160,9335169511116435325048),(1162,9335137990865302495394),(1163,103366625961301252495368217),(1164,373894466224128208040162959380),(1165,954846692007223385),(1166,16980295776),(1168,132506990731440),(1169,864774699728379928),(1170,11363937507119301320757),(1171,9335133491666339160270),(1173,13909241395077011767316),(1175,136905304703030),(1179,76473634888614243275817118),(1187,126034243319974085320417305),(1191,465521675725584822268471689356),(1193,16711491636),(1194,8892402627246670004393),(1196,1391660669073915924),(1198,15975443346926306828313),(1199,71116233338163040485664876147972972564),(1200,7969961827575153287321),(1201,1085498365972971665),(1202,132506655170758),(1203,1139528367763800092),(1204,1080989266169634889),(1205,954873078675611673),(1207,136905372786751),(1208,1085497266528428197),(1221,1080989268317249641),(1233,1121515618522071112),(1234,9335174029560610668732),(1238,138553766912117),(1240,76473745654659174489571358),(1241,124825059259460919339827222),(1244,9298185943824139755625),(1246,72241804197143180798927044),(1250,1116972980930379896),(1266,9076901588234093125782),(1292,108203214755541699262930991),(1301,1139537712271302818),(1303,138554572218465),(1305,954873080286290009),(1308,702614322790277145),(1309,117661972242521),(1311,106115691282594),(1312,3416421),(1313,232759326963731751916120752136),(1314,3579060201952221798408),(1315,12618009843414641926169),(1316,11363577188362450542617),(1317,972895731106570438),(1318,3383639),(1319,3383607),(1321,2393542229418190921537392270819348),(1322,2393542236369772647757286555721750),(1327,11437512784544503603222),(1328,11437373172956055117855),(1330,999917878962176150),(1331,972895731106177177),(1332,103367511418528140332621849),(1333,1085493417432424612),(1335,7969952822025367494789),(1338,126456656355462),(1339,10268639296),(1340,762659319474357768217977626628),(1344,108203214782563847118823494),(1346,8006751685094735937600),(1347,977347095474798616),(1352,72844901930781155439952032),(1357,16980582616),(1363,977365238222078024),(1366,2548021),(1367,3088693),(1368,1139542104881233948),(1370,3416405),(1372,132506654916774),(1374,105563384447030),(1376,122609238007904),(1377,4295409688),(1379,8053587992),(1380,2352969988615760613352108355387404),(1383,139104597409980),(1386,12281708608),(1389,136352394838068),(1392,10268180532),(1393,262470492037476332793191841836),(1394,139103120662711),(1398,7933005284632488460420),(1400,972890232944377992),(1401,3416373),(1403,10367592619970448998420),(1404,2793781),(1406,217903139613466041255649902612),(1407,1139536612759691426),(1408,2924885),(1409,135805055565988),(1410,3514709),(1412,10268442688),(1414,3383655),(1415,1139543212849668304),(1419,10268639328),(1421,36572293687334791498874900),(1427,232759326963731764562383650841),(1428,1031448573777617060),(1429,136899398647832),(1431,7822320290747717984280),(1432,954855486489567305),(1438,711652310518341665),(1439,139104731644126),(1443,1139514621721690274),(1444,11363716799950899028004),(1446,113944505517487427246546969),(1447,11437512784544503603238),(1448,1139514621251829917),(1449,3514711),(1452,12544182333624451244061),(1454,8412616123095850721344),(1455,136903560536150),(1458,136905708314840),(1459,136903559659584),(1460,1121513963348828246),(1461,139104731390142),(1465,292180448775620523464566497305),(1466,131952670646369),(1469,16711868629),(1471,1130526116379476126),(1474,711647912471830561),(1477,15348087403687419478024),(1480,9298244511516996272300),(1482,8412616117598292582454),(1487,122609909481630),(1488,17281748995341499459303909360840900616),(1489,71333560125763489279221905),(1490,13208332683068834390054),(1491,864776896871931929),(1492,26599504284276740992450580),(1495,287228688618555550912372457492),(1497,6896281739058520399835554216198148),(1499,9224227824150620070042),(1501,139104731644094),(1504,72846193216377663075401885),(1507,869298643609600157),(1510,105561505865824),(1511,108205022599515166275854434),(1513,1085494517749522601),(1514,1139548160853319868),(1519,139103120580767),(1520,12544348968460132958228),(1521,9076883582630132850850),(1524,9076883573833838461090),(1525,9076797979051431313567),(1527,26599504284276740992434184),(1528,136354877857879),(1529,139104731513022),(1530,1085493417432424617),(1533,139102650876063),(1534,139103120842942),(1535,139103590424749),(1536,106115690315806),(1537,84628054382804577703632915),(1539,9335169512215812751480),(1540,2352977417162469306897847113949204),(1542,139102650900639),(1543,725166955476254736),(1544,76473708774682374568378488),(1545,972895731106570441),(1547,981897982156210240),(1549,869283249304879120),(1550,93696104730988573316341785),(1551,1135026966690889852),(1552,107599010140684363347304516),(1555,1126030763626258622),(1556,138546586058817),(1557,1139544862318100653),(1558,869298093987979421),(1561,9076798001594171465878),(1563,108312969494662),(1566,707149264137011296),(1567,1004420927289032734),(1568,3456759802610970293228846808983953707041439748),(1570,2454463750953809558968432324689928),(1571,1126035161202802847),(1572,139102650818719),(1573,7932964710997578661918),(1574,103366958002694580072947734),(1575,1135029716073283614),(1576,132506654998704),(1578,139104060186805),(1579,1085494518957662409),(1581,1135043453593198689),(1584,138551350992993),(1585,76171551115762211568451614),(1586,13245307245357341409368),(1587,139104597156028),(1594,981902380337037398),(1595,981897982155882520),(1597,9076798001594171441302),(1598,12544308437712955416644),(1599,1139547058992291960),(1600,9076883573834039787682),(1602,136353804632183),(1603,106389051217824415813787680),(1604,9150670547930928717944),(1606,8892402629995650343087),(1612,9076883573832630419615),(1615,1085473625552068770),(1616,9335137974922920763554),(1618,15348127970173154623520),(1622,8486529194685113376822),(1623,968391031363379333),(1624,7969930301278451204229),(1627,137455665529022),(1629,138554572021825),(1630,138554572800097),(1631,1080995317645164735),(1633,1126035162947633327),(1635,1126035162947510431),(1636,16712106200),(1639,102763306749625409193877529),(1640,1117002665260949529),(1641,93696104744499372198453273),(1643,11437445232199360462895),(1645,21763099804354644795244548),(1646,120411020517574),(1647,1108018014988288198),(1648,139104932970718),(1649,12544240882069075599365),(1650,851279296895164548),(1651,9187451443338951557268),(1653,13872496543862660726837),(1654,1085494516742758562),(1655,1085493418237993136),(1656,138549740380257),(1660,136350717157473),(1661,12544321962255732875284),(1662,103367622112502831582208031),(1663,1035937876733272169),(1664,138549740314721),(1668,138549740183617),(1669,9076770979996407218326),(1673,12544240880419002884121),(1677,119860996202652),(1678,139104932839614),(1679,12544240882069075992596),(1680,12544240887016878317588),(1685,119860593524832),(1691,3579051193653321211926),(1692,84628054238688839737745430),(1694,262470492037476332790507159556),(1697,1139523965959733272),(1699,139104194404535),(1701,93091900179186579986096153),(1704,132506050871471),(1705,2454463750953809558968432324689940),(1706,136902151045174),(1710,137455128600798),(1711,14027448510),(1712,118211795476633),(1715,16711876821),(1716,93091568137790504300855325),(1720,1139545960554815687),(1722,132505044238495),(1723,93696104730988573517668377),(1725,136905573990615),(1726,12544222866020157857817),(1727,139104932790487),(1728,12953493528),(1730,136905372786914),(1731,1031442526463664276),(1733,1139543212245663908),(1734,139104396042430),(1738,1139543212245516464),(1739,76473561164699339545084060),(1741,954873083440341017),(1742,16711852233),(1746,954848886466486293),(1750,119687567288493311217205314),(1754,11437373172956055117849),(1759,84628054247696588882518036),(1760,1531332181107580948),(1767,1139543212379611298),(1775,869283249305419806),(1777,1139543212245418148),(1778,9335079444064575684662),(1780,137453853221047),(1782,1112523264218669252),(1783,76473007717332334281031812),(1784,1099008066954502340),(1791,1035947774888738918),(1792,1134990677102043160),(1794,107598678058758090038738980),(1797,810733705034899477),(1802,9150670559476404813944),(1804,12282175552),(1807,122609775247516),(1808,131949784727617),(1810,1085493418036633764),(1813,9298244506015948464300),(1828,126456051982423),(1831,109959551975489),(1834,16711983320),(1838,83568857112661),(1840,1080989263015518304),(1851,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea20a9c53907d9 0xc044a0415b819a 0x306c60788a483db 0x48409380f900b6) (w 0x1822102c38b02fe 0x1c544b482710c62 0xdf42ce85d3073e 0x2ea2106c3010306)) (q (w 0x83446680f9031a 0x50c19282050602 0x1f943b1874906b6 0x3341dc8d210fd2) (w 0x25ac04f805d05f6 0x7b419f803b0086 0x10e34a8043077a 0x361404f830116e9))) (q (q (w 0x408d80430b5a 0x13e40f38ab88003 0x25bc6ae8669169e 0x74c6c287750d12) (w 0x1e6c50287a1160a 0x2924391852b128e 0x273c19f805d019a 0xbec19989fd0076)) (q (w 0x2772021c1831412 0x28244c9804302a6 0x3882021c2c10306 0x264c02185ad1b0a) (w 0x40c18a090582 0x60c5b489fa8003 0x50a000c00113da 0xa82021c1210c52)))) (q (q (q (w 0xc9a04fc0c5067a 0x54e390811b8e46 0xcfc000832f1299 0x54e0c181531412) (w 0x419f832f1291 0x120c5cf41d382a6 0xc1c5f1837d0cba 0x74c31b887f048a)) (q (w 0x46416386cd065e 0x139402e82fb0562 0xcfc00085cf05c2 0x2e44560819283a7) (w 0xb1c180820312aa 0x139447b81d30306 0xf6c55c86370076 0x36d43d28b5309de))) (q (q (w 0x161417d85d306d2 0x4046c286891aba 0xcfc000851f00ba 0x12cc239804a83db) (w 0x19742ef86590906 0xc1c0fc8ced0736 0xf6c55c826703da 0x36d43d28b5309de)) (q (w 0x174c6ae83690b0a 0x23dc6c286370d12 0xbec1588119058e 0x404272803b0306) (w 0x147c2e782e100ba 0x74c502833f0002 0xcbc4e7404b82a6 0x40258695060e))))) (q (q (q (q (w 0x46417d82b10076 0x602e82c7067e 0xee26381110a09 0x16741a0895d1155) (w 0x214469088cd0fd2 0xa6c4778945126a 0x197a025c0cd0d52 0x327c30e85e108c6)) (q (w 0x1a2437d8c810282 0x16741a3837d120e 0x17636588ef1092 0x12e439f833b0f0d) (w 0x2ea4013837306e2 0x2954453838f0086 0x233407c818d0aba 0x24d4025894100ba))) (q (q (w 0x44a186c7128a 0x1a542038b7b1b36 0x2cc06686a90536 0x139442986cb05ee) (w 0x7dc2ca81408097 0x1aac42380231012 0x355202ec6cb11de 0x220c02e894d0096)) (q (w 0xd02025c93f0606 0x291c27788cd0b0a 0x2345bf405d91de 0x18fc1378cb70112) (w 0x20541aa8bc71902 0x36d4169836903ce 0xa4c08086cb0536 0x1d8c27b88670c9e)))) (q (q (q (w 0x23bc02e87f30f4e 0x250c1f086c50d96 0x40434a851f0002 0x253202ec93f127a) (w 0x162c1b48d1d12be 0x7ec52987610b0a 0xbdc05980c504da 0x24fc02e88ab0332)) (q (w 0xf84362838b128a 0x1a5428f80011286 0x2b1c6aa893d0202 0x12e02586df0716) (w 0x17636789e50dd5 0x24ec68085390921 0x22649f804b1292 0x12c4a4803d1a01))) (q (q (w 0x24fa046c089127e 0x26920a9c04b16ea 0x34745b582b9064a 0x294c3ad836915e6) (w 0x23340c680f90816 0x143449f804b181a 0x44a186c70d96 0x150444180cd0d52)) (q (w 0xa6c044808d127a 0xbac49882f70166 0x1cfc3bc8a788113 0x25240448d00811b) (w 0x3082025c93f0096 0x74440740898bd6 0x12c6bd41838782 0x12440a9894d0d56)))))) (q (q (q (q (q (w 0x292a025c153129a 0x54e36a85991ae2 0x8449e84bf0482 0x74e025894b19e2) (w 0x12c4a5803d19e1 0x7e60258cf883db 0x11bc70f88090b25 0x252c4778c550d6e)) (q (w 0xf6c3d742038096 0x18c41f48943009a 0x252c59f88091aba 0x1bcc5ea89410096) (w 0x81636a88ef0046 0x250c23c803f074d 0x169c33785b301da 0x20040e88b5909a6))) (q (q (w 0x24ac3d38ab5161a 0x20fc41b8835107a 0x149436188ef128a 0x34414d804b1296) (w 0x132106c4571276 0x83437382139b9e 0x8142c285950282 0x211c0118bd51282)) (q (w 0x80c05987271292 0x1bcc60688cd030e 0x24f436a81f9129a 0x24ec34d852503da) (w 0x252c36188ef03a6 0x30a0e9c1550096 0x33fc02684fb0046 0x25244a68dcf09ba)))) (q (q (q (w 0x23bc37387270e3a 0x252c34d84cd0a1a 0x61c6df40c38096 0x14fc46688830126) (w 0x7b628681550b3a 0x7b40fcc4dd19e1 0x20fc3b184cd19fe 0x12c4a586c30186)) (q (w 0x219c149865e8407 0x253424a84a30c3e 0x24e40c3871d0b4e 0x16540f688cd0282) (w 0x9449e859d0b32 0x1d8c2c2850d0406 0x30c41e8801107e 0x80e025894b0d86))) (q (q (w 0x25040c3820d15c1 0x259446681410aa6 0x16742cc859503da 0x1614266838b09f2) (w 0x1b0c061883f0ec6 0x7b6101804b1296 0x23340a0837d120d 0x152c67e80ed0506)) (q (w 0x1b4c67681ed127a 0x161426688ef0406 0x1b0c0618835149a 0x252c2c9804b1296) (w 0x7e44a540c38096 0x33c20f6c4cd0096 0x7b4025894b181a 0x250431580b283f3))))) (q (q (q (q (w 0x1c744a68bff06ba 0x252c39389490f76 0x30c0f688ef0096 0x36fa101c837156a) (w 0x24e429f88830126 0x55441f87630406 0x23340c381ed0a1a 0x2ffc109409383f2)) (q (w 0x24c373871d129a 0x7b439389490f76 0x1b0c477869b0186 0x24e286804b1296) (w 0x25244a688470481 0x12c4a587270e3a 0x24f438e88f48187 0x12c4a580c303db))) (q (q (w 0x7b44a541f99276 0x24c0fc41ed8096 0x15cc0a0409383a6 0x1c9c4a488470af6) (w 0x12c4a5857909ba 0x252c04988ab19e2 0x303424840938096 0x15cc38c814083a7)) (q (w 0x252c38e894d0af6 0x2a020fcc9310096 0x2c3440085a1190e 0x20d441e8763156a) (w 0x144c063883f106e 0x25040268457030e 0x18c446686bf1586 0x250c5ea85851c3e)))) (q (q (q (w 0x2eec0e9869b0a4a 0x363401186f315ca 0x30c4a4894d1276 0x23bc4a287270e3a) (w 0x1b5c025894b0716 0x7e4455893106f2 0x48a026c09303da 0x1122049c0590192)) (q (w 0x3e426840c38d86 0x13449f41d38d86 0x7b61f78960809b 0x7e66bb8aad0421) (w 0xa6051802900e1 0x1e7c04e80490d15 0xa2038c48b00f6 0x2ca014c48b0d16))) (q (q (w 0x134499409d81ca 0x1c42026c93f0e56 0x872072c63f191a 0x25240fb88ef08ca) (w 0x24fc02589330e5a 0x1dfa101c04d1296 0x10e40ac84a7026e 0x1f943a4876f09b2)) (q (w 0x3440ce8d210fd2 0x23f40018260840b 0x171c34884fd19ca 0x178454d81510fa6) (w 0x7dc36786ab0002 0x83668e861f08d2 0x8344a085ef0409 0x169c251849710ce))))))) (q (q (q (q (q (q (w 0x34745fd8585119a 0x2d1c05983cf0406 0x1194455819d01ca 0x7dc49d83250af6) (w 0x24d422b85750c3e 0x1bf4000894311de 0x1cbc49c86f30d9e 0x12c499872d1292)) (q (w 0x24f4026894b127e 0xa6446542038042 0x16bc690886b0fd2 0x24ec06889391282) (w 0x252439788470fae 0x15cc45580010e5a 0x24fc02589330b2a 0x1aac010893d0d9e))) (q (q (w 0xa2102c04d1296 0xf5c0da850b0006 0x15042598bdf05b6 0x395432f87d30b8e) (w 0x89c059823f040a 0x1c1c18b823b168e 0x439787d7098a 0x15cc59f8d1d04d6)) (q (w 0x1aac36788ef0b2a 0x1cb44a488470282 0x12c4998021127a 0xa649f804d1296) (w 0x30ac2d7885d044d 0x1f5c135802905e2 0x5042ca8d1d167e 0x1b3c355800111de)))) (q (q (q (w 0x1cb44a4872f108e 0x252c49f804b1266 0xa6010893d009a 0xa42ba8b310405) (w 0x8449e872f1272 0x342449f804d1296 0x1344a5804b1266 0x167464c4029927e)) (q (w 0x11342ca87e08097 0x50615480b2809b 0xaba101c385120d 0xd3c05942058562) (w 0x36e06d80b2841b 0x2ca109c2c30165 0x1af405942418d6e 0x98635d80b2848b))) (q (q (w 0xd8a133c2f90165 0xa9c059426b8562 0x76e0ed80b284db 0x78a137c2b10611) (w 0xac41b241e38562 0x38e07180b28527 0x2ca153cb470165 0xd7405942a9922a)) (q (w 0xb061d080b2855f 0x2ca161ca6f0165 0xac445a42db9942 0xbae65780b285c3) (w 0x3aa073c0e70165 0x360405940eb8562 0x6fe0df80b285ef 0x37ba17cc2b11c15))))) (q (q (q (q (w 0x78405942fb8562 0xc0e158863883c3 0x92a183c2b10b91 0x1df4059424b8562) (w 0xc2615886028167 0x3a2189c2b109c5 0xac447940e98562 0x29625780a48563)) (q (w 0x22b218ac29b1ad1 0x137c375431b80b6 0x197c23185c6865f 0x2c04689433f8c36) (w 0x1bec13686928683 0x145425a8cce84db 0xd4636a8c7a869f 0x8921adc51b0749))) (q (q (w 0x119442542258b3a 0x14dc609435d8abe 0x20c4ce4363897e 0xd961b185d68107) (w 0x1b5437c85950e1d 0xe8614d82d2870b 0x253a01ec03d0141 0x482050c21b06aa)) (q (w 0x2ad40b643a595ee 0x2d3a0b6c6a915e6 0x5a614d82d302d2 0x11121d3c3c90e99) (w 0x78a06ac0dd01aa 0x1cec67380330486 0x37634186851606 0xccc198896713f5)))) (q (q (q (w 0xf060ed85c6877b 0x27b21e7c3890869 0x5dc5a843e98e4a 0x5de379870906be) (w 0x19621f5c4d91c09 0x139a11dcbbb0476 0x966361825904ba 0x96c70280bb0785)) (q (w 0x17b434c87950b6e 0x27e212ec29b0b56 0xf0e4c8830f16be 0xa7a06fc0df0259) (w 0x196c2a280d7104a 0xa7e2328580825b 0x10c423384810375 0x15141e686b90b86))) (q (q (w 0x196c41284c10d1e 0x13b2096c12d01ae 0x8042eb843f0abe 0xb5c030813f0902) (w 0x1ae42a280e101ae 0x10c40968465079a 0x38406b82d700c2 0xf3409686b90a8a)) (q (w 0x35c16b8061086a 0x151435c80e1079a 0x1841d6413f825a 0xc1a030c4350856) (w 0x27141d8843100da 0x38c06b865b075a 0x151409680e1079a 0x37437543078d72)))))) (q (q (q (q (q (w 0x4b435c80e3060a 0x267a06ec3cd0a8a 0x252c17f83ed8e4a 0x15bc06e8a071462) (w 0x12a42328307001e 0x1ae409680e100c2 0x196c1e680d70a8a 0x2f3450440dd827e)) (q (w 0x3c2b782ff18c2 0x38403084a908ca 0x4b432d80d70d72 0x3741e68545027e) (w 0x1b417d40dd8052 0x11441d884310b02 0x18423280dd075a 0x4b407180df01c2))) (q (q (w 0x1ae432d80d70a8a 0x18641c64061879a 0x2ca206bc581034e 0x194438740dd8416) (w 0x37c105854881bf 0xac03780dd0d06 0x13042af856302ea 0x119425884a901ae)) (q (w 0x1841e684310856 0x2b436981ca81bb 0x2b6260856302ea 0x101415286050b02) (w 0x139401080e18f66 0x35a071c0dd0d72 0x10f42ba812d8ade 0xcc14781e2827f)))) (q (q (q (w 0x72e71284d70ee6 0x1eec125861d03bd 0x72c2c0855f119e 0x196c6c3813f18c2) (w 0x38c1878061079a 0x37435c80e081c7 0x5d2070c0e3123a 0xf34034802b0562)) (q (w 0x77e25f8a6481c7 0x135c11c820903c5 0x77c2af85811c4a 0x4fc6c380e30496) (w 0x77a158c0e100c2 0xe12055cd870156 0xcc0efc5c70ca2 0xa7c2af80ab08a2))) (q (q (w 0x361c09f82b1086a 0x2ae1e6865b01c2 0xcc1e781df0869 0xae6c383cd0056) (w 0x184015824b14c9 0xfb2015c4bf1b0e 0x1ae46c38cc90396 0x281c09f855f0b02)) (q (w 0x4fc0158cc91462 0x1012015c0ab0d72 0x1012019c4430c0a 0xac06e80e18f66) (w 0xfc405680d6827f 0x1ae406e8033027e 0x2ac4fc80210056 0x378c07040ab8056))))) (q (q (q (q (w 0x3741e680ab054a 0x2c3c3d940ab8056 0x1fc420284230912 0x37401580ab0002) (w 0xe9c2c0402b879a 0xc4c0ba86170d1e 0xf3435c802b01d2 0x12a41a5402b80c2)) (q (w 0x130c0dd82e1075e 0xfca055c3cd0cb6 0x1ba056c00f0952 0x10ac59484b10416) (w 0x3641d683b10862 0x18432d80ab02ea 0xac2bb8571015a 0x38c1e7406f879a))) (q (q (w 0xf34015857100de 0x2b40f0844a8057 0x5d42b8868f0376 0x2cc32d809d0aee) (w 0x35a037c3cd0056 0x2cc32d84450896 0x1be03783cd0056 0x27605684ad06c1)) (q (w 0x2ae0f0868f0585 0x2ac1e6809d00dd 0x84c2e3406f8056 0x13041e6802b02ea) (w 0xd842b180df00de 0x196c05584510d06 0xf34015855f0166 0x84c594409d80de)))) (q (q (q (w 0x1bc2608175013a 0x19446f6402b8056 0x228a037c7151902 0x15e4096409d9202) (w 0x5e42af806e8157 0x1cac01089a1183e 0x12b435c865b061e 0xf340148bf50952)) (q (w 0x2b601585370e3a 0x6ea06bc021061d 0x22ea06cc4c30982 0x225406280dd8ae2) (w 0xd344bc40df80c2 0x4846a9875905ce 0x2b0446f818901f6 0x5e406f806f0b0a))) (q (q (w 0x25944c989ff05e6 0x1ae432d8bf50e3e 0x2254210850d079a 0x12c44388d2b00c2) (w 0x282434b89ed0d82 0x12a40568537123a 0x24fa037c02b095a 0x10a037c06f015a)) (q (w 0xbcc18580ad8202 0x21c46f40e19326 0x5fc0ca818110e2 0x2254286833d01c2) (w 0x2f4c29b89ed00c2 0x264c1e6828f05e6 0xbcc06f80dd0056 0x2824037871f1326)))))))) (q (q (q (q (q (q (q (w 0x21e0158537123a 0x1c7c4c9828f0621 0xac29b891d1412 0xc445f1899281bb) (w 0x135a06fc63d0e3e 0x15b44c940e1851e 0x374695861b0e3e 0x2474504806f010e)) (q (w 0x21e49f802b0a6e 0xf7432b848d0155 0x2ae1e686190aea 0x3760158537061d) (w 0x18f434486830e21 0x4b60bc8c6081c7 0x21c1e6802917ea 0x38e07180dd0042))) (q (q (w 0x1c4a096c0210259 0xa45fa812d0abe 0xf343418689010e 0x37471280e3034e) (w 0x16f42b68c6081c7 0xa4043806f01c6 0x6c2071c0dd0042 0x31434386ef064a)) (q (w 0x15944638be90332 0x18fc0bc85710abe 0xa3c188865d183e 0x196c080871d18c2) (w 0x21c037802b0a1a 0x37401083cd17ea 0xe9c0148b2903b6 0x8470086b901c6)))) (q (q (q (w 0x186043806101ba 0x1ef41e28293176d 0x1be42b8855f0aca 0x261c60f80dd86fe) (w 0x196c07083110e3a 0xf345fa8061010e 0x38e0378139051e 0x3184015853701ad)) (q (w 0x261a06bc08701c6 0x18f40d340e38e3a 0x1a241bf80dd0e22 0x2ca42e3861d01c6) (w 0x196c5818e251bc6 0x4b60308087079a 0x2424387bd18c1 0xb4217803301ba))) (q (q (w 0x1ae432d81e30006 0x21c0378537079a 0xb606b812d0056 0x1bc016861d12e1) (w 0xac29b8491025a 0x84071402d81ae 0x21c29b802d12ee 0x3182016c02b00c2)) (q (w 0x2ac016808705be 0x2ac071402d80de 0x21c030802d00de 0xac2a18ada805b) (w 0x1c945424033805a 0x1334203803300c3 0xac2a1802d140e 0x18641e0894a8067))))) (q (q (q (q (w 0xb41e680331462 0x27e2019c02b0a86 0x150c016806f8042 0x3852043c02b0a6e) (w 0x28fc64087110abe 0x1a2430e8725133e 0x2c0c7128b290b8e 0x28c450383cd0cb6)) (q (w 0xac2a1802d010e 0xda404f89848157 0x15c43898de9118a 0x1a0c3448c8906ba) (w 0x8e42e1865f0622 0x1a8c1e686b90c3a 0xcc0438a310156 0x101c543853713f2))) (q (q (w 0xac2a1802d099a 0xcf406280ac813f 0x23144c280ab8332 0x35e518857101ba) (w 0x3762c080e11295 0x212c188828f1295 0x27c06b80dd0aee 0x101c543850d0cb6)) (q (w 0x14dc4fc8a07099a 0x150c01680870066 0x21c51880610056 0xb450384cd080e) (w 0x1d12015c02b0a86 0x36c16b402d8e42 0xce0158d8705d6 0x18628d8a6906b5)))) (q (q (q (w 0x5b2043c1530401 0x11642d0409f81a2 0x2d4461540d789a6 0x36e36a83210096) (w 0x43e28d1b124d 0x2abc12d40dd8d9e 0x1428c40e18da2 0x4b617f802881c7)) (q (w 0x190a09cc3010051 0x46ff413f8db2 0xbe444841759096 0xbcc01441819b4a) (w 0xc07185e8834f 0x6ee08081fa81c7 0xe0416584bd1899 0x29820e5c2c7010a))) (q (q (w 0x4ac28541df86e2 0xfac3f2412b8a02 0x1a9469083b90bde 0x7660ec802883c3) (w 0x387a0f1c5ef094d 0x267440f881d06be 0x199c3398bae8417 0x8e617780288427)) (q (w 0xef4149c9530051 0x293c66989b0854b 0x31d415a82b18f26 0x15e42ba856f05b2) (w 0x734149829b054a 0x25dc00089f10d8e 0x114c449802905de 0x1b1c15842a58dbe)))))) (q (q (q (q (q (w 0xbbc4bb800113e2 0x1b7c22988930052 0x378c341832e8563 0xae215ac6ab1b16) (w 0xef416c86a70562 0x114c17789770536 0x15d463a85790dbe 0xa9415a89ef0ade)) (q (w 0xa9601489530052 0x15ec2b982e918e9 0x2dcc19888dd1172 0x25dc00089f10d8e) (w 0x276c293802905de 0x1b7c2298893054a 0xac6014895313da 0x11946f1820719dd))) (q (q (w 0x641d142b588d2 0x2c14093815d1afa 0x3f407984070eda 0x4bc2a6879b0eb6) (w 0x1bac3548a4902da 0x31c29381a312a6 0x114c44989ed0d96 0xb2e2d889db0dbe)) (q (w 0x22e420b857318e9 0x25dc35582b50596 0xac4152802905de 0x1d6c582858e856b) (w 0x334524816d0f36 0x15cc63a847512a6 0x25dc0d189f30af6 0x276c293802905de)))) (q (q (q (w 0x1b7c2298893054a 0xad44f782b113da 0x1d43c583928597 0x338c39f8cdb012e) (w 0x1db4582812702ba 0x1d6c07e80f3080e 0x4bc2a6879b0f6e 0x254c54d8a4902da)) (q (w 0x27cc16588b9018e 0xbbc4bb81a31356 0x114c44985270052 0x1a9415889ed0dbe) (w 0xa944ed82b513de 0x1cb44f640fd96ce 0x29241d98958854b 0x3f415289f68563))) (q (q (w 0x3341d240fd96ce 0x5b441b42a58d52 0xb2e1c4842c856b 0x1b543dd84bb09d9) (w 0x7d60fa802885b3 0xb7e120835318cd 0x5320edc1db0051 0x267a170c59d0b2a)) (q (w 0x290470242f38fb2 0xbfe2dc84ea85f7 0x3a180c3050051 0x1972182c5750ade) (w 0x18dc1ff8ced0902 0x1a246ae430792ca 0x34ac185c5990aa2 0x33b44908bd308ce))))) (q (q (q (q (w 0xa431b83851226 0x357447d82cc8627 0x2d342c287a707b6 0x22543738107107e) (w 0x14742fd888d05ea 0x1a5c36086d30c6e 0x4503891d1412 0xdf446f810506d2)) (q (w 0xde44bc831313da 0xc4c1be8b9e820f 0xa0c69586f91aba 0x41c4e780ed19da) (w 0x4b444a40ed9226 0x27f43248410820f 0x244c1bd837901da 0x34aa076c001140e))) (q (q (w 0x33b42ef8c511abe 0x3b438886f91226 0x26ca076c6370da6 0x119432b4105820a) (w 0xc861738028859b 0xa5c15d86710469 0x167438742358462 0x57a14bc6f30daa)) (q (w 0x922197c5750ade 0x28fc1cf434b8516 0xd76310879886b7 0x16bc06c819b044d) (w 0x1ad46c6861f0c7e 0x237c0c5889481b3 0x28e444a418b967a 0x2e140c7419b886e)))) (q (q (q (w 0x217c0d18870831f 0x67c0d2889486c3 0x23140cb88a0833f 0x15ec2b9827e834b) (w 0x6de2bc81b684ff 0xdfe036853f1101 0x24621c0c46907b1 0x83c014438d819a)) (q (w 0x20c42098380841f 0x29a1d1c3ab125a 0xe8a053c3a90bee 0xe021d1c8450e3a) (w 0x20c41d1892916f6 0x1c7441543a38756 0xe8e1d188450042 0xe0435784df1991))) (q (q (w 0xe061d583a31252 0x1c941d1c1391045 0x362c4158845074f 0xb5c1d88c370702) (w 0xb5c6c5892c8753 0xeac1c08c370762 0xea44e288450e3a 0x7dc2bd826a8703)) (q (w 0x21ac4a9884708aa 0x18b449486ab0d9e 0x72410c83b105ae 0x1294014882b0446) (w 0x204c01441c99056 0x1f6c35280a70186 0x149c26583810b96 0x303446b8845031a))))))) (q (q (q (q (q (q (w 0x4e449440a79062 0x7242e8803d014e 0x1bc448540a79056 0x20ca053c82b014e) (w 0x9b434c85ed08ee 0x2b3c11387db01b2 0x8c6618bbb08fe 0x20c460686d511ae)) (q (w 0x4e44e280210a66 0xd7400a8a3f0332 0x75437985791082 0x29c22583af0762) (w 0x20ac42282d70d6a 0x540968c76802b 0x29c22284510896 0x36639589c4802b))) (q (q (w 0x3620e4c0211055 0x54411884516f6 0xa200ac1c91062 0x114400a84e106fe) (w 0x20ac053844b088a 0x20cc0c680c281b3 0xa460682e711ae 0x2114066872b1046)) (q (w 0xe0446a87db0bda 0x210406c88430a5a 0x1cbc4e283b118ae 0x114427082d71cee) (w 0x20ac053844b088a 0x36600a88030d52 0x303428383210229 0xeb439588230daa)))) (q (q (q (w 0x20ac22884e1075e 0x154c053844b088a 0x36420380150232 0x4b441141c98dbe) (w 0x11440e48c770e56 0x2114053844b088a 0x724180884a8393 0x29c225844508a2)) (q (w 0xee4295815a83ab 0x1674285415b8346 0x2dcc46b815b01de 0xbbc41988450d8e) (w 0x5d41d783ad0052 0x13840e4884b0d9e 0x112c222882b08a2 0x200c06c852b014e))) (q (q (w 0xe8c0ea8843002a 0x72442588d50fb6 0x11441c083b105ae 0x29c22584451056) (w 0x3f20bac29301b3 0x4405341c98042 0x7564b58b2e814f 0xf20f6c53f03d9)) (q (w 0x1c9c01641f7869e 0x80e36b8202805b 0x297a0cfc19f06c1 0x1b543e242198d86) (w 0x9ae356803c8447 0xe82026c6d50099 0xdec66142e78d86 0xd3e28f83d485df))))) (q (q (q (q (w 0xc521aec6f3103d 0x1b5402543158d52 0xd8635488568097 0x15521bfc5331205) (w 0x1b0c0fc43818a2a 0x34e069818283f3 0xe3a0c1ca3f05b1 0x1a842ae42d98d8e)) (q (w 0x74e29a81d2871f 0x21620bbc82f02ed 0x1b1403043a18d86 0xa16142802880c3) (w 0xa2143c2870051 0xa3401441d783ae 0xa3e1478028851b 0xa2148c2910051))) (q (q (w 0x824014427d84fa 0x1ae03580288413 0xa2036c06d0051 0x17c014406580ca) (w 0x18e031802880bf 0xa2176c2ed0051 0x77401441ef83de 0x1a6034802883bb)) (q (w 0xa2103c2070051 0x1a7c428402984ce 0xbbc395882284cf 0x1b54379826d121e) (w 0x36412082d70762 0x112c22884e1075e 0x20ac0538445002a 0x564228175138a)))) (q (q (q (w 0x5438e83a71389 0x3660ec8a6a802b 0x337a00ac0151089 0x2ad435841758da6) (w 0xdf4128868085af 0xe8e34d865284a3 0x2854373883b10c9 0x4121d3c6bf135a)) (q (w 0xc84107898703ce 0x318412981cd051e 0x3fc1ca87410f7e 0x31146a980550036) (w 0xf44e3818d0b16 0x20dc5208a1501f6 0x14843738835149a 0xac4d685cf0fee))) (q (q (w 0x1b14272861113b2 0x48c00e82ba8037 0x76410742538192 0xa4405243a9850e) (w 0x2f4329873e814b 0xeae16087d8817b 0x6413c82890f21 0xa6c093809719ae)) (q (w 0x28743d0875b08c2 0x5b44c283690452 0x2fec1c18d5d0d52 0x1b542ce86f317be) (w 0x267c3ec872d0756 0x133443a89291386 0x25e47480c70a4e 0x6415e86731591)))))) (q (q (q (q (q (w 0x76354801d003e 0x7e0008139132d 0x266209ec55b0279 0x2632144ca250d2a) (w 0x1a544d089910e5e 0x1ca457c8ce2857b 0x9f411343838536 0xccc0a1427d850e)) (q (w 0xeae03684328287 0x27e40e283e1122d 0x33ec16843ad93ae 0x1f6450343af8cc2) (w 0x1d9c11b82148763 0x19b425c813d0e06 0x1a845f0815902ba 0x23a41608a31066e))) (q (q (w 0xebc1b6836f06d6 0x289449482130762 0x1d64527884f0ed2 0x7dc4fc8af30c82) (w 0x694090875b156a 0x4f646281190546 0xd920d2c32112f1 0x34aa0fbc5750ade)) (q (w 0x12b425482138abe 0x1c7c56a42158856 0xbac0598844846f 0x14b42bb89dc8167) (w 0x273c1b185711a56 0x148429a89dd13da 0xd8c69542a38a5a 0x3b44c942eb8ae2)))) (q (q (q (w 0xcde38d871f140a 0xd96504871f1611 0x15dc17583af923a 0x2c22175c2a3112a) (w 0xa8c44a83bd8dd2 0x5160a285e28783 0x131c0a2827d0cbd 0xf2c23588c1002a)) (q (w 0x12b41fb843501aa 0x356036891315e2 0x54467815f0f61 0x51636a89131182) (w 0xf160af83890755 0x51c10c80cf02c5 0x9f40148129031e 0xd410782710522))) (q (q (w 0xe12018c0ef0062 0x133c17d40358caa 0x2c6c4fe80c10f42 0xa40e681dd0432) (w 0xc421a8035041e 0x237c4ff897906de 0x299c1fa80ef021e 0xf142628cdd119e)) (q (w 0x244c61e8b09028a 0x35403689dd0d36 0x22541758a3b0782 0x34aa018c50d0546) (w 0xfdc46783ab0952 0x143406a8031021a 0xbac51d82a3112a 0x12a41d540318782))))) (q (q (q (q (w 0xd64898d2b02be 0x7f4430863f184d 0x1be41cc83f5021e 0x131466e88cf0b2a) (w 0xf0401880d5006a 0x14341758a3b0daa 0xd92018c2a3112a 0x14a44ee88950af2)) (q (w 0xc61518031139e 0xda46234035962e 0x293c20c8a5f11be 0x19e44ee8d4b0f26) (w 0x25e436386eb16f6 0x4e411c82931326 0x1b2c2868a9b1412 0xc4503800113fe))) (q (q (w 0x33e0778035112a 0x244c0af87771a55 0x293c20c40d5919e 0x16746a588df0f26) (w 0x1b1c5bd805d13ba 0xa4c54d89791412 0x33c09c89930472 0x281c00089ff0a1a)) (q (w 0xd601a88950062 0x273a067cd67140d 0x277444a851f1b3a 0x281c01a89ed1cba) (w 0xc450383010062 0x28240a9817c8063 0x21a01ac4bf0e3e 0x20645764087897e)))) (q (q (q (w 0x273c263882501aa 0x14a4533810b044a 0x244c1808a071476 0x3884086c4cd0a1a) (w 0x3743748a06828b 0x51450488f10b3a 0x43601884cd021a 0x84504871f162d)) (q (w 0x4344ee8d6113da 0x7d42f3410d91be 0x2474614414587f2 0x33741978a08828f) (w 0x51c48980350e3e 0x51c0ab8a06828f 0xd42b78a08828f 0x23c4f6850d0e3e))) (q (q (w 0xd62868147162e 0x281c363800113fd 0x1e4c527821905a2 0x25e4320836f0536) (w 0x2822047c0ef021e 0x9c438f86e90b46 0x273c1b7839701aa 0x2c5c176852912f2)) (q (w 0x143435480d1011e 0xc445d810d030a 0xa6014803513ba 0xd40148a3b162d) (w 0xe640fe40299612 0x15d41118d2a806b 0xd8c38d8a09042e 0xa7c216408f8c9a))))))))) (q (q (q (q (q (q (q (q (w 0x33746958575078e 0x16bc264410d86c6 0x7040a087dd07ea 0xfdc57680e70066) (w 0x244c12282c3021a 0xce1b184bf0daa 0x264c09c808f140d 0x7e446f40e7939e)) (q (w 0x28244bc836906fa 0x1be42b78de90e26 0x28144548d2b0b2a 0x225445d803301ce) (w 0x264c09c8a070daa 0x352019c9cf06c6 0x1d8c08e80ef08de 0x19743188a811036))) (q (q (w 0x1541ed84230cbe 0x27f40358871032a 0x1afc29a89cf0056 0x143401888bb018a) (w 0x852035c029112a 0x1b5466e8501017e 0x2ca05fc363097e 0x30405f841f00d6)) (q (w 0x3b4147802b13fe 0x273c031850d140a 0x225409c8a070a6a 0x273c019808f0052) (w 0x143409c8a070a6a 0x264c01488950062 0x38c125814e8067 0x2034525859d1a56)))) (q (q (q (w 0x1abc25f86d51a16 0x1002035c001009a 0x23e221814f01d2 0x16642448ce10f65) (w 0x1abc25f808f1a56 0x1aa047c001009a 0x281c149808f0472 0xc428689cf0a6a)) (q (w 0xca035c029112a 0xce5bd8a070e3e 0xd8c01981c11411 0x1484067403380d6) (w 0x2254286803313da 0x1aac2bf40338052 0x27742968a071992 0xc401488950066))) (q (q (w 0x12e462040298a1a 0xce1e4888a8063 0x72a035c1cd041d 0xebc503408f8592) (w 0x2fe27280b38602 0x1a8c30a81cf0b6d 0x16dc1598702819f 0x19b43328a41109e)) (q (w 0xc4c4ff40d58cde 0x273a071ca051326 0x17c42fa8a050056 0x702073c9ff0182) (w 0x39c19b8a09027e 0x43630f82cc81d3 0x357431b85951a56 0xd720a0c13f0de6))))) (q (q (q (q (w 0x264c4e7822f0426 0x398437485fd0b5a 0x247409f8141140a 0x51e48983371412) (w 0x53e20e84250a01 0x13145fe83dd043a 0x2d444238d2b1c3e 0x1b5430c823b0c7e)) (q (w 0x10ba0abc47f1226 0x58e21a815f89f2 0x135c71283dd0412 0x28140ab84ad0792) (w 0x171c0a7865e82af 0x16540c181d90c3a 0xa3c26b8d2b098a 0x282438f80df1326))) (q (q (w 0x30448986d502ae 0x17d44e785f1140a 0xb9a06fc14713fe 0x69c0f387a909d2) (w 0x2fc44a8101041e 0xa6c3d48afc829f 0x109c0a781cd03b6 0x2fc25a80290766)) (q (w 0x1c5432885c282af 0x32040bc86770d06 0x25e4489815701b2 0x135c69586f91bd2) (w 0x15fa06cc28f0622 0x540a581b1068a 0x32040a7868700c6 0x18742e0822707a2)))) (q (q (q (w 0x197432f863f137a 0x244c6f4897901b2 0x2fc2a7891d13ba 0x34ac37c86df13da) (w 0x366147831109ae 0x243418c817f06b5 0x1c2c13688df0d26 0x89c2c28ac10ace)) (q (w 0x16ec4ee80d90df2 0x39c69585bf0c3a 0xcdc188863f0182 0x8405f8a09112a) (w 0x1b84371891309ca 0xac06f414b88d6 0x53c0a380c0829f 0x19744c9814b061e))) (q (q (w 0x3a406f414b8cbe 0x1c7c504891d01bf 0x264c147814b01d3 0x2fc2a7414b81d2) (w 0x37c07389ed137a 0xa3c0a5865d028e 0x52e07489930dbe 0x237c0c4890d034d)) (q (w 0x2fc2c28ac1112a 0x39c4f689dd01b2 0x1b8c0a380df0182 0x12b407489930dc2) (w 0x3060a584b110e2 0x17d406cc14713fd 0x362060c0c1139e 0x3060608a050be2)))))) (q (q (q (q (q (w 0xd7463385951a55 0x244c515813f0d66 0x19cc17184d481b3 0x1e9c55a8c1d0ae6) (w 0x1b0c289883f106e 0x2a9c1b48979112a 0x165466e8bfd1bd2 0x237c37980210052)) (q (w 0x179206fc91d181a 0xfd436a82e703ce 0x6f444a40e7923a 0x1e9c07380ef01f2) (w 0x237c01486d1107e 0x19f433d82df181a 0xfd406f8d2b18ce 0x3644fe8699080e))) (q (q (w 0x244c515891d027e 0x3040fb89dd034a 0x281438d8a09123a 0x22ea06fc6e91326) (w 0xee426980d106be 0x85a073c9fd0052 0x4fc07389dd0a76 0xa341cf40e781b2)) (q (w 0x21c41b488bb0366 0x3e40e98a5f1a72 0x1d8c55a80e7112a 0x1b4441f88370f4e) (w 0x28ac60688df0052 0x3644fe86991226 0xc844bc86c3123a 0x22ec171841a81b3)))) (q (q (q (w 0x3e40e0835f13ba 0x1b0c06c82f505ee 0x37c4e7832112f2 0x303446f80c1027e) (w 0x282448e86e91326 0x41a06cca050e36 0x1b4441f87a71aee 0x2dac38c836912f2)) (q (w 0x303446f86d50052 0x27fc48e81a70d7e 0x281438d8a0901b2 0x37e06086e91326) (w 0x34e447f80ef04f5 0xc941ac88bb018a 0xa4675883f0ec6 0xb741c689dc81cf))) (q (q (w 0xe7c33f86b502fe 0x99413480e718ce 0x1b541bc8d4702c2 0x69c35f8c0d11be) (w 0x22ea073c9ff123a 0x25e407c8d390af6 0x33ac41f876301ce 0x37c69583bd112a)) (q (w 0x27fc11186bf034e 0x247460688df01b2 0x1ba438d89931412 0x3660608029140a) (w 0xdcc3a5823511fd 0x297c69c803f06e2 0x1e9c2d580f90536 0x290441f87490ec6))))) (q (q (q (q (w 0x1b9c41a8b0d106e 0x27f40d386c30d32 0x237c011885b17aa 0x303436a80e30e62) (w 0x244c50089af0de6 0x36432680c10052 0x69448e86fd0716 0x1b54011403f820e)) (q (w 0x16642ef8d2a81bf 0xbbc31f8d510df2 0x22ec5e3828106f6 0x20fc3a481a70422) (w 0x225419089790dce 0x1a5c0148913025a 0x3b44ff86bf1412 0x249410740e38daa))) (q (q (w 0x154620833b01cf 0x30c62283710176 0x9541cf817f1bbe 0x94c1b4828f03ce) (w 0x28044d78a5f05ce 0x1d8c3d386bf0d2e 0x20fc3a488b31176 0x3a614d80290da2)) (q (w 0x3a407c82bf11bd 0x27fc48988b31176 0x1d2414d86d501da 0x51e01486d1107e) (w 0x41a0a5c6d5057d 0x38c0d281a7028e 0x3a40d340e39412 0x27fc19089790202)))) (q (q (q (w 0x3a605f889501da 0x8441068e2b0685 0xac1478bc11176 0x4ec3a483e1139e) (w 0xa448986e7107e 0x3b44ff86bf0d2e 0x2fc44a802513ba 0x25e2012ca0901d2)) (q (w 0x38c4f68025046e 0xfc06080d91412 0xa9c23280e4804b 0x904379861f18ce) (w 0x34ac5588384807f 0x22ec423864d0af6 0x70205fca09123a 0xcc404f40e3908e))) (q (q (w 0x20dc07189dd017e 0x5044ff86bf0dce 0xa434e8a09123a 0x11fc2d7409f9326) (w 0x6fc49b8693062e 0x13142ca8bfd0552 0xb04120803f1a56 0x211c36a8141013e)) (q (w 0x1c7c504891d0de6 0x30406c80251326 0x18fc1c240259226 0x1b5401f82a7182e) (w 0x2af204fc0df108e 0x22243f487490ad2 0x171c1d9863309a6 0x34411f80bf8d7e))))))) (q (q (q (q (q (q (w 0x263c18189970a4a 0x16542b78bfd1aba 0x22c419286190de6 0x27c06f884700ee) (w 0x81c32f40c188fe 0x14940688997017e 0x11a4232898f1be2 0x18640608c170aea)) (q (w 0x1dc45883250d66 0x11fc04f80df108e 0x8240af8032817f 0x11a423284d71c4a) (w 0x305a019c02b1c3e 0xf2420e842519ba 0xcc5fe83dd043a 0x18dc4cb85f5131a))) (q (q (w 0x37c03b80bf0476 0x11fc30c88470daa 0x1c00680a68067 0x305c2b783d8814f) (w 0x4242b540bf88d2 0x30602684010aa6 0x15ac1ed8c650ba9 0x1afc5d380c71232)) (q (w 0x42453240c78a4a 0x30406388890a7e 0xe142b78631131e 0x22c426386df0b2a) (w 0x10d2063c5cf00ee 0x3663d8840100da 0x2d74251850f0a15 0x36429f898d0802)))) (q (q (q (w 0xb7206cc4c70212 0x25b418f8b0d179e 0x30c48c80b5106a 0x36444480eb19d6) (w 0xab443688d30322 0x9f414886310096 0x1b5432f8657050e 0x17b42e78699098e)) (q (w 0x3444ca85ab0d7e 0x11944c785251162 0x305c2ba861f007e 0x1b542f685ab018e) (w 0x29c01989950d32 0x305a05ac84700ee 0x265c31b8385021a 0xcc42380bf016a))) (q (q (w 0x1dfa05ac015014e 0x1f3c63e81cf07be 0x2ad40e38743161a 0x16ac41b8835107a) (w 0xa3c32f40bf8772 0x2d4063c61f08ca 0x233c210856a81b3 0x25f435f837481c7)) (q (w 0x2c6c5618cad115e 0x2242072c52505f2 0x22dc46d89750ee2 0x3bc08480e51236) (w 0x6441a581cd01c6 0x30432f84b10102 0xa2c31085730ade 0x1eec6f4836905b6))))) (q (q (q (q (w 0x4c2ca8bfd1aba 0x2d460680df01b2 0x211c37986df002a 0x192a040c0a70066) (w 0x20d43688357025a 0x2ff41b48219149e 0xb2a05ac0ef000a 0x454033c3cb00ce)) (q (w 0x167427f84fd0012 0x1442380b50b2a 0xc8c0948a90816b 0x37c2bd868d05c2) (w 0x30630f8bfd0de6 0x265c4c780bf1319 0x15d406080d9932a 0x165408a800908ae))) (q (q (w 0xb441b48bfd17f6 0x5c4373883f0f4e 0x1442380a7016a 0xa6c36180850d3a) (w 0x19c51940b581de 0x165427f80090aea 0x197a033c50d108e 0xe243dd80c18516)) (q (w 0x15d430f8a33131e 0x38e29288470012 0xcbc4f08a8113bd 0x38c0268cdd07b6) (w 0x18c410c87a3102e 0x1b545fe8b3f06d2 0x38e292850d0d86 0x38c2ce80670229)))) (q (q (q (w 0x1cac07780b50dca 0xc3c38e80a70e4e 0x58a033c0050042 0x33406140b580d2) (w 0x234c4c78889031a 0x15d4063891b0d3a 0xe241e580b481c7 0x240718171016b)) (q (w 0xcc42385950b3a 0x3960eb820e81c7 0x3a614780690f76 0x9ba075c17106ae) (w 0x140a076c6df01d2 0x3b420083510aa6 0x1b7c0718bfd10c2 0x37c06c40e3908e))) (q (q (w 0x19f4373845718ce 0x15ac2858a330012 0x1b54053840106a2 0x32c206cc69d108e) (w 0x14fc08980090712 0x2184075806501b2 0x211c36a80a717fa 0x22032c6c3010a)) (q (w 0x2d64238595016a 0x78c70283df0465 0x2d7463e89970b56 0x31c4ca898f131a) (w 0x2ad45208b0d0f9e 0x1b9c41b8835107a 0x15d405a81711466 0x1942ca800908ae)))))) (q (q (q (q (q (w 0x211c361806701c6 0xc3c04080a70066 0x1cac393871d0042 0x196042869d004a) (w 0x10042b5812b0c95 0x3a42ca84c50daa 0x7f406380090b2a 0x1bcc032896d05de)) (q (w 0x1405388470daa 0x1c74010830f0102 0x2a02002c0250e56 0x354c58680ef08be) (w 0x33ac0c680cd106a 0x19629286bf0d3a 0x43c033c4010ad5 0x2d62ca84c50dba))) (q (q (w 0x2224032856f131d 0x265c1ab88d3016a 0x80c6f48de50c62 0x211c3798595070a) (w 0xad46754065858e 0x75c1438249064a 0x1afc30f880b00fe 0x15ec45880d10a4a)) (q (w 0x169a03fc575131e 0x20045d98cdb0936 0x2fc07b80f1156a 0xdfc1f18837107a) (w 0x161470c888919d6 0x1494068818700fe 0x312c4c788b10d7e 0x26244ca899706ae)))) (q (q (q (w 0x115c163869d002e 0x194004857b0aea 0x2406380a7108e 0x1416383bf00ca) (w 0x2040538033108e 0x1c9c38e8021061e 0x6fa002c0250e56 0x242ca886b0f76)) (q (w 0xb0412082af007e 0x211c36a85af000a 0xc3c04080a70066 0x94395871d0042) (w 0x5e31b810c800b 0x1431b83850012 0x8418788470102 0x16012872b0e3a))) (q (q (w 0x18dc1c28017001d 0x3040d84017908e 0x15ec346814d08ca 0xbbc60684470c3e) (w 0x19606f86d50de6 0x17b41d0812d1121 0x27844ef88db0536 0x348203fc69d12ea)) (q (w 0x2bb454089d30692 0xb44077856b07b6 0x20d43d38ab5161a 0x1b0c368883f106e) (w 0x2a460440818536 0x17b429f83491132 0x143404081710fea 0x163424740818d3a))))) (q (q (q (q (w 0x2c3440081d11766 0x20d441e892b156a 0x1afc34e86e7106e 0x22bc054c1870b56) (w 0x32b44be8c0105fa 0xc0058081077e 0x37a46068017006e 0xda41c286310de6)) (q (w 0x1442868bfd05b6 0x2062ca85730daa 0x61c604812d112d 0x23846f28367117a) (w 0x303400b807f0102 0x14341b486f31bd2 0xb6c34e86d500a2 0x16542b7857317fa))) (q (q (w 0x2c4238065001e 0x841878033000a 0x94395871d014e 0x202c18e893680a3) (w 0x3c70f886b17fa 0x188430f87050096 0x97a032c8470daa 0x96412681e91432)) (q (w 0xcac39c878304ae 0x2ad40b68b0d0746 0x20dc41a81cf0f4e 0x1b4407080d3107e) (w 0x3442d586bf0536 0x1fc0548c4a80ff 0x149403b88b101a2 0xd5c4cc8989006e)))) (q (q (q (w 0xcc4ca8017132e 0xc1203fc0a7108e 0x1dc0324081908e 0x1fc120809f159e) (w 0x16bc0288081131e 0x211c0198005002e 0x29c3958021061e 0x96a002c0250e3a)) (q (w 0xdcc118875b15e6 0x30241d2840b06e2 0x228c184818d01f2 0xc844c3829b025a) (w 0x55434d85251452 0x1334308814b11d6 0x13342bf81a7014e 0xce0618908802f))) (q (q (w 0x1461c285df001d 0x1c74002801718c1 0x228a00bc0250e56 0x83c0e6812d04ba) (w 0xf0c081882080cb 0x96423e80510c02 0xe9c17387c90c62 0x2c34394806503ce)) (q (w 0x20d43d387491482 0xa6c368883f106e 0x18c2038037138e 0x28542f6828f0622) (w 0x1fe09688a280a3 0x206630871d0a66 0x19447581e70ea5 0x1d2452088a3185a)))))))) (q (q (q (q (q (w 0x20dc0968bc10f4e 0x14436888c7107e 0xa3c01b80a70bda 0x1b0c50a8063080e) (w 0xde19089870536 0x69a028c6370289 0xac0288a1f006e 0x313c07c88a2806f)) (q (w 0xd417383510a76 0x79c02781ef00a6 0x1464c384bf0daa 0x21e41a881d3189d) (w 0x21e41b4881480a7 0x30b447581d31aee 0x2d240628325118e 0x20fc3a487a701c2))) (q (q (w 0x1a742fa86bf0dce 0x17c022805280c7 0x18c0e6820f0092 0x1e9c11e830f00a2) (w 0x1b9c4518987107e 0x69c34e812d0642 0x17d435f85cf051e 0x27ac040803713b2)) (q (w 0x1c74395872718c2 0x90c024820e806f 0x7d431d86591572 0xdc50f86370b3e) (w 0x5c630871d051e 0x94200bc025000a 0x1fba01bc8eb189e 0x177c60f83110aa6)))) (q (q (q (w 0xa3c31b8c51070a 0x1fbc32e40458c22 0x33ac0d340498c7a 0x28540f18a41106e) (w 0x1afc299860f0c36 0x3341f1405193b2 0x21e404e805b034e 0x307c028865f095e)) (q (w 0x13d42a9804d0092 0x1a6c299828f13b2 0x11450f86bf0c22 0x12636f8119099a) (w 0x12c475818d0065 0x29c26b87ad0fee 0x2952019c533051e 0x261c1b4818d01f2))) (q (q (w 0x1be46f4871318c6 0x133430886d50b2a 0x1340198c1e809b 0x184434d8533019a) (w 0xc4450f86bf099a 0x11402481a7051e 0xce36f8119099a 0x1163fb802b09e9)) (q (w 0x1b546278c33006d 0x3bc08080f9061e 0x4a01bcc610e3a 0x1fdc05085710506) (w 0x177c30e82471372 0xea43fb40498cb2 0x154024863703fa 0xe843b088c7024a))))) (q (w 0x23ac3d280b7018a 0xdec1cd8a5f14a6 0xa3c1b4817906fa 0xa6c361869d0a66) (w 0x24c321130e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(2,16980516985),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9798992004),(11,16174342265),(13,41875570234985033598325920575518924825),(14,210467942521307869116020891653),(15,16710942784),(16,2072663),(17,9335160519309470965922),(18,991328),(20,786521),(21,132506520821961),(22,136347025940567),(23,69823399128566814393819289),(24,28317776302992226065708179424734441930310205775876),(25,623994624701465165289579257881),(26,609136020532996765651261833383),(27,5111763971599400667006851331858455),(29,9076798002144061153427),(30,8322211925),(31,9335160519310276050996),(32,232759326963731770060076130335),(33,2535519096039289704697708442468372),(34,76171219002310186616430697),(35,1080990367828877417),(36,23021338317710792018106512844724771449581336731670),(37,1085485719240327327),(46,1121518367503212694),(47,9731907719),(48,6937277362911205783907758458003481),(51,69521315270132645334532230),(52,13490004101),(53,96768164429861),(54,13490135177),(55,139104865665144),(56,569512871704852527901645709457),(59,1139523968308584512),(60,1207024624592855044),(62,72845344589573134576918664),(63,138551418126360),(65,131948912115776),(66,1491011),(67,1139542661617344725),(68,13134644792563942072388),(70,51177306289149382257757807293560307716),(71,31243054257750661293181809389454502036921104261124),(72,232759326963664201220714864660),(73,84628054328772926644600837),(74,9335174015266221260952),(75,23112760194056318374187030020315855992343041859597),(78,9297843639466133823521),(80,477897147109524877472645136524),(82,8892253969422276984968),(83,1335420),(85,309514329519489523862856769561),(86,2535519104199723463555937063870484),(87,6936696433976968110220),(89,14362550368),(92,136903425425472),(94,8215217723767736358909041010851844),(97,2454458795566284514174299197874196),(101,84628386424209449347653654),(103,107599010100150317097590829),(106,1032479775680835256240996524053),(107,462830544345350766277167711999299728646164),(109,76473561187218984130568349),(110,76473745650159973446615196),(114,792728653314195589),(115,762624263060788878818142511157),(122,292182262275129476396125159443),(126,139104932773974),(127,103366958029716727928135687),(130,124825059259460919339827231),(139,1080969473886527512),(141,136897587191904),(150,1581209),(151,2352999700989981488929754174398486),(156,2040001),(158,5030423855268892902022241113546774),(159,139103724822735),(161,11363757335096324431892),(164,299614738804488115303301300246),(165,8892299023561633554589),(168,1139543210634641553),(169,1139529467410661583),(173,250093207523047761328216416278),(179,84628312650749450949697556),(180,93696104699462275607814171),(182,15384980920974245797908),(185,9150485859658302169097),(186,132506655146182),(187,76473634987719826712289437),(192,954848893110493205),(197,86871619674145),(201,864796144030818462),(205,85772108046369),(207,83572547919905),(211,1581108),(214,255041944922882352690147565590),(219,139102046625876),(220,250090486997141690403250184197),(221,232759326963731764560974258196),(223,9335052405979439415348),(225,548888),(226,1117010368754556953),(228,16980582614),(234,954873082366664793),(236,15369347237),(239,11437373171306787676191),(240,31133566534275488576471060),(241,13134568225872584286281),(242,139102583791737),(246,968387732828315801),(248,231997674965759239698600977497331906474287371810553860),(249,139104932954300),(253,232759326963731751916120752148),(254,1035927981531652230),(255,51177428023221085793878941840464576518),(256,139104328786126),(258,837769598262722613),(259,1450149),(261,42041906563379315191399181543187284032),(263,96768164659336),(271,812120101089506725772176596997),(272,886468435123296014099766763527),(284,2039991),(285,76473634974207928318795938),(286,933438225492912351417513467929),(288,16980549684),(295,7084369465202650300469),(302,484613268227680699450930671332025167978502),(304,16443547700),(305,136905708183753),(307,1393940871747597633542218670862463755765407769),(309,12544222867120810532889),(319,1139523967637495862),(322,11879686289),(323,16174686381),(324,65977878904896),(327,16174817457),(328,16174686353),(329,2039860),(330,105014904504479),(331,139104194584735),(334,419247152002633912475140212974032112369668),(336,287228385538451353318900047892),(338,217903138801741746367543582742),(339,1139514621251829812),(341,1906764406486521671394827677384724),(344,487774974982688088900491223060),(350,1121464482708127808),(352,9335137987015602331700),(354,16710893622),(362,1139547059462455416),(363,126034243333491482144710681),(364,255042247154292218702101422087),(370,136905304703040),(372,1139547611097325727),(376,76473745654667421163258044),(377,1117024661869101153),(383,9335169524860934783096),(384,2039961),(385,7084410015748688412725),(387,72846304058985437424263330),(389,132506655056079),(390,15089733919008555704326),(392,132505044328624),(394,11363577188362450542621),(397,84628054328772926913060881),(400,1581239),(403,16710893632),(404,8855473093258928529472),(410,507587455961990950708201242668),(415,1085493418036428964),(416,13171430178925127639065),(419,132505044263071),(422,1022570210552941657016003649558),(423,3468379739159299039239),(424,999917329072046230),(425,139101174472756),(432,13023797679539423191069),(433,118211795869897),(447,299617156656100303720688066582),(448,37782510923167361879416857),(449,250090487439872557020600279045),(450,15973703895),(451,136349710483510),(455,309514329408655926586499080214),(458,103367511432038939214684179),(462,137454927274174),(464,2454458795566616587105469020233753),(466,2352977409606350870395089460576276),(468,1085493415888863368),(470,6937198167393267421107041014636569),(472,136355548954689),(474,132506050748575),(475,1085494516742807714),(481,14362001472),(489,1126035161672507543),(491,954875284611965060),(500,117656133484609),(512,1035941177416278150),(513,1035945575462789254),(516,84628054328779523714367505),(517,84628386424209449414762518),(539,702645111263600673),(544,15053020595190753755202),(553,117658012811350),(558,1481732661621325844),(560,2352969983477604496554597858672669),(566,584371778990724007074964283556),(575,139104396026044),(585,71939277558301698171330705),(588,123314603042287727034376258),(617,1531272257522401300),(620,3481957),(621,1842030525603495980),(635,10330613570575056158737),(644,972895730502197383),(648,1085497266327330992),(688,10330573015638421454853),(693,120410953269398),(705,1117009262330716185),(712,767611684758568444479169282054),(717,9224480054319941140686),(722,6896306499370463381959342223949830),(727,15436906723),(732,1117015317564457080),(739,129757741613220),(742,51177630844841242047513453179290402822),(748,1135023660840157249),(750,126034501659974902866935813),(751,132507124736176),(773,1035941177416278183),(791,124824837894019089818902550),(794,11363577185613537116185),(800,11363577191111229612061),(826,307041168638461097597651427356),(842,16711688264),(877,900825486174462024),(906,15973728446),(907,9298185943824139460677),(919,139104932782281),(924,1787965337157812228),(926,1751958533056086060),(927,1823994134176776196),(930,136347764326487),(932,3547445),(933,14499438108649850052614),(937,93696104699460626340372505),(938,3481873),(939,1769972931565568044),(942,2068969206700267029874852973559812),(944,3514649),(945,3547417),(950,3514653),(951,3547421),(960,51509978423461354364497504169739141142),(961,1783483730447679532),(962,136352394838070),(963,1819512527466643500),(965,14905446628856175190060),(971,3449141),(975,62870636653085369849487502),(979,3547447),(980,684599925623136277),(982,1085480223628460205),(988,3547457),(998,3481929),(1002,1004414879975858240),(1004,136355548766273),(1009,2793757),(1011,10330793722806488186900),(1013,14647043593583743614985),(1023,136902083084342),(1024,3514721),(1027,1134990675491168280),(1029,1085489568269303970),(1034,8892199942722308776081),(1035,3481959),(1038,9335083943823094063266),(1043,131954348261430),(1047,1966243),(1052,106389051217824415679250449),(1059,139104395911375),(1061,1117012568181407864),(1073,14647012049144898576388),(1077,76473634987712128990503090),(1079,1085473625686139025),(1113,11363757328498918924313),(1127,120411020517526),(1142,139103657705574),(1148,3579051193653321211912),(1154,99135754568056224505602065),(1155,135254628614303),(1160,9335169511116435325048),(1169,864774699728379928),(1171,9335133491666339160270),(1175,136905304703030),(1199,71116233338163040485664876147972972564),(1201,1085498365972971665),(1221,1080989268317249641),(1233,1121515618522071112),(1250,1116972980930379896),(1292,108203214755541699262930991),(1301,1139537712271302818),(1303,138554572218465),(1311,106115691282594),(1312,3416421),(1313,232759326963731751916120752136),(1314,3579060201952221798408),(1315,12618009843414641926169),(1316,11363577188362450542617),(1318,3383639),(1319,3383607),(1321,2393542229418190921537392270819348),(1332,103367511418528140332621849),(1338,126456656355462),(1339,10268639296),(1347,977347095474798616),(1357,16980582616),(1370,3416405),(1372,132506654916774),(1379,8053587992),(1393,262470492037476332793191841836),(1401,3416373),(1407,1139536612759691426),(1408,2924885),(1410,3514709),(1414,3383655),(1427,232759326963731764562383650841),(1429,136899398647832),(1439,139104731644126),(1444,11363716799950899028004),(1448,1139514621251829917),(1454,8412616123095850721344),(1455,136903560536150),(1458,136905708314840),(1461,139104731390142),(1465,292180448775620523464566497305),(1469,16711868629),(1477,15348087403687419478024),(1482,8412616117598292582454),(1488,17281748995341499459303909360840900616),(1489,71333560125763489279221905),(1490,13208332683068834390054),(1491,864776896871931929),(1492,26599504284276740992450580),(1495,287228688618555550912372457492),(1504,72846193216377663075401885),(1507,869298643609600157),(1514,1139548160853319868),(1524,9076883573833838461090),(1525,9076797979051431313567),(1527,26599504284276740992434184),(1528,136354877857879),(1529,139104731513022),(1533,139102650876063),(1534,139103120842942),(1537,84628054382804577703632915),(1539,9335169512215812751480),(1540,2352977417162469306897847113949204),(1542,139102650900639),(1544,76473708774682374568378488),(1551,1135026966690889852),(1567,1004420927289032734),(1568,3456759802610970293228846808983953707041439748),(1570,2454463750953809558968432324689928),(1572,139102650818719),(1573,7932964710997578661918),(1576,132506654998704),(1581,1135043453593198689),(1584,138551350992993),(1587,139104597156028),(1599,1139547058992291960),(1602,136353804632183),(1604,9150670547930928717944),(1618,15348127970173154623520),(1624,7969930301278451204229),(1629,138554572021825),(1630,138554572800097),(1631,1080995317645164735),(1635,1126035162947510431),(1636,16712106200),(1640,1117002665260949529),(1641,93696104744499372198453273),(1643,11437445232199360462895),(1645,21763099804354644795244548),(1646,120411020517574),(1648,139104932970718),(1653,13872496543862660726837),(1678,139104932839614),(1679,12544240882069075992596),(1680,12544240887016878317588),(1691,3579051193653321211926),(1692,84628054238688839737745430),(1694,262470492037476332790507159556),(1697,1139523965959733272),(1701,93091900179186579986096153),(1704,132506050871471),(1711,14027448510),(1715,16711876821),(1722,132505044238495),(1723,93696104730988573517668377),(1727,139104932790487),(1734,139104396042430),(1738,1139543212245516464),(1739,76473561164699339545084060),(1742,16711852233),(1750,119687567288493311217205314),(1754,11437373172956055117849),(1760,1531332181107580948),(1807,122609775247516),(1828,126456051982423),(1831,109959551975489),(1834,16711983320),(1838,83568857112661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2764015825d1429 0x83c43c81cd00b6 0x1d245208bc7102a 0x20dc463805503d6) (w 0xdfc6228149107e 0x287c0fe804519d6 0x29c318863f0c6e 0x1b0c34e8533051e)) (q (w 0x33aa026c321130e 0x287c022801b047a 0x1be447583c3073a 0x357c60f85970b2a) (w 0x13432e85df0e2a 0x1b0c299828f0092 0x177a00dc321130e 0x21bc60f8bc70c7e))) (q (q (w 0x231c47583470ae2 0x6c0cc809d031a 0x1cac1908987006e 0x27ac08c828f014e) (w 0x1463080170066 0x31840d380250e3a 0x1c7403f8025000a 0x16002802518c2)) (q (w 0x1bcc3598c670415 0x209a00bc99d1456 0x5c4c5801b8186 0x14bc203871d014e) (w 0x63434d84cd0106 0x28bc0f28c0d11ce 0x14393872b133a 0x6a00bc0cd004a)))) (q (q (q (w 0x101c0668017008e 0x63434d80830a5e 0x28bc0f28c0d11ce 0x14393872b133a) (w 0x267444f81a7004a 0x1401287270e56 0x1cac002899d025a 0x80200bc0250e4e)) (q (w 0xe8444f401b903a 0x2dac0a983690a76 0x1bcc34982990402 0x1ad460688e70daa) (w 0x260c5088699097e 0xde09f82008067 0xdc2d783210065 0x5c4f3801b1316))) (q (q (w 0x2674517840703ca 0x1c7405380050106 0x16012872b0e4e 0x2400780130029) (w 0x3e0f585a48013 0x52009c0f911c5 0x1e0088007001a 0x1712006c33d0629)) (q (w 0x46359862703b2 0x2200bc08b0011 0x14fc0f6810b119e 0x962ca80088037) (w 0x22019c0f90195 0xdf402589070f5a 0x2252022c6d50622 0x1c944bc40478166))))) (q (q (q (q (w 0xe1418580088093 0xe14004404d8c6e 0x132028c847007e 0x13614786370bbe) (w 0x14e61f818d1111 0x92031c5970011 0x1b545fe8847007e 0x1961928ba2804b)) (q (w 0x11fc028863f054d 0xa143cf407f8daa 0x1c3c0458485052a 0x206417859b0e26) (w 0x211c041c56f0011 0x13c285408b8aea 0x2c4102404f8c16 0xddc24486930a16))) (q (q (w 0x1ad45f98b3f0b5e 0x12fc36a86f3103a 0x28a04ec927000e 0x5e0d4807d002e) (w 0x1f400b84ab0011 0x19d415d40178522 0x6a400b407d8572 0x28c204fc055002f)) (q (w 0x11b42e340a38e4a 0x29e143861d03b2 0x17636783d300b9 0xb14054c6c716e5) (w 0x14ac5b940b191be 0x239c4c189d50d8e 0x9c423040b3913e 0x1f6579807c816b)))) (q (q (q (w 0x294c196837315c5 0x3e4220830d0086 0xc3419d8042817f 0x2fe07c8441017e) (w 0x18d2060c3bb043d 0x2bcc5278c41004e 0x1d6c3ac84b90672 0xdc45d782a51752)) (q (w 0x302407c8d3906e6 0x272061cc0d11d2 0x8043c282c70b32 0x289414d80c2813b) (w 0x287406281991386 0x27a42c187850d52 0x231450388a1013a 0x136c24c85a6813b))) (q (q (w 0x12dc19c88050b0a 0x2ebc152876317e6 0xcc1b4837306e2 0x30344748c0901f2) (w 0x28b44e18a250536 0x1aa436c80c50332 0xdc4f485830f0a 0x22844628a07013a)) (q (w 0xde5168a0718b6 0x1f204ec0f914a5 0xcc604875b06e6 0xa6c60688e9031a) (w 0x1bf40aa838b144a 0x3343548a070b06 0x228401b857913d2 0x281c5168c5b0f0a)))))) (q (q (q (q (q (w 0xeec02c88f8806f 0x293c0188bae80fb 0xe0c1b983710672 0x294c15287590d4e) (w 0x3e469c8a1313d2 0x211c4748bd51222 0x1b5460686f30046 0x3140cc89c3144a)) (q (w 0x1c363829b118a 0x6bc28881728047 0x4c4425817b0c46 0xdf41a3804b120e) (w 0x23a409381590b3a 0x3e436a87610eda 0x22cc1d2879b01de 0x8c51886a3067a))) (q (q (w 0x23140628199051e 0x336a011c0070536 0x47400c8c4100ea 0x7a40f583710266) (w 0x35dc0ac815d01f2 0x1d843b688e90ea6 0x1e4c3cd8045149e 0x22c518833d1166)) (q (w 0x8c66885310b06 0x270c512829b0d8e 0x23140628199051e 0x281c50e8785000e) (w 0xdc02680371142 0x294c1b48c068033 0x27a2011c0f9031a 0x2872018c0cd0af2)))) (q (q (q (w 0x8e01186c7009a 0x23a2022c5790b05 0xc42bd8c0d0046 0x281c01b8019008a) (w 0x22011c7851142 0x62018c5770ae2 0x11600380370296 0x1e0a034c06901c9)) (q (w 0x169a03ac32d0676 0x5cc251809b02de 0x22e43b818d13ae 0x2f204dc3630061) (w 0x1544f48bef004e 0x9dc045820f0136 0x1e340e681e703d6 0x1e1c39e82bb0ea6))) (q (q (w 0x293c3aa8805102a 0xda41b98af3156a 0x1d6c3ac875f0ec6 0x294c192832d0676) (w 0x270c51280430242 0x1a8c147864d0716 0x1b1c07c818d0536 0x2d22021c04d143a)) (q (w 0xdcc13b822b00ea 0x1d544028d770116 0x1d7c3b18af3149e 0x21dc27b875b0eb2) (w 0x275c07c86a3144a 0x18fc2ef85b88117 0xa3c40a8bc71aa2 0x2bc1a840bd800e))))) (q (q (q (q (w 0x1c42bb80a10b72 0x2f451f835500f6 0x1ce43c7808b0366 0x26c4eb82d90e96) (w 0x33406480bb13d2 0xe2c4e18043016e 0x63414d828f0c9a 0x23a40268a1d0d8e)) (q (w 0x26c2c14043800e 0x2284022804319a2 0x28c400c8037140e 0xbcc00cc7850046) (w 0x211c16a4023940e 0x10e3928a31006f 0x25c0ae4045933e 0x3e4026c79b0eda))) (q (q (w 0x1c9409e86411462 0xcc40d1804513d2 0x228446280c5133e 0x212c23880a480e3) (w 0x312442388cf036a 0x49c43b80ef00aa 0x28c43ad831b0816 0x27a42a9872502da)) (q (w 0x3140388985008a 0x267c0d188c50662 0x8c50388a10032 0x211c63f404593ae) (w 0x114038c7251462 0x8c00c899f140e 0x1904019804c808b 0x68c20580c50662)))) (q (q (q (w 0x1e5c14e404d933e 0x56411482730ed6 0x59c0b5880b0726 0x49c01c83310b0a) (w 0x57203dc007018a 0x126c04c80d70fc6 0x300c66d807b0b4e 0x1344c28c4911d2)) (q (w 0x102c0938039003a 0xd840b687b70eb6 0x28c401b89e90d52 0x289419880c50e4a) (w 0x101c4cf81a31386 0x7403888c4803b 0x281c4508023008a 0x1f6200ec019133e))) (q (q (w 0x267c00e85830086 0x6650388a10032 0x761dd845d0181 0x2faa011c00716a1) (w 0x1c5f44039800e 0x11600382c08087 0x2bfa026c0071781 0x1c1db407b800e)) (q (w 0x25e00382948117 0x8ea025c0070095 0x1c1834099800e 0x28600380da8137) (w 0x14201fc007007d 0x1c0124051800e 0x1e003807e804b 0x1f6403fca770031))))))) (q (q (q (q (q (q (w 0x3c16740a5940e 0x1e6c3d08497160a 0xd8418a816d0b4e 0x34435486c70536) (w 0xdc052400f8a46 0x3a057c7251462 0x23a45fe836f0b0a 0x171c0ec804b0606)) (q (w 0xe2c512847f0c32 0x134c1d98331033a 0x2c146908a130a46 0x3444eb86410f36) (w 0x231403f80af13d2 0x281c03f80a3014a 0x3e00c8387143a 0xda435480b50bbd))) (q (q (w 0x18dc6c689e905fe 0x67400780a5006e 0x28c03f88c5140e 0x641c38a0700fe) (w 0x1ce40398278801f 0x8b43ab87830f1e 0x4d409981eb0726 0x1b1c198816906de)) (q (w 0x271201bc29b19ae 0x6c01d84ad1962 0x1b5429f859d0a12 0xdc0ae401b80da) (w 0x293c3b687b702b2 0x19043c9879b15e6 0x270c05789e901a2 0xcc4052864d144a)))) (q (q (q (w 0x23a41c388c5033a 0x6400780a50036 0x6e503807f143a 0x33743478c89005d) (w 0x6c1fa81751572 0x64007853f014a 0x281c052807f00e2 0x3dc02b8ba0801f)) (q (w 0x1cb405c401987ca 0x2045d3401b93ce 0x4e402988d310da 0x5fc0c681a10346) (w 0xbe37986cf0002 0x1f94029c4d903c5 0x183c31385a5132a 0xa6c16c809708ea))) (q (q (w 0x37468e892702ee 0x1b3c61f88d31896 0x266435586fd0d52 0x232036c001132e) (w 0x2ebc57983b90972 0xcc07c875b1752 0x643ff80338d52 0xca44cb801d00da)) (q (w 0x439681391312 0x66250800f0036 0x189c3f280531421 0x11d40bb85a50c1e) (w 0x167404b8cbf01ba 0xb640598bfb052e 0x1aa436782c70536 0x28840008a1b0d56))))) (q (q (q (q (w 0x6c09c899d125e 0xbc00cc019005e 0x7600785390a1a 0x14e00781391979) (w 0x33400d401d803a 0x3c29c801d0037 0x3c09c8116803b 0x3a00ec01d00db)) (q (w 0x1c64ea86db0272 0x189c0bb401d803a 0x2fec2ce809701ba 0x8e44bc80a911be) (w 0x44ff89dd0d9e 0x28641c940738d56 0x2fbc02b81ff04ea 0x2c343dc85ab0be6))) (q (q (w 0x1d2415c866b0fbe 0x1aa41dc84d30fd2 0x29244bc8c490316 0x78c30781f3064a) (w 0x1fa43f2874909b2 0x1cc4fe83b909a6 0x225428681391326 0x44ff8a01135e)) (q (w 0x14e44ee87a9140a 0x134c580808880e7 0x46c504407f8772 0x744e78a0500e6) (w 0x6c00c401d801e 0x74007802f010e 0x1b3c5b240198a62 0x1b400c80528037)))) (q (q (q (w 0x1ea468f401980e2 0x1902017c02913ba 0x3a029c7e90e92 0x3a036c01d1afe) (w 0x1fa038c01d1ace 0x265a039c0cd0a56 0x1cc4ca407f8e46 0x4e403f8723131e)) (q (w 0x1ce367800116ca 0x281403981391245 0x3c0368a0900e2 0x644e78019003a) (w 0x65c0b68b8a8033 0x3a00ec0cd0662 0x282200cc0190602 0x264a036c7231976))) (q (q (w 0x4e429e8a9b197a 0x2a6c036800f0032 0x1b600780190a7a 0x1b44ce8cbb1409) (w 0x6429e8a9b0272 0x12ac03b4019801e 0xa440a8865f1b2e 0x78c192886d0c1e)) (q (w 0x1f3426c8a49120a 0x34843f487e50e92 0x17bc4c780cd16ba 0xaf444489950a72) (w 0x1bf409c8d7f0d56 0x194458406d89ca 0x2c146e040658c1e 0x29240ec879b0b8e)))))) (q (q (q (q (q (w 0x186446983250096 0x1b403e803305e2 0x22c45d3829b05b2 0x33411c807712da) (w 0x26244d0898f108e 0xaf400f81391112 0x7e5bd81d509ca 0xe3c5d480270065)) (q (w 0x3340c680f905b2 0xc9415885c6804f 0x334053861d03b2 0x9e14d80268067) (w 0x29240f1806510d9 0x1d2426c8905001a 0x1fa43f281cd0f96 0x17bc69081e105ae))) (q (q (w 0xa1c019899516ba 0x263401388d30096 0x1ffc4c780cd1312 0x7c09c8889132e) (w 0xc9c5bd800103aa 0x261a006c019001e 0x1c944ec401f8092 0x4bc0258012804f)) (q (w 0x278445f86a90066 0xc200401392fa 0x15f41eb80ef0ad6 0xda419f85c714a6) (w 0x12c5fd828703b2 0x272001c619108e 0x1b1c00188db06de 0x13c53a400392ea)))) (q (q (q (w 0x2fec00883a90d1e 0x46423804b0b3a 0x171a024c1930605 0x11942348d95040e) (w 0x440248bfd1c3e 0x5b43ad812700aa 0x8c0c080130006 0x186419280990c7e)) (q (w 0xe2c367800105e2 0x8e45bd81d50346 0x463928a1e8007 0x23aa009c0330bb1) (w 0x1764011c7250152 0x7c00880130096 0x75400082390006 0x28445f400396f6))) (q (q (w 0x3e43a488e30c82 0xee46908ba90fd2 0x282c4be89e1019a 0x19a009c1a313a6) (w 0x21ac102800b0222 0x188432f84650afa 0x12c050821b050e 0x3e4097400b908e)) (q (w 0x236c0db88b70d4e 0x7c2024c9df12ea 0x1fa407987a70e92 0x34840dc815b009f) (w 0x236447088e505b2 0x3340d1829b0152 0x1d4403c815c80cb 0x16c0f188630ede))))) (q (q (q (q (w 0x1f41a08d370fd2 0x2e541278d21003a 0x25cc468827f115e 0x124066806512f6) (w 0x8e404280130016 0xe2c36786ab108e 0x4e00085af0346 0x34840dc804f1751)) (q (w 0x1c9450a8a290e2e 0x68c14d82d9019a 0x754042801f0bb2 0x4c0088239004e) (w 0x2dec0ea80010006 0xe0078019001a 0x2a4019804b11bd 0x3954286823912f2))) (q (q (w 0x2dec00089ff13ba 0x25e405488de8027 0x8e400589dd13fe 0x46bf86ab0a1a) (w 0x352c162400b8d9e 0x273c01787e90e92 0x2c50489dd13fa 0x400985af16f6)) (q (w 0x3c00c800d0006 0x171c0ec804a8007 0x134c01b83b310fa 0x1db4582815d02b2) (w 0xae43db87a10f36 0x60421b887b02da 0xbc430c8d43064a 0x226c0e1864d108e)))) (q (q (q (w 0x224435480011132 0x221c14d8b7b03aa 0x3482005c8070472 0x221c0c0887b00a6) (w 0x224442382391a86 0x223c0058897100e 0x34001889516f6 0x1a2001c019001e)) (q (w 0xec01a8015050e 0x16742848cc700ba 0x19e436780010096 0x2e29e8cc90cfa) (w 0x234c29382670ffd 0x26244cb898f132a 0x42728289057a 0x39545bd84070d2a))) (q (q (w 0x64001800b0a7a 0x149c011400d801e 0x8e400f40138bb2 0x400680110026) (w 0xc0058b7b0e5e 0x2772006c00f0032 0x264c4ff80290162 0x101c34a8001001a)) (q (w 0x64001800b16f6 0x201c444400b801e 0x1cbc34a800b112a 0xc040078003080e) (w 0x1d144fc4003801e 0xb4503400b8006 0x3600189f9145a 0x2614007c321133d)))))))) (q (q (q (q (q (q (q (w 0x4e001806e8023 0xcf40568199140d 0xc0e289f9018a 0x15dc42540159142) (w 0xd1c00a88c50ae2 0x4c5188785001a 0xe045034015933e 0x27e401e88a1130a)) (q (w 0x544f483210006 0x2ac3a24015933e 0xc4fc851b130a 0x34026839e8033) (w 0x6446281ab06fa 0xa3c00a88a10056 0xf200ac00d133e 0x544f440198702))) (q (q (w 0x27e445089850032 0x3e0078a070006 0x4cc22d84971a79 0x5640ae85a7026e) (w 0x1640108a31067a 0x270c062811f00ae 0x63428d80fb144a 0x3c474858b1142)) (q (w 0x39a00ac00313f2 0x3104518833b0d46 0x7a402a80bb0af2 0x2914090809303ce) (w 0x270c14d81df164e 0x63428d80fb144a 0x3c474858b1142 0xa3c00189f907c2)))) (q (q (q (w 0x23143c2800d133e 0x9ac4f4899f002a 0x1d243b78ab50ff6 0x1fb452687a70ec6) (w 0x228450e83ad0fe6 0x27e400788e90b16 0x1d7200ac00313ae 0x3ec529809101ea)) (q (w 0x762c5818d0a36 0x16443d288010b4d 0x6e400e874b0ef6 0x26c6288a13092a) (w 0x2614642829b069e 0x63428d80fb1386 0x3c474858b1142 0xc4fc85cf13ae))) (q (q (w 0x54006899f051e 0x177200ac99f0642 0x2fc62086130192 0xe540f480cf07ce) (w 0x77c523822114d2 0x29345868105069a 0x1d6c3ac8a41149e 0x162c0c6851b01f6)) (q (w 0x329200ec5ab0536 0x184c66d80d5093e 0xd34030822109e2 0x4942c58a4d161a) (w 0x7409080bb0ac2 0x7e0c680fb0a36 0x18407f883919b5 0x3ec2b081250b16))))) (q (q (q (q (w 0x2d22011c18d0a36 0xdcc620833b039e 0x1fcc3d381df1b6a 0x7c3c987fb0046) (w 0x7409085610176 0xac50986a70016 0x270c14d801913d2 0x146c07d800d144a)) (q (w 0x3c47488a1031a 0x2fc450e8015080e 0x2e008800313f2 0x27a446283110061) (w 0x146c4c280190156 0x267c14780151142 0x27e40108a31001a 0x34005808b0006))) (q (q (w 0x28a005ca07133e 0x1d12005c00b0026 0x2c503400d8e4a 0xc4fc800d14ee) (w 0xc0e4400b940e 0x6b44d0400f8016 0x4628b80ab0202 0x28241b485851a39)) (q (w 0x4040568a530556 0x44ff86c50052 0x2c0018b5e8027 0x224a00ac0031322) (w 0x724504401d88a6 0x8e09c800a803f 0x2682013c0fd13f5 0xc00581390392)))) (q (q (q (w 0x3c65e8a088057 0x1c84017c02b0716 0xbc391800b064e 0xbc39282e48063) (w 0xbe0188a050016 0xc01383e90029 0x23b450f40158016 0x9e00580010006)) (q (w 0x2c00181c9130d 0xce0808a528063 0x13dc091809f10d9 0x5942b8895f0ec2) (w 0xd608089990a3e 0x234c2c5818d0375 0x1c0a01ac51f006a 0x18bc30786ed109a))) (q (q (w 0x18f41b486590e1e 0x36b422b80091aea 0x21b201bc6cb0b0a 0xee02a805b002e) (w 0xed401b82870071 0xb6452187390b0a 0xf8428f86a3005e 0x40414d800b0d96)) (q (w 0xde05d80c9002a 0x100c31e84ab0925 0x15dc02f87d50012 0xc0d0886d002e) (w 0x15c4017800b0002 0xcec52787808093 0x12409280370eb2 0x101c0b285710076)))))) (q (q (q (q (q (w 0x40414d89990a3e 0x1bf400888b1006a 0x2c000899707c2 0x1aa01bc02f002a) (w 0x21b403a8b490522 0x1fac0f381e90e92 0x2c9c3f9805500b6 0x234c2c58a47148a)) (q (w 0x22c401a80bb006e 0x26644b683e10022 0x39240118993132e 0x147c11c80b9010a) (w 0x2c01780150002 0x4601586a30dfa 0x1a544c68d9d131d 0x1ffa008c00b0022))) (q (q (w 0x8c00a89930032 0x22008c00b0022 0x8a451486f9066a 0x10c68e87130c7a) (w 0x16142c385890e2a 0x7ec1b4836b06da 0x21401781a30066 0x40400580011c92)) (q (w 0xf84001801f002a 0x2c0088015004e 0x16c00b88788033 0x8a4047401f80aa) (w 0x2934317803905a6 0x16143ac83b5149e 0x15c400f8a43024a 0x7e51483e10202)))) (q (q (q (w 0x7c475858b0081 0x3c50488c70346 0xa6c01780190192 0x392401381ad07c2) (w 0x54080800b0002 0x2544f5400f8022 0x64365800e8033 0x2c08c8003080e)) (q (w 0x1abc4d18cc8801f 0x7244f540198016 0x2c001800f0032 0x15c43f38016801f) (w 0x66c0c5819f0ec2 0x4640a180ad0f36 0x4200cc3330202 0x7a413c401f8e4a))) (q (q (w 0xe4c20485cd174a 0x1ed43ac8793102e 0x1e2c6da862f0f46 0xa6c16c83e10202) (w 0x16c00b88708047 0x10c2c28a4300aa 0xe4a00bc571012e 0x2bcc3da82b70456)) (q (w 0x334c1b787a1149e 0x8c114801711be 0xb643a5873f0f1e 0x324080829b0c9a) (w 0x31445d8a010176 0x18f44b1401787c2 0x15c414885770012 0x27fc45d8017033e))))) (q (q (q (q (w 0x1b2c00c80c5003e 0x3924042802f0232 0x1a8c0058001002a 0x393a00bc0110666) (w 0x2c00b86cb04c6 0x17644ee40178022 0x4400786fd002e 0x5e28d8028801f)) (q (w 0x15d4670863d0105 0x5c00780308033 0x3c4bc8725002a 0x8e400a8011002e) (w 0xe44009400f8016 0x33435489790542 0x4401e83330e4a 0x8e4007800b002a))) (q (q (w 0xc04595400f8016 0x418088988023 0x21f417480628003 0x15d400c85850082) (w 0xbc001800f003a 0xc0400888070016 0x2c00083e1158e 0x6001800f003a)) (q (w 0x3c00083011121 0x1abc44840018016 0x2a1c00583011992 0x11a000c00f0002) (w 0x60008003001e 0xf4392800f158d 0x4001800f003a 0x60078003008e)))) (q (q (q (w 0xc00e8517008d 0x2242008c00f0002 0x7436582631cba 0x3c008888f0006) (w 0x2c180800b0002 0xe0d38001800a 0x28c4005c5390035 0x1c516400f800a)) (q (w 0x267a008c0010016 0x2c00780110e5a 0x281c00081a7000a 0x28c403780050016) (w 0x4149400b800a 0x2e392800b001f 0x281c00581a7133d 0x267a005c001000a))) (q (q (w 0xa4c00540118006 0x1c4fc400b8002 0x267c392803d1462 0x28b400589e90006) (w 0x3042001c0050002 0x267c03d89f906a6 0x1c84396802d1462 0x14001800104c2)) (q (w 0x902001c0010526 0x402240078002 0x4e00081be8017 0x9200ac001007d) (w 0x402840178002 0x660028a068003 0xc002800f140d 0x4600280108007))))))) (q (q (w 0x1c34004801310d5 0x400b8847002a 0xe2c1d886d5000e 0x27e451885cf0b5e) (w 0x2c1d840038006 0x144fc8a310006 0x1c940028a310042 0x405140038032)) (q (w 0x287436986370032 0xec400289f90006 0x281c002800d000a 0x3c008800f000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h20 h64 h92 h110 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u92 Z1017 92),(R Z4135 u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1814,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z295 u69 69),Z3921,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1217,(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,(R u92 Z1438 92),Z2217,(R u64 Z3162 64)⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,(R u127 Z1595 127),(R (R u110 Z2379 110) u112 112),Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1068 85),Z4154,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1849,Z2794⟩,⟨⟨Z403,Z3937,Z403,Z403⟩,(R u57 Z1248 57),Z2028,(R u57 Z2952 57)⟩,⟨⟨(R Z588 u28 28),Z4008,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u85 Z1493 85),Z2233,(R u64 Z3278 64)⟩,⟨⟨Z795,Z4077,Z795,Z795⟩,Z1659,(R Z2430 u112 112),Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3865,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),Z2842⟩,⟨⟨Z469,Z3955,Z469,Z469⟩,(R u92 Z1325 92),(R u121 Z2096 121),(R u57 Z3002 57)⟩,⟨⟨Z647,(R Z4026 u20 20),Z647,Z647⟩,Z1524,Z2259,Z3327⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4096,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1732,Z2586,Z3644⟩⟩,⟨⟨⟨Z176,Z3896,Z176,Z176⟩,(R u85 Z1156 85),(R u37 Z1915 37),(R u57 Z2914 57)⟩,⟨⟨Z500,Z3973,Z500,Z500⟩,(R u92 Z1422 92),(R u110 Z2156 110),(R u64 Z3057 64)⟩,⟨⟨(R u110 Z707 110),Z4043,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1546,(R u110 (R u101 Z2307 101) 110),Z3437⟩,⟨⟨Z929,Z4117,Z929,Z929⟩,Z1773,(R Z2641 u116 116),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z4139 u112 112),Z1027,Z1027⟩,Z1825,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z334,Z3925,Z334,Z334⟩,Z1222,(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z542,Z3995,Z542,Z542⟩,(R u92 Z1443 92),Z2221,(R Z3206 u128 128)⟩,⟨⟨Z782,Z4065,Z782,Z782⟩,Z1600,Z2387,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z4158,Z1076,Z1076⟩,Z1862,Z2798⟩,⟨⟨Z429,Z3942,Z429,Z429⟩,(R u121 Z1271 121),Z2043,(R u57 Z2956 57)⟩,⟨⟨(R u92 Z597 92),Z4012,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1503,Z2237,(R u64 Z3282 64)⟩,⟨⟨Z805,Z4082,Z805,Z805⟩,(R u37 (R u1 Z1678 1) 37),Z2488,Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3871,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R u101 Z1892 101),(R u127 Z2852 127)⟩,⟨⟨Z473,Z3961,Z473,Z473⟩,Z1352,(R u121 Z2109 121),(R u57 Z3015 57)⟩,⟨⟨Z656,(R Z4030 u20 20),Z656,Z656⟩,Z1532,Z2269,Z3339⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4100,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1750,(R Z2591 u116 116),Z3652⟩⟩,⟨⟨⟨Z183,Z3901,Z183,Z183⟩,(R u85 Z1168 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z2921 57)⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,(R u92 Z1426 92),Z2187,(R u92 Z3088 92)⟩,⟨⟨Z736,Z4047,Z736,Z736⟩,Z1553,(R u101 Z2317 101),Z3452⟩,⟨⟨Z954,Z4121,Z954,Z954⟩,Z1785,Z2646,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1046 21),Z4144,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1837,Z2764⟩,⟨⟨(R Z349 u69 69),Z3929,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1227,(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨Z551,(R Z3999 u112 112),Z551,Z551⟩,(R u21 Z1456 21),Z2225,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z786,Z4069,Z786,Z786⟩,(R u64 Z1616 64),Z2400,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1081 21),Z4165,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R Z1868 u116 116),Z2806⟩,⟨⟨(R u65 Z446 65),Z3946,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2056,(R u121 Z2976 121)⟩,⟨⟨Z618,(R Z4018 u20 20),Z618,Z618⟩,Z1512,Z2241,(R u64 (R Z3288 u63 63) 64)⟩,⟨⟨Z815,(R Z4086 u112 112),Z815,Z815⟩,(R u101 (R u65 Z1704 65) 101),Z2541,Z3610⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1132 21),(R u101 Z1898 101),Z2888⟩,⟨⟨Z478,Z3965,Z478,Z478⟩,(R Z1364 u28 28),(R Z2138 u46 46),(R u121 Z3029 121)⟩,⟨⟨(R Z669 u69 69),Z4035,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1538,(R Z2274 u112 112),Z3375⟩,⟨⟨Z903,Z4106,Z903,Z903⟩,Z1754,Z2604,Z3661⟩⟩,⟨⟨⟨Z191,(R Z3909 u112 112),Z191,Z191⟩,Z1182,(R u110 (R u101 Z1940 101) 110),(R u57 Z2927 57)⟩,⟨⟨Z513,Z3983,Z513,Z513⟩,(R u92 Z1430 92),Z2193,(R Z3129 u63 63)⟩,⟨⟨Z747,Z4052,Z747,Z747⟩,Z1565,(R u110 Z2362 110),Z3465⟩,⟨⟨Z969,Z4126,Z969,Z969⟩,Z1797,Z2652,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3791,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1061 85),Z4149,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1843,Z2790⟩,⟨⟨Z366,Z3933,Z366,Z366⟩,Z1235,Z2019,(R u57 Z2948 57)⟩,⟨⟨Z565,Z4003,Z565,Z565⟩,(R u85 Z1478 85),Z2229,(R u127 Z3263 127)⟩,⟨⟨Z790,Z4073,Z790,Z790⟩,(R u92 Z1637 92),(R u127 Z2425 127),Z3568⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u37 Z1875 37),Z2838⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,(R Z1311 u28 28),(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨⟨(R Z642 u5 5),(R Z4022 u20 20),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1517,Z2252,Z3321⟩,⟨⟨(R Z829 u112 112),Z4090,(R Z829 u112 112),(R Z829 u112 112)⟩,Z1726,Z2565,Z3619⟩⟩,⟨⟨⟨Z156,Z3887,Z156,Z156⟩,(R u21 Z1142 21),(R u37 Z1906 37),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z492,Z3969,Z492,Z492⟩,(R u92 Z1372 92),(R Z2142 u46 46),(R u121 Z3039 121)⟩,⟨⟨(R Z694 u46 46),Z4039,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1542,(R u37 Z2291 37),Z3432⟩,⟨⟨Z922,Z4112,Z922,Z922⟩,Z1763,Z2618,Z3668⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3916,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1205 u20 20),(R u37 Z1961 37),(R u121 Z2931 121)⟩,⟨⟨Z518,Z3987,Z518,Z518⟩,(R u92 Z1434 92),Z2201,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z772,(R Z4056 u112 112),Z772,Z772⟩,(R u127 Z1586 127),(R u110 Z2374 110),Z3495⟩,⟨⟨Z983,Z4130,Z983,Z983⟩,Z1801,Z2659,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1020 92),(R Z4136 u112 112),(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1815,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z305,(R Z3922 u20 20),Z305,Z305⟩,Z1219,(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨⟨Z528,Z3992,Z528,Z528⟩,(R u92 Z1439 92),Z2218,(R Z3183 u46 46)⟩,⟨⟨Z779,Z4061,Z779,Z779⟩,(R u127 Z1597 127),(R (R u110 Z2381 110) u112 112),Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1069 85),Z4155,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1851,Z2795⟩,⟨⟨Z404,Z3938,Z404,Z404⟩,(R u57 Z1251 57),Z2029,(R u57 Z2953 57)⟩,⟨⟨(R Z589 u28 28),Z4009,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1496,Z2234,(R u64 Z3279 64)⟩,⟨⟨Z796,Z4079,Z796,Z796⟩,(R u37 (R u1 Z1666 1) 37),(R u64 Z2445 64),Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u127 Z2849 127)⟩,⟨⟨Z470,Z3957,Z470,Z470⟩,(R u92 Z1328 92),(R u121 Z2100 121),(R u57 Z3003 57)⟩,⟨⟨Z648,(R Z4027 u20 20),Z648,Z648⟩,Z1527,Z2263,Z3328⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4097,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1734,(R Z2588 u116 116),Z3645⟩⟩,⟨⟨⟨Z177,Z3897,Z177,Z177⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R u57 Z2916 57)⟩,⟨⟨Z501,Z3974,Z501,Z501⟩,(R u92 Z1423 92),Z2167,(R u64 Z3063 64)⟩,⟨⟨Z718,Z4044,Z718,Z718⟩,Z1547,(R u110 (R u101 Z2310 101) 110),Z3439⟩,⟨⟨Z930,Z4118,Z930,Z930⟩,Z1774,(R Z2642 u116 116),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1029 92),Z4141,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1828,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z335,Z3926,Z335,Z335⟩,Z1223,(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨Z545,Z3996,Z545,Z545⟩,(R u92 Z1444 92),Z2222,(R u127 Z3254 127)⟩,⟨⟨Z783,Z4066,Z783,Z783⟩,Z1606,Z2389,Z3539⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1077 21),Z4159,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R Z1865 u116 116),Z2802⟩,⟨⟨(R u65 Z434 65),(R Z3943 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2047,(R u121 Z2973 121)⟩,⟨⟨(R u92 Z601 92),Z4013,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1506,Z2238,(R u64 Z3283 64)⟩,⟨⟨Z806,Z4083,Z806,Z806⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3872,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u101 Z1894 101),Z2855⟩,⟨⟨Z474,Z3962,Z474,Z474⟩,Z1358,Z2112,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z663,(R Z4031 u20 20),Z663,Z663⟩,Z1533,(R Z2270 u112 112),Z3341⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4103,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1751,Z2592,Z3653⟩⟩,⟨⟨⟨Z186,Z3902,Z186,Z186⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨Z508,Z3979,Z508,Z508⟩,(R u92 Z1427 92),Z2188,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z737,Z4048,Z737,Z737⟩,Z1554,(R u101 Z2320 101),Z3454⟩,⟨⟨Z956,Z4122,Z956,Z956⟩,Z1788,Z2648,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1050 21),Z4145,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1839,Z2770⟩,⟨⟨Z353,Z3930,Z353,Z353⟩,Z1228,Z2009,(R u121 Z2945 121)⟩,⟨⟨Z556,(R Z4000 u112 112),Z556,Z556⟩,(R u21 Z1461 21),Z2226,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z787,(R Z4070 u112 112),Z787,Z787⟩,(R Z1627 u28 28),(R Z2406 u63 63),Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),(R Z1869 u116 116),Z2813⟩,⟨⟨(R u65 Z450 65),Z3947,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1305,(R Z2059 u112 112),(R u121 Z2977 121)⟩,⟨⟨Z619,(R Z4019 u20 20),Z619,Z619⟩,Z1513,Z2242,Z3317⟩,⟨⟨Z817,Z4087,Z817,Z817⟩,Z1712,Z2557,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1901 101),Z2889⟩,⟨⟨Z479,Z3966,Z479,Z479⟩,(R Z1365 u28 28),(R Z2139 u46 46),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z670 u69 69),Z4036,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1539,(R Z2275 u112 112),Z3380⟩,⟨⟨(R Z904 u20 20),Z4107,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1755,Z2610,Z3663⟩⟩,⟨⟨⟨Z258,Z3910,Z258,Z258⟩,Z1190,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z515,Z3984,Z515,Z515⟩,(R u92 Z1431 92),Z2194,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z749,Z4053,Z749,Z749⟩,Z1570,(R u110 Z2365 110),Z3467⟩,⟨⟨Z971,Z4127,Z971,Z971⟩,Z1798,Z2653,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1062 85),Z4150,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1844,Z2791⟩,⟨⟨Z378,Z3934,Z378,Z378⟩,(R u57 Z1239 57),Z2020,(R u57 Z2949 57)⟩,⟨⟨Z570,Z4004,Z570,Z570⟩,(R u85 Z1481 85),Z2230,(R u64 Z3275 64)⟩,⟨⟨Z792,Z4074,Z792,Z792⟩,(R u92 Z1638 92),Z2426,Z3569⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R u37 Z1879 37),Z2839⟩,⟨⟨Z462,(R Z3952 u112 112),Z462,Z462⟩,(R Z1312 u28 28),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨⟨(R Z643 u5 5),(R Z4023 u20 20),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1518,Z2253,Z3322⟩,⟨⟨Z830,Z4091,Z830,Z830⟩,Z1727,Z2573,Z3620⟩⟩,⟨⟨⟨Z159,Z3888,Z159,Z159⟩,(R u21 Z1143 21),(R u37 Z1909 37),(R Z2909 u128 128)⟩,⟨⟨Z495,Z3970,Z495,Z495⟩,(R u92 Z1373 92),(R Z2143 u46 46),(R u121 Z3040 121)⟩,⟨⟨(R Z696 u46 46),Z4040,(R Z696 u46 46),(R Z696 u46 46)⟩,Z1543,(R u37 Z2294 37),Z3433⟩,⟨⟨Z924,Z4114,Z924,Z924⟩,Z1765,Z2620,Z3670⟩⟩,⟨⟨⟨Z287,Z3918,Z287,Z287⟩,Z1213,(R u37 Z1969 37),(R u121 Z2932 121)⟩,⟨⟨Z519,Z3988,Z519,Z519⟩,(R u92 Z1435 92),Z2202,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z773,Z4057,Z773,Z773⟩,(R u127 Z1588 127),(R u110 Z2375 110),Z3500⟩,⟨⟨Z985,Z4131,Z985,Z985⟩,Z1808,Z2661,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1023 92),(R Z4137 u112 112),(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z308,Z3923,Z308,Z308⟩,Z1220,(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨⟨Z531,Z3993,Z531,Z531⟩,(R u92 Z1440 92),Z2219,(R u110 Z3201 110)⟩,⟨⟨Z780,Z4062,Z780,Z780⟩,(R u127 Z1598 127),Z2382,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1073 85),Z4156,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1855,Z2796⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,(R u121 Z1265 121),Z2031,(R u57 Z2954 57)⟩,⟨⟨(R Z590 u28 28),Z4010,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1500,Z2235,(R u64 Z3280 64)⟩,⟨⟨Z797,Z4080,Z797,Z797⟩,(R u37 (R u1 Z1672 1) 37),(R u64 Z2454 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u101 Z1890 101),(R u127 Z2850 127)⟩,⟨⟨Z471,Z3958,Z471,Z471⟩,Z1339,(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨⟨Z650,(R Z4028 u20 20),Z650,Z650⟩,Z1529,Z2264,Z3331⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4098,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1735,(R Z2589 u116 116),Z3649⟩⟩,⟨⟨⟨Z181,Z3898,Z181,Z181⟩,(R u85 Z1159 85),(R u110 (R u101 Z1933 101) 110),(R u57 Z2917 57)⟩,⟨⟨Z504,Z3975,Z504,Z504⟩,(R u92 Z1424 92),Z2170,(R u64 Z3069 64)⟩,⟨⟨Z724,Z4045,Z724,Z724⟩,Z1549,(R u110 (R u101 Z2311 101) 110),Z3445⟩,⟨⟨Z932,Z4119,Z932,Z932⟩,Z1775,(R Z2644 u116 116),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1032 92),Z4142,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1831,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z336,Z3927,Z336,Z336⟩,Z1225,(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨Z547,Z3997,Z547,Z547⟩,Z1447,Z2223,(R u127 Z3257 127)⟩,⟨⟨Z784,Z4067,Z784,Z784⟩,Z1609,Z2391,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1079 21),Z4162,(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1866,Z2803⟩,⟨⟨(R u65 Z440 65),Z3944,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),Z2049,(R u121 Z2974 121)⟩,⟨⟨(R u92 Z610 92),Z4014,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1507,Z2239,(R u64 Z3284 64)⟩,⟨⟨Z809,Z4084,Z809,Z809⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3604⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2859⟩,⟨⟨Z475,(R Z3963 u20 20),Z475,Z475⟩,(R Z1362 u28 28),Z2117,(R u121 Z3027 121)⟩,⟨⟨(R Z666 u69 69),(R Z4032 u20 20),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1536,(R Z2271 u112 112),Z3351⟩,⟨⟨Z883,Z4104,Z883,Z883⟩,Z1752,(R Z2593 u116 116),Z3656⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z511,(R Z3981 u20 20),Z511,Z511⟩,(R u92 Z1428 92),Z2191,Z3105⟩,⟨⟨Z743,Z4050,Z743,Z743⟩,Z1558,(R u101 Z2322 101),Z3456⟩,⟨⟨(R Z959 u20 20),(R Z4124 u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1791,Z2649,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4146,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1840,Z2771⟩,⟨⟨Z360,(R Z3931 u112 112),Z360,Z360⟩,Z1229,Z2011,Z2946⟩,⟨⟨Z559,Z4001,Z559,Z559⟩,(R u21 Z1467 21),Z2227,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z788,Z4071,Z788,Z788⟩,(R u92 Z1633 92),(R u127 Z2420 127),Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R Z1870 u116 116),(R Z2830 u63 63)⟩,⟨⟨Z455,Z3948,Z455,Z455⟩,(R Z1309 u28 28),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨⟨Z621,(R Z4020 u20 20),Z621,Z621⟩,Z1514,Z2243,Z3318⟩,⟨⟨(R Z826 u112 112),Z4088,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1723,Z2562,Z3614⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),Z2895⟩,⟨⟨Z486,Z3967,Z486,Z486⟩,(R Z1366 u28 28),(R Z2140 u46 46),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z671,Z4037,Z671,Z671⟩,Z1540,Z2276,Z3395⟩,⟨⟨(R Z906 u20 20),Z4110,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1758,Z2615,Z3665⟩⟩,⟨⟨⟨Z261,Z3911,Z261,Z261⟩,Z1191,Z1958,(R u57 Z2929 57)⟩,⟨⟨Z516,Z3985,Z516,Z516⟩,(R u92 Z1432 92),Z2195,(R u121 Z3137 121)⟩,⟨⟨Z763,Z4054,Z763,Z763⟩,(R Z1577 u63 63),(R u110 Z2372 110),Z3488⟩,⟨⟨Z972,Z4128,Z972,Z972⟩,Z1799,Z2655,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1064 85),Z4151,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1845,Z2792⟩,⟨⟨Z400,Z3935,Z400,Z400⟩,(R u57 Z1242 57),Z2025,(R u57 Z2950 57)⟩,⟨⟨(R Z586 u28 28),Z4006,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1484 85),Z2231,(R u64 Z3276 64)⟩,⟨⟨Z793,Z4075,Z793,Z793⟩,(R u92 Z1643 92),(R u127 Z2427 127),Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u37 Z1882 37),(R u127 Z2840 127)⟩,⟨⟨Z463,Z3953,Z463,Z463⟩,Z1313,(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨⟨(R Z644 u5 5),(R Z4024 u20 20),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1519,Z2257,Z3323⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4092,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1729,Z2574,Z3632⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3892,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1144 21),(R u37 Z1911 37),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z496,Z3971,Z496,Z496⟩,Z1393,(R u110 Z2144 110),(R u121 Z3041 121)⟩,⟨⟨(R Z697 u46 46),(R Z4041 u112 112),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1544,(R u37 Z2296 37),Z3434⟩,⟨⟨Z925,(R Z4115 u112 112),Z925,Z925⟩,Z1770,Z2636,Z3696⟩⟩,⟨⟨⟨Z288,Z3919,Z288,Z288⟩,Z1215,(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨⟨Z520,Z3989,Z520,Z520⟩,(R u92 Z1436 92),Z2203,Z3158⟩,⟨⟨Z774,Z4058,Z774,Z774⟩,(R u127 Z1589 127),(R (R u110 Z2377 110) u112 112),Z3505⟩,⟨⟨Z988,(R Z4133 u112 112),Z988,Z988⟩,Z1811,Z2664,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1026 92),(R Z4138 u112 112),(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z3924,Z331,Z331⟩,Z1221,(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨⟨Z532,Z3994,Z532,Z532⟩,(R u92 Z1441 92),Z2220,(R u110 Z3204 110)⟩,⟨⟨Z781,Z4063,Z781,Z781⟩,(R u127 Z1599 127),Z2383,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4157,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1857,Z2797⟩,⟨⟨(R u1 Z408 1),Z3941,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),Z2034,(R u57 Z2955 57)⟩,⟨⟨(R Z591 u28 28),Z4011,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1501,Z2236,(R u64 Z3281 64)⟩,⟨⟨Z804,Z4081,Z804,Z804⟩,(R u37 (R u1 Z1677 1) 37),(R Z2457 u46 46),Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3870,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u101 Z1891 101),Z2851⟩,⟨⟨Z472,Z3959,Z472,Z472⟩,Z1341,(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨⟨Z654,(R Z4029 u20 20),Z654,Z654⟩,Z1530,Z2265,Z3337⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1749,(R Z2590 u116 116),Z3651⟩⟩,⟨⟨⟨Z182,(R Z3900 u20 20),Z182,Z182⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u57 Z2918 57)⟩,⟨⟨Z505,Z3977,Z505,Z505⟩,(R u92 Z1425 92),Z2183,(R Z3076 u28 28)⟩,⟨⟨Z734,Z4046,Z734,Z734⟩,Z1552,(R u101 Z2313 101),Z3446⟩,⟨⟨Z936,Z4120,Z936,Z936⟩,Z1782,(R Z2645 u116 116),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u116 116),Z4143,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1834,Z2753⟩,⟨⟨Z346,Z3928,Z346,Z346⟩,Z1226,(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨⟨Z548,Z3998,Z548,Z548⟩,(R u21 Z1449 21),Z2224,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z785,Z4068,Z785,Z785⟩,(R u64 Z1610 64),Z2395,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1080 21),Z4163,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R Z1867 u116 116),Z2804⟩,⟨⟨(R u65 Z443 65),Z3945,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,Z2053,(R u121 Z2975 121)⟩,⟨⟨Z613,(R Z4017 u20 20),Z613,Z613⟩,Z1511,Z2240,(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨Z811,(R Z4085 u112 112),Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),Z2537,Z3606⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u101 Z1896 101),Z2882⟩,⟨⟨Z476,Z3964,Z476,Z476⟩,(R Z1363 u28 28),Z2132,(R u121 Z3028 121)⟩,⟨⟨(R Z668 u69 69),Z4034,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1537,(R Z2272 u112 112),Z3372⟩,⟨⟨Z901,(R Z4105 u112 112),Z901,Z901⟩,Z1753,Z2594,Z3658⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,Z1180,(R u110 (R u101 Z1939 101) 110),(R u57 Z2926 57)⟩,⟨⟨Z512,(R Z3982 u20 20),Z512,Z512⟩,(R u92 Z1429 92),Z2192,(R u57 Z3124 57)⟩,⟨⟨Z744,Z4051,Z744,Z744⟩,Z1559,(R u110 Z2361 110),Z3458⟩,⟨⟨Z968,Z4125,Z968,Z968⟩,Z1796,Z2650,Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R u85 Z1060 85),Z4148,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1842,Z2777⟩,⟨⟨Z365,Z3932,Z365,Z365⟩,Z1231,Z2016,(R u57 Z2947 57)⟩,⟨⟨Z560,Z4002,Z560,Z560⟩,(R u85 Z1475 85),Z2228,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z789,Z4072,Z789,Z789⟩,Z1635,(R u127 Z2424 127),Z3566⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,(R u21 Z1086 21),(R u37 Z1873 37),(R u127 Z2837 127)⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,(R Z1310 u28 28),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨⟨Z622,(R Z4021 u20 20),Z622,Z622⟩,Z1516,Z2251,Z3319⟩,⟨⟨(R Z828 u112 112),Z4089,(R Z828 u112 112),(R Z828 u112 112)⟩,Z1724,Z2563,Z3615⟩⟩,⟨⟨⟨Z150,Z3881,Z150,Z150⟩,(R u21 Z1141 21),Z1905,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z489,Z3968,Z489,Z489⟩,Z1367,Z2141,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z692,Z4038,Z692,Z692⟩,Z1541,(R u37 Z2290 37),Z3410⟩,⟨⟨Z921,Z4111,Z921,Z921⟩,Z1760,Z2616,Z3666⟩⟩,⟨⟨⟨Z262,Z3915,Z262,Z262⟩,(R Z1204 u20 20),(R u37 Z1959 37),(R u121 Z2930 121)⟩,⟨⟨Z517,Z3986,Z517,Z517⟩,(R u92 Z1433 92),Z2196,(R u121 Z3138 121)⟩,⟨⟨Z771,Z4055,Z771,Z771⟩,(R u127 Z1583 127),(R u110 Z2373 110),Z3489⟩,⟨⟨Z980,Z4129,Z980,Z980⟩,Z1800,Z2658,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1066 85),Z4152,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1848,Z2793⟩,⟨⟨Z402,Z3936,Z402,Z402⟩,(R u57 Z1245 57),Z2026,(R u57 Z2951 57)⟩,⟨⟨Z587,Z4007,Z587,Z587⟩,(R u85 Z1487 85),Z2232,(R u64 Z3277 64)⟩,⟨⟨Z794,Z4076,Z794,Z794⟩,(R Z1656 u128 128),(R u127 Z2428 127),Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u37 Z1885 37),(R u127 Z2841 127)⟩,⟨⟨Z465,Z3954,Z465,Z465⟩,(R Z1314 u28 28),(R u121 Z2093 121),(R u57 Z3001 57)⟩,⟨⟨Z645,(R (R Z4025 u20 20) u112 112),Z645,Z645⟩,Z1521,Z2258,Z3325⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4095,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1730,Z2584,Z3641⟩⟩,⟨⟨⟨Z173,Z3895,Z173,Z173⟩,Z1154,(R u37 Z1912 37),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z498,(R Z3972 u112 112),Z498,Z498⟩,(R u92 Z1421 92),(R u110 Z2154 110),Z3052⟩,⟨⟨(R u110 Z706 110),Z4042,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1545,(R u110 (R u101 Z2304 101) 110),Z3436⟩,⟨⟨Z928,Z4116,Z928,Z928⟩,Z1771,Z2639,Z3707⟩⟩,⟨⟨⟨Z292,Z3920,Z292,Z292⟩,Z1216,(R u37 Z1972 37),(R u121 Z2934 121)⟩,⟨⟨Z521,Z3990,Z521,Z521⟩,(R u92 Z1437 92),Z2214,(R u64 Z3160 64)⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,(R u127 Z1592 127),(R (R u110 Z2378 110) u112 112),Z3517⟩,⟨⟨Z1016,(R Z4134 u112 112),Z1016,Z1016⟩,Z1813,(R u37 (R u21 Z2710 21) 37),Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
