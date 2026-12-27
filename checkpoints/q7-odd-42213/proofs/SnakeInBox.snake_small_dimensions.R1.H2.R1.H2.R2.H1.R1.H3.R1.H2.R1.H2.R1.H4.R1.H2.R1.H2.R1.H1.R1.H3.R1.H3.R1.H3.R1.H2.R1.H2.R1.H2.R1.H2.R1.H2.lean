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
private def s2722931 : Store4 := (node (node (node (node (node (lf 548869) (lf 35738356211759) (lf 1067481769849749676) (lf 1376291)) (node (lf 30238247673875) (lf 99135754527527676485877828) (lf 7986798679) (lf 12214689846)) (node (lf 417827) (lf 1761367) (lf 3244331) (lf 136354877866086)) (node (lf 11363716796102272647188) (lf 1827035) (lf 3473789) (lf 11363716796102272647188))) (node (node (lf 10000343173) (lf 35738356260897) (lf 958515) (lf 15302156388)) (node (lf 7896026205551422750854) (lf 1053962173398220994) (lf 13946297033705294348346) (lf 138551351017536)) (node (lf 1368103) (lf 48934106603593) (lf 3408193) (lf 1368103)) (node (lf 12282405033) (lf 6913040483) (lf 10939990040) (lf 12282405033))) (node (node (lf 40133315338247) (lf 55531042054213) (lf 2023651) (lf 13423149128)) (node (lf 120409073901723) (lf 14027448463) (lf 135255903944894) (lf 117661166649416)) (node (lf 1532077) (lf 136903762043081) (lf 3408215) (lf 1532077)) (node (lf 16711688345) (lf 57731273252903) (lf 138548666662936) (lf 16711688345))) (node (node (lf 7674638256168252850316) (lf 98531217785703672605851654) (lf 7852564565) (lf 117659824472116)) (node (lf 88521357631633) (lf 6107619411) (lf 3244301) (lf 125358687682646)) (node (lf 1450033) (lf 1794261) (lf 3482023) (lf 1450033)) (node (lf 33538661785629) (lf 62129454227529) (lf 136349911810076) (lf 33538661785629)))) (node (node (node (lf 1335429) (lf 11732417495893935505438) (lf 62129856897071) (lf 12214255651)) (node (lf 47830836387863) (lf 7969930299079227113608) (lf 16712130791) (lf 138550679928886)) (node (lf 1466531) (lf 103366625961301253300994070) (lf 3375413) (lf 16643981419)) (node (lf 1499191) (lf 1827023) (lf 85771570872336) (lf 1499191))) (node (node (lf 13221798021) (lf 869299194305052832) (lf 1007699) (lf 1925283)) (node (lf 10330320810210796666888) (lf 1712333) (lf 2056379) (lf 14362001475)) (node (lf 127005338443943) (lf 48934106505241) (lf 3490121) (lf 127005338443943)) (node (lf 16711688375) (lf 57731139018789) (lf 105563317338136) (lf 16711688375))) (node (node (lf 40133852274697) (lf 125908377215173) (lf 2056403) (lf 15436415078)) (node (lf 52231030448159) (lf 16040714383) (lf 8389533761) (lf 15772221512)) (node (lf 1053944579064430754) (lf 14564368537) (lf 3244383) (lf 1053944579064430754)) (node (lf 4228358203) (lf 131407143297191) (lf 98966515908636) (lf 4228358203))) (node (node (lf 10134659219) (lf 127008023060679) (lf 16712114405) (lf 15772057652)) (node (lf 106113677910161) (lf 14698602707) (lf 3490073) (lf 14362214486)) (node (lf 97318390276241) (lf 1745101) (lf 3252619) (lf 97318390276241)) (node (lf 106115557187765) (lf 876643) (lf 11275583518) (lf 106115557187765)))) (node (node (node (lf 1597575) (lf 12953575583) (lf 16040714415) (lf 1597475)) (node (lf 47832447049751) (lf 745539) (lf 2023607) (lf 116561118134336)) (node (lf 10773348923200854310916) (lf 122610110881991) (lf 3506485) (lf 16643981424)) (node (lf 11437512784544503578646) (lf 14967038159) (lf 105562780467216) (lf 11437512784544503578646))) (node (node (lf 10134560903) (lf 680003) (lf 679987) (lf 16644333688)) (node (lf 10330573015638421438472) (lf 13758931085) (lf 139105067180221) (lf 1925187)) (node (lf 127005875298439) (lf 66526426865689) (lf 3342667) (lf 127005875298439)) (node (lf 12953493673) (lf 107598678058756990325784612) (lf 116558433779736) (lf 12953493673))) (node (node (lf 110511187370117) (lf 125908377182341) (lf 2007157) (lf 16644374648)) (node (lf 1318945) (lf 14027448465) (lf 3252619) (lf 117661971955796)) (node (lf 15906218149) (lf 14564270233) (lf 3391845) (lf 15906218149)) (node (lf 16845889723) (lf 1108016365720617126) (lf 109961632350236) (lf 16845889723))) (node (node (lf 1220629) (lf 127008023044231) (lf 16980549845) (lf 105565330604086)) (node (lf 12953329821) (lf 12544308436063486623812) (lf 3178789) (lf 15301697636)) (node (lf 12550840499) (lf 1679517) (lf 3473785) (lf 12550840499)) (node (lf 106115557138605) (lf 1925347) (lf 13087522846) (lf 106115557138605)))) (node (node (node (lf 2483101701) (lf 12819292319) (lf 7584194641) (lf 14227767331)) (node (lf 118209782145171) (lf 1794253) (lf 2039929) (lf 12885778496)) (node (lf 125905424130181) (lf 9076770979996205891734) (lf 3506487) (lf 125905424130181)) (node (lf 12819292327) (lf 1777873) (lf 138548129792016) (lf 12819292327))) (node (node (lf 13355901063) (lf 1728707) (lf 2007267) (lf 12215189558)) (node (lf 32437673631771) (lf 6375989319) (lf 137455464202462) (lf 16644595832)) (node (lf 11342749833) (lf 136903762043093) (lf 3473749) (lf 11342749833)) (node (lf 16711590057) (lf 1099004218327990436) (lf 10201423896) (lf 16711590057))) (node (node (lf 95118293082253) (lf 56630151028807) (lf 8121131061) (lf 12080144436)) (node (lf 18144022437905) (lf 1728595) (lf 3416479) (lf 15772319828)) (node (lf 12819226791) (lf 1827035) (lf 3457383) (lf 12819226791)) (node (lf 68723570860085) (lf 66528037642343) (lf 126454307012636) (lf 68723570860085))) (node (node (lf 46732801187861) (lf 1646665) (lf 2023543) (lf 116560447045686)) (node (lf 7084274890716363292816) (lf 12544308434414017740820) (lf 3211559) (lf 138553766936676)) (node (lf 33538661720085) (lf 1135026967093543068) (lf 3219847) (lf 33538661720085)) (node (lf 139101174472861) (lf 68726792429613) (lf 125354929586206) (lf 139101174472861))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738356211743) (lf 1135037413930401964) (lf 1376419)) (node (lf 47830433718291) (lf 99135754527527676485877768) (lf 7986798647) (lf 15772074038)) (node (lf 811043) (lf 65427317907527) (lf 3260715) (lf 138553901154406)) (node (lf 11363716799950764670996) (lf 14967038159) (lf 3539325) (lf 11363716799950764670996))) (node (node (lf 13221568645) (lf 4362592317) (lf 1007735) (lf 15436374118)) (node (lf 1253401) (lf 5436448837) (lf 2072827) (lf 13422362691)) (node (lf 56628540203047) (lf 66526426882133) (lf 3211591) (lf 56628540203047)) (node (lf 16711606453) (lf 106993846205060452603936802) (lf 11275534360) (lf 16711606453))) (node (node (lf 40133852209159) (lf 46734143692805) (lf 2023635) (lf 14228455508)) (node (lf 10478020867438799962132) (lf 14966972615) (lf 1126035162746568894) (lf 125357748158536)) (node (lf 1532079) (lf 119311441666201) (lf 3473751) (lf 1532079)) (node (lf 16711491737) (lf 108203214782563847118798918) (lf 86871887822876) (lf 16711491737))) (node (node (lf 7674638256168252850312) (lf 118211393167559) (lf 7852564533) (lf 125356405981236)) (node (lf 106113677910173) (lf 5839151123) (lf 3490067) (lf 126458199326806)) (node (lf 62126769446929) (lf 2072795) (lf 3359091) (lf 62126769446929)) (node (lf 68723570810925) (lf 66527500738633) (lf 138548935098396) (lf 68723570810925)))) (node (node (node (lf 1597573) (lf 12953575611) (lf 16040911055) (lf 12215148598)) (node (lf 30238247673863) (lf 972888033719779464) (lf 16712130775) (lf 12885450816)) (node (lf 1859747) (lf 103367511432038939215151126) (lf 3391797) (lf 16644923512)) (node (lf 34638307581975) (lf 14966972575) (lf 86871082516496) (lf 34638307581975))) (node (node (lf 1105927) (lf 1597507) (lf 1007667) (lf 917539)) (node (lf 10330573015638421454868) (lf 15906513101) (lf 2072701) (lf 14362894422)) (node (lf 127005875314855) (lf 66526426882073) (lf 3195211) (lf 127005875314855)) (node (lf 12282306713) (lf 59930162274341) (lf 10201096216) (lf 12282306713))) (node (node (lf 110510650499207) (lf 125907571875973) (lf 2056371) (lf 1376363)) (node (lf 52231030431767) (lf 1712209) (lf 8121098305) (lf 13422690376)) (node (lf 4094009381) (lf 136903762026697) (lf 3318163) (lf 4094009381)) (node (lf 4094124083) (lf 1108016365720846534) (lf 100066027552796) (lf 4094124083))) (node (node (lf 14161191059) (lf 118210990497927) (lf 16712114389) (lf 12080513076)) (node (lf 12953329823) (lf 14430134419) (lf 3522841) (lf 136353804124246)) (node (lf 106114751733905) (lf 2072789) (lf 3375481) (lf 106114751733905)) (node (lf 106115557187741) (lf 1007723) (lf 98966650126366) (lf 106115557187741)))) (node (node (node (lf 1335443) (lf 12819325111) (lf 1076488969238724782) (lf 1335363)) (node (lf 118207768879239) (lf 12175328519692063703106) (lf 16577781975) (lf 117660629778496)) (node (lf 99517413531813) (lf 9076798002144061571270) (lf 3522869) (lf 16912449648)) (node (lf 11437512780695877238806) (lf 14967038111) (lf 116557896908816) (lf 11437512780695877238806))) (node (node (lf 11208302727) (lf 811075) (lf 111830139851395718072385586) (lf 16912449571)) (node (lf 10805780631) (lf 1941709) (lf 16980484285) (lf 917571)) (node (lf 6715398561535624495238) (lf 66526426767385) (lf 3375445) (lf 6715398561535624495238)) (node (lf 12953493657) (lf 1099008066820260036) (lf 117657945423896) (lf 12953493657))) (node (node (lf 24740957921293) (lf 7822338331541218279556) (lf 8389599349) (lf 16912810108)) (node (lf 18144022470681) (lf 14027432137) (lf 3293443) (lf 125358553464916)) (node (lf 15906349229) (lf 16711884953) (lf 3457381) (lf 15906349229)) (node (lf 9224227824150620029082) (lf 62129454243941) (lf 116558702215196) (lf 9224227824150620029082))) (node (node (lf 29139004497941) (lf 7896134315035445444742) (lf 16980549813) (lf 12214362166)) (node (lf 10805780625) (lf 12544182333624451366932) (lf 3227941) (lf 15772450916)) (node (lf 12550856883) (lf 2072733) (lf 3506553) (lf 12550856883)) (node (lf 139101174472885) (lf 2056427) (lf 109961766567966) (lf 139101174472885)))) (node (node (node (lf 4630585349) (lf 12819226783) (lf 111225344864161882050265136) (lf 14228414548)) (node (lf 118208171532423) (lf 1695939) (lf 13872496543863466164312) (lf 15772155968)) (node (lf 125906229502117) (lf 9076798002144061472918) (lf 3522871) (lf 125906229502117)) (node (lf 12819292311) (lf 1777825) (lf 85772107743256) (lf 12819292311))) (node (node (lf 13356032135) (lf 1859779) (lf 2007251) (lf 12886278208)) (node (lf 50029859676187) (lf 14027448519) (lf 137455464202430) (lf 16912449603)) (node (lf 483375) (lf 14564384969) (lf 3490133) (lf 483375)) (node (lf 16711590041) (lf 9003074083391570215076) (lf 15771828248) (lf 16711590041))) (node (node (lf 918828892453707908) (lf 56630687899719) (lf 8389566565) (lf 13087703092)) (node (lf 35736342749209) (lf 5839167571) (lf 3514795) (lf 14227996756)) (node (lf 16040452263) (lf 1794259) (lf 3539303) (lf 16040452263)) (node (lf 35738221977645) (lf 62129454243913) (lf 10469859356) (lf 35738221977645))) (node (node (lf 117110136283283) (lf 57729259987013) (lf 8121147495) (lf 117659958689846)) (node (lf 1335331) (lf 12544308436063486509076) (lf 3309863) (lf 15435915366)) (node (lf 11363464594523139899412) (lf 1826911) (lf 3277179) (lf 11363464594523139899412)) (node (lf 139100905971885) (lf 139104127590605) (lf 10604118046) (lf 139100905971885))))) (node (node (node (node (lf 1106053) (lf 34638576148511) (lf 1957999) (lf 12080021539)) (node (lf 17044108140551) (lf 99135754527527676485861384) (lf 7986667575) (lf 12214730806)) (node (lf 1351843) (lf 52232641372183) (lf 3309867) (lf 917611)) (node (lf 12685058213) (lf 1827031) (lf 3383707) (lf 12685058213))) (node (node (lf 13221601413) (lf 11806208975238779502624) (lf 974931) (lf 1925155)) (node (lf 18143619768329) (lf 7315496973) (lf 16980598971) (lf 14227767363)) (node (lf 56628540137479) (lf 48934106603545) (lf 3293511) (lf 56628540137479)) (node (lf 12953510057) (lf 15504023779) (lf 98966247473176) (lf 12953510057))) (node (node (lf 13745036271621) (lf 55531042021381) (lf 2023603) (lf 14362673238)) (node (lf 10478020865789331144716) (lf 16040714439) (lf 8389599345) (lf 126457259802696)) (node (lf 1925295) (lf 14564368585) (lf 3490135) (lf 1925295)) (node (lf 1116992775226982552) (lf 108203214782563847118798886) (lf 10469269532) (lf 1116992775226982552))) (node (node (lf 7674638256168252833928) (lf 127007486189767) (lf 7852433461) (lf 126455917625396)) (node (lf 10805829789) (lf 14430150867) (lf 3375385) (lf 14362173526)) (node (lf 106114751783081) (lf 1794205) (lf 3391859) (lf 106114751783081)) (node (lf 68723570810909) (lf 66528037642313) (lf 10603487262) (lf 68723570810909)))) (node (node (node (lf 1204359) (lf 12953575607) (lf 16040911023) (lf 12885426211)) (node (lf 47832447000599) (lf 972891882211819656) (lf 2023655) (lf 13087801408)) (node (lf 1351717) (lf 103367511405016791359471638) (lf 3424565) (lf 16912449643)) (node (lf 11437260579116744491030) (lf 1826975) (lf 11275468816) (lf 11437260579116744491030))) (node (node (lf 2617319431) (lf 565315) (lf 811091) (lf 1335408)) (node (lf 10330573011789929414664) (lf 1679557) (lf 8389615677) (lf 15301640259)) (node (lf 127004935774343) (lf 66526426865737) (lf 3244363) (lf 127004935774343)) (node (lf 16711606441) (lf 107598678076773038304280644) (lf 13087473688) (lf 16711606441))) (node (node (lf 110511187370119) (lf 125908377247941) (lf 1859795) (lf 1925288)) (node (lf 105014166282391) (lf 62127843385361) (lf 3195139) (lf 136352864600136)) (node (lf 7315234829) (lf 136903762026649) (lf 3514795) (lf 7315234829)) (node (lf 4228341787) (lf 1108016365720846502) (lf 105563585773596) (lf 4228341787))) (node (node (lf 14161207443) (lf 127007083520135) (lf 16712114357) (lf 136351522422836)) (node (lf 10805813401) (lf 8043744303020015894674) (lf 3244315) (lf 138552827412566)) (node (lf 3691421747) (lf 1745053) (lf 3408249) (lf 3691421747)) (node (lf 139101174472891) (lf 1941739) (lf 100066161770526) (lf 139101174472891)))) (node (node (node (lf 1597587) (lf 12819325087) (lf 62129856946257) (lf 1597603)) (node (lf 118209782161559) (lf 1695949) (lf 16577781943) (lf 125357211287616)) (node (lf 125905692598437) (lf 8191327264458147414166) (lf 3359031) (lf 138555109113976)) (node (lf 11437512784544503480342) (lf 1827033) (lf 9664593936) (lf 11437512784544503480342))) (node (node (lf 13355786375) (lf 1614019) (lf 2023669) (lf 16912769148)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 1139548161054703804) (lf 1597552)) (node (lf 11342766217) (lf 14564384981) (lf 3391829) (lf 11342766217)) (node (lf 16711688373) (lf 1099008066820260004) (lf 125354526933016) (lf 16711688373))) (node (node (lf 42333143965709) (lf 8412670172895966150788) (lf 8121131109) (lf 100067638165556)) (node (lf 18144022470673) (lf 14027432081) (lf 3326211) (lf 126458065109076)) (node (lf 15906218125) (lf 136903761928345) (lf 3359079) (lf 15906218125)) (node (lf 1548349) (lf 66527500755045) (lf 117658213859356) (lf 1548349))) (node (node (lf 46731190542357) (lf 8486430125394151096454) (lf 16443547861) (lf 13087719478)) (node (lf 12953329817) (lf 12544308436063486623764) (lf 3260709) (lf 15301738596)) (node (lf 12550824083) (lf 16980287693) (lf 3539321) (lf 12550824083)) (node (lf 106115557073053) (lf 1941613) (lf 116558836432926) (lf 106115557073053)))) (node (node (node (lf 4630814725) (lf 7084410014100092207262) (lf 974965) (lf 14362001443)) (node (lf 118209782145159) (lf 1794255) (lf 136905708437720) (lf 12885819456)) (node (lf 125906229436549) (lf 9076798001593970114710) (lf 3277117) (lf 125906229436549)) (node (lf 9076653868811560468630) (lf 122060287901856) (lf 86871619387416) (lf 9076653868811560468630))) (node (node (lf 7305658333200028598407) (lf 1613893) (lf 2007219) (lf 1376323)) (node (lf 10404369013426501148690) (lf 14966989007) (lf 137455464071358) (lf 16913031292)) (node (lf 10994736881380318609442) (lf 16711885015) (lf 3539285) (lf 10994736881380318609442)) (node (lf 12953395353) (lf 1099008066820014244) (lf 10201464856) (lf 12953395353))) (node (node (lf 113810124972175) (lf 56629748359175) (lf 8389566549) (lf 109963242962996)) (node (lf 18143888220177) (lf 6107603027) (lf 3547567) (lf 136353669906516)) (node (lf 16040583343) (lf 1794203) (lf 3285391) (lf 16040583343)) (node (lf 35738221977629) (lf 66527500755017) (lf 15771861020) (lf 35738221977629))) (node (node (lf 86321931657349) (lf 57729259986953) (lf 8121147479) (lf 125356540198966)) (node (lf 303139) (lf 117112149942421) (lf 3162411) (lf 15772467302)) (node (lf 11363716799950764785700) (lf 1576312102422429726) (lf 3416479) (lf 11363716799950764785700)) (node (lf 1564735) (lf 139104127590573) (lf 136350046027806) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 34638307647519) (lf 62129856897103) (lf 12080930868)) (node (lf 30238650343447) (lf 972891882211819716) (lf 2040055) (lf 136351656640566)) (node (lf 1368227) (lf 103367511432038939215151174) (lf 3326251) (lf 1925232)) (node (lf 9002857884217955877012) (lf 14967038111) (lf 83572547584016) (lf 9002857884217955877012))) (node (node (lf 13221666949) (lf 12953575585) (lf 974899) (lf 1335403)) (node (lf 48929945346057) (lf 14027432133) (lf 2056411) (lf 14228676692)) (node (lf 10847144907794593103878) (lf 66526426882121) (lf 3408201) (lf 10847144907794593103878)) (node (lf 12953510041) (lf 1876069) (lf 100065759117336) (lf 12953510041))) (node (node (lf 40133852209157) (lf 125907840344261) (lf 2056419) (lf 15302197348)) (node (lf 10478020867438799912972) (lf 16040845519) (lf 8389599297) (lf 13422649416)) (node (lf 1925307) (lf 16711885013) (lf 3539287) (lf 1925307)) (node (lf 1116998272785121432) (lf 108203214782563847118569510) (lf 11275567132) (lf 1116998272785121432))) (node (node (lf 82814444134824463330082835) (lf 113812943986823) (lf 16980582645) (lf 12080472116)) (node (lf 10805829785) (lf 14295916691) (lf 3408153) (lf 15772336214)) (node (lf 106114751766697) (lf 16980336853) (lf 3506547) (lf 106114751766697)) (node (lf 95509714830349899919622172) (lf 893035) (lf 10940039198) (lf 95509714830349899919622172)))) (node (node (node (lf 1335431) (lf 12953575599) (lf 131407143362735) (lf 12886237248)) (node (lf 47830836371475) (lf 972891882211803272) (lf 2023639) (lf 109964048269376)) (node (lf 55528894341157) (lf 103367511432038939215052822) (lf 3473717) (lf 16913358972)) (node (lf 11437512784544503578662) (lf 14967070935) (lf 98965710602256) (lf 11437512784544503578662))) (node (node (lf 4765048839) (lf 581699) (lf 811059) (lf 16643981347)) (node (lf 10330573015638421454856) (lf 15906480325) (lf 14020088513050675347516) (lf 15436636262)) (node (lf 127005875364007) (lf 48933972287513) (lf 3293515) (lf 127005875364007)) (node (lf 16711606425) (lf 107598678076773038304280612) (lf 109961363914776) (lf 16711606425))) (node (node (lf 110512261111943) (lf 125907840311429) (lf 9224480056518695862450) (lf 1376368)) (node (lf 8191210140627843104910) (lf 14027448521) (lf 3227907) (lf 138551887888456)) (node (lf 12684992677) (lf 16711885001) (lf 3342691) (lf 12684992677)) (node (lf 12819341499) (lf 1108012517094375590) (lf 10469531676) (lf 12819341499))) (node (node (lf 14161240211) (lf 127008023109831) (lf 16980549861) (lf 138550545711156)) (node (lf 106113677893777) (lf 1744981) (lf 3490077) (lf 126459138850916)) (node (lf 12282405043) (lf 2072781) (lf 3449251) (lf 12282405043)) (node (lf 139100906021045) (lf 1958123) (lf 105563719991326) (lf 139100906021045)))) (node (node (node (lf 873787397950718084) (lf 12819292335) (lf 7584194665) (lf 13423108168)) (node (lf 118208171532435) (lf 1679555) (lf 16577650871) (lf 126456722931776)) (node (lf 125906229469349) (lf 9076798002144061571222) (lf 3408183) (lf 125906229469349)) (node (lf 12819292339) (lf 1826977) (lf 136349106503696) (lf 12819292339))) (node (node (lf 11208417415) (lf 1630403) (lf 2056437) (lf 12080971828)) (node (lf 17044376608787) (lf 1695823) (lf 16846282943) (lf 16643981379)) (node (lf 11879653541) (lf 119311441764553) (lf 3424597) (lf 11879653541)) (node (lf 12148088985) (lf 1062975421309026468) (lf 126454038577176) (lf 12148088985))) (node (node (lf 9887797121270329483268) (lf 1630279) (lf 8121131093) (lf 105565196386356)) (node (lf 35736342749213) (lf 14027399313) (lf 3350935) (lf 14227955796)) (node (lf 4228243495) (lf 9150562459341049888920) (lf 3408231) (lf 4228243495)) (node (lf 33539064504349) (lf 57731273498697) (lf 125354795368476) (lf 33539064504349))) (node (node (lf 46732801155093) (lf 8486466157489704943750) (lf 16443547829) (lf 109963377180726)) (node (lf 12953329809) (lf 102762974708232082422267924) (lf 3309861) (lf 136354743648356)) (node (lf 1482805) (lf 16980287645) (lf 3187075) (lf 1482805)) (node (lf 139101174472877) (lf 68727060930661) (lf 117658348077086) (lf 139101174472877)))) (node (node (node (lf 9463472261) (lf 1581121) (lf 958547) (lf 14362632278)) (node (lf 6715326495144419672198) (lf 1794243) (lf 2056315) (lf 136352327729216)) (node (lf 6641602578041397330052) (lf 1777753) (lf 3277119) (lf 6641602578041397330052)) (node (lf 12953510069) (lf 1859683) (lf 10200834072) (lf 12953510069))) (node (node (lf 1122313) (lf 46734412161093) (lf 2056439) (lf 1597608)) (node (lf 102815008792731) (lf 16040730831) (lf 137454927200446) (lf 116561655005256)) (node (lf 1433773) (lf 14564384921) (lf 3359063) (lf 1433773)) (node (lf 16711688361) (lf 1892455) (lf 136349643374616) (lf 16711688361))) (node (node (lf 6493974569610265067656) (lf 98530627489893313900199942) (lf 8389566517) (lf 116560312827956)) (node (lf 35736342732825) (lf 5704933395) (lf 3383707) (lf 138552693194836)) (node (lf 16040452239) (lf 14698569883) (lf 3457393) (lf 16040452239)) (node (lf 68723839311925) (lf 66528037642341) (lf 10469900316) (lf 68723839311925))) (node (node (lf 1237015) (lf 57729259970569) (lf 8121147447) (lf 126456051843126)) (node (lf 319523) (lf 9002984002601856041108) (lf 3195179) (lf 15435956326)) (node (lf 11363716799950764785684) (lf 14967070935) (lf 3441021) (lf 11363716799950764785684)) (node (lf 35738356244535) (lf 130307497500845) (lf 138549069316126) (lf 35738356244535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a12250c3eb0941 0xc2a38bc67f07b2 0x83c0a4471985b6 0x15f42a8420b8416) (w 0xc3c21283088e37 0x119403b817e8613 0xe44189430f82da 0x14fa38fc48f0e3b)) (q (w 0x161428a47218b0a 0x2ac0c884e50a2b 0xef2391c07702da 0x2aa1dbc3b70872) (w 0x12e21dec08d064a 0x1392392c4430892 0x10c418547278e42 0xe041504729884e))) (q (q (w 0x5b40c8472b8712 0xbd2397c0910e5b 0xc5a398c2db0642 0x2441864733891e) (w 0x1cd616d84850642 0xc5618a84430635 0x5fa18dc38304c6 0x107c0ee873780e6)) (q (w 0x70c31d47398862 0x11cc38a473b8d3e 0x3ac2ff473d88da 0x6cc31d473f8d42) (w 0xe841e14741836e 0xd4c1a886cc8e87 0x16fc1a785ae8e8b 0x70c31b47458e8a)))) (q (q (q (w 0x161429947478cda 0x3ac34f453f8a7e 0x15f429047498bfa 0x1d2e0e0873a8a43) (w 0x1cec3a581bd0ca1 0x1d2e29f82f68e77 0x137e26f85630865 0x12722b1c4670939)) (q (w 0x6ec328474d88d6 0x122424e474f836e 0x14362b7850c8ea3 0x197c17283930e65) (w 0xf23a9c6610bd6 0x1454284403d84d6 0xec23abc18f0eab 0x15f429a43b1885a))) (q (q (w 0x1d6e13483ce8eb3 0x89611285210a15 0x168c2d481bf0b7d 0x15bc29b45218e76) (w 0x15be1c383168a6f 0x1d042d181b10b51 0x1d7e3a787468ebb 0x5223b0c4a30969)) (q (w 0x41408981170de6 0x1d8e22b82f88227 0x6023b2c1670291 0x10840bd476782da) (w 0x119c337417b8306 0x136c277418388da 0x195c0de863689b7 0x152c29744ef8e82))))) (q (q (q (q (w 0x14be09e82930a0a 0xbce179841f05f5 0xbee09e84d70a0d 0x15b220fc7570ecd) (w 0x107a283c50b0afa 0xa3220fc16d08fe 0x142a3a0c28b054e 0x1ae400b47578afa)) (q (w 0x70c34346b98c62 0x153428847698356 0x14e23b6c53b0ed7 0x16d23b7c5530ac2) (w 0x5223b8c5bd07be 0x121c2b142138426 0x14ee2a6853a8ee7 0x1a4a3bac0f50cad))) (q (q (w 0x16142aa477781ea 0x161621882f68aab 0xe72282c5050279 0xa823bcc0e7071a) (w 0xa3c14682ad04ca 0x1df626585bc8ef7 0x12f23bfc3730b35 0x17c400b4781886e)) (q (w 0x14342bf45e78bce 0x17c6244874c8a1b 0xee23c1c1c30c89 0x10c40bf47858492) (w 0x12241a5849c8f0f 0x128c25c434b88d6 0xee40a884028f13 0x7ec0a441518766)))) (q (q (q (w 0xfec1d941fb83de 0x1e361fd83b48f17 0x5d60ba84a5089d 0x13520c7c16d031d) (w 0x10b41d644a589ae 0x14d42a882f109ab 0x5cc22744d789b2 0x14642a685448aa3)) (q (w 0x119403c82f48a8b 0x1a54120868e8f1f 0x1e4e234849c8f23 0x1e5633881bf0c71) (w 0x19123cbc485060d 0x1e6e3498799837e 0x1e5a3cec1d50451 0xb6c17a479785b6))) (q (q (w 0xc4421b849c8f3f 0x1272188c4c10976 0x1cba3d0c46b0672 0x12a40a4472f890a) (w 0x1e962a281928f47 0x13aa294c54d0a51 0x90417844eb89ba 0x1ea603a85c88f4f)) (q (w 0xa29bc5370afd 0xeca267c4d1099e 0x10c417a44d188d2 0xfdc365457f8302) (w 0x90433147ab8d86 0x1fc05547ad8cba 0x19f412086768f5f 0x146e26e851a8f63)))))) (q (q (q (q (q (w 0x1d9a3d9c1290291 0x137428947b580ee 0x91412186c289bb 0x144e0df8636848b) (w 0xa4a280c5010279 0x7a40a4452d8a5a 0x157e2b0855e83d3 0x1ede12083e10501)) (q (w 0x139a0bac2eb02e9 0x149a285c50b0afa 0x1dc0c047b98e36 0x1dc3d447bb88ca) (w 0x136429a82f28f53 0x1efe024858c8f7b 0x139a3e0c3fd0769 0x6fc32947c38eb2))) (q (q (w 0x14d417a47c58d42 0x1c8428444d989b2 0xef4393830c8a6b 0x1f1e16d8485011a) (w 0x5b43d2c7a50619 0x12ea3e4c485011a 0xfcc3d147cb841a 0xbd43e180aa8f47)) (q (w 0x1f3e3e182f48f9b 0x1eee07e81010f75 0x12ea3e8c23d05e1 0x109c0c647d38946) (w 0x6560fe818d832a 0x18ea213c0890bd9 0x9441dc47d58372 0x13a43b5817e8faf)))) (q (q (q (w 0x1e9624287a48ed7 0x63a3ecc1c30265 0xd5413947db8406 0x1f76172831686ab) (w 0x12720f4c1f103d1 0x130421b82c306aa 0x7c611b83110976 0x7c40ac81af0fb1)) (q (w 0x9ca0f8c03b020e 0x10dc161849d069e 0xc4618884bb0982 0x8dc083813302b2) (w 0xb6c3e441598076 0x1a4c34886570ce2 0x95c1a384c90b52 0x1b6a1aac49d063e))) (q (q (w 0x1ba41a387c905b6 0xc7c2de866b0d0a 0x1f2416d86de8fb3 0x19bc34486ed068e) (w 0xc7c3ec83550b82 0x48421b84a3093a 0x1324342435584ae 0x1f663aa817e8f93)) (q (w 0x1f7e37484c90d25 0x51c39582d30ef5 0xd3c1c0838d043a 0x12e416182730976) (w 0x4a40df813506aa 0xf2424481590372 0x12e2094c03b046e 0xcf424e4159870a))))) (q (q (q (q (w 0xe1425c843706ab 0x4a61e484890252 0x122409481990621 0x7c41e4803b046e) (w 0xed2094c3c90912 0x1f1a0f8c3b9055e 0x10b41e14311864a 0x2ec29743c9861a)) (q (w 0xdfc18940b98172 0xe1425e40bb85d2 0xbd2297c497041a 0x1dee38c872b8a7e) (w 0x7a60f9870f03d1 0x7ae0f581f50291 0xbda0fac38d0979 0x1a543c887c788c2))) (q (q (w 0x1f8e1d283cc8fc3 0xc84398853f0619 0x1f9616d848104b6 0xeb229bc537095d) (w 0x15842ac47e78ede 0x1fa61c3839c8ab3 0xbe23f5c3830739 0x15842a947ed8eda)) (q (w 0x48412b83ce8aa7 0x1f7619a87dc8ac3 0x1fbe374825b0d95 0x16a3f8c035079d) (w 0x1294001405b856a 0x31c02980b8856b 0xc52029c0d50186 0x2442fd40b9870a)))) (q (q (q (w 0x85c10944a58d0a 0x85e1c287328427 0x5223f9c3290d99 0x1dea0f6c1f703da) (w 0x7f425e477b85b6 0x1fd6215849f0322 0x1fde26384cb0e25 0x1fe62ff80910d11)) (q (w 0x1e8c0a482150979 0x12fc21f84c08ff7 0x9de11b8276897f 0x9d2209c3ef0825) (w 0x8dc1394275846e 0xbb611c82ec84e7 0x94a12ac23504a9 0xcec18d4253846a))) (q (q (w 0x4ce08381328637 0x100a200c3ed0801 0x41408f440387da 0x130624587a0823f) (w 0x97a093c0ff024d 0x8bc130425f845e 0xe8e1f483a284c3 0x1d9a088c0fd0221)) (q (w 0x11943da476788b2 0x1e36237878c8f43 0x1f023c2c4750f09 0x11d43eb47b588de) (w 0x107e22c841e8f83 0xa211c4230fe9 0x133400144d389a6 0x19e27180668007))))))) (q (q (q (q (q (q (w 0x4f2266c4fd0279 0x140c09e44e389fe 0x13f62958292827b 0xe8a149c5310525) (w 0x159421943a38a9e 0x10ce2b3843289ff 0x13fa250c57b0941 0x153427444ff8afa)) (q (w 0x19e2a6806689d3 0xa266c5770999 0x15e427140038af2 0x13f62bc84fc89c7) (w 0x13d2279c56909e5 0x157409e44f58aba 0x140e2a58524827b 0x5a269c54b09a5))) (q (q (w 0x8e400b429b8536 0x8d611a80168473 0x5a292c611002d 0x8dc00b422b8456) (w 0x8ee11d8016846f 0x5a14bc297002d 0x18fc00b429f853e 0x14c635380168a57)) (q (w 0x5a2a5c68d002d 0x1ad400b454d8d7a 0x157635580168a9f 0x5a2b2c675002d) (w 0x16b400b45678d5e 0x5e32d80168ad3 0xa8200ac0150541 0x2c15045778c2a)))) (q (q (q (w 0x4600882a08017 0x1492150c6290aed 0x184c11540fb81f6 0x8ee085823a8457) (w 0x14aa1d1c1030745 0x186c29845258c06 0x14c6307854a8a57 0x153a2a5c6350a99)) (q (w 0x187c2ae454d8c5a 0x157630585648a9f 0x15a22b2c6230acd 0x181c00b45678b42) (w 0x7740ef85e2802f 0x4400a86b88ad3 0x6422bbc70b0016 0xf3a2bcc2030122))) (q (q (w 0x15f6095857b892a 0x5fa2d6c51b0321 0xc9c35f46118a0e 0x57410e46138646) (w 0x18562518789097a 0x19ac342816d0af1 0x19ac1ef86628c53 0x19f41ef86848c7f)) (q (w 0xf7c1f286c28cb7 0x1be41ef87128ceb 0x11f419187188d1b 0xf541ef86fe8d4f) (w 0x17cc10186768d57 0x115422c86628d5f 0x5b43ec872e8d6b 0x4ac1e646bd8406))))) (q (q (q (q (w 0x1f5e03a82f28d87 0x5fa3fac7c305e5 0x1ff63ab87590b0a 0x133a3ffc4a30979) (w 0x3443d748018102 0x200e24787fe8f5f 0x1002402c3f50ec1 0x8442fe44018566)) (q (w 0x10c42128190900f 0x13943ac851505ea 0x202604380ab09ce 0x200a405c4310321) (w 0x17321c9c3930422 0x1c7a070c59101c2 0x54298459184c6 0x2002406c00b0022))) (q (q (w 0x38c2c548018116 0x21c0c8480f81de 0x204e1fb83ac9023 0x8b411986ad0d76) (w 0x82409e851e902b 0x8b417842098392 0x9a4189451f8462 0x8643ff48178926)) (q (w 0x206e27585749033 0xeb240ec49b015e 0x9a41e5481f8742 0xa601482349043) (w 0x7a60f9863503d1 0xc52014c1050051 0x1a6c406482380fe 0xf9c1f483ac901b)))) (q (q (q (w 0xf9e0438192875b 0x8da412c2b30ec1 0x442a74827802a 0x20a637380150016) (w 0x205e19b82e5102d 0x2a22adc51b0ab5 0xfcc25c482b89d2 0x9ac413482d87de)) (q (w 0x442a6482784c6 0x61a417c707002a 0x954145483182e2 0x56c09948338e82) (w 0xa1a0adc3cf0796 0x104a011c28d0046 0x200c3c4883582ba 0x9ac04e8314906f))) (q (q (w 0x9ae1758238813b 0x127212ac2550511 0x21c2fb4839890e 0x147e28f86a49077) (w 0x64a12fc02f04bd 0x14042698801024a 0x7c03045018a0a 0x120c280401f80c6)) (q (w 0x141622b877a8a03 0x121c1e581290799 0x20f616282748253 0xe7241fc06d05d9) (w 0xe2e1c58841859e 0x9da421c4c90c9d 0x131432742c38586 0x211e24887d2908b)))))) (q (q (q (q (q (w 0x1fc2424c429095d 0xf7c32747f18066 0x8e2426c6471097 0x9641e1484f809a) (w 0x109417a4259880e 0x214e04886a690a3 0x192442ac3d90c9d 0x21661f2864e90af)) (q (w 0xed23d3c4610f4d 0xe94268485b874a 0x1f5e12087d690bb 0x204e1d0845b1025) (w 0x1ffa279c4f30a59 0x1314329452d890e 0x1c842aa83c890bf 0x1f9e3f382f68793))) (q (q (w 0xbca3ebc32f0fad 0x23418648618482 0x219628a856a90c7 0x1964433c1b90c79) (w 0x1fd63fa80aa90d3 0x218a435c0730155 0x1214118822f064a 0x21be3b6817e90db)) (q (w 0x18f2438c0790f1e 0x34c4044873837a 0x102c13283ca9013 0x124c4104875891a) (w 0x21de26586b29043 0x8aa43cc389097d 0x1d8a115c0150016 0x1e40ee817f0eda)))) (q (q (q (w 0x115c116823102da 0xa2612582888ec7 0x115c35d836b0d49 0xe0c420487b88a6) (w 0x21fe03c817e90fb 0x12fa440c24905fd 0x7dc25a4883871a 0x22161fe846f0946)) (q (w 0x7d22d6c5ad0a8d 0x221e24384a30436 0x1e22444c2d10739 0xcf42b7488b858a) (w 0x22360b688108adf 0x5fa447c51b0e5d 0x8c423280790fda 0xe418b47ed845a))) (q (q (w 0xcbc2d548918626 0xd5624583549127 0x127244ac1df061d 0x4244bc4670916) (w 0xc6418a82bd05d2 0x122c1a0828d0e82 0xee2019c033006e 0x1fc4419431984a6)) (q (w 0x127421c846b08d2 0xd06244800504da 0x8c4232807705ed 0x1ee440a4741845a) (w 0x8bc35683e10502 0x1d044344281845a 0x1ab643685410eb2 0x12f2057c049015d))))) (q (q (q (q (w 0x121c3a0c4b9106a 0xeca3f8c38b0f73 0x117c0bf48158492 0x11d4440489982da) (w 0x1d43a5886c9103 0x2242436c22d0462 0x1aca44dc43f0892 0x5b40bf489d87ca)) (q (w 0x228626286b2913f 0x173c3ac836d0a3d 0x218c22b886d0a82 0xcec1a286a90d4a) (w 0x19cc23f8231045e 0xdac35d486d863e 0x227644e849a9147 0x229635187590ada))) (q (q (w 0x218c390856b1139 0x229428f83350d52 0xc7c23f8231045e 0x147e43686a30ce6) (w 0x147a436c8a10d75 0x21dc345451f90f6 0x147e28f85ab10e6 0x126a439c1b10d15)) (q (w 0x44115487788fe 0xc8c24d422b8d62 0x132c43946b188ae 0xee2439c6b30c7a) (w 0x131435d487b874a 0x44427a84a0913b 0x6148800107be 0x8c4148c86f05ed)))) (q (q (q (w 0xdcc44e44a1845a 0x424d44f58d66 0x137426f856d0ece 0x1d640f281d703c2) (w 0xbdc250853d0a66 0x8cc116823100f2 0x622c816d08fe 0x1acc00084f50b9d)) (q (w 0x21cc32c86730d4a 0xaf415f84be8003 0x1acc26288a283af 0x1a2a000c0010943) (w 0x3b407a85cf0ec6 0x1d8e0f287ec89eb 0xdc435d886f8b9e 0x1fac115489d86de))) (q (q (w 0x13d444e886d06c6 0xc8c19886a90b56 0x13d60b684a10d4a 0x8ac19682cf0d45) (w 0xaa41b583630d4a 0xb3c1b2822a8fd7 0xcb43b186a30b9e 0x1d8e3f586bb0552)) (q (w 0x13d43b184a10d49 0x21cc32c800102da 0x1a92000c6730a3e 0x19cc0b68369113a) (w 0x128600086b710d2 0x8aa27ac36510dd 0x20e228fc3810712 0x77c35d476388d6)))))))) (q (q (q (q (q (q (q (w 0x13741aa817f08ce 0xbe4188853d0d52 0x1d8c352846500ee 0x16ac31e81bf0d16) (w 0x1adc1168231045e 0x19640b680d10002 0x1fb4352422f8ce6 0x1a2c2e7876303ba)) (q (w 0x1adc11781c101da 0x19cc32c816d0002 0x128428f839d10ce 0x13d2117c0010d6e) (w 0x196435286bb02da 0x12740dc846b08ce 0x18f400086b70ce6 0x1a9444982808463))) (q (q (w 0x11ac23384690386 0x1a8c140c49d08a2 0x8c411582cf0d66 0x8bc16580010d6e) (w 0x435b84870c7a 0x1acc24382808457 0xb2c00086b70c7a 0x8bc11582d30d46)) (q (w 0xcf435686a88457 0x1a941a985ab0ce6 0x1adc115831f068e 0x77c0be40018002) (w 0x56c01983ce8457 0x2b2019c2690916 0x4341db422f8f86 0xa0613a83128463)))) (q (q (q (w 0x14ba165c2e9062d 0xc8436f42f98946 0x1b7a250c6cf0dda 0x1c5227ac6910992) (w 0x147e388869f0992 0x16ae338808d0a41 0x64a2e7c0770779 0x54295463d8e52)) (q (w 0x14ae36c80110016 0xc5418b827104d5 0x5943b2426b8926 0xb1401a82768cb3) (w 0xf2a13bc287051e 0x12542a84673891a 0xf4624683d08aa3 0x15f2351c3470e99))) (q (q (w 0xf6c12c46a5874a 0x108420e819084b3 0x4400a8566883b 0x42356c5bb0016) (w 0x1bfa359c2cf05a6 0x211a1eec3dd07ca 0x116424d46bb8426 0x177c1bb86da8e53)) (q (w 0x20ba1bbc07300ee 0x21aa3a6c7070016 0xcfc18a476581a6 0xb2420947eb812a) (w 0x6e4300415f82be 0x3f4080822a8fdb 0x20be0e186008457 0x126a115c45f0455))))) (q (q (q (q (w 0x1faa423c0ab1036 0x206c05847eb870a 0x219e262862a9037 0x1ffa3f1c12f0fc5) (w 0x3ea434c48f070a 0x3ee0058011002a 0x1862436c4cb0c55 0x6c4300486f86d6)) (q (w 0x18ba436c86d0c1a 0x64a3f6c86d0fda 0x46c3da486d811a 0x224e24687d290e7) (w 0x13fa44ec2af04a5 0x40c080845d05b6 0x40407f886c8207 0x228624684bc89ff))) (q (q (w 0x1802451c0dd0161 0x77c30688a5837a 0x5f2453c7ed0c0a 0x3f43f6860508be) (w 0x229e45381010eae 0x22a61e682c504e5 0x69430048ab8afa 0x1cc1b685c4915b)) (q (w 0x404453859f0302 0x1fb4302845f01fa 0xf3a0c0c7570c32 0x5f2453c12d04da) (w 0x6b430044ad895a 0x131c458c62f115f 0x1822456c8ad0c1a 0x40407f88ad10da)))) (q (q (q (w 0x1d8a0c0c1810a2e 0x1834263862f0692 0x22940c0859f0c32 0xeca0c0c1810b3e) (w 0x1e0441c42ab8556 0x7f41c684870693 0x18343ed818f0bca 0x181407f81c106a6)) (q (w 0x219c31745e58fda 0x12b408145e58bca 0x4042f285170eae 0x1fb4302845f01fa) (w 0x69c30641038302 0x12b60818609098e 0x182425681af0c5d 0x1d5427f41038206))) (q (q (w 0x1fb430280fd0f42 0x13fe1a7849c895b 0xbd22f2c8af0c11 0x1eec30cc5110a76) (w 0x40c2cf8077064a 0x181422f818105b6 0x88c0c741038fda 0x6f40d5860d0c12)) (q (w 0x6063f6860501fe 0x1fb4302846505e9 0x1e41b985c48eab 0xc8c08186330eaa) (w 0x18bc16d87ed0c0a 0x167c0c086008eab 0x3f408087bb02fa 0x13743f6860508ca)))))) (q (q (q (q (q (w 0x4063aa853d0a36 0x404256882f0b3d 0x18cc43781010bca 0x12543f141018206) (w 0x11f445886088207 0x1822080c101090a 0x1fc0cd81fd031a 0xcf41c28217097a)) (q (w 0x40430e848b01fe 0x142428a843b086e 0x18cc3f686050456 0xd5430e417d88ce) (w 0x18320bec17d0202 0x5f6300817d037e 0xdbc15f862501f5 0x3d425c839d06c6))) (q (q (w 0x183424784a3070a 0x18bc080861d0996 0x187419f862b02fa 0x14bc30640fb8202) (w 0x18bc080861d0996 0x107c304862b02fa 0x3fc1c287ff03fa 0x167c1b985c500e6)) (q (w 0x18140be862f01f6 0x187424780fd0fda 0x219c31984a30202 0xe8a07dc17d0c5e) (w 0x11f435840fd8466 0x406245856e81ff 0x15e20bec4870979 0x12144314181890a)))) (q (q (q (w 0x8ce23287fc8457 0x20da1d1c46109ad 0x11f4282441f891e 0xf2624083c8895b) (w 0x12b226bc4850c79 0x13c35c44ad8646 0xe2425c404f8ca2 0x141621b84350816)) (q (w 0x15be22c86110e51 0xbd40bdc76d02f5 0x17322bcc4b503aa 0x1c8426b459f86e6) (w 0x20c18644d78a2a 0x120412d832905c6 0x171624888188107 0x179605587270e31))) (q (q (w 0xf0a300c08d0fc9 0x18261d0860584b6 0x113a306c4a31141 0xc32308c4a30922) (w 0x1b2a30ec48104b6 0x189633a86f507c6 0x18ae23e847f0cf5 0x1baa261c40d0985)) (q (w 0x18be3158687090a 0xc52319c21103e9 0xc5231ec0370076 0x2ea01ac031006a) (w 0x95205dc49304d2 0x14a025c0050096 0x3ec001405381f6 0x95607d82b48007))))) (q (q (q (q (w 0x134a15ac0fb099d 0x3ec17d44cf81f6 0x133607d84cc85f7 0x4f2269c0fb09c5) (w 0x3ec104413d81f6 0x138e07d88008413 0x49a07dc0fb0a01 0x1b0a280c4cf09f6)) (q (w 0x121c3c44675874a 0x1792361c6890d63 0xa4a2f2c485011a 0x87c3ae425584aa) (w 0x125c04c83168527 0x3742e1409985d6 0xcbc320431781b2 0xcbc36e47278c86))) (q (q (w 0x1cc2e947558666 0x41c3d9478180ee 0x18f401a803c8f67 0xc9438c403d8126) (w 0x4b413883ce8127 0x77443f412d8926 0x131435047bb88ca 0xcb436847db8996)) (q (w 0x952309c6130d82 0x2340c84255847e 0x15fa3f1c16d090a 0x15d42b684dd0eb2) (w 0x19d624a86748aff 0xfc41f684751029 0xfcc23984b48fdb 0x36405847fd87da)))) (q (q (q (w 0x19a40f984b49003 0xfcc22984590e1e 0x1dc056481587da 0x20be3ac82f09033) (w 0x1d92217c42f0c09 0x1cc2ee483789d2 0x7a43fe45dd8ade 0x20520f4c1450e1e)) (q (w 0x23426b47fd88a2 0x1bcc08983b4902b 0xfc41f68147028a 0x234405822a8227) (w 0x15ac39085750a36 0xcf41a78272828b 0x5e60bc82f2828f 0x44e37984770225))) (q (q (w 0xfbc1f9848f02b1 0x1a6c265870682b3 0x1b643f686f29017 0x127222ac45708aa) (w 0xfbc2438789072a 0x6fc326486388ce 0x218e431870e90cf 0x218c43384c90d35)) (q (w 0x7e42ee48638e0e 0x1776431870b03aa 0xfbc1f984910f95 0x219e0fe87e28f97) (w 0x21b603b82410465 0x18bc03b808d0ef5 0xcc433486830dce 0x7a43e581590ffa))))))) (q (q (q (q (q (q (w 0x132c1b5869b0db2 0x16ec431870b0e1e 0x208437e41598e0e 0x1c2c1f883ef07b2) (w 0x13140ac43ef90c6 0x56638388630e16 0x1a0c334816d0bb9 0x12443b081e90662)) (q (w 0x1a6c36c843508f2 0xfb4265836b105a 0x1c1c2dd88630e16 0x566387815906f6) (w 0x1b9c19882db0af1 0x115436c810d00ee 0x1fb41da866907de 0x1bcc08986c908de))) (q (q (w 0x1c3c0ac83df07ca 0x1c2c1f883ed07e6 0x193438385bb10c6 0x49c26984f88227) (w 0x1c1c262811282b3 0x19340de88630e16 0x44e431870b1016 0x17120f4c2410761)) (q (w 0xdcc3fb43b1871a 0x12343c443ed8bbe 0xfb626583ec87df 0x1fdc34283b10bf5) (w 0x115c17a43f18996 0x1d641f9c2db0646 0x11e63ac879e88ab 0x134e1b283711019)))) (q (q (q (w 0x194a2ddc2110c19 0x171c1b985c5908a 0x15b43ac83f300ea 0x12340ad45dd81fe) (w 0x193603a83ec8c1b 0x1472334c11d0a49 0x169209ec1e7027a 0x4c41e741e78526)) (q (w 0xfac1f484de8527 0x19f41d885f887d3 0x137e248819c87d7 0x174228ec3730bad) (w 0x12cc1dd45d786e6 0xdcc2ed44b388de 0x124410687fe8bb7 0x1a0e33e86950bf3))) (q (q (w 0x12f22ecc3730bb1 0x19a34dc491041a 0x47a033c0b7011e 0x102c3a6408f87fa) (w 0x1b262468789016f 0x522105c1130415 0x44c0a841498226 0x7ae08981ea82a3)) (q (w 0x7b2109c1130425 0x44c0fd41ed8226 0x1b6608987fa83f7 0x42005c1130015) (w 0x44c00a40118226 0x1b9e0898826802b 0x1aea019c1130065 0x44c32c46bb8226))))) (q (q (q (q (w 0x1ace08986b28cb3 0x1992089c1130f65 0x16ee2f586570b76 0x5a379c3a502a1) (w 0x16ec33746fd8016 0x2c00a855c8b77 0x1c2e00a854a8e0f 0x2c00a80110ac9)) (q (w 0x15961b1836f0d92 0x12e22eec5dd0b45 0x38c2c4470f888e 0x1a82070c0e101d2) (w 0x1a72071c4c50362 0x38e2ee80e30362 0x3fa074c4c50b79 0x162617a87590ada))) (q (q (w 0x19aa074c0e90b81 0x1dc3d9c66f098a 0x15b43ac82f50f97 0x115c16d80e901fe) (w 0x1712071c0e30646 0x1a72071c0e3037a 0x38e07186a1098a 0x1bf229fc53f0c39)) (q (w 0x3a237ec0150022 0x10414147cb8f96 0xa0e10584bc8083 0x152a3f6c4c50cdd) (w 0x4c004800f098a 0x1ff644785748ff7 0x79a405c3730f51 0x202a0f3c77f00f2)))) (q (q (q (w 0xb6c2c481e70362 0x1774071832308ae 0x2c00a852483cf 0x1dfe1b985c68bbb) (w 0x6cc31b882180f2 0x3fc2b6875905ea 0x6f4191845705b6 0x16220f3c1e701c6)) (q (w 0x16a41b985cd00ea 0x79c191845705b6 0x86c0a4458981c6 0x11140b88614904f) (w 0xbd403c859e888b 0x13bc07f856d0eb2 0xb6c07181e70b12 0x169a071c32308ae))) (q (q (w 0x3f20f3c65500ee 0x4438540fd85f6 0x1fdc07142fb8016 0x102c1b786ac8b13) (w 0x38a2cfc48d0f12 0x193417a46158efa 0x185407f856d0eb2 0x38c191845705b6)) (q (w 0x1ab61fd86ac8c2b 0x38c26581b70c9d 0x1dc33546158c2a 0x1e42d2470b8b7a) (w 0x16d2416c7a90b36 0x20b2422c66300ee 0x86c261486386e6 0x101425f44c3891a)))))) (q (q (q (q (q (w 0x2296265866a90df 0x193a30ac0e30c2a 0xdcc2ef48ad8996 0x22c603c84cb115f) (w 0x1d6417a85890c2a 0x115c07180ff0ada 0x193a071c2db0646 0x131c27740ff8356)) (q (w 0x11dc08b887a8b13 0x22ce04487648c2b 0x11f404480d3108d 0x18e41d885e8916b) (w 0x6f434748b78ca6 0x22ee0d286569173 0x1f4a45ec2c50971 0x17b23e9c48d081a))) (q (q (w 0x196411448bf871a 0xbea05fc1eb017e 0x7ae2cc82d105aa 0x1c1a16ac0110bb9) (w 0x55c09345998022 0x1c1e0e981488bbb 0x44212ac24304a9 0x79429b48c18296)) (q (w 0x22a41e745378f1e 0x178403a85be9153 0x57e0af80ce9187 0x15da462c1150f69) (w 0x8bc17b48c786ca 0xbdc3e183bc9193 0x37c3e647c385b6 0x16fc2f088c31197)))) (q (q (q (w 0xb6c29f87a6919b 0x11e623c85168a7f 0x1f0a3d3c4610fcd 0x22723e1c07501be) (w 0x1f9e1dc83b5004e 0x102620481230789 0x22761b283710029 0x8ba467c46105e1)) (q (w 0x107200cc2f70032 0x1402117c4e50a2a 0x94c0a8402d805a 0x234e25181f491a3) (w 0x235607181a10d0d 0x235246bc4c90b79 0x118446648d58372 0x23662df808d05b6))) (q (q (w 0x231a1f7c40b07dd 0xe242bb48c786e2 0x12ac28f48db8702 0x1ffa46ec0e30362) (w 0x8f40fe83b90882 0x230c46687f5083a 0x14542df85e101be 0x1bdc1bd84e5022e)) (q (w 0x236406f85e5077a 0x1c541b985e11186 0xc9404688dd0e7a 0x1d7c0d885bf0d3e) (w 0x6e407188d505b6 0x1fd60df8656877b 0x6fc32b84c90cd5 0x38c1de866d0cde))))) (q (q (q (q (w 0x1f0c1b985c891ab 0x1564217819091b3 0x18742a385430a36 0x23642d2442f890a) (w 0xc840d6875f0caa 0x198c230865d0f5a 0x20e22a1c0e30cda 0x119c2a18559869e)) (q (w 0x19b43fa80e30cda 0x1014217454381c6 0x121c296878903fa 0x197418f8395085f) (w 0x1bf2296c08d069e 0x102c3d6c36306de 0x1fd633283a50252 0x20e43af85a50a5a))) (q (q (w 0x119c0d6865505b6 0x23542a180e30cda 0x10c05643bd877a 0x3fe07f870a8a5b) (w 0x150e288853b0f3d 0x1db43dd475f861e 0x2366090819291ab 0x13c4088801d0031)) (q (w 0x55c1044019899a 0x38c0d585be91bb 0x2386071851e91bf 0x1f32148c4650521) (w 0x87c29048e381b6 0x57e246815e91cb 0x239e07188e511c1 0x1f32474c1a50d0d)))) (q (q (q (w 0x57c31948eb81a2 0x75c2bb84a706ba 0x12fc075839d0552 0x33a0afc211071a) (w 0x231c20882c9017e 0xe3425f80eb0c62 0xc3c47440bf8422 0x1e3c0f2853d09ba)) (q (w 0xef416d80bf0bc2 0x38c47388e10e2a 0x14f4064888e817f 0xb6c17a877b0f9a) (w 0x33e044807708ca 0xc040d286870c5e 0x238407180bf0bfa 0x1da205fc3bd11ce))) (q (q (w 0x6f4470435d8d7a 0x38c05f83250b7e 0x18123b4c1ad017f 0x11943af46058aae) (w 0x36c055475f80ee 0x223e0d686708f1f 0x1f32470c08d0f99 0x136428b48e78112)) (q (w 0x884476c7e311d3 0x1f3403b846505b6 0x119416d88ef8ebe 0x2fa478c08d00ee) (w 0x38c29088d70386 0x1cd42a2818091e7 0x23de0e185c091eb 0x1f22479c0bf11e6))))))))) (q (q (q (q (q (q (q (q (w 0x1f261de81df0ebe 0x1c840c985610455 0x14cc1cf851b11f3 0x1f843d386970a7a) (w 0xb6c13c82410a7e 0x2340b6848500ee 0xe343f8453f874e 0x17ba3f0c34f01ca)) (q (w 0x173424287e1019e 0x141426947e183ca 0xc3c0f285cd0fc2 0xd3c41c84370a86) (w 0xfdc243853f0d1e 0x1a7403b80bf08ca 0x1da447987c90ce2 0x55c00c44d3877a))) (q (q (w 0x78c3d087e30326 0x1d7c2a1847903b2 0x12140b6808d09a6 0xb6c3b487c90ce2) (w 0xef4479807708ca 0x36c10187228033 0x1a2404688ee81b7 0x1dc00c86a1035a)) (q (w 0xef423282db11e6 0x78c46e4019817e 0x141624488a889a7 0x64c0ab814b0411) (w 0x2fc0df80188a7f 0x1da615f87b88033 0x70c290832511ad 0x6405f832501c6)))) (q (q (q (w 0x2fc00c832511ee 0xb6c47481908033 0x1c6205fc16d08ca 0xdcc2f045ad8b5a) (w 0xef43dcc0790e33 0x15da3e4c0e30032 0x1eea3f0c36306de 0xdcc2f086198c32)) (q (w 0x1f2446f868702da 0x641de846505b6 0xd8c2bb47c981c6 0x1b343a2836f0716) (w 0x38c3e485208fe3 0x88e11181908f93 0x2fa46fc3730031 0x1fc205fc4850406))) (q (q (w 0xa423f8c5bf01ce 0x1e430c4291847a 0x186623283730bc2 0x62477c3fd0ec1) (w 0x22446648f38762 0xb6c46f88f30bfa 0x1f2405180e308ca 0x237e0718687077a)) (q (w 0xc3a466c2db1199 0x16b4110854709ba 0x121403b85e50126 0x173a110c08d02da) (w 0x5b406f87bb0a16 0x5b416d86188b5b 0x38c00c88df0b9f 0x69434f45e5877a))))) (q (q (q (q (w 0x1e7246fc0e30bca 0x1f8c187816b03fa 0x37428d84dd0b2e 0x1f3417a85e10a7a) (w 0x119416d80eb06e6 0x17f23cec08d00ee 0x4f23cec79d019e 0x18bc3ce413d8296)) (q (w 0xc0446f814b8d0e 0x1a7c1de87c90032 0x169a3cec0e30bca 0x20bc28b47c98386) (w 0x237e23287e4905f 0x233a3e4c1ad0f91 0x10543a148cf8eb2 0x233c29385570f6e))) (q (q (w 0x105612083a10f4e 0x102c1b1836f0b31 0x1d0e25586c30cfe 0x1a123d3c37b035a) (w 0x22446f47b7835a 0x8cc30248f380ee 0xed40ee823d073e 0xff408a85cb076e)) (q (w 0x101444386d906e6 0x182c36185ed090e 0x105447983eb035a 0x1e9c240825b0f6e) (w 0x119c25582db06f6 0x643ce87c900ee 0x2243c74233877a 0x6b445f8742873f)))) (q (q (q (w 0xb6c04488e287d7 0x172e03b8465082b 0x120412d872b060d 0x1dc11985cb07d6) (w 0xef423282db0f92 0x19da119c0190f3a 0xc1e23381ad0ab2 0x8ce00c879d0466)) (q (w 0x12741ca83630b3d 0x119c24381c30b6e 0xdec20287888b3f 0x15042ab87970c12) (w 0x121416d8241119e 0x218a2f6c25b090e 0x1272302c1770386 0x77414846098e8a))) (q (q (w 0xff408a859b076e 0x221c1c686d906e6 0x70c2ce85a10b6a 0x96c2f6860511ea) (w 0xb6c2cf84870c12 0x640b6846701c6 0xa461de82330f3a 0x1ffc2cdc1fd11d9)) (q (w 0x1dc110837b090e 0x119416d82330522 0x663ce8019077a 0x1dea110c4990a41) (w 0x8ce242807708ca 0x8cc1bd859b0979 0x119416d84a3090e 0x14129429180ee)))))) (q (q (q (q (q (w 0x48443d878d0a0a 0xef63d08193021a 0x82a2cdc1c10b45 0x17b625e859d910a) (w 0x1ffa302c40d0975 0x128c25d86c3858e 0x8ce04682328e57 0xdbc3a1c36305a9)) (q (w 0x8b611682548f1b 0xa4212ac3590b31 0x6a431c4291811a 0x23bc36c45998522) (w 0x86e3ff821b03f6 0x6fc0e085990b45 0x16660da81bf0c6e 0x1d643d083a905ed))) (q (q (w 0x1b66447863a8753 0x1b623c7c7d50cad 0x1664110878f0522 0xa461a786768443) (w 0xbbc23c85430779 0x11941d284670602 0xef6242816d00ee 0x47a2ccc0eb0bd1)) (q (w 0x1e74328411f829e 0xee236cc22101c6 0x23e23783b3011e 0x1e3e125811d0771) (w 0x19423cbc037079d 0x1f4443d479d8362 0x4de2378229026e 0x7b41ac86ad0ec1)))) (q (q (q (w 0x1ffc449872b081a 0x16d423788850416 0x16dc24685bd07be 0x16de29086d90b42) (w 0x23a356c1bd0c91 0x4400a800b046a 0x16743ff872b06b2 0x12343b082b30c06)) (q (w 0x23e426846f074a 0x180c2ce87d303d9 0xf32047c08f109a 0x6f404747a7881a) (w 0x1b642db86ad02ee 0x13bc2d145b78a42 0x6f42d244ef8b6e 0x13be27785b70eba))) (q (q (w 0x21ea2dbc1b10cd5 0x192a08cc24b0232 0x13be27785b9037a 0x1ab62de81bd0c9d) (w 0x13bc29080e307b2 0x1b663f885fc89df 0x14e063805500a5 0xc0432881a50295)) (q (w 0x19b202ac22109de 0x88402a80c78f3a 0x7dc10587d280ab 0x16743ff414b83da) (w 0x23c32441f7891a 0x1d760d8864e811f 0x69434282330b6d 0x3c409b42338c9e))))) (q (q (q (q (w 0x1ea442286650b3a 0xc3a09bc0a300ee 0x12b22dbc7a11182 0x1a9c2a08759026e) (w 0xf7c22b82db011a 0x38c11983d9011e 0x1cac1598254826f 0x11bc2ce8761097a)) (q (w 0x1c5c32d84a3091a 0x23c09b8255834a 0x4de071823307b2 0xd8c39582b305a9) (w 0x19242ce848d0ec2 0xf640d884730c8e 0x8cc09b80e307be 0x113c1ad82ec826f))) (q (q (w 0x128c246846f06b7 0x42408586230c42 0xf641ef81370026 0x38c18082ef0466) (w 0x8ce27885b6826f 0x712256c1a50c15 0x4dc1bd80a30bf2 0x13c611084ef00aa)) (q (w 0x123425c840b0ac9 0x4dc1bd86ab0946 0x38c1ef83d509de 0x14fc3f143d580aa) (w 0x150c23c875f0f42 0x5b4046845708fa 0x1bec0fb86f08a7f 0x150e29f85ba83ef)))) (q (q (q (w 0x18fc332859d1141 0x7dc2a184a3019e 0xdec071847d0956 0x33c29f41f789de) (w 0xf64382866b019f 0x38c23e880b03ee 0xf542778055026e 0x13c402a80e304aa)) (q (w 0x1dc067860a83ef 0x7dc31386070bf2 0x15409b837b08fa 0x6c442540cf89de) (w 0x228432441f781c6 0x191c25183d90b3a 0x38c0fb81b10c9e 0x6c430141f786f6))) (q (q (w 0x15409b80cf03ee 0x14ec1f940cf89de 0x19aa09bc30f0a22 0x52c0fbc66507b2) (w 0x7e43d480e3026e 0x23a12ac1d503e6 0x52c38b408f90aa 0x38c12a808f034a)) (q (w 0x13bc02a80cf03e6 0x181c09b84ac811f 0x7cc3d4808f0c06 0x13bc06781d503f2) (w 0xf64377405580aa 0xdbc406408f8dea 0x44c3d340cf86c6 0x1e2a09bc48d0292))))))) (q (q (q (q (q (q (w 0x21d4067414b848e 0x1a543478697074a 0x1a741ef83e507b2 0x88402a869f01c6) (w 0x33e233855880ab 0x13fa0f9c215104d 0x8c42bc41f98912 0x88623283fb055a)) (q (w 0xe343bc87690f11 0x16b42e588b68463 0xdcc2e382478956 0xd4c3a8425580aa) (w 0x95623382550b46 0x17a2123c24700a9 0x6bc31c86bd0462 0x77412385a306a6))) (q (q (w 0x15412a83730b8e 0x208424384a308ca 0x91e0b687ba8463 0x40a118c2310c6d) (w 0x173c3434255881a 0x1c621eac0550762 0x8c432843f381ae 0x1bc1af82ec895b)) (q (w 0x5cc2a881d300df 0x13be233882486bf 0x1d4205dc33b0175 0x116443b44f188d2) (w 0xf61a1803c8a7f 0x1e3a1a1c46909fd 0x116444f44ff88ee 0x19e17180668a87)))) (q (q (q (w 0x15fa171c4830811 0x12140a2440988ca 0x1566197886c828b 0x14da222c16f0889) (w 0x1264304453788be 0x36e04380da8af3 0x15fe19580731169 0x7e20d1c1a30461)) (q (w 0x11843e645bb88ce 0xb6c04688ca8b9f 0x16ec320460980aa 0x182e12087c68b77) (w 0x188602a87c30efd 0x1884313c1bb0b45 0x1d0a310c24108c2 0x102c20681fb09de))) (q (q (w 0x188432383a50252 0x68c2dd86390c06 0x37c2e744ef8462 0xdcc1a185c70c8e) (w 0x190431c85a3011a 0x68c243805505b6 0x86a2ddc2310376 0x37c3bf421b871a)) (q (w 0x96c31380550622 0x68c2dd86490c72 0xe2a0d1c23109de 0xc1c0d140e781ce) (w 0x19742d685d6860f 0x1542338839069e 0x13bc243857889df 0x20fa183c30708ce))))) (q (q (q (q (w 0x6e418344ef8532 0x172c1f543078346 0x1a0400c868507b6 0xfae0d680550caa) (w 0x8ac13e83ad0031 0x14cc29c87210aa6 0x904230860b1192 0x147213ec08d05b6)) (q (w 0xeb602a86630b5a 0x16b41de88df0bb1 0xef602a808d04f2 0xef433583db0fe9) (w 0x15413e83ad0032 0x16b42ed427d87d6 0x1541f5827d0cce 0x167c1ed85bc84fb))) (q (q (w 0x9f402a80190386 0x16e21d6c1a3060e 0xc1c13e83ad0386 0x14ec398427d8346) (w 0x68c0dc827c860f 0x68c18f87728347 0x17f41f988e68347 0x15423282db07aa)) (q (w 0x68c33685bf064a 0x10fc225819c84fb 0x12b40d5827c875b 0xef615683b284fb) (w 0x9f4343816d0c31 0x68c02a866d05b6 0xf560d1865084fb 0xfae16982cf0015)))) (q (q (q (w 0xfce048808d0db1 0x1c4221fc74f0b7d 0x3040e944ad8346 0x5242bb821502e2) (w 0x21d4439814b03f6 0x11cc31883a50986 0x2aa060c7010946 0x28c466417181be)) (q (w 0x6841f9868683a7 0x10fa1f9c1a304fa 0xc2c2a384eb02e2 0x1540d0862f05b6) (w 0x17841ea83f30602 0x10fe0d1827d06e6 0x64c37b83c10181 0x139421084610a2a))) (q (q (w 0x37c0b881d30622 0x18bc34386cd0fe2 0x1c2402a85e50342 0x17841ea83f30602) (w 0xdec0d1827d06e6 0xfcc46640c1887e 0x1540d183d506e6 0x74c117839e83a7)) (q (w 0x17f4101874f0b7e 0x68434383f30182 0x9f402a81a307aa 0x4dc0f788308183) (w 0x45c1d287b50fce 0xf841ed86f70e02 0x30413c83d50bca 0x18c438482ef095a)))))) (q (q (q (q (q (w 0x9f423980550346 0x74e1c488408183 0xd72117c6cd0fc2 0xf54336846503ba) (w 0x3b42f087f10bfa 0xc8411780f50d3e 0x30419285bf063e 0xc942df874f0346)) (q (w 0x171a060c1a30182 0x9540a440ed80ea 0xe9420581288347 0x3b607685a284fb) (w 0x3040ddc3730376 0x1e43a342318462 0x3042d183730b8e 0x3040dd8231064a))) (q (q (w 0x218c06041bb8ca2 0x6ec0dc81bb0386 0x6ec3dc80c08377 0x230a118c1bb0cda) (w 0x6ec060874f06e6 0x216432040c18462 0x8c61b1874c8377 0xe940a588750e85)) (q (w 0x1924426846f0376 0x52e06080e310aa 0x52a111c4790445 0xe7c1f843118342) (w 0x23a1aec53d09d6 0x10542fd408f8d56 0x115c071832307be 0xe7c26586f4873f)))) (q (q (q (w 0x15407187710762 0xfb21cfc0c10646 0xc8c02a84570c12 0x1dc41cf865b0182) (w 0x1dc432680c101c6 0x304071832300aa 0xe7c0d5814a873f 0xe3407385648763)) (q (w 0x23a431443d586a2 0xb6c26583d50bf6 0x23c1df845708fa 0x38c1d8839f0c4a) (w 0x6dc060832300aa 0x18fa1d8c14b073e 0x38c19180551162 0xe7c0db83b10182))) (q (q (w 0x13bc26f439f8296 0x84c0b985510462 0x4ac4628137058a 0x11bc1d286a50cea) (w 0x16f21d8c62d0946 0xb6c17a835d0356 0x624191805508ae 0x132c07f80c10296)) (q (w 0x3fe060832300aa 0x1af42fd821503e9 0xdcc2ef807903ba 0xe9424688c5026e) (w 0x128c1cf814b08ae 0x132c342866b0c5a 0x3fc060832300aa 0x1d7c046822283eb))))) (q (q (q (q (w 0x39c118421582da 0x2fc2fd40e786a2 0x8542de80e7094a 0x115c23e82db0442) (w 0x19ac251839f08de 0xf7436580ff0d0a 0x15426580e303ea 0x1d3205fc0c10646)) (q (w 0x1e445740e78702 0x154265866b017e 0xc4405fc0c10646 0x1b2c1ec86c481ff) (w 0x1f0c0db85bc83eb 0x18541d8823d0d0a 0x52c22b82ef0602 0x132c05f83ed073e))) (q (q (w 0x856060832300aa 0x37c07f88e10e2d 0x8540db85bd00ea 0x52c05f84cb07da) (w 0xc8c071845700aa 0x190c02ac2db0182 0xd9c1ba82d4817f 0xd8c1b7852a8183)) (q (w 0x4ac24a88aa81ff 0x52e24486a28257 0xdac10ac3730ba5 0x8ec11b857c8443) (w 0x84c0b9819c8447 0x1a7c0a586908463 0x1540b882208477 0x17d424488d28623)))) (q (q (q (w 0x6040fe836b0dba 0xc4427285150fc6 0x5b402a808d0476 0x8ee19587f28303) (w 0xa8400880150469 0x109a126c251049a 0xb340204251811a 0xa9c15f80108083)) (q (w 0xa9e237885a8543 0xb362de81c30c9d 0x193a104c1e10411 0x150a188c685034a) (w 0x19421aec0ab0a16 0x14fa1b3c687034a 0x20dc28c43758ffa 0x19aa1cfc0910fc6))) (q (q (w 0x12436643b18eba 0x50410e43d58b2e 0x23641e7413f827e 0xfce0df869c87db) (w 0x2ba20ac20f10f1 0x1cc2a140af81ba 0xcac19385ae884f 0x12b628d8866887f)) (q (w 0x7d2208c4110829 0x1df42d441f587ba 0xf240fe886e87bb 0x516046856b028a) (w 0x1a5a20ac7d90fc5 0x130e34e868f07b6 0x19e205fc36b017d 0xe241f744df834a)))))))) (q (q (q (q (q (q (q (w 0x13be218861c87df 0x88228ec3ef01fd 0xe7e02a8203073e 0x514390837b0611) (w 0x137c0a2c08d0ad6 0x16c40d8865f0e52 0x147436a825b037a 0x15435f86db07ca)) (q (w 0xc04309847d017e 0x132c36d453986d6 0x15429c86910aa3 0x142439c453986d6) (w 0xdcc20285d30792 0x17d41c686b1085e 0x23412d83db073e 0x16c419481bf0d22))) (q (q (w 0x197c0d686790386 0x1b6c35f80bf0372 0xdac02a85390dba 0x6040398214873f) (w 0xca40df839f0daa 0x6b433c81c30b62 0x14e436e81b90cbe 0xdac02a86bf017e)) (q (w 0x82610485428303 0x822067c0cf0db9 0xdcc2e980730eca 0x2343f1819302ae) (w 0x13ac28d86d702da 0xf64394857509ba 0x197c195851d0daa 0x1a440de85b10362)))) (q (q (q (w 0xdac05f86db0aa2 0x1a4426f847d00aa 0xdac02a80bf0aa2 0x1541b58181019e) (w 0x33e0908194817f 0x60612b830507d9 0x13ea0a2c25b0289 0xf9433b41958a06)) (q (w 0xf0418442098d0a 0x177a10ac72109ae 0x18ea182c5d107ca 0x1cc423439f8b32) (w 0xf240c583c687db 0xe24073418b8aaa 0x113422188a681cf 0x110e0d8860e885f))) (q (q (w 0x135e1c2833b0625 0x137e24b852f0892 0x125c1c2819b0979 0xb9419a83128a07) (w 0x14be40d849a8a3b 0x2aa29cc43b0625 0xbd2065c0c90196 0xa9402b45438f0e)) (q (w 0xf2c01d813280af 0x1434257403b879a 0x79422f807902fe 0xa9622e88708267) (w 0x110621a844102a1 0x143634984cb0dd1 0x9d22a8c087108d 0xcb42d745799122))))) (q (q (q (q (w 0x1e0c375457d8662 0x424085844e8b33 0x197c02a86608213 0x16ee05f86448b3f) (w 0x172e2c980490d7d 0xc4a2bfc4590afd 0xdac32145cf84c6 0x1b322ebc1a50ba3)) (q (w 0x176617783310eaa 0x14ba2edc241103d 0x1b82297c3e50092 0x15432245e58fae) (w 0x175e0d285d70c13 0x173e1c1833b0b9d 0x27404c80230471 0xcec16782630b9e))) (q (q (w 0x175a04cc383092e 0x1efc320409d85f2 0x6940cf86368baf 0x183e19d887c833f) (w 0x14aa304c6090c85 0xc4a309c82900aa 0x123c3c44619889a 0xaec00882748c43)) (q (w 0x83c15f841284eb 0x3d41ce88030c42 0xe0c3c64627867e 0xfbc3c646278c4e) (w 0xe0c44446278c4e 0x14e621a85388c53 0x135a313c1bd0c4d 0x116432f44d7891e)))) (q (q (q (w 0xcc4423464d88ae 0x198e198849a8cb7 0x199630787af0635 0x199e205826f0ce5) (w 0x18a213c1e5084d 0x8e418946ab81ee 0x6fc29246b1846e 0x19ec02a86788dab)) (q (w 0x10560b684148db3 0x1d5c39087390c39 0x1cc0b884e709ca 0x42c1e746ef8652) (w 0x2fc33046fb820e 0x18d626486348e2f 0x42617284710211 0x22a2238c33f0739))) (q (q (w 0x1c660858107001e 0x1882084c4a30211 0x9741e34731870a 0x1e12092c483024a) (w 0x1fea12ec10b020a 0x11c2084c48f0212 0x4140f843c7870a 0x6fc30141f18216)) (q (w 0xf1412f83c288e3 0xf0e29a822a84bf 0x1fa21e2c3850fb9 0x18d4298453581d6) (w 0x3c004801308e2 0x153a301c36b08e3 0x180c30d805506aa 0x119c00780130012)))))) (q (q (q (q (q (w 0x132c35c447188e2 0x4c00784710c07 0x110c29246358012 0x3c00980090c6a) (w 0x185c249875a8887 0x41c1ec83e50c46 0x2423886b90216 0x1fea085c00f0026)) (q (w 0x3c23886b9017e 0x2042311c0130012 0x18d60b6853f10ca 0x7f42f3833108fe) (w 0x21a41c985670aba 0x1ae43fd862705f2 0x42c221801708e2 0x4c00486230a9e))) (q (q (w 0x132c298410b801e 0x11c435c861b0216 0x42400780130012 0x11c435c86230a9e) (w 0x3e00780130012 0x426245833d0625 0x8e411b83850c06 0xe14084410b801e)) (q (w 0xbe60078239046e 0xcfc1c985f9013d 0xc4c18e84c50a96 0x123c17c86b9070a) (w 0x8dc14f810b101a 0x3c11c82970536 0x132436a880c8217 0x2fc2a584c50aee)))) (q (q (q (w 0xa5c14d810b1052 0x62085c00f053e 0x1c5214bc32507a6 0x1c5214dc05508ba) (w 0x15140c6429f817e 0xc7605f851e85f3 0x1612155c2ab02a1 0x1d643ab87bb00f2)) (q (w 0x1d34005810a8887 0xb4c359801508e3 0xb6c1e1830e8a63 0x79415243c3864a) (w 0x1c6c0f482f0854b 0x17a0f4c4610eb2 0x17e07780650582 0xe741b0836904e9))) (q (q (w 0xb14163831480cb 0x9d63cb815a81df 0xb06249826f0e39 0xb2a163c3330e51) (w 0x10c429b42cb86fe 0x10a409942f18856 0xbc619882f1054a 0x10ae37382630015)) (q (w 0x1d6c00b81750225 0x4640968493118a 0x18dc0fb846f074a 0x205c32e40178c7e) (w 0x1bf2089c3e503ee 0x4661ac82bd0552 0x1c8440a85610611 0xd8437e412d811a))))) (q (q (q (q (w 0x19bc260871682eb 0xd66066839c857b 0xaf42cf818306a9 0x25c35842bd8cde) (w 0xaf204bc26b0136 0x26e33586570992 0x1d02135c637037e 0x14e421b826304d2)) (q (w 0x122c19d838506aa 0x14de113839c8983 0x207a0bac36902e9 0x144c336454587a6) (w 0x1fc04387528a27 0xdfc1b486fc8a97 0x19ac0fb81130582 0xad2089c2e5066a))) (q (q (w 0x19aa021c0470086 0x18820fbc65d07ca 0x1eb438b82bf0232 0x1c9438f41198f66) (w 0x19b4289809a856b 0xad208cc1190137 0x1c5a2a7c2bf0576 0x12ac15e866d002e)) (q (w 0x123c2ce872a802f 0x158624785ec8abb 0x11fc04387a90cb5 0x197c32680d10bd6) (w 0x183c29a86550b4a 0x189c1b583730f5a 0x1c5c08c833b013a 0x5c25582bd0cda)))) (q (q (q (w 0x19b433584cb0cae 0x107a00bc4ab057a 0x14442742bd870a 0x161638b87ec8acf) (w 0x4661c281190739 0x19ba2c4c5890e8d 0x1d022c4c58906d6 0x16440ba459f894e)) (q (w 0x26a2f3c31f05ca 0x16942f3865d0666 0xe94462409b8b12 0x9415882528b13) (w 0xfdc26a860a804b 0x94e38d87590482 0x16c2158c8f70ca5 0xbac04f45e78eaa))) (q (q (w 0x123c1c283130172 0x175e2eb80ac813f 0x17b62d980730ba9 0x1cc32e80af0b1d) (w 0x12541368292815f 0x17e6109835e8b1f 0x4bc081815d0339 0x73c2fc4603892a)) (q (w 0x5bc1d28495033a 0x11240a0801308ee 0x1b603682eb05ce 0xee41da82af0805) (w 0xe941af81ef030a 0xb9c224814108ee 0x664036418585d6 0x1e8c227406d830a))))))) (q (q (q (q (q (q (w 0x12541d2816f00da 0x5040a1801308ee 0x21d4253801480db 0x1ec03587e7089e) (w 0xed41578153030e 0x4bc0a4811b0772 0x11dc0b783a5092a 0x113a03dc06d0026)) (q (w 0x1ac0a0c19d096e 0xf3423b816f00d2 0x1a624a83a500f6 0x46c1da8153030d) (w 0x1a40d1806b88ee 0x5bc1d2801300da 0x100c0f781488027 0x1f9c127806b030e))) (q (q (w 0x47427f83b9076a 0x40c0838131046e 0xe9424a83cd0796 0x1a6009847702de) (w 0x84c03781fb0e0d 0x21cc30884a3081a 0x1a423b816f074a 0x1f9c2c7823480db)) (q (w 0x46c03583b9004e 0x4c23b816f074a 0x6740e8835a80df 0x1254098857b0072) (w 0x4c23b816f074a 0x1ec111852480f7 0x1ee03781490026 0xee41da824f0805)))) (q (q (q (w 0x11dc1d2807b023a 0x9ca036c06f00da 0x15ec01c823709fe 0x1b4097840f0c06) (w 0x1a4009816f074a 0x3e007862c80d3 0x97438c406980d2 0xee43e0823480db)) (q (w 0x4c411b811d00f7 0x11dc1d283cd0796 0x1254034806d0026 0x41e085854c8207) (w 0x11dc03dc07b023a 0x1ac17e83b88217 0x12dc109844f0236 0x4c42bd8039033a))) (q (q (w 0x11dc0b783a50216 0x1254034806d0026 0x4c03d40698206 0x1492035c477074a) (w 0x4c03580090342 0x1254138829280d7 0xed40f7840280db 0x9c014824f030e)) (q (w 0x9e23b83a5046a 0x52401386690771 0x1a9437d812f00de 0x11dc0b78495079e) (w 0x1a4036806b0026 0x12c42014027874a 0x61c00582e9089e 0xee41da87e7049e))))) (q (q (q (q (w 0x12540378237023a 0x1ac009847702de 0x9bc13483a500da 0xc62009c069004e) (w 0x4c004810503e2 0x1b4035802704d2 0x2623b83a500d2 0x1bac21f83330d81)) (q (w 0xc7437540138476 0x1f6c3fb869c804f 0x1a628686ea8053 0x16ca035c0290a3d) (w 0x12ca036c5b100aa 0x11bc25a82ad023e 0x84c2c483fb0946 0x241d28495033a))) (q (q (w 0xab41dd406f8262 0x40e1fd82a680f7 0x1d8408f814f026d 0x11bc00483a50206) (w 0x44037817307f6 0x1bc01c83ce80df 0x1be09883a5092a 0x40e09883a50af5)) (q (w 0x41a082c1a700d5 0x9341d941038206 0x5241ab83ff0217 0x10f40b981a9081a) (w 0x8341d6819d0976 0x52208dc3a5092a 0x95408a811d8462 0x71c08fc49510f6)))) (q (q (q (w 0x241ab8475049a 0x9c413680390236 0x12f208dc1310022 0x5042258197072a) (w 0x11a41a3812905da 0x4c41d284950236 0x40c01c8271001e 0xd34082411b820e)) (q (w 0x46c083800f00de 0x4160dd865080df 0x194432280e30c85 0x9c4037812f820a) (w 0x40c08d81af04da 0x1be08d81ab020e 0x4ba081c4750215 0x6ac13881af04da))) (q (q (w 0x441ff83a50206 0x125412a811d020e 0x41c01c8131001e 0x1b7402a86ea8207) (w 0x2427881c68217 0xef2037c10300de 0x18140a483ff074a 0xeb40ce843d02e6)) (q (w 0x3c24a806f041a 0x41c01c80110262 0x11d4126811e80df 0xed408a81368207) (w 0x47c0a082af02e6 0x46e33a83a5092a 0xbb408d846f00d5 0x1bc0d681a50206)))))) (q (q (q (q (q (w 0x4c400782710072 0x177201cc1070022 0x18a2037c261032a 0x1cc451410381ee) (w 0x111c25481368237 0x47e007820a823b 0x64a097c48f0789 0xbda098c1910bba)) (q (w 0xda42bb413782f6 0x115c14d414186c2 0x53e23387508287 0x15a07fc36b01fd) (w 0x28c0094057829a 0x53607a83c68027 0x176a0a9c3910a9d 0x115c331416f88c2))) (q (q (w 0x25e249809682e7 0x1ba0bdc3910569 0xcc440c406f805e 0x6563a2822e830b) (w 0x86a0cbc24103d1 0x11641f6419d88e6 0x62e241818a8347 0x4da0d5c4570cb5)) (q (w 0xccc297413788ca 0x14e06a8052835f 0x11e206ac3030301 0x22740834181864a) (w 0x171c42b826504da 0x69c31c816d054a 0x18dc02a865305b6 0x71e0de80e30646)))) (q (q (q (w 0x21341d2800d0c19 0x1aca0e8c0e310ae 0x41c026828d06ca 0x171c1a881c703a2) (w 0x69c31c816d054a 0x18dc02a865305b6 0x18ca026c1bd0646 0xb4c0a88441086e)) (q (w 0x92c05a828f0142 0x1c002805100fa 0x5b415285c7009a 0xe9432981a70c72) (w 0x6f442688570c6e 0xc8c16d80550602 0x6cc07a835101c6 0x1361ec8702800f))) (q (q (w 0x1a9c028c2b900dd 0x1f8c0c9806f8456 0x1a241ec808d02da 0x38c23e866f0e26) (w 0x145c19182db00aa 0xf04028407d8a82 0x1f8c0c9822b0d4e 0x1a14335808d02da)) (q (w 0x145c2a0807d098a 0xc8c16d80e308fa 0x170403b866e80a3 0x1543e5845480fb) (w 0x3a2050c1b1000e 0x6c405081a500a2 0x1e003827900aa 0xc8c16d854100dd))))) (q (q (q (q (w 0x64c0c884d9011a 0x11f403b816d0302 0xc8c16d84990286 0x1542e24051811a) (w 0x126402a806b000e 0x1360268712800f 0x4ac00680050071 0xa6414a83a50d4a)) (q (w 0x1b3c1f2871280df 0x131c141869c8143 0xecc08a8437016b 0x47405a412b876e) (w 0xe94007812b07fe 0x18940fa80a1091a 0x1540038499020a 0x131c45c40b581c6))) (q (q (w 0x2d41f280510b5e 0x2841df861503ee 0x7d4037820900aa 0xc0424c81050c4a) (w 0x14615680e3000e 0x214a05ac1b103ed 0x17ec38584550a82 0x1ac26281bd0362)) (q (w 0x17ea08ec0550932 0x472095c5f307ca 0x824028837b071a 0x1264082830100de) (w 0x1c05081f50c4a 0xf32028c0e300aa 0x1be24684bf019e 0x7f405ac72f0169)))) (q (q (q (w 0x102c3a684a7097a 0x1ac26280e700de 0x24442985470a36 0x18941d28499020a) (w 0x1c05081f5091a 0x1be02880e300aa 0x24624c81a500d5 0x18cc25f84a7016d)) (q (w 0xe3403584c50422 0x244104806f0256 0x7d42468499020a 0x38c02a80070142) (w 0x20bc0c6406f80a2 0x95c13d83cf0242 0xc8c16d81430e6a 0x7d42468625074a))) (q (q (w 0x28426286cb0932 0x2d2048c0e300aa 0x7f404885470a36 0x18cc25e812b094a) (w 0x7d42468105094e 0x1264035806f06f6 0x15400380a1098a 0x1cd2048c18901c6)) (q (w 0x48409584a505f2 0xf340fe821104ae 0x1d3420584bf0ce6 0x18941d281890122) (w 0xdec02881f5091a 0x1b2c24c806b00de 0x38c02a80a1098a 0x6941044051800e)))))))))) (w 0x41402a806b00a2 0x14600380e30932 0x14d41c383eb012d 0x37c0bb0676))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1769950938648330244),(3,110509039476821),(4,127008962437301),(5,119860593524869),(7,163),(8,119860593524871),(9,1117010368754556953),(10,119860593524883),(11,139101711269940),(12,51081027056884454653599809),(15,7674638256168252850309),(17,972891882211819653),(18,116561655931021),(19,136353804714104),(20,16913006713),(22,30830043577577798159638532),(25,75264155684704446714396840),(26,999917878961578119),(28,571997517196726891597939228804),(29,74357719596934550942761128),(30,8191322753158112985223),(32,812122821762932697843678453767),(33,14647043593583743614985),(37,4624924243810295344893577338691719),(38,1135033558257049705),(39,9150490364358582894712),(40,8120885333),(41,47189743978921096183509524786616369169),(42,16979255381),(43,1207024624592855044),(45,1067447680156934276),(47,62569032400989367489888392),(50,69521425955104535510311072),(51,129660504112334830194294803),(52,136353804714070),(53,16913465536),(54,1139528367697231896),(55,8523364146487569432735),(61,9003074083391570288804),(62,9297969744653746610197),(65,12618036865012607426579),(71,126459139006569),(73,103367511432038389324652566),(76,968387732828512418),(77,968391029953339444),(78,16980123831),(79,65289927250954462923260038),(80,1135017065582633065),(87,5679569919445156812099443027525653),(92,118761685827734),(93,127008291610825),(95,2072663),(96,139102516789416),(99,136352394838068),(101,84628312650749450949697556),(106,6288156113455150677474847945580594),(109,292180448775620523464566497305),(112,725166955476254736),(115,14966947952),(116,138548666638360),(118,756690509506453525),(119,1076479072627450006),(125,3456759802610970293228846808983953707041439748),(126,32040297805993102333558828),(127,16980230228),(128,1121514518809403542),(129,972895730905129105),(130,136352864993385),(131,9798992004),(132,1121518367436062918),(133,1139547059529613432),(136,1315106069726666756),(137,7933059317379904643124),(140,972895729092919348),(141,84628054238687739957616648),(143,12953575596),(146,108202919607636518232317959),(147,1324114368627269638),(148,136905171460322),(150,8377244302631272726638366030225433),(151,14430150806),(152,767611684758568444479169282054),(153,37783433354946639397535773),(155,217903139613466045104141926420),(158,307041168638452088749129244700),(159,864796144030818462),(160,136353737719928),(162,933438225492912351417513467929),(163,1121515618052923526),(164,102266259734690),(165,16711999701),(166,118211460210841),(167,139104932913368),(168,9298258017367942070468),(169,118761685917903),(172,32040297616812779986280454),(173,74357461319984127709347974),(175,1117011467796996216),(183,107598382910852910686052425),(184,84628054292730935486103572),(185,13872496543862660702233),(186,117111814258740),(188,102761941677043808547020837),(189,1071975473000079558),(190,137455665397950),(192,11474397279238576349204),(193,136905640345652),(194,84629271867924987003453448),(197,8376907544552654404374835960995895),(199,11437512784544503603238),(202,9335169481973604876312),(203,126034354072504369630748708),(206,9335160512711595671711),(207,12953509940),(209,2454463747326441646688199405412374),(213,299617156656046248980019068948),(215,2454463750954141532807764686045201),(221,109962438058089),(233,118761148981408),(235,14027448510),(243,6715425574331791884309),(245,1135026966891560976),(246,1139516821281816738),(249,105014904504479),(250,126457259958377),(251,900818889641631796),(252,136905574113481),(253,1139514621721690274),(261,106115691282594),(265,105015642783906),(266,1022570210552941657016003649558),(267,118761685926038),(272,16979230748),(274,11400380605617169367072),(278,262470492295739760873408970758),(281,960734561463297070718536327172),(282,887298196832829572),(284,950348591616016516),(290,1026930671908069381),(291,11363577191111229612061),(294,1031444175731146949),(296,819741999438700567),(297,69288544868725441439903952752473612308),(298,127008962437295),(300,108203214796074095909396553),(303,59489565169092874325779411905010057288),(309,16711581748),(314,74357461319984127709347991),(315,72241804197143180798927044),(318,136904701681871),(320,4990042282019735149658621567631494),(324,69218973103236599478550661),(328,1121515616441270326),(331,3428007029506345501567466791772185),(335,136347764326487),(336,1076480171736342663),(338,37782178872765186451062813),(341,9298258017367942111428),(344,138555176222744),(350,139103657713870),(352,1040450275608510671),(353,1035950524204638342),(355,113643491687322915667615769),(357,1108005919353659542),(358,16711024664),(362,119860593524904),(369,108203030288100962167349295),(376,37783396461458491978260505),(377,1531272257522401300),(381,1135026966690889852),(386,900805695502098460),(387,15827828880634030923796),(388,12617996333166656798742),(391,11363577188362450542617),(392,12952928310),(394,999917878962077846),(395,711654505246302225),(397,118211393167510),(398,136352327729239),(416,1121523315305422983),(417,136905708314825),(420,1121531562045407422),(421,136904701550793),(426,16712106199),(428,8191327260608581329047),(430,2454389457624683023001919437324308),(435,136352394838070),(442,299612924825390811113144623135),(443,1139472281932865557),(453,972891332455694495),(457,139102650900639),(463,92369781784606),(465,126034501659974905216278596),(468,4650124621045617363177335159857411459544981524),(472,12952928308),(475,129757741613220),(481,26297272838395678129823769),(484,1022571721747150195846537592854),(488,130857387475110),(490,9150485859658302169097),(494,105563317805080),(499,93696104699460626340372505),(500,15237542093418975084594),(501,119860794826885),(503,16980435151),(504,66524815999006),(505,136900539973696),(512,15906668716),(516,13909241395077011767316),(520,13893116079),(521,131407076245678),(522,287228385538451353318900047892),(526,1396180210076278806),(527,1139537164461859022),(529,11438089333262300667926),(531,93091900341310668878880793),(533,8043748802220925706402),(535,1040447525889581191),(537,129359564235807841105625138),(544,1135042911152996548),(545,1032477054859785773840901513245),(546,9335052405979573805214),(568,981897982155833478),(592,9298122900031526633561),(594,819742001116930071),(598,15975740603193746694169),(607,15973728446),(608,16711868617),(609,1035937878343753792),(614,1751958533056086060),(615,1823994134176776196),(616,1121526064957112516),(617,309517048717031858147919454238),(618,107598678076773038304157764),(619,118211594494150),(621,3514653),(622,3547445),(623,968384434092384439),(625,14647012062339038109700),(628,3514649),(629,3547417),(631,103366958002694579468787734),(632,136904701681880),(633,10810269458237556883522),(634,1135023667215736916),(638,14499618272979467206722),(640,30830043577577798159613956),(641,137453383377047),(642,75264155684703896891342982),(643,3088693),(645,2531609),(646,117660630065238),(649,106114952658996),(650,3383607),(653,3547447),(654,1108007568553976006),(656,8053587992),(660,3514697),(661,981901280825409620),(662,84628054328757533280468999),(664,119860794867913),(667,999917878492274879),(668,1103503968993730758),(669,3514709),(671,13872496536165005320245),(673,841892318282209901978952572948),(674,107598678099293235598630980),(677,534844501806385250356085071895),(680,20106967047813607907172984244184227860),(681,3481957),(682,3383655),(684,126034243319974085320417305),(685,2941239),(686,9335083943823094063266),(687,3481969),(688,76473782494108524964487330),(689,139104933036248),(690,1139532765340762214),(691,7785431311701242953865),(692,1134992872366907445),(695,299617156656059775173943246868),(700,4990042282019735149658621567631559),(702,900803496478711893),(703,36573843357952170841579545),(706,963869284424884276),(712,972895731106570441),(716,117658012811350),(717,136902151045144),(718,1139536612759691426),(719,1108011967070298318),(725,7084369445413185912855),(726,26297272815874931079487513),(731,762659319474357768217977626628),(733,16980295848),(741,7822320286348798533641),(743,1108003719927685321),(744,16979918932),(747,693306874489548260895185092628),(748,1117002664724045849),(754,841868143381370440644148043801),(755,9150539907249797234761),(758,7895909108658213396501),(760,136904701575381),(768,287233222164179615407499583508),(772,139102583947432),(773,102762421305909871135760404),(775,118211393167520),(777,9335034403677772824780),(780,9076820523440800456902),(782,103366958002694580072947734),(786,125357748330601),(787,139102650900633),(789,117659958976631),(791,136353804632183),(794,2454463747326441687233242046128153),(798,999917878961823879),(812,869296994543542434),(818,84632740405331367026696212),(819,127008761372879),(833,9335079444064575684662),(838,1135032458745421929),(845,137453853221047),(849,16712122581),(853,7674714826158011170952),(854,12952928280),(855,7379517371482253041727),(857,119860794826887),(858,125356406153333),(861,1139541559890772130),(862,287228385649131817761157406740),(865,1139545961695666366),(868,9335092954871377789040),(876,1139528367697477686),(887,255041944922882352690147565590),(889,9298258018467655024836),(901,810731503327289365),(903,135255903985886),(909,3416421),(911,972895731106570438),(912,3383639),(913,2393542236369772647757286555721750),(914,15973728467),(915,954873083440341017),(916,13872496543862660726837),(917,139104731390142),(918,11437512784544503603222),(920,16980492503),(921,999917878962176150),(923,93091568025196665124397081),(925,10268639296),(926,134702322122872),(927,1134995625105424414),(928,1126035162209697998),(932,1116981226327506974),(933,103669669072943054303297556),(934,119860593524848),(936,136905574113496),(938,1117009261793714201),(939,3416373),(940,3416405),(941,9076838540038265970854),(944,139104597409980),(945,16711876821),(947,11363739315200122454036),(949,10367592619970448998420),(950,2793781),(951,2924885),(953,16980582616),(954,810736453880905780),(955,963858841211682880),(957,292188911588502819581324345364),(960,954848886466486293),(964,139104731644126),(968,8412616123095850721344),(969,136905708314840),(970,136901411995702),(972,136903560536150),(973,136903559659584),(975,12544308436063620866068),(977,138000387637410),(978,217903744076384856869003640854),(981,1026930674592751688),(984,8412616117598292582454),(990,1878049428829929492),(994,138555176222784),(998,287228688618555550912372457492),(999,10367592635365759533076),(1003,12544240880419002884121),(1007,117660630098006),(1008,139104865599608),(1009,11437373172956055117849),(1010,35062649189963331958652948),(1012,972895730971967647),(1013,118210789040281),(1015,963880278937100359),(1020,9297978755151536250903),(1023,139104731513022),(1024,84628054139606348796665864),(1025,139103120842942),(1026,139104597016685),(1027,1116998823278739486),(1028,2352977417162469306897297223917588),(1031,869283249304879120),(1032,93696104730988573316341785),(1033,107599010140684363347304516),(1035,1040453574143418569),(1038,2454463750953809558968432324689928),(1041,999917878962077719),(1044,981902380337037398),(1045,15827450544176243048456),(1046,810733705034899477),(1049,68916741666347340694356100),(1050,131407076245695),(1052,16712106200),(1053,7895918079571503816727),(1054,1076486768202145926),(1056,999917878425231520),(1057,11275313217),(1059,2454463750953809558968432324689940),(1060,14020088509751603388476),(1062,125355600846953),(1064,12544321962255732875284),(1067,126455112474729),(1070,1121526065091354820),(1071,138549740380273),(1072,12544240882069075992596),(1074,3088695),(1076,16980304062),(1077,84628054238689389493559318),(1082,127008761307337),(1084,15973605566),(1087,93091568137790504300855325),(1088,8449581680390569533588),(1089,15973466271),(1093,1139545960554815687),(1094,93696104730988573517668377),(1096,9076798002144061571207),(1098,93091900179186579986096153),(1099,139104932790487),(1100,11363757332347545362452),(1101,1130525566757953671),(1102,13825712275),(1106,98964167204916),(1110,11275280449),(1113,84628054391823321830498329),(1117,824257699197222964),(1118,1126035161672704199),(1121,9150287705672744869909),(1123,136353267556472),(1128,623995532724454866765500448900),(1129,139104731250847),(1130,12581062299975925776413),(1131,83571272851480),(1133,136354408792184),(1134,32038895686789422534418462),(1138,12952993816),(1141,398651754745671080786446696468),(1144,26599578147832373451333657),(1148,37728467963985938915418041148739026955659360018454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24637080550da5 0x1a7c34880510d25 0x117c0f28736812f 0x72c0e48190816b) (w 0x124c1d2875a816f 0x115c196849a819f 0x123c1c2889081c7 0x4ae0df868e823b)) (q (w 0x95c1e083cf0d89 0x111c32e81df0786 0xe3424384bd0372 0x62436386af0032) (w 0x7f419280550d9e 0x144366812b0242 0x12140c881930c82 0x6e432e4143811a))) (q (q (w 0x50c0b680510d9a 0x63615487e88287 0x182a0d3c0bf0ca5 0x1444396853b084a) (w 0x1564197830f0a2e 0x1b7c0fe807f00ee 0x11ac25e82170df2 0x121c21b843b08d2)) (q (w 0x1b3c1aa833d070a 0x71e21d83548367 0x34424181fd0e45 0xb141ce8703097e) (w 0x7261c282bb04de 0x72e1b2837105f5 0x6cc2b4832f0392 0x42419e821700fe)))) (q (q (q (w 0x4261c286cf038e 0x15a4084836d0dbd 0x1442084c4c10366 0x4243e241b39056) (w 0x71e0a9839c8213 0x1a220e4c1530a6d 0x60c10b85030212 0xac419e83550876)) (q (w 0x42421b83548213 0xb6c3a5861c8213 0x7a62bc853883a3 0x145a0f7c1bf0d41) (w 0xc8430541f18f7a 0xf4c389420985b6 0x6fc19286a10032 0x1be4329870d0562))) (q (q (w 0x1bb423586df08d2 0x35418642178212 0x146447c85328437 0x170403e83070412) (w 0x10d436784a10386 0x126439e84510872 0x1b7c16d84690df2 0x12140c1816d08d6)) (q (w 0xe2c0e542098dda 0x178c06d85ff01ca 0x7bc15885ad064a 0x1a242428209069e) (w 0x1bb410b8703035a 0x1b7c0c186530212 0x4042ff40e588d6 0x1a2404680870dda))))) (q (q (q (q (w 0x10ec32982b1035a 0x2b2072c0e500fe 0x1f423281d104fe 0x13ac2e081b90cde) (w 0x1b7c16d861d0a8e 0x76c07e41838d9e 0xc3c0ff82010866 0x146428887e30846)) (q (w 0x1b3c0c1830707c2 0x17fc24e838d069e 0x1f4232801901b6 0x1c3417782db064a) (w 0x6fc35081c301ca 0x2340dc866f02da 0x42437684850562 0x121c32981ad0d12))) (q (q (w 0x36c35186de81b7 0xd1c41c40db890e 0x36e06d871281fb 0x42606d80510e29) (w 0xbd416e82df0459 0x99c146418385e6 0x131428986568397 0xe341a441db8992)) (q (w 0x3f623580fc83df 0x7a20ffc46906a9 0x76c33541e98876 0x806265865683b7) (w 0x82613588a50cd9 0x22ea04dc09b0cc1 0x16a104c6370412 0x11c142405b82aa)))) (q (q (q (w 0xcac04d865e808f 0x26e135866d0662 0x17242e784eb015d 0x3dc0ba8575108e) (w 0x126c2a580d101e2 0x44c19a811905ca 0x19b423f8301091e 0x26c104865504d6)) (q (w 0x21c2f5409b85de 0x44e045852c815f 0x36440e41558306 0x161433640d98092) (w 0x167a0bac66b04d6 0x20b40d54217853a 0x1ad404d80d30cbe 0xe4c2b085a50bd6))) (q (q (w 0x195423f86070c4e 0x128c0ba83850412 0x76c337801703ee 0x8042e4826b0cda) (w 0xdcc135866d0cd6 0x169200bc1db0cde 0x4640ba409b815e 0x19bc1c98200815f)) (q (w 0x169404385eb03b6 0x82432a80af067e 0x19b40ba80170cd6 0x3ac04d40af84d6) (w 0x82432a86570eea 0x9ac33680af0996 0x16f200bc0170cd6 0x191204dc5df00ea)))))) (q (q (q (q (q (w 0x74c30940af837a 0x5d61b7811986c6 0x76e24c80af00d1 0x1ba4262836b0dd9) (w 0x76c2d983310da2 0x148c15184fc83b7 0x10140b0825f0836 0x1aa437284bf0452)) (q (w 0x84440885f682c3 0x10d440241f783fa 0xb740fb872b02c2 0xbcc17a8431085a) (w 0x146c3ac85550abe 0x15d42b6856b0ae2 0x17541ec80750936 0xfbc1b981ed0dc6))) (q (q (w 0x187c15b83890822 0x1b4422b82790c56 0x58604e867b06d6 0x16cc0b083631051) (w 0xdac374811906a2 0xdbc309411986de 0x3fe07f82ef06c6 0x1d642ea859d0bc9)) (q (w 0xe742b6837303ae 0xdac368835701c6 0x187c2d980ff0712 0x1b0404e862b0932) (w 0x46436083e5015e 0x1bb424c806903b6 0x20a2034c6e9098a 0xdac36840af86de)))) (q (q (q (w 0x12341cb87fe81ff 0x1d442383d90dc6 0xdac36884570662 0x1b8208cc06901a2) (w 0x167403a81ab07be 0x21c1b581190da2 0x17542fb867b0c56 0x3c4075809d0b66)) (q (w 0x34430f86e90eee 0x5a034c21f00d2 0x131437441198362 0x5fa0b0c0690dda) (w 0x6c60b681dd044a 0x1432057c363015d 0x107424d41d782c2 0x139427485150ae6))) (q (q (w 0x129c25e41db88fe 0x6043f141ed891a 0x6fc32741f788ca 0x1bb408486de8403) (w 0x39c420874c8413 0x56a111c37106ca 0x7e413484390352 0x122c1a781bf0682)) (q (w 0x8961c7821683f3 0xc2c1f480cb11b9 0x12143f181e30326 0xb6c0b68899011a) (w 0x14f426e84eb0a36 0x1dc3cf85330e42 0x6fc320422b88ca 0x2d4285811a845b))))) (q (q (q (q (w 0x18e41158642845f 0x87c32283250c8a 0x23c0ed422b8c86 0xaf42b081fd0cca) (w 0x128c007838510d2 0x1ba41c985fb010e 0xdac36d41db817e 0x76e1bb81db0662)) (q (w 0x8941b485910e99 0x1ba436d848f05ca 0x8c618f832b0662 0x135c11283690855) (w 0x8de172848f001e 0x88e19d80f10445 0x8f421b84470765 0x23c2e782f30e82))) (q (q (w 0x15bc1fa82d90a76 0x79417882a50a22 0xe1411185df084e 0x123c11b86db00ee) (w 0x76c389816d08fe 0xb5c2ca408f8462 0x3741bd8237873a 0x15bc1ae821501a2)) (q (w 0x1cc21381e50a12 0x856046816d08fe 0xd1410a836d0bbd 0x23c37480070db6) (w 0x1bfc0ed87130462 0x1e10087110d96 0xfbc37483850ac9 0x2132047c3bf017e)))) (q (q (q (w 0x18f436d81ab019e 0x1fc03980d3085e 0x177c2fd809f102e 0xe1419d84d70172) (w 0x3c134822300de 0x1be051847f0312 0x21ac06880dd046d 0x177c213851109d2)) (q (w 0x39a067c34506da 0x14436d80cf06d2 0x1bc374808d0656 0x804388808f0e26) (w 0x4f2003c0070d96 0x64c0c880b702ae 0xec400386ac80df 0x14741bc40078622))) (q (q (w 0xcc436f408f8706 0x98c04740b78b82 0x1b8a047c295053a 0x1022067c47d08f6) (w 0x2fc03440e780ee 0x145c3ab83a880d3 0x16bc33b83250286 0x1b0416d81c3035a)) (q (w 0x82422e83e10d9a 0xcf436c413d85de 0x19c20a1c4f1068e 0x1a2434281bf0992) (w 0x13c20a1c6390286 0xb140a341ab867a 0x234414c8038828f 0x11a40a3800d000a))))))) (q (q (q (q (q (q (w 0xd1c1d2812904fa 0xe040f64005869e 0x2e00588d08073 0x1c2c0ef82db026d) (w 0x4a600b869d0db6 0x43409484c90c75 0xffc26883b5047a 0x3c23484bd0f46)) (q (w 0x16a2086c347063e 0xe5408641298992 0xf3c0cc80390016 0x9541a3834f000a) (w 0xe94234848904fa 0x240d480db09e2 0xd4c0d586450286 0x6b40d585bb09e2))) (q (q (w 0x6fc33840058286 0x19e433d83e10032 0xc7c1a3833d0522 0x1a14002867d0d02) (w 0xcbc17b4005835a 0x5c23181e70f62 0x392004c6770cfa 0x22005c4670992)) (q (w 0x5c23187b109aa 0x2c3a840098cfa 0x1a1400281bf0ce2 0x9bc0bd4005835a) (w 0x1431c400b8816 0x13240d4863a8033 0x1d4200cc0050032 0x119c0028609067a)))) (q (q (q (w 0x36c1b5801901b6 0x16002864f0032 0xbca00cc1b9002d 0x5fa072c5110a76) (w 0x14443f1819309a6 0x5b404684850a32 0x55c016410d88be 0xf44150828c805b)) (q (w 0x1a8c2d841378516 0x16f20a1c4890386 0x16a20a3c4c90386 0x51e0df81470386) (w 0x51c06d81c300d9 0x17020a1c14305de 0x50c1aa846711ae 0x50e24c85210386))) (q (q (w 0x50c2d141478b36 0x5ee205887882af 0x193a0ccc353029d 0x66406d84c90286) (w 0x50c0a3863b02ae 0x190412086428287 0x8e1f58022828f 0x4da0abc08d1075)) (q (w 0x11c201bc031006e 0x22741b280118022 0x54008413786e2 0x5613a83148023) (w 0x66600b846d0ea1 0x1a4a00ac6190029 0x190a0d5c69100aa 0x19120edc0170372))))) (q (q (q (q (w 0xe443c441e7867a 0x79c0cc42158816 0x18ea0f3c0170372 0x15406d82239086) (w 0x5c0dc81db03ce 0x5c0da8199068e 0x76e05f87988333 0xcf405f83ef015d)) (q (w 0x79e0df8642815f 0x1a72057c0af029d 0x1f3c2eb414f8402 0x4d609a83ce8403) (w 0x17ec24481fd03dd 0x1ba403b86bd082a 0x140ef84c90db6 0x2bc06d845f0286))) (q (q (w 0x35409641ef8332 0xf0c18785090a2a 0x86a06ac32502da 0x14f4299851b0e42) (w 0x121404682f50ef6 0x1a4c03b82db064a 0x1d4421c81ef0d22 0x50c002816d0912)) (q (w 0x66405780db08be 0x4d4019412d8696 0x17c441987510872 0x9a427880bb0046) (w 0x140c48489025a 0x190c1e186448067 0x6640a181e5025b 0xd2c0fc80af01b6)))) (q (q (q (w 0x6241a0815b04ae 0x10e424481bf000a 0x4dc2e380330ea2 0xd0421c815b04ca) (w 0x122401981bf0ea2 0xce1a780050312 0xb2c0c681030a55 0x1b442fa8593067a)) (q (w 0x49c0c741358d22 0x31405e813b039a 0x138427684f900ae 0x217412284e30006) (w 0xb7411e813307ea 0xa9417984250852 0x22c06880df026a 0x2c403f80870102))) (q (q (w 0x12241df822f015a 0x1cc01981890002 0x13a4284851503ca 0x2d4288853b09b6) (w 0x6640b680af01b6 0x63a001c143000a 0x2f409d81cd0a02 0x29427180c309da)) (q (w 0x62400080870116 0x142428a81e500e6 0x5b405a851109b6 0x64c016872c80af) (w 0xb7416f801b00ae 0xefc15282f3084a 0x145403981890002 0x2d4288853b0a12)))))) (q (q (q (q (q (w 0x50c002819902da 0x40421d88388037 0xb603f80870bea 0x190c0df869102e2) (w 0xc00d86d1067a 0x2d428884e900e6 0x6640b680af01b6 0x1b6a001c143000a)) (q (w 0x1c9c0df86910992 0x50c05780db0066 0x108c3d581328037 0x122441c838508d2) (w 0x2d428485150066 0x50c002819902da 0x6c19786c100af 0x2bc06d8033014e))) (q (q (w 0x6e001831f0286 0x17cc080843b0ea1 0x1b0402b807f010e 0x2bc06d8033065e) (w 0xc18f8143000a 0x14016814280af 0x37c0f38690805b 0x15c368802d0152)) (q (w 0x13a4001831f0036 0x5b406d80b50a22 0x50c03980af000a 0xd1c3b180038332) (w 0x3842e140038006 0x2c40438049101e 0x6e10f80d10156 0x802016c0330459)))) (q (q (q (w 0x208c160810305b2 0xdc416a838304de 0x66403b803306ca 0x171c19e8143065e) (w 0xb405780db08be 0x79a016c1bf0332 0x17c42e9404986da 0xb6016833d0092)) (q (w 0x1262e684c90bbd 0x12419e800b026d 0xc05780db005a 0x1bb43ef87990007) (w 0x2262001c0af0006 0x1412016c0ab0a16 0x81c09081590056 0x4340c981e303b2))) (q (q (w 0xc1c0c080d503ee 0xefc351869100ee 0xc04019816d0912 0x50c001808d090a) (w 0xae0cc845f000a 0x1324019822d0d1d 0x83c223803a8093 0x102c0bd863b0972)) (q (w 0x140c484890712 0xa942e3403b8992 0xec09b864305b6 0xca40cc800502da) (w 0x52c0a180030092 0x1f8c06580928077 0x145c2738541021a 0xaa02bc253060e))))) (q (q (q (q (w 0xae1d281bf0d32 0x1a6403b813d00ad 0x121418084f50d2a 0xca4264845f011a) (w 0xb6069802c80af 0xec01581bf00ad 0x2bc0cc84990296 0x12426480050066)) (q (w 0x2bc06d81430006 0xee05780da8057 0x144418781df07e5 0x1b6c03b83070c9e) (w 0x50c00184890d46 0xec22f802b000a 0xcc01586cb0332 0x160fe84148007))) (q (q (w 0x4ac015c32511e1 0x1a8c35f833d0d82 0x70c2d781ad0cee 0xce24381b9002e) (w 0xe1429c88bd0e81 0x6fc347802b0d82 0x19dc0198839086e 0xc2d786bf035a)) (q (w 0x6e400b86a30386 0xac46b4033890e 0x70c0df84c10fbe 0x1dcc06d81b9002e) (w 0x1b6a015c033069e 0xd3c3b9802b09ea 0xcc24386a3037e 0xd3c0e981368057)))) (q (q (q (w 0xb6c15285cd11d6 0x1a442d5832500ee 0x5b43ef802b0b52 0x5c35181c30932) (w 0x130424381bf0372 0x11443b980db035a 0xae019834f1072 0x19c433e82970cf5)) (q (w 0x169c33c86810d0a 0x13040d6802b0cfe 0x1a8c01981bf0686 0xae24380030386) (w 0x1cc40a9835901dd 0x7a2019c385057a 0xe1421b8539117a 0x1d0414a83788077))) (q (q (w 0x1acc0e54049842e 0xe141ce40578022 0x89c320833b05a6 0x2ec24782168103) (w 0x20416a837f0127 0x20632082270c1e 0xc19e803b06a9 0x1334119403b890e)) (q (w 0x48c0a382430a22 0x78c3d281d1060e 0x42422e807703b2 0x190c304812d05b6) (w 0x2340b682790c96 0x5c01d864504b6 0x14840da86390e4e 0x192424c821f0352)))))))) (q (q (q (q (q (q (q (w 0xee32080fd0006 0x1d02052c0fd0455 0x10ec21b8591070a 0x4cc09b85c6814f) (w 0x5f4224849f0b22 0x5b405283850102 0x14840da8639002e 0xd0c32383f70352)) (q (w 0x87c01d8279069e 0x3f4321864f0932 0x724401403b890e 0x182419e82bd070a) (w 0x3f4001803b0ca6 0x133c27b85b68077 0xb8c2ad83e68103 0x204a052c4830246))) (q (q (w 0x222c38f40a987a6 0x304057c48f0722 0x2f605f864505ca 0x30621b844905fd) (w 0x217a061c09d10bd 0x31601d865106e6 0xec328886910bd 0x191426281a681ab)) (q (w 0xec32880d501c3 0x19441b5885e81ab 0xc7c40441018076 0x5341ce85a301da) (w 0x14422b8645070a 0x17a431c81010c86 0x3540fe8211041a 0x3142e3803b0ca2)))) (q (q (q (w 0xb541b1885e81ab 0x3541cc82a902a6 0xec32880510c8a 0x40623f855081ab) (w 0x34c08080c30c71 0x3142e3803b0ca2 0x194419a80e08187 0x38606a86430076)) (q (w 0x38405ec0bd10bd 0xec32880d50c86 0x9a426f801481ab 0x30c08288570676) (w 0xcc43228385091e 0x1944028845701da 0x87c1cf80c50076 0x5606a80f50b46))) (q (q (w 0x190c01d80bd0ca1 0x114c06c40bd802a 0x6ec23e81a70112 0xcd41a286450c82) (w 0x5432180bd063e 0xe7c07b85a30b1a 0x194410f80d501ea 0x27a00ac64f0076)) (q (w 0x194a025c0f90096 0xec32280bf0446 0xee01d82228113 0x122c01d85630ca5) (w 0x18ea01dc089067a 0xec3288015115a 0xee0a9814c802b 0x5a044c187002d))))) (q (q (q (q (w 0x6dc00b40bd88e6 0x3160d080168187 0x71206ac117002d 0x1cf400b40d982ee) (w 0x3b60fd801681c3 0x20b207cc445002d 0x5dc385410582ee 0x5e0ce8016822f)) (q (w 0x2203ec17700f9 0x75c375400982ee 0x48e0b6887e8243 0xfd40b7876f0fad) (w 0xac2d14127896a 0x12a095c2790b7e 0x66c18d404b844e 0x1824096c869057a))) (q (q (w 0x4d613c802b0006 0x36c1b5802b0c11 0xb141b9804a8277 0x1cc414a82cf0c1e) (w 0x4ec43482bd0066 0xd0c06d836b026a 0x9e4001834f090e 0x1cc420587e08097)) (q (w 0x27c01a8056826b 0xa540198363070a 0x1cc419d82bd058a 0xaf404c803390d2) (w 0xdac007810b026a 0x105201ac04b0e2a 0x11340a8404b80e6 0x92423a80579102)))) (q (q (q (w 0xda41a280350956 0xd4255806a8133 0x144426d8052813f 0x1cc20a8899040e) (w 0x1c24029c0c703ca 0xadc37b845b0d6e 0x67a063c0f70b2e 0x154c2c084af03ca)) (q (w 0x5ec24f87010a8a 0x31c343820d0d36 0xe742f083f7047a 0x50404786eb059e) (w 0xd141b686f708b6 0x31e255836911b6 0x30425c82c5050d 0x5041678711018e))) (q (q (w 0x236c1a2815f0bfa 0x14c37540c186d2 0x304248848f0d0e 0xb3c1ce80f70b2e) (w 0x17842fe8141056e 0x116c04f836d02be 0x1c2435b88db0dee 0xda41a280350256)) (q (w 0x14c201ac0fd0132 0xac00a4053859e 0x24c029409984f2 0x1642049c385073a) (w 0x1a7204fc2e5066e 0x27c0084007800e 0x10aa04fc36906c2 0x422060c36306de)))))) (q (q (q (q (q (w 0xd8c00840c780aa 0x42630780fd86de 0x2aa09ac385038d 0x1d642a140ab8ed6) (w 0xbd209dc4650eae 0x137429d85831092 0xaa40a6413d8a22 0x17541b986ec8287)) (q (w 0x1baa0a3c1dd03be 0x91c368414b8386 0x56610f806a829b 0x55e12881570cf5) (w 0x13a0adc0bf0dd5 0xdac02b40218042 0x92423a802106d2 0xb0c3874021868a))) (q (q (w 0x9dc14381510882 0x3404f836100a6 0x841b5847506d2 0x361df83450492) (w 0xdac00686f30e01 0x36124847506d2 0xd141b08053051d 0x13ca006c00d0492)) (q (w 0x7408882dd047e 0x1dc07382f505e6 0x22200ec56d0eb2 0x5e40cb402180e2) (w 0xadc008404f8eb2 0x15e1b783630306 0x22629f85070ecd 0xcc1b7840b0021)))) (q (q (q (w 0x146c03740e78e62 0x4042b7857501a6 0x5b4043853f0112 0x115c1ec810080df) (w 0xd8c07340898662 0x446051818901cf 0x54613c802b0ba1 0x56c0a880550f31)) (q (w 0x58602a816082a3 0x446088806902a1 0x16c41a880f502e9 0x39a0a8c16106d6) (w 0x54409541758c4e 0x3d40e081948257 0x9e40ba81510256 0x52088c1890222))) (q (q (w 0xbc020412b82ca 0x1d6429481930306 0x15d42b685730a36 0xcb423f83e501c6) (w 0xadc0b6807f0b7a 0x16bc2d885b908b2 0xbc0778730805f 0x16c408181050b0e)) (q (w 0xdcc1b5811100da 0x1060de8014805f 0xbc0a8c62700d1 0x21841b98104805f) (w 0x4442d7855d0b6a 0x54403685b10b42 0x1d641b5802f063e 0x16bc23f80e30ada))))) (q (q (q (q (w 0xdac0a885b10222 0xbc1f285bc805f 0x239408881510b5e 0x4160df8014805f) (w 0x5461b581db0215 0x4e41b9805b076d 0x184355801f004a 0x7e168805d02d6)) (q (w 0x54408286310ab9 0x9408286f6804b 0x90403b81f0804b 0x42c1c985fc80b7) (w 0x16c408405d86d6 0x200c38081fd0906 0x17641c1805d07de 0x44408586dd0d9a))) (q (q (w 0x94017836b02da 0xac3204025820a 0x941c980688057 0x176249821480b7) (w 0x16e1b5805b0be9 0x16c03783730f01 0x11fc10f84ab07c6 0x94017833308b2)) (q (w 0x1b6a02dc36b0dae 0xdcc3c0806f07ca 0x116423f821f0956 0x1b5c012802f0666) (w 0x7c06c406186d6 0x46c110401f81d6 0x28c00f85cb0b26 0xb1c2ba84eb0932)))) (q (q (q (w 0x1842fa86db07ca 0x4440c4805b0da6 0xbc199847f06d6 0x3c2ae401f804a) (w 0x16e012801f02c2 0x13e2b68241009d 0x1d6402786f102a9 0x15bc2ba856d09d6)) (q (w 0x116423f816d02e6 0xbc02d80770666 0x1894012801f056e 0x7e012811100b6) (w 0xcc403783930be5 0x1dc22c847f0d8e 0x584255821f005e 0x444012836b0d7e))) (q (q (w 0x1574312402f803e 0x1afc30b8161005e 0x4441b58025003e 0xcb42f3401f81fa) (w 0x15f435f40258932 0x46400a4025804a 0x162a00fc01f005f 0x4042f985fb035e)) (q (w 0x2fc090405b88fe 0xdac0d540618032 0xbcc46a85d480d3 0x1b44120807706e6) (w 0x42c0e1806d017e 0x7c034836b0122 0x1562030c06102da 0x182027c56d009e))))))) (q (q (q (q (q (q (w 0x16ca030c0bf03ae 0x154197832d0296 0x5405f806101fe 0x124410986c280ab) (w 0x100425a40618d76 0x1b608a801480d3 0x1cca037c0c50029 0xcf41c2819b0e4a)) (q (w 0x66c07788348123 0x246001833d0122 0x19ea062c3d702dd 0x135a06cc67900a2) (w 0x10c43e640ff84d2 0x6b400a410b8842 0x46600c80148223 0x19ea08dc48711a5))) (q (q (w 0x1e643498203035a 0x540fe811b0bee 0xdac0a685d48273 0x1cb428b875706e6) (w 0x1b8c33d81570906 0x16642d981390006 0x39209cc1110932 0xedc197830f047a)) (q (w 0x4542f686d1028e 0x1541b9836b07fa 0x5424c85990b66 0x19ec0f980990d82) (w 0x4e408d861f0432 0x6600a80190f36 0x5202ac13b0ad9 0x196400a40d581aa)))) (q (q (q (w 0x45600686f681cb 0x5208dc1c30029 0xcfc01d4139834a 0xf6c1f287008077) (w 0x178406f85be828f 0x223443282c681bf 0x53600782348297 0x1cb200cc0bf0031)) (q (w 0x123c112415188fe 0x24e19d809282ab 0x110a091c4650245 0x242d3415788ca) (w 0x5860b380148013 0x520b2c1690029 0xf5c09340158186 0xc08286968187))) (q (q (w 0x10744288190824f 0x9e10f802682cf 0xeba021c0830085 0x20e22f83f9021e) (w 0x1ca202ac0550e51 0x3e4010404f809e 0x35407680170306 0x11bc10f8247024a)) (q (w 0x21402b4021801e 0x35c1ee809b108e 0x8434283f10fd6 0x15ac26e87590aaa) (w 0xcb407185750ada 0x1c1410f86cb03ea 0x21a40ae840508ae 0xb1415b83730bbe))))) (q (q (q (q (w 0x1bfc23d87310022 0x123c1b1836f0d92 0x132c05f81d7070a 0xbac018814c8043) (w 0xc6c14682870046 0xafc010833b0b9e 0xdbc1b18011058a 0x2fc0eb8731091e)) (q (w 0x2f407687608043 0xfd41b985df02ae 0x38c2b6871b018a 0x1cc40ae800f08f6) (w 0x2fc0eb84cb10d2 0x1592018c241065a 0x189401886ff00ba 0x2fc0eb83850d96))) (q (q (w 0xc626580210dea 0x87409f81cf00d1 0x1b24066812d00af 0xdbc1b180b90a72) (w 0xc4084833b0182 0x1b6c10f800f0042 0x1cc40ae84a3070a 0x2fc0eb84cb10d2)) (q (w 0x159c14481068043 0x1a0a018c2eb007a 0x169a01ec695003e 0x1a61ee820d003e) (w 0x11fc34b809d0cfd 0x2cc05c408588f6 0xaf4162833f026a 0x26e05f81d70e62)))) (q (q (q (w 0x1ca402a81e10039 0x19c200ec07508ae 0x34c08083fd00c2 0x5c07685ef0ec2) (w 0x1a3c2e68075003a 0x1574237868b0d32 0x574247800f074e 0xaf415b81f50e62)) (q (w 0x75c4348069010a 0x2200ec457017e 0x1e441d5801f013a 0x10243ac871b05e6) (w 0x8439487810ada 0x27433b4009804a 0xe8c3c88241003e 0x1d841fa849b0ada))) (q (q (w 0xf400480bd01da 0xe140078457003a 0x84042837302ba 0x1a401281f50e62) (w 0x2fc0eb88690136 0x7c04e86788013 0x17407e401d8d22 0x8400e8009007b)) (q (w 0x15a004c0bf03ae 0x128c01d87eb0062 0xb24057815302ba 0xe1429c873101fa) (w 0x30419d80b9019a 0x760498869001e 0xfbc00e812d0065 0x2fc0eb800901fa)))))) (q (q (q (q (q (w 0x474140400986d6 0xa200ec48f070a 0xcd400540218012 0x344080873e8017) (w 0x5b42b781d50452 0x1704344847b00fa 0x87c00487030dbe 0x8a2014c4590042)) (q (w 0x7540f284eb0036 0x5b429f856f0aea 0x1a142de811708f6 0xa426286db0dfe) (w 0x104c095802f0042 0x940fa8021096e 0xffc036807a8037 0xc6010811f0053))) (q (q (w 0x2400384c50d9d 0x4202ac021043e 0x1b6a02bc1550286 0x75c1048051098a) (w 0x6c25f405d8012 0x8402b80550062 0x111c21b81550022 0x1741c2848f0e82)) (q (w 0xc623d804e8037 0x1c0c36f85c10df2 0x16f401886f4809f 0x13c26286db0dfe) (w 0x15400d802f0012 0x8402b802503ea 0x6e010813900ba 0x1d64386807d0305)))) (q (q (q (w 0x115c004849b0ada 0x15ac2aa8125005e 0x1a2423d84570936 0x8400487030dbe) (w 0xbc03b81828063 0x15ac3ac8555024a 0x16f423d849b0ada 0x1c1436d86ff0d0a)) (q (w 0x101401884c508a6 0x8402e803b056e 0x17fc23d814a8063 0x13e38185c10d12) (w 0x16f42fd847b0c69 0x13c26286ff0d0a 0x12fc0fe8211005e 0x2401d83850062))) (q (q (w 0xec012802100ba 0x7d400d802100ba 0x6e010813900aa 0x34407580f700b5) (w 0x5840a440318042 0x12fc11484a9081a 0x22342ff403b897a 0xc401d81fd0422)) (q (w 0x3c03e830f03aa 0x137428d848f070a 0x28423f849b0aea 0x9436f84570b82) (w 0x2402e801b0082 0x24344802f0042 0x22342fd404f8042 0x146c01d81fd0422))))) (q (q (q (q (w 0xc42b7857503aa 0x123c1c2800f0936 0x1dc23f8453004a 0x6c02085bd0db6) (w 0x1a140b6802100ba 0x52201dc04f098a 0x12a4008840d0052 0x12f40f684bf086e)) (q (w 0xbca014c3a5001e 0x1d64274818504fe 0x21c44685170a32 0xa40fe82110bf6) (w 0x15403b803b0c4a 0x1b6c012848f070a 0x17400d80410b7a 0x1314342847f0042))) (q (q (w 0xbc0104025809e 0x18941d28666809f 0x6c027803b004a 0x6e010813900ba) (w 0x82012c00901d1 0x89c25f403b8082 0x147400e82c500ca 0xe1424782e5066a)) (q (w 0x1a2200ec01b0042 0x1a12027c703028a 0x13c26286ff028a 0x740eb80cf0e52) (w 0x2401d80250666 0x8401781f500aa 0x7409c8020803b 0xe741b081ea803b)))) (q (q (q (w 0x1cc0d1803101ba 0x28434485e308fe 0x1fc1c2833506da 0x94199801b025e) (w 0x15401080090082 0x934155403188b2 0xe741b08475074a 0xd742b780d10c4a)) (q (w 0x11fc0b681e500e6 0xc426286850bbe 0xe1419a836d0016 0xccc00d812f00fe) (w 0x2400e8041004a 0x8401780550042 0x8443fc81508017 0x24344802103fa))) (q (q (w 0xee1b480108063 0xc4027c17b0072 0x1a2429f85750a36 0x7400d80090142) (w 0x15400581d7064e 0x74027801a8063 0x22cc1b68304803b 0x14642748041004a)) (q (w 0x12942fd815106ea 0x1a1400e81fd0422 0x6c0108031098a 0x15400581d7064e) (w 0x42005c021005e 0x2a00dc17b0072 0x172005c0210272 0x14a00ec00b0126))))))))) (q (q (q (q (q (q (q (w 0xc61a2839d06c2 0xc41c483810021 0x2c00e803186d2 0x1a340fe8028803b) (w 0x40404387230e06 0x4e4344847f0112 0x1e0436f85ff016e 0x13141c2848f011e)) (q (w 0x24003805d004a 0x11640058279043e 0x3d407580f101a2 0xea01cc021003a) (w 0x1a341d2836110ea 0x17fc2f1857f009a 0x240038025098a 0x3ac0788279043e))) (q (q (w 0x75c010801d01ea 0xbc01c800b013e 0x20f418940078042 0x12f425f84491136) (w 0x12a40724009891e 0x3ea005c4bd0452 0xdc11c401d8106 0x3fc05c802305d6)) (q (w 0x8619d80bb04d2 0x3f2011c1350579 0x1a12012c73101de 0x45436640378222) (w 0xe6380814707a6 0xee03c836b0db9 0x1a1a020c3f70ded 0x11a00fc01f013a)))) (q (q (q (w 0x40c0a040478486 0x6cc44c404d866a 0xd9c027c1e500e6 0x4bc0af831700fe) (w 0xcd4026859707aa 0x178400f87150b7e 0x21c4038028809b 0x96427d87010262)) (q (w 0x11c0c184cf056e 0x14ec20b84190226 0x145c27385270aae 0x4f4212842d05be) (w 0x48c152813b0a22 0x117c35b870902da 0xa638881e500e6 0x48c01480410279))) (q (q (w 0x123c1c281390d0e 0x79402686dd0eaa 0x117c2df85e100e6 0x1b34388801f0e2a) (w 0x165c1ea88008053 0x1d6428a8166808f 0x231a026c4e709ca 0x132029c03f00be)) (q (w 0x2c04081fd0116 0x75416f82410486 0x1d6409d82f505e6 0x1dc0b684e70eae) (w 0xadc4634055801e 0x2264288853b0306 0x7c38a845f0e12 0x1dc3aa81390d0e))))) (q (q (q (q (w 0x14a02bc5bf0dba 0x21c02380ad00b2 0x82c10881610bfa 0x44c02b81d50016) (w 0x1b743aa807700aa 0xe1409c868706da 0x1adc01480f1091e 0x7c38a845f0b7e)) (q (w 0x2e00786cd0d3e 0x5b41d980410265 0x4434382ad0566 0x23c223849f0272) (w 0x29c07885e10092 0xe14010809302aa 0x1a7c00f8715091e 0x27c36e833b0e22))) (q (q (w 0x84a005c00f0016 0x3c0764011801e 0x5e0078016803f 0x60a007c00f0041) (w 0x2ac288808b0a76 0x1d5415b8465048e 0x5b41b580fd0dba 0x16fc03980df0e12)) (q (w 0x8600585e103ba 0xafc1cd816500c5 0x3f401282c90022 0xf541c2878910d2) (w 0x5c4058807f007e 0x1b743aa813b09ce 0x84343849706d6 0x16fc03980df0d9a)))) (q (q (q (w 0x1ac00585e103ba 0x1ac1b9800b043e 0x39c008c00b043e 0x84007812c8043) (w 0x2e00581590022 0x58c0d840118e76 0x3cc36e859708ca 0x8c1b581fd01a2)) (q (w 0x1ac20f872b0076 0x2c19f848f070a 0x1c442f08011043e 0x254012806a8043) (w 0x2c19f80210d0e 0x1aa005c011043e 0x44005821f007a 0x87c1b9806a8017))) (q (q (w 0x2a2005c00b0022 0x4612082f30ede 0x1e4a010c33d0015 0x225c00540238916) (w 0x1d8c00540258042 0xcbc00840298042 0x132434b401180ee 0x1a4400886948077)) (q (w 0x1e4c082803b0992 0x4a2008c48b0006 0x2252008c011020a 0x1a7417986850eda) (w 0x2408282410122 0xe1403b832f0dea 0x442de86db0f26 0xc01280db0052)))))) (q (q (q (q (q (w 0xac010800b0916 0x46c00540098016 0x2600584c10012 0x2e004829f0dd5) (w 0x12a008c0730059 0xdb40bd85e103fa 0x117c00486eb0282 0x1782010c5bf0d0e)) (q (w 0xa60f2802586da 0x86380800b0042 0x146408680c90fc5 0xb6c183877b0f9a) (w 0x23401086dd00ee 0x1bac38486870c5e 0x16fc00480130d9a 0x1a7c09c800b08be))) (q (q (w 0xf2428480b48043 0x220c1b684050bc2 0x4c34f85fd0422 0x841ed825b0016) (w 0x1a1c046816d0d9a 0x1c4400486eb0b7e 0x4c0088024805b 0xa400486eb011a)) (q (w 0x1a1c2df800b005a 0x1b7403b87e48027 0x16fc343808d0026 0x24375800b08be) (w 0x1a7a009c6cd0042 0x4e00980218272 0x178400d81e50009 0xd41b6836900e2)))) (q (q (q (w 0x1c5422f80130b7e 0x1600486eb017e 0xbd40bd84ad0a79 0xc9415285e1026e) (w 0x1436e807705b6 0x1bac05f871508be 0x1a1c2df816d0012 0x72002c0210e02)) (q (w 0x81428a855300ce 0x114284850f0a22 0x79402780b5082a 0x1c405285e10b2e) (w 0x3443a480f101ee 0x1bdc1d08031006a 0x1c2435b800d0072 0x5b41df869f0e22))) (q (q (w 0x14005845f011a 0x16fc00980090dd6 0x43406587e2801b 0x14f429d851b09d6) (w 0xb6c19282f50ef6 0x117c00686dd00ee 0x16fc384808d0016 0x2437580050902)) (q (w 0x140108686800b 0x2e0048026800b 0x7940084005800a 0x1c84277817e801b) (w 0x2b427384e50eae 0x2c39d80048023 0x2e0048018800b 0x1e62009c08d0ddd))))) (q (q (q (q (w 0x2434980050012 0x1400580da8033 0xb84203837c8017 0x62c00683090a92) (w 0x96c00880430c3a 0x1a3c26186970652 0x1c8422f8415011a 0x79403988990a12)) (q (w 0x43ca8003020a 0x64002800b029e 0x3608880048003 0x148400281110001) (w 0x46264800a8003 0x4c342401b8002 0x6c37f86e90d96 0x400280030012))) (q (q (w 0x46c0024001801a 0x264000801b0b7a 0x117c3004001800a 0x4e0828004801b) (w 0x177c00980110b99 0x1a42000c36d0002 0x32009c0010026 0x14093879500ee)) (q (w 0x44400580130032 0x1401580050a42 0x3600880050132 0x1bfc3f783c3006d) (w 0x1b6c0a781df0006 0x2c00486e90002 0x1404c8005001a 0x1c002800d059a)))) (q (q (q (w 0xba001c0150003 0x403740058002 0x1c5419c80228013 0x1c540ad836b000e) (w 0x408c400b800e 0x16fa005c00b001b 0x1a7a001c003000e 0x1c3884011805e)) (q (w 0x4c264800a8027 0x2e00080070022 0x2a008c0050d3d 0x1b72005c0010232) (w 0x40704013800e 0x66000801e802b 0x42000c001002d 0x7fc3884017800e))) (q (q (w 0x34388401b800e 0x1b6c00d86e900a2 0x1c343401b8016 0x34343401d83fe) (w 0x36c38a401f81b2 0x6c01984c90043 0x1b34008800f0146 0x3e0908003000e)) (q (w 0x3c00380050639 0x6e264801a801f 0x4400383730042 0x1340b84021800e) (w 0x7f42fe80870216 0x37c03587ff0002 0x4c46185e1043e 0x8400880a30016))))))) (q (q (q (w 0x123c1c280030eaa 0x3c00580070dd6 0x4c00d80c68003 0x25a007c0010016) (w 0x4180800f000a 0x74000c00d0016 0x24000800b003e 0x400386f68003)) (q (w 0x1c1b587148003 0x28c1df8032800b 0x1c00186eb0e2a 0x178400c80c28017) (w 0x21a4398837302ba 0x14009800b0d9a 0x5400180010dd6 0x2fc00387150946))) (q (q (w 0x562000c0070e2a 0x600480010956 0x1c0438a83ef01f9 0x1c4426480070002) (w 0x3400b800d000e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h20 h64 h92 h110 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1558,(R Z2802 u120 120),(R Z3981 u20 20)⟩,⟨Z515,Z1839,(R u57 Z3013 57),Z4059⟩,⟨(R u21 (R u1 Z847 1) 21),Z2170,Z3521,Z4151⟩,⟨(R Z1312 u28 28),(R u127 (R u112 Z2411 112) 127),Z3877,(R Z1312 u28 28)⟩⟩,⟨⟨(R u65 Z63 65),Z1609,(R u57 Z2918 57),Z4002⟩,⟨Z564,(R u101 (R Z1904 u69 69) 101),(R Z3129 u63 63),Z4077⟩,⟨Z936,Z2225,Z3615,Z936⟩,⟨(R u92 Z1422 92),(R u57 Z2490 57),Z3921,(R u92 Z1422 92)⟩⟩,⟨⟨Z148,Z1726,(R u121 Z2936 121),(R Z4022 u20 20)⟩,⟨Z660,(R u101 Z1988 101),(R (R u127 Z3262 127) u128 128),Z4104⟩,⟨(R u85 Z1062 85),Z2257,Z3718,(R u85 Z1062 85)⟩,⟨(R u92 Z1439 92),Z2604,Z3938,(R u92 Z1439 92)⟩⟩,⟨⟨Z403,Z1788,(R u57 Z2954 57),Z4040⟩,⟨Z805,(R u57 Z2076 57),Z3375,Z4125⟩,⟨Z1182,(R u112 (R u110 Z2356 110) 112),Z3830,Z1182⟩,⟨Z1517,Z2659,Z3958,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1577 u63 63),Z2813,Z3985⟩,⟨Z519,Z1866,(R u121 Z3027 121),Z4063⟩,⟨(R u85 (R u65 Z873 65) 85),Z2192,Z3563,Z4156⟩,⟨Z1341,(R u127 (R u112 Z2416 112) 127),Z3896,Z1341⟩⟩,⟨⟨(R u65 Z71 65),(R Z1656 u128 128),(R u57 Z2924 57),Z4008⟩,⟨(R Z586 u28 28),(R u110 (R u101 Z1933 101) 110),(R u127 (R u121 Z3144 121) 127),Z4083⟩,⟨Z969,Z2232,Z3658,Z969⟩,⟨(R u92 Z1427 92),Z2557,Z3925,(R u92 Z1427 92)⟩⟩,⟨⟨Z159,Z1752,(R u121 Z2940 121),(R Z4027 u20 20)⟩,⟨Z734,(R u101 Z2000 101),(R u64 Z3279 64),Z4109⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u112 Z2262 112),Z3753,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u21 Z1449 21),Z2639,Z3944,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z434 65),Z1799,(R u121 Z2974 121),Z4045⟩,⟨Z811,(R u121 Z2102 121),Z3437,(R Z4129 u120 120)⟩,⟨Z1220,(R u112 (R u110 Z2366 110) 112),Z3854,Z1220⟩,⟨Z1527,(R u37 (R u21 Z2719 21) 37),(R Z3963 u20 20),Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z1589 127),(R u127 Z2852 127),Z3990⟩,⟨Z531,(R u37 Z1882 37),(R u127 (R u121 Z3038 121) 127),Z4068⟩,⟨(R Z906 u20 20),Z2201,Z3569,(R Z4162 u120 120)⟩,⟨(R Z1364 u28 28),(R u127 Z2425 127),Z3903,(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z4012⟩,⟨(R Z591 u28 28),(R u101 Z1938 101),Z3193,Z4092⟩,⟨Z982,Z2239,Z3670,Z982⟩,⟨(R u92 Z1431 92),Z2565,Z3929,(R u92 Z1431 92)⟩⟩,⟨⟨Z182,Z1758,Z2946,(R Z4031 u20 20)⟩,⟨Z777,(R u112 Z2046 112),Z3322,Z4114⟩,⟨(R u85 Z1109 85),(R u112 Z2267 112),Z3776,(R u85 Z1109 85)⟩,⟨(R u85 Z1488 85),(R Z2645 u116 116),Z3949,(R u85 Z1488 85)⟩⟩,⟨⟨Z459,Z1811,(R u121 Z2978 121),Z4050⟩,⟨(R u112 Z819 112),(R Z2138 u46 46),Z3488,Z4142⟩,⟨(R u121 Z1268 121),(R u112 (R u110 Z2370 110) 112),Z3862,(R u121 Z1268 121)⟩,⟨Z1537,(R u101 (R u85 Z2745 85) 101),Z3968,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z1598 127),(R u64 Z2873 64),Z3995⟩,⟨Z554,(R u101 Z1891 101),Z3052,Z4073⟩,⟨Z925,Z2220,Z3578,Z925⟩,⟨(R u92 Z1372 92),(R u112 (R u110 Z2472 110) 112),Z3916,(R u92 Z1372 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2932 121),(R Z4018 u20 20)⟩,⟨Z621,(R u37 Z1969 37),(R (R u127 Z3258 127) u128 128),Z4098⟩,⟨(R u92 Z1029 92),Z2252,Z3712,(R u92 Z1029 92)⟩,⟨(R u92 Z1435 92),(R Z2591 u116 116),Z3934,(R u92 Z1435 92)⟩⟩,⟨⟨Z287,Z1771,(R u57 Z2950 57),Z4036⟩,⟨Z782,Z2064,Z3331,Z4119⟩,⟨(R u85 Z1166 85),(R u110 (R u101 Z2304 101) 110),Z3789,(R u85 Z1166 85)⟩,⟨Z1507,Z2652,Z3954,Z1507⟩⟩,⟨⟨Z478,Z1818,Z2999,Z4054⟩,⟨Z824,(R Z2142 u46 46),Z3500,Z4146⟩,⟨Z1305,(R u110 Z2380 110),Z3868,Z1305⟩,⟨Z1542,Z2771,Z3973,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1559,(R Z2803 u120 120),(R Z3982 u20 20)⟩,⟨Z516,Z1843,(R u57 Z3014 57),Z4060⟩,⟨(R u21 (R u1 Z849 1) 21),Z2187,Z3522,Z4152⟩,⟨(R Z1314 u28 28),(R u112 Z2413 112),Z3879,(R Z1314 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R u64 Z1610 64),(R u57 Z2919 57),Z4004⟩,⟨Z565,(R u37 Z1906 37),(R u127 (R u121 Z3132 121) 127),Z4079⟩,⟨Z954,Z2226,Z3644,Z954⟩,⟨(R u92 Z1424 92),Z2511,(R Z3922 u20 20),(R u92 Z1424 92)⟩⟩,⟨⟨Z150,Z1727,(R u121 Z2937 121),(R Z4023 u20 20)⟩,⟨(R Z694 u46 46),(R u101 Z1995 101),(R u127 Z3263 127),Z4106⟩,⟨(R u85 Z1066 85),Z2258,Z3721,(R u85 Z1066 85)⟩,⟨(R u92 Z1440 92),Z2615,Z3940,(R u92 Z1440 92)⟩⟩,⟨⟨Z404,Z1796,(R u57 Z2955 57),Z4042⟩,⟨Z806,(R u57 Z2080 57),Z3408,Z4126⟩,⟨Z1202,(R u112 (R u110 Z2358 110) 112),Z3833,Z1202⟩,⟨Z1518,Z2661,Z3959,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u127 Z1583 127),(R u127 Z2849 127),Z3986⟩,⟨Z520,(R Z1868 u116 116),(R u121 Z3028 121),Z4065⟩,⟨(R u85 (R u65 Z875 65) 85),Z2193,Z3564,Z4157⟩,⟨Z1358,(R u112 Z2417 112),Z3897,Z1358⟩⟩,⟨⟨Z88,Z1659,(R u57 Z2925 57),(R Z4009 u120 120)⟩,⟨(R Z588 u28 28),(R u101 Z1934 101),Z3158,Z4084⟩,⟨Z971,Z2233,Z3663,Z971⟩,⟨(R u92 Z1428 92),Z2560,Z3926,(R u92 Z1428 92)⟩⟩,⟨⟨Z174,Z1754,(R u121 Z2941 121),(R Z4028 u20 20)⟩,⟨Z743,Z2011,(R u64 Z3282 64),(R Z4110 u120 120)⟩,⟨(R u21 Z1081 21),Z2263,Z3756,(R u21 Z1081 21)⟩,⟨(R u21 Z1452 21),(R Z2641 u116 116),Z3945,(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z441 65),Z1800,(R u121 Z2975 121),(R Z4046 u120 120)⟩,⟨(R u112 Z813 112),(R u121 Z2106 121),Z3439,Z4130⟩,⟨Z1225,(R u112 (R u110 Z2367 110) 112),Z3858,Z1225⟩,⟨Z1529,(R u37 (R u21 Z2720 21) 37),Z3964,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z1592 127),(R Z2855 u120 120),Z3991⟩,⟨Z547,(R u37 (R Z1888 u5 5) 37),(R u121 Z3039 121),Z4069⟩,⟨Z920,Z2217,Z3570,(R Z4163 u120 120)⟩,⟨(R Z1365 u28 28),(R u127 Z2427 127),Z3907,(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2929 57),Z4013⟩,⟨(R u92 Z597 92),(R u110 (R u101 Z1939 101) 110),(R u110 Z3204 110),(R Z4095 u120 120)⟩,⟨Z983,Z2243,Z3707,Z983⟩,⟨(R u92 Z1432 92),(R Z2588 u116 116),Z3930,(R u92 Z1432 92)⟩⟩,⟨⟨Z261,Z1760,(R u57 Z2947 57),(R Z4032 u20 20)⟩,⟨Z778,(R u112 Z2048 112),Z3325,Z4116⟩,⟨(R u85 Z1111 85),(R u112 Z2268 112),Z3780,(R u85 Z1111 85)⟩,⟨Z1496,Z2648,Z3950,Z1496⟩⟩,⟨⟨Z471,Z1813,(R u121 Z2979 121),Z4051⟩,⟨(R u112 Z821 112),(R Z2139 u46 46),Z3491,Z4143⟩,⟨(R u121 Z1274 121),(R u112 (R u110 Z2371 110) 112),Z3863,(R u121 Z1274 121)⟩,⟨Z1539,(R u101 (R u85 Z2746 85) 101),Z3969,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z1599 127),Z2882,Z3996⟩,⟨Z556,(R u101 Z1894 101),(R Z3076 u28 28),Z4074⟩,⟨Z927,Z2221,Z3579,Z927⟩,⟨(R u92 Z1373 92),(R u112 (R u110 Z2474 110) 112),Z3918,(R u92 Z1373 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2933 121),(R Z4019 u20 20)⟩,⟨Z622,(R u101 Z1985 101),(R (R u127 Z3259 127) u128 128),Z4099⟩,⟨(R u21 Z1050 21),(R u112 Z2254 112),Z3713,(R u21 Z1050 21)⟩,⟨(R u92 Z1436 92),Z2592,Z3935,(R u92 Z1436 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1773,(R u57 Z2951 57),Z4037⟩,⟨Z783,(R u57 Z2067 57),Z3337,(R Z4120 u120 120)⟩,⟨(R u85 Z1168 85),(R u110 (R u101 Z2307 101) 110),Z3792,(R u85 Z1168 85)⟩,⟨Z1511,Z2653,Z3955,Z1511⟩⟩,⟨⟨Z495,Z1821,(R u57 Z3001 57),Z4055⟩,⟨Z830,(R Z2143 u46 46),Z3505,Z4148⟩,⟨(R Z1309 u28 28),Z2382,Z3870,(R Z1309 u28 28)⟩,⟨Z1544,Z2796,(R Z3977 u120 120),Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1565,Z2806,Z3983⟩,⟨Z517,Z1844,(R u57 Z3015 57),(R Z4061 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2188,Z3524,(R Z4154 u120 120)⟩,⟨(R u92 Z1325 92),(R u127 (R u112 Z2414 112) 127),Z3881,(R u92 Z1325 92)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1627 u28 28),(R u57 Z2921 57),Z4006⟩,⟨Z570,(R u37 Z1915 37),(R u121 Z3138 121),Z4081⟩,⟨Z956,Z2227,Z3649,Z956⟩,⟨(R u92 Z1425 92),(R u121 Z2516 121),Z3923,(R u92 Z1425 92)⟩⟩,⟨⟨Z152,Z1732,(R u121 Z2938 121),(R Z4024 u20 20)⟩,⟨(R Z696 u46 46),(R u101 Z1996 101),(R u64 Z3275 64),Z4107⟩,⟨(R u85 Z1068 85),(R u112 Z2260 112),Z3722,(R u85 Z1068 85)⟩,⟨(R u92 Z1444 92),Z2616,Z3941,(R u92 Z1444 92)⟩⟩,⟨⟨Z405,Z1797,(R u57 Z2956 57),Z4043⟩,⟨(R u112 Z807 112),(R u121 Z2093 121),Z3432,Z4127⟩,⟨Z1213,(R u112 (R u110 Z2359 110) 112),Z3835,Z1213⟩,⟨Z1519,Z2664,Z3961,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z1586 127),(R u127 Z2850 127),Z3987⟩,⟨Z522,(R Z1869 u116 116),(R u127 (R u121 Z3036 121) 127),Z4066⟩,⟨Z883,Z2194,Z3566,Z4158⟩,⟨(R Z1362 u28 28),(R u127 (R u112 Z2418 112) 127),(R Z3900 u20 20),(R Z1362 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),(R Z4010 u120 120)⟩,⟨(R Z589 u28 28),(R u110 (R u101 Z1936 101) 110),(R u64 Z3162 64),Z4087⟩,⟨Z972,Z2237,Z3665,Z972⟩,⟨(R u92 Z1429 92),Z2562,Z3927,(R u92 Z1429 92)⟩⟩,⟨⟨Z176,Z1755,(R u121 Z2942 121),(R Z4029 u20 20)⟩,⟨Z756,Z2030,Z3319,Z4111⟩,⟨(R u21 Z1086 21),Z2265,Z3763,(R u21 Z1086 21)⟩,⟨(R u21 Z1461 21),(R Z2642 u116 116),Z3946,(R u21 Z1461 21)⟩⟩,⟨⟨(R u65 Z447 65),Z1801,(R u121 Z2976 121),Z4047⟩,⟨(R u112 Z816 112),Z2112,Z3445,Z4131⟩,⟨(R u57 Z1239 57),(R u112 (R u110 Z2368 110) 112),Z3859,(R u57 Z1239 57)⟩,⟨Z1530,(R u101 (R u85 Z2736 85) 101),Z3965,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z1595 127),Z2862,Z3992⟩,⟨Z548,(R u101 Z1889 101),(R u121 Z3040 121),Z4071⟩,⟨Z922,Z2218,Z3572,Z4165⟩,⟨(R Z1366 u28 28),(R u112 (R u110 Z2462 110) 112),(R Z3914 u120 120),(R Z1366 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2930 121),Z4014⟩,⟨Z613,(R u101 Z1941 101),(R Z3206 u128 128),(R Z4096 u120 120)⟩,⟨(R u92 Z1023 92),(R u112 Z2250 112),Z3708,(R u92 Z1023 92)⟩,⟨(R u92 Z1433 92),(R Z2589 u116 116),Z3932,(R u92 Z1433 92)⟩⟩,⟨⟨Z262,Z1763,(R u57 Z2948 57),Z4034⟩,⟨Z779,(R u112 Z2052 112),Z3327,Z4117⟩,⟨(R u85 Z1112 85),Z2269,Z3784,(R u85 Z1112 85)⟩,⟨Z1500,Z2649,Z3951,Z1500⟩⟩,⟨⟨Z472,Z1814,(R u121 Z2980 121),Z4052⟩,⟨(R u112 Z822 112),(R Z2140 u46 46),Z3493,(R Z4144 u120 120)⟩,⟨(R u121 Z1280 121),(R u110 Z2372 110),Z3864,(R u121 Z1280 121)⟩,⟨Z1540,Z2753,Z3970,Z1540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1600,(R u57 Z2914 57),Z3997⟩,⟨Z558,(R u101 Z1895 101),(R (R Z3099 u116 116) u128 128),(R Z4075 u120 120)⟩,⟨Z929,Z2222,Z3602,Z929⟩,⟨Z1393,(R (R u112 Z2486 112) u128 128),Z3919,Z1393⟩⟩,⟨⟨Z139,Z1712,(R u121 Z2934 121),(R Z4020 u20 20)⟩,⟨(R Z644 u5 5),(R u101 Z1986 101),(R (R u127 Z3260 127) u128 128),Z4100⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2255 112),Z3715,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1437 92),(R Z2593 u116 116),(R Z3936 u120 120),(R u92 Z1437 92)⟩⟩,⟨⟨Z335,Z1775,(R u57 Z2952 57),Z4038⟩,⟨Z788,(R u57 Z2070 57),Z3339,Z4121⟩,⟨(R u85 Z1170 85),(R u110 (R u101 Z2311 101) 110),Z3823,(R u85 Z1170 85)⟩,⟨Z1512,Z2655,Z3956,Z1512⟩⟩,⟨⟨Z496,Z1828,(R u57 Z3002 57),Z4057⟩,⟨(R u21 (R u1 Z836 1) 21),Z2152,Z3517,Z4149⟩,⟨(R Z1310 u28 28),(R (R Z2406 u48 48) u63 63),Z3875,(R Z1310 u28 28)⟩,⟨Z1553,Z2797,Z3978,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1570,Z2812,Z3984⟩,⟨Z518,(R Z1865 u116 116),(R u127 (R u121 Z3026 121) 127),Z4062⟩,⟨(R u85 (R u65 Z868 65) 85),Z2191,Z3525,(R Z4155 u120 120)⟩,⟨Z1339,(R u112 Z2415 112),Z3895,Z1339⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1638 92),(R u57 Z2922 57),Z4007⟩,⟨Z574,(R u101 Z1932 101),(R u127 (R u121 Z3143 121) 127),Z4082⟩,⟨(R Z959 u20 20),Z2231,Z3653,(R Z959 u20 20)⟩,⟨(R u92 Z1426 92),Z2541,Z3924,(R u92 Z1426 92)⟩⟩,⟨⟨Z156,Z1750,(R u121 Z2939 121),(R Z4026 u20 20)⟩,⟨(R Z697 u46 46),(R u101 Z1998 101),(R u64 Z3277 64),Z4108⟩,⟨(R u85 Z1073 85),(R u112 Z2261 112),Z3724,(R u85 Z1073 85)⟩,⟨(R u92 Z1446 92),Z2619,(R Z3943 u20 20),(R u92 Z1446 92)⟩⟩,⟨⟨Z429,Z1798,(R u121 Z2973 121),Z4044⟩,⟨(R u112 Z810 112),(R u121 Z2100 121),Z3433,Z4128⟩,⟨Z1219,(R u110 Z2361 110),Z3840,Z1219⟩,⟨Z1524,(R u37 (R u21 Z2710 21) 37),Z3962,Z1524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z1588 127),Z2851,Z3988⟩,⟨Z525,(R Z1870 u116 116),(R u127 (R u121 Z3037 121) 127),Z4067⟩,⟨Z901,Z2195,Z3568,Z4159⟩,⟨(R Z1363 u28 28),(R u127 Z2420 127),Z3901,(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z4011⟩,⟨(R Z590 u28 28),(R u101 Z1937 101),(R Z3183 u46 46),Z4090⟩,⟨Z980,Z2238,Z3668,Z980⟩,⟨(R u92 Z1430 92),Z2563,Z3928,(R u92 Z1430 92)⟩⟩,⟨⟨Z177,Z1757,(R u121 Z2945 121),(R (R Z4030 u20 20) u120 120)⟩,⟨Z774,(R u112 Z2042 112),Z3321,Z4112⟩,⟨(R u85 Z1107 85),(R u112 Z2266 112),Z3774,(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),(R Z2644 u116 116),Z3947,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1808,(R u121 Z2977 121),Z4048⟩,⟨Z817,Z2117,Z3456,Z4141⟩,⟨(R u121 Z1265 121),(R u112 (R u110 Z2369 110) 112),Z3861,(R u121 Z1265 121)⟩,⟨Z1533,(R u101 (R u85 Z2742 85) 101),Z3966,Z1533⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u127 Z1597 127),(R u64 Z2870 64),Z3994⟩,⟨Z551,(R u101 Z1890 101),(R u121 Z3041 121),Z4072⟩,⟨Z924,Z2219,Z3574,Z924⟩,⟨(R u92 Z1368 92),(R u112 (R u110 Z2465 110) 112),Z3915,(R u92 Z1368 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2931 121),(R Z4017 u20 20)⟩,⟨Z619,Z1958,(R u127 Z3252 127),Z4097⟩,⟨(R u92 Z1026 92),Z2251,Z3710,(R u92 Z1026 92)⟩,⟨(R u92 Z1434 92),(R Z2590 u116 116),Z3933,(R u92 Z1434 92)⟩⟩,⟨⟨(R Z270 u5 5),Z1765,(R u57 Z2949 57),Z4035⟩,⟨Z780,(R u112 Z2055 112),Z3328,Z4118⟩,⟨(R u21 Z1140 21),Z2273,Z3786,(R u21 Z1140 21)⟩,⟨Z1506,Z2650,Z3953,Z1506⟩⟩,⟨⟨Z475,Z1817,(R u121 Z2981 121),Z4053⟩,⟨(R u112 Z823 112),Z2141,Z3495,Z4145⟩,⟨Z1288,(R u110 Z2374 110),Z3866,Z1288⟩,⟨Z1541,Z2764,Z3971,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1606,(R u57 Z2917 57),Z3998⟩,⟨Z559,(R u101 Z1898 101),Z3105,Z4076⟩,⟨Z930,Z2223,Z3610,Z930⟩,⟨(R u92 Z1421 92),Z2488,Z3920,(R u92 Z1421 92)⟩⟩,⟨⟨Z141,Z1723,(R u121 Z2935 121),(R Z4021 u20 20)⟩,⟨Z647,(R u101 Z1987 101),(R (R u127 Z3261 127) u128 128),Z4103⟩,⟨(R u85 Z1060 85),(R u112 Z2256 112),Z3716,(R u85 Z1060 85)⟩,⟨(R u92 Z1438 92),Z2594,Z3937,(R u92 Z1438 92)⟩⟩,⟨⟨Z400,Z1787,(R u57 Z2953 57),Z4039⟩,⟨Z789,(R u57 Z2074 57),Z3341,Z4122⟩,⟨(R u85 Z1171 85),(R u101 Z2320 101),Z3829,(R u85 Z1171 85)⟩,⟨Z1513,Z2658,(R Z3957 u120 120),Z1513⟩⟩,⟨⟨Z512,Z1834,(R u57 Z3003 57),Z4058⟩,⟨(R u21 (R u1 Z842 1) 21),Z2167,Z3519,(R Z4150 u120 120)⟩,⟨(R Z1311 u28 28),(R u112 Z2409 112),Z3876,(R Z1311 u28 28)⟩,⟨Z1554,Z2798,Z3979,Z1554⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
