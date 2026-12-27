import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 14430027926) (lf 3227975)) (node (lf 927837191354310790) (lf 12953510057) (lf 7315726435) (lf 3375485)) (node (lf 10330573011789929414664) (lf 565253) (lf 140203907735727) (lf 117658348077086)) (node (lf 123708011454617) (lf 6375989319) (lf 3260675) (lf 1597632))) (node (node (lf 4630618117) (lf 12819226767) (lf 14967070875) (lf 3490133)) (node (lf 29139004465171) (lf 4094124085) (lf 108203214782563297027211302) (lf 92368640737296)) (node (lf 981886983818403986) (lf 127008023060679) (lf 132507124760752) (lf 13422362659)) (node (lf 3557072901) (lf 62127843418185) (lf 3408153) (lf 15436636262))) (node (node (lf 10134610055) (lf 106114751766697) (lf 105785658228184424664121374) (lf 3539297)) (node (lf 47830836387863) (lf 11732696719070832476190) (lf 62129453998121) (lf 100065759117336)) (node (lf 105014032031895) (lf 99135754527527676485861384) (lf 7986798679) (lf 109962437656616)) (node (lf 127005875314855) (lf 123709085556881) (lf 3375401) (lf 15772336214))) (node (node (lf 110510650499207) (lf 1387141674136125476) (lf 1843297) (lf 3408241)) (node (lf 118207768879239) (lf 12953559217) (lf 132507057627309) (lf 12886179868)) (node (lf 88521357631633) (lf 5436448837) (lf 14093884496544902529086) (lf 876596)) (node (lf 11879653513) (lf 1531272257321074708) (lf 3391797) (lf 11879653513)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 5973401673) (lf 3424585)) (node (lf 44533509398537) (lf 1581225) (lf 7315726373) (lf 3473789)) (node (lf 10268893321) (lf 1630279) (lf 9372026984762365821102) (lf 131951999451166)) (node (lf 319523) (lf 14966989007) (lf 3416479) (lf 15436611686))) (node (node (lf 13221568645) (lf 26941189333009) (lf 1826911) (lf 3424599)) (node (lf 29138736029701) (lf 4094009373) (lf 130857387475110) (lf 9664225296)) (node (lf 10478020865789331144716) (lf 127008023044231) (lf 974931) (lf 15033720928)) (node (lf 1368103) (lf 62127843385361) (lf 3522841) (lf 16107724912))) (node (node (lf 13356032135) (lf 132503030833297) (lf 123710025162959) (lf 3457381)) (node (lf 47832446984211) (lf 106115691307167) (lf 876643) (lf 109961363914776)) (node (lf 8191075032088930599054) (lf 114362699776136) (lf 1007707) (lf 11275165736)) (node (lf 8486322024707295297670) (lf 132505178546321) (lf 3506473) (lf 15033262176))) (node (node (lf 110511187435657) (lf 1387141674136010772) (lf 1585320401457250336) (lf 3506545)) (node (lf 118209782145171) (lf 565315) (lf 1957999) (lf 123155772080156)) (node (lf 106113677910169) (lf 7315496973) (lf 115457101795695841518534718) (lf 12886392886)) (node (lf 10994736881380318609442) (lf 52232775720983) (lf 3522869) (lf 10994736881380318609442)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 48934106505241) (lf 3244363)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 1603338648525766692) (lf 3383707)) (node (lf 17044376608787) (lf 47833655336967) (lf 13577312605488510992464) (lf 426019)) (node (lf 1368227) (lf 13893165199) (lf 3547567) (lf 17047224446))) (node (node (lf 2617319431) (lf 62125695639569) (lf 69825498701911) (lf 3211615)) (node (lf 3556941829) (lf 1564735) (lf 7047274569) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 1646665) (lf 1007667) (lf 1925283)) (node (lf 56628540153895) (lf 132505178595529) (lf 3440925) (lf 123158724870216))) (node (node (lf 40134925950983) (lf 8855234388183685070992) (lf 123710025097375) (lf 3408231)) (node (lf 84023517438318590189256710) (lf 140200551866527) (lf 1941613) (lf 10201423896)) (node (lf 18144022470681) (lf 1679555) (lf 8255283261) (lf 12214255668)) (node (lf 26940786663433) (lf 745555) (lf 3244331) (lf 15435915366))) (node (node (lf 86321394720901) (lf 11437512784544503578662) (lf 123710025113761) (lf 3424627)) (node (lf 7895918115861830975622) (lf 1614019) (lf 69826572574767) (lf 10940039198)) (node (lf 123708011454623) (lf 14832738501) (lf 17114579134) (lf 117659958689846)) (node (lf 1532079) (lf 103367511432038939215151126) (lf 3473719) (lf 1532079)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 53332287234073) (lf 3375445)) (node (lf 82814444134824463330082835) (lf 12685107355) (lf 108203214782563847118798918) (lf 3506559)) (node (lf 102815008792731) (lf 98530627489893313900199942) (lf 13577312605488242360368) (lf 1572899)) (node (lf 29139809902597) (lf 1712209) (lf 3244301) (lf 14362894422))) (node (node (lf 4765048839) (lf 132503030849705) (lf 69825364451415) (lf 3440993)) (node (lf 30238247673875) (lf 34638307647519) (lf 57731273269289) (lf 10200834072)) (node (lf 86441664369572614550798358) (lf 99135164195684672269221896) (lf 13651140118577370775602) (lf 100066832859176)) (node (lf 88858040197222780681601030) (lf 123709085556937) (lf 3326241) (lf 139651399532616))) (node (node (lf 40133852274697) (lf 3959873587) (lf 140202699579599) (lf 3539303)) (node (lf 118207768879251) (lf 7084410014100092207262) (lf 7584194637) (lf 86871887822876)) (node (lf 18143888220177) (lf 1925327) (lf 208915397443644) (lf 13422362676)) (node (lf 10920940892388331929608) (lf 5973254165) (lf 3457327) (lf 16107044971))) (node (node (lf 87420906365063) (lf 12819292327) (lf 1013431976714698912) (lf 3252619)) (node (lf 18143619751945) (lf 5167980613) (lf 140203907735783) (lf 12886196254)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 3187075) (lf 15772074038)) (node (lf 4094042157) (lf 122609976533143) (lf 3211583) (lf 4094042157))))) (node (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 122060220711062) (lf 3342663)) (node (lf 1187857) (lf 1581239) (lf 7315677253) (lf 3391869)) (node (lf 10330573015638421454856) (lf 112713432342661) (lf 140203773452495) (lf 123155906297886)) (node (lf 123708011454609) (lf 7449731143) (lf 3293443) (lf 13423345736))) (node (node (lf 2483200005) (lf 16040583343) (lf 122060556427418) (lf 3539285)) (node (lf 3556941843) (lf 33538661785629) (lf 131407143297191) (lf 9664102416)) (node (lf 981886983952621714) (lf 118210990497927) (lf 132506990543024) (lf 13423108168)) (node (lf 95119098552453) (lf 62128917192781) (lf 3424537) (lf 1925187))) (node (node (lf 13355835527) (lf 132503030833321) (lf 123710025195735) (lf 3375461)) (node (lf 30238247673863) (lf 140200686117051) (lf 1925227) (lf 12886147096)) (node (lf 122606218076311) (lf 114362699792580) (lf 7986798647) (lf 117659019165736)) (node (lf 127005875364007) (lf 132505178579089) (lf 3408169) (lf 131955757547606))) (node (node (lf 84122371432581) (lf 1387141674136125460) (lf 1585320401457315920) (lf 3441009)) (node (lf 118209782161559) (lf 12953460897) (lf 131957302051020) (lf 10469531676)) (node (lf 106113677910173) (lf 7315529805) (lf 14093884496544902398014) (lf 1925172)) (node (lf 792726454291169416) (lf 186922480205844) (lf 3424565) (lf 792726454291169416)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 5973401625) (lf 3457353)) (node (lf 7674566190327676371080) (lf 1581209) (lf 7315431461) (lf 3506557)) (node (lf 10805780617) (lf 47834058006599) (lf 9372022478413690945710) (lf 139648580960286)) (node (lf 417827) (lf 16040730831) (lf 3449251) (lf 1572971))) (node (node (lf 13221601413) (lf 62125695688745) (lf 69825498701915) (lf 3473751)) (node (lf 1677893637) (lf 11658617006051033448476) (lf 15503769766) (lf 109960827043856)) (node (lf 10478020867438799912972) (lf 7896134315035445444742) (lf 974899) (lf 15435874339)) (node (lf 30239724216359) (lf 62128917192721) (lf 3244315) (lf 17046683715))) (node (node (lf 1122313) (lf 132504104607913) (lf 140202833862871) (lf 3506533)) (node (lf 30238650327047) (lf 140200686117039) (lf 1007723) (lf 117657945423896)) (node (lf 8191210140627843104918) (lf 745551) (lf 1007675) (lf 15771959336)) (node (lf 1384489) (lf 132506252353681) (lf 3522857) (lf 15772418144))) (node (node (lf 110512261177481) (lf 1499191) (lf 12986944728738332016672) (lf 3539313)) (node (lf 118208171532423) (lf 581699) (lf 69826572574823) (lf 126454307012636)) (node (lf 123705863954585) (lf 14027432133) (lf 140203773386943) (lf 12214362166)) (node (lf 1433773) (lf 52232641372183) (lf 3359031) (lf 1433773)))) (node (node (node (lf 1597587) (lf 4228243471) (lf 6510288969) (lf 3293515)) (node (lf 1543675923) (lf 4094124083) (lf 1603340847951675428) (lf 3408255)) (node (lf 32437673631771) (lf 56629748359175) (lf 13577312605488510992432) (lf 1335348)) (node (lf 1351717) (lf 16040845519) (lf 3383707) (lf 13422362691))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 53332690001951) (lf 3318163)) (node (lf 85771907383428) (lf 34638576148511) (lf 7047274537) (lf 139647641436176)) (node (lf 1302559) (lf 44535120453701) (lf 811091) (lf 16107462768)) (node (lf 56627600613383) (lf 132506252353743) (lf 3490077) (lf 126457259802696))) (node (node (lf 22541666164741) (lf 3691421747) (lf 140202833862815) (lf 3424615)) (node (lf 84023517546408279781031942) (lf 105015642808479) (lf 925805) (lf 15771828248)) (node (lf 18144022437905) (lf 1794253) (lf 25502367852) (lf 1572916)) (node (lf 10920688686960707141640) (lf 679955) (lf 3260715) (lf 15772467302))) (node (node (lf 95118293082253) (lf 11437512784544503578646) (lf 123709958095056) (lf 3473779)) (node (lf 1253401) (lf 1630403) (lf 69826438291535) (lf 92369580261406)) (node (lf 88521223381137) (lf 15906480325) (lf 140203706269886) (lf 123157516910646)) (node (lf 1925295) (lf 103367511405016791359471638) (lf 3506487) (lf 1925295)))) (node (node (node (lf 2483101701) (lf 16040468655) (lf 8255135771) (lf 3391829)) (node (lf 10403111059) (lf 12819325083) (lf 108203214782563847118798886) (lf 3539327)) (node (lf 120407194837147) (lf 98531217785703672605851654) (lf 13577312604388730732592) (lf 1573027)) (node (lf 3557105701) (lf 53331750412361) (lf 3358995) (lf 15033172035))) (node (node (lf 9597689991) (lf 106114751783057) (lf 52232909938719) (lf 3473761)) (node (lf 47830433718291) (lf 69823216672815) (lf 7584161865) (lf 10939990040)) (node (lf 88521357615255) (lf 99135754491495030974873608) (lf 8523800679) (lf 12886278184)) (node (lf 88859811084653856798556166) (lf 132505178579145) (lf 3211559) (lf 123159664394326))) (node (node (lf 40134926016521) (lf 3691405331) (lf 122609976598687) (lf 3285391)) (node (lf 87421443301511) (lf 12953575613) (lf 7584194605) (lf 92369446043676)) (node (lf 53328528777241) (lf 1794243) (lf 25502253116) (lf 14362001460)) (node (lf 10920940892388331913224) (lf 186922882973764) (lf 3178801) (lf 16108052592))) (node (node (lf 96217938927759) (lf 12819292311) (lf 123709957996704) (lf 3449251)) (node (lf 10330320810210796666888) (lf 598085) (lf 132507192058063) (lf 10603749406)) (node (lf 123705863938193) (lf 5436465223) (lf 3195139) (lf 131953610063926)) (node (lf 7315267629) (lf 14899929286) (lf 3277119) (lf 7315267629))))) (node (node (node (node (lf 1204357) (lf 1433647) (lf 122060220711062) (lf 3375433)) (node (lf 26940249612297) (lf 1499305) (lf 7315677221) (lf 3416479)) (node (lf 10330573015638421438472) (lf 109964384813188) (lf 140203773452463) (lf 126454441230366)) (node (lf 7084274890716363292816) (lf 7449862223) (lf 3326211) (lf 14362869846))) (node (node (lf 4630683653) (lf 16040452239) (lf 123709890977949) (lf 3359063)) (node (lf 29139004497941) (lf 4094074925) (lf 15973802182) (lf 100065222246416)) (node (lf 1286173) (lf 127007083520135) (lf 1007735) (lf 14362001443)) (node (lf 92370051022980) (lf 62128917192777) (lf 3473689) (lf 1597547))) (node (node (lf 11208417415) (lf 106114751766673) (lf 140202833862875) (lf 3391845)) (node (lf 47830433718279) (lf 106115691372703) (lf 893035) (lf 10201096216)) (node (lf 105014031999119) (lf 110514207752328) (lf 7986667575) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 3424553) (lf 139652339056726))) (node (node (lf 110510650499205) (lf 1387137825643986964) (lf 12986944728738332016672) (lf 3457393)) (node (lf 100615985488019) (lf 869299194305052832) (lf 131957302050988) (lf 109961632350236)) (node (lf 123705863954589) (lf 7315497029) (lf 14093884496544365527102) (lf 16107044916)) (node (lf 483373) (lf 186922882859028) (lf 3473717) (lf 483373)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 53332287348809) (lf 3490121)) (node (lf 7674638247921714299016) (lf 1384601) (lf 1603340847951921220) (lf 3539325)) (node (lf 720660063086346376) (lf 56630151028807) (lf 1974385) (lf 11274616867)) (node (lf 811043) (lf 14966972615) (lf 3482023) (lf 1925312))) (node (node (lf 13221666949) (lf 26941055115281) (lf 53332690034719) (lf 3490135)) (node (lf 3556974613) (lf 106115557187741) (lf 130857387475110) (lf 117657408552976)) (node (lf 121506840682651) (lf 8486430125394151096454) (lf 1007715) (lf 15436374118)) (node (lf 56628003282983) (lf 101553901283135817486237712) (lf 3277083) (lf 17047249022))) (node (node (lf 22541666164743) (lf 132503030800529) (lf 123710025162911) (lf 3539301)) (node (lf 47832447049751) (lf 140200686117023) (lf 1941739) (lf 123155503644696)) (node (lf 8191210140627843072142) (lf 12175328519692063703106) (lf 8523833435) (lf 131952670539816)) (node (lf 26940786663461) (lf 8855378520966094717072) (lf 3162411) (lf 131956428636256))) (node (node (lf 6198790635083801870468) (lf 34638307581975) (lf 1585320401054597152) (lf 3359091)) (node (lf 118209782210711) (lf 680003) (lf 62129856897103) (lf 131951865233436)) (node (lf 106113677910161) (lf 14832771277) (lf 17114710238) (lf 13087719478)) (node (lf 1532077) (lf 103367511432038939215151174) (lf 3408183) (lf 1532077)))) (node (node (node (lf 873787397950718084) (lf 7449600047) (lf 6510288921) (lf 3342667)) (node (lf 1812127763) (lf 4228341787) (lf 1892455) (lf 3441023)) (node (lf 50029859676187) (lf 56630687948871) (lf 111225344864161882050265136) (lf 12214255651)) (node (lf 29140078370853) (lf 14966972559) (lf 3178761) (lf 13423370312))) (node (node (lf 2617434119) (lf 11216124826914795126800) (lf 69825498701903) (lf 3375457)) (node (lf 1237015) (lf 69823216705591) (lf 62129454243913) (lf 85772107743256)) (node (lf 52231030448159) (lf 40136939708425) (lf 811059) (lf 17046986878)) (node (lf 56628540203047) (lf 123709085573265) (lf 3522845) (lf 13422649416))) (node (node (lf 40133852209157) (lf 3959857203) (lf 140202699612375) (lf 3457383)) (node (lf 87421443301523) (lf 140200551833759) (lf 7584194637) (lf 131951596797976)) (node (lf 53328528793625) (lf 1695939) (lf 208915397443644) (lf 548916)) (node (lf 10920940892388331929636) (lf 6107619411) (lf 3309867) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 11437512780695877238806) (lf 1013431976714698912) (lf 3506547)) (node (lf 18143619768341) (lf 1613893) (lf 69826438291503) (lf 10603626526)) (node (lf 106113677893785) (lf 13758931085) (lf 140203706269886) (lf 126456051843126)) (node (lf 1053944579064430754) (lf 103367511432038939215052822) (lf 3522871) (lf 1053944579064430754)))) (node (node (node (lf 4630585349) (lf 12819226791) (lf 14967087323) (lf 3424597)) (node (lf 1220629) (lf 104466222637210) (lf 108203214755541699262988326) (lf 83572547584016)) (node (lf 837756402579759250) (lf 118211393167559) (lf 132507124990160) (lf 1335363)) (node (lf 2751766533) (lf 62128917192783) (lf 3277079) (lf 15033983072))) (node (node (lf 11208302727) (lf 132504104607919) (lf 69825364418639) (lf 3490145)) (node (lf 17044108140551) (lf 69823216672799) (lf 7584161833) (lf 92369177608216)) (node (lf 105014166282395) (lf 99135754527523827993837576) (lf 8523800663) (lf 11274838056)) (node (lf 88859811120685952352403462) (lf 114912724066449) (lf 3227943) (lf 126458199326806))) (node (node (lf 40134926082057) (lf 33538661834789) (lf 140202699579551) (lf 3342703)) (node (lf 118208171548823) (lf 12953575601) (lf 893005) (lf 10469408796)) (node (lf 53328528744465) (lf 1053962173398220994) (lf 2089087) (lf 15033172020)) (node (lf 11879653543) (lf 1531272257321074708) (lf 3211569) (lf 139654083887216))) (node (node (lf 113810124972175) (lf 12282290327) (lf 123709823778976) (lf 3187075)) (node (lf 84628054144109948558278664) (lf 4899512325) (lf 132507192058031) (lf 13087522846)) (node (lf 123708011454621) (lf 6376005711) (lf 3227907) (lf 139650191573046)) (node (lf 7315365933) (lf 122060220711062) (lf 3350935) (lf 7315365933))))) (node (node (node (node (lf 1335429) (lf 3288719399) (lf 6510288983) (lf 3408201)) (node (lf 44532435656713) (lf 1499289) (lf 7315726405) (lf 3441021)) (node (lf 10805780631) (lf 112163408068740) (lf 8855513644349823500462) (lf 10604077086)) (node (lf 303139) (lf 14027448519) (lf 3350935) (lf 15033958496))) (node (node (lf 4630814725) (lf 1450033) (lf 123709890863261) (lf 3408215)) (node (lf 1946361877) (lf 4094074909) (lf 15973802150) (lf 12886081552)) (node (lf 10478020867438799962132) (lf 127008023109831) (lf 974947) (lf 14362632278)) (node (lf 94569074278532) (lf 53331750363153) (lf 3490073) (lf 16107044931))) (node (node (lf 13355901063) (lf 132504104607917) (lf 123710025195679) (lf 3424613)) (node (lf 47832447000599) (lf 140200686117047) (lf 909419) (lf 13087473688)) (node (lf 122608365592719) (lf 114362699792520) (lf 1040507) (lf 126455112319016)) (node (lf 8486285992611741450374) (lf 123709085524113) (lf 3457321) (lf 126458870415456))) (node (node (lf 110512261111941) (lf 11363464594523139899412) (lf 1585320401457315872) (lf 3482023)) (node (lf 118208171532435) (lf 1597507) (lf 130307833036972) (lf 117658213859356)) (node (lf 88521357598865) (lf 5167947789) (lf 14093884494345342271550) (lf 17046683700)) (node (lf 483375) (lf 1761367) (lf 3506485) (lf 483375)))) (node (node (node (lf 1597575) (lf 3154436111) (lf 53332287348761) (lf 3195211)) (node (lf 7674638256168252850316) (lf 105565331456152) (lf 1603340847951921188) (lf 3359103)) (node (lf 1269787) (lf 56630687899719) (lf 62129856946257) (lf 11275624488)) (node (lf 1351843) (lf 16040714439) (lf 3514795) (lf 16107700336))) (node (node (lf 1543577607) (lf 62125695672361) (lf 53332690001999) (lf 3539287)) (node (lf 3557007381) (lf 106115557073053) (lf 7584161895) (lf 123154966773776)) (node (lf 6936696433977169445004) (lf 8486466157489704943750) (lf 1007699) (lf 1335403)) (node (lf 30239321546759) (lf 123709085573321) (lf 3391773) (lf 117661166649416))) (node (node (lf 40133852209159) (lf 132504104607889) (lf 140202833862863) (lf 3359079)) (node (lf 47832446984199) (lf 105015911309471) (lf 1958123) (lf 126454038577176)) (node (lf 1318945) (lf 1695949) (lf 8523833403) (lf 139649252048936)) (node (lf 22542605918217) (lf 712787) (lf 3195179) (lf 139653010145376))) (node (node (lf 9887797121270329483268) (lf 11437260579116744491030) (lf 123710025212113) (lf 3391859)) (node (lf 6715326495144419672198) (lf 811075) (lf 62129856897071) (lf 139648446742556)) (node (lf 123705863954577) (lf 15906513101) (lf 17114710206) (lf 109963377180726)) (node (lf 1433763) (lf 103366625961301253300994070) (lf 3424567) (lf 1433763)))) (node (node (node (lf 872488965) (lf 91277957943850287122137102) (lf 5973286937) (lf 3178833)) (node (lf 5570224147) (lf 8254873627) (lf 61029808365639) (lf 3473791)) (node (lf 10404369013426501148690) (lf 56630687883271) (lf 13577312605488510795824) (lf 12215148598)) (node (lf 3020234789) (lf 16040714383) (lf 3178765) (lf 14362001475))) (node (node (lf 4764917767) (lf 106114751783081) (lf 69825498701855) (lf 3408225)) (node (lf 17044108140563) (lf 69823216705567) (lf 62129454243881) (lf 86871619387416)) (node (lf 52231030431767) (lf 99135754527527676485877828) (lf 679987) (lf 11274715176)) (node (lf 56628540137479) (lf 132505178595473) (lf 3522847) (lf 131954818023496))) (node (node (lf 22541666230281) (lf 3557187603) (lf 122610245099679) (lf 3506535)) (node (lf 100615582834835) (lf 140200551768223) (lf 7584194605) (lf 139648178307096)) (node (lf 53328528793617) (lf 1794255) (lf 25502367804) (lf 1597492)) (node (lf 10920940888539839889416) (lf 5839151123) (lf 3326251) (lf 139653412798566))) (node (node (lf 918828892453707908) (lf 11437512784544503480342) (lf 123709958095008) (lf 3539315)) (node (lf 18143619768329) (lf 5167980613) (lf 110620845065368920025317422) (lf 100066161770526)) (node (lf 123705863938201) (lf 15906611405) (lf 3162371) (lf 12214689846)) (node (lf 1417261) (lf 103367511432038389123694614) (lf 3178813) (lf 1417261)))) (node (node (node (lf 2483134469) (lf 16040452263) (lf 14832853147) (lf 3473749)) (node (lf 1677893651) (lf 1548349) (lf 108203214782563847118569510) (lf 85771570872336)) (node (lf 981871590655615122) (lf 127007486189767) (lf 132507124990128) (lf 1597603)) (node (lf 3557138469) (lf 53331750412305) (lf 3375385) (lf 15435874371))) (node (node (lf 13355786375) (lf 132503030849681) (lf 69825364418591) (lf 3514795)) (node (lf 30238650343447) (lf 11732412989545260630046) (lf 7047028777) (lf 10200973336)) (node (lf 105014166282391) (lf 99135754527527676485877768) (lf 8523800631) (lf 13087604776)) (node (lf 127005338443943) (lf 132506252353741) (lf 3309863) (lf 14362173526))) (node (node (lf 79791760533807327459983364) (lf 33538661834773) (lf 9371950412022486253726) (lf 3375473)) (node (lf 100615582834823) (lf 12953575585) (lf 892973) (lf 100066027552796)) (node (lf 10625756950164884652048) (lf 1679437) (lf 14093884496544902529118) (lf 15435874356)) (node (lf 11342766217) (lf 186922882973716) (lf 3375413) (lf 11342766217))) (node (node (lf 927837190414786694) (lf 104465886920854) (lf 843875) (lf 3219847)) (node (lf 10330573015638421454868) (lf 630853) (lf 140203907735759) (lf 109961766567966)) (node (lf 123705863905425) (lf 7449747535) (lf 3252619) (lf 1572931)) (node (lf 7315234829) (lf 14899929238) (lf 3547567) (lf 7315234829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7e187840d07d9 0x10be18a842f07d9 0x168e2d1867b0c71 0x105405680ff08ce) (w 0x1f8e2a385628fc3 0xfc23f2c53f057a 0x14bc1ed47e7879e 0x1a1c30f87e98aa6)) (q (w 0x191c324858b0b1a 0x134c17d84bb0926 0xb0c16581f48b1b 0x1fb634286448fd7) (w 0xfbe1fa852907dd 0x40c2cf85930c4a 0x10cc20783ee87eb 0x94c05682628fdf))) (q (q (w 0x1fce22c83fa8fe3 0x17aa3fac6910c49 0x1fe62cf87f78d22 0x1fee12980ff04e6) (w 0x10dc3f247fd815a 0x200634286828fff 0x20162a988038c6e 0x102c07f480788ce)) (q (w 0x13ac2b04809818e 0x20363fa859e9017 0x17cc2b1853104e5 0x18b42c5858f0d2a) (w 0x111c1ae480f8c52 0x14dc1f8481188a2 0x94c13948138a56 0xf7a40bc0cd102b)))) (q (q (q (w 0xffa40cc3cf0812 0x1a44347481b81ba 0x5240fc681103b 0x198206ac0d501b6) (w 0x1444410c5531002 0x209605282629047 0x1cea3f7c0c10fdd 0x11fc24c4827851a)) (q (w 0x18dc34285ae9053 0x20ae34886188b5f 0xf761ee882d8c4a 0x20be2f1867b0b61) (w 0x1c0a413c28b104d 0x18d20b4c18102d2 0x20ce34788318d22 0x20d62c9866d0a71))) (q (q (w 0x178a41bc2d703e9 0xb342b848398cf6 0x18aa41ec45d1077 0x177a41fc6550cce) (w 0x14cc24848418fee 0x2116342861a9087 0x20c431248478c6e 0x4ac41782669063)) (q (w 0x18f631f863c9093 0xa5c08b446988d2 0xc8420042978836 0x1af414486c28837) (w 0x19ec30e484b904e 0x4ac1f185b1109b 0x214622683fe909f 0x100e22e83230805))))) (q (q (q (q (w 0x9c2120c24103e9 0x9c2107c213041e 0xf1423e42138bd6 0x2156348865e90a7) (w 0x147a2d9c58f0b65 0x18cc30948578496 0x21660f4834d0baa 0x175e0f485870bad)) (q (w 0x206a42dc2cd0299 0xdac1a3485d88ba 0x1a142f0436b868a 0x218631f85e690bf) (w 0xf8413288638c42 0x1924333861e90cb 0x21a624883e110cf 0x21ae133853707c5))) (q (q (w 0x1e1a436c63f0c41 0x193a0bac17702ea 0x21c6321886f8d22 0x17540f44873893a) (w 0x5ac229847a8bab 0x215642a868e90eb 0x142a43bc41f08ed 0xdcc28e4879871e)) (q (w 0x10741b8835c90f7 0x21f623d847d071a 0x216a43fc2430a45 0x5242dc17108a6) (w 0x364378c6f10dfa 0x1c0237ec0dd01c2 0x1bf4393879901aa 0x37c06b801481ab)))) (q (q (q (w 0x1a1a06bc7ad0efa 0x155c13180df9072 0x1a1a37ec0a5054e 0x37c2ab48818cf6) (w 0x221614587849107 0x221e1cc804b0691 0xc84444c8850d95 0x104c364488b882a)) (q (w 0xa2c2098782911b 0x222e20a888b111a 0x1784447c6850b85 0x222e203888a9123) (w 0x17d41fb85910c5d 0xa9c44182609127 0x225e29b8262912b 0x226634a867b0c51))) (q (q (w 0x19ec304489b87da 0x19ec2f746398c72 0x158c13885ef8d2a 0x227e02d869c913b) (w 0x1744450c6790af9 0x19ec2e248a38002 0x228430845c58cc6 0x118a450c34d0002)) (q (w 0x1a0c2ab4805900a 0x200c2ab48a58b12 0x982454c46d114f 0x10c41f648ab84a6) (w 0x181a457c53d115b 0x9c2458c61b0d0a 0x66c24848b384a6 0x22de4198562916b)))))) (q (q (q (q (q (w 0x12322c2c5870b09 0x186c32283db0a66 0x18f423145878b12 0x18fc31646458d32) (w 0x75245dc5f31173 0x66c2c648bd8336 0x230605783de917f 0x14e2461c1630d6d)) (q (w 0xf7c1ed825f0906 0x18642a385570aa6 0x19bc31285930d02 0x14f41f686270b12) (w 0xf3c18484311116 0xaf444e48c58d7e 0x231e2a3853f086e 0x1242464c80308d9))) (q (q (w 0x212c465c19b097e 0x187432383db0a66 0x1b2417d86870b16 0x1afc46286cb0642) (w 0x712462c88b0dae 0x86412588cd8506 0x134426986d50a3e 0x12446281910aa6)) (q (w 0x1b5c36185470946 0x23160e5884a8497 0x15bc10e8279038a 0x128c12580490322) (w 0x163c2f982768497 0x151406383ed0c5a 0x10a4184875b079e 0x14dc1ed48cf8562)))) (q (q (q (w 0x16242f5861b04de 0x119c31a86370b26 0x1bd417d8155017e 0x233c190845d0eb2) (w 0x10a444581a90ea2 0xbec3c148cf8562 0x164c30c83e511a3 0x14a405682710bd6)) (q (w 0x211c23348d38a6e 0x1bdc17d815507ca 0x2fc37c48d58ede 0x18642c985eb04de) (w 0x235412988d307be 0x6a4190845d0512 0x71415884291116 0x2b40248191043a))) (q (q (w 0xb3438048d3919e 0x9bc2a280bf0f0a 0x17ac158825304e2 0x1da246ac6190b26) (w 0x1dc43f786f7059a 0x18642c9862511aa 0x235614487848fdf 0xc243f783df079e)) (q (w 0x71446788d3015a 0x1240d48191043a 0x15141f647ef9116 0x234e269877a919f) (w 0x15ba467c3cf119d 0x1fbe12584a30fde 0x94c1ef852904e1 0x1a042c985eb015a))))) (q (q (q (q (w 0x235e343858b0c3a 0x15b246cc3a508d9 0xf7a3f7c4a30fde 0x229c23348db879e) (w 0x9e613c856e914f 0x80629082010a39 0x1fba46ec83108cd 0x205a3f7c4a304f2)) (q (w 0x80427348178a8a 0x7740e242018a3a 0x23540e241dd8432 0x22ec13a48d58322) (w 0x238640085a091bf 0x238e2e4863f0c19 0x4142d4c5910b51 0x115c1ff48e58d1a))) (q (q (w 0x1dc4190876e91cf 0xf7c1f283cf05f6 0x23ae42b88d291d3 0x1344269851f0ec9) (w 0x23be17d83da91db 0x1b72478c2890ea5 0x213434348f3814e 0x155c29783de91eb)) (q (w 0x162c2c786870c42 0x1ed247bc5e30bce 0x7a417d87bf0642 0x42be857f0ba2) (w 0x235c13a82bb0186 0xa840c3802711d2 0xf4c1318265054a 0xba42948537079e)))) (q (q (q (w 0x178c30e83e507be 0x1a1c2c9858b0bd6 0x1eda013c0ad0d02 0x2354190878310ae) (w 0x128c02482fb09a6 0xf9426881bf0382 0x222c05683df079e 0x15fc2be8000837f)) (q (w 0x14e42e882ed0afb 0x61c24281a103d2 0x99415d80b90186 0x19b42f3827104ea) (w 0x18842c9858f0bd6 0x94c29f81bf0c32 0x155c15082a5015a 0x7040138553098a))) (q (q (w 0x6fe2a381a91116 0x13440df88eb0ed1 0x6a42a380270aa6 0x9e0e0888b0946) (w 0x1e420dfc5930425 0x23c401381c18512 0x162c30e83de804f 0x155c13186870a6e)) (q (w 0x15c359421391ee 0x147c113824f03a6 0x154c26884d30fba 0x16242c585c30d0e) (w 0x9741ef861b0c3a 0x97605682130a6e 0x1f1419082fb0f71 0x18841f283df079e))))))) (q (q (q (q (q (q (w 0x66c13285e70b1e 0x99212ec0ad04ba 0x163c2f384858336 0x14c42bfc3df0c42) (w 0x22c419c46218a5e 0x188412e433987ca 0x128c0d4874f0f22 0x2b43f780271116)) (q (w 0x864466425d8496 0x188602481910a3e 0x1e1431084d30f85 0x1a1c2a984d1115a) (w 0x18742c9858b0c4a 0x14ac29b83df0c32 0x154a336c5470612 0x162c34387bf89a6))) (q (q (w 0x121242bc3df0c3a 0x154c343858b0bc6 0x22b246ac54709a6 0xf3c29e83df105a) (w 0x188446a87c291af 0x162c343855309a2 0x1e140cd82650bc6 0x235c25183210cda)) (q (w 0x178e44585470612 0xf940eb888f0c35 0x174310c2fb097e 0x19b605681a90f6e) (w 0xb942a9814f11c9 0x70c28f828f09a2 0x7120e1c21d0432 0x223e1728283043a)))) (q (q (q (w 0x1e0c372824f02f2 0x64402b805d0d56 0x1886310878291ab 0x18840c881c31199) (w 0x128c02481a911aa 0x151c10982a7053e 0x2b412e85e31116 0x70e12587ef004e)) (q (w 0x994310c53707bd 0x1e0a46ac5e10c36 0x53c11384c1111e 0x64408281d303ae) (w 0x86417241d38352 0x5e4466888f843a 0x1743c186e50d56 0x16842e181d300ae))) (q (q (w 0x70c33688d50b12 0xa9c14f80490322 0x178c44585470426 0x1fbc01380ad04ba) (w 0x14720e1c19b0496 0x12243a683370732 0x1a1c2a984d109a6 0x18742c4858b0c0e)) (q (w 0x74e17d83e50c36 0xe64350815d08d9 0x1cec28f851d049e 0x18dc343855309a2) (w 0x186c30e85890b16 0xbec2c683e50e9a 0xc843a081d3015a 0x151c46b81c30e86))))) (q (q (q (q (w 0x128c18480ad04ba 0x92c3f780271116 0x14841b784e68387 0x12fc19e41d38a3e) (w 0x23b411381d884bb 0x163c34185c90aa6 0xcf4303860d0b12 0x17425f854705f6)) (q (w 0x6a418487370ece 0x1fbc013888b0946 0x75a244c1c30496 0x154c07c84870916) (w 0x18d434083db08ce 0x18942c985c10c32 0x14f421888d7115a 0xc842a3875b079e))) (q (q (w 0xc243ac87370ece 0x1eda07cc88b0352 0x15c081448789a6 0x70c24480f88b17) (w 0x9e12587ef004e 0x1d6207cc05d04b9 0x175c32e41c385f6 0x97617d876e8497)) (q (w 0x172a244c2fb0e81 0x16442fa458d8b22 0x172625f87368b1f 0x1741d284c1067d) (w 0xf7c29b84848b97 0x2b412982648bc7 0x16462c885e88beb 0x154a30ec8a303d1)))) (q (q (q (w 0x23dc131466d89a2 0x7a2451c5310fdf 0x14d413845d18ba2 0x154c47a83de915b) (w 0xf7c2978552919b 0xcf246ac6190d02 0x18441a648e580ba 0xf6c29785568c23)) (q (w 0x16262c4861b0d06 0xcda30dc6670cc9 0xffa332c2fb0976 0x1a142d04683816a) (w 0x2b413245e18bc2 0x2fc15e87fc91d3 0x199c30548eb8a7e 0x23b605688f28c17))) (q (q (w 0xf82479c0730405 0x16435048f79162 0x168c23648f980ba 0x2fc13b48fb820a) (w 0x56c37048fd8a7e 0x240642285a091ff 0x15de2bc85770001 0x177a2bcc2bd11f9)) (q (w 0x240e1f988fd8fea 0xf3c2a280c70bea 0x171e33385c6920b 0x20341f949078b4a) (w 0x151406388091213 0x56c233490b879e 0x243e46f83f2921b 0x24462a280c704a6)))))) (q (q (q (q (q (w 0x3fa489c59111d1 0xf7a48ac3df1202 0x62c47449179202 0x2374457418b830e) (w 0x6440ee48dd8862 0x24661e788ae83bb 0x9be13b852b04dd 0x9de3c282830ee1)) (q (w 0x9d2295c0c10ded 0x12fc0eb491b84a6 0x17ac13a491d8336 0x14c42ab45938b26) (w 0x218413145eb84c6 0x30437f48618b4e 0x2486124808e923f 0x17407c88e31239))) (q (q (w 0x1a2c2f385ea91c7 0x18e031808a9247 0x243a492c6910b81 0x2bc3f7490f8a8a) (w 0x1a043df47ef854e 0x13dc0c6824a924f 0x97c1bf82150a72 0x13140fe850f0542)) (q (w 0x155c231855f0fc6 0x18d434a86750aa6 0x1a4433d863f0d02 0x235c31286290c5a) (w 0x151c29e83cf1232 0xa942aa424b8862 0x20c4231425f89b6 0x18e03880628a1f)))) (q (q (q (w 0x712312c2a70dc1 0x1240c88629851a 0x66c3a1462d804e 0x157c42a851291af) (w 0x24ae14380269253 0x1e3a496c24b0ea5 0x209c3a98783117e 0x74c49688850642)) (q (w 0x86418484950516 0x24ac31681eb03e6 0x866251888b004e 0x864445c28b0f21) (w 0x24ac316821d0ade 0x18a2013c4a3004e 0x222c2b7821d050e 0x15ba10cc0490322))) (q (q (w 0x1240c881c5043a 0x1da41e78910843b 0x18a636187850ea6 0x18b635f840b0eb5) (w 0x18a43c2840b1095 0xa240e583090352 0x1ec2314c4a3043a 0x112c3c348bf882e)) (q (w 0x112c2b6492b8ada 0xa244958628925b 0x9e401384a3043a 0x24443b3421d8946) (w 0xc843e283cf0816 0x7043a742798612 0xbec20b88e30c53 0x1d9c13c87b90612))))) (q (q (q (q (w 0x8740d486d70efa 0x1e4213cc4a30432 0x86410e82790506 0x23d41ed42198946) (w 0x9e62e281d8843b 0x994251c535091d 0x19ec2f486470b8b 0x17a634686870bfe)) (q (w 0x2064471c8f50aad 0x147a495c2a7015e 0x242a1b7c52106de 0x13ac2af490b8816) (w 0x3f648080fc925f 0xd02498c67b0d29 0x3f41f049339162 0x191a07ec151014e))) (q (q (w 0x24d62aa88819102 0xfea49bc44907f5 0x3a420049398886 0x24f622585709277) (w 0x1f9c49fc82d07bd 0x17402b86aa9283 0x251631f86569287 0xf3c1f888ed127d)) (q (w 0x24fe1f380f30c5a 0xab615682af03e9 0xf7a4a3c4530ae1 0x23441f048e391c6) (w 0x252e2a388e29293 0x252a306c9450c19 0xe3c2844945814e 0x13cc27a88589297)))) (q (q (q (w 0x198e33d8662929b 0xad415d843910b1 0x157c1be836309b6 0x1a5428c85130ac2) (w 0x194c348867b0cbe 0x151c0d8849f0c9e 0xfca1bec4eb0a76 0xc3c2048819105a)) (q (w 0x1f924a7c3cf0a82 0xa9c4354951887e 0x23d42ac486b815e 0x191e33d864692a7) (w 0x194a4aac8670919 0x20ac34749319262 0x1d8c40886f48d1f 0x199c32a48118eae))) (q (q (w 0x20ae1d9847a8cab 0x11ea4abc44d08f5 0x11f24acc3b30892 0x109423b495b884e) (w 0x2494327495d8886 0x249630f83da8c9f 0x20862a388210a35 0x21ae30f85e510d5)) (q (w 0x19224afc86307c5 0x258e43589618cce 0x146c304c6630c11 0x146e02d83a90682) (w 0x192632486671249 0x198e0d483090955 0xa72492c3090939 0x22643f349658232)))))))) (q (q (q (q (q (q (q (w 0x1514066843f12a2 0x259e01f84aa92a3 0x24b4c3a90681 0x10244a845858b0a) (w 0x25b602d834092d7 0x126a4b7c4e90add 0x112c1ff497188fe 0xc3c23f849c92e7)) (q (w 0x8c436a49758a82 0xf3c4a2469d8d3a 0x25de20487e6928b 0x194a19ac33507c1) (w 0xf3c4a046538cf6 0x16de2ff85b69283 0x14c413982b10ae1 0x20de41b857092f3))) (q (q (w 0x25ee0fa82d10ae1 0xcba285c4cf0a15 0x133c283432f85e6 0xcb6179832c8a0f) (w 0xc1a195c2f30655 0xbc4182430785e2 0x7160c881c4860b 0x71a0e4c1910391)) (q (w 0x133c28441c78322 0x138e26684e28a13 0x139a272c4cd09c9 0x63c0d244e7899a) (w 0x63e0c781a6834b 0x252a0d3c4cf10f1 0x6240dc4879899e 0x6f60c481bc8373)))) (q (q (q (w 0xc620ddc1890375 0xbac18d431985d6 0x13de26384f68637 0x35a075c0eb0805) (w 0x101c48c40d78e6a 0x18e0b980628807 0x1f7a0b9c4b112e9 0x150421747df8a82)) (q (w 0x172e20c85ca885f 0x21f2407c53f101d 0x102c4a242f185e2 0x227629f889c90fb) (w 0x146a125c4070495 0x131c4a6451b8462 0x251629289789233 0x21bec4b706f9))) (q (q (w 0x15ec00045838b06 0x62c080008af7 0x7a204cc59b0131 0x173c0f445818b9a) (w 0x7a62e981e88b37 0xd3210bc5d9042d 0x184c1a645cd8c1e 0xd3630a834c8b9f)) (q (w 0x14e22e9c66f0a71 0x19dc29c45d98ce2 0x184e33a85388c1f 0x26229cc6730a71) (w 0x1a142e940998d22 0x85e33382168ba7 0x169a2ecc67b0bb1 0x17fc2da45a78c7e))))) (q (q (q (q (w 0x160633e85808b6b 0x166a2bdc67f0af5 0x19fc2e6459b8cfe 0x16f633c85bc8b9b) (w 0x22ffc6790c01 0x196c0f440018cb6 0x160e319858283d3 0x16e22e7c6330b9d)) (q (w 0xd5400a45b98bfa 0x17f63d2801486ab 0x52173c2e70029 0xd4400a42f385e6) (w 0xd6e1ad801486a3 0x52300c73f0029 0x1e0400a46158f2a 0x18fe3d680148c67))) (q (q (w 0x5232dc7a90029 0x1db400a46678f32 0x19c63d080148cdf 0x52339c6c70029) (w 0x1d5c00a46758f3a 0x4e009835c802b 0xd7233bc71f06b9 0x3c1ae40098012)) (q (w 0xd763988676801f 0xb9a2fec72f0bf9 0x1c3c30042e78e3a 0x185639186148c03) (w 0x18fa319c71b0c65 0x1ccc32d463f8e6a 0x199e39386668cb7 0x19c2337c7170cdd)))) (q (q (q (w 0x1aec33946718e5a 0x19d639486748ce7 0x146a00ac7130029 0x66c2e2451b8982) (w 0x19de0cd84928b8b 0x66412b82550c39 0x123a33cc26904c6 0x128c130467b8fda)) (q (w 0x1a3434385910c8e 0x66c25e84d30aaa 0x19fe2c782728cfb 0x1a16222844f001d) (w 0x13140fd836510b1 0x1d7a348c48f0922 0x262363c76509d6 0x1f9a04cc2570222))) (q (q (w 0x2584247471b901e 0x14b4391c5e50e3f 0x12f433e82610e53 0x19f429884d30336) (w 0x1cb620c88d88cfb 0x154a397c0b50801 0x1fb4400848f0a5a 0xf4c1e888a08e63)) (q (w 0x1cd605383e48e67 0x41439fc90107c9 0x84a3b6c0a70eaf 0x6cc30e42139146) (w 0x8ec0fa4781835a 0x2e42be4795848a 0xe741d1834c8f33 0x1e860d889708f3b)))))) (q (q (q (q (q (w 0x1672216c42d08cd 0x1b7a069c0d30002 0x11b23d2c6a502f2 0x96c13947a98f3a) (w 0x1df416686f68f5b 0xb14163870a901f 0x2dc07f42c5901e 0x14a413940b7813e)) (q (w 0x21143fb83df0a6e 0x2fc07f85a10b3e 0xdd61ba80768e17 0x203e35381610dc1) (w 0x1fca450c1b10939 0x4c31948a3863a 0x9d246cc009001e 0x194048494b835e))) (q (q (w 0xb34172407180e2 0x11fc2758498929b 0x25e61d1846c92eb 0x2f602680bd0205) (w 0x40a3ccc0c30f31 0x2fc139497d80ba 0x26062db813892ff 0xba417784d30919)) (q (w 0xaae2fb82aa9307 0x17ea2fbc4d30e61 0x7a614882c103d2 0xff2160c4cb0aa5) (w 0x152c2ab45fb88b6 0x82410585608e63 0xbb417483da930b 0x8d42c085da930f)))) (q (q (q (w 0x96415a8270846b 0x262610482708bb7 0x1272160c4c50581 0x81c4b8498b806e) (w 0x2ac082498d8416 0xbfc399498f80a6 0x26464c383df07ca 0x12aa4c5c0351315)) (q (w 0x13e429049938642 0x265e23f848c932b 0x266626584c70abd 0xcfa4cdc3210949) (w 0xdfc2af499d80ba 0xd021bfc43508d6 0x8c0eb446b874e 0x27c04b83de8047))) (q (q (w 0x67402981da812f 0x41448381da933f 0x268e076827e9343 0x23624d2c42907f9) (w 0xc244d248d98f1a 0x93c35249a5816a 0x153c2b049a78ef6 0x26a605f82748a9f)) (q (w 0xbca4d5c071060d 0x3c33349ad8026 0x1f063e080130012 0xf6a31cc6390681) (w 0x14942b249af87a2 0x150c3d045658ace 0x26c63f585708acf 0x26ce2d2860b0681))))) (q (q (q (q (w 0x26d6247852d0ab1 0x26de12387eb0add 0x12324dcc1b103ad 0xe0c24e49bb9102) (w 0x150c23f84b30f42 0x17bc3ff47a18362 0x24924dfc579137b 0x13e42b6492590de)) (q (w 0xfec02380ee9383 0x2dc4c7857c9387 0x151c45340b7817a 0x263e2c78658817b) (w 0x173a4e2c2d70ae1 0x9ba2e7c4350856 0x18424e3c1030ff2 0x17024e4c4350856))) (q (q (w 0xc2439741bf837e 0x1eac22e86fa8e5f 0x27362d380fa9397 0x241c08149cf8be6) (w 0x91c11e81f4920f 0x18e631c8462848f 0x12324e8c4d30b0d 0xc8c4d649d38fda)) (q (w 0x3c32d4323863a 0xd224d6c7db0026 0x27561de83038606 0xfea4ebc5490aa5) (w 0xd1a4ecc31d08b6 0xc1c1a249db80c2 0x87c0e249dd86d6 0x27524efc4ab094a)))) (q (q (q (w 0x211c1f249d580ca 0xd1c014834293c3 0x278e18383428053 0xf7a4f2c29f0ab5) (w 0x141a4f3c467108e 0x270c1ff49e98446 0x25c40e685129387 0x157a4f5c61b091e)) (q (w 0x27b623388339066 0x15ba4f7c5470abd 0x92411f81f505a2 0xb4627f82008493) (w 0x1ee11f807b011d 0x8fe28082d70add 0xd1a124c2490a41 0x2fc38042d78612))) (q (q (w 0x11ae02c846a93e3 0x12324f9c0a707bd 0xfea17cc2f909ba 0xe418c49f58612) (w 0x27de43683da8633 0x211426e82ff0fd1 0x6dc13a49f99002 0x17542e885830f32)) (q (w 0x86425341b78a86 0xcb210cc55d094a 0xfe419549fb871e 0x48a4fec047071a) (w 0xebc23d49ff8136 0x208a501c4511403 0x1fa502c4eb0a8e 0x111c0a581490442))))))) (q (q (q (q (q (q (w 0x151c494407f86ae 0x15ba494c53b09d6 0xe341974a078a0e 0x282e30d85189413) (w 0x1a241f1852f0ab1 0x1234325896110da 0xf8e43683e2941b 0x21424dbc4f9136d)) (q (w 0xf44b34a0f81ba 0x119c41883f0807b 0x159627585649063 0x259e453852f1061) (w 0x15c2464c8c90ab5 0x9c2534a118852 0x14f43f14a13894a 0x285e20a8466942b))) (q (q (w 0x1cd250cc5410fcd 0x22dc2334a1b85f6 0x287641f8498916f 0x1272497c53b125d) (w 0x2154288483f907e 0x250242ac4eb125e 0x43c0934a1f8a7a 0x288e02c89689443)) (q (w 0x1582512c3c50a45 0x105c50d4a279262 0x28a617d83e49437 0x12bc2474a2b8826) (w 0xf1423d4a2d88fe 0x28c606383f2945f 0x49a519c25304c5 0xffa51ac5e70b66)))) (q (q (q (w 0x1fc251bc4210136 0xf843118591054e 0x105405282e905da 0x46c37184770f36) (w 0x28dc1ff80ef0276 0x1dac3bf828b0d8a 0x28de3aa841f0842 0x3fa3b6c15b0ed9)) (q (w 0x60423b473f8e7e 0x16dc15e81389473 0x4e63ff84370d36 0x11b22dbc2530ea9) (w 0x46c37d4a3b82b6 0x28f60aa815b0dc6 0x11da51fc0ad07c1 0x108443b4a41829e))) (q (q (w 0x1b8c053890a90ef 0x290443b877f02fa 0x21de20f842105d6 0x242e3138845130d) (w 0x21dc3cd840f1462 0x1e5c2a282ed05d6 0x15c4166877e90ef 0x3343d586fb1483)) (q (w 0x18643fa83f3115e 0xbb41758407130e 0x28dc3cb85450842 0x5dc23b48af8ed6) (w 0x1e6c51c877e9487 0x1dac43b86c5115e 0x21de51b841f0842 0xbb4175840b1461))))) (q (q (q (q (w 0x218c13148af8a8a 0x28e61e28472946f 0x251416680bf0df5 0x25162a387ab0ae2) (w 0xbac1fb89810c5d 0x113c2b9498185da 0x4c00482e6948b 0x98a524c3b3148f)) (q (w 0xbac4504a4b815e 0xefc52448a185de 0x293622985729493 0x18ba4f1c02913c5) (w 0x10cc4c0467f8cfe 0xba445a4a4f819a 0xed423d4a5185de 0x29562c8864c94a7))) (q (q (w 0xc742004a5784ca 0x28d651a826294b3 0x98a527c545149d 0x25fa52dc8350bbe) (w 0x257c1314a5d84a6 0x257e17482ed015e 0x1cd252fc5c303b5 0x29451a4735882a)) (q (w 0x98251ac253054e 0x12e44504a6194aa 0x11641ff4a638a86 0x16de2db883494cb) (w 0xbb420989870c32 0x1eac2a3853f05de 0x29643c94a6594ca 0x55c3544a5994ca)))) (q (q (q (w 0xe541c4813900c6 0x1bec08f80ef0f56 0xc744ec88a307f6 0x2d443b810f0ed6) (w 0x1bea031c09b05ce 0xfec3d581430ffe 0x151c2db41398fe6 0x50e17782ed0a7e)) (q (w 0x26c4e181410ae5 0x48c14d857482af 0x26c43b815710ba 0x55c0a187aa82af) (w 0x207409c89fd071e 0x1e4c20989870c32 0x1e6c3b58a5900c6 0x50c30c40638f2e))) (q (q (w 0x7b40f8897a8273 0x50e3d1871d0242 0xeac3c989d50d51 0x1c7441b4157874a) (w 0xeec43f43958f46 0x12c425987930e7a 0x13a4121836e8b6f 0xbac45084990e7a)) (q (w 0x13842db854305de 0xb92270c9c10f3e 0x1dfc35482af0f2a 0x1e9c0ab846d02ba) (w 0xe543d1871d09c2 0x4640a141578242 0xb9c362800902ae 0x26c06e813b0282)))))) (q (q (q (q (q (w 0x1e8c09c87ab07fe 0x18dc30c886f0f2e 0x4663cd8987108a 0xffa09dc29b0ae1) (w 0x1ffc3d5813b13fe 0x20743cb81190df6 0x4663cd89870c32 0x50e3bf828b0d89)) (q (w 0x1b140abc15508cd 0x18dc37d877f0516 0x10a43cd8987108a 0x4cc09c89ca872b) (w 0x1e5c4c38119072a 0x4e6145877e8233 0x50a1b5c32106d5 0x1dac0318119082a))) (q (q (w 0x257a031c79b10ee 0x1d541298119854e 0xa3439e43958dc6 0x66c259849089c3) (w 0x1e7c14687550e7a 0x16de17782e91382 0x1e9c4c184bd09c1 0x1b1430f89610b6e)) (q (w 0x1eac4678429115e 0x261c30c87f50806 0x18c201c2eb080e 0x2922031c76b0f36) (w 0x94c2e9471d8f46 0xa24528873c8fff 0x94c41a877f0c86 0x14fc17782ed0eaa)))) (q (q (q (w 0x28d43aa48378a8e 0x11cc0a7812d0dc6 0x260243fc10f08f6 0xfda4afc2bd087e) (w 0x1fb44c14981818e 0x20de41b876a9387 0x260617682eb1301 0x1bec4ffc2bd14b9)) (q (w 0x163c4c08797089a 0x94c309860f1172 0x151c29f82ef05da 0x29263aa8a358852) (w 0xbbc17682530c25 0x21fa52cc5470a7e 0x29643aa487f8e3a 0x12f43d34a5d9172))) (q (q (w 0x1dfc144887f0e7a 0x21dc3b588371492 0x20de09c86c500c6 0x26c2b8814101dd) (w 0xf7204dc9730896 0x26c3cb88af0816 0x1dac17482ed015a 0x20dc3d581390d8a)) (q (w 0x66c52b406380c6 0x18c3aa409b94a2 0xfec02383fe80c7 0x20de20b86c48283) (w 0x26e05684b30135 0xa2439e875504a6 0x1dac3bf828b0d8a 0x21fe022840090ef))))) (q (q (q (q (w 0xca4524c4ab0652 0xca603188770f3e 0x50243bc9c30c0d 0x140c2b649c38896) (w 0x59423b8427001e 0x4ec00587a30242 0x15c409e84768243 0xb62090c121083e)) (q (w 0x15c423b850502fa 0x48c08e841f0ada 0x18c005813b0242 0x4860be877e823b) (w 0x1dfc172828904a1 0x13e4090847d0782 0x7c414c829b0ade 0x48c08f842703da))) (q (q (w 0x1e8c21084530d0a 0x476031811d0016 0x48c5278a3d0285 0x15c452082b10df6) (w 0x2c087876b0276 0x1e6c194879700c6 0x242c467413b823a 0x10a414cc2eb080e)) (q (w 0x1dac08e879b0276 0xa6208ec3290f2e 0xf44ee413b8862 0x11da467c003064a) (w 0x27dc52c490b82ca 0x233c3c987550812 0xba4176811d0f56 0xca43cb80630ed6)))) (q (q (q (w 0xba41768a3e823b 0xbb432488ca93ef 0x12ec43b83368c93 0x1d5219bc2e905d6) (w 0xefc0074a3d93ee 0x11dc23e84210712 0x298c27086c4947f 0x18643fa886f115e)) (q (w 0x281a270c409130e 0x48c22f81f10536 0x11f451f84210712 0x47a14dc00b08ee) (w 0x1e7a090c4210242 0x15c2210c79709c2 0x1eaa270c56d13d2 0xebc1e284e112be))) (q (q (w 0xa6c0a7812108e6 0x1514005810f0f46 0x33421087930f36 0x1eaa087c7970df6) (w 0x10a434283f714ba 0x4b400783af08f6 0x43c20f811f084e 0x2c17687a305d6)) (q (w 0x10843c9879b0a8a 0x43e3cb86fb019a 0xa2c23d8a350d89 0xa2439e411f878a) (w 0x1e9c27584a10362 0x94c29c8655023e 0x151c17782ed05d6 0x15143bf81710eaa))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c2108793021e 0xca43cb811d0f3e 0x138208fc76b00c6 0xf1427041219406) (w 0x251c09e8a0308f6 0x43c08f87ab08a6 0x18c3cd84210f26 0x18e08e876b0652)) (q (w 0x258445785b70d89 0x261c30c861f0fea 0x43e14c8429080e 0x1cf420781b11221) (w 0xa2c14487550d8a 0x28c208fc2ed05d6 0x151417682eb081e 0x47e08f877e825b))) (q (q (w 0x1cf409ec2890efd 0xca408f87968533 0x18c08e879f0ed6 0x4762a3892e80c7) (w 0x11d2059c0b30219 0x3c38e410d8772 0xa6e0078a46823f 0x47e1d987a3023d)) (q (w 0xf8214dc7a30535 0x112414d4329946e 0x111421144218886 0xe241c5857288eb) (w 0x14e62e985ec8943 0x109c08cc1190dc5 0xe5621383948b6f 0xe5423e81810efd)))) (q (q (q (w 0x21142058a3c872b 0x1e5c2a289810c4e 0x10a451a87ab0896 0x94c2db84730ed6) (w 0x1d543b583950d8a 0x5dc0be828e872b 0x12bc45082988b6f 0x46238ec86f0a86)) (q (w 0xa6c23a8119884a 0x20d223ac2190a06 0x11d43d5853f0a8e 0x1d54129871d0f3e) (w 0x18c3b582ef05da 0x12f414c4475872a 0x11d623a86431306 0x111c2b482bd0df5))) (q (q (w 0x1a5408c84730852 0x1eac29f85470bb2 0x13a427d84f90536 0x1e8c3aa820104a6) (w 0x205a2ecc2ef05da 0x1bec15e80cd1126 0x1114223871d8f56 0x1e8e21482ed05d6)) (q (w 0xa6c228844f0e39 0x10a417682eb0f46 0x150c3aa84210f2e 0x1c7605f89ce88a3) (w 0x1bec05280571352 0x60c0b886e30d52 0x1cf414785b70362 0x1d54129814f0a86))))) (q (q (q (q (w 0x4e409e86c50ed6 0x17643cf845108f6 0x1dac1ca84750f4e 0x16c43b833a8273) (w 0x1e4c35484c1027b 0x47c1d783b50f4e 0xe6417482eb0536 0x1d5412981188677)) (q (w 0x1dac19d81198846 0x1d5219dc13900c6 0xa6c1cac5450f46 0xcec21083890f2e) (w 0x1e5a19dc1390ed6 0x4621cac421072a 0x18e3b5839500c6 0x4661468837066d))) (q (q (w 0x47c1d787a70f26 0x4e41cc80630536 0x4f2031c33b0e7a 0x1e9a08fc2e905d6) (w 0x130408f41198232 0x1e4c1cc81190e7a 0x1aa41df87a70772 0x18e09c80630782)) (q (w 0x251421481571395 0x1fdc2a3877f0c6e 0xf9446a88cd108a 0xba417680ad082a) (w 0x50c031879b0ed6 0x1e5a08cc4d30eaa 0x1e6c3b581190806 0x4ec3d5411980c6)))) (q (q (q (w 0x4e630d8516823f 0x4ee1908a4913bd 0x1cf409d809b0f3d 0x1dfc14582890d8a) (w 0x26e3b5875504a6 0x18c3cd810f0ed5 0x26c3cb81190f4e 0x18c3cd876b023e)) (q (w 0x192204dc09b0f2e 0xa343aa873d0826 0x18c3cd82ef05d2 0x28f2087c09b0f26) (w 0x1e6c3c986c50832 0x1b140968627108a 0x18c3cd809b021e 0x2404080411f8ed6))) (q (q (w 0x2962096c0ad13ee 0x1dac3aa89f710da 0x1b14031879b0832 0x4f604d8793021e) (w 0x272c53189c10f3d 0x4b430c80bf10de 0x4f43d5875513ee 0x1e6c20c81190f4e)) (q (w 0x17408f879700c6 0x43c362809b0f26 0x1482031c2990ed6 0xf141a4409b8762) (w 0x1da4063884a821f 0xa41b983068233 0x2b4404411f8686 0xd3c1d982d0825b)))))) (q (q (q (q (q (w 0xa664098274827b 0x90214dc21b0a11 0xfc1974237846e 0x9061a18349071e) (w 0x5cc18781cf0679 0xad415d885882e7 0xbbe2a3880685a3 0x161219bc54713d9)) (q (w 0x19ca19dc0a30162 0x1b4c004800f0026 0xebc1dc800e872b 0x1f6c00489ac8807) (w 0x151c15385568843 0x11d6152855688a3 0x89611283970a0d 0x118a1cbc37b0635))) (q (q (w 0x134c2474507874a 0x16de17d84908a2f 0xd222ecc18d030e 0x15c08246498792) (w 0x1b162f785608d53 0x170a369c429125d 0x10c42af467b8cf6 0x56408246fb8a8e)) (q (w 0x1e5e1c7832a8ed7 0x1c6204dc4ff0135 0x13e410c44ff8516 0x179c43683de8433) (w 0x1c44056818b0f37 0xf3c27f86b90816 0xe261c4847c8317 0x1c6227fc4bf0bb1)))) (q (q (q (w 0xc241a245d98512 0x75c24e82f50096 0x1cac25985430922 0x258427f87210276) (w 0x177c2f2886f0b8e 0xa2c38a86b90bea 0x6340c381890506 0x1c3438c818b0e4a)) (q (w 0x1efa0c3c7110bb2 0xf2c4ab41898a8e 0x6362c985de8317 0x25d204cc0a10131) (w 0x10543b640a1895e 0x11ae20c846a89ff 0x4f22c9c5451461 0x151414c413d86b2))) (q (q (w 0xd6625985668533 0x1bea050c53b0141 0x11fc45a45678a7a 0x250c44f86c88bb3) (w 0x140c227856c8d73 0x24c4c5861c8df7 0x99413082090522 0x1644459827503aa)) (q (w 0x150c129858f0b1a 0x98230ec1870362 0x164430e81d503f2 0x7e60d882530b1a) (w 0x263410a81bf03a9 0xd640d885430966 0x262c0498582837f 0x9942488275004a))))) (q (q (q (q (w 0x170442f87ed0fee 0x9ac03182530b86 0x12cc0cd854308fe 0x992012c1870362) (w 0x94c2c881f90032 0x183a049c26b00c6 0x742c1854907a6 0x24c32684910d22)) (q (w 0x940eb81d50066 0x1e8413580630baa 0x150c0d884b3093a 0x66c12981bf08fe) (w 0x7e60c38359098e 0xd942a587330c1d 0x123c0fd81f9030e 0x18c049864d0922))) (q (q (w 0xd6426387a104d6 0x12740eb803303aa 0x11fc2a181b10966 0x197426984f686cb) (w 0xa4415d81fd0bae 0x154c2ab830b061e 0xfb450a855f1332 0x21b43fa881d0d16)) (q (w 0x14fc17d83db0c32 0xc2e0c383cf0812 0xf6a27bc1a104c9 0xf3c20482fb1266) (w 0x6cc02681d68c3b 0x25840b984908367 0x186430f886f0c16 0x11fc20483cf11de)))) (q (q (q (w 0x1fdc3fa829882e7 0x99452a84908533 0x3fc40687e68cbb 0x1c36063894e8d23) (w 0x1c46298853711c5 0xa46148829304e1 0x824149c8ad0935 0x134c46442098416)) (q (w 0xc3c24c420b874a 0x1c6606381008e2b 0x11062e686310881 0x17362a0830f07e5) (w 0x9d2318c4d50919 0x11da390c0c904b6 0x109c23c43898712 0xb344a34725877e))) (q (q (w 0x1db63f685c48e57 0x9cc138803501a1 0x39e07383fe8f3f 0x9ba3d1c3211271) (w 0x157a3d3c2bd019a 0xfc22a6c54d0872 0x216221dc0c10876 0x157e0c38439087a)) (q (w 0x24621bec18706f9 0x61c33c4807830e 0x1e060c387808cf3 0x22bbc1870aed) (w 0x61c2bd4001830e 0x1cce0c387328af7 0x15f22c2c1870b09 0x61c2c1457d830e))))))) (q (q (q (q (q (q (w 0x17560c385d48b07 0x17422ebc1870bad 0x61c2c045d1830e 0x166e0c3859a8b03) (w 0x34a404c1871321 0x61c42c40d3830e 0x8d60c382349027 0x7a205bc187016d)) (q (w 0x61c3cc41e9830e 0x6de0c381b68f33 0xcea168c18705a1 0x3b44284187830e) (w 0x160c2df81ba8677 0x20de2c185d48b7f 0x165242cc2850ee9 0x16f40dc45958aee))) (q (q (w 0xe9428c41b98ba2 0x1514063869090ef 0x2400786749127 0xd3233ac7cb0026) (w 0x205c35b47cb8b0a 0xac416382cd0d82 0xaec36288b2913f 0xffa362c1b509ea)) (q (w 0x137440948a181d2 0x22be20b8740915b 0x22d649585310fdd 0x17aa464c40b0fcd) (w 0x17ae400885f015e 0x9ca3e5c2f70f95 0x238e1298545018e 0x14f421f80c107e1)))) (q (q (q (w 0x246617d83e09223 0x133c25380490949 0x151c218830a9257 0xa9c2698a0c8617) (w 0x25160d888b29287 0x253e0d880bf04dd 0x40a405c5471015 0x2b4080495f82a6)) (q (w 0x26060d881d892eb 0x6fc0fe82a10ba9 0x21bc130848f004a 0x170c2e0885f0fda) (w 0x6c4129819b03aa 0x89c14187790ec6 0x1d2c259847f0986 0xad40fe81f8804b))) (q (q (w 0x14ec129894504c2 0x170443787f710be 0x66c2e187ed091e 0x7540dfc4b308fe) (w 0x9614480248987 0x7722e0c8010311 0x224413049838506 0x22460cd825303b6)) (q (w 0x133c253892b1305 0xa62012c0250fa6 0x3241f84983818e 0x96012878c930f) (w 0x12cc0d8819b0985 0x1a603483468987 0x262e12a82570f01 0x17a4c8c2fb0bb1))))) (q (q (q (q (w 0xb544a3405f8b2a 0x21fe024887e8b2b 0x5ca4a3c4ef1025 0x25c20b9c2fb0972) (w 0x1e32327c8bd0c9e 0x24ac0e249998506 0x21c40fc492b894e 0x24aa438c19b145a)) (q (w 0x21c20f9c1f3099e 0x134c33e82a50542 0x1d2c0f987d310e3 0x1e343bc82890ec6) (w 0x9428f87db1332 0x2812012c4cd099e 0x27aa0f9c4d3074a 0x1a1c344886f0c8e))) (q (q (w 0x118a266c47f0d02 0x135440944cf8862 0x23d447744d589ae 0x226c49744d78aa6) (w 0x194c38a474b8a76 0x24bc3a586950a66 0x1c5618784eb0a76 0xcb23b1c19b04c1)) (q (w 0x66c28b40438086 0x1e642e8451788fe 0x1e3612a82608ef3 0x12423e9c2fb135d) (w 0x15f23edc19d0602 0x161244dc5d1035e 0x155247ac0bb018a 0x16ea495c54b0542)))) (q (q (q (w 0x126a4ccc1bb0b36 0x13ac49789ad8a5a 0x26be067857c925f 0x1e7e3cf80010b39) (w 0x66c23f809303ad 0x210e17d88428127 0x4024e5c0b10af9 0x1612026c04d018a)) (q (w 0xc5c1f949e9819e 0x6f22c2c8f50b0a 0x6f60eb81db040e 0x27ae212842711b1) (w 0x75a4fbc05703b5 0x5f43814a078072 0x89c1724a0d82c6 0x28c60e68970945b))) (q (q (w 0x8a51ac3b90841 0x132441a40238032 0xe0c28844cb8996 0x8a42e8437b86f6) (w 0x28f60bb88528453 0x28fe117822b0ba1 0x75a114c22d0451 0x1744114820700be)) (q (w 0x1e32103c1430afa 0x81c0ea478d8542 0x281a103c1430f02 0xbc0eb40338066) (w 0xce01983f3006a 0x954503c7810935 0xa8c134425784ae 0x5d45174a41832a)))))) (q (q (q (q (q (w 0x1b0c37087870f06 0x291e0d8849e82eb 0x1faa3d6c0c90f59 0x940fa47eb804a) (w 0xbc601282f083eb 0xab20e9c02503a5 0x9410042ad804a 0x25ee012897a8403)) (q (w 0x1e52004c0250011 0x940074795804a 0x4e0128012801f 0x26c2342c0250d09) (w 0x9412349b1804a 0x9260128248848f 0xc8a4dbc025136d 0x9411b4323804a))) (q (q (w 0x960128402846f 0x17c0e885db0451 0x1ada0e8c1430afa 0x5a60b486cd02e2) (w 0xaaa114c0090029 0xacc22042ab8b02 0x1e3a201c2d11026 0xaec2af417582ea)) (q (w 0x24009866e8883 0x5b40b1869e8bb7 0x20b42e6469f901e 0x1ba40b886d8901f) (w 0x3c11446d9941a 0x1802506c013105b 0x123a524c0090026 0x2b43ae4a4f88fe)))) (q (q (q (w 0xc441f94a518d9a 0x124623f849094af 0x29662b982250299 0x23b435a80af0d7d) (w 0x295e0678a5691db 0x7d252ec4d30925 0x298e0f182390486 0x29960b2817d0df1)) (q (w 0x1b82533c1710ded 0x7d20bbc18102ee 0x15b20c0c2d3059e 0xcbc1c681f5871e) (w 0xb4e03a8306859f 0x176a197c00f1491 0x13bc28c438f801e 0x10c407a846689df))) (q (q (w 0x292653387728bb7 0x15823e5c2fd0f95 0x13c42894a6789e2 0x28c058883689e3) (w 0x29ae1d8850a94d3 0x254e46082a712a5 0x22e431e85db0fcd 0x7f415545db8a7a)) (q (w 0x29be498849e94db 0x189a41fc83f0b25 0x203c47745878b0e 0xc241fb480f879e) (w 0x29ce17a834894e3 0x20c2278c98509e1 0x109c009498582aa 0x25541ed4a75884a))))) (q (q (q (q (w 0x29de41d86f492ab 0x15824c2c4331309 0x1a2c2a942118422 0xf6c4aa886d0a5a) (w 0x11ea53cc4dd05fe 0x26cc0814a7b878e 0x25ee4e2897a9367 0x25524e2c1591229)) (q (w 0x10cc53b495585f6 0x1a141144a778852 0x8a6213842514ea 0x1a162128a751059) (w 0x13c080482d884e 0x15d6112857494fb 0x199253fc525114d 0x289c4b846658c0e))) (q (q (w 0xe64113851892e3 0x2b41e788568a33 0x8340f448578a8e 0xe9428787de944f) (w 0x1f7e2968a1c8a1f 0x28760ae83ab08d9 0x211e1ef884708c5 0x148a540c1511229)) (q (w 0x163c40b4a838776 0x250448a8623026a 0x30405683cf07be 0x2a1e2138394950b) (w 0xa9447184411191 0xca42c787f50542 0x252446886230c32 0x94c056853d079e)))) (q (q (q (w 0x29e44788331018e 0x1b0c03183cf0ed2 0x287a194c285051a 0xf14063847b0852) (w 0x2b419487830ed2 0xa1414688f10d86 0x22e446443298f22 0xaf440b843f0be6)) (q (w 0x1b0c3b486f9018e 0x110614287910a7a 0x1e2240bc28d0d85 0x1da4063880f1382) (w 0x165440b8a2f0f06 0x2a12194c32908a6 0xa143b486f90a8a 0xca64788329102e))) (q (q (w 0x16a409682850ed1 0x59437088c10c46 0xca40a788f1079e 0xa344788441102e) (w 0x29e608f8a248883 0x16543b480c71229 0x1656056814f079e 0x165437c80c11229)) (q (w 0x53c2208817015a 0xca647883cf0652 0x11062a085450ee9 0x164a2cac4531215) (w 0x163c3fa82750cc6 0x25243c486230c32 0x2b41e78331101e 0x205e06382530a8a)))))))) (q (q (q (q (q (q (q (w 0x482485c3cf0f35 0x1be2090c16508a6 0x15140908949950a 0x2362090c2a70dc2) (w 0x16544a44a898772 0x1b8409086fb13d6 0x1e0c48587f1054e 0x2b442b8791102e)) (q (w 0x23143b485450f1e 0x48647882850652 0x238c13a82a5144d 0x21b4218858f1246) (w 0x2a141ef89410c46 0x94c46280ad018e 0xa143b487870a8a 0x48609088f1079e))) (q (q (w 0xca63ba82190ef9 0x2312090c2890241 0x207c3df48178816 0x48640b8120903f) (w 0xfb233fc67f0fcd 0x13ac187874b0fbe 0x21bc1b247df8a7a 0x19742ef8301102f)) (q (w 0x66c23f81bf04ca 0x237c1f8485784a6 0xd944c781d091bf 0x66c26181bf03ae) (w 0x243a0e8c1b104a6 0x243a188c1af0622 0x129c25281a90612 0x242e02d89688353)))) (q (q (q (w 0x205a4a4c3a712d9 0x123c32686430b1a 0x205e129847f0336 0x1a9a3cbc79713bd) (w 0x5742c5496980b6 0x1aa24b6c6a30b17 0x16f451f46a982ba 0x1f2a0dec1bd03b6)) (q (w 0x54434845bd85d2 0x1f2e29e80c1087e 0x19fe21f82bd0cfd 0x187c2c889610b89) (w 0x290433c45c58c46 0x290614187508cf3 0x12a2542c5c507bd 0x259412344a989f6))) (q (q (w 0x33433f496585ca 0x33c0d788de8cff 0x2a36129867e9517 0x12aa0d2c1a50405) (w 0x18dc2314045808a 0x19543ed83648407 0x17b42f887ed0b8e 0x2a3e129819b08fe)) (q (w 0x24be437881d125d 0x4c004800f0c29 0x31c0608a489523 0x12a618f84a89493) (w 0x293a549ca8f1289 0x2a564b08a4f8966 0x215a54bc1810299 0x189c01948578966))))) (q (q (q (q (w 0x17bc2b240338b86 0xc244ef4565928a 0x22ee45d83f09533 0x9824a3c4ed128d) (w 0x33c1884261832a 0xae01583748623 0x15321bac4b30bb1 0x1514390454d8a7a)) (q (w 0x1c862a287ac8bb3 0x10ea399c2ed0e65 0x14ec40543d587aa 0x1eb625f89908877) (w 0x17a405c5431289 0x150c523405f8286 0x145e2578516928b 0x203a4c8c54514ad))) (q (q (w 0x1304485480f8812 0x224e20588929217 0x1b1245ac4091169 0x131426a46c58a7e) (w 0x1f2e20587ca89ab 0x2a3233fc5450cfd 0x14ec4974a478a7a 0x131e2638946925f)) (q (w 0x822348c40b0d21 0x2bc4a14209836a 0x193e259864e9287 0x205a38ac4b50e29) (w 0x103428748178966 0x1f7e25a87de8a1f 0x261246fc54511bd 0x15145454947881e)))) (q (q (q (w 0xd960cd8364930b 0x1612266c4b70999 0x14f438d45858a82 0x159629f85648e37) (w 0x1f2a2f5c2a70bd5 0x12cc54747cb814e 0x8262a1820894af 0x1c624a3c0c1128d)) (q (w 0xc241a1471980ba 0x53c21488929517 0x280a546c47d08e6 0x12e43ea4a8f82d6) (w 0x12bc0904a9b8982 0x2a7e21c85bc953b 0xd9254aca950bc9 0xb5a550c86f0b8e))) (q (q (w 0xebc00442d78096 0x263c24e4aa38772 0x2a9e0cc8264954b 0x243a554c44f1401) (w 0x31c2a2883f0a6a 0x102c20386cc907f 0x1af405386da9557 0x33445d87a6955b)) (q (w 0x251245dc545087e 0x1082557c30f09d6 0x217c3b64ab1888a 0xe861d085108edb) (w 0xd2212ac25504c5 0x94c2424ab3878e 0x2ade1278520956b 0x1eda55cca650dc1)))))) (q (q (q (q (q (w 0x14aa55dc4bf097a 0xf5c4c3452b818e 0xaec0d588b2930f 0x1e603c808a957b) (w 0x1d8a045c0cf1295 0x222c36b40cf84a6 0x2afe14587529297 0x232430c86101fd)) (q (w 0x31c35b407780ee 0x7b416c4ac1819a 0x8c24241ed83d6 0x293c326858d0b22) (w 0x94c259819b102e 0x14cc55240238362 0x14dc16cc90f04ea 0x263c1ac4817907e))) (q (q (w 0x263e52a8268907f 0x205a015c02b0119 0x205e0d8808d818e 0x2360d8830f0119) (w 0x2a6c3db84b70f65 0x8c402b8a5e9537 0x2a9629b85cc94bf 0x12e420885450119)) (q (w 0x16340d88092811b 0x1bac0ad86ce8127 0xbac17683ec9587 0x1c5429787de85d7) (w 0x1c560d8892e85db 0x27a23efc05311e9 0x20a2175c2eb130e 0x1532276c4ed062a)))) (q (q (q (w 0x3244d7454d89d6 0x239618788e48193 0x23d61a4803f0685 0x2ac2497c3bf0729) (w 0x8c44fb4987889e 0x103420786c8935f 0x12ec17d89d093d3 0x27de13d857093a3)) (q (w 0xbec32e853710d1 0x25ca558c19b097e 0xfea4fbc44b13ee 0x5f423b4ac5870e) (w 0x4d409b80fe958f 0x4de17d8942826b 0x3fa4a1c89707bd 0x229a564c415015a))) (q (q (w 0x2b360ad8acb854e 0x21da44dc1ab1135 0xda403748778982 0x134c25e851286d3) (w 0xaec0da8970959f 0x1240e249718a7e 0x15620e2c4a7094a 0xa9c057826301be)) (q (w 0x27fe29f89fe95a3 0x10241e7886d1231 0x2bc51b88c095a7 0x124e25e8492946f) (w 0xfea56ac1410659 0xbec4cb4ad7863a 0x1c8e391848495b3 0x280256bc44915ad))))) (q (q (q (q (w 0x15c4af4adb8892 0x262e4c581d692bf 0x2b761c3800f0659 0x15f2224c44914a5) (w 0xa2439c4a538196 0x41400e83e495bf 0x211432085a90156 0xc9c2524ae18c6e)) (q (w 0x28c42474ae38a06 0x1a4c34a87ed0ca6 0x11fc08e84eb1252 0xa94130492989a6) (w 0x28c617983fa84c3 0x1352572c43105d9 0x2b92573c54b0a92 0x131c2884ae5881a))) (q (q (w 0x2ac4299891895d3 0xc840c884aa95d7 0x115450641918e4e 0x10941ae445988b2) (w 0x1c008863295db 0x109c5764aef801a 0x436213810c95db 0x94c05180b10f3d)) (q (w 0x272e05189ca8f3f 0x2bba578c3d307bd 0x27d2577c6bb0516 0xe1c19649f58852) (w 0xe944e8820295e7 0x27864f084628407 0x2baa2a7c2b50a9d 0xaec26a4aeb815a)))) (q (q (q (w 0xbdc26c87e895eb 0x126c18c84988fd3 0x1c7e296871e8633 0x94c2ef8aa10bc9) (w 0x23f647e85929543 0x277c184840b1209 0x34003866f0322 0x21c433841918022)) (q (w 0xa0c3378aef0322 0xa2430080150336 0x646008800d000e 0x17d2482c41715d5) (w 0x218e0cd890510c6 0x5433986010cde 0x185414582890506 0x3400380110322))) (q (q (w 0x2bae0b889568323 0x11da2b2c2bd0ac9 0x6443194aef86da 0x64600680070022) (w 0x2bde0c882f30801 0x80a57cc44b07f5 0x10b43d442038826 0xcce199848c8f53)) (q (w 0x19ba246c4291461 0xf9c07180d5057a 0x2ac2c140d595ee 0x87c28440e3813e) (w 0xbcc518c4ab094a 0x14340c883550aba 0x18442ff831895ef 0xe741d283a307a2))))))) (q (q (q (q (q (q (w 0x235450288cd10de 0x1054257847f09a6 0xb9c2fe8547015a 0x13ac06a867307ce) (w 0x5457b86710a76 0x100414180ee85cf 0x236417983fb089a 0xd54173867501aa)) (q (w 0x3560c8835b06a2 0x25d2173c4b70e29 0x211450d431980ba 0xd5414188d88bfb) (w 0x17fe0c8835106b6 0x1a6c2c788150029 0xbcc20080b50fc6 0x17fc337853f01aa))) (q (q (w 0x3560c8848d0322 0x1f82246c52f0f7d 0x11743788155017e 0xb3407745ff8852) (w 0x19bc2ff84050ae2 0x3cc17980150506 0xd5446c80d50c7e 0x10160c8835106b6)) (q (w 0x19d4202828b0729 0xd5446c82f315f2 0x18fc0c8835106b6 0xa2c31940d581aa) (w 0x17fe0568a84880b 0x134c25e83cf0816 0x3543e084050ce6 0x6441ad835106aa)))) (q (q (q (w 0x233438f861e81ab 0xa24319419187be 0x5406a83518c02 0xe944e88664802b) (w 0xd561588a1081ab 0x25521adc4430281 0x162a31fc52f0a5a 0x18fc2a94665817e)) (q (w 0x108400480148cdf 0xee401280130ce3 0xe2423e8445004b 0x18403c438988ee) (w 0xf3c47e87f080f3 0xc7c4f146758816 0x1c561538a368de3 0x21143f6884307b5))) (q (q (w 0x1c7e48381da87b7 0xb62421c1b11235 0x241e2a281b1061e 0x277a48dc05d1371) (w 0xc9c49b4045808a 0x24de23f865c864f 0x255605282a704d1 0x156a4bac2a11135)) (q (w 0x24da154c2a909b6 0x110c1ff44db8336 0x25f620c897c926f 0x11fc1ba81b110e5) (w 0x14dc4a948738966 0x9ec1ff49b98a62 0x1044472427b8ae2 0x2f621880bc91cb))))) (q (q (q (q (w 0x22236c41508d9 0x1bc2191c323063a 0x1294518834f0716 0x260c33183ee9423) (w 0x20421f7c0c70fea 0x198e23b847d077e 0x20461e083b51419 0x1f924c1c63f09ad)) (q (w 0x1efa50dc547103e 0x5cc3ac4a31899a 0x198429689d2946f 0x144626985111046) (w 0x96c2ec83d70a71 0x13fe02e84fe87af 0xb9411389811481 0x163c32982928a73))) (q (q (w 0xecc1df8a0c8527 0x11f422188108bb3 0x109c506482388ee 0x208c21284491303) (w 0x1a1423b482382f6 0x1762342c9590e4a 0x274e23b847d0886 0x2fc542c4170205)) (q (w 0x176457586f502a2 0x176655f86bf126e 0x24de55f8a850d7d 0x56437a818b0d45) (w 0x2d449b814f02a2 0x62e55f86bf0bb2 0x1a144e984431301 0x16822ecc17d12b2)))) (q (q (q (w 0x176436e818b0bfa 0x1afc144873700ba 0x62e3a98a41157e 0x11343b38a1b0de9) (w 0x17f63b284290896 0x2b1c2138ac50799 0x5f441185fd08f6 0x70c19c43cd8662)) (q (w 0xfec184841711da 0x2afc35f805d0662 0x11ec0c186a28bfb 0x17f2342c3990752) (w 0xa2439b8a41079a 0x26ca2fec7650d0a 0x11f249bc3a902a6 0xe6434282298452))) (q (q (w 0x3f436e817d0c3a 0x1bec39586f50182 0x105c10c87650976 0x2afc35f805d05f6) (w 0xce207ec753079e 0x1d4c1e6868511da 0x27dc1fd87510612 0x17407e875b0896)) (q (w 0x1afc20b82190eca 0x1cda07ec2fb157e 0x138207ec0fd11e2 0xce61fd831d0642) (w 0x143450843cd8896 0x2842342c7590642 0xa2439b48f18642 0x23b40a887569303)))))) (q (q (q (q (q (w 0x146c35188230dba 0x17419881c3082e 0x134c14487370d7e 0x1bd455f855d0d0a) (w 0x134c518451b889a 0x1b1c29d85471047 0x274e39b875f0a1a 0x3f41fd814113f5)) (q (w 0x3f6496844b0eb2 0x1bd43af883f129d 0x15c4395813b0562 0x1d442258abf0d7e) (w 0x1cdc49684e913ee 0x1bd207ec0fd0512 0x20fe15882cd129e 0x169c24e82d701f5))) (q (q (w 0x2fc2f885f30caa 0x2bac37a81510af2 0x1b744768759078a 0x12cc3b285d90316) (w 0x290439b89d30362 0x1d7c29d847f0512 0x198a16bcabf0d7e 0xd0c4f1817106e2)) (q (w 0x205c45d83090dea 0x14ec1e28a410362 0x12cc1e78abf0d7e 0x15e639b8a370e6e) (w 0x14ec3b286c71045 0x1d7c14487370a8e 0x1d7c31682890af2 0xb5e16b875b157e)))) (q (q (q (w 0x8f628e823d0a15 0x21bc32383331051 0xcce23f86810d0e 0x12e42e5860d093d) (w 0x15e61188820893f 0x17662188407143d 0x134c306c4af132d 0x198e1e789e68c8f)) (q (w 0x197c3fa8a771191 0xb92343c227159e 0x14143438817855a 0x31c3898a1309d2) (w 0x251c37a8163059a 0x1d6c1e785450d7e 0xa2c52082890e6e 0x13344f282e49043))) (q (q (w 0x1bd416684d30d0e 0x155a266c3cf128e 0xab4102855b15ce 0x13a42664687853e) (w 0x251c37a8163018e 0x1cdc410875f079e 0x1afc52085450512 0xb342b7875b0516)) (q (w 0x151435f89470dea 0xa2c520875b079e 0x4c40168304899b 0x109c03a83790712) (w 0x15c42228a0d1022 0x1452016c25109ca 0x70c1d48a230c12 0x20b41c442518eb2))))) (q (q (q (q (w 0xb412286a304a2 0xa2c35f84e90a06 0xa2439b84bd0a1a 0x5f4172822709a6) (w 0xb6266875d0ade 0xc2437a815307e9 0x12b402b842908a6 0x141444786a30ae6)) (q (w 0x1cdc172802d0476 0xa2c35f80c70512 0x1d740be8a410eb6 0x14142b7402d899a) (w 0xb6389802d055a 0x1c8411dc2591135 0x167c0ce87f712fe 0x54c4af871f138e))) (q (q (w 0x31c2a2823100ae 0x9bc11d897e848b 0x67433d899e84a3 0x25fc39082510a6a) (w 0x1d620cec0c70a8a 0x12c02e8091078e 0x138c00281a484a3 0x4bc21284270246)) (q (w 0x73425141238262 0x1fdc137897f033a 0x4042d0859f0fda 0x1cc1288123013a) (w 0x1bd40fb82450d46 0xb7416182cd0fd6 0x1d843aa82b105b6 0x1afc06385450e26)))) (q (q (q (w 0x5f4520875b0516 0x134c1448737097a 0x27628684cd0eba 0x283422784a108f5) (w 0x1d641c48425084e 0x274016875f011a 0x1d6c266875d02fa 0x1afc14487371482)) (q (w 0xa2c316850d0516 0xf142278228805b 0x8643af409d945e 0x5f404e8759011a) (w 0xa2439b8a410eb6 0xb43b2828b0d7e 0x93c2808816813b 0x162c41f86a30ade))) (q (q (w 0xa64317859f0b1e 0x31c3898a771432 0x1d7c0d8875d0c5a 0xb43b2809d0432) (w 0xa2c35f8a410eb6 0x25b2091c2890e6e 0x48c14c81790b3e 0x8643af81b114ee)) (q (w 0x1d94316809d0eba 0x1cdc35f80c7005a 0x1d6c144828b1482 0x13e41ac875e805b) (w 0xac4437856f09d2 0x15c2c589c70b3e 0x5e437a86a3017e 0x3f43ae814f02c6)))))))))) (q (q (q (q (w 0x12e429c409d805a 0x140415684f90ebe 0x169415885c70ade 0x55402e897d138e) (w 0x1bd405f80fd0eba 0x274389802d107a 0x20fc4b783588247 0xd22097c7f710de)) (q (w 0xf24038809105a6 0x40c351804b049e 0x1d7c097859f0b16 0x27409187590432) (w 0x2fc07e875d02aa 0x1c6016883d0dea 0x27044db836f08b1 0x1c204ec71309f2))) (q (q (w 0x105404e875f0362 0x290401680fd0eba 0x2afc35f40719302 0x18f450b407180e2) (w 0x1bd40aa8acf0cd2 0x13a42b8842908ba 0x1d9414487370ade 0xb407e875d00e2)) (q (w 0x40e1138abf0d7e 0x105450e85a30cc9 0x1d4439b86a30247 0xb1c11b87950dea) (w 0x1c4c08182c3059a 0x3f43ae80710eca 0x40e55f86bf005a 0x1d7403881230ec9)))) (q (q (q (w 0x2afc35f802d01fa 0x18d4097875e8247 0x9ac0e5846d0276 0x1d740aa897d0eb2) (w 0x2afc35f80bf01fa 0x228c0404131805a 0xe64048808f00c2 0x40c4be87590262)) (q (w 0x3f43ae81550266 0x2afc35f80bf005a 0x1a8c03981790596 0x18638987eb0246) (w 0x23e1d2813b0eb1 0x190441f875f08da 0x1842cf85a90fee 0x5540e580710eca))) (w 0x9ac01680fd0eba 0x30cabf0d7e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(17,486445388296265769),(18,8855450585157538005193),(19,127006949040225),(20,114362699792517),(21,515042602433362833698198765704),(22,1148535565676945460),(25,8437774580403684574902514461474823),(30,15503270023),(33,1035941177416278159),(34,1040440377788924055),(38,84628054391816724358004743),(47,21761550277852453192908804),(48,631407757753703677594838573087),(49,1491011),(52,936859236700463249),(56,1148550409083920436),(59,4219246330294658328979492876386436),(60,62871558931741709610090631),(61,72845455265533977341075596),(63,557139212270719285252192338054),(69,93696104843578564000686087),(70,3800421132487614603289),(71,571993284628021483018128072756),(73,1072164276793173001989989507113),(75,1531272253495500819),(76,124824616379946375282081811),(77,1148550410023805104),(78,9408924972110090608692),(80,1612358493171146822),(89,48362788857869380527128708),(91,983009019246889179402557710361),(94,4685909892270431633440),(100,14647106643980540108804),(103,1387141674270367785),(105,212945636025492529259076435972),(106,508960090112991302),(107,9371635123209427206198),(111,3121461),(113,1823994134646661126),(115,122060220391571),(117,1148536115969646727),(124,99135164164157825475747865),(126,1148541614467588148),(129,1148524019731111988),(134,8302034745000006516893),(135,1085491218744901768),(140,864791189852061719),(142,1720444884228038750),(143,130306088181958),(144,92915846938711),(150,10330568524685056933913),(151,1022615548591631653130129973273),(152,5679706096778966697008641641619487),(154,84628312650749450949697556),(155,4169432588900574339101),(156,15680241429891399680048),(157,1040449724912943272),(158,140203907621071),(160,14899929223),(161,548888),(171,12986944728738331615257),(180,869283245211238424),(185,56630687899689),(186,67102467042792163319709720),(187,123705863905308),(192,860288145685758111),(195,1842008535035191302),(196,25502408817),(197,1085491219683418164),(198,11400619292548458135574),(199,11544076420),(200,3984965142666524524564),(211,1144045712428294318),(212,589329277412942570910952865814),(217,89464348038143194538647559),(219,3456759802610970293228846808983953707041439748),(220,262460819745340580137078677510),(221,10847144907794660253702),(222,402913099930024543022337191212044221743110),(223,10957937993564689965097),(224,17047036030),(225,13422338100),(226,1071983717122425000),(227,1035923583082487942),(228,1035927981531652230),(232,11601985134577760847696680548346873424597974302724),(233,132507124498604),(238,100067437764742),(244,38085074311364760144543774),(246,864796144030818462),(249,4685981958661636628553),(250,140202632405191),(252,108202661146027513818218537),(256,132507124760780),(257,62128917299273),(259,27038962371691806019827908198121344988148683292676),(260,108210298305266000844955695),(261,4169401058205624664096),(263,11437512780695877312527),(264,115457101795695838296924199),(265,48382538588180),(267,128452426897000134244352014),(268,17114734823),(270,209462871343172),(274,131957436235919),(282,33853833920188962826453008),(285,2150098842696874520912291057254404),(286,628946386445504106124770025649),(287,140203907211423),(288,8818579612809165349060),(291,1085473625552068770),(292,77077913403047209287803025),(293,4685932415216370892853),(298,1387141674538803220),(299,32702415028987521927355516847590023453765615820804),(302,109963377156150),(303,1711434936193818669),(304,1387137825644060713),(311,1396149973036613654),(315,14362001462),(316,13614165527149926465544),(317,140202632470711),(328,11437512783995016241190),(329,8783325739561622014519391881191462),(331,1270082716897075218),(333,1144046262788145329),(340,208914792947741),(341,32038784983802034472189980),(342,869298643609600157),(352,3113067),(354,869299739899117598),(359,1148544363179597958),(360,2576128490155799620174094440783916),(363,1035951622306390068),(364,19608222563468536569923854163635388438),(371,124826276857168573564903465),(373,8296352314547184466384474482073604),(374,38387564200847579227545673),(375,4685959436814605025312),(376,1013424278723928224),(377,896305396087570564),(380,1603338648525840457),(385,936861435924906117),(387,13691822212),(389,572010484829069367),(392,217903744076398367667885776903),(396,84628054328772927718367254),(397,12027736546106405347334),(401,8043748802220925706402),(403,127008694264015),(404,1085467574210969654),(405,963883583378350214),(406,1035941177416278150),(407,981897982156013608),(409,943345977305908543191161380937),(410,102761941663535759114797065),(411,38387748699815163384758304),(412,1148549861274738889),(413,123709488029855),(422,15053020595190753755202),(424,80273342496808),(426,17113538623),(429,123709756727431),(430,119860593524899),(434,886454532439260765690788126724),(436,9887945740058032709636),(437,1040449725181534344),(439,132507124736176),(442,1603338096756564009),(445,13577312604388730724423),(446,21103786607845173499510295188161822761),(447,7748752016770491319457928652120096),(452,9408920465212263964832),(455,981897982156128310),(458,981897982155882520),(459,12027736547755672788998),(464,111225344864161882050240585),(486,1148549861476065481),(490,103367511418528140332621849),(491,36876591371248181212135443),(493,15385052980218423705636),(494,1544783056203186196),(497,235850747641876),(503,124830113694359265424629785),(513,144295676237479092629783422816950273032236),(514,84122438516868),(525,127008023060630),(528,1080983771162443888),(534,12986944727089064181791),(535,103366958043227526810714191),(541,1720444884228038718),(544,126456051982423),(548,1013428127551193233),(552,208915732537373),(564,1932097572764778528),(565,99135754568056224505602065),(566,1585320400517333017),(570,208915396993069),(578,1387137825644027924),(579,131954817998920),(580,109962437632040),(582,25502294099),(584,1603338648861311012),(585,13134590746617285255204),(591,19608405122490663825724948915696222233),(592,140201759989950),(596,1085494517682479270),(609,4685936895723972198441),(611,279808000370424893023302664236),(613,1860051524471373874),(615,12987079838376420630608),(618,34156176199688194714189870),(619,549498534073352265),(621,31435871645533457785102356),(624,1148549861811667150),(627,15906472108),(630,108203214796074646000820303),(631,111225344837137533896097839),(632,7748791630851748451635522859499567),(635,1387137825643855877),(639,3578997150458598105113),(643,12987016787982040105033),(644,1144046262788145326),(645,1144045712428351662),(647,34155954870293305093668937),(648,508967238012371012),(651,1603343596663513129),(652,13577744987886713684072),(653,571996308455415246800213123124),(661,819741999438700567),(678,14093884491596093415511),(679,14093884494345341984823),(687,2576128491667288936085707345477676),(690,314470925933343350887830331423),(691,1720444884026662999),(698,9408920467961177161871),(699,1751936540138848260),(700,38387564223371074385289233),(701,1769950938648330244),(702,1787965337157812228),(703,3246996281282739380244),(704,1751958533056086060),(705,1823994134176776196),(706,67963718123630520544414784668303507460),(707,1544794052796022852),(708,229254080528444),(709,84628386437713650757320721),(710,3547433),(711,3547447),(712,3547445),(713,103366404595866019574505497),(714,1148541614802854045),(717,1769972931565568044),(723,3514649),(724,3547417),(727,2892061),(729,3514653),(730,3547421),(731,1603338648525807652),(732,3350817),(734,32039854985041848588976134),(735,252559716987521837668862312452),(736,27985436785),(738,12581165904207831965716),(739,3481897),(740,92366023761972),(741,99136086609449551411879961),(742,103366958002694580072947734),(743,122408425186410819356295234),(744,1783483730447679532),(745,15385134061506068627506),(746,1819512527466643500),(747,1842030525603495980),(748,572010484828651540),(749,1062190940680720777388721643541),(752,2531609),(753,12545173127189793939476),(756,14056905430104596054036),(757,27984830493),(759,3137847),(762,1387138925356941337),(763,229255758544932),(765,968387732626989206),(766,72543851211628247509442612),(767,32644834448724170046251033),(768,756685010740740136),(773,3481929),(774,1603343596999467076),(775,15938536383717355175986),(776,14610298737421724516418),(777,15790962431127678763058),(778,900800198816596040),(781,3481969),(782,468422195371646984),(784,186922882719764),(786,105563585749045),(788,17046683688),(790,117657945448500),(792,13134590744420275560516),(793,105562915258500),(796,257520848090868998546473385992),(798,3514721),(799,554002134774513737),(802,1724931989905801296),(803,195720653889604),(804,1085478024269406344),(807,35667370426227678654046246),(809,3449191),(810,3481959),(813,1080944183911415920),(814,31435687178092720689545236),(817,3579091737048976195604),(819,963850593599782998),(822,25503309946),(823,1711427239008731209),(824,8855419053362740609158),(825,684627416702812184),(826,3210048753788418170905),(827,13134568226420125245481),(828,51177427936563469212387985891740778502),(830,62126433935401),(831,4685869359321881919519),(833,14899929111),(834,9371986439163458682932),(835,940892767501284344102105235522),(839,3137877),(840,35666780058348179494715412),(846,8855121781692070961176),(847,88521356574736),(852,84628386437713650757304337),(860,900803498021822473),(866,4686022490505305563183),(867,1080990362929848372),(873,14094316844858177626215),(876,869283245211238428),(888,1040445877025079497),(893,140203236532431),(894,549468294953017369),(901,26598655675502555599937556),(902,3800421132487614472212),(904,48382538571796),(906,396361850742521885),(908,693273021577906737622934560788),(909,38386863157014933818236950),(910,93996011761017758568054792),(913,267426484172752676454618398740),(914,8892344075503711551645),(916,1391679912071200804),(917,140202833617055),(918,12987016787980630360089),(919,14428987415),(920,25501859899),(921,3911083585281550499844),(922,1531277204183556121),(927,3246933219341406224404),(933,2576168111189302633407583976308806),(939,3246933219341406208008),(945,1387141674136125481),(949,84628054130599149541924872),(950,15385071003411683811348),(956,2150098843603716468584700197396484),(960,2150190453584585897409895756611588),(966,169328750534692),(971,72241841081616430636793990),(972,14647012062339038109700),(973,169880452743188),(974,123314603042287727034376258),(975,421969742839352174943318755607416806744070),(976,1612345296749518889),(977,1040455223679312073),(978,7121262956098378498064),(979,11437553330685045162015),(980,8276094662233603991438454914547743),(982,1603338097092108329),(991,25502367857),(992,981902380337037398),(997,572004983512473625),(1001,186923084349513),(1005,1603338648525545477),(1007,123615875086324775648419849),(1008,3579091717803831664662),(1009,1720444884563509310),(1010,1720444882952577055),(1011,12618104422856315822102),(1012,14021056782020878377033),(1014,3416421),(1015,48382068801565),(1016,1387141674270367769),(1017,140202162643142),(1018,3383639),(1019,3383607),(1020,2547993),(1021,2393542229418190921537392270819348),(1022,292180447927025258976732454934),(1023,126035018231857714196570165),(1024,3416445),(1025,3121505),(1026,4501491996077509509200),(1027,314470321470415540720478142508),(1028,102762605773346755779280900),(1029,11437445230550093045801),(1030,2810137),(1031,56630687899670),(1033,262470492037476332793191841836),(1034,11437512784544503603222),(1036,186922815791124),(1037,122060220391577),(1038,3383679),(1039,25703694449),(1042,11363464594523139842073),(1043,1253416),(1044,13208400242012188368966),(1045,1085491220154278048),(1047,2531613),(1048,292183169190859650092543246358),(1049,13023973340269748535390),(1050,15237560108916392214578),(1051,262463237744553761983627837444),(1052,3449141),(1053,140202632290463),(1054,140202162528415),(1056,2548021),(1057,93696104915636158239940630),(1058,3416405),(1059,3579091737048641044500),(1060,148568824826192081376132628492),(1061,327704),(1062,3449173),(1063,24785488329527494355091468),(1064,123709487833238),(1065,1085491220020011168),(1066,314473646385435442613838397520),(1067,4685936895723972141076),(1068,126455179427894),(1069,9408852893621573304462),(1070,140202162249881),(1071,3416373),(1072,217895582757101217208311398420),(1073,328793012924915737),(1074,26599393603823845285068820),(1075,2924885),(1076,31435687268180657363517460),(1077,1909563628957499421),(1078,3514709),(1079,3383655),(1080,508963386433118249),(1081,35667112023200105824165929),(1082,1148541613997547673),(1083,111225344864155832655675433),(1084,1144046262788087982),(1085,1085498366040318149),(1086,572004985458630681),(1087,14429773959),(1088,3121509),(1089,20737638460),(1090,14362550358),(1091,110514072592393),(1092,14362001432),(1093,17046904958),(1094,900803494868099096),(1096,31434285166996323473629192),(1097,3468379729263694389268),(1098,549468294953074717),(1099,1387154318989631508),(1100,3137879),(1101,2150098843603716459575852614696964),(1102,38387896201690914952200230),(1103,767599900499239686596781842456),(1104,122060220588179),(1105,140202162643145),(1106,27985395772),(1107,4501442454831938109472),(1108,4501442451532866355232),(1109,1387141674270367780),(1110,269902968419197937927569391660),(1111,900812290423848985),(1112,2793801),(1113,11437512784544503603238),(1114,47833655189533),(1115,314473646569853338256467804192),(1116,3514711),(1118,10920940895137580785702),(1119,1008916274136948761),(1120,1531272257320951837),(1121,7121168378313757147160),(1122,1384472),(1123,4685909874126006566943),(1125,13134523173381421309993),(1126,549498534073352212),(1127,15503794311),(1128,13423345733),(1129,131953610039350),(1130,226506643800084),(1131,963862685005815845),(1132,119860593524928),(1133,186922883014676),(1134,38386973837479377417846816),(1135,232759326963785807757710770198),(1136,3121433),(1137,11437373172956055117849),(1138,812120101642940573180854870041),(1139,120410952949910),(1140,1387137825643986969),(1141,38386641647448567889256473),(1142,10470227989),(1143,186922882973769),(1144,1144046262251348169),(1145,71333560125763489279221905),(1146,114362699776135),(1147,1481732661419999252),(1148,756683907134595081),(1149,29319698112917294421278728),(1150,93392766584045328883179545),(1151,864776896871931929),(1152,2793753),(1153,93393873393196100668145686),(1154,1531264009037488153),(1155,2109625641027444606210823382442006),(1156,84931392655893696445202454),(1157,99136086568917154631327761),(1158,12986944728738331598873),(1159,217903744076384856869003640854),(1160,103367843446410118131081241),(1161,1950087779065298969),(1162,3246996269736189411348),(1163,154487289954324),(1164,1531272257321115668),(1165,732891939128613175295111102489),(1166,10920801283548662513672),(1167,7379409246058533036055),(1168,72845455256526777146785932),(1169,235299515310100),(1170,124828933210833736237334566),(1171,27649851505),(1172,38387748713329811161595945),(1173,208914457518133),(1175,72846082648514208631816216),(1176,3137895),(1177,103064763441275221303656456),(1178,196271013724220),(1179,18777455028960228797822079963597250568),(1180,123709756727494),(1181,118210789040275),(1182,140202833797310),(1183,47152460819958130486222870),(1184,4353854988144777281556),(1185,12545173127190263799828),(1186,108202919607636518030991401),(1187,4353868498393568108569),(1188,812120101421584147895967621137),(1189,17046683672),(1190,9408708775685859311775),(1192,572005537026596895),(1193,4501491991128901591069),(1194,1387137824704405529),(1195,1013428127618302111),(1196,1085491219684516000),(1197,1013424279126278301),(1198,1013430327111319709),(1200,3481957),(1201,1607822453923676189),(1202,596745436616959212169813287069),(1203,292183169190859650091066851350),(1204,864770298191618057),(1205,572004986331258911),(1208,38387896273771601955577903),(1209,140202833797270),(1210,17613609734229285804612571495567343620),(1211,12618104422856248598550),(1212,12987016787981637361696),(1213,1148539962314211487),(1216,12952436776),(1217,486445940266909769),(1218,232759326963785807757710794759),(1219,9408920465212465315952),(1220,93696104699460627078701094),(1221,3300654586388159899672982579534833490765873156),(1222,13208400238713585934383),(1223,1607818055877165076),(1224,103366404595866019775832071),(1225,127008023060646),(1226,1148550411634475184),(1228,262474118076930293647676858374),(1229,130857387614409),(1230,812120101089506725772310945817),(1232,2109588490735310581555671108583432),(1233,968378385771577503),(1234,118203875909655),(1235,7121262964898364047376),(1236,93696104699460626340372505),(1237,515044718975996963971539378321),(1238,108203399286036679835312166),(1239,89464680084040120937947153),(1240,1148539963723579554),(1241,2109588500407897874208609993408520),(1242,14021128836867210838052),(1243,9408924972108614082722),(1244,486437141824823325),(1245,1715930838636183620),(1246,1400689309610598431),(1247,4685909874125201203225),(1249,140202833797255),(1250,26599393428168064775651345),(1252,119688342092277903713206338),(1253,1787965339506745350),(1254,15827450544176243048456),(1255,11474018942780788867080),(1256,229255758413897),(1258,112713431916677),(1259,25502253147),(1260,118211393167519),(1261,936859236700397703),(1262,110514207260804),(1263,1040440377788924038),(1264,3579091737048506728468),(1265,114362901143750),(1268,900803494868099159),(1269,1013431426019229853),(1270,314473646569911886701293928480),(1271,1720444884563640414),(1272,7895918079571503816727),(1273,1531272257320755225),(1274,14429184071),(1275,140202833797303),(1276,27985117261),(1278,122608969900183),(1279,11437553313092724842521),(1280,1013431975842226336),(1281,1013423729102028959),(1282,4685981960860727042128),(1283,32702415028987521927355516847590045967915260461060),(1284,1035950524204638342),(1285,15680241429891131244592),(1286,119860593524788),(1287,123709487833241),(1288,1144046262251233478),(1289,15973802081),(1290,1720444882952839230),(1291,1585320401456857113),(1295,4685896381471549210644),(1296,10478448724796764299284),(1298,1085497267669508272),(1299,38085074311364760010285086),(1300,186922882899988),(1301,186923486879764),(1302,869299194304921649),(1303,1085491220154228896),(1305,1387141674270367764),(1306,72543851193610551338541168),(1308,1085491220154384585),(1309,12986944725439259844633),(1310,8892344074403931463833),(1311,14610330271413866733609),(1312,12952453172),(1313,1013431976714281113),(1314,1148548761964372158),(1315,4685869359321881944095),(1316,58337386136381010359820311),(1317,1387141674136125469),(1318,1148548761964232863),(1319,1603340847884345380),(1320,123155503644693),(1321,119988322814684698729660420),(1322,2924853),(1323,1400676112652476457),(1324,631421964071222995437049077910),(1325,302093036513242585241462652948),(1326,1603343596730744868),(1327,125732454672478996179132433),(1328,1607818055877279780),(1329,72844643581776435227148424),(1330,123705863938078),(1331,115457101795695841719599151),(1332,262463237744585288282276012038),(1333,76775681952659249403863214),(1334,32947139568993738032529436),(1335,115759001155155279460483110),(1336,103370499912668569754288150),(1337,114362699284549),(1338,1013431426018943123),(1340,8892344067806862033072),(1341,1013431975439237265),(1342,84628054328757533280468999),(1343,4390761990389680799776),(1344,26599393437177463254990868),(1345,1085497266327330992),(1347,68010231796101449700802584),(1348,8302016732800856170688),(1349,114362699776071),(1350,68010194857511878219997204),(1351,1013423729102020761),(1352,981897982156275784),(1353,35667149065303742411612201),(1354,1391671665397932068),(1355,549700692145365843807275499662),(1356,1040431580756099143),(1357,1080990367828746281),(1358,761170466546966615),(1359,2576128491667288945096755628883974),(1360,11400551738554248929284),(1361,1013429776953188485),(1362,103366958002694579468787734),(1363,11363433067675876753413),(1364,1148541613930782880),(1365,123155503587415),(1366,756690509506084885),(1367,7261417109033268289162141384499241),(1368,3615958195350012239892),(1369,1013420430231478408),(1370,1387138925356982292),(1371,1085498366040219793),(1372,1013415480079400988),(1373,131954817966121),(1374,93696437024583479422476329),(1375,1253428),(1376,711652309847171095),(1377,8486204919017993150497),(1380,10330613559580409667606),(1381,36875816589983236523032605),(1382,36875816589983236523008025),(1384,549498531724279837),(1385,235851083227156),(1386,8486502191234996043975),(1387,123709488226505),(1388,1603340847951962185),(1389,1013428127551529120),(1390,8486484173537817460935),(1391,106115086336040),(1392,1589819049121095685),(1393,140203236450511),(1394,4685981958111478079561),(1396,500914421643819640010504582637496452988972),(1397,1013428127618572447),(1398,1013431426018992285),(1399,1013431975976476832),(1400,186922882465811),(1401,1035942826683719814),(1402,2576145827059189989532399892381751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48e2d4864108d9 0x1d7455f86bf02aa 0x4c6098802d01fa 0x1844345863d0859) (w 0x55420a80b70d0e 0x2dc4708686816f 0xeac351817905ca 0x184098839d0746)) (q (w 0x1d9438987610eaa 0xb407e875d00e2 0x29040818abf0d7e 0x1c641e86f480c3) (w 0xb64c0802d00c2 0x190415485d70f51 0xae42d085a91002 0x2fc38580ff0566))) (q (q (w 0x1d54476841500e2 0x1afc0ad8a410ec2 0x1d7401686dd0516 0x19240e1406181fa) (w 0x1cd402586a305ea 0x167c30c81050d52 0x1cdc52088ed025e 0xb436e815b0512)) (q (w 0x1d7414586bf082a 0x1d9404e875f01fa 0x23b4540406180c2 0x1cac31686f5079e) (w 0x1843ad802d0dba 0x2452038cabf0d7e 0x1d6c31683cf11da 0x31c038409d8d7e)))) (q (q (q (w 0x2afc35f80610eb6 0x272038c75d1482 0x290435f80c702b6 0x1843ad80710516) (w 0x155a016c02d0dba 0xaec345855314da 0x250438d85db056a 0x31c207893f024a)) (q (w 0x1afc2a387610862 0x1d9c520853f0516 0xaec1554061805a 0x8ec1394071856a) (w 0x1f8c34d858f04de 0x154c2ab84df00e2 0x14fc2a387610eaa 0x284c55b86c6813b))) (q (q (w 0x118c35184e90732 0x207431e858b13de 0x1a34340868b0b52 0x1afc1448737013a) (w 0x1d9c520853f0516 0x1c42b1409d805a 0x229c31a84df103a 0x27407a8a1705de)) (q (w 0x1d84053809f0156 0x14fc14586bf0a8e 0x27601687671482 0x24a4402808f0ebd) (w 0x1cdc2a384bd09a6 0x27bc40e88d4811f 0x148429184e909a2 0x1a8c127802d0ece))))) (q (q (q (q (w 0x290429f8399074e 0x27e04e802d0ece 0x4040eb826d0ac5 0x122c2d4858d103a) (w 0x18e440286410c6a 0x1742e4809f08c6 0x1afc14487370a8e 0x1d9c520853f0516)) (q (w 0x1cca04fc09d005a 0x21bc0d983df0f42 0x122c180858d108a 0x190431b863509ba) (w 0x12cc231880513c2 0x2de11e85228157 0x134408f892511a9 0x27640558399016e))) (q (q (w 0x12cc23f89bf0dea 0x1d6409d875f0362 0xa0c2a38761013e 0xa2c35f82890e6e) (w 0xb43b38a410a7e 0x27604e80610eb6 0xa0c04e808f0ec9 0x1d9c520853f0512)) (q (w 0x1054030875b005a 0x3e2047c28b0d7e 0xc2419087590386 0x65c0388560813b) (w 0x13fc1ed8589103a 0x13a430386050b92 0x284c04e87590386 0x1d8420a83fb0276)))) (q (q (q (w 0x10a429f82830a8e 0x1afc030875b011e 0x290414487370516 0xb4204ec02d0ece) (w 0x27e4137855309be 0x1964328858f1002 0x12cc23f8415093a 0xfec1ff8309016a)) (q (w 0x14fc2a387610eaa 0xa4c34a409f8362 0x2ae29f85610d36 0x10d404e809f0ebd) (w 0x1d6c04784290856 0x290439b86bf00c2 0xb43b382890516 0xabc27e81d280c3))) (q (q (w 0x14cc4dd408f855a 0x29c26f8070813b 0x250438d85530aae 0x29041f780c70d02) (w 0x14f416b85470ec2 0x1afc205802d0ece 0x1c6030875d157e 0x1294253804903b9)) (q (w 0x27e27d8a0c8093 0xa0c09d818b0eb1 0x1843ae82d70512 0x17f207ac02d0ece) (w 0x3d43b286850a36 0x1d9c030875d05ae 0x151c26b40f5805a 0x1d6c1e78abf0c5a)))))) (q (q (q (q (q (w 0x1d9c3b284d301ea 0x15e435140f9805a 0x11ec1cc83c709a6 0x1cdc25e80f90eb2) (w 0x5c421487650512 0x1d6c038843f0dea 0x1d74016876701ea 0x27c10040f980c2)) (q (w 0x4044768725084a 0x16a4305833d07d6 0xe64311861f08f2 0xf3c214861d11de) (w 0x18b435f805d097e 0x28bc0e18759157e 0x10a421f86f502e2 0x3e407a875b00e2))) (q (q (w 0x1d74016876705ae 0x2062016c98100c2 0x16f2030c7191202 0x1fca038c313061a) (w 0xc2424c409f870e 0x118a07ac53307f6 0x251a07cc4350736 0x10dc0ab40fd879e)) (q (w 0x4be11080808207 0x2302098c5471595 0x16440578133912e 0x55e31b88450c82) (w 0x1e20bcc2230a11 0x2943734079877a 0x65e3ad818b8d96 0x14dc0cec5330cb9)))) (q (q (q (w 0x5432d41a587c2 0x1fbc05787108367 0x7363f786da8387 0x1f0c0eec3cf0e29) (w 0x60c22442218dda 0x8de052876a8453 0x8ee50a821513dd 0x206a11ec1ff06d1)) (q (w 0x14fc2a7424588ae 0x22e2a2808a84a3 0x274212cc54109d9 0x104c06a426d8826) (w 0x9be25c88e481ab 0x21ca149c4170631 0xa9c0e142998a86 0xaa612983648387))) (q (q (w 0x1bc2155c54505d5 0x101c33142af869e 0xb1e25c891a8587 0xf5a165c2fb07b5) (w 0x12cc26d42d38a8a 0xb6e2a18a9285af 0xcca175c4b9120d 0x14a407a42ef8962)) (q (w 0xb662a082d881eb 0x24da049c4b30125 0x102c030405980b2 0xc160a1879e80c3) (w 0x1c520e8c54303a1 0x26c1ca43139372 0x21ec100409b8dae 0xcce4db89948633))))) (q (q (q (q (w 0x209219ec98903a9 0x1d403c4359854e 0xd962128a4280f3 0x2a8400e80190cb9) (w 0x6c40df88ab03ae 0x660cd847f04a6 0x2b420583cf122d 0x179c436880886d3)) (q (w 0xfc40e783810bea 0x1fdc3fa82750b26 0x1341298545079e 0x1ed41b4810100a6) (w 0x14e20580ad018e 0x2b402985df0909 0xde63ac805384a6 0x2bbc4ab43818e82))) (q (q (w 0x77c1a34387889a 0xe764e685e68737 0xe8e23b836d08f5 0x217c2e3898b11d1) (w 0xe9e07d85a10b4a 0xea61e783dd0b99 0xf8a1d5cad507f5 0xdc44f143d78a66)) (q (w 0x2a415443db8686 0x171c2f6885f090a 0x9d41eec5f10caa 0x1734406829287c3) (w 0x23dc13743eb879e 0x14d4489426f879e 0x66c4828ab10c46 0xfd620b83ef815a)))) (q (q (q (w 0x194216c2f1021d 0x1961e2802902de 0x1166432853510d1 0x46e08d84250845) (w 0x108e0d885430c9d 0x1f9a236c4f91425 0x177c18087f50556 0x15140c3848510ca)) (q (w 0x66c12983cf130a 0x4040e785f4830f 0x237c31785a90b22 0xf3c06380ad0fce) (w 0x277a0e7c2530a8a 0xc0455042ab8656 0x754118805e88f3 0x304348405f83ae))) (q (q (w 0xc8403441d5815a 0x122e06c897280d3 0x14cc17c87db0e65 0x14cc47744a3897e) (w 0x13361fa875a895b 0x135e07f87df0209 0x276a26dc4310475 0x275c40944e3864a)) (q (w 0x72c147436186c2 0x13b60f08a2489cb 0x43a0b2c16512b5 0x13b61b8837709da) (w 0x18da181c0670605 0x352136c72d04da 0xa3a06ac20313ea 0x14bc45244f984d6))))))) (q (q (q (q (q (q (w 0xb43a944fd8c6e 0x1ce0398920805b 0x29f202ac0550681 0xd5c27044ff8186) (w 0x10e1c8804289c3 0x22521c8c35d0645 0x163419e45058a8e 0x8a0d5c1ab0b1e)) (q (w 0xf14199433d89a2 0x94c20582208a13 0x1dea110c3e70daa 0x88611085158506) (w 0x108228dc28b005a 0x11dc0868539884a 0x73c38484291406 0x1dec129840b0cfe))) (q (q (w 0x1b54016851b0506 0x1edc144874d0516 0x261c5008420821b 0xe241108427084a) (w 0xb4145810d0fba 0x215c28a410d8f6e 0xf343ee82890e9a 0xa0c4ef4221814a)) (q (w 0xa24210c8cf0642 0x11f42218a348a37 0x14e22a7cadb08ee 0x153c11086ed084e) (w 0x1f0c56d851b0faa 0x1b543db802d021a 0x11e416b410d8516 0x1c22110c253090a)))) (q (q (q (w 0x6c41ee89a9107a 0x145423cc2530a86 0x15c11a45398e9a 0x7f40eb8abd0a9f) (w 0x6fc26183dd0522 0x94c0d880230032 0x1f7429d82830ef6 0x66c3ec84b30a72)) (q (w 0x10843ea41fd8e9a 0x15fa0fec28903fa 0x1dec12980ad079e 0x1f0c207874d0506) (w 0x1f3414486d503fa 0xb414587b7021a 0x7f60aa81d4821b 0x2b410944218dee))) (q (q (w 0x1c3c55a87168a73 0x4d45134563815a 0x176413a83f10996 0x31c2a288e3054a) (w 0x163c1e782531466 0x1fd431185910b52 0x4d605688db0c32 0x253416284330841)) (q (w 0x140422082ad05ca 0x159c36f877d132a 0x148426884e90626 0x1a944d383c90a46) (w 0x158c09a87390d52 0x18642d48591103a 0x2b41e788db0c46 0xa2446b85f4855b))))) (q (q (q (q (w 0xf24336852287e3 0x1ab4210c52f049e 0x21b434686a907be 0xfc42f385910b4e) (w 0xa24156874304ee 0xf82156c0ad0506 0xab408643e18362 0xa442a742ad805a)) (q (w 0x75c26281fb157a 0x130c0df83dd0032 0x14ec0cd84b30046 0x154a0fdc1b104a6) (w 0x88c53542918bd2 0xfc616e851f0a46 0x13160ae80571341 0xfc41728227134e))) (q (q (w 0x84c14f829109a2 0x2b40cd84b30a8e 0x882265c55d03f6 0x158e3be854f815a) (w 0x108c4d380ad0989 0x1316113819b0966 0x148c1dd854f071d 0x15bc22a84e9098a)) (q (w 0x202a1ddc8a30ae2 0xe9a262c25307ba 0x57402b87570602 0x12cc26286a5015a) (w 0x13143bb80630336 0x3bc00889b103ee 0xf240a083ff016a 0xb3428f85230ad6)))) (q (q (q (w 0xa0c1dd82b105ba 0x2b431088e88283 0x1934325859110da 0x13440fbc19b149e) (w 0x4ec26585630282 0x1ac20a0c2890506 0x1a3435483df0842 0x179c2c885a710da)) (q (w 0x1dd40568253090a 0xa24141813b0282 0x1fc415281b68283 0x16842cf885f0fee) (w 0xae415983d30602 0x1c2c48a873f1592 0x2b41298155017e 0x164427b81b68843))) (q (q (w 0x235434683d30fee 0x2b41298553119a 0xa844b283f109a2 0x14e40e6829f054a) (w 0x20f43a785470d8a 0x1d1c12984210de6 0x50438787490e72 0xa0c03182ad0276)) (q (w 0x434016828b0512 0x11d421a82d08283 0x15844f783d105fe 0xf7c1f2853f0a8e) (w 0x21b434687b909d2 0x164410c8a13103a 0x17d43d985df0bce 0x2b43da87930442)))))) (q (q (q (q (q (w 0xa0c3b742ad8336 0xa243a082ad07e3 0x23e170808e855b 0x8de1ac85e1046d) (w 0x43401681410559 0x1cbc14c4141882a 0x6c452b83d904ea 0x4ec36782210a86)) (q (w 0xa2435e84070d96 0xa6614186c104a6 0x37e13080df08e9 0xb4c05882b5040d) (w 0x12cc11081bf113a 0x94c0cd81b108fe 0x92c4678a98840f 0x10c44c282070d9e))) (q (q (w 0x37c36486d1079e 0x1af436082530a8e 0x75c01781d0855b 0x6fc05180b104ea) (w 0x6c4259822114ae 0xab4365813b0d9e 0x66c36486d10a7e 0x74636082530d7a)) (q (w 0x13a414f8a2d0845 0xac4550856f0ec6 0x12cc11082db0162 0x74436b82190d9e) (w 0x1af414186c104a6 0x74636482990512 0x7a42a881ab0c1d 0x9d455080cd0ec6)))) (q (q (q (w 0x295c16d84df0162 0x11fc25980230442 0x94c1e7819b0362 0x20cc26741e98a8a) (w 0x92c18d83970706 0x37c4c28603040e 0xf3c0a18253030e 0x61e218853d0a8e)) (q (w 0xb4145814103a1 0x12044484141821a 0xa9c568822714b6 0x12c35a88ed0a46) (w 0xe54087842706ee 0x10741ed838d05e2 0x151c12983c508fa 0x14fc51786bd079e))) (q (q (w 0xddc05b41d18d96 0x2b6c28d8395040f 0xa0c360855d03a2 0x28bc1e2847d083a) (w 0x7a436741d18512 0x1b5c22583330d96 0xa0c35e86c103a2 0x1b2414483c5145e)) (q (w 0x74635d86cd0da2 0xbc4504803f021d 0x102c0e7403f878a 0xfc10c874f0f8a) (w 0x11f41ed8a2f0852 0x158c3eb424b878a 0x92c190844b0e9e 0xf14517847d07b6))))) (q (q (q (q (w 0x8843e3424b84d6 0x1f3c3a28219015a 0x1d02125c2890496 0x8643d982210512) (w 0x74412587b9015a 0xa2c016810d0282 0xa6601f83da8497 0x28bc284847d0896)) (q (w 0xa0c3b98717078a 0xb4e141877c855b 0x43412583f1055a 0xdc4545424b8282) (w 0x280c3fa838f07da 0x25041ef852b0c32 0x11f429e83cf0816 0x146c103838e855b))) (q (q (w 0x28bc20e83c515b6 0x109c47682ac840f 0x54c0ea42ad88fa 0xe4c37b8521134e) (w 0x14f4156838f1406 0x10a420e820704ee 0x1dcc1e28a2f08fa 0x744141824b0aba)) (q (w 0xb408681410516 0x2b42058a1e840f 0x31c5178429055b 0x564510829c85e3) (w 0x91c2f386ad0b66 0xd6416e824f05c2 0x1b9c0cb8523054e 0xf1423e842706ee)))) (q (q (q (w 0x54c07d41978e4e 0x12c2f986ad0b4e 0x2b405f89ff049e 0xe343808521068e) (w 0x65c3e08a030726 0x11f420e825305e2 0xe420cbca2f078a 0x146c1ed80b706ee)) (q (w 0x11f420e819715b6 0x2de2ae83c5145e 0x1d140fd813b0f8d 0x1d1412983e0832f) (w 0x23f42424247818e 0x2b41e7840b0612 0x91c3e388cf13be 0x14fc12981970f76))) (q (q (w 0xa0c10380b70e8a 0x4340a081d10512 0x2de125828b005a 0x74405b82890701) (w 0xb4086828b0282 0x3ec0ac86e4832f 0x2d435586b912ba 0xe1c42883cb1522)) (q (w 0x169c4ff86ff15d6 0x12142ef85e70fee 0x65c3d780ad12b2 0x74412982890e82) (w 0x92c145802d021a 0x3ee0a080b70f62 0x4363a0819b12a9 0x2de05b80fb07e1)))))))) (q (q (q (q (q (q (q (w 0x3ee21f80c10559 0x50642f88450bc5 0x1e340eb80970f01 0x217c42285c7074e) (w 0xc042d085a5045a 0x10543ab86a91342 0x1ec435586b9015a 0x26a437f817102da)) (q (w 0x12cc0d8854307ba 0x94c3da8793029e 0x26f44ff40978336 0x1b940b186ff02b3) (w 0x27fa0cbc2530a0a 0x1b9437f810d1082 0x65c3d8817d02e2 0x25c3d982190f72))) (q (q (w 0x25e14487410336 0x2941ac80bf0739 0x60c37286ff0d72 0x94c0a7817d02e2) (w 0xa0c04b876e821b 0x1ce204bc28b016e 0x65e3a28743026a 0x14ac354816d0d49)) (q (w 0xf3c31189150b52 0x53c056813511b6 0x81e2688ad083a3 0x2b41e7840b1229) (w 0x1b9a116ca49029e 0x27fc380816308a2 0x91c10c87c4848f 0x8843fb868d0f7a)))) (q (q (q (w 0x23a405685df0b22 0x91e3b888d704a6 0x53c096c3690259 0x74452489148497) (w 0x91c05683cf0816 0x25520e8c0b7029e 0x289436f84d1152a 0x1aa2123c19b02fa)) (q (w 0xe641e486a50246 0x10540fb84d10a46 0x1dd405682470ee6 0x158a091c2e3029e) (w 0x8c0fd84d10776 0x1c120fbc2df082a 0x1aa405f86b102da 0x12142f385a71592))) (q (q (w 0x53c0fb80ad082a 0x27320fbc2530276 0x1ac42f380bf00ae 0x5c40c184850e0a) (w 0x94c0a787c7015a 0x289441e87028307 0xf7426885631352 0x6c4129802303f6)) (q (w 0xb8c0fb81830a86 0x74409d81230276 0x732091c0b7012e 0x105421086f302c6) (w 0x1d3a0c1c2530e92 0x13445688547127a 0x1d140be8a250db6 0x94c17182df0306))))) (q (q (q (q (w 0x1c540be86da8307 0x1d0c1e7840b032e 0x1d1a0e6c73904a6 0x1ce40e681830276) (w 0x2dc04b80630246 0x10c416140978506 0x25e14480968247 0xa8410a8037106d)) (q (w 0x28c05888b7054a 0x151c05e83371062 0x10c4091853d11ba 0x6c446f4037879e) (w 0x11b406684330d9e 0x5f40b186cd0d6e 0xf3c12987150d6a 0x289419e86ce817b))) (q (q (w 0x1af405e8aab0432 0x2a0c04d40bd8512 0x15c4011845509a2 0x26e36b82190d9e) (w 0x1b5c04d80bd0d95 0x1ad204dc2890d7a 0x2f60be8a25040e 0x2f43668aab030d)) (q (w 0x151c12986bd0da2 0xb7c14186c10136 0x25c364828905c6 0x230a091c28b016e) (w 0x14140d886b5118e 0x66c09d86cd0d9e 0x48c3658547017a 0xb7c36082530136)))) (q (q (q (w 0xa2435e828305c6 0x2dc14580970d92 0x1dea04dc02d012f 0x1b5401682830496) (w 0x2de04d80b70516 0x1f5423c81fb0fb9 0x1d3405b87c30276 0xb4141877b0512)) (q (w 0xa2c04d87b70daa 0x2f6223811a816f 0x13d40da8209042d 0x1f9208dc2bb041e) (w 0xa2091c9ff0bde 0x2b401641638642 0x11ec20e847c8307 0x166c2fc82be836b))) (q (q (w 0x7de45883e483a3 0x1002103c4191119 0x2b446d420984fa 0x102c189420f881e) (w 0x11142b842158db6 0x1e143e586e0842f 0x260a123c6c30df2 0xf3c125c4d30976)) (q (w 0xa761448768849f 0xf0423e42bf850a 0xb86145876885bb 0x1ce43b783f50059) (w 0x4ec17086c1057e 0x17fa171c2bf0ee2 0xb8436084d3097a 0x1b04205802d0e72)))))) (q (q (q (q (q (w 0x1dec17183cf05c2 0xa0c36142e3857e 0x258c33b42f1850e 0xbc4171431b8336) (w 0xa449d80148667 0xcf61e3832109c6 0x6f21a3c2830f05 0xbd41a4804b009a)) (q (w 0x66c25e80ad034a 0xf1c19e87850816 0xd1c141878b0d4e 0x1db42d085c3135e) (w 0x12f40cd83f50b8a 0x69605682e3092a 0x6940dec2830e75 0xafc17184d30542))) (q (q (w 0x19f40de41a58666 0xb415f82e3034a 0x6f63948558834b 0x12f40cd89550bd2) (w 0xcf6153873b09a6 0x9a21b8c3f50f05 0xa0c3c743818f36 0x69617181a50707)) (q (w 0x1e3c1c7c3f5016d 0x104c25685b68723 0x179c43685e512c2 0xe5e1c182e28727) (w 0x6421cec3f50dc9 0x134c1d3c2910a5e 0xeee25e8415015a 0xafc39d83dd8336)))) (q (q (q (w 0xa0c199802d072e 0xfd437f42bf85c6 0x2ac429984588667 0xf8643c8a10872f) (w 0x6f615381bd12a9 0xafc1f6c2830f0d 0x1dca0d2c2e3034a 0xdc436142bf87da)) (q (w 0x1ebc1fa86ca85c7 0x2f40b2800886e3 0xf14254816301e2 0x221f6c003000a) (w 0xb8a1f8c427084a 0xa1c0d2802d07da 0xb21f6c27d0506 0x102c4e2440185c6))) (q (q (w 0x9dc35383cf083b 0xa1c47686e105e2 0x3c403284238506 0xfb420083c502c6) (w 0x2d40d282870506 0x232a032c003000a 0x9a44b085e707ae 0x66c15380af10d6)) (q (w 0xa3c1fa809a82c7 0xb40e5850d0d82 0xf5e1e2842c851f 0x11dc36f83b307e1) (w 0x9744fe816308f6 0x42408383d70ede 0x19401689df051e 0x1960e58003034a))))) (q (q (q (q (w 0x97614182850e75 0xa7439c43b380ca 0x1d3a032c0650766 0x1e4214ec219050a) (w 0x35c36b83f5016e 0x194286829d0432 0x125419481a5005a 0xa3c39c40d7834a)) (q (w 0xca63b4829d8512 0x27f441543b3834a 0xbcc1eb80d90556 0x4240838045008e) (w 0x69438b83b3051a 0x91a022c2bf00ca 0x108a06cc0e514ea 0xbcc0788aed02de))) (q (q (w 0x2d4517847301b2 0xcac1e28283050e 0xab433940d9808e 0x3c621480b50cce) (w 0xd24036817b048d 0x117c1a981b5060e 0xf1406c80f101ca 0xa1c016855d0656)) (q (w 0x1b602382850506 0x180433983f50c29 0x13ec03680e90642 0x19425584a7008e) (w 0xa1c0d2802d01ae 0x1cea023c27d050a 0x11c022406585c6 0xa1c0324045857e)))) (q (q (q (w 0x11e1428283005a 0x102c1e780ad0701 0x10a40ea406d8336 0x11f4239814f1572) (w 0x1b415386e113d6 0xb413b873b0a7a 0x1e440d283c5055e 0x69415f80470432)) (q (w 0x1bca023c2850506 0x106c032406d8666 0xb40228287008e 0x11f2022c2850506) (w 0xbc2023c1b5150e 0x3cc1944045808a 0x1b0206bc045034a 0x11406b80d985c2))) (q (q (w 0x694170828e808b 0xd0402884a281af 0xbec25f860b12c2 0x1da406b8ade81cb) (w 0x159a074c28501af 0x1e443c288db0d1e 0xbc4078c415015a 0x86406b802d0506)) (q (w 0x6940228a1309d2 0x1140138208820f 0xc84032402781ae 0xa1c14180270956) (w 0x41c07480d7005a 0x12fc0cd8396804f 0x4d436b404585f6 0x186056806080cb))))))) (q (q (q (q (q (q (w 0x53c02b8a7b0d65 0x1ee41b4812d0202 0x73c3e7842900c2 0x102c06380ad00ca) (w 0x1d3c01687c50dae 0xf7a032c0270382 0x19206bc3cf080e 0x6ac2e840659116)) (q (w 0xe4c3c6862304c2 0x94c25f819b11de 0x252a074c3111396 0x41e31487b907ea) (w 0xb202cc0bf00b1 0x25c3c84107820e 0xb419888f10a1a 0x2972032c065020e))) (q (q (w 0x25e0cd848514aa 0x26d2083c4110e31 0x248a084c4d3054e 0x4d4016412d8c7a) (w 0x2720b7c40f004e 0xbec26981890976 0xa2c365409d8496 0x134c31f8952834b)) (q (w 0xd418241d58976 0xd6129827304e2 0xd43088a5304e5 0x1f4c07c80a30162) (w 0x21144fc863d07ca 0x1a6c34986990b1e 0x94c13580630ac2 0xbec20985470a7e)))) (q (q (q (w 0x82606a8782806b 0x6ca123c8810311 0x272c51f40e181c2 0x226c48e88bd00a2) (w 0x16342c882610f1a 0x124c05180b10c9a 0x9ac03184d3012e 0x12fc0cd82fb04a6)) (q (w 0x2564497804680a3 0x5f44ae80510daa 0x1b2417d81630d6a 0x1af4366851b005a) (w 0x2314013828b0da2 0x9c614586cc8367 0x22c130878d14d1 0x19342c785910356))) (q (q (w 0x9ac0318677012e 0x15140cd825309a6 0xe244a880648117 0xe5405e84250d6e) (w 0x1ad40be80470772 0x94c1e7850d0e2a 0x9ac46789df063e 0xe2204bc8c5004e)) (q (w 0x15c40be804708de 0x194084889f0d6a 0x17942f6818912c2 0xf64242876d0bd2) (w 0x233c4ef831f012e 0x14404582530d92 0x1b2c01684bd0336 0x134c145884b0da2))))) (q (q (q (q (w 0x6cc013826b0a1a 0x11a04bc8c504e2 0x1e5c27d800f077e 0x2f44b282c9038a) (w 0x5f40478a470d6e 0x102410c86b500ca 0x1aec36586d502c6 0x9c135828b1096)) (q (w 0x2dc17d8331118a 0x9c40d98097005a 0x23e27c8026808f 0x23a04bc21900c9) (w 0x29a20b1c047118a 0x94c0cd886504c2 0x16443fa8991157e 0x102447786230c32))) (q (q (w 0x9ac031878311a2 0x6ae1e7878b004e 0x296c2f3848307c5 0xa9c0578ad10ec6) (w 0x2a220d9c9eb0dc2 0x6cc23b847d088e 0x6ac5478abf04a6 0x5ac013853f079e)) (q (w 0x28420d5c73b0a8e 0x1744064855f14e2 0xa943fa830105fe 0x12f433e89270116) (w 0x151c29f826b00c6 0xb401383cf00ca 0x1e3c3c2873b0f16 0x1940d587848193)))) (q (q (q (w 0xaf43c386f9141e 0x9c03282b50576 0x12841b688d88357 0x5ac229887508ee) (w 0x18ac305890a8367 0x1e0c4bb88d10812 0xee41e086a704e3 0x1e142a284290e76)) (q (w 0x10242c3427d8896 0xa3e3c188d112ee 0x2bc1fb876d0c4d 0xa3c1ed8abf0612) (w 0x27ac37084d3079e 0x1514066827d08fa 0xe8c214844b0f0a 0x1e3c25e802711b2))) (q (q (w 0x291213ec73b0432 0x9c439d428f8a06 0x29cc18d42718a8a 0x9c455f810b09a6) (w 0x112c2388785019a 0x5dc35385710852 0x6cc37c827d02fe 0x9c39d878f097a)) (q (w 0xac41478219042e 0x11c0b181ab0f0e 0x11c3c3410b918a 0x6ae0d78a6882ff) (w 0x22070c0e107fd 0xd9423d83a3013e 0x1d8c15386e102ee 0x66c247864d0b22)))))) (q (q (q (q (q (w 0x1e3c07084d3097a 0x1e1410c844b0916 0x149c29f854500ca 0x1e0a04fc02704a6) (w 0x11ec4f583af00a2 0x1b843c5873b08ee 0x9f437c40e182ee 0x384227844508a6)) (q (w 0x2b44070c02702ee 0x58c0bf802704a6 0x6ce462804709a6 0x1443c1899b0191) (w 0xa84286878b004e 0x299c274873b0cfa 0x6cc032881f0ac2 0x231439d809f0216))) (q (q (w 0x326023816302fe 0x1240e281eb03a5 0x9843c681aa8093 0x164455e88b3090a) (w 0x94c13580630b1e 0x27ac23b41ab8336 0x1c520d9c6e102ee 0xffc3c283cf07d2)) (q (w 0x177c3fb8273016a 0x10a40d982a70ec6 0x13ec0d5869b0ad2 0x864032804909d2) (w 0x42c13580c90f1e 0x27c01382530f16 0x58c0bf88c50e76 0xa9c530409f808e)))) (q (q (q (w 0x12f4070819b091e 0x19410c878f09a6 0x94c04f852d0a8e 0x1cec0b1817f004e) (w 0x11e01688c5008e 0xc04051889b00bd 0xa9415085c30066 0x19f42fb808b0322)) (q (w 0x18c25e84d30336 0xf3c203854504d6 0x18c15289748067 0xcc39d405f84d6) (w 0x1e14023878f0f16 0xb401388c50662 0x1034127878e8117 0x1e14023808b0f06))) (q (q (w 0x1e2c02880268117 0x4ea028c8c50e76 0x326013809f84d6 0x14401640e1918a) (w 0x22c3c780e10f06 0x22f455e823480a3 0x1e3444d85ed0b86 0x28c05882cb01be)) (q (w 0x1142a383930a7e 0x1e0c03284bf0826 0x9ac03180690432 0x94c041850d0f16) (w 0x112034c19b004e 0x94c135806301d2 0x20e20383cf0a8a 0x101c0418187012d))))) (q (q (q (q (w 0x1cec02380690f0a 0x9c46280510f16 0x1a601680510786 0x104c4a482cb0c0d) (w 0x20e3c188d1097e 0x1e14045c407030d 0x19404183310276 0x9c135819b0432)) (q (w 0x14403486a70f16 0xb402388c50e76 0xc2c236806480d3 0x1440238783004e) (w 0x22c01640838f0a 0x20c198821900ca 0x1cec02380270f0a 0x20e028878b118a))) (q (q (w 0x22e01388c5013e 0x91437c82bd0069 0x284c27484fb11b2 0xb4032808b0f06) (w 0x1a404183e70432 0x11c013878b00a2 0x14606e85fa806b 0x19bc1c280e50d11)) (q (w 0xbec101824b0a22 0x1a61d284c109a6 0x1a201ac28b0069 0x1b5402386d10826) (w 0x1a646280350d7a 0x2af44a482351179 0x17b42e1860700be 0x37c16580cf0f1a)))) (q (q (q (w 0x12fc12985470726 0x2c405182fb0336 0x1b4404b853f008a 0x2314016850d0d7a) (w 0xcc40348207004e 0x1b2a02fc047006a 0x9c01680c90066 0x1b2446286bd0da2)) (q (w 0xd4361805f016e 0xef41a44033808e 0xa65518028806b 0xd12023c0c713e1) (w 0x19c201ec325007a 0x29d4212805f801e 0x4c02f4069884e 0x20e0bd82dc80bf))) (q (q (w 0x20c4ae844900bd 0x12ec3a6405f82f6 0x8743df408b9576 0x2bd42b0409785fe) (w 0x18c34586990aa6 0x27e2a3853f04d6 0x2192067c3f50e89 0x169c08040e1833a)) (q (w 0x1fe414940e58be6 0x174444d879904ea 0x3a6129826b00c6 0xe1a067c0cf0f61) (w 0x3c4019410b82e2 0x5bc3c24163805a 0x277a0b7c7870066 0x9c1358289119e))))))))) (q (q (q (q (q (q (q (q (w 0xc183803c82ff 0x61e0ef84aa807b 0x9c135803d13be 0xfec22b80ee8323) (w 0x14004816f0836 0xe2c0bf819113ba 0x9c13584a513c6 0xf601e803301e6)) (q (w 0x121410680311331 0x16a42c888150202 0xa94150862f0b1e 0x102c33a83f3121e) (w 0x151406380ad079e 0x64612987bb0f92 0x64409ac40f0269 0xcc01683090642))) (q (q (w 0xe9a0cec495004e 0x65c46b81ab897a 0x1e1405b84d30512 0x6440ce80ad082a) (w 0x125401e83090642 0xcc013802d04d6 0xec41cd403d8662 0xdaa0c8c31f0952)) (q (w 0xf40b7899303be 0x1ac01a403d8512 0x5be0ce817e806b 0x9ac3c3813b0f76) (w 0x1d0a0bfc03d004e 0xcc0b788d70776 0xcc405b803d005a 0x32601e80c902fe)))) (q (q (q (w 0x86439d83dd0f1d 0x4ec50984e902c6 0x9ac01e817f0192 0xf60198027005a) (w 0x22e42af869913dd 0x19d41f982a50542 0xf842748309040a 0x9ac03181a91422)) (q (w 0x15141e7802d04a6 0xcc2058027018e 0x14343c5809700ca 0x102c1e780650a8e) (w 0xd543fd40978066 0x27ac1c4814f1126 0x2b428680970df6 0x1c5437080c70a8a))) (q (q (w 0x102c01e8253079e 0x25e0168033004e 0x27ac4a88ab908f9 0x8640c883c500ca) (w 0x1b8404b878f011e 0x1e141e7840b0e2a 0x9c016825301e6 0x4ea047c03d0066)) (q (w 0x1e8c01489dd030e 0x9c135808f0642 0x17a40de4029807a 0x235c37384bd09a6) (w 0x5f40e68183045a 0x134c148408f88c2 0x235c04bc0ad097a 0x5e417240c98e86))))) (q (q (q (q (w 0x19d40d4829f0536 0x31c12983cf0816 0x2f4012847c8277 0x4ec06440bd80d2) (w 0xb40328547011e 0x2dc286851b0066 0x277c18f83090662 0xa24013826b119e)) (q (w 0xe22047c03d0052 0x2dc286817d00d2 0x12f40de40c98662 0xd642c8868d0336) (w 0xcc013802d04a6 0xcc401480b709a6 0x4ec33a87428277 0x146c0168033054e))) (q (q (w 0x9ac46789df0612 0x4ee0148289004e 0x102c2a289030909 0x4ec37386db079e) (w 0x1cac02380c90306 0x277c184831f011e 0xa4144851b119e 0xb4129826b007a)) (q (w 0x1bf2014c033004e 0x5c00085ad052e 0x49c05f80b90186 0x16cc08280ff0256) (w 0xd6415385e70b4e 0x9c129826b00c6 0xcc0ad802d014a 0x1b201ec033082a)))) (q (q (q (w 0x72c1b880cf10a2 0x79c14a88b30376 0x16ec11e8129022e 0x1e642bd85990b56) (w 0x14bc1e88ad10602 0x30c38a83e50a52 0x40405a80bf0172 0x9ac0318495046e)) (q (w 0xa9c052802901e6 0x16cc2d385df0fee 0xf41ac85e710da 0xcc013802d04a6) (w 0x15c2df88b2807b 0x45c11e81e7052a 0x49c09585990b56 0x2fc06180f70f32))) (q (q (w 0xa9c052826b00c6 0x179c2d985df0fee 0x2da047c25306b2 0x8342df805d09a6) (w 0x9d440a88d10062 0xf4c00e8ad1011e 0xf94294852f07a2 0x9ac03184950e2a)) (q (w 0x177c3fb80a50052 0x94c1ac85e710da 0xf40198027005a 0xf614487828063) (w 0x66c084408f8052 0x1e0c05b850d1576 0xa420b808f0e82 0x164434685e512c2)))))) (q (q (q (q (q (w 0x9c016825306b2 0x22b2018c0310066 0x15842a9842b0576 0x14fc2a380f913de) (w 0x23e10c84e900ca 0x9c13580631426 0x9ac031808e8173 0x1e6440a408f804e)) (q (w 0x13741e8861105a2 0x151c07c85530c26 0x105413580630a7e 0x1a2c42286370b1e) (w 0x67c12984f710da 0x28ac31185910bea 0x105405c40c3815a 0x18dc30c881d0f16))) (q (q (w 0x67c436868b108a 0x16443f882a10bea 0xa43c18a2b0c46 0xb40138033015a) (w 0x1e3c246824a8173 0x28ac436868b0172 0xcc05684150f06 0x6aa05cc029005a)) (q (w 0x10543a080ad0336 0x218c01340c989a6 0x2da07bc033005a 0xa4019802d0192) (w 0x23a07cc0f70193 0x1fc4024819f0542 0x207431b868b0bea 0x1864422886d0b22)))) (q (q (q (w 0x3541f2874d0c46 0x3e42448749015a 0xb4013826b0192 0xa240198029082a) (w 0x2fc0aa873e8093 0x12602480b8811f 0x1aac114806900bd 0x66c3b685c3135e)) (q (w 0x14343a08abb090e 0x1ec437280b70512 0x2e60148033005a 0x2fc0a9808b1365) (w 0x23e43508399077e 0xe1c041847d00da 0x1b617d8417084e 0x3dc0368327065d))) (q (q (w 0xa4013817d12ba 0x1b6a036c033005a 0xa4067806d073a 0xb401980ad0172) (w 0x23ac55c406d8512 0x27ac20b8477029e 0x1be2045c3270f06 0x22c214844d0246)) (q (w 0xa40168033004e 0x105c04e408b8dc2 0x22e036808a8173 0x105c17d84bb00b1) (w 0x1e0c3c786f90d4e 0x864034859500be 0x9c045806515c6 0x1b437080290066))))) (q (q (q (q (w 0xc4024806d0f0e 0x1263b68a5e8063 0xcc26682890e85 0x1e1401480310f5e) (w 0x178451940318062 0x1044127405981fe 0x9a02fc0310066 0xc4014803306f2)) (q (w 0xf43a0406d80be 0x17c014806d0117 0x1b63b685c280bf 0x21b4080833507e5) (w 0x174c30985a90c4e 0x132405683cf0c1e 0x9c063854504a6 0xcc0188411005a))) (q (q (w 0xaec15289988193 0x238c13a87f1056a 0x13c56985f30bce 0x94c24a81070202) (w 0xb401380c70a8a 0x32401980310822 0xcc01680ad0a8e 0xf3c48c404f80ca)) (q (w 0x13c2d08845015a 0xc40198411005a 0x19605b8782809f 0x13e02f8029009e) (w 0xa243c740c98432 0x32403080cf8e9a 0x17c01380330062 0x8643db4027805a)))) (q (q (q (w 0xa402f804f004e 0x10a40a78690804f 0x4f44f5847308fa 0x1c543c186e1078a) (w 0x31c056840b079e 0x94c28680b70a8a 0x93403b4029805a 0x7b4040800500d6)) (q (w 0x27ac09f80ef030a 0x14042b889c312e6 0x11cc2b6813d09da 0x1e0c22583c5145e) (w 0x143405b828d0f0a 0x2dc3b48029050a 0x72c42582850a1a 0xe245548068800b))) (q (q (w 0xa40a789148053 0x2b41e787150dc2 0x1e1436181190816 0xb414681cb04a6) (w 0xa1400283cd0512 0x2a743b84031807a 0xc43ba87770ef6 0x1401e83cd050a)) (q (w 0x7d41d54005804e 0xce225803187f6 0x1df2027c1890f21 0x47442c405f850a) (w 0x13c340881d00be 0x9c00284290512 0x13c142877a809f 0x17e05b878e809f))))))) (q (q (q (q (q (q (w 0x1834495837b06c1 0x134c050897110aa 0x1fb4275826b00c6 0x1a5c30d86950ca6) (w 0x1a4c400854704be 0x17c21484af023a 0x1e2c0138789009e 0xb400282890f22)) (q (w 0xd3c1c689e2809f 0xc8c01f4077878a 0x6d427683db06ba 0xfe03b83c508fa) (w 0x86c0f584e71449 0xf144f18201034e 0x2b438e89fe8103 0x1da43c886c31572))) (q (q (w 0x12c2268185024a 0xdcc5318241006a 0x7bc0f88a25031e 0x69c10d821f03d6) (w 0x53c0168285051a 0x2dc0408303007e 0xf1401380050a1a 0x7840874035809e)) (q (w 0xfe1e285210632 0x142c10d803514f1 0xf140138077007e 0x19201ac005009e) (w 0xd601a804f0a1a 0xfe51c84ed0101 0xfa027c0050381 0x1a6c21d403f804e)))) (q (q (q (w 0x1964ff82bd0b1e 0x20a403bc5c10ca1 0x4843c283fb0612 0x1e2c3c784eb095e) (w 0xa2401387890a76 0xf401a8005007e 0x1dc0504005809e 0x20a01ac3fb0612)) (q (w 0xa0c39c403f884e 0x1de056870d009f 0x11dc1dc8443065d 0xb2041cadb08fa) (w 0x212c56f874700ca 0x3260138283016e 0x11ec379844b0e9e 0xb7c3a083b90216))) (q (q (w 0x3de2f5802c81df 0x13843a7843b0d26 0x1b6c1e287470e9a 0x10940da84430f46) (w 0x2b6c04180ef065e 0x20e3a082df0562 0x13a077c0270065 0x104c41386bd0842)) (q (w 0xb437980ef0e8a 0x1d1c3a4873d107a 0x143404d8331004e 0x2b424483a881f3) (w 0x3fe3a180c70662 0x26c20880270e8e 0x13c01687430a1a 0x46441386bc8233))))) (q (q (q (q (w 0x21141f240f981f2 0x30c0164119815a 0xa0c145884b053a 0x1d1c3a4874508fe) (w 0x1d3c286809b004e 0x23e41a0412181f2 0x1bcc57583990796 0x4642f6860713fe)) (q (w 0x105c07f84b105f6 0x143404d80270e8e 0x212c09080f90e9e 0x26e01682830e72) (w 0x209c35e80770059 0x2bca03bc0270e8e 0x42c1fd8add06b6 0x1dc3a18aeb089a))) (q (q (w 0x28203bc0270662 0xb418485eb0ca2 0x1d3401387471272 0x102c4f940a18136) (w 0x2cc34986bd108a 0x524158803b0876 0x1d3401387470296 0x2c1e786db0136)) (q (w 0x2ab420e40038006 0xc05a80db0d7a 0x1072001c3cf0db6 0x2d442583cf014e) (w 0x2843a1800300fe 0x1a8420f883b0e9e 0x1a41e3832f0db6 0x26c23b847b06da)))) (q (q (q (w 0x1dc3a081711406 0x1a4c07b86da8007 0xcbc1dc811d02ca 0x10a422984470e9e) (w 0x1d3401387470006 0x1d040b88a030136 0x1114270400380ee 0x3bc07f400b804e)) (q (w 0x212c39c88af005a 0x1d0401387470506 0x73401482148077 0x26c3a6803b09a6) (w 0x15c2034c743079e 0xb4034844b0106 0xec19882831096 0x212c09187388077))) (q (q (w 0x1d3c00186f30506 0x1d1a034c02d0076 0x26c3a68027006a 0x1a201ac03b0e9e) (w 0x32201ac0350852 0x1bcc141873912d6 0x1d0c01d874f0006 0x191408e4003806a)) (q (w 0xee41e86f2806b 0xf44344879d0271 0xf7a034c8cd0aa6 0x1a4c3ce884507a2) (w 0x13642e7811d006a 0x166c2ee823300d2 0x151c36285d70baa 0x65c41e874f09d6)))))) (q (q (q (q (q (w 0x1d1c3a4873d04d6 0xa8415280ad004e 0x1d1404d874d0a72 0x1bcc016804f0006) (w 0xc3a2815502ba 0x18f44bc40359096 0x10d42158813013e 0x13ac2a389ed0d8a)) (q (w 0x108401d404f8a86 0xa94150804f0e9e 0x1ce401681970a72 0x1cf401a82831096) (w 0x1d1401387470e92 0xd604d874d0006 0xd400184150e89 0x68432e40039096))) (q (q (w 0xc7402840358602 0xe001873a8077 0x229a027c45d12f5 0x33417540518a92) (w 0x1de1e1809080d3 0x292a03fc145025d 0xae42ea408384a6 0x160c2ce80d10566)) (q (w 0x65413440918002 0x9d455e87788137 0x145c05b409f84a6 0x17944b085c7058e) (w 0x1ef41448743005a 0xb446b8277004e 0x39413a40a18512 0x2a60548aa68167)))) (q (q (q (w 0x28413b85f50059 0x286016828911ae 0x65445982b5013d 0x66c2fa409f8332) (w 0x8c14186c08193 0x1af401386cf005a 0x134c3618331000a 0x29544aa40d18daa)) (q (w 0x961d7802481b7 0x1e3c056833d0dc1 0x3441988005005a 0x2b40cd804881cb) (w 0x1a9c25784d3005a 0x9c39d87890f1e 0xa40bd8331000a 0x27ca002c0d101ca))) (q (q (w 0x1382024c40b079e 0x11ec51780250f46 0x14944d640d18896 0x3de173863481cb) (w 0x3e642f88451285 0x32e0d780cb04e9 0x2863c280a10349 0x3fe25a847f026d)) (q (w 0x17c4055865501c9 0x3964b084908157 0x28aa085c8710ee1 0x2ac4054119908a) (w 0x8ac27740ab8362 0x48e44381048243 0x11e29580470ee1 0xa9c05280c700b1))))) (q (q (q (q (w 0x13ac19b405982b6 0x6b433c41298862 0x14ec2078128825f 0x119c2d781268253) (w 0x4e620882ec826f 0xcb201cc0390371 0x9c1ab893906b6 0x14bc36980f48277)) (q (w 0xc8c3f940f589d6 0x27e04f85f4827f 0xf43a0854f0f65 0x39430f403d804e) (w 0x39651582fb0962 0x1fdc40e82111165 0x2b620a2c2bb0a7e 0x2b443041498962))) (q (q (w 0x54e33e80028297 0x58e28b819b131d 0x12dc08e89311289 0x21bc154416f89d6) (w 0x215c0df86430162 0x23140a941718f5a 0x5e6153855a82a7 0x1fa0bdc4b503e5)) (q (w 0xf1401240418082 0x1fe20a888c804b 0x9620bfc53f1579 0x58403c4183895e) (w 0x61e29e823a80f3 0x4820c7c53d09b5 0x10441f54121896e 0x65e20a85388323)))) (q (q (q (w 0xd20ccc2830539 0x12cc00c40358162 0x2c629d811a8033 0x1b22048c1430121) (w 0x90c001410d821a 0x6760d180028237 0xa0d1c2890005 0x93400141a58502)) (q (w 0x6a611c8002834f 0xa035c06b0005 0x78c001406780ce 0x6ae0e581c68007) (w 0x18ca0d7c68d0aa5 0x19cc00a83f5016e 0x2b45144015880a 0x541a841b3908a))) (q (q (w 0x1da0dcc02d002b 0x2bc42c14077834e 0xd2c40440e381c6 0xbc00085ad022e) (w 0xe7c03741bb812a 0x6ec4e481e508ca 0x1cd446083670e66 0x1fc42cb85e710da)) (q (w 0xbc06985770afa 0x55c07c85a1020a 0x1fc2037c095015a 0x1bc069812b105e) (w 0x3e42d08105005e 0x213a017c095015a 0x7400b88490a6e 0x20e409940178036)))))))) (q (q (q (q (q (q (w 0xbc09385b1109a 0x3e42d08105002e 0x2dc3c54017815a 0x56c15380168037) (w 0x19041bf4017817e 0xa8c168852f103a 0x245417f859f0b52 0x1cfc564814b0ffa)) (q (w 0x29c129853f002e 0x14cc391401d82b6 0x66c2e283df0a6e 0x1b3c1458788805f) (w 0x240dc406f804e 0x1b22004c013001e 0xa2c3c3400f923e 0x2560d187868027))) (q (q (w 0xa0c01688710ee5 0x9c3e380b70346 0x1b3445f87870662 0x21fc0e440a78026) (w 0x13c415b803881a7 0x1a4c24c849b0876 0x14ec27586510cc2 0xa0c3b940398a8e)) (q (w 0x207407a8834820b 0x53207ac53b10de 0x1ca021c3fd0086 0x29ba099c181028e) (w 0x51e25a843b09d6 0xe020a5c2a104a9 0x1320a6c3cf0336 0x150406283171212)))) (q (q (q (w 0x137c0cf848e809b 0xa9426f893502af 0xe0ce80028303 0x2a0c28e81a90a15) (w 0x20e1538082833b 0x6d423e83770011 0xb5452c41a995b6 0x6e20ddc45d036b)) (q (w 0x1e0088007001a 0x22006c2ff0c61 0x1c2138425027e 0x1b32008c44b1472) (w 0x35436a413f8026 0x3b40dd41c18d92 0x71634188428377 0x71e12d83d31069))) (q (q (w 0x1cc20e4c29f11e5 0x1d403b41cb8542 0x1de37086a70d3e 0x1f4039845b152d) (w 0x1c0b080ed076e 0x1f60cd82ca80e7 0x164456484f70f31 0x73605682530b52)) (q (w 0x74e36784b50d91 0x77e0cd898f06e9 0x66c16b853708b1 0x4cc4d141e18966) (w 0x1ec0d581b91142 0x2403a89d500f2 0x1c1e4807302c2 0x1ce01380ed11ce))))) (q (q (q (q (w 0x1d61da83c10011 0xfd40cc81710d9d 0xfd43664079804e 0x26e152809a80f7) (w 0x76a02ac2fd00a9 0x147411384d100da 0x47a036c19b06de 0x86c13f8a2507f2)) (q (w 0x1b4285821f0446 0x3b621b856480db 0x245208fc0230ed1 0x56c00e801707a2) (w 0x2ba200bc415014a 0xf44038401d93ae 0x220c519407187a6 0xe03380028267))) (q (q (w 0x1f842338ae10f31 0x19e2e885d50b9e 0x58615082a50ba1 0xa4c2e589a508c5) (w 0xe942d086070c6e 0xbe269802e8357 0x2b408181410c6d 0xbf40fb80548207)) (q (w 0xf9417e80e280ab 0x179c0a2886d0baa 0x3a2071c0ad0bbe 0x51405483df07a6) (w 0x16842cf885f108a 0x2a629f8253015a 0x2a427f80e30191 0x2b410982a50542)))) (q (q (q (w 0x1c12440a98a8e 0x1e003804e8193 0x14ec4038021140d 0x861ba84b308fe) (w 0x13ac0d8827910ed 0x3dc231404f8982 0x44c088802081c7 0x49c09581ff022a)) (q (w 0x21bc4b085b3149e 0x177c2f285e705fe 0x66c057826903be 0x16c118804e8043) (w 0x72c3f48812809f 0x2ad202dc8451002 0x3a60cd82910e52 0x1b1415082a500cd))) (q (q (w 0x9e2033c5470266 0x3de090822b035a 0x2a4088c2830ee9 0x2a601387890fa2) (w 0x2672089c93307c9 0x211430583df00e2 0x17408985a10b4a 0x14ec0d8809e80e3)) (q (w 0x191a04fc5910b1e 0x45617d83e510ce 0x584109412794a2 0xb3452c41458e0e) (w 0x3dc0a241b988ba 0x2cc05a87990372 0x2b412985430362 0x1da20a2c155029e)))))) (q (q (w 0xa4c0b081bb0f32 0x55403881970df2 0x3dc3bf878b029e 0x2b43c4805511f6) (w 0x1c63c783a500ba 0x5b436c82370d5d 0x2d405f87030372 0x94c2a181b10166)) (w 0x9c3e382830ee6 0x167 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(1,7416383846284553920552),(2,9408920465210988822680),(3,140202162356383),(4,14631420108),(5,140203840512219),(6,1603343596730990669),(7,7379409281793667956759),(8,9408924968811555791005),(9,15033639008),(10,80273342496821),(11,2576128492271714907362830590386201),(12,4685936898472885526569),(13,7517069384),(14,517290344499812282291479078055776954564652),(16,21103644623539124142072855668721967133),(17,486445388296265769),(18,123709689569481),(19,231),(20,9408920465210988560541),(21,515042602433362833698198765704),(22,52),(23,4169432583401673924628),(24,1148544363716600008),(25,1148544363917926600),(26,468428240873472005),(27,314468810091771092397554311200),(28,4638727883514301653352724080464755835667808287),(29,968387732828315801),(30,900759511584120857),(31,123708816728209),(32,113262516691087),(33,569519521387264314457717989526),(34,396356902940123156),(35,963870386418819095),(36,186922815430681),(38,255042247670922645007635742727),(39,314470925933356871582451310609),(40,3579091738698310975520),(41,60449501038489697494835225),(42,31435318297265435465383941),(44,29319698144455138075713561),(45,567609765519724092787008097255207087751212),(47,16107044936),(48,3210062261838386896921),(49,1491011),(50,38387564200826136401535001),(51,1416241616946047104758791596831911994772889620),(52,255042247670882120309248696351),(53,110510650499112),(54,12756548224134117694661642060268378036349966439593863989592072),(55,835608),(56,2843671722104564623752256110472115353981100057),(57,596752086114772942604278571049),(58,123709689569425),(59,596749063468074413661276569616),(60,72844901759610826911031337),(61,8264825944946696953897),(62,15385052980218423582761),(63,109961364119641),(64,9372031483413586870473),(65,169328482099229),(69,13422362664),(70,3800421132487614603289),(71,29319698058886743679246356),(72,17614015387373118663031096323856187396),(73,130879428319478573242425385),(74,15033172008),(75,4501514489882833354777),(76,124824616379946375282081811),(77,1387137825308483604),(78,69826572386377),(79,8782597827191486326493657015066649),(80,1753174),(83,15033172057),(84,314467600833842518901452513305),(85,314470019275912664308439752745),(88,8620910540316525224013882622099503),(89,2843671721107643629387031100526754442424516616),(91,12952928328),(92,69826572263449),(94,72543851139562954676232349),(97,314468810128705105244300156953),(100,9408924975957911265425),(101,93696104699460626541699079),(103,16107044904),(104,1148541614467653792),(105,1035946124010438823),(106,118205084082249),(107,186923486994452),(108,12214255640),(109,1607814206445559833),(111,549468294953148457),(112,31435318243211246498512916),(113,2576145825246059586597177870704681),(114,463924092832350228),(115,122060220391571),(116,3984965124522636550164),(117,1148536115969646727),(118,314470925933356861686712442911),(119,140202833797320),(120,76774685616744108386590745),(122,8377167518912928885890822242582578),(123,34155991790795351010910216),(124,1878049427152085012),(125,572004984988885017),(126,531478088182390809),(127,508963387641077789),(129,38386973837460682968391705),(130,123158255108150),(131,84628017435285879810891796),(132,114861087454134188852412445),(133,64684246473188879637061673),(134,4564037395173951330082412814573609),(135,1085491218744901768),(136,126456790040630),(137,31435318297265438351065096),(138,508963388647874580),(140,229254684549140),(141,132503030833192),(142,1720444884228038750),(143,7084369438817189797929),(144,13577312601638340780073),(145,693307177753768627253260001300),(147,67705454217581030672105545),(148,38387564200849228427427865),(150,194067829268500),(151,419245490406791952519344049422618696253446),(152,38386973864501522991415325),(153,549472143579455508),(154,436896996302168089),(155,240188780625021907660691423252),(156,38387564200847579160322073),(157,123709756727496),(158,140203907621071),(159,15033171992),(160,1878049426682224660),(161,548888),(162,7040590166753699426502627192904580549930200288101204395821274387200409604),(163,314472437459593292941881753638),(164,195720318345289),(165,169328750534676),(166,3247018803129368256532),(169,62126433935384),(171,1603338648525643821),(172,4685909874126207836185),(176,1783483730649063470),(177,4169428064408883765268),(178,1013424279126270109),(180,869283245211238424),(183,38387564200847578019323945),(184,4685936905619711107113),(185,56630687899689),(186,67102467042792163319709720),(187,123705863905308),(188,208914457468957),(189,572019281996030025),(191,11437553313092724973609),(192,549496335720947757),(193,1612350795918532687),(195,1720444882952839215),(196,25502408817),(197,7895909108658213396501),(198,11400619292548458135574),(199,1720444883154165807),(200,31133049917337439318515734),(203,53330340913177),(204,132504104402998),(206,5152328797761569637374116855619624),(209,1581096),(210,12953509928),(211,132503030603816),(212,8744770119065946103968),(213,8438014743491721078700739936985113),(215,28992028780),(217,1878049428024500249),(218,631421964071222991588758380694),(219,3456759802610970293228846808983953707041439748),(222,114851937828513193581060121),(223,10957937993564689965097),(224,8855405539261833551896),(225,5906014237),(226,767589927672555815436330377257),(227,15237560108916391993363),(228,71333117390389973095686205),(229,25501851701),(230,1072176063487701688123417427993),(231,28413003779744166194782233),(232,32038858770779428822024222),(233,8486403077402335715352),(234,4169360522510443388957),(238,396364599521591325),(240,3800425633338328686612),(244,38085074491523039494578217),(246,864796144030818462),(252,108202661146027513818218537),(253,38387527307337988982513689),(254,35666890770368057592504345),(260,968383883933261921),(261,4169401058205624664096),(263,1531277205458821145),(265,48382538588180),(272,463901001746030612),(274,131957436235919),(282,33853833920188962826453008),(287,140203907211423),(290,120410952949913),(291,23958904945),(296,1720444884026351671),(299,32702415028987521927355516847590023453765615820804),(302,1499176),(310,508960089106022425),(311,255042247670882127455470166036),(317,140202632470711),(332,4888630234908429443690686047658144),(351,15033172022),(352,3113067),(353,436900846740176916),(354,869299739899117598),(359,1148544363179597958),(361,139650929770550),(364,2109625641027444592700024500305942),(365,3837386672181757780009),(369,900825488791347241),(373,255042247670882120309248696342),(375,115154538245350163896475721),(376,1499160),(380,1603338648525840457),(393,486437143770996765),(412,1148549861274738889),(413,123709488029855),(419,13423272008),(422,15053020595190753755202),(446,21103786607845173499510295188161822761),(449,16107626608),(455,869256304290766873),(456,1080925486777180185),(464,111225344864161882050240585),(486,1148549861476065481),(490,103367511418528140332621849),(494,508960087763918873),(503,396356902940123161),(506,40135731519513),(513,144295676237479092629783422816950273032236),(528,2150190462954867903154583756857369),(535,103366958043227526810714191),(544,126456051982423),(552,208915732537373),(564,1932097572764778528),(565,99135754568056224505602065),(578,1387137825644027924),(579,131954817998920),(591,19608405122490663825724948915696222233),(609,4685936895723972198441),(611,279808000370424893023302664236),(618,34156176199688194714189870),(619,8296198800915111078599154133573652),(626,105565331324969),(638,23690108988),(643,12987016787982040105033),(647,34155954870293305093668937),(650,131954348261430),(651,1603343596663513129),(652,13577744987886713684072),(678,14093884491596093415511),(687,2576128491667288936085707345477676),(698,9408920467961177161871),(704,1751958533056086060),(706,67963718123630520544414784668303507460),(710,3547433),(711,3547447),(712,3547445),(723,3514649),(724,3547417),(730,3547421),(732,3350817),(743,122408425186410819356295234),(746,1819512527466643500),(756,14056905430104596054036),(759,3137847),(781,3481969),(786,105563585749045),(846,8855121781692070961176),(852,84628386437713650757304337),(866,4686022490505305563183),(902,3800421132487614472212),(906,396361850742521885),(917,140202833617055),(918,12987016787980630360089),(933,2576168111189302633407583976308806),(960,2150190453584585897409895756611588),(978,7121262956098378498064),(979,11437553330685045162015),(982,1603338097092108329),(1005,1603338648525545477),(1014,3416421),(1016,1387141674270367769),(1018,3383639),(1019,3383607),(1023,126035018231857714196570165),(1024,3416445),(1025,3121505),(1029,11437445230550093045801),(1031,56630687899670),(1033,262470492037476332793191841836),(1038,3383679),(1043,1253416),(1053,140202632290463),(1054,140202162528415),(1057,93696104915636158239940630),(1058,3416405),(1059,3579091737048641044500),(1061,327704),(1065,1085491220020011168),(1069,9408852893621573304462),(1070,140202162249881),(1071,3416373),(1078,3514709),(1079,3383655),(1080,508963386433118249),(1086,572004985458630681),(1090,14362550358),(1092,14362001432),(1100,3137879),(1105,140202162643145),(1108,4501442451532866355232),(1114,47833655189533),(1116,3514711),(1123,4685909874126006566943),(1126,549498534073352212),(1128,13423345733),(1129,131953610039350),(1135,232759326963785807757710770198),(1142,10470227989),(1146,114362699776135),(1149,29319698112917294421278728),(1151,864776896871931929),(1158,12986944728738331598873),(1160,103367843446410118131081241),(1184,4353854988144777281556),(1186,108202919607636518030991401),(1189,17046683672),(1193,4501491991128901591069),(1194,1387137824704405529),(1195,1013428127618302111),(1200,3481957),(1203,292183169190859650091066851350),(1204,864770298191618057),(1209,140202833797270),(1218,232759326963785807757710794759),(1222,13208400238713585934383),(1237,515044718975996963971539378321),(1239,89464680084040120937947153),(1253,1787965339506745350),(1255,11474018942780788867080),(1259,25502253147),(1268,900803494868099159),(1269,1013431426019229853),(1275,140202833797303),(1279,11437553313092724842521),(1281,1013423729102028959),(1282,4685981960860727042128),(1285,15680241429891131244592),(1287,123709487833241),(1290,1720444882952839230),(1301,186923486879764),(1303,1085491220154228896),(1305,1387141674270367764),(1308,1085491220154384585),(1309,12986944725439259844633),(1310,8892344074403931463833),(1315,4685869359321881944095),(1318,1148548761964232863),(1320,123155503644693),(1323,1400676112652476457),(1330,123705863938078),(1343,4390761990389680799776),(1350,68010194857511878219997204),(1357,1080990367828746281),(1359,2576128491667288945096755628883974),(1362,103366958002694579468787734),(1367,7261417109033268289162141384499241),(1369,1013420430231478408),(1372,1013415480079400988),(1376,711652309847171095),(1377,8486204919017993150497),(1382,36875816589983236523008025),(1384,549498531724279837),(1387,123709488226505),(1394,4685981958111478079561),(1397,1013428127618572447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9c3ea809d0fad 0x6943bd409d8832 0x1f743ec847f0186 0x1b5a04ec09d01aa) (w 0x27436786d502f6 0x9c3c4409d804e 0x1e3c0bd87908187 0x18da04ec09d0186)) (q (w 0x10641d284630232 0x9c0188429015a 0xbe400e4031813a 0xa943f688010c36) (w 0x82c31b863b0542 0x11fc1d284190e5a 0xc4067401d89a6 0x2a43eb40318382))) (q (q (w 0xc3424f409d804e 0x52c02d8781098e 0xf4429488010582 0x14dc132819507a6) (w 0x217c20c884507be 0xbdc04e80f7015a 0x2b402a811305d2 0x10640138a9b0356)) (q (w 0x51202dc3a500ba 0x55438286f700aa 0x106403883a500ba 0x17420c88fb00c6) (w 0xa0c41e80ad074a 0x9c54d805b00e2 0xc40e083910832 0x1dba02ac08b0063)))) (q (q (q (w 0x1543c1828310e2 0x9c01887b30f6e 0x14ec1778a048063 0x156269818909d6) (w 0x45202dc0b90fad 0x16c038c0ad082e 0x74c02a405b804e 0x9c02d86cf0dae)) (q (w 0x2c40a581b680ab 0x151c29d8253038e 0x33a02dc86f015a 0x49c3e3405580aa) (w 0x22e0138033014e 0x15404580330f99 0x1bfa02ac031004e 0x20043b780390676))) (q (q (w 0x11fc0c4803d0302 0x1ee42a38487095e 0x9c3d987b50d92 0x1543d880330f6e) (w 0x17c201cc031004e 0xfd401c40559416 0x1a7402a88428117 0x10c1cc8075016a)) (q (w 0x1adc0b4844d12ae 0x1b0405582b1057a 0x1b3409d8a9b0506 0x1b3c29d86d509d6) (w 0x22c36b86c3004e 0xb9202ac0390062 0xac414f8aeb0a32 0x19405585570dfe))))) (q (q (q (q (w 0x19ac3468547021a 0x2a6c141876f013e 0x13ac36487b50f26 0x1e0c01387b30f6e) (w 0xc402a87b10f72 0x2cc3c340558072 0x29c366805d14a2 0x1ec402a80390062)) (q (w 0xc6018805501de 0x104c0714039904e 0x3740b380430852 0x13c37c82b10d4e) (w 0xa1c3b480ed0156 0x1e2427583a51536 0xa2c3c8828b004e 0x10a027c28b0f0e))) (q (q (w 0x1be406e844d02d6 0x1e2405582b1057a 0x15614387688087 0x9c3c484eb0086) (w 0x2a6c14587910516 0xc401c804f004e 0x10e145878e8073 0x1e1a01cc0310072)) (q (w 0x9c019828b0412 0xe601880390086 0xe4021c28b0f05 0x68c3c440318062) (w 0x3d43404039804e 0x151c257847f0312 0x94c01c81a30f22 0x19612e8768809f)))) (q (q (q (w 0x13e027808b8346 0x17a04ec06b1565 0x13e0188331009e 0x1be204fc45d0671) (w 0x1e1c20a809f0842 0x9c36187890f16 0xc402781a3079a 0x13e045826b00c6)) (q (w 0x2b425e84d301d1 0x1b3a04fc33100be 0x13c013809f10e2 0x27e018833100be) (w 0xcc402f819b012d 0xb4c3c840978a8e 0x91c28b4097812e 0x27c04b86cf0dae))) (q (q (w 0xc4198802700be 0xf7402f4097809e 0x21c4360409f8662 0x9c36786c30506) (w 0x2ae198805f0153 0x5f42f481bd0dd5 0x2c63e380d1015a 0x3444d789550f49)) (q (w 0x19343b9858d0b22 0x66c05885170046 0x1e22058c4d3097a 0x9c26980b1023e) (w 0x2c6055833100be 0x2c414180050f0d 0x13c04b80ab013e 0x21c402a404f8062)))))) (q (q (q (q (q (w 0x3cc198805f00de 0xc402788270516 0x13440e486e08063 0x16440cf805a809f) (w 0x17b431186190c3e 0xd40d983e501c2 0x12c420b80ad11a2 0x1e243c5879108fe)) (q (w 0x18c0d187830d86 0x22c013826b04a6 0xbec056808e80b7 0x52402786a68117) (w 0x258423580830fe2 0x187c0c986070b22 0x28ac07281b30c46 0x1c08d88d10962))) (q (q (w 0x2b43c1808b0df2 0x68c361878900ca 0x1e1a027c02700fe 0x16c02781a30066) (w 0xe3a019c031004e 0x1e436b404f8a1a 0x143405b8033009e 0xb8c019405b8062)) (q (w 0x24c0cc405b80b6 0x1eb403e864d0ca2 0x13c36886cf0972 0x2dc019802700fe) (w 0x1ea027c0310a1a 0x143405b804f01de 0xb8c02d80330062 0x13740d740338066)))) (q (q (q (w 0x58420a8067039a 0x151c36280ad0266 0x1dc4d58348809f 0x1a9c03581a70792) (w 0x1be4027814f02ba 0x1da400b81590dc2 0x1e2400d825d0efe 0x143405b8791004e)) (q (w 0x5e19883e70062 0x168403986a90d4d 0x1be40fd81410ed2 0x10540e181030dc2) (w 0x9c3c48017015a 0xc428680b70f22 0x273a00bc0330662 0x43c05f89ff0096))) (q (q (w 0x94c568814f1572 0x1da426881a906e6 0x1e442a3825d033a 0x2b40138081078a) (w 0x2b5c2868331016e 0x18940a880208097 0x1b2010c77f0dc2 0x109c3538a3900ae)) (q (w 0xcec37c8021007e 0x2b5c02584e50966 0x1e1c1e28081015a 0x6c3c48791002e) (w 0xcc19880b7004e 0x2dc36180310a1a 0xc428680330662 0x5408d8002802f))))) (q (q (q (q (w 0x9ec07380d309ca 0x1c22e80eb047e 0x143419880b7004e 0xbd409184648007) (w 0x78421485a10c6e 0x1da412e827b0282 0x2b420a81550842 0x6c3bf87890df2)) (q (w 0x143419880b7004e 0xc401980170006 0x69c015809c800f 0x139402081ed00d6) (w 0x27dc4b98571030a 0x441e2844b01a2 0x228c2868331016e 0x1c3c340038006))) (q (q (w 0xc2868331016e 0x1b0c0188033002e 0x14340198331016e 0x6c446340038062) (w 0x1e013878904a6 0x1e243c8817100a9 0x209c14580270f06 0x194404980548023)) (q (w 0x12c43d6807d0c9a 0x1e0c3c4878b0826 0x56413828b004e 0x112c52b85430389) (w 0x543c487870ed2 0x9c0088827050e 0x173c23440118516 0x175404280890cae)))) (q (q (q (w 0xa8411a81d703f2 0x12cc00c84c3037e 0x914004835f0336 0x1b1406f86f90076) (w 0x50c12980070362 0x9c3c4882701e6 0xa2c3c885470f16 0xa2c3b480110a1a)) (q (w 0xaf416d4007850e 0x283c25987690df2 0x1e443c38827050e 0x1c14580270f12) (w 0x210c0518090800f 0x32c16d803509be 0x8c52b822104a6 0x1be42a184b308fe))) (q (q (w 0x9c3c4878b0ed2 0x1c413828710ba 0xc400180f30516 0x10f43a5400387ce) (w 0x226408e4007862a 0x102c1e7843f1222 0x28540c381d08013 0x10e43fa881d07aa)) (q (w 0x764043815e8023 0x134c0bc401589ae 0x127200bc86d0d16 0x14d43288591025e) (w 0x12438a80f90c46 0x861e780ad054e 0x98a011c3cf12a5 0x167c42f87f5154a))))))) (q (q (q (q (q (q (w 0xb62015c1010b42 0x141a018c2530362 0x259a019c4511006 0x13f4287403594fe) (w 0x5fa01dc3a508c6 0x2aba01fc18f0bde 0xa9c45440418982 0x1bbc57286e48097)) (q (w 0x1eba027c6ed0dd6 0x1f0c3e286e70066 0x1e2457287828067 0xec3dc40558f1e) (w 0xa9c09887d70fba 0x9c0018033009e 0x1ebc1d2804a8077 0x10c42a387c30dce))) (q (q (w 0xea019c7c50066 0xee00180330862 0x1f743dc84b50039 0xec36b87d70f56) (w 0x1064365403b804e 0xec025c9e90f5e 0xa9c43e403b8006 0x4fc3e787bb0dd2)) (q (w 0x1b2c0ad803280af 0x1b5a019c04b0dce 0x2b0c36a86c915ca 0xcc027803b02b6) (w 0xc02b80270006 0x4c02a87908067 0xc019828b110a 0xa9c0964033804e)))) (q (q (q (w 0x1b2c1d2804b1476 0xc3e188850316 0x1b8c00e403b916a 0x7601386eb096a) (w 0x23400e81a311fd 0x23fa00ec0270dd6 0x7436f826d0506 0x7637680030dce)) (q (w 0x13e35a828b0dc1 0x1b2200ec03b003a 0x10c3d7804b00b2 0xee00e86e50006) (w 0x10cc37f883b0f05 0x7c00040558852 0x16d42d682670256 0x31406081170b22))) (q (q (w 0x1904298854b0176 0x1445668035026e 0x2940ad8055121a 0x1ebc3c9804b0d92) (w 0x1dbc14382a70006 0xcc00e86e50076 0x1f1c04680948003 0x1ec43dd82bf004e)) (q (w 0x60008003027e 0xa9c44281970d95 0xa2c3c5401d8006 0x5c06b401f8da2) (w 0x4198805f015e 0xb142b84001803a 0xb0c07e86ef0852 0x1bac2a080ad0252))))) (q (q (q (q (w 0x1bb43708135004e 0x400186e7009e 0xa2c09a86b4802f 0x7414186de803b) (w 0x7447f804e803b 0xc00086e7002e 0x29c0e186e88003 0x3fc3d740018002)) (q (w 0x9c00187c30f7a 0x179c4368048802f 0x7615380a51466 0x743b780ff0ee9) (w 0x41c3d94033804e 0x179c3fb85a71086 0xd60638a330bbe 0xc3c01580c50041))) (q (q (w 0x1dbc3ba841100ba 0x29454d80350eee 0x9c00b844100c6 0xcc0674021854e) (w 0x752010c0170042 0x2642c2402b879e 0x1cac1a686ff001e 0x8c00681a10a92)) (q (w 0x11fc25781830212 0x1ed43d987b9090e 0x2584345802b0f26 0x187c43687f510de) (w 0x102c024887d0c32 0xa9c0798027079e 0x1e0c0388788801f 0xe0c00b8027001e)))) (q (q (q (w 0x15d2000c0010042 0x2b0442d8453059a 0x10f426a400f816a 0x4742a682510aaa) (w 0x177c2c8881d0d1a 0x13ac12986c504c6 0x293437c40178a8e 0x251415880cd09d2)) (q (w 0x1fdc437880b1086 0x3fc3c140218a82 0x1e3c14586d48047 0xa2c07f86c88057) (w 0x1bc015802300de 0x102c0ee40018002 0x1e143b4825302a6 0x17c15380030346))) (q (q (w 0x42c3de40238662 0x632019c0270006 0x94c0d88a33018e 0x66c06d8516806b) (w 0x7600e87748077 0xf3c20588d30625 0xa9c052801d006a 0x1ba00ec0270882)) (q (w 0x7406c803590e2 0xcc402f80230066 0x9c1418788803b 0x58a019c03b0047) (w 0x974019806f015e 0x4198805f003a 0x12dc0174001854e 0x1ad4476840b0346)))))) (q (q (q (q (q (w 0x1bac00186e70516 0x437686e1004e 0x7602186c88003 0xe82017c25300d1) (w 0xad420184d50cbe 0x10e421e886f045e 0x1b14020837d028e 0x15042a384eb02de)) (q (w 0x1be2019c30f0362 0xbac0178ac10516 0xa2c35b402f84a6 0x31c407403b8df2) (w 0x10e00180a08083 0x131c409898d0a25 0x12bc4eb8157001a 0x68c3bf84d308fe))) (q (q (w 0x1a2c21782c10396 0x1fd443789610c36 0x83c30c861f10da 0x103c01c8541079e) (w 0x157a006c3dd0086 0xa944a088cd09b2 0x151c00b86c50542 0x5200bc3cf0a82)) (q (w 0x21c408240158b72 0x343e387870346 0xa2c054400d804e 0x12e17887688093) (w 0x212c01ac049006a 0x4d428a400d801a 0xc3e1878f0056 0x1c32006c00d0f9a)))) (q (q (q (w 0x1c401c4049815a 0xf43b740399096 0xe601c801d04ba 0x5c002c0050f21) (w 0x1e2c3bf8769018e 0x2b407980270f12 0xe40d187850816 0x212c12e8003001a)) (q (w 0x1e240308110802f 0x9ba01cc0270f66 0x1c54f403d8816 0x102c1e785470272) (w 0x216c1128a4c809f 0xf4027877d058a 0x2d405d80c1008e 0x2340c887690eee))) (q (q (w 0xf3c02680270006 0x2b400b840b001a 0x11c029876e808f 0x11e00b80430072) (w 0x13c3c884530369 0x9c141878b0df2 0x2d405d80c114ca 0xf3c0268191007a)) (q (w 0x11c1a380ad0816 0x3400080430072 0x3c4a54039802e 0xa2c36080330062) (w 0x7c0a18461004e 0xcfa007c06f061e 0x18141cc807512d2 0x2c010845308f6))))) (q (q (q (q (w 0xbc01981771296 0x118400787690d86 0x1bc187801f0286 0x222400e840905e2) (w 0x9c0018a9b0072 0x5c0068001024a 0x11ec21280248017 0x5f40e7842908ee)) (q (w 0x102c01387890eea 0x1bdc50180bc801f 0x5f4014877d0012 0x3e00788710ed2) (w 0x6b411580150241 0xd342d4858d0c36 0x186430f801109aa 0xa8415284d90c46))) (q (q (w 0x1c10988cd07be 0x2b41e785470012 0x1425b85410816 0x8c141877f0f16) (w 0x494079800f04d6 0x2c00b84610002 0x5c01a8043001a 0x2b402281a28003)) (q (w 0x1f0c3c7805f0816 0x401580010006 0x1e1c09a80648003 0x11f2002c1a30086) (w 0x1e0c1e28a0313d6 0x437c8ab90092 0x77437080270f12 0x10c205876904a6)))) (q (q (q (w 0x4f44f58a8c800f 0x1e440208783078a 0x7743708007148e 0x2b4000876904a6) (w 0x9c3c480430816 0x1612e80050346 0x160430b400787ea 0xd8c1d682a1054a)) (q (w 0x57427a84f3032e 0x3c42a388cd108e 0x1dfc1e780ad006e 0x9c001801b0f12) (w 0x10c218840f0aba 0x42868007016e 0x261f78004800f 0x2040a681650c49))) (q (q (w 0xf1407d80ad0df2 0x2405b87830f0e 0x14000850d004e 0x102c02180070aba) (w 0x10cc0fe40078086 0x12143ed82568017 0x32427484b308fe 0x1a9c1e4800b0df2)) (q (w 0x21bc4b086a90136 0x186430f85a90b22 0x2b4002820f0c46 0x1e443c1877f0036) (w 0x2dc3c48541000e 0x9c000850d0012 0x23d4167400b8086 0xf140f082f50686)))))))) (q (q (q (q (w 0x1e443c4800b0f0e 0x2b400480b70f06 0x428680270006 0x10c2058007000a) (w 0x1ba003c84b000b 0x14003888902e6 0x1436140098006 0x42868009016e)) (q (w 0x644e581608017 0x94c01f89850442 0x1bc00f83cf0286 0x2c0098431000e) (w 0x1da400180051112 0x428680b705e2 0x12a006c0050012 0x1c006800f83d2))) (q (q (w 0x2405b801f00de 0x1444480010a1a 0x33401d400d8006 0x10a44f588df1406) (w 0x1b840ba8177147a 0x1da412981b103ba 0xf3c00e806f05e2 0x2dc00180051112)) (q (w 0x209c230850d0012 0x2600680010016 0xc00284071111 0xa64429400d8012) (w 0x9c001816b145e 0x15a2000c001078a 0x22e434d83f7092e 0x17b42f9858f0ffe)))) (q (q (w 0x10fc06682bd0f4e 0x1da40d880010076 0x10242a3801d05e2 0x1c006813f079e) (w 0x1bc2a080091296 0xa2c00180051112 0x3c41340018016 0x2c14580010aba)) (q (w 0x14444801f00de 0x2d0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h42 h46 h50 h62 h64 h92 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1106 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3645⟩,⟨(R Z352 u69 69),(R u92 Z1425 92),(R u50 Z2542 50),Z3873⟩,⟨(R Z589 u28 28),(R u50 (R u42 Z1732 42) 50),Z2841,Z3971⟩,⟨Z822,(R u37 Z1969 37),Z3323,(R Z4066 u32 32)⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1169 85),(R u101 Z2317 101),Z3713⟩,⟨Z465,(R u62 Z1507 62),Z2620,Z3900⟩,⟨(R Z669 u69 69),Z1799,(R (R Z2910 u116 116) u128 128),Z3993⟩,⟨(R u50 Z903 50),Z2023,Z3433,Z4090⟩⟩,⟨⟨(R u65 Z125 65),Z1219,Z2406,Z3764⟩,⟨Z519,(R Z1577 u32 32),Z2666,Z3924⟩,⟨Z762,Z1844,(R u57 Z3013 57),Z4022⟩,⟨Z971,Z2052,Z3508,Z4128⟩⟩,⟨⟨Z174,(R (R Z1310 u28 28) u58 58),Z2435,Z3827⟩,⟨Z547,(R u92 Z1643 92),Z2795,(R Z3946 u32 32)⟩,⟨Z805,(R u37 Z1906 37),(R Z3233 u64 64),(R Z4044 u90 90)⟩,⟨(R u92 Z1032 92),(R (R u42 Z2141 42) u58 58),Z3564,(R u92 Z1032 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R u42 Z2225 42),Z3654⟩,⟨Z372,(R u124 (R u92 Z1438 92) 124),(R u50 Z2554 50),Z3877⟩,⟨(R u92 Z599 92),Z1765,Z2856,Z3977⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),Z3331,(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z65 65),Z1188,Z2382,Z3719⟩,⟨Z473,(R u62 Z1520 62),(R (R Z2643 u113 113) u116 116),Z3904⟩,⟨(R Z696 u46 46),Z1811,(R u57 Z2921 57),Z4000⟩,⟨Z936,Z2030,Z3439,Z4096⟩⟩,⟨⟨(R u65 Z130 65),Z1224,Z2413,Z3780⟩,⟨Z528,Z1587,(R u37 (R u21 Z2719 21) 37),Z3928⟩,⟨Z772,(R (R Z1870 u108 108) u116 116),(R u62 (R u57 Z3111 57) 62),Z4028⟩,⟨Z988,Z2056,Z3514,Z4135⟩⟩,⟨⟨Z185,(R (R Z1314 u28 28) u58 58),(R (R Z2459 u46 46) u64 64),Z3831⟩,⟨Z554,(R u37 (R u1 Z1666 1) 37),Z2806,Z3952⟩,⟨Z809,(R u37 Z1915 37),Z3237,(R Z4050 u32 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2177,Z3570,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1142 21),Z2232,Z3665⟩,⟨Z405,(R u21 Z1449 21),(R (R u50 Z2565 50) u58 58),Z3881⟩,⟨Z619,Z1774,(R Z2880 u64 64),(R Z3983 u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),Z3339,(R Z4078 u32 32)⟩⟩,⟨⟨(R u1 Z91 1),Z1201,Z2388,Z3752⟩,⟨(R u42 Z479 42),Z1553,(R u50 Z2650 50),Z3911⟩,⟨Z723,Z1818,(R u57 Z2925 57),Z4008⟩,⟨Z945,Z2043,Z3454,Z4105⟩⟩,⟨⟨Z151,Z1231,Z2417,Z3786⟩,⟨Z534,Z1595,Z2753,Z3934⟩,⟨Z778,(R u101 Z1890 101),(R u62 Z3167 62),(R Z4034 u90 90)⟩,⟨Z995,(R u57 (R u42 Z2070 42) 57),Z3521,Z4148⟩⟩,⟨⟨Z284,(R Z1363 u28 28),Z2470,Z3837⟩,⟨Z560,(R u101 (R u65 Z1692 65) 101),Z2815,Z3962⟩,⟨Z813,(R u101 Z1936 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4055⟩,⟨(R u85 Z1066 85),Z2193,Z3577,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),Z2241,Z3707⟩,⟨Z429,(R u85 Z1481 85),Z2615,Z3885⟩,⟨Z647,Z1787,(R Z2884 u64 64),(R Z3987 u32 32)⟩,⟨Z897,Z2011,Z3375,Z4084⟩⟩,⟨⟨(R u1 Z104 1),Z1215,Z2394,Z3760⟩,⟨Z515,Z1570,Z2657,Z3920⟩,⟨Z747,Z1840,(R (R u57 Z2929 57) u58 58),Z4018⟩,⟨Z957,Z2048,Z3475,Z4113⟩⟩,⟨⟨Z159,(R u57 Z1248 57),Z2425,Z3792⟩,⟨Z542,Z1600,(R u62 Z2767 62),Z3940⟩,⟨Z788,(R u101 Z1896 101),(R u62 (R (R Z3183 u46 46) u58 58) 62),(R Z4038 u90 90)⟩,⟨(R Z1014 u28 28),(R u42 Z2132 42),Z3540,Z4154⟩⟩,⟨⟨Z331,(R u92 Z1372 92),(R Z2485 u128 128),Z3854⟩,⟨Z576,(R u50 Z1724 50),Z2837,(R Z3966 u32 32)⟩,⟨Z817,Z1957,Z3318,Z4060⟩,⟨(R u21 Z1078 21),Z2214,Z3608,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1128,(R (R Z2221 u108 108) u123 123),Z3651⟩,⟨Z353,(R u124 (R u92 Z1427 92) 124),(R u50 Z2547 50),Z3874⟩,⟨(R Z590 u28 28),Z1751,Z2849,Z3972⟩,⟨Z823,(R u37 Z1970 37),Z3325,(R Z4067 u32 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),(R (R Z2325 u105 105) u125 125),Z3715⟩,⟨(R u42 Z469 42),Z1517,Z2639,(R Z3901 u90 90)⟩,⟨(R Z670 u69 69),Z1800,(R (R Z2911 u116 116) u128 128),Z3994⟩,⟨Z921,Z2025,Z3434,Z4092⟩⟩,⟨⟨(R u65 Z127 65),Z1221,Z2409,Z3775⟩,⟨Z520,Z1583,Z2700,(R Z3925 u32 32)⟩,⟨Z763,(R (R Z1865 u108 108) u116 116),(R u57 Z3014 57),Z4024⟩,⟨Z980,Z2053,Z3509,Z4129⟩⟩,⟨⟨Z178,(R (R Z1311 u28 28) u58 58),(R (R Z2456 u46 46) u64 64),Z3828⟩,⟨Z548,(R u92 Z1649 92),(R (R Z2800 u114 114) u126 126),Z3947⟩,⟨Z806,(R u37 Z1908 37),(R Z3234 u64 64),(R Z4045 u90 90)⟩,⟨(R Z1038 u116 116),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3566,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R u42 Z2227 42),Z3656⟩,⟨Z401,(R u124 (R u92 Z1439 92) 124),(R u50 Z2560 50),Z3878⟩,⟨(R u92 Z608 92),Z1770,Z2858,Z3980⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),Z3333,(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z68 65),Z1189,Z2385,Z3721⟩,⟨(R u42 Z474 42),(R Z1521 u32 32),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3906⟩,⟨(R Z697 u46 46),Z1813,(R u57 Z2922 57),Z4003⟩,⟨Z941,Z2031,Z3445,Z4101⟩⟩,⟨⟨Z141,Z1226,Z2414,Z3782⟩,⟨Z529,Z1588,(R u37 (R u21 Z2720 21) 37),Z3930⟩,⟨Z773,(R u37 Z1879 37),(R u62 (R u57 Z3112 57) 62),Z4029⟩,⟨Z989,Z2057,Z3515,Z4136⟩⟩,⟨⟨Z186,Z1341,(R Z2460 u64 64),Z3832⟩,⟨Z556,(R u37 (R u1 Z1672 1) 37),Z2811,Z3954⟩,⟨Z810,(R u101 Z1932 101),Z3257,Z4051⟩,⟨(R u85 Z1060 85),Z2188,Z3572,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1143 21),(R u42 Z2234 42),Z3668⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),(R (R u50 Z2567 50) u58 58),Z3882⟩,⟨Z621,Z1775,(R Z2881 u64 64),(R Z3984 u90 90)⟩,⟨Z883,(R u101 Z1998 101),Z3341,Z4079⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u32 32),Z2389,Z3756⟩,⟨(R (R Z510 u90 90) u106 106),Z1565,(R u50 Z2651 50),Z3917⟩,⟨Z724,Z1819,(R u57 Z2926 57),Z4010⟩,⟨Z946,Z2045,Z3456,Z4107⟩⟩,⟨⟨Z155,(R u57 Z1239 57),Z2418,Z3787⟩,⟨Z538,Z1596,(R u62 (R u50 Z2764 50) 62),Z3935⟩,⟨Z782,(R u101 Z1891 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R (R Z4035 u32 32) u90 90)⟩,⟨(R Z1010 u28 28),(R u57 (R u42 Z2074 42) 57),Z3522,Z4149⟩⟩,⟨⟨Z287,(R Z1364 u28 28),(R (R Z2482 u108 108) u128 128),Z3839⟩,⟨Z565,(R u101 (R u65 Z1698 65) 101),Z2823,Z3963⟩,⟨Z814,(R u101 Z1937 101),(R (R Z3261 u125 125) u128 128),Z4056⟩,⟨(R u85 Z1068 85),Z2194,Z3578,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1159 85),(R u37 Z2296 37),Z3708⟩,⟨(R u65 Z443 65),(R u85 Z1487 85),Z2616,Z3886⟩,⟨Z648,Z1788,(R Z2885 u64 64),(R Z3988 u32 32)⟩,⟨(R u50 Z898 50),Z2016,Z3401,Z4085⟩⟩,⟨⟨(R u65 Z115 65),Z1216,Z2395,Z3761⟩,⟨Z516,Z1571,(R u50 Z2659 50),Z3921⟩,⟨Z751,Z1841,(R u57 Z3010 57),(R Z4019 u32 32)⟩,⟨Z959,Z2049,Z3500,Z4124⟩⟩,⟨⟨Z160,(R u57 Z1251 57),Z2426,Z3823⟩,⟨Z543,(R u92 Z1633 92),(R u62 Z2768 62),Z3943⟩,⟨Z790,(R u101 Z1898 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z4040 u90 90)⟩,⟨(R Z1015 u28 28),(R (R (R u42 Z2138 42) u46 46) u58 58),Z3545,Z4155⟩⟩,⟨⟨Z334,(R u92 Z1373 92),(R (R Z2486 u108 108) u128 128),Z3861⟩,⟨(R Z586 u28 28),(R u50 (R u42 Z1726 42) 50),Z2838,Z3967⟩,⟨Z818,(R u37 Z1959 37),Z3319,Z4061⟩,⟨(R u21 Z1080 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3610,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1129,(R (R Z2222 u105 105) u123 123),Z3652⟩,⟨Z370,(R u124 (R u92 Z1429 92) 124),(R u50 Z2548 50),Z3875⟩,⟨(R Z591 u28 28),(R (R Z1762 u106 106) u114 114),Z2850,Z3974⟩,⟨Z824,(R u37 Z1972 37),Z3327,(R Z4069 u32 32)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),Z2359,Z3716⟩,⟨Z471,(R u62 Z1518 62),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3902⟩,⟨Z671,Z1801,(R u57 Z2919 57),Z3997⟩,⟨(R (R Z933 u90 90) u114 114),Z2028,Z3436,Z4093⟩⟩,⟨⟨(R u65 Z128 65),Z1222,Z2411,Z3776⟩,⟨Z521,Z1585,(R u37 (R u21 Z2710 21) 37),Z3926⟩,⟨Z767,(R (R Z1868 u108 108) u116 116),(R u57 Z3015 57),Z4025⟩,⟨Z983,Z2054,Z3510,Z4132⟩⟩,⟨⟨Z180,(R (R Z1312 u28 28) u58 58),(R Z2457 u46 46),Z3829⟩,⟨Z550,(R Z1656 u128 128),(R (R Z2801 u114 114) u126 126),Z3949⟩,⟨Z807,(R u37 Z1911 37),(R Z3235 u64 64),(R Z4046 u90 90)⟩,⟨(R u21 Z1046 21),(R (R (R u42 Z2143 42) u46 46) u58 58),Z3568,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1140 21),Z2228,Z3658⟩,⟨Z402,(R u124 (R u92 Z1440 92) 124),(R (R u50 Z2562 50) u58 58),Z3879⟩,⟨(R Z613 u108 108),Z1771,Z2859,Z3981⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),Z3335,(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1194,Z2386,Z3722⟩,⟨(R u42 Z475 42),Z1529,(R (R Z2646 u113 113) u123 123),Z3908⟩,⟨Z701,Z1814,(R u57 Z2923 57),Z4004⟩,⟨Z943,Z2034,Z3446,Z4102⟩⟩,⟨⟨Z149,Z1227,Z2415,Z3783⟩,⟨Z531,Z1589,(R u101 (R u85 Z2736 85) 101),Z3931⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4030⟩,⟨Z990,Z2060,Z3517,Z4137⟩⟩,⟨⟨Z188,Z1358,(R (R Z2461 u46 46) u64 64),Z3833⟩,⟨Z557,(R u37 (R u1 Z1677 1) 37),Z2812,Z3957⟩,⟨Z811,(R u101 Z1933 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4052⟩,⟨(R u85 Z1062 85),Z2191,Z3574,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1144 21),(R u42 Z2236 42),Z3670⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),Z2594,Z3883⟩,⟨Z622,Z1782,Z2882,Z3985⟩,⟨Z894,(R u101 Z1999 101),Z3351,Z4080⟩⟩,⟨⟨(R u1 Z102 1),(R Z1206 u32 32),Z2390,Z3758⟩,⟨Z512,Z1566,Z2653,Z3918⟩,⟨Z734,Z1822,(R u57 Z2927 57),Z4016⟩,⟨Z954,Z2046,Z3458,Z4108⟩⟩,⟨⟨Z156,(R u57 Z1242 57),Z2420,Z3789⟩,⟨Z539,Z1598,(R u50 Z2765 50),Z3936⟩,⟨Z784,(R u101 Z1894 101),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4036 u90 90)⟩,⟨(R Z1011 u28 28),(R u57 Z2076 57),Z3524,Z4150⟩⟩,⟨⟨Z288,(R Z1365 u28 28),(R Z2483 u108 108),Z3840⟩,⟨Z566,Z1712,Z2824,(R Z3964 u90 90)⟩,⟨Z815,(R u101 Z1938 101),(R (R Z3263 u123 123) u125 125),Z4058⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2195,Z3579,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1166 85),(R u101 Z2304 101),Z3710⟩,⟨Z459,(R (R Z1496 u89 89) u125 125),Z2618,Z3895⟩,⟨(R Z665 u69 69),Z1796,(R (R Z2906 u116 116) u128 128),Z3991⟩,⟨(R u50 Z899 50),Z2019,Z3427,Z4086⟩⟩,⟨⟨(R u65 Z117 65),Z1217,Z2399,Z3762⟩,⟨Z517,Z1572,(R u50 Z2660 50),Z3922⟩,⟨Z753,Z1842,(R u57 Z3011 57),Z4020⟩,⟨Z962,Z2050,Z3501,Z4126⟩⟩,⟨⟨Z161,Z1293,Z2427,Z3825⟩,⟨Z545,(R u92 Z1637 92),(R u62 (R u50 Z2770 50) 62),(R Z3944 u90 90)⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),Z3211,(R Z4041 u90 90)⟩,⟨(R u92 Z1020 92),(R (R u42 Z2139 42) u46 46),Z3546,Z4164⟩⟩,⟨⟨Z335,(R u92 Z1375 92),(R (R Z2487 u108 108) u128 128),Z3866⟩,⟨Z587,(R u42 Z1727 42),Z2839,Z3968⟩,⟨Z819,(R u37 Z1960 37),Z3321,Z4064⟩,⟨(R u21 Z1085 21),(R (R Z2218 u105 105) u108 108),Z3613,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R u42 Z2224 42),Z3653⟩,⟨Z371,(R u124 (R u92 Z1430 92) 124),(R u50 Z2553 50),Z3876⟩,⟨(R u92 Z597 92),(R (R Z1763 u106 106) u114 114),Z2855,Z3975⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3328,(R Z4070 u32 32)⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2370,Z3718⟩,⟨(R u42 Z472 42),(R u62 Z1519 62),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3903 u32 32)⟩,⟨(R Z694 u46 46),Z1808,(R u57 Z2920 57),Z3998⟩,⟨(R (R Z934 u90 90) u114 114),Z2029,Z3437,Z4095⟩⟩,⟨⟨(R u65 Z129 65),Z1223,Z2412,Z3778⟩,⟨Z522,Z1586,(R u37 (R u21 Z2716 21) 37),Z3927⟩,⟨Z770,(R (R Z1869 u108 108) u116 116),(R u62 (R u57 Z3106 57) 62),Z4027⟩,⟨Z985,Z2055,Z3512,Z4134⟩⟩,⟨⟨Z183,(R Z1313 u58 58),(R (R Z2458 u46 46) u64 64),Z3830⟩,⟨Z551,Z1659,(R (R Z2804 u114 114) u126 126),Z3951⟩,⟨Z808,(R u37 Z1912 37),(R Z3236 u64 64),(R Z4049 u90 90)⟩,⟨(R u21 Z1050 21),Z2170,Z3569,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1141 21),Z2230,Z3663⟩,⟨Z403,(R u92 (R Z1441 u90 90) 92),(R (R u50 Z2563 50) u58 58),Z3880⟩,⟨Z618,Z1773,Z2862,Z3982⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),Z3337,(R Z4075 u32 32)⟩⟩,⟨⟨(R u1 Z90 1),Z1195,Z2387,Z3724⟩,⟨(R u42 Z478 42),Z1540,(R u50 Z2648 50),Z3909⟩,⟨Z718,Z1817,(R u57 Z2924 57),Z4007⟩,⟨Z944,Z2042,Z3452,Z4104⟩⟩,⟨⟨Z150,Z1228,Z2416,Z3784⟩,⟨Z532,Z1591,(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨Z777,(R u101 Z1889 101),(R u57 Z3118 57),Z4033⟩,⟨Z992,(R u57 (R u42 Z2067 42) 57),Z3519,Z4140⟩⟩,⟨⟨(R Z270 u5 5),(R Z1362 u28 28),Z2463,Z3835⟩,⟨Z559,(R u37 (R u1 Z1678 1) 37),Z2813,Z3960⟩,⟨Z812,(R u101 Z1934 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4053⟩,⟨(R u85 Z1065 85),Z2192,Z3575,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1154,(R u42 Z2238 42),Z3689⟩,⟨(R u1 Z421 1),(R u21 Z1467 21),Z2606,Z3884⟩,⟨(R Z644 u5 5),Z1785,(R Z2883 u64 64),Z3986⟩,⟨(R u50 Z896 50),(R u101 Z2000 101),Z3372,Z4083⟩⟩,⟨⟨(R u1 Z103 1),Z1213,Z2392,Z3759⟩,⟨Z513,Z1569,Z2654,Z3919⟩,⟨Z743,Z1839,(R u57 Z2928 57),(R Z4017 u90 90)⟩,⟨Z956,Z2047,Z3467,Z4110⟩⟩,⟨⟨Z158,(R u57 Z1245 57),Z2421,Z3791⟩,⟨Z541,Z1599,(R u50 Z2766 50),Z3939⟩,⟨Z786,(R u101 Z1895 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R Z4037 u90 90)⟩,⟨(R Z1013 u28 28),(R u57 Z2080 57),Z3525,Z4153⟩⟩,⟨⟨(R Z298 u69 69),(R Z1366 u28 28),(R (R Z2484 u108 108) u128 128),Z3841⟩,⟨Z570,(R u42 Z1723 42),Z2829,Z3965⟩,⟨Z816,(R u101 Z1939 101),Z3317,Z4059⟩,⟨Z1076,Z2196,Z3598,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1168 85),(R u101 Z2311 101),Z3712⟩,⟨(R u42 Z463 42),Z1500,Z2619,Z3896⟩,⟨(R Z666 u69 69),Z1797,(R (R Z2907 u116 116) u128 128),Z3992⟩,⟨(R u50 Z901 50),Z2020,Z3432,Z4089⟩⟩,⟨⟨(R u65 Z118 65),Z1218,Z2401,Z3763⟩,⟨Z518,(R Z1574 u32 32),(R u50 Z2663 50),(R Z3923 u90 90)⟩,⟨Z756,Z1843,(R u57 Z3012 57),Z4021⟩,⟨Z969,Z2051,Z3505,Z4127⟩⟩,⟨⟨Z163,Z1294,Z2434,Z3826⟩,⟨Z546,(R u92 Z1638 92),(R u62 (R u50 Z2771 50) 62),Z3945⟩,⟨(R Z801 u32 32),Z1905,(R Z3232 u64 64),(R Z4043 u90 90)⟩,⟨(R u92 Z1023 92),(R (R (R u42 Z2140 42) u46 46) u58 58),Z3563,(R u92 Z1023 92)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1393 u89 89) u123 123),(R u57 (R u50 Z2490 50) 57),Z3868⟩,⟨(R Z588 u28 28),(R u50 (R u42 Z1729 42) 50),Z2840,Z3969⟩,⟨Z821,(R u37 Z1961 37),Z3322,(R Z4065 u32 32)⟩,⟨(R u21 Z1086 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3620,(R u21 Z1086 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
