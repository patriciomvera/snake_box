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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10200973336) (lf 155653) (lf 155653)) (lf 303139) (lf 114362699776136) (lf 140203907735759)) (node (node (lf 110512261111941) (lf 11274715176) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 123709085573265) (lf 3252619)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 122060556427418) (lf 3424565)) (node (lf 981886983818403986) (lf 4094042145) (lf 7315726373) (lf 3457381))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 94569074278532) (lf 7315497029) (lf 132507124990128)) (node (node (lf 918828892453707908) (lf 14362001460) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 679955) (lf 3293449)) (node (lf 100615985504407) (lf 4228358203) (lf 69825498701855) (lf 3473729)) (node (lf 86441664369572614550765582) (lf 5167980613) (lf 108203214755541699262988326) (lf 3457393))) (node (node (node (lf 79187223900077411688054791) (lf 13087522846) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8486285992611741450374) (lf 6375989319) (lf 8523800663)) (node (node (lf 7674638247921714299016) (lf 139650191573046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 52232641372183) (lf 3293467)) (node (lf 7896026205551422750854) (lf 499757) (lf 123710025097375) (lf 3293515)) (node (lf 8191210140627843072142) (lf 56630687948871) (lf 7584161865) (lf 3441021))) (node (node (node (lf 40133852209157) (lf 1335363) (lf 40133852209157) (lf 40133852209157)) (lf 792726454291169416) (lf 44535523123217) (lf 2089087)) (node (node (lf 1946361877) (lf 117661166649416) (lf 1946361877) (lf 1946361877)) (lf 132503030800529) (lf 5973401625) (lf 3424553)) (node (lf 10268876937) (lf 69823216705591) (lf 1585320401457250336) (lf 3490135)) (node (lf 53328528744465) (lf 44535120453701) (lf 7584194605) (lf 9664102416)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 1368227) (lf 1679555) (lf 8855513644349823500462)) (node (node (lf 6198790635083801870468) (lf 109962437656616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 114912724066449) (lf 3326211)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 11437512784544503578646) (lf 123160135155868) (lf 3359031)) (node (lf 10478020865789331144716) (lf 1441185969645944864) (lf 1603340847951921188) (lf 3408231))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 15906513101) (lf 1007735)) (node (node (lf 927837190414786694) (lf 1925172) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 5570600981) (lf 3457297)) (node (lf 118209782161559) (lf 12819341499) (lf 69825364418639) (lf 3211591)) (node (lf 88521357582479) (lf 630853) (lf 15973802182) (lf 3359091))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 22542605918217) (lf 14027448519) (lf 7986667575)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 103367511405016791359471638) (lf 3490079)) (node (lf 48930482233367) (lf 12685099180) (lf 140202699612319) (lf 3293521)) (node (lf 18144022437905) (lf 118211393167559) (lf 13282160193960348811304) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 14362001443) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609442) (lf 44535388905489) (lf 14093884496544365527102)) (node (node (lf 1946329093) (lf 15772221512) (lf 1946329093) (lf 1946329093)) (lf 3959857203) (lf 6510288969) (lf 3162411)) (node (lf 10404224882845128286226) (lf 96114251522628260181950494) (lf 123709958095056) (lf 3293535)) (node (lf 88521357631641) (lf 99135754527527676485877828) (lf 130307833036972) (lf 109960827043856)))) (node (node (node (node (lf 1597575) (lf 10201423896) (lf 1597575) (lf 1597575)) (lf 29139809902597) (lf 1794255) (lf 62129856946225)) (node (node (lf 15944059559941) (lf 11275165736) (lf 15944059559941) (lf 15944059559941)) (lf 15906250925) (lf 132506252353737) (lf 3482023)) (node (node (lf 47832447049751) (lf 17046683755) (lf 47832447049751) (lf 47832447049751)) (lf 12819292311) (lf 53332690034775) (lf 3506487)) (node (lf 121506840682651) (lf 565315) (lf 57731273482279) (lf 3539303))) (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 30239724199943) (lf 13758931085) (lf 1007715)) (node (node (lf 26940249612297) (lf 13087719478) (lf 26940249612297) (lf 26940249612297)) (lf 11879702671) (lf 186922882973716) (lf 3375385)) (node (lf 100615985488007) (lf 4094124085) (lf 105785658223678075989245982) (lf 3375433)) (node (lf 122606218076311) (lf 109964384813188) (lf 130857387475110) (lf 3539315))) (node (node (node (lf 11208417415) (lf 139648580960286) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929636) (lf 14966972615) (lf 8523833435)) (node (node (lf 5570224147) (lf 15436636262) (lf 5570224147) (lf 5570224147)) (lf 7583703081) (lf 14899929286) (lf 3227941)) (node (lf 10330320810210796666888) (lf 8523341883) (lf 140202699514015) (lf 3424597)) (node (lf 53328528793617) (lf 127007083520135) (lf 1007723) (lf 3473791))) (node (node (node (lf 110510650499207) (lf 15435874339) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 53331750363153) (lf 17114710206)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 92484965266054652776169490) (lf 1794139) (lf 3309867)) (node (lf 102815008792731) (lf 105015642808479) (lf 123709957996704) (lf 3440993)) (node (lf 123705863954585) (lf 99135754527527676485861384) (lf 62129856897071) (lf 15771762704)))) (node (node (node (node (lf 1089541) (lf 86871887822876) (lf 1089541) (lf 1089541)) (lf 3557072901) (lf 1053962173398220994) (lf 13577312605488510795824)) (node (node (lf 95118293082253) (lf 12214255668) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 8855446076609906966728) (lf 3383707)) (node (lf 87421443301523) (lf 1499289) (lf 69825498701911) (lf 3350935)) (node (lf 8117414155484147122316) (lf 1614019) (lf 56631493189671) (lf 3342703))) (node (node (node (lf 1543626759) (lf 92369580261406) (lf 1543626759) (lf 1543626759)) (lf 88859811084653856798556166) (lf 1695823) (lf 811059)) (node (node (lf 114909770817679) (lf 126456051843126) (lf 114909770817679) (lf 114909770817679)) (lf 16040452263) (lf 1761367) (lf 3490073)) (node (lf 6715326495144419672198) (lf 4094074925) (lf 123710025162959) (lf 3490121)) (node (lf 122608365592719) (lf 56630151028807) (lf 7047274537) (lf 3219847))) (node (node (node (lf 22541666164743) (lf 1335348) (lf 22541666164743) (lf 22541666164743)) (lf 11879653543) (lf 14966972559) (lf 208915397443644)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 122060220711062) (lf 3309863)) (node (lf 10330573015638421438472) (lf 4228243487) (lf 1843297) (lf 3359063)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 925805) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 16107044899) (lf 92918464454789) (lf 92918464454789)) (lf 1925307) (lf 101553901350691461298487312) (lf 3162371)) (node (node (lf 17044108140563) (lf 139652339056726) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136125460) (lf 12765696389844703002650) (lf 3244337)) (node (lf 120407194820755) (lf 860289795624386718) (lf 7047241765) (lf 3539297)) (node (lf 123705863938193) (lf 936859236700815496) (lf 110620845065368920025317422) (lf 86871619387416))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100065759117336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 319523) (lf 745551) (lf 140203907735727)) (node (node (lf 110511187435657) (lf 100066832859176) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 132505178595473) (lf 3260675)) (node (node (lf 47830836387863) (lf 139653010145376) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680295) (lf 123709890977949) (lf 3473717)) (node (lf 981886983952621714) (lf 1441185969645944864) (lf 7046996005) (lf 3506533))) (node (node (node (lf 2483134469) (lf 10469531676) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 7315496973) (lf 1085498367919390896)) (node (node (lf 87420906365063) (lf 15033172020) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 6107619411) (lf 3326217)) (node (lf 118208171548823) (lf 4228341787) (lf 69825364451415) (lf 3506497)) (node (lf 88521357615255) (lf 598085) (lf 108203214782563847118569510) (lf 3482023))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (lf 8486322024707295297670) (lf 7449731143) (lf 8523800631)) (node (node (lf 7674638256168252850316) (lf 13422362691) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719401) (lf 103367511432038939215151174) (lf 3440925)) (node (lf 1253401) (lf 499741) (lf 140202833862815) (lf 3342667)) (node (lf 8191210140077751713934) (lf 56630687883271) (lf 7584161833) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 1597603) (lf 22541666230281) (lf 22541666230281)) (lf 385069) (lf 62128917192783) (lf 14093884496544902529118)) (node (node (lf 29138736029701) (lf 123158724870216) (lf 29138736029701) (lf 29138736029701)) (lf 797232803100295312) (lf 53332287348809) (lf 3457321)) (node (lf 10805780617) (lf 69823216705567) (lf 12986944728738332016672) (lf 3539287)) (node (lf 6509830169) (lf 40136939708425) (lf 893005) (lf 100065222246416)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1794253) (lf 9372026984762365821102)) (node (node (lf 7379454317793767399558) (lf 117659019165736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7315234829) (lf 132506252353741) (lf 3350935)) (node (node (lf 47832446984211) (lf 139653412798566) (lf 47832446984211) (lf 47832446984211)) (lf 11437512780695877238806) (lf 121510666272924) (lf 3408183)) (node (lf 10478020867438799912972) (lf 175926021586976) (lf 1603338648525766692) (lf 3424615))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 30239321546759) (lf 14027432077) (lf 974947)) (node (node (lf 927837191354310790) (lf 16107044916) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449468943) (lf 5973254165) (lf 3178773)) (node (lf 100615985488019) (lf 12685107355) (lf 52232641437727) (lf 3227975)) (node (lf 105014166282391) (lf 565253) (lf 15973802150) (lf 3391859))) (node (node (node (lf 10134610055) (lf 10604077086) (lf 10134610055) (lf 10134610055)) (lf 26940786663433) (lf 14966989007) (lf 1040507)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 3288702993) (lf 103367511432038939215052822) (lf 3522847)) (node (lf 48929945346057) (lf 1564735) (lf 140202699579599) (lf 3342673)) (node (lf 2214846489) (lf 127007486189767) (lf 893035) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 14362632278) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433773) (lf 62128917192781) (lf 14093884494345342271550)) (node (node (lf 3557007381) (lf 131954818023496) (lf 3557007381) (lf 3557007381)) (lf 3557187603) (lf 6510288921) (lf 3195179)) (node (lf 10404369013426366930962) (lf 105015911309471) (lf 1013431976714698912) (lf 3318163)) (node (lf 88521357631633) (lf 99135164195684672269221896) (lf 1957999) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 15771828248) (lf 1335443) (lf 1335443)) (lf 3557105701) (lf 1925327) (lf 62129856913457)) (node (node (lf 9887797121270329483268) (lf 15771959336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 123709085524113) (lf 3514795)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 12282290327) (lf 69825498701915) (lf 3522871)) (node (lf 6936696433977169445004) (lf 581699) (lf 61029942616135) (lf 3309929))) (node (node (node (lf 1543577607) (lf 139648446742556) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 15906611405) (lf 1007699)) (node (node (lf 44533509398537) (lf 109963377180726) (lf 44533509398537) (lf 44533509398537)) (lf 16040468655) (lf 1531272257321074708) (lf 3408153)) (node (lf 118208171532423) (lf 4094124061) (lf 123710025195735) (lf 3408201)) (node (lf 122606218076303) (lf 112163408068740) (lf 130857387475110) (lf 3252619))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (lf 10920940888539839889416) (lf 16040714439) (lf 8523833403)) (node (node (lf 10134659219) (lf 876611) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 122060220711062) (lf 3309861)) (node (lf 10330573015638421454868) (lf 4228309039) (lf 9371954918371161194702) (lf 3473749)) (node (lf 6509830175) (lf 127008023109831) (lf 1941739) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 15436374118) (lf 110511187370119) (lf 110511187370119)) (lf 1433763) (lf 62127843385361) (lf 17114579134)) (node (node (lf 86321931657349) (lf 14362173526) (lf 86321931657349) (lf 86321931657349)) (lf 33538661834773) (lf 6376087635) (lf 3326251)) (node (lf 120407194837147) (lf 140200551833775) (lf 123709823778976) (lf 3473761)) (node (lf 123705863954577) (lf 114912455614661) (lf 69826572574767) (lf 131951059927056)))) (node (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (lf 88253503491431971867082756) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 112710479126669) (lf 548916) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 8855446076609906966672) (lf 3178761)) (node (lf 100615582834835) (lf 1384601) (lf 53332690001951) (lf 3375425)) (node (lf 8117414157133615890572) (lf 1630403) (lf 108203214782563847118798918) (lf 3375473))) (node (node (node (lf 2617434119) (lf 10603626526) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 5436465223) (lf 679987)) (node (node (lf 97317584773257) (lf 12214689846) (lf 97317584773257) (lf 97317584773257)) (lf 12819226767) (lf 52232775721031) (lf 3522841)) (node (lf 7895918115861830975622) (lf 4094074909) (lf 140202833862871) (lf 3162443)) (node (lf 8191075032088930599054) (lf 56630687899719) (lf 62129454243913) (lf 3375485))) (node (node (node (lf 40133852209159) (lf 12214255651) (lf 40133852209159) (lf 40133852209159)) (lf 97318121824393) (lf 16040714383) (lf 25502367804)) (node (node (lf 1677893651) (lf 16107724912) (lf 1677893651) (lf 1677893651)) (lf 132503030849681) (lf 122060220711062) (lf 3326247)) (node (lf 10805780631) (lf 8523341871) (lf 53332689952801) (lf 3408215)) (node (lf 2214830097) (lf 8486430125394151096454) (lf 7584194637) (lf 86871082516496))) (node (node (node (lf 110510650499205) (lf 16107462768) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064430754) (lf 123709085573321) (lf 3187075)) (node (node (lf 30238247673875) (lf 126458870415456) (lf 30238247673875) (lf 30238247673875)) (lf 1387137825643986964) (lf 14967087323) (lf 3309875)) (node (lf 837756402579759250) (lf 4228358193) (lf 7315677253) (lf 3375461)) (node (lf 123705863905425) (lf 936859236700815496) (lf 110621361578709332567638062) (lf 10200834072))))) (node (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 417827) (lf 12175328519692063703106) (lf 140203773452495)) (node (node (lf 110512261177481) (lf 11274838056) (lf 110512261177481) (lf 110512261177481)) (lf 3020201997) (lf 123709085556937) (lf 3293443)) (node (node (lf 30238247673863) (lf 15435915366) (lf 30238247673863) (lf 30238247673863)) (lf 11437260579116744491030) (lf 123709890863261) (lf 3506485)) (node (lf 1286173) (lf 175926021685296) (lf 7315431461) (lf 3539301))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 14027432133) (lf 132507124760752)) (node (node (lf 96217938927759) (lf 15435874356) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 5839151123) (lf 3244301)) (node (lf 100615582834823) (lf 8254873627) (lf 52232909938719) (lf 3522881)) (node (lf 105014166282395) (lf 4899512325) (lf 108203214782563297027211302) (lf 3506545))) (node (node (node (lf 10134560903) (lf 117658348077086) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 7449862223) (lf 7986798679)) (node (node (lf 7674638256168252850312) (lf 13423370312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719377) (lf 103366625961301253300994070) (lf 3490077)) (node (lf 48929945346069) (lf 4094074925) (lf 140202699612375) (lf 3178833)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 7047028777) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 13422362659) (lf 40133852274697) (lf 40133852274697)) (lf 483375) (lf 62127843434513) (lf 14093884496544902529086)) (node (node (lf 1677893637) (lf 126457259802696) (lf 1677893637) (lf 1677893637)) (lf 1080961229026328744) (lf 53332287348761) (lf 3506473)) (node (lf 720660063086346376) (lf 69823216672815) (lf 1585320401054597152) (lf 3391835)) (node (lf 6509830161) (lf 44535120453641) (lf 892973) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 7379454317793767399556) (lf 123156577386536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 90673421238059478307602444) (lf 123709085556881) (lf 3416479)) (node (node (lf 30238650327047) (lf 16107044971) (lf 30238650327047) (lf 30238650327047)) (lf 11437512784544503480342) (lf 123160135041180) (lf 3424567)) (node (lf 88521223397525) (lf 175925887369248) (lf 1603340847951675428) (lf 3457383))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 14832738501) (lf 974931)) (node (node (lf 1187857) (lf 17046683700) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 186922882973764) (lf 3277079)) (node (lf 118208171532435) (lf 12819325083) (lf 69825364418591) (lf 3293511)) (node (lf 122606352326807) (lf 112713432342661) (lf 130857387475110) (lf 3424627))) (node (node (node (lf 11208351879) (lf 15771877406) (lf 11208351879) (lf 11208351879)) (lf 26940786647049) (lf 16040730831) (lf 1007707)) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 7583703085) (lf 103367511432038389123694614) (lf 3244321)) (node (lf 18143619751945) (lf 4228341815) (lf 122609976598687) (lf 3375445)) (node (lf 53328528793625) (lf 127008023060679) (lf 909419) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 15033172003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417379) (lf 53331750395921) (lf 115457101795695841518534718)) (node (node (lf 3556941829) (lf 139651399532616) (lf 3556941829) (lf 3556941829)) (lf 3959873587) (lf 5973286937) (lf 3244331)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 123709958095008) (lf 3375457)) (node (lf 123705863954589) (lf 99135754491495030974873608) (lf 69826572574823) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 2751766533) (lf 1794243) (lf 13577312605488510992464)) (node (node (lf 9887797121271134789636) (lf 131952670539816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11611185293) (lf 132505178546321) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 139654083887216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 53332690034719) (lf 3359035)) (node (lf 8117288054694580748428) (lf 680003) (lf 61029942616103) (lf 3211631))) (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 14832738445) (lf 1007667)) (node (node (lf 82208726765350394861289480) (lf 117659958689846) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819226791) (lf 186922480205844) (lf 3424537)) (node (lf 118209782210711) (lf 499771) (lf 140202833862875) (lf 3424585)) (node (lf 122608365592731) (lf 1630279) (lf 7584161895) (lf 3449251))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929608) (lf 13893165199) (lf 8255283261)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 7583703057) (lf 14899929238) (lf 3211559)) (node (lf 10330573011789929414664) (lf 4228309023) (lf 9371954918371161129118) (lf 3490133)) (node (lf 18143888220177) (lf 127008023044231) (lf 1958123) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 1335403) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 62128917192721) (lf 140203706269886)) (node (node (lf 85771907383428) (lf 15772336214) (lf 85771907383428) (lf 85771907383428)) (lf 33538661720085) (lf 6376087579) (lf 3522861)) (node (lf 120407060603027) (lf 140200551833759) (lf 843875) (lf 3490145)) (node (lf 88521223381137) (lf 114912455614601) (lf 69826438291535) (lf 139647641436176)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 5436448837) (lf 13577312604388730732592)) (node (node (lf 112710479093893) (lf 1597492) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 712787) (lf 3211529)) (node (lf 118207768879251) (lf 12215189656) (lf 69825498701903) (lf 3408193)) (node (lf 1302559) (lf 1613893) (lf 108203214782563847118798886) (lf 3408241))) (node (node (node (lf 4764917767) (lf 100066161770526) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 6376005711) (lf 13651140118577370775602)) (node (node (lf 6493974569610265067656) (lf 15772074038) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 52232775720983) (lf 3244315)) (node (lf 7896026202252887867526) (lf 499765) (lf 123710025162911) (lf 3195211)) (node (lf 8191210140627843104918) (lf 47833655336967) (lf 62129454243881) (lf 3391869))) (node (node (node (lf 40134925950983) (lf 12215148598) (lf 40134925950983) (lf 40134925950983)) (lf 11342766217) (lf 1712209) (lf 208915397443644)) (node (node (lf 3556941843) (lf 17046683715) (lf 3556941843) (lf 3556941843)) (lf 132503030833321) (lf 6510288983) (lf 3375401)) (node (lf 10268893321) (lf 8523341855) (lf 1585320401457315920) (lf 3424599)) (node (lf 6509830173) (lf 8486466157489704943750) (lf 7584194605) (lf 10939924496))) (node (node (node (lf 92919001325701) (lf 17046683683) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 132505178595529) (lf 3195139)) (node (node (lf 47830433718291) (lf 15033262176) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 14832853147) (lf 3375413)) (node (lf 981871590655615122) (lf 4228358177) (lf 7315677221) (lf 3391845)) (node (lf 725166411895472272) (lf 110514207752328) (lf 140203907735783) (lf 10939990040))))) (node (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 1351843) (lf 1695949) (lf 140203773452463)) (node (node (lf 110512261243017) (lf 13087604776) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 132505178579145) (lf 3318163)) (node (node (lf 47830433718279) (lf 15772467302) (lf 47830433718279) (lf 47830433718279)) (lf 11437512784544503578662) (lf 123160135155916) (lf 3522869)) (node (lf 10478020867438799962132) (lf 175926021685280) (lf 1603340847951921220) (lf 3359079))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 25841275035655) (lf 14832771277) (lf 132506990543024)) (node (node (lf 113810124972175) (lf 876596) (lf 113810124972175) (lf 113810124972175)) (lf 4228243471) (lf 5973368853) (lf 3326221)) (node (lf 118207768879239) (lf 94905178124558541550665754) (lf 69825364451359) (lf 3547567)) (node (lf 122606352326811) (lf 4899512325) (lf 131407143297191) (lf 3539313))) (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 7449731087) (lf 7986798647)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703087) (lf 103367511432038939215151126) (lf 3522845)) (node (lf 18143619768329) (lf 4094074909) (lf 122610245099679) (lf 3244369)) (node (lf 2214846493) (lf 98531217785703672605851654) (lf 62129453998121) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (lf 876603) (lf 53331750395977) (lf 14093884496544902398014)) (node (node (lf 3556974613) (lf 13422649416) (lf 3556974613) (lf 3556974613)) (lf 3691421747) (lf 48934106505241) (lf 3522857)) (node (lf 1269787) (lf 69823216672799) (lf 123709890896033) (lf 3211615)) (node (lf 87046200935750735069642768) (lf 57729259986953) (lf 132507057627309) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 3020234789) (lf 1695939) (lf 1974385)) (node (node (lf 1155085) (lf 126455112319016) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 132505178579089) (lf 3449251)) (node (node (lf 47830836371463) (lf 16108052592) (lf 47830836371463) (lf 47830836371463)) (lf 12819292327) (lf 1826911) (lf 3473719)) (node (lf 88521223397517) (lf 1597507) (lf 1892455) (lf 3506535))) (node (node (node (lf 7231862348606289805445) (lf 15771861020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613383) (lf 15906480325) (lf 974899)) (node (node (lf 26939175837705) (lf 12214362166) (lf 26939175837705) (lf 26939175837705)) (lf 12819243183) (lf 1531272257321074708) (lf 3293463)) (node (lf 118209782145171) (lf 1548349) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 105014032031895) (lf 112163609419970) (lf 15503769766) (lf 3506547))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 14027448463) (lf 1007675)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 3288670225) (lf 122609976533143) (lf 3178789)) (node (lf 48930482233365) (lf 4228341791) (lf 140202699579551) (lf 3391829)) (node (lf 2214846481) (lf 118210990497927) (lf 876643) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 62128917192777) (lf 17114710238)) (node (node (lf 83417800140907063963435012) (lf 123159664394326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 53332287234073) (lf 3260715)) (node (lf 87421711769747) (lf 140200551866527) (lf 1013431976714698912) (lf 3408225)) (node (lf 88521357598865) (lf 99135754527523827993837576) (lf 62129856897103) (lf 126453501706256)))) (node (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557138469) (lf 1925339) (lf 13577312605488510992432)) (node (node (lf 86321394720901) (lf 139649252048936) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 132506252353681) (lf 3358983)) (node (lf 84023517546408279781031942) (lf 1499305) (lf 53332690001999) (lf 3277119)) (node (lf 8117414157133615939732) (lf 811075) (lf 57731273252903) (lf 3285391))) (node (node (node (lf 4764803079) (lf 10940039198) (lf 4764803079) (lf 4764803079)) (lf 88858040197222780681601030) (lf 15906480269) (lf 811091)) (node (node (lf 114908697059465) (lf 123157516910646) (lf 114908697059465) (lf 114908697059465)) (lf 11745419407) (lf 186922882859028) (lf 3473689)) (node (lf 118209782145159) (lf 4094124085) (lf 123710025195679) (lf 3457353)) (node (lf 105014031999119) (lf 47834058006599) (lf 7047274569) (lf 3187075))) (node (node (node (lf 1122313) (lf 426019) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 16040845519) (lf 25502367852)) (node (node (lf 84672462880915) (lf 1597547) (lf 84672462880915) (lf 84672462880915)) (lf 91882494582086001678942224) (lf 14430027926) (lf 3227943)) (node (lf 10330573015638421454856) (lf 8523341879) (lf 9371950412022486253726) (lf 3539285)) (node (lf 2214830105) (lf 8486466157489772093634) (lf 1941613) (lf 83572547584016))) (node (node (node (lf 84122371432581) (lf 1925283) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 101553901283135817486237712) (lf 140203706269886)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 8255135771) (lf 3178801)) (node (lf 102815008776339) (lf 140200551768223) (lf 7315726435) (lf 3514795)) (node (lf 123705863938201) (lf 114362699792580) (lf 69826438291503) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 10469408796) (lf 2483101701) (lf 2483101701)) (lf 94569275629730) (lf 7315529805) (lf 132507124990160)) (node (node (lf 918828891648401540) (lf 13422362676) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 745555) (lf 3227913)) (node (lf 87421443301511) (lf 1531963) (lf 53332689936415) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 5167980613) (lf 108202919607636519910162470) (lf 3441009))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (lf 6715398561535624495238) (lf 7449747535) (lf 8523800679)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 48934106488855) (lf 3277083)) (node (lf 7896026205551489900678) (lf 4094009373) (lf 140202833862863) (lf 3244363)) (node (lf 8191210140627843104910) (lf 56629748359175) (lf 57731273269289) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 548899) (lf 22541666164741) (lf 22541666164741)) (lf 11879653513) (lf 53331750412361) (lf 25502253116)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 5973401673) (lf 3408169)) (node (lf 10805780629) (lf 34638576148511) (lf 1585320401457315872) (lf 3473751)) (node (lf 2214797329) (lf 1646665) (lf 7584194637) (lf 92368640737296))) (node (node (node (lf 110511187370117) (lf 17046986878) (lf 110511187370117) (lf 110511187370117)) (lf 3288703013) (lf 132506252353743) (lf 3227907)) (node (node (lf 17044108140551) (lf 15772418144) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136010772) (lf 14967070875) (lf 3391797)) (node (lf 981886983952629915) (lf 4228259873) (lf 7315726405) (lf 3424613)) (node (lf 1008894837821472912) (lf 114362699792520) (lf 132507192058063) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245e1dd84e30985 0x24661e085170985 0x246e35a87b50ee1 0xd9c48ec64b0ccd) (w 0x1274263491f8c86 0xa4c14a81929243 0x195c31984ac852b 0x1a443e087531247)) (q (w 0x16343bf87810d1e 0x1a462ec83a30b82 0x249631686330ccd 0x1e74493c7bf0ef9) (w 0x132c31684c49253 0x1ac434c8759098b 0x39c17c44cb82ae 0x1342496c2e71257))) (q (q (w 0x1f2c3ac492f8a96 0x1c22499c7311263 0x24de35889358f96 0x39c17381530612) (w 0x24ee290891e9273 0x1dbc49ec7bf0f79 0x157c4a0c657127f 0x10c421681989287)) (q (w 0x42427081528333 0x251e2f68664928b 0x6540cd832b0305 0x252e49886b09293) (w 0x199c4a6c6350611 0x1a4c3e78711129f 0x25463ae87610d1e 0x254e2a085370831)))) (q (q (q (w 0x2556317863b098d 0x255e29f85350831 0x4444acc2e70611 0x127426f84b092b7) (w 0x257e09184d492bb 0x1eec4b0c7cb0f91 0x14b432d866712c7 0x5a4b2c64b0c82)) (q (w 0x13224b3c119023e 0x127432484df0222 0x75c070815092d3 0x25b649e879c92d7) (w 0x25c630a896f8cae 0x25ce19d80df05f1 0x25d615a830f0485 0x1d324bbc5750b35))) (q (q (w 0x12bc4bcc7590f96 0x25ee3df871c895f 0x1db24bec7b90e79 0x26063e4897f8f96) (w 0x1ea431e49838ac6 0xddc13d47a98d32 0x261e3da8700930b 0x26263c687a30ebd)) (q (w 0x162a4c5c9350df9 0x1efc3a7498d8c6e 0x1d624c8c76f131f 0x264e261897f92fe) (w 0x16ba4cac6990df9 0x1ddc3ba4997847a 0x1bfa4ccc7230eeb 0xc940b6499b92f6))))) (q (q (q (q (w 0xf3426b432589ee 0x26763da875089ef 0x1b0e0c584b50d86 0x22024cfc53d09a9) (w 0xf3c26c49a18636 0x199a4d1c54f09b3 0x14ec26c49a586ae 0x26a63e5871a934f)) (q (w 0x1c6a4d5c49107fd 0x261c17f49ad926a 0x7a40dd49af8e3e 0x26ce38483069363) (w 0x1e6a4dac4910ae5 0x1a1c35749b78f96 0x1abe34986c48d0f 0x1014378876b0e81))) (q (q (w 0x1a2c37946c584d2 0x249426146f384d2 0x26ee31c858a9373 0x257a4dec34b0715) (w 0x260448f49bf8a9e 0x7a40b249c18ac2 0x27160f488389387 0x271e1fe842507fd)) (q (w 0x16924e4c7bf0dfd 0xc6444149cb8c7e 0x273e3bb8704939b 0x12cc17d89d18eaa) (w 0x1e043d1875293a7 0x275e2c584b313ab 0x9ea4ecc9910ac9 0x26a43e4436d86da)))) (q (q (q (w 0x12d24edc38b1353 0x1d524eec2fd0c76 0x14f426949df8eee 0x278e3e5878693c3) (w 0x194433349e58ef6 0x27a64f285a093cf 0x9a24f5c63b0965 0x150c2b846f18de2)) (q (w 0x22324f7c1f113db 0x26dc3e449f18636 0x27ce27e856c936f 0x10624fac9b70cc9) (w 0x10041ff842d0796 0x27e6229860c93ef 0x10624fdc42f0c3d 0x15cc22884fb085a))) (q (q (w 0x5d428049fd8ae2 0x280616e862693ff 0x280e31f89a9128d 0x20de41b8841002d) (w 0x21060918127023a 0x21ac46489671089 0x46c00b48419082 0x46e46f88c1024a)) (q (w 0x1f02092c9ad070d 0x196c17c8967930e 0x1f024c3c0df068e 0x259c32d4a058f6a) (w 0x592504c2ff140f 0x1f0432d4a0b8106 0x1c0447c868f0c96 0xad419e82f70ce2)))))) (q (q (q (q (q (w 0x22d411f821305ce 0x82418d83191116 0x15c2004a0d9142 0xf34506880a941f) (w 0x284627585a700aa 0x227a509c1230381 0x258c32c4a1589d2 0xc1c49a87ba942f)) (q (w 0x192c1ab86430cb6 0x286e18c88989433 0x13a44594a1d9002 0x28862748808943f) (w 0xe1a511c357060d 0x4941834a258e36 0x1ef2513c64306ae 0x28ae1c38a2992f6))) (q (q (w 0x23b4516c33d1431 0xad4173867109d2 0xc6418d823f143e 0x13ac5088a151442) (w 0x169c02a82230412 0x1bfc3df86de9423 0x170c17b8251145f 0x1c7a518c21305a2)) (q (w 0x2842519c6e10f6a 0x1a543b14a1189ba 0xbda51ac713099a 0x18ec17c4a37940e) (w 0x28ee0e987f89473 0x17e4202897d0f29 0x1f3c3b089b892fb 0x1c34388868f0d26)))) (q (q (q (w 0x19241ab8519060e 0x28f63da875c9373 0x26942618a3f8f9e 0x14644dc86350c76) (w 0xd741c549b98c86 0x290e3da87349483 0x1f3c522c7b50e19 0x29263338307148f)) (q (w 0x19fa525c0670fad 0xc3768a4d8f66 0x1b863da86e0949f 0x10140018a4d0e7d) (w 0x25064a0855c949b 0x294634687bd0cb5 0xbda529c93f0cb5 0x18c42c44a5585ce))) (q (q (w 0x296628c84c294af 0x1efc3994a5b8c82 0xd5c1c54a5d8e9e 0x2986173830694bf) (w 0x84c2c54a638c86 0x299e4c0866694cb 0x29a61ae85210ac6 0x161a344c68b0d11)) (q (w 0x1d3c3be84ad0c6e 0x1ddc3b0468b8d1a 0x942535c7110efb 0x29be2e18a6d8426) (w 0x157c32d837d1239 0x1a3c3b687bb0f9e 0x130c3ac875d0d32 0xdf6325849d0c82))))) (q (q (q (q (w 0x1a42066c0cd02d1 0xd5c53146918426 0x298e1ab8a488ebb 0x2052538c0eb0961) (w 0x15ec31e4a738c3e 0x195c25884ad05e6 0x1eec3a6864b0cb6 0x1a343d587590d32)) (q (w 0x284432084c30eb6 0x200424e83b50a32 0x15ee49f856485e7 0x84c401823d0ffd) (w 0x1c0411182f71432 0xcf432d87c10d1e 0x1d44256863b0c96 0xcf432d87c10d1e))) (q (q (w 0x17142c5493f8c96 0xe8c49f4a758426 0xbcc40583cd1012 0xbce50888171002) (w 0x117423785d714e5 0x1dbc3e085650cae 0x1d3c3a8868d0d1e 0xcf40e98a24927f)) (q (w 0x200c18387090d32 0x153c1a587f9061e 0x88c33786711002 0x29ce3dd865a944b) (w 0x18ec24e8a251015 0x1c445304a778c5a 0x192426187610d26 0x24fc2564a798696)))) (q (q (q (w 0x18a43fc83a303a6 0xf34512854f1012 0x200c1738a791016 0x284411183b5047a) (w 0x19c4287880114ee 0x24fe2d382f30cde 0x28962af8999070d 0xdd43fc833d03a6)) (q (w 0xd2c15a893f047e 0x19bc33888010a1e 0x28442d380550412 0x264c2af42f385e6) (w 0x1a4c388830c927f 0x192408484c30ec2 0x143c1da88a1093a 0x18ec25647618696))) (q (q (w 0x1c243a783051327 0x1db43b786990d1a 0xe8c0e681010abe 0xf342a7889f1076) (w 0x284411188990ec2 0x24b23b0c34b0a1e 0x1a6437e8a77867a 0x18b453dc3070e12)) (q (w 0x26442af4a7d8c76 0x20f41d181cd096e 0x1c1453b4a7f9166 0x12c4540c7550d26) (w 0xf342a78a7f14fa 0xd2c2878a110446 0x157a53ec76101ce 0x1d3c346876f03c6))))))) (q (q (q (q (q (q (w 0x127453d88b494ff 0x29fc258862d0c76 0x29f4073834b0a1e 0x1d8650882230ec2) (w 0x22fa53dc6490985 0x127453d4a7d8bb2 0x169c3b0867094f7 0x28ac32d476185e6)) (q (w 0x2a0e4cd838694ff 0x11bc2b24a8585f2 0x169c3b0866e950f 0x2a2624e84b08ec3) (w 0x19c2529ca530abd 0xa4430f4a8b861e 0x25fc2af42918c4a 0x169c5458760951b))) (q (q (w 0x2a3e53584c48ec3 0x17a24adc64912b5 0x8fa548c61f0522 0x1962549c2ad04b2) (w 0xcf41c68a959452 0x78c19e8a26952f 0x22d44508a9985ce 0x29ac1854a9b8446)) (q (w 0x42417384c5153b 0x2a862f08658953f 0x1b94551c7770e71 0x2a9e3088658954b) (w 0x135235dc6950d75 0xf344594aa98a8e 0x12dc24e83a3116a 0x78c52f4aab8962)))) (q (q (q (w 0x176431088aa94bf 0xe8c2564aad8bae 0x18ec558c89f155f 0xd5c54d8307079a) (w 0x88c1da870d1372 0x8f444c86431422 0x2ab41608a5e8e1b 0x192c38f87c10cae)) (q (w 0x297e070881e9373 0x26e434787510e19 0x8f42d38899115a 0x26e64ce87c08e1b) (w 0x2a6e32d86330961 0x1a3c34987c10eaa 0x24b4559c7010e0a 0x277c5554ab5867a))) (q (q (w 0xcf454c865b0f8a 0xa54cc64b01ce 0x2a6233fc6810cfe 0x1a0611e8a110446) (w 0x23024d9c6991365 0x1c340738681156a 0xbfa340ca11047a 0x1c3619e8ab30426)) (q (w 0x18ec34787510961 0x2acc32d82f90f82 0x2aae1d188ec9533 0x225a55ac21305f5) (w 0x1d843408a110e1a 0x195a386c2f301ce 0x1a3c3e08ab78bb2 0x25e452c4ab98ea2))))) (q (q (q (q (w 0x2aee24e86410962 0x192c55ec33d1531 0xbcc073870d1422 0x2afe22e861e8e1b) (w 0x188431284290bd1 0x2b0e2e283ee9583 0x952562c1710379 0x1b9432b8aad0582)) (q (w 0x1ce434686930f7a 0x192c1d183ef0e66 0x220445680690b8a 0x28442d38223076a) (w 0x1c3417987610d02 0x15fc2c28252955b 0x12b42af8657029a 0x1b743a6876d0f76))) (q (q (w 0x2aec52c87590d32 0x228424e86410a32 0x220445683cd0c96 0x284411183b5113e) (w 0x29662ec88ea829b 0xc1a55dc06302ad 0x5323a8c7511326 0x1d84340870d155a)) (q (w 0x1c243a8414d85e6 0x1eec3e086990d1e 0x1a0628784d485e7 0x1a4561468f81ee) (w 0x1c361d1889e8d33 0x188a3a8c6f30f31 0xe8c45946238bae 0x264e21086568ec3)))) (q (q (q (w 0x1b9a556c3a31111 0x39c55e46e78d2a 0x1c4e34a8712957b 0x2252561c5c51101) (w 0xbea563c8eb14ea 0x1c1a564c0e705ce 0x293c13446958d2a 0x293e55982f88e0f)) (q (w 0xcf40738acb8c6a 0x2b364408abd957a 0x12c2376c6ed04d1 0x161a567c6571372) (w 0x1a41f74ad18c62 0x1cfe39f840495a7 0x196a56aca290cbd 0x1d3c3de84ad0c66))) (q (q (w 0x1e8c3d04ad78d1a 0x187456cc7730f43 0x17041f44adb8aca 0x5cc2804add8746) (w 0x11bc56e4adf8a92 0x2b8e07b84d495c3 0x2b9637f87bf0d65 0x29ba573c9270e65)) (q (w 0x39c17d4a6f85a2 0x1cde3d1873695d3 0x12ca52fc0e714bd 0x25c0cd4aeb94ba) (w 0x2bbe38f838a95db 0x288c578c6350ccd 0x2bd64c786b295e7 0x19e633d86790005)))))) (q (q (q (q (q (w 0x1bf233dc71d0719 0x1e8c3714af79262 0x132257dc6b715f3 0x192408489451296) (w 0x2a742644afd893a 0x192408482e715ff 0xdf628c837c9603 0x54a581c69515d1)) (q (w 0x12c2582c4b115ea 0x8145744b0795ea 0x1ed435a4b098402 0x54c585c71f0d6b) (w 0x19241aa830c961b 0x14645468a5a961f 0x2a4e1048a92951b 0x1d3a52dc49d14b5))) (q (q (w 0x18bc182497b92f6 0x40c41e4305861a 0x17e41a88750861b 0x1d4633186670552) (w 0x2a7a588c94b02ad 0x18ec2644a9f8c92 0x2c5658581569627 0x2c5e325835714fd)) (q (w 0x1962349c6930f89 0x17141294b198bb2 0x4945304b1b8426 0x2c7e04c80c2963b) (w 0xbe4590c6350cb5 0x1a3437f87bd1647 0x1ae44e782f88d1b 0x13144bf85628f7b)))) (q (q (q (w 0x2c9616f80c2939f 0x225a58dc0691635 0x35a593c88b0a32 0xdbc33b4b2982de) (w 0x1f143828b229657 0x2cbe4cc8564965b 0x29ba598c077017d 0x298a552cadd154a)) (q (w 0x2a92531c2e70c86 0x298c45988bf08de 0x1d7457088b2954b 0x1e8c3bb870f0e72) (w 0x2b8653786e30dca 0x1f2c318877b158d 0xe8c290870914c6 0x22fc475884f0eba))) (q (q (w 0xcec418470995c2 0x22fc0f482e7144e 0x289e0e28ae10e12 0x2bfa531c7cb0db9) (w 0x27645384ac78c92 0x3ac52749d9893a 0xd545304a4f868e 0x2bfe54182f695c3)) (q (w 0x2cc2516c2e71459 0xcac1a44b31812e 0x2cce0ca828f0657 0x197a59ac2b70151) (w 0x1d3c5574b378bb2 0xb3c1c6474f8f7e 0x2cee53584c89673 0x1b8c32c87a30f85))))) (q (q (q (q (w 0xcf45188a6f0c6a 0x77452946e38bb2 0x1f1455b4b3d8686 0x2d0618d823e967f) (w 0x2d0e0a680550412 0x185a5a2c2131115 0x5324dbc663136e 0x143c5094b478632)) (q (w 0x1c265138aa50e12 0xd5c2ec82f30cad 0x2264455870d0c86 0x220a179c64b0e12) (w 0xf341798881145a 0x88c560837d141a 0x15415a82b7076a 0x9ac13b82ad0476))) (q (q (w 0x28440a68b471686 0x1b8c48a414d8b4e 0x53444b88ad1582 0xab415a823b0ce2) (w 0x2d1c5a1826b04ee 0x24520a6c5a70446 0xb9c1358a311582 0x230411f8897067a)) (q (w 0xc6418d8a93115a 0xbce10482231226 0x19c415a83191681 0xbce02a820905e6) (w 0x82411f82b50ce1 0x25ec1c542b580aa 0x1f8c24e82d50966 0x127453c4709917e)))) (q (q (q (w 0x2a5a384c34b0e12 0x176416a84b30c66 0x23dc45a87eb1502 0x2282384c7091016) (w 0x1c24400889915fa 0x200427088a08e13 0x28464c582f8941b 0xb9c19e8111161e)) (q (w 0x284e27088030ff2 0x26b61c589ad0609 0x22d43f5810105aa 0x284c40588f7108a) (w 0x35c06c8709141a 0x10c40e280170182 0x10042b9839d075a 0x2b044ab848513ee))) (q (q (w 0x2ac1378279065a 0x14d42a1813f06f2 0xd2c1da82090446 0x11441ec850f0ce2) (w 0xad411d825d0cde 0x1541cd85a71526 0x228c2708a9e827f 0x4fc40688b711de)) (q (w 0xed4111866f0a1e 0x238a09fc5a7029a 0x14ec406823b89da 0x24dc0a942b58cde) (w 0x4040e580e7060a 0x14ec42388b71146 0xd2c111866f0a9e 0x14ec33747098ce2)))))))) (q (q (q (q (q (q (q (w 0xf3415a8709101a 0x2a2c0a685a7027e 0x2c04456413f8b4e 0xf3447c849d09c2) (w 0x267c42842b5876a 0xc2c57088f901ee 0x1d54259862d093a 0x1c143df87770e16)) (q (w 0x39c19e892d0dfe 0xad447683a309da 0x240c46088ad05ce 0xbcc09f8223102e) (w 0x93a15ac5a7029a 0x2a44160842f141e 0x1c2624886250c3e 0x24543848b1b11d9))) (q (q (w 0x1bfc3df86df14de 0xcf410980e705fe 0x8f444b88ad1226 0x4fc40b8903056a) (w 0x5342d3822305e6 0x1ed43e0865e827f 0x12b211ec33d0e02 0xe8c32f82b59372)) (q (w 0x169e373825085e7 0xe3237fcb0d0719 0x1dea380c34303ae 0xd7433347098f96) (w 0xd1c54c49578a5a 0x283e31c858893ef 0x26e432d4a1385f6 0xd1c075895d144f)))) (q (q (q (w 0x189421486209463 0x29e62708afc8853 0x185a540c06904a9 0x134445049f593ea) (w 0x2a4e2f686629517 0x1f3a54bc49307f1 0x29741f84a9f8f6a 0x2816502877e954b)) (q (w 0x14e42684ac18cb2 0x2c0629984d095fb 0x12c2586c12f09ad 0x2d064908b1b92f2) (w 0x2d0e03480630fd1 0x2c6a5a3c7770f1d 0x283424e84c714be 0x19ca58dc4b90286))) (q (q (w 0x289c2584b498a86 0x13225a5c64b144f 0x2d1c39c4b4d9312 0x2d1e0708b4a8e73) (w 0x182a5a7c50b0ad1 0x2b9c1f74b5188a6 0x17d42fb86c495cf 0x2d5631b85a096a7)) (q (w 0x185c5abc7b50f3d 0x135a5acc59d0f16 0x25e42644b5b8252 0x24a430b4b5d92ba) (w 0x3ac1a389dc96bf 0x2d864dc865c93bb 0x1ed43bf4b63896a 0x197450285888eff))))) (q (q (q (q (w 0x161a5b2c5e5041e 0x26543e44b6793aa 0x265654f878a8f93 0x227445489531075) (w 0x1e363d1878c92a7 0x127438684df0965 0x11fc2b84a9f87be 0x2dae29e857096d3)) (q (w 0x2db623f85390ae1 0x122c5b7c5050ae5 0x14cc281856c96e3 0x1e1e531878696e7) (w 0x1d643e5874d0959 0x16ca5bac92114c7 0x2dde11185eb076a 0x12b25bcc5eb0cdd))) (q (q (w 0x25bc30e4b7b8ea6 0x22825bec64b12df 0x1c0c4ee4b7f89be 0x274425a49dd8ea6) (w 0x2e0e3d187809703 0x187439acb570e69 0x2d5e033847307e2 0x1e063c087a316f5)) (q (w 0x162a5bdcb550991 0x23c25c2c575073a 0x1c243ac4b87893a 0x1d6602485ae8e13) (w 0x134a344c6890005 0x19c1f84b898a76 0x22fc088884e9717 0x2e3e05281c0971b)))) (q (q (q (w 0xdb24b2c35d12c9 0x17ac338436d86e6 0x137c1d18b7486e7 0x15d42ce4b75893a) (w 0x2e4e29d84d49723 0x2e5616882cf0fe5 0x1872392c7270e49 0x15d42d04b9788e6)) (q (w 0x131a5cdc3bb1733 0x2e762968957147e 0x2e6a5cfc6410c96 0x192c32d4b9b8c8a) (w 0x2d1e24e8b469743 0x1e2a5d1c4df1241 0x11cc3eb478b8f6a 0x2a5e1da8a96974b))) (q (q (w 0x130a5a0c49d1681 0x2b541c44ba78776 0x1a4c32f43898bb2 0x1c9c36546938eaa) (w 0x1d5650b891c8d97 0x207c0e383430711 0x2ea63258664942f 0x255a5d5c3d11355)) (q (w 0xd2c33949578c96 0x2ebe31a8309175b 0x276e4ab835d13b5 0x2cac4c2c9850ce5) (w 0xdbc3394b2b8bfa 0x13459a4bb184f6 0x18362ea860c966b 0x18221eec39b07b9)))))) (q (q (q (q (q (w 0xe6c1eb46098baa 0xf6e1cd83da87af 0xeba1ecc39b07b1 0xe641d943af8732) (w 0xec61cc83b08767 0x90a11fc209047d 0x82412042438412 0x182e2ea860a8483)) (q (w 0x8822f4c5d30bd1 0x81c10f4221840e 0x87e1048974840f 0x2d424bac5d513f1) (w 0x80c11b49f98baa 0x8e61018238846f 0xf12178c20505e1 0xe4c1e343c58726))) (q (q (w 0x86e100821a878f 0x17e22fdc5cd0bf5 0x4cc4d145f98b9a 0x46e43f811a9347) (w 0x2cc252dc4dd14b5 0x16dc5cd4b3183ea 0x245e322891696a3 0x24625cdc63f128d)) (q (w 0x190c4d249198c8a 0x288e3218a22934b 0x255a587c111161d 0x190c4a849578c82) (w 0x27f61cc89fc92a3 0x27da1bec4dd06f9 0x13744ec49f781d6 0x2d1e2708b4693b3)))) (q (q (q (w 0x2d5a524c6431491 0x19044ed42d385a6 0x2d4e2e68b5293b7 0xa5abc629175d) (w 0x19f400146858d0a 0xe34180028cfb 0x9a2020c6970081 0x1bac13446838dd2)) (q (w 0x9a637782688d2f 0xbc2146c6f50519 0x1c5419342f18df6 0x1ba639d8404864f) (w 0x1012375c73d0809 0x1d0c20246ef8e82 0x13e63b284f8880b 0x18f237ac7ab0c79))) (q (q (w 0x1ec431e46fb8f5a 0x18f63d7863c8e2b 0xc9a020c7cb0081 0x1efc27c43278f96) (w 0x1bd63df86f489f3 0x1bea354c7a30d51 0x1ddc35c46fb8f6a 0x1b263bb86c88d73)) (q (w 0xa32363c7270d8d 0x1edc341428d8e4e 0x1ba63db86e88d07 0x1a5a33ec7b90cf9) (w 0x1ee437546978f72 0x1a7e3d9869e8dd7 0x1b5a368c7b30da1 0x1ecc39546d78f66))))) (q (q (q (q (w 0xe3cb80028e4f 0x1a82134c79704d1 0x1dac36046a18ed6 0x1cae3b5872c8d83) (w 0x1da2396c76b0e91 0x1dac342473b8ed6 0x1bbe3b586ee8d0b 0x1a8a36dc7190db5)) (q (w 0x1c6435346a38e32 0x103e20780168d4f 0x5a1ccc399002d 0xe3c00b471991ae) (w 0xe6e1cd8016871f 0x5a204c409002d 0x221c00b4415882a 0x1d0646280168e7b))) (q (q (w 0x5a3a1c8df002d 0x232400b474991b6 0x1da645880168ecb 0x5a3b5c8d1002d) (w 0x233400b4777900e 0x1e8e44e80168f2f 0x5a3d5c7e7002d 0x5420c4017904a)) (q (w 0x1eb64318418802b 0x1062005c00b0831 0x21dc3d640118022 0x1c6643a87188833) (w 0x1cf21c7c861071d 0x219c3a0473d90aa 0x1d0e43f87428e83 0x1d923a4c87b0e91)))) (q (q (q (w 0x21743b4476590d6 0x1dae439876a8ed3 0x1e5a3bbc7fd0eed 0x21643d1479790de) (w 0x1eae3ee87aa8f47 0x29a200bc81b002d 0x171c16947ad83a6 0x1ebe1098a1285a7)) (q (w 0x1ec610989bb05ed 0x1c1a3d9c0731755 0x1ec23dac2eb05d2 0x16223d8c9c9124e) (w 0x283c17b47b7924e 0x1f1c3e086950efe 0x84c2e185d90cb2 0xd5408883088f73))) (q (q (w 0x1f2e38983088f7f 0x14fc00847dd8faa 0x17645cb47e78a6a 0x1084362480785aa) (w 0x16242c585cb0506 0x227c1dd88a49037 0x14ac29286ee904b 0x22ac2f688a490c7)) (q (w 0xd741aa88c090cf 0xcf41a1881e90eb 0xeac04886c290ef 0xb9c508895a8123) (w 0x1622443c3550d87 0xbdc31887031706 0x176410985c30f72 0x1ee63dc8635113b))))))) (q (q (q (q (q (q (w 0x135a458c4ef150d 0x24f432f48c581ee 0x233656a838c9193 0x195a468c2d10bb2) (w 0x249c49e85890c62 0x128424f8a4c91af 0x237e07084b691b7 0x5644ddcaf5096d)) (q (w 0x263c4f582f8941f 0x2b2c54c49eb9392 0x8a411787069427 0x29a607d867e949b) (w 0x10124f3c51313cd 0x2e42543c46308d6 0x14542af4a99845a 0x2e5e17687069597))) (q (q (w 0x185a5d5c2d10719 0x35a5d7c5cb0b9a 0xc3564bb3825a 0x2a1c2b24bb5822e) (w 0x279c4c0855e976f 0xbbc18449e78a26 0x54a5ddc0fb1773 0x12c25dec0db01f2)) (q (w 0x1db44c78961124a 0xc22492c55f0ede 0x24d4258863b0c5a 0x54c35986b1131e) (w 0x10c40504bbf8202 0x10c611685a08143 0xfc25e0c3c9125d 0x25c0634bc38e6a)))) (q (q (q (w 0x1a41d183f0978b 0x2c0088742978f 0x17b42cd4bc99226 0x15925e6c5751797) (w 0x3fc0ab4bcf88d6 0x4145344bd180b2 0x2f4e034815694d3 0xc225eac1370e85)) (q (w 0x4cc26c4bd78202 0x2f66365819e89b3 0x1c4c4a7c961129d 0x161a5edc7790eda) (w 0x2f761c883970bb2 0x235a5efc64b1631 0x174432b4be18bb2 0x2f962a684d297c7))) (q (q (w 0x19925f3c64f0cb5 0x12b25f4c29f0542 0x1bda5f5c3950722 0x1ba43a246838d06) (w 0x173c2c446f788ee 0xa7c14e83048e8b 0x2fbe14f830697db 0x197a5f1c5cb17c5)) (q (w 0xea43454bf18502 0xcd45f34bf38bc6 0x1074568865697cf 0xf42d04bf58bc6) (w 0xa8414e8b9097ef 0x17c072815897f3 0x12dc1d488da97f7 0x1ac25fecbeb0962))))) (q (q (q (q (w 0xec5fb40418082 0x2ffe2a7867297ef 0x16ba37cc67f0df1 0x23b44858c01879a) (w 0x30162fe86249807 0x198a603c5750b0d 0x16a2604c5d10b9a 0x30362fe8c0b879a)) (q (w 0x1d12607c49507f5 0xd441c347458b96 0x304e56886589823 0x305619a834f070d) (w 0x12c260bc02504a5 0x2fc2068c0db01a2 0x17c12b4bf18506 0x1ae40a9405f842a))) (q (q (w 0x56457d82569833 0x307609a83149837 0x107e20e841f0d15 0xe6a60fc3590715) (w 0x1e642fc4c21802a 0x246e48d81569847 0x3042612c34b0ce1 0xb243784c11866a)) (q (w 0x443b24c278586 0x30a647a80150016 0x199c334863f0bf1 0xda638b83689857) (w 0x1c5e1c58a3304a9 0x30b61e7813709ad 0x1e541a886531855 0x12b2329c6eb0d8a)))) (q (q (q (w 0x1c7c1c34c2b893e 0x2c2c0ac4c2f8d6a 0x19ac31486689617 0x19a2335c9610cd3) (w 0x2fea618c38b1352 0x24d44a74c338d76 0x30d63238a98929f 0xfc23c3c78704a9)) (q (w 0xfba61bc6b70e6e 0x25843334c39874e 0x30f650285869877 0x16e454c84430b41) (w 0x2a6611686470aea 0x30261fc7890b41 0xffa0d4c0c70352 0x291c49d4c41879a))) (q (q (w 0x28ae5158ba09887 0x4e2622c5fd0cdd 0x19fa623c4d100a6 0x2f465e88bbd17f6) (w 0x1484624c64b14a5 0x313638987909897 0x29fa627c3770ce5 0x2a541c34a7f8686)) (q (w 0x147428986ee952b 0x55c49b830498a3 0x1474289873e926f 0x26ce4d986dc8a27) (w 0x2f22519ca330705 0x19925e4c913002a 0x19ac3b64c538c86 0x24d44b08af28cd7)))))) (q (q (q (q (q (w 0xed44624af38c86 0x26664cc855e918b 0x315646e854f107d 0x191c11687870b41) (w 0x55a3c3c5b90aea 0x159257dc25515f6 0x17643454c5788da 0xf241e78c2098b3)) (q (w 0x316e32384309843 0x243c00a80110e91 0x1c6c49a830898bb 0x253e321894e98bf) (w 0x2b6630e8ad90ac1 0x10025edc64317b5 0x318e2448c61875a 0x2332632c64d0cad))) (q (q (w 0x13422f0c3410bc2 0xffa633c3c90a9a 0xecc1fe4c6980e2 0xd5c4a74c6b938e) (w 0x16a415c823e929f 0x1ad45774c6d8b5e 0x318e03d8c6295df 0x31be038849507fd)) (q (w 0x31c61ff802907ed 0xc12639c3b307ed 0x8b438b4c75926a 0x157c4c884b098ef) (w 0x31e64b086649323 0x135263dc2bd0c11 0xd544d64c47988e 0xeb424483f898fb)))) (q (q (q (w 0x280c1c54c7f80f6 0x31341824a038c96 0x91c30b4c818b42 0x320e3d085891722) (w 0x32162af89810cc5 0x19c2643c64b0cc5 0xb7c16d827b06de 0x322e3008a909913)) (q (w 0x323616d80a50185 0x323e30183770ce1 0xffa644cc890c49 0x11042b14c91876a) (w 0x12c2649c45f07d2 0x15fc2564c9581c2 0xf961f281568aff 0x161a64bcbf90715))) (q (q (w 0xc221d0c3a10bc6 0x134264cc10106aa 0xfc1e24c9b876a 0x32764ef84ac878b) (w 0x263c2f183a91245 0x1a0c16b4c9f927a 0xd4c11983068d07 0x8d41854ca18c8e)) (q (w 0x1bb43428a691947 0x10ec2cd4ca58de2 0x1e542fd443f887e 0x329e165838c8bf7) (w 0xc12654c54509a1 0x12da655c10106aa 0x3292656c3ab01ca 0x4fc2d54ca58c8e))))) (q (q (q (q (w 0x196209fc6610b52 0x133c1ec4caf867a 0x60a658c05308a2 0x1d3c3ad4cb381aa) (w 0x143420585088e9f 0x143623d85708a13 0x192c4b84cb58a82 0xaec0544cb78bda)) (q (w 0x14dc054c1bd0376 0x1bd43e64cb98822 0x17b432589b69977 0x182433849b78c7e) (w 0x32fe22883dc997b 0x17b42ec864b13e9 0x46408f873c93eb 0x1d7c3d086149983))) (q (q (w 0x11cc5e188069987 0x18c431b8b6288e7 0x2f0e4ef84b496c7 0x19742c386330f06) (w 0x1f4c3324b6396c6 0x15f432e4cc58efa 0x332602483da998f 0x1d62665c123133d)) (q (w 0x3ac40e4759808e 0x176461e865e999b 0x25fc2634ccf867a 0x29443e6497f8abe) (w 0xd1c48e8cd18c96 0x335623a861c99a7 0x2b6a66bc6a70125 0xf6a66cc2d508ea)))) (q (q (q (w 0x135c66dc4d508a2 0x17bc1dc859a99bb 0x33862f6866899bf 0x19ca2bdc57b0cbd) (w 0x2d5448b4ce38a1e 0x3c4079873c96ab 0x16a40a685aa99cb 0x1d3e3a7891699cf)) (q (w 0x157a674c6411239 0xe8c46f4ceb89d6 0x299e533855e91bf 0x1cfa549c63f1525) (w 0x1682676c21b0da2 0xf341fb49899312 0x33c63208b4099df 0x1eea679c167030d))) (q (q (w 0x12443134c7998f2 0x26564ca866499eb 0x248267bcb670965 0x24c42644cf98a1e) (w 0x237e27688de99f7 0x13a467ec3a3096d 0x15d42da858899ff 0x6b40d881949a03)) (q (w 0x1444251897e835b 0xd045f8838c9a07 0x2eec1198b9697e3 0x15c25cbc3050612) (w 0x13cc2584d058922 0x80c102830689e7 0x342608484c89a0f 0xc141f7824b0715))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c39287131546 0x221453a85c50f0a 0xe5c1c883930636 0x13a4461835503a6) (w 0x19bc46e424b9186 0x67c2d285210bd6 0x22143c686c9045a 0xc2418d870f0e22)) (q (w 0x6740e983550272 0x191c07b83970726 0xb9c17c4d0b915e 0x1c1435781869a1b) (w 0xcec06f81d71a1a 0x5cc0918823100a 0x3540b38d0b107e 0x13441e688cf09aa))) (q (q (w 0x342e45782e709fe 0x342c687c56d1195 0x344627f84fd1a17 0x1c1435c84ed02a5) (w 0x75c68888c305f2 0x5cc411833b01be 0xb9c40281390346 0x13fc26a80f7115e)) (q (w 0x344e19e87b89a23 0x56c07b824b1a1d 0x342c26a8123107e 0x13fc26a8d1102b6) (w 0x135406a88af09fa 0x54a125c89b09fe 0x28ac46e49bb9376 0x71c1aa83430ce6)))) (q (q (q (w 0x13fc0c2817b065a 0xd9c0cf417b907e 0x24ec29087d50d96 0x343e173889a9a17) (w 0x12ca688c1e302a5 0x7142b64d1581ce 0x27ce27f89f29a2f 0x20fc1aa89391135)) (q (w 0x29e4070882302e6 0x424324839309c2 0x29e627f84fd1a2e 0x345e3ad898f17d5) (w 0x29e446584e51a12 0x231c32483950726 0xd0c075818694f3 0x20fc0b9882303ba))) (q (q (w 0x1b1c49884c90222 0x13745f587570e9a 0x59c1ca83931136 0x22bc12588c70c92) (w 0xe1455386649a33 0x1ea438e87cd0f76 0xe54173833d0dea 0x2a9e1ab864b072e)) (q (w 0x208c41f80eb110d 0x13f427f89ff02f2 0x5ec0f8856c82f3 0x5ee27f84fd1046) (w 0x5ec4ffc1f70ad9 0x232c44d833d02f2 0x22bc53c88051a32 0x92c46384fd09fe))))) (q (q (q (q (w 0xe4c2708d0882f3 0xbe20bdc649072a 0x180c33a424b93a2 0x346606a813894f3) (w 0x15ba68dc4910ad1 0x2f643b14d1d892e 0xcf43d48a7297b3 0x29ce1cb839505ce)) (q (w 0xe541c98bd90999 0x54005838e97b3 0xbe2690c47f1a3f 0x5bc4114d2381d6) (w 0xe5c1c984309a4b 0x34862458d208863 0xff2693c5430ce9 0x31c46394d29879a))) (q (q (w 0x34ae3e5876298e7 0xe1a692cd25107d 0x3ac19d84b512f6 0x29924bdc391072a) (w 0x1e12696c3970722 0x12042b845a78b4e 0x34c634a87849a5f 0x135a699c3c909ad)) (q (w 0x282a69ac4d508a2 0x7746924d3783de 0xb9c5eb4d2583a6 0x3ac5c082f897af) (w 0x226a5c0c391072a 0x232c1ab8d2512f6 0x5fc0ce899f18aa 0x25ee06a84d51046)))) (q (q (q (w 0x34e632385bf0861 0x1ea269dc54b09a9 0x2fac3a68d0f9a1e 0x190c1cb839509d2) (w 0x34ee69d88dd0c96 0x34ce69d8d331185 0x342c59881d10fc9 0x4e446e84590896)) (q (w 0x2f04268883f02fa 0x59c45783c918ce 0x3541c780f702f2 0x6c449d883e9663) (w 0x6c649784d111ba 0xe54321864b1a1d 0x6bc33a4c67872e 0x19da33ac0d5188e))) (q (q (w 0x19d44df8183065a 0x237233ac0d502f2 0x32c4229867518ce 0x2fac3a689610362) (w 0x34cc59888c309d2 0xe1a0d8c8cb115e 0x6c4463467598be 0x2cc6633874c8363)) (q (w 0x60413782751761 0x1f92623c8d510c2 0x11bc23a88c318c6 0x2354430898498bf) (w 0x22142438a00930b 0x28062db85b91186 0x22142f582dd0851 0xe5c1c984310b36)))))) (q (q (q (q (q (w 0x233c2f38a010c8e 0x78c2b24a01988a 0x261450088d918be 0x26140b88c46930b) (w 0x48c1c788050016 0x2cc446e84d501aa 0x1d344f188c711aa 0x232c5f5898f0ede)) (q (w 0x2616196867282e3 0x23744c28cb309a9 0x231c0b8883f1276 0x232c5f5874d12c2) (w 0x28060e9855e82e3 0x20fa623c1cd0abd 0x2fac4c7876f1402 0x315262fc50f1196))) (q (q (w 0x5c462f819d1662 0x25ea0b8c8c717d6 0x1fc1c7816f02ee 0x2cc425a80d902ca) (w 0xe441ca81a718aa 0x13544638123033a 0xe2a0bbc8c70246 0x8b457041a7859e)) (q (w 0x191c18d88851136 0x2cc627b88cf12f7 0x317e41f87570e26 0x67a633c3cd138d) (w 0xcb41aa81d319c6 0x237462f80f71966 0x1d3436589611276 0x24ee41f81670eae)))) (q (q (q (w 0x1824685867711b9 0x1f9424384cf03a2 0x3dc6318401138e 0x2c03f8c67075a) (w 0x32cc1c78275065a 0x20fc0b388d501aa 0x1c6c49a8b3083a3 0x226c1aa833d070e)) (q (w 0x18264578165038a 0xd5419e812515c1 0x191c116889b024b 0x221469284f7119e) (w 0x182403f8087071e 0x24ec25a80d903a2 0x20144618177107e 0x6c40b884eb09d2))) (q (q (w 0x22bc1c88395118e 0x2e020b8c8cb02f2 0x226c1738177868e 0xc6c44241b19046) (w 0x84c2dc858a83a3 0x233c18d889b110a 0x18261cb8391188a 0x24ee5ee85c303a1)) (q (w 0x1d4c5c1860911b2 0x29ec287817b100a 0x1d344988a5b11ba 0x5c41c984dd17d6) (w 0x34820b8c8af1196 0x26140bf4a5b91aa 0x296c2b889ef03ee 0x2cc632589a482ff))))) (q (q (q (q (w 0x2e06325864314e5 0x22744424c5f9136 0x236418d82e7067a 0x317c46e817f1136) (w 0x256c3248a3482ff 0x20fc46383550222 0xe541c985430a76 0x32ec5984cb38a1e)) (q (w 0x23743218d0b8c96 0xe5c1ca850f1966 0x5fc0b84cb385ce 0x2c620bcc8af02f2) (w 0x32cc44d417f867a 0x5c445781791a1f 0x348617386f482f3 0x34961b3852d17b1))) (q (q (w 0x2f5a699c92717b9 0xb9c31e4bd786ce 0x192c3218397072a 0x34ee3be889b0c7b) (w 0x4e262fcc5f115d 0x14ec06a8673035e 0x138425741af9726 0x39c0d788c702f6)) (q (w 0x20144578391072a 0x5c462f88dd02f2 0x5e64f2843082e3 0xe4c4f18b790b35) (w 0x5c444d41af872e 0x10c60f9857082e3 0x12be268805309a9 0x1c424f2c4ed1009)))) (q (q (q (w 0x1b261aa819f0d92 0x226c2dc81791a59 0x4043648c9882f3 0x1b246858c548d93) (w 0xb9c65988cb03c6 0x226c2878397072a 0x1b2418d88048d93 0x12bc0b38179110a)) (q (w 0x195632a858682f3 0x5e60b88179115d 0xf54364c05109ad 0xf561ea8b798b5e) (w 0x5c40bc8c55919e 0x317e699873282f3 0x22bc0bc864718a9 0x1814337417982e2))) (q (q (w 0x7b42b685050022 0x261400688d50302 0x19cc0d2856c8303 0xde20c0c18109fa) (w 0x60433786730c0e 0x2f620c0c171130a 0x44432481c506aa 0xd540e7819e8c0f)) (q (w 0x181c2b9848d0fca 0x44426687630d96 0x1f9c41f817d0a0a 0xe4c28784ff0a86) (w 0x340b3839511aa 0x5c445781810c92 0x2faa0c0c179118e 0x226c19e84dd0d26))))))) (q (q (q (q (q (q (w 0x31144c2c8d90bb2 0x6044658179118e 0x137468b8a7a97b3 0x2f642878c558726) (w 0x231c45781811196 0x146462a418182f2 0xf443ac8c6a97b3 0x7b42b64d0b800a)) (q (w 0x137c64e863c9a2f 0x237468588c31136 0x22bc1c883950302 0x6060bc88c702e2) (w 0x18f61c883951a29 0x1e061ca878114e9 0xe4c2e08c5f07d1 0x18f444d4c9d8722))) (q (q (w 0x345628785688c7b 0x13fc225848b0021 0x2012696c56d0ae6 0x278c0bd8d3903a2) (w 0x137c5f5874d1262 0x34ce032815683a3 0x155c13a832d1979 0x34b427f844b0306)) (q (w 0x60e006856d0ae6 0x20fc0b3850f0c0d 0x231c0e888ce84eb 0x19bc63d867283a3) (w 0xcb469288dc865b 0x9d42b4847b0922 0x59c46a8183038a 0x74446188cb0c92)))) (q (q (q (w 0x60e463883f0222 0x1f9c2668d3b11b9 0x4423d85710a1e 0x13f40be85050322) (w 0xe5446a83930306 0x230c4658649001a 0x231c41f811103a2 0x1924539889a82fb)) (q (w 0x22bc0bc88c70c96 0x15c4248832c8307 0x150c5a481a5196a 0x230c0be818311ba) (w 0x5e40b888cb03a2 0x20120b8c181115e 0x24c45c1817b0c12 0x13745f5874d0ea6))) (q (q (w 0x34220becc550a1e 0xe541c984e51a76 0x8b452441838c92 0x226c442835705ce) (w 0x192c0c188050636 0x5f44c241838a32 0x5e4463818311ba 0x5c40c088cf115e)) (q (w 0x5e628c8b3082e3 0x15aa0c0c64b1525 0x72c1c34183890a 0x296a0d2c3550323) (w 0x14ec2b441d18022 0x13fe0088d1e84eb 0x74623f88d503a1 0x12ca27fc8d509fd))))) (q (q (q (q (w 0x14e427f424b8496 0x14d4280456b8a66 0x113c05b80a88c0f 0x2de0dd81650086) (w 0xffa0bbc1771045 0x14140d8444f810e 0x190c55341b18ad2 0x22bc68781b08c13)) (q (w 0x1f9e1a08aa08363 0x6ba411c3570611 0x16d45e688dd1966 0x6be4f183930c8e) (w 0x181c4c2c50302ed 0x181e09f860509fe 0x2374321864b0f51 0xb9c0d788cf0c0e))) (q (q (w 0x22bc1cb83951136 0x23720d7c1b102e2 0x226c17386070c12 0x2f72303c171115e) (w 0x6c430388cf0b6a 0x10c20d7c1af0ef6 0xd9c41f44318a86 0x15a428785370cda)) (q (w 0x192c37d87cf130a 0x17f427f88dd0c86 0x2a4417385eb0bfe 0xe5c1ca88d51136) (w 0x44451a895a8c0f 0x182646e883f06ce 0xe541c985350a6e 0x14fc304466d8a1e)))) (q (q (q (w 0xe4c33684ff0a82 0x15ac463850f072a 0xbe2304c6471136 0x1d5c34a88d5867a) (w 0xe5440280e7096a 0x22bc44d82e70722 0x28d40fb8176946b 0x15c4457889b05ce)) (q (w 0x236430388cf0c12 0x5de45781b1035e 0x6be0338c5f07d9 0x236446187e50b8e) (w 0x13fc0e8847b0902 0x6c622e83910726 0x140444d82e71309 0x5c445781b10c0f))) (q (q (w 0x19b444d41b182ee 0x231c27f86098c92 0x22bc0d8856b0896 0x182446341b182ee) (w 0x5c4303456b8ad6 0x32720b8c8af0ad6 0x230c2b5c31b13ca 0x13fc0e8847b11b2)) (q (w 0x22140bb845d02e2 0x290c38f41718362 0xe4c0d741b187da 0x15ac46c41af8722) (w 0x22142e381ae83a3 0x1214461845d03a2 0x12343f2848b11b2 0x2af20b8c17702e2)))))) (q (q (q (q (q (w 0x5c4465817789d6 0x20145c1893a835f 0x197a0d7c89b035e 0x6bc3e181d1867a) (w 0x23720d7c5d91136 0xcf417b44ff97b2 0xf345bc8c6c8ad7 0x18264c186688c0f)) (q (w 0x16e44bd87b10e15 0xc6c4df8885107e 0x5dc402466d8722 0x237460688cf0cda) (w 0x5c4465833d1702 0x6bc46c88af1136 0x14641ab89508cdb 0x232c0be88ae8fcb))) (q (q (w 0x231c0d788d902e2 0x232c45784ff0cda 0x5f633688c702e2 0x226c44284e90f01) (w 0x232c1cb83910636 0x6be0be88c302e2 0x13fe247809b018d 0x1d5c34a8a771135)) (q (w 0x6bc40284ef0c7a 0x232c457817d1186 0x217c341417182e2 0x7741c3417d91a6) (w 0x18f628d855e835f 0x1002336c1d3070d 0x102c2aa46838922 0x20fe16083848f03)))) (q (q (q (w 0xe5e1cb83931795 0x5c20bac17501ad 0xdd418a485f8632 0x233e19e8386915f) (w 0xfdc638842f0765 0x24ee073894491a7 0x25ee203847f1915 0xc2c1a680cb0e0d)) (q (w 0xf724c1c3071942 0xfdc20084530092 0xeec12483ee930b 0x17f42d849e596a2) (w 0xd841b286c48b63 0x296e3258942946b 0x166c2d082a5046d 0x2a4e3258c8494e7))) (q (q (w 0x1f6a550c5bb19bd 0x28ea3edc1e503a6 0x3b43444a3b83c6 0x543bb4aa781ba) (w 0x2de6409800b0022 0x2e0623d84850021 0x42432489550611 0x9ea5e5c931126a)) (q (w 0x2c62e4bd98652 0x1ed417c4bdd921e 0x270e08f89c28f6b 0x197a5f5c3470cb5) (w 0x27241a282f7050e 0x10ec1e34287927a 0x804102856a981b 0x1c443be8ba28403))))) (q (q (q (q (w 0x15ae324895b0222 0x17f443c846f0ab9 0x19c4287891710e2 0x12743ae887d0ce6) (w 0x341c1a5820309ba 0x2a0c10049178c92 0x17e2541c857067a 0x30bc0a947958f2a)) (q (w 0x2d365a685a0985f 0x162a62ac64d0f51 0x7ec0624c5d8746 0x1edc36f4c5f892e) (w 0x192c28c86628f6f 0x7560ea815898f7 0x2cda31ec1cd0c79 0x2272645c6950f8e))) (q (q (w 0x81418d8853067a 0x11744c2420590ae 0x21942fe850f0aba 0x245c3388673073a) (w 0x24c44ef8775095a 0x80443e86fd0e0a 0x80c683834b0eba 0x21e424e88570972)) (q (w 0x4fa102c4dd040a 0xd2c5a448658bfa 0x1d74530883510fa 0x80c102886d15c2) (w 0x80442b420590ae 0x816102870b1392 0x816102831910b5 0x227638289df0961)))) (q (q (q (w 0x138442b80e71612 0x81624e82050ff6 0xe741da845d07ed 0x2c263ba878e922f) (w 0x15ca64ec6950f21 0x1b8c43c4cb38896 0xc5c429813f0bfa 0x190442d887110fa)) (q (w 0x80c10286490c8a 0xc643fd420590ae 0x21b41aa8ceb10b6 0x143c2a7853b106a) (w 0x21a4541834b0ce6 0x8043828775040a 0xc1442d46e390ae 0x19cc07b83110696))) (q (q (w 0x21a4101853b1726 0x26fc41a4203840a 0x1b8c0f181d30ff6 0x1bf449a820310da) (w 0x81443488570402 0x8163e38ba08407 0xcf410086e38d2a 0x806101887d10ae)) (q (w 0x742101c3b507f9 0x192c55b47fb8bb2 0x214e08e84f6906b 0x15c242bc49716d5) (w 0x201242dc1fb092e 0x5ee0bd880590be 0x2f321cbc63f072d 0x19243df485f8b6a)))))))) (q (q (q (q (q (q (q (w 0x201e2e088068f7f 0x3422434c00d19b9 0x104c4bd486d8c92 0x21c62e28bc68827) (w 0x29fa43cc35715e5 0x3a4048487d83ba 0x3a616685e08123 0x232239c5c108e5)) (q (w 0x30d2045c08b000a 0x18fc42f408d8b72 0x217e3208c7a8bc3 0x135a438c4ed10e1) (w 0x15d4532497b81a6 0x2d0c525880894cb 0x181429f866e9497 0x32c5fb870694ff))) (q (q (w 0xbec17b829f0642 0x1a54530830b04a2 0x191c17387130dce 0xbda14fc201045a) (w 0x1a5414f82510502 0xa0611682e70dce 0x2fe415489b304a1 0x23411686470b72)) (q (w 0x2fdc0658684853f 0xbec2c5830b004e 0x1b744e48927126a 0xc040b882e70dbe) (w 0x16e410986470aea 0xbea383c201045a 0xb9c34a8281003a 0x1c52140c30102e2)))) (q (q (q (w 0x84342864d0942 0xa043c2858b1036 0x1c1c1298251006e 0x2a6418081710de2) (w 0x191c11685b90b42 0x84c173829f0aea 0xa7e100808d0b9a 0x108432788db0e29)) (q (w 0x1624141829f0402 0x5c414087850b16 0x2342e68a990602 0x1684129803704a2) (w 0x15d4323822d0b72 0x1e642ec85f88e0f 0xc841b282890de6 0x195c32d83b70776))) (q (q (w 0x130c67486631812 0x277c49889610f8a 0x190c1d184ad0e9a 0xc86100849d09be) (w 0x137c1d18aa50959 0x274417f4365893a 0x2e0c4f2858a9037 0x1d343a989e30e6e)) (q (w 0x15d426f849d155e 0x129407e84c89367 0x19141dd84e713cb 0xbec698858a9507) (w 0x2a661ba867285f7 0x252e0a9894b1241 0x2a9631a863b144d 0x80416b817d0df1))))) (q (q (q (q (w 0x11bc2ec857a82fb 0x1be61dd859a85af 0x4240aa4af38aea 0x2f1e01a82369687) (w 0x36006800501e9 0x3d637587670a5d 0x1322297c8dd1222 0xc2a3b3c6450776)) (q (w 0x12b246ec10b05de 0x264e49e898f1326 0x80433c86ab01dd 0x1aae659856c81df) (w 0x424085811301dd 0x122c282856e979b 0x30d61a0865a97f3 0x2f6263dc1df194d))) (q (q (w 0x6540cb82bb052e 0x4524d8c1bd1362 0x45618483070076 0x2f66022804909a5) (w 0x14f4653c12d09a9 0x32f61e68b009967 0x337e32885230cc5 0x1b12674c72f078d)) (q (w 0x341e10085230a52 0x34263e387250709 0x55a495c2e91255 0x1d42687c1030396) (w 0x8045a947518402 0x29361008a4c96a7 0xa33cc2010cf1 0x80433e40038402)))) (q (q (q (w 0x236e10088da8cfb 0x19fa344c2010d11 0x804342467f8402 0x1bc610086f08d0b) (w 0x1bb2379c2010de5 0x80434b46ed8402 0x9a610082688d2f 0x2ed25fec20117f9)) (q (w 0x8043294bb58402 0x1b1610086c48ca7 0x2f42613c201184d 0x8045344bd18402) (w 0x32961008ca494d3 0x260a5cbc201172d 0x80451a49838402 0x1ed610087b4946b))) (q (q (w 0x642100c201154d 0x4d44cf419186ba 0x2bc63178af0954f 0x347e34286d90471) (w 0x1682692c6850de1 0xea42564d2d877e 0x14841ae891c9a73 0x34f60738a849a77)) (q (w 0x17ac18b8ce71171 0x34ec321863f0cd2 0x22e269fc35d0a42 0x84c4474d41862e) (w 0x18fc69f8aff19ce 0x19a457885eb1a76 0x34ee0e9852106ba 0x34ea69fc93d1741)))))) (q (q (q (q (q (w 0x8042024d3b99a2 0x19e633c869a9a87 0x1b5c11b469b80da 0x14444c842378dda) (w 0x2c00887969a8b 0x10126a3c8ff002a 0xd346134d498d12 0xfa26a5c387071a)) (q (w 0x157a6a6c45f076e 0x4bc26a4d4f83ba 0x20545d288089aa3 0x354e2768888974b) (w 0x35565188635149d 0x592573cae70b0d 0x24825ecc12717b2 0xbe44564d5789c2))) (q (q (w 0x356632d86350c96 0x252e0e581031295 0x1cfa6adc0cb01dd 0x2c8a6aec5170a22) (w 0x2c8e49e89c901d6 0x35226afc33b1a45 0x4241844d61873e 0x12ca6b1c2e70c92)) (q (w 0x84c12b4d658746 0x1cfc39383c69acf 0x192c28c83208e4f 0x35a61168a608643) (w 0x35ae11681010609 0x2d4a4a3c64b128d 0x149e332891d0a4e 0x12b20e4c1c902ad)))) (q (q (q (w 0xa2414f4d6d931e 0xb9c6b482f706c2 0x278c49a89c90c7e 0x1b7c49385890dba) (w 0xd862dc85750426 0x9422d3c5a70b11 0xeec1f44d6f86c2 0x33a63448ce89ae3)) (q (w 0x35ce185863b10d9 0x187a6bac10b098d 0x339c47f8d77892e 0x2f326bcc5d30baa) (w 0x21326bdc4ad004e 0xe6a6bec38b03a6 0x7d40b280f301e2 0xb946bc82e29aff))) (q (q (w 0x16aa6bcc27704e2 0x9666bc85d504b2 0x2134489854f0ced 0x17541a5835506ae) (w 0x7140da81969af3 0x28042af80d9109a 0x105c20685071426 0x353c417833d0ab2)) (q (w 0xe1439187750a1e 0x22a41a4834b067a 0x175413886710cde 0x22a20dac2c104f2) (w 0xc5c1bc4349957a 0x1036338866f0a86 0x9dc2ea81b511fe 0x175420641b584f2))))) (q (q (q (q (w 0xc22206c27904ee 0x1c6c5428935028a 0xcf447a838d1af2 0x22a427281e305ce) (w 0xc6c18b8813117a 0x6d420688ff0582 0x105e18b88bc836b 0x96448381b50c8e)) (q (w 0x20be4cd8384836b 0x1c72426c5b513e9 0xcf41ab83851a7e 0xd2418d88129337) (w 0x18fc160884c93eb 0x6d44898259120e 0xc240a288d49a9f 0x964483863f05ce))) (q (q (w 0x35e627588fe91ab 0x24d44e488d5082d 0x77c1c5871b0e3a 0xb843f8831b1026) (w 0x27d41608d4f121e 0x1fc645481b51226 0x244c3f88357082d 0x84c6b741b5836a)) (q (w 0xb0445485b9045a 0x105e4498259120e 0x29323f8c08307fd 0x204a46ac2e905d6) (w 0x105c45e83190692 0x125c6bc4349836a 0xd2418c88130c3e 0x174c2ea8417117a)))) (q (q (q (w 0x9c40da82e505c6 0x19fc289434984ee 0x27d61a086c4882f 0x35f26a7c3a314c9) (w 0x35be160834b06ea 0x35de2e985d51aed 0x1aa5aac3bb16a9 0x44c5bd46798cf2)) (q (w 0x2d5447a4b7b8786 0xde411686470a9e 0x143c13c8277117a 0x24c412c89070b7e) (w 0x1db43928d6f13c6 0x143c338855d0ef2 0x117427485d50cde 0x23a42ea85d30c3e))) (q (q (w 0x35dc47f861f092a 0xb8c17283491226 0x175413881b51126 0xe2a0dac5d304ee) (w 0xdd45a4425983c6 0x137c24e8aae84e3 0x9e609a84da84ef 0xd2626b8cc902c9)) (q (w 0x11e023825b0481 0x1b1212dc0550d91 0x13742af44db8be2 0xe8c2df89b28d93) (w 0x1884689890e91d3 0x22a42e985d5036a 0x204a47ac3171126 0x241e454831b02ee))))))) (q (q (q (q (q (q (w 0x244c3e3864b0cb1 0x23fc496840d0d2a 0x224c18d89071026 0x22a419e85d90f72) (w 0x188448788f5117a 0x6d62e985d5036a 0xbca206c2a30d89 0x192c0bf45d3893a)) (q (w 0xd5c4a387cd127a 0x17642378cb68bab 0x278c3bf8c829027 0x15d43dd87c10f86) (w 0x22a628c855c9127 0x2c6430b837b1735 0x1e3449e879b0fa2 0x17b42ec878913c6))) (q (q (w 0x39c4f548bd8c96 0x26641c648f589da 0x17742ed86c491ff 0x25444aa87dc8bb7) (w 0x19041ab81091662 0x1f764dc8aae8bbb 0x84c17b49078cae 0x244e1ab8c76921f)) (q (w 0x2c624a8c63f0ba9 0x26a41c249999a12 0xf6a4d9c63f128e 0x3ec0a9404f809e) (w 0x31de17482f696ab 0x198a641c2ed060d 0x27aa664c51d0bea 0x33b26b7c0e70746)))) (q (q (q (w 0xe8c6154ced8bca 0x940658d249aef 0x35f63428c269af3 0x360610782c904ad) (w 0x360e10a83ab0b15 0x2ed26c2c2a50de5 0x1a41f84bb581a2 0x1bb4115867e9b0f)) (q (w 0x3f408386889b13 0xd0416683849b17 0x233e0f188ce9b1b 0x35ca6c7c2c70d89) (w 0x35ce0848037006a 0x1b526c8c03f0d11 0x1bc26c9c2390d2e 0x264a6cac35b06a2))) (q (q (w 0x1bc4e14d97893a 0x3666318859c9387 0x146c08889550f7d 0x3676089867e9b37) (w 0x16725bdc23516f5 0xbda6cfc2a30552 0x1a541c28a61048e 0x1ab26d0c7250e26)) (q (w 0x94a08ac1150006 0xa0610985750502 0x69a356c3a31319 0x884130498d83ca) (w 0x368e076867e8443 0xf1c01b803f04a9 0x111421e861a878f 0x369601b869a8c37))))) (q (q (q (q (w 0x13226d3c1130d11 0x36a66c586890786 0x70402682b70481 0x150c0f688af06ea) (w 0x130c2218c86809b 0x28c1ee42b78a52 0x3161fd80c508aa 0x94a1fdcc0d0985)) (q (w 0x193c32c48af807e 0x84c19d82fe9b57 0xbc634282f09b5b 0x36be19c821705fd) (w 0x36aa6d8c2471721 0xedc6a44db3866a 0x7460b4db5874a 0x17442e787a8982f))) (q (q (w 0x10ec22186149b6f 0x110e32884048877 0x31da328c1f71369 0xd643764c77866e) (w 0x1cb423c434f869e 0xe7c1de8db488f3 0x132408782008e5b 0x12741cf872d080a)) (q (w 0xdc457472d81ba 0xec0198252915f 0x1872457c8af0992 0x108654384050842) (w 0x36d61de805d07dd 0x1f5a2d1c22d0b45 0x42c5dc4db9859e 0x9ee0da827a9773)))) (q (q (q (w 0x2a424fec1b513f9 0x6d45954a91836a 0xdb60da836c9657 0x2a5d8c1b51761) (w 0x6d4008400b836a 0x560da80148023 0x3082644c1b51911 0x6d45c04c21836a)) (q (w 0x6d60da89b09703 0x26c632782ed0f51 0x18726ddc00b0f45 0xd4c3784dbd85a2) (w 0x1b141af80f49b7f 0x543b4435f946a 0x11ec5e44a358016 0x140c5bc4dc1890a))) (q (q (w 0x110421e83e89b87 0x371e4bc87669b8b 0x546ddc0111b75 0x2c00a873c9b93) (w 0x37361d48d5c9b97 0x29e26e7cc8f1761 0x15d42c44a7986ee 0xdde1bb827a9ba3)) (q (w 0x374e44c80e71005 0x37563fc80e71075 0xbda539cbf714e5 0x36442644dd78c6a) (w 0xd540888b0f1772 0x1bc26c8c0f5080a 0x20726ecc3310672 0x39c4514ddb8686)))))) (q (q (q (q (q (w 0x375c32d4ddd901a 0x377e1de84c89baf 0x364629585251b21 0x22aa6f0c5750b15) (w 0x20026f1c81501ce 0x379652f87f701d6 0x80e07b82030991 0x1f826efc1131bbd)) (q (w 0x271440e4de783f2 0x16362ec858c938b 0x98416c82dd04f5 0xdc41b5827a9bd3) (w 0xdc6229866e86d7 0x6d26f5c3dd08a2 0x193427c41b582de 0x26f616089bc89f3))) (q (q (w 0x37b619c821705ed 0x18862fe82dd0c41 0x28d26e5c0111b95 0x4640da4a358022) (w 0xe961d28d60836b 0x358606d80e50d11 0x6d26f7c5f30cc9 0x15046e441b58026)) (q (w 0x2b1413d45418a6e 0x2fa41c24df186d6 0x17ce2f986169be7 0x2d826fac43b19d1) (w 0x22aa5b0ca71068e 0x37e64528df790ca 0x289a5cfc103173d 0x11ca6fdc64b0686)))) (q (q (q (w 0x2c62239c3a300ca 0x1f745d0496d92da 0x1114661886c9bfb 0x3d607a8441087a) (w 0x24c45e58bf31b21 0x1c6c38e80e5126a 0x42424e81a5185e 0x15925f9c1cb06aa)) (q (w 0x4240f1886d07ca 0x146c0e9897e87cb 0x1b126ffc1111987 0x1f944904e018466) (w 0x371c55747e58a32 0x1d6c3b34dc7893a 0xe2616a83889c07 0x2ada3eec7dd0cb5))) (q (q (w 0x2dec3444ad195a2 0x38163248919080a 0x1002703c67f1ab9 0x31ac20384490766) (w 0x382e39287a69c13 0x2bcc1f485eb157d 0x2fa42f94abf8776 0x1d5c31c87ca97d3)) (q (w 0x383601f8ce88f97 0x1c4c498830510da 0x383e08487850ef6 0x235c708c70b0611) (w 0x39470785890c72 0x424324849d01b6 0x24c44f18e049c1f 0xf0c11a89889c27))))) (q (q (q (q (w 0x8cc2ce49899b52 0x4643d14e158be2 0x140c28280149c2f 0x2d9e5b384ac9c33) (w 0x2d9c4ef8631167d 0xe2a70dc5d9095a 0x77c16a861d1c16 0x382e22e84930fc2)) (q (w 0x2c4270ec49d1c35 0xed43f0886d03be 0x10041fb8057010a 0x17647058e1d073a) (w 0x2622588c109093a 0x31d24c4c6490aea 0x178c6834c758462 0x195c5f38c35054a))) (q (q (w 0x25843e283050cca 0x1d5c3a689df0e26 0x383a705c64b06ae 0x14ac3698e0f8436) (w 0x3942ec84e110c6 0xfc5cb8ce89c3b 0x24c46c6830510da 0x1f1c3dd87250e26)) (q (w 0x42407a840318ca 0x100e4a68ab681eb 0x2f2c3b187bb0e26 0x2e5e08484e11aae) (w 0x101470e89891ac1 0x2fcc292852b0682 0x138424e80db01ea 0x25e46ef40f58bb2)))) (q (q (q (w 0x162a4bcc49d155e 0x195a3e5c4ad0f96 0x2d9c4ef86310f8a 0x38762f183a9095a) (w 0x387e0aa80210965 0xf92577caef02ad 0x263c35d89310ede 0xe2a1f2c7570e9a)) (q (w 0x98c10d4e21858e 0x1b6418287cb0472 0x1a143898b830da6 0x2abc4bc87570ea6) (w 0x192424e83a31b8e 0x1f2e24985708db3 0x388e0e281df0fc2 0x36442b881ed1075))) (q (q (w 0x382c24887131262 0x12b445587570e9a 0x127470e86491c36 0x22aa6c8c50f1146) (w 0x2c460f68b111a0a 0x1a0c1188057126d 0x101445586c51ac2 0x14ac07a83350682)) (q (w 0x20ec2968bf30a4a 0x388c6c8839d1622 0x127470e86490a1e 0x39436c889f1bca) (w 0x2834400810901b6 0x5c444c84b91342 0x3d64518245062e 0x100402488651bd5)))))))))) (q (q (q (q (q (w 0x12b4248839d07ee 0x2e5c456874d1156 0x227c07a85dd1796 0x127406d80e50db2) (w 0x192425c8a0d02e2 0x9144d088010212 0x3d645183171132 0x2eec0aa80610db1)) (q (w 0x388c38986bb113e 0x2d04258850f0eae 0x5c424e80f5160a 0x42432484b9141a) (w 0x226412289a11002 0x55a07ac8a3062e 0x2d2441d46d9986e 0xd5c1aa88ad1623))) (q (q (w 0x226407a834b1683 0x2aba07ac8a3062e 0x283407a849d07ca 0x9144d088010972) (w 0x383a1f2c3171132 0x311445585d901d2 0x1b4433f8989114a 0x22b470e8d5d080a)) (q (w 0x144428b850f0fca 0x39406d864912fe 0x12740f18109160a 0x2e5e6278bb09313) (w 0x28341f281711311 0x9144d088010972 0xf9607a83171132 0xf941a58ce312fd)))) (q (q (q (w 0x3d43f281e3115a 0x200450686490212 0x12e418b89a11132 0x2d9a07ac245093a) (w 0x38646dd43e58746 0x2d9e28289898a06 0xedc5988a3f14f5 0xd6c6f94bf38a52)) (q (w 0xc2425e8b30986f 0xd5c528870b0f9a 0x17642e944bd85ce 0x277c3e281d0989f) (w 0x36ee22e861c9b23 0xfc06e80ed1be9 0xc2c17c84c90aea 0x1a5449887a90f42))) (q (q (w 0x1f1c3dd87c30e26 0xb9c2ec849d1632 0xd4c21d835e8f53 0xc246f684c91242) (w 0x1ea43188cce86bf 0xd7a21dc33d189e 0x1c4c34a89310f42 0x12743e387bb0f86)) (q (w 0x10ec1d481d105ce 0xcf462787a90c9a 0xcf42e9435f8bb2 0x2af407a443b8bb2) (w 0x313e2558cce8ba7 0x347a2f9c2c70be5 0x1ea451185d50226 0x3b46e9843b05ce))))) (q (q (q (q (w 0x19040b8824501ba 0x1e842f987c70e26 0xcf43258b190f86 0xcf450985d901ea) (w 0x184465745d581ea 0x190419e84bc8c23 0x1f1c0e844bd8c96 0x47c08c87428f53)) (q (w 0x1ccc6a684048233 0x25e456b864d0402 0x137470e83a30fba 0x16140e84979893a) (w 0x272449e8ad705ee 0x11da511c2e7067a 0x15743a58df383ca 0x246428882010abe))) (q (q (w 0x137424e8e0516f6 0x38326fac0ed01ba 0x1324490830b0882 0x30342ae4e0b893a) (w 0x2302606cd5d14f6 0x25e45094dfd9bfa 0xcf424e8dfd12f3 0x38361738e0a9bfb)) (q (w 0x24f437a8cc705ed 0x146c5004cc79392 0x2b763998adc9c1f 0x74266cc1e519b1) (w 0x12743a74e23927a 0x38964e88d5e8e9f 0x1c2c713c93d0ff5 0x284c07680dd1c1a)))) (q (q (w 0xcf44b24e29867a 0x38b611e8d5e9c57 0x159270dc3a31c35 0x1c2a717c1e108ea) (w 0xcf424e8309198e 0xd5c173864b0c82 0xcf424e87dc998f 0x1cb42564e318c96)) (q (w 0x14ac292898f0efa 0x256c2b5870b0e22 0xcf424e888706aa 0x1cb67128a708ad7) (w 0xe2585ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,10470203527),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(32,84929621543246900267909127),(35,1035925232752582793),(38,631418941572030865646854316182),(39,1035941177416278159),(47,10920940892388331823109),(69,900812294652559497),(70,1612349146650828841),(72,3025536261660141035525),(80,887303695062114436),(84,549707643026093256057979797638),(91,549708549720457967030062203028),(98,38219645829515324900525405569062936712),(102,10404224882845128286229),(104,1531272253495500819),(116,7583670304),(119,163423802254450952530827460612),(122,761166618121920564),(138,3456776133339973017135667135255494038388785156),(140,9371662145907978174590),(141,9371635123209427206198),(146,4353679328514568093727),(159,17114710247),(166,127006949040225),(184,1491011),(186,986374640124461203),(187,6509994009),(188,1720444883154165815),(189,188022327369783),(190,18610368442077862137924355328336510980),(191,208915397484597),(192,1720444884228038750),(193,8302034753246612496544),(200,1441221703773708313),(204,7564052382712138514580),(210,1441184869798633497),(211,1441185968370745361),(212,62870636590030026458628232),(214,67405731727066671241920652),(215,1441205211233746973),(216,97020134307169429919137800),(218,549711874266461908909560070291),(228,84628054139606348930883592),(232,25502253109),(234,84628054130599149541924872),(256,1842008535035191302),(257,6937081795587600698241985647665234),(258,28992069692),(259,11544101029),(269,10773132750418941878276),(271,126456656355462),(272,6494028626001543626884),(283,262460819745340580137078677510),(284,10847144907794660253702),(285,1008916274136948761),(286,20737523765),(287,819750800968704134),(288,1035923583082487942),(289,1035927981531652230),(293,26599393603827693777207316),(300,1441205211233648665),(301,14429773959),(308,1806001728584532012),(312,140202833535135),(314,1148541614803312848),(315,22817726537),(316,999917328065290399),(317,102266259734690),(320,71951727107389222547481909000378064934),(323,229251731570733),(326,130870204740245898366582796),(328,132507124760749),(330,6383316631413488566420),(335,108202661146027513818218537),(346,209462871343172),(347,945889557857612048679974879311),(361,34156139297190099395354641),(363,4169401058205624664096),(376,163425616602537183589726994436),(377,486437143771160636),(381,31435687178092720689545236),(386,1396149973036613654),(390,6715326459403781218327),(400,572010484829069367),(402,1270082716897075218),(403,124826092160020613624643610),(405,12684984475),(406,1148549861811667150),(420,569517405435038579036746072212),(423,1783483730783207455),(431,160632054682316355224132694575636940234774),(432,10957937993564689965097),(434,468422195371646984),(436,120897230824728158263427102),(437,860288145685758111),(438,1148522920622260386),(440,140202632405191),(441,17114316911),(443,9408699767386824523935),(446,69825498636358),(452,508940846780121105),(455,80273342496835),(459,13208440776058102145091),(460,887298196832829572),(461,896305396087570564),(464,1603338648525840457),(466,262470492037462823644113813510),(471,13691846853),(472,13423386756),(473,13691822212),(482,12027664488512367419431),(483,6612798422729536300421297610293289),(490,15503908999),(491,1035945575865450695),(492,963883583378350214),(493,1035941177416278150),(494,1035945575865442438),(498,3984965148164485693513),(509,465560446382248954751632400465231891464198),(513,114859390376202354116976662),(514,15053020595190753755202),(516,923326993851793540),(518,2150158270771006118244577152696359),(519,932334193106534532),(521,140203907621071),(522,986377388634980484),(523,2576128492272046993798198600974340),(524,119860593524899),(527,1878058225124384845),(528,555401969594952438438998576675246869856304),(532,132507124736176),(536,1148541613997547665),(541,508955142243557429),(543,108203214755541699263078479),(545,123315119627687931564097602),(551,936859236700594329),(569,508955141303640081),(572,122407871739043814562168848),(599,14899929223),(606,572006086782410805),(610,12617996333166656798742),(613,232759326963731751916120752136),(620,999917328266420359),(621,18777597050402363529304283675741339692),(633,1531276106215915540),(635,127008023060630),(636,1878052727767580698),(639,72845344589573134576918664),(644,15034196124),(646,1013431975842226336),(649,119688342092277903713206338),(659,519972560624373214338937947006833887903775),(663,628911624662493794067850821662),(672,1013432525396369460),(693,2393586803118803704433781944786975),(701,3984933617468998909984),(703,1531283803736834130),(710,1603343596730744868),(721,886400735498763035595321565225),(723,32644834493741473816952868),(728,1148550411634393254),(745,6235476935654840655897),(746,3691817017541749603006985492168791),(749,279807396018195551250484248622),(750,4685896381471549480985),(752,1612358493171146822),(756,15906472108),(761,13577375657532561621039),(764,13503521126143398363182),(765,14462814868921438027822),(771,1040449724912943272),(772,314470019017617729175188652064),(773,1144046262788145326),(774,1144045712428351662),(776,14020074997303654916145),(781,13577312602189103489072),(784,9408924974859943256233),(785,1085498366040080493),(798,12986944725439729623065),(808,8892344074403931463833),(809,519972560421519405021911862392804667146284),(810,13134635780416549191741),(820,1720444884026638398),(821,1589840494832894014),(822,1441205211233746975),(826,35665599345142918205931542),(828,178283313818643190094904737796),(829,228702445502496),(830,1769950938648330244),(831,1787965337157812228),(832,14429634655),(833,1085491218744901768),(834,1823994134176776196),(835,3318039),(836,1842008532686258180),(837,1878060425221439556),(838,229252201357332),(839,14429184023),(840,508955141303869481),(841,22885007420),(842,3547445),(843,1769972931565568044),(844,99135164164157825475747865),(845,178283314408939000453610389508),(847,3252489),(848,3318025),(849,3350793),(851,3350797),(852,3481873),(853,123709823770784),(854,1603338647519174692),(855,3514653),(858,3449113),(860,3514649),(861,3547417),(864,3318043),(865,26296424243129542303277076),(866,262470492037476332793191841836),(867,3547421),(868,1585320401457307680),(869,3547423),(872,3252517),(875,3252519),(876,2109588500407897874208609993408520),(877,3350823),(880,3449129),(881,20737679420),(883,3547433),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,14942340130748496445506),(888,1819512527466643500),(889,1842030525603495980),(890,15385134061506068627506),(891,2271892346101135253292025345753104),(892,886400735498763035597200875593),(893,15532708014095745040434),(895,26598581857001062967459860),(896,175925081907225),(899,7261835529742424192538936334385156),(900,2924887),(902,13422338100),(905,3547447),(906,15938536383717355175986),(907,31434358922440823179313160),(908,80273342496875),(914,3547457),(915,2150187984958800258232302042628102),(917,3318087),(918,396361850742521885),(922,3023177),(923,3481929),(924,2941257),(925,3318111),(926,756685010740740136),(927,14610298737421724516418),(928,900800198816596040),(929,1143994578694602878),(930,195720251244580),(932,1080944183911415920),(935,3800466180030975369289),(936,63473212966842433723160157218182643756),(938,38387896309802597393875004),(940,15503270023),(942,1396185707164639270),(944,109963377156150),(946,963850593599782998),(947,103366958002694580072947734),(948,819735405523927094),(949,1035908187637710950),(954,3514721),(955,684627416702812184),(958,3514711),(959,3449189),(960,9371954918370355814558),(963,3800344561397874892808),(965,3449191),(966,3481959),(970,14462751817976295047214),(971,1008886589873487968),(976,3481969),(977,80273342496820),(980,28991914037),(981,657604719426961424),(982,38387896309796549677416479),(983,107605761626497339550408724),(984,15385052969222434889769),(985,8892371098750474723463),(986,51177427936563469212387987540404125700),(987,1337628469937061924),(988,62126433935401),(990,1265544484197122068),(991,1396163716932059167),(996,3137845),(997,1013431975439237265),(1005,86871083065377),(1006,549487538554347580),(1010,38387748641263419956584470),(1011,208915397484589),(1016,936859236700463249),(1021,25502294069),(1026,548888),(1027,202317723410449),(1033,4685981958661636628553),(1037,1535760461839237140),(1041,11437553347727475490838),(1042,1035937871297044532),(1047,169878707732528),(1050,25502408817),(1051,711649014467035166),(1055,175933739221052),(1056,689133764974657566),(1062,4686004481607575519280),(1065,1040449724912705683),(1067,8892344071652400947345),(1069,1085491220153835665),(1071,1720444884026662999),(1073,122407650373614628820762655),(1074,17114734823),(1075,1080990362929848372),(1076,1035946125218201747),(1078,103366404595866019574505497),(1080,1477224663141916697),(1082,139650191056927),(1083,1278013),(1084,1860056471401062438),(1086,67076719362077),(1091,3210003715043230998548),(1097,943345977416598017031763976233),(1102,169880452743188),(1108,12987079838376420630608),(1111,56830500705233119050761780671291883527),(1112,12987016787980630360089),(1118,1616862092798525543),(1122,14428987415),(1124,27985281084),(1126,59377654824992),(1127,1441205211233689625),(1128,62126433837088),(1129,130306088181958),(1130,2150190453584401461496005454520324),(1131,229255423000612),(1133,32039596730626465721270276),(1134,11437512798288398827539),(1135,186921875906585),(1140,56630687899689),(1146,15384913357633986404377),(1151,3579091737047164387360),(1155,549498534073352265),(1159,1387141674136125481),(1161,314468205850073573737623715848),(1163,110506354991173),(1164,103366958043227526810714191),(1165,13023797650400015990792),(1166,1720444884563509310),(1167,1720444882952577055),(1168,12618104422856315822102),(1169,1711554782625988676),(1170,38386973864501523595395092),(1171,3416421),(1172,3023205),(1173,1387141674538803225),(1174,1387141674270367769),(1175,140202162643142),(1176,3383639),(1177,2810185),(1178,3383607),(1179,217896187293743957622208512008),(1180,292180447927025258976732454934),(1181,10330568524685056933913),(1182,3416445),(1183,292183169190859650092543557664),(1184,4501491996077509509200),(1185,4501491996077509509152),(1186,10330568524683647590420),(1187,14093884494345543671870),(1188,544759509646406076895413289100),(1189,35666780062882016094527508),(1190,11437535333329435811862),(1191,1860056471401062422),(1192,572019281995685941),(1193,1013432525395492894),(1194,12617996333166656643094),(1195,210015244443679),(1196,11437512784544503603222),(1197,11437373172956055117855),(1198,186922815791124),(1199,122060220391577),(1200,3383679),(1201,3137917),(1202,69824827326495),(1203,3121461),(1204,12617964799721787023391),(1205,1261023840260243464),(1206,202868083531836),(1207,4501514520123631337520),(1208,4501514521223411597392),(1209,1387137825643929625),(1210,1144045712428294318),(1211,13208400242012188368966),(1212,160630891567237890637001971804915888480309),(1213,118210788761747),(1214,2271904730338006202848682145497134),(1215,292183169190859650092543246358),(1216,3137889),(1217,3456776136663793465656812243666798028146130948),(1218,8818579612809165349060),(1219,549468294953017369),(1220,8302030241950336262196),(1221,2548021),(1222,1441205211233591313),(1223,3416405),(1224,3579091737048640651284),(1225,1878068120729043021),(1226,13245334269154263154750),(1227,127006882062505),(1228,549501281107410992),(1229,69822679785520),(1230,3449173),(1231,123709487833238),(1232,10268082216),(1233,1148536115969646727),(1234,1720444884831944759),(1235,9408852905719019782279),(1236,3137857),(1237,1085491218744918152),(1238,2287643989510319243286),(1239,1445688469291827220),(1240,15237542083521692524599),(1241,4685981958109129048112),(1242,1085491220020011168),(1243,38387564223371075929227312),(1244,3121493),(1245,3246933219341406224404),(1246,175934679687200),(1247,140202162249881),(1248,38386973864497125079121951),(1249,5866771764703707406471),(1250,6198831172421740118044),(1251,112713432350856),(1252,3416373),(1253,108203546823956623799140390),(1254,92369244831784),(1255,240188780625143531241661005846),(1256,2793781),(1257,26599393603823845285068820),(1258,2924885),(1259,31435687268180657363517460),(1260,3579060207451256389661),(1261,572004984653348895),(1262,1909563628957499421),(1263,3514709),(1264,1013428126947205270),(1265,3383655),(1266,103367511405016790553796627),(1267,38387748641265069291192352),(1268,107900983300638041969311782),(1269,15384980911628396961812),(1270,1148541613997555871),(1271,1148541613997547673),(1272,123155570753576),(1273,123709756276891),(1274,262470492037476332793393266734),(1275,67076115308573),(1276,1144046262788087982),(1277,1085498366040318149),(1278,1013424278723928224),(1279,1013431976714281113),(1280,1585320401457315871),(1281,4685981958109128949792),(1282,3121509),(1283,20737638460),(1284,549472143445098516),(1285,7416311777694326096017),(1286,117657945448500),(1287,3246933219341406208008),(1288,1400652473018236948),(1289,48382538588180),(1290,109957673066548),(1291,5755893091843623485471),(1292,571990141716283430),(1293,10268098612),(1294,3624304664),(1295,900819987542515766),(1296,900803494868099096),(1297,229254080421941),(1298,3579091737047298703392),(1299,549487538554241044),(1300,3121473),(1301,69823149604896),(1302,69822679785510),(1303,2531625),(1304,549486988194390045),(1305,1337603178216423456),(1306,981897982156128310),(1307,549472143445213220),(1308,1387154318989631508),(1309,86871619936289),(1310,3449175),(1311,3137879),(1312,1441221702968410143),(1313,3449161),(1314,3449143),(1315,3137847),(1316,38387896201690914952200230),(1317,900803498021822473),(1318,2150190453584585897409895756611588),(1319,48382068801565),(1320,27985395772),(1321,4501442454831938109472),(1322,1387141674270367780),(1323,1603349094557614116),(1324,131954817998920),(1325,4685959436814605025312),(1326,2793801),(1327,10469187605),(1328,11437512784544503603238),(1329,188572150415428),(1330,13134550211471859949609),(1331,314473646569853338256467804192),(1332,14647012062339038109700),(1333,2810167),(1334,10920940895137580785702),(1335,1333127615665741862),(1336,1531272257320951837),(1337,59488916131983744046680402108340305943),(1338,13134523173381421309993),(1339,169328482099225),(1340,1148550411030225055),(1341,12617996333166656798775),(1342,131953610039350),(1343,140203236532431),(1344,89464347903039054343880729),(1345,12618036865012607426579),(1346,2287666510258040471572),(1347,123314603042287727034376258),(1348,186922883014676),(1349,122059078942772),(1350,38386973837479377417846816),(1351,11474298200596664598550),(1352,132507124760780),(1353,38387748699815163384758304),(1354,549498532328341536),(1355,8301940164456271118407),(1356,140202632208543),(1357,1711554781283581972),(1358,12654997889560707645462),(1359,1531271706961149972),(1360,108203214796074095909396553),(1361,3514697),(1362,48382538571796),(1363,123709488029855),(1364,120410952949910),(1365,139651399532613),(1366,109962437632040),(1367,186922882973769),(1368,1531333830374998068),(1369,169880452562964),(1370,1387137825644027924),(1371,25502367857),(1372,22885122161),(1373,84628054184646193696653329),(1374,5906014233),(1375,487338852667256119076085830910841729916996),(1376,196271013724220),(1377,92366023761972),(1378,67102393593621030745907350),(1379,217903744076384856869003640854),(1380,1387138925356941337),(1381,12986944727089064181791),(1382,92364882640921),(1383,549498534073352212),(1384,14021128839616258703428),(1385,812120101089475198925517692953),(1386,21542830140),(1387,229254080528444),(1388,279807093712985205292776423456),(1389,279807093712985201994241540128),(1390,15348200024468120739910),(1391,1148538865956675741),(1392,11437512780696078565407),(1393,14899929111),(1394,2531609),(1395,267426484172910315087906504712),(1396,1387137825643986969),(1397,1481732661419999252),(1398,66497856775238581375606917),(1399,26598655643977357805666312),(1400,1720444882952634419),(1401,108203214782563847118708809),(1402,2793753),(1403,2810165),(1404,3481897),(1405,2109588490735310590562870363340808),(1406,123709488226502),(1407,2287666510258040504352),(1408,123709756727494),(1409,1950087779065298969),(1410,3246996269736189411348),(1411,154487289954324),(1412,2941281),(1413,11843206029682604670984),(1414,118210789040275),(1415,1396163716931960863),(1416,1148541612788711454),(1417,103367511405016790554009622),(1418,11843206029682604687368),(1419,69823015346208),(1420,208915397484604),(1421,47152460819958130486222870),(1422,35665599345142918407307296),(1423,62870636653085369849487502),(1424,25501859891),(1425,229252201357341),(1426,72845455256526777146785932),(1427,9371909852130196578344),(1428,716158662482231443),(1429,77077913371529709148717215),(1430,235299515310100),(1431,1445708812606111776),(1432,210015244501047),(1433,66497893745289572331454604),(1434,113260906021007),(1435,25502294076),(1436,1441184868859117585),(1437,93998336303003415255498774),(1438,549492487162101789),(1439,28723593329),(1440,1013414373991309364),(1441,84628054391824420939399176),(1442,963862685005815845),(1443,572004985458630681),(1444,140202833592479),(1445,572005536691093524),(1446,19608222563471558921442954922405707798),(1447,8302034752147302219932),(1448,1612345297286537254),(1449,314470321470415540720478142508),(1450,84628054247696588479823891),(1451,11438129865658947002390),(1452,2393604140929220610521119093817382),(1453,118210789040281),(1454,292180448849484070849815429140),(1455,13171484235866900856880),(1456,4501491991128901591069),(1457,14020011941958183780372),(1458,4501473982226473787433),(1459,1013431426018943028),(1460,1085491220154278048),(1461,1013428127618302111),(1462,1085491219684516000),(1463,1013424279126278301),(1464,1085491219013042333),(1465,1013430327111319709),(1466,531476438915293206),(1467,127001042673703),(1468,981897982155882520),(1469,7261949424761318277199185171636231),(1470,4685981960860726853680),(1471,117653717458996),(1472,1013429776953188487),(1473,3481957),(1474,1603389776219398180),(1475,126458199326803),(1476,1148541614467629206),(1477,812120101089506725772176728081),(1478,8855256897381701705751),(1479,67102393539577835217404049),(1480,13208400242012188368934),(1481,140202833797270),(1482,131951059410985),(1483,1148539962314211487),(1484,13208400238713586106406),(1485,14093884496544566927422),(1486,314473646569812802011127865366),(1487,4685869359323693703193),(1488,25502408764),(1489,12618104422856248598550),(1490,8855337958878606925848),(1491,846786653983331405525146026057),(1492,1720444884563640382),(1493,1441214007192395808),(1494,17114579007),(1495,1657386792460812336),(1496,9408839372378203242655),(1497,968361341395042451),(1498,56493974885849681970901637778951421956),(1499,8276094662233603991439555902849056),(1500,11437512798288868728851),(1501,11437512784544503373843),(1502,10330573015638824132627),(1503,26598655675502555599937556),(1504,140202162643145),(1505,235850747641876),(1506,62870636594536924620849285),(1507,10846928735012546469897),(1508,1144034165945630846),(1509,124825059259460919809728537),(1510,215421516141055859897210675204),(1511,12987016787981637361696),(1512,983009019246889179402557710361),(1513,84628054328766330044620822),(1514,76774722469722402436710526),(1515,93696437024583479422345241),(1516,8191322730618124664967),(1517,13023973324872827199510),(1518,1080983771162443888),(1519,208915733028924),(1520,229255758544932),(1521,3113067),(1522,968387732626989206),(1523,3113019),(1524,7748791630851748451635522859499567),(1525,208915396993053),(1526,1396146124343336982),(1527,93696104699460627078701094),(1528,208928684482592),(1529,4685869359323492720695),(1530,1711563578450518093),(1531,108203214755541699262603271),(1532,8892344075503711551645),(1533,10330573020586693566469),(1534,102762605773346755779280900),(1535,140202162503839),(1536,127008023060646),(1537,9371914354632258535496),(1538,1148550411634475184),(1539,1603340847951962180),(1540,1720444884563615838),(1541,130857387614409),(1542,296354536822007683105375439344850623968436233349554182),(1543,8892235975917911023752),(1544,175930383753248),(1545,14021128836867210903612),(1546,175925820129311),(1547,10920940888539839766533),(1548,15827702749603867836436),(1549,2109588490735310581555671108583432),(1550,968378385771577503),(1551,1441178272192004127),(1552,65894390187793823386845316),(1553,15053047628335000698926),(1554,17114710079),(1555,1819512527466668073),(1556,981902380337037398),(1557,186923084349508),(1558,118210990366855),(1559,26598655698020553334112276),(1560,4685968442362444513312),(1561,15975276707141816360965),(1562,25502367789),(1563,115464222261428491102158895),(1564,99135754527523827993346053),(1565,15237582629114894598206),(1566,1715930838636183620),(1567,125732639139953822296227878),(1568,1040449725382860936),(1569,1400689309610598431),(1570,140203907670238),(1571,12986944728738331615257),(1572,4685909895569033625632),(1573,4685909892268619464735),(1574,2941239),(1575,4169432588901648080917),(1576,122408425186410819356295234),(1577,14093884496544365264951),(1578,15237542083522296692786),(1579,12986944725439058542609),(1580,1878063174000508996),(1581,108202698242201285109932073),(1582,1603338648525807652),(1583,72846082459332233862955144),(1584,936861435924906117),(1585,112713431916677),(1586,25502253147),(1587,1040449725181534344),(1588,936859236700397703),(1589,110514207260804),(1590,1040440377788924038),(1591,1085478024403624071),(1592,114362699792517),(1593,114362901143750),(1594,15237289858300710666247),(1595,169328750534692),(1596,14056991008397483425854),(1597,1441184869127495697),(1598,2029358041783033126934),(1599,923348437818286213),(1600,2393581855892524201324165458083862),(1601,11437512784544772055078),(1602,314473646569911886701293928480),(1603,1720444884563640414),(1604,77077913403047209287803025),(1605,20737564732),(1606,72845455265533977341075596),(1607,140203907211423),(1608,114362699284551),(1609,7140220300586809573380627290947616),(1610,1531272257320755225),(1611,886461786547801479547460116512),(1612,11437512780695877181465),(1613,14899929159),(1614,2941237),(1615,27985117261),(1616,1396172513025081391),(1617,93696104915636158038458375),(1618,3456759802610970293228846808983953707041439748),(1619,122060220391571),(1620,140202431144134),(1621,1396146123605008409),(1622,186922882506757),(1623,208915397443637),(1624,122608969900183),(1625,123709487833235),(1626,1013423729102028959),(1627,4685981960860727042128),(1628,557139212270719285252192338054),(1629,14130755464493819117618),(1630,1040455223679312073),(1631,1035950524204638342),(1632,6198822165229935296552),(1633,35666890743346461774438422),(1634,12655038458795557503038),(1635,572004985123282966),(1636,115457101795695841048797263),(1637,123709487833241),(1638,756690502862307349),(1639,508963939074736181),(1640,25703735356),(1641,4686004471159463518237),(1642,111225344855152483302244369),(1643,15089778950056423038980),(1644,4169450606599229603857),(1645,8486470657790797070470),(1646,1035946125218201734),(1647,14093884494345342246999),(1648,14093884491596093440062),(1649,17114316895),(1650,6198813158030546354216),(1651,15973802081),(1652,252563344724350999821138575364),(1653,1585320401456857113),(1654,18112881600840249774432609724950421508),(1655,1040449725382860996),(1656,4685896381471549210644),(1657,10478448724796764299284),(1658,1085497267669508272),(1659,32644834493763466801217556),(1660,12618577314011329257494),(1661,124825944703176459210506262),(1662,186922882899988),(1663,186923486879764),(1664,1603343596999467044),(1665,35666890756857810747916310),(1666,1085491220154228896),(1667,2576128491667288936085707345477676),(1668,209461126332464),(1669,15503794311),(1670,1387141674270367764),(1671,10330573045875393896456),(1672,10330613578821393367060),(1673,7583735849),(1674,123709823778911),(1675,1013431976714297501),(1676,6715326496793754263686),(1677,1085491220154384585),(1678,8892344075504718184593),(1679,252559716987521837668862312452),(1680,126035018231857714196570165),(1681,1387141674136125469),(1682,262463237744553761983627837444),(1683,1148548761964232863),(1684,1040449724913057928),(1685,12654997893409333985302),(1686,886400735277397600362601693191),(1687,1013431975841890449),(1688,2924853),(1689,84628054328761381772509201),(1690,14430101654),(1691,7416307274094698725521),(1692,186922882973773),(1693,572010483016966175),(1694,2287666510258040471577),(1695,27985436732),(1696,126455179427894),(1697,262470492037476332792856092678),(1698,29319808829440774092619796),(1699,1008926177124515936),(1700,262470492037476332790507159556),(1701,122113314174699270299787296),(1702,812120101421584155593287475268),(1703,13134550211472195493929),(1704,122060220588179),(1705,900812290423848985),(1706,396364600863793181),(1707,12618104422856248205334),(1708,1711537200237608980),(1709,163423802254450953630540414980),(1710,119687567288493311217205314),(1711,169328347856925),(1712,1842008533156143110),(1713,11437373172956055117849),(1714,1531272257321115668),(1715,10920940895137580785672),(1716,93696104915640006664953897),(1717,93695551328666361425813529),(1718,229254080643140),(1719,15384980914377176031257),(1720,812120101642945084477869203524),(1721,6937351642939786918192336760545287),(1722,846786653651262990050518294547),(1723,186923084349513),(1724,2150098843603384418180325745795078),(1725,56493974888330398195585319448904654869),(1726,262463237744567271133242507268),(1727,492749102924242514252317917318),(1728,1333122667326545928),(1729,1603338648525545477),(1730,15089936610131060293671),(1731,812120101089506725772176728089),(1732,17613609726801645310645872814238875652),(1733,15089828501747556081668),(1734,175929444253741),(1735,2292174755704676234238832587186220),(1736,22885007413),(1737,262474118076930293647676858374),(1738,1819524075560099884),(1739,1878068120729083981),(1740,108203399286036679835312166),(1741,103374594995274042564861983),(1742,119989097627488584571437060),(1743,108203214755541699262930991),(1744,1072091739620484460981048983593),(1745,14647012061239258005510),(1746,178284826525543290864759021572),(1747,123615875086332472095555588),(1748,556758779173054506858215528194726961496068),(1749,208914457526331),(1750,1387137825039949844),(1751,169328347815956),(1752,886400735498763035593912164389),(1753,25502253115),(1754,812120101089538250969568321543),(1755,1860051524471373874),(1756,684626311486185496),(1757,13577744952702006001712),(1758,13577312604388730732585),(1759,14905446627756328017964),(1760,9371959419221405409406),(1761,68010231742057154660728856),(1762,99135754559057272326660164),(1763,463919145969852438),(1764,119860593524788),(1765,981897982156013608),(1766,119687567288493311217147970),(1767,9408924967159402348703),(1768,1603340847951962148),(1769,100065759117333),(1770,86871619387413),(1771,1711537187218432036),(1772,1819512527668027438),(1773,92369446215720),(1774,123155503644693),(1775,846786653429897554816993255431),(1776,1603338648861311012),(1777,131951596797973),(1778,10470227989),(1779,1013398437380915216),(1780,72844643581776435227148424),(1781,1148544363179597958),(1782,169328347856941),(1783,115457101795695841719599151),(1784,4503148070659668846165739286274198),(1785,831929559901757939104627621921),(1786,17979777379794555405890037582183412788896711713535248025690133),(1787,140203235606580),(1788,140195249569844),(1789,572005536690839572),(1790,345757127122164393669773148100611206037557),(1791,35666890743346461774635039),(1792,17614360255192095367082413535133007911),(1793,125732085665565219805011990),(1794,2194789538986264161873751392921269701655507937659222900740),(1795,2150175607069896720337864199553028),(1796,113812943470724),(1797,31243054274084048751887382219017772770706294194180),(1798,31243054274084048751887382219017772772355561635844),(1799,1585320401054654495),(1800,15348222528170928521238),(1801,309052973831569687480990393065853033804047152106848260),(1802,886400735609443500039457923119),(1803,5866753749204746666036),(1804,1013431426018943123),(1805,508963938403762249),(1806,57180510896205),(1807,841883854768427876861331275781),(1808,1441214007326662688),(1809,27985281077),(1810,396361850876764189),(1811,27985322037),(1812,465525886352946497107252858889044916346902),(1813,69824827269151),(1814,59377185079325),(1815,12987016787981636935697),(1816,572005537026744373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e2562c36f1589 0x3032719cba112c6 0x44c33e867f0e52 0x1dbc3c48df51c1a) (w 0x288c70e870b0eb6 0x284c07680dd093a 0xfec2ae4729867a 0x30364ef8a7087f7)) (q (w 0x3d26fac4870c4d 0x14145bc4e0d9c62 0x15c42b985371c63 0x20243fb8491196a) (w 0x12744018e0d1c4a 0x4246634e0d81ea 0x3d455e8e0c9c6b 0x14ba706c3170636))) (q (q (w 0x21b46ab844109e6 0x1c141d4893113be 0x424496824b0dfa 0x39c19e864905ce) (w 0xc5c70688171182 0x156407a849d033a 0x44466344f38636 0x20f2297c8030ff2)) (q (w 0x14bc24e8e35173e 0x2e7e19e88868a5f 0x205c460885101ce 0x3d427983170a5e) (w 0xa5c0ca44f38636 0x92c6e780d9032e 0x2de41d1850302e6 0x150c5fc87fd0826)))) (q (q (q (w 0x38943fb833d05ce 0x127407a82711006 0x34144044cc78636 0x13cc2a1831b198e) (w 0x22e43108b2a998f 0x18e467b85d7157e 0x92c39987890c5e 0x39c24e87611ade)) (q (w 0x9c42a1885d07be 0x92e1d1824a8c43 0x12743108b2b85ce 0x24b2310c0f501ce) (w 0xcf431088b3113a 0x3d40738271093a 0x92a310c5431a0a 0x92e17380e7093a))) (q (q (w 0x13ce2798621198d 0x20243be8cf91a09 0x1efc088856b0e22 0xc5c401864905ce) (w 0xc6c07a88050ff2 0x72c0a9462189e6 0x33de0e58b04998f 0x54c359876111e9)) (q (w 0x92c41e81030396 0x3412125c0e707be 0x22cc4a588f58a1e 0x4246ab494b907a) (w 0x1bf468289310a1e 0x252c443892d1086 0x72c60c494b81ce 0xbe441e87050206))))) (q (q (q (q (w 0x92c4a5862f0c92 0x188418b80e7067a 0x1fda125c0f509e6 0x14ba279cde51bf6) (w 0x205c27981ed062e 0x92c18d80f5093a 0x23046fd882089e7 0x389471a88328c43)) (q (w 0x39c24e83170c42 0x92c0f680f509e6 0x23045cf88508c43 0x39c31083170a5e) (w 0x13ce18d80f509e6 0xb04297c8d319e9 0x1c6c2648383076a 0x1c4449a84910efa))) (q (q (w 0x1efc1aa81111012 0x1fdc0f687f90ad6 0x200c32482e71c4a 0x12744028317067a) (w 0x92c0e2831b01ea 0x2bc1a583828ad7 0x1b1c0ac818b1692 0x29c43ab87250d76)) (q (w 0xcf407388210fc6 0x24ec572892c815f 0x127419e80af0c43 0x252e0848b04815f) (w 0x9c40f681f3015d 0x40c58240af838a 0x1884073849d107a 0x2bc07a833d062e)))) (q (q (q (w 0x92c0e284f30ad6 0x175440b40af81ea 0x22e2125c31b102a 0x370a279c6450c92) (w 0x32d42b8856d090a 0x1fe4404854303da 0x15641af81110876 0x38943fb8649100a)) (q (w 0x200c07a8815093a 0x2bc18b824b0636 0x25a453587be815f 0xd7e2a18d168497) (w 0x2ba21dc49d1139 0xd5449c40af8ba6 0xc6c406456b8396 0x175619e89788ba7))) (q (q (w 0x175445f8abf1171 0x2b5c2eb87330f12 0x12741d18e1b05e6 0x13cc07a833d02e2) (w 0x25a618d88088c43 0x1eea310c5d30c42 0x3b432f8e0518aa 0x17643ad878901ba)) (q (w 0x288c2ba8e1d1426 0x200c40782e70e52 0x18841ef831b101a 0xcf40b8849d09e6) (w 0x219445f462181ea 0x386c3148dfd0baa 0xcf40b8849d0fba 0x17562e9896901ea)))))) (q (q (q (q (q (w 0x19fc3978d5d07f5 0x3b471481130d12 0x284c3ad876f01ba 0x19243948a231c3a) (w 0xf7c18d880d1006 0x1274310858f0baa 0xfee07a833d02e2 0x5dc45b843b1259)) (q (w 0x3d419e83fb01ce 0x2302057c317015e 0x10ee45c83fb90ca 0x17561e183c11a91) (w 0x1efc3fc81ed13d9 0x1f1c4b8871308ba 0x1764627865f0c62 0x219409f88150bd6))) (q (q (w 0x12f440b82e7067a 0x379427084dd101a 0x7b42a18d048c43 0x175c41f8cf48e53) (w 0x24d4493871b0b0e 0x1fe41aa87bf0e16 0x15d462788150e52 0x12ac6f28621101e)) (q (w 0x137c40484dd101a 0x12f440b82e7067a 0x1fec40a462189c2 0x25dc40787bf90ca) (w 0xd2c2f58309097e 0x24d44f187c70cde 0x1bf434a85431692 0x188444382f90ff2)))) (q (q (q (w 0x205c1738649067a 0x138426e880d097a 0x138418d83171006 0x18864b18ab6897b) (w 0x2be05784bd01e9 0x12f60f282d50715 0x2b1a41fcd2b1241 0x208a4bcc2350786)) (q (w 0xb5466a482385ce 0x288e1a68dbe93db 0x24ea538c35d19c1 0xb9c0eb8d5f15ca) (w 0x2e7e0818cc6957f 0x1c1a60cc0eb1065 0x2a742634c4f93c6 0x25e60898978953b))) (q (q (w 0x2b1a62ac2c104ad 0x2e2a115c22b077a 0x1b9c6274b8b88e2 0x84c2c487850ef6) (w 0x2aea627c2e70aea 0xe441d241e183c2 0x2aee65a883c874b 0x331e2968367107d)) (q (w 0x1d4c34a8b830f5d 0x1be23d7c4b10eae 0x17fc2d646f98c8a 0x345e2ff862499f3) (w 0x331e1738111198d 0x1572028c0510b5d 0x360c3834d2b8ede 0x1c3c4938af90f1a))))) (q (q (q (q (w 0xb9c10985750e16 0x2c00887409adf 0x2b9417f4dbf802a 0x33e61e58cf89b87) (w 0x1a544f5858305fd 0x345a4f5c7630eb6 0x234c3134d1788fa 0x37ee6b78d689b9f)) (q (w 0x37426fec3570b72 0x26a45784dd18b72 0x38160eb882a95e3 0x7021bbc36f06ed) (w 0x2d7c6804e0d86d6 0x2fc15882e496bf 0x77c60d42b1818e 0x1d6c45742e580c6))) (q (q (w 0xc6445b48af8dbe 0x3dc69b87de9837 0x1cc59487429c37 0x2ca60f4816500fe) (w 0x20f270ec5491b95 0xd545884e2990ea 0x1640ab4b118696 0x38de0fb85729c6b)) (q (w 0x357a5d3c645174d 0x24a46de4e3985ce 0x38ee1638dd89253 0xbda26dc5ef09b5) (w 0x3cc5764e3d841a 0x2bc65788a8495db 0xb9c1ab882f05f1 0x8ae089822a9c7f)))) (q (q (q (w 0x11a050c02b0141 0x16e45324047855a 0x337e3208cde94cb 0x2ee246ec64911b9) (w 0x190c4114bb98c92 0x236e1ca88da9047 0x3ba31ec4e50c79 0x191457940ef900a)) (q (w 0x213631f884c95e7 0x251a45ec5b51179 0x17146a749478c7e 0x138e2718d4c9a9f) (w 0x19e26a6c6471ad1 0x20146ad4679900a 0x33a61c98ce89ab7 0x33222d1c6470b45))) (q (q (w 0x19246ef4cc98c7e 0x371e26f8dc69ad3 0x35526efc6471c29 0x19245bd4d5589be) (w 0x1c9e1c9872696f7 0x1d3a239c4ed08e5 0x172c2ed474f89ba 0x17561c985d48bb7)) (q (w 0x331a2b5c1010ad5 0x173426d4cc78c82 0x128e2518d4489b7 0x1f926a2c6491ae5) (w 0x16e462747e589ba 0x35ce2758b04989f 0x20fa54ec6491539 0x19246ff483f8c92))))))) (q (q (q (q (q (q (w 0x2d7e2da8b5e9bff 0x224a383c2130e0d 0x19146d448938b7a 0x1d4660487509b53) (w 0x80a1c8c3910841 0x191c4c1420382ba 0x5ee0bd8e0a8843 0x2c8a4c1c5b715e5)) (q (w 0x3c40da4af3868e 0x2c8e2dc8d6e836b 0x1f92251c4dd0945 0x2ebc1c847e58c82) (w 0x5ee324817a8723 0x23d25a1c0691685 0x16fc48448f5838a 0x16d405745c78b8e))) (q (q (w 0xc6c18b8802975f 0x77c03281589813 0x382e1ce84b49adf 0xe742eb89850c3d) (w 0x2be43834e159ba2 0x278c2d14e4193c6 0x44441f45a38e36 0x324241fc2e706aa)) (q (w 0x2e3c6f84c9180ae 0x11ec0054b8f86d6 0x75c0a94df1890a 0x345c156823e9c87) (w 0x14fc28642ad99f2 0x2bc657883869a2f 0x39160ee81e30fed 0x391e27084dd1019)))) (q (q (q (w 0x2bbe03181df15dd 0x12f2724c7b10dbd 0x2cbe0f28475165e 0x15ba725c07702c9) (w 0x3ac410456f83da 0x227a727c8991c9b 0x22b2728c82701d6 0x3ac4164c199832)) (q (w 0x2e760818b9c9ca7 0x24c435a8d4502ad 0x9f43764d45926a 0x173c65d86649cab) (w 0x1d0a65dc5d10b9a 0x47c70b41318262 0xbfc10c87b4823f 0xb0c3624daf9b5e))) (q (q (w 0xe1c71d838a9c2f 0x9a41b44e3b9b2a 0xabe157827a84d3 0x265a1b4c2cd1b29) (w 0xcfc37849978736 0xda41c643338666 0x98c6ec433f870e 0x2bc2131ce3b067e)) (q (w 0x124c200433f86ba 0x37661738ab486d3 0x38d271dc2cf04ad 0x73441d4e35820e) (w 0x17142e188ea839b 0x3966106824e9caf 0x3262699c1df1a65 0x4241864e5b85ce))))) (q (q (q (q (w 0x39763898c98861b 0xa60158029017d 0x1f7a252c4a51ae9 0x2fa6bac2d105aa) (w 0x1bcc61140bf8146 0x95c51782fe9847 0x20be417890e945f 0x54a72fc2e7121d)) (q (w 0x255417c47bd8f7a 0x1acc35889c91262 0x2a3c4ad495582a6 0x384a1b3c3670222) (w 0x1aec0f04a8f8a22 0x24d44988d9a83c3 0x44408487f89b37 0x9ac13783789c27))) (q (q (w 0x1a5460b8ab484df 0x313c6e887850dce 0x8b417385b90426 0x305e432887286f3) (w 0x313e1828c4d0119 0x2d42698cd3105fd 0x2840604e61845a 0x30623e83fe8143)) (q (w 0x25521b3c52d06cd 0xbb469249558206 0x28465088d629cc7 0x171c47585bd11c9) (w 0x1b9c11682808b8f 0x358e29f85708503 0x3996233845f0809 0x1592199c3331a95)))) (q (q (q (w 0xb0c1c54e6788ce 0xcce19983531cd3 0x383a71dc0671c75 0x39a26cdcd9b0eda) (w 0xb6c13d4e0f86b6 0x39a606c82fe85b7 0xe4e1c983950985 0x288a1cac05718a9)) (q (w 0x31561c68387059a 0xe4e1c984a51b4d 0x12962f783c112ed 0x17e26d3c63b121d) (w 0x1c9a2fcc6630552 0x198e26184c7007a 0x19fa6cec10b1b39 0x260c4824e6b806a))) (q (q (w 0xa942fd4e6d8b9a 0x39b44c18b510dd6 0x1bae16086268bf7 0x2b4a098c12b0261) (w 0x1241fb49838776 0x4444a74ad38802 0x12ec670452d8a5a 0x39b64f189610bc2)) (q (w 0x39be23e84870015 0x242a61cc0611871 0x24a46804e7186f2 0xd5c44149298b72) (w 0x1ec433d4e73912e 0x1a5c19882f68cf7 0x8e468f86d50432 0x2ee418481131bda)))))) (q (q (q (q (q (w 0xb9c389869514c2 0x17041d18c589ceb 0x39e619e8a949cef 0x14ec73dc3110ce5) (w 0xbec31d89d69cfb 0x39fe10985c50746 0x32ba740c9df096d 0x84c3a28b830f86)) (q (w 0x2e4a3a2c5d10b96 0x229a73dc53b1cf6 0x3a164088e8382ee 0x3a1447e8e7b1175) (w 0x22ea742c91111e6 0x3a167428e878632 0x2242744c44909a1 0x18fc2cd85b9062e))) (q (q (w 0x173c2e683cd120a 0x13b467e45cf876a 0x229c07385cf11ce 0x1eec3e089e3133a) (w 0x13442e885cb0cae 0x23cc7428e871022 0xd7473c45cf9176 0x172c45389058396)) (q (w 0x14f442588110ba2 0x23cc7428e870b9e 0x212e51c84b08b9f 0x28e627580e702a5) (w 0x20442e78e8311f9 0x8946c445cf9d0e 0x1f1c30886649b13 0x38fc37e869512c2)))) (q (q (q (w 0x190c32582e705f2 0x24e21180928c23 0x135426b854d07b5 0x38fe4b18bde8847) (w 0x39e62ec85c30c2d 0x3a0e17c89670cb9 0x2f5a742c34701d6 0x277c6b24bd78c86)) (q (w 0xf6a743c4df093a 0x262c4964e8b895e 0x15602a83149d1b 0x301a747c3c909a1) (w 0xe8c6034e91924e 0x3a3e29c8e8e9d27 0x722286c5390a19 0x441ed41c980c6))) (q (q (w 0x14e46974e958892 0x134429e81389a5f 0x8425b4e9789ee 0x1de435d80e502b2) (w 0x35c274cc76f131e 0xf4c2d44d718b76 0x4bc1cc4e9b8c0a 0x740a94e9d826e)) (q (w 0xcd46834e9f82ae 0x3a7c3444d078682 0x1c7c49a86b51776 0x2cc2b14ea18e36) (w 0x2f2c358876d02ae 0x55a059c4e50212 0x2eec1828e9f1cd6 0x315c3bc87130d76))))) (q (q (q (q (w 0x1bcc0598517080a 0xd0419a82c50dda 0x192468183870716 0x3522059c10909ca) (w 0x3a7c0ab8c57006a 0x1dd45dd83050a2e 0x1c8c49a8bcb0d6a 0x340c059871b0e3e)) (q (w 0x2ce08484e50c92 0x158e5f88be70dd9 0x54c0ac803317f9 0x1c245d34bfd995a) (w 0x1c2624e84df1d26 0x249c3c58db10b11 0x17b44db87cd0f9e 0x2e9e2ec85750302))) (q (q (w 0x315e3f08083113d 0x1682681c3451c79 0x2f9c4fa4d49806e 0x34924fac93d15ae) (w 0xe6c2684db1806a 0x17f433287429c7b 0x7cc42b4e6b8bd6 0x1f263e4866490af)) (q (w 0x26661ab864b1331 0x34ea61dcc3b0e35 0x28cc12b4ea3867a 0x2e9a519c2cf00ce) (w 0xb444d94ba78b7a 0x3a9e0ef8b389d4b 0x29cc3c78aa31871 0x28461738a1094e7)))) (q (q (q (w 0x50c723849d1609 0x22045618d869d53 0x35926c3c70d113e 0x16ba755ce7f0c6e) (w 0x3ab643583cd0412 0x152e2a585451b91 0x15b4757c5030831 0x21ea758cbf916da)) (q (w 0x1cf460b8eb39a26 0x2400787a30636 0x27244874eb58026 0x26fc41b8ae10e16) (w 0x3ad41168647067a 0x1cf43d1876905ce 0x24009831b0632 0x9468f4eb5801e))) (q (q (w 0xa7475bc03b0196 0x208c52a82f9048e 0x1c943898695070a 0xb9c5168e6b0faa) (w 0x24009864306ae 0xcf43258861001e 0xc643b4424790e6 0xa7600780090026)) (q (w 0x16bc2d5824713f1 0x21fc139820910e6 0x218618d8854848f 0xa741238a2d045a) (w 0x3c00480130f46 0x3982123ceb510fe 0xa7a4fccd4d189a 0xcf42f28a55193a)))))))) (q (q (q (q (q (q (q (w 0x84c3228dfb069a 0x3c3d183790b72 0x1cf43b480130012 0x91c435831b0632) (w 0x31360098009001e 0xcf432587c914a9 0x17ac18d873d0426 0xa742d5864106ae)) (q (w 0x31344398c1710fe 0x1e8c123886b0412 0x8260098009001e 0x3aca123c33d0709) (w 0x4c3fe87a30412 0x1ff4430800f0012 0xa762828eae8413 0x10fc3e4c3b907d1))) (q (q (w 0x60e28281828ffb 0xb9c06e80ed0229 0x218622086c4822b 0x326a435c0dd1b45) (w 0x11241ed48738a1e 0x11bc73b8d2a982f 0x326e0738eaa989b 0x248e1cf85df1245)) (q (w 0xf162ce83c50b35 0xb9c37e8e410e05 0x2bde57b886c993b 0x2af264dc4ed1935) (w 0x13845094d2b89da 0x185a6a6c0e7067a 0x16d42f6864b12da 0xc5c3b4496d8bb2)))) (q (q (q (w 0xcf411e892c9b47 0x1e8c68988551b46 0x2400982090bb2 0xf3474b423d801e) (w 0xb540ef838c9b47 0x39ae09a8b8e9c83 0x3a5e11185b30ed5 0x38f24f0c12313c1)) (q (w 0x208c3d14eab847a 0x1da459887d50e26 0x2de426b80f70252 0x14f43a188370396) (w 0x1054755850f0a76 0x8f4204840f0736 0x8f41cd84d69d5f 0x78c0e98b791082))) (q (q (w 0x103c20a8eaf1a8e 0x3abe25c823d0812 0x288a759c53b09a1 0x3ae662a8eb58682) (w 0x3aee11e839b1d65 0x19d275ec08507f9 0x196a75fc2e7067a 0x1da417383090c52)) (q (w 0x1c6c38e893d126a 0x3b0607b833d070e 0x3b0409484eb0eed 0x3abc1cd84d70f46) (w 0x10542078ebb1a8e 0x1dda760c23d0812 0x143c2af4ec382ee 0xe1c391877509a2))))) (q (q (q (q (w 0xe6c76087a3067a 0x103c75d8d471d5e 0x3b0611e8409082a 0x195a626c4e91899) (w 0x4a47614ec58bbe 0x3aec6a3839b09ae 0x8f420a8409081e 0x153c71e4ebb8f46)) (q (w 0x3aec3b48355106e 0x16a275dcec1047a 0x30c4760c76b0bd6 0x8f41cd82d11406) (w 0xf861f085869d8f 0x1f3449e817f0f45 0x1cf44cb876b14e2 0x1344287864b1d8e))) (q (q (w 0x8f41cd883706ba 0x5fe75d87431d5e 0x5fc4cbc13509ad 0x3a5a0bfc23d0736) (w 0x30c443c8ce10bd6 0x1c6c4b0823d0736 0x38f243cc3570716 0xb4443c8a718a1e)) (q (w 0x3aec3a18eaf047a 0x398a618c17f0ed2 0x3a7c5dd830900b6 0x291635a8a4502ae) (w 0x3b02538c23d14e1 0x8f41cd866919c2 0x134429e8d4699c3 0x3dc09c8a4509de)))) (q (q (q (w 0x36fa731c4d70286 0x33843e78e631d7a 0xb5416682c70f56 0x30c439e8a7110f2) (w 0x5fc3b4864306ae 0xe6420a838f0e32 0x8f4204840f0736 0x5fe75d87431d5e)) (q (w 0x1c6c1c3833d0f45 0x3dc0948769129e 0x1d0c757839b09ae 0x10240bf8b791d76) (w 0x143c11e8415081e 0x210426b438f9d56 0x5fc5bc838f06ba 0xe6c20a8ebb0e86))) (q (q (w 0x12e411e8409081e 0x36c072868482ff 0x16a415c860a871f 0x39c3d7460b8b5e) (w 0xff4042849a8f5f 0x77c585484187ee 0x1384073833d1c82 0x21c04287770f56)) (q (w 0x344c39e83fd00ae 0x5fc614839b0732 0x102420784151b7e 0x16bc3b54879847a) (w 0x1e8a4a7c223045a 0x371453d487990f2 0x2bc39e4a71876e 0x11bc73b8adc9617)))))) (q (q (q (q (q (w 0x30a426f869095bb 0x1054204840f02fe 0x1a4643c87a3047a 0x2c2a618c34b19c5) (w 0x30a438c85c10d22 0x1054204840f02fe 0x12ba207c879047a 0x73c4ed46918a66)) (q (w 0x21e60e589da8e33 0x276e31486330991 0x137c2568a5d1ae1 0x18c41f24a5d893a) (w 0x2c2e32b83e58c66 0xfbc20f83bf11b5 0x325a1dfc3a307e2 0x103a20fc5751b3e))) (q (q (w 0x5464bcbdd0016 0x14d45c0c4851702 0x33862b686ab0ae6 0x24b2038c071017d) (w 0x2bde270849d15ee 0x255627080e712a9 0x2eaa671cd131229 0x75c6b8c65f1452)) (q (w 0xf2c6394dbf8686 0x2acc55282fc8797 0x3564255856485fb 0x1c8c4e4893d0eea) (w 0x794167838d0e3a 0x100422e84950fea 0x12ae456833d073a 0x272449e8b21121d)))) (q (q (q (w 0x2ce60f28b389643 0x35664e4893d1bad 0x371616781cf0719 0x263c49386ad0959) (w 0x398e49a8b0e8d5b 0x169e11685750b4d 0x91a74bc33d15fd 0x18d458c4eab85a2)) (q (w 0x2e0c34a87c305ee 0x3abe2ec8d010f0a 0x115e2d4845709a1 0x3aee02d803b02ad) (w 0x31b25eac12f17a9 0xf4c57e405180a2 0x3b062ba82fa9d7b 0x3b1e06980d50325))) (q (q (w 0x131c264861b078d 0x157c21e8476878f 0x7a40da44778aca 0x654195819a836b) (w 0xd0c0ed838c8657 0x3b061098ec08c37 0x15a2764c53309a9 0x13ac5e84ecb88fe)) (q (w 0x2f4e2778bd29d9b 0x1fd459c8b210e39 0x242a767c33d0106 0x1fd453284951882) (w 0x1c743818b391706 0x23041738b21121e 0x3b3c255833d0632 0x205c18d8897115a))))) (q (q (q (q (w 0x23e427488ed09d6 0x8b44f444ab89ba 0x27a62dc857514ca 0x3272767ce6f18e1) (w 0xb9c48789e9074e 0x18c432a43a78c8e 0x256e1aa895a8cab 0x1a0a0d3c1cf034d)) (q (w 0x21dc6b849e98106 0xd3c16182589ae3 0x30545f88ecd0dda 0x1dbc39286bb127a) (w 0x153c675883b0ef2 0x78c453889b0a1e 0x19cc18884d4982b 0x28744408c151da3))) (q (q (w 0x39ec4518301062e 0x1b146138c1e9da7 0x2b2c233845f0dde 0x1de45f38bf10aca) (w 0x1ae435d893d0e46 0x35dc39f4c1f8d66 0x119e4c7846708be 0x2fc476ac34f0715)) (q (w 0x119c2b287790e4a 0x119e49e8be7184e 0x1dbc2b28acb1cc9 0x3fc342868908ce) (w 0x3b345de8bfb17a6 0x1bc2233c1e3183e 0x37d2565ce0f18a2 0x139c4c145e78bce)))) (q (q (q (w 0x2ef608e84d69307 0x1f825e9c5191891 0x315c4004bfb810a 0x159260fc1e503c6) (w 0xf240054c4989d6 0x2fec2004c219842 0x101c22683ca9ccb 0x3722766c5a90c16)) (q (w 0x3b5e27d844b084e 0x286e32589a51435 0x15b42b9848b12a5 0xd961b288a09db3) (w 0x19c22e8ccb1586 0x124444f84970fc2 0x2cc276dc31b1102 0x2874668c87719a2))) (q (q (w 0x23a44524edd8286 0x3b862828edc9dbf 0x27bc2878953115a 0x67476c8edb0ae2) (w 0x36ec4f7495383e2 0x26643e188ad0f42 0xb4a6ddc5d90cbe 0x1c344f087e116fe)) (q (w 0x11ec2248481113e 0x140c2a08dc90ae2 0x254c45581f10a0a 0x2df445645419342) (w 0x150471b835f08ba 0x17642e18dbb10ee 0x26841688143143a 0x37222a0c9531156))))))) (q (q (q (q (q (q (w 0x349a4f0c48d0902 0x19c4894b7f8bd6 0x1aac4f98dc89a4f 0x7dc0cd8197013a) (w 0x9dc44f4dbb81e6 0x3af44ce83cb1142 0x2df46e487c108ba 0x36ec28285030cae)) (q (w 0x192c2ec832f10ee 0x20ea13bc5c305a2 0x4844b088a112ae 0x196444c87bb0252) (w 0x176416882771332 0x36ea090c9a10c96 0xe14197887716ce 0x2c4473c87a70e4a))) (q (q (w 0x17ac4d08a1d05a2 0x4844568a7f027e 0x19c0d841218286 0x2b0c3f0845d034e) (w 0x227c386885b0ae2 0x5041da8607099e 0x28740ad835518da 0x254c440883b0632)) (q (w 0x50c09088ab0636 0x2282090c005000e 0x25842968b310d02 0x143c6bf8edc8283) (w 0x69c3f0885b00ee 0xd5463681410e36 0x20ec18c8a1d115a 0xc6c4a988651102)))) (q (q (q (w 0x484002814310b2 0xb4413b89988283 0x22ac0a189a1143a 0x3cc0b241b18282) (w 0xe140e2887704ef 0x1fc3d387250716 0xb4458883d91cf2 0xc644d08a1d18da)) (q (w 0x4fc5c9831b0bd6 0x22ac0d888ad14fe 0x140a181210282 0x227c03f89c68243) (w 0x32fc6e488a10e12 0x143c29a853b0a7e 0xb445ac85eb0cde 0x16e42ba80050bb2))) (q (q (w 0x26ac44f4141914a 0x1e3412a8e6100ae 0x37ac587870f15f2 0x22942dc822d1142) (w 0xf6c0ad8d048363 0x14b629d8eb31726 0x189415fc2bf0155 0x1f8424b807718be)) (q (w 0x14b40d882c1059e 0x22ac4a984131076 0x287411686470282 0x229400281431342) (w 0x116415f41418242 0x216c03b8c5f0c4a 0xb0416787e1092e 0x265404641b1800a))))) (q (q (q (q (w 0x57c017408d8c7e 0x10bc21984370ae6 0x2a44148861f040e 0x227c0e78d2682bf) (w 0x81e24b84910fc2 0x57c21981630ae5 0x6c41038a910c3e 0x16e418d89531076)) (q (w 0x28741ab808d0bd6 0x22b432589a10286 0x219c09088a50282 0x268450e8357011a) (w 0x192c09088a50286 0x3a4a046c141115a 0x186a090c7c10efe 0xd74515414195aa))) (q (q (w 0x241a0b1c8ad02bf 0x188448f41b187ca 0x7146b842078c96 0x398c38d429183ee) (w 0xd544528383045a 0xb3c50e834310ca 0x207c0e281fb0fc2 0x122c4408e370ae6)) (q (w 0x1f8222cc1430636 0x1c344f084df05a6 0xa446708573113e 0xb4e45589a10bb2) (w 0x21dc54a86350ce9 0x1164169452d8bb2 0x2612169c8a1115a 0x22ac44f861f10ca)))) (q (q (q (w 0x1924088852d16ea 0x50c50e81c706aa 0x10b4219881f1142 0x37241698ed70a0a) (w 0x14d429d853f1076 0xb4e28788ad0a86 0xecc1fb8ba3113d 0x14140888451147a)) (q (w 0x3b7441d85570f9e 0x143c04685411662 0x12e427d8ed70cc2 0x50c50e82d30c82) (w 0x14e47708dc8811b 0x143c27d808d1142 0x143c76e408d85a6 0x19c1b2445985a6))) (q (q (w 0x2b0c6e487e10a66 0x227c22e848b092e 0x26d444085730d56 0x2360fb808d0636) (w 0x143c10385411075 0xb4c22c808d1156 0x1c62046c143143a 0x56c26a42d3859e)) (q (w 0x176443b814086cb 0x7dc3f0881f05aa 0x22ac046856d03f6 0x1886226866e88b3) (w 0x140c5be8dc9115a 0x15c450b845d084e 0x170c14882d106aa 0x150441d89a1143a)))))) (q (q (q (q (q (w 0x22ac04681430bb2 0x4743d1429188b2 0x17ac1168c4e88b3 0x234622866f114a) (w 0x4441aa831b1102 0x287414889531076 0x1c6445645418286 0xb3c4a9883b0a82)) (q (w 0x2204046885b0fc2 0x22922a0c2910636 0x1c5c48982230b56 0x22041678ac300ce) (w 0x187c2198a908d03 0x1a0444f84910ad2 0x1c6c4b086650bd6 0xb3c321864b0716))) (q (q (w 0xd9468246819102 0x12bc20983da86cb 0xd94384c4d1188a 0x15044508681115a) (w 0x1f8450e81cf06aa 0xc6c4a9885b1076 0x23604681430522 0x1782148c12708b1)) (q (w 0xaf413d4365917a 0x4cc0968e3c88b3 0x4d418e454189aa 0x1ce434c46818246) (w 0x15d42df85a10e2f 0x11fc2458dc88e33 0x216e0f98b6a8e73 0x15b42b9853313c1)))) (q (q (q (w 0x34bc2828dc892a7 0x254e0fc89530a06 0x1f844a98dbf103d 0x237a4cac5d908e6) (w 0x21dc6f28b631372 0x11cc3f08953103e 0x23440085d90e1a 0x26242b649b987be)) (q (w 0x14f40f68b6d17f2 0x285e29d87089313 0x1c340ab88c507dd 0x1c7c52186b509da) (w 0x1940ef83df0716 0x23440089530fc2 0x23164c4883b06ba 0x263c6088d770d89))) (q (q (w 0x1acc38f846908c2 0x1c340ab8a450db2 0x2264321810109da 0xb2c1628881062e) (w 0xf7c453889b059e 0x234400806503be 0x262441d88c506ba 0x285c45689530fc2)) (q (w 0x1961ef89b91156 0x15b42b985330e71 0x1ce442d87e08597 0x1c044408ec9059e) (w 0x1c9441d8317026a 0x2c5c3e3835d1132 0x21dc0eb8ba11456 0x285c4568065103e))))) (q (q (q (q (w 0x23440089b91156 0x1a2c359406587be 0x1764218883b1a1e 0x1a41d184ed0b82) (w 0x36f2230c4730fc2 0x118422e8d870e6a 0x22ac2e083df0bb2 0x23440084ed10ca)) (q (w 0x26544504461848a 0x200443288ab08c2 0x1944504461811a 0x1704230888101ea) (w 0x118643288ab114e 0x13441e483cd0659 0x183c76647018a76 0x290239ac89f079a))) (q (q (w 0xa6422c485b8396 0xa6619486270c4a 0x278c3bf83e112ed 0xf862ba87bb0f82) (w 0x176422cc5b5180d 0x262624e8990918b 0xed41e685e11149 0x8543db805e932b)) (q (w 0x1ede43288a480bf 0x3d42e085b71bf1 0x379458249b9914e 0x20044508a0d093a) (w 0x227c3868698942f 0x2a2a51ec3b5079a 0x2c2a520c50f0a32 0x192c55c41218242)))) (q (q (q (w 0x2ae631b8c3c9517 0x17642e08aaf156e 0x19256ac3df0e1a 0x2202585c89f1586) (w 0xef46b04b0f81ea 0x2d0c57a895c96b3 0x2d0e14884d695eb 0x32a25b3c54b09a9)) (q (w 0x116c15f4b6b9d16 0x18402d867e857f 0x9c01e8d5a88b7 0x12c425684c31242) (w 0x1dbc3b6898f1262 0x2dd624e85190aba 0x273e4e7851b1075 0x25ba4e0c5211381))) (q (q (w 0x227c16a85c10bb2 0x278423d88ab0fc2 0x109c22e8dc90e72 0x127451349e18c96) (w 0x278428188771bca 0x54a4f0c64b011a 0x75c32d87c70d76 0x207c43b8de501ee)) (q (w 0x234400850309aa 0x3a246e44a278c96 0x3b5c4f088a1144e 0x13b444f49e1884e) (w 0x26544554a2788f6 0x227c3dd8d0513c6 0x134443b84ed0cb6 0x3b5c5138dc90a06))))))))) (q (q (q (q (q (q (q (q (w 0x2344008567084e 0x278450689e10c96 0x276c32d4995811a 0x22641ba883b0206) (w 0x228c046880110da 0x277c3e2874d1262 0x1f824f0c49d0962 0x341424988ab0712)) (q (w 0x19cc1a588770ace 0x75c76b8995115a 0x2344008503103e 0x17042ec8b628acf) (w 0x2094432870d1156 0x1f144f08567113e 0x379424e84b113be 0x140c3398a0d10ee))) (q (q (w 0x2654456808d1dae 0x22624f0c4b91146 0x40c084883b06ea 0x27843108dc8944f) (w 0x265445684271dae 0x112449746219146 0xf7c2308c1693c3 0x11842b3889e88c3)) (q (w 0x27846e484af1952 0x265445686211142 0x11862138ed71146 0x195c4bb863b0afd) (w 0x24f44f18b570612 0x1dbc3b68713131e 0x159e32385650ef2 0x26842dc85a31319)))) (q (q (q (w 0x7942b384eb1002 0x3b4c24a88990fc2 0x11741e688a5065a 0x19cc1a5841108c2) (w 0x135407b866f0bd6 0x159e65483b51dae 0x159c24c8c45182d 0x109c76b84af1952)) (q (w 0x159e20884610ab2 0x1c4c49e8b570cad 0x192426487630eb6 0xdd40f189ce8aff) (w 0x15fe2bf8899143a 0x3dc6bf8a271001 0x142426e849d0afe 0x126c2ec83f51a16))) (q (q (w 0x216443288ab0932 0x15642138ed708ba 0x1bca24dc3b508c2 0xe2c5f38bf1058a) (w 0x1c9449e8c9f080a 0x1de43b785170a13 0x12742d1c565127e 0x12543f081e509ba)) (q (w 0x229419683d70c8a 0x229c44d83b50936 0x13c4208846108ba 0x228476b86730696) (w 0x7942d143d78ace 0x23a4587449b893a 0x1f8424a889f0b6e 0x229419686450936))))) (q (q (q (q (w 0x118422e88a71136 0x19cc1a584f10822 0xc6c400449b9dae 0x226463681090b47) (w 0x188668585af061e 0x22ac24c85d90afe 0x109c22e849b10ca 0x19cc20884610ab2)) (q (w 0x228424e83d71dae 0x35b4385449b8ace 0x22644208305073a 0x16bc111830f047e) (w 0x219424c8d0b0c42 0xd2c2308559084e 0x14243b7423f893a 0x1f840f285650ef2))) (q (q (w 0x209419683c1092a 0x226c24d823f114a 0x1044230845d114e 0x19bc15e834b09e2) (w 0x159c4508ed70ce6 0x159c45084dd07ae 0x78c059423f88c2 0xaf61ab8c528167)) (q (w 0x30d434b85db0f29 0x111c1558be70cae 0x68448e86690c7e 0x1db4365893d12c2) (w 0xd742b087790ede 0x36c20d0c64b0a42 0xc140ab86650542 0x1aec4b0838b1776)))) (q (q (q (w 0x1de43b687250e26 0xd0419a84eb1892 0xd5c3218b170032 0x4d40968899082a) (w 0x135407b81a11076 0x2164453889b095e 0x192c2788ed708ba 0x11840f1823f115a)) (q (w 0x14643208d568557 0x2e459a8314861f 0xc3c07b81bd0386 0x24c44b0891d0696) (w 0x1eb43b688991076 0x146427285610bba 0x78c15588a10c82 0x10442308ed708ba))) (q (q (w 0x8fc456864b09fa 0x200428c8a1a8173 0x20ea0dec76d12c2 0x135407b81230342) (w 0x70e27888a71136 0x228428c81bd0ac1 0x22820dec8010386 0x2dd20e1c4dd12be)) (q (w 0x70c4af88a10c82 0x6f40ee81d31076 0x8fc45680b91002 0x141c2308ed708ba) (w 0x2e62308559084e 0xe2a0dec4110a0d 0x190c15e8a450542 0x4d4400889906ae)))))) (q (q (q (q (q (w 0x3dc0d0883b12be 0x192c27888a71136 0x25843bc87250ee2 0x20ea0e1c5650eda) (w 0x78c0e9880112be 0x2d4c31d8992847f 0x192c1ab82bd0612 0xea426d42a18c8e)) (q (w 0x278c493859b180e 0x15d42da871b0e3a 0xc3e5fb8ca28557 0x37221e0c5471075) (w 0x1e8a1ebc5470a9a 0x48c69b4415825a 0x11864a682bc888f 0x1e02218c4930861))) (q (q (w 0x302c4524499880e 0x13f61cf84ac8937 0x2fa283c5f90ccd 0x7ac735406f80de) (w 0x147422f855c8a13 0x1e603c8bc48ac3 0x159e2b880b90ad9 0x15fe07288db0959)) (q (w 0x38022fcc54b095d 0xe845f385a10bca 0x249c49e89e3180e 0x191c2db876f0eda) (w 0x3a443ce46218aea 0x16dc40385d90d2f 0x1e5643b8b168f03 0x1b442c586990435)))) (q (q (q (w 0xcd437689271486 0xa242fb876f0ee2 0x250c642855f14a6 0x15d431f81e30c96) (w 0x4cc20a46d189de 0x20ec0f588768267 0x10560e2855f0a42 0x2fa3d6c521188d)) (q (w 0x14e46e448078092 0x324c67648418a66 0x301c2c586991872 0x1aec49387370ef2) (w 0x15d42db86b30d6e 0x2ae15d80aa8b17 0x304a15dc3571319 0x18543ce8927127a))) (q (q (w 0x185a35bc5d90b82 0x17b434bc5b50d2e 0x135c06a819491b7 0xa3c157493f92f6) (w 0x122403842af8652 0x202c06f882880e3 0x17ee2c785fa929b 0x3e607c80ff0cfd)) (q (w 0x21ea07fc40f0e91 0x2c545d5423d847a 0x216c0e58b14881f 0x1fb40e788468e93) (w 0x293c0758aa4839f 0x23dc24e872c90b7 0x28fc4d2487b9062 0x37bc683497b94f6))))) (q (q (q (q (w 0x1c946cb87d3070a 0x192c3b1875b0efa 0xaf430980f49327 0x1eec38989611046) (w 0x192c4cc8b190f8e 0x265624f84f88c27 0x100230dc2cf0c35 0x37c0ea49cf890e)) (q (w 0x27860fc8d1c83ab 0xe8c5f8821b0d59 0x15fc25b4a1b927a 0xe1414186588aff) (w 0x206c25942838682 0x138459d83049037 0x24a513c49d0212 0x151c4af40938516))) (q (q (w 0x257e0fa8aec8517 0x39da252c6450949 0xf4c22b4a3f89d2 0x293e2748adc88af) (w 0xa624c1c5bf1305 0x13a427e4299855e 0x216e1a3885a89fb 0x1c1a2e6c5cd1845)) (q (w 0x7ac5c7470785ce 0xe4e3248392954b 0xf2a11eceb10479 0x13744c443cb880e) (w 0x1ab61d186ac9313 0xb9256ec5b91d81 0x19045ce42e5859e 0x2c3e3238dfa95db)))) (q (q (q (w 0x2bba58ac6471bf9 0x16e42d34aef859e 0xf862db83e08b4f 0xc3a0a0c3430281) (w 0x34d41a4430f8c8e 0xa062dc82808693 0x2bd259dc0e11d51 0x2f8c2b14af589c2)) (q (w 0x6860e981a08ac7 0x39d208ac8050229 0x7b46ea4b758c92 0x14dc2b74b8f9bca) (w 0x36dc202456f8a06 0x3f40848d8b05e2 0x17441338caf020e 0x3f66c584050b96))) (q (q (w 0x141a133c9fb1521 0x110c3cc84050a46 0x110e53288fa85e3 0x3582283c64d0cb5) (w 0x172e0ac8157020a 0x1474289840508b6 0x1a246b08b548a27 0x1862e5806100b6)) (q (w 0xb9c1438a231449 0x9c5e68685067a 0x44c085898f095a 0x1b244c8897f0ede) (w 0xba013c4dd093a 0x1094195819b0526 0x2fbc128410b884e 0x1c604d8070850f))))))) (q (q (q (q (q (q (w 0x22222e5c50313fd 0x272417f82130636 0x281c52a46c9867a 0xcf418c82131166) (w 0x1e6644f864b1112 0x39c270849d160d 0x1654662886c93f7 0xe2a2cac6490b2e)) (q (w 0xe3c6138d4b1d6a 0x1c942708e35128a 0xb9c70849458d76 0xd2c45986c90c92) (w 0x1b2644f8b4904e2 0x344c054849711d5 0x10444f980b7001a 0x15b407b84270a16))) (q (q (w 0x23b42a186c90ae2 0x222444f80eb0f32 0x36413880903e2 0x23844df879911d9) (w 0x29ba006c809001a 0x142a054c361045a 0x109c2b840b79d92 0x3a2c26843618ada)) (q (w 0x1c4c3e88460884f 0x11861ab87910f1a 0x359a364c2e71509 0x18dc5e147998b8a) (w 0x9de03f82768fa3 0x27ce1fb842d18e5 0x272455a80e30e0d 0x1c3c3c68af90e16)))) (q (q (q (w 0x2bac4c147078616 0x18e45814983893a 0x84c64d8e7f0eae 0xa24ffc4ed01ce) (w 0x27f43414029814e 0x31c40f9807b14df 0x18e44eb4aeb8922 0x140c28049d393a6)) (q (w 0x17f467349d782e6 0x362c61987569607 0x5541248ac8960f 0x2a743b186bb0d2a) (w 0x127408480e71242 0x31b254ec2e70c92 0xeac64e4ac987b2 0xf0c0898b4c96ab))) (q (q (w 0x2c242b24b4d8c92 0x2e762a486729613 0x2e4a3f8c3cd0fe1 0x1c5c4bb4ba3823a) (w 0x18fc2e285f50772 0x1c5e31b8aae8773 0x27fc45043a18742 0x2d41428094978b)) (q (w 0xe601d8039049e 0x362c02c80411c69 0x35ca020c0e51ac2 0xa9c02084b1160e) (w 0x1b1461382590546 0x13940f184050dde 0x1062888517093a 0x25144568a991131))))) (q (q (q (q (w 0x2f9c41d850f0a32 0x1dbc3e2863d19d6 0x229c3ab898f13be 0x139469c81e31136) (w 0x37da04ac8a1093a 0x1cfc48c88a51cf2 0x5a449887a109f2 0xaa43b7876d0ee6)) (q (w 0x9642af88ad06b2 0x309c35e8d5d1c1e 0x38d41c7867f0de2 0x229c39286bb17e2) (w 0x38404a81e31136 0x139425880e501b6 0x2d64508be7093a 0x96436282a91cf1))) (q (q (w 0x311439188ab17e2 0x309c71a88a50d72 0x1014377867f1b52 0x145c2888d5d115a) (w 0x1e9c675850f0a32 0x2f9c05a87630ef2 0x2540f1889b114e 0x139425880e501b6)) (q (w 0x33aa05ac8a1093a 0x1aec3ba8e351c0e 0x39405a87c70f8a 0x226c45384b101b6) (w 0x228424e84e503c6 0x35840a940b5812a 0x145c28884c1080a 0x38d46758be70082)))) (q (q (q (w 0x1aec3b787c517e2 0x1d5c4c789df0e4a 0x226c4538095016a 0x10645084e503c6) (w 0xd3404aced31131 0x1c946088387115a 0x2d619a8be70f8e 0xb241a085e51199)) (q (w 0xd4c04a88ac82d3 0xb0c0f182591c1e 0x160463286f6812b 0x55c12782550072) (w 0x3846b08059044e 0x33ac624843d17fa 0x1ad43548775195a 0x263c49e8c9f0dc2))) (q (q (w 0x1c7438f87210e46 0x1a9c37982c3012a 0x5a4275889b114e 0xe60f18041016a) (w 0x1662af8511176d 0x17a204ac49113dd 0x157a113c29b086e 0x736287854f039a)) (q (w 0xcd41a88d091b55 0x16ac1118250849f 0x1e844528e790bd6 0x1f1c3e1896d0dce) (w 0x170c3f3820f0682 0x7746b842518c96 0xf44634429b903e 0x21c40468800854f)))))) (q (q (q (q (q (w 0x1e7c51f8a431146 0x17642e1861d0f3a 0x17642e1868a8587 0x39e221bc4ed06b3) (w 0x1e74540869916ee 0xb442e186df0e66 0x234400843709da 0x1c34161846f1146)) (q (w 0x2bba161c2d1113e 0x40c45684cb1862 0x7e441d87e110f2 0x228440081c503da) (w 0x103221bc057076a 0x2bec57783350682 0x77c2028d8b081e 0x22b2206c2d108ca))) (q (q (w 0x1e8c70c8ce1106a 0x10dc20687e100f6 0xfdc20083d100ae 0x228402088a30796) (w 0xd641ce83ab19de 0xb44307889b114e 0x3194400845d0586 0x249c49e8bf50bb2)) (q (w 0x1c0439a43598b86 0x183c50684eb1146 0xe3a206c80107be 0x1cbc25883c7020e) (w 0x1bc424e8641133a 0x17cc45087c10de6 0x1cd4128824f106a 0x170c44d88a7115a)))) (q (q (q (w 0xb0c1ef82d10bb2 0x17ac452813f114a 0x1d6c3ce82d11cf2 0x36fc40f83590dbe) (w 0xb0c2ec8801081a 0x276c59f4107914a 0x3164256875b13be 0xe7407b84dd093a)) (q (w 0x10046bf88a1076a 0x315c15387f107fe 0x228c23a829b0fc2 0x216422e8107011a) (w 0xb0c1ef85d90b86 0x257c08f4107914a 0x10040b2883b0172 0x307c0e987e101b2))) (q (q (w 0x2b6c66c84b1038a 0x18743ce898f07be 0x1fc4a78254823f 0xff444c805700e6) (w 0x22841e68b5b10a6 0x19541ce811f09ba 0xa6c32f8633065e 0xb0c04688a312de)) (q (w 0x24f449387a70dce 0x170c168861d0f3a 0x78c624411f8bb2 0x72c5e88ed4849f) (w 0x83c18e82711076 0x229c5be88d7115a 0x1c943ce82451136 0x93c45187a70d76))))) (q (q (q (q (w 0x18743d287751002 0x10342ec85c305a2 0x22941618107023e 0x39e42f886f2820f) (w 0x193c32685c30722 0xa6e62d8a1c823f 0x50c08385750f1a 0x315c1ce83f9076a)) (q (w 0x11bc44f845d13da 0x228c2e185d91b7a 0xd0408f42a7811a 0xa9c3e18ab70cbe) (w 0x118c1688107114e 0x228c2e185d91b7a 0xdc035411f811a 0x169c62d8255042a))) (q (q (w 0x1a8c50e8575045a 0x278c3e18c65080a 0x1e143bd8b830dce 0x11ac237811f180e) (w 0x229c6de89ed08c6 0x50c08385c31136 0x176404688a305a2 0xf8c1fe889e823f)) (q (w 0x316c12a83b500ae 0x301c1ce8a1d045a 0x1e6c373892713c6 0xb4408f87a70f3a) (w 0x15d42ec85c30286 0x218c6ab411f820e 0x9a437886ed01f2 0x10741c6838b066a)))) (q (q (q (w 0x159c2a1883a81f3 0x3192153c1c50396 0xcd43ad86c5127a 0x3e620e838d01f2) (w 0x36cc20e8c650d89 0x3e438e893d0587 0x17c4114859c81f3 0x20045068d0e8453)) (q (w 0x2a5c2d043599142 0x15c03182490fc2 0xe2c19a826906b2 0x1e9c39286bb071a) (w 0x229c07c861d1252 0x47c40085d91136 0x8a425282d1113e 0x41c2ba88a10c8a))) (q (q (w 0x3b1437740f98b86 0x224c6ca8c650882 0x219c426863f174e 0x229c32582510bc2) (w 0x163c2ec860f1136 0xb0a124c2d1020e 0x39e410785ef0be2 0x24f43cd8d011b7a)) (q (w 0x170c3c489e3124e 0x2d7a128c2d10bb2 0x9f4107836d06e6 0x10445182a701f2) (w 0xc7418088591da6 0x94412488ad048a 0x47c40082d100be 0x41c2e185d90aea)))))))) (q (q (q (q (q (q (w 0x2a1a02fc8a71136 0xe2a07cc5d918ca 0x94645182a7184a 0x226c45386f301f2) (w 0xb4408f8801115a 0x15c0e282b081f3 0x36045d5808f0fc2 0x83c1a0828d18f6)) (q (w 0x11746d980f904fa 0x1b9c3ce87c31b7a 0x2e0c2f585f10e4a 0x1a5c46d8785124e) (w 0x170c307805f180e 0x91440081070bb2 0x136a02fc2d1023e 0x319423588d10682))) (q (q (w 0x9442ec8db303c6 0x1c943ce87c31b7a 0x249c5c185eb115a 0x301c34b88db0f0a) (w 0x226c168805f073a 0x200408385d90b86 0x78c56d405f823e 0x11bc40084ef05a2)) (q (w 0x47c02f85d90b86 0xeec3868ae6811f 0xf7c2ba8e7b1142 0x41c45e824881f3) (w 0x3e427388a0841f 0xc7410788ad1cf6 0x200403485d90b86 0x41c122805f023e)))) (q (q (q (w 0x293202fc08f1146 0x179438c80db01ca 0x3e43228983011f 0x228443288a5104a) (w 0x171444d88a71cf6 0x13b41ef870d00d2 0x91418e805f1156 0x23c57340f98286)) (q (w 0x226c453870d1306 0x15d403485c507be 0xf7c27388250c8a 0x263c2bf408f8b1e) (w 0x1c642f18733045e 0x1a42e28ae70d32 0x1b62083c4ed0aea 0x72c1678c2708f2))) (q (q (w 0x3dc20d883b0e92 0x134426b88410a7a 0x13b41dc8107076a 0x18fc04788a10e1a) (w 0x1a42e283df114e 0x3e4456805f0ab2 0x36046bb8e16811f 0x1f34373898f1502)) (q (w 0x13b403485c50faa 0x3a1c3728d80820f 0x337c6b0835b0d8a 0x88c08382f10cca) (w 0x17142d485af0bd6 0xef41da864b00d2 0x229402f889b114e 0x83e2f18906820f))))) (q (q (q (q (w 0x2a7c26480e501f9 0x263c49e89311aee 0x41c34c87330e62 0x83c1ef870d1136) (w 0x190432584ed093a 0x1a6449984c281fb 0x190407e83b70a52 0x13b403288a1093a)) (q (w 0x3e4456808f0e1a 0x22b2047c5c507be 0x13242878641188a 0x192c15e40f9898a) (w 0x16c42d688ad0bd6 0x1d6c3e684c9076a 0x139c1ef8ab081fb 0x42411180fd131e))) (q (q (w 0x41e27388990c92 0x1772124c05f1155 0xc72128c4e50a32 0xa360a18269848a) (w 0x42449b8da5144d 0x2eb445642b18c92 0x9c28782510587 0x4240f185591676)) (q (w 0x226c45388990c92 0x16401a891a86b3 0x139437686f30cfe 0xcd4176867486db) (w 0x33a467d871a86e7 0xb1c119823104b2 0x36c07282b106da 0x9c58280e90a2e)))) (q (q (q (w 0x13942ac849d1676 0x19240f183730166 0x3a8402c42b18212 0x1c8c118836d8eea) (w 0x4241638259135a 0x8c60f184e50c92 0x1924084836d0e45 0x2914158425989ca)) (q (w 0x363437980590ee2 0x78c1b984e5051a 0x226411881090c92 0x96202cc8a71136) (w 0x16438d871f1a8a 0x226c45384e503c6 0x289a02cc8990212 0x4240ab8035006e))) (q (q (w 0xfc58942318c92 0x24d449883050612 0x42432482310d62 0x8e42cb80f48463) (w 0xb1c26486ed0dae 0xc246c6838b0c76 0x24d44988723060a 0x220445386b10d72)) (q (w 0x8e212cc64906e6 0x1a7c36b806d0776 0xac616a82c70dda 0x1c7449a893d0805) (w 0xdcc158838b0e36 0x96474f81570c92 0x42414688a70462 0xc22158c3411132)))))) (q (q (q (q (q (w 0x192449a89311626 0x2a0c5358bb886db 0x1b5c33f806d0472 0xb5416386ed0d3e) (w 0xac41b6871b0716 0x55c32483731136 0x229c11882591d3e 0xd0444c8109051a)) (q (w 0xb1c1c786f08563 0x226c1a082b1135a 0x9640a9864906e6 0x42414688a70462) (w 0x141c20242599132 0xdb449e85df0882 0x1c747508a951796 0x19d41c386350e36))) (q (q (w 0x226c453823104b2 0x8c644c86490212 0xc146f789471b25 0x966325893512c2) (w 0x50c25c8a0d0461 0x17744c984c88463 0x1924084849d09c2 0x124c1ff83b50563)) (q (w 0x226444d88a7010a 0x164451828d1102 0xe4611881df0fc2 0xf9c2028b5902a9) (w 0x148c07a82b11246 0x227c27385dd0a52 0x42444d88a70722 0xe0414688811132)))) (q (q (q (w 0x1d3435887bb0462 0x10c44dc889e8563 0x283424e8d68876f 0xac444f893104b2) (w 0xe041db88ad0722 0x12e445383350682 0x226432481090286 0x164451828d1102)) (q (w 0x72c41d81df0fc2 0x229c08486130462 0x96644c828d1102 0x220412c83b71159) (w 0x1f8402c88a3051a 0x8c40e5883b03be 0x96618b88808463 0x234400823100be))) (q (q (w 0xc5c5a088988463 0x2202118c2310696 0x8c6118828d80be 0xac625c808d1419) (w 0x1c4c2c987d50579 0x12742ca8305144e 0xe061ab86490212 0x17241de8d611d0d)) (q (w 0x1f5417886ef0f26 0x1c2c38887131b2e 0x365c39343918c96 0x88c01f80fd020e) (w 0x91444d8391060a 0x1924084849d1156 0x1774291852906ae 0x22643258381114a))))) (q (q (q (q (w 0x361207ec8a701ea 0xc2417882bd05da 0x1c4c6cb87d30506 0x1d6c3be871b0f76) (w 0x3e41b68a270ec6 0x14a41c088a501fa 0x226c32585dd06ae 0x127411888ab0562)) (q (w 0x200408488a701ea 0x3e644c8649011a 0x3e445682311bed 0x19fc1c78e1e81fb) (w 0xc0c14186ed0de2 0x164437a82ef05da 0x24f44c782350466 0x20ec5bf85a4820f))) (q (q (w 0xc2c655834b0c72 0x2c441844283860a 0x229414181070c6a 0x1c4c35d878d01fa) (w 0x1d8c3ad875f0e4a 0x1274158889b10da 0x200408488a701ea 0x22b444c8649011a)) (q (w 0x97c67a40fd81f2 0x12444d588d3020f 0x8c4455858f104a 0x8c445587b7076a) (w 0xc5c07c88ad01fa 0xcd40ef8a2a81f3 0xb7c16d40fd86a2 0x17ac63c8daa8507)))) (q (w 0xa0c31386250bae 0xd4407e87e1092e 0x200442c831f066a 0x192c11888ab011a) (w 0x2194456808f0c82 0x8c4455808d1002 0x47c0f91102 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,68009456807644533940092952),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,2393586805839145116034124304613404),(20,62871780459304331032797317),(28,123616797563157093816803353),(32,963823650061230105),(35,126455716831369),(38,631418941572030865646854316182),(39,1035941177416278159),(40,1040440377788924055),(42,896320791733518471),(44,55010294193523282579718169),(47,7583727657),(48,1012719580189769844942967144473),(50,1013428120638267444),(55,62870046294220767264604295),(56,61964864567030738534408327),(60,62870636635070971340005509),(69,900812294652559497),(70,15100747828),(71,1040455214819778612),(72,3025536261660141035525),(73,1207024624592855044),(74,9408924968810615922841),(80,515042602433362833698198765704),(84,4685981958108659228713),(85,927846537203146886),(87,92915846938711),(89,262472607989657013525521047569),(90,118201459834912),(91,8302030246898138579094),(92,14832771124),(95,62870046294216368882516103),(96,1085481323140268168),(98,38219645829515324900525405569062936712),(102,10404224882845128286229),(104,1531272253495500819),(116,7583670304),(119,15717068780756244143063044),(122,761166618121920564),(124,123706400235572),(127,131951194325124),(131,8892393616748611707017),(133,517520899773209454754848112773),(138,51509978373943148108802538778958929926),(140,9371662145907978174590),(141,9371635123209427206198),(143,84120223252521),(144,486445941273591881),(146,4353679328514568093727),(152,9371770235597569949822),(153,968361341193584692),(159,17114710247),(160,59376849362961),(166,127006949040225),(175,69823015157791),(177,1143947294190862367),(180,3020234784),(184,1491011),(186,986374640124461203),(187,6509994009),(188,1720444883154165815),(189,465557787601704166824149251151514151567364),(190,18610368442077862137924355328336510980),(191,968354193227153521),(192,1720444884228038750),(193,8302034745000006516893),(200,1441221703773708313),(204,7564052382712138514580),(208,314468810091780095748518174742),(210,1441184869798633497),(211,1441185968370737169),(212,62870636590030026458628232),(214,67405731727066671241920652),(215,1441205211233746973),(216,486445940266909769),(218,8191345248066774179987),(222,123160135065804),(225,2475680840116387255840313807543438796694847520),(228,84628054184645643940839441),(230,871586864906124330265435602969),(231,1008893187614048289),(232,25502253109),(234,84628054238687739957616648),(240,130869799037973216689831953),(256,1842008535035191302),(257,6937081795587674552772274896429138),(258,28992069692),(259,572019281391706143),(260,1335320),(263,549487538554380361),(269,10773132750418941878276),(271,126456656355462),(272,6494028626001543626884),(275,1941645),(276,886400735609443500039457857577),(277,217903744076398367667885776903),(280,123702642139188),(283,262460819745340580137078677510),(284,10847144907794660253702),(285,1008916274136948761),(286,8302034750495014518941),(287,999917321286221857),(288,1035923583082487942),(289,1035927981531652230),(291,175926021627952),(292,16106553385),(293,3210062270084858396703),(295,193520556703769),(296,572010484828921881),(300,12281348136),(301,14429773959),(305,122113314269304002955354144),(307,132507124760773),(308,12215058473),(311,105015575683230),(312,140202833535135),(314,1148541614803312848),(315,7416311779893550694533),(316,999917328065290399),(317,102266259734690),(320,130879428319478573242425385),(323,51513588722093454341494791137673920548),(325,120410952949913),(326,11275214900),(328,968358042658701364),(330,6383316631413488566420),(332,1085481872224919714),(333,886396504000112927620362215448),(334,1013431426018992285),(335,108202661146027513818218537),(336,4650225376860451076710375304067596226067267606),(339,1148541603527532569),(341,53337666935010073973435462822287327276),(342,72846303959899097588367494),(343,105016045478050),(344,123701031526452),(346,209462871343172),(347,945889557857612048679974879311),(349,11806488217656794357777),(350,1720444884832075831),(351,131402243891334),(353,122054246916148),(357,8892344074404871012404),(361,572004984183578641),(363,4169401058205624664096),(370,31435318121604709032820753),(376,555404296027928509472026128070190513619010),(377,486437143771160636),(381,31435687178092720689545236),(382,396349756114501652),(386,1396149973036613654),(390,819741999438700567),(391,886458763716739102561779728391),(400,572010484829069367),(402,1270082716897075218),(403,124826092160020613624643610),(405,8117342099539577962636),(406,1148549861811667150),(409,122113314174696520581120029),(415,38386863030895450540728340),(420,69521167628600769326006420),(423,1783483730783207455),(428,6715051739827115819033),(431,1148541614802854045),(432,123709957972128),(434,69826572509254),(435,38386641791573103357632543),(436,1013420430231478408),(437,860288145685758111),(438,124824837894019089818902550),(440,140202632405191),(441,4353710857011635421206),(443,1148522919883980959),(444,486445388296265769),(446,69825498636358),(452,508940846780121105),(455,1823994134646661126),(457,1012738318761402366118972284932),(458,10921269704093625294884),(459,13208440776058102145091),(460,887298196832829572),(461,896305396087570564),(464,13135613061535017574473),(466,32039854985041848588976134),(467,31132533394996425799409705),(471,13691846853),(472,13423386756),(473,13691822212),(479,567645488522145479256033181196577579008004),(480,1004423127855693854),(482,59489565169092874325779411905010057288),(485,127007553347785),(490,15503908999),(491,1004420928095117364),(492,963883583378350214),(493,1035941177416278150),(494,1035945575865442438),(496,115154538245350163896475721),(498,554002134774513737),(509,1085494516004143158),(514,15053020595190753755202),(516,923326993851793540),(521,140203907621071),(522,871558452271274994213931425844),(523,2576128492272046993798198600974340),(524,119860593524899),(527,108210667303198422796197920),(528,421967749342159458715783104809592705564676),(529,8486470657788112715910),(531,1035949974515990728),(532,132507124736176),(536,1148541613527785617),(541,1085467574210969654),(543,108203214755541699263078479),(545,107602884456835000595554345),(547,7933005262641651941521),(551,936859236700594329),(555,15503909071),(556,1603343596999467076),(557,14647043593583743614985),(560,13245334266954702577686),(563,262472608026582029068415524889),(569,62127306121233),(571,7140240110045289778692634691502096),(588,1144037465621373086),(589,1071974922303881268),(593,436899197472735252),(594,13208377720715449393231),(597,1144046804959764569),(599,14899929223),(606,1441214009675595793),(620,999917328266420359),(621,279808000370424893023302664236),(625,99135754568063921825587268),(633,126456051982423),(635,127008023060630),(638,1531277205123473481),(639,72845344589573134576918664),(643,25502113852),(644,549710363957796167558068674705),(646,1013428127551529120),(649,209532476579076097262489934702406716384762699937161234),(659,519972560624373214338937947006833887903775),(662,47152460905512779712299030),(663,8892344067806862033072),(672,999917325649174660),(677,1148540514956050484),(688,12987079838376420565065),(689,1783634381123207200),(691,123709957603380),(693,4353827948402789572633),(695,1013430326641549469),(701,3984933617468998909984),(709,210278847163039404117926052391863463969374625744551961),(710,1603343596730744868),(721,11341824024),(739,1080990367828746281),(741,1013431976647172249),(742,33854018585804027250196524),(743,7181353014),(745,123156644495384),(746,262474421489161483201370275844),(749,34156176199688194714189870),(755,1085480223628460205),(756,15906472108),(764,1148536116170776628),(765,59485508672314747383504830901214847042),(771,1040449724912943272),(772,314470019017617729175188652064),(773,1144046262251274438),(774,1144045712428351662),(776,38387564016181300592812052),(781,175924612145169),(784,58654335504470251770695967488116015159),(785,1085498366040080493),(808,8892344074403931463833),(809,519972560421519405021911862392804667146284),(817,3813588059840263222847001787407899843604611144),(820,1720444884026638398),(821,1589840494832894014),(822,1441205211233746975),(826,35665599345142918205931542),(828,21761550277852453192908804),(829,31434580337419500963307552),(830,1769950938648330244),(831,1787965337157812228),(832,118208775577751),(833,1085491218744901768),(834,1823994134176776196),(835,3318039),(836,1842008532686258180),(838,229252201357332),(839,14429184023),(840,123709756727431),(841,22885007420),(842,3547445),(845,178283314408939000453610389508),(848,3318025),(853,123709823770784),(854,1878058225124319268),(855,3514653),(859,4169459600602734035004),(860,3514649),(861,3547417),(864,3318043),(865,26296424243129542303277076),(866,262470492037476332793191841836),(867,3547421),(868,2287666511357753425940),(869,3547423),(872,1416241617112322320977889122614521614309728260),(875,3252519),(877,3350823),(881,20737679420),(883,3547433),(884,14352044320389790793794),(885,132506990542897),(886,1783483730447679532),(887,14942340130748496445506),(888,1819512527466643500),(889,1842030525603495980),(892,108202919607636519910301769),(893,15532708014095745040434),(895,26598581857001062967459860),(896,1148549861476065481),(899,2393579365503675498137893143257110),(900,9408924968812025667784),(902,13422338100),(905,3547447),(906,15938536383717355175986),(907,186923621220425),(914,3547457),(916,9408924968810615922845),(917,3318087),(918,396361850742521885),(922,9371986439163458682932),(923,3481929),(924,1085491219885858868),(925,3318111),(926,756685010740740136),(927,14610298737421724516418),(928,900800198816596040),(929,1143994578694602878),(930,58830851842089),(935,463924094242054217),(936,7748194942241508022844499318915116),(938,38387896309802597393875004),(940,15503270023),(942,1396185707164639270),(944,109963377156150),(946,963850593599782998),(947,103366958002694580072947734),(948,819735405523927094),(949,1035908187637710950),(954,3514721),(955,684627416702812184),(958,3514711),(959,3449189),(960,508963387641200657),(963,3800344561397874892808),(965,3449191),(966,3481959),(970,85770430242848),(971,1008886589873487968),(972,10920801283549132300296),(976,3481969),(977,80273342496820),(980,28991914037),(981,657604719426961424),(982,12987079838376420171801),(983,32644834448724170046251033),(984,15385052969222434889769),(985,8892371098750474723463),(986,51177427936563469212387987540404125700),(988,62126433935401),(990,217895582757101217208311398420),(991,14020674040928032694296),(996,812120101642945080629511397444),(997,1013431975439237265),(1000,235851888492564),(1005,86871083065377),(1006,549487538554347580),(1010,572010484828921878),(1021,25502294069),(1022,59489605733910268203474826212166672452),(1026,548888),(1027,62871485144765414771884167),(1033,4685981958661636628553),(1037,26599393603827693777092628),(1041,1396185707164639254),(1042,1035937871297044532),(1047,2287666510258040602665),(1050,25502408817),(1051,711649014467035166),(1055,3468384250457051537439),(1056,1013432526134935604),(1061,12545173127190263799828),(1067,1085491219684122769),(1069,5906014237),(1071,1720444884026662999),(1072,2150170653798176453410861072367660),(1074,17114734823),(1076,1035946125218201747),(1077,1787965339506745350),(1078,103366404595866019574505497),(1081,14429184071),(1082,139650191056927),(1083,1278013),(1085,72543445085964418597429298),(1086,67076719362077),(1091,3210003715043230998548),(1102,169880452743188),(1108,12987079838376420630608),(1111,8437774580403684574902514461474823),(1112,12987016787980630360089),(1118,197370860937319),(1122,195720653889604),(1124,27985281084),(1127,1441205211233689625),(1129,130306088181958),(1130,2150190453584401461496005454520324),(1133,4685981960860659646512),(1134,1396163716931960851),(1135,186921875906585),(1140,56630687899689),(1146,1085491218744074273),(1151,3579091737047164387360),(1154,4686022493253950234649),(1159,1387141674136125481),(1161,314468205850073573737623715848),(1163,110506354991173),(1164,103366958043227526810714191),(1166,1720444884563509310),(1167,1720444882952577055),(1168,12618104422856315822102),(1170,38386973864501523595395092),(1171,3416421),(1173,1387141674538803225),(1174,1387141674270367769),(1175,140202162643142),(1176,3383639),(1178,3383607),(1179,217896187293743957622208512008),(1180,292180447927025258976732454934),(1181,10330568524685056933913),(1182,3416445),(1183,66498853070556997402910860),(1184,4501491996077509509200),(1185,4501491996077509509152),(1187,1720444884228038718),(1188,544759509646406076895413289100),(1189,26599578134316075467350036),(1190,7895909108658213396501),(1192,572019281995685941),(1193,1013428124195627060),(1194,28412966764657727915679769),(1195,210015244443679),(1196,11437512784544503603222),(1197,1396163716932083743),(1198,186922815791124),(1199,8117414155484079988869),(1200,3383679),(1201,3137917),(1202,69824827326495),(1203,3121461),(1204,109962504765464),(1205,1261023840260243464),(1208,4501514521223411597392),(1209,1387137825643929625),(1210,1144045712428294318),(1211,13208400242012188368966),(1212,31133086873891925379137543),(1213,38387896201705210751008823),(1214,2271904730338006202848682145497134),(1215,292183169190859650092543246358),(1216,3137889),(1218,8818579612809165349060),(1219,549468294953017369),(1220,436900846740176916),(1221,2548021),(1222,1441205211233591313),(1223,3416405),(1224,3579091737048640651284),(1226,229254483370010),(1227,118210789040287),(1228,572019279110004784),(1229,69822679785520),(1230,3449173),(1231,123709487833238),(1232,10268082216),(1233,1148536115969646727),(1234,1720444884831944759),(1235,9408852905719019782279),(1236,3137857),(1239,1445688469291827220),(1240,15237542083521692524599),(1241,4685981958109129048112),(1242,1085491220020011168),(1243,38387564223371075929227312),(1245,3246933219341406224404),(1246,175934679687200),(1247,140202162249881),(1248,4685909887870237409311),(1249,5866771764703707406471),(1250,6198831172421740118044),(1251,112713432350856),(1252,3416373),(1253,108203546823956623799140390),(1254,92369244831784),(1255,1085480223628624008),(1256,2793781),(1257,31435318306269887820234772),(1258,2924885),(1259,1013431976647188637),(1260,3579060207451256389661),(1262,1909563628957499421),(1263,3514709),(1264,8892344075504718160017),(1265,3383655),(1266,103367511405016790553796627),(1267,38387748641265069291192352),(1268,8892344063958235422865),(1269,12654939360908164898836),(1270,13577312604388730871825),(1271,1148541613997547673),(1272,123155570753576),(1273,121509995159750),(1274,8458027275215152987012968653275182),(1275,67076115308573),(1276,31133049917342388060594217),(1277,154487222607897),(1278,1013424278723928224),(1279,40135731519513),(1280,1585320401457315871),(1281,4685981958109128949792),(1282,3121509),(1283,20737638460),(1284,549472143445098516),(1285,7416311777694326096017),(1287,3246933219341406208008),(1288,26296424243129542303227924),(1289,48382538588180),(1290,109957673066548),(1291,7895909108655931523094),(1292,571990141716283430),(1293,69292500374350326670574415372821463044),(1294,3624304664),(1295,900819987542515766),(1296,900803494868099096),(1297,1819512527802261548),(1298,3579091737047298703392),(1300,3121473),(1301,69823149604896),(1302,69822679785510),(1303,257509664014224383754369138696),(1304,549486988194390045),(1305,257513593355233567821487407121),(1306,981897982156128310),(1307,549472143445213220),(1308,10330613559580409667606),(1309,86871619936289),(1310,812158489170288421571620315161),(1311,229255758487625),(1312,891782551718060084),(1313,3449161),(1314,38457077720530442905210678243435222845828932771862),(1315,3137847),(1316,38387896201690914952200230),(1317,900803498021822473),(1318,2150190453584585897409895756611588),(1319,62128917127238),(1320,27985395772),(1321,4501442454831938109472),(1322,1387141674270367780),(1323,1603349094557614116),(1324,131954817998920),(1325,4685959436814605025312),(1326,4169428079254102941764),(1327,10469187605),(1328,11437512784544503603238),(1329,188572150415428),(1330,1603338096756564009),(1331,314473646569853338256467804192),(1332,14647012062339038109700),(1334,10920940895137580785702),(1335,72846082603473813841903752),(1336,6937396204549960823244228378787895),(1337,26856408471496634866208231671424183775909734703109),(1338,13134523173381421309993),(1339,169328482099225),(1340,1148550411030225055),(1341,12617996333166656798775),(1342,131953610039350),(1343,140203236532431),(1346,2287666510258040471572),(1347,123314603042287727034376258),(1348,186922883014676),(1349,22885163121),(1350,38386973837479377417846816),(1351,309052973831569687481091805113871292156166888363278340),(1352,132507124760780),(1353,38387748699815163384758304),(1354,549498532328341536),(1357,1711554781283581972),(1358,28413003779744166194782233),(1360,108203214796074095909396553),(1361,3514697),(1362,549700692145365843257385468049),(1363,123709488029855),(1364,120410952949910),(1365,139651399532613),(1366,109962437632040),(1367,186922882973769),(1369,169880452562964),(1370,1387137825644027924),(1371,25502367857),(1372,1715930838636060740),(1373,68009715210692998229049374),(1374,5906014233),(1375,391843407708004377),(1376,196271013724220),(1377,92366023761972),(1378,77077212197062438848536726),(1379,217903744076384856869003640854),(1380,69823362217059869143662726),(1381,435582533303409925842092692377595275452448),(1382,92364882640921),(1383,549498534073352212),(1384,14021128839616258703428),(1385,114362699776135),(1386,12544335471405347446836),(1387,229254080528444),(1388,279807093712985205292776423456),(1390,3800335553099242741780),(1391,1148538865956675741),(1392,11437512780696078565407),(1393,14899929111),(1394,2531609),(1396,1387137825643986969),(1397,8892344063955752329349),(1398,38387896174683062895108121),(1399,3246906202691444326417),(1400,38386863039906499495460884),(1401,27984830493),(1402,3210062261837581459476),(1403,3210048753788418170905),(1404,3481897),(1405,2109588490735310590562870363340808),(1406,123709488226502),(1407,2287666510258040504352),(1408,123709756727494),(1409,140203907670113),(1410,3246996269736189411348),(1412,1616845598446190624),(1413,1013428127081496628),(1414,118210789040275),(1415,3837386672181757780009),(1418,572013781216305193),(1419,69823015346208),(1420,208915397484604),(1421,47152460819958130486222870),(1422,35665599345142918407307296),(1423,62870636653085369849487502),(1424,229252201357353),(1425,1400676112652476457),(1426,72845455256526777146785932),(1427,9371909852130196578344),(1428,628934294346180579468625739902),(1429,26599393626345692048302100),(1430,235299515310100),(1431,508960090112901137),(1432,210015244501047),(1433,66497893745289572331454604),(1434,113260906021007),(1435,25502294076),(1436,1441205211099373585),(1438,549492487162101789),(1441,968382781804544052),(1442,963862685005815845),(1443,572004985458630681),(1444,140202833592479),(1445,572005536691093524),(1446,2109625644049796111800782263992327),(1447,8302034752147302219932),(1448,1612345297286537254),(1449,314470321470415540720478142508),(1450,11400551746250964639785),(1451,11438129865658947002390),(1453,118210789040281),(1454,292180448849484070849815429140),(1456,4501491991128901591069),(1457,14020011941958183780372),(1458,4501473982226473787433),(1459,1148536116170899508),(1460,1085491220154278048),(1461,77077507502626044510847176),(1462,1085491219684516000),(1463,1013424279126278301),(1464,1085491219013042333),(1465,1013430327111319709),(1466,71946615459842623284027160956965863464),(1468,981897982155882520),(1469,886468435123296014099766763527),(1472,8855450585157538005193),(1473,3481957),(1474,1603389776219398180),(1475,126458199326803),(1476,1148541614467629206),(1477,812120101421584147895967621137),(1478,8855256897381701705751),(1479,1013398437045190677),(1480,13208400242012188368934),(1481,140202833797270),(1482,131951059410985),(1483,1148539962314211487),(1484,13208400238713586106406),(1485,14093884496544566927422),(1486,140202430939295),(1487,10330573045875393896468),(1488,25502408764),(1489,1148541614467260563),(1490,8855337958878606925848),(1492,1720444884563640382),(1495,761170466546966615),(1496,9408839372378203242655),(1497,968361341395042451),(1498,56493974885849681970901637778951421956),(1501,11437512784544503373843),(1502,118210788794515),(1503,26598655675502555599937556),(1504,140202162643145),(1505,235850747641876),(1506,963817604156563481),(1507,10846928735012546469897),(1508,1144034165945630846),(1511,12987016787981637361696),(1512,983009019246889179402557710361),(1513,4685909892270431633440),(1514,9371914363979785339006),(1515,11437553313092724842521),(1516,8191322730618124664967),(1517,13023973324872827199510),(1518,1080983771162443888),(1519,208915733028924),(1520,229255758544932),(1521,3113067),(1522,968387732626989206),(1523,3113019),(1524,7748791630851748451635522859499567),(1525,208915396993053),(1526,1396146124343336982),(1529,4685869359323492720695),(1531,108203214755541699262603271),(1532,8892344075503711551645),(1533,905316443028357136),(1534,841883855432537714250368622612),(1535,140202162503839),(1536,127008023060646),(1537,9371914354632258535496),(1538,1148550411634475184),(1539,1603340847951962180),(1540,11341840408),(1542,1932092624156925981),(1543,8892235975917911023752),(1544,175930383753248),(1545,14021128836867210903612),(1546,77077249216616734036140057),(1547,1035942826683719814),(1548,139648446742549),(1549,123155570753590),(1550,968378385771577503),(1551,617046480095969313),(1552,8043748802220925706402),(1555,1819512527466668073),(1556,981902380337037398),(1557,186923084349508),(1558,118210990366855),(1559,26598655698020553334112276),(1562,25502367789),(1563,115464222261428491102158895),(1565,11843381719552337100862),(1567,125732639139953822296227878),(1568,1040449725382860936),(1569,1400689309610598431),(1570,140203907670238),(1573,4685909892268619464735),(1574,62128917299273),(1576,122408425186410819356295234),(1578,122113314206249756794478624),(1579,689126064366452752),(1581,108202698242201285109932073),(1582,1603338648525807652),(1584,936861435924906117),(1585,112713431916677),(1586,25502253147),(1587,1040449725181534344),(1589,110514207260804),(1590,1040440377788924038),(1591,1085478024403624071),(1592,114362699792517),(1593,114362901143750),(1594,15237289858300710666247),(1595,169328750534692),(1598,2029358041783033126934),(1599,923348437818286213),(1600,2393581855892524201324165458083862),(1601,11437512784544772055078),(1603,1720444884563640414),(1604,77077913403047209287803025),(1605,20737564732),(1606,72845455265533977341075596),(1607,140203907211423),(1608,114362698752009),(1610,1531272257320755225),(1611,8855419053362740609158),(1612,11437512780695877181465),(1614,11400551738554248929284),(1615,27985117261),(1616,1396172513025081391),(1618,3456759802610970293228846808983953707041439748),(1619,122060220391571),(1620,140202431144134),(1623,208915397443637),(1624,122608969900183),(1625,123709487833235),(1626,1013423729102028959),(1627,4685981960860727042128),(1628,557139212270719285252192338054),(1629,4686004478307631349810),(1630,1040455223679312073),(1631,1035950524204638342),(1632,6198822165229935296552),(1633,35666890743346461774438422),(1635,4685869359321881944095),(1636,14093884496543895789647),(1637,123709487833241),(1638,756690502862307349),(1639,508963939074736181),(1640,85770430562359),(1641,4686004471159463518237),(1642,111225344855152483302244369),(1643,15089778950056423038980),(1644,4169450606599229603857),(1645,8486470657790797070470),(1646,1035946125218201734),(1648,9408920465212263964832),(1649,1144046255203590185),(1650,6198813158030546354216),(1651,15973802081),(1652,30830486416546749686530052),(1653,1585320401456857113),(1655,1040449725382860996),(1656,4685896381471549210644),(1657,10478448724796764299284),(1658,1085497267669508272),(1659,3246996269186433597460),(1660,1085494517682479270),(1662,186922882899988),(1663,186923486879764),(1664,1603343596999467044),(1665,1387137825644060713),(1666,1085491220154228896),(1667,314468810017979606455774847022),(1670,1387141674270367764),(1672,10330613578821393367060),(1673,7583735849),(1674,123709823778911),(1675,1148541613930782880),(1676,6715326496793754263686),(1677,1085491220154384585),(1679,252559716987521837668862312452),(1680,126035018231857714196570165),(1681,1387141674136125469),(1682,262463237744553761983627837444),(1684,1040449724913057928),(1685,4899381273),(1686,886400735277397600362601693191),(1687,1013428127551193233),(1688,1607818055877165076),(1689,10330573038178409824273),(1690,14430101654),(1691,7416307274094698725521),(1692,186922882973773),(1693,572010483016966175),(1694,2287666510258040471577),(1695,27985436732),(1696,126455179427894),(1697,262470492037476332792856092678),(1699,1008926177124515936),(1700,886400735277397600360252645383),(1702,5838905369),(1703,1603338097092108329),(1704,122060220588179),(1705,900812290423848985),(1706,47833655189533),(1707,12618104422856248205334),(1708,229252201357348),(1710,119687567288493311217205314),(1711,169328347856925),(1712,1842008533156143110),(1713,1148541613997940896),(1714,1531272257321115668),(1716,103366404595866019775832071),(1717,93695551328666361425813529),(1718,229254080643140),(1719,10330573038178409807889),(1721,3579037663062961340436),(1722,92368641335345),(1723,186923084349513),(1724,2150098843603384418180325745795078),(1725,56493974888330398195585319448904654869),(1726,262463237744567271133242507268),(1727,492749102924242514252317917318),(1728,1333122667326545928),(1729,1603338648525545477),(1732,2150098843603716459575852614696964),(1734,175929444253741),(1735,2292174755704676234238832587186220),(1736,22885007413),(1737,262474118076930293647676858374),(1738,1819524075560099884),(1739,1878068120729083981),(1740,108203399286036679835312166),(1741,436897548205482015),(1742,14647106643980540108804),(1743,108203214755541699262930991),(1744,1072091739620484460981048983593),(1745,571996308160204285180441149574),(1747,1387154318989631529),(1748,67963718123630520544414784668303507460),(1750,1387137825039949844),(1751,762603103169254499858438586374),(1753,25502253115),(1754,812120101089538250969568321543),(1755,1860051524471373874),(1756,684626311486185496),(1760,9371959419221405409406),(1761,1265544484197007380),(1762,1441184868859109393),(1763,56630687899670),(1764,119860593524788),(1765,981897982156013608),(1766,119687567288493311217147970),(1767,1085481872896082096),(1768,1603340847884345380),(1769,100065759117333),(1770,86871619387413),(1771,1711537187218432036),(1772,1387138925356982292),(1773,92369446215720),(1774,123155503644693),(1775,108203030288100962167349295),(1776,1603338648861311012),(1777,131951596797973),(1778,10470227989),(1779,1013398437380915216),(1780,72844643581776435227148424),(1781,1148544363179597958),(1782,169328347856941),(1783,115457101795695841719599151),(1784,1013429776953188485),(1785,831929559901757939104627621921),(1786,1085497266327330992),(1791,3579064714901120802847),(1793,125732085665565219805011990),(1794,1008892084880678937),(1796,113812943470724),(1797,186930197839892),(1798,549700692145365843807275499662),(1799,1441221702901375008),(1801,711652309847171095),(1802,59155534442660339674166709402233806884),(1804,1013431426018943123),(1805,497702676543900432483955695632),(1806,77077249176143169047486504),(1808,1441214007326662688),(1809,27985281077),(1810,396361850876764189),(1811,27985322037),(1812,1144014371513950262),(1813,69824827269151),(1814,59377185079325),(1815,12987016787981636935697),(1816,68010231796101449700802584),(1817,572010484828962871),(1819,1013430876397346969),(1820,169328482099229),(1821,10920940906132227260433),(1822,8191322731717166416004),(1823,210565000470588),(1824,1441214007192264721),(1825,10330573013989154013204),(1826,85772108308513),(1827,123155503587415),(1828,10957834391532142501929),(1829,5903647236803349586053),(1830,819740897712709653),(1831,100066027552789),(1832,109961632350229),(1833,1035913683047718933),(1834,1783520567308533806),(1835,131954817966121),(1836,89462466222551896017911816),(1837,11437512780696078508057),(1838,15975411822828426879001),(1839,1387141674270367785),(1840,13208332675371313324073),(1842,7674750865951756288016),(1843,12986944725439058878496),(1844,1387190602873348132),(1846,124826276857168573229621310),(1847,1085487370991116421),(1848,76775275615315789355589673),(1849,1144014372185038888),(1853,140202833797303),(1854,1148541614467506327),(1855,3615958195350012239892),(1856,235851150295060),(1857,4501491975733792620564),(1858,549498531724279837),(1862,1400652473152479257),(1863,123709488226505),(1866,8486484173537817460935),(1867,279252317310844960),(1868,1589819049121095685),(1869,140203236450511),(1870,7932987261437885997188),(1871,10330573015638421454853),(1873,69825498357791),(1874,4685981958109129048105),(1875,1441184868859060241),(1877,1441214007326711849),(1878,127007083225174),(1879,508963386768662564),(1883,252559716987521837670137520149),(1884,122113314206249756995805216),(1885,84628054328765230532993031),(1886,127008694264015),(1887,4353710854812477947926),(1889,5608467797629438009397),(1891,6936696433976968110220),(1892,123709756727446),(1893,1085491220154384591),(1894,1144046262251233478),(1895,1085487370454220933),(1896,140202632470711),(1903,1035875747950395433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c07c8edf1101 0x10b42818010811f 0x27cc4c28a1707ba 0x379a07ec5690cde) (w 0x141435d85730392 0x2c6c2638dc90ec6 0x40c07e850f0a6a 0x9c4452883b0c8a)) (q (w 0x12e44328413054e 0x220440084910562 0x23407c831d093a 0x23c44f82311156) (w 0x3f60f68b6e81f3 0xa0e43b8de51695 0x15bc07e8cb51b91 0x2bb441d828303da))) (q (q (w 0x127407c88ad0c96 0xac4047889f0922 0x23440082311156 0x3e62298a90811f) (w 0x1804337423189a2 0x140c1188dc88507 0x23c45088410ad2 0x23c58588a08463)) (q (w 0x39f40b1883a854f 0x714046831d0d02 0x23c45088410ace 0x17a41708cf482c7) (w 0x1c240d5826f03fa 0x226458b88ad0ce6 0x21dc05b8163062e 0x159c2b481c50462)))) (q (q (q (w 0x23c450808d1082 0x10cc0838682816f 0x31940b54107885a 0x33d437885d70d82) (w 0x30d41608bed0686 0xe2c1c38bbb033e 0x1c9438986cb127a 0x4041b987d50f9a)) (q (w 0x192c1ae86431662 0x14ec29e88ad1076 0xb2c2b481c50a1e 0x23440088a7020e) (w 0x228418b8899016e 0x3aec0be4163811e 0x34cc74f8c3517da 0xdcc1c583051776))) (q (q (w 0x1c9438986bb127a 0x1f543e681cb0202 0x143c29e8b311076 0x2284307808d1002) (w 0xd5c321864b011e 0x714282879482d7 0x22b40b585670ad2 0x1942db88a510ca)) (q (w 0x22640b1889f09da 0x2344008245062e 0x19605b808f1142 0x254c43b4163854e) (w 0x22840d383870fc2 0x23440081cb011e 0x17ac31f849a82d7 0x1c6c4b086690cce))))) (q (q (q (q (w 0x14f441d835d02d6 0x192c04788a10a1e 0x1e8c63181fc82d7 0x13546a885050d02) (w 0x22b40b585670ad2 0x58c18e8e7b185a 0x23405b80651102 0x3462032c08f1142)) (q (w 0x1a4418b85010346 0xa9c42082cb1d92 0x124424580b90e72 0x23c450808d00ca) (w 0x21dc34988de80cb 0x11cc3f08953103e 0x228404688010bb2 0x2de03288ab011e))) (q (q (w 0x14b416a89530fc1 0x1cd432188a51406 0x1c041aa8101115a 0x2dc44f83171132) (w 0x228404688010396 0x23603288ab011e 0x226438089991159 0xb540f68877062e)) (q (w 0x14f42b381f30fc2 0x23441d808f1142 0x227a046c0651156 0x22ac146808d016e) (w 0x2a2c56a406580ca 0x1174732408d8c96 0x18d43148e5c811f 0x13ac67589430ef2)))) (q (q (q (w 0x2f8461f40b783a6 0x191c2ba85b5046a 0xffc10d88a5076a 0x214367867f18ce) (w 0x39406d86e90e7e 0x3a428f85150fc2 0x13ac05b8b2f177e 0x1764122889b114e)) (q (w 0x19445181d30836 0x4cc26a416386aa 0x68e0408c6082d7 0xd940b5854f1159) (w 0x135c1e688a5076a 0x20ec0d1816b8266 0x58e18d880102c6 0x377c1a0851f0d89))) (q (q (w 0xe2456c8be718ca 0x1e743cd893d13c6 0x22942ba85b519aa 0x176444d88a7079a) (w 0xb5403288a303ca 0x50440f41a786aa 0x1d40ff817f127e 0x20ec0d389c7010e)) (q (w 0x106c2ec806502d6 0xb5421580b908ba 0x5060b184890fc2 0x136c377834118a9) (w 0x31946d9859b0bde 0x1e6c392893d13c6 0x16d466a87a70f3a 0x22941da86470aea)))))) (q (q (q (q (q (w 0x5040408c6707fa 0x10943f081e505aa 0x229c20d81630912 0x176403288a31136) (w 0x22b42a5832c8283 0xf241e688a506ca 0x58e0a0860f076a 0x1e0c4008775049d)) (q (w 0x228c2da8c070636 0x2a0d3c5d900ca 0x339c76686051952 0xe7422e81a7114a) (w 0x2040b183fd07fe 0x50430780651146 0x13442a5860a82c7 0x69e30783cd08ae))) (q (q (w 0x143c2a582071159 0x100425e8bfa840f 0x3a41b983b30556 0x35407b85010172) (w 0x30840bf84f109aa 0x81c26883b5079e 0xd540d388a50c8e 0x58c0b5883b03a6)) (q (w 0x226c42c85d90282 0x1002074c0651146 0x17a405c862704be 0x3541d9826f0a02) (w 0x152c5b386730266 0x1eb42908bda8283 0x4cc400883b09d6 0x228c1ab80f70522)))) (q (q (q (w 0x13ac2d1416380ca 0x20ec0e9816b94ce 0x58c26a8aa90a1e 0x504456864b06ae) (w 0x19445188591842 0x1e8c07488ab0602 0xf344528647079e 0x20040f18cea8283)) (q (w 0x199c3e987750636 0xd5c0b184d50a1e 0x19445188ad0c96 0x5fe1e688a50c8e) (w 0x67c06c816701ad 0xd540808bbf0d96 0x133c0e6883b0ef2 0x13ac0f1850f0a9e))) (q (q (w 0x3b1a0b3c0651146 0x97c0ff8627044e 0x297c0cc8401010a 0xd2c14c883b177e) (w 0x19cc09980d301aa 0x78c275816709aa 0x121c0bf831b1002 0x21641e787a30282)) (q (w 0x3a445580651146 0x97c2438dce81a7 0x3562688c6b0a96 0x354456816309ad) (w 0x34e07488ab01a6 0x13444e083d71075 0x117424a87e103ca 0x1944518c71138e))))) (q (q (q (q (w 0x192c287816a81ab 0x19445183570c86 0x1c4c4b082a08283 0x59e3bc876f0eda) (w 0x1b1423082331395 0x10543f0846d16a6 0xb42ba81730326 0x68c2008c210056)) (q (w 0x14740b3824f08ba 0x279c40f832f0682 0x21f451580b514ce 0xc6c400813909d6) (w 0x229c42c84d501ee 0x1400383011136 0x228c1ab86430c96 0xf3445283b500ca))) (q (q (w 0x22ac04080d50282 0x68a015c0d301d2 0xf02016c00b1cde 0xac0a0c23f03a6) (w 0x228c06a83c9005a 0x20407488ab00ca 0x8746f4402b81a6 0x4e41b7821f06ee)) (q (w 0x102c2a28b670ce6 0x219418d8bc1005a 0x14040802b115a 0x3a445580d3000e) (w 0x32a2015c30110b2 0xb6208886507b6 0x1f8417081eb00f1 0xd040e1845d08e2)))) (q (q (q (w 0x20ec43e8a2b103e 0x299c287852109aa 0x192c3218357142a 0x227c002802d115a) (w 0x19445181410056 0x13542878a6680f3 0x190c1ab8163142a 0x19445181410c96)) (q (w 0x22b42fc802c81a7 0x102c015807901a6 0x32a41da8a4e80f3 0x34e44f80651146) (w 0x34c4568a150119 0x19445180791156 0x200203cc02b113e 0x155453381e30246))) (q (q (w 0xf6c2138a4109ae 0x192c3308079080e 0x228c50a83570c86 0x299a046c02b00ca) (w 0x144a069c1d30a42 0x188406d8e670b16 0x78c36889e71376 0x48c2688801076a)) (q (w 0x226c4538d3501ee 0x190c1ab80d31076 0x16dc03288a30c96 0x2346e483d70872) (w 0x1403c88a50e1a 0x34c41d889f0032 0x190c1ab802b142a 0x23603288a30c96))))))) (q (q (q (q (q (q (w 0x19445183d31481 0x358463a89f481ab 0x1844dd86b30d62 0x135407b81231002) (w 0x1014015889f0e1a 0x2c20d889b114e 0x299c287851d01aa 0x34c41d807913ce)) (q (w 0x190c1ab802b142a 0x23403288a30c96 0x1e60f185a280c3 0x18603288a300c2) (w 0x23603280791145 0x1a142b18eb91c41 0x55c06d805b08b6 0x1c9435d893d1a22))) (q (q (w 0x16e45887790ede 0x305c20386011521 0x219400284d107b6 0x135407b805b1156) (w 0x229c2a789bf1002 0x227c03288a31136 0x18445680190056 0x4e466e405b811a)) (q (w 0x1dba06ac8650636 0x11bc2b280e9947e 0x35445580651146 0xac44f830100b6) (w 0x1844568005000e 0x3a4458405b811a 0x2361ae80d280c3 0x16c069c3171131)))) (q (q (q (w 0xae01580d280b7 0x194451805b142a 0x31344398a4e80b7 0x2194141842681ab) (w 0x16c26a8163115a 0x35445583171132 0x194451802b113e 0x1b4c3928a1a81d3)) (q (w 0xe3c07287790ede 0xc41aa8bbf1402 0x20ec51d88010b6e 0x153c18d88a507b6) (w 0x2854122889b10ca 0x35445583171132 0x194451802b113e 0x59e07484510a1e))) (q (q (w 0x190c1ab807914cd 0x28540b388ad0c96 0x226403288a30056 0x1e6074850f062e) (w 0x191c2db841f1489 0x1794452872513c6 0x21943bc876d0ee2 0x22b467580b706aa)) (q (w 0x58c400883b1476 0x135c07b82910266 0x22ac074850f00f2 0x285418b889901aa) (w 0x229c02d802b113e 0xae03288a31136 0x43434285b91b05 0xc1c1828639019e))))) (q (q (q (q (w 0x21944528647045a 0xe2c1688c271156 0xcd43928713124e 0x280451287790ede) (w 0xac440889b114e 0xd5403288a303a6 0x121c6388b4280b7 0x1e408f88aa80f3)) (q (w 0x200203cc02b1102 0x16c50a807909d6 0x228c2a5854f1076 0x1e8a02dc50f00ca) (w 0x26c63f8489017e 0x11741ff40798932 0xf5c41d81d31382 0x2ef40fa808300f2))) (q (q (w 0x334450a84eb1002 0x1f5439282bb0fc2 0x16c456850f1662 0xac44080651146) (w 0x200409184d680f3 0x28042af883b03c6 0x2cc43e9877500f2 0x194451805b115a)) (q (w 0x265c41d405b8a1e 0x1aec70786ed17a2 0xa2419a87790e4a 0x78c52d8a530abe) (w 0x226c4538b5b1002 0xac44080651146 0x192c02d88990a1e 0x2d6c4004079915a)))) (q (q (q (w 0x194451807909d6 0x228a03cc05b1132 0x2de4008065182a 0x2d6c03c802b1102) (w 0x1a1202dc05b1132 0x360c61380cf021a 0x2d41c58307060a 0x1e243928713124e)) (q (w 0x191c1168c5b0f22 0xed444d88a706aa 0x153c41d81d300b6 0x16e42ba80651146) (w 0x17c4558865114a 0x50c50e802b1102 0x1e60158881016e 0x16845fe80db1499))) (q (q (w 0x18fc2ba85b91992 0x290c19a8a3d114a 0x1aec4c789e312c2 0x1dc474c8a530512) (w 0x296c3bc876f0eda 0x20040f18ceb09d6 0x194451889b114e 0xed4287802b1102)) (q (w 0x1e4456864b00b6 0x26540668990816f 0x36545a986c1093e 0x2a4c3b783350682) (w 0x157c5298b3d14ce 0x64a05fc63f0c96 0x5bc0788197086a 0x21dc0f482770f46)))))) (q (q (q (q (q (w 0x278c14d40cd865e 0xf3c0668ba10f76 0x15d42dc80bf142a 0x2204451889b114e) (w 0x133c1da850f0056 0x2dc0a188ad00b6 0x19424c819d0836 0x17407740cd80f2)) (q (w 0x33fc10a83ef0942 0x263c3568a43155e 0x157c59e876f0ee2 0x227c50a870d0b8a) (w 0x2d4a067c0651146 0x30d432b89770bc6 0x1f3c49e878b17ce 0x20ec1ae891d0f9a))) (q (q (w 0x33461083d709e2 0xf34452863f0b72 0x220444d8859019e 0x16c1da850f0056) (w 0x50c03c88ad0c96 0x20c6bf40cd816e 0xcbc0c940cf879e 0x1ccc0b780f115ae)) (q (w 0x15c03b83ef0f46 0x201c1da88591afe 0x227c50a870d0b8a 0x207c247809b019e) (w 0x7746e485550fc2 0x3340e2814103ca 0x228c42c805f1156 0x1144015888100ca)))) (q (q (q (w 0x2dc03c805b099e 0x191c1168c8080b7 0xf3445285750b72 0x20ec1aa84d1076a) (w 0x3dc09481231132 0x16c015888109aa 0x2de180831c80f3 0x11da066c0790056)) (q (w 0x1e243c78c9f0eea 0x167c2f58a90819f 0x1aec0e440e98aea 0x33e2758791019e) (w 0x36c0678a4d01d1 0x226c45389bb01ca 0x16e40f1816909d6 0x228c30780390e96))) (q (q (w 0x4d441d80f700ca 0x35443d183ad09aa 0x220405a80cd1132 0x78c01583df00b6) (w 0x19445180791002 0xfcc1e783b5073a 0x220412483cd114a 0x33602d84d10056)) (q (w 0x33e01582491101 0x13543bc80f703c1 0x117424a824f0fc2 0x33402d88810802) (w 0x228c01580cf09d6 0x33603c880100ca 0x11dc56582c315dd 0x327c391877919d6))))) (q (q (q (q (w 0x55c35986b90d76 0x5a4275889b114e 0x183c01c874b03c6 0x2b8c1ef80651146) (w 0x33c05a80cd00ae 0x78c015805b1102 0x19445180791002 0x8b40e98c7c8073)) (q (w 0x4a409188991076 0x1e603288a301ee 0x24dc56b837b15f5 0x9343fe83be819b) (w 0x1ab439b878d155e 0xc14385870f131e 0x20ec323822d06aa 0x48c03c88990032))) (q (q (w 0x229c07b81290522 0x16c26a40798aea 0x3a620381bc819f 0x22b432586430119) (w 0x1e445588a5188a 0x20ec561870d00be 0x33c09481231132 0x16c01588811002)) (q (w 0x228c01c8a15113e 0x334359407980ca 0x2d40ab88991b12 0x3dc09a80e501b6) (w 0x1c340b484d5141e 0x20ec03481e31586 0x226c453805b08ce 0x1e403288a3142a)))) (q (q (q (w 0xac4408039113e 0x19445180410057 0x93c717808e8073 0xe7401588a109ca) (w 0x19445180391102 0x55c08480d280b7 0x228c27281e300ae 0x21b4069406980ca)) (q (w 0xe7427283fd076a 0x19445180391102 0x24c401588a1093a 0x1de43b686bb00d2) (w 0x220401588a100b6 0xe412c405b8072 0x12540f580c480d3 0x1f84432808505c2))) (q (q (w 0x2cc50b88ad1076 0xd6408482511b36 0x16c45580691132 0x78c0a1889b114e) (w 0x228403288a309ca 0xe4440839d0056 0xd6402c405b8e1a 0xac45080651146)) (q (w 0xe444083171156 0x55c1e1869a8073 0xd6435d80b306da 0x12b407287570e9a) (w 0x12746b980db1b8e 0x9444568865114a 0x226c45388990212 0x19445184e503c6)))))))) (q (q (q (q (q (q (q (w 0xe402d802b1142 0x220201cc317048a 0x19445180390082 0x1062d180398056) (w 0xed422e8b0918b5 0x1a1202cc3fd0802 0x2e0c19988dd1b06 0x2b5c3a9871d0e16)) (q (w 0x2d3402c839d095a 0x28742ba85b9045a 0x2f4c4568865114a 0x229c40f887703ba) (w 0x228c26e80391136 0xac450849d00ca 0x263202cc05f1156 0x179433c86851446))) (q (q (w 0x161c5bd8d8311ba 0x22942ba85b9045a 0x2e0c0bc88ad10ca 0x1c4c49889e312c2) (w 0x1d5c3a687530e4a 0xe444d88a7095a 0x19445184dd07be 0x22ac01588a1093a)) (q (w 0x16e020888100be 0xdf46e48adf1159 0xed405c8449090e 0xe74034c3fd0802) (w 0x13746ff883b00b6 0x228424e80651146 0x16402f88ab0056 0x287402b80411102)))) (q (q (q (w 0x170407a40418072 0x1e601c8a1c80b7 0x229c02f805b1101 0x10444f802b1142) (w 0x219476f89a080b7 0xc84456805b1156 0x228403288a300f2 0x227c01c88010056)) (q (w 0x47c4d040418082 0x228a02dc0391002 0xac450806500d2 0x65414b809e80d3) (w 0x1e605c8487032e 0x192c28c835714cd 0x1e1c4528865115a 0x5bc03c83f7076a))) (q (q (w 0x20c03f87a3059e 0x307c039816118ae 0x366c41d81e900d2 0x192402080651146) (w 0x227c01588a1143a 0x22ac01c88011342 0x35f412a406980b6 0x16e45bd88dd1b06)) (q (w 0x2194452822d0aea 0x1f140bc8be7115a 0x24c44f189611706 0x1d4c4ef87130dce) (w 0x127425687570e9a 0x226c4538069073a 0xac45080651146 0x287440089a10082))))) (q (q (q (q (w 0x207c02d88ab0072 0x1cc44f18b5080d3 0x2294116802b1142 0x20044d08a1d10ca) (w 0x1c341f740798072 0x229441285bf00f2 0xac450807990ca 0xe440089a10082)) (q (w 0x1a41ef805b1156 0x23c19088ac811f 0xac45080651146 0x1a60348039143a) (w 0x1a203cc0791159 0x228403288a309ba 0x137445040698056 0x23e03288a30056))) (q (q (w 0x3242dc8c9f151d 0x229438d871d11fe 0x186c16780910f46 0x1cc62b807f10ca) (w 0x22b402f80591156 0x229c1ef849d17a6 0x61401588a11136 0x28744d0834303ba)) (q (w 0x200403288a300d2 0x1e202cc08f0072 0x227c02d88ab17a6 0xd0c4d0808f00b2) (w 0x2004020806903ba 0x228c01588a10072 0x264592402b80ca 0x10661a87508073)))) (q (q (q (w 0xcb202cc0f31c95 0x1154027405b8822 0x1c4c3738286809f 0x14fc5b4405f844a) (w 0x1a607d8ca480cb 0x198a039c1770055 0x2d5456e4079856e 0x1d52047c2e7156a)) (q (w 0x39c50940918c96 0x2ce1168706813f 0x75205ac0e7011d 0x1a0a05cc97315ca) (w 0x12444fe8cbf0092 0x33c2064c9f3018b 0x2492066c0e709c2 0x310c5eb40cf8a42))) (q (q (w 0x36e4fd893a81a7 0x3492077c5191311 0xd1419b82a9007a 0x25fc06e80ed14ce) (w 0x2a343258bd31526 0x127428c80ef0c82 0xb9c32380b2807b 0x3be29b89d68167)) (q (w 0x3ce5eb8a47123d 0x132207ac54509a9 0x10cc2f4411f9b3a 0x5061e68c708267) (w 0x15ca0b1c0e70055 0xfda0b3c57109f6 0x4dc0978e9d0736 0x5ae2998d1a82d3)))))) (q (q (q (q (q (w 0x5fe1238a29195d 0x1dba0cbc1771005 0x20520ccc55f1ab2 0x13bc510419f82ee) (w 0x69e18984d68347 0x32ba0dec635195d 0xb4c3eb41c392ce 0x17642e081b08393)) (q (w 0xcf40f182d68363 0x75624e81b0839b 0xac0bb831b1005 0x12ca0f0c317116e) (w 0x22cc6e9876109da 0xffc4fe840083d3 0x1f8c0f980850926 0x1f1c41e87251c82))) (q (q (w 0x17643258bdf120a 0x784015833d117e 0x353445a41ff862e 0x7fc4608701040f) (w 0x302418b81e10056 0xac6958c0883c3 0x78618b81e11166 0x28720ffc48d0ae5)) (q (w 0x220c10ac1431a26 0xaa10dc8bf03c2 0x78444188b313fe 0x22d4303821b1006) (w 0x170c3d7421b83c2 0x220c10a88030bb2 0x85440184e10056 0x220c45f821b093a)))) (q (q (q (w 0x344c015421583c2 0x2e0c3e28c128437 0x1ffa112c75313be 0x8540f08d130632) (w 0x18cc74142318056 0x359211ac33d0c76 0x17041d184ed044a 0x6f417c42258bb2)) (q (w 0x1d5c4ef86950f8a 0x1c0476641bd867a 0x3534445823f879a 0x39c11a82251112) (w 0x78468985d9067a 0x2052118c02b0462 0x23ac4ff82478632 0xbfa124c8950056))) (q (q (w 0x378c270824d913a 0x84c24e8319102a 0x23da127c02b067a 0x2254124824f047e) (w 0x8c610a81e10462 0x13745008b210edd 0x317211fc51b067a 0x1c0c5c184e90e2e)) (q (w 0xaa124c70513be 0x8544808319033e 0x1174677424f8462 0x96668987fe84a3) (w 0xac18c824f03c2 0x27fc4134215842a 0x856039821484ef 0x274a143c9ff1085))))) (q (q (q (q (w 0x2232144ce7f0c6e 0x8c412782150436 0x31c43cb41e183c2 0x3a9c3f68c6f092a) (w 0xcf417f89c90e3a 0x39c47183cd161a 0x203210ac21313fe 0x78410a82318632)) (q (w 0x26bc7534215916e 0x8c445b424f81ce 0x85610a88ef1a9a 0x37c118c6e31b59) (w 0xc5c446428d867a 0x85601588b7042a 0xa464fb82770fed 0x2fe4282809d0359))) (q (q (w 0x27607781ed0016 0x6b647089ff1015 0xed42648a510eb5 0x6b4320849d0b5e) (w 0xcf4189864b01ee 0x2a14bc02b0632 0x36e214ccb7317f2 0x1c9435d838d02ae)) (q (w 0x17141d183ec82af 0x55c102429b9012 0xa640e281f91496 0xa5c2d784571962) (w 0x78401580f7067a 0x2a0abc3130632 0x50409d80ef01fa 0x14003849119f2)))) (q (q (q (w 0x1414281800a852f 0x17141ae8a328543 0xa9e27687d70ff2 0xa9c404824f0fd1) (w 0x63c0c6802f0416 0x122c1d7800b0a02 0x7e404582a10ad2 0xf6414c8135038a)) (q (w 0x16ac2d785ff1962 0x1414b8157067a 0xc640f0802b048a 0x25ac13b408b8626) (w 0x1f0435d8a430536 0x15c422e865b0f8e 0x55e19e81fd1496 0xd7442189ff0ff1))) (q (q (w 0x125c2b881c51456 0x16bc1da8cb102ae 0xcf432580f7026a 0x20220abc1e10056) (w 0xa440d684e109be 0x55e015864b02ae 0x1f5c579871d0c35 0x13845a2418d8fee)) (q (w 0xb3c0ef824f0dfe 0xa343ec418f848a 0x379419e818d031e 0x2bac0c6c3190056) (w 0x55c24881410276 0x78418c83130116 0x22e002800701ee 0xac727833d0461))))))) (q (q (q (q (q (q (w 0x1f4453a41579042 0x277417f8b830e0a 0x63e109834701d6 0xa82118c49114dd) (w 0x15c42b6882108fe 0x22cc3b08cb1031e 0x9a40ae815b0462 0x784045802b18da)) (q (w 0x2d2a045c245000a 0x1ffc445849d09c2 0xd740e58c2e84ef 0x4d41e688391aa6) (w 0x39c19e85af04ee 0xc6418b83130ffe 0x9de045802b01ee 0x13b4146c33d1425))) (q (q (w 0x4f46e98da31166 0x220c18d802b1006 0x14003808b04ee 0x22c1fd81e08117) (w 0x219418b8896827b 0x4f404581e104ef 0x23b44ff88168523 0x12742708c0c8533)) (q (w 0xa5c47c87051066 0xcf44768c0305fe 0xc4c40b80e713fe 0x84c432858f0632) (w 0x22c09e82910056 0x370c5cf408b83c2 0x214427080e7067a 0x4c410988f9102e)))) (q (q (q (w 0x9dc4328bd50236 0x46e0f0802b0116 0x10ea098c299112d 0x46e0f0858f0236) (w 0x6f405785811035 0x374c0f4831d067a 0x138424e88bb0056 0xaa09ec7611006)) (q (w 0x200c0f4c4e1157a 0x72c5154291916a 0x4b419e883d10ea 0xa441ea802b0ed2) (w 0x46c330808b1006 0x32c45b44291842a 0xe6c118811d1592 0x5740ad805100a6))) (q (q (w 0x78442e82910636 0x1fe2028c2150116 0xd74509884509c2 0x386443b8a2b1bca) (w 0x632148c02b0256 0x4ec39e829d03e6 0x15a40e282910736 0xc5c18c80f71a0a)) (q (w 0x4ee02983d90922 0x3dc3b280cd0eed 0x5443fc40cd8a1e 0x37943e3835d0d76) (w 0x21dc2eb8caf152a 0x22405d81f919ea 0xecc0e2840100ae 0x4ac2ab840b02ce))))) (q (q (q (q (w 0xf64248813b019a 0xc64015866101ee 0x3363258053062e 0x1cf43bb89ff0e81) (w 0x17fc066812f079a 0x22c2d785ab00a6 0xc640f0802b0236 0x8540288313062e)) (q (w 0x84c37182fe80a3 0x33619e86e28117 0x58c17f8d4d1689 0x46e015833d019a) (w 0x1274270833d0499 0x9dc47c821301ce 0x78401588650236 0xa1c41c411b862e))) (q (q (w 0x4ee0e5833e8257 0xcf407381310256 0x13dc26a899f0a1e 0x14418c811b1cf6) (w 0x46e18b82150056 0xf5415f82270185 0x202c24b86250c4e 0x255c0e287d70582)) (q (w 0x1f341c38dc5070a 0xac19e87b10e3a 0xc5c3ff85c50746 0x85418c87f906ba) (w 0x804178418d83c2 0x83c40d81f3856e 0x127432084df1b6a 0x192c0c6899f1016)))) (q (q (q (w 0x2044402860f0b1e 0x1f343ad87330426 0xe8c2e2833d0f62 0x14418c87ff0056) (w 0x63618b81e1042a 0x89e0b38e310ae5 0x89c5c781f90391 0xbfc27b8de51016)) (q (w 0x202424883cb019a 0xcf44328817031a 0xc6408d87ff0426 0x78410a802b00a2) (w 0x81c015411b862e 0x63608d805109ee 0x4ea09ec13d1169 0x20f426a833d0a1e))) (q (q (w 0xac6e9813d133e 0x78402883fb0286 0x4f608d818d042a 0x1d6c3e688af03e5) (w 0x137c4e987b1041e 0x192c10983a30b8a 0x28d20c6c641093a 0x55c71b85030a0a)) (q (w 0xc6c44184910796 0x4f440188651182 0x55e10a81e10236 0x72624585051c6d) (w 0x22d475e8ec9146a 0x1d840c7818d1042 0x230419e81571166 0xc6c44188650056)))))) (q (q (q (q (q (w 0x5c445d813d1006 0x163c10a80510236 0x29d2028c1e10c1e 0x2e8431c87c10efe) (w 0x84c124833d05ee 0xe8c02885c50056 0x4f619e802a8237 0x7842c7811b0875)) (q (w 0x46c60488828237 0x28d208dc05100e6 0x6820abc47d090e 0x13dc41e845d01ee) (w 0x13c4205854718e6 0x6361e688bb02e2 0x135c022812d0ed1 0x31040a083cb0aaa))) (q (q (w 0x1442ac818d02ae 0x22d443288c1079a 0x13440f0811b1166 0x46c45988b5079a) (w 0x6361da837c8283 0x25843e282b70081 0x12b43a689df1262 0x1464325849d09ba)) (q (w 0xfdc1ce80418c82 0x311446081570b1e 0x46c459860f0282 0x23040c681e100a2) (w 0x7840288141188a 0x24c44b08078831b 0x31cc22e88a90eda 0x137402083b50752)))) (q (q (q (w 0x22cc45d849d06fa 0x102c020c6410a32 0x3114460818d09e2 0x784307811b0b1e) (w 0x154a03cc14100a2 0x15640f088650796 0x46c459815700a2 0x1e40a084b903c2)) (q (w 0x219402088c080f3 0x50403c84f10816 0x784307858f0236 0x1e618b804180a2) (w 0x217c19e8d590f99 0xc643ff880b0426 0xac18c8177102e 0x17ac43280790082))) (q (q (w 0x46e0f0805119ce 0x104028814d034d 0x2e844b186688283 0xc54287834b0262) (w 0x1fe20a6c33d09aa 0xcf409881771896 0x55e0a681351476 0x68c09a8ea31085)) (q (w 0xf340ab814d0956 0xac18c81410b5e 0x17ac43280790082 0x46c0f0805119ce) (w 0x171410982888083 0xf4c2d640518746 0x2b343ff40798bfe 0x5060bb88168237))))) (q (q (q (q (w 0xac18d8d4d102d 0x39c57a414d91f2 0x18c3e587f482af 0x27ec06d8155038a) (w 0x240c287815711da 0x4240738141153a 0xac47c881709c2 0x36e020814d112e)) (q (w 0x12c20abcdd90081 0x33ca0c6c49d09ba 0x1fd406b883303b6 0x5840ae80fd0812) (w 0x8c45e489e900fe 0xab4636816713fa 0x10418087b30922 0x214467181f110fe))) (q (q (w 0x634481833d12b6 0x1c1449a86af13be 0xac47c81570dfa 0x36c020814d112e) (w 0x23b426f805080ff 0x53444b88f900fe 0x17c376407f8056 0x92463b87571a06)) (q (w 0xb9c2e28213155e 0x5c4476822b10d6 0x225c24e86491222 0xac1738301029a) (w 0x23e426e807f0082 0x5ec07b8b2880bf 0x366c385875b10a2 0x1374173833d1ab2)))) (q (q (q (w 0x374020858f07be 0x306402f821301da 0x23e406d807f01b2 0x17e015814d112e) (w 0x104173890f112d 0xf2c04e891482af 0x2ca46e081191a26 0x24d44ad885101de)) (q (w 0x23e419e81570dfa 0x27602088970056 0xb9c08cc33d121d 0x29c439f41578082) (w 0x2e0c4ef83a11aee 0x1c0c38289310e6e 0x21ac2e281570dfa 0x23b426f822b1556))) (q (q (w 0x306402f8903013a 0xb9c06d807f01b2 0x12740a688970056 0x104180817111f2) (w 0x7245e4405f9222 0x7dc48a8ebd16e6 0x9245c189030b1a 0x46402f83a30e06)) (q (w 0x84c098818f1066 0xb9c47685c50746 0x89203fc041048a 0x39c2ec833d046a) (w 0x36e18d8816813b 0x4664968e810e09 0x205c07384ed067a 0x1fc44b831b1556))))))))) (q (q (q (q (q (q (q (q (w 0x1fe01588ed0082 0x542098c07301b5 0x77c35c88510202 0x1d0c3fa87051966) (w 0x1d4042892d01ce 0xffc19e881700ae 0x32f46e0844f18e2 0x10401581311206)) (q (w 0x181c02f807f079a 0x17c03f80410602 0x249c49e8ad080bf 0xcf468640758bb2) (w 0x2052098c9c900ff 0x15020a6c31b10ca 0x17ac15e41578a9e 0x1eec11189610b56))) (q (q (w 0x5863258ba11432 0x288c08980250d09 0x237417b82f91bda 0x1c4c34a8a610616) (w 0x1924173830102e2 0x20d42e08ab8804b 0x6860d883a30bb2 0x17042ec83e516c1)) (q (w 0x1f3461b8b748347 0x5c469087150e3a 0x127432482e70602 0x69e1ab864b067a) (w 0x15e42bb81c314a9 0x69e19e864b034e 0x21940e1c16100bd 0xb9c40a833d0393)))) (q (q (q (w 0x78618d80410056 0x19d20d3c1a7015d 0x7ce0888355038a 0x149429583bd1a85) (w 0x5c441f824b110e 0x38c2103c2e70602 0x7cc3fc42158a06 0x854324835f19c2)) (q (w 0x2bc2e0880914fe 0x183c020831b1022 0xd5c65d81a683e7 0x192424e81f300be) (w 0x10417382450b1e 0x202a0d3c02b067a 0xc6c3fb41f38636 0x176471681f3034e))) (q (q (w 0x10417381e10ba6 0xd5c30841a78056 0x7ce4358d5c83c3 0x2bc10ac5830959) (w 0x1a546db899d05ee 0x1fec3e387bb0f82 0xcf4719805f029a 0x1274020864905ce)) (q (w 0xec08a414d8056 0x1f946bd8a88822b 0x38cc3e6833d131e 0x1274180817102f2) (w 0x267410a82f6844b 0x7443e387c10d2a 0x5ea10ac33d0bb2 0x1f1c3dd87131262))))) (q (q (q (q (w 0x1564723814c82f7 0x5360d3831b1016 0xbcc2e08637199d 0x1c042ec88090746) (w 0xac19e8865102a 0xcf417381c3029a 0x208a0d3c0410056 0x2e843e38713022a)) (q (w 0x190c1ab8a2d1a76 0x45418341c3867a 0x34a208ac2e70612 0xe740d88809010a) (w 0x205408a862d095a 0x7942a787d7188a 0x26741c381d31476 0x1f1c3e087250e26))) (q (q (w 0x69c40681c300be 0x12e4015833d1426 0x452115c041029a 0x1c94389838703a6) (w 0x17c11587be84ef 0x284c0d3880d0386 0x53425c802b067a 0x1f1c3fd422b8082)) (q (w 0x20241288614850f 0x12b41ce81b1042a 0x153c31986770bd6 0x1f044ce83550ff2) (w 0x17640e887c30f42 0xd2c581881505ce 0x284c0e1805f0456 0x1040a684b9067a)))) (q (q (q (w 0x6c601581a7101a 0x34a43eb807b02ad 0xe8c2c1880913da 0x946104814d073a) (w 0x14c41bf84450c31 0x30ac54389410aca 0x288c379873b04a2 0x204418081711bda)) (q (w 0xd543fc834d06a6 0x1f0c3d087c1133a 0x17640e887c50eea 0xb9c143869505ee) (w 0x17c1158b03102a 0x12e419e8a130386 0x69c4068041029a 0x69e18d81b10056))) (q (q (w 0xcf402082e702c1 0x9744e341618056 0xf346008ca916f2 0x3a6c0d3831b1442) (w 0x69e0a6816100be 0x2e943fb81f90ae1 0x176435b8e2d08ba 0x1c0429d88090746)) (q (w 0x4fc2f581a7101a 0xc6c4328815067a 0xac173816100be 0x135209fc14d0082) (w 0x49c07f414d823a 0x2de05b8040834f 0x2da0d8c86500bd 0x86c40a40b7827e)))))) (q (q (q (q (q (w 0x1041ab805e8457 0x20e4689884e84a3 0xd5401586730a86 0xa1e1a5804110ca) (w 0x2234432821b1201 0x4fc12882870513 0x1c2c1cf8d6c84a3 0x81e24e895b040e)) (q (w 0x3682143c13f0511 0xac102c20505ce 0x190c09f888d04a2 0x4f4143805f0082) (w 0x7ec5ca8382827b 0x190c10241fb838a 0x13d41934205867a 0xa1e22285cd12fa))) (q (q (w 0xa2630284490b65 0x1c0472b8c5d11d5 0xa46315864911ee 0x2e343f984310019) (w 0x21ec47b81db09be 0x2f742e58ec91062 0xc042b883610512 0x219402082e7027e)) (q (w 0x3607b80b7027a 0x14ec2a18b8d11ed 0x23dc26f88ea83b7 0x172c764849310f6) (w 0xa241c18bdd172a 0x76c2b88361001a 0x2984184822301ee 0x2e0c38e81fb0522)))) (q (q (q (w 0x1bf438189c9126a 0xb9c18082131cbe 0x81402f8865067a 0x2dc09e804104a2) (w 0x340e48894801b 0x4fc02082e7067a 0x69e0d384d4801b 0x3ada006c00d0055)) (q (w 0x208c3ae82f71bde 0x1eec389869512c2 0x184410288350f8e 0x192c01582e7067a) (w 0xc040b8858f0c86 0x726128800d0082 0x15b439e82a11999 0x14ec5d18bd91a5e))) (q (q (w 0x2dd417c888b01b2 0x35d416381c50d2a 0x2c640bf8a950f8e 0xcf4173830102e2) (w 0x35e20bfc5d91122 0xbdc17c82c70076 0xe146c68a610612 0x5c439287130d2a)) (q (w 0x1ea419e82e70602 0x17640bf86290c9e 0x104015858f1122 0x17c015833d0f72) (w 0x4fc128800d0392 0x69a006c0b7027a 0x1ab4399403b829a 0x2c0c02f40b79716))))) (q (q (q (q (w 0x5360918be4827b 0x4fc0bfc21b0ffd 0x726581800c834f 0x17c1ab82050055) (w 0x21f4723822483b7 0x342ac83570c96 0x205440581b10082 0x7bc03741a7834e)) (q (w 0x7ee1ab820480df 0x21ea128c5491889 0x192c046428989ba 0xa5e1098e968523) (w 0x74c14cc02b05ce 0x4fc445800d06aa 0x112c614429b8082 0x9442fe84290c4a))) (q (q (w 0x20bc02f82c1188a 0x211409f888b040a 0xcf402082e70536 0x1041ab813c84a3) (w 0x944015413d801a 0x86c47b4251827a 0x94609f888b04a2 0x84c72f824911d5)) (q (w 0x92672b833d1a26 0x3740bd8cd91c35 0x85444480d901da 0x13740ea8a1303a2) (w 0x3409f858f093a 0x1041738251034e 0xac68985d9067a 0x85652b8cae82f7)))) (q (q (q (w 0x3641ce820302c9 0x92455984ad0106 0x1fcc0f7849d09ba 0x24c44ef871d1672) (w 0x397c37e87051392 0xac19e817b112a 0x19240d3800d027e 0x3afa0b2c04104a2)) (q (w 0x213c5c6835503a6 0x19d20bdc6490602 0x20e41aa81d30222 0xb9c19e817b1a26) (w 0x9440b2802b0c92 0x5ee020813f001a 0x5e40d841a78c1e 0xcf41c3871b12c2))) (q (q (w 0x340bd813d0056 0x17a0bcc04104a2 0x3402081c91c66 0x5ee015833d04a2) (w 0x74c0bd8165109d 0x59600681a702f2 0x4fc427821b1071 0xd5c2ec809082f3)) (q (w 0x143c02f80918c86 0x104104803b02ae 0x207201dc165067a 0x71409f80591a26) (w 0x1f7a0bdc00d03ba 0x48c01d817b1a26 0x340f28165027e 0xee09f802b04b2))))))) (q (q (q (q (q (q (w 0x48c02c815703b5 0x205444a88310fe6 0x7740f281790076 0x3409f8041038a) (w 0x17a01dc1650412 0x10401581fb137e 0x55e09f889502ca 0x2a520bdc9bf02c9)) (q (w 0x17c1ab864b0bb2 0xac0ab833d02f6 0xee01d81790082 0x4fc01d822b0ffd) (w 0xe1c713871c8077 0x55e0e98355067a 0x3401d80410056 0x5e414c889482f3))) (q (q (w 0x4fc01d835503a6 0x2eca01dc00d0082 0x30c20481b301e2 0x123c04d84d500de) (w 0xa2c0918dcb00b2 0x20e43ef881d00f2 0x28b410282230ffe 0x7140d781650412)) (q (w 0xb041c381e503a6 0xac19e800d070a 0x10409f803b027a 0x3c6432803a8187) (w 0x37b420d82a5050d 0x27246e5891d0cca 0x1c7403c828b12c2 0x22443ff88390e36)))) (q (q (q (w 0x28b410280c30446 0x17c321864b1a76 0xac173833d01e2 0x4fc18081710b1e) (w 0x183c0b2800d0082 0xe6a006c03b027a 0x31c201dc2a11c32 0x1d641fe40799be2)) (q (w 0x3f42ab40c387a2 0x4464b40f18ad2 0x141470c8503027b 0x4f600a813c827f) (w 0x2ada0b2c1f903fd 0x6c20bcc3a9056a 0x2c620bdc04106ae 0x19ac2af41a78f86))) (q (q (w 0x6c64ff888c835f 0x3ec07182131a3d 0xd5c33a8a8515fe 0x190c173830102e2) (w 0x6c60d888e281c7 0x320d9cd4d11dd 0x6cc0e4c02b02ee 0x30a0edc02b001a)) (q (w 0x16ba061c0050766 0x30c63681ef84ba 0x4e20ffc0410602 0x76c27b84d10a8e) (w 0x7fc63580070016 0xc042d48c73089a 0x30c00681430082 0xa8c01a8d928187))))) (q (q (q (q (w 0x1a544ac8155156a 0xcdc3b187130d76 0x2bdc2648ac7068a 0x424073849d09c2) (w 0xb9c47788fd0c92 0x30c1da83cd02ee 0x34020802b0b1e 0x300412e8c66806b)) (q (w 0x6ca01ac03503b6 0x3402083010c0e 0xac0bb80350056 0x353447b4035801a) (w 0x58402f88650187 0x17a0d9c02b001a 0x1041a583571692 0xac6a6800c83b7))) (q (q (w 0x10c4308805e83ff 0x390442287eb03b6 0x24b44e4871d034a 0xcf40d981ff01ce) (w 0xd400680410056 0x31ac0f78606834b 0x6941e68cbd00f2 0xd601a80410602)) (q (w 0xc35f8325130d 0x40407d81050036 0x5640a9818b030e 0xd1c38286b90d5e) (w 0xb9c180817112e6 0x76401580df0082 0xe00684eb001a 0x6b40d8899f0255)))) (q (q (q (w 0xc8c5308239048a 0x24c0c4816d04ca 0x19f435286bd0daa 0x127c74283ab14d2) (w 0x1cb425b862d0c66 0x3dc08080fb020a 0x5c42c780b902aa 0x37c01a81430602)) (q (w 0x1ae437e8935068e 0x25cc38289df0d5e 0x10401582e70006 0x347c530401b801a) (w 0x24c132832300c6 0x62c35286bd02da 0x4140a38a69030e 0x37c18081710202))) (q (q (w 0x1abc37e8935068e 0x390c17389730e0a 0x127c25080211d0a 0x1cb425b862d0c66) (w 0x277c35c80df0b1e 0xac17389730e0a 0x6e00d800d0082 0x21945ab8a591d09)) (q (w 0xd4411805f0a76 0xb9c4b986fd126a 0x238c00680410056 0xd40a584ed11c2) (w 0x1e600d800d0006 0x25cc38286b912d5 0x34020802b05ce 0x4044cf88428127)))))) (q (q (q (q (q (w 0x2384471809301ee 0x104001803509da 0xe03c801b001a 0x1a545c187c70429) (w 0x6e19e82f70e06 0x58c27683a30231 0x104413833d00f3 0x24e0158035001a)) (q (w 0x34f205cc4ed0341 0x1acc6b740df867a 0x71406f411981ce 0x4fc339856d0696) (w 0x17c29d8e9b10ca 0x10401582e702c2 0x782049c093001a 0x1e402040df867a))) (q (q (w 0xcf401a88e3001a 0xc0e480930056 0x17ac332805e8007 0x125c0bd8625180a) (w 0x23dc316863305c2 0x2f1404e8d651116 0x1ae44ef8d6f0fd6 0x24b437e870512c2)) (q (w 0x3402080e709da 0xac19e803511c2 0x26a446740798006 0x24e3258357057a) (w 0x19d4152810501c5 0xcf40498a2d06ae 0x24e32182e703c6 0xac2c7886500be)))) (q (q (q (w 0x3403c88ef0082 0x259c68640418006 0x18447b405f8cb2 0x238403c88ef0082) (w 0x78c00680350006 0xc006807911de 0x54c5728d0c8007 0x1aac29a813c801b)) (q (w 0xa01ac1650ada 0xe744c2400383fe 0x18cc0d584b51d92 0x175c099865d04de) (w 0xe0c28582c119ea 0x19bc0e281070696 0xc68285690ce6 0x1244015833d062e))) (q (q (w 0x21143238c988083 0x18629d854311e2 0x41c28180110075 0x15a402089f3053a) (w 0x2382020c4910826 0x1f1c03080410e12 0x1a5449a89df0e3a 0x24b437e87051392)) (q (w 0x7a41738003067a 0x882020c02b01ce 0x9bc003808505c2 0x6ac09c821f03fa) (w 0x2e4c68d86730076 0x14ec2688d05079e 0xecc0028dea800f 0x15a44c289f3020e))))) (q (q (q (q (w 0x355a01dc4910cde 0xec2878543061a 0x13cc27080af13d6 0x104c19e8007116a) (w 0x22cc42e88bb01ce 0xac18d80030082 0x17542664041862e 0x1c44690877d0c9a)) (q (w 0x106c06e80ed0e16 0x2de4088888712b6 0x143c2a185350ff2 0x1c405803b093a) (w 0x191c209833d0aea 0x200c10488091022 0xc18b8041101e 0xcb2003c02b0636))) (q (q (w 0x238429d84d106e2 0xc6c00188091a9a 0x2d5a01dc0070056 0x24d40308ca100d2) (w 0x85c10c864f0dfa 0x176400d805f125a 0x23dc073833d0b6a 0xb9c40588f311e2)) (q (w 0x20445d788148037 0x5c400d8d4d101e 0xc6c0038701062e 0x6e01d802b0006) (w 0x1066708d17027d 0x22ec45f8baf1169 0x1c0418b801b1172 0x1e00180070076)))) (q (q (q (w 0x6e2688371084d 0x11345a7403b8a76 0x16c196866f080e 0x17640e8802a80c3) (w 0x1e618b88c080d3 0x2144078e410fdd 0x6046a040af810e 0x1a43dd896100f2)) (q (w 0x1a600180070a1e 0x1a4071c317117d 0x44671f818080d3 0x30a095c31b1029) (w 0x39c09d884f0a7a 0x2454095802b067a 0x36a095c50f000e 0x1f1c34a8139925a))) (q (q (w 0x24409ec33d166e 0x14f447c4091867a 0xb9c64c8d4d10a2 0x242c32381391316) (w 0xaa09cc003000e 0x4ac28780070122 0x2544015406980d2 0x101c2288c728123)) (q (w 0x3084062412b8922 0x59c08389f30832 0x31609584910ae6 0xacc13585e919e9) (w 0x12446398a9112ea 0x2a541ab8e28828f 0x4e440b414b8c96 0xc6c19e814b1182)))))))) (q (q (w 0x7140158007062e 0x14f40018069018a 0x33d42eb842f130a 0x1c0a389750566) (w 0x31603484910006 0x1894133825f0d05 0x31429741398922 0x4ac09c860d0566)) (q (w 0x1c03484910006 0x14f4079884280d3 0x22cc0158d4d11c2 0x1c476850f062e) (w 0x1a6034831b1012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,231),(3,140202833420360),(5,119860593524869),(6,217895582830901704302031716372),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1148544363716600008),(18,130870131074873391208374310),(19,2393586805839145116034124304613404),(20,62871780459304331032797317),(21,52),(22,9408924965513020899462),(26,77077876451018863648415889),(28,72845455256526777952116878),(29,1148544363917926600),(30,314468810091771092397554311200),(32,9408920465210988560541),(35,126455716831369),(38,631418941572030865646854316182),(39,126457260597391),(40,396356902940123156),(42,896320791733518471),(44,5903665252851260727429),(45,1148549861811667163),(47,4501491975733926862868),(48,9408920467961378750620),(50,1148550411231813792),(52,123710024785992),(55,7674561691126296838279),(56,61964864567030738534408327),(57,794649),(58,229255758544964),(60,139649319157814),(63,169328482099220),(69,571990141581991956),(70,4686022498754461630495),(71,463901001746030612),(72,69826572509239),(73,4685932415214223269913),(74,9408924968810615922841),(78,62127306350617),(79,48382538588185),(80,515042602433362833698198765704),(84,4685981958108659228713),(85,927846537203146886),(87,792351145793623518405381111868),(89,3800277006303482814486),(90,463901001746030617),(91,257520847869440509068330696721),(92,69826572263449),(95,21103644623548494571711111287768612894),(96,1085481323140268168),(97,1080981565829718041),(100,4888630234908429443690686047658144),(102,20737679413),(103,38386973837465630166736916),(104,1531272253495500819),(105,4685909874126207836185),(106,118205084082249),(109,139649319157784),(111,572019278774444052),(113,131952737648694),(116,15034196175),(119,123709756268701),(120,5152289178844166531911731698573469),(122,140202431144086),(124,1085481873298784455),(126,1013424279126270109),(127,131951194325124),(131,8892344074953956073641),(133,517520899773209454754848112773),(136,572019281996005436),(138,6287839156975481946875309909540885),(140,15348087426229286936593),(141,92369178001448),(143,65969876167091347913620484526631739396),(144,486445941273591881),(146,4353679328514568093727),(152,229251865813012),(153,15906611372),(157,38386863030895450473570324),(158,9371707167058294136885),(159,1080987620459790493),(160,1143997876692328501),(163,9372031483413586870473),(166,968387732626989209),(171,508960087898234911),(175,69823015157791),(177,204821),(178,1013430876196020369),(179,123709756670112),(180,64987437555145122602213508),(181,8892344074405139898569),(184,1491011),(186,986374640124461203),(187,6509994009),(188,549501282852421709),(190,18610368442077862137924355328336510980),(191,92369178206232),(193,8302034745000006516893),(198,186923486994452),(199,328800159750496285),(200,1441221703773708313),(203,819738701575143477),(204,29319919509890370996830240),(207,1080947480969617461),(209,4169360522510443388957),(211,233104653295676),(212,62870636590030026458628232),(215,38387453493361539205808160),(218,8191345248066774179987),(222,187473980727316),(225,38386973828454584030527509),(230,4169401058205624606745),(231,1008893187614048289),(232,25502253109),(234,62128313262153),(244,712729),(249,2150175607069896720337866548486150),(253,69822679785513),(256,1842008535035191302),(259,262469887906594404707758153759),(260,1335320),(263,549487538554380361),(274,4685909892270431592476),(275,68009752126687048956575768),(276,886400735609443500039457857577),(280,8892344063958436806792),(282,59379198369812),(283,262460819745340580137078677510),(285,1008916274136948761),(286,8302034750495014518941),(287,436896996167852063),(288,1035923583082487942),(289,1035927981531652230),(291,131953677172760),(293,3210062270084858396703),(294,3246996285131231363092),(295,2213848002167801323537),(301,14429773959),(305,122113314269304002955354144),(307,132507124760773),(308,12215058473),(311,105015575683230),(312,140202833535135),(314,1148541614803312848),(315,71946858836378164332180582128765042709),(316,999917328065290399),(317,102266259734690),(320,130879428319478573242425385),(321,140203907596495),(324,594275902144220522100224860210),(325,120410952949913),(326,5906014228),(328,572022030372372511),(330,6383316631413488566420),(331,279252317310885920),(335,108202661146027513818218537),(343,105016045478050),(350,1720444884832075831),(370,31435318121604709032820753),(377,486437143771160636),(381,31435687178092720689545236),(382,396349756114501652),(391,886458763716739102561779728391),(400,572010484829069367),(405,8117342099539577962636),(420,69521167628600769326006420),(423,1783483730783207455),(432,123709957972128),(434,69826572509254),(435,38386641791573103357632543),(436,1013420430231478408),(437,860288145685758111),(444,486445388296265769),(446,69825498636358),(457,1012738318761402366118972284932),(458,10921269704093625294884),(459,13208440776058102145091),(460,887298196832829572),(461,896305396087570564),(464,13135613061535017574473),(466,32039854985041848588976134),(467,31132533394996425799409705),(472,13423386756),(473,13691822212),(482,59489565169092874325779411905010057288),(493,1035941177416278150),(494,1035945575865442438),(496,115154538245350163896475721),(514,15053020595190753755202),(521,140203907621071),(523,2576128492272046993798198600974340),(528,421967749342159458715783104809592705564676),(529,8486470657788112715910),(531,1035949974515990728),(532,132507124736176),(536,1148541613527785617),(543,108203214755541699263078479),(545,107602884456835000595554345),(547,7933005262641651941521),(556,1603343596999467076),(593,436899197472735252),(594,13208377720715449393231),(599,14899929223),(620,999917328266420359),(625,99135754568063921825587268),(638,1531277205123473481),(639,72845344589573134576918664),(643,25502113852),(644,549710363957796167558068674705),(646,1013428127551529120),(659,519972560624373214338937947006833887903775),(688,12987079838376420565065),(693,4353827948402789572633),(701,3984933617468998909984),(739,1080990367828746281),(741,1013431976647172249),(743,7181353014),(749,34156176199688194714189870),(755,1085480223628460205),(765,59485508672314747383504830901214847042),(772,314470019017617729175188652064),(774,1144045712428351662),(776,38387564016181300592812052),(785,1085498366040080493),(808,8892344074403931463833),(809,519972560421519405021911862392804667146284),(822,1441205211233746975),(826,35665599345142918205931542),(829,31434580337419500963307552),(830,1769950938648330244),(831,1787965337157812228),(833,1085491218744901768),(834,1823994134176776196),(835,3318039),(836,1842008532686258180),(838,229252201357332),(839,14429184023),(840,123709756727431),(842,3547445),(848,3318025),(853,123709823770784),(854,1878058225124319268),(860,3514649),(861,3547417),(865,26296424243129542303277076),(866,262470492037476332793191841836),(867,3547421),(868,2287666511357753425940),(875,3252519),(877,3350823),(883,3547433),(885,132506990542897),(886,1783483730447679532),(888,1819512527466643500),(892,108202919607636519910301769),(893,15532708014095745040434),(896,1148549861476065481),(905,3547447),(906,15938536383717355175986),(914,3547457),(916,9408924968810615922845),(917,3318087),(926,756685010740740136),(927,14610298737421724516418),(928,900800198816596040),(929,1143994578694602878),(930,58830851842089),(935,463924094242054217),(944,109963377156150),(946,963850593599782998),(947,103366958002694580072947734),(948,819735405523927094),(949,1035908187637710950),(955,684627416702812184),(959,3449189),(960,508963387641200657),(971,1008886589873487968),(972,10920801283549132300296),(976,3481969),(981,657604719426961424),(984,15385052969222434889769),(986,51177427936563469212387987540404125700),(988,62126433935401),(990,217895582757101217208311398420),(996,812120101642945080629511397444),(1005,86871083065377),(1006,549487538554347580),(1021,25502294069),(1026,548888),(1033,4685981958661636628553),(1041,1396185707164639254),(1050,25502408817),(1051,711649014467035166),(1055,3468384250457051537439),(1061,12545173127190263799828),(1067,1085491219684122769),(1069,5906014237),(1072,2150170653798176453410861072367660),(1076,1035946125218201747),(1077,1787965339506745350),(1078,103366404595866019574505497),(1085,72543445085964418597429298),(1091,3210003715043230998548),(1111,8437774580403684574902514461474823),(1118,197370860937319),(1122,195720653889604),(1124,27985281084),(1129,130306088181958),(1130,2150190453584401461496005454520324),(1133,4685981960860659646512),(1140,56630687899689),(1146,1085491218744074273),(1151,3579091737047164387360),(1159,1387141674136125481),(1161,314468205850073573737623715848),(1163,110506354991173),(1164,103366958043227526810714191),(1166,1720444884563509310),(1168,12618104422856315822102),(1170,38386973864501523595395092),(1171,3416421),(1173,1387141674538803225),(1174,1387141674270367769),(1175,140202162643142),(1178,3383607),(1180,292180447927025258976732454934),(1182,3416445),(1187,1720444884228038718),(1188,544759509646406076895413289100),(1189,26599578134316075467350036),(1190,7895909108658213396501),(1192,572019281995685941),(1194,28412966764657727915679769),(1196,11437512784544503603222),(1197,1396163716932083743),(1198,186922815791124),(1199,8117414155484079988869),(1200,3383679),(1202,69824827326495),(1203,3121461),(1204,109962504765464),(1205,1261023840260243464),(1208,4501514521223411597392),(1211,13208400242012188368966),(1212,31133086873891925379137543),(1213,38387896201705210751008823),(1216,3137889),(1218,8818579612809165349060),(1221,2548021),(1223,3416405),(1229,69822679785520),(1230,3449173),(1231,123709487833238),(1232,10268082216),(1233,1148536115969646727),(1234,1720444884831944759),(1235,9408852905719019782279),(1240,15237542083521692524599),(1241,4685981958109129048112),(1242,1085491220020011168),(1243,38387564223371075929227312),(1246,175934679687200),(1247,140202162249881),(1249,5866771764703707406471),(1250,6198831172421740118044),(1252,3416373),(1254,92369244831784),(1255,1085480223628624008),(1256,2793781),(1258,2924885),(1260,3579060207451256389661),(1263,3514709),(1264,8892344075504718160017),(1265,3383655),(1266,103367511405016790553796627),(1267,38387748641265069291192352),(1271,1148541613997547673),(1272,123155570753576),(1273,121509995159750),(1276,31133049917342388060594217),(1279,40135731519513),(1282,3121509),(1283,20737638460),(1284,549472143445098516),(1285,7416311777694326096017),(1288,26296424243129542303227924),(1289,48382538588180),(1295,900819987542515766),(1296,900803494868099096),(1297,1819512527802261548),(1298,3579091737047298703392),(1300,3121473),(1301,69823149604896),(1303,257509664014224383754369138696),(1304,549486988194390045),(1307,549472143445213220),(1308,10330613559580409667606),(1309,86871619936289),(1316,38387896201690914952200230),(1318,2150190453584585897409895756611588),(1322,1387141674270367780),(1324,131954817998920),(1326,4169428079254102941764),(1328,11437512784544503603238),(1329,188572150415428),(1330,1603338096756564009),(1334,10920940895137580785702),(1337,26856408471496634866208231671424183775909734703109),(1339,169328482099225),(1340,1148550411030225055),(1341,12617996333166656798775),(1342,131953610039350),(1346,2287666510258040471572),(1347,123314603042287727034376258),(1357,1711554781283581972),(1360,108203214796074095909396553),(1361,3514697),(1362,549700692145365843257385468049),(1363,123709488029855),(1364,120410952949910),(1365,139651399532613),(1366,109962437632040),(1367,186922882973769),(1373,68009715210692998229049374),(1374,5906014233),(1375,391843407708004377),(1376,196271013724220),(1378,77077212197062438848536726),(1382,92364882640921),(1383,549498534073352212),(1385,114362699776135),(1387,229254080528444),(1392,11437512780696078565407),(1396,1387137825643986969),(1400,38386863039906499495460884),(1401,27984830493),(1403,3210048753788418170905),(1404,3481897),(1406,123709488226502),(1407,2287666510258040504352),(1408,123709756727494),(1410,3246996269736189411348),(1414,118210789040275),(1415,3837386672181757780009),(1418,572013781216305193),(1420,208915397484604),(1422,35665599345142918407307296),(1423,62870636653085369849487502),(1424,229252201357353),(1425,1400676112652476457),(1427,9371909852130196578344),(1429,26599393626345692048302100),(1430,235299515310100),(1432,210015244501047),(1433,66497893745289572331454604),(1434,113260906021007),(1435,25502294076),(1436,1441205211099373585),(1442,963862685005815845),(1443,572004985458630681),(1445,572005536691093524),(1449,314470321470415540720478142508),(1453,118210789040281),(1454,292180448849484070849815429140),(1457,14020011941958183780372),(1458,4501473982226473787433),(1461,77077507502626044510847176),(1462,1085491219684516000),(1464,1085491219013042333),(1465,1013430327111319709),(1472,8855450585157538005193),(1473,3481957),(1474,1603389776219398180),(1475,126458199326803),(1476,1148541614467629206),(1479,1013398437045190677),(1480,13208400242012188368934),(1481,140202833797270),(1482,131951059410985),(1483,1148539962314211487),(1484,13208400238713586106406),(1485,14093884496544566927422),(1486,140202430939295),(1488,25502408764),(1492,1720444884563640382),(1496,9408839372378203242655),(1498,56493974885849681970901637778951421956),(1504,140202162643145),(1505,235850747641876),(1507,10846928735012546469897),(1511,12987016787981637361696),(1518,1080983771162443888),(1521,3113067),(1523,3113019),(1524,7748791630851748451635522859499567),(1525,208915396993053),(1529,4685869359323492720695),(1531,108203214755541699262603271),(1532,8892344075503711551645),(1535,140202162503839),(1539,1603340847951962180),(1540,11341840408),(1543,8892235975917911023752),(1544,175930383753248),(1547,1035942826683719814),(1549,123155570753590),(1550,968378385771577503),(1552,8043748802220925706402),(1555,1819512527466668073),(1557,186923084349508),(1558,118210990366855),(1563,115464222261428491102158895),(1565,11843381719552337100862),(1576,122408425186410819356295234),(1581,108202698242201285109932073),(1585,112713431916677),(1586,25502253147),(1595,169328750534692),(1599,923348437818286213),(1601,11437512784544772055078),(1603,1720444884563640414),(1604,77077913403047209287803025),(1605,20737564732),(1606,72845455265533977341075596),(1607,140203907211423),(1608,114362698752009),(1610,1531272257320755225),(1614,11400551738554248929284),(1616,1396172513025081391),(1619,122060220391571),(1623,208915397443637),(1626,1013423729102028959),(1627,4685981960860727042128),(1628,557139212270719285252192338054),(1630,1040455223679312073),(1631,1035950524204638342),(1632,6198822165229935296552),(1633,35666890743346461774438422),(1635,4685869359321881944095),(1636,14093884496543895789647),(1637,123709487833241),(1639,508963939074736181),(1641,4686004471159463518237),(1643,15089778950056423038980),(1645,8486470657790797070470),(1649,1144046255203590185),(1650,6198813158030546354216),(1652,30830486416546749686530052),(1658,1085497267669508272),(1659,3246996269186433597460),(1662,186922882899988),(1663,186923486879764),(1664,1603343596999467044),(1666,1085491220154228896),(1667,314468810017979606455774847022),(1670,1387141674270367764),(1673,7583735849),(1674,123709823778911),(1677,1085491220154384585),(1680,126035018231857714196570165),(1681,1387141674136125469),(1685,4899381273),(1686,886400735277397600362601693191),(1687,1013428127551193233),(1688,1607818055877165076),(1690,14430101654),(1691,7416307274094698725521),(1692,186922882973773),(1693,572010483016966175),(1694,2287666510258040471577),(1695,27985436732),(1697,262470492037476332792856092678),(1699,1008926177124515936),(1700,886400735277397600360252645383),(1702,5838905369),(1703,1603338097092108329),(1704,122060220588179),(1705,900812290423848985),(1706,47833655189533),(1708,229252201357348),(1710,119687567288493311217205314),(1711,169328347856925),(1712,1842008533156143110),(1713,1148541613997940896),(1716,103366404595866019775832071),(1717,93695551328666361425813529),(1722,92368641335345),(1728,1333122667326545928),(1729,1603338648525545477),(1735,2292174755704676234238832587186220),(1736,22885007413),(1738,1819524075560099884),(1739,1878068120729083981),(1740,108203399286036679835312166),(1742,14647106643980540108804),(1743,108203214755541699262930991),(1747,1387154318989631529),(1748,67963718123630520544414784668303507460),(1750,1387137825039949844),(1751,762603103169254499858438586374),(1762,1441184868859109393),(1763,56630687899670),(1765,981897982156013608),(1766,119687567288493311217147970),(1768,1603340847884345380),(1770,86871619387413),(1771,1711537187218432036),(1773,92369446215720),(1774,123155503644693),(1775,108203030288100962167349295),(1776,1603338648861311012),(1777,131951596797973),(1778,10470227989),(1781,1148544363179597958),(1782,169328347856941),(1785,831929559901757939104627621921),(1786,1085497266327330992),(1793,125732085665565219805011990),(1794,1008892084880678937),(1796,113812943470724),(1797,186930197839892),(1798,549700692145365843807275499662),(1801,711652309847171095),(1802,59155534442660339674166709402233806884),(1806,77077249176143169047486504),(1809,27985281077),(1810,396361850876764189),(1813,69824827269151),(1815,12987016787981636935697),(1819,1013430876397346969),(1820,169328482099229),(1821,10920940906132227260433),(1822,8191322731717166416004),(1823,210565000470588),(1824,1441214007192264721),(1825,10330573013989154013204),(1826,85772108308513),(1827,123155503587415),(1828,10957834391532142501929),(1830,819740897712709653),(1832,109961632350229),(1833,1035913683047718933),(1834,1783520567308533806),(1836,89462466222551896017911816),(1837,11437512780696078508057),(1839,1387141674270367785),(1840,13208332675371313324073),(1844,1387190602873348132),(1846,124826276857168573229621310),(1848,76775275615315789355589673),(1849,1144014372185038888),(1853,140202833797303),(1862,1400652473152479257),(1863,123709488226505),(1866,8486484173537817460935),(1867,279252317310844960),(1873,69825498357791),(1874,4685981958109129048105),(1875,1441184868859060241),(1877,1441214007326711849),(1878,127007083225174),(1879,508963386768662564),(1887,4353710854812477947926),(1889,5608467797629438009397),(1893,1085491220154384591),(1895,1085487370454220933),(1896,140202632470711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c395827f1b29 0x1e841e289471a02 0x1f0c21f89610efe 0x20d44b887bb0f82) (w 0x17b445e85750c7e 0x31632585b50bb2 0xc47288eb11ce 0x3ce0f4800711da)) (q (w 0x109c203847f01f1 0x7a447080f309a2 0x142a079c0690006 0x101c2b4857103ee) (w 0x3cc4b440f98822 0xc048880e81e7 0x28aa048c31b1812 0x30240158357067a))) (q (q (w 0xc6c40a8d05038a 0x24607980690122 0x4ae2ba85b5199d 0x246003809101b5) (w 0x36e48a813d0055 0x41e68d8107028d 0x3cc034800301b6 0x176446440db800e)) (q (w 0x1c06d80788273 0x124c705840080f3 0x1852057c0af0fde 0xd942da8459122e) (w 0x1f043bf80af0bda 0x2c647208235037a 0x1e7432580e70bb2 0x38a057c33d0e3a)))) (q (q (q (w 0x36e19e80e700be 0xe1c1ab831714f9 0x10040148e0881c7 0x3bc249808517ba) (w 0x77c41887f30306 0x36c07181c503ae 0x1c740c8864b109e 0xa600180af067a)) (q (w 0xa2057c003020d 0x1c057833d1a7e 0x24403c80f300d2 0xd5c75f40078056) (w 0xb9c1ab8a848053 0x127426e84ac80d3 0x225c1b3883880f3 0x2be2e585350a6e))) (q (q (w 0x11fc44a83a314b9 0x27bc1b0845d1b96 0x137c05781f70a86 0x36e001888f0776) (w 0xeec06d824b1071 0x36e1738003111e 0xd842b8847f1b95 0x25444bd88950a1e)) (q (w 0x2bc06d88970c96 0x137c001888f0776 0x2be01589cd03ee 0x220a06dc85b0055) (w 0x127401583191c4a 0x38e057881d09be 0x3dc081804d1071 0x72c41c404d8006))))) (q (q (q (q (w 0x19140268b5c81df 0x223c1dd849d09be 0x1363ff81630006 0x372c083c50502c9) (w 0x372a09ecd2f16e6 0x15cc2b684850a66 0xc01d414b8a1a 0x39c4c784b682a7)) (q (w 0xc29a805a82ab 0xeac10c82fa82c3 0x118c28b855c82c7 0x5b62a88e1c82cb) (w 0x305a0a6c3c90299 0x26458f80bd0092 0x17ac3114099809e 0x606001888e82f7))) (q (q (w 0xcf40c1c0cd05f1 0x61e01582e701b2 0x376c0e386c90055 0x6261aa80d9103a) (w 0x2e242b883611d29 0xc0fb853b134e 0x22320d0c12701ea 0x272438e81a10cda)) (q (w 0xcf436182f91116 0x624672802b05ce 0x61c1aa889701b2 0xcf47468958830f) (w 0xc44786470056 0xd540c387ff0202 0x14ec1b08dca8203 0x222c0938b6d005a)))) (q (q (q (w 0xb60ad888901c6 0x26d4248823113e5 0xb60ad815d005a 0x40c270849d19ed) (w 0x39ec138888b1072 0x1ffc015831d01ce 0x4f60fc813c81c7 0x13520aec5391d95)) (q (w 0x1bb2016c53b005a 0x26c449a867f1942 0x129c10b871b021a 0xe1c33a80ed0196) (w 0x74c1aa8a8515fe 0x15d432382e71072 0x2684441833d137e 0x221427587ff0632))) (q (q (w 0x32e001888f1122 0xd5433a868f1449 0x20e432382e703a6 0x1ffc18c89bf1106) (w 0x223c0158acd067a 0x2e5a065c0cb0006 0x282c43441878a9e 0x26c0378ce50e7a)) (q (w 0x20743ef8059091e 0xc0e281dd03ca 0xc64739406f8246 0x5dc3ff806f1456) (w 0x225c751833d1072 0x2b32037c02b0196 0x4e438e418989d6 0x26fc0ab88388343)))))) (q (q (q (q (q (w 0x26844418951112e 0x2254001888f0632 0x1be03781890ffe 0x1dc08581a900b1) (w 0xcac0b7828f0e7a 0x270c04d81950336 0x3dc6ac8e028217 0xbc02c88890416)) (q (w 0x16604d807718fe 0x25e44358d5d0e9d 0xc64444888305ce 0x10b402c8cc11a6e) (w 0x22144e183dd0216 0x101c001888f1122 0x20e40e2849d0836 0x1f7c0ee881d03a6))) (q (q (w 0x137419e8a1303ca 0x166015806f1116 0xb9c013897903e5 0x9e26e849d0c8a) (w 0xcf442d8a13139a 0x2244442802b0217 0x1374001888f0836 0x16602c806f1116)) (q (w 0x223c44888850215 0x46a085c4dd0006 0x1bc44584dd00b2 0x222c26e8acc80b3) (w 0x5be146802a82af 0x137402c818981b2 0x62202cc06f1116 0x5346e5406f89ba)))) (q (q (q (w 0x4044e6414d8516 0x13a4444814d1072 0x5bc02c806f1116 0x34d46e5406f81b2) (w 0x5be03987fe8203 0x177c2bd406f80de 0x48c080418988d6 0xa42080c0590516)) (q (w 0x32c44b41958c7e 0x40441c81950197 0x22242748003111e 0x40644484e90236) (w 0xaa08dc14d02dd 0x40408d88391d46 0x2daa065c0cb00b2 0xd3a080c4110a8a))) (q (q (w 0x289447f819904fe 0x273208dc33d03a6 0x1ffc0b68897044a 0x53626e885b02ee) (w 0x330c087886b0235 0x43e26e828d093a 0x2214087814d1071 0xc44786451122)) (q (w 0x222c02c802b0a1e 0x43c015411b8196 0x224444288390a36 0x43e001888f0c8a) (w 0x77440e89c30e79 0x7943ef81e30ffe 0x2ccc05e414d821e 0x53403b809712be))))) (q (q (q (q (w 0x156405380e9036a 0x32c445811b021e 0x77440e81c500de 0x78c3ff81e50fbe) (w 0x6fc15780bc829b 0x8945ce8896817b 0xc6413d88830652 0x5f20b6c4dd10aa)) (q (w 0x220c59b89791942 0x2e741a58375070a 0x2f9c32d8b270c6a 0x1c2c3b787c50aba) (w 0x1e456b89df0e3a 0xbc063839d08ba 0x5b413e8293051e 0x294015828d01ba))) (q (q (w 0x25c0c9832f017a 0x223c42a801900ee 0x20740b987df0006 0x222c26e849d021e) (w 0x28c06b873c805f 0x7140178cc10376 0x78c3ff81e50fbe 0x77440e8dcb02e6)) (q (w 0x1640a6888b021e 0x28e08d80cb00de 0x5d2052c98f09f9 0x270c017873d1982) (w 0x6740c289c5015a 0x15ea017c88b021e 0xa3401385e308da 0x1f7c441802b067a)))) (q (q (q (w 0x221426e802f0632 0x222c001888f1122 0x55c3ff4027830a 0x9e6e58027005f) (w 0xac19e81890215 0x2b626e8283112a 0x2fc2af8d970edd 0x2b444b8b270c96)) (q (w 0x224444284dd005e 0x43c0ce8003111e 0x46c05180271116 0x9e02c806f0196) (w 0x207444584dd10b5 0x9e01580cb004e 0xbe3ab87c71535 0xbe01786c70315))) (q (q (w 0x7c259863b15d1 0x6dc055401f8042 0x1be1738d2280b3 0x4442f684bb12ed) (w 0xf7c003817e8147 0x11ec5c040ab902a 0x1860018060815b 0x2f641c89551115)) (q (w 0x3bc68981cb109d 0x23dc4aa884e817f 0xcf405e833d1a26 0x143c2a1853b017e) (w 0xf7c003802b00c2 0x28ba05ec0ab00c3 0x1fcc10985b900c6 0xcf45ca8d131212))))))) (q (q (q (q (q (q (w 0x684720406381ce 0xcf403188950fbe 0x2f402081f90056 0x2ac1ef8003000e) (w 0x1b141d4807480c7 0x1d62ec893d18ca 0x2ae270849d1929 0xcf431a8c8b05f1)) (q (w 0x5445e38d48817b 0x18bc3768bf70dae 0x1a5417c892b1b5e 0x2f402f8caf0f8e) (w 0x39c2ec838d058e 0x1c7475782170aea 0x16d409c87890d66 0x32f402d405f867a))) (q (q (w 0x14ec2b88d05015a 0x2b63148d9880b7 0x2f61a282171d5d 0x2fe29a850313c1) (w 0x31e6038a0516c5 0x2fe2065c64b0a4d 0x263c42540d783da 0x142c35540ef9392)) (q (w 0x23c2085c4070822 0xe8c0c7410f8006 0x53618c88b48237 0x2e0c129802114c9) (w 0x397c3818c9d15f2 0x5342dc822d067a 0xc478888b168a 0x251a010c02b0636)))) (q (q (q (w 0x70c0c1414d9c7e 0x4820a8c2e7067a 0x48627485bb0bb2 0x2c720abcb831bc1) (w 0xd3414f416d867a 0x1bf449a89e314c2 0x8b41bc8e5f0bca 0x263c67f416f8c8e)) (q (w 0x5f6075808e82eb 0x84431c82290f69 0x5fe17f82f9041a 0x60e2b880bb0c49) (w 0x152006c1090019 0x9c446405380a6 0x9c138888c80ab 0xde01b86888213))) (q (q (w 0x4520c2c03f046d 0x1a441ed411581ce 0x62600184111602 0x140c6e58c2115f9) (w 0x7dc0a588550a0a 0x2b5c2c28d588297 0x62e49e833d03a2 0x34520a5c14b00a9)) (q (w 0xcf40a3813b0a0a 0x1ffc001802b01ce 0x9c44684910296 0x7b4682418f912e) (w 0x22340c788390a7a 0x3084497418f804e 0x14142818dcb0327 0x12440c7853b0ad2))))) (q (q (q (q (w 0x63e42a8027111a 0x1540c7814b00c5 0x22542da81808297 0x22440628180832b) (w 0x63c44a83df0972 0x1f7a0a5c14b112e 0x2ab44448781027a 0x1540a58003111e)) (q (w 0x22242db8180831f 0x2db45b88dca8303 0x52c0c4818f112a 0x4620c7c027111a) (w 0xac556888902aa 0x1f7c0c781f70ffe 0x52c013888d027a 0x1ffc0fb818e8233))) (q (q (w 0x9c44681191aa6 0x104c0a341198296 0xdec0d3413d8006 0x236c3bd8b831cda) (w 0x52e32585d9118a 0xfe44db80831ae9 0x6541da84bb073a 0x176444b83650296)) (q (w 0x11ec09e88950082 0x2224001888f1b96 0x13843ff81f709be 0x15ca0aac1191116) (w 0x137c4448505090a 0x222c27087ff03ee 0x363c4db418f8232 0x12ec1d48341066a)))) (q (q (q (w 0xd940a580a3094a 0x1042ec8897117a 0x22144488895032a 0x2224001888f0c8a) (w 0x13843ff81f709be 0x55427881191116 0x5542818651031e 0x138444487ff031e)) (q (w 0x28e08c888b09be 0x140c0a385350ad1 0x372a0a5c4910816 0x38c2ab413d827a) (w 0x141407e86510ad2 0x12440a5813d080e 0x298a09ec1190006 0x29cc6d4414b893a))) (q (q (w 0x14a410784050db6 0x13444b864b0a46 0x130c3b389e51106 0xeec3ff814b10da) (w 0x22245568181015e 0x191424e88851122 0x222c001888f0aea 0x2b3a026c0a30232)) (q (w 0x5e41e184051ac2 0x192c1b285230a52 0x22144488063112e 0x28c001888f093a) (w 0x13409e88950bb2 0x2be0a181191116 0xb1c166833500e9 0x26dc08884a50f9a)))))) (q (q (q (q (q (w 0x191445e85ed190e 0x18c44b40758bb2 0x22440a180af00ea 0x222c001888f110a) (w 0x4f40ca88950232 0x341c0a640af809a 0xc644418e731bbe 0x192c45e807502f2)) (q (w 0x1ffc0fb8041112e 0x4f444a8195015e 0x223c2ba80a3009a 0x127444288910006) (w 0x13602a81191116 0x138407081d71295 0x36c40e4075893a 0x25444b40a3809a))) (q (q (w 0x1bc44380cd1072 0x28c26f88890056 0x15403a87ff1bb6 0xaa03ac04d103a) (w 0x207403a80a381d6 0x28c40e4075809a 0x1d44e640af809a 0x40c084883881b7)) (q (w 0x75c5a58b05112e 0x2bc06d87ff09c2 0x12746ed80751106 0x273203ac04d103a) (w 0x2ac3ff802b00de 0x1f1c3e08695133a 0x22542ec8ddb0cbe 0x1d6026881d00ea)))) (q (q (q (w 0x1f1c015869500dd 0x20746ed85d90cbe 0x1be44a89cd009a 0x22440628061112d) (w 0xc4478075009a 0x1bc3ff83df112a 0x1764063405580aa 0x15455680af1bb6)) (q (w 0x223c0268895032a 0x259c5f540558006 0x12d431d86331abe 0xac030cb2d13be) (w 0x2ab4026881d1bb6 0x1be026881d0146 0x9c446802d01c5 0xb602a80751116))) (q (q (w 0x2fdc18c896b0ffd 0xbfc6d788830b06 0x3343258c371c72 0x15c01688970c7e) (w 0x1e243e6839d0d06 0x2bcc030871d0d66 0x22340578ddb0056 0x15d402a806f004e)) (q (w 0x22144488003111e 0x2392013c04d103a 0xc0798889016a 0x16dc0ab8752805b) (w 0x2e6a026ccff0746 0x17b44f18961015a 0x5fc5268d2c80ab 0x18e417482eb0422))))) (q (q (q (q (w 0x16fc17c82ff0c5e 0xfa400e803680c3 0x15f4657401d87e2 0x272449e8d2114aa) (w 0xde24e833d0c96 0x79c23480b107d5 0x1304366873f074a 0x35a44d28d9d0a46)) (q (w 0x1f341c383851046 0x1c7438587330eb6 0xcf407680dd006e 0x38ac3258a31093a) (w 0x2cac26f8bf30642 0xde26f849d067a 0x1ef202ac0550db9 0xfc1f7406f81ce))) (q (q (w 0x13a41d180b6807f 0x1ee401340758b8a 0x2ae18c88c08147 0x1d2056c31b004d) (w 0x47443440758426 0x24405140af8006 0x19c44de84288123 0x2c62dd88128147)) (q (w 0x203205ac647021d 0x2de51d88470396 0x2032063c129026a 0x73a06dce451c0a) (w 0x78c3f640e18fb6 0x79440640e38fae 0x14ec30640f383be 0x101c21682670ad2)))) (q (q (q (w 0x12e475682730766 0xec407f84910732 0xb8c05d83fe8207 0x1c31383dd0ae6) (w 0x1244203842d085e 0xc1d883b307be 0x9cc13680ff0206 0x1cc3cb40078732)) (q (w 0x1e1cc8209000e 0x162039c6490169 0x13ac510404b8096 0x2d607980e280b3) (w 0x752038c1eb00e1 0x13ac04f40bb89be 0xd60fc8034813f 0x1842071c0ed02c5))) (q (q (w 0x13bc0e640f3867a 0x42624b81828207 0x9a00fc0e5003d 0x87401340e585ba) (w 0x44618b8026821f 0x9a08cc2e1004d 0xb64013411d84be 0x2160428026827b)) (q (w 0x9a043c087004d 0x204013407d80fa 0x9e13080268103 0x2220a5c2450481) (w 0x18fc0654089848a 0x5360428c0e8197 0x1ab456b82f519fd 0x5ba0aac3a3131e)))))))) (q (q (q (q (q (q (q (w 0xac3b48157867a 0x2b4001876b0632 0x397c0718c9c82c7 0x3343a1417985ce) (w 0x1ddc0bb87971cf6 0xcf417f417f82c6 0x84c047876902fe 0x23e0b1877701ce)) (q (w 0x23e04780030ed5 0x29dc0bfc1110ed1 0x3b0a0c0c1630eee 0x8f400b418382c6) (w 0x38f40378e43038a 0x267c29e86b901ee 0x15ac53b88370e0a 0x1da419e864705ce))) (q (q (w 0x39c0c187970222 0x1dac04781630eee 0x4cc13a40178006 0xe6c67a874304da) (w 0x1a0c1fb811d019a 0x1e5c3a081810922 0x23c00b84eb09da 0x58c3bb800701fe)) (q (w 0x1d042188742802f 0x77c1dd83570f56 0x3457b8a11106e 0x191427080e70ad6) (w 0x5c3b280030ed6 0x1ddc0bb8797067a 0x422006c17f02c6 0x10044c283f7197e)))) (q (q (q (w 0xb943cb87ab0922 0x84c2dc874102ee 0xc006876b13fe 0x5c3b280e709c2) (w 0x58c3bb800701fe 0x4f413d40078056 0xfc129400d81ca 0xfe39986df00ba)) (q (w 0x277c34a87c51bad 0x341460b406f8eae 0x3dc01481c50ae2 0x143c25784d509a2) (w 0xc321802b1662 0x4400580068053 0xd54364400b802a 0x564df88468023))) (q (q (w 0x16e41aa8b0f0055 0x5460d800311f6 0xd2c5ff4015815a 0x24d472d8959108e) (w 0x22dc3238a770dfa 0xc47d81110056 0x23e07b8015101a 0x203400180b311f5)) (q (w 0x23c07b80150056 0x133c2a28ece8167 0xc4468989010ce6 0x4bc09b80070056) (w 0x23e04780b3116e 0x175c20083950c4d 0x2e0c2218dd1073a 0xbfc243870315f2))))) (q (q (q (q (w 0x16e410980e71a8e 0x344c4808bc1067a 0x23c07a800311f6 0x2ce0158015101a) (w 0x211c37e89351cb5 0x191c26a854f14ee 0x2cc088802b116e 0x203400188fb011e)) (q (w 0x54406823b002a 0x23e72388ee802b 0x344c0564015802a 0x22dc2dc81788167) (w 0xac19e8319015a 0x5400188fb0aea 0xc2c25f8c5a802b 0x8b4322893513c6))) (q (q (w 0x15d41738e5f0dfa 0x96c12140f58b72 0x17e689805e8213 0x251c5f483630309) (w 0x1e743e6859b0b3a 0x192c31f85ed0f12 0x134c02781c0823b 0x351c61080c0809f)) (q (w 0x2c5401540c190de 0x23ec4f88319116e 0x4ce00a89030006 0xd5c0998d3d1019) (w 0xac17380151206 0x1c2a09bc02b067a 0x5240a789590262 0x190c099880d026e)))) (q (q (q (w 0xac00a890306ae 0x232c02f89008263 0xac099880d11fa 0x100209bc00311f6) (w 0x1c0c24a8b83170a 0x16e412782ff0fda 0x203401580e70426 0xcf408881498266)) (q (w 0x4dc015800311f6 0x44209bc131116e 0xac0a7c9011a26 0x4620b1c131116e) (w 0x30419e84ff0292 0x2aa400188fb02c6 0x2dc05a80db018e 0x4c445b8137038a))) (q (q (w 0x4cc047802b0266 0x306099880d0476 0xd5c03481450ce9 0x11426b406985ce) (w 0x2d6a022c0c10092 0x126001812919b6 0x244c07081230845 0x16fc1678049116e)) (q (w 0x1c03b807d0fda 0x238c00180af11f6 0x30402b80151206 0x266c0154049808a) (w 0x20c3f682cf00ef 0x240c02480c1010e 0x2e62024cc1b002a 0x15c12a86dd13c6)))))) (q (q (q (q (q (w 0xc47d863f0182 0x23ea03ec0151206 0x2402043c0030b72 0x21c03e82d10c4a) (w 0x88c023814b0572 0x11e02280030182 0x1f61b581b90071 0x2bc44158847038a)) (q (w 0x21bc19e8cd30276 0x240c00188fb0c7e 0x203401580e7002a 0x53c1a5850f0092) (w 0xed41fa8047062a 0x2240978d51161a 0xac02280c10f2e 0x12440684ed11c6))) (q (q (w 0xcf4109824e808f 0x11c03d87ed0056 0x12440684ed11c6 0x15412a40478182) (w 0x22da02ac2d10b7a 0x54481804700ee 0x195c0bd8ba880ef 0x1c2c389893d0faa)) (q (w 0x240431f88471ad6 0x23ec1ab822d00aa 0x203406080570006 0x21e00a89030c96) (w 0x1354173850f1491 0x1e5c043812d0056 0xb3c3f6807b092a 0x240432580770582)))) (q (q (q (w 0x22dc1ab822d00aa 0x15c00a8903008e 0x13b447180450182 0x124406800311f6) (w 0x11e08888b6808b 0xc47d863f00d2 0x21405a80151206 0x238c022802b0182)) (q (w 0xcf4024880d09da 0x116099808f0056 0x360a01bc357006d 0x397c0128c9d0f0a) (w 0x15d411688fd067a 0x22dc00188fb0b72 0x12605683190056 0xdec3c886e714d9))) (q (q (w 0x8b44fc8e61074e 0x320a02ac3bb0b7e 0x1a61648c271446 0x1de1ad85f71751) (w 0x1ee24e82130499 0x25dc6438d9f10c1 0x18fc2ba8b530cca 0x85c2c440878c96)) (q (w 0xd142f28ac10bca 0x23e08780268113 0x37d430f813d0c19 0x31e23f80f88183) (w 0x2a06dcb6d0015 0x14340b385730866 0x3e602488ee81c3 0x2a087c5050015))))) (q (q (q (q (w 0x31c0fb812d86c2 0x1a063c53b0202 0x260098009001e 0x141c39f85df0cbd) (w 0x140c0c9800a801f 0x14ec68d80090a0a 0x3e607c880c8027 0x2a097c197116d)) (q (w 0x35440a41318916 0x21ac3da40d59012 0x4de19e8a368267 0x9e2087c503021d) (w 0x4d43fc40998132 0x23b46a7890a827b 0xe42a68e0c828b 0x7ac09a8483014e))) (q (q (w 0x84c35640398012 0x1741178252814f 0x4a6094813c80bb 0x147422f85f50c11) (w 0x203c2dd8808827b 0x53e20d800a8293 0x58e1098d3114c9 0xe7421786eb0cf5)) (q (w 0x5ee1ce816282f3 0x15aa0b5c16b0311 0x27fc471417f8c8e 0x354403e8c1c8303) (w 0x1c4646814b000e 0x7ac005809b18c6 0x2aa400484950072 0x1422003c003026a)))) (q (q (q (w 0x240f585470132 0x23ec4a8804680e3 0x2c8c570407d8006 0x22dc04cc647045a) (w 0x4d661d83868137 0x60e240848d0015 0x20543fc835d1d49 0x2124073813a830b)) (q (w 0x344c484413b901e 0xd5c1ae883c831f 0x192c09d863f026a 0x3a3472d4135867a) (w 0x242c42888c10c8e 0x143c0e28135102e 0x9d42b480fd0ae6 0x5ac00581110916))) (q (q (w 0x4d619e800302ba 0x213a045c33d0115 0x3432069c8bf01a6 0x204047413b940e) (w 0x2f3c628855e8103 0x1aec391877904c6 0x1dbc717408f8d72 0x4068806d131e)) (q (w 0xcc3508687022e 0x263c00f8bb48003 0x4131871d1392 0x23c0ac8a390066) (w 0x33a000c0e703c6 0x39c0f1800106ba 0x7e0048bb08003 0x3082019c0091911))))))) (q (q (q (q (q (q (w 0x24552406d8012 0x33e0048168811f 0x32068c009030d 0x117c3e440098012) (w 0x33244c08560801b 0x17dc05286c4822f 0xcc409e86330ede 0x279c2af81af0672)) (q (w 0x148469d835d011a 0x1c72046c63f03a6 0x74c1aa83870316 0x8b409240a5867a) (w 0x18b43ee41258c8e 0x62c38581150c52 0x3aaa08ac28d067a 0xcf41ae8ba11452))) (q (q (w 0x5764ff88ec827b 0xe8c25b89d51189 0x205a0b5cddd02d3 0x2c640788150162) (w 0xc0588103033d 0x15740ba876e8163 0x143c07384ef08de 0x67c05880030036)) (q (w 0x5dc404401b81aa 0x377467e401b8036 0xf8465b40b1808a 0x176441a85ed0c7e) (w 0x2e605c890a81ab 0x2e407384ed02d1 0x52406a40b98006 0xc05c880f102e)))) (q (q (q (w 0x2e469588148173 0x1140b588fa8173 0x240206ac0030076 0xc05c80d50076) (w 0x2a9c42140b98036 0x24f4459811d01ab 0x15d441a802d0112 0x23b43258a590b6a)) (q (w 0xc47288e71012 0x2e4471803b11d6 0x182016c01b0006 0x1f1c10683970d2a) (w 0x1a3432d8a090f12 0x27fc01640618c96 0x14f41a5804e8173 0x6144d98129171e))) (q (q (w 0x200c19e813d00c2 0x203440b80a905a2 0x2e4408880f102a 0xc01685c70036) (w 0x22cc09e80d4809f 0x239447588ed0152 0xb400d804f11c6 0x2af4406402d8006)) (q (w 0xb40a9801b008a 0x22e2016c0ad0037 0x186001804f8632 0x2422054cd130059) (w 0x22fa05cc003162a 0x2e605c80d58632 0xb400d80a9122a 0x40e0e981248153))))) (q (q (q (q (w 0x242408189bf109d 0xc6445f80031202 0xc054803b1a26 0x22ca00dc02d0036) (w 0x24c485402d8632 0x25440a0403b901e 0x240a01dc0030076 0x201dc03b00fa)) (q (w 0x200c46088b709d6 0xec2e7811102e2 0x600d83df0972 0x254407980e7101d) (w 0x2141b4403b86ae 0x24e3fa839d00fb 0x1c743198e41096a 0x1c144e4813b13be))) (q (q (w 0xec40b892d01ce 0x3143f7403b867a 0x18ec25a839d00fa 0xc72080e705f2) (w 0x1a5439285cf07be 0x2e843e0899d0f8e 0xf7c04840a9867a 0x4ac7208092818b)) (q (w 0x242c073868d0e3a 0xcf401d80c50152 0x6c00184b90002 0x6420d84168003) (w 0x329c26980ff00da 0x3ec2878aa909b2 0x24e449280f7020a 0xd5c6f184eb01a6)))) (q (q (q (w 0x18fc48688d90602 0x78c48a80031212 0x440a801b1202 0x6408888be8033) (w 0x2a9c42740198002 0x4ec38e88bf0322 0xcf43258de30d1a 0x440a89150032)) (q (w 0x5dc00a8abc8003 0x26c437640158e02 0x1a5403f81330952 0x1f1c3dd8ca1061e) (w 0x38c0e8870b0f12 0x176409580bd0272 0x191c19e85b50aea 0xc00a8811101e))) (q (q (w 0x4180817105ce 0x44440140198036 0x400c80150077 0x67c48040158036) (w 0x6c0008701002a 0x56689819e8003 0x22a00ccd130001 0x338c00080191bc6)) (q (w 0x18c48040198002 0x400c80151a26 0xc0c740018036 0x1e24327829e802b) (w 0x6e0ab80ac8033 0x2b400a80b301aa 0xb7c04740018002 0x22ca00ac54700e2)))))) (q (q (q (q (q (w 0x2af453b84ed0222 0xcf45d087c70d2a 0x230434a8a7680db 0x2aac25b81110eae) (w 0x1b447684ed01ce 0x30442ad801c80db 0xe840438653080a 0x26743bf8077096e)) (q (w 0x1c7439987890f9a 0x45c3e0849f0942 0x2e843ee808902aa 0x1641d1833d0c96) (w 0x18fc40888050c1e 0x203c40485b70aea 0x2584014401d8006 0x2e8408887bb1006))) (q (q (w 0x205c00e880d067a 0x215c421401d80da 0x6444ff88e30fd2 0x2e843e387251d4e) (w 0x740bb815d067a 0x53c39f40298002 0x21ac0948039002a 0x346158de51baa)) (q (w 0x20140268059011a 0x20241d1880f1022 0x37946d687f6802b 0x41c0fc80da8073) (w 0x5440681890072 0x277c71d805d0fae 0x1e0c37386951546 0x2c546a788030f0a)))) (q (q (q (w 0x202440b85bf0426 0xc00e8029101e 0x29dc02340158002 0x238c05887570d2a) (w 0x54c0c0401d82a6 0x7600a8177003a 0x21ac068834d1ca9 0xc3c14687f9022a)) (q (w 0x12e417380a51942 0x16dc2ba8811100a 0xe8c56b87890e16 0xc407803b067a) (w 0x369a014c0591012 0x1a544ef8aaf067a 0xa46a787850f06 0x2024001880f00b2))) (q (q (w 0xa40a9880c8053 0x30200ac015003a 0x15a40a384331d1e 0x7600184910a7a) (w 0x7f2014c0451579 0x10cc217813500fa 0x51c74780c101c2 0x5dc0148491003a)) (q (w 0x39c04540478006 0x95c1608cf4809b 0x1a0c6e880570bae 0x1c0c1ce8af91706) (w 0x16e407382ff02c6 0xa4026890b0426 0xc0238177067a 0xe2014c001002a))))) (q (q (q (q (w 0x44459c87d7000e 0x3a8c3fc81511006 0x1f1c34a87250972 0x205c325833d0cb6) (w 0x745538268800f 0x57c47a891c803b 0x203400e87f906ba 0x196c3dd8961000e)) (q (w 0x205c31f864b067a 0x540018029101e 0x39404040078002 0x329c0848269002e) (w 0x153c4d18c8f1da2 0x1f200ec00301a2 0x9bc04281190142 0x19cc0fe82690096))) (q (q (w 0x14ec02d8e7b1726 0x745e080130922 0x2c02b89ce8027 0x58c2a28159073a) (w 0x3bc0888ed10d66 0xcf40bf80e7116e 0x23ec0228847016e 0x745e0800302ee)) (q (w 0x400a80070026 0x85c32786f08053 0x43434287150466 0x129c0b682771d2e) (w 0xd5433a80dd01da 0xb9c3238011014a 0x15d419e81d3100a 0x52c06783148023)))) (q (q (q (w 0xd2c3eb860318c6 0xe1c6e280a3090e 0x2c842a2871d0016 0x200c0888c2d1da2) (w 0x203c0e9833d0022 0xa43fc880d1022 0x1c5e0801d0026 0x400184b9002a)) (q (w 0x460fd88b8800f 0x18418c8d4f1165 0x2e843e081fb0efe 0x2aa009c0ad067a) (w 0x1e143bd89e30502 0x4c4858911028a 0xa5a009c003015a 0x2124173835503a6))) (q (q (w 0xd2409180159172 0x36472981f50632 0x13a403a80510fde 0x76056800311ca) (w 0x3a44a4401b8036 0x5c20d80970016 0x30ac0918127080a 0x277c1008349001a)) (q (w 0x1e0c01f81f50e66 0x36472687e3014e 0x1d842df8d4f0426 0x287c459805100ea) (w 0x4040578143100a 0x4c05685590006 0x6c25c85cf003a 0x31c08d882c801b))))))))) (q (q (q (q (q (q (q (w 0x2b400188e511f6 0x46c0638820802f 0xcf40b788b71166 0x2b418c800d002e) (w 0x4da006c0030026 0x17941098b210032 0xcf40fd890b1ce2 0x4e056800305ce)) (q (w 0x1f8c22382131cd1 0x1f1c39286951672 0x3a8c19e865b107a 0xc6400988c10c96) (w 0x2142009c00d015a 0x191c5918ccb15c2 0x7ec4858903045a 0x5e05680130006))) (q (q (w 0x31dc5b2835d0195 0x16e42ba87cd107a 0x2c8420d8ccb0426 0x22e43258147019a) (w 0xc6400b88b71182 0xc009833d015a 0x4e0068143100a 0x151420081790015)) (q (w 0x1f8c3398083092a 0x1c741c38b390696 0xcf42dc8b2103a6 0x5600a8157107a) (w 0x5e02d815b1725 0x5c47d809b108d 0xc645e089bf002a 0x1c0068013015a)))) (q (q (q (w 0x3a000c0030002 0x277c3b787c502ca 0x1e26e807915ae 0x2a1c2cc864d0df5) (w 0x44c1c9802519d2 0x5942ae87c70f82 0x1dbc0e8892114f6 0xb9c0c585d90eb6)) (q (w 0x3b406e833d093a 0x2572006c4dd051a 0x3922007c07f13a2 0x4e2e287990746) (w 0xd1c010809f1015 0xa1466b40158002 0x11d42358a870046 0x2764251802f05fa))) (q (q (w 0x5e1a384dd01d6 0x137400b8e251175 0xa2200cc171093a 0x400c88bf05ce) (w 0x2f8a00cc1dd002a 0x63400b89df0f8a 0x5dc123880501d6 0x560ee8019002a)) (q (w 0x20c40bb80b30fed 0x216c4154015802a 0x202a00ac015008a 0x27447040178042) (w 0x6e6aa80010033 0x239c46181d700bd 0x6e001801b11ca 0x6c47b8d5511d5))))) (q (q (q (q (w 0x137c0d1401b8002 0x400b8003170e 0x74415285da803b 0x1f1437c85a11542) (w 0x18c4326864f13c6 0x2574518874d13be 0x19141dd85bb01d6 0x400b8805003a)) (q (w 0x6c00a833b0122 0xb9c26f887a803b 0x6c00b801d11d6 0x7440a80d50002) (w 0x37c47c401b8036 0x4010894d116a 0x6c000802100c6 0x2d1c460401d802a))) (q (q (w 0x50c0318347157e 0xf7c00a801d0122 0x205200dc3470036 0x22fc55f801d815a) (w 0x444000801b11ee 0x24240be88be8037 0x8e00d80031a26 0x91a00dcd130035)) (q (w 0x8c00d88f71a9a 0x42c096401b8002 0x20643fb81f10a86 0x20b41dd824b15ee) (w 0x18a011c2e70006 0x5840118827015a 0x20b441889511066 0x2082011c33d0006)))) (q (q (q (w 0x441480230222 0x20c4689801b002a 0x2ec47240158036 0x8e0bb88ee8037) (w 0x9604e817711c5 0x9400b80030035 0x2b4404401b8002 0x9407c801b0242)) (q (w 0x8a00dcd130002 0x203a012c0011a9a 0x1fea014c0030166 0x5c0c689df0f8a) (w 0xbe012800101f2 0x21ac0038dcd0019 0xcf41ef82e712f2 0x1e32284dd093a))) (q (q (w 0xbc0038111025d 0x407c80170052 0x2b400d8025100a 0x1c0568810800f) (w 0x67a003cd13004a 0x360038901015a 0xc48488e911d5 0x34003800111ee)) (q (w 0x1a40358e588037 0x1b7c34e8b390842 0x1a1433e871d0e16 0xb9c4bc822d0316) (w 0xcf426e849d0c8a 0x35407680dd02ee 0x34146801b07be 0x23dc48084dd033e)))))) (q (q (q (q (q (w 0x1c48488d9121a 0x202a003c0030002 0x3600080210032 0x23e402081c500bd) (w 0x23c447988c7002a 0x4010880b0006 0x2a200cc007001a 0x202c006801912a2)) (q (w 0xc000802111e2 0x666a6800d800e 0x6404880bb0019 0x4fa006c33d000e) (w 0x7e401a81831ac6 0x36689800c8033 0x6e00680010185 0x6c00e80b91029))) (q (q (w 0x19c0094021801a 0x6447587f3172a 0x8448a81610082 0x205419e81f7003a) (w 0x54003800d0036 0xecc00283dc800f 0x3942f3898513e6 0x323c00f866f0ad2)) (q (w 0x396c42284130a86 0x1bf4066893511f2 0x44445a807314ee 0x8c69588e10922) (w 0x1600080070006 0xfdc5698deb11f1 0x58c17f839d019a 0x34ac47084910426)))) (q (q (q (w 0x39c002833d0046 0x1c001800111e2 0x360446a890e800b 0x1ec2006c6e70d2a) (w 0x12009c9271c2a 0x15400b40059a9a 0x242a00ac001000a 0x256a00cc00303f6)) (q (w 0xc4248e5f1316 0x6e0008005002e 0x16042718d691a85 0x1d6c2e8864d0bc6) (w 0x1f74179806f0e66 0xa341d18aaf0316 0x5c24e8805067a 0x203a00ec001000a))) (q (q (w 0x1400e8003009e 0x178c3c485fa803b 0xbcc56b85110a2e 0xeec1be83a30e9e) (w 0x1c307833d003a 0x1400b849d100a 0x10c013401d8002 0x6ec65c8295166a)) (q (w 0x7c0048173017e 0x2fe453c8ac50016 0x2e3c6f285430826 0x81c709881701b2) (w 0x20444028037001e 0x371c07b833d0c8a 0x3e4056880f002e 0xc0038001003a))))) (q (q (q (q (w 0x14056803b000a 0x38dc35581308013 0xc00a880e801f 0x172c0054015800a) (w 0x7c42a1806501ae 0x15400d8e530032 0x1c001801500a2 0xcf400e80f90012)) (q (w 0x560008005002e 0x5c00188e9101d 0x760048001000a 0x5600e801500c1) (w 0x7dc2b68535001d 0x3e0fb8065021e 0x5c00488e90029 0x1e2004c001000a))) (q (q (w 0x1f040a6899d073a 0xf45d083b5016a 0x204440280f906fa 0x1c004833d1012) (w 0x560008005002e 0x1fdc6638b8f044d 0x101c42d880300fe 0x12440a38111019a)) (q (w 0x5c0018817002a 0x2400288090002 0x37cc2ae4015800e 0x763a38d5d0abe) (w 0xea42f18d9100f1 0xf0c08f8802803f 0x246400e886b0222 0xa343ad876f01da)))) (q (q (q (w 0x204424e88050316 0x7c001880f0c8a 0x5c003860f0012 0x1407c8001000a) (w 0x34e439f40218002 0x14ac385886b131e 0x20fc4ad88870a4a 0x25e43fb87290ff2)) (q (w 0x44440182e71c4a 0x127440280150042 0x20244088003101e 0x5c0038009067a) (w 0x7200ac001000a 0x1dbc457891910d6 0x127400f818b0eb6 0x1ec2dc82130c8a))) (q (q (w 0x2419e80151022 0x400b80070c1e 0x144028003101e 0x259407e87f88043) (w 0x8e2488817028e 0x1c00180010025 0xf72009c5b90426 0xd2c02b83ff00a6)) (q (w 0x1c7436f838304ae 0x7e43eb82cf0026 0x8c2098227038a 0x8407c82690922) (w 0x84c2dc807b1bca 0x203c404833d002a 0x400280170006 0x2b400ac0070012))))))) (q (q (q (q (q (w 0x242c18c80108043 0x72008c0150006 0x2464457886b0e8a 0x4400ec6450b72) (w 0x62c146875b0ede 0x201430780210426 0x12400f8009093a 0x1400b8015000e)) (q (w 0x261401940118002 0x239442487ef092a 0x2ce41ce801d0006 0x1c743ad876f00f2) (w 0x8fc0c5828d00de 0x7c00880210426 0x1c3078049067a 0x1400b849d100a))) (q (q (w 0x4600a80090002 0x7600a81fb0159 0x5400488ed005a 0x2c4b28aba803f) (w 0x7dc32881670a0a 0xcf400e885b1042 0x12440008005002e 0x1c008801f0632)) (q (w 0x32d4428401d802a 0x1414287800b107e 0x7dc3288d0502ce 0x12744608e251066) (w 0x12440008005002e 0x1c008801f0632 0x22e2005c01d002a 0x239404a83190036)))) (q (q (q (w 0xcf405680090006 0x1c00a80110016 0x24728807a803b 0x1400b833d015a) (w 0x44005800f0002 0x2062004c007002a 0x1ea00fce250132 0x25418c801f1c9a)) (q (w 0x2c00e800f0012 0x5400880ad067a 0x1400b8007093a 0x137400b40098002) (w 0x2e0048001000a 0x7c468280c91369 0x1c24880030002 0x5c72380088023))) (q (q (w 0xaf200ac001000a 0x175c2f58e230f9a 0xb042488cf50c4a 0x137c4cd864b1012) (w 0x205c00a81111006 0x240008005002e 0x3c200ac0ad000e 0xe4203840b0a0a)) (q (w 0x202424880cd028e 0xc40b8e4709be 0x40028017000e 0x6200ec0150012) (w 0x2419e801501ea 0x560008005002e 0x4418c89651079 0xcf426f801d005a))))) (q (q (q (q (w 0x5c00484dd01f2 0x2ac00a8001000a 0x5a008c01d002a 0x14004800109be) (w 0x1c141ce8bc2802b 0x3794337807f130a 0x127400187290a86 0x5c0088e470922)) (q (w 0x5440480090002 0xf7200cc007000a 0x1bb4469886b0062 0x1f5c16082c519ea) (w 0x193c0e281f90706 0x348438d82271bda 0x1c2c49a8de51392 0x1fe44ad8355110e))) (q (q (w 0x204440282e70032 0xc40785750c8a 0x104c248833d093a 0x202400080171c8e) (w 0x1c0048005002a 0x2b4c1ee40198022 0x3244006401d87ee 0x1e140768b9112ee)) (q (w 0x99c53281630bd6 0x4c3c4801d073a 0x6440181110b72 0x391c19e84910826) (w 0x204432280151012 0x5c4028003101e 0x240088001000a 0x25400d400d800e)))) (q (q (w 0x54056800311ca 0x1400580f9067a 0x1c00680110002 0x2b400b833d01ea) (w 0x3400080050012 0x54006802d0013 0x74726817a8027 0x4c24884130632)) (w 0x3c004833d00c2 0x34056800b01f2 0xc00380050022 0x2b0002))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h42 h46 h50 h62 h64 h92 h122 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3923 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1870 u108 108) u116 116),Z2840⟩,⟨⟨Z183,(R Z4017 u90 90),Z183,Z183⟩,(R u21 Z1078 21),Z2046,Z3322⟩,⟨⟨Z518,Z4137,Z518,Z518⟩,Z1341,(R (R Z2325 u105 105) u125 125),Z3566⟩,⟨(R Z669 u69 69),(R u32 Z1620 32),(R u50 Z2554 50),Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z934 u90 90) u114 114),(R u37 Z1911 37),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R Z298 u69 69),(R Z4040 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u57 (R u42 Z2074 42) 57),Z3357⟩,⟨Z544,(R u21 Z1449 21),Z2392,Z3617⟩,⟨Z749,(R u50 Z1724 50),Z2618,Z3829⟩⟩,⟨⟨⟨Z113,Z3968,Z113,Z113⟩,Z985,(R u37 Z1969 37),(R u57 Z3011 57)⟩,⟨⟨Z402,Z4064,Z402,Z402⟩,Z1182,Z2188,Z3447⟩,⟨Z564,(R u62 (R u32 Z1515 32) 62),Z2417,Z3668⟩,⟨Z775,Z1782,(R u50 Z2659 50),Z3876⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,(R Z1038 u116 116),Z2018,Z3211⟩,⟨⟨(R u42 Z472 42),Z4104,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1227,(R u42 Z2227 42),Z3510⟩,⟨(R u92 Z605 92),Z1566,(R (R Z2459 u46 46) u64 64),Z3722⟩,⟨Z795,Z1819,(R u62 Z2768 62),(R Z3901 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),Z2855⟩,⟨⟨Z188,Z4022,Z188,Z188⟩,(R u21 Z1085 21),Z2050,Z3327⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,(R Z1364 u28 28),(R (R Z2378 u106 106) u126 126),Z3572⟩,⟨(R Z696 u46 46),(R (R u32 Z1630 32) u64 64),(R (R u50 Z2563 50) u58 58),Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨(R Z349 u69 69),(R Z4045 u90 90),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u42 Z2126 42),Z3395⟩,⟨Z548,(R u85 Z1475 85),Z2399,Z3644⟩,⟨Z755,(R u50 (R u42 Z1729 42) 50),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,Z992,(R u101 Z1985 101),(R u57 Z3015 57)⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,(R u32 Z1193 32),Z2194,Z3465⟩,⟨Z572,(R (R (R Z1548 u90 90) u96 96) u126 126),Z2424,Z3694⟩,⟨Z782,Z1796,(R Z2672 u60 60),Z3880⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u21 (R Z1059 u5 5) 21),Z2024,(R Z3235 u64 64)⟩,⟨⟨(R u42 Z477 42),Z4109,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u57 Z1242 57),(R u42 Z2234 42),Z3517⟩,⟨(R Z639 u5 5),Z1579,(R (R Z2482 u108 108) u128 128),Z3755⟩,⟨Z804,Z1839,(R (R Z2804 u114 114) u126 126),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z897,(R u101 Z1895 101),Z2863⟩,⟨⟨Z258,Z4028,Z258,Z258⟩,(R u85 Z1106 85),Z2054,Z3335⟩,⟨⟨Z531,Z4160,Z531,Z531⟩,(R u92 Z1373 92),Z2383,Z3578⟩,⟨Z701,(R u37 (R u1 Z1666 1) 37),Z2598,Z3792⟩⟩,⟨⟨⟨Z88,Z3957,Z88,Z88⟩,Z953,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z370,Z4052,Z370,Z370⟩,(R u85 Z1158 85),(R (R (R u42 Z2140 42) u46 46) u58 58),Z3432⟩,⟨Z555,(R u32 Z1501 32),Z2408,Z3652⟩,⟨Z763,(R (R Z1762 u106 106) u114 114),(R (R Z2645 u116 116) u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1011 u28 28),(R u101 Z1995 101),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z421 1),Z4090,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1200 32),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3491⟩,⟨(R Z586 u28 28),(R u32 Z1557 32),Z2428,Z3710⟩,⟨Z786,Z1801,(R u37 (R u21 Z2720 21) 37),Z3884⟩⟩,⟨⟨⟨Z174,Z4003,Z174,Z174⟩,(R u85 Z1064 85),Z2029,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z486,Z4126,Z486,Z486⟩,Z1256,Z2276,Z3524⟩,⟨Z647,Z1596,(R (R Z2486 u108 108) u128 128),Z3760⟩,⟨Z810,Z1844,Z2813,Z3913⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,(R u50 Z903 50),(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64)⟩,⟨⟨Z287,(R Z4034 u90 90),Z287,Z287⟩,(R u85 Z1111 85),Z2058,Z3341⟩,⟨Z539,(R u124 (R u92 Z1430 92) 124),Z2388,Z3613⟩,⟨Z722,(R u101 (R u65 Z1692 65) 101),Z2610,Z3825⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3963,(R u1 Z99 1),(R u1 Z99 1)⟩,Z959,Z1958,(R u57 Z2927 57)⟩,⟨⟨Z388,Z4058,Z388,Z388⟩,(R u85 Z1168 85),Z2170,Z3437⟩,⟨Z559,(R u32 Z1511 32),Z2413,Z3658⟩,⟨Z770,Z1771,(R u50 Z2651 50),Z3868⟩⟩,⟨⟨⟨Z149,(R Z3984 u90 90),Z149,Z149⟩,(R u92 Z1020 92),(R u101 Z1999 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,Z1215,(R (R Z2221 u108 108) u123 123),Z3505⟩,⟨(R Z591 u28 28),(R u32 Z1561 32),Z2435,Z3716⟩,⟨Z790,Z1813,(R u62 (R u50 Z2764 50) 62),Z3896⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,(R u85 Z1073 85),Z2035,Z3317⟩,⟨⟨Z513,Z4132,Z513,Z513⟩,(R (R Z1311 u28 28) u58 58),(R Z2299 u46 46),Z3547⟩,⟨Z657,(R Z1600 u96 96),(R u50 Z2545 50),Z3764⟩,⟨Z818,(R Z1866 u108 108),Z2829,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3924,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),Z2841⟩,⟨⟨Z185,Z4018,Z185,Z185⟩,(R u21 Z1080 21),Z2047,Z3323⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,Z1352,Z2359,Z3568⟩,⟨(R Z670 u69 69),(R u32 (R Z1627 u28 28) 32),(R u50 Z2557 50),Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,(R u1 Z41 1),(R u1 Z41 1)⟩,Z936,(R u37 Z1915 37),(R Z2908 u116 116)⟩,⟨⟨Z331,(R Z4041 u90 90),Z331,Z331⟩,(R u21 Z1140 21),(R u57 Z2076 57),Z3359⟩,⟨Z545,(R u21 Z1461 21),Z2394,Z3618⟩,⟨Z751,(R u50 (R u42 Z1726 42) 50),Z2619,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3969,(R u65 Z115 65),(R u65 Z115 65)⟩,Z988,(R u37 Z1970 37),(R u57 Z3012 57)⟩,⟨⟨Z403,Z4079,Z403,Z403⟩,(R u32 Z1187 32),Z2191,Z3454⟩,⟨Z565,(R u62 (R u32 Z1516 32) 62),Z2418,Z3670⟩,⟨Z776,Z1785,(R u50 Z2660 50),Z3877⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,(R u21 Z1044 21),Z2019,(R Z3232 u64 64)⟩,⟨⟨Z473,Z4105,Z473,Z473⟩,(R Z1229 u96 96),Z2228,Z3512⟩,⟨(R u92 Z608 92),Z1569,(R Z2460 u64 64),Z3724⟩,⟨(R u32 Z796 32),Z1822,(R u62 (R u50 Z2770 50) 62),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R u101 Z1891 101),Z2856⟩,⟨⟨Z192,Z4024,Z192,Z192⟩,(R u21 Z1086 21),Z2051,Z3328⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,(R Z1365 u28 28),(R (R Z2380 u106 106) u126 126),Z3574⟩,⟨(R Z697 u46 46),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u50 Z2565 50) u58 58),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u101 Z1935 101),(R u57 Z2920 57)⟩,⟨⟨(R Z352 u69 69),(R Z4046 u90 90),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1145 21),(R u42 Z2132 42),Z3412⟩,⟨Z550,(R u85 Z1481 85),Z2400,Z3645⟩,⟨Z756,(R u50 (R u42 Z1732 42) 50),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3975,(R u65 Z125 65),(R u65 Z125 65)⟩,Z995,(R u101 Z1986 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u1 Z408 1),Z4085,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1196 32),Z2195,Z3467⟩,⟨Z574,Z1553,Z2425,Z3696⟩,⟨(R u32 Z783 32),Z1797,(R u37 (R u21 Z2710 21) 37),Z3881⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,(R u85 Z1060 85),Z2025,(R Z3236 u64 64)⟩,⟨⟨(R u42 Z478 42),Z4110,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u57 Z1245 57),(R u42 Z2236 42),Z3519⟩,⟨(R Z643 u5 5),Z1591,(R Z2483 u108 108),Z3756⟩,⟨Z805,Z1840,Z2806,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z898 50),(R u101 Z1896 101),Z2866⟩,⟨⟨(R Z270 u5 5),Z4029,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),Z2055,Z3337⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,(R u92 Z1375 92),Z2385,Z3579⟩,⟨Z718,(R u37 (R u1 Z1672 1) 37),Z2600,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3960,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z372,Z4053,Z372,Z372⟩,(R u85 Z1159 85),(R (R u42 Z2141 42) u58 58),Z3433⟩,⟨Z556,(R u32 Z1503 32),Z2409,Z3653⟩,⟨Z765,(R (R Z1763 u106 106) u114 114),(R (R Z2646 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1013 u28 28),(R u101 Z1996 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R (R Z2218 u105 105) u108 108),Z3495⟩,⟨(R Z588 u28 28),(R u32 Z1558 32),Z2429,Z3712⟩,⟨(R u32 Z787 32),Z1808,(R u101 (R u85 Z2736 85) 101),Z3885⟩⟩,⟨⟨⟨Z176,Z4004,Z176,Z176⟩,(R u85 Z1065 85),Z2030,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,Z1294,(R u37 Z2287 37),Z3525⟩,⟨Z648,Z1597,(R (R Z2487 u108 108) u128 128),Z3761⟩,⟨Z812,Z1845,Z2815,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3942,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,Z1905,(R Z2884 u64 64)⟩,⟨⟨Z288,(R Z4036 u90 90),Z288,Z288⟩,(R u85 Z1112 85),Z2061,Z3351⟩,⟨Z541,(R u124 (R u92 Z1440 92) 124),Z2389,Z3614⟩,⟨Z723,(R u101 (R u65 Z1698 65) 101),Z2615,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3964 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨Z396,Z4059,Z396,Z396⟩,(R u85 Z1169 85),Z2175,Z3439⟩,⟨Z560,(R u32 Z1512 32),Z2414,Z3661⟩,⟨Z772,Z1773,Z2653,Z3873⟩⟩,⟨⟨⟨Z150,Z3985,Z150,Z150⟩,Z1021,(R u101 Z2000 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u42 Z463 42),Z4096,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1218,(R (R Z2222 u105 105) u123 123),Z3506⟩,⟨(R u92 Z597 92),(R u32 Z1562 32),Z2444,Z3718⟩,⟨(R u32 Z791 32),Z1814,(R u50 Z2765 50),Z3897⟩⟩,⟨⟨⟨Z180,Z4010,Z180,Z180⟩,(R u85 (R Z1075 u69 69) 85),Z2042,Z3318⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3560⟩,⟨(R Z665 u69 69),(R u32 Z1608 32),(R u50 Z2547 50),Z3775⟩,⟨Z821,(R Z1867 u116 116),Z2830,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2849⟩,⟨⟨Z186,Z4020,Z186,Z186⟩,(R u21 Z1082 21),Z2048,Z3325⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,(R Z1362 u28 28),Z2370,Z3569⟩,⟨Z671,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u50 Z2560 50),Z3783⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,(R u101 Z1932 101),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z334,(R Z4043 u90 90),Z334,Z334⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3375⟩,⟨Z546,(R u21 Z1467 21),Z2395,Z3619⟩,⟨Z753,(R u42 Z1727 42),Z2620,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3971,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,(R u37 Z1972 37),(R u57 Z3013 57)⟩,⟨⟨Z404,Z4080,Z404,Z404⟩,(R u32 Z1190 32),Z2192,Z3456⟩,⟨Z569,(R u62 Z1518 62),Z2420,Z3689⟩,⟨Z777,Z1787,(R u50 Z2663 50),Z3878⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,(R u21 Z1050 21),Z2021,(R Z3233 u64 64)⟩,⟨⟨(R u42 Z474 42),Z4107,(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1230 u96 96),Z2230,Z3514⟩,⟨(R Z613 u108 108),Z1571,(R (R Z2461 u46 46) u64 64),Z3735⟩,⟨(R u32 Z797 32),Z1825,(R u62 (R u50 Z2771 50) 62),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R u101 Z1892 101),Z2858⟩,⟨⟨Z193,Z4025,Z193,Z193⟩,Z1102,Z2052,Z3331⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,(R Z1366 u28 28),(R (R Z2381 u106 106) u126 126),Z3575⟩,⟨Z698,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u50 Z2567 50) u58 58),Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R u101 Z1936 101),(R u57 Z2921 57)⟩,⟨⟨Z353,(R Z4049 u90 90),Z353,Z353⟩,(R u85 Z1156 85),(R (R (R u42 Z2138 42) u46 46) u58 58),Z3427⟩,⟨Z551,(R u85 Z1487 85),Z2401,Z3649⟩,⟨Z757,Z1751,(R (R Z2643 u113 113) u116 116),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1001,(R u101 Z1987 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u1 Z411 1),Z4086,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1197 32),Z2196,Z3471⟩,⟨Z576,(R u32 Z1554 32),Z2426,Z3707⟩,⟨Z784,Z1799,(R u37 (R u21 Z2716 21) 37),Z3882⟩⟩,⟨⟨⟨Z164,Z3999,Z164,Z164⟩,(R u85 Z1061 85),Z2026,Z3237⟩,⟨⟨(R u42 Z479 42),Z4113,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u57 Z1248 57),(R u42 Z2238 42),Z3521⟩,⟨(R Z644 u5 5),Z1592,(R (R Z2484 u108 108) u128 128),Z3758⟩,⟨Z807,Z1841,Z2811,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z899 50),(R u101 Z1898 101),(R Z2880 u64 64)⟩,⟨⟨(R Z272 u5 5),Z4030,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1108 85),Z2056,Z3339⟩,⟨⟨Z534,Z4164,Z534,Z534⟩,(R (R Z1393 u89 89) u123 123),Z2386,Z3589⟩,⟨Z719,(R u37 (R u1 Z1677 1) 37),Z2601,Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3961,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨Z374,Z4055,Z374,Z374⟩,(R u85 Z1166 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3434⟩,⟨Z557,(R u62 (R u32 Z1504 32) 62),Z2411,Z3654⟩,⟨Z766,Z1765,(R u50 Z2648 50),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1014 u28 28),(R u101 Z1997 101),(R u62 Z3167 62)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1202 32),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3500⟩,⟨(R Z589 u28 28),(R u32 Z1559 32),Z2432,Z3713⟩,⟨Z788,Z1811,(R u101 (R u85 Z2742 85) 101),Z3886⟩⟩,⟨⟨⟨Z177,Z4007,Z177,Z177⟩,(R u85 Z1066 85),Z2031,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4128,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1305,(R u37 Z2291 37),Z3534⟩,⟨Z651,Z1598,(R u57 (R u50 Z2490 50) 57),Z3762⟩,⟨Z814,Z1851,Z2823,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,(R u37 Z1906 37),(R Z2885 u64 64)⟩,⟨⟨Z291,(R Z4037 u90 90),Z291,Z291⟩,(R u21 Z1130 21),(R u57 (R u42 Z2067 42) 57),Z3352⟩,⟨Z542,(R (R u92 (R Z1441 u90 90) 92) u96 96),Z2390,Z3615⟩,⟨Z724,Z1712,Z2616,Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,(R u37 Z1960 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,(R u85 Z1170 85),Z2177,Z3445⟩,⟨Z562,(R u62 (R u32 Z1513 32) 62),Z2415,Z3663⟩,⟨Z773,Z1774,Z2654,Z3874⟩⟩,⟨⟨⟨Z151,Z3986,Z151,Z151⟩,(R u92 Z1023 92),Z2011,(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨(R u42 Z469 42),Z4101,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1221,(R u42 Z2224 42),Z3508⟩,⟨(R u92 Z599 92),(R u32 Z1563 32),(R (R Z2456 u46 46) u64 64),Z3719⟩,⟨(R u32 Z793 32),Z1817,(R u50 Z2766 50),Z3899⟩⟩,⟨⟨⟨Z181,Z4015,Z181,Z181⟩,Z1076,Z2043,Z3319⟩,⟨⟨Z516,Z4135,Z516,Z516⟩,(R Z1313 u58 58),(R u101 Z2311 101),Z3563⟩,⟨(R Z666 u69 69),(R u32 Z1609 32),(R u50 Z2548 50),Z3776⟩,⟨(R Z824 u96 96),(R (R Z1868 u108 108) u116 116),Z2837,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z2850⟩,⟨⟨Z187,Z4021,Z187,Z187⟩,(R u21 Z1083 21),Z2049,Z3326⟩,⟨⟨Z521,Z4149,Z521,Z521⟩,(R Z1363 u28 28),(R (R Z2376 u106 106) u126 126),Z3570⟩,⟨(R Z694 u46 46),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u50 Z2562 50) u58 58),Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,Z942,(R u101 Z1933 101),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z335,(R Z4044 u90 90),Z335,Z335⟩,(R u21 Z1143 21),(R u42 Z2121 42),Z3380⟩,⟨Z547,Z1470,Z2398,Z3620⟩,⟨Z754,(R u50 Z1728 50),Z2639,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3972,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,(R u37 Z1974 37),(R u57 Z3014 57)⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,(R u32 Z1191 32),Z2193,Z3458⟩,⟨Z570,(R u62 Z1519 62),Z2421,Z3691⟩,⟨(R u32 Z780 32),Z1788,Z2666,Z3879⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,(R u21 Z1057 21),Z2022,(R Z3234 u64 64)⟩,⟨⟨(R u42 Z475 42),Z4108,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u57 Z1239 57),Z2232,Z3515⟩,⟨Z618,Z1572,Z2476,Z3752⟩,⟨Z799,Z1828,Z2795,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z896 50),(R u101 Z1894 101),Z2859⟩,⟨⟨Z247,Z4027,Z247,Z247⟩,(R u85 Z1104 85),Z2053,Z3333⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,(R u92 Z1372 92),Z2382,Z3577⟩,⟨Z699,Z1659,Z2594,Z3791⟩⟩,⟨⟨⟨Z87,Z3956,Z87,Z87⟩,Z946,(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨Z365,Z4051,Z365,Z365⟩,(R u85 Z1157 85),(R (R u42 Z2139 42) u46 46),Z3428⟩,⟨Z554,Z1500,Z2406,Z3651⟩,⟨Z762,(R (R Z1759 u106 106) u114 114),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3977,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),(R u101 Z1988 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u1 Z420 1),Z4089,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1199 32),Z2214,Z3488⟩,⟨Z578,(R u32 Z1556 32),Z2427,Z3708⟩,⟨(R u32 Z785 32),Z1800,(R u37 (R u21 Z2719 21) 37),Z3883⟩⟩,⟨⟨⟨Z172,Z4000,Z172,Z172⟩,(R u85 Z1062 85),Z2028,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z480,Z4124,Z480,Z480⟩,(R u57 Z1251 57),Z2241,Z3522⟩,⟨Z645,Z1595,(R Z2485 u128 128),Z3759⟩,⟨Z808,Z1842,Z2812,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z901 50),(R u101 Z1901 101),(R Z2881 u64 64)⟩,⟨⟨Z284,Z4033,Z284,Z284⟩,(R u85 Z1110 85),Z2057,Z3340⟩,⟨Z538,(R u124 (R u92 Z1429 92) 124),Z2387,Z3610⟩,⟨Z720,(R u37 (R u1 Z1678 1) 37),Z2604,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3962,(R u1 Z92 1),(R u1 Z92 1)⟩,Z957,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,(R u85 Z1167 85),(R (R (R u42 Z2143 42) u46 46) u58 58),Z3436⟩,⟨Z558,(R u62 Z1507 62),Z2412,Z3656⟩,⟨Z767,Z1770,(R u50 Z2650 50),Z3866⟩⟩,⟨⟨⟨Z141,(R Z3983 u90 90),Z141,Z141⟩,(R Z1015 u28 28),(R u101 Z1998 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4093,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1205,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3501⟩,⟨(R Z590 u28 28),(R u32 Z1560 32),Z2434,Z3715⟩,⟨(R u32 Z789 32),Z1812,Z2753,Z3895⟩⟩,⟨⟨⟨Z178,Z4008,Z178,Z178⟩,(R u85 Z1068 85),Z2034,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2296 37),Z3545⟩,⟨Z656,Z1599,(R u50 Z2542 50),Z3763⟩,⟨Z816,(R (R Z1865 u108 108) u116 116),Z2824,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3944 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z931 u90 90) u114 114),(R u37 Z1908 37),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R Z296 u69 69),(R Z4038 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u57 (R u42 Z2070 42) 57),Z3353⟩,⟨Z543,Z1447,Z2391,Z3616⟩,⟨Z747,(R u42 Z1723 42),Z2617,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3967,(R u1 Z104 1),(R u1 Z104 1)⟩,Z983,(R u37 Z1961 37),(R u57 Z3010 57)⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,(R u85 Z1171 85),Z2179,Z3446⟩,⟨Z563,(R u32 Z1514 32),Z2416,Z3665⟩,⟨Z774,Z1775,Z2657,Z3875⟩⟩,⟨⟨⟨Z155,Z3989,Z155,Z155⟩,(R u92 Z1032 92),Z2016,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,Z1224,(R u42 Z2225 42),Z3509⟩,⟨(R u92 Z603 92),Z1565,(R (R Z2458 u46 46) u64 64),Z3721⟩,⟨(R u32 Z794 32),Z1818,(R u62 Z2767 62),Z3900⟩⟩,⟨⟨⟨Z182,Z4016,Z182,Z182⟩,(R u21 Z1077 21),Z2045,Z3321⟩,⟨⟨Z517,Z4136,Z517,Z517⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3564⟩,⟨(R Z668 u69 69),(R u32 Z1614 32),(R u50 Z2553 50),Z3778⟩,⟨(R Z828 u96 96),(R (R Z1869 u108 108) u116 116),Z2838,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
