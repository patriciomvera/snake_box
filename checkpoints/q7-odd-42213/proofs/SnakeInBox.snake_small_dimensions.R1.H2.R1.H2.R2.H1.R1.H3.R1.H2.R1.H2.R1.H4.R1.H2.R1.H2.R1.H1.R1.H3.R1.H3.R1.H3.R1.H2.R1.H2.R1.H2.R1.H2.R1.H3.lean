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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 127007083520135) (lf 1941613)) (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 11879686313) (lf 16040714439) (lf 1728691)) (node (node (lf 47832446984211) (lf 13087703092) (lf 47832446984211) (lf 47832446984211)) (lf 16711491737) (lf 48934106603593) (lf 137454927200446)) (node (node (lf 105014031999119) (lf 14362173526) (lf 105014031999119) (lf 105014031999119)) (lf 12819325087) (lf 1827023) (lf 3350935))) (node (node (node (lf 4630683653) (lf 86871082516496) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 99135754527527676485861384) (lf 1958119)) (node (node (lf 7674566190327676371080) (lf 138549069316126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282405043) (lf 1712333) (lf 16712114357)) (node (node (lf 6715326495144419672198) (lf 126456051843126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845889723) (lf 14564384921) (lf 3514795)) (node (node (lf 106113677910173) (lf 16913358972) (lf 106113677910173) (lf 106113677910173)) (lf 12953460897) (lf 1777873) (lf 3244363))) (node (node (node (lf 79187223900077411688054791) (lf 10939990040) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234829) (lf 1695949) (lf 130857723101360)) (node (node (lf 46730922074131) (lf 14228414548) (lf 46730922074131) (lf 46730922074131)) (lf 34638307680295) (lf 14698602707) (lf 2023655)) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 1794259) (lf 3490079)) (node (lf 319523) (lf 55530236715013) (lf 130307497435301) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 12819226791) (lf 15906513101) (lf 679987)) (node (node (lf 117110136283283) (lf 12215189558) (lf 117110136283283) (lf 117110136283283)) (lf 16711606453) (lf 52232641372183) (lf 2056411)) (node (node (lf 10478020865789331144716) (lf 117661166649416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 9298023808194401697948) (lf 1679517) (lf 3391797)) (node (lf 99517413499013) (lf 8412670170696942895236) (lf 1108016365720846502) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 11342766245) (lf 7896134315035445444742) (lf 13429788191944845393964)) (node (node (lf 17043571204103) (lf 98966650126366) (lf 17043571204103) (lf 17043571204103)) (lf 106114751733905) (lf 8781650092566125265038) (lf 8121131109)) (node (node (lf 84023517438318590189256710) (lf 125356405981236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116992775226982552) (lf 48934106505241) (lf 25770819648)) (node (node (lf 8191210140627843072142) (lf 126459138850916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12819226783) (lf 122610245099679) (lf 3522881))) (node (node (node (lf 11074084997) (lf 100065222246416) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 114912455598217) (lf 1958063)) (node (node (lf 7674638256168252833928) (lf 12080930868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 14027399313) (lf 16443547861)) (node (node (lf 10330573015638421454868) (lf 12885450816) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 68723570860085) (lf 16711885013) (lf 3178761)) (node (lf 10805829777) (lf 581699) (lf 1859683) (lf 3391821))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 1794255) (lf 1007733)) (node (node (lf 29139004497941) (lf 15302156388) (lf 29139004497941) (lf 29139004497941)) (lf 11437512784544503578646) (lf 1744981) (lf 16577781943)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021021) (lf 14698569883) (lf 3260711)) (node (lf 1368227) (lf 97926681079912863791333380) (lf 1099004218327990436) (lf 3293535))) (node (node (node (lf 110512261111941) (lf 98966515908636) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 1941709) (lf 2007267)) (node (node (lf 117110136283269) (lf 13423149128) (lf 117110136283269) (lf 117110136283269)) (lf 12282306713) (lf 103367511405016791359471638) (lf 8389615725)) (node (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356211759) (lf 16980287645) (lf 3522869)) (node (lf 8412526040113556504708) (lf 56630151028807) (lf 66527500755045) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 1646665) (lf 16980484301)) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (lf 7084346957107568115856) (lf 1513254010252492816) (lf 8389566549)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 4094124083) (lf 66526426865689) (lf 3195139)) (node (node (lf 35736342749213) (lf 138553766936676) (lf 35736342749213) (lf 35736342749213)) (lf 4362592317) (lf 14967038111) (lf 3293511))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 972891882211819656) (lf 131407143362735)) (node (node (lf 14161191059) (lf 12886237248) (lf 14161191059) (lf 14161191059)) (lf 11363716799950764785700) (lf 5839167571) (lf 8121147479)) (node (node (lf 88520954929301) (lf 117660629778496) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311917) (lf 16711885001) (lf 3375385)) (node (lf 10805813393) (lf 1630403) (lf 8634112179769926238370) (lf 3391829))) (node (node (node (lf 13356032135) (lf 116558433779736) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 1679437) (lf 1007735)) (node (node (lf 46732801155093) (lf 1925155) (lf 46732801155093) (lf 46732801155093)) (lf 12819292327) (lf 12544308436063486623764) (lf 136905708437720)) (node (node (lf 102815008776339) (lf 15436636262) (lf 102815008776339) (lf 102815008776339)) (lf 106115557073053) (lf 1794205) (lf 3244331)) (node (lf 55528894341157) (lf 125908377215173) (lf 57731273482311) (lf 3342691))) (node (node (node (lf 6198790635083801870468) (lf 13087506460) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416605713) (lf 6376005711) (lf 2023651)) (node (node (lf 17044108140563) (lf 15436415078) (lf 17044108140563) (lf 17044108140563)) (lf 12953493657) (lf 122609976533143) (lf 16980598973)) (node (node (lf 52231030448159) (lf 125358553464916) (lf 52231030448159) (lf 52231030448159)) (lf 12953575611) (lf 52232909938719) (lf 3506487)) (node (lf 10846928735012479320070) (lf 56630687948871) (lf 893035) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 3211649) (lf 1409359877) (lf 1409359877)) (lf 385059) (lf 99135754527527676485877828) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 14027448465) (lf 7852433461)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 12685107355) (lf 136903762043093) (lf 3293443)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 12953575613) (lf 1826977) (lf 3457353))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 745551) (lf 16040730801)) (node (node (lf 7748434236364146507923) (lf 1597603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058213) (lf 5839151123) (lf 7986667575)) (node (node (lf 14563877015) (lf 15772155968) (lf 14563877015) (lf 14563877015)) (lf 68723570810909) (lf 1794139) (lf 3522841)) (node (lf 12953329809) (lf 46734412161093) (lf 59930162274341) (lf 3539285))) (node (node (node (lf 40133852209157) (lf 10201423896) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 7315496973) (lf 1007699)) (node (node (lf 99516071190675) (lf 16644333688) (lf 99516071190675) (lf 99516071190675)) (lf 9076653868811560468630) (lf 14564368581) (lf 13946297033705294348346)) (node (node (lf 981886983818403986) (lf 16644595832) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971885) (lf 1745101) (lf 3211569)) (node (lf 95119098552453) (lf 125907840311429) (lf 108203214755541699262988326) (lf 3539301))) (node (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783057) (lf 14027448519) (lf 2056403)) (node (node (lf 47830836387863) (lf 16912810108) (lf 47830836387863) (lf 47830836387863)) (lf 16711590041) (lf 9076770979996205891734) (lf 16040845503)) (node (node (lf 105014166282395) (lf 136353669906516) (lf 105014166282395) (lf 105014166282395)) (lf 12953575599) (lf 1827035) (lf 3178813)) (node (lf 127004935774343) (lf 127007486189767) (lf 1941739) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 112711552966797) (lf 10603487262) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 13893165199) (lf 9224480056518695862450)) (node (node (lf 47830836371463) (lf 109963242962996) (lf 47830836371463) (lf 47830836371463)) (lf 864791196094234776) (lf 66526426882133) (lf 135255903944894)) (node (node (lf 8191075032088930599054) (lf 15772336214) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 105015642808479) (lf 14966972575) (lf 3375425))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 114912455614661) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 1376291) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 14027432081) (lf 16980549861)) (node (node (lf 7895918115861830975622) (lf 12214689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845856923) (lf 136903762043081) (lf 3547567)) (node (node (lf 10805829789) (lf 138555109113976) (lf 10805829789) (lf 10805829789)) (lf 869299194305052832) (lf 1777825) (lf 3260747))) (node (node (node (lf 11208302727) (lf 11275534360) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 1679555) (lf 15973613744)) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (lf 30239992635415) (lf 14430134419) (lf 2023639)) (node (node (lf 17044376608787) (lf 14227767363) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 2056411) (lf 3178789)) (node (lf 417827) (lf 55531042086981) (lf 1099008066820260036) (lf 3539287))) (node (node (node (lf 110512261111943) (lf 10469269532) (lf 110512261111943) (lf 110512261111943)) (lf 11745419407) (lf 1679557) (lf 111830139851395718072385586)) (node (node (lf 117108257235077) (lf 12886278208) (lf 117108257235077) (lf 117108257235077)) (lf 12953510057) (lf 103367511432038939215151174) (lf 2056379)) (node (node (lf 10478020867438799912972) (lf 125357748158536) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 9298023808193998979228) (lf 2072733) (lf 3424565)) (node (lf 125906229502117) (lf 8412670172895966150788) (lf 1108012517094375590) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3342715) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 8486430125394151096454) (lf 16980484325)) (node (node (lf 25840603766799) (lf 100066161770526) (lf 25840603766799) (lf 25840603766799)) (lf 12953460905) (lf 1712209) (lf 8121131093)) (node (node (lf 87421443301523) (lf 126455917625396) (lf 87421443301523) (lf 87421443301523)) (lf 1116998272919339160) (lf 66526426882073) (lf 25770786880)) (node (node (lf 1318945) (lf 15301697636) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 14967070879) (lf 3547567))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 972891882211819716) (lf 16040714415)) (node (node (lf 3422724115) (lf 12214255651) (lf 3422724115) (lf 3422724115)) (lf 33538661834789) (lf 14027399313) (lf 16443547829)) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35738221977645) (lf 14564368537) (lf 3244301)) (node (lf 12953329823) (lf 680003) (lf 6913040483) (lf 3457357))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 1925327) (lf 958563)) (node (node (lf 46731190542357) (lf 15435874339) (lf 46731190542357) (lf 46731190542357)) (lf 11437512780695877238806) (lf 48933972254741) (lf 16577650871)) (node (node (lf 87421711769747) (lf 15301640259) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 16846119067) (lf 3309863)) (node (lf 1466531) (lf 117111747322053) (lf 9003074083391570215076) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 15906480269) (lf 2007251)) (node (node (lf 6641530511650192507012) (lf 14228455508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711606441) (lf 103367511432038939215052822) (lf 8389615677)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 16980222109) (lf 3359031)) (node (lf 1368103) (lf 56630687899719) (lf 57731273498697) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 11342749833) (lf 40136939708425) (lf 16980484269)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 14027448521) (lf 8389566517)) (node (node (lf 118207768879239) (lf 105565330604086) (lf 118207768879239) (lf 118207768879239)) (lf 8254906427) (lf 66526426767385) (lf 3227907)) (node (node (lf 18144022437905) (lf 15435915366) (lf 18144022437905) (lf 18144022437905)) (lf 4362592289) (lf 14966972575) (lf 3342663))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 972891882211803272) (lf 16040714415)) (node (node (lf 10403111059) (lf 548899) (lf 10403111059) (lf 10403111059)) (lf 11363716799950764785684) (lf 6107603027) (lf 8121147447)) (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (lf 68723839311901) (lf 14564270233) (lf 3408153)) (node (lf 12953329821) (lf 1728707) (lf 1876069) (lf 3424597))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 5436448837) (lf 974931)) (node (node (lf 29139004465157) (lf 1335403) (lf 29139004465157) (lf 29139004465157)) (lf 12819292311) (lf 102762974708232082422267924) (lf 2056315)) (node (node (lf 837756402579759250) (lf 876611) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 16980336853) (lf 3260715)) (node (lf 55528894275589) (lf 117111478853765) (lf 57731273252903) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 109961632350236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1369121227842879504) (lf 7449747535) (lf 2023635)) (node (node (lf 30238247673875) (lf 1376363) (lf 30238247673875) (lf 30238247673875)) (lf 16711688373) (lf 9076798002144061571270) (lf 16980484285)) (node (node (lf 52231030431767) (lf 126458065109076) (lf 52231030431767) (lf 52231030431767)) (lf 106115691372703) (lf 52232641437727) (lf 3522871)) (node (lf 10847144907794593103878) (lf 56630687883271) (lf 909419) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3309953) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 99135164195684672269221896) (lf 9298226494919463764140)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 3959873587) (lf 14027448465) (lf 16980582645)) (node (node (lf 118208171532423) (lf 116560447045686) (lf 118208171532423) (lf 118208171532423)) (lf 16845873339) (lf 119311441764505) (lf 3326211)) (node (node (lf 35736342732817) (lf 16643981419) (lf 35736342732817) (lf 35736342732817)) (lf 12953575601) (lf 14967054545) (lf 3490121))) (node (node (node (lf 2617434119) (lf 85772107743256) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 745539) (lf 15973843152)) (node (node (lf 1220629) (lf 13422362659) (lf 1220629) (lf 1220629)) (lf 12148056213) (lf 14430150867) (lf 2040055)) (node (node (lf 10805780617) (lf 136352327729216) (lf 10805780617) (lf 10805780617)) (lf 95507501207548606221221916) (lf 6376087635) (lf 3195163)) (node (lf 7084274890716363292816) (lf 55530505183301) (lf 107598678076773038304280644) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 15771828248) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 12249124497688531337228) (lf 1007667)) (node (node (lf 117108257235091) (lf 16912449571) (lf 117108257235091) (lf 117108257235091)) (lf 12953510069) (lf 9002984002601856041108) (lf 2072827)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971869) (lf 2072789) (lf 3309873)) (node (lf 125905692598437) (lf 125908377182341) (lf 108203214782563297027211302) (lf 3359079))) (node (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460911) (lf 14966989007) (lf 2056371)) (node (node (lf 30238247673863) (lf 100067638165556) (lf 30238247673863) (lf 30238247673863)) (lf 12953395353) (lf 9076798002144061472918) (lf 137455464202462)) (node (node (lf 105014166282391) (lf 138552693194836) (lf 105014166282391) (lf 105014166282391)) (lf 12953575583) (lf 14967038159) (lf 3277117)) (node (lf 127005875364007) (lf 113812943986823) (lf 1958123) (lf 3252619))))) (node (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 118211393151111) (lf 68726792429613)) (node (node (lf 918828891648401540) (lf 10940039198) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460909) (lf 16040845519) (lf 2007157)) (node (node (lf 47832447049751) (lf 116560312827956) (lf 47832447049751) (lf 47832447049751)) (lf 1116998272919437480) (lf 48934106603545) (lf 1126035162746568894)) (node (node (lf 8191210140627843104918) (lf 136353804124246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819292335) (lf 1826975) (lf 3408193))) (node (node (node (lf 9463472261) (lf 11275468816) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 110514274869385) (lf 16040911023)) (node (node (lf 7674638256168252850316) (lf 1376419) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 14027432081) (lf 16980549845)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 136903762043033) (lf 3383707)) (node (lf 10805829785) (lf 1597507) (lf 1712289) (lf 3293515))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 1925325) (lf 15839396016)) (node (node (lf 46732801122323) (lf 14362632278) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579116744491030) (lf 14698569875) (lf 2023607)) (node (node (lf 32437673631771) (lf 14228676692) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 1794203) (lf 3227941)) (node (lf 811043) (lf 46734412128261) (lf 1099008066820260004) (lf 3211615))) (node (node (node (lf 92919001325701) (lf 10940022812) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 15906480325) (lf 2023669)) (node (node (lf 117110136316053) (lf 1376323) (lf 117110136316053) (lf 117110136316053)) (lf 12953510041) (lf 103366625961301253300994070) (lf 16846119099)) (node (node (lf 10805813403) (lf 126457259802696) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 16980287693) (lf 3473717)) (node (lf 125906229436549) (lf 1630279) (lf 1108016365720617126) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 8486466154191170060422) (lf 15906676941)) (node (node (lf 87420906365063) (lf 105563719991326) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 44535523123217) (lf 8121131061)) (node (node (lf 118207768879251) (lf 12080472116) (lf 118207768879251) (lf 118207768879251)) (lf 1116998272785121432) (lf 66526426865737) (lf 3162371)) (node (node (lf 18144022470681) (lf 15772450916) (lf 18144022470681) (lf 18144022470681)) (lf 1581121) (lf 14967038159) (lf 3178821))) (node (node (node (lf 13221601413) (lf 9664225296) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 936859236700815496) (lf 16040911055)) (node (node (lf 82814444134824463330082835) (lf 12215148598) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661720085) (lf 1712273) (lf 16443416757)) (node (node (lf 10330573015638421454856) (lf 109964048269376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738221977629) (lf 136903762026697) (lf 3391763)) (node (lf 106113677893785) (lf 811075) (lf 106993846205060452603936802) (lf 3260753))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 1794243) (lf 958547)) (node (node (lf 29138736029701) (lf 15436374118) (lf 29138736029701) (lf 29138736029701)) (lf 11437512784544503480342) (lf 12544308436063486623812) (lf 2039929)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 1794261) (lf 3326247)) (node (lf 1859747) (lf 125907840344261) (lf 1099008066820014244) (lf 3342687))) (node (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 1695823) (lf 2007219)) (node (node (lf 7822230218758660702340) (lf 14362673238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711606425) (lf 103367511432038389123694614) (lf 8389500989)) (node (node (lf 18144022454295) (lf 138551887888456) (lf 18144022454295) (lf 18144022454295)) (lf 11732417495893935505438) (lf 1135026967093543068) (lf 3408183)) (node (lf 56628540203047) (lf 47833655336967) (lf 66527500755017) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879653513) (lf 57729259986953) (lf 15906480301)) (node (node (lf 113811198828687) (lf 116558836432926) (lf 113811198828687) (lf 113811198828687)) (lf 3691421747) (lf 14027448521) (lf 7852564565)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665754) (lf 14564384981) (lf 3252619)) (node (node (lf 35736342749209) (lf 15772467302) (lf 35736342749209) (lf 35736342749209)) (lf 4362575905) (lf 1827033) (lf 3375433))) (node (node (node (lf 1543577607) (lf 126453501706256) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 647245) (lf 16040960209)) (node (node (lf 14161207443) (lf 1597475) (lf 14161207443) (lf 14161207443)) (lf 11363716796102272647188) (lf 5704933395) (lf 7986798679)) (node (node (lf 10268893321) (lf 126456722931776) (lf 10268893321) (lf 10268893321)) (lf 33538661785629) (lf 16711884953) (lf 3473689)) (node (lf 10805780625) (lf 1859779) (lf 55531981545509) (lf 3473749))) (node (node (node (lf 40133315338247) (lf 125354526933016) (lf 40133315338247) (lf 40133315338247)) (lf 4228243495) (lf 7315529805) (lf 974899)) (node (node (lf 46732801187861) (lf 1925283) (lf 46732801187861) (lf 46732801187861)) (lf 12282290327) (lf 12544308434414017740820) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 1925187) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 14698586269) (lf 3309867)) (node (lf 10773132750418740527108) (lf 125907571875973) (lf 108203214782563847118798918) (lf 3391845))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 6375989319) (lf 2023603)) (node (node (lf 47830433718291) (lf 1925288) (lf 47830433718291) (lf 47830433718291)) (lf 12148088985) (lf 8191327264458147414166) (lf 1139548161054703804)) (node (node (lf 86441664369572614550798358) (lf 14227955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575607) (lf 1576312102422429726) (lf 3391803)) (node (lf 127005338443943) (lf 98531217785703672605851654) (lf 876643) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (lf 876591) (lf 99135754527523827993837576) (lf 1957999)) (node (node (lf 26939175837705) (lf 10604077086) (lf 26939175837705) (lf 26939175837705)) (lf 3691405331) (lf 14027432137) (lf 16712114405)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 12819325107) (lf 14564384969) (lf 3350935)) (node (node (lf 35736342700049) (lf 16644923512) (lf 35736342700049) (lf 35736342700049)) (lf 12953575585) (lf 14967054497) (lf 3162443))) (node (node (node (lf 4764917767) (lf 86871619387416) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 876635) (lf 15973843120)) (node (node (lf 15944596496403) (lf 13423108168) (lf 15944596496403) (lf 15944596496403)) (lf 9002857884217955877012) (lf 14698586323) (lf 16712130791)) (node (node (lf 14563942553) (lf 138551351017536) (lf 14563942553) (lf 14563942553)) (lf 95509714830349899919622172) (lf 8255168603) (lf 3490077)) (node (lf 1335331) (lf 55531042054213) (lf 107598678076773038304280612) (lf 3408215))) (node (node (node (lf 9740205138888510980100) (lf 136349643374616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819243183) (lf 14027432133) (lf 811091)) (node (node (lf 99516339626131) (lf 16912769148) (lf 99516339626131) (lf 99516339626131)) (lf 12282405033) (lf 1761367) (lf 16980599003)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 139100905906333) (lf 1745053) (lf 3309875)) (node (lf 125906229469349) (lf 7822338331541218279556) (lf 131407143297191) (lf 3408231))) (node (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 11879702673) (lf 16040730831) (lf 1859795)) (node (node (lf 47830433718279) (lf 105565196386356) (lf 47830433718279) (lf 47830433718279)) (lf 16711688361) (lf 9076798001593970114710) (lf 137455464202430)) (node (node (lf 105014032031895) (lf 125358687682646) (lf 105014032031895) (lf 105014032031895)) (lf 105015911309471) (lf 1827031) (lf 3277119)) (node (lf 127005338427527) (lf 127008023060679) (lf 1925347) (lf 3375481))))) (node (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 127008023044231) (lf 13429720636300764741676)) (node (node (lf 918828892453707908) (lf 11275583518) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 16040714383) (lf 8389599349)) (node (node (lf 47832446984199) (lf 117659824472116) (lf 47832446984199) (lf 47832446984199)) (lf 1116998272919437464) (lf 66526426882121) (lf 8389599297)) (node (node (lf 8191210140627843104910) (lf 138552827412566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12819292319) (lf 14967070935) (lf 3440961))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 119311039013061) (lf 1958095)) (node (node (lf 7674638256168252850312) (lf 12080021539) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 1712329) (lf 16980549813)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 14564368585) (lf 3457287)) (node (lf 106113677910161) (lf 565315) (lf 122060287901856) (lf 3342667))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 1695939) (lf 974965)) (node (node (lf 15944596496389) (lf 15301640227) (lf 15944596496389) (lf 15944596496389)) (lf 11437512784544503578662) (lf 8043744303020015894674) (lf 16577781975)) (node (node (lf 50029859676187) (lf 14362001475) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 14967070875) (lf 3309861)) (node (lf 1351843) (lf 55531042021381) (lf 1062975421309026468) (lf 3277151))) (node (node (node (lf 110511187370117) (lf 11275567132) (lf 110511187370117) (lf 110511187370117)) (lf 12819226767) (lf 13758931085) (lf 2056437)) (node (node (lf 99516339626117) (lf 1597608) (lf 99516339626117) (lf 99516339626117)) (lf 16711688375) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 12684861595) (lf 13422649416) (lf 12684861595) (lf 12684861595)) (lf 35738356244535) (lf 14295867549) (lf 3506485)) (node (lf 6641602578041397330052) (lf 47834058006599) (lf 9076870067985174806694) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (lf 11879653541) (lf 8486466157489704943750) (lf 15906676909)) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (lf 12953460881) (lf 44535388905489) (lf 8389566565)) (node (node (lf 87421443301511) (lf 136351522422836) (lf 87421443301511) (lf 87421443301511)) (lf 4228358203) (lf 48933972287513) (lf 3187075)) (node (node (lf 18144022470673) (lf 136354743648356) (lf 18144022470673) (lf 18144022470673)) (lf 35738356260897) (lf 122609976598687) (lf 3211591))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 972888033719779464) (lf 16040911023)) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 1728595) (lf 8121147495)) (node (node (lf 10330573015638421438472) (lf 116561118134336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723839311925) (lf 119311307448473) (lf 3277079)) (node (lf 10805813401) (lf 1614019) (lf 15504023779) (lf 3375445))) (node (node (node (lf 13355901063) (lf 109961363914776) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 1053962173398220994) (lf 958515)) (node (node (lf 46730922074117) (lf 876579) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730988573316399126) (lf 12544182333624451366932) (lf 13872496543863466164312)) (node (node (lf 120407194837147) (lf 15435874371) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 2072795) (lf 3162411)) (node (lf 1351717) (lf 112713432342661) (lf 1892455) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 10469531676) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622097) (lf 5436465223) (lf 2056439)) (node (node (lf 1237015) (lf 15302197348) (lf 1237015) (lf 1237015)) (lf 12953493673) (lf 122610110881991) (lf 14020088513050675347516)) (node (node (lf 34636831121435) (lf 117661971955796) (lf 34636831121435) (lf 34636831121435)) (lf 106115691405471) (lf 1826911) (lf 3473719)) (node (lf 56628540137479) (lf 56629748359175) (lf 66527500738633) (lf 3285391)))) (node (node (node (node (lf 872488965) (lf 3178881) (lf 872488965) (lf 872488965)) (lf 792726454291169416) (lf 57729259970569) (lf 139104127590605)) (node (node (lf 783713206245908614) (lf 117658348077086) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959857203) (lf 1712335) (lf 7852564533)) (node (node (lf 118208171532435) (lf 13087719478) (lf 118208171532435) (lf 118208171532435)) (lf 12819341499) (lf 119311441764553) (lf 3260675)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 11806208975238779502624) (lf 1827025) (lf 3408201))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 745549) (lf 16040960177)) (node (node (lf 14161240211) (lf 1335363) (lf 14161240211) (lf 14161240211)) (lf 11363716799950764670996) (lf 6107619411) (lf 7986798647)) (node (node (lf 119307280507017) (lf 12885778496) (lf 119307280507017) (lf 119307280507017)) (lf 68723570810925) (lf 9150562459341049888920) (lf 3490073)) (node (lf 12953329817) (lf 1613893) (lf 57731139018789) (lf 3490133))) (node (node (node (lf 40133852209159) (lf 126454038577176) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 7315497029) (lf 1007715)) (node (node (lf 46732801122309) (lf 16643981347) (lf 46732801122309) (lf 46732801122309)) (lf 16577388711) (lf 12544308436063486509076) (lf 8389615675)) (node (node (lf 981886983952629915) (lf 16643981379) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996946589) (lf 16980336797) (lf 3326251)) (node (lf 10773348923200854310916) (lf 125908377247941) (lf 108203214782563847118798886) (lf 3457381))) (node (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 11879702697) (lf 7449862223) (lf 2056419)) (node (node (lf 30238650343447) (lf 16644374648) (lf 30238650343447) (lf 30238650343447)) (lf 16711590057) (lf 9076798002144061571222) (lf 16846282943)) (node (node (lf 86441664369572614550765582) (lf 15772319828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691307167) (lf 14967070935) (lf 3522875)) (node (lf 127005875314855) (lf 118211393167559) (lf 1007723) (lf 3359091)))) (node (node (node (node (lf 2483200005) (lf 85771570872336) (lf 2483200005) (lf 2483200005)) (lf 483363) (lf 99135754527527676485877768) (lf 1648378493627121710)) (node (node (lf 97317584773257) (lf 136350046027806) (lf 97317584773257) (lf 97317584773257)) (lf 92484965266054652776169490) (lf 14027432137) (lf 16712114389)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 16711885015) (lf 3416479)) (node (node (lf 88521357631633) (lf 16912449643) (lf 88521357631633) (lf 88521357631633)) (lf 106115691323553) (lf 14966988961) (lf 3195211))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 12175328519692063703106) (lf 130857723101360)) (node (node (lf 29138736029715) (lf 14227767331) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 14295916691) (lf 16712130775)) (node (node (lf 7969714099905612644488) (lf 13422362691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187765) (lf 1827035) (lf 3522845)) (node (lf 303139) (lf 46734143692805) (lf 107598678058756990325784612) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 1712333) (lf 811059)) (node (node (lf 117108525670547) (lf 12080971828) (lf 117108525670547) (lf 117108525670547)) (lf 12282405017) (lf 48934106488855) (lf 16980598971)) (node (node (lf 10478020867438799962132) (lf 116561655005256) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 7084401006900703232156) (lf 2072781) (lf 3375413)) (node (lf 125905424130181) (lf 8412634141899923931268) (lf 1108016365720846534) (lf 3457383))) (node (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 14966972615) (lf 1859763)) (node (node (lf 47832447000599) (lf 12080144436) (lf 47832447000599) (lf 47832447000599)) (lf 16711688345) (lf 1777753) (lf 137455464071358)) (node (node (lf 105014032031887) (lf 126458199326806) (lf 105014032031887) (lf 105014032031887)) (lf 12819325111) (lf 14967038111) (lf 3326271)) (node (lf 127005875298439) (lf 118210990497927) (lf 2056427) (lf 3408249))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a36cc5f70db1 0xde411949a58962 0x203c3ea437986e2 0x13ac32984e4934f) (w 0x1cc439287bb09cb 0x34415944eb825a 0x13ca4d4c2950d32 0x1eea4d5c6c30b1a)) (q (w 0x20543b549ad902a 0xb244d8c731135f 0x26ce06882950252 0x1732406c80f1019) (w 0x75a2e3c5c70cd2 0x4386870f0e86 0x26d613580988b9b 0x26de33a867f0bc1))) (q (q (w 0x26e607f85050251 0x26ee33986790df5 0x139c4dec9ad0e61 0x26fe02d8509025a) (w 0x270632a866109cd 0x270e2c08579089d 0x4144e2c2950591 0x12c428084d0938f)) (q (w 0x272e36184f69393 0x13a24e6c2130579 0x1ae428089cf820a 0x19cc27d49d18962) (w 0x15ec1fb84f589ea 0x3a41e984da93a7 0x275e06482b293ab 0x2766330864d065a)))) (q (q (q (w 0x276e13082d10409 0x238a3a4c7ef0e91 0x24224eec93b0602 0x25c24efc9110c16) (w 0x268a4f0c97b0c16 0x22824f1c6a10d4e 0x238a4f2c93d0356 0x8ca4f3c2f505e2)) (q (w 0x17521b7c36f06ee 0x14b448243778b56 0x25aa4f4c90f1206 0x213a4f5c5350a66) (w 0x27ae4f5885d0a62 0x243c4f6c30111bd 0x1eec40a87ae93df 0x227c0d5893a8f77))) (q (q (w 0x27ce407878493e3 0x23da4fac2ff13b9 0x27764ee89f505f6 0x134a4fbc52b11d5) (w 0x140c27189f98f76 0x198a4fdc4b10d16 0x1b423fbc7250fee 0x1a7c36849fd8d36)) (q (w 0xbd417c88f693ff 0x280e1c482329403 0x1d8a502c6bd0da1 0x1fd43df47639002) (w 0x26bc3af4a078fbe 0x16fa505c2c71413 0x203c3d84a0d8cba 0x284630585c2941f))))) (q (q (q (q (w 0x284e47182e91225 0x284c17282fb11c1 0x285617188489427 0x285e50988471086) (w 0x27ce1cb89f30ec1 0xbf442e4a19855e 0x286e4ee88431092 0x13da3d9c8010f65)) (q (w 0xbbc42448018afe 0x27ba50ec9e71086 0x1b6c37a4a1f9402 0x16441ff84fa9443) (w 0xffc27a44fb8d86 0x27ee35889fa9447 0x1cea512c57d1445 0x1a2c26a473b9012))) (q (q (w 0x28a64d78782944f 0x193c3c38763056d 0x8ca3c3ca19072e 0xbec433427f84fe) (w 0x25dc1bc4a1990da 0x14cc4394a2b9182 0x28be14a82b4945b 0xabe15b864f055d)) (q (w 0xade350869b1221 0x237a390c7210e79 0x1cf64f388fd05f6 0x10fc3aa87cb0f49) (w 0x18a41194a318442 0x28d61ff80149467 0x28de30586290c79 0x133e267864d09ad)))) (q (q (q (w 0x135e110871d0ead 0x1ffa3abca0b145d 0x1d5a505c761101e 0x6223abc2950d66) (w 0xbd44834a3986f6 0xba447d4a3b91da 0xb7c4704a3d91be 0x21aa51eca3d05ea)) (q (w 0x1d8251fc86705d2 0x256400a4a41901e 0xba4491495991b2 0xc044924a4391e6) (w 0x1f3c3b34a4585d2 0x1ed2524c7b7148f 0x134c525c7d70fea 0xdfc1194a4d8b7e))) (q (q (w 0x27f635d89fc86ff 0x28d23dbc7cf0f6d 0x6dc4984a358762 0x294650787fe949f) (w 0x1f6a529c57f09e9 0x198426947db902a 0x1d563aa8220902b 0x29560d285850b4d)) (q (w 0x10c423183f9089d 0x119431d4a578866 0x14fc231844e94b3 0x20ea52dc5a708fe) (w 0xa043224a5d8ac6 0x28e2530c61314bf 0x1bfa51cc1ab0b0a 0x1c7c3b64a638cce)))))) (q (q (q (q (q (w 0x52532c7610592 0x2042448c8851122 0xc0447647638ec6 0x214417c890494cf) (w 0x13b439187c294d3 0xf442e44a6b8ee6 0x1b96372868294db 0x29be42382eb1085)) (q (w 0x1b42538c6610565 0x1b6c37d4a738a5a 0x29de3fd871294eb 0x8ca53cc0010ea2) (w 0x1e8253dc34706b2 0x29de21f800114ee 0x171253ec2950561 0xa541634a7f8c2e))) (q (q (w 0xd241ae82329503 0x1c6e38e871a9507 0x16ea38ec2a50171 0x1ec43ea84cd0cba) (w 0xa9c34147d58e3e 0x2a1e3e787c0950b 0x1b743414a898ee2 0x1a6406a84d09517)) (q (w 0x24cc1de892c951b 0x2a4634e86d0951f 0x138a549c2fd11c1 0xbf44764a958d72) (w 0xe8a54cc931152f 0x12c454a4a9b864e 0x11e430a844e952b 0x2a761d886430c7a)))) (q (q (q (w 0x18ea54fc4b109a1 0x1b42550c643048e 0x1c0c37e84ef0cce 0x1a7c28c86d089df) (w 0x271e35c89c69547 0x2a9631d8aa10c35 0x2a9e12d820b0401 0xb2a554c6e30465)) (q (w 0xa542728aab9512 0x1f3c3cd4aad81fe 0x1ce639187388f37 0xef42664aaf825e) (w 0x2ace06588689563 0x23d9c7b31021 0x170a389c7150e26 0x1ccc09747158d3a))) (q (q (w 0x2ad633084d09023 0x122c31d4ab7856a 0x190c230861a9573 0x5340c24abb8c7a) (w 0x2afe26086e4957b 0x2b0648183bd1211 0x2b0e48f83bd1231 0x8ca3b9c7230ee5)) (q (w 0x3445174ac583ea 0x1c8e3918768958f 0x237a3b4ca790441 0x1d441104a7985fa) (w 0x1e863d0843e8ea3 0x8ca19fc33f0465 0x21b4564c357068a 0x203c3994acb9272))))) (q (q (q (q (w 0x269c3cb47618ec2 0x1a6406882b4959b 0x1e663fa8798959f 0x3445594ad18e6a) (w 0x1c7c3d884ce9567 0x2b5630c85c495a7 0x134c56bca0f0e65 0x1c3c386800095b3)) (q (w 0x24f417e88f88e1b 0x1c7c3d884d08e1f 0x1ec64d6875e8e3f 0x3fc4dc89bd09d1) (w 0x13a256dc4b10d72 0x3fc14a8aab9556 0x17fc5544add8d72 0x2b7e56b81289553))) (q (q (w 0x70c5674ae189a2 0x7dc4714ae3837e 0x1ae41b582cc95cb 0x2ba636d86fc95cf) (w 0xb12553c1c9154d 0x222a162c2cd0caa 0xbdc47142cd81f2 0x2bb61db841a95d7)) (q (w 0x1722556c6b91559 0x19842744aef87b6 0x1c943b582ca95e3 0x1cdc52382b28e4b) (w 0x4b2523c6470ed7 0x3bc0c44ad195a2 0x1c161c0870495e7 0x2aaa572cae51225)))) (q (q (q (w 0xdac5404aab8d72 0x2bde05d84d095eb 0x1c1257cc4bb09ed 0xce443647058dc6) (w 0x2bf654484e895f7 0xcfa167c6b9059e 0x89c1b1433f8696 0x14c4204436186c2)) (q (w 0x1c0c333847f0da2 0x9841b1c4ef0dfa 0x1441d881c90402 0x1b8454e8aa889df) (w 0x241a57fc1c90bfe 0x2c0642289050a0a 0x295a581ca090565 0xe2c11889c3093a))) (q (q (w 0x1bf429885790b0a 0x2bfc37d847f0812 0x13bc0fa82fd041a 0xec42ee86bd154e) (w 0x15f437d44ef80a2 0x295e28f86d09387 0x13bc2be86fb0cce 0xd8a277c5dd0d7a)) (q (w 0xec435e84ef05a2 0x17121b1c5dd00a2 0x136a277c5c908ca 0x118431e4aff8976) (w 0x141456d4b058c86 0x13a432e85d495b7 0x2c2606589c8960f 0x51e0a281471461))))))) (q (q (q (q (q (q (w 0x2c2e260857709e5 0xdd4586c57d0dfd 0x1eec2684b0f8d96 0x2c22589c9a51623) (w 0xd441194b098d22 0x161437f43418682 0x2c5e34a84d2962b 0x178258cc65d0bb1)) (q (w 0x1eec2744b1b8b5e 0xfac28089c9163b 0x176258fc4b10d6a 0x1f0432f87cf0fc2) (w 0xb3e35a84e9059e 0x16ea3d9c7b30ddd 0x1fd43ef47c19496 0x1f8624b85a68fbf))) (q (q (w 0x169a590c57f0b4d 0x1da2591c4970af6 0x5140a180890116 0x22e0c7817502ee) (w 0x1f5a0a1ca4909a9 0xf942f141758fea 0x2c64274417783d6 0x2c664d687fc8faf)) (q (w 0x2be2592c14d0649 0xc941194b278a2a 0x294652884d09653 0x178a595c60b0de9) (w 0x39426d4b2d808a 0x190a072c6ad0976 0x1c6c0004b2f894e 0x58c03b81468e37)))) (q (q (q (w 0x178203bc18f02be 0x15f427a4b318d82 0xdfe1c2837e9667 0x175a1c2c4970c85) (w 0x15f44e54b358b56 0x2ce618d8682966f 0x2a23c4c78b0f11 0x16ac2ec4b3b895a)) (q (w 0x2cfe35a83eb167b 0x10c25a0caa90df9 0x14244b54b43894e 0x2d1e28089a4968b) (w 0x2d263438503153d 0x2d2e1a983430465 0x2c4a5a6c5af0bbd 0xfac2714b138962))) (q (q (w 0x2d462008b42969f 0x1c0c37f86291551 0xb241b286fe96a7 0x2d4a5aac65b0da6) (w 0x1b0431087051406 0x228408289269407 0x2d6633b85ca96af 0x2aa411983810dfd)) (q (w 0x1c04337870296b7 0x25b41de89908e03 0x26d624389b48e07 0x102a207c3b1081d) (w 0xed42d8440b8762 0x10261d884088b63 0xf8a263c3b3098d 0xebc1ee43e3875e))))) (q (q (q (q (w 0xf7e1d783de87bb 0x274a1f0c3af07c1 0x72410049d38a3a 0x8160e482048403) (w 0x1032101c1c90405 0x17e430d440d8762 0x79e0e381e68c37 0x276a0f4c1c703d1)) (q (w 0x1afc55149db8392 0x39628d80e49547 0x181a304c5f10c11 0x7040f846078be2) (w 0x7ce0e081f283e3 0xf2214fc1c3053d 0xea41fa43c9874e 0x7560df81d487eb))) (q (q (w 0x16b230fc5f30c3d 0x6fc0eb45ad8bea 0x28be3468a2e83af 0x13ea512c51d1449) (w 0x1a6456344fb8236 0x29fe3518a7e958f 0x29b2565c8b11595 0x1a8c56a4a6d8d52)) (q (w 0x2bbe3548aee95ab 0x27d259fc5eb167d 0x1a343ab49f58d9a 0x2b9e0828ae68eaf) (w 0x296a5aec69109a1 0x8a454e4a5b875e 0x2a763288b548453 0x22e6c1bf0b99)))) (q (q (q (w 0x1c4400047198e32 0x638b80008e23 0x2b2020c7270081 0x1d3c11040ad8e5a) (w 0x8863a982208e2f 0xc5214fc75d053d 0x1ddc18a47278eea 0x1cb63ce843e862b)) (q (w 0x10fa3a7c79f087d 0x1e9421f47538f46 0x10fe3d3843e8ebb 0x116a3bac7a908b5) (w 0x1f442d6445b8f56 0x198e3fc86628b5b 0x2b236cc80b0db1 0x203c39340ad901e))) (q (q (w 0x1dd640787748e4f 0x102331c80f0cc5 0x1fd422d40418fea 0x1cde3e7873688b7) (w 0x1cfa3a0c7cf0e81 0x1e2c18a473f8f16 0x1dde40387ea862b 0x1cb238bc8070e2d)) (q (w 0x20243f3472d900e 0x1c4640487108f17 0x1d123a7c8090e9d 0x1fbc3d647458ff6) (w 0x63f780008f3b 0x1d4a110c7ef0441 0x1f2c3c847538fde 0x1e7e3e587c88f23)))))) (q (q (q (q (q (w 0x1d7238cc7cb0e31 0x1e043bf475d8f96 0x1d363c0874c8eff 0x52223c4470029) (w 0xebc00a43b38766 0x1e0645a8014875f 0x521d2c3a50029 0xed400a43b18762)) (q (w 0x110e2218014876b 0x52226c44d0029 0x253400a47a391ce 0x1e9e4a080148f4b) (w 0x523d4c9450029 0x257400a47ab9256 0x1f264a480148f5b 0x523e5c9170029))) (q (q (w 0x213400a47cf92a2 0x1f9e48080148fa3 0x523f5c82f0029 0x4c227401590e2) (w 0x1fbe45c844e8027 0x113a004c009089d 0x23543f7400f801e 0x16c60e685b0889f)) (q (w 0xe923c0c1bd0f01 0x7341da43a5916e 0x16b60e285ac876b 0x1e923d1c8a50f45) (w 0x22f43d347a59192 0x1ea646087a88f4f 0x1eb23d5c8b10f55 0x23143e447ad91ba)))) (q (q (q (w 0x1f2e45687ca8f93 0x1f423e7c8cd0f9d 0x22a43f347d19082 0x1fae41187ea8fcf) (w 0xe5a00ac8650029 0x1fbe1b589c71452 0x22023fac06116a1 0x10ca3fcc32d065e)) (q (w 0x201e25387fb87a2 0x24007801312b1 0xf542194809933a 0x414164480b894e) (w 0x1b242f1480f86d6 0xb22417c1f71047 0x128431d484d8ee6 0x160400748718c1a))) (q (q (w 0x282c15948b58af2 0x140c283895e9173 0x1a2c344897091ab 0x240c1f5890a91cf) (w 0x245e310863c9203 0x29d437f82690715 0x123c3ba492b8db6 0x123e30183bb00f2)) (q (w 0x1dd635885031349 0x250634386891321 0x251648185ef1211 0x25264c885ef12d9) (w 0x271a3f7c32d0fdd 0xdac4a6c2951606 0x183c0fa8aa892a3 0x188448b86fd0bc2))))) (q (q (q (q (w 0x17824aec5af0d82 0x16bc514c62103ee 0x12cc53b4b518d8a 0x32c2674a77896a) (w 0x2d7e56b84ce96ab 0x20541594b61825e 0x1bfa40aca41141e 0x9e41194b638db6)) (q (w 0x3cc38942798506 0x2d9e1518b2496cb 0x2da630e856f0df5 0x2e23b4c29b0ed1) (w 0x52c15284c3022e 0x32c26840dd81ba 0x2db614e82c896d7 0x1b0c5b14b6f81e6))) (q (q (w 0xdd41bd888a96e3 0x304078812896e7 0x198432982c881e3 0x1cc450789af09a2) (w 0x2dd607b81290e66 0x2dc25bbc6610591 0x21a5bcc59106f6 0x3a41d24b7b88ce)) (q (w 0xfdc4d54b7d81c2 0x2e0605e871896ff 0x2400780130f55 0x2e161bd83a29707) (w 0xb225b2c0fb16c9 0x46c5114b8781ee 0xdb4110877c9447 0xd941d14b89861e)))) (q (q (q (w 0x275635689d49717 0x2e361d583a70999 0x2e125c7c6131441 0x1f943044b918342) (w 0x2d8a304c5f10e5a 0x17d42de472d870e 0x17ec1328a7a8fcb 0xf0c3ea4b938392)) (q (w 0xf42ec4b958c06 0x133c1e18a76807b 0x17525cbcb8d09a2 0xec01e4b9988ee) (w 0x2e6e39c8804807b 0x190a5cec6cf025a 0x16ac2dd4b9f8c42 0x2e8e31087009743))) (q (q (w 0x2e9631083fd0bbd 0x2e9e35785ab0079 0x1f9259ec6af1679 0xc41d747e58be2) (w 0x4c00787a49753 0x1cdc0944bab8012 0x2ea60e38ba8975b 0x1f525c1c9391705)) (q (w 0x16ea229c45308aa 0x29d222ac5f10bea 0xd645c745f18c4e 0x11a451043598d4e) (w 0x24424d80a4975f 0x2ece00983b09763 0x2ed65a982850745 0x181a5dbc37b0342)))))))) (q (q (q (q (q (q (q (w 0x17823f4c75d0fd2 0x7ec2f04bb98c42 0x3c3e44bbb8c4a 0x2ef64c180130012) (w 0x188427e867d0bbd 0xdfc37f4bbf87fa 0x13325e0c6db06b2 0xde45a94bc38966)) (q (w 0x1cd43cc8420978b 0x9ec1bc8b40978f 0xf0420e4b41850a 0xa3c0d383a29793) (w 0x2f2e5ba889e834f 0x1bd25e6c3fd0861 0x9a45ad4bcf8dbe 0x2f461ac8b7114ea))) (q (q (w 0x8cc53d86130de9 0x2f560078ba897a7 0x177a5ebc6770bc1 0x1f8a5ecc6fb0cee) (w 0xe245a947e38ee6 0x2f761ab8ac917b7 0x26c609689b10589 0x223a5efc36b01ee)) (q (w 0x1cdc0934be18b22 0x2f8e0658b74824f 0x2f96142827b0465 0x2f9e07783e509f9) (w 0x2ece1fb83ff1765 0xaf25f4c3cf0865 0x9941004beb8546 0x16c2132c5e30bbe)))) (q (q (q (w 0xac21545b18bfa 0xf8c2154bed8862 0x2fc607084da97df 0x2fce1ff811f09e9) (w 0x2aa411983810df9 0x2a925fac28704fa 0xe2437e4bf78c4e 0x2fd43214bf98c52)) (q (w 0x2fee35d86d097eb 0x2d725fec0f7112d 0xfa45cc4bff8196 0xeec30185ba9733) (w 0x2e344a143bb8d1e 0xa0413b82329803 0xb22601c63f0e0a 0x300a602c0f706d6))) (q (q (w 0x81410b4c038c42 0xda40f682c6980f 0x7bc1654c098d6e 0x1d4438c8b651817) (w 0x11bc2ea4b658eaa 0x1fb430f447388e6 0x303611e81d48fdb 0xb125d2c6c31749)) (q (w 0x133a607c0f706d6 0x2d92608c3c7019e 0x1a2c5894b658d6e 0x177c1b185e09827) (w 0x120420543638d76 0x11fc2788408982b 0x2cc0ad44f1809e 0x29c0128086982f))))) (q (q (q (q (w 0x124c2d34025814a 0x103a60cc583014b 0x1a7c26d4c1b88fe 0x307e3628ae8983b) (w 0x1902610c70711f1 0x19643774c238c36 0x309e3db84d4984b 0x2d0636086211681)) (q (w 0x2cb2614c3bd0839 0x183432240438086 0x30ae03083b2965b 0x1dd2616c65309a1) (w 0x17b44784c2f820a 0x1e341e44c3191d2 0x15bc37f43c98e1a 0x183c0f185c48f1b))) (q (q (w 0x2ac634a8ab09867 0x1c5261ac5af0b89 0xef45aa4c378b5e 0x182611e860896ab) (w 0x1e8261cca070ba9 0x281c2ec47a18e8a 0x30ee35d8b62940f 0x2c1a526c3bd1499)) (q (w 0x107a583c9ad0fb6 0x129c32247958f2a 0x30fe3e084d2987b 0x2d52620c56f1349) (w 0xef42674b558a1e 0x2dbc0f687689887 0x169a3b4c2c50592 0x311e28e8c45894e)))) (q (q (q (w 0x31260e081c3058d 0x20b2625c0ff09d1 0x12b420d882d80b6 0x106e1d383a90916) (w 0x1ff2416c82d0259 0xc044724c4d935e 0x314617e88e4989f 0xbdc4724c539252)) (q (w 0x4a262bc8ff18ab 0x1a445c64b5f96be 0x316e17b88fe98b3 0x2b6a62ec0c90251) (w 0x313c4254c5f8196 0xea42828c4a98c3 0xaca631c6b90756 0x3545468c659492))) (q (q (w 0x31a6314870098cf 0x31ae380826b0311 0x23fa636c2fb11c9 0x6345ba4c6f85e2) (w 0x1bfc1b2837b111e 0x32c288868b0d86 0x31ce17788e498e3 0x31d64d687fd0d9d)) (q (w 0x31de15980c910dd 0x252c34485ef0b75 0xeb41d386010c16 0x31ee0ee82bc98f3) (w 0x255a63ec4a7127d 0x27444a34c7f8e0e 0xea42998521127e 0xeac1d489ce9903)))))) (q (q (q (q (q (w 0x22dc6348bd2939f 0x177a641c6db12aa 0x1b04642c62d07f2 0x1b0431086fa990f) (w 0x322e383895a9913 0x32360d781a502a9 0x300a63fcc7f12b5 0x23944a78c790d82)) (q (w 0x223c38385ed12b6 0x5d43ff8c810d9e 0x1ebc3da8a0f135a 0x250c49f868b171a) (w 0x14ac29985950b42 0x1acc4aa88b709fe 0x171410385e09807 0x16bc3608621122e))) (q (q (w 0x252c472894f0d46 0x31e436785ef0bda 0x1ed450781750ffe 0x31e6345850d171a) (w 0x320631385810e01 0x5540ab8013063e 0x24fc2538a55191f 0x158c2af894318f2)) (q (w 0x2554383895b0ab6 0x158c2af8c8e9923 0x273c3dd8b8c991f 0x324e34586b30a06) (w 0x325600980090749 0x325e4aa845f092e 0xcb41598a49144d 0xe9c1d5829501aa)))) (q (q (q (w 0x300c6484a278d16 0x245435989291923 0x156c4a14c998a8a 0x1a1c345895b1937) (w 0x327e2bd80a4993b 0x2392650c0d50565 0x92c0f34ca38516 0x32666368c98994b)) (q (w 0x24fc653c3d109b5 0x13fc28885131286 0x250c25d89469953 0x32a6288850b1952) (w 0x6ac5c2828b0611 0x164c3804cab8d9a 0x2fb45f74cad8c4e 0x3dc5f08bbe97df))) (q (q (w 0x1bd25dfc6c701de 0x32be35186db06a6 0x2dc27e8c470815 0x55c0ad8c170366) (w 0x1bec1bd86270c42 0x305e2be86c30dfe 0xe8c07b83650591 0x32c65c881b3111e)) (q (w 0x1acc6588cab02ad 0x245447f82951096 0xc9c1a88c7682af 0x1fdc3b6875f02ae) (w 0xa1460b86d30cc6 0x1b0c2be8bc5044e 0xeb41d58955116e 0xa5464c884b0d66))))) (q (q (q (q (w 0x31cc47f868d122a 0x186465741578a8a 0x3242ae886e982f 0x1a343758c010566) (w 0x3242b4886e98ef 0xa544d482b31286 0x32be2b1886e9957 0x1b6426b8cab066a)) (q (w 0xc4c12a8c7712b6 0x1c8c50786630592 0x3fc3e187bd0ee6 0x251c2858add1896) (w 0x22cc1d583a902ae 0x1acc21d83ad12a6 0x245414a8c991096 0x55e63988ff0d1a))) (q (q (w 0x31f2189c74503ad 0x322c49443358836 0xe24641441b82ae 0x323c0a8858517a6) (w 0x1a9c4aa88b70db6 0x1b6642687c282a3 0x5423a2c5ed129d 0x57a0a8c41b0a8a)) (q (w 0x32415987670e42 0x158c4378199065a 0x23fc34682950282 0x245464c884b02a2) (w 0x50620d81571252 0x161456d8b71128d 0x5540cc80cb063e 0x158c1d4886f02b2)))) (q (q (q (w 0x212c2a2855b1286 0x55c49489151932 0x2fe20a0c1410836 0x2d7a0a8c6bb0db6) (w 0x212c07f81990196 0x13fc28f8535128e 0x1c8c3ec4157874e 0x106e4de812882bf)) (q (w 0x1f6635f851909ed 0x2b6a20dc41b09d1 0x120453a484d81a2 0x158c0ab886e95bb) (w 0x24a44fe85291286 0x147c400415798a2 0x314614a8b869003 0xaca63bc773138d))) (q (q (w 0xeac34c80d50286 0x55c48a4143874e 0x255a0abc14112ae 0x1bfa63ec141189e) (w 0x1bfa0bec12102fa 0x3182191c323063e 0x31863d789ad18c6 0x29aa641c61d0ba9)) (q (w 0xdac08289c70d72 0x16142be888f128e 0x29ae2b783ab0752 0x2cdc2be80b302f9) (w 0x318c28289f88167 0x250c06880b3128e 0x1b44333866b0d3e 0x212c48a83a70756))))))) (q (q (q (q (q (q (w 0x5044ab86bb18fa 0x2ce0ab895b0d26 0x250c63180d113f1 0x13fc28f8529128e) (w 0x1a4c05983a70756 0x55c4ad891511fe 0x5044ab8c7d1096 0x2ce0a0895718aa)) (q (w 0x56a0a0c1a90b4d 0x19e426086ff06f6 0x13c27b41578646 0x101427a417d89e6) (w 0x3c63ec11b09eb 0x2c2b1855f02aa 0x295e35f8a56991f 0x14640be4c998d36))) (q (q (w 0x26a2655c6bf0976 0x23fc4948cb1865e 0x1ee439182f705fa 0x212c27f8c5911ca) (w 0x19ac36845258a4a 0x256c29286bf02fa 0x149665589431932 0x14944728a6b18b5)) (q (w 0x1496059891518a6 0x1722535c60b0b89 0x13427c4c5387ba 0x22d42b08154809b) (w 0x2c4aa85470b0a 0x316e2a2815a98b3 0x169c2b08497001d 0x2c4aa81590346)))) (q (q (q (w 0x316c2a286bd0646 0x1af4059800b0646 0x134a62cc0b318b2 0xe9c1d5869901a2) (w 0x32ac29489429957 0x212c62587bd141e 0xea462a88ff189e 0x251c627c6b90756)) (q (w 0x24542928c5909fe 0x283c6558c5698b3 0x313a655cc630f7a 0xae42e24c4f89fe) (w 0x212c64681889967 0x26b458f8c6301de 0x24c18f80d50b06 0x564437800f0f5e))) (q (q (w 0x158c2af8c0102aa 0x250c28086990a8a 0x255462a88ff0ab6 0x300265ac94f0016) (w 0x1324280869118c2 0x3234087818898c3 0x16c0964c8d8016 0x62c0d4882c996f)) (q (w 0x312c3e187390fc2 0x160c35c83ab0752 0x3234425850901fe 0x5642c18093063e) (w 0x15642ae800f02aa 0x25542a28c611286 0x32d44ad8c4f0016 0x22d42d3482d928e))))) (q (q (q (q (w 0x15840b2800f0926 0x2c4aa854502aa 0x251c416893f189e 0x2c540bc8c4482cb) (w 0x1aec2c286d10cce 0x313c416893f02ca 0x245429289470166 0x1a4c159416598b2)) (q (w 0x1aa46534179852a 0x101620284fc8a4b 0x552416c54b02b1 0x189c3804c4f8a8a) (w 0x32c4fc8c6298b3 0x3232630c3a70756 0x564007831f0126 0x273c44785450abe))) (q (q (w 0x27ec3d7856f135a 0xeac4aa83a909a6 0x212c00586b3074e 0x21bc345850318c2) (w 0x318c06a8c6e98c7 0x1a2c2818c611096 0x15146484c6390de 0x212c63189290d66)) (q (w 0x250c345850318c2 0x255c059886f0ab6 0x318e2b1891502ca 0x31be2a3857f02a9) (w 0x46c18f80930311 0x157c0aa8159001e 0x31bc2a28c8f0b46 0x323600589550ac6)))) (q (q (q (w 0x251a647c6c317a1 0x318e0598c63191a 0x3236337867902f9 0x31fa648c2950cc5) (w 0xaca63fc16518c6 0x328c1d14ca7852a 0x56e0ad831f0632 0x2e42651c57d188d)) (q (w 0x255445b8be502ce 0x18e41d14cb5829a 0xdec38083190b4e 0x32d42a281590b0a) (w 0xc8a18cc00b0356 0x3002191c57d0d86 0x15140ad46398aba 0x2c18c8c4f0366))) (q (q (w 0xc660598c7f1252 0x56e2a3859d02b5 0x14da2a2c32318b5 0x15162a285478aba) (w 0x149c4a38c931285 0x255c44785450a3a 0x251c63089428a8b 0x313e27f851d0a4e)) (q (w 0x313c4a18c710a6d 0x316e4ab86871096 0x1b043a2c7450d9d 0x312c4d68bc50ffa) (w 0x24fc62d8515128e 0x54c2a58227189e 0x56c2a2886f02aa 0xeac4aa88b70752)))))) (q (q (q (q (q (w 0x212c4ad86870d66 0x1d120a9c4ff12ae 0xdec38087fd0c42 0x251c62589ad0b0a) (w 0x1acc1d583a90a2a 0x20b20aac4ff0d0e 0x14dc6378c5b0646 0x21bc627893f02aa)) (q (w 0x56e4ab884b0d0e 0x28e40ab804b09f9 0x14dc5f0811b0d86 0x5ac425893f02aa) (w 0x256c4ab8c6d02a6 0x283c31c41558016 0x251c62587bd02af 0x54c0ad81550a3a))) (q (q (w 0x31b4425831909fe 0x256c3438c7f1252 0x5944ab86b318c6 0xeac1d480b30016) (w 0x55c43740b3922a 0x312c3458c610f7a 0x147429389471286 0x245435983ab0752)) (q (w 0x156c4ad415389fe 0x31e44ad41558e0e 0x1acc0aa89430e0e 0x55e0a9893f122a) (w 0x253c0adc28b173d 0xcd436785ed11ca 0x26b43cc87fd02cb 0x14544a38c4b0f7e)))) (q (q (q (w 0x13fc35983ab0752 0x1ffc0b24319927e 0x30043da8a0f0f32 0x245427f86b30632) (w 0x55c4948153127e 0x300c4944153993a 0x24540a9884b18da 0xeac56c812882a7)) (q (w 0x1c1c4944157874e 0xc660078c9682cb 0xe9403083ff0861 0xa9426180b88647) (w 0x223a05cc10d01b2 0x312c4e7884b034a 0x1b3a06cc3ab0752 0x6dc0b243358d66))) (q (q (w 0x30022a2c84b02cb 0x1b3c3ff8a0f02aa 0x24a20aacc9d0d66 0x5560aa854b98e6) (w 0x317c0ab8bbf128d 0x156c43789430196 0x62c64e83a90ac6 0x326a0abcc8b122a)) (q (w 0x1c1c4a3895b1926 0x694037888f179a 0xbbc49481571096 0x17a449f894f11ca) (w 0x16940a981550bde 0x29ec5104155922a 0x182c322863b04be 0x252c3558955116e))))) (q (q (q (q (w 0x55e64585a502aa 0x19bc33a833f1651 0x183c1bc8bc50c52 0x255445b86450c86) (w 0x252c0ab89290742 0x2cc2d2859902aa 0x55e0078c9482ab 0xc621d0c60b179d)) (q (w 0x322a18cc49712aa 0x117c18c47458a9e 0x273e310863a905b 0x157c2c088b51929) (w 0x20b42d3870712b6 0x5542a589550e8a 0x414276415582a6 0x2c8c2c18947111e))) (q (q (w 0x1d162b783ab0752 0x169a0abc95502ad 0x1d1641681570e8a 0x212a56cc25d0c81) (w 0x2efe2888b2985ea 0x328c4a3850b1651 0x24fc2898b28979f 0x189c0ab4b29979e)) (q (w 0x156c2a68559154a 0x2efc0aa4bcf92aa 0x2f3c4a14bbf91ca 0x239459485a5177e) (w 0x44c27a4b2982aa 0x55c1ed83a50af6 0x15342ac80e50172 0x141c4258943128e)))) (q (q (q (w 0xeca072c5130a1a 0x149442584bf00ce 0x10ac0228b7d1952 0x1aac45b880707a2) (w 0x19c40543a5894e 0x251c05c832309eb 0x250c28885031096 0x39449f84a7074a)) (q (w 0x54c05981551652 0x2e628186ce8167 0x12fc29240e58d16 0xc8e2d785c882ab) (w 0x252c1d2c6a31655 0x36452d480b8bde 0x2d0c5e68433128e 0x17a4472894f00de))) (q (q (w 0x25541d284a71296 0x366405893f0d66 0x1a4215855f07c5 0x312c4a38bcd07fa) (w 0xeac1d480d91096 0x23942f4894f0d66 0x24fc25383a51296 0x35465740d99016)) (q (w 0x1b3c36d80d89017 0x1ebc50789ad0ffe 0xe9c1d5880b09a6 0x250c47f868d0d66) (w 0x36648a81530166 0xeac45bcc6509a5 0xc9c405894b874e 0x1a3448a829501b2))))))))) (q (q (q (q (q (q (q (q (w 0x3664a180b311fe 0x15443d789ad0e89 0x21bc0db85610c72 0x1acc06880d51096) (w 0x1bac3fb46398d1a 0x18e4269894b0f5e 0x3644ad87071252 0x1acc1d683a70756)) (q (w 0x1a3448a829502a6 0x3664a180b311fe 0x1ec415946398aba 0x31440648b028e8b) (w 0x6ac1b2884b111e 0x189c2d3870102ca 0x1c1c19c89290b02 0x1564416895b02ae))) (q (q (w 0x54c359855b0a9a 0x23fc3468915052a 0x18e443780d90166 0x11ec23e870081b3) (w 0x18e6331876c82cb 0x1bec07782c90da6 0x1c043618b3706ca 0xeb41d584bb0af6)) (q (w 0x251c28585449017 0x189c40585810b4e 0x15342ac895b02ae 0x1a3414a86b30ab6) (w 0x21bc51389288a8b 0x50a405c1af036e 0x252e437888f8672 0x253e2af856112b6)))) (q (q (q (w 0x251c2868ca3127d 0x1444425880b0a06 0x24fa2a2c5451286 0x250c0ab850d0926) (w 0x202e22f855b0a9e 0x21bc249855102ad 0x117c286888f127e 0x20b2405c80b12b6)) (q (w 0x151440589430a9a 0x2cc47f80d9052a 0x250a059c91502a6 0x245414a8559129e) (w 0x366059895718ae 0x5020a9c5511295 0x16040ab41418b0a 0x1a7c5fd41578af2))) (q (q (w 0x1a6c197895a8a8b 0x251c3918a570566 0x34426a8adb0f72 0x24a42a289430d32) (w 0xea442588e505fa 0x2cc4ab83a70756 0x245447f82950316 0xcb40a189429017)) (q (w 0x6bc494886f0a8a 0x2cc4ab880b05fe 0x315448a88ff052a 0x255c06c81570b4e) (w 0x13040be40d98166 0x256c14a81528287 0x1a7c34d88ff1286 0x255c48a86d105ee))))) (q (q (q (q (w 0x36418c88e50166 0x128405989570d76 0x32ac4a340d981b2 0x14d442589150a3e) (w 0x36427f85291286 0xac2059c0b312ae 0x1fc05440d9865e 0x2b5c095407f894a)) (q (w 0x55e24a864282a7 0x18f218cc1cf0b8d 0x189c31d44a58c56 0x20b631386429017) (w 0x13da437c40b09e5 0xba4472488f8982 0x24fe36d8b0e922b 0x19f42e48ca50b85))) (q (q (w 0x129c21949478cd6 0x36e06d81549297 0x187a0aac6a31421 0x1b2c57c494f84ae) (w 0x183c1408c3c92ab 0x17c62c085f0944f 0xb6248ac9150165 0xaf257cc6c5070e)) (q (w 0x14044bd4b2986b6 0xf8a595c96d130e 0x2df62158bed08ca 0x2fda5dfc0d11371) (w 0xb2a5e6c441092e 0x4c3d44bcf9382 0x2f864bb800f0012 0x2b245b3c38116cd)))) (q (q (q (w 0xa1c13e82331552 0x9d613a827e97ef 0x10cc2408045081d 0x1b042ef427f8856) (w 0x2a163648a849803 0x18842f2c6c10bc9 0x27fe29489fe9807 0x7c2627c03103cd)) (q (w 0x31562ea85d904ae 0xb2262bc5af105d 0x2e12323c64f0c8e 0x35c38d4c5b8356) (w 0x4c3e84c5f818a 0x216e42d8009001e 0x3186249849d001d 0x1b3a60fc37f183d))) (q (q (w 0x27041644c638d1a 0x31760c68c5c98cb 0x1d42636c6c31615 0xfc27443138626) (w 0x1ff43b989ad0596 0x228a637c107100a 0x70c06c4c7185ee 0x2a1c5a340d9837e)) (q (w 0x1ae44e381050ee2 0x31ce18088a2968f 0x1b3a06cc69301b1 0x176263cc1291736) (w 0x7140e086b507d6 0x322e38388d698ff 0x7140df83bd0b7d 0x2e6e5cd812e992b)))))) (q (q (q (q (q (w 0x228a58dc1fb1635 0xbd44514c9785ba 0x1b0c2be8b629937 0x1acc6248365193b) (w 0x3c0098780994b 0x3fc46147818012 0x70c0e08ca50596 0x15f45e84ca58d66)) (q (w 0x3dc46188830d86 0x66406581291372 0x6f4288856310c6 0x32943b8873711a2) (w 0x325c4558c9b107e 0x325e2ad88be97a3 0xbbc4514bd197a2 0x2f465e88c9b915e))) (q (q (w 0x2f465e88c7111ad 0x2b52652c0ff0595 0x1b045744ad583c6 0x11941ee4ca98c42) (w 0x1a4425886629957 0x3292657c1c50386 0x232a65ac1c30382 0x32e630e86210bb6)) (q (w 0x322a65dc6c10dfd 0x326c5e888db18e2 0x31c60cb812e97a3 0x22bc64dc2fb1145) (w 0x32f65e888a7065e 0x2f4445386930561 0x32f40e18a41037e 0x17842408408997b)))) (q (q (q (w 0x2f4406c88a6997f 0x330e17188a29983 0xad4064855d10c5 0x6fc0e18cbd107e) (w 0x22fc5e888a70d26 0x189c0ab4cbd9482 0x1a7c2968bfa82af 0x1bae37582b0998b)) (q (w 0x235c663c2eb1145 0x330c45787071993 0x330c65288aa9987 0x32f43b681c30382) (w 0x235c2958544994b 0x20fc45f88af0e0e 0x129c52a4cbd994a 0x20fc64d8cbc9987))) (q (q (w 0x7e42044c9b994a 0x190c60085e1092e 0x22bc36086211682 0x228c46385af0e0e) (w 0x22ec2f685ef1196 0x7e626e88d1037a 0x2fea652c62106c5 0xd942c286bb14c6)) (q (w 0x22bc57a8a811106 0x229c0e082ff0a6a 0x14cc6614a6397a2 0xb2c082888315eb) (w 0x138a441c1c30382 0xee43a983e70f1a 0x232c26686c10efa 0x1b4c36a8c7f06da))))) (q (q (q (q (w 0x32bc4d687db1982 0x1ffc3fe8723141e 0x22ec0fc86cf100a 0xb2c1b281051106) (w 0x298c46b85031892 0x87c10c81c30382 0x229c34988cf1166 0x7e664d84b117a2)) (q (w 0x1db452086eb195d 0x1a4c0df81c303f2 0x7e664d8bd1114e 0x22ac38382e5115d) (w 0xbb446b421983f2 0x7e60fc88ab0432 0x6fc5638a091969 0x1b4210ccbd1114e))) (q (q (w 0x331c455421f8a62 0x1d9c3db84d08dd7 0x3442828ae30ea7 0x326c25881f9107e) (w 0x7e65e888a70d26 0x2a023bec0d109a1 0xba445788ab0722 0x2f4445381c105f6)) (q (w 0x229c34c84d08f1b 0x158c431488397a2 0x236c44188b381aa 0x2f44453850303f2) (w 0x228a441c8d70962 0x2b8c158883f0f1a 0x229c34c81bf0386 0x1ee43b9872317a2)))) (q (q (q (w 0x22cc15a478d9106 0x229c34c81bf0386 0x31cc41f488397a2 0x1e34375878d0432) (w 0x7e60fc88db192e 0x2c6a10cc06f027d 0x332445546eb8d92 0x7e60fc86b90d62)) (q (w 0xb4c1b282c51155 0x15f459b86ff01de 0x230c35f81c10a3e 0x26bc335866703f2) (w 0x2f4445380d90ebe 0x230a06cc69b11b6 0x36606c81f914ae 0x228c06c82fd115d))) (q (q (w 0x1e06468878081b3 0x235c34685ef1929 0x1e365e888a701b2 0x45445586b30595) (w 0x230c0e181c101de 0x228e06c88d703f2 0x220e2ad8883117d 0x2a04459c76d1482)) (q (w 0x36446b81c10d66 0x1e02467cbd1114e 0x161c550858d08be 0x1b6c3108c1f0df6) (w 0x23440de86af1196 0x230c36580d911ae 0x1f6c65c4a0983f2 0x15f43af83e50df6))))))) (q (q (q (q (q (q (w 0x282436d88831666 0x70446788ab0d96 0x220e0fc88c3038a 0xd940fc8c9d1185) (w 0x22cc45148839106 0x7e446185211106 0x228e01883dc9107 0x36446b8511192d)) (q (w 0x184425086449167 0x175c20a88ba919f 0x232c61e86af0bb6 0x1e1c13686210c26) (w 0x22bc1968199025e 0x22ac58788b306fe 0x1bec1b2861d0eae 0x6f40e0857d16c6))) (q (q (w 0x1d7c3ed81c511a2 0x32415a87670e6e 0x220c41f856310c6 0x70c06c88d70d1a) (w 0x1b0c0df8bd1114e 0x70e36d81f91186 0x7160da84ad0b4d 0x322a0e1c1c311b5)) (q (w 0x102a0e1c1c301b2 0x31b40a186fb0c42 0x2c8c25087810dc2 0x148462385db8b4e) (w 0x70c457857d036e 0x1e1e0fc88c30d86 0x15f462386c30bb5 0x1d5a2edc1f91186)))) (q (q (q (w 0x2c3c37f88ab06ca 0x2f4445381bf0382 0x15f436180d911ae 0x1712441c1f91186) (w 0xa141d188b38492 0x1b0c4688bc50c1e 0x70c45781f91186 0x1d5c45548cb837a)) (q (w 0x19dc465836506ea 0x1e3446388830cce 0x344571876502ea 0x22ec2ed8515117e) (w 0x6fc0e0857d188e 0x70c45781f91186 0x36446b8787107e 0x2c322edcbd1114e))) (q (q (w 0x1d960fc88c30d86 0x1d5c06481b310c5 0x7041b283751156 0x229c06c88d7037e) (w 0x185432240d997a2 0x189c3c081bf8942 0x1b0c2be8bc50e02 0x2f9437081f91186)) (q (w 0x176c06c87650dc6 0x6f44688787107e 0x212a06cc1c3115e 0xeb42d641bd922a) (w 0x70e25d87d88383 0x201a06dc52f01b5 0x14cc3fa41f98a4e 0x16b62f48b3c875b))))) (q (q (q (q (w 0x28a22edc5e9174d 0x1ac407247578d82 0x1d9635f880081cb 0x13d21d0c6a30741) (w 0x1ae440744f58a66 0x1e1e0c887ee8f03 0x2f323c6c6b91895 0x1a6440a444b8896)) (q (w 0x1fbe3628bc08fb3 0x2e523eac6950fa9 0x1a5422947f58d22 0x20063588c1288a7) (w 0x31ba403c6b5160d 0x1a9c5e9480f8d72 0x20fe35c8bce902b 0x2e02400c5031001))) (q (q (w 0x2f52425c0d9018e 0x1f643ff48638026 0x1a3445c8c629107 0xf2606c83c8914f) (w 0xc9c2688a49055d 0x158c43648ab8dea 0x26bc4d6883e915f 0x171423188a2907f)) (q (w 0x12e407a84e89173 0x22ee35a83eb0a12 0x1a5c15a815f0b7d 0xad6362872c82bf) (w 0x1cb609489bd1349 0x175245fc0ff163d 0x230e2d585d587d6 0x32ea463c0ff0255)))) (q (q (q (w 0x26345d548cb8db6 0x1b6c362868291a3 0x15f429081c491af 0x24563e2857491b7) (w 0xfac27449bd8e9e 0xf242664a098d6a 0x40414e82ca9453 0x2b8e58c80e494c7)) (q (w 0x1acc48e4b078eea 0x1ae44c24b198d62 0x13f258dcb19124a 0x2c5259ec6c30afa) (w 0xec0844b8186f6 0x2c2a084c2c9058e 0x139a585c6c707fa 0xfd25cac0f90ae2))) (q (q (w 0x33c38d8ba78f26 0x3c409681290072 0xf1426940f181b2 0x1e3c3a78711019e) (w 0xb145b7803f07ea 0x26b43c680f102e2 0x15c43b98739141e 0x2c1c40287ff0ffa)) (q (w 0x3e434584b101ca 0x65409640f181b2 0x1ffa3c7c0f9078b 0x3640454bab8faa) (w 0x51e06c81468117 0x1c3203bc0d900ed 0x364000470d81b2 0x1c4606c87108003)))))) (q (q (q (q (q (w 0x1c6a53bc0d914ed 0x364389471b81b2 0x1c6606c87188e27 0x135a3aac0d90ea9) (w 0x3643a844d781b2 0x1c5e06c87168ea3 0x2e5a110c0d90441 0x3645184b9781b2)) (q (w 0x2e2606c8b889463 0x1da25b2c0d916c9 0x36462f476981b2 0x36606c83129783) (w 0xc4e48f85e91241 0x2f3642f82e9124d 0x1ca25e7cbc1087d 0x293202ec05d0e1a))) (q (q (w 0x3fc39647298b56 0x127c31d4a4d8d72 0x1c6c21f4bd18c22 0x2f561c68a1c97a7) (w 0x20f2609cc4d0d9d 0xdd41bd8847138e 0x46427b4c4986ca 0x1912625c4c30d96)) (q (w 0x143c4744c5f8c16 0x143c4bc4c6f91d6 0x32443a4c738a26 0x2b12645c0d118ff) (w 0x4544aa4ac58392 0x255628289a4822b 0xac4159801f0b99 0x93412383a2803f)))) (q (q (q (w 0xfb45e081c0848f 0x3e439641c187d6 0x8ac1af472d832a 0xcb46504c958446) (w 0x14344b74c978d32 0x2f4a46ac8d512c2 0x3fc1644c9b8772 0x2ada650c2950d72)) (q (w 0x20143ff8723141e 0x17ec253863a956f 0x228c2e24caf8bf2 0x17f42fc84450b86) (w 0x228e0228408888b 0x4aa65ac193025d 0x1ce40954cb981a2 0x32f650784cc9977))) (q (q (w 0x23d2660c65f0ba9 0x1b0437e4cc78516 0x2e9e38d8ba69993 0x1e32665c02f07b9) (w 0x170a666c2cb0cc2 0x139a627c5c5189e 0x2ddc3c64ccf8202 0x20143b980ff16ef)) (q (w 0x23d2668c7fd135a 0x17f42fd8b310416 0xab615684ce8bfb 0x8fe11d823f0b79) (w 0x17ec2ff86c31385 0x263433284449387 0x10642b783bd14ea 0x200c4d6879b09c6))))) (q (q (q (q (w 0x12c44b485fb0ffa 0x156c4bb80e512ee 0x270c4c183eb0a0e 0x18ec4b4848b0bda) (w 0x1abc38389a1195e 0x331c49c85f90bf6 0xe2a222c5fd132a 0x1bf437d858505d6)) (q (w 0x8c411685fb0bfe 0x11144ce86bb198e 0xfcc08387d6845b 0x8b611688f48463) (w 0x111636283871629 0xac2026c0510099 0x8b431e45fd839e 0x2822116c5f90bf6))) (q (q (w 0x1c643a545f9935a 0x3443ec45fb98aa 0x2b3420c45ff8a1e 0x30342dd47d78b76) (w 0xef43ec48f58b7e 0xef45e1493981a2 0x138407f8c5492d3 0x13862d586af0bb6)) (q (w 0x1c6a2edc3f30b59 0x2c4a4bbc0f501fa 0xdc666498381fe 0x1c6a01cc0ff0072) (w 0x19ac27b498d807e 0x8c60f78230932b 0x608480010e5d 0x85a084c3bd1419)))) (q (q (q (w 0x35c38941e983d2 0x26762c282b48e5f 0x1ac40ca80f918f1 0x1c6c1f984e89343) (w 0x98c101497792ee 0x2be41c381890092 0x158c4cc40498346 0xf0c266420390f6)) (q (w 0x1262c2804884c7 0x29c241808d081d 0x129c216408d885a 0x270e3608a748907) (w 0x12c4281868b09a1 0x3943ff8a0f141b 0x30365078a9e959b 0x1614657c3870e01))) (q (q (w 0x25a41fa4cc78c42 0x1e4e38d8793087e 0x32c43385631841 0x98c21f4ccd959a) (w 0x33562b08b8299a7 0xb6c4704cd78aa2 0x336e66688e319b3 0x8d45548b250465)) (q (w 0x187459a81ed0eaa 0xdec1d1870104be 0x1fdc0d982930536 0x1c645ca853d110e) (w 0x25dc1f98263087e 0x229447988e50b56 0x12c43c684750fb6 0x26b407f89550ade)))))))) (q (q (q (q (q (q (q (w 0xdec4654263845a 0x33763608bb69197 0xfb40788887114a 0x12c43c684750f26) (w 0x30413188f10ade 0x219c3458503019e 0x1ffc5078a0d0196 0x3fc4aa88e511e6)) (q (w 0x1ac407287fd135a 0xd342b188f90fea 0x336c50680cb10ce 0x238c07287ff141e) (w 0x2be2131c503199a 0x1e4e489888d0542 0x308257cc0ff19b1 0x15d2666c8e1133a))) (q (q (w 0x221a21ac435086e 0x3e457c88e3199a 0x1b041324af981fe 0xcc1f988f10b5e) (w 0x23bc47283c904cb 0xafc18543c987ca 0x333647186cd199a 0x11d448ac7111229)) (q (w 0x494666888699b3 0x104c24188e8999b 0xedc666878f00a6 0x13a41f288050e72) (w 0x1ff44d6850315f2 0x238c25886b101ca 0x1ffc507868b099a 0x104e25880e50a06)))) (q (q (q (w 0x10fc5ca8cdd110d 0xfac1f688f10e36 0x229447988e50792 0x11d42b780c1019e) (w 0x2554258850309d2 0x3943fe89ad15f2 0x98c1a682db0d62 0x2b3406588670826)) (q (w 0x33360f287a28793 0x283c34583c90999 0x39425885030ffe 0x11d447289148793) (w 0x9961f28264922b 0x8d41bc828f0745 0x64c0b888250ed2 0x229447988e50d62))) (q (q (w 0x14c2414cdb845a 0x2e9c48a8cdb025a 0xedc1dc88e904ca 0x201439c877311ca) (w 0x11d41f280c1019e 0x2554258850309d2 0x3943fe89ad15f2 0xd3416d88e10d62)) (q (w 0x104c0d9826311de 0x10dc56680cb10ce 0x12c434584cd0792 0x3943ff8a0f0a06) (w 0x22244ce891084c7 0x8843bd426591f6 0x4c3f34221867a 0xa7e38c829e867b))))) (q (q (q (q (w 0xf265db835116a5 0xcf6004800f0679 0x1ffc507877d11bd 0x12c4345826301ca) (w 0x129c21542638a06 0x96612c8b348827 0x2f4a3bdc57910b5 0x21121f3c3bf07ce)) (q (w 0x7fc2f1477d97aa 0x2be62b1886a922b 0x2cd62fb85f50fed 0x2e9e31085af1801) (w 0x22c25dbc6c505b1 0x1b145748c1f06ea 0x158c43c4bd5845a 0x33762b1887299b7))) (q (q (w 0x218266fc60b0b8d 0xfb41f34ce18ac6 0xc5c51943e78772 0x9243388b5314ea) (w 0x1a8c66f85c3038e 0x8b436d83a50c16 0x13a40818bc08493 0x12c41dc83e7087e)) (q (w 0x14cc6224103818a 0x15cc2b881029467 0x33960d2886099c7 0x339e362837516c5) (w 0x33a648982b51119 0x28ca675c56310f5 0x2124436892d035e 0x1b042d78bb899db)))) (q (q (q (w 0x1b141ba86fe99df 0x157c2f8833c99e3 0x18ea19ec22d0a9e 0x6945194cf38902) (w 0x170a67ac86110e6 0x4045b64cf78ce2 0x1b043108a748203 0x33e62d785c296db)) (q (w 0x8ca1bcc22d06f1 0x8b452d4233845a 0xdbe116836e94b7 0x2a0a55dc22d1575) (w 0x8b45644a83845a 0xcfe116833e9593 0x2a921a0c22d0681 0x8b45014aa5845a))) (q (q (w 0xdfe116837e9407 0x29ea5a5c22d1695 0x8b45ad4a7b845a 0x26116800896b7) (w 0x3a13cc22d04f1 0x8b4009400f845a 0x22d611688b48027 0x323a3f7c22d0fdd)) (q (w 0x8b440a4c8f845a 0x2f161168bc4902b 0x2f925eec22d17b9 0x8b45fa4be5845a) (w 0x2d061168b4097eb 0x307a5d9c22d1765 0x8b413a4c1f845a 0x2fde1168bf684eb)))))) (q (q (q (q (q (w 0x218a630c22d18c1 0x8b45624863845a 0x2b1614d87f6845b 0x222447e88cb1215) (w 0x232467788cc9197 0x1b5c5624cfb8392 0x6dc0d5883c958b 0x33fe00487e699fb)) (q (w 0xcea680c3690ea9 0x280c42b423f847e 0x244219dc841107a 0x4c3e548cb9196) (w 0x18844854d038012 0x341e00987ac9a0b 0x24009800f0f9d 0x153c2af8b6d1a13))) (q (q (w 0x98e131884296db 0x3041e18977087d 0x304426884cd171a 0x140c358868b0962) (w 0x248416d89349a17 0x1b043108bd89a1b 0x1f6c3fe80e49a1f 0x26f423a847706ee)) (q (w 0x12c42668b8d0786 0x2e3628186b10d16 0xf0c2dd86030e11 0x138427483a9137a) (w 0x1f1c3cf87491036 0x1ac434584b10aea 0xdda270c5ab0a06 0x5d4270847508ee)))) (q (q (q (w 0x1ebc3da89ad0fb6 0x1e4a270c6b1171a 0x3bc68682ef15ca 0x1d265b98ba28c07) (w 0x26f423a860309d1 0x152c4d684cd0786 0x3943ff87fd141e 0x1ac434584b109c2)) (q (w 0x86c0f844e18a06 0xfcc38c829f0e96 0x7c62d583770bae 0x86c12b85db053d) (w 0x25dc3f981f10c3e 0x1f6c60884d10156 0x1ffc3fe8a0f0cc6 0x140c358868b0962))) (q (q (w 0x3943fe89ad0b56 0xb7448940ab8552 0x2ac686874903e3 0x138421c843b0a7a) (w 0x2ae1318a170ade 0x1da43aa82c104b1 0x1de411f86ef0c0a 0x198c38687190536)) (q (w 0xafc05985ab07e6 0x86e40689a701fe 0xbbc436844b19a9 0x283c26880cb0b66) (w 0x140c34580e50ffe 0x11d44de85390962 0x26b4266878d0786 0x3943ff87fd141e))))) (q (q (q (q (w 0x2ac15f80b3143a 0x98c281868b0962 0x8fe17782628157 0x26b45588d0b01e1) (w 0x3943ff87fd141e 0x140c35884b11926 0x3c411f81f081e3 0x15c42b98263143a)) (q (w 0xb8c47d40ab8156 0x1ffc07241f181a2 0xa7e2688259941e 0x12c450b82c183e2) (w 0x10ee13185030d16 0x189c270c55110b5 0x2a3441d854b8ac2 0xcd438087ff141e))) (q (q (w 0x12c441e884506f6 0x175e2b785030d16 0x14f4380821b1a09 0x244444489bd06f6) (w 0x32c06083c308ea 0x1344266878d01a2 0x283c4d687db1822 0x20143ff87fd0ee6)) (q (w 0xafc05985d701ca 0x1ac434584b10876 0x86e055856f0a06 0x21240688a5118c5) (w 0x134221dc68b11fa 0x1ffc50787f5179e 0x285c14a8335101e 0x1a2c0de885f108a)))) (q (q (q (w 0xb022ebc4b10a06 0x15cc2b885d701e2 0x98c055843b0436 0x140c358868b0962) (w 0x3c614a880e8157 0x2ac410dca3311d1 0xbec07287ff141e 0x33f42b785030962)) (q (w 0x2e2160c0ab024a 0x12c45588a0f0ffe 0x33b428186b10d16 0x15bc4f388fd01aa) (w 0x12c4160829f024a 0x2e605585030d16 0x2382160c0f11781 0x10fc5e082e501e2))) (q (q (w 0x1ffc50787f509a2 0x12c447c88df01ca 0x4940de85030d16 0x175e3dd8a0885cb) (w 0x2ac4f382fb05c9 0xb9605c85710ae6 0x10fa2edc06f1295 0x3c43ff8bc10fea)) (q (w 0x140c2588a1701ca 0x23f414f8125037a 0x15c4172893d13ce 0x12c405580b90ae6) (w 0x2cba055c5030d16 0x18a41a040b98c52 0xdec14587011722 0x18f4307837885cb))))))) (q (q (q (q (q (q (w 0x21042a5828b0e02 0x215442280d51076 0x2ac11f82630ade 0x180e0078cfe8a97) (w 0x240c0ab86058026 0x1544444857107ce 0x15bc14582e50ac2 0x13343c688a911fe)) (q (w 0x1ffc3fe8a0f135a 0x7c406080d101ca 0x98c345854b1566 0x7c62588503047e) (w 0x8fe0ed860f0b89 0x1a2c25881f1053d 0x18dc2e141f18a06 0x19c43148341170a))) (q (q (w 0xdec1e487010cca 0x221c671821a85cb 0x4940de856f05ca 0x219c0d683b7114a) (w 0x13344f388df01aa 0x1ff450789ad09a2 0x12c447780e50ffe 0x2ac28186b10d16)) (q (w 0x183c2e341ad83e2 0x2012172c1db0437 0xbec0d6454b98ee 0xc9c37741ad83e2) (w 0x19fc3008a9d057a 0x7742e485c70ce2 0x203426683b70d56 0x20143ff8773141e)))) (q (q (q (w 0xb7448980ff01ca 0x24f42b7868b0176 0x140c21d88e31092 0x6b449984b10d62) (w 0x1a2c258829f0156 0x2e644de41f18a06 0x1bba21dc6570a7a 0x1d26158801f047a)) (q (w 0x5341c086750649 0x94c1198aa916b6 0xc9c19483370ea2 0x280c49a843b0e92) (w 0x1c4c67183b9111a 0xa54078886d19da 0x1cf450b80d5018a 0x13341db802105ca))) (q (q (w 0x283c40689ad0fb6 0x20143ff87fd0e46 0x140c358868b0962 0x22c447189290ade) (w 0x7c40928933127a 0xa7c07281ad0156 0x2ae281868b0962 0x3c65e08a0f19a5)) (q (w 0x1df20d6c5631565 0x6b20f8ca5d01aa 0x12c414f81f105de 0x98c05585030d16) (w 0x2400987a2835b 0x219a129cc6103e3 0x237c06a843b8ac6 0x1ffc50784d105e2))))) (q (q (q (q (w 0x140c34584b101ca 0x6b60d680ab05f6 0x158c43680cb053d 0x140c34584b11092) (w 0x2d6a14fc0ab035a 0xe2463442f197f2 0x1de61c482328e93 0x1e4e33a82a31255)) (q (w 0x283c26880d5115d 0xa7c39e80e50ffe 0x1a2c25880ab035a 0x34442340ab8a06) (w 0xb0214fc8fb035b 0x3152160c5030962 0xb74131479f807a 0x188455242df85be))) (q (q (w 0x4044c684e88f77 0x10fc1b5810515ce 0x3c6834101937a 0x1a4241480f8012) (w 0x5fc29b871d0f5a 0x26ec2d380930302 0x189c24b84890e02 0x22840d18561101e)) (q (w 0x11d408085390ae2 0x32c3c6888107ca 0x12c426e84c910be 0x15bc28186b10d9a) (w 0xbc445040938176 0x19c433b81cd0f1e 0xb9424185c900a6 0x26444b681dd0d56)))) (q (q (q (w 0x1e341e183b907ca 0x8417a885f0126 0x26b426884cd076e 0x1ff43b98739141e) (w 0x249c07288050ffe 0x1a2c258870711f2 0x2cc055856f0a06 0x5fe29982188127)) (q (w 0x4042368551101d 0x86628186b10962 0xe241c088dd0465 0x14e440786270e02) (w 0x28cc38182e50432 0x6bc45084350ac2 0x217c44087cd0f02 0x34406a82c1052a))) (q (q (w 0x1c1c47c89271222 0x134426683b70042 0x1ff43b98a0f135a 0x24c36788050ffe) (w 0x1ac434584b10166 0x24e055856f0a06 0x2aa10cc33310cd 0x1bc5a142c18e0e)) (q (w 0xb7c04944358a66 0x13440688bcc8e3b 0x1b3c48887ff141e 0xafc16088f90e3a) (w 0x1ac434584b10126 0x157c42d40938a06 0xb063608a750c5a 0x190c38ec62914f5)))))) (q (q (q (q (q (w 0xcea40dc215139a 0x11d423b857306ee 0x1a9c40d44778ade 0x13a416185ac9037) (w 0x198c40d848307ca 0xcec17885ab0cea 0x4042b8853d107a 0x213c1ac84a708ee)) (q (w 0x2ec01083b70786 0x1f6c26884cd1562 0x1ff43b98a0f135a 0x1b6c07288050ffe) (w 0x1a2c25888471082 0x2ac2b785030d62 0xb0e05982630126 0x1b4096819d103d))) (q (q (w 0x21cc253842d00a6 0x1e3407f83e50ac6 0x201439c826315f2 0x32c55887fd135a) (w 0x283c26683b709a2 0x1a2c25880e50ffe 0x24c05582c30a06 0x13341db8cde8587)) (q (w 0x77407287ff141e 0x140c34584b110aa 0x11de16182630126 0x24c2b7824919b5) (w 0x13341db84d10196 0x12c407287ff141e 0xb0c23b85030d16 0x306412942c385be)))) (q (q (q (w 0x94e29981a514aa 0x4062b985710201 0x153c2af8253110e 0x20143fe8773135a) (w 0x12c447088e901ca 0x24c05585030d62 0xbd41618125037a 0xb0c1de83c3078e)) (q (w 0x120e29985da88ef 0x133229ec5ab0b7d 0x1a2c258847704b2 0xe2463544778a06) (w 0xbd412488ee8b7f 0x1ffc50784cd076e 0x1a2c258847701ca 0xb0c049856f0a06))) (q (q (w 0x354422424985be 0x2152161cab31076 0xb0a23bc90901a2 0x134404985db8ac6) (w 0x92407287ff141e 0x207e25885030d16 0x134447d80d515f1 0x92407287ff141e)) (q (w 0x24c25885030d16 0x27362b18092931b 0x153c085810f19fd 0x69460c817f0abe) (w 0x14cc1e181011112 0x12c446f8ac11212 0x21e45588cf48203 0x40414a80d50f02))))) (q (q (q (q (w 0x24c2b786b1139a 0x26b440287730166 0x133401080bb0ffa 0x3943ff8a0f09a2) (w 0x140c34580ab0492 0x2ae4c6881f0962 0x1b9c19e89df19ed 0x1c02080c6a30b66)) (q (w 0x404049410b8c3a 0x1ffc50784cd076e 0x140c345824901ca 0x3392080c0ab0962) (w 0xc9c2fe410f835e 0x40414a83a519be 0x24c36d898d0156 0x13341db88050e46))) (q (q (w 0x1a2c07287ff141e 0x1342055c4b10a06 0x3943ff8a0f0bb6 0x406281868b0962) (w 0x28fa1e1c6c50679 0x17f606a82bf035e 0x33846718a3319b9 0x134426680d50bfa)) (q (w 0x1ffc3fe8a0f135a 0x12c415a83c301ca 0x6f428186b10d16 0x9240558101024a) (w 0x244a049c56f0126 0x2b8c3c640ab85de 0x2122080c5030962 0xbd447c42498e0e)))) (q (q (w 0x17f6383873c8787 0xc8a40fc7071225 0x22324c6c6ab03ba 0x1c1c3d549cd8e0e) (w 0x9dc140823293bf 0x317252ec21713cf 0x6cc4464ae381f2 0x28544234ae58346)) (w 0x3e40c68c78942b 0xb858d62 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776133339973017135667135255494038388785156),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,51177630844841242047513453179290402822),(18,515044718053547161499015979150),(28,6937351642939786918192336760545287),(30,108203214755541699262603271),(32,128450951049373550557331463),(33,1108012517093875847),(36,69519986937905258561773718),(38,9076770979996205637767),(46,21763099804354644795244548),(59,386578382675346380550001040468561434411025),(63,7563957791726800871560),(69,389300641935207681905832873525591345864708),(70,38219645829515324900525405569062936712),(73,4464589504579193462869),(82,999917878425231520),(85,819754649325666358),(86,126033542186047456325828627),(89,1491011),(92,13490323631),(108,32040223829836485148057604),(109,1031441426146336915),(110,968373436358566035),(114,1693419987324821589),(120,38091680010454678985385205563958033159607415906310),(128,36573843357969765645082649),(129,255925562459827751795647079214808910571453469908262933),(132,881448370657337257603008897060),(133,14899724399),(135,88520953937948),(138,8191327264458348617881),(147,15827450544176243048456),(160,118761215746193),(161,9076798003793396162695),(163,2150128559605231334346751075393563),(168,139104932454559),(169,12581075788782494711816),(170,139103590695108),(171,13893181616),(173,127007553233065),(175,257522057164172478927826354196),(178,14027448510),(186,3481957),(187,1108012517093335079),(188,11363757332347545362452),(190,9076798002144061571207),(191,7416352313939464470676),(211,869299194304913553),(214,6715299436706505596949),(222,548888),(223,13758759085),(224,2028486098790218399601680219283477),(225,1121518367436087446),(226,122060287451281),(234,1315079681447600132),(235,1315106069726666756),(243,810742502202318980),(244,564555066070044689668406050948),(248,981897982156013702),(249,1324114368627269638),(252,125908377215112),(256,819750800968704134),(257,126452159528988),(258,1035927981531652230),(268,756690507694350397),(269,125907236135076),(271,136905708437705),(272,307041168638452088749129302044),(276,1071976571437711533),(278,1040433780048076967),(280,7261949424761318277199185171636231),(281,102266259734690),(287,1099004218327802025),(291,1067459227310989472),(292,864774699728445464),(297,8043699260973542269081),(300,1535794000366854229),(305,6198790622437203173461),(306,810716106271916062),(314,869296994543542434),(316,869296994543485073),(319,72241804197143180798927044),(335,6715425574331791884309),(342,102761941677043808547020837),(343,1387141674136010772),(346,139103120580767),(347,136905640345652),(352,9335092954871377362968),(353,810733705034899477),(354,1396149973036613654),(358,6715326459403781218327),(359,17282053251296826546188019068156821526),(367,6752323549037683466325),(370,125907236135081),(376,9224480044420443685023),(393,8486529194685113376822),(394,130870721258093759498174490),(396,129757741613093),(401,1099005318040944804),(410,13872496542763149099063),(413,8191129071432677703704),(414,139104731168820),(415,869298644079460514),(416,869298643609600157),(428,16980025517),(432,1135012671898681500),(433,136905171460322),(439,869299742987010207),(443,108203214782563847118823494),(444,106115691282594),(447,105015642783906),(450,15973605552),(464,139103590383803),(466,139105000005820),(470,127007083143303),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,107599010100150317097787465),(481,138550613057660),(482,84628054292732034997731336),(484,74357129129967613845430429),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(499,2150158273491421285300415744196626),(506,12027736546106405347334),(514,74357129229057803783684231),(516,963883583378350214),(517,1035941177416278150),(518,1035945575462789254),(519,1035945575865442438),(521,118760746303684),(525,2393542236974973494869998593818644),(538,110514207531161),(541,16979918876),(543,15053020595190753755202),(545,923326993851793540),(546,16778715295),(547,932334193106534532),(549,16913301711),(550,986377388634980484),(551,119860593524899),(553,126034354072504369630814285),(554,13134604256868827963460),(557,15680218895398507937804),(569,108203214755541699263078479),(571,8412526029114077519893),(577,110514073313433),(583,126035128835749417312296977),(594,129756265054383),(611,981902380739747986),(615,1531272257522401300),(619,1842030525603495980),(624,927853683961692184),(626,12617996333166656798742),(629,232759326963731751916120752136),(631,1099004218328064164),(632,122608969900183),(634,125907571515525),(637,972895730502197383),(658,8449581680390569533588),(670,107598678058758090038738980),(674,16711876821),(675,9150562459340244230296),(677,13909236878833135034399),(726,13208413748962578186278),(728,15436906723),(735,999895335282401430),(739,129757741613220),(742,30225580658762184805892100),(746,886400735498763035597200875593),(747,103064726547790922779271190),(749,1139509671972478997),(754,130857387475110),(760,16980558031),(764,124825391300854247923982358),(765,487303957653347351237809703419572113162244),(766,84121029124148),(767,126033652970117782307250201),(769,8043708269822869651508),(770,981897982156111924),(771,1639370194458083372),(772,37480722203628425615786021),(781,1135037413527748780),(783,201218077605934),(796,93998484012079937745469490),(803,1396180210076278806),(817,126035018231867610875183154),(876,12654997893409333985302),(882,74357940935341590908985522),(885,1071983720276615343),(896,15973728446),(897,9298185943824139460677),(898,1108016365116547231),(902,1751936540138848260),(903,138555176222784),(904,1769950938648330244),(905,1787965337157812228),(906,1121526064957112516),(907,1751958533056086060),(908,1823994134176776196),(909,1842008532686258180),(910,1139542110049312930),(911,15385107023414757572628),(912,3514653),(913,3547445),(914,15237542059880044871702),(915,126035017979635242799349786),(916,19275915564526236647572706930163220500),(918,2393557092557860909349828527595540),(919,119989023840511190087385094),(923,3514649),(924,3547417),(925,3219739),(926,10268180532),(927,3547421),(928,3514655),(930,12654988885110433398804),(932,14899601567),(934,3350823),(935,14499618272979467206722),(936,1783483730447679532),(937,11400610303493494423572),(938,1819512527466643500),(939,127008761110697),(942,14942340130748496445506),(944,2531609),(945,3121461),(946,1121514518809403542),(948,3456776136663793465658928048318557219538911236),(949,10367592619970448998420),(953,3547447),(954,12618117933655130808342),(955,3187055),(956,860289794953199775),(957,1004415980292735000),(958,106113073053720),(959,3350847),(960,11437373174605322534943),(963,26296534901074886576562205),(964,3547457),(965,3219821),(966,103366404595866019574505497),(967,84628054391829918900232200),(968,3318087),(969,76472749309785218502516894),(970,124523196739434889154707464),(972,3481929),(973,3514697),(974,3285329),(975,7261830582517546880698291272990743),(976,10810269458237556883522),(977,92368775725188),(978,1026900988382969956),(979,900800198816596040),(980,954843394345042004),(981,864771401797632064),(982,1134987379439861884),(984,2810165),(985,12581242475301330321468),(987,3514709),(989,1135034114992898252),(992,103065206253218178899132484),(996,963850593599782998),(997,819735405523927094),(999,1035908187637710950),(1000,684627416702812184),(1002,126034501659974905216278596),(1003,19275996696640531701773554442528407620),(1004,126033763704625420093005844),(1005,3383655),(1007,3481959),(1008,122060287893664),(1009,2941239),(1010,13134604256868827963428),(1011,810728206269186100),(1012,269902968788186869195566759980),(1013,657604719426961424),(1014,215511728767022),(1015,1139532763797823650),(1018,126035128849273411341033549),(1019,124826092412252981700476978),(1020,1134992872366907445),(1021,8449581680390435315848),(1024,4464535452037144559636),(1027,1022571721747150195846537592854),(1028,1117012568181407864),(1029,15839396047),(1030,3416445),(1031,1135026966690889852),(1032,15348087403687419478024),(1034,9335178503470605254818),(1037,626460530699545468152176607369),(1039,864791192402862134),(1041,1040455772025577638),(1046,13960339632),(1047,1040455772025577641),(1055,124825059259460919339827222),(1061,14942159953224739758086),(1062,26297272838392929216364569),(1069,981897982155882520),(1073,981897982156251301),(1079,4990042282019735149658621567631494),(1080,15973785805),(1089,113944505508479128345944084),(1095,9076798003793396162710),(1096,711649014467035166),(1105,963883583378350217),(1107,299617156656059775173943246868),(1109,344407298648350289697609408256735699042324),(1111,139101106339868),(1113,9003074083391570157741),(1114,14966947975),(1115,2352977417163207235222985291218964),(1116,73753182891143744275939525),(1117,12618036865012607426579),(1119,287233222164179615407499583508),(1121,886400735498763035597402202185),(1123,84628054391824420939399176),(1125,67102024374980887817125918),(1127,16980222128),(1128,1026940575633997924),(1130,963886881912594521),(1131,9335151503865019818162),(1133,14429659281),(1139,125358553636981),(1146,7221260810945623479514783197593604),(1152,8486403092793753395252),(1162,9076838540037124972679),(1163,15839584432),(1173,76473634888614243275817118),(1180,1032472521387962221729939890201),(1183,139102650900663),(1184,138553766912117),(1186,8412616116501197168692),(1187,8449559153044570308740),(1188,9298185943824139755625),(1189,118760746287240),(1190,287228385538451353318900097044),(1191,201218077605927),(1192,287228385649131817761157406740),(1194,103367511432038389324652566),(1196,1116972980930379896),(1198,8523427190833897873570),(1204,102762974766782176515760201),(1211,556758779173054506858215528194726961496068),(1217,2393611563733015098010211251855380),(1222,1040457421158785193),(1226,9076901588234093125782),(1230,16980041887),(1232,2454458795566284658307629215588372),(1234,103367511432038939215175702),(1235,3416421),(1236,11363577188362450542617),(1237,972895731106570438),(1238,3383639),(1239,3383607),(1240,217896187293743957622208512008),(1241,2393542236369772647757286555721750),(1242,131401304367238),(1243,130857387319462),(1244,84628017489329074735357972),(1245,15973728467),(1246,32040039506528530462162974),(1247,2393557092255444932944096265420817),(1248,12617996333166656643094),(1249,139104194715870),(1250,11437512784544503603222),(1251,11437373172956055117855),(1252,12544308435513730736148),(1253,999917878962176150),(1254,864777998263328798),(1255,15839584464),(1256,103366367693365725098336287),(1257,118211393167510),(1258,7969952822025367494789),(1259,93091568025196665124397081),(1260,11363568183911840456729),(1261,126456656355462),(1262,10268639296),(1263,7084207323526202368121),(1264,1067469668241670228),(1265,134702322122872),(1266,1134995625105424414),(1267,102266461036706),(1268,8006697641899207491636),(1269,119305065267224),(1270,136901278507060),(1271,98966315139124),(1272,1116981226327506974),(1273,11400380605617169367072),(1274,16711360576),(1275,119308287156308),(1276,103669669072943054303297556),(1277,36573474423088291454156820),(1278,16980582616),(1279,16712122581),(1280,12147957880),(1281,1040453571257319583),(1282,136905574113496),(1283,103669742931986839857840166),(1284,103366958002694580072947734),(1285,3088693),(1286,1531290399598616596),(1287,3416405),(1288,1139544861513105604),(1289,10268180534),(1290,761191904204734488),(1291,4295409688),(1292,85772175147036),(1293,8053587992),(1294,12147228696),(1295,10268639284),(1296,139104597409980),(1297,8191327264457543114887),(1298,118210990096519),(1299,125907571679401),(1300,3791284591385592259339281332509106701131104260),(1301,954869236693827668),(1302,977366891314610204),(1303,11363739315200122454036),(1304,262470492037476332793191841836),(1305,122059280875673),(1306,7933005284632488460420),(1307,139103590285487),(1308,106113543618702),(1309,117658012532788),(1310,10268098612),(1311,85772175065116),(1312,3416373),(1313,10268532790),(1314,92919001186358),(1315,10367606130769331109908),(1316,2793781),(1317,2924885),(1318,232759326963799318555384815636),(1319,963858841211682880),(1320,13909367497517993443348),(1321,972895730300870806),(1322,118761215746201),(1323,16712106199),(1324,130855844028613),(1325,972891882077593760),(1326,6862949995027451101320),(1327,129756332138665),(1328,139102180974761),(1329,11437512798288398827539),(1330,11400619296397084475414),(1331,136903560208470),(1332,1121512861085368344),(1333,1139544861513105572),(1334,1031448573777617060),(1335,136899398647832),(1336,11363716812595618291732),(1337,1121531563521777865),(1338,139104731644126),(1339,262468981064678267941168398340),(1340,136902151143476),(1341,1139514621721690274),(1342,11363716799950899028004),(1343,1139536614974398628),(1344,11437512784544503603238),(1345,1139514621251829917),(1346,75566866777478066511241399),(1347,3514711),(1348,2810167),(1349,76473634987712128990462130),(1350,12544182333624451244061),(1351,8412616123095850721344),(1352,136905708314840),(1353,136902151159862),(1354,103366625961301253502320695),(1355,136903560536150),(1356,136903559659584),(1357,869299193499615293),(1358,11438089333262300667926),(1359,12544308436063620866068),(1360,15973613741),(1361,16711868629),(1362,1135037963283595468),(1363,100067437764742),(1364,138000387637410),(1365,217903744076384856869003640854),(1366,232759326963731764562383650841),(1367,15975276702193544232968),(1368,12544240882069076066377),(1369,810733700538114069),(1370,12544308436063486369812),(1371,113945538539667400341880852),(1372,15973843025),(1373,1135037963283333292),(1374,67102393593621030745907350),(1375,74357940935341591244529842),(1376,8412616116498780954676),(1377,8412616117598292582454),(1378,1022576255735541137062188507191),(1379,11363577185613537116185),(1380,851279847053607069),(1381,7084401004151520624668),(1382,544992735355641876),(1383,11363577184513824161817),(1384,12138353934861957513224),(1385,1878049428829929492),(1386,1139536614974202029),(1387,2793753),(1388,1071986467646464175),(1389,26297272838392927807021076),(1390,1139545960554815687),(1391,12581075792630986752020),(1392,287228688618555550912372457492),(1393,84628054391823321830498329),(1394,88521222651934),(1395,11437373174605322436639),(1396,139104731644094),(1397,136902084042816),(1398,99139185621925386462478344),(1399,1031448573777313925),(1400,103367511405016790554009622),(1401,8191210140627843006487),(1402,13490184345),(1403,12544457070244553990226),(1404,139100435169308),(1405,7084252354570109820981),(1406,93998336303003415255498774),(1407,9002984003701568995476),(1408,7896161325634938413108),(1409,11474397264393022095380),(1410,15973589168),(1411,4464580491881843695638),(1412,102763306745121808962527257),(1413,1040451924943102153),(1414,137455464014014),(1415,137453383458999),(1416,12654988900505743933460),(1417,292188911588502819581324345364),(1418,137455463809183),(1419,102762421305909871135719444),(1420,117659958976631),(1421,136353804632183),(1422,103065279950113134065795094),(1423,35062649189963331958652948),(1424,972895730971967647),(1425,118761685901472),(1426,75564874335441879278280861),(1427,1108007568553975958),(1428,76473560916982665657426068),(1429,9298122900031526633561),(1430,125908041703600),(1431,15973556400),(1432,130857387704486),(1433,118761685827734),(1434,15237542093418975084594),(1435,118761685926038),(1436,74357940935336641697374386),(1437,792721505079361672),(1438,118211594469526),(1439,13208332683068834390054),(1440,127006546469026),(1441,118760746303624),(1442,9150485846462082768921),(1443,232759024658503399257558917151),(1444,12544348986602209058836),(1445,1139516821281816738),(1446,1108016365720871110),(1447,846786653983331405525146026057),(1448,127008962437289),(1449,1108007566875918498),(1450,12544240880419002884121),(1451,9297978755151536250903),(1452,9261364533069014925476),(1453,9076797979051431313567),(1454,12544348968460132958228),(1455,26599504284276740992450580),(1456,26599504284276740992434184),(1457,139104731513022),(1458,3456759802610970293228846808983953707041439748),(1459,9224218816401206665373),(1460,137455463161951),(1461,102762974708232082421948441),(1462,139103120769126),(1463,11437512784544503373843),(1464,139103120842942),(1465,106115690315806),(1466,2352977417162469306897847113949204),(1467,56830784658962734433899197080849817622),(1468,139102650900639),(1469,887303695062114436),(1470,71637267500358471861739718),(1471,972895731106570441),(1472,137455463833759),(1473,981897982156210240),(1474,2454458795566284658288937383698452),(1475,93696104730988573316341785),(1476,32038895686789422668677150),(1477,869298093987987519),(1479,139104597016749),(1481,1139542110049312935),(1482,846786653540582525608260788249),(1483,56494542842846765144636671431842775044),(1484,886400735277397600364078424137),(1485,13909241365938074451976),(1486,2454463750953809558968432324689928),(1487,15503851696),(1488,107598678076773038438522948),(1489,15503966398),(1490,127008761372873),(1491,15504023750),(1492,108312969494662),(1493,113945243463828613469216836),(1494,15827702749603867836436),(1495,139104597156028),(1496,7637744768021773295756),(1497,65894390187793823386845316),(1498,74357129129967615590285472),(1499,855784546461073558),(1500,135255434215590),(1501,1108012517094252719),(1502,981902380337037398),(1503,84628017489329076144701465),(1505,12544308437712955416644),(1506,1108007567077245090),(1507,84930876147055783683063816),(1508,812120101569158100485777981445),(1509,337586362672664088970976377126989435445268),(1511,2150158272886700134584118252052486),(1512,139104194502857),(1513,262470492037476332790507159556),(1514,1139541559890772032),(1515,1130538762374013094),(1516,1108016365720813766),(1517,9076797979601187127455),(1518,74357129111948267533623453),(1519,217897093988108668594492219400),(1520,981901280825409620),(1521,2352977417162469306897847113981977),(1522,106115355779234),(1523,9076798001593969074199),(1524,7969930301278451204229),(1525,9002857887516692086932),(1526,972891882211819653),(1527,68916741666351189388239046),(1528,73752444949314404689027219),(1529,8191327264457543311495),(1530,9076870055336495800465),(1531,6678518580888015708305),(1532,137455463686303),(1533,16712106200),(1534,7895918079571503816727),(1535,102763306749625409193877529),(1536,130857387704518),(1537,15503769766),(1538,93696104744499372198453273),(1539,569507430690105025281710424198),(1540,11437445232199360462895),(1541,93696104915636158038458375),(1542,15385107023414891814932),(1543,11437274089914821238809),(1544,12544240882069075599365),(1545,11474419814281224454232),(1546,1076486768202145926),(1547,139103590424749),(1548,972891332455694495),(1549,1035950524204638342),(1550,9187451443338951557268),(1551,1139541559890772130),(1552,138549740380225),(1553,76171108312835801694470316),(1554,14020088509751603388476),(1555,15827828879534317928468),(1556,812120101569158107083049582600),(1557,63778253305456582278062212),(1558,12544321962255732875284),(1559,103367622112502831582208031),(1560,1035937876733272169),(1561,1099004218327867565),(1562,1099008066954502308),(1563,1121526065091354820),(1564,103669742959008987713650758),(1565,139104932839614),(1566,15839338672),(1567,19275996696640531701773557191911440404),(1568,103371385356380809277906966),(1569,12544240882069075992596),(1570,122060287844512),(1571,122060220735648),(1572,93698872323617310477033496),(1573,999917878961954963),(1574,3088695),(1575,73753182891143742128226472),(1576,93696104730988573517668377),(1577,604183958513321708272353575044),(1579,1040457421293019305),(1580,14899863742),(1581,106115489988767),(1583,139103590547632),(1585,13872496543862660726837),(1586,6937351642940008283642415571984406),(1587,287228688618555566307414523933),(1590,120411020517574),(1591,954873083440341017),(1592,84628054130599149541924872),(1593,1117009261793714201),(1594,12655011434998635757656),(1595,15975272215088604815391),(1596,2454463750953809558968432324689940),(1597,73752924452054386326446228),(1598,8191327264457945768071),(1599,7822122094977765023765),(1600,1695934),(1601,108207678930658481849253958),(1602,1108012517094449353),(1603,127008761307337),(1604,16779108574),(1605,954848886466486293),(1606,1130525566757953671),(1607,9335052418623957385375),(1608,1032478869355459468289500438581),(1610,864795044384989340),(1611,11363577191111095369757),(1612,16980582615),(1613,17614096571487847391846150224063021060),(1614,16980304062),(1615,972895730905194656),(1616,11437373172956055117849),(1617,14430052512),(1618,16711999714),(1619,11363716799950899027988),(1620,16980435134),(1621,1067469673342738564),(1622,13893091487),(1623,130856783372447),(1624,93091900179186579986096153),(1625,9003074083391570157749),(1626,84628054139606348796665864),(1627,84628054328761381772509201),(1628,84628054382816122173046792),(1629,15975276698345052209160),(1630,15385107023414757572676),(1631,609136323133382041686701817990),(1632,886400735498763035596462563379),(1633,118760745984153),(1634,16711852233),(1635,15503646879),(1636,137454927274174),(1637,954875284611965077),(1638,8449424029661579591814),(1639,846786653651262990050518294547),(1640,933442456179874167462123986969),(1643,113262583849024),(1644,235235810914898493923309699076),(1645,139103522553884),(1646,139101643276316),(1647,139103590449316),(1651,139103120662711),(1652,9335052405971721043998),(1653,139103656787996),(1654,8191219099442209849368),(1655,15504023718),(1656,137453853221047),(1657,129756332417223),(1660,1099008066954502340),(1661,10939580516),(1662,106113676853272),(1664,122105418783589787358388268),(1665,8043708269823003770934),(1668,1035947774888738918),(1671,15503966406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e360db81af10d9 0x8ca5c8c2fb1259 0x21221bec38306fa 0xb7c05543838efa) (w 0x1df617188fc8157 0x2ae13180ab11f6 0x1bea5e0c0ff160d 0x103c23f8bcd8902)) (q (w 0x31762ab8b8298ab 0x318602885dd081d 0x29ea634c9e702ad 0x2f4437a864504be) (w 0x31ae3538611093e 0x324e2c585931705 0x29ec4f386290c81 0x184437a845f068e))) (q (q (w 0xe0a669c6a70db6 0x1cf404980ab1782 0x3e438382648157 0x249c5b58af884cb) (w 0x211c281868b0962 0x1ffc50782df0e0e 0x994422438381ca 0x2ac0498b070706)) (q (w 0x125c40d842c84cb 0xfac33a885b109e 0xd6419d82f10a9e 0x20f42c2884119a6) (w 0x2ec1db86db07ca 0x1c1c42f84d1099a 0x41450789ad09c6 0x39458387ff0ffa)))) (q (q (q (w 0x98c1328bc1108a 0x140c358868b0962 0x23ba132c0ab0126 0x94c4748ab10c16) (w 0x29ec2a7855f1442 0x1a9c2c281a50b7e 0xbd445288f9110e 0x41407287ff141e)) (q (w 0x12c458380ef147a 0x2ac13287070a06 0xcf448842538126 0x5fc48086c10677) (w 0x134427181a50176 0x41450789ad1112 0x2c1c3ff87fd01de 0x94c46f8a3d01ca))) (q (q (w 0x140c358868b0962 0x24c05582650e0e 0xcac0e882b08157 0x2b340688a1483a3) (w 0xe8a129c0ab04c6 0x9961a0814d04ea 0x16fc13282c309a1 0x33f46248585030a)) (q (w 0x4143b98a0f107a 0x2c1c40287ff01de 0x2f0419a88411092 0x140c34584b104a6) (w 0x98c05582a90126 0xb0c2b1885e84a7 0x94c38382a901a2 0x283c34584d10156))))) (q (q (q (q (w 0x12c428180e50ffe 0x3a131ca1304a7 0xe8c13c80990ac2 0x121c1a0814d029e) (w 0x28e42df81850e02 0x221c433858506f6 0x198a04cc8a511c6 0x2ac41f381c10daa)) (q (w 0x2640bf8b91099a 0x3bc08289ad09c6 0xcd458387ff0ffa 0x1a2c2588263052a) (w 0x6f404985030d62 0x2e3406280bb024a 0x96412980ab01aa 0xbec457893c829b))) (q (q (w 0x2c1c07781050132 0x3545c6814d1426 0x26612980ab0126 0x12c41318a510669) (w 0x26604c85030d16 0x249a0a6c43b11f1 0x53417480d515f2 0x18f20a7c0d50e0e)) (q (w 0x26620e0c6210502 0x25b42c283eb1a1e 0x5fc15f83e516ae 0x1c1c0a6856301de) (w 0x53c082810f0176 0x3943fe89ad09c6 0x2c1c25886b10a06 0x2ac06a80930132)))) (q (q (q (w 0x322443d425984a6 0x21cc36d858507d6 0x5fc12c888110c2 0x53c082810f029a) (w 0x1c1c07780bb01aa 0x3943fe89ad09c6 0x2c1c25886b10a06 0x2ac12980990126)) (q (w 0x26600781f08127 0x161445040ab8abe 0x53e0078d02829b 0x5fe011832b0b99) (w 0x1ffc507809309a1 0x140c34584b101ca 0x7c60658b488127 0x10720f9c25503e5))) (q (q (w 0x9fc5974253877e 0xefc64d42598516 0x304067871a84c7 0xcae11d81d684f3) (w 0x24c48682df1245 0xe400e8cd885bf 0xe6269812b1342 0x73c0ee87e51315)) (q (w 0xaf41ad887c8707 0xe435380bb0196 0xa741c18707133e 0x269c33189ad0526) (w 0x4043b98739141e 0x20143ff87fd01fe 0xbbc0728859126e 0x1ac434584b105ea)))))) (q (q (q (q (q (w 0x17d421e85f70a06 0x24c48688f312a6 0xbd442c403985be 0x243416f80391782) (w 0x1ff201cc09311e6 0x40614a8335166a 0x21641db848312cd 0x264c4d084d30baa)) (q (w 0x322444e8a0f0fb6 0x1b6c15a87ff0ffa 0x17cc38380e5133e 0x40449188f30bea) (w 0x1a2c35885030072 0x1eca072c0930962 0x227215aca8d0672 0x3444d080e50b0a))) (q (q (w 0x290c1718859126e 0x23cc01c81011246 0x1a2c35885030126 0x32fc2f140398962) (w 0x21fc065885c8127 0x40631285e081cb 0x125c16fc5511011 0x134a1adc5a70ac2)) (q (w 0x112c16f415382a6 0x2aa45b343838ac2 0x158440443e78466 0x6c41ad85810af2) (w 0x134c56b89b8883b 0x2a84554443d8962 0x17d6503878c8b9b 0x17de0cc8adf16b9)))) (q (q (q (w 0x1ce438dc0ff0251 0x21745ae81990f72 0x1ece43f84b101ca 0x1bcc13b862b0c81) (w 0x66457047e594f6 0x217443f80e51037 0x22be2c5880890fb 0x175e25885d71561)) (q (w 0xf724a9cc0d0ed9 0x14410249a188c6 0x285634a8c3e940f 0x230c20c861d1571) (w 0x9e421f4a3987d6 0x10fe65d87c284f3 0x290e06581990879 0x17242e2802f1955))) (q (q (w 0xfcc0f782ce94a3 0x15442b08012859f 0x1f063e084cc9573 0x26fa566c6950999) (w 0x14dc20e8837033a 0x26fe42e84dd0822 0x1c042a886271011 0x1dcc3234ad78ac2)) (q (w 0x2be65e3812c95bf 0xf72583c6db1629 0x30e45044b4983be 0x1bec48589010c3a) (w 0x104433b85a90b5e 0x2d9e5ed8b5a96bb 0xbdc01c82dd1249 0x1f9624b87e496d7))))) (q (q (q (q (w 0x2e363d787db06ed 0x21f258ecb1d0999 0x217407f84b10d2a 0x270e31689c29723) (w 0x7ac1f28c03132d 0x26b44d8878d1412 0x4b444f873106d6 0xd6c0ce805b0346)) (q (w 0x26fc20e856f106e 0x1374264896b0a6e 0x1ecc07f86b90962 0x26fe01c885d0a0a) (w 0xe0a16fc56105bd 0xbbc49d87b30dce 0x2f0601c885d0a0a 0x2b5c16f838118d1))) (q (q (w 0x2cba56bc8d90b0a 0x171a5e3c62904ee 0x279a5edc60d079a 0x2b840ab80bb17d6) (w 0x20225f5c8d905be 0x2faa606c5790b02 0x227c0ca8bc71592 0x2f0435581dd15ae)) (q (w 0x12c434887b3137e 0x1414177893b11b2 0x1ece01c885d01fe 0x1b6c5e38a7b0749) (w 0x17243388b629783 0x2d7c32383b706ca 0x21fc0cc80e510fa 0x1cc40ee89af10ba)))) (q (q (q (w 0x29344dc898f0ade 0x21fc0728b910332 0x1ecc4f189a30ac6 0x217449d850501fe) (w 0x2dac2588a1f05de 0x164c45747b38072 0x26e61c089e6915f 0x1f023d9c2f70f65)) (q (w 0xbf447e47c1877a 0xd443148aba96d7 0x2ae430143518682 0x2e462b086038aa2) (w 0x2e444348ab30bed 0x13742648b0101fe 0x12c401c8a1f108a 0x1da25c8c9110896))) (q (q (w 0xd9437782cf0662 0xb9438a8b530c02 0x23fc26683b7077e 0x203450786911152) (w 0x2a7435c8b5d0f7a 0x240c50487c30ee6 0x2e4434e8bfb0a62 0x132458082fd11fa)) (q (w 0x244435d84b109ba 0x243c17588fb01fe 0x1ecc01c8a1f108a 0x1da602d8826859f) (w 0x2fec4858595059d 0xbac47d8b910d3a 0xe448782fd11fa 0x16bc65242cf8f66))))))) (q (q (q (q (q (q (w 0x23f45c882cf16bb 0x243c17582fd11f6 0x21a2167c0390f66 0xb225c8ca430ac6) (w 0x1efc3b987df1982 0x1efe35c8a090f86 0x21125f5c3fb001d 0xbac50f88fb1722)) (q (w 0x1a544818ac10a02 0x2e4601c890f1212 0x2e4461cc53117f5 0x2dac01c890f0d36) (w 0x1efa5b5c039121e 0x30ec53a83650c3a 0x240c27f85950d76 0x18123dfc0ff0a62))) (q (q (w 0x18b45c8c54f0abe 0x1efc48585af06c6 0x12c45fd8a1f108a 0x243c34d82eb11f6) (w 0x1ecc1678b6b0072 0x1ece02b812a859f 0x10b23dfc19d106d 0x1edc54f4b6b879a)) (q (w 0x30fe4d48c3b8ece 0x31a633286710b91 0x2a3464dca49192d 0x1dcc6504cab852a) (w 0x16d62da84d29977 0xb2c65fc2551711 0xba442e4cc19942 0x40c2664cd58072)))) (q (q (q (w 0x15cc2b88a0f150e 0x271c5a3876d0ee2 0x1a64258895106d6 0x16141ad4103865e) (w 0x255c081889f0272 0x21fc0d784dd1636 0x268c49d89251956 0x2d1e01c84b1059e)) (q (w 0x129c21a8a5b0905 0x338e4f5896b19c3 0x32ac43f81af168e 0xb3c49d8cd5124a) (w 0x2d1e01c885d0962 0x2af245bc699116d 0x125c4044abd8702 0x33d62d9844a99cb))) (q (q (w 0x190467a860f131d 0x279c16f85a10c4e 0x16fc55e823306b6 0x236444f81af0b0a) (w 0x2c6c4ab81030072 0x2494655887f09ba 0xb3c4d1893b19aa 0x2d1c01c885d0962)) (q (w 0x32ac43f81af19c6 0x24ec2588cd5124a 0xd6e01c885d059e 0x265a5a3c20b0c85) (w 0x26b44c78a0916a2 0x4a439987311272 0x21fc20e8837033a 0x34419784b10bee))))) (q (q (q (q (w 0x49426e84110a6e 0x6fc404441d8992 0x1c0414086e10c4e 0x16141c38b530dfe) (w 0x1b1420e80f9113e 0x236420889bf124a 0x6fe01c82cf024a 0x227c20ec19515c1)) (q (w 0x12c42fb887f15ae 0x17de4b580d10d32 0xad44dfc6011879 0x2d4c43f86d30502) (w 0x16141c38ad7162a 0x3e4492889f0d8a 0x6fc4b585f701fe 0x236416786990962))) (q (q (w 0x24ec1ad89a30072 0xe3450d41bf8072 0x17de01c81bf06b7 0x249256bc18d15c1) (w 0x62c5704ce385c6 0x33de24f864499eb 0x18cc2438265030d 0x1c040d588d905be)) (q (w 0x338a0c3c37b0b0a 0xce43dc87231352 0x12c40c3887f151a 0x17dc0df89a3059e) (w 0x5c463b41878072 0x13445898ae10f72 0x3e406886990962 0xb8c4928b1b04cb)))) (q (q (q (w 0xe40c3889f09ba 0x61e16785f7037e 0x217427f81a519c1 0x6fe280896b0a0a) (w 0x3542fbc9511489 0x1a6467081af10fe 0x6fc44f89a3065e 0x25ac27f82cf1276)) (q (w 0x61c282885d0a02 0x141442e82fb0072 0xbac0c3c039030e 0x18ce2b0885a837f) (w 0x13862b0844b09c1 0x215c522c3e5174d 0x36263bca0909d2 0x1bbc1b38369047a))) (q (q (w 0x20341648a9d0562 0x1f0c3de87730e46 0x1ae434c84b118ee 0x35c2d9832f052a) (w 0xc0158c0681b3 0x76c30783dd0382 0x2af45ad89e705ca 0x3643a243698b7e)) (q (w 0x13841b480ef18ee 0x1aec34c84c90822 0xcbc14a86b91082 0x211c655883b0ac2) (w 0xc0425882cf05d6 0x311206cc585030e 0x212406c884f13d6 0x16140c383010072)))))) (q (q (q (q (q (w 0x24840e08a0281b3 0x197c50a86011472 0x22dc3cb87dd0caa 0x12c448f8ac31272) (w 0xda6456841101a2 0x28242748a451241 0x1d162588b1109c3 0x17fc2d487dd0ba9)) (q (w 0xedc2e289210c3a 0x76c30781c10c7a 0x16fc5ad828105ca 0x34434c874501de) (w 0x16fe2c28369115a 0x16fc35a8b5d1241 0x161435d83690d3a 0x61c34c8c3f05d6))) (q (q (w 0x31121b4c2cf01a2 0x1d4c4d445bf8a62 0x12c419783691232 0xb3c06882eb0d32) (w 0xda60c385850b7e 0x17560688699187d 0x175419b89531981 0x244c35c829501fe)) (q (w 0xbac06c80d106d2 0x61c167869902d6 0x2a1c62085be81b3 0x4140818771109e) (w 0x211c35c82950f02 0x6f4424883d037e 0x3640c38301059e 0x1d160ca812886d3)))) (q (q (q (w 0xacc561865509c1 0x1cc452085ff135a 0x3e40ca81290e66 0x12c420885d51116) (w 0x16fa270c0d10d32 0x222c48c872d0ade 0x15bc07f8954942b 0x224c3af85bf135a)) (q (w 0x1a6450a89511352 0x6545d64a1581a2 0xacc445876701f2 0x138450a86550d72) (w 0x13860688699065e 0x244c44686b904c9 0x3641b481bf09c2 0x244a06cc187059e))) (q (q (w 0x2df461e436985d6 0x13a41cb83e504da 0x2fec54387830d3a 0x27ac3b889af094e) (w 0x1e041b58105109e 0x20ec0d1883d0206 0x211c35c82951956 0x6f442481bf065e)) (q (w 0xb3c01c84b10992 0x3640c581870602 0x16c55787b88207 0x17544358829151a) (w 0xe5a270c0d10962 0x58c58a809d06ca 0x1ce439f8667025e 0x14c43dc8bfb0f12))))) (q (q (q (q (w 0x21ac4148919151a 0x27619780d10d76 0x28565df87611351 0x12c419784e1013a) (w 0x244c07f8ae0813b 0xbac0d181a9013a 0x3440c586990962 0x138607c8ae0813b)) (q (w 0x34434c84b11116 0xb3c19781bf142a 0x6fc270888c837f 0x62c08180d1013a) (w 0xb3c34c84b101b2 0xf94216409d830e 0x1c7c3b640d980a6 0xe3c0dfcca10207))) (q (q (w 0x2b8406886990962 0x34434c84b10baa 0xbac4938a1581fe 0x1e0251cc30110be) (w 0x28e449e4a8d852a 0x2760c382cf013a 0x28e635a86b91241 0x27464e88a890f01)) (q (w 0x1e32544c30110bd 0x5de4d682cb02ee 0x10f43dc838f1975 0x12c41de85d509a6) (w 0x26ca21ec0d10d32 0x2fea54ec19506d6 0x183c3224aaf8d3a 0x2c4635e80929587)))) (q (q (q (w 0x2e225d6c30110a9 0x2e2616582550476 0x2760c382fd0139 0xfc61f983f117a5) (w 0x2fec5e9c6691949 0x16fa620c4ff187f 0x16ea63bc1a30b0a 0x1db44d386630dd2)) (q (w 0x16ac63b883d0f02 0x132c1618c4110ae 0x213c34c82a90962 0x141414a86b90a02) (w 0xddc65288568997 0xd9430e82c909be 0x2c544d787db0df6 0xacc41e875f0b0a))) (q (q (w 0xcbc34c84cb12a2 0x199c35d82950d72 0x141427f8bfb0cd2 0x132c34e8bac8997) (w 0x286c175884717f6 0x141427f80390602 0x2a2404e8187059e 0x2760c3809d0a0a)) (q (w 0xb220c3c091014d 0xa5434c84b10206 0x132e36c89a48207 0x1a64159817f159d) (w 0x158c43f417f81a2 0xb3c331c0d509bf 0x202236cc039013a 0x325a5d6c54f0abe)))))))) (q (q (q (q (q (q (q (w 0x158c43f8cbb8ea6 0x1b6466a8925052a 0x27416786990962 0x153c40446d98072) (w 0x25ac4f5855f1832 0xe436c8a1a9983 0x7bc1f98aaa8db3 0x338e1c882c899ab)) (q (w 0x340267ec5630139 0xe24574436786ce 0x40a1c4c6c10c5e 0x3302081c6b906d6) (w 0x22da574c85d034a 0x35465d48b7876e 0x32ee34c856310fe 0xd2454189e70949))) (q (q (w 0x17fc02d88108693 0x66419680d1077a 0x17fe4ce809c894b 0x17fc44f80f910f9) (w 0xe434c84b119fa 0x249416786d9024a 0x1c8c4d445ff8072 0x2554265838f0f86)) (q (w 0xa5435c80d1149a 0x1d845df438f81fe 0x2efe14a8199192e 0x330614a84b11975) (w 0xb3c01c809d0bfe 0x17fc171893a8bff 0xd9454d4cfd8072 0x32844d4828919ff)))) (q (q (q (w 0x65c3b98723106e 0x2b84268887f0f72 0x1a6425881ab0ac6 0x227a144c0ff01a2) (w 0x882144c28904ca 0x2c6c14442218476 0x137467e823b924a 0x24ec16786d9013a)) (q (w 0x211a144c0390bfe 0x14d42d346d98602 0x340634c8b1e99fb 0x2b3236cc2eb0db1) (w 0x157c0a74acd941e 0x1d2c3cf4d038a9e 0x3d407e87190fba 0x16ac2eb81d3159a))) (q (q (w 0x1a642588729077a 0x3d61f586b501a2 0x1aec07ec5f11a05 0x274144872985d6) (w 0x1d1607c87449a07 0x1a6c1758c391231 0x16542a782c09a0b 0x1aec18088570da2)) (q (w 0x187453a42c18d36 0x1f7454a88c30ade 0x12c41de8acd0f7a 0x1f761f586bb0d72) (w 0x2a5615483010bb5 0x22da683c9eb0da1 0x76c41d85c7065a 0x16145ad85630c32))))) (q (q (q (q (w 0x20f4420885502a2 0x1f7454a89d10602 0xb0435d8d0707d6 0xa5434d80390962) (w 0xb3c6818289013a 0x6fe1b281be82a3 0xe3c2b786bb16c6 0x12c4681815101a2)) (q (w 0xa2404e82cf0d32 0x5461de8acc813b 0x29aa144c56b18b9 0x1b3450d438f838e) (w 0x34434c8b128fbb 0x6fc37f48b78d72 0x1b6c35d88b70ade 0x6fe06886990962))) (q (q (w 0x22de0688699117d 0x2c4445fc00307b9 0x73c0f5832314fe 0x3352191cac70596) (w 0xbb44704107820e 0x2a5660b837894ff 0x1b6c37e848516c5 0x10fe21f89a4890b)) (q (w 0x157c566c54f0131 0x98e1d382629623 0x23820dfc0ff037d 0x305e0df8b1385ce) (w 0x179262ec6991921 0xbf44214c918c46 0x340e309837899ab 0xbf417f8c171085)))) (q (q (q (w 0x305e17982fd11be 0x283c56385b709a5 0x26943e187bd0e46 0x34434c84b101fe) (w 0xda61b488e29a17 0xda2575caeb11f9 0x305c3ee8aeb037e 0xda62988918837f)) (q (w 0xc8a3eec7610255 0x137426489531876 0x34434c85af0d36 0x221a191c6b9052a) (w 0x188c3214aeb8356 0xe8c5928be4982f 0x343629f8808964b 0x1a8c30588b90b85))) (q (q (w 0x340c31e4d0f8b5e 0x340e5a086211952 0x34461ea81e50b91 0x215a689c2ef11ed) (w 0x191268ac8411a06 0x2f941e68863092a 0x218e2e285c30dba 0x218a68bc6a314d5)) (q (w 0x1a8c1d283a10cee 0xbec47848638c16 0x346e4528d029a33 0x347614a81050995) (w 0x345468c82fb1a35 0x346617d88409a2b 0x343e6188d0f11dd 0x182c0ef89a10b85)))))) (q (q (q (q (q (w 0x268635185af14d6 0x2104427886310a9 0x229443188ee94d7 0x218c44c4d1f91d2) (w 0xbec68f4d219126 0x286c01c85e914d6 0x286441d4a6b9a2a 0xc9c50b829518ce)) (q (w 0x29ac1aa84b10d16 0x1e403b4a199436 0x1cf4422407782c6 0x29ac1a78a1900f3) (w 0x286c2f680389433 0x8ea50ccd151432 0x286426e88f705c6 0x344c487423b837e))) (q (q (w 0x263a11dc1bf0476 0x129c62f4a6b8d46 0x2464431891e98bf 0x2a545b14d13915a) (w 0x346c4784b638d82 0x2400787a69a2b 0x17a44784d1b8026 0x229468f8d031a47)) (q (w 0x3496681890a9a3f 0xb8c693cd031241 0x17a46928d0b1a53 0x2e2a695c0390d62) (w 0xa5452684cb0316 0x344c484847701fe 0x34ac36d82e3074a 0xbbc14586b1024a)))) (q (q (q (w 0x22b468588c8949b 0xbbc17183a51152 0x1ac468f8a4d0db6 0xcac4d44a4d8072) (w 0x1504263432b958e 0x1d0c1954b8b8d06 0x34b617188ac9a57 0x15bc0928ce70611)) (q (w 0x6fc50c823b149a 0x340c62d889a9a5f 0x1ac469282650516 0xe42f48d2f1432) (w 0xe42f48d290476 0x2422694cd2f0476 0x316c1d28d2104ca 0x34bc358828b0db6))) (q (q (w 0x348650c823b1a52 0x17545638b891941 0x1a2c3588c3b12a6 0x262a5c4c29501fe) (w 0x232a5b1c99316c6 0x9945c448cb9712 0x34841718d129713 0x233261dcd2f1a52)) (q (w 0x22b2689c5e91912 0x22a467380d11712 0x15bc3588c3b11a6 0x234e50c823b149a) (w 0x293601c82ef1a3d 0x234a5c4c2ef1149 0x247a469c23b149a 0x17544844a4d85c6))))) (q (q (q (q (w 0x30ee2f48d248bab 0x26a43b387b71419 0xb8c61d8d27141b 0x30ee01c85e91a2a) (w 0x283446f8bc71205 0xd3c1aa8ab31696 0x18a45ea4ce7864e 0x28dc5264d1591c2)) (q (w 0x30ec6738d1504ea 0xd0c1a983271696 0x234c1a783551566 0x34b213aca190476) (w 0x9d445288a9141a 0xc9c1aa834f1566 0x9d611d8a1911a6 0x10fc20b841513f5))) (q (q (w 0x242a1a1c0ff0072 0x24821a7c9451342 0xd4e171891f1342 0x232a21fc3a117c9) (w 0xd0c2b78b6304ca 0xd3c0688cfb0d62 0xe42f78d0f0bda 0x9d420886e70476)) (q (w 0x17b41a98a190992 0x9d420885ef1a1e 0x996264823b0072 0x9921a1c0d11419) (w 0xe42f78d0f05de 0x132413a84110476 0x9961fc8c908477 0x17b449989a11269)))) (q (q (q (w 0xaba13ac4110bde 0x1ef439187d90b6e 0x9d4471434f8f86 0xd4e3588d1c84eb) (w 0xd94649888d142e 0x1884654856f17a2 0x24b436d88fd1912 0x6fc49d803904ea)) (q (w 0xa222dbc23b0992 0x285a144c8b10692 0x13443dc8723194e 0xc9c144886d01aa) (w 0x17a4499860b074a 0x1a2c25885b7126a 0xe436d88e311fa 0xd2611d81bf1276))) (q (q (w 0x2f540e0c6130381 0x18842b78d0b1226 0x1ac42f489351912 0xe436d88e311fa) (w 0xd2411d81bf1276 0x22346498ce88b6f 0x1ee45ed873915c6 0x13440e7834310da)) (q (w 0xe9445583270512 0x16dc49986a30c16 0x1a2c258834901a2 0x1b6c49688e311fa) (w 0x6fc49d803904ea 0x40213ac23b0992 0xa263608233045a 0x12543118b4704c9))))))) (q (q (q (q (q (q (w 0x21b42ab856b1706 0x125460b43498196 0x127c30886448b6f 0x1b7c4f385b71706) (w 0x20022dbc8b10dba 0x4144718a1d0692 0x324c5ea888d1226 0xd6464486210ade)) (q (w 0x24b449a85b718d6 0x22c42f785e911c6 0x6fc11d893b0072 0x10a452e434984ea) (w 0x24b431e86451726 0x29ec1a385ed04ee 0x19dc2d783a5126a 0x238c0ee8cdf0b8a))) (q (q (w 0x22c41a489330c16 0x6fc11d893b0072 0x307a0dfc2750d4e 0x91431e423b8c42) (w 0x18a460f42758c26 0x18ea1a3ca8306ba 0x343437f43498c56 0x184460f837f0c4e)) (q (w 0x1b6c46c8a210c26 0x90c322435d8d8a 0x30dc62785c5084e 0x30dc50288b90b5e) (w 0x22cc62744278b5e 0x1a8c3378671074a 0x1a6c61c44298c16 0x1b7647b88e90b6f)))) (q (q (q (w 0x1f5a3bcc3810ef1 0x1f5e245860107ca 0x1b7c459cbbb0465 0xd1c16148cb8cee) (w 0x14d418148d39082 0x22e438a4945940a 0x182c34d83a50cee 0x2424380a08e2b)) (q (w 0x171c1ee802d0056 0x22ac1228291039e 0xb0c64a863b0c8a 0x153c2b185a10b46) (w 0xe3425882ed0abe 0x1a6c368860b037e 0x132438a86f10852 0x24457946f18d32))) (q (q (w 0x2a84412812906fa 0x219c31184a50332 0x16842d185950132 0x22942af854f0ac6) (w 0x1ce43a2888701a2 0x34426981bf0f72 0xdf625883bd0d32 0x281207ac5eb01e9)) (q (w 0x210c07a88f106fa 0x239434d82bf05da 0x122c2b78cfc81eb 0x221c20c84e3034a) (w 0x5444e887970f7a 0x251447885eb07d6 0x1ae414a843d1086 0x12c41de80f511c2))))) (q (q (q (q (w 0x237c34d81bf071a 0x18ec23d818281eb 0x2a0c04c862b012a 0x219c0b3856b0aae) (w 0xfac4e88cab110e 0xc0c09e8139052a 0x109c36888e111e2 0x182c21487150de2)) (q (w 0x237c45280f511de 0xe3425884c90d36 0x23dc36e8411037e 0x3d635e821e812b) (w 0x185c23183191155 0x2c54444413d8d32 0x2d3a0a8c36506d6 0xa5464b41678d6a))) (q (q (w 0xdf631786ea8633 0x6fc4ce8cc11249 0x6460c884de884f 0xc9405b8549098d) (w 0x2dea05bc2a7150a 0x1a6c5d74325805a 0x10f628e8b0a8853 0x298a08ac51b0229)) (q (w 0x1a3419a44a58d72 0x87e34e821e866b 0x34421c7c1cd071d 0x1a3465344df8d56) (w 0x15263648bba8a37 0x323a1d5c3ab14ed 0x12dc5ca45578b22 0x1b7635a88c28c2f)))) (q (q (q (w 0x25a2378c50b118d 0x1a5c0e847158d2a 0xf9e56483e683a3 0x2ada3cbc53319c1) (w 0x1ae466848b98d32 0x8c635c82309187 0x1e4a463c50f1271 0x1a4c15a47938542)) (q (w 0x24e63668d06856b 0x2a721f8c3a907e1 0x1414396494581ee 0xf261bd83c88e5b) (w 0x132a4b4c0c91709 0x1a545cb44cb8d72 0x25de35a89769343 0x28a2455c6991155))) (q (q (w 0xea466c49fb8756 0xe3e351838e8753 0x25a236ec5eb0db9 0xd541a849698a16) (w 0xd5634889fa86a3 0x3d24fdc2e10129 0x1a545704a0d8d36 0x286607f881a942f)) (q (w 0x2c5a506ca0d11d1 0x290c21d4a29877a 0xbe44214a37837e 0xef434a8a371487) (w 0x29ec2148acc946f 0x16bc1b1862d0c5e 0x23844528a3711de 0x18be04a89fb141a)))))) (q (q (q (q (q (w 0x219c4778199142d 0x210c07f8563043e 0x6fc25888e911c2 0x2052506c9fb0d76) (w 0xbe450648158702 0x66421d4a0d812a 0xfac52181bf15b6 0x27ec50688f111c2)) (q (w 0xe9221dc0950c5e 0x10ea317c60b1966 0x2efc66e49fb9a0a 0x1a6c5fd85311206) (w 0x1aec49c4a0d837e 0x24e64fd869b141a 0x18ae24a862b0c85 0x345a4fdc3dd0b8d))) (q (q (w 0xbdc49c4a0d83ba 0x115404e49398876 0x26b40ba878d082a 0x28a40a987af0f6a) (w 0x3fc25883bd0d2a 0x24245df8cda82a7 0x34046754415837e 0x3fc2088bbf0646)) (q (w 0x1aec373833b037e 0x1ca40df8153082a 0x2742f582c082a7 0x54c18081bf10b2) (w 0x297a191c43b1272 0x182c2c282f10b42 0xb041f589d1107a 0x1aec36d82950da2)))) (q (q (q (w 0xc04422884110aa 0x54c36c81bf0d36 0x54e191843b1272 0xb060ce805b025d) (w 0x54a191c7b71391 0x18ea0a9c43b05ee 0x13fc4fe433b84fe 0x644270415382a6)) (q (w 0x1a642588427113e 0x243c42e8505037e 0x64604a82e902a6 0x189c0ab89b90e01) (w 0x249414a8cba882b 0x6fc48784b10322 0x414265419182a6 0x23da213c29506d6))) (q (q (w 0x19dc56a443b82a6 0x29ec1d083a50466 0x221d0c63b04be 0x176222ac49d0926) (w 0x1c7460f449d8fc6 0xd6435388d906ba 0xe2440a8ca886bb 0x280442e43898db6)) (q (w 0xd7449280ff0997 0x1a5417a887c89c3 0x13842b18bc1131e 0x64446c84b112d6) (w 0x13860a981bf11ee 0x249407f82f510b9 0x28344c745d986ba 0xbc44cb86710bd6))))) (q (q (q (q (w 0xd6436d8389115e 0x132a36cc8d919a6 0x13741ae8b1b0e5a 0x17fc27086d9113e) (w 0x64447b899b037e 0x193c58f44cb82a6 0x32244cb83eb13a2 0x1b6444f84cb0ade)) (q (w 0x23dc2ff84e10bb2 0x54c4cd835d124a 0x64636d8191037e 0x1cc21aec1990251) (w 0xe8462f44cb8e4a 0x2962c080a48743 0x17da270c96b175a 0x33cc20745d9865a))) (q (q (w 0x17de5a184a70c16 0x10ec48786990bb1 0x6bc43f8ae9113e 0x140427081b71276) (w 0x644282885d09fe 0x141442e8a0102a6 0x219a0a9c1530322 0x197c55541918196)) (q (w 0x10ee07f86b90bea 0x138642080cb10c9 0x33ba1bec37d0465 0x18b41b145d984c2) (w 0x64442143638b5e 0x17d62b182f90323 0x240a04ac09502a6 0x21e22ffc87301aa)))) (q (q (q (w 0x27ba316c90901aa 0x210c2b1886701aa 0x17d404a850502a6 0x54a04ac8f702a6) (w 0x176e04a83010bb6 0x17d642b80cb10f5 0x25604a82f70bb5 0x243c04a866302a5)) (q (w 0x158c07245db812a 0x176c04a81531402 0x54e69188ee812b 0x23ba11dc3590475) (w 0x176e47483598bde 0xe4452823b02a5 0x232c317423b812a 0x1a9c36485af15aa))) (q (q (w 0xe8625383a08c5f 0x8ec305862f1862 0xc2c1868039114a 0x1b3428181bf071a) (w 0x19a437a423b812a 0xb4430982750bc2 0x1b6c654862106fe 0x54c13ac8a50d92)) (q (w 0x262186c0950072 0x2b9c0f582650af2 0x28f461787c30ee6 0x322463588870ade) (w 0x8ec45286db0712 0xe41ac88e902a6 0x1b3418683050552 0x25428181bf071a))))))))) (q (q (q (q (q (q (q (q (w 0x108c22e83dc84cb 0x177c0fe8aa70c7e 0x1b7c11986250202 0x2b5415c83a50cde) (w 0x170c0188275060a 0x1b3426485af186a 0x229428181bf071a 0x99430586a3012a)) (q (w 0x4f42f88acc8063 0xd1c51e8a3f01aa 0x12c436d86c5074a 0x99435188a50a06) (w 0x4f611d82bf012a 0x4f4182860b0741 0x1b3413280311862 0x229428181bf071a))) (q (q (w 0xdfa018c0950072 0xa2209ecca90382 0x1d5a0e0c9e70452 0x1f9a09ec13d039a) (w 0x24009889106a6 0x15bc281814f116a 0x18ea0fec5790b0a 0x4f40fe84a10c22)) (q (w 0x322436085f106ca 0x25436d8ca90c42 0x17a448541fd8062 0x10545b6423b9212) (w 0x17bc2f48d1312ca 0x1b6c01880950072 0x254c67142658b0a 0xa5406880ff0baa)))) (q (q (q (w 0xa260d2879684eb 0x17b44b1827510aa 0x26741328989123e 0x8ec018868b0d62) (w 0x140c0df803903fa 0x157c6844265812a 0x29841bf8b530af2 0x17a44668965094e)) (q (w 0x9d636285f10bde 0x2d4c2bc855f11a1 0x258c2538a6106fe 0x9d44c488c90bda) (w 0x7f401886c50be2 0x21ea13ac0950072 0x1db42b18a41192e 0x226c1b58295138e))) (q (q (w 0x6fc01c85e91242 0x18b2182c0950a06 0x247c08281030ac6 0x99413a83051132) (w 0x6fc01c81fd0476 0x1332081c0950a06 0x73c1db82b11492 0x182c3518d170b86)) (q (w 0x4c1da8d1684cb 0x17c40e78009001e 0x1b14455854f0abe 0x182c35184b10db6) (w 0x9d604a85030206 0x34451082e911a5 0x40c30586a304ea 0x19c42f842758062))))) (q (q (q (q (w 0x157c19382651a12 0x248451082950a9e 0x3f2132c60b0d46 0x345c39186710a36) (w 0x22ac26881cf0f72 0x288419386db0d16 0x17da07ec60b0d46 0x28b421a806f17d6)) (q (w 0x3f406a82c30bfe 0x17b42a7855f0ac6 0x12c426e827504ca 0x40c01880390d16) (w 0x3f604a850303fa 0x129c31d86271721 0x3f448585ed1206 0xe4081860b03fa))) (q (q (w 0x17a442b40fd812a 0x17a443c410390aa 0xc416e80fc83fb 0x23242f488cc84cb) (w 0x17bc2f4896484eb 0x258c2f68988860b 0x18845984305860a 0x3002186c1c9039a)) (q (w 0x4c00483b50762 0x334c2bc8581116a 0xc3436d86211912 0x80a1a3c0fd0062) (w 0x158c40d81fd83fa 0x6fc34584b10dce 0x99418980ff0a06 0x25401c83470206)))) (q (q (q (w 0x1b9c2b181fc837f 0xd1c08181bf0196 0xc417a80950072 0x241da409581fa) (w 0xe943f2800f0026 0x345c2a7855f0cee 0x3f404a81dd071e 0x27fc4af40318062)) (q (w 0x3f601888ea812b 0x6fe2a985650131 0x2f820c4c0910311 0x29b20fec54f0abe) (w 0x97411942038b5e 0xd1e35e89fe84cb 0xd4e2ad856310e9 0xd661da83b1105d))) (q (q (w 0x10ca1c4c2970565 0x2b9443643a18952 0x154e2858b448847 0x113c0078013075d) (w 0x32da2b2c3db07ae 0xa5460245d5833a 0xb3607f82cc8bef 0x30d22ffc4b9199d)) (q (w 0xba447b462d8d46 0xe3c13a462f924a 0x193e68c88a4871f 0xaca331c47f0811) (w 0x26b427389c10c9a 0x19be39987311482 0x4a236cc2e311ed 0x1b64492466f8cde)))))) (q (q (q (q (q (w 0x152e2a583348db3 0x1ff43b989ad18c9 0x1b7e35886cf100a 0x25aa1e0c3c10e21) (w 0x28a38ec83700b6 0x89c1c54725810e 0x195452347298446 0xe9232ac66f0252)) (q (w 0x2b4420f466f8cee 0xb2c32e849c8e5b 0x3294466449d9556 0x198424e4757839a) (w 0x15e4644443b8876 0x1f8e19280a2893b 0x146a3f2c37b1959 0x141c42747e78192))) (q (q (w 0x3e432a48158a16 0x10ee07f843a9037 0x230c40383650215 0x3aa085c0ff0ffa) (w 0x2c0c650482f815e 0x22ae22783b290fb 0x25ca07ec55b01f9 0x160c2d348af9a06)) (q (w 0x41436f48cb892e 0x7f236fc365112a 0x24e636288d38be2 0x10624b1c5811385) (w 0x2e6423985ff0782 0x2cfc11882570c3e 0x22bc1f585ab0dba 0x200c4d687db0f36)))) (q (q (q (w 0x205c19a87770ffa 0xbbc38489051032 0x23044a186e7071a 0x17bc35880310ab6) (w 0x125c30986408463 0xe040fe89e70466 0x23042c287490e02 0x1e043308a088703)) (q (w 0xe0444a83c1820a 0x156c01886dd0c3a 0xe042b786de8bff 0x25cc3108c891952) (w 0x1dcc4d687db0bfe 0x24bc36788050ffa 0x156c01886db0462 0x2f82118c5ef0d62))) (q (q (w 0xa042bc86410942 0x187460f8a750c26 0x1b3c3fe87db0dba 0x1b1409e85f112e6) (w 0x246c2f786b11182 0x3f42ad80310462 0x13744bc88d511ce 0xc42ad897112be)) (q (w 0x26b41f28b76827b 0x7ac39885e5135e 0x3fc35c89b1025a 0x156c35d88d28463) (w 0x139209ec13d0062 0x1ff408589ad0ade 0x125c405410b81fe 0xc437389e103fa))))) (q (q (q (q (w 0x4f609e85b30ab6 0x129c31d862703f9 0xe062d986e713c2 0x17fe145815703f9) (w 0x105413687871129 0x7f41a9858102ae 0x3f42ff892f1182 0x184e2ad8031027a)) (q (w 0xc430989391235 0x2f445f046138ab6 0x258c64486210af2 0xedc47a461f8db6) (w 0x4b43a18053085a 0x269c1f283f30e1a 0x42c06380bd0e72 0x1b3c63c88050ffe))) (q (q (w 0x214428580ff0332 0x24e443a891b05ea 0x17a430989050ac6 0x24bc30f89730b56) (w 0x4f44a184a70bfe 0x1ac4018897101fa 0x1e5a05ec55b11ce 0x16dc4bc40c7836e)) (q (w 0x4f42ad8031017a 0xc42ad813d0702 0x88c13e8024817b 0x3f613e8232804b) (w 0x264a012c08f0049 0x1fb2047c5f30dba 0x1b7459f874f04ae 0xfac085408f811e)))) (q (q (q (w 0x9f63c8874a827b 0x13921c0c3d10859 0x16de4d6883f0ba6 0x17ce49a85e91265) (w 0x17fe49985ef1259 0x184e48585ed1205 0x10aa30fcaeb11c5 0x1c6a36fc433008a)) (q (w 0x1645e447098a16 0xfac45d85fa8e37 0x23242f788bc8bf7 0x26dc12f82168e97) (w 0xebc11682330086 0x10e33a82a50546 0x8b64d687db0bf5 0x97e2be851d09e5))) (q (q (w 0x15242ef82290465 0x332433b86e10dc6 0x17ee1ba86211682 0x15f4169c2d30dfd) (w 0x1454279474f8d96 0x2e6c36747778976 0x1e463118b4c8f03 0x4a23cbc66b09e5)) (q (w 0x13420b8c17102e6 0x116403d417394e2 0x115e22b860680f7 0x11cc238865d09c5) (w 0x177c028820088b3 0x1d8c37742018bc2 0xce434980d50566 0x181e3488c6689c7))))))) (q (q (q (q (q (q (w 0x102a3b1c0f718f1 0x143442747ed82fa 0x299c4c2480b8a22 0x20fe099888e902f) (w 0x1e6c0968be7083d 0x22be40288030e72 0x234e48e82e311d9 0x1a0a473c6c31701)) (q (w 0x208249cc1cb039a 0x20aa410c19d032a 0x2086410888d0326 0x250e4828031120d) (w 0x25a24c4c57919e1 0x2f446249698d1a 0x26761fb84f29327 0xb8c4dcc55b11d5))) (q (q (w 0x1444639896a9383 0xef45d049c38992 0x280624086409393 0x23b2506cb5512f9) (w 0xb8c4e08a178062 0x15ec28e899c9383 0x312c5f683b2933b 0x124c1fb899d17e6)) (q (w 0x28862bd86cb0a3a 0x327a49fc93f1381 0x2ecc20949c18a3a 0x3c0098009075e) (w 0x285c4754a2d8a3a 0x2ef40188be0946f 0x28fe6268a80947b 0x102a521c6c314e9)))) (q (q (q (w 0x2e3a523c479001e 0x13cc1bc83990cd6 0x169c52386c316e2 0x153c2af8521036e) (w 0xe642bd8b108733 0xe644b18b108733 0x169c2bd80988733 0x153c2af8521036e)) (q (w 0x113c23e8a42949b 0x153c2af85970732 0x19943cb4399949a 0xe6617d83988b2f) (w 0x26212fc6c304bd 0x27042a7855f05f6 0x24121ccc1b70732 0x31e23cbc68b0d1a))) (q (q (w 0x14443c04a4d8a22 0x297628886ce8f03 0x297e08f8119075d 0x1c023f3c3390fcd) (w 0x4a2531cba70cc6 0x10ea00cc12d0032 0x299e35c81ef07e6 0x4a409780351341)) (q (w 0xac10b40359822 0x33ba0efc1df0b92 0x13ca4d0cba700a2 0x30a2538c3b10766) (w 0xc043d14a758a1a 0x2474018891a94ef 0x2a1617588ea9507 0x26b44038b6909c9))))) (q (q (q (q (w 0x282429d808e900f 0x269c4d687db0776 0x1cb4399873108e2 0x173c28484eb025a) (w 0x11c61f585eb0b56 0x282229dc29510f9 0x1cc452089ad13b2 0x1424064835d0e66)) (q (w 0x7240e685e28e5b 0x231436383fd10fb 0x16342c38604953b 0x2ade05e8906954f) (w 0x2c8c566c551089d 0x26ec12f4ad18ac2 0x4453b4ad58afa 0x2364420800d000e))) (q (q (w 0x18b6305862c94ef 0x1a9625d86a51271 0x2b32572c5210b4d 0x340494acd8ac2) (w 0x2372049c1cd0392 0x2bae05e8ae98e0e 0x1b6c3524af3918a 0x3400389de8d4b)) (q (w 0x15f452149df8022 0x4457587aa9607 0x2bae53b800d000e 0x106623983e90831) (w 0x2374239c6c30d49 0x163422746a58e0e 0x182c2e54b0b8b0e 0x172e0e681c70d46)))) (q (q (q (w 0x2c46383855f11b9 0xa5406280d70001 0x4458887aa8003 0x2c4653b800d000e) (w 0x17b413a8bdb1179 0x113a58bc5cf038e 0x2374361854f0be2 0x3143974b318e0e)) (q (w 0x1f245888b308e5f 0x443d58a7715d6 0x134253bc00d000e 0x71c5364aeb896a) (w 0x102c27e4b11839a 0x2d1623c840a9663 0x15342ac8493089d 0x156422744938b4e))) (q (q (w 0x6dc24985810af2 0x193e3278a768927 0x13ba572c57d15c9 0x22a2277c1cd038e) (w 0x2ec06884e11652 0x2ca609281c70396 0x34459486a71151 0x1ec63d8878c9653)) (q (w 0x2c82593c57d164d 0x13cc0908b450356 0x15342274b2189ee 0x31345c34b4d8ab2) (w 0x1c025a7c295066a 0x102c590848106ea 0x13ca590c57d0d86 0x294a5b1c6bf0a3e)))))) (q (q (q (q (q (w 0x27f2088c5210222 0x1a9c46b4a538a46 0x33c38c48d78542 0x1aa426d4b698182) (w 0x15ec0be4b6d8a2a 0x2dee2bb817c96ef 0x1b8437181c11801 0x70664486210cee)) (q (w 0x1946328865909d1 0x2e0601886911345 0x1f025c2c0bd1345 0x192632c86570c92) (w 0x1c42071c0e309b5 0x2945f04657817e 0x14c42b0855d0aa2 0x12c43d889a88e23))) (q (q (w 0xce430347b18a0a 0x269c08484cc8c0f 0x8b2084c695141e 0x8b602c80570d6a) (w 0x251a3c8c4030f21 0x18342e147c187a2 0x1f063e085249727 0x15c0f784cb0259)) (q (w 0x15342ac8a468997 0x144c6314b958b4e 0x12fc3568bf0972f 0x18b45a48cf89733) (w 0x15dc447462d8d46 0x2d261fe8412911f 0xad2071c3d301c5 0x138a15ac65b0cc2)))) (q (q (q (w 0x144415a86070cb2 0x138e34d8a6a87a7 0x21c192846b0b8d 0x19ac3a78b36810f) (w 0x33da192ca570cce 0xfdc0044a6b8c2a 0x117c3024b9b9766 0x11ee29f847b1767)) (q (w 0x26a5ddc54d0c09 0x112c205426b84d6 0x19ac2cb8c8902fa 0x18e25e0c6bf0cce) (w 0xa7614e84a50972 0x12e64888aa3156d 0x295a31cc2690465 0x244425c8943056e))) (q (q (w 0x250e00180ea8973 0x2f025d9c4971765 0x15f45e4ca570d3a 0x10445e8c4b90dce) (w 0x2f9e1f2837697ab 0x1914321824d0c71 0x15645dd4639862e 0x29e653c890e9777)) (q (w 0x29ca5f5c3410745 0x2c044818a738d3e 0x2fb642289070a12 0x2cb25f8c5910791) (w 0x2d2c21f4bf3893e 0x1b1c3c8427b84f6 0x1e463068cf8887f 0x300663681430815))))) (q (q (q (q (w 0x13f608e86cb09f9 0x1c4a135c48704d5 0x184a243c05900ae 0x26842044713894e) (w 0x70446f4c17974e 0x1c4e23d88a90e26 0x322260fc54d1765 0x30a623d8bb30a86)) (q (w 0x31b42a08b7b1689 0x30a42d08bb30d86 0x26ec4d54c29894e 0xe460f8904985f) (w 0x1c4e3898c29120e 0x23ec1c387451111 0x1ce44f688450f1a 0x13443d789ad0f72))) (q (q (w 0x307e25c86910962 0x243c23d85a50b7d 0x30fc4804c298e26 0x2c041618c1f1852) (w 0x15342a886ff120a 0x29e447e847b0a86 0x243c35d85a113da 0x2c065d984dd0e26)) (q (w 0x11f623e8479185d 0x2ece2088c3f1689 0x31b45d98c291205 0x241c23e86050286) (w 0x11ec2d086bb1602 0x11ee389890f08be 0x218a01ec03d1815 0x2a5424247139696)))) (q (q (q (w 0x12a40a044858d86 0x19e0338c2a90c7 0xcf655b86c30679 0x290e313858d1485) (w 0x133255bc47b0b4d 0x2f12580c0cf0756 0xfec1c04b4b8d86 0x17f44f7438180c6)) (q (w 0x27be2ad89108bfb 0x2c4a145fd8bfa 0xdec1ba81209287 0x302e133809a9767) (w 0x13fc25d8b7f1775 0x144c5ea890e983f 0x211427f8c1f1206 0x14645ea45fd8bfa))) (q (q (w 0x9925eac903121e 0x290c0fe431f863e 0x1c1c4bd80bd12de 0xb423383dc983f) (w 0x119e54488f8805b 0x279a32bc0cd0cad 0x2a2632186fb0dc6 0x99222cc46f08b1)) (q (w 0x2142122c317048a 0x13c416c426598e6 0x1b240fb89b70bca 0x214c064887688df) (w 0x23a4dbc90709e3 0x100448a408f8b9e 0x131437244018d92 0x30a61bf80b68dcb)))))))) (q (q (q (q (q (q (q (w 0x7ec375826905b1 0xc5c61442698d92 0xa842d786c905b2 0x19e411380110d56) (w 0x2d605a84c3097e 0x11941ee8c850025 0x2dc15c85c90b8a 0x1435585af0d92)) (q (w 0x131426184bf0cf2 0x2dc16880b4816f 0x2d45548682816b 0x1aac36485af0542) (w 0x2d6113822b0022 0x1a0c64386e10025 0xaf407080b114a2 0x17242e28465049a))) (q (q (w 0x1b240fd823303c6 0x4435582a10b5e 0x1bdc34140b7816a 0xa8405780b105b2) (w 0x16bc05b85e10d56 0x93415e40b78d92 0x8ae35581e30b8a 0x4405a80b706fa)) (q (w 0x2ce205ac2a10b5e 0x112415e8233098e 0x17142048a510c1e 0x1aac00181e509be) (w 0x1bac0e481ff0762 0x16bc36485e10bbe 0xeba05bc0b50542 0x17240178a510802)))) (q (q (q (w 0xa842d781e30456 0x2e2a017c0b50d56 0x208c02782d90642 0xa842d786c903fe) (w 0x1e8a115c0b50d56 0x2d411582b986b2 0x22115c02f0466 0xc6c31186830a82)) (q (w 0x172452883d9057a 0x8cc11581e509be 0x1aac15085af0d92 0x1022115c02f016e) (w 0x208c02783b109be 0x8ac0fd863104d2 0x2dc05a82a10b5e 0x2de2e785b319f6))) (q (q (w 0x30ca049cb110125 0x2e4c007422b8d56 0xc8434184bd0aca 0x1774204804f05b2) (w 0x8ac11986ab0542 0x2dc04985af0a92 0xeba027c6230d92 0x1e8a134c5c915de)) (q (w 0x7fc13481e518ae 0x1aac05a804f0bc6 0x1b2405b80930b5e 0xec40f28268809f) (w 0x16bc2f085df03fe 0x2dc04980b50d56 0x137c15c41ff8d92 0x24c0ff804f0802))))) (q (q (q (q (w 0x2d42d786c9016e 0x9a40ee8ccc809f 0x24e35585af016a 0x24c00382dd0f45) (w 0x101c48a4093816a 0x188c00440b78d92 0x17220ffc3af07b2 0x8cc55f81ff199a)) (q (w 0x177c43e81fb005e 0xa8436485e318ae 0x2dc04980b50d56 0x22ca0fdc5af009e) (w 0x17241ec8009157e 0x1b2401783b103ca 0x24c05a86ab0542 0x7ec20185af016e))) (q (q (w 0x13bc629402f809e 0xff40178007038e 0x13c05b809303f6 0x2a2a017c6ab0b5e) (w 0x144c4b0404f8982 0x24e2a98985102a 0x2d6428803110a5 0xac43fc8afb1279)) (q (w 0x12c430340b78d1a 0x25e4018898483cb 0x15342ac809883f7 0xec41d7842e83ff) (w 0xfd413e81f284d3 0x9f60648c7083e7 0xa8645881c111c5 0x193c0928bb3166d)))) (q (q (q (w 0x13fc00680110976 0x2304288864e8573 0xc3446642b98572 0x27145c488a885b3) (w 0x1b3c40287730637 0xc3446683218bda 0xd6607b868b0d66 0x311a18dc0f70635)) (q (w 0x297458b8b0b073a 0x233418d89af0ffa 0x193c1ac87a7174a 0x1c00883650d16) (w 0xdec44281cd001a 0xae41ba88ad0d66 0x9d4609831a86b3 0x7345d28b1106fb))) (q (q (w 0x11cc46e86870d66 0x3dc359832087b3 0x22f434382d90643 0xb6623983d911ba) (w 0x179c36783e51185 0x33ec36086210bde 0x7340e48321119a 0x2f446e86870d66)) (q (w 0x2c44186837c839b 0x237434381cd0f4e 0x4416c88c5017a 0x193c359800d000e) (w 0xdec44283651456 0x7361ba8379115a 0xbbc4a980d11151 0x231432788a50636)))))) (q (q (q (q (q (w 0xd940e6868b06b2 0x22b4359837b110a 0x1f420e6c37506f2 0x142c51587a70926) (w 0xae446285030a0e 0x1c00681cd09fe 0x2d320e6c3790022 0x1f2446084bb16fe)) (q (w 0x4427f850b0a22 0x2bca15cc00d000e 0x30ba16cc8b10d4a 0x1474566862707ee) (w 0x12bc268431b8afa 0x2ad445343219272 0x29743ff8a0f0572 0xc3446686af0d16))) (q (q (w 0xcb418d801486b3 0xc8435388a906b2 0xe3c52e87ff141e 0x1b6c59487c90d86) (w 0x1a2c4ef88dd0062 0x1abc15c82d91182 0x1c008830d119a 0xae653b88b1001a)) (q (w 0xc843518c431191 0x2ca434588bd0a26 0x23342be8c8885b3 0xc863458a5d0d5e) (w 0x1ffc190830d071d 0x11cc46082d9141e 0x1b6c05e87c90d86 0xb6600680070022)))) (q (q (q (w 0xc862f785ed19f5 0x1abc2d6894f06ed 0xae416c8ae886b3 0xb1215cca771162) (w 0x1b0c59343778ba6 0x2da425a8a2886fb 0x1643a187470e1a 0x2c04267438f80ae)) (q (w 0x15342ac880887b3 0x141457e82c487eb 0x2e02200c4b101fe 0x346453b44078d16) (w 0x11ce34d8a0488cb 0x1ea0fec55b03f9 0x494049407b8482 0x9060db8ae48127))) (q (q (w 0x2dea249c6e11311 0x14745a444c58982 0x150625d8b6c898f 0x29d223ec58d08f9) (w 0x1a544e445498bde 0x178e36285fa8bbb 0x18e22f3c68b14b9 0x163461745fb848a)) (q (w 0x7ce01f81f28c63 0x28b231cc5111971 0x1ad422c46a5889e 0x18b6305862c88b3) (w 0xa72084c3bd0211 0x1ad421d429d8d72 0x1bae34587808877 0x293237bc9a114c5))))) (q (q (q (q (w 0x1adc01e47818d16 0x10e0e58042807b 0x5fa265c0fb0995 0x63c03b417f874e) (w 0x63e590840c80ef 0x21d3c50512a5 0x17b44cc4001837a 0x17a44c847a392da)) (q (w 0x129c5cf48239332 0x24642f6892090fb 0x1dd423a81f2910b 0x34448841f38f1a) (w 0x1ef40f9477590be 0x1c7c07f85030962 0xa541d382cb0592 0x1b3420386b101a2))) (q (q (w 0x7ce07f85030962 0x1ac431c80d909d1 0x1ef439985030962 0x22045e38ac881b3) (w 0x1c1c5e38aca8c73 0xaf4177830d0c72 0x10c01880bb0196 0x26342d784df0456)) (q (w 0x1e32021c6ab03ba 0x702459c913148a 0x22cc3838745029a 0x1ebc39c89ad061a) (w 0xc402184d30f72 0x140c25886cd080e 0xbbc4c683b7005e 0x321c2bc880e805f)))) (q (q (q (w 0x29dc50e87070382 0x7745ed82ef005e 0x1dea017c5af0062 0x10e23281c1190e) (w 0x4c0a6c5790381 0x13d41d6826907f2 0x10c299806f086a 0x10e23285af17b6)) (q (w 0x9a65cf820719dd 0x9a2021c4a70086 0x2ab43024269894e 0xf940f5856f029e) (w 0x33bc0e08c87029a 0x140c1868b51174e 0x2f6c021802f0b5e 0xa14561402f84d2))) (q (q (w 0x5360db8a328087 0x2fcc19f834d0049 0x1e42012c28f034e 0xec45d341a7879a) (w 0x9a6009800f0012 0xa3e18685af190e 0x18fc2f0825b0401 0xd3614a8606867f)) (q (w 0x69c3328621067d 0x16bc253828f0c1a 0x18344e7402f805e 0xbc3648c8504d2) (w 0xbe18685af094e 0x181a0d3c6e10939 0x69c017428f856a 0xc9c67a83a2805f))))))) (q (q (q (w 0xbbc16188690686 0xa2c322860f06f2 0x1b34203886510ce 0x49425385030962) (w 0x116c4de42b581fe 0xdb40b0821d0dda 0x1dfc00b81490922 0x1f344bb873b0f3a)) (q (w 0x2b141db87c50f8e 0x10b42ba82c5094a 0xf9423a85d30ba2 0x26b4378878d00a6) (w 0x6343b987390e7e 0x1ee43d787b5032e 0x7c4065880115c2 0x1b3420386b1056a))) (w 0x104401c85030962 0x5e38380ff094e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421969742839399216664811600057862973464582),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,20919983671914910088899076240311548943959633354777),(12,10330573015638421454853),(15,51177630844841242047513453179290402822),(18,38053370618251009883416923109284110481),(22,116561655931021),(23,8523427196877520166997),(24,16979255381),(26,56497869158021764018586198781859143700),(28,66527433515093),(30,886458763716739102561779728391),(32,128450951049373550557331463),(33,125908041605293),(36,69519986937905258561773718),(38,9076770979996205637767),(39,76473634987712128990503090),(46,21763099804354644795244548),(51,7785431311701242953865),(59,47189743978921096183509524786616369169),(60,98960341893144),(61,1207024624592855044),(63,7563957791726800871560),(67,8449383495065305981060),(69,389300641935207681905832873525591345864708),(70,38219645829515324900525405569062936712),(71,7261357684284088551168453196193858),(73,1117010368754556953),(74,1121531560567930952),(76,119860593524904),(78,51081027056884454653599809),(82,118761148981408),(85,139102852333736),(86,126033542186047456325828627),(89,1491011),(90,1139528367697231896),(91,762647233610682323346215288868),(92,13490323631),(94,2072663),(99,110513871986841),(108,69124075019724322560834061239947829270),(109,1031441426146336915),(110,968373436358566035),(113,73752444949314405024342149),(114,9150287705672744869909),(120,38091680010454678985385205563958033159607415906310),(122,136905574113481),(126,837766849014022289),(128,1108012517094187174),(129,8486529178192438960152),(131,31133086873891925379137543),(132,126034354072504369630748708),(133,933438225492912351417312141337),(135,88520953937948),(136,118210788843673),(138,999917329071923353),(147,15827450544176243048456),(158,933438225492912351417513467929),(160,118761215746193),(161,9076798003793396162695),(163,2150128559605231334346751075393563),(166,122059281146009),(167,981897982156128310),(168,75566940334682259801432116),(169,1035953269896061033),(170,139103590695108),(171,13893181616),(173,127007553233065),(175,257522057164172478927826354196),(178,14027448510),(179,103366958029716727928602697),(184,84628312650749450949697556),(185,841892318282209901978952572948),(186,3481957),(187,37728467963985938915418041148739026955659360018454),(188,11363757332347545362452),(190,9076798002144061571207),(191,51177306289150289321057413483997577222),(195,62871780364728738858016904),(196,67103020796430335752716433),(199,4665489062412840605506578630721670),(200,756690509506453525),(211,1892571),(214,6715299436706505596949),(222,548888),(223,139102516789416),(224,127008492560546),(225,1121518367436087446),(226,122060287451281),(230,106115691282553),(232,11363649248705133297709),(234,1315079681447600132),(235,1315106069726666756),(239,73752924623188422783451269),(242,37782178881774034973245469),(243,810742502202318980),(244,564555066070044689668406050948),(248,102763306898245296610058265),(249,299612320325578513949441564697),(252,125908377215112),(253,1139547059529613432),(254,16980230228),(255,14295875752),(256,74357719596934550942761128),(257,1040457422299799716),(258,1035927981531652230),(268,756690507694350397),(269,125907236135076),(271,136905708314825),(272,307041168638452088749129244700),(276,1071976571437711533),(277,125909249466541),(278,68623504908040331697814292930874253321),(280,4827785440566825450830532121403400),(281,102266259734690),(285,8486529193585601749044),(287,1099004218327802025),(288,118211460210841),(290,105016045478050),(291,1067459227310989472),(292,864774699728445464),(297,812120101089529243770447527941),(300,569517707961677439213285941417),(303,118211594494150),(305,262470492295739760873408970758),(306,9150539907249797234761),(308,8523427206229074215074),(309,131402243891334),(314,1035953269560516713),(316,2150158272886700134584116373004294),(317,1139536612759576738),(318,84628054238687739957616648),(319,72241804197143180798927044),(324,110512261292185),(327,37782916756040584928862237),(334,36876517584271886373928979),(335,6715425574331791884309),(336,127008492748864),(342,102761941677043808547020837),(343,1387141674136010772),(347,136905640345652),(348,12886237305),(352,84628054328779523714351121),(353,810733705034899477),(354,1396149973036613654),(358,819741999438700567),(359,6235476935654773530676),(361,1126035161672507543),(364,1139520667827249177),(367,136353267556472),(370,125907236135081),(376,9224480044420443685023),(386,1035953272043544681),(390,1892515),(393,8486529194685113376822),(394,130870721258093759498174490),(396,11363577191111229612061),(397,118210990203037),(399,860284847150874779),(400,89618318696521),(401,15827828880634030923796),(402,136903694934199),(405,762659319474357768217977626628),(410,13872496536165005320245),(413,71335109832432208917897412),(414,16980017204),(416,869298643609600157),(417,36573216159650315363590169),(419,16711999701),(420,129756332417199),(422,37782178872765186585305117),(423,849258604979174418986444431380),(424,8412584596255299354781),(425,16979230748),(426,31058303734152935885262387139378409663627901583364),(428,906280312082334367367880622150),(429,12952993816),(430,84628054292730935486103572),(432,1135012671898681500),(433,136904701681871),(435,14905446628856175190060),(436,1121515616441270326),(439,869299742987010207),(443,93695625300299038488715286),(444,106115691282594),(446,14430150806),(447,105015642783906),(448,69218862422775455957721223),(449,1135043460841316472),(450,15973605552),(452,11363716799951167463444),(455,6896744728633213132055620796751881),(460,139102650900633),(464,972888033585143944),(466,139105000005820),(467,11474397279238576349204),(468,28715308949552778044293124),(469,32039670540121858879045636),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,107599010100150317097787465),(480,6937351638406315094647375644778527),(481,138550613057660),(482,84628054292732034997731336),(484,9076797989496120664221),(489,37783396461458491978260505),(492,56494542842842836025010933151085830150),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(499,6678505075586893078685),(504,262474421489161483201370275844),(506,136353737719928),(512,292180146544188141653834645529),(514,74357129229057803783684231),(515,136347294294101),(516,963883583378350214),(517,1035941177416278150),(518,1035945575462789254),(519,1035945575865442438),(521,118760746303684),(522,8191286724362167926943),(524,59489605733910268203474826212166672452),(525,2393542236974973494869998593818644),(526,2352977417163207221696241611227156),(529,864779643436384284),(531,232759326963799324054486687775),(532,139104932700348),(538,110514207531161),(541,257522661258232982507327111193),(542,127008291610825),(543,127008962699471),(545,923326993851793540),(546,16778715295),(547,932334193106534532),(549,16913301711),(550,986377388634980484),(551,119860593524899),(553,126034354072504369630814285),(554,119860794826885),(555,1639370194458026028),(556,886468435123296014099766976591),(562,11342733336),(563,138555176222744),(567,71939609667245170526445737),(568,20771276772418671401920975528800731144),(569,139104932913368),(571,8412526029114077519893),(573,14027227188),(574,118761685917903),(577,110514073313433),(578,9335083943823094063266),(579,14647043593583743614985),(583,126035128835749417312296977),(585,14698422455),(594,1396163716931960851),(604,136901278269492),(610,1108005919353659527),(611,127008023060676),(613,2393579375478051402244477753171975),(615,1531272257522401300),(619,1842030525603495980),(623,1031448572972146821),(624,734172511369601045),(625,139104663568484),(626,12617996333166656798742),(629,232759326963731751916120752136),(631,134155788198051),(632,7895909108658213396501),(637,972895730502197383),(638,8191322758108935544991),(653,11363739317949035880468),(658,8449581680390569533588),(669,287228385538451353318900047892),(670,107598678058758090038738980),(672,1031442526463623316),(674,16711876821),(675,9150562459340244230296),(676,99136381775375726545518600),(677,299612924825390811113144623135),(681,1117002664724062233),(683,1139528915372753055),(690,1031444175731146949),(715,1103503968993730758),(726,13208413748962578186278),(728,15436906723),(730,6896306497859711949325325142630420),(731,1022570210552941657016003649558),(735,136904097472672),(739,129757741613220),(741,139103590449315),(742,1130534362313769122),(746,84628054328779523714367505),(747,31133566493744192247373846),(748,127008962502831),(749,1026930677478531177),(750,107598382910852910686052425),(753,127006546518178),(754,130857387475110),(755,13872496543862660702233),(760,16980558031),(761,8486529200182671515712),(762,8486204919017993052181),(763,93696104744499372399779865),(764,124825391300854247923982358),(765,114362028630178),(766,968391029953339444),(767,8412616123098266935360),(769,927853685505237044),(770,981897982156111924),(771,37782178872765186451062813),(772,37480722203628425615786021),(777,8486403092796035375156),(779,103367511418528140332621849),(781,1135037413527748780),(783,92369781784606),(789,113812943798447),(790,76473081517828225705246889),(791,136349710483510),(792,1071975473000079558),(793,981897979001765912),(796,623982535295951797979557363740),(803,1396180210076278806),(804,37178453918299660875374665),(807,1335320),(808,12618126937555850543126),(810,1906764406486521671394827677384724),(811,14499438108649850052614),(817,1004420378071195782),(823,139103590703292),(850,981902930092851401),(876,136352394838070),(878,13208364209366677250121),(879,972891882211803271),(882,74357940935341589365407891),(885,299617156656046248980019052552),(888,84629271876933285769805832),(891,8781690636508113469630),(896,15973728446),(897,9298185943824139460677),(898,1108016365116547231),(900,84629271876933286239608852),(902,1751936540138848260),(903,138555176222784),(904,1121506818872549460),(905,9335083936125572989090),(906,12544240883718544859209),(907,1751958533056086060),(908,1823994134176776196),(909,812120101569158100485778120709),(910,9150485859658302169097),(911,15385107023414757572628),(912,3514653),(913,3547445),(914,4219246330294658328979492876386436),(915,126035017979635242799349786),(916,864796144030818462),(918,255041944922882352690147565590),(919,14647097636781151133702),(923,3514649),(924,3547417),(926,10268180532),(927,3547421),(928,3514655),(930,84628054391829918900232212),(932,14899601567),(933,1026930677142986857),(934,3350823),(935,137453383377047),(936,1783483730447679532),(937,11400610303493494423572),(938,1819512527466643500),(939,16711442534),(942,14942340130748496445506),(944,2531609),(945,20106967047813607907172984244184227860),(946,1121514518809403542),(948,6641476425017444212745),(949,10367592619970448998420),(953,3547447),(954,9297969744653746610197),(955,1108007568553976006),(956,105014904504479),(958,824257699197222964),(960,299617156656046248980019068948),(963,26296534901074886576562205),(964,3547457),(965,3219821),(966,103366404595866019574505497),(967,84628054391829918900232200),(969,9335052405979573805214),(970,124523196739434889154707464),(971,116560313131125),(972,3481929),(973,3514697),(975,7261830582517546880698291272990743),(976,10810269458237556883522),(977,9298194951023394496617),(978,1026900988382969956),(979,900800198816596040),(980,954843394345042004),(981,864771401797632064),(982,1134987379439861884),(984,26297272838395678129823769),(985,84628054328757533280468999),(987,3514709),(989,1135034114992898252),(991,9150233644881338966041),(992,567041827846181653771925487748),(996,963850593599782998),(997,819735405523927094),(999,1035908187637710950),(1000,684627416702812184),(1002,126034501659974905216278596),(1003,39382618891470494255621747568169001028),(1004,126033763704625420093005844),(1005,3383655),(1006,11400484168065083408392),(1007,3481959),(1008,122060287893664),(1009,515042602433362833698198765704),(1010,13893116063),(1011,93091900341310668878880793),(1012,269902968788186869195566759980),(1013,657604719426961424),(1014,4990042282019735149658621567631559),(1015,1139532763797823650),(1018,126035128849273411341033549),(1019,124826092412252981700476978),(1020,1134992872366907445),(1021,8449581680390435315848),(1024,4464535452037144559636),(1027,8377254210680557868213836144230422),(1028,1117012568181407864),(1029,900803496478711893),(1030,3416445),(1031,1135026966690889852),(1032,15348087403687419478024),(1034,900803496478711895),(1035,117658012811350),(1037,1906764406486521671394828080062484),(1039,864791192402862134),(1040,864777999537676313),(1041,9298194966416557285481),(1046,13960339632),(1047,6641530511650326749316),(1055,74357129247075501365010585),(1061,14942159953224739758086),(1062,26297272838392929216364569),(1069,981897982155882520),(1073,118760745984145),(1079,4990042282019735149658621567631494),(1080,15973785805),(1086,15503794352),(1089,113944505508479128345944084),(1090,8486403093895547002934),(1095,1108005919353659542),(1096,711649014467035166),(1105,963883583378350217),(1107,299617156656059775173943246868),(1109,65894242622850078675615876),(1111,4204025344662510786689983255386704479170797576),(1114,14966947975),(1115,31133049971391630902992921),(1116,13909241395077011767316),(1117,12618036865012607426579),(1119,954875284611965063),(1123,126034243319974085320417305),(1125,118761148645535),(1127,16980222128),(1128,1026940575633997924),(1129,117660696887350),(1130,963886881912594521),(1131,1139534964633034933),(1133,14429659281),(1139,137453383458975),(1146,7221260810945623479514783197593604),(1152,8486403092793753395252),(1163,15839584432),(1173,76473634888614243275817118),(1183,16980123831),(1184,138553766912117),(1185,810733705035423879),(1186,292180448775620523464566497305),(1187,8449559153044570308740),(1188,9298185943824139755625),(1189,118760746287240),(1190,287228385538451353318900097044),(1192,287228385649131817761157406740),(1194,103367511432038389324652566),(1196,1116972980930379896),(1198,8523427190833897873570),(1201,16980435151),(1204,36573843357952170841579545),(1211,67963718123630520544414784668303507460),(1217,2393611563733015098010211251855380),(1225,16980295843),(1226,9076901588234093125782),(1230,1108003719927685321),(1232,15504023687),(1234,103367511432038939215175702),(1235,3416421),(1236,11363577188362450542617),(1237,972895731106570438),(1238,3383639),(1239,3383607),(1240,217896187293743957622208512008),(1241,2393542236369772647757286555721750),(1242,131401304367238),(1243,7896017197252722999317),(1244,16979918932),(1245,15973728467),(1247,13490323565),(1248,118211393167520),(1249,1117002664724045849),(1250,11437512784544503603222),(1251,11437373172956055117855),(1253,999917878962176150),(1254,864777998263328798),(1256,215427259202862901175739891743),(1257,118211393167510),(1258,7969952822025367494789),(1259,93091568025196665124397081),(1260,11363568183911840456729),(1261,126456656355462),(1262,10268639296),(1264,1067469668241670228),(1265,134702322122872),(1266,1134995625105424414),(1267,102266461036706),(1268,8006697641899207491636),(1269,119305065267224),(1270,136901278507060),(1271,117110068969524),(1272,1116981226327506974),(1273,11400380605617169367072),(1274,16711360576),(1275,119308287156308),(1276,103669669072943054303297556),(1277,71335072920924164893999236),(1278,16980582616),(1279,16712122581),(1280,1062963875161890992),(1281,1040453571257319583),(1282,136905574113496),(1283,1035937327917416615),(1284,103366958002694580072947734),(1285,3088693),(1286,841868143381370440644148043801),(1287,3416405),(1288,1139544861513105604),(1289,10268180534),(1290,26599578147832373451333657),(1291,139102583586901),(1292,19275591006353661038984280737249959956),(1293,8053587992),(1294,12147228696),(1295,10268639284),(1296,968387732828512418),(1297,8191327264457543114887),(1298,118210990096519),(1299,125907571679401),(1300,102762421305909871135760404),(1303,11363739315200122454036),(1304,262470492037476332793191841836),(1305,122059280875673),(1306,7933005284632488460420),(1307,139102583947432),(1308,126456051982423),(1309,117658012532788),(1310,9335034403677772824780),(1311,13909376490421583519782),(1312,3416373),(1313,16980304079),(1315,8486484173537817460935),(1316,2793781),(1317,2924885),(1319,963858841211682880),(1320,73752924623208216073109653),(1321,139104932782281),(1322,118761215746201),(1323,16712106199),(1324,130855844028613),(1325,972891882077593760),(1327,7932987261437885997188),(1328,139102180974761),(1330,11400619296397084475414),(1331,31435871735624142365597703),(1332,1121512861085368344),(1333,112713432170669),(1334,1031448573777617060),(1335,136899398647832),(1336,609133602681357510002217107588),(1337,136905708183753),(1339,12886237208),(1340,106114952658996),(1341,1139514621721690274),(1342,11363716799950899028004),(1343,136900473200694),(1344,11437512784544503603238),(1345,1139528367697477686),(1346,136903426236500),(1347,3514711),(1348,9076870063036164284578),(1350,11437373174605322559519),(1351,8412616123095850721344),(1352,136905708314840),(1353,136902151159862),(1354,1139536612759691426),(1355,136903560536150),(1356,136903559659584),(1357,869299193499615293),(1358,127007083225174),(1359,12544308436063620866068),(1360,15973613741),(1361,16711868629),(1362,1135037963283595468),(1363,1004420928095289396),(1364,138000387637410),(1365,217903744076384856869003640854),(1367,16711983320),(1368,12544240882069076066377),(1369,810733700538114069),(1371,999917876612956212),(1372,13825712275),(1373,1135037963283333292),(1374,8191196629828961018006),(1375,74357940935341591244529842),(1376,8412616116498780954676),(1377,125908041466029),(1379,11363577185613537116185),(1382,13825761437),(1383,11363577184513824161817),(1384,972895727952068765),(1385,1878049428829929492),(1386,130856313757894),(1387,2352977417163207068572754769002516),(1388,1071986467646464175),(1389,26297272838392927807021076),(1390,1139545960554815687),(1391,1950122964242849814),(1392,287228688618555550912372457492),(1393,84628054391823321830498329),(1395,11437373174605322436639),(1397,12544308436063486115859),(1398,99139185621925386462478344),(1400,103367511405016790554009622),(1402,13490184345),(1403,12544457070244553990226),(1404,2109588500407897874208609993408520),(1407,9002984003701568995476),(1409,16980492503),(1410,15973589168),(1411,139104731250847),(1412,102763306745121808962527257),(1413,122609976574115),(1414,137455464014014),(1415,137453383458999),(1416,125908377215139),(1417,136902151045174),(1418,137455463809183),(1420,117659958976631),(1421,136353804632183),(1422,2393611561919589466091272555495446),(1423,35062649189963331958652948),(1425,118761685901472),(1426,5071080303198994971969329325924509),(1429,9298122900031526633561),(1430,125908041703600),(1431,15973556400),(1432,4990042282019698233650276585357446),(1433,118761685827734),(1434,15237542093418975084594),(1435,118761685926038),(1437,792721505079361672),(1438,118211594469526),(1439,13208332683068834390054),(1440,127006546469026),(1441,118760746303624),(1442,1035942826683719814),(1443,130855843733671),(1445,999917327729655970),(1446,14295875747),(1447,2454463747326441687233242046128153),(1449,1108007566875918498),(1450,12544240880419002884121),(1451,9297978755151536250903),(1452,9261364533069014925476),(1453,9076797979051431313567),(1454,16711999717),(1455,26599504284276740992450580),(1456,26599504284276740992434184),(1457,1121518367436062918),(1458,3456759802610970293228846808983953707041439748),(1459,1108007565667877023),(1460,14942245541958624911366),(1461,8449545647194900054152),(1463,11437512784544503373843),(1464,139103120842942),(1465,106115690315806),(1466,2352977417162469306897847113949204),(1467,9076770979996205965447),(1468,139102650900639),(1470,71637267500358471861739718),(1471,972895731106570441),(1473,981897982156210240),(1474,136347764326487),(1475,93696104730988573316341785),(1478,103065280049201673126322246),(1479,139104597016749),(1480,139102046814260),(1481,1099004218328064196),(1482,69521425955104535510311072),(1483,113643491687322915667615769),(1484,972894630655205523),(1485,8043748802220925706402),(1486,2454463750953809558968432324689928),(1487,15503851696),(1488,107598678076773038438522948),(1489,15503966398),(1491,15504023750),(1492,108312969494662),(1493,113945243463828613469216836),(1494,139104865599608),(1495,139104597156028),(1496,7637744768021773295756),(1498,74357129129967615590285472),(1499,855784546461073558),(1500,135255434215590),(1501,117111814258740),(1502,981902380337037398),(1503,26297272815874931079487513),(1504,623997044472034208108292792520),(1505,12544308437712955416644),(1506,1108007567077245090),(1507,13490315433),(1508,9298280531517117227208),(1509,337586362672664088970976377126989435445268),(1510,1126035161672704199),(1511,2150158272886700134584118252052486),(1512,9187451444437791965236),(1513,16712114407),(1514,7933059328378980466740),(1515,1130538762374013094),(1516,1108016365720813766),(1517,125907840344228),(1518,74357129111948267533623453),(1519,217897093988108668594492219400),(1520,981901280825409620),(1521,2352977417162469306897847113981977),(1522,106115355779234),(1523,108206203191135883687157861),(1524,7969930301278451204229),(1525,58337681351883070110957725),(1526,75264709032964217729916980),(1527,68916741666351189388239046),(1528,9076766464298729070749),(1529,125907840344240),(1530,9076870055336495800465),(1531,6678518580888015708305),(1532,137455463686303),(1533,16712106200),(1534,7895918079571503816727),(1535,102763306749625409193877529),(1536,609136020754375712235035672776),(1537,15503769766),(1538,93696104744499372198453273),(1539,569507430690105025281710424198),(1540,11437445232199360462895),(1541,927846537203146886),(1542,136354408792184),(1543,11437274089914821238809),(1544,12544240882069075599365),(1546,1076486768202145926),(1547,1040457422366949576),(1548,972891332455694495),(1549,1035950524204638342),(1550,9187451443338951557268),(1551,116556353404993),(1552,138549740380225),(1553,76171108312835801694470316),(1554,14020088509751603388476),(1555,15827828879534317928468),(1558,12544321962255732875284),(1560,1035937876733272169),(1562,1099008066954502308),(1564,16712106185),(1566,15839338672),(1567,16711999704),(1568,16711999577),(1569,12544240882069075992596),(1570,122060287844512),(1571,122060220735648),(1572,93698872323617310477033496),(1573,999917878961954963),(1574,3088695),(1576,93696104730988573517668377),(1577,604183958513321708272353575044),(1578,9224480048821309071494),(1580,14899863742),(1581,106115489988767),(1582,1032478869355378396349382189109),(1584,1076477972511776935),(1585,13872496543862660726837),(1588,135805055565988),(1590,120411020517574),(1591,954873083440341017),(1593,1117009261793714201),(1594,12655011434998635757656),(1595,136902687842461),(1596,2454463750953809558968432324689940),(1597,73752924452054386326446228),(1598,8191327264457945768071),(1599,7822122094977765023765),(1600,1695934),(1601,108207678930658481849253958),(1602,1108012517094449353),(1604,16779108574),(1605,954848886466486293),(1606,1130525566757953671),(1611,11363577191111095369757),(1612,16980582615),(1613,12581062299975925776413),(1614,16980304062),(1616,11437373172956055117849),(1617,14430052512),(1618,16711999714),(1621,26599504347345279731015709),(1622,13893091487),(1623,130856783372447),(1624,93091900179186579986096153),(1626,84628054139606348796665864),(1630,15385107023414757572676),(1631,32038895686789422534418462),(1633,118760745984153),(1634,16711852233),(1635,15503646879),(1636,137454927274174),(1637,954875284611965077),(1641,1139523417814671522),(1642,136902150914072),(1643,113262583849024),(1647,139103590449316),(1650,1117012568382734456),(1654,8191219099442209849368),(1655,15504023718),(1656,137453853221047),(1662,1121518366965891225),(1663,869291495843684413),(1665,139103724642466),(1668,1035947774888738918),(1675,139103590695076),(1677,981897982156275784),(1685,960734561463297070718536327172),(1686,106114214813750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d444d837b0049 0x2b840c58197031a 0x21ec2fa81f31216 0x101c2a88017119a) (w 0x104428184b10d9a 0x2cc29c802f094e 0x21a012c0ff024a 0x2a40ee860f07aa)) (q (w 0x23f41f28645085a 0x1f9c3c6828d00da 0x65c39189ad1056 0x2b843dc87af0316) (w 0x101c43681f10196 0x3fc28184b10d9a 0x1b342038ae0810f 0x52607f85030962))) (q (q (w 0x19fc151822b0465 0x15440434161857a 0x129c383802511c6 0xbd41a688fc804b) (w 0x21e4248ced11c6 0x180414782ef1089 0x20ec421828b0c8a 0x15e4253814d0aa2)) (q (w 0x7cc383808683e7 0x104428184b1004a 0x2d5c58e40258af2 0x120c14483e5076e) (w 0x7ce2588031086a 0x2b9c1c980190751 0xa5448882ef127a 0xfcc16282cb094a)))) (q (q (q (w 0x26b42db878d0ba6 0x1ee43d787730e72 0x87607f88f90d62 0x18e435581dd02c1) (w 0x237405d80cb0eea 0x874268816190be 0x23e45e381f310be 0xc435880251332)) (q (w 0x140c25886cd080e 0x9629c802f0072 0xbbc300828f11f5 0x1544145886b0c8a) (w 0x140c25887071226 0x23840188927094e 0x30844714025804a 0xdfc3078c3d0502))) (q (q (w 0x1b842bc86ff0572 0xc401286c50926 0x8761bf8b52804b 0x189c40783cd05ca) (w 0xa2636288dd1512 0x83e5ed820f17e5 0x129c1448581101e 0xa2601888f9004a)) (q (w 0x20841b2837715b5 0xa2c1468701082a 0x3fc0ab86270b02 0xd0c1c88ca0856b) (w 0x7741458911127a 0xad44078bdb17e6 0x7cc42f8161074e 0x23e41448927178e))))) (q (q (q (q (w 0xc435888dd1332 0xe428186cd080e 0x23f20b0c025005e 0x1f0c3838723158e) (w 0x92428184b10f1a 0x84421683e5103e 0x7740e783cd0516 0x55c42d41f397b6)) (q (w 0x34438f80d88513 0x3fc1d782ef0c0a 0x4c004800f1706 0x101c0ab844f029e) (w 0x9428184b10d9a 0x58438384a717e6 0x3660128bf30512 0x26cc05d8c7b11f9))) (q (q (w 0xc7433288210292 0x2a2420a83650bf6 0x160407f89e70e02 0x2e0c48988b10c4e) (w 0x140c35887071092 0x7cc146828b004a 0x36606c84a702c2 0x2620a4c39b0e01)) (q (w 0x5220a7c5810ac2 0x158404c81570c4e 0x238c0128017029e 0x58401788f10e0e) (w 0x2641b28c58802f 0x53c0f785610802 0x219c01080c106aa 0x283c0f88bc309a2)))) (q (q (q (w 0x101c35884e90f7a 0x9428184b10d9a 0xbc47888f301fe 0x10dc21c84110b66) (w 0x262010c161002e 0x185c44385610fca 0x33c1aa87af135a 0x10e442188f30322)) (q (w 0x2dac04c4149886e 0x221c37887e500a6 0x20043dc85710e72 0xfcc14e814909a2) (w 0x841f285d30ba2 0x1c1c47180170daa 0x238442188f101fe 0x1b3420386b101b2))) (q (q (w 0x104401c85030962 0x9401785b3094e 0x87200bc0b302c2 0x2f6c04c40218d8a) (w 0x30f431382810486 0x366253860f1542 0x844528d2d0571 0x2eda0a4c2bf01b2)) (q (w 0x48c21682a7041a 0x2460d83af0466 0x161445a844f0026 0x364253820f0b02) (w 0xdfa091cbc70292 0x9fa0a7c1cd0572 0xf34306863b0b2a 0x16040a781230132)))))) (q (q (q (q (q (w 0x129c26e80d90292 0x5e00b8025005e 0x53404381491225 0xcea043c1250822) (w 0x26206cc3cd0c1a 0x11fc5c141238b02 0x36409180c7086a 0x12c426e8707010e)) (q (w 0x9401784a70a06 0x5e00b853302c2 0x112a012c7071269 0xe8a017c0170062) (w 0x242a043c1b306a2 0x21c43d83d305de 0x208c13a861506f2 0x180406381030062))) (q (q (w 0x5c0a9828b0c8a 0x2b5a043c4a70072 0x226c2a8887b0bea 0x9341718c5b059a) (w 0xbc0438d090c36 0x140c25886cd080e 0x191406381030062 0xe40a9828b094e)) (q (w 0xbbc11d402f802e 0x40c018882307a6 0xa2c3228601018e 0xe4253801702a6) (w 0xe9c67f82c8810f 0x242407f82950686 0xb8c177831308ee 0x17a404388790366)))) (q (q (q (w 0x31c1458103005e 0x54c36684070d62 0x17ca017c0170072 0xe4411802f0e0e) (w 0x238a017c0170062 0x23e43838b9f1682 0x31e52c8aa4810f 0xc3404384830c42)) (q (w 0x2d045cf4087894e 0x2104383884901b3 0x129c018808710be 0x18ea043c02f002e) (w 0xc43108aa508d2 0x5e0178017094e 0x19dc554825b0bc1 0x17bc468402f8d82))) (q (q (w 0x125c2508d1b04d2 0x89431081a71542 0x276c16b86fe8207 0x1b842bc8217040a) (w 0xf7400180090056 0x76c32284970942 0xc14140860f05ca 0x40e11181031862)) (q (w 0x92091c3211179 0x34242508b2d0516 0x30c418280259332 0x11bc37b85da8293) (w 0x1c1c496414d8c42 0x346c2508b2d0516 0x5240b0c5ed12da 0x15e40a68c31060a))))) (q (q (q (q (w 0x1374010814f0b02 0x5c08181230062 0xe20a4c4c90072 0x9400b803102c2) (w 0xc401c8c31060a 0x1c1c2ff4025802e 0x305c4a48abb1682 0x16042bc80250c42)) (q (w 0x40c091803109ba 0x962648039002e 0x1c042ed85d91551 0x48c31081c11912) (w 0x18341038c52829b 0x17220a7c63b0c86 0x53c25083dd0412 0xc37d86650ce2))) (q (q (w 0x132413082051552 0x354430414f8e02 0x26bc3db89c709a2 0x154405b875f0ece) (w 0x12c436684070062 0x217a05bc2950a06 0x184a0b0c1af0492 0x7c60e781dd016e)) (q (w 0xf7437086fb18d2 0x30c424b84a1001e 0x5240a68885060a 0x1c043bc81cd06ca) (w 0x5c0818123004a 0x7ce00184c90072 0x5a2103c753145d 0x81c05d80d102c2)))) (q (q (q (w 0x2d5a0b0c4c90ada 0x5a616489c7139a 0x77430980b702c1 0xf7404285c9039e) (w 0xa3418f86650ce2 0x190c54485fb0c1a 0xc400181f30c76 0x140c25886cd080e)) (q (w 0x53444283051862 0x1de40e683650292 0x40c09180250e02 0x2162648039002e) (w 0x2de68485ed1a35 0x190c133828d012d 0x30c204bc4970912 0x2dc442830503e2))) (q (q (w 0x5a20b0c039002e 0xa5426687b90ee6 0x77c12282bd0c26 0x172452883b707ba) (w 0x199433881610cea 0x25c05b86e10df6 0x53c042840d10e2 0x1c041b281cd0ef2)) (q (w 0x101c01886b109ba 0x48c28184b10d9a 0x53444283051862 0x5242648103004a) (w 0x21ea042c039002e 0x228204bc8730bda 0xc43fc870712a2 0x53e06a86cd080e))))))) (q (q (q (q (q (q (w 0x25c0a786071279 0x140c25880310072 0x1c1c42f414f852a 0x169c0c58709143a) (w 0x1ce466585c70c6a 0x2ec29b84d10f72 0x184c35582bd05ea 0xc426e8551029e)) (q (w 0x140c25886cd080e 0x52444283051862 0x940a68627016e 0xc7418b8779039a) (w 0x40c04286290466 0xe400b81230992 0xd940e6877902c2 0x21431381230292))) (q (q (w 0x13240818025029a 0x25a0a7c039002e 0x184c2a8820701aa 0x1b3420381cf03ba) (w 0xc1461885030962 0x189c05b8149110a 0x1324081814d010a 0x2de01c8017004a)) (q (w 0xac31b8003180d 0x2dc63485c507ba 0x53c5a986650ce2 0xc1461881490246) (w 0x13240818025029a 0x21431480170072 0x184c06a8206810b 0x25c2e381cf03ba)))) (q (q (q (w 0x214306856108c6 0x5346188305110a 0x13240818149004a 0x140c25886cd080e) (w 0x176a00bc0170072 0xf3435240258516 0xe6263843f087a 0x2164be803112e1)) (q (w 0x16f204bc5090581 0x46459840b7846e 0x24c2005c6cb0016 0x52649d892f002e) (w 0x536349833913ad 0x53e188830f0591 0x1a8c3058b590749 0x1a2c28686ce82c3))) (q (q (w 0x12642518d1a82d3 0x1b0c2be817c83bf 0x12c42828ae083e3 0x81e05e897e83e7) (w 0x23e2104c0bd1101 0x1fe44d4420d817a 0x4843b68ab91482 0x16fc35b817b0592)) (q (w 0xff41b280ef1332 0x2cdc0be899d12f6 0x19ac34f85970dfe 0xafc2be8a570cce) (w 0x147c14a86bf024a 0x1edc3298a2882fb 0x26a43b68767138a 0x3bc06888c70a1e))))) (q (q (q (q (w 0x2cdc4c8897b06ca 0x19ac34e869f0dfe 0x147c2be86bb0cce 0x295a107c96d14ae) (w 0xd944d9421d8cd6 0x2664380818b0d6e 0x11e420184810b4e 0x158440742438afa)) (q (w 0x143c12182498aa2 0x2cdc077820f0ff2 0x25b410e8b630a3e 0x15744bd421d8afa) (w 0x5f410787f9043a 0x49e093876682fb 0x2dd20bec17d0e1d 0x5f4493420f86ca))) (q (q (w 0x19ac15b8b370e9e 0x5f6233851f14ae 0x5f60be866714ad 0x15b210ec51f0649) (w 0x147c35f81c3111e 0x90e22f85a68387 0x93625889f91411 0x24f212dc7ed0b2d)) (q (w 0x2b4c3b6426785fa 0x12c42808a2884d3 0x220463b896c853b 0x25145df85eb1142) (w 0x141449e8927013a 0x267c23382fd05d6 0x1a744c882b711f2 0x261c35a869f12f6)))) (q (q (q (w 0x5dc3d742a782fa 0x1dd4191829d0ee2 0x25b4595830110be 0x278c34286690cca) (w 0x12c434e89910d9a 0xadc14a869f12f6 0x9220bbc9870d72 0x251445081a31832)) (q (w 0x119c5df85051102 0x1ae40bb853104ce 0xa9c4cc82eb124e 0xadc47c817d130e) (w 0x22820bbc69f12f6 0x3fc07b89870eca 0x23e423382eb124e 0x5de0bb80ef0cd6))) (q (q (w 0x1a6412684170255 0x217c17b89110eea 0x12c450487c30e72 0x20e2124c96d12f6) (w 0x14a45fd426780b6 0xad60bb897b054f 0x7020bbc1771871 0x5dc12489990b0a)) (q (w 0x141404e89451142 0x3fc35c82b50992 0x2444493817d130e 0xbf417b82eb127a) (w 0x267c47c84670602 0x118c5f7417791ba 0x296c4a5417d8856 0xad628287448493)))))) (q (q (q (q (q (w 0x268a15bc53110c5 0x73216bc177002e 0xa2c48b895d0c1e 0x1b842c586fe85cb) (w 0xa4612e8290861b 0x134425984b504c5 0x130c59b4263899e 0x9e2187c521021a)) (q (w 0x9e62d583ef0776 0x241448789e90a89 0x93c235861a8623 0x1fc41ac87e8849f) (w 0x161444443138eba 0xc5e0c58195156e 0x22a461f85950381 0x8fc2c28b52863b))) (q (q (w 0x54434e88890cee 0x1004484836506d6 0xc7448589010bd6 0x23ec35c88a90822) (w 0x1aec4ff8905059e 0x24343668a7911fa 0xf940298b42847f 0x199c0a884011362)) (q (w 0x240c2988bfb062e 0x3fc4ff8905047e 0x1aec5f688fb0d72 0x4943668a7911fa) (w 0xb2211fc8df09ba 0x1ae44d789ad15e2 0x14142848310863f 0xc464f688450d9a)))) (q (q (q (w 0x30f2153c69f054d 0x2d0c5be8321842a 0x2404298821f094e 0xc961f282a70b9e) (w 0x1884601859b168d 0xc9448581c1187e 0xc9635d88a907ca 0x190c59686270c05)) (q (w 0x1754413828d095a 0x17ac584890910d2 0x23f448682cf0972 0x1ce407f86cd14f2) (w 0xc7448587bd141e 0xc44192878d0f86 0x211415389050962 0xe5a167c8fb13da))) (q (q (w 0xa6c3aa833104e2 0x2da4060805d0592 0x2b6c096801902a2 0x14c45fd83170cce) (w 0x7bc0f682cf1206 0x1dcc39c831d1216 0x1e343e1823f0f12 0x3fc35c86bb064a)) (q (w 0x12e447f890d11f6 0x21143668a7911fa 0x2414258831113da 0x3f200cc2eb054e) (w 0x6446f405d850e 0x1a742408aa48033 0x30628f8a570b2e 0x181207ec6670df5))))) (q (q (q (q (w 0x12e437385510182 0x30600c8907154e 0x11242b68a7317a9 0x1afc25c86e70d9a) (w 0x4b60608019120e 0x6ec30d828d1879 0x1bfc5e0817b0e52 0x237c52b869d05d6)) (q (w 0x70c09686050a86 0x1b9c5538ab70182 0x27b43668a790972 0x64483851f0d7e) (w 0x11a4190894a8183 0x30428f812d88c6 0x147c5e88019120e 0x295a00cc019120e))) (q (q (w 0x19ac12d40c18d3a 0x11ec00c88de82a3 0x70e5b487548033 0x2422a806917d1) (w 0x30fc2058c6c847f 0xa4536425b8892 0x305a167c67d128e 0xcf4488431186c6)) (q (w 0xc5e00c890f0e0e 0x18fa18ec02d04a1 0x17f448343218c1e 0x237c18b877c864b) (w 0xcf65dd89048677 0x23f219fc0f909c9 0x1da42104317862e 0x1804320848b095a)))) (q (q (q (w 0x14444848ac10bba 0xd0e4818019121e 0x106418982791885 0x243456085dd0e2a) (w 0xcec47d86b311fe 0x24242d589030776 0x6448786131216 0x2d2c11a844b067a)) (q (w 0x1b9c18b857d1152 0x22a45a582851586 0x1e5a13cc3170afa 0x64487868713de) (w 0x142c19289048627 0xc9600c890f0a22 0x16043808aa106f1 0x22a423d8bbb0c4e))) (q (q (w 0x2f9c0be433d862e 0x2cbc513861d1212 0xcec47d86b30a3a 0x243c4828017120e) (w 0x11ec18b828b0032 0x2e4413c8910869b 0x269c507847b0c4e 0xd34401879b0ffe)) (q (w 0xc9436787fd0fb6 0xcec47d86b30626 0x22a45a581c11216 0x243c00b89070afa) (w 0xc5c48288df0032 0xc841a14279867a 0x1f6c3cd834d04f2 0x1ffc3fe8803134e)))))))) (q (q (q (q (q (q (q (w 0xcec47d86b30d9e 0xa2c5a583250626 0x241c2be81c11216 0x22a400c890f002e) (w 0xc5c19e890511be 0x289c11d427988f6 0x70418b8b4b0206 0x241400b89070afa)) (q (w 0x9e44548019121e 0x2cb200cc33d11be 0x3ec3d9423b8942 0x6403c427984c6) (w 0x2e7200cc317071a 0x2e6a03cc05b0326 0x16043f04313889e 0x23b218bc559177a))) (q (q (w 0x29451e432585f6 0x160451e40a58a9e 0x153c46a855f1466 0x24c438389870ab6) (w 0x16045de433b864a 0x15642d3854d067b 0x1b3404984ff094e 0xcec429851112de)) (q (w 0xd0e2ad89868677 0xd941bd8b87112d 0xd462a78bbc869b 0x13242a7855f1479) (w 0x2a54506435583fa 0x158c0b28a0f10ee 0x14dc0b485a70ffe 0xd542c0855b12de)))) (q (q (q (w 0x2c6436688c510a6 0x5961928961127e 0xd564628d0312fd 0x34445383791535) (w 0x644298a61052a 0x23b417782fb0516 0x5942ad84a712de 0x24fc58c891d118a)) (q (w 0x25845e3871282cb 0x17a42f6897d11da 0xcec462835502ca 0xd8e3138bbc82cb) (w 0x129c2a7855f0c76 0x25f44b0836d8c16 0xd21bbc5e90bda 0x11b442980cb0332))) (q (q (w 0x21dc0528bbd0a66 0x26042a785630abe 0xdb44be855b12de 0x20143ff8739141e) (w 0x156c4b7868b0d9e 0x1bd201ac3770d5e 0x1c043208665048a 0x189c24b85f10c02)) (q (w 0x25bc5de85dd0b02 0x269c2ad854f0abe 0x25f434486cf0ffe 0xddc35786db118a) (w 0x190201ac03512c2 0x189c24b8701048a 0x153c2af8bbd0b02 0x1b6c462860b074a))))) (q (q (q (q (w 0xdb62af8bbc814b 0x25fc1bfc1a712c6 0x59449880a5006a 0x56c47640358676) (w 0x35419c888282cb 0x23b41778019066a 0x25bc48e8877077a 0x17bc2a684930aa2)) (q (w 0x125c22f8961177a 0x14ac4294391894e 0x21dc2c0814d0b4e 0x15642a6855d177a) (w 0x169c59785368737 0x2ef42c0862705f6 0xce428d43a58516 0x15441d243a981aa))) (q (q (w 0x25bc1d488770ac2 0xcd440287230736 0x6448e85e9052a 0x56c17782e312fe) (w 0x23b44c383910d9a 0x1c1c498833b12fa 0x21da0adc035130e 0x18041d183d30682)) (q (w 0x289c00c8c3d06f2 0x23b4177828b178e 0xd341d14391918a 0x229c40283270ee6) (w 0x17b406882950bce 0xbbc145897f0032 0x23b435988c505ca 0x198a1a6c39112c2)))) (q (q (q (w 0x2e9c4d08ba3165e 0x8021c8c6211682 0x80636086210b5e 0x234c1a6832510a5) (w 0x14ac2a68316864b 0x24c40ad832512de 0xcec01a89870e0e 0xd362a68bbc862f)) (q (w 0x189c476828b0476 0x2ef211dc32512de 0x1c042bc858110e2 0x1e4419423b8476) (w 0x19144b084ad0bda 0x23b41728a2712fe 0x225c5f2860f01ee 0xdc41bc891d1632))) (q (q (w 0x214c11d837506f6 0x1c1c498815b062e 0x231401a89870d0e 0x28fc19a40358676) (w 0x8ee2ad896e82b7 0x64172c2ef11d9 0x1e041bb8354862f 0x6cc43b818b0196)) (q (w 0x6ac44b80f71632 0x247401a81b710a6 0x2f8a192c23b127e 0xc5a19dc6870a22) (w 0x4a43998a410fce 0x3621aac0f7062f 0x18541a64371894e 0x24c5978c3d0c4e)))))) (q (q (q (q (q (w 0xde41cf86cd06aa 0x247419d896f118a 0x6ac44b836506ea 0x293c42981b310ee) (w 0x62c1928987071a 0xb944db433b806a 0x6cc1c68a4f0676 0x15341b142e5806a)) (q (w 0x166419dc5590e02 0xd562f68078869b 0x21dc065834d12dd 0x293c42982e50366) (w 0xd521a6c035071a 0x1abc36689610126 0xbbc00c435581ee 0x21dc0c5831685df))) (q (q (w 0x225c1a680f70366 0xe3452788530356 0xc5e1928987006a 0x23b412cc4a704b1) (w 0x15e42c08bbd0796 0x13fc288896f0676 0x214c3438355062e 0x6ac44b838d149e)) (q (w 0xc944c381b91066 0x234c2e782e5006a 0x2e8c2cf8164862f 0xd4172831712fe) (w 0x1b6c2cc8c8882cb 0x1c1c2af898685cb 0xd4218bc1651262 0x27cc159433b9902)))) (q (q (q (w 0x6ea159c295065a 0x2e3c3bc828d1476 0x2ef42f886650ac6 0xc5c19d82450a9e) (w 0x24c44628707130e 0xaca1a6c03502ca 0x71418542b381aa 0x21dc159834d0522)) (q (w 0x158c5c7891d0b46 0x16042f886650d8a 0x156c4b7854f177a 0xc5c19d8365048a) (w 0xd40c588c504da 0x261c052897d0d12 0x1b340b289310e0e 0xc2e2a7836c848b))) (q (q (w 0x59449887070685 0xef45d58168862f 0x19044b088d50c02 0x16945de8627165e) (w 0x334c18b896f0a9e 0x2944be88c511da 0xb944bf83770d5e 0x1c1c4c38245006a)) (q (w 0xc5e00c81651262 0x258446a888302d1 0xb944bf83770d5e 0x24c43838987006a) (w 0xef44b7831702ca 0x261c052897d12c2 0x25bc0b289310e0e 0x1b142f8830a8677))))) (q (q (q (q (w 0x5944988707130e 0x55c11f83e28617 0x23b461e84830c22 0x179c27f88530a9e) (w 0xcec52087ff0d9e 0x1a2419680d5192e 0xddc35780a512fa 0x261c01a82e512fe)) (q (w 0x9140b289310e0e 0x2962648317052a 0x214c44b85111289 0x29443b81af0346) (w 0x261c172897f0d5e 0xd40b289310e0e 0xc2c48e823b062e 0x5944988707130e))) (q (q (w 0x2962bc833c806b 0x68e2628b77001d 0xe8a11fc5af0455 0x3282122c34b0506) (w 0x272a141c699074e 0x6162c281850b46 0xb964c382d712f5 0x32fa185c2f30031)) (q (w 0xb2c2738b3502e2 0x3fc35c8ca1066e 0x1dcc258829502f2 0x26b43dc87230e72) (w 0x1a640688a9f0f5e 0xc5e22b84ce82e3 0xcee33686671649 0x23b219ec2fd11d1)))) (q (q (q (w 0x252a1a1c8eb1546 0x129c52d8c1b008a 0x5f42df8c3f008b 0x16fc2be84a7155e) (w 0xd36153833d0a62 0x23aa1a8ca53142d 0x23aa1a8c351198a 0x5c647688e102e2)) (q (w 0x1b44333839d1619 0x5c21aac6bf0a46 0x23ac1c688ed0a0a 0xcf41a888f906aa) (w 0xcf466282e7069a 0xc2c17f8cd505fa 0x53c12a822082e3 0x10aa0a7c2cb0592))) (q (q (w 0x15f4010422187f6 0xbfe234861a84ab 0xcf62bd87770ad9 0xd3642f851112f5) (w 0x154459185610011 0xfdc19e43518366 0x31fa19ec4410892 0x29aa1aac0191566)) (q (w 0x9540048363850a 0x1b2c1a8833d0926 0xcf6003893f0a3a 0xd4635886af12fd) (w 0x23b41b6c01711d5 0x2144043885286ef 0xe6e1718376810f 0x2219ec559067a))))))) (q (q (q (q (q (q (w 0xe961ba84931902 0x22e21d3c53f0b4d 0xcf41d243ad81a2 0x21dc00b8874867b) (w 0x2ef400b8be0874b 0xdd42498c8107ab 0xebc12c809887e7 0x113c007801306e2)) (q (w 0x149c1ba84931902 0x10aa12cc33d07e6 0x47c08c8a5f0762 0xfe61d7842a87e7) (w 0x223c5cd800f0026 0x1b2c28e8a2107e6 0xfce25382e3114a 0x9621fdc88f089d))) (q (q (w 0x229212cc33d07e6 0x47c51243f385c6 0x130c28e8b36823f 0xfcc08f84430232) (w 0x25fc00b89728233 0x4642ac839a823f 0x23a208cc33d04b2 0x13ca08cc11905c6)) (q (w 0x2e8c33c8c8d031e 0xdd42be8b0f1896 0x2f419242598d96 0xcf617b88e0864b) (w 0x221cdc6e50025 0x9221f9c5610aa2 0x19dc6644249894e 0x221a1fecca50c42)))) (q (q (q (w 0x231c3998745198e 0x23b447788e918de 0x238c0bb832f01a2 0x27fc5ae8a85146e) (w 0xb9c17080190d7a 0x2f4c07a42e785d6 0xb9e10e82e701eb 0x100634d8a570169)) (q (w 0x210a201c3a70c65 0xb9e17582ed05ce 0x5dc0ca832f0ca9 0x2474541888b059a) (w 0x70428f856f0b0a 0x22b45498913187e 0x2384092829f0a1e 0x1af44ff891b0032))) (q (q (w 0xcf417380f51232 0xc04470429f85ce 0xa7e173829f108e 0x133a173c2f70031) (w 0xaf219ec7670f6e 0x2142070c2a501c2 0x1af4180840793fe 0x103618088528817)) (q (w 0x15bc2c284271079 0x29dc18088490382 0x102c14f82f70032 0x102e17e840d1882) (w 0x15c42b983ed179d 0x2cc21389d112a2 0x2206c295057e 0x2f4c52b40018076))))) (q (q (q (q (w 0xb1a205c40b082b 0x614a82c90002 0x33f2163c40b1085 0x105e04c840b88be) (w 0x10343b683b91979 0x103634884b1151a 0xb1e1638535187d 0x23aa216ccd710d9)) (q (w 0xec221ac8e9077a 0x2ff221bc3f31572 0x24455443981fe 0x86610c88f8887b) (w 0x238a22bc5930df5 0x1a8450242198432 0x3dc1e2445b8032 0x24bc0188930878b))) (q (q (w 0x11ae1b283fc88cf 0x11be00c82f711d5 0x2a84148824f0141 0x16740258b9f0c76) (w 0x188445184090b36 0x7ac2f2853108fe 0x26943e18773058a 0xff433b8c890ade)) (q (w 0x11ac5ae8ca50c42 0x1ae426e86e709fe 0x116c14f82c701fe 0x12e237801905ee) (w 0x23b2050c51f1261 0x116c02582918a3e 0xa42025c01905ee 0xbdc0258177017a)))) (q (q (q (w 0x116c294845b0032 0x10f2025c01905e6 0xbce1cd8291801e 0xe6e296851912c1) (w 0x25ba21ec36b16e9 0xe6e1cd895f0a46 0x310a22dc0bd152d 0x2f41bf446f81a2)) (q (w 0x23b21bfc4730a3e 0x2a5a239c8eb0f62 0x12b45cf4475882a 0xb0441988ed051a) (w 0x143c4d487670e6e 0xb1c14f896f01a2 0x24c419780f512c2 0x10544c3804b08ea))) (q (q (w 0x5e21a3c34706fe 0x53220ac1290ec2 0x105223ac0c90fba 0x225419c8477831a) (w 0x11ee154835510ea 0x1ca223fc37f02ed 0xbf41058abb0b0a 0x1374188837f057e)) (q (w 0xf94601862101ea 0x32843b88a8709ca 0x15bc02583fd06ca 0x3fc65286771912) (w 0xb1c1a38509053e 0x2d042cd86428417 0x19dc644820b0606 0xafc6528c3f0c42)))))) (q (q (q (q (q (w 0xa7c02582a9024a 0x82e16385cf0eae 0x11ac29d80d10129 0x82c0b8892d065e) (w 0x3d41a3847f0d26 0x1af414f82c70096 0x315402882168097 0x30f413f8b7d084a)) (q (w 0xe5c0e7826d165e 0x26bc52087830562 0x654546836b0eda 0x25625384dd052a) (w 0x2c541aa83650a75 0xcbc04a889518ee 0x2fec0bb86670d0a 0x24bc298821f13fa))) (q (q (w 0x644ff804b12be 0x2560b886bb05ee 0x335a07ac5051429 0x21b4105c21f0896) (w 0x12c430380f5125a 0x25401882d70a0a 0xbdc00c829502e2 0xa3439240958d76)) (q (w 0x1ca404d800500da 0x335c0bd81210376 0x18a437f81f1166e 0x199c335844b025a) (w 0x3042538c471512 0x22c4050857d14ae 0xc0435d8931125a 0x9fa04dc2eb02e2)))) (q (q (q (w 0x5ec26a888f076e 0xbfc37787290cb2 0x15b41368c3d0c02 0x62c0968365072e) (w 0x12c2df86ff0df6 0x1b9c34c82eb13fe 0x87c17b8019065e 0x2fec33384a70d76)) (q (w 0x1adc60240a18a62 0x15f42c2897f112e 0x15440078436853f 0x2840be8acd025a) (w 0x14c410f84a70896 0x28637386bb13fe 0x2844b0851f1791 0x1edc3c28813053e))) (q (q (w 0x1d9c5208723135e 0x26c19789a90ebe 0xa540b8804b0dce 0xbdc00c80d1012a) (w 0x295c29889608143 0x5e214fc69b13fa 0xd541b280ef14ca 0x112c21b86ff166e)) (q (w 0x165c1ff86670cd6 0x1adc2be8a570182 0x25bc1cd895f1182 0x26c050832f12e6) (w 0xa5404a829f02ee 0xbdc00c89ff0096 0xa340f440958d76 0x6ec394800500da))))) (q (q (q (q (w 0x10dc0bd812113b6 0x311c1ff8b370dfe 0x19ac333857d0b2e 0xf8c0018c54800b) (w 0x2a2413f817d025a 0xb344aa409b894e 0xd3c04d856f0b0a 0x247451c8505013a)) (q (w 0x249c333832f000a 0x2fec068891f0896 0x22b4491821f13fa 0x24641b4891b1226) (w 0x27fc180804b012a 0x5c435d82f70032 0xfc4276409585d6 0x1dc462e8a870daa))) (q (q (w 0x114406280d70eda 0x216c0828951151a 0x15bc2c28579107a 0x14429809b0962) (w 0x2154225832f0b56 0x2a4434c885f0cce 0x214420086b717f6 0x11944278a1b10b2)) (q (w 0x25442b884713d6 0xc0402586cd05d6 0x1aec17b801913fe 0x2f340a8400582e2) (w 0x2562be86670b2e 0x11042d381af0ad9 0x45c27b409b8892 0x3fc0f9409d8986)))) (q (q (q (w 0x102c24b80988143 0x15440d7858514aa 0x27444fa40c58a6a 0x23c41f580c5110e) (w 0x287c53f82950096 0xa5453f40c58d9a 0xbe443380190c0e 0xc40bb84b1018a)) (q (w 0x199c5fd40c58a02 0x2c7c07c8887088a 0x23c401881770d22 0x1112096c0d10096) (w 0x3e444380490cf6 0x2c7a024c04b01de 0x12401881770d22 0x62024c04b11e2))) (q (q (w 0x210c02480d105c2 0x147c04a8a568093 0x10440a8c6bb0096 0x1c5c69541e982e2) (w 0x7b421a83bf0ece 0xcdc555824d0646 0xb5c34880d10652 0x23ac51b84730962)) (q (w 0x3fc14a841111e6 0x27fc0f9c8ed07d6 0x142435d804b11e2 0x2c4c18588ed02e2) (w 0x7a4366838d1436 0x1afc4ca86d083d3 0x15644658098853f 0xe34443861f0a9a))))))))) (q (q (q (q (q (q (q (q (w 0x1c643a3832a8563 0xf1c0e9815e858f 0x163456e89aa82bf 0x23b425d81bf0d86) (w 0x178c61841bf817a 0x6262c9818883a7 0xb86333867909b5 0xbde2d3858103fd)) (q (w 0x1e217cc6b30ec5 0x7fa185c6b101f2 0x13fc18588870fca 0x1454476820d0d0e) (w 0x210c41281e911ee 0xe42188c4c913ee 0x74c677820104c2 0x7fa0e9cc310bb6))) (q (q (w 0x12b406c42019902 0x22940e988e90622 0x3660f488f70a2a 0x42c47083750401) (w 0x1b3c06c88f107d6 0x1ac4106868703a6 0x14544fb88ed1086 0x7a447b88a509fe)) (q (w 0xbda06cc4c911d2 0x7fa100c4ad0372 0x1e2106c2f7092e 0x30c4188c6b301ee) (w 0xac424981a711c2 0x20940df88f90d0e 0x6dc42185130402 0x23dc47480d9041a)))) (q (q (q (w 0x74c185432b83d2 0x1a1c15888a511da 0x80441281bf11f2 0x8340db88430a26) (w 0x7a447b88e901b2 0x30c4310822883a7 0x238414286b300f2 0x13cc12c8b4b01de)) (q (w 0x15f4361837d0976 0x210c289832b03a6 0x804412820d036e 0x6fc15888f90d0e) (w 0x7a447b88a501b2 0x1abc375407991d2 0x2e8c00c88f101a2 0xc44470837505b6))) (q (q (w 0x1434345805b0326 0x22945a5810311d2 0x23ac00b88ed0afa 0x36603c81e911ee) (w 0xa141ba82470c89 0x15f425688a51696 0x1e4475801711da 0x6fe0dc81e911ee)) (q (w 0x70a0e9c2450611 0x23c20e1c1ed03de 0x70c0f588ef19de 0x198414d84d11562) (w 0x74c1b28b87058a 0x20143ff8773141e 0x238435980f70bce 0x36441281b9037e))))) (q (q (q (q (w 0x143434588f311ca 0x2d2c081823511d2 0x5c476857d114a 0x1e40f488f711d6) (w 0x5640c240d9824a 0xd2c184811d0016 0xf245d1830d0cf2 0xdec47387e518b6)) (q (w 0x1b0c09280d9110e 0x22945a58285044e 0x23ac00b88ed0afa 0x2e0f488f700f2) (w 0x69c0a18b4518d9 0x90459184a10132 0x2c4218521036e 0x5c476857d0d86))) (q (q (w 0x7a447b807911d6 0x90410683768017 0x7a447b81b70a66 0xbda03cc00b094e) (w 0x328c47640d98a4e 0x129c06c88eb002e 0x2d2c021815281b3 0x64447682f90afa)) (q (w 0xdc400b868b0a22 0x46447084a7114a 0x62c03c88430822 0x3640d9838d0c3e) (w 0x10e0f488f70016 0x23ac0ff839d1901 0x23dc00580d90086 0x16d4567400b83d2)))) (q (q (q (w 0x2014391865f0cba 0x10e06887ff141e 0x14c4293836d11ed 0x96c2be841680f3) (w 0x31447681131646 0x4cc10688eb11d2 0x9240be40d98a6a 0x83406c821f094e)) (q (w 0x1aec29a8133026a 0x1414258841c81b3 0x1114476888701f2 0x6418180d1043a) (w 0x199c34286a111d6 0x7a44718bfb14e6 0xc0a089c8430d76 0x1a844768019025a))) (q (q (w 0x210c0f48bfb02a2 0x23ac089c11311d2 0x44c26e8342823b 0x27fc08e41138a3e) (w 0x114519411d8d76 0x35443381af02fa 0x129c661888712a2 0x23ac06288e9043e)) (q (w 0x2384349832f054e 0x1b3408e82ed143e 0x2f447c86bb0096 0x3160f488e311da) (w 0xcc41cb82390ddd 0xad432d829b0386 0x6544e8836b15ce 0x1ce43b987890d22)))))) (q (q (q (q (q (w 0x1e343de880d0f86 0x26208ec4b107d6 0x15442b0807d1762 0x16143a483e717ee) (w 0x219c0d8811d110e 0x283c2ea8bff104a 0x643e187bd0e72 0x23940f980ff0f1a)) (q (w 0x7a447188a511e6 0x12c402588f107d6 0x2a204cc8ed11d6 0x1d414384ad0352) (w 0x1d245ad882500a6 0x25c09781630b0a 0x3e439c873f110e 0x6645848b1f0f72))) (q (q (w 0x12443381910432 0x210c348809911c2 0x14a429a88e911d6 0x1aec06284ff00f2) (w 0x229447680bd11f2 0x7a4471804b11e2 0x15f406c829e8093 0x126024851f0226)) (q (w 0x1d62a78a430155 0x2e383800b11c5 0x23e405e807511d9 0x2e02488f70016) (w 0x1263148ad90df9 0x300203ac59116cd 0x6203cc4490b0e 0x2ae40764097854a)))) (q (q (q (w 0x2d6204cc55d07e6 0xe1c18640ab8cce 0x36623e8240818b 0x2be05880af166d) (w 0x62058c3570031 0xaf400c40ed83c2 0x3ae15480ea8227 0x62073c0e70031)) (q (w 0xaec00c40e981d2 0x4b63538018823b 0x6209ac6ad0031 0xbd400c41438d56) (w 0x56616e801882a7 0x620c2c2a906bd 0xd1400c41918546 0x6fe0ee80188373))) (q (q (w 0xc1a0e1c1e30031 0xaa40f341d38552 0x786154836083bb 0x620f1ca7b0031) (w 0x1fbc00c40dd81ba 0x7a62ab801883cf 0x620f9c9d50031 0xaa44a341ff97ba)) (q (w 0x8363c980188403 0x6210cc2a90585 0x137c00c421f87ce 0x916154882e844f) (w 0x62123cb990031 0xaa43ba425991ae 0x8ae115801884b7 0x62143c2a91285))))) (q (q (q (q (w 0xaa4167429b8786 0x38607080188547 0x62152c2a90f81 0xaa404c4019847e) (w 0x134c3308ace8133 0x261200dc01d0036 0x12c4b9401d806a 0x148403c423f92f2)) (q (w 0x6060c08c0a8553 0x171a13ec05b04f9 0xac6306864508ba 0x1a0a15aca4b16a9) (w 0x2a15dc6e30322 0x2ffa15ec411000a 0x44a161c5050962 0x25320dcc1910372))) (q (q (w 0xb1634880d50672 0x24ea167c9c105bd 0x145c5bf42db8e8a 0xc4c27c42dd8976) (w 0x26740d18121111e 0xb7400941a38a3a 0xfe2176c5590a9a 0x3c5a680090762)) (q (w 0x156417684a705ba 0x26ea16ec51d0a9a 0x2ccc59b83e51906 0x2da176c51d0afa) (w 0x161c37d40b78472 0xb2a11cc6c30dc2 0x25c0d142cb852a 0xb5a0d1c6750d02)))) (q (q (q (w 0x15345c142d78062 0xe9443f42f58ab2 0xc0e3b5812885ef 0x1a645208a0f02e5) (w 0x5b40b782c882e7 0x204c61284d082db 0x5be3b387230f6e 0x2e4a183c45f0481)) (q (w 0x11542194309879a 0x21dc2b189868617 0x2612189c32d065e 0xc644b7432b8602) (w 0xd0e2ae87f88663 0x14bc06d80670ff5 0x11e414843459622 0x1aa42e1842f08c2))) (q (q (w 0x12f433e852f07a2 0xd1406d8b1100ce 0x10ac03083b080cf 0x19c07184a70866) (w 0x1aa458880db0a5e 0x18d437d406187a2 0x36e1e8841280cf 0x4c10884810c85)) (q (w 0xa412580eb03ba 0x19cc63485c30a4a 0x1841e886a90ce2 0x7e42ac854d094e) (w 0xa400983b081c7 0x2c442d78203190a 0x7762538a888053 0x1c42d3809f0c85))))))) (q (q (q (q (q (q (w 0x306c0308b1103ba 0xa41e884a704fe 0x7e42a6855901c6 0xa8c292402981b6) (w 0x9e1e88069004e 0xa616e81f90052 0xa1c152806303f1 0xa603080290006)) (q (w 0x8041d984950701 0xf4458884bf0522 0x3c24a822080c7 0x12ac1098070813f) (w 0xed4217842b14da 0x18c29280df0762 0x155404f80611622 0x1861e880290ace))) (q (q (w 0x155403080270615 0x104a013c3d10052 0x9c1238b110762 0x127c36f402987a2) (w 0x19f40f94061813e 0x1840144063844e 0xa6013806307a2 0x9c292811d0b8d)) (q (w 0x19c01484bd07a2 0x113433886df0a86 0x14fc1238b1100c6 0x18601483d1004e) (w 0x18e16684391239 0x1494030811d14d9 0x9e0138029097a 0x9a014c0ff0829)))) (q (q (q (w 0x70c2e340278a4e 0xd240f140618c1e 0x1c605e898480cf 0x44a04fcc0d0b4d) (w 0x44a06dc0b101da 0x34416040df8386 0x3b611b8a7c81c7 0x5ca000c0d10001)) (q (w 0xee43d0411d81aa 0x133c01181d70966 0x283c06883ad09a2 0xec4e240238ffe) (w 0x189c318403b9502 0x2ec08941d79736 0x283c156810883bb 0x14140658a1883e7))) (q (q (w 0x157c17941f98962 0x24ac2d882bb157e 0x7a4096820d0c42 0x1b0c2f88b0303ce) (w 0x282c51741e78afa 0x1dcc0a74201866a 0xbe44538805031a 0xa5407b83350402)) (q (w 0x3c0048a70829f 0x290c2af8013089e 0x14742a786c30afa 0x104400289b88407) (w 0x140188a96800b 0xc40b2400580e2 0x80c192800482cb 0x156c52180b4800b))))) (q (q (q (q (w 0x84617d800a8407 0x80c110c3990649 0xbf4005420386b6 0x156c22d81fa848f) (w 0x91c46c8484850f 0x91c4c74291850e 0x34413442918522 0x2de444f4269877a)) (q (w 0x2e1a151c55b03f6 0x265c1b286b704d2 0x15ec151896316e2 0x7ec4bc896b1386) (w 0x80c2ad8295000a 0xc92134c2470522 0x156c44a826916f2 0x53c2b18c8a8523))) (q (q (w 0xe3437385ef0522 0x80c289868d0d66 0xa462ad897504d2 0x278424b827b0c89) (w 0xa444b888c10dce 0xf742e5427b8ab6 0x11042ad8485000e 0x9a413d8165000a)) (q (w 0x1ffc1de81f28523 0x7cc4c5827883e7 0x20143ff8739141e 0x1acc14a85e7114e) (w 0xa4406885130d1a 0x9a413d846d0406 0x94311838484f3 0xa4413c8025860a)))) (q (q (q (w 0x224a13cc269000a 0x259c288814f16f2 0x80c068868d0d66 0x257c0b286e7071a) (w 0x9e400282690ab6 0x53c2428024829f 0x9e44af88bd02ca 0x96002855b04d2)) (q (w 0x15f45b8810306f1 0xc44b084c9117a 0x258464c896b000a 0x156c4af80050062) (w 0x153c468414f800a 0x17bc01280050c5a 0x53c005828b119e 0x5942a78d0882cb))) (q (q (w 0x17b4012828b119e 0x5962ad814f0016 0x80e404804b1a11 0x53c0b285eb0a9e) (w 0x53e14588cf004a 0x9a62718a57131d 0x594134814f0015 0x53c0608bac829f)) (q (w 0x1c20a7c02502ca 0x2c0b2814f05fa 0x5962bb8808829f 0xa1c64c80251759) (w 0x1b34286826484d3 0x994405895e84cb 0x9e62a78be084cb 0xedc1de81610f49)))))) (q (q (q (q (q (w 0x346c0048013001e 0xc9c0e7854f099e 0x144d480d1158e 0x283c4028723004a) (w 0x1a3435986cf0ffe 0x216a0a7c269029e 0x9e4012814f0a9e 0x9400282650abe)) (q (w 0x156c134822104d2 0x96177800a800b 0x270c42e4005800a 0x2f400e414f9016) (w 0x156c233416185ce 0x133c64d88768443 0x25bc1de80d10ac6 0x7ec18080b5017a))) (q (q (w 0x14110855b010a 0x231a042c161052a 0x21205ac7ff03e6 0xfc2a44085806a) (w 0x2f40424037806e 0x14341958852807f 0xfc11d80310a1e 0x2a01fc00b017a)) (q (w 0x564005408583b6 0x5860fb800a82b3 0x7062be81c10015 0x1c320f9c5eb0bb9) (w 0x2472079c0f301f6 0xa820fbc91b002e 0x1ac00542218afa 0x8ee175800a80d7)))) (q (q (q (w 0xb9c0054269923a 0x9ee35d8b0684f3 0x24c41b582eb1239 0xd9413d8897152e) (w 0xcc443b42878016 0x1db452085630ab6 0x247403186b7138a 0x214c143804b12fe)) (q (w 0xa1e11d86cd102e 0x143c4d483b70679 0x13c44b783130b8e 0x158c2ad861903b6) (w 0x1b3440b8853007e 0x1de415e89610016 0x9ec4628387123a 0x2c1738a99050e))) (q (q (w 0x1a640688302807f 0x9ee0b987fe83b7 0x2a00ec03f0039 0x6fc005405f80be) (w 0x7d60fa800a837f 0x2cb2143c3010015 0x190a148c00b0516 0x188460b8b4108f2)) (q (w 0xb8c00542a3974e 0xa161428250854b 0x362156c3790745 0x12c4bf40d98a42) (w 0xaee15f86b71636 0x20cc41b80171061 0x77e25481de85c7 0xbae44f819510b9))))) (q (q (q (q (w 0xbbe43f819910b9 0xbce6288c4d172d 0xbee4b4855d10d5 0xbf628e89d307f5) (w 0xf8a180c7070f59 0xc4e16e830b88c6 0x62c27080ef16bd 0x1b0c651831b05fa)) (q (w 0x193c2888125076e 0xc4c1e680c112b2 0xbf61d782dd0f52 0x14543bb818f0571) (w 0x15f423183dd0976 0x256417e83af0d86 0x72467781250182 0xc4e1d7864f075e))) (q (q (w 0xc9649f80050f95 0xc4c1f0855907bd 0xe7c32142fd85fa 0x160464086270b4e) (w 0xc4e1d784d9169a 0x2c039828b042d 0x129c256864f024a 0xebc0e48ba90626)) (q (w 0x72610b800a80e7 0xa9c4ac80bd0601 0x1f241d780731162 0xaf41ee407385fa) (w 0x5c46c869d09de 0xbf43e480730f52 0x1ce039830b075e 0x85e3a58a9d04e9)))) (q (q (q (w 0x10ac1fb855f089d 0x1cc28e84a70a9e 0x9d653b87ad05b2 0x113c214856b0309) (w 0x1afc02782e71486 0xed413a88d90d36 0x1eb411781cb044a 0xc943d689930016)) (q (w 0x156c3d641858f5a 0xec41d9825e8397 0x110c2268a3d1a36 0x72c3d68185088e) (w 0x17bc0aa87a4845f 0x1eaa0aac073076a 0x158c00a425f8422 0x1f440688c790332))) (q (q (w 0x3bc3e785210d5e 0x15f459e8c8914e2 0xecc1d886db0d86 0x111c221844d147a) (w 0x1ea42868699030a 0x1eac11781550396 0x20220aac7ad064a 0x113451e81551932)) (q (w 0x61422384430f5a 0x1ae415d41558396 0x11e0238180845f 0x6120c0c0bd007d) (w 0x4d407041858022 0x2962be80a481c3 0xb5a09ac58f18f9 0x1b1406242758586)))))))) (q (q (q (q (q (q (w 0xaee35989c4818b 0xb2a03cc6c300f1 0x1b0c15442bd8d66 0x1d636180748553) (w 0xe3a01dc6b30075 0x140412642c38a1e 0x56e359815a849b 0x252021c64b0085)) (q (w 0x35c0af40958d86 0x57e16282d681af 0x132a071c50f01c5 0x17a41ac42c58d6e) (w 0x6860d0833a8597 0x19a16cc5130621 0x34414140678de6 0xb9e20682d68507))) (q (q (w 0x175a00dc0cf0035 0xa0400540cf8a02 0x7660ec800a8503 0x2a145c28b0015) (w 0x854005428d851a 0x9de13b800a842b 0x2a036c06d0015 0x194005406f80de)) (q (w 0xba6174800a80cb 0x2a034c0690015 0x54c00542138426 0x55400281e68017) (w 0x110c223844d147a 0x54e0e587ad030a 0xed40a982590f95 0x1eb40aa81850766)))) (q (q (q (w 0x4b403983b51422 0x3aa0a9c7ad02aa 0x104a04cc5410132 0x6fc2e441558a3a) (w 0xdbc0d041cb8286 0x1eac2e485c70c1e 0xce419781cf002a 0x3444538201064e)) (q (w 0x144c3d486b3052a 0x1f4404c87a70f96 0x15fc088815509fa 0x54c03983b50396) (w 0x224422383b30762 0x17b45d387ce8133 0xec403981550f4e 0x3044ac40998132))) (q (q (w 0x148409040998132 0x9540528b3d09e6 0x86a088c4dd0d86 0xec40398111010a) (w 0x2640b584430766 0xec40aa87a68133 0x1c1c0a9411180e6 0x54c383825e82ab)) (q (w 0x68414389588343 0x2c2c0e686fe8343 0x8940a987070f56 0x199c34e860d12b2) (w 0x71c63485c90b8e 0x2661da80730132 0x13742f782170221 0x5845dc41c78f4a))))) (q (q (q (q (w 0xcd435787cb0f9e 0x14441da86c30bce 0x2640e381a10fa2 0x85e507846e83cf) (w 0x3441d685b9099d 0x86e3ff8a0f0a22 0xef43d3831b0221 0x86c1e985bb002a)) (q (w 0x79c3ff8043134e 0x54c3498511038e 0x2643d281a10fa2 0x62c56880148087) (w 0x3bc53881db06ba 0x1d9c3b2857f0e6e 0xa544a28cb11122 0x1eac3e5832f0d6e))) (q (q (w 0x295c33582470476 0x1f4406881530a3e 0x12c3e786bf0342 0xbfa021c04312b2) (w 0x8541d88c3d044a 0x1e9c253894b0856 0x26402184ff0a1e 0x1f440a986e700e6)) (q (w 0x2a8c3d440438342 0x5544ac40998086 0x91417041118132 0x15f459b8c890aba) (w 0x145425d81a100e6 0x1dda0aac0430f52 0x12ec361857d031e 0x1eac0aa851505ba)))) (q (q (q (w 0x68402187a90222 0x3e40c686548087 0x1f2428585851122 0x1f44064856f0086) (w 0x4460a983390342 0x1a7c60e86730da1 0x25620c7c07302ab 0x3ac00a818f0222)) (q (w 0x1faa088c1a10aba 0x65c2f685a703be 0xa5401488a70316 0x322467887cf0f96) (w 0x15344ac86b10a16 0xb840c780c90672 0x4442ae80eb002a 0x6843e8807302a6))) (q (q (w 0x2562088c0430f92 0x54c075870702aa 0x4443d581a100e6 0xa943e540738aba) (w 0x1f2a075c15302f2 0x1f441b283731942 0x44602187c90342 0x3ac193828b0745)) (q (w 0x3ae3b981110e46 0x17bc3e782a30f49 0x1e9c63185ed0246 0x44602187c90d62) (w 0x1ce457180eb1121 0x1c1c3d58111100a 0x168c2ae80150192 0x13fc293852912b2)))))) (q (w 0x54c0d087d100e6 0x1e9a00ac0430f92 0x6741f587eb056e 0x251401487b11122) (w 0x1f3c35a850501a2 0xcbc02187c90096 0x6843e880150f52 0x7382a6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287839156976330528628998995689493),(2,16980123703),(4,119860593524869),(5,1253428),(7,119860593524871),(9,119860593524883),(10,959346993972412469),(11,8120885333),(12,127008962355252),(13,6896781871367863517007729307754501),(14,16980295766),(15,51177630844841242047513453179290402822),(16,122058073014434),(17,4203848378555573180640169849144516569307906073),(18,1581108),(19,15369674953),(20,2535519104199723463555937063870484),(22,116561655931021),(23,9261337508718981775522),(24,16979255381),(26,14362288214),(27,99136381775375726545264647),(28,127008962699465),(29,11437526295343385714695),(30,886458763716739102561779728391),(31,139104932773974),(32,128450951049373550557331463),(33,968354193227153461),(34,69521462848593232752337056),(35,113262516691087),(36,1126035162612236463),(37,2040039),(38,9076770979996205637767),(39,76473634987712128990503090),(46,102266460979345),(47,10268778631),(48,125907236134964),(49,963870386418819095),(50,10268778629),(51,9334989363831664558132),(52,13490004101),(53,10268844169),(54,13490069641),(55,13490135177),(56,139104865665144),(57,75261019323835111512137781),(58,118209044037791),(59,47189743978921096183509524786616369169),(60,1035948325315731656),(61,1207024624592855044),(63,7563957791726800871560),(66,15369347237),(67,7896161337179810766872),(69,389300641935207681905832873525591345864708),(70,38219645829515324900525405569062936712),(71,7261357684284088551168453196193858),(73,1117010368754556953),(74,1103508367040241864),(75,12013690932),(76,9187446902900583858229),(77,76170517962984446752317593),(78,9076798002144061153427),(79,9150557952442350436472),(80,35062058885129278572404756),(82,14966947926),(85,1130533264211607716),(86,126033542186047456325828627),(87,118761685426323),(88,103915459944500),(89,1491011),(90,933438225419125374023163617305),(91,107598678058756990325628973),(92,13490323631),(94,2072663),(96,16711983319),(98,14698340511),(99,1135037963283595461),(103,3800484190580992712726),(107,31435797993682744155455493),(108,118211393101977),(109,73751042816591677388529716),(110,968361341596360756),(111,73752924452052736723288116),(112,959370085729984564),(113,84627943648315083336130577),(114,9150287705672744869909),(115,86321663090740),(116,117107988668468),(118,93091568025197764837515309),(120,38091680010454678985385205563958033159607415906310),(121,14351864157159685283844),(122,3210116310531607797785),(126,135256373838046),(128,1108012517094187174),(129,954873083776147561),(131,31133086873891925379137543),(132,126034354072504369630748708),(133,933438225492912351417312141337),(135,88520953937948),(137,9002857882567748780084),(138,999917329071923353),(140,106115153993800),(142,15384980920974245797917),(143,1035945576267456614),(145,109962102513769),(147,11400231966485950660616),(150,16980549684),(154,972895730904850567),(158,933438225492912351417513467929),(160,118761215746193),(161,16443547700),(163,2150128559605231334346751075393563),(164,1117010369560707136),(166,11363757328498918924313),(167,1117002668951937109),(168,16711868616),(169,80273342496892),(171,13893181616),(172,1499188),(173,36573843362460719882084390),(175,26297272802364132197392413),(176,15503646887),(178,9150589481488167305336),(179,103366958029716727928602697),(180,13872496543862660702281),(182,93696104699460626004828187),(183,765084727490359029293956694036),(184,16711688264),(185,15384980920974245797908),(186,3481957),(187,16913473660),(188,11363757332347545362452),(190,8412688191693260398790),(191,51177306289150289321057413483997577222),(192,16980582614),(194,89619191332988),(195,62871780364728738858016904),(196,7637807818416556523665),(200,12550823988),(209,532375879525924735474849742900),(211,1892571),(214,6715299436706505596949),(220,9002853371271070253108),(222,548888),(223,15369281588),(224,15503909026),(225,125905692565556),(226,122060287451281),(228,96768164659336),(229,125909249589300),(230,106115691282553),(232,11363649248705133297709),(233,1116998272919207989),(234,1315079681447600132),(235,65894427130824865577771170),(236,11611185285),(237,217903138801741746367543582742),(238,9002857882567747993621),(240,1135012671898484789),(241,1139514621251829812),(242,37782178881774034973245469),(244,1139528914097659956),(248,118761685926023),(249,13134568225872584286281),(250,15503581351),(251,963886880704634934),(252,35062058885134777674080281),(253,1139547059529613432),(254,16980230228),(255,74357129111937821971816500),(256,36573843362456871457030164),(257,981897982155620454),(258,1035927981531652230),(259,139103657705574),(260,85770229178396),(261,76171514222266367501115456),(262,9335052405979439415348),(263,3874227462986087484927647831760916),(264,1581209),(265,1351817),(267,126034243333491482144710681),(268,702645110458195989),(270,16711868599),(271,6420241645857945133108),(272,127008022986816),(275,1031448572971753524),(276,1071976571437711533),(277,125909249400884),(278,68623504908040331697814292930874253321),(279,14362271799),(280,4827785440566825450830532121403400),(281,102266259734690),(284,15973703895),(285,2039991),(287,116556286443604),(288,118211460210841),(289,122060287877280),(291,2040001),(292,972888033786593416),(294,287233222164179615408371974164),(295,138554371768461),(297,812120101089529243770447527941),(298,118209782317218),(301,9297843628468399939605),(305,6896306499370463381959342223949830),(306,954873082366861401),(307,9297807599670575439881),(308,136903559659574),(309,131402243891334),(314,1531271707766267929),(315,1450159),(316,2039860),(317,13909241395077481668628),(318,84628054328772926913060881),(319,72241804197143180798927044),(320,1450157),(321,3210116308882340356121),(322,8707732500884695056524),(323,2039961),(324,8043699260974079082520),(325,1581233),(326,1450129),(327,37782916756040584928862237),(328,125908041703617),(333,138548733771828),(334,12544240881519320178708),(335,1121518367503212694),(336,127008492748864),(338,1581239),(339,2040021),(340,1035948325248499865),(342,7121289985950399873184),(343,1387141674136010772),(344,125907840139428),(345,2352969983477604496554597858672669),(346,13171430178925127639065),(348,12886237305),(349,11437526295343385714710),(350,11437526291494960676886),(352,84628054328779523714351121),(353,841887784256970507512711421961),(354,255042247154292218702101422087),(355,51177306289149382257757807293560307716),(357,110629920908487532063866950),(358,819741999438700567),(359,9150553444991479554168),(361,1126035161672507543),(363,8322211925),(364,299616552193082411114689667089),(365,5679688765314820223766069048975380),(366,14430150857),(367,136353267556472),(369,1117010369560313872),(370,138552828133500),(371,17614056011622515865813131335651729439),(372,1499289),(373,9150296712871999447073),(374,886430055307403285599424929890),(375,9150287705672744706081),(376,9224480044420443685023),(377,2454463747325888284911030759579673),(378,117111814357056),(379,1117010369560412188),(380,2454458795566284514174299197874196),(381,4320603892325949036673549878943769),(383,138554371768492),(385,2352977409606350870395089460576276),(386,1035953272043544681),(387,118211258884249),(388,1099004218328064201),(390,135254628614303),(391,14429659283),(394,130870721258093759498174490),(395,901323111316264700022047997972),(396,11363577191111229612061),(398,584371778990724007074964283556),(399,124824837894019089818902550),(400,1071982619355644077),(401,15827828880634030923796),(410,13872496536165005320245),(415,103366625961301252495368217),(416,869298643609600157),(417,1135024208448299061),(422,9298113859841822761049),(424,126458199482487),(425,16979230748),(433,112713432309933),(435,14905446628856175190060),(436,1121515616441270326),(440,127007083471010),(446,14430150806),(449,1135043460841316472),(452,11363716799951167463444),(464,972888033585143944),(467,120411020460192),(468,93091900341327161687711773),(469,32039670540121858879045636),(470,13909241395077011767321),(477,107599010100150317097787465),(480,6937351638406315094647375644778527),(482,84628054292745229539942408),(489,37783396461458491978260505),(490,8043744303019680432249),(492,56494542842842836025010933151085830150),(497,1026937276964839556),(506,136353737719928),(513,65289669032554133313486872),(514,74357129229057803783684231),(515,1121531557346705432),(516,963883583378350214),(519,1035945575865442438),(522,2535519096039289704697708442468372),(524,59489605733910268203474826212166672452),(525,2393542236974973494869998593818644),(529,864779643436384284),(531,232759326963799324054486687775),(534,113262583087132),(541,257522661258232982507327111193),(542,2352977417162579987362289371258900),(543,127008962699471),(546,16778715295),(549,16913301711),(553,126034354072504369630814285),(555,1126035162746445983),(556,886468435123296014099766976591),(568,20771276772418671401920975528800731144),(570,309511608144956658305802092552),(571,20770972434753861260879126160298131476),(573,35227746895292722031784763275075592214),(574,118761685917903),(579,14647043593583743614985),(583,126035128835749417312296977),(610,1108005919353659527),(615,1531272257522401300),(619,1842030525603495980),(629,232759326963731751916120752136),(637,972895730502197383),(669,287228385538451353318900047892),(670,107598678058758090038738980),(674,16711876821),(675,9150562459340244230296),(677,299612924825390811113144623135),(681,1117002664724062233),(690,1031444175731146949),(726,13208413748962578186278),(728,15436906723),(735,136904097472672),(739,129757741613220),(742,1130534362313769122),(746,84628054328779523714367505),(754,130857387475110),(755,13872496543862660702233),(761,8486529200182671515712),(763,93696104744499372399779865),(764,124825391300854247923982358),(765,114362028630178),(772,37480722203628425615786021),(781,1135037413527748780),(789,113812943798447),(791,136349710483510),(803,1396180210076278806),(804,37178453918299660875374665),(807,1335320),(808,12618126937555850543126),(810,1906764406486521671394827677384724),(811,14499438108649850052614),(823,139103590703292),(876,136352394838070),(878,13208364209366677250121),(885,299617156656046248980019052552),(896,15973728446),(897,9298185943824139460677),(898,1108016365116547231),(904,1121506818872549460),(908,1823994134176776196),(909,812120101569158100485778120709),(910,9150485859658302169097),(912,3514653),(913,3547445),(915,126035017979635242799349786),(916,864796144030818462),(918,255041944922882352690147565590),(919,14647097636781151133702),(923,3514649),(924,3547417),(926,10268180532),(927,3547421),(928,3514655),(932,14899601567),(934,3350823),(936,1783483730447679532),(953,3547447),(955,1108007568553976006),(960,299617156656046248980019068948),(963,26296534901074886576562205),(964,3547457),(965,3219821),(967,84628054391829918900232200),(970,124523196739434889154707464),(972,3481929),(973,3514697),(975,7261830582517546880698291272990743),(977,9298194951023394496617),(980,954843394345042004),(981,864771401797632064),(987,3514709),(989,1135034114992898252),(991,9150233644881338966041),(996,963850593599782998),(997,819735405523927094),(1002,126034501659974905216278596),(1003,39382618891470494255621747568169001028),(1004,126033763704625420093005844),(1005,3383655),(1007,3481959),(1008,122060287893664),(1009,515042602433362833698198765704),(1010,13893116063),(1011,93091900341310668878880793),(1018,126035128849273411341033549),(1019,124826092412252981700476978),(1020,1134992872366907445),(1027,8377254210680557868213836144230422),(1028,1117012568181407864),(1031,1135026966690889852),(1032,15348087403687419478024),(1034,900803496478711895),(1035,117658012811350),(1037,1906764406486521671394828080062484),(1041,9298194966416557285481),(1046,13960339632),(1055,74357129247075501365010585),(1061,14942159953224739758086),(1062,26297272838392929216364569),(1079,4990042282019735149658621567631494),(1080,15973785805),(1086,15503794352),(1095,1108005919353659542),(1107,299617156656059775173943246868),(1111,4204025344662510786689983255386704479170797576),(1115,31133049971391630902992921),(1117,12618036865012607426579),(1119,954875284611965063),(1123,126034243319974085320417305),(1130,963886881912594521),(1133,14429659281),(1146,7221260810945623479514783197593604),(1183,16980123831),(1184,138553766912117),(1186,292180448775620523464566497305),(1188,9298185943824139755625),(1189,118760746287240),(1192,287228385649131817761157406740),(1196,1116972980930379896),(1211,67963718123630520544414784668303507460),(1217,2393611563733015098010211251855380),(1232,15504023687),(1235,3416421),(1236,11363577188362450542617),(1238,3383639),(1239,3383607),(1242,131401304367238),(1245,15973728467),(1247,13490323565),(1249,1117002664724045849),(1253,999917878962176150),(1257,118211393167510),(1260,11363568183911840456729),(1262,10268639296),(1266,1134995625105424414),(1269,119305065267224),(1272,1116981226327506974),(1277,71335072920924164893999236),(1278,16980582616),(1280,1062963875161890992),(1281,1040453571257319583),(1283,1035937327917416615),(1284,103366958002694580072947734),(1287,3416405),(1289,10268180534),(1293,8053587992),(1297,8191327264457543114887),(1304,262470492037476332793191841836),(1305,122059280875673),(1306,7933005284632488460420),(1308,126456051982423),(1312,3416373),(1313,16980304079),(1315,8486484173537817460935),(1316,2793781),(1322,118761215746201),(1323,16712106199),(1331,31435871735624142365597703),(1332,1121512861085368344),(1333,112713432170669),(1335,136899398647832),(1337,136905708183753),(1342,11363716799950899028004),(1350,11437373174605322559519),(1351,8412616123095850721344),(1355,136903560536150),(1360,15973613741),(1364,138000387637410),(1367,16711983320),(1368,12544240882069076066377),(1374,8191196629828961018006),(1375,74357940935341591244529842),(1386,130856313757894),(1389,26297272838392927807021076),(1391,1950122964242849814),(1392,287228688618555550912372457492),(1397,12544308436063486115859),(1398,99139185621925386462478344),(1402,13490184345),(1403,12544457070244553990226),(1404,2109588500407897874208609993408520),(1407,9002984003701568995476),(1410,15973589168),(1418,137455463809183),(1421,136353804632183),(1425,118761685901472),(1430,125908041703600),(1433,118761685827734),(1435,118761685926038),(1437,792721505079361672),(1439,13208332683068834390054),(1442,1035942826683719814),(1445,999917327729655970),(1447,2454463747326441687233242046128153),(1449,1108007566875918498),(1450,12544240880419002884121),(1453,9076797979051431313567),(1455,26599504284276740992450580),(1456,26599504284276740992434184),(1458,3456759802610970293228846808983953707041439748),(1463,11437512784544503373843),(1465,106115690315806),(1466,2352977417162469306897847113949204),(1470,71637267500358471861739718),(1471,972895731106570441),(1473,981897982156210240),(1474,136347764326487),(1475,93696104730988573316341785),(1478,103065280049201673126322246),(1482,69521425955104535510311072),(1483,113643491687322915667615769),(1485,8043748802220925706402),(1487,15503851696),(1488,107598678076773038438522948),(1491,15504023750),(1493,113945243463828613469216836),(1494,139104865599608),(1495,139104597156028),(1498,74357129129967615590285472),(1505,12544308437712955416644),(1506,1108007567077245090),(1509,337586362672664088970976377126989435445268),(1515,1130538762374013094),(1516,1108016365720813766),(1517,125907840344228),(1519,217897093988108668594492219400),(1525,58337681351883070110957725),(1528,9076766464298729070749),(1530,9076870055336495800465),(1532,137455463686303),(1533,16712106200),(1537,15503769766),(1538,93696104744499372198453273),(1540,11437445232199360462895),(1542,136354408792184),(1543,11437274089914821238809),(1544,12544240882069075599365),(1546,1076486768202145926),(1548,972891332455694495),(1551,116556353404993),(1553,76171108312835801694470316),(1555,15827828879534317928468),(1558,12544321962255732875284),(1562,1099008066954502308),(1566,15839338672),(1570,122060287844512),(1571,122060220735648),(1572,93698872323617310477033496),(1573,999917878961954963),(1578,9224480048821309071494),(1582,1032478869355378396349382189109),(1584,1076477972511776935),(1585,13872496543862660726837),(1593,1117009261793714201),(1594,12655011434998635757656),(1595,136902687842461),(1600,1695934),(1604,16779108574),(1605,954848886466486293),(1606,1130525566757953671),(1611,11363577191111095369757),(1614,16980304062),(1616,11437373172956055117849),(1617,14430052512),(1621,26599504347345279731015709),(1622,13893091487),(1623,130856783372447),(1624,93091900179186579986096153),(1626,84628054139606348796665864),(1635,15503646879),(1643,113262583849024),(1647,139103590449316),(1650,1117012568382734456),(1655,15504023718),(1663,869291495843684413),(1675,139103590695076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac039823b0f95 0x5c3e44073848e 0x5600a87a90086 0x5600a807312b1) (w 0x1eaa021c95904f2 0x54c00a8707004a 0x25dc3f940438086 0x142c04782cb096e)) (q (w 0x26b445d83eb0fb6 0x23e3458aea80e7 0x3ae14681b11675 0x722088c1610391) (w 0x94a0a9c281010a 0x283c40287230036 0x6e401879b0ffe 0x19ec33380e701b5))) (q (q (w 0xa0413b823281b7 0x556197817881cf 0x5920c7c06f0861 0x30b416441658af6) (w 0xf5c2e341a18c8e 0xa3432241c78c1a 0x128414841df906e 0x85605e885e83cf)) (q (w 0x86e3af89af0bed 0x2bfa026c04d0409 0xca41c4422587b6 0x94e23c8a00848b) (w 0x12212cc6c317e1 0x18445d781e308be 0x8e2024c12d0db6 0x340c241e38c52)))) (q (q (q (w 0x32c17c4185800e 0x45c4898849111a 0x130c4e58c4b021a 0x45e0ec81c8821b) (w 0x7cc29e84190c11 0x9ec63141d98b56 0x189c23e864284bf 0xa8e05a8c628523)) (q (w 0x10a080c1f50201 0xade004800f0026 0x290c164c55f0a9e 0x18f43eb864285c3) (w 0x40413b85e50b52 0xd20fac1f50c4a 0x190213bc0bd05c2 0x19bc68b42fd81ce))) (q (q (w 0x6140df80670603 0xa04322430b8dce 0x67445743118c1e 0x203c41c84c100b6) (w 0x125c24584a1095a 0x22043fc811c8627 0x1584591880e823b 0x318c3ff811d035e)) (q (w 0x1e8c290829b0552 0x25b428689990d5e 0x5fa08ec2770e0e 0xaac1de86eb00ae) (w 0xeb4267808f072a 0x1c8c286825b04be 0x179c3ff8a0f100a 0x15e383827710be))))) (q (q (q (q (w 0x14c41c828d0391 0x303c1e282d903d6 0x95403a89271142 0x61413b81bf0622) (w 0x1dcc286868b0e0e 0x1abc2f388050e72 0x108416181d4811f 0x2f0c11e81d908a6)) (q (w 0x1c0c08487d51822 0x283c4b6895b1322 0xc4c0474109934e 0x1f6c3cd80570212) (w 0x179c3ff87fd1006 0x1abc286811d10be 0x26644b687a30d16 0x1b0c2be8707183e))) (q (q (w 0x9ec0b4405784ee 0x24f4216833901aa 0x17b4357850d04ee 0x26a047c92d126a) (w 0x6fc2e3409b892e 0x15f40f8886e8213 0x424547411d8d86 0x283c08e84af099a)) (q (w 0x118c23481690ffe 0xaa404d8b83011e 0x24f4348857d0a42 0x1abc497850d04ee) (w 0x15c49689350bda 0x335c2368022811f 0xce419b821710da 0x344631825f0ffe)))) (q (q (q (w 0x143434889371252 0x44a011c5ed0d5e 0x2e1c149866115ee 0x244c44683650bf6) (w 0xc4412a807516a6 0x22c4361857d037e 0x143434881098286 0x1dcc13b893d0046)) (q (w 0x179c3ff8a0f100a 0x8e35788490bda 0xf6401b83ef0b59 0x24cc2d587f50832) (w 0x14343488937151e 0x283c49685ed0d5e 0x1e466b856c806f 0x8c2d084970942))) (q (q (w 0x200c3ed879b006e 0x21242f387ff0ffa 0x24d435785ed011e 0x15c497892d127a) (w 0x20fc2b6402384ee 0x1bc51a894b079e 0x1474361857d031e 0xde0d7830f094e)) (q (w 0x8c65181250c9e 0x2e6c599405784ee 0x1fe407785610aa2 0x62c28e825f0f02) (w 0x1c1c0c282771946 0x249c4a288a080f3 0x23e0c2825500ea 0x1e404783111045)))))) (q (q (q (q (q (w 0x1abc42f84a704b6 0x1e613b87071332 0x22842fd81dd05f1 0x1d45a981a3124e) (w 0x6fc1888bdb04aa 0x62c25386c30afa 0x50c42f81851946 0x2b52047c68b04ee)) (q (w 0x15444078b9b0c4e 0xbb20b4c1850ac2 0x264407787db0b56 0x1b3c04787810ffa) (w 0x1abc3458ca30316 0x217c0b488810196 0x83c450408f84ee 0x95403a8b53124e))) (q (q (w 0x32c04788230622 0x1a2c03c81691102 0x6144cc885f069a 0x129c3618707183e) (w 0x15f40118ca30316 0x335a03cc05704ee 0xce4077886d13a6 0x344288825f0f02)) (q (w 0x244c107888c811f 0xc4412a807516a6 0x1b0c068808f0be6 0x15f4651818b094e) (w 0x9dc49e86911162 0x23e28889350d5e 0x1ffc3b98a0f0211 0x1a4425386cf100a)))) (q (q (q (w 0x14443578277127a 0x18745c641099092 0x252c1db80c7099e 0x32c086804300d2) (w 0x335c1f283ff10da 0x129c28e844b02fa 0x1a442be8ca30316 0x14443578277127a)) (q (w 0x21240848933125e 0x7745ba40cb925e 0x68c44683650bf6 0x95403a8b531226) (w 0x6fc188814317b6 0x144404780cb0be6 0x22c449a88490d22 0x15c03c892f127a))) (q (q (w 0x8c2538ca30316 0x8e13b857d0d86 0x8c17287070291 0x94a011c2770d9a) (w 0x2bfc12e83db05fe 0x190a02bc7290716 0x10a02ec1bb00ba 0xc3c08a813100ae)) (q (w 0x32040bd84bb03e2 0x1b8c28a8b2306fa 0x1b0c3bb84810df6 0x1574371805d0afa) (w 0x320437d82b902f6 0x25459184790902 0xb741be8777023a 0x15f436184bb0a2a))))) (q (q (q (q (w 0x8202bc02304ee 0xe5c493826d0642 0x29541b288a10a96 0x125c64086270336) (w 0x15741a1880f0412 0x71441c854d0ab2 0x1e24092864f0a56 0xd42838c63100a)) (q (w 0x15c1a887070536 0x203a02ec02304ee 0x16042bc80798ab2 0x1c1c011805d011f) (w 0x199407e405d84ee 0x5143288314812b 0x135c1e0879f052e 0x1fcc45082710e9a))) (q (q (w 0x66c1658a55072e 0x203c104846d092e 0x15342ac855d0686 0x714380883906ca) (w 0xfac4cf80230a56 0x26b440287730f12 0x187459f82570b56 0x1f6c02e89910dba)) (q (w 0x1e8c2838c630ffa 0x15c01a83510536 0x9dc383899912da 0x8c13b8707011e) (w 0x141c2a58a1280bb 0x24d41b2892d0bda 0x320452a888d0e7a 0x8c29582f5092e)))) (q (q (q (w 0x17602e8057006a 0x122c2568267083d 0x1e6c49380210622 0xd445cb8803027a) (w 0x15c01a83eb030a 0x23e13b87071332 0x11140558cad0ac9 0x562055c0c5070e)) (q (w 0xd9456f408f811e 0x203c2748c810f86 0x1b3c2a685590c9a 0xd4401180ff027a) (w 0x266402b803507d6 0x2282062c2770e0e 0x1b743c7861d195e 0x1ff439c87db045a))) (q (q (w 0x264436785ab100a 0xd4401a808f1282 0x249c4cc895b00ae 0x23e3838277018a) (w 0x26b43fe8c6302b1 0x15bc2c288a1067e 0xfac0628927011e 0x26644b687a3042a)) (q (w 0x20541a882770e0e 0x23e02b803500ba 0x12b420f805b1055 0x244c01083110916) (w 0x2e5c401813d0f36 0x2124458881506a2 0x15c01a83eb00ba 0x23c49689350bda))))))) (q (q (q (q (q (q (w 0x244c09e86ce818b 0x201c3ca40cb8bda 0x2e0c41586e100b6 0x122c24b84a1095a) (w 0x2ac44680f90622 0xfac01180c50386 0x8430786c50bda 0x212449e86870196)) (q (w 0x17440a892d126a 0x22c402b803506a2 0x1ca055c277011e 0xeec38d841f08b2) (w 0x26b43ed822d0f36 0x1ffc3fe8803134e 0x1b3c2d585ed07d6 0x17b449480ab1266))) (q (q (w 0x24f434380cb057e 0x23c49689351092 0xd41a8805d102a 0xcfa039c27700ae) (w 0x15bc2c2888d18ea 0xfac34385ed00e6 0x24b449e89351092 0x9dc02e8815011e)) (q (w 0x15e02b8351006a 0x15642a6844b101d 0x9dc02b80270e0e 0x112c17a405d8046) (w 0x8c13b8057004e 0x21c4407402380ba 0x8a45544057887e 0x18840fa80e70bbe)))) (q (q (q (w 0x252437186770d82 0x188402b87031322 0x1434172857d1912 0x6144b6897b0d16) (w 0x9dc01181a70e0e 0x11e413085cc80bb 0x2e9c67780570812 0x32240c281a71342)) (q (w 0x1e202bc6210e02 0x8c383805d034e 0x1c1c02b844b04ee 0x17202bc2770046) (w 0x15c2c0880f0ab2 0x9dc01181a70e0e 0x160403c82e480af 0x2a8401786fb0afa))) (q (q (w 0x61402b84a710fa 0x1b0431081a70e0e 0x52202bc2770046 0x1b3401180570442) (w 0x2e7c550802e80bb 0xa84011402f8c42 0xbd402e402380ae 0x8e02b80230b02)) (q (w 0xe8c0c582f913c9 0x96c14a88a7064e 0x25ec42f89270d5e 0x8c1c682771332) (w 0x1abc15140578d1a 0x1ce068826280bb 0x249c45086af05e5 0x8a03cc99910be))))) (q (q (q (q (w 0xe74380408f8422 0x1ddc08e8481172a 0x15f436184bb0a2a 0x84402b40ab8046) (w 0x291c59940578046 0x148412083070552 0xdec15d807901de 0x20143b9805706ca)) (q (w 0x1e8c493850d066a 0x9dc4b6897b05ca 0x5202bc0230516 0x260048013001e) (w 0x1e6c01e84190755 0x200c62e87730fb6 0x35c40287ff0ffa 0xa5419a83bd0b56))) (q (q (w 0x215c42388550d5e 0x247a007c85910a2 0x4e48d892100ba 0x158443a821710f1) (w 0x20143ff87230fce 0x79c0078013066a 0x13fc290800908a2 0x19e436986e1023a)) (q (w 0x8c2be86c30dfe 0x214201ecc8100ae 0x5c1f586cf0216 0xd41a8811f03ee) (w 0x844132868d007a 0x5c052403d8046 0x79c4b9811f1696 0xc142f681030246)))) (q (q (q (w 0x21ca01ec023007a 0xc9c19c82510106 0x8044538615039e 0x2d2c37081030012) (w 0xd42be86c30dfe 0x1abc00b80d1052a 0x257c48c88bd109e 0x844132803d12ca)) (q (w 0x15c011828b1902 0x3641548008807b 0x215430081f280bb 0x125c31383110c82) (w 0xea441d85510012 0x20143ff8723134e 0x214442b8847066a 0x73408180570516))) (q (q (w 0x8c02e8265007a 0x1f64193828480f3 0x171c3ff83b7005a 0x1abc042860f0d9e) (w 0x246c0d689210026 0x2d92009c2650d1a 0x7b412283e90036 0x225444d800100e6)) (q (w 0xec5c38b6f113a 0x1ffc3b98723141e 0xa540ad8335100a 0x99403c80130d66) (w 0x15c34680b300ba 0x40c11a837b06ca 0x1374011803d039a 0x1ba41de8baa8003)))))) (q (q (q (q (q (w 0x211c0078855066a 0x2d444c400f90a2 0x20143b98b87112a 0x4c3598295066a) (w 0xc1c0f38265001e 0xd9402b800108a2 0xf40e6810306f6 0x152c44a40018046)) (q (w 0xd446a81f7002e 0x9945a7884e801f 0x4c183805c8027 0x259448c88930d5e) (w 0xdec081800f0002 0x8c01e8365039a 0x1bfc37080088003 0x3e361857d1902))) (q (q (w 0x92009c5851129 0x2ac000c0230002 0x262a680088037 0x22016c1b317d5) (w 0xee00085591902 0x312465082fb16e5 0x436788050ee6 0x6c01a881506a2)) (q (w 0x6e01183650d1a 0x79c18884970011 0xec0e6801b060a 0x9401180010422) (w 0x125c15b40018046 0xa2c5cf8b050013 0x400dc621034e 0x601182a50046)))) (q (q (q (w 0x44003800d0029 0x15342ac82b68077 0x15e28a8b23007b 0x26bc0e481eb0579) (w 0x1f9c23a875f00a6 0x1140c7405d852a 0x129c51983710a66 0xd400b802310a2)) (q (w 0xa22022c0011946 0x1564047828b0a9a 0x401d8023008a 0xd8c2a883d4808b) (w 0x55c0118341055a 0x328c25386430c52 0x170404640738002 0x92c0cb82ff05c6))) (q (q (w 0xce402e80290426 0x1cc17b8c8b08f6 0x46461e81f701fe 0x25ec25383710516) (w 0x104401182770d9a 0x11428580170076 0x1160008ca3006a 0xada02ec5271889)) (q (w 0x156402e85810af2 0x116000804500bb 0x211c48d83d310d5 0xe740074073924e) (w 0xec2be8b4b06c6 0x5c285847a801f 0xd4172808700c6 0x30f43008073001e))))) (q (q (q (q (w 0x104413b828b0232 0x6dc0d581b30002 0xada01ac023008a 0x190c13f83cb0a9a) (w 0x129c1b8828b02ae 0x8c01a82dd0a4e 0x8c012803b0002 0x17c03280148003)) (q (w 0x323460a84f2802b 0x1b0c37f87010cf2 0xd603080748047 0xada01dc561056d) (w 0xaa404d81af0486 0xada022c57d0a42 0xada030cc81061a 0x125c41640658122))) (q (q (w 0x1ce0df82b1056e 0x44003800d0085 0x3630789fa800f 0x147425380370b4d) (w 0xada008c57d05c2 0x1c2b0855103ae 0x3c65140378a3a 0x12411c82b6801f)) (q (w 0x1b045ec40799486 0x20c07382288107 0x1b042c287051406 0x37a041c1a70c42) (w 0x2afa043c1430162 0x1b8415b408d8322 0x15f43618c810dfe 0x69c43882b6811f)))) (q (q (q (w 0x46c20240918c42 0x1b8c0738290814b 0x12ec08e86270df6 0x1c361851505ba) (w 0x2c600381c08157 0x1aa411240ab8156 0x3160b08c02816b 0x67c03f8065014d)) (q (w 0x19424d82b680cb 0x14c0cf828d00fe 0x196160812f1052 0x263c1db81cf19bd) (w 0x34446387d9055e 0xc742e340a79482 0x32e140860f010a 0xa7a06bc589056d))) (q (q (w 0x251206cc6bf05a6 0x24fc49240df8d6e 0x2cb44c74005800a 0x1a6034811681fb) (w 0x5e2081c43d113d 0x42619c80c9024e 0x42e41b871d1969 0x1cc450789af0341)) (q (w 0xb1c1b280fb0e66 0x12d41de83bf176a 0x5cc26884cf064e 0xa543998a41141e) (w 0xada07dc00701a2 0x43628e89d3111e 0x2d6a08ac0070465 0x1c5a94117800e)))))))) (q (q (q (q (q (q (q (w 0x46e00381e88233 0x7fa08fc0071789 0x1c5fa4123800e 0x4c600382f0824f) (w 0x17ea09ec007043d 0x1c0104145800e 0x56e00382548043 0x1d20b4c00706e1)) (q (w 0x1c0334075800e 0x5e60038a3480cf 0x122008c0070021 0x1c12c4049800e) (w 0xb6003802c82ff 0xd2073c00701cd 0x1c0174035800e 0x61600382fc805f))) (q (q (w 0x20a03cc00700f1 0x3dc0844007800e 0x4ac02980ea8107 0x227c08580f700fa) (w 0x2d5418b816e80fb 0x1e2c11a897918e6 0x15f440c811f0156 0x1d9c3db870b0d86)) (q (w 0x1a4c0648339029a 0xa5449d80051346 0x1f408f40eb90ba 0x1b0c2be817f01f6) (w 0x15c4bc8c7301a2 0x255c075887f0366 0x144d1869310ba 0x24ec36c896b1276)))) (q (q (q (w 0x77a007c93b001e 0x2eb4399849701c6 0x156c4bc8c73014e 0x25ac42e800f0c16) (w 0x1f62be80aa80af 0x265c49280df113d 0x32c058815b00ea 0x78403e897918e6)) (q (w 0x25ac1c6885d00ae 0x15e007887f065a 0x265c03d85eb1741 0x73c24381110e56) (w 0x58c14689250532 0x16c18c8c97055e 0x5d4029871d00b2 0x1ed45b087230e7e))) (q (q (w 0x53c5aa83bd0f72 0x2174064896b12ae 0x25e203dc697065a 0x15c4c7807b00fa) (w 0x15e007887f05de 0xa34321862705bd 0x1ccc0718837095a 0x25e463980d102e6)) (q (w 0x158c4d1832f0aba 0x15c4b5885d001e 0x55435b821a80af 0x56c03a8925113e) (w 0x268c01c89970622 0x25e406882e1094e 0x15c007885d05ba 0x3c1c681d28073))))) (q (q (q (q (w 0x43416a8068801f 0x312c1408a6b0086 0x5f41ff800f02b6 0x129c01c86c30afa) (w 0x3e02b82dd0a3a 0x1dc44f403993ba 0x2c8c0e281a5106e 0x266c5d6846d0af6)) (q (w 0x148443f832d12ae 0xef407e4057801e 0x12bc15984d504da 0x4741b2819b0942) (w 0x26c01188370ada 0x15c2be88db0552 0x26bc39087b71812 0x35418c875f0ece))) (q (q (w 0x21fc03e89790d32 0x148401c829512d6 0x3c317800f132e 0x4400740238162) (w 0x112008c02305ba 0x442b1857d0156 0x6bc1674023801e 0x2c400780110046)) (q (w 0x6640b98810801f 0xe82008c0d1065a 0x1ccc032402380da 0x1160a8800e8073) (w 0x13404c828100d1 0x13ec5fc80d9013a 0x1afc02580750b22 0x148c5fd866b0cce)))) (q (q (q (w 0xa343f18022809b 0x6ec023872900da 0x328c10e8b370dfe 0x1afc01b84a70afa) (w 0x2dfc333841102e2 0x1342918bfb0cd6 0x3c143800f008a 0x3c5c28984801f)) (q (w 0x11e0648476808b 0x24ea026c55d10fd 0xce432a4057854a 0x1de02b892480cb) (w 0xc0c39886610bf1 0xcbc349838d05b6 0x1ee007898501f2 0xfd2038c00f00e1))) (q (q (w 0x33fa03ec93b0fca 0x27c465089a90516 0x249419187710ece 0x217406886991276) (w 0x25e4152800f130a 0x25ac0b5893b00fa 0xb431582de80fb 0xa540f2887f0516)) (q (w 0x261402e89790a0a 0x144d1885d001e 0xb41b28282805b 0x21744c2805d12f2) (w 0x24ec4f8800f124a 0xb602b807d02d6 0x134023c339008d 0x227c007898501f2)))))) (q (q (q (q (q (w 0x217400289a3005a 0x21344bc40579276 0x26144b583eb00ae 0x27a03ec85d001e) (w 0x12b402b85370ac2 0x6cc03e8193106e 0x227c07c804710fe 0x144d1885d005a)) (q (w 0x1b6400789851276 0x24ec00d893b132e 0xa2c0ab82de8037 0x3e4023887f1276) (w 0x3c4c2802d113e 0x24ec00289a310ba 0x19200dc0770036 0x11e07c80c9031a))) (q (q (w 0x14c0e48a070861 0xa940c689250106 0xf2c30d82230496 0x268c016889f04fe) (w 0x21fc01384ff000a 0x30f428289790aba 0x24ec253828b0c86 0x3c4c2801b0aa6)) (q (w 0x6c2a9816910ba 0x24ec42e800f130a 0xc4436e898e800b 0x18438084a10c3a) (w 0x843628387132e 0x25ac39887db000e 0x32401489250ade 0x24c177898510fe)))) (q (q (q (w 0x114197885d001e 0x204030401b800a 0x2a401086c5070e 0x14c0d484ad051a) (w 0x6c13e812f106e 0xa4492856f12d6 0xbbc4c2887f0192 0xcbc42e800f0126)) (q (w 0x2f5a00dc005008a 0x18843608c8902c2 0x6c44f807b132e 0xbbc0648029124a) (w 0x24c4b5898510fe 0x114197885d001e 0x25e200dc56f000a 0x3fc0ed802d8aba))) (q (q (w 0x24c4c28925052a 0x114197885d001e 0x15840304057800a 0x15c030c6c5070e) (w 0x151c0a040658036 0x67441b8077895a 0x1442e800f00ca 0x122c57640658036)) (q (w 0xc4430780850b8e 0x255c1f58471131e 0x69c1148c0280f7 0x1ec4cb81610c42) (w 0x2a3449280210502 0x1cc439a89af0f32 0x3e4049896b0f1e 0x3c4c2800510ba))))) (q (q (q (q (w 0x151c2d3407b808a 0x1c7425681b100fb 0x19444f82eb00f6 0x1442e800f0036) (w 0x1efc02b401b8ade 0x265a02bc06100ee 0x26b44ec8167198e 0x249439987311482)) (q (w 0x11c014812f113e 0x261443f82ef0192 0x2174007809312d6 0x6c0028045065e) (w 0x2174007805680cb 0x249202bc065000a 0x26bc4cb8a8d018a 0x13ac39883e507d6))) (q (q (w 0x227c17580f90f1e 0x24c4b5898500ae 0x6c002885d001e 0x6241fa853680af) (w 0x3bc0d48141070e 0xa432a889f124a 0x21fc17780c9008e 0xcbc0078093130a)) (q (w 0x12b400d8005008a 0x6e42e80570e3a 0x6c403f8c0d00f9 0x1c74256828d0036) (w 0x2174007805700a6 0x9c22583f48037 0x283c13a805792f2 0x3c4c2812f0e66)))) (q (q (q (w 0x19642e80c90036 0x72437082d10dfd 0x29ac225824b1012 0x129c1408311187a) (w 0x19402980210d8a 0x3c4c28029124a 0x324002832d0036 0x15a032c9a310ba)) (q (w 0xbbc03880650a0a 0x14007898510fe 0x15e2b7801b10ba 0x1de4d1856903f5) (w 0x8425383110705 0x21744c28029124a 0x1dc19786e70ade 0x14007801b00ae))) (q (q (w 0x15744bc885d01a2 0xe4c29d402180ae 0x26141758061124a 0x3c03b832f0d26) (w 0x15744bc80d1000a 0x82014c85d00ae 0x15744bc80290a0a 0x2174007898500ae)) (q (w 0x227c2c280648043 0x21740078985008e 0x14177887f0042 0x112a014c0711346) (w 0x14144bc802700e2 0x217400789850052 0x14144bc83f50036 0x217400789850052))))))) (q (q (q (q (q (q (w 0x249458d89828037 0x26142ae897900c2 0x227c175881a8053 0x217400789850052) (w 0xcbc349801b0042 0xb2002c005008a 0x3c4c280050a0a 0xb2002c01b10ba)) (q (w 0x217400d800501a2 0x339200dc9dd000b 0x14ac52a85590a9a 0x7ac0204021800a) (w 0x7241f6808900aa 0x1c9a014c5b3003e 0x123c51881470dae 0x15c42b98029131e))) (q (q (w 0x6d441b808b04de 0x144cd8957027e 0x1dbc082836b052a 0x2ec3b8874104da) (w 0x73c0aa80d30186 0x1db45208a7d046e 0x2f44d18693151a 0x249400d8787065a)) (q (w 0xfd2014c00f130a 0x15bc09d802d8fc2 0x255c03588370116 0xdac002852b1336) (w 0x34c3b88741020a 0x290453e823702aa 0x268c3498a8d0eda 0x227c3c3832d017a)))) (q (q (q (w 0x2614492801b0042 0x4cc0024041801e 0x1564606802c808b 0x227c0208029008a) (w 0x14295896b0042 0x22fc2e34021809a 0x54c042860f040a 0x554524829c8053)) (q (w 0x19243fb402d85ae 0x189c0c287af0c02 0x17ac16f85a11562 0x454014898f0b56) (w 0x43c2588699157a 0x15843a48007132e 0x227c0028b1b0b0a 0x21fc197899b05ce))) (q (q (w 0x6c4b5850103ca 0x25e416b8925052a 0x4e400789850042 0x26d43214041800a) (w 0x2af40c185a101ce 0x17c03581370296 0x21fc0878041002a 0x142c2829503ca)) (q (w 0x266c28082e7113e 0x249400d82d7065e 0x3c4c2802112f2 0x26c16f401592d6) (w 0x227c43f8585002a 0x140419782e703ca 0x844bc81fb05ae 0x144c2899b12d6))))) (q (q (q (q (w 0x249400d8295001e 0x860028af5002b 0x31c0e4848118c1 0x29f405e826d039e) (w 0x1db4520832d0f0e 0x263c34b804d151a 0x129c219818f004e 0x1400a853300de)) (q (w 0x249400d8021113e 0x922020c00f130a 0x25e40af887f035e 0x8444f836b0082) (w 0x14cc253806f031e 0x2614492801b002a 0x3200ac005001e 0xba400a400d8562))) (q (q (w 0x3c0c04005800a 0x140078a96802b 0x5da00dc00f1262 0x214a00ac005002a) (w 0xa1c0024021902e 0x11628281e48083 0x261a023c2470009 0xa9c4b7404d807e)) (q (w 0x5ba02ac005001e 0xa0425686450c02 0x38c3a481171066 0x1d9c44b87370b0a) (w 0x12c4bf8cb101be 0x6c19780d10d26 0x3c02a850f009a 0x3c13480050d76)))) (q (q (q (w 0xc2074057800a 0x29ac13f817d07c6 0x2fe408b80950502 0x225c333844b0b0a) (w 0x1aec2fb8bfb155e 0x8bc658875f135e 0x14c4253823b123a 0x12c00d805712c2)) (q (w 0x3c002804d007e 0x24ba001c0550992 0x6e0028047054e 0x24b42988c1919ad) (w 0x24d44468423116e 0x79443680050096 0x141416b8913052a 0x2b4163403f8006))) (q (q (w 0x1dc43b383bf02da 0x33c1268adb0f7a 0x1a641f58a090646 0x41c07f86b501a2) (w 0x13625882950a0a 0x1aec026820b1259 0xa540f2886d007e 0x141416b80311226)) (q (w 0x12c49a89290006 0x8ec00d8047000a 0x7b4139401b800a 0xe5c2ea801f167e) (w 0x1e0c398875f0fbe 0xd9c650831f0ede 0xa5416283eb01fe 0x81c3968352803f)))))) (q (q (q (q (q (w 0x6c002804b001e 0x1201fc00301fe 0x3b41cb4047854e 0x13618f87830ebe) (w 0xd941b580130231 0x1d6400f8235009a 0x33405f86570e32 0x3fc14a82c5082a)) (q (w 0xfac4ba832f0d26 0x7e31382b68027 0x12b414685510c86 0x4c0ce88310ac2) (w 0x25cc39688750d76 0x6c01f8177008e 0x3fc002804b0166 0x14462a40138006))) (q (q (w 0x9b4218803f8392 0x1e3c1cb81cf00a6 0x290439b878314fa 0xdac3b68771135e) (w 0x31dc3338895180a 0x105464586bb17f6 0xa540258a39001e 0xcbc349800301fe)) (q (w 0x129c00285310036 0x4c00a804712be 0x6643888874809b 0x11c4af804d0316) (w 0x4e002801b0026 0x4c27f85450009 0xd9458a8894809b 0xfa028c53b12a2)))) (q (q (q (w 0x190c5be827f084a 0xe5c0e7826d187a 0x26bc520878314fa 0x2254602836b0eda) (w 0x199c0288c8b18ee 0x3c35d8bfb155e 0xa54002804b1472 0x54197869309fe)) (q (w 0x1344af84a70036 0x5600180130a12 0x21d444a85830075 0x6640ca85bf074e) (w 0x257c25380150316 0x4c27f8509009a 0x4e00d8003000a 0x8ec00980471235))) (q (q (w 0x17ac48f4013800a 0x197c3d780cb045a 0x11413a81e10022 0xc4264838d02ba) (w 0x1044059850505ae 0x15440b980388023 0x1d2408b801110d6 0xcbc28280d10b0a)) (q (w 0xfac20d806305ae 0x141406884b1001e 0x28e407a86bb1242 0xc00d80130096) (w 0x26fc1474011800a 0x31dc098886b0502 0x5600286bb0b0a 0x199c00a82cd15c1))))) (q (q (q (q (w 0x4448c836917f6 0x141406884b10d32 0x4c00280f505ae 0x7a008c0030036) (w 0x12b42a881270ac2 0x674435888b1052 0x1aec0088199032a 0x6c002800301ea)) (q (w 0xe002823b0026 0x14023828710a1 0xc50d40118006 0x3401585c68027) (w 0xa04042860f0052 0x16142b08749022e 0xb9c41d883d0d76 0x12c426482bf1956))) (q (q (w 0x12c14388590822 0xb5c009832f000a 0x3c00180210022 0x14001828714de) (w 0x15842a882b6802b 0xc401682190896 0x8400a88550026 0xc002800f050e)) (q (w 0xc1438a6f0022 0x27ac5fd4015800a 0xc42a869d002a 0x3c43b6401b800a) (w 0x2a344a885710ae6 0x20ec63b883d084e 0x211c14a8cab020e 0x12c434c81bd0476)))) (q (q (q (w 0x213c42c804b10ae 0x540b88849065e 0x8400882d7000a 0x10400d800f0006) (w 0x8428084068023 0x4400286bb001e 0xedc61340158006 0x2540aa827f0ece)) (q (w 0x12c63b85850432 0x2abc42a86970026 0x13fc4fe885f17f6 0x29cc42884a70962) (w 0x3c01080050d76 0xc00a884f0022 0x1cbc019840e8037 0x9bc61e875116fa))) (q (q (w 0x6c41cb881d04da 0x100c0e886d70316 0x8645208c5d0f06 0xdac4a8876d135e) (w 0xa5400d883d151a 0x1a5c35a8859037a 0x12c42b88550b56 0x4c42f832f0962)) (q (w 0x29cc428844b094e 0x2abc00780210d76 0xc00a884f13fa 0x29bc002801109fe) (w 0x1414380050006 0x162c780a48007 0x22001c0010005 0x112c01e40098942))))))))) (q (q (q (q (q (q (w 0x159c0dd400f804e 0x112c15b805d051a 0x69c003816910fa 0xbc6444011804e) (w 0x4e04884970b02 0x232005c0030015 0x159408a80158006 0x6421f81010396)) (q (w 0xc0a186c70b5e 0x7e00180248037 0x2d2010c00302b1 0xc13c402d81d2) (w 0xce000885c805f 0xc01640398016 0x96012893a805b 0x25645a2814501c1))) (q (q (w 0x23c36181f10eee 0x6fc0e3801b02ca 0x145401684bb004e 0x6e0018001130a) (w 0xfd2016c01f1275 0xfd201dc3651902 0xa3425686430c4e 0xc7c39885d5106e)) (q (w 0x154c07f896b07d6 0xec01c80270036 0x4c4cb401b8002 0x401280010036) (w 0x564492401b8006 0x9e400180010036 0x19fc043401b8006 0x35a012c0030456)))) (q (q (q (w 0x89c0218a23026a 0x9e00181430612 0x29a201cc62708ad 0x25e201dc0030036) (w 0x6c01d803d8002 0xfe00181128077 0x4b2020c003012d 0xc0a140458006)) (q (w 0x12e00180dc808f 0x48a026c0030235 0xc10640518006 0x15e001813c80ab) (w 0x6202ec00311e9 0xc0d140198006 0x18600181b880bf 0x6fa031c00300cd))) (q (q (w 0xc02440658006 0x19e00180728093 0xc2a01ac0030069 0xc06d406b8006) (w 0xe001807880df 0x19fc020802700bd 0x295c01940278a3a 0x2172019c00b008e)) (q (w 0xcc4298017005e 0x1aa00bc03b0016 0x6c4bd81fd092e 0xb2424b80628067) (w 0x268a01dc0650602 0x106060803b0002 0x6c03a80510195 0x78c03340518d86))))) (q (q (q (q (w 0x9403080e7022a 0x2dd2012c065008e 0xbac012836b0176 0xdc0a78051113e) (w 0x6c4bc8691024a 0xfa012c57d0182 0x13140a28121015e 0x15b4047802702f6)) (q (w 0x129c5ed8c47021a 0x6c02384ff1386 0xec03280c1024a 0x2f2a013c57d0d86) (w 0x434047817b06ca 0x6c4bc8bdb188e 0xee2be86c30182 0x34158802b0051))) (q (q (w 0x1d401a87490502 0xec08180650036 0x9407282ef004e 0x44bc86910afa) (w 0x5c092801b0b9e 0x3602080650182 0x45430680150405 0x10fc3638101186a)) (q (w 0x11c4cb85af0032 0x304006800100ca 0x740188032801b 0x15a00ac01b05ca) (w 0x1a4405040198e92 0x39c05c8114803b 0x72012c4a70622 0xbac01280610176)))) (q (q (q (w 0x7e418882f70032 0x25e44c28c0d0d22 0x11c253802f17b6 0x19400a81250036) (w 0xa342a88066803b 0x1f0c39c85d5106e 0x7e44cb82f71412 0x1a4407f84b10026)) (q (w 0x25e44c2896b0126 0x5400d801d005e 0x3600b800d0002 0x34009c0010059) (w 0xbc0a440158182 0x3400a801f0036 0x3040008924801b 0xbc4924015801a))) (q (q (w 0x3400d801503ee 0x2e005885c801b 0x10a006c0210019 0x9ca002c06f000a) (w 0x44c74015816e 0x3941de8b60802f 0x283c3fa83d88037 0x31cc00d401d8d1e)) (q (w 0x2a00dc12512f2 0x3400b400b805e 0x2e000800a802f 0x1be415b8055009d) (w 0xc64e8a430092 0x16c41c686c3008a 0x344c289a30b9e 0x44c289a3009a)))))) (q (q (q (q (q (w 0xe00089a3017a 0x261200fc2dd1309 0x28a012c001006e 0x31c322826b049e) (w 0x6ec0368023051a 0x1a2011c00d094e 0x1d240bc8281040a 0xffc011809d00ea)) (q (w 0x1b0c253817d1946 0x94006851d0afa 0x1b9c2e7838d003e 0x261400581250006) (w 0x34225401f8002 0x173c25d8515023a 0x261400f80030dce 0x123400e40238002))) (q (q (w 0x2f7c57c873303de 0xef42f5805b0baa 0x308a00ec19501ee 0xb7c04786270e52) (w 0x20dc256828d0ac2 0x5c1c6816b003a 0xc492899b0dce 0x25ac0058c73130a)) (q (w 0x4011803d003e 0x26ec002401d801a 0x6415b86270072 0x227c02585510ac2) (w 0x26142be86c3003a 0x3cc3a140058002 0xad402c8b5f00ba 0x21fc177801b01ca)))) (q (q (q (w 0xf463983bd000a 0x7c4b585eb0046 0x2c0928001124a 0xc34785ab0166) (w 0x1b9c0074005802e 0x341c1400f8006 0x3c01e81f910fe 0x5c001868f0dce)) (q (w 0x1400089250016 0xe5c3ad8014801f 0x157443f83331096 0x1cc43e985d50252) (w 0x6541b5831f0f06 0xc34785ab0166 0x3fc067803d14ce 0x154c1f5843b03da))) (q (q (w 0x25ac2f580050016 0x44928017001e 0x67402d8470802b 0x4942ae82ee8033) (w 0xfd402981868037 0x12b414684710352 0x227c00c88370036 0x25ac067803d002a)) (q (w 0x249400580ff001e 0x5c00180050002 0x1eea001c0210166 0x18840d38009160a) (w 0x2c44cb4005801a 0x2600089850006 0xbac38e836b0461 0x1c2a9828d113e))))) (q (q (w 0x2f400880050c42 0x265c492800b024a 0x1600080090006 0x2c0fc838310fd) (w 0x1411f81fb0d2a 0x263c492800909ba 0x8400680030002 0x178013005e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h64 h92 h110 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z983,Z1801,Z2753⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,(R u120 Z1221 120),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z528,Z4037,Z528,Z528⟩,(R u92 Z1440 92),Z2225,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z767,Z4127,Z767,Z767⟩,(R u127 Z1595 127),(R u127 (R u112 Z2416 112) 127),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3897,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1844,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,(R u121 Z1265 121),(R u120 (R u112 Z2051 112) 120),(R u121 Z2976 121)⟩,⟨⟨Z559,Z4058,Z559,Z559⟩,(R u85 Z1488 85),(R u112 Z2256 112),Z3337⟩,⟨⟨Z806,Z4159,Z806,Z806⟩,(R u92 Z1649 92),(R u112 (R u110 Z2472 110) 112),Z3665⟩⟩,⟨⟨⟨Z113,Z3921,Z113,Z113⟩,(R u21 Z1086 21),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,Z1352,(R u121 Z2102 121),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,Z1529,(R u110 (R u101 Z2307 101) 110),Z3465⟩,⟨(R u21 (R u1 Z842 1) 21),Z1728,Z2586,Z3722⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z495,(R Z4018 u20 20),Z495,Z495⟩,(R u92 Z1424 92),Z2188,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z696 u46 46),Z4104,(R Z696 u46 46),(R Z696 u46 46)⟩,Z1549,(R u112 (R u110 Z2370 110) 112),Z3564⟩,⟨Z926,Z1762,(R Z2642 u116 116),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1017 92),Z1813,(R Z2777 u56 56)⟩,⟨⟨Z305,Z3964,Z305,Z305⟩,Z1225,Z2009,(R u57 Z2948 57)⟩,⟨⟨Z534,Z4042,Z534,Z534⟩,(R u92 Z1444 92),Z2232,(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z775,Z4141,Z775,Z775⟩,(R u127 Z1599 127),Z2421,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z1857,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,Z1288,(R u112 Z2055 112),(R u121 Z2980 121)⟩,⟨⟨(R Z588 u28 28),Z4065,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1507,(R u112 Z2261 112),Z3351⟩,⟨(R u112 Z812 112),(R u37 (R u1 Z1672 1) 37),Z2488,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R u57 Z2915 57)⟩,⟨⟨Z471,Z4002,Z471,Z471⟩,(R Z1364 u28 28),Z2117,(R u121 Z3040 121)⟩,⟨⟨(R Z644 u5 5),Z4084,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1536,(R u101 Z2320 101),Z3503⟩,⟨(R u85 (R u65 Z868 65) 85),Z1735,(R Z2591 u116 116),Z3755⟩⟩,⟨⟨⟨Z183,Z3944,Z183,Z183⟩,(R u85 Z1170 85),(R u110 (R u101 Z1939 101) 110),(R u121 Z2932 121)⟩,⟨⟨Z505,(R Z4022 u20 20),Z505,Z505⟩,(R u92 Z1428 92),Z2194,(R u64 Z3160 64)⟩,⟨⟨Z718,Z4109,Z718,Z718⟩,Z1558,(R u110 Z2374 110),Z3570⟩,⟨Z934,Z1771,Z2649,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,Z1818,(R u120 Z2793 120)⟩,⟨⟨Z335,Z3968,Z335,Z335⟩,Z1229,(R (R Z2036 u48 48) u56 56),(R u57 Z2952 57)⟩,⟨⟨Z545,Z4048,Z545,Z545⟩,(R u21 Z1452 21),Z2239,Z3319⟩,⟨⟨Z780,Z4146,Z780,Z780⟩,(R u64 Z1610 64),(R u127 Z2427 127),Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R Z1869 u116 116),Z2851⟩,⟨⟨(R u65 Z441 65),Z3988,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1310 u28 28),(R u57 Z2067 57),(R u57 Z3002 57)⟩,⟨⟨Z592,Z4069,Z592,Z592⟩,Z1515,(R u112 Z2266 112),Z3432⟩,⟨(R u112 Z818 112),(R u101 (R u65 Z1698 65) 101),Z2537,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3929,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,Z1905,(R u57 Z2919 57)⟩,⟨⟨Z475,Z4006,Z475,Z475⟩,(R u92 Z1372 92),(R Z2140 u46 46),(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z656,Z4090,Z656,Z656⟩,Z1540,(R u112 (R u110 Z2359 110) 112),Z3521⟩,⟨Z901,Z1752,Z2597,Z3774⟩⟩,⟨⟨⟨Z188,Z3948,Z188,Z188⟩,Z1196,(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z513,(R Z4027 u20 20),Z513,Z513⟩,(R u92 Z1432 92),Z2214,(R u110 Z3194 110)⟩,⟨⟨Z734,Z4116,Z734,Z734⟩,(R u127 Z1583 127),Z2395,Z3578⟩,⟨(R Z957 u20 20),Z1782,(R u37 (R u21 Z2710 21) 37),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3888,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1049 21),Z1839,Z2797⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R u112 Z2046 112),(R u57 Z2956 57)⟩,⟨⟨Z554,Z4053,Z554,Z554⟩,(R u85 Z1481 85),Z2252,Z3325⟩,⟨⟨Z789,Z4152,Z789,Z789⟩,(R u92 Z1633 92),(R u112 (R u110 Z2465 110) 112),Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u37 Z1879 37),(R u120 Z2895 120)⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,(R u92 Z1325 92),(R u57 Z2080 57),(R u57 Z3015 57)⟩,⟨⟨(R u92 Z601 92),Z4074,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1519,Z2276,Z3439⟩,⟨(R u112 Z823 112),Z1723,Z2560,Z3715⟩⟩,⟨⟨⟨Z156,Z3934,Z156,Z156⟩,(R u21 Z1144 21),(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨⟨Z488,Z4012,Z488,Z488⟩,Z1393,(R u110 Z2154 110),(R Z3129 u63 63)⟩,⟨⟨(R Z669 u69 69),Z4098,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1544,(R u112 (R u110 Z2366 110) 112),Z3546⟩,⟨Z921,Z1757,Z2618,Z3783⟩⟩,⟨⟨⟨Z262,Z3953,Z262,Z262⟩,Z1216,(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z519,(R Z4032 u20 20),Z519,Z519⟩,(R u92 Z1436 92),Z2220,(R u127 Z3257 127)⟩,⟨⟨Z753,Z4121,Z753,Z753⟩,(R u127 Z1588 127),(R u127 (R u112 Z2411 112) 127),Z3598⟩,⟨Z972,Z1797,(R u101 (R u85 Z2736 85) 101),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,Z1808,Z2770⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,Z1222,(R u101 Z1997 101),(R u121 Z2945 121)⟩,⟨⟨Z530,Z4038,Z530,Z530⟩,(R u92 Z1441 92),Z2226,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,Z1596,(R u112 Z2417 112),Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),Z1845,(R u120 Z2838 120)⟩,⟨⟨Z402,(R Z3981 u20 20),Z402,Z402⟩,(R u121 Z1268 121),(R u112 Z2052 112),(R u121 Z2977 121)⟩,⟨⟨Z560,Z4059,Z560,Z560⟩,(R u85 Z1493 85),Z2257,Z3339⟩,⟨⟨(R u112 Z807 112),Z4165,(R u112 Z807 112),(R u112 Z807 112)⟩,(R Z1656 u128 128),(R u112 (R u110 Z2474 110) 112),Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3922 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u101 Z1890 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z465,Z3997,Z465,Z465⟩,Z1355,(R u121 Z2106 121),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,Z1530,(R u110 (R u101 Z2310 101) 110),Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),Z1729,(R Z2588 u116 116),Z3724⟩⟩,⟨⟨⟨Z177,Z3941,Z177,Z177⟩,(R u85 Z1167 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z2929 57)⟩,⟨⟨Z500,(R Z4019 u20 20),Z500,Z500⟩,(R u92 Z1425 92),Z2191,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z697 u46 46),Z4106,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1552,(R u112 (R u110 Z2371 110) 112),Z3566⟩,⟨Z927,Z1763,(R Z2644 u116 116),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3872,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1020 92),Z1814,(R u120 Z2790 120)⟩,⟨⟨Z308,Z3965,Z308,Z308⟩,(R u120 Z1226 120),Z2011,(R u57 Z2949 57)⟩,⟨⟨Z539,Z4043,Z539,Z539⟩,(R u92 Z1445 92),Z2233,(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,Z1600,(R u127 Z2424 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R Z1865 u116 116),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z414 1),Z3985,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1293,(R u120 Z2056 120),(R u121 Z2981 121)⟩,⟨⟨(R Z589 u28 28),Z4066,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1511,(R u112 Z2262 112),Z3375⟩,⟨(R u112 Z813 112),(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3926,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1896 101),(R u57 Z2916 57)⟩,⟨⟨Z472,Z4003,Z472,Z472⟩,(R Z1365 u28 28),Z2132,(R u121 Z3041 121)⟩,⟨⟨Z645,Z4087,Z645,Z645⟩,Z1537,(R u101 Z2322 101),Z3505⟩,⟨(R u85 (R u65 Z873 65) 85),Z1749,Z2592,Z3756⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,(R u85 Z1171 85),(R u101 Z1941 101),(R u121 Z2933 121)⟩,⟨⟨Z506,(R Z4023 u20 20),Z506,Z506⟩,(R u92 Z1429 92),Z2195,(R u64 Z3162 64)⟩,⟨⟨Z724,Z4111,Z724,Z724⟩,Z1559,(R u110 Z2375 110),Z3572⟩,⟨Z936,Z1773,Z2650,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1029 92),Z1822,(R u120 Z2794 120)⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,Z1235,(R u112 Z2042 112),(R u57 Z2953 57)⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,(R u21 Z1462 21),Z2243,Z3321⟩,⟨⟨Z782,Z4148,Z782,Z782⟩,(R u64 Z1616 64),(R u127 Z2428 127),Z3651⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R Z1870 u116 116),(R u127 Z2852 127)⟩,⟨⟨(R u65 Z443 65),Z3989,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1311 u28 28),(R u57 Z2070 57),(R u57 Z3003 57)⟩,⟨⟨(R u92 Z597 92),Z4071,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1516,(R u112 Z2267 112),Z3433⟩,⟨(R u112 Z819 112),(R u101 (R u65 Z1703 65) 101),Z2541,Z3710⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,Z1129,(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨⟨Z476,Z4007,Z476,Z476⟩,(R u92 Z1373 92),Z2141,Z3105⟩,⟨⟨(R Z665 u69 69),Z4091,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1541,(R u110 Z2361 110),Z3522⟩,⟨Z903,Z1753,Z2604,Z3775⟩⟩,⟨⟨⟨Z189,Z3949,Z189,Z189⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨Z515,(R Z4028 u20 20),Z515,Z515⟩,(R u92 Z1433 92),Z2217,(R u110 Z3204 110)⟩,⟨⟨Z743,Z4117,Z743,Z743⟩,Z1585,Z2400,Z3579⟩,⟨(R Z959 u20 20),Z1785,(R u37 (R u21 Z2716 21) 37),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3891,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),Z1840,Z2804⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1248 57),(R u120 Z2047 120),(R u121 Z2973 121)⟩,⟨⟨Z556,Z4054,Z556,Z556⟩,(R u85 Z1482 85),Z2253,Z3327⟩,⟨⟨Z791,Z4156,Z791,Z791⟩,(R u92 Z1637 92),(R u112 Z2466 112),Z3658⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3918,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u37 Z1882 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,(R u92 Z1328 92),(R u121 Z2093 121),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u92 Z608 92),Z4076,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1521,(R u37 Z2287 37),Z3443⟩,⟨Z824,Z1724,Z2562,Z3716⟩⟩,⟨⟨⟨Z159,Z3935,Z159,Z159⟩,(R u85 Z1156 85),(R Z1931 u46 46),(R u57 Z2925 57)⟩,⟨⟨Z489,Z4013,Z489,Z489⟩,(R u92 Z1421 92),Z2167,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z670 u69 69),Z4099,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1545,(R u112 (R u110 Z2367 110) 112),Z3550⟩,⟨Z922,Z1758,Z2620,Z3784⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1217 120),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z520,Z4034,Z520,Z520⟩,(R u92 Z1437 92),Z2221,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z756,Z4122,Z756,Z756⟩,(R u127 Z1589 127),(R u112 Z2413 112),Z3602⟩,⟨Z980,Z1798,(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,Z988,Z1809,Z2771⟩,⟨⟨(R Z296 u69 69),Z3962,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1223 120),(R u101 Z1998 101),Z2946⟩,⟨⟨Z531,Z4039,Z531,Z531⟩,(R u92 Z1442 92),Z2227,(R u127 Z3263 127)⟩,⟨⟨Z773,Z4130,Z773,Z773⟩,(R u127 Z1597 127),(R u127 (R u112 Z2418 112) 127),Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3900 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),Z1848,(R u120 Z2839 120)⟩,⟨⟨Z403,(R Z3982 u20 20),Z403,Z403⟩,(R u121 Z1271 121),(R u120 Z2053 120),(R u121 Z2978 121)⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,Z1496,Z2259,Z3341⟩,⟨(R u112 Z810 112),Z1659,(R u112 (R u110 Z2476 110) 112),Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z469,Z3998,Z469,Z469⟩,(R Z1362 u28 28),(R u121 Z2109 121),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z621,Z4082,Z621,Z621⟩,Z1532,(R u110 (R u101 Z2311 101) 110),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),Z1730,(R Z2589 u116 116),Z3752⟩⟩,⟨⟨⟨Z181,Z3942,Z181,Z181⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u121 Z2930 121)⟩,⟨⟨Z501,(R Z4020 u20 20),Z501,Z501⟩,(R u92 Z1426 92),Z2192,(R u121 Z3150 121)⟩,⟨⟨(R u110 Z701 110),Z4107,(R u110 Z701 110),(R u110 Z701 110)⟩,Z1553,(R u110 Z2372 110),Z3568⟩,⟨Z929,Z1765,(R Z2645 u116 116),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1023 92),Z1815,(R u120 Z2791 120)⟩,⟨⟨Z331,Z3966,Z331,Z331⟩,(R u120 Z1227 120),Z2018,(R u57 Z2950 57)⟩,⟨⟨Z542,Z4044,Z542,Z542⟩,(R u92 Z1446 92),Z2237,Z3317⟩,⟨⟨Z778,Z4143,Z778,Z778⟩,Z1606,(R u127 Z2425 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3904,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R Z1867 u116 116),(R u127 Z2849 127)⟩,⟨⟨Z429,Z3986,Z429,Z429⟩,Z1305,(R u120 (R u112 Z2057 112) 120),(R u121 Z2982 121)⟩,⟨⟨(R Z590 u28 28),Z4067,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1512,Z2263,Z3403⟩,⟨Z815,(R u37 (R u1 Z1678 1) 37),Z2511,Z3692⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3927,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u101 Z1898 101),(R u57 Z2917 57)⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,(R Z1366 u28 28),(R Z2138 u46 46),Z3052⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,Z1538,(R u112 (R u110 Z2356 110) 112),Z3506⟩,⟨(R u85 (R u65 Z875 65) 85),Z1750,(R Z2593 u116 116),Z3757⟩⟩,⟨⟨⟨Z186,Z3946,Z186,Z186⟩,Z1182,Z1958,(R u121 Z2934 121)⟩,⟨⟨Z509,(R Z4024 u20 20),Z509,Z509⟩,(R u92 Z1430 92),Z2196,(R u64 Z3173 64)⟩,⟨⟨Z725,Z4112,Z725,Z725⟩,(R Z1577 u63 63),(R u110 Z2380 110),Z3574⟩,⟨Z954,Z1774,Z2655,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1032 92),Z1828,(R u120 Z2795 120)⟩,⟨⟨Z346,Z3970,Z346,Z346⟩,(R u57 Z1239 57),(R u120 Z2043 120),(R u57 Z2954 57)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1470,(R u112 Z2250 112),Z3322⟩,⟨⟨Z783,Z4149,Z783,Z783⟩,(R u64 Z1622 64),(R u112 (R u110 Z2462 110) 112),Z3652⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3911,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u37 Z1873 37),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1312 u28 28),(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨(R u92 Z599 92),Z4072,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1517,(R u112 Z2268 112),Z3436⟩,⟨(R u112 Z821 112),(R u101 (R u65 Z1704 65) 101),Z2551,Z3712⟩⟩,⟨⟨⟨Z148,Z3932,Z148,Z148⟩,(R u21 Z1140 21),(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,(R u92 Z1375 92),(R Z2142 u46 46),(R u57 Z3111 57)⟩,⟨⟨(R Z666 u69 69),Z4092,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1542,(R u110 Z2362 110),Z3524⟩,⟨(R Z904 u20 20),Z1754,Z2615,Z3776⟩⟩,⟨⟨⟨Z247,Z3950,Z247,Z247⟩,Z1213,(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨Z516,(R Z4029 u20 20),Z516,Z516⟩,(R u92 Z1434 92),Z2218,(R Z3206 u128 128)⟩,⟨⟨Z747,Z4118,Z747,Z747⟩,(R u127 Z1586 127),(R (R Z2406 u48 48) u63 63),Z3591⟩,⟨Z969,Z1788,(R u37 (R u21 Z2719 21) 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1052 21),Z1842,Z2806⟩,⟨⟨Z365,Z3975,Z365,Z365⟩,(R u57 Z1251 57),(R u112 Z2048 112),(R u121 Z2974 121)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,(R u85 Z1484 85),(R u112 Z2254 112),Z3328⟩,⟨⟨Z794,Z4157,Z794,Z794⟩,(R u92 Z1638 92),(R u112 Z2468 112),Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3919,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u37 Z1885 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z460,Z3994,Z460,Z460⟩,Z1339,(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨⟨(R u92 Z610 92),Z4077,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1524,(R u37 Z2290 37),Z3456⟩,⟨Z830,Z1726,Z2563,Z3718⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3937,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z491,Z4014,Z491,Z491⟩,(R u92 Z1422 92),Z2170,(R u121 Z3137 121)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,Z1546,(R u112 (R u110 Z2368 110) 112),Z3560⟩,⟨Z924,Z1760,Z2639,Z3786⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,(R u120 Z1218 120),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z521,Z4035,Z521,Z521⟩,(R u92 Z1438 92),Z2222,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z762,Z4125,Z762,Z762⟩,Z1591,(R u127 (R u112 Z2414 112) 127),Z3610⟩,⟨Z981,Z1799,(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,Z1811,(R Z2776 u56 56)⟩,⟨⟨(R Z298 u69 69),(R Z3963 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),(R u101 Z2000 101),(R u57 Z2947 57)⟩,⟨⟨Z532,Z4040,Z532,Z532⟩,(R u92 Z1443 92),Z2231,(R u64 Z3277 64)⟩,⟨⟨Z774,Z4131,Z774,Z774⟩,(R u127 Z1598 127),(R u127 Z2420 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z1855,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,(R u121 Z1274 121),(R u120 (R u112 Z2054 112) 120),(R u121 Z2979 121)⟩,⟨⟨(R Z586 u28 28),Z4063,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1500,(R u112 Z2260 112),Z3345⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),(R (R u112 Z2486 112) u128 128),Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u101 Z1894 101),(R u57 Z2914 57)⟩,⟨⟨Z470,Z4001,Z470,Z470⟩,(R Z1363 u28 28),Z2112,(R u121 Z3039 121)⟩,⟨⟨Z622,Z4083,Z622,Z622⟩,Z1533,(R u101 Z2317 101),Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),Z1732,(R Z2590 u116 116),Z3754⟩⟩,⟨⟨⟨Z182,(R Z3943 u20 20),Z182,Z182⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨⟨Z502,(R Z4021 u20 20),Z502,Z502⟩,(R u92 Z1427 92),Z2193,Z3158⟩,⟨⟨(R u110 Z707 110),Z4108,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1554,(R u110 Z2373 110),Z3569⟩,⟨Z930,Z1770,Z2646,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1026 92),Z1817,(R u120 Z2792 120)⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,(R u120 Z1228 120),Z2024,(R u57 Z2951 57)⟩,⟨⟨Z543,Z4047,Z543,Z543⟩,(R u21 Z1449 21),Z2238,Z3318⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,Z1609,Z2426,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),(R Z1868 u116 116),(R u127 Z2850 127)⟩,⟨⟨(R u65 Z434 65),Z3987,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1309 u28 28),Z2064,(R u57 Z3001 57)⟩,⟨⟨(R Z591 u28 28),Z4068,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1513,Z2264,Z3427⟩,⟨(R u112 Z816 112),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2918 57)⟩,⟨⟨Z474,Z4005,Z474,Z474⟩,Z1367,(R Z2139 u46 46),(R Z3076 u28 28)⟩,⟨⟨Z648,Z4089,Z648,Z648⟩,Z1539,(R u112 (R u110 Z2358 110) 112),Z3517⟩,⟨Z883,Z1751,Z2594,Z3763⟩⟩,⟨⟨⟨Z187,Z3947,Z187,Z187⟩,Z1190,(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z512,(R Z4026 u20 20),Z512,Z512⟩,(R u92 Z1431 92),Z2201,(R Z3183 u46 46)⟩,⟨⟨Z727,Z4114,Z727,Z727⟩,Z1582,Z2382,Z3577⟩,⟨Z956,Z1775,Z2661,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3887,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1038 u116 116),Z1834,Z2796⟩,⟨⟨(R Z347 u69 69),Z3971,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1242 57),(R u120 (R u112 Z2045 112) 120),(R u57 Z2955 57)⟩,⟨⟨Z551,Z4052,Z551,Z551⟩,(R u85 Z1475 85),Z2251,Z3323⟩,⟨⟨Z788,Z4151,Z788,Z788⟩,(R Z1627 u28 28),(R u112 (R u110 Z2463 110) 112),Z3653⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u37 Z1875 37),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z450 65),Z3991,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1314 u28 28),(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨Z600,Z4073,Z600,Z600⟩,Z1518,Z2273,Z3437⟩,⟨(R u112 Z822 112),Z1712,Z2557,Z3713⟩⟩,⟨⟨⟨Z150,Z3933,Z150,Z150⟩,(R u21 Z1142 21),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨Z479,Z4011,Z479,Z479⟩,(R u92 Z1376 92),(R Z2143 u46 46),(R u57 Z3112 57)⟩,⟨⟨(R Z668 u69 69),Z4097,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1543,(R u110 Z2365 110),Z3525⟩,⟨(R Z906 u20 20),Z1755,Z2616,Z3780⟩⟩,⟨⟨⟨Z261,Z3951,Z261,Z261⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨Z518,(R Z4031 u20 20),Z518,Z518⟩,(R u92 Z1435 92),Z2219,(R u127 Z3252 127)⟩,⟨⟨Z749,Z4119,Z749,Z749⟩,Z1587,(R u112 Z2409 112),Z3596⟩,⟨Z971,Z1796,(R u37 (R u21 Z2720 21) 37),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1053 21),Z1843,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z396,Z3978,Z396,Z396⟩,Z1256,(R u120 Z2049 120),(R u121 Z2975 121)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,(R u85 Z1487 85),(R u112 Z2255 112),Z3331⟩,⟨⟨Z805,Z4158,Z805,Z805⟩,Z1640,(R u112 Z2470 112),Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z462,Z3995,Z462,Z462⟩,Z1341,(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨⟨Z613,Z4079,Z613,Z613⟩,Z1527,(R u110 (R u101 Z2304 101) 110),Z3458⟩,⟨(R u21 (R u1 Z836 1) 21),Z1727,Z2565,Z3721⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,(R u85 Z1159 85),(R u110 (R u101 Z1933 101) 110),(R u57 Z2927 57)⟩,⟨⟨Z492,(R Z4017 u20 20),Z492,Z492⟩,(R u92 Z1423 92),Z2179,(R u121 Z3138 121)⟩,⟨⟨(R Z694 u46 46),Z4103,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1547,(R u112 (R u110 Z2369 110) 112),Z3563⟩,⟨Z925,Z1761,(R Z2641 u116 116),Z3789⟩⟩,⟨⟨⟨Z288,Z3958,Z288,Z288⟩,Z1219,(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,(R u92 Z1439 92),Z2223,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z764,Z4126,Z764,Z764⟩,(R u127 Z1592 127),(R u112 Z2415 112),Z3612⟩,⟨Z982,Z1800,(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
