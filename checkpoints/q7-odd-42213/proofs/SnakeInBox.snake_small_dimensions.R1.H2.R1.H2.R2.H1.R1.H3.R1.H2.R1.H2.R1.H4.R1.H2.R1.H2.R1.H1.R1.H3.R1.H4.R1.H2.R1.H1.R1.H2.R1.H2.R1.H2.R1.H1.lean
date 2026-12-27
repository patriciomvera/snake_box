import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2695722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044899) (lf 57349) (lf 57349)) (lf 3288703013) (lf 5704818709) (lf 8389615707)) (node (node (lf 927837190414786694) (lf 16644595832) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094074917) (lf 6510338139) (lf 3178789)) (node (lf 87421711769747) (lf 9298010295745849426076) (lf 66527500755017) (lf 3408231)) (node (lf 8265006124671624773784) (lf 12175328519692063703106) (lf 62129722499121) (lf 123155503644696))) (node (node (node (lf 9463472261) (lf 11275165736) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 8120967255) (lf 139105067180221)) (node (node (lf 14161207443) (lf 15435874388) (lf 14161207443) (lf 14161207443)) (lf 12752142486) (lf 6510338141) (lf 3473717)) (node (lf 8117288054694580748428) (lf 4362575921) (lf 136904835915945) (lf 3252619)) (node (lf 99517413531813) (lf 7315497029) (lf 958563) (lf 10469572636))) (node (node (node (lf 13355786375) (lf 131953475846196) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 6376104027) (lf 141304224686305)) (node (node (lf 810733704834072708) (lf 15033262176) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819341499) (lf 55531981545509) (lf 3227975)) (node (lf 1318945) (lf 1597507) (lf 68727060930661) (lf 3506559)) (node (lf 15503515783) (lf 16040714439) (lf 2056419) (lf 13087522846))) (node (node (node (lf 24740957921293) (lf 589891) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607913) (lf 53332555767837) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 16107044971) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187765) (lf 108203214782563847118569510) (lf 3391835)) (node (lf 123705863954589) (lf 56630151028807) (lf 7584211047) (lf 15771762704)) (node (lf 1044931881915957412) (lf 123709085573265) (lf 16712114357) (lf 12886237248)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 6376054855) (lf 16980599003)) (node (node (lf 6493974569610265067656) (lf 14362001480) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996995733) (lf 6376087639) (lf 3375401)) (node (lf 837756402579759250) (lf 4362592287) (lf 62129454227529) (lf 3539303)) (node (lf 319523) (lf 1925325) (lf 13577312604388730732592) (lf 15771828248))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 8120885273) (lf 9445872513899808129212)) (node (node (lf 29139004465157) (lf 16643981396) (lf 29139004465157) (lf 29139004465157)) (lf 4362510361) (lf 141302345490641) (lf 3350935)) (node (lf 86441664369572614550798350) (lf 106115691323553) (lf 136905372803241) (lf 3375485)) (node (lf 99517413499013) (lf 15906480269) (lf 974899) (lf 125354795368476))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 14832853147) (lf 141303956250817)) (node (node (lf 118207768879251) (lf 138553498501216) (lf 118207768879251) (lf 118207768879251)) (lf 16845889723) (lf 107598678076771388835266596) (lf 3244363)) (node (lf 35736342749209) (lf 1614019) (lf 68727060930605) (lf 86871082516496)) (node (lf 2751782949) (lf 8781650092566125265038) (lf 1728691) (lf 123155906297886))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320592) (lf 68725718556749) (lf 3375377)) (node (node (lf 88520954912905) (lf 16912449643) (lf 88520954912905) (lf 88520954912905)) (lf 139100906021045) (lf 1071984270166999238) (lf 3318163)) (node (lf 123705863954577) (lf 56630687883271) (lf 7449927759) (lf 85772107743256)) (node (lf 10994736881380318609442) (lf 1080987069898670284) (lf 991351) (lf 1335368)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 118211594469526) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 876616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319574676) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 15944730714125) (lf 12953575583) (lf 66528037642313) (lf 3441009)) (node (lf 1368227) (lf 1794243) (lf 132507057660081) (lf 86871887822876))) (node (node (node (lf 1105927) (lf 12080185396) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 8120868937) (lf 1720442135784570942)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 8120606745) (lf 1013431976714698912) (lf 3473729)) (node (lf 87421577519247) (lf 141300197728433) (lf 909419) (lf 3473789)) (node (lf 1368103) (lf 6375989319) (lf 811091) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 123158187999296) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 1810525) (lf 1157563658807279808)) (node (node (lf 10268893319) (lf 131956697071716) (lf 10268893319) (lf 10268893319)) (lf 68723839311931) (lf 9003056068993060733092) (lf 3178833)) (node (lf 35736342732817) (lf 55530505183301) (lf 139104396091597) (lf 105562780467216)) (node (lf 89464347790445215167578120) (lf 62127843418185) (lf 8389566565) (lf 131951999451166))) (node (node (node (lf 918828891648401540) (lf 15301640259) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482931) (lf 139103322218715) (lf 3244315)) (node (node (lf 87971199107208) (lf 138555109113976) (lf 87971199107208) (lf 87971199107208)) (lf 106115557073053) (lf 1908841) (lf 3514795)) (node (lf 123705863938201) (lf 963883583311200390) (lf 1080995317913796782) (lf 92369177608216)) (node (lf 1925293) (lf 6107603027) (lf 7986798679) (lf 14362632278)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 5839167561) (lf 14020088513050138345532)) (node (node (lf 10134659219) (lf 16912449608) (lf 10134659219) (lf 10134659219)) (lf 12819259559) (lf 123710025162911) (lf 3391789)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 136904835916005) (lf 3359091)) (node (lf 55528894308389) (lf 5436448837) (lf 9445818464107209818288) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 6510157849) (lf 14093861976347205419070)) (node (node (lf 99516339658901) (lf 136353804124246) (lf 99516339658901) (lf 99516339658901)) (lf 8120508441) (lf 6913040483) (lf 3178821)) (node (lf 8191075032088930599054) (lf 1153027620231151792) (lf 1958123) (lf 3383707)) (node (lf 11745435815) (lf 14027448519) (lf 2056437) (lf 10940039198))) (node (node (node (lf 92919001325701) (lf 15772155968) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766673) (lf 51133398294557) (lf 3293443)) (node (node (lf 14429642899) (lf 15772467302) (lf 14429642899) (lf 14429642899)) (lf 68723839311917) (lf 108203214782563847118798918) (lf 3490133)) (node (lf 53330676293649) (lf 97926090784102505085681668) (lf 8855504637150434525356) (lf 117657408552976)) (node (lf 128104447402121) (lf 62127843385361) (lf 7852564533) (lf 11275624488))) (node (node (node (lf 43432789811215) (lf 1597547) (lf 43432789811215) (lf 43432789811215)) (lf 1466515) (lf 139103322218653) (lf 3522845)) (node (lf 32437673631771) (lf 139100905971885) (lf 57731273498665) (lf 3457381)) (node (lf 123705863905425) (lf 4899528773) (lf 62129856946257) (lf 13087473688)) (node (lf 1532067) (lf 981902380672499858) (lf 17181909236) (lf 15302156388))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107462768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 51132995510293) (lf 8389615675)) (node (node (lf 927837191354310790) (lf 16912449603) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557072917) (lf 6510338135) (lf 3211559)) (node (lf 102815008792731) (lf 1564735) (lf 66527500754985) (lf 3424615)) (node (lf 8265006124671624773776) (lf 1695949) (lf 13577312605488510992464) (lf 125354526933016))) (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 6510272537) (lf 9445872513900345131228)) (node (node (lf 7748434236364146507923) (lf 876628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11946737814) (lf 53332690051153) (lf 3506485)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 136905372803301) (lf 3449251)) (node (lf 95119098552453) (lf 7315628109) (lf 1007735) (lf 10469670940))) (node (node (node (lf 11208351879) (lf 136351522422836) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 104576584825608357357961242) (lf 141304224686273)) (node (node (lf 1237015) (lf 15772418144) (lf 1237015) (lf 1237015)) (lf 12685107355) (lf 107598678076773038304280644) (lf 3293511)) (node (lf 18144022470673) (lf 565315) (lf 62129722662989) (lf 3539327)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 2056403) (lf 10603790366))) (node (node (node (lf 42333143965709) (lf 1597512) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 68725987057741) (lf 3547567)) (node (node (lf 1253401) (lf 16108052592) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 131407277777063) (lf 3440987)) (node (lf 88521357598865) (lf 56630687899719) (lf 62129856897103) (lf 131951059927056)) (node (lf 1044928033423917192) (lf 132506252353741) (lf 16980549861) (lf 1597475)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 103367511432038389123694614) (lf 16980598971)) (node (node (lf 7674566190327676371080) (lf 15033172040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 134702859460757) (lf 6376087583) (lf 3408169)) (node (lf 981886983818403986) (lf 4228341791) (lf 62129454227497) (lf 3285391)) (node (lf 417827) (lf 1695939) (lf 132507192107217) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 6510256201) (lf 9335178535360133824700)) (node (node (lf 46732801187861) (lf 16912449620) (lf 46732801187861) (lf 46732801187861)) (lf 8120705077) (lf 141302345490593) (lf 3375425)) (node (lf 86441664369572614550765582) (lf 141300197744817) (lf 1080992019110461608) (lf 3391869)) (node (lf 125906229502117) (lf 1695823) (lf 1007715) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 12885491776) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849705) (lf 14967070931) (lf 141303956119745)) (node (node (lf 87421443301511) (lf 126459138850916) (lf 87421443301511) (lf 87421443301511)) (lf 1548349) (lf 107598678076773038304034852) (lf 3260747)) (node (lf 35736342749201) (lf 1630403) (lf 68726792429645) (lf 10939924496)) (node (lf 3288670247) (lf 1712209) (lf 1126034062429536434) (lf 125354929586206))) (node (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 68725718556701) (lf 3178773)) (node (node (lf 720660063086346376) (lf 16913358972) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138605) (lf 1071984270166999206) (lf 3375457)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 7449927727) (lf 86871619387416)) (node (lf 1433773) (lf 1008921229322190992) (lf 8121147495) (lf 688163)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 122060220711062) (lf 14020088513050675347548)) (node (node (lf 7674638256168252833928) (lf 1925192) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098977826827436180) (lf 123710025195735) (lf 3260715)) (node (lf 51129237069845) (lf 12819325087) (lf 66528037642281) (lf 3457393)) (node (lf 1466531) (lf 1925339) (lf 141303419314385) (lf 10469269532))) (node (node (node (lf 1543626759) (lf 12080283700) (lf 1543626759) (lf 1543626759)) (lf 16040452263) (lf 5704851481) (lf 1720442135784439870)) (node (node (lf 99516071190675) (lf 14362173526) (lf 99516071190675) (lf 99516071190675)) (lf 4362412057) (lf 1153045214564941984) (lf 3506497)) (node (lf 105014032031895) (lf 141300197728417) (lf 876643) (lf 3506557)) (node (lf 56628003282983) (lf 7449731143) (lf 811059) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 125357211287616) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766697) (lf 53332555817045) (lf 3195139)) (node (node (lf 118207768879239) (lf 136354743648356) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 9003074083391570215076) (lf 3391829)) (node (lf 53330676293661) (lf 55531042054213) (lf 139104396091565) (lf 13087408144)) (node (lf 128104447402149) (lf 62128917192781) (lf 8389566549) (lf 136350046027806))) (node (node (node (lf 918828892453707908) (lf 15302418532) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550840499) (lf 123709890977949) (lf 3277083)) (node (lf 87971199090824) (lf 139101174472877) (lf 62129454243941) (lf 3375461)) (node (lf 123705863938193) (lf 1035941177349128326) (lf 1080995317913600174) (lf 98966247473176)) (node (lf 1433763) (lf 5839151123) (lf 2039929) (lf 15033172003)))) (node (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488437388) (lf 8120885333) (lf 114852565098911132447113276)) (node (node (lf 12013707411) (lf 14362001492) (lf 12013707411) (lf 12013707411)) (lf 12013854871) (lf 123710025097375) (lf 3375413)) (node (lf 103914654638235) (lf 4362592317) (lf 128108608659625) (lf 3391859)) (node (lf 55528088969221) (lf 6241787981) (lf 9445818464106941382832) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 8120967193) (lf 141304224751857)) (node (node (lf 99516071190661) (lf 138552827412566) (lf 99516071190661) (lf 99516071190661)) (lf 1531963) (lf 15504023779) (lf 3342661)) (node (lf 8191210140627843104918) (lf 1153027620231151776) (lf 1925347) (lf 3408255)) (node (lf 11342766215) (lf 14966989007) (lf 2007267) (lf 92369580261406))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607917) (lf 68725718605853) (lf 3326211)) (node (node (lf 10671546503) (lf 131956831289446) (lf 10671546503) (lf 10671546503)) (lf 68723839311901) (lf 108203214782563847118798886) (lf 3359063)) (node (lf 88521357631641) (lf 125907840311429) (lf 9298240007368015970476) (lf 123154966773776)) (node (lf 128104447385737) (lf 62128917192721) (lf 7852433461) (lf 12080021539))) (node (node (node (lf 87420906365063) (lf 1925315) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 1008927827197264028) (lf 3359007)) (node (lf 50029859676187) (lf 139100905971869) (lf 66528037642343) (lf 3506533)) (node (lf 123708011454617) (lf 5436416071) (lf 62129856946225) (lf 10201137176)) (node (lf 1925307) (lf 6241820755) (lf 16712106216) (lf 15435874339))))) (node (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 102762974726246480931749908) (lf 1007707)) (node (node (lf 82209907429036952849072136) (lf 16913031292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93091568025196665124454420) (lf 6510338127) (lf 3227943)) (node (lf 120407194837147) (lf 4362592315) (lf 57731273269289) (lf 3457383)) (node (lf 1335331) (lf 1679555) (lf 13577312605488510992432) (lf 126454038577176))) (node (node (node (lf 11074084997) (lf 131952670539816) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 8120885321) (lf 9445872513900345131196)) (node (node (lf 1220629) (lf 1925204) (lf 1220629) (lf 1220629)) (lf 12752044182) (lf 12986944728738600452128) (lf 3522869)) (node (lf 1302559) (lf 106115691421873) (lf 132506789388457) (lf 3187075)) (node (lf 99517145063557) (lf 14027432077) (lf 974947) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 14967087323) (lf 141304224555201)) (node (node (lf 10256777027746147745798) (lf 131956428636256) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 16845873339) (lf 107598678076773038304280612) (lf 3162443)) (node (lf 35736342749213) (lf 581699) (lf 62129722662957) (lf 83572547584016)) (node (lf 1384489) (lf 16040845519) (lf 2056371) (lf 10603888670))) (node (node (node (lf 86321394720901) (lf 688195) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497320616) (lf 53332555702301) (lf 3383707)) (node (node (lf 88520954929301) (lf 16643981419) (lf 88520954929301) (lf 88520954929301)) (lf 139101174472891) (lf 128108608413863) (lf 3178845)) (node (lf 106113677910169) (lf 56629748359175) (lf 7584211023) (lf 136349106503696)) (node (lf 1044931881915957384) (lf 123709085556881) (lf 16980549813) (lf 1335363)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 122060220809414) (lf 16846119099)) (node (node (lf 7674638247921714299016) (lf 15301640264) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846776247694688404) (lf 6376054815) (lf 3162411)) (node (lf 981886983952621714) (lf 12953575611) (lf 66527500738601) (lf 3375473)) (node (lf 811043) (lf 1794255) (lf 141303419363505) (lf 136349643374616))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 8120967253) (lf 9445872510601273245884)) (node (node (lf 46732801122309) (lf 123159664394326) (lf 46732801122309) (lf 46732801122309)) (lf 3557105689) (lf 123709890896033) (lf 3408193)) (node (lf 88521357615255) (lf 141300197744801) (lf 1925227) (lf 3416479)) (node (lf 125906229436549) (lf 5436465223) (lf 1007699) (lf 10469859356))) (node (node (node (lf 79791760533807327459983364) (lf 12885590080) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783057) (lf 14967070875) (lf 141303419248833)) (node (node (lf 10671562903) (lf 15301697636) (lf 10671562903) (lf 10671562903)) (lf 35738222026805) (lf 9003074085041039229124) (lf 3293515)) (node (lf 53330676293663) (lf 1728707) (lf 68726792429613) (lf 92368640737296)) (node (lf 3288670245) (lf 62127843434569) (lf 2007157) (lf 126454441230366))) (node (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 3959857203) (lf 68725718491165) (lf 3211543)) (node (node (lf 87971199107220) (lf 136355548954736) (lf 87971199107220) (lf 87971199107220)) (lf 106115557138589) (lf 1044962122311188646) (lf 3408225)) (node (lf 88521223381137) (lf 127008023109831) (lf 132507192058063) (lf 10200834072)) (node (lf 1417379) (lf 1080978823360118928) (lf 974951) (lf 1335380)))) (node (node (node (node (lf 1597587) (lf 11274879016) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 999917328870719638) (lf 14020088513050675347516)) (node (node (lf 1543675923) (lf 16107044936) (lf 1543675923) (lf 1543675923)) (lf 9002857884217955877012) (lf 123710025195679) (lf 3309867)) (node (lf 51129237069837) (lf 12819226783) (lf 62129453998121) (lf 3482023)) (node (lf 1859747) (lf 1053962173398220994) (lf 141303419314353) (lf 10940022812))) (node (node (node (lf 2617368583) (lf 117659824472116) (lf 2617368583) (lf 2617368583)) (lf 12819226767) (lf 8120868889) (lf 1720442135247568958)) (node (node (lf 99516339626131) (lf 15772336214) (lf 99516339626131) (lf 99516339626131)) (lf 8120705065) (lf 1153045214564843680) (lf 3522881)) (node (lf 105014031999119) (lf 141300197630113) (lf 1007723) (lf 3539325)) (node (lf 56627600613383) (lf 5302181903) (lf 679987) (lf 138548935098396))) (node (node (node (lf 84122371432581) (lf 126456722931776) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 68725987057755) (lf 3227907)) (node (node (lf 14429659287) (lf 138553766936676) (lf 14429659287) (lf 14429659287)) (lf 35738221977629) (lf 1892455) (lf 3424597)) (node (lf 35736342700049) (lf 55531042086981) (lf 139104127590605) (lf 9664266256)) (node (lf 97318121824393) (lf 62128917192777) (lf 8389566517) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 15435874371) (lf 17043571204103) (lf 17043571204103)) (lf 12148170899) (lf 139103322218701) (lf 3326235)) (node (lf 1269787) (lf 139101174472861) (lf 66527500755045) (lf 3391845)) (node (lf 123708011454621) (lf 1035945575395639430) (lf 1076488969238724782) (lf 105563317338136)) (node (lf 1532079) (lf 14698602707) (lf 140754200461544) (lf 15033720928)))) (node (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 5839167513) (lf 14020088509751603462204)) (node (node (lf 14161191059) (lf 15033172052) (lf 14161191059) (lf 14161191059)) (lf 12819161239) (lf 1008928926708908190) (lf 3391797)) (node (lf 88521223348365) (lf 35738356260913) (lf 136905372803303) (lf 3506547)) (node (lf 55528894341157) (lf 7315529805) (lf 9445818463007429755056) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 12080472116) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 8120770585) (lf 141304224751841)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 8634112179769926238370) (lf 3162439)) (node (lf 8191210140627843104910) (lf 1153027620231053472) (lf 2056427) (lf 3441023)) (node (lf 15503532199) (lf 16040730831) (lf 2007251) (lf 98966650126366))) (node (node (node (lf 756683911430455428) (lf 136352327729216) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030833297) (lf 53332555767885) (lf 3350935)) (node (node (lf 14429708439) (lf 136354877866086) (lf 14429708439) (lf 14429708439)) (lf 68723570810925) (lf 108202919607636519910162470) (lf 3424599)) (node (lf 88521357631633) (lf 112163408068740) (lf 9298226494919463764140) (lf 125353990062096)) (node (lf 128104984289417) (lf 101553310987325458780586000) (lf 16980582645) (lf 12080930868))) (node (node (node (lf 113809185431687) (lf 16107044931) (lf 113809185431687) (lf 113809185431687)) (lf 3557187621) (lf 1135028616763637916) (lf 3440927)) (node (lf 32437673615379) (lf 7084401006900703232156) (lf 62129454243913) (lf 3539301)) (node (lf 123708011454609) (lf 5436416069) (lf 62129856913457) (lf 10201235480)) (node (lf 1053944579064430754) (lf 6241820741) (lf 17181909224) (lf 1335403))))) (node (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1761367) (lf 1007675)) (node (node (lf 82209907429036952849055752) (lf 688200) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915996995749) (lf 6510338079) (lf 3309863)) (node (lf 120409073885339) (lf 4362592303) (lf 66528037642341) (lf 3506535)) (node (lf 303139) (lf 1794253) (lf 13577312605488242360368) (lf 10201423896))) (node (node (node (lf 10000375941) (lf 136350717116456) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 5839069209) (lf 9445872513900345000124)) (node (node (lf 29139004465171) (lf 16107044948) (lf 29139004465171) (lf 29139004465171)) (lf 4362510377) (lf 123710025212065) (lf 3391803)) (node (lf 86441664369572614550798358) (lf 141300197744829) (lf 136904835899561) (lf 3219847)) (node (lf 125906229469349) (lf 15906480325) (lf 974931) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 14832853203) (lf 141303956250849)) (node (node (lf 10268893331) (lf 136354475212896) (lf 10268893331) (lf 10268893331)) (lf 12819325083) (lf 107598678058756990325784612) (lf 3195211)) (node (lf 53328528793629) (lf 811075) (lf 68727060930637) (lf 85771570872336)) (node (lf 26940786663461) (lf 16040714383) (lf 1859763) (lf 117658348077086))) (node (node (node (lf 95117487743109) (lf 1597524) (lf 95117487743109) (lf 95117487743109)) (lf 8855234388183685070992) (lf 68725987057693) (lf 3227913)) (node (node (lf 84122774184073) (lf 16644923512) (lf 84122774184073) (lf 84122774184073)) (lf 103916399665309) (lf 127008828350631) (lf 3211615)) (node (lf 123705863954585) (lf 56630687948871) (lf 7584210991) (lf 138548129792016)) (node (lf 1044931881915941000) (lf 132506252353681) (lf 16443547829) (lf 589859)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 122060220809366) (lf 1135045110511911098)) (node (node (lf 7674638256168252850316) (lf 15435874376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319574692) (lf 6375989279) (lf 3195179)) (node (lf 1286173) (lf 12953575599) (lf 57731139051561) (lf 3408241)) (node (lf 1351843) (lf 1925327) (lf 132507057856721) (lf 138548666662936))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 6510256153) (lf 1720442135784570974)) (node (node (lf 83418980732527781374738436) (lf 125358687682646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8120606761) (lf 1153045214564942032) (lf 3440961)) (node (lf 122608365609119) (lf 106115557105825) (lf 893035) (lf 3441021)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 1007667) (lf 15771861020))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 9224371956933029675162) (lf 1157563659344281824)) (node (node (lf 118208171548823) (lf 15772450916) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026781) (lf 9003074085041039229092) (lf 3342667)) (node (lf 35736342732825) (lf 1859779) (lf 139104396091621) (lf 98965710602256)) (node (lf 7046832169) (lf 62128917192783) (lf 8389599349) (lf 15771877406))) (node (node (node (lf 112711552835717) (lf 15033983072) (lf 112711552835717) (lf 112711552835717)) (lf 3557187603) (lf 105181121517887267174711324) (lf 3162395)) (node (node (lf 84122707067016) (lf 138554572243056) (lf 84122707067016) (lf 84122707067016)) (lf 139101174472885) (lf 1071983720075411622) (lf 3490145)) (node (lf 106113677893785) (lf 127008023044231) (lf 132507192058031) (lf 10939990040)) (node (lf 1532077) (lf 5839167571) (lf 974935) (lf 14362001443)))) (node (node (node (node (lf 873787397950718084) (lf 11274977320) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 6510272597) (lf 14020088513050675216444)) (node (node (lf 1812111379) (lf 16643981384) (lf 1812111379) (lf 1812111379)) (lf 1098981675319459988) (lf 123710025162959) (lf 3326251)) (node (lf 85837127663781805736280084) (lf 864796144299262110) (lf 132506789404901) (lf 3539313)) (node (lf 1351717) (lf 1679437) (lf 9445818464107210014928) (lf 92369446043676))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 8120967241) (lf 1720439936224313406)) (node (node (lf 86321931657349) (lf 131955757547606) (lf 86321931657349) (lf 86321931657349)) (lf 8120705049) (lf 1153045214430625952) (lf 3547567)) (node (lf 122608365592727) (lf 869299194305052832) (lf 1941739) (lf 3359103)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 111830139851395718072385586) (lf 10603487262))) (node (node (node (lf 92918464454789) (lf 12885778496) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 68725718605909) (lf 3252619)) (node (node (lf 10671546515) (lf 15435915366) (lf 10671546515) (lf 10671546515)) (lf 68723839311925) (lf 61029942616103) (lf 3473749)) (node (lf 53330676293657) (lf 55531042021381) (lf 130307497500845) (lf 9664364560)) (node (lf 128104984289447) (lf 53331750363153) (lf 7852564565) (lf 11274616867))) (node (node (node (lf 25840603766799) (lf 1925187) (lf 25840603766799) (lf 25840603766799)) (lf 1532083) (lf 123709890863261) (lf 3490077)) (node (lf 17044376608787) (lf 103915996946589) (lf 57731273498697) (lf 3424613)) (node (lf 106113677861009) (lf 44535120453701) (lf 1974385) (lf 10201096216)) (node (lf 1925295) (lf 14430134419) (lf 140754200461544) (lf 15301640227)))) (node (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 6510272585) (lf 141304224768189)) (node (node (lf 10403111059) (lf 15301640276) (lf 10403111059) (lf 10403111059)) (lf 12752142502) (lf 1843297) (lf 3424565)) (node (lf 6936696433977169445004) (lf 4362592305) (lf 132506789404841) (lf 3539315)) (node (lf 88253503491431971867082756) (lf 6241755205) (lf 1007733) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 1794139) (lf 141304224751809)) (node (node (lf 702645114753925252) (lf 126458870415456) (lf 702645114753925252) (lf 702645114753925252)) (lf 94905178124558541550665754) (lf 1876069) (lf 3211591)) (node (lf 8191210140627843072142) (lf 1153027620096835744) (lf 1941613) (lf 3473791)) (node (lf 15503581351) (lf 14966972615) (lf 2007219) (lf 105563719991326))) (node (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (lf 106114751733905) (lf 68725987057749) (lf 3416479)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 68723570810909) (lf 108203214755541699262988326) (lf 3490135)) (node (lf 106113677910173) (lf 1630279) (lf 1957999) (lf 126453501706256)) (node (lf 792726454291169416) (lf 132506252353743) (lf 16712114405) (lf 12885426211))) (node (node (node (lf 96217938927759) (lf 16643981379) (lf 96217938927759) (lf 96217938927759)) (lf 3557187605) (lf 1826911) (lf 3522847)) (node (lf 10404369013426366930962) (lf 9298023808194401632412) (lf 62129454243881) (lf 3359079)) (node (lf 7084274890716363292816) (lf 44535120437257) (lf 62129856716849) (lf 117657945423896)) (node (lf 1417261) (lf 6241820693) (lf 1024123) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ce21b842d110d 0x23d644d84211139 0x23d4216841b1159 0x13c02a801691eb) (w 0xa342df829691ef 0x2f40d482f7051b 0xa5e13882a08353 0x23e605e81a50519)) (q (w 0x18ca47dc5ff0c65 0x1bd22d3c5a70b5a 0x23fe38788fd8e5a 0x16e631685b90c51) (w 0x1caa314c2ed0521 0x2406376862d8e5a 0x75419b49038c26 0x241e2e384ea920b))) (q (q (w 0x232484c5610c61 0x1f61ca807300fa 0x242e05980bb002d 0x1ca4486c7390e6d) (w 0x123430b8633121f 0x1c3a488c5ff0bde 0x160c30989138c5a 0x18e62d58638922b)) (q (w 0x245e33287370c6d 0x24662f085e511e1 0x246e31f863d10a1 0x246c464864b10bd) (w 0x247e0b380f0923b 0x1362490c16501e1 0x245c35549238972 0x18e631c84d8922f)))) (q (q (q (w 0x1b1a492c72d0d59 0x5943e449278e4e 0x1c642db492982f6 0x1c8c34f492b8cca) (w 0x24be27d8586925b 0x1a6a369c72d0da5 0x1bc437746658cca 0x24c63a084a50ddf)) (q (w 0x17e2499c5ff0c5d 0x1c8c36a49358bba 0x24de24c840e8dab 0x1aaa49cc5ff0c61) (w 0x1ce4394493b8e72 0x24fe12981fc927b 0x1c324a0c3a90c55 0x251637f89438e72))) (q (q (w 0x251e2f085dd1089 0x1b324a4c72d0e1d 0x7a41c086950dd2 0x25360dd82a29297) (w 0x253e44b85e11061 0x189a4a8c2750521 0x1a5a4a9c5e505de 0x3c234bc1e90cba)) (q (w 0x25563d1884d02de 0x255e2fd85bd0821 0xa824acc1bb0549 0x2e4419495b84f2) (w 0x16fc151495d8f46 0x2586138829092bf 0x1a724b1c20d03f9 0x220400b469d8e5a))))) (q (q (q (q (w 0x15442dc4965900e 0x1b6437886a292cf 0x1136226849c92d3 0xa924b5c2fb0521) (w 0x24ec39b496d8372 0xa142da84049277 0x1b6637886d88b6b 0x20aa4b7c45f0f1d)) (q (w 0x21324b8c83702f6 0x21424b9c89d02f6 0x1f224bac17102de 0x103a4bbc17102b6) (w 0x1ce437f49798956 0x18ca4bec6f312f7 0x1724151497f8c0a 0x16be2d786329303))) (q (q (w 0x113a4bec97d09bd 0x11d4257444f8c12 0x261634a81e89307 0x1cda4c3c451096d) (w 0x262631889439286 0x24224c5c5bf0c45 0x24ee19185ed1276 0x26360b780b901e5)) (q (w 0x263e3dc87c1002d 0x26460c881930545 0x25ae13885e512d5 0x264e06880c7002d) (w 0x1cba496c92d0e5d 0x119c30b49958e46 0x10e42178886932f 0x266e2ff86169333)))) (q (q (q (w 0x22244cec42b1135 0x226421588aa933f 0x20c421588329343 0x269648786149347) (w 0x1dec4d3c42b0ef9 0x178415389a29353 0x8ac19b49ab8bf6 0x2c400b49ad845e)) (q (w 0x26c607689af816e 0x19dc0a382df0231 0x2c4330805f0f42 0x5c02e8733011e) (w 0x294011861307d2 0x3b40788541070e 0x225404187c3093a 0x1924188832d0656))) (q (q (w 0x10ac22f888d1096 0x240c252405f893e 0x2c43d1814708ce 0xf542a08023002e) (w 0x229c3e280ed01e2 0x227c3248311065a 0x11fc02f884d110e 0x3540df82a1081e)) (q (w 0x177c4d089a30bfe 0x16fc2e685dd0bc2 0x17ec0e281910b7a 0x1241a589ab1352) (w 0x13944cc899f06da 0x2054215881680bf 0xfa6492872a828f 0x17f402f81bd028d)))))) (q (q (q (q (q (w 0x2dc079405f89ca 0x19de20f88868cc3 0x17e02f8733882e 0x1daa306c60d0b95) (w 0x1c8432a4903829a 0x172a492c0030d22 0xbe40fe49ab8c1e 0x1cac30b49b385d2)) (q (w 0x9c4149465f8cbe 0x26de0df81fc936b 0x130a32dc65d0cb5 0x8540fe465d8b62) (w 0xa5c14982910626 0x2d400b49b984e2 0x9c44ddc291017a 0xb5c16d87730ed2))) (q (q (w 0x2d44a849bd8596 0x26fe05a896a92a3 0x25aa4e0c27703f9 0x17fc30949c3817a) (w 0x271e14b8772938b 0x172a4e4c5dd0ca1 0x17842fb49cb8c12 0x66428784c6939b)) (q (w 0x273e186833a8a1f 0x274642983531095 0x165a4e9c5df0be9 0x165c2ae859b0426) (w 0x15761f486148427 0xa2cdc6d50e5d 0xce232bc6570caa 0x4ea4eac22f0456)))) (q (q (q (w 0x150444a41038206 0x121c3e349d7911a 0xfd430649d98906 0x20c41a988388c1b) (w 0x6fc4e082a093b7 0x9c414749dd8322 0x278616485ca93bf 0x6440fe89dd04ee)) (q (w 0x9c441f49e3837e 0x2254287882493cb 0x27a62ef85fa93cf 0x1a924f5c3030c61) (w 0x24940f446638cc6 0x27b60d589de924b 0x130a348c69103d1 0x1b241c049ef8b56))) (q (q (w 0x27ce17081fc93e3 0xb9e17b82e703f9 0x1c4a1f4c3e90c39 0xac14847138e2a) (w 0x27de10a829093eb 0x17da4fcc63b0bed 0x27f62ee89fb8c7e 0x27fe1ea83db0ea9)) (q (w 0x6fc13882e71375 0xacc40c49bb8322 0x280e2df82a09403 0x19ba502c069011d) (w 0x964047466f8e4a 0x97612e808e940f 0x1862504c1010145 0xa9c42746198bfe))))) (q (q (q (q (w 0xa9c40b4a0b9032 0x1ce43444a0d909a 0x26bc0ad80ec941f 0x284e2a086129423) (w 0x15262a482dd0c29 0x1b9e1c089270dcd 0x17ea493c2470645 0xbac4f94a158bc2)) (q (w 0x85610a82fe93e7 0x26de17582e1136d 0x285e31789430b09 0x133a11dc5670476) (w 0x12c250cc4d1074e 0x1ce43794a1b8772 0x12341848632943b 0x288606682a0943f))) (q (q (w 0x1852511c5b30989 0x1bd439584cb0502 0x25d44d84a258baa 0x8c4041497581aa) (w 0x289e4c485849363 0x253c514c4331065 0x192c2fc4a2b8bc2 0x28be2f085f8945b)) (q (w 0x18ba518c41d1151 0x3ec4a54a338ac2 0x287439b4a3581f2 0x28de4a18586943b) (w 0x10cc44b4a398c5e 0x1cf251ec8a91477 0x17845164a3f8e46 0x290e32385f69483)))) (q (q (q (w 0x8b418b81ef04c9 0x7ac0f78316948b 0x1c00280e0948f 0x29262df829e800f) (w 0x18544cac9950ded 0xbfa526c4cb1497 0xac05e89df0582 0x27d64fa89de949f)) (q (w 0x10cc4254a5184e2 0x28ac5168a53909a 0x1032515c2b9055a 0x104252ac3f50926) (w 0x259252bc0d907ee 0x138c2ce4a5981b2 0x28ac51e44e38b32 0x23ac4f9459d8572))) (q (q (w 0xbc40fe4a2b85de 0x11cc08642e385c6 0xcfc108811f0246 0x24f437f410d82ea) (w 0x12e42a084db0c2a 0x6bc14742118ba2 0x22a2139c1ef04e6 0x12415142f18866)) (q (w 0x11f4257493d808e 0x264015896488fb 0x296e138829113be 0x252a52ec3c10ae5) (w 0x20c252fc5690ad6 0x10cc4184a299452 0x1614391871094c3 0x8bc0e14a638e06))))))) (q (q (q (q (q (q (w 0x17244c082a114cb 0x103c1df837294cf 0x25e2534c0d514ce 0x10402480f11302) (w 0x21240e280d514d2 0x10407849798fc2 0x1efc0b380cd06ea 0x212439e862f091a)) (q (w 0x127c48d885f0bfe 0x191c42d85610bda 0xa12534c84f10aa 0x294415879b05be) (w 0x3c4077827102e2 0xdd40208047127a 0x13842d985a10392 0x1c8c34f870309b2))) (q (q (w 0x21241af897914d2 0x217c278859d0eea 0x15842f6849f1236 0xdd642a864710b6) (w 0x1c342c383d91095 0x123431787370e72 0x247c0bc87bf0ea2 0x1a7e2ff84f101e2)) (q (w 0xf6418189890b0d 0x13c42582a50ea2 0x13c4068869f007e 0x1c342c349798bfe) (w 0x1cdc3a8873907b2 0xc0c13c863111ee 0x13840d882a50546 0x17b43f0884906c6)))) (q (q (q (w 0x13c434f884b0ac2 0x127c48d885f0bfe 0x191c42d85610bda 0x13642d8840a8d3f) (w 0x1efc246884b06c6 0x1c0c34f80c3019a 0x15842f684f10dba 0x42a34fc64710b6)) (q (w 0x4ec13c82770892 0x3345108a110962 0x11fc24687bf02ce 0x18c431783cb0606) (w 0x1c8c388873d0b0e 0x1f8442489790d3e 0x246c42f85ff09e2 0x216c2b085ed093e))) (q (q (w 0x298c26d410b8c8e 0xfc07844498a82 0x12ac4c08a670d3f 0x213c06a84130822) (w 0x1f840e283750216 0x42e2ce877510aa 0xa8c150893d14c9 0x3021bac0d50822)) (q (w 0xfc07880ef02e2 0x8bc0e1800d000a 0x842388c2a30542 0x212a4bcc5ff0ac2) (w 0xdd442789898832 0x17e42de85bf109a 0x1dd43f081c50216 0x1584224410b8b3a))))) (q (q (q (q (w 0x9414944498972 0x1612508c0bb01e6 0x29962628a6391fe 0x214c0cc84b90a82) (w 0x28542e685df1056 0x127c48d885f0bf6 0x191c42d856109fe 0x42e42a810b0bfa)) (q (w 0x1362534c64b0bf9 0xd4c3bd4a6b8ac2 0x16d2536c4f1098e 0x16d605582df08d6) (w 0xcf419f830f05c5 0x7f417189ce94df 0x273e537825b049e 0xd4c2da876902ea))) (q (q (w 0x1e243b7864b0ef6 0x15042b0858494e3 0x1b5c3508a710f16 0x1be439687150e1e) (w 0x12e40cc8a6d0dea 0x1e3c3c1877d0ee6 0x17342ee85df0bc2 0x136237aca6909e2)) (q (w 0x1bd42fc4a6d8b56 0x3ec22146f58c96 0x10142cd861a94e3 0x17441aa854b0b37) (w 0x29d639186f694e7 0x17442a081c914c9 0x29962b084b90892 0x28e251fca3f0e05)))) (q (q (q (w 0x1c543824a398bfe 0x10641ba88348e0b 0x16fc2de87dd038a 0x29de32585f90bc2) (w 0x29e63ca83750f49 0xdd453dc0d51321 0xf7c24b84b494fb 0x1fc445a89ce94ff)) (q (w 0x16d420c8a7914fa 0x1be438a86d70d42 0x7141a981990a1e 0xf2c4c34a7982f6) (w 0x2a0620c88ae930f 0x29e4541c7f906ea 0x22ea53cc1c50a56 0x202c1ba8a858832))) (q (q (w 0xc3414f4a87838a 0x93c12d81c303fa 0x29e425c8a82849f 0x16fc2de8a77150e) (w 0x17e42ef85dd0b9a 0x49a53bc1c50c96 0x19a433e8087022a 0x1b6c36e87390e46)) (q (w 0x1ce433440878286 0x1e409380850cf6 0x1b240f4838101f2 0x195437487210d2a) (w 0x6cc0da80030cb2 0x283c37f40798286 0xfcc03c84df03a2 0x1d5c02580870816)))))) (q (q (q (q (q (w 0x116c25b83cb07ce 0x2194451845108da 0x12e1b185f10fd6 0x16dc2a5826d14bd) (w 0x1c7430d8a710c72 0x1ca4371873d0e0e 0x1b7c39c87230de2 0x12e420586db0dba)) (q (w 0x1e624685ff0be2 0x12d42cc83c50ae9 0x7fc0258910810b 0xc3c16587a303fa) (w 0xcfc5378303061a 0x64127848d067a 0x3344c980d10f8a 0xdd4388889b0186))) (q (q (w 0x22ac44f84b90332 0x1fb443388a51066 0x13c40e2852b14ee 0x16fc2de817b14d2) (w 0x17842ef85dd0b9a 0x42c37a864b0bf2 0x199438c404b8b3a 0xc13785b7050a)) (q (w 0xe0436487210caa 0xf7c1f18395087e 0x1e4042836706d2 0x2ac0ff821914e6) (w 0xb2c3d081fd08d6 0x29bc181830d061e 0x93c2ff833d067e 0x17c41f787c30032)))) (q (q (q (w 0x30c066899301a2 0x6641ba87111112 0x1f9c448888d0972 0x1fa444c886110c6) (w 0x13c42f981c5129e 0x17342df85bd02f6 0x224c2f085df0bba 0x14ac32585f9110e)) (q (w 0x192c2fc85df038a 0x8ac06881c280f3 0x21e14f82a10322 0x244208ac5ed14c9) (w 0x24920dac2df08d6 0x3e407b807500ee 0x1d60a181270256 0x29a437a804b00f1))) (q (q (w 0x1852025c10b0b3a 0x177c29540778a82 0x106445840f78bf2 0x17e42de85bf14fa) (w 0x192c450888f038a 0x42c0258785049f 0x261c2c4404b8b3a 0x1cbc085c5ff0c26)) (q (w 0x1bdc39687230e1e 0xdd620c883484df 0x17842f98833129e 0xd4c2a08a4c878b) (w 0x1064457819907e7 0x22da205c2cb0bfe 0xa12205c40b0832 0x1c8c35286f71446))))) (q (q (q (q (w 0x2ac39a872f0d6e 0xb8c2ff87a10c2a 0x223444989d70332 0x132a205c2cb0816) (w 0x1bdc0e8858906fe 0x1cb4391868b0e1e 0x17fc30a872b0e5e 0x227c44381990a82)) (q (w 0xdfe165840b114e 0x102e4558a851131 0x10643e2437f86fe 0x162221fc48d0f86) (w 0xdfc1e244b79292 0x6c40c881bf01aa 0x5ec19d829f0542 0x173428c851d09e2))) (q (q (w 0x17f42fc85bf0bba 0x964537437f8c96 0x289413784ca878b 0x17fc0cc83530a82) (w 0xf161e281fc84df 0x15d6471826f119d 0x18e636b86a10b69 0x16c414289690809)) (q (w 0x1c5437c89e70b66 0x1ec423580ab0c72 0x7140cc835304de 0x104427282a28cab) (w 0x2232334c0d50ccb 0xb7c32a467d9502 0x9bc1e286558f62 0x2444444468b8aea)))) (q (q (q (w 0xf143d082df08d6 0x19f434588930f86 0x23ec16f89a48cfb 0x15042f7848d0f46) (w 0x227c44d87c5078a 0x17fc33e88a5114e 0x200c13787e8878b 0x42a33ec7f90fda)) (q (w 0x1cdc39c87290e1a 0x42e2f7848d11f6 0x9bc2a088890f86 0xfc011805c8d17) (w 0x1a5607880ed0546 0x195634586551129 0x23ec345c9430b11 0x15042f7843f07b2))) (q (q (w 0x229c443889b0eae 0x15cc277443f8caa 0x195643d838b0696 0x4360fe82e30219) (w 0x15d645285751125 0x10fc4468a81113d 0x10fc4d7810c887f 0x34414e86550aea)) (q (w 0x19f41e28695018e 0xc44181817b038a 0x13c4205830f061a 0x17342dd85190a3a) (w 0x16fc334837f0bba 0x192c2fe85f90b7a 0x1ef42a0810a821b 0x251c4208839106a)))))))) (q (q (q (q (q (q (q (w 0xc0c1888669021a 0x16fc2e685e106fe 0x13c428e85190b7a 0x192c0bd85fd0bf2) (w 0x213420c884e8217 0x16f42df884b0cd2 0x1be2086c5fd0bf2 0x132c31c837f8e2a)) (q (w 0x21344ba89d10f36 0x1f8442482a30382 0xf1606a88530baa 0x10fe078802301d9) (w 0x103c1b784ab002e 0xf142e482790822 0x1f84424849f01aa 0x212c20c8a0c878b))) (q (q (w 0x15041e2884f0aeb 0x217c0e288530332 0x42c24f810d1236 0x14644f443c58096) (w 0x19f628e85fc8cab 0xb0410a46a58c8e 0x242c10ac2930522 0xa5c15181c11376)) (q (w 0x12da364c5e104e2 0x1d4425bc72b07b2 0x284416581790c2a 0x212c364899314a2) (w 0x17842e885410bfe 0x246c415885f04e2 0x212424f810d078a 0x216c28588590fc2)))) (q (q (q (w 0x42c32a88530d4a 0x2cc47b410b8096 0x4360bc80f101da 0x18e21e2c22b0679) (w 0x5d437c87690e2a 0x150413783530996 0x13c428e878b0ef6 0x17743c785cd0c96)) (q (w 0x177c3c181990efa 0x7f2137ca410ee6 0xcfc186830f04b6 0x9bc2fe46c98676) (w 0xa7a137c64b145a 0x9bc3ba46d7837e 0x12e2ce804b0216 0x1dea137c4250ef5))) (q (q (w 0x1b6e3be859d8862 0x26414b46dd8f1a 0x1b8e138829e8dbf 0x5a378c3cb0969) (w 0x103c209809d127a 0x8c012828c8deb 0x1be62ce878c8def 0x70c00880d10219)) (q (w 0x106c4b2426784ce 0x242c06a886710d6 0x2cc13381c1052e 0x277c148820d0176) (w 0xcec32681c504e2 0x99e0bd89ad066e 0x22d237fc41b10d5 0x1a7c48547078836))))) (q (q (q (q (w 0x26aa38cc87b0e2b 0x1c761a6834f0722 0xa5c022890b10f6 0x99c17082ef0512) (w 0x249650889929237 0x9c40bd81f70e3a 0x27cc43d89249293 0xb84177817b1292)) (q (w 0x5ec076492584e2 0x99e133891b124a 0x23aa48dc54f0c49 0x7f429e85370c4a) (w 0x28ac4ef833f041a 0x83438c81fc924b 0x5ec4b089df067e 0x253e01f890a9293))) (q (q (w 0x27cc43d871501d9 0x22824a4c17b1292 0x136a4b4c8a70ac2 0x1c7438a49758ac2) (w 0x191419389610e32 0xa74138830d1292 0x99e0bd8267045e 0x264a38ac22d12c5)) (q (w 0xa8c38cc0d510d6 0x1914492494984e2 0x2496187830d0c22 0x106c4b1c425110d) (w 0x26ae20d8866930f 0x9c450889871291 0x244c2c4494982f6 0x12dc30a49ad8c26)))) (q (q (q (w 0x1bdc02a82cb0eca 0x196e32d8002896f 0x45c08c80611469 0x17fc4d649af8286) (w 0xcea4ddc3d9135b 0xa7a4e8c2cb0606 0x27cc1e2c30f078a 0x3b407989930dee)) (q (w 0x43434a49e784e2 0x2ec511c993141f 0x2204138817b038a 0x234c2a084b6944b) (w 0x17342f385150bfe 0x1934508889711da 0x3b407989e71326 0x239c138817b144a))) (q (q (w 0x12de18c804b1102 0xcfc146830d0e29 0x5ec1e289f30676 0x99c4a44a2584e2) (w 0x1c62133c3190096 0x1a544a4c9931356 0xcfc18681fd04b2 0x28944f980bb0676)) (q (w 0x9c425b83c5038a 0x354383469582f6 0x21ec4528a0f0e0f 0x9c40bd81c50d2a) (w 0x4544584695896e 0x26ae20d88af116e 0x1436289850d11a1 0xc9c4f986d71355)))))) (q (q (q (q (q (w 0x1c62289c50d04e2 0x35428986f70836 0xc9c36b89f28a27 0x264c08a86f71142) (w 0x144c433889f114e 0x143413880ed01e6 0x219c20886fe822b 0xa8c01f890b0696)) (q (w 0x9c405d894901e2 0x1bfe38388a48a27 0x193428980ed022a 0x99c2de85e70d2a) (w 0xcea08ac4b702f6 0x246432282ef124a 0xfc15144b791e2 0x264c492c0f10d2b))) (q (q (w 0x23ac4f380bb1216 0x9c413385e5110a 0xc640258115096e 0x704151426782f6) (w 0x35420d88ba9357 0x3c44a782a293cf 0x9c445589e701da 0x12dc1338645110a)) (q (w 0x5ec18c804b022a 0x7f451788e6822b 0xcf417082eb061e 0x23dc0794267867e) (w 0x43406880c71216 0x23b41228765096f 0x99c325864d1102 0x27ca133c23902f6)))) (q (q (q (w 0x253e19f833d061e 0x3b2133c2670229 0xa2e14588a50e0e 0xa2c383ca111445) (w 0x5ec19f894f10f6 0x106c45b494f84e2 0x1d7c4bc875c93cf 0x1d762f489e7048a)) (q (w 0x227c45389791141 0x26da3aec5e90eba 0xc9c14f875d0516 0x252437b80550596) (w 0x144c07680f301aa 0xa2e13885bd0bce 0x144c01f834d1215 0x3b407882710546))) (q (q (w 0x5ec1458a111292 0x253c32682710396 0x45411c81cf04ce 0x12dc3b3428b838a) (w 0xa2c44288ef048a 0x7144a786450c9a 0x99c08a823902f6 0x99e03f813e822b)) (q (w 0xc5a145c5ef143d 0xa5c11783278582 0xa2c45c80d50546 0xc8c35587390e6e) (w 0x9c442e85ff0612 0xc2448845138fa6 0x179c01281ae8e6f 0x1d76148828d01de))))) (q (q (q (q (w 0x174c3afc46b0c2d 0x1ab4396872b1152 0x1f4c2ff83090646 0x50408a885d05b6) (w 0x24460b887b302ce 0xa4a4a4c1f505fd 0x144a4a7c5e7035a 0x3cc47b87650296)) (q (w 0x34406387d31216 0xb2c440885d019a 0x9c444081c5141e 0x242c37b80f28a27) (w 0x144c50780d11326 0x9c444081c51222 0x106444b4513822a 0xa7a4dbc8b91223))) (q (q (w 0x26dc45442338466 0xa8a4f3c0d5136f 0x283e1388297045e 0x245e2b089170645) (w 0xba40fe89e7141d 0x144c47888e705f2 0x288e523829693cf 0x182e3058a0f03f9)) (q (w 0x288c0d7854f0c4a 0xe522a7c271051e 0x11c425684a70792 0x15c4164862708ea) (w 0x24f40e08043062e 0x9c414b82a3141e 0x220447381c50a9e 0xa4405d80e51216)))) (q (q (q (w 0x9c4440816713ce 0x144c48c88f1022a 0x71428989190e0e 0x12da1e4c2711102) (w 0xf24120876502f2 0xf2608a885d1102 0x213c253c41b1099 0x12de25c84da895b)) (q (w 0xc9a289c0d50959 0x212a2a7c297141e 0xad42b8c84d0862 0xa4a1e4c3c9022a) (w 0xc2448b470793ee 0x28bc1e449e7891a 0x27de18182a48793 0x1d762a78a470eb9))) (q (q (w 0x1d72253c4a710b9 0xa5c13880ed02ce 0xfc25580f08ebb 0x288e05d890b0dea) (w 0x129c42782a30eba 0x212413881c50a26 0x9143a844a790ba 0x289648888a88a27)) (q (w 0x3541388a230545 0x22e406a875d1447 0x129c15a8881144a 0x129e1e48115038a) (w 0x91450881790ea1 0x2124085885b1326 0x191c2f08271022a 0x1d8a51ac3c9094e))))))) (q (q (q (q (q (q (w 0x22aa526c2430482 0x1f0a532c8990832 0x174c538c7370832 0x2a0620c87a094f3) (w 0x1a2a53cca7908d6 0x221c2a0828b07b2 0x227c3e288a70eae 0x293453285ff14f2)) (q (w 0xb0414f81c30a32 0x5c40bc82ff03ea 0x13c4323863d038a 0x1c1c06880cd0bf6) (w 0x178413882910596 0x1c7416285ca8517 0x264c43d834d069e 0x9c4148828b1422))) (q (q (w 0x1cda145c63d0bc2 0x1a2e16d846b0ba6 0x1e7c43387c1110a 0x18f414580b91216) (w 0x45451a80d1019a 0x144a145c4a70792 0x2124085885b021a 0x144e1e48647022a)) (q (w 0x174c16d846b14e1 0xb6c4f347c19502 0x25743e288a71142 0x247c0a08a650f82) (w 0xfc0e08a4d01e2 0xa8c13d890b021a 0x7143ae80b904e2 0x278438e47c18bde)))) (q (q (q (w 0x1c7643d834d069e 0xa2c14b85130f82 0x191c31e8271022a 0xa2e25385e10792) (w 0xc8c2e885410ab9 0x90c16588af0282 0x253c50883090bfe 0x22ec45b80bb14a2)) (q (w 0x35438c8a350f8e 0x18f42f08271019a 0xa2c1e484a70c8e 0x22c40a8893a8abb) (w 0x29343ac82db0bfe 0x1e9445d88b70382 0x2e4511890b021a 0xa8c28983030e3a))) (q (q (w 0xa2c2ae82970eba 0x129c2f0863d0c8e 0xf2408a81c504e2 0x11ac16d8736821b) (w 0xa2e35b86b4822b 0xc8a1e4c7430646 0x8c409f44a78612 0x162209fc315054a)) (q (w 0x12e426f451387b2 0x834132455d86c6 0x283c4dc854e8d6b 0x157238cc2710522) (w 0x9143c5455d8be2 0x36400b471d8e8a 0xae436d473781be 0x294c3ba46db821a))))) (q (q (q (q (w 0x1e323e0c10d0ebb 0x290451d48859482 0x1f044428a411152 0x229a36dc10d0db6) (w 0x1e323e0c757048a 0x28f43c64885883a 0xfc02180889217 0x1e2c32385f89277)) (q (w 0xad43c685e10486 0x26e636d82b3021a 0x27860068005017d 0xfca511c045053d) (w 0x10643be43f38ba6 0x1c0e3918702946b 0xacc0868a350ef5 0x5141e447238db6))) (q (q (w 0x15842f687690c62 0x19544a78785017a 0x5141914a358612 0x1cb405e86ad0ed2) (w 0x18540cb872b136a 0x15042f085d307e6 0x5c51a87830efa 0xb2c2a780df01b2)) (q (w 0x13c413887790632 0xc242ff85e10bf6 0xf643a2472b8ed6 0xfc0218a390122) (w 0x1e140e185610bda 0x12ac25482730caa 0x1bd418b8a4508fe 0x1cdc50782970546)))) (q (q (q (w 0xc643958a510522 0x17ec27882710ef2 0x191c3c5863d0f1e 0x299a139c5e10bf2) (w 0x104c207893d09ca 0x9cc06e84990546 0x1c8c3bf85fb0ef6 0x1e342f082711372)) (q (w 0x43436d82b50566 0x106c3f6410d838a 0x201a139ca7b0fe2 0x1f8413986db9482) (w 0xae436d4273821a 0x4343f082730ede 0x2e431e82fe84e7 0x178414782930bf2))) (q (q (w 0xad415988070ede 0x63c0fc82730632 0x43608681ed0326 0x5a0f6c4251061) (w 0x4340f64273807e 0xb940fe41ed855e 0x10400b42f385e6 0xbfe2e482790822)) (q (w 0x9ce078843f04e5 0x17403683e5140d 0x125c0fe83951362 0xc34187803f0926) (w 0xa8415186f50622 0x3b4078843f05fe 0x7b441a86db81aa 0x20ac4b8882f107e)))))) (q (q (q (q (q (w 0x71424f82af056a 0x1bd648881ed821a 0x7d60f581f50601 0xc060f686f51151) (w 0x9ca0dac5d50369 0x1bd615082a504f2 0x1c8e12283d91471 0x5ec18086db1171)) (q (w 0x220442182a710ba 0x7b408681c511ce 0x15041f4832283db 0x251c08a88328603) (w 0x43441587bd0f32 0x15d208ac5f90b9a 0x71408a83e9854e 0x7b40bd817102ce))) (q (q (w 0x1d44122885a822b 0x287a2bac2a70216 0x17bc18485ff0792 0x211452682db0793) (w 0x15d441587bd0f32 0x5ec08a863d0c8e 0x5040b3817102f2 0x20c208ac1ed021a)) (q (w 0x1b6e41985758832 0xa9c4c4472b821a 0x7141f4872a8e6f 0x93c53b807887d3) (w 0x106444c40798d4a 0x29bc0da87a0849f 0xc4418188930f86 0x17fc1f941b5867a)))) (q (q (q (w 0x93c20c81b49103 0x42c11c85f90bba 0x4541f481ed0632 0x1adc33f41b58e56) (w 0x1c2400c80750cff 0x157406189930eae 0x221c38888a107ce 0x13c42df86a5010a)) (q (w 0x228c45288670bfa 0x177c44f87eb10ca 0x23ea00cc5f9091a 0x644538541134a) (w 0x17fc3d181ff0432 0x29bc0fe85ef091a 0x229445587c5113e 0xc4418682cb036a))) (q (q (w 0x72c19e833f0606 0xc641e2810b0472 0x17342ee85df07d2 0x4340e285f90b7e) (w 0x15d200cc11503da 0x643258737021a 0x434419407583da 0x192c03a8a0d00ea)) (q (w 0x660f681c50032 0x16fc03ac66914f9 0x2162fc85fd0b7a 0x26042fd84e50e21) (w 0x104c20785bd0b92 0x11ac180411581aa 0x20e42e6814505b6 0x139c4f187991066))))) (q (q (q (q (w 0x2c404e8a570caa 0x8bc139803f0386 0xc2417f8a470546 0x3b4078843f0dea) (w 0x90c24c84ab0f7a 0x191c4228841022a 0x20d406a80850c7a 0x714415882f107e)) (q (w 0x6d600c81ed021a 0x195416f83f310a5 0x2c40e1879b141a 0x23dc027822f1096) (w 0x91417f87510546 0x3c421f86f50bfe 0x12ac42f885b01da 0x7340e7863d0c8e))) (q (q (w 0x212406a8085022a 0x6d41538a0b0216 0x640f6810d038a 0x17fc1f98888822b) (w 0x226c1658079116e 0x177c45d833f115e 0x8e40e681cf0bba 0x42c2fc85fd010a)) (q (w 0x45418c817b0c96 0x660e281ed0032 0x2163b982b91085 0x21415782ad0f19) (w 0x645148772810b 0xdfc287410b821a 0x1e141a984b90c72 0x1da408ac6a50ef6)))) (q (q (q (w 0x176c0be81750e3a 0x4562ed8114836b 0x4543c588810ef5 0xcfc53782cb0ed2) (w 0x177c3c78783036a 0x73c3be85f90bba 0x1e243258239039a 0xa9c15687750096)) (q (w 0x43400c80850216 0x200c44087e88033 0x1fb440587f900f2 0xcfc2ee85df0596) (w 0x7340e785fd0bf2 0x1dbc0bd864b0472 0xab440387e10096 0x643ee82af054e))) (q (q (w 0x17fc50f4019821a 0x237c16d87aa8097 0x226416d87a080f3 0x42e24688fa810b) (w 0x63c0148217035d 0x43629e860e8053 0x12f208ac34b06e5 0xd2c1b841b5869e)) (q (w 0x7361a683f88397 0x70a0e7c34906b9 0x14e42b941c38322 0x85e29b855883db) (w 0x6ba139c5370ab5 0x17844ef41af831e 0xc062f089b485ff 0x29721aec18f0e29))))))))) (q (q (q (q (q (q (q (q (w 0x2e431443718a72 0x6de0c481b686e7 0x67a1b5c34506d5 0xd0c1ac419f830e) (w 0xf1627b855c86b3 0x12a1f4c5ed1211 0x174c31c404b8bde 0x42e2f7810a87e7)) (q (w 0x11221fcc5d50b69 0x13cc4bc444989e6 0x139e2848880897b 0x279a287c46914e5) (w 0x17b448b45598be2 0x15762988a5e8ab7 0x8422b9c7791379 0x4403e421189e6))) (q (q (w 0x16d632c800280fb 0x7a2001c6530005 0x1a3c0f4460f8d1a 0x7a634981e88c53) (w 0xafa105c6990415 0x1b141c042bf8d4e 0x194e36383808c73 0xe0232cc6cb0701)) (q (w 0x1b3c1c0468d8d9a 0x110e37084428703 0x16da347c71b0b6d 0x1ce433d45b78e3e) (w 0x82e396820a8cf7 0x110a15fc72d057d 0x1cb434744438e5a 0x19e635b86788d1f)))) (q (q (q (w 0x183a349c7250d79 0x1c9431c460f8e4a 0xe39380028c73 0x194a314c7270c51) (w 0x1c8433346538e4e 0x1a1639086848ccf 0x7a234cc7210d81 0x1c2c32c41e98e16)) (q (w 0x1a9e37486c28cb3 0x1a322dac6e90b69 0x1aa433a468d8dd2 0x1aa643d80168ceb) (w 0x5a1c5c38b002d 0xd2400b434d869a 0x1ade3f180168693 0x5a35ec879002d))) (q (q (w 0xd2c00b43418682 0xd3e1a780168697 0x5a1c2c385002d 0x204c00b43918722) (w 0x1b0e43980168d83 0x5a362c863002d 0x21ac00b46c790ce 0x1b363bc80168d97)) (q (w 0x5a367c86f002d 0x1d4c00b46e1905e 0x5e3cf80168dd3 0xe5200ac0150729) (w 0x441ca400b8016 0xe563ff86a88023 0x1ada0dac1950369 0x1ff435e4185830a))))) (q (q (q (q (w 0xd063f283408d53 0x29421a7c195069d 0x1f6436046b78bc2 0x1b063fc86c28d7b) (w 0x1b1a361c7e90d89 0x1fc436546c58fda 0x1b2e3b786cc8d8f 0x1b82366c7f50d9d)) (q (w 0x1d2c37446cf8fba 0x5e3ca80168dc3 0x1122374c9dd0549 0x17b425e44498bda) (w 0x15ce3b78572897b 0x132a03ec00500f9 0xb5c3da44cb8332 0x544b246f585aa))) (q (q (w 0x1c26473800b0022 0x1c2e06880c712c9 0x13b203bc5d100ed 0x8b41344715837a) (w 0x91c2a0851284d3 0x21042b0883a8a27 0x9c40d282928e37 0x13d428388da8e3b)) (q (w 0xb5c16d87988e3f 0x1c961ef84ae8e43 0x1c9e06880c70d79 0x1cae06880c70d9d) (w 0x1cb644a82470ea9 0xcf239bc1bd09d5 0x1ae41ac4739861e 0x96412681fc8e97)))) (q (q (q (w 0x966240897e849b 0xf3e1e783d30701 0xa823a8c5430b05 0x1de606e87538622) (w 0x8340d7479f84e2 0x1f8625c8a6a841b 0x1f8e03d80690111 0x61c0c684c50fed)) (q (w 0x200e2a084c28ff3 0xd0c1a388711106 0x14d430a88e89027 0x17fc03b482f8a5e) (w 0x218e455889f1093 0x2712433c6030c2d 0x2962435c5d10a82 0x884318486f81be))) (q (q (w 0x196c35d421f843e 0xd0e1a1801d06b2 0x219a35dc5330989 0xe426f42d185a2) (w 0x179417789608073 0xde01b803890cf 0x130a01cc39906b1 0xbbc4ef43598972)) (q (w 0x100c1a148738bca 0x100e29786ba8687 0x1aee2a682030c29 0xd2243cc9ef0c29) (w 0x44360487b805e 0x12da360c00b002a 0x202c51545eb8bd6 0x63c43d480b85de)))))) (q (q (q (q (q (w 0x14bc29984c290f7 0x23de30386309103 0x245e2b781bf09d5 0x5400580110d8d) (w 0x168c31a4979916a 0x3743e946358c6e 0x25fe51f86348c6f 0x184c4c4c9950985)) (q (w 0x264e2e8854b0732 0x1f524d2c35f0825 0x1adc0d749b1890e 0x291c4dac5e113be) (w 0x27c22a7c2970a9e 0x10424dcc4850902 0x94404749bd86de 0x6d629d81b484a3))) (q (q (w 0x131425b81c70b09 0xfdc1a649c58e26 0x1abe38186ae93bb 0x130a1dec3bd03d9) (w 0x152e2e883510a96 0x278e21d8439112d 0x13624f3c03b06d5 0x23a4f7c3af075a)) (q (w 0xa7a010c0910042 0xb5c30a4a078372 0x73605081cc9417 0x17f24b5c0b912d5) (w 0x2e41484a1f8c92 0x15842ff89149453 0x20251ac5411457 0x20609d8139046a)))) (q (q (q (w 0x17b42b085ff142d 0x285e31e89348277 0x289e2a085ff144d 0x2062526c431104d) (w 0xfc35e4a518832 0x1c6450880f10166 0x9c43ec88230546 0x2976508872694b3)) (q (w 0x209c52fc4311029 0x29f2535c817142e 0x1d440c4a718cca 0x17e42de85bf0832) (w 0x205452688150bfa 0x195440e4a73902e 0x18b41f48077103e 0xc8c35586ad121a))) (q (q (w 0x20942ff8309048e 0x10c440b4a778c8e 0xb6c5398a77104e 0x1eec3cb874d101e) (w 0x59c0b8817902f6 0x29ac41488150282 0x297e52f88168f77 0x106440c80d314b1)) (q (w 0x205c05980bb0d7a 0x297252cc80d0632 0x178452c80ed04e2 0x295c5284a59901a) (w 0x70c35e84e5102e 0xa84151803f045e 0x157c5134a518e4e 0x297632a84ef103a))))) (q (q (q (q (w 0x207c1f48561146d 0x91c40c85ef14ba 0x1d34208830307b2 0xfc0278041054a) (w 0x171c2e482790d7a 0x13c42ff882514a2 0x1c9c2fc85fb0c8e 0x29d432e84048e9b)) (q (w 0x197630e872f0daa 0x14242a0879708d6 0x1a9435e88250162 0x205c388803f06a6) (w 0x16fc2ef82a3103a 0x3b407880a50e9a 0x175413d87d90e4e 0x205a35eca5905ae))) (q (q (w 0x10fc06a88190832 0x205452f88270d7a 0x1af63dd8a6b1052 0x166e2d585b10b35) (w 0x1cc420285ad0c35 0x130c37d837f0db2 0x186e06a80ec8b5b 0x45236ac4191029)) (q (w 0x104424b87118082 0x33c49b4727881e 0x16fc3348a688e9b 0x203c32585f90b7a) (w 0x29f436a88190d7a 0x192c2fc85bf0b7a 0x1b5440c86bd101e 0xa12334c815149a)))) (q (q (q (w 0x1b560cb86bd8cc6 0x1292334c669102d 0xfc07747979202 0x262430e47bb8546) (w 0x18762ec82d70a82 0x103a3ecc0d501dd 0x141c412490181aa 0x197c39d4507903a)) (q (w 0x119c16f88fb0bfe 0x207602a80f28cbf 0x26262ee863f0bf1 0x19a633481471035) (w 0x29362ee863b0bf1 0x1042253c247094d 0x452528c0d51302 0x2966208840f077e))) (q (q (w 0x32c0784a5d87ee 0x1362065c04f02c6 0x18d21b0c56306c2 0xc242438a5f8ac2) (w 0x2ec37b80ee94d7 0x3b401e80f294e7 0xa4c38381ae94ef 0x13a402f84ea94f3)) (q (w 0x2a1618a8a209507 0x2a1e03f822b0111 0x8ca544c5ef11f5 0x288c14b4233846e) (w 0x1140e14a2384e2 0x28ce2f68a329517 0x200e25c85d11005 0x158451989430b05))))))) (q (q (q (q (q (q (w 0x2a362a089149287 0x70a547c30d06b9 0x2a3c4ef4a918456 0x1dc42198816951f) (w 0x18c2334c8150cd2 0x5d423e4771947e 0xbde17b89ec88fb 0x153a549c0bd129d)) (q (w 0x24f406f84130932 0x13cc2624a9584e2 0x192c2594a978972 0x1643304a9982f6) (w 0x2a6e29081148cc3 0x286a54ec1a70519 0xefc2084a1b892e 0x28742614a9f881e))) (q (q (w 0x58c02d80ea9543 0x2a960b780ec9547 0x204a553c5e10521 0x103a409c8710ba2) (w 0x1362554c40d008e 0x73c2684aab92fe 0x2abe0228410955b 0x23fe26188ff0b05)) (q (w 0x28a558c5230bf9 0x324059827507ee 0x113e249844e9567 0x246a55ac17901e5) (w 0x5ec25a491b8bc6 0x1f8627987e0956f 0x2ae612383d90b0d 0x17f255dc21904e5)))) (q (q (q (w 0x2afe3238abd8a52 0x161a409c8131105 0x1641a04ac18486 0xfd4207434180a6) (w 0x2b1621888649587 0x21844f48ac790fe 0x2b2e13c82a29593 0xfdc15181bd0e4d)) (q (w 0xd0606a834104f2 0x1eea566c1bd03c5 0x106443047bb81a2 0xcb41538846959f) (w 0x10402480f1054a 0x9c41df882d022a 0x204453e8411081e 0x17b45554ad181aa))) (q (q (w 0x104c181847f0ac2 0x299c2e4893d0542 0x2b3c43480d515a2 0x17e443e887510ca) (w 0x177c29185270caa 0x13c41a387e5068a 0xd164308ac71592 0x4521a3c5dd13f1)) (q (w 0xefc27288758092 0x17242fd840f0822 0x3c24fcc2a10b7e 0xfc2a78413025e) (w 0x14ac0e18649127a 0x2aae117829901aa 0x2b1e432842b10c1 0x3c415383411021))))) (q (q (q (q (w 0x17f453484ab108e 0x2b1c43685bd081e 0xd0606a85e1105a 0x24f41a08a9b14e1) (w 0x16fc2078411092e 0x354563886d0b7a 0x1e7405c87188683 0x1dc16b82db105a)) (q (w 0x17fc409837f0e62 0x192c278887d108e 0xd042fc85fb0c8e 0x21c443b87e501aa) (w 0x21b450b8883068a 0x2b3c4344341958e 0xa821a0c8650682 0x2b1443043458b92))) (q (q (w 0xa8a1a0c34110fe 0x104528479d837a 0xe1c24e47e5807e 0x204e28e83469023) (w 0x20b613885e70525 0x211e05980bb0d89 0x104c207836f13b9 0x2c405b86c490e3)) (q (w 0x220e29189e890fb 0xd8249fc249127d 0x5343a4436189fa 0x55c48149dd82b2) (w 0x4400a86ca9207 0x113a538c7890016 0x265a227c47107ea 0x104a4cbc5ff05be)))) (q (q (q (w 0x29740c24ac581aa 0x616290805300b2 0x1fcc3f3842b0fd5 0x2ec4a74ac7942e) (w 0x2b3e21987e69593 0x12f43fd4ad18fd6 0x281e1878a0695a7 0x236048811d0119)) (q (w 0x6242f8836309bd 0xc0c510411d831a 0x12c31887b78f6e 0x158426d87050e7e) (w 0x17bc2ff818d0312 0x148400c87d695ab 0x1cfc4f5829695af 0x136c3f7870501aa))) (q (q (w 0x1fec2f6856115aa 0x1f7c323880115ae 0x285452085f909e2 0x1784138818d0312) (w 0x20242ff8ad10eda 0x121c3db49eb958e 0x1c1439f8a330c62 0x6340c4856109b6)) (q (w 0xd4c3f547b78bda 0x6340c388fd098e 0x2944555829695ab 0x1fbc1af85f901aa) (w 0x2b54380811d09be 0x148c3fb87e70ba2 0x13c43db88010a52 0x1784138818d0312)))))) (q (q (q (q (q (w 0x20242ff8ad10eda 0x17b44f587f3158e 0x4762f085fb0ff6 0x1cc43c984670c25) (w 0x1fe4328837f06e6 0x1fdc2e885410bf2 0x13c428e85191002 0x27ac3f9811d142a)) (q (w 0x2024568876d0bfe 0x47613885e1158e 0x15043fc89950c25 0x35420847b78fee) (w 0x1fac21887e693d7 0x253606f894c9557 0x61c563c353098d 0x16f40514ad1831a))) (q (q (w 0x25b6187896c8147 0x474402caab1009 0x2aae3f280f0823b 0x136a56ac1a103c1) (w 0xe9c0e7497f92fe 0x1fdc2e887b6874f 0x6340c489748f6f 0x17fc241862e95af)) (q (w 0x1fdc2a087f895b3 0x13ac1e081ca8ff3 0x47415487da95b7 0x1f6c2ea87f895bb) (w 0xa9c3ed47f9823a 0xab43ed4adf823a 0x139c3f34ae1823a 0x10643f34ae38fee)))) (q (q (q (w 0xa9c3eb4ae58fd6 0x2ba602980f095cf 0x2bae3f38ad10fed 0x452576c4790c4d) (w 0x104415183bf037a 0x1db44a680d5081e 0x16fc56f8add0fae 0x2bbe57287ef0b7a)) (q (w 0x2b9c57785290bf5 0x2af2573c11d0fb6 0x2b9c3ef8abd8c92 0x2b9c50f87de95df) (w 0x16f42df8a7c95e3 0x1db4579c5f914fb 0x1fbc578851d15c2 0x2b9c3ef864915ca))) (q (q (w 0x25d2570caef0fae 0x1fe428c87fb0bda 0x1a6c350897b06fe 0x2b84400818d0312) (w 0x149c575418d89e2 0x1f6c3f585db09e2 0x1424568469b823a 0x1fac2ed8ae11002)) (q (w 0x2b4a4bac11d0fb6 0xa8c40481bd05ae 0x1fdc2df85dd15a3 0x1db406a89e90bf6) (w 0x2b7c3eb869b0552 0x1fbc08e87db0312 0xdfc570880115ca 0x25d43f34ad38d42))))) (q (q (q (q (w 0x25d62fb85df0fee 0x184c2a089e90fed 0x20243f985ff08be 0x25d4573c63f0c96) (w 0x176c57088010d36 0xdfc08e87db0fd6 0x1f7c33187350d42 0x2b9c400497595a6)) (q (w 0x1f6c3f585db15c2 0x1f7c3318735023a 0x142c3fc4ae795a6 0x177c2ee87f71012) (w 0x1a841bf8ae11002 0x17d24bac9750fae 0x17e2573c97515ce 0x634404497592ea))) (q (q (w 0x1f7c57389750c7e 0x10ac3f3418d95a6 0x25d63f5864b0fe6 0x1fec4bd85ed15ad) (w 0x1f5c34d85210de6 0x20044ba87df054e 0x13c408e87db15c2 0x3ba4bac9350d37)) (q (w 0x1f5c05280d5030a 0x202416b8adf050a 0x62c56e876d12ea 0x176c57287ef030e) (w 0x63408e87db0fd6 0x17e42ef8ae2830b 0x61c57088010d36 0x1f7c3f589891012)))) (q (q (q (w 0x8e4224418b830a 0x5bc0c582cb067e 0x1fec1a983f90f26 0x61c0c485210fce) (w 0x6343f5811d0fb6 0x1fe437d86d90fee 0x200434d85f90bbe 0x262440484f115c2)) (q (w 0x16fc03a81850fbe 0x2b943f785f90b7a 0x2b3c3b641858d36 0x1f9a0c2c7eb030a) (w 0x1fdc2ff87b70a12 0x20243f985df08be 0x20044c48a690bf6 0x61e0c287eb15c2))) (q (q (w 0x177406a8ad10fed 0x17ec3eb85bf0bbe 0x4743ed8189054e 0x1db40c28ae11002) (w 0x1fbc0c387df15ba 0x164079411d95ca 0xbe01781ce830b 0x28ca08ec11d1009)) (q (w 0xd043bb4187947e 0x62e27a85ea8313 0x132a0c6c5e705ed 0x142428941cf8bb2) (w 0xd062e886ba85ef 0x265a1fcc00d14b9 0xe6c4c944cb8baa 0x13d62d0859a8737)))))))) (q (q (q (q (q (q (q (w 0x2a52289c5d110f1 0xad4334459b9482 0x17ae2f687e08b43 0x197a34dc5ef15b1) (w 0x684439465f8baa 0x1b662f6897e8d77 0x114e229845d0701 0x12e40cc85d9098d)) (q (w 0x1db6294834688bb 0x172a3bbc42b1095 0x1ddc4264793836a 0x1f5e00c88508f6f) (w 0x7823edc5290bed 0xd8c26c47df8a4e 0x1b023f3c4b90fc3 0xefc22646c1919e))) (q (q (w 0x302226c411081e 0x2072060c00d000a 0x2cc07647eb8176 0x18ac32747ef8192) (w 0x224c12687548c9f 0x22523f9c3d507b6 0x1e721ebc3db07ae 0x5437047f78b7e)) (q (w 0x1fe63b080110016 0x89e10e82270b0d 0x1fee02280490825 0x200601e80410825) (w 0x252a402ca370c69 0x131c26283a10a8a 0x5a409c43a1823a 0xf941f0800a9013)))) (q (q (q (w 0x21e608e89ae903b 0xa2aec11d0ab9 0x47432d4003823a 0x195e08e86568cb7) (w 0x26122dac11d0b69 0x47434b4975823a 0x1a4608e86908d2f 0x18a2307c11d0c1d)) (q (w 0x4740f44629823a 0x252e08e894a83d3 0x16ba08ec11d0685 0x114c25243438b52) (w 0x8fc2bf85650d2e 0x225a2d7c2210a62 0x2616454897f8856 0x264e29085271195))) (q (q (w 0x264c2fe89c90bf5 0x12944a5839f0986 0x29ac2bf85650af6 0xc642bb823f0afa) (w 0x964298814d093e 0x18cc30385ab0b3e 0x121c18486350442 0x177454188de8afb)) (q (w 0x26824cbc5fb0b76 0x27262fd89af8bba 0x225451bc42b114d 0x2a564e4852914bb) (w 0xc8c4c2857d8afa 0x1a741bf86ef0d5a 0x23ec0a686a10d46 0x1a860c48309090e))))) (q (q (q (q (w 0x297453585af1141 0x6243198607029a 0x16be24383090c6a 0x223c4a583510985) (w 0x29ac2b2857b1326 0x16ac2cf82590a62 0x18d411086330c0e 0x148427884870612)) (q (w 0x1bb447e8a5d06a3 0x62429485210b5e 0xc2424388fb1392 0x22ac31d88a68acb) (w 0x8042b2457b8bfa 0xa9c33486a1050a 0x167c1a182ab0552 0x159618484870c66))) (q (q (w 0x18d4294852112d1 0xc2424382a70cd2 0x1bb62ad89968d47 0x18d42af86a30af6) (w 0xc240a6848711f6 0x17742fd46a38aca 0x1012567c8ef1393 0x1a5c4a5845306aa)) (q (w 0x18ec4f488d5033a 0x265c2b4856b159e 0x14c42af85a70bfa 0x181c12c88fb0c6a) (w 0x18cc2cf82a90312 0x1bb419186ad0da6 0xd5647d86350abe 0x10ac44a855b111d)))) (q (q (q (w 0x1a8c1aa85290a42 0x19a435082850aca 0x53415582a9054e 0x121c319859f0686) (w 0xd5615589850612 0x2592202c42b1151 0xd52229c0b1016e 0xcc32d42838506)) (q (w 0x44c05381270252 0xcc09440a78152 0x107c44b4033824e 0x15ae15589848acb) (w 0x23422d3c2a70cd1 0x17ec52686a18a4e 0x6da0a3c1470bba 0xdc351c5b50d0e))) (q (q (w 0xd43514037812a 0xdc093812b012e 0x25c093403589ae 0x19bc3354037812a) (w 0x4a204ac0af01fe 0x29c1c08097876e 0x29e29884650226 0x2be26481471341)) (q (w 0xf3c1d78659073a 0x10043398675094a 0x14c404a80ff07fe 0x14a435040958312) (w 0xe741cc857b0992 0x131c468411387a6 0x15ec27885290a4e 0x15e410589748253)))))) (q (q (q (q (q (w 0x51e29885670afe 0x51c094837d0071 0x44c31c868d0d72 0x29c08884a5075e) (w 0x401980950156 0x121c01b81890a62 0x635986ef0d5a 0x12941d7811313e1)) (q (w 0x2a405580a70cae 0x4a201cc0370a62 0x196c00d801d028e 0xebc08983810d1a) (w 0x3fc04b401b8a62 0x11bc372866f0c72 0x264c4cb40978a62 0xe8c09484c914d6))) (q (q (w 0x6c2528097073e 0x53401b86350abe 0x49a00dc309090e 0x2543368097818a) (w 0x6c20b80ad0006 0x1acc37780010072 0x96447d86350d5a 0x6242b586070b56)) (q (w 0xa0c2d382a70552 0xd5401b86330b3e 0x61848487029a 0x19c433680ff012d) (w 0xe0c486570006 0x7a4102823f015d 0xc01980ff0ce6 0x105c20080ab015a)))) (q (q (q (w 0x2342001c14d006e 0x13c42948527098a 0x6e102823f0af6 0x157c5358351132d) (w 0xc2424388fb0c6a 0xd9401a84de8067 0x7446d88950b6a 0x4a427885290a42)) (q (w 0x6c4ba80330af6 0x419182210006 0x96447d86350a62 0x6242b586070b56) (w 0xa0c2d382a70552 0xdc4bd86330b3e 0x121c0a683550cf6 0x14a445340018612))) (q (q (w 0x265c29085ae8007 0x18d42af857714d6 0x2a54184848711f6 0x1bec14586ef0646) (w 0x121c47d814d0dfa 0x15f4191401b8612 0x6c00086ab0dd6 0x53415481890b4e)) (q (w 0x15ac184848711f6 0x6e29085fa8003 0xce06a801d8fee 0x1dfa01ac9070545) (w 0x16ec2fd40378552 0x2562908a830073 0x254450842b111d 0x42f685e9130a))))) (q (q (q (q (w 0xc2424386350abe 0x16c0ef40018b4e 0xde426340958362 0x23f42ec84b90bd6) (w 0x227c39e87030e76 0x229c0cb842b09e2 0x25425b40978856 0x91c2b0889f0eae)) (q (w 0x22842f680970006 0x8e439e87030856 0x149c290852909e2 0x1d0c14585a70646) (w 0xe0a683090002 0x129414280fd0239 0x150c303826d057e 0x131426386290b02))) (q (q (w 0x77c0db81970d06 0x16c25b81b10076 0x17ac11e823f0ac2 0x1cb42f685d90972) (w 0x2244447888d112a 0x23f433184870006 0x1bbc39e87030e76 0xa9c19182390e82)) (q (w 0x149c290852909e2 0x43a1828b0b4e 0xaa44d4814d0612 0x25615489a88007) (w 0x17ec2e6899b135d 0x25343fb8a58812f 0x221c20f889b01aa 0x117c053c5bf0b7a)))) (q (q (q (w 0x25c04a85fb135e 0x169c39d862d0006 0x117c45440018002 0xaac00089848007) (w 0x158427986d88003 0x1a140db40958972 0xf5440240978d22 0x2b61ea85868153)) (q (w 0x1b32057c52713d1 0x230c00a800b0022 0xfdc06c840e818b 0x79401281e081fb) (w 0x4462e2898a81ff 0xa82089c43d05e1 0x270208ec5c901aa 0x49e15282a10372))) (q (q (w 0x261c44484311135 0x10ac00c88c28253 0x22940a3c8931046 0x17f4102c52103d3) (w 0x10c4473420b8656 0xabc411420b8416 0x238c13088228443 0x82e105889284b3)) (q (w 0x133a141c4311125 0x14dc1c484cd005e 0x10f4538402f8a76 0x1040e542bf9126) (w 0x14ec29c873685e3 0x70449e84ee86a3 0xe521aac53b0a72 0x82c4524365813a))))))) (q (q (q (q (q (w 0xde620c88928417 0x9c41ccc0d50545 0xe7e20d88a4873b 0x22921d7c0d31555) (w 0x26407942838506 0x3441ca43b781e2 0x7740e143cf818e 0xf3c07882a3007e)) (q (w 0x239c2fe85f90b7e 0xcac19481f70506 0xde445241dd8416 0x354200c8b506f3) (w 0xca40ee843f08cb 0x11ac2a085ac83bb 0x1892194c5db05be 0x140c12c446f8bba))) (q (q (w 0x17fc48444a589f6 0x135e158883e899b 0x224a26fc561144d 0x77415f4503887a) (w 0xafe1c4838f0726 0x2364181823909bd 0x14f4237456b8416 0xab441f446f8a6e)) (q (w 0x208c25f81f1136a 0x23ec245855c8af3 0x9842bc457b8c62 0x774538856b11c6) (w 0x17b41c4838f0726 0x11bc475820b11b2 0xcac19282bf11ce 0x13cc27c825883bb)))) (q (q (q (w 0x77610588d903ba 0x82e46785df0bf1 0xcac15f88e703ba 0x9663248ab083bb) (w 0xe241c784370189 0x224c00c88e70726 0xa7a12cc2591046 0x177c01742bf8362)) (q (w 0x3744d284e0805f 0xaf42a3894b0366 0x117c30b86130412 0x25e426688a50ba6) (w 0x18b44bd890d0f9e 0x121c2418481090a 0x28e4387870d08fe 0x8e444987f3015a))) (q (q (w 0xe3c1c481fb0ffe 0x13fc43b852d0726 0x17b431f88eb0bfe 0x11ec32742098ac2) (w 0x1e242f3827106e6 0x239c15782b9107e 0xcc400c80c50412 0xe4c1c783890a7a)) (q (w 0x96447188230a6e 0x644114209919e 0x25e406a829684b3 0xae4210883f0f12) (w 0x239c12c80c5055e 0x7741c9838f0712 0x8242fc432b9046 0x826467832b0bbe))))) (q (q (q (q (w 0xa82195c1c3053d 0x70a1b9c29f1516 0x47415284110092 0x7dc156878901aa) (w 0x9c419544819046 0x120441f832b9446 0xe3c1c481f712f2 0x120626a81dd0726)) (q (w 0x13540ee81f70655 0xcac110883e8657 0x1504241813a8443 0x192432588e3018a) (w 0x23ac1c9838f0712 0xdcc2df89890bf2 0x7dc11c822111ce 0x120427c84d503ba))) (q (q (w 0x135a104c2091046 0x7dc29e86251016 0x135a110c8eb0a6e 0x10ec062432b8bca) (w 0xe241c9838f0c8a 0x10ec19582208877 0xf64449422191d6 0x25ec15f84b68657)) (q (w 0x1b04195892f0e1a 0xe3c1c485bf0bc6 0x75407842bf8726 0x189419786ff054a) (w 0x14dc29e8239057e 0xe3c12f87f903ba 0x15842f683890726 0x98447184a511d6)))) (q (w 0xafe11087890412 0x1bfc152890501e1 0xafc19883350657 0x8240ee82210f12) (w 0x443 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,436884902009806879),(1,1116961435118477405),(3,963857191877664901),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(12,1843241),(13,136905574113449),(14,136904701190294),(16,7674638256168252850309),(20,125355601207437),(23,136904970141925),(25,1121523315238051993),(26,1071984270166507670),(27,963853888912891957),(28,16712007907),(37,1720443782971269151),(47,1121523314164293729),(58,8597151127729203380377),(59,14020088513050473963580),(60,9298194926832661831741),(62,38884340957047103400135936313234882695),(64,549707643026093256057979797638),(66,1134992872836702269),(67,8486358055704008655001),(70,62870636581021727692275848),(74,4169428086951623770150),(75,32038674249289998237229062),(81,9039706321523815121043),(83,1103474827706769492),(84,279807698175895012606894129200),(86,111225344864159682557190192),(87,16711983273),(96,98966516703367),(98,1008926177124515936),(101,87421443252359),(123,9445854494003539263656),(126,14899929235),(127,1044931881915957381),(129,67102393593621030745907350),(133,1720443782971244575),(134,138555311210682),(136,1153060608667254963),(137,16643596313),(138,126457663250566),(142,118211661512857),(147,8633932004994613264534),(148,1753209),(157,37783101313563761341874224),(159,999895335282401430),(163,15771959381),(194,761196308224704645),(195,1616859344019447902),(196,548888),(197,13208413752811003355174),(198,125906229502109),(207,10773132750418941878276),(212,99517413433477),(215,1026915284316102788),(218,15436906723),(219,1324083581899038726),(225,1035923583082487942),(229,117661570228358),(230,119861130453143),(231,107598382910851808959569961),(238,129205569839281),(244,1925288),(246,131957436039342),(250,1135011022027219100),(258,136904970150119),(260,1058452027183792231),(261,140754200387684),(262,1026918033095172228),(264,2535603293493525574025291447631910),(265,5192920853161189796119410466488524),(266,623995531359238162279860240532),(267,1080994217999302828),(271,1720442135784071215),(272,8670839006686673313895),(275,13577312602188096593959),(281,16040476847),(285,302093037066762025235068084265),(294,8633945523490613641361),(295,138546787311701),(296,72845455265533976401526924),(300,15772426408),(302,72845455256526777146785932),(307,67102393539577835217404049),(308,8855301951524280041616),(311,83571004596248),(313,1135039063399170220),(321,1925241),(325,3547457),(326,103366241058964),(331,12752167062),(360,14020088509750529499195),(369,8633945525139679756445),(371,8633927506343123763357),(376,117661570228361),(377,9335106449725394895010),(379,111225787599526599590420497),(383,136901815607460),(384,136901345706132),(403,864796144500588702),(404,20771479603946580317128939724305834004),(405,581890156145534652719314444409),(416,14020088513049668231213),(417,210013029646387),(418,14161526934),(419,139104932995304),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(424,129208187412649),(426,129208119869575),(428,107598678076773038438522948),(430,1053947328648847525),(432,108203214796074095909396553),(434,1058461920909115524),(437,12027664488512367419398),(440,131957435981998),(441,1035932379846656168),(442,963869282008637492),(444,1925207),(447,3481957),(448,15053020595190753755202),(450,923326993851793540),(453,932334193106534532),(456,986377388634980484),(458,129202415255684),(460,118209446723737),(461,37783433336941040001228877),(462,118209648050329),(463,15771574359),(464,32519705027659348935003224510071125509804759826468),(467,15906414724),(471,118208238657671),(475,87971199082632),(478,131957436063918),(482,13208332683068834390054),(484,37782141889192951520952351),(487,129202885156996),(491,131947905556497),(500,1720442135448969278),(505,128150748948012475185659933),(508,126458266828947),(512,1925334),(513,13134604256868827963428),(514,136347495702601),(517,16913186940),(543,87971199107205),(545,126035018123768025208995866),(548,4612194981816907989030),(550,8265109734401089167510),(551,1139534415481462938),(553,9150292209824074612856),(558,107598235332395619655786537),(562,15771836567),(567,1153060609539793084),(574,5192920848324896149779745273815201),(594,8670839006686471856231),(595,96718234826097955610812433),(598,117660630065216),(603,108203214782563847118823462),(606,4612194981816908087334),(613,1711436584387518493),(614,14093875487146288930878),(623,309520677302456291936667418672),(625,77380144848956314797605031),(627,37783101282028116576272420),(634,309517654471344368206515503124),(641,15771574297),(643,8855464068462723014696),(646,1080989263015518249),(647,309521885785468468857410125844),(649,940942028867007175288410374204),(676,114852565098911132782338093),(677,107599010100150317097787465),(679,75264044851098923214028950),(684,279805581928377254618262143007),(685,279805582186631672750512930848),(686,33551491928950896100589612),(690,136347495702615),(696,12885893184),(697,73750083410241861267726360),(698,98961885667380),(701,519972228317374268109969721055068817817631),(717,75264044999736403487424647),(718,83571004579864),(720,11275280449),(723,11274821685),(731,130568490055422470280331314),(732,1153060608667254972),(757,1612350795918647366),(773,76473819410092127646138518),(774,9003029041897000100018),(775,1751958533056086060),(780,1711436585126035516),(781,118208238657684),(782,2535581006341135292622127065735221),(790,3416445),(794,210014103650366),(795,1117010915222290462),(796,14352044320389790793794),(809,14499618272979467206722),(810,16711999717),(814,20771540461079818391499963723638341652),(815,37783285731459402226376733),(816,761196308493181061),(817,3547445),(818,8597223188074167943318),(819,3252489),(820,1376296),(827,6510272596),(828,3547421),(830,140754200436967),(831,3547423),(834,3252519),(837,4612077878328575647773),(839,126035018231867610875183154),(840,1783483730447679532),(841,3187015),(842,97866602324103),(843,1842030525603495980),(844,3252551),(845,1720443784515035223),(846,3416373),(847,752189108969980039),(850,136905372786913),(851,3318087),(852,80273342496875),(855,2941249),(858,8855301943827497287845),(859,136901815607429),(861,1139516820744937641),(862,130870499888153826834022420),(864,1026940575633997924),(865,80273342496840),(866,80273342496852),(867,963850593599782998),(868,77380144839928223479644320),(869,684627416702812184),(870,1008886589873487968),(871,810728206269186100),(874,130872307921278477994967060),(875,127006345150639),(876,33249297426094277888819238),(877,12080308276),(878,16644243480),(879,104465752563859),(880,657604719426961424),(881,12752167078),(883,12950091770787864870978),(884,1053969319149797526),(888,1153045214564450385),(890,1134992872366907445),(891,103366240837765),(892,136349643087896),(897,3449191),(898,3481959),(899,1098977826827509908),(900,1117012568181407864),(901,1116976830361927800),(904,126457663250569),(905,3481969),(906,1044962122311188649),(908,73753108937509520857546900),(909,1080990366486618164),(910,1098977826223325317),(911,1080990362527146085),(912,810733703222796349),(913,2535593388461943308973816083193873),(914,9445818456959444811983),(915,8486515702034146181257),(917,810732055700734004),(921,794711),(924,1153027619291521184),(933,14315051745353585434628),(934,1013428127752511641),(936,111225344864159682825683021),(937,106114818760854),(942,12886147136),(943,114852565098911130903347229),(950,139104932995241),(952,1616859344355049534),(955,105559626522688),(956,118210453455007),(969,9224471041622993944754),(971,14056855885013754445856),(974,127005539770518),(975,118210453479583),(987,12885696576),(989,97866803740807),(992,1080943081043664937),(1003,105559559241769),(1004,118207768854664),(1005,1153058410181042345),(1007,9187509969790390550692),(1008,886400735498763035597200875593),(1009,435807185773826451725500874887),(1010,118207768764551),(1011,886400735498763035597402202185),(1013,815239503753126021),(1015,968373436425642131),(1019,134705677934742),(1020,981897982155816976),(1021,122060220457095),(1024,122060220211335),(1025,107599010140684363347304516),(1026,34156213156235533949059120),(1028,68010268423848631332905102),(1032,1008928925903593630),(1033,139104932995303),(1038,8634089656273022886021),(1046,125906229428372),(1047,1711506404651393084),(1059,815235655193903188),(1060,1711436585461653564),(1073,14020660528477266149436),(1075,139101174407316),(1077,1711436585461653596),(1079,1117010915222388856),(1080,8523395679379461947524),(1081,139101174407332),(1082,126457663250599),(1084,3166850113202627131669033295454382120826470417),(1085,108312969494662),(1086,707149264137011284),(1088,13134604256868827963460),(1089,16712081637),(1090,1116976278525370453),(1145,991329),(1146,15034138745),(1147,1720439936224051259),(1148,846776247090651269),(1149,1720443785051881534),(1150,3416421),(1151,2353039321721917269672125079879748),(1152,122060220809369),(1153,711652310518341665),(1155,1071984270166614182),(1157,16644243576),(1158,3383679),(1159,3137917),(1160,136347495620693),(1161,3121521),(1162,2535603292889062664220725840937040),(1163,1085495069049110703),(1164,134702322122872),(1165,9445872513900143747260),(1166,1157562001754161216),(1167,1013397337601654920),(1168,869282149525799048),(1169,108203214782563847118823494),(1170,801728704871055495),(1171,96718234826099057001496593),(1172,869283249036984350),(1173,124826092412252981700476978),(1174,3121461),(1176,14130642861308592652320),(1177,1720443785052012638),(1178,17181942009),(1179,1013428127752511638),(1180,1720443785052012606),(1181,6494006103054195196039),(1182,13356122247),(1183,8633945523490613698722),(1184,76473782561661419192287373),(1185,36876406948852789460844624),(1186,3023207),(1187,136905640345652),(1188,9298023808193663434908),(1189,262470492037476332793191841836),(1190,118209446748295),(1191,1031423832416747653),(1192,1098981675319402643),(1193,9445872513898734166197),(1194,5645379301271656726556),(1195,1121523864994103446),(1196,104464947265671),(1197,12751913107),(1198,689132662241525788),(1199,16443031702),(1200,134153036538004),(1201,8120885332),(1202,1116972980930379896),(1203,9445872508950931939516),(1204,131956831281236),(1205,139100368904345),(1206,106114617516182),(1207,9297843613625530097688),(1208,6641553030194527731764),(1209,725163659089313856),(1210,1819512527466643500),(1211,725165861937872926),(1212,981902380337037398),(1213,3383655),(1214,107900983300638041969311782),(1215,136347495702613),(1216,14161330326),(1217,9445872500154973159629),(1219,991319),(1220,16980582593),(1222,869294244422164616),(1223,711649014467035166),(1224,1335446),(1226,3121509),(1228,794649),(1229,1711436585662906428),(1230,117654254436425),(1231,14362091606),(1232,16912449633),(1233,12080390196),(1235,83569393868824),(1236,10201341976),(1237,127005539614855),(1238,309520072839564499569741529136),(1240,1134993975838253151),(1241,9335106447525834768546),(1243,16644751480),(1244,14610298741271156064322),(1245,2535588436701712380475322136920081),(1246,1040449725516660871),(1247,139100368904339),(1249,139100368904325),(1250,38825129559574344707721234465485113576522139844649),(1251,855767502150860824),(1252,16980582632),(1253,9335151503865624019122),(1254,140754200363189),(1255,77380144839928221734797469),(1256,1153027618216861757),(1257,140754200363237),(1258,1153027620096827559),(1259,1080989263283986504),(1260,117658348167263),(1261,1026919676791791668),(1262,711647912471830561),(1263,134153036538020),(1264,85772108734599),(1265,16643792921),(1266,15772049460),(1267,12027664488512367419431),(1268,16712007909),(1269,118211594469529),(1270,1099004215777730733),(1271,108203214755541699263078479),(1272,14610298737421724516418),(1273,8633945525140149616802),(1274,1098981675319574661),(1275,11141300287),(1276,1121514517467291798),(1277,1139547611298857153),(1278,139104932921537),(1279,79172421296209),(1280,963862685005914137),(1281,16443228310),(1282,62870636653085369849487502),(1283,106114818891945),(1284,63475173286816934754680979),(1285,114852565098911132446892085),(1286,105564391243829),(1287,12148138134),(1288,9002826357370088792197),(1289,114852565098911132782731356),(1290,16712007861),(1291,16980582625),(1292,9003056068993060806820),(1293,8302025743298712887456),(1294,3137893),(1295,136905372795073),(1296,104465551319193),(1297,12752167047),(1298,16643981399),(1299,309520677302483314084187455536),(1300,9002857884217955819673),(1301,309520072839564499570479824976),(1302,136905574064321),(1303,17181909173),(1304,136347495620633),(1305,1720442135448969310),(1306,309520072839546484622080311376),(1307,131948912320585),(1308,309520677302483314083717840944),(1309,136347495604249),(1310,16643981337),(1311,3137895),(1312,136904298733749),(1313,1121530463808979169),(1314,8855301951524280008862),(1315,105565935476894),(1316,16443228326),(1317,13171538285660035973180),(1318,16980582641),(1319,623995531359238162279457529989),(1320,118210788901017),(1321,12885426201),(1322,123709756727494),(1323,14430027923),(1324,1035946125889290374),(1325,74962403673991224975474808),(1326,16107044961),(1327,1720437186975481918),(1328,98961751179289),(1329,13171484235866900856880),(1330,16912449623),(1331,8486452625797618516102),(1332,136904768757953),(1333,14093821435703349223455),(1334,108203399286036679835312198),(1335,77379886400854259230048413),(1336,981897982155882520),(1337,846776246016852101),(1338,3449189),(1339,87971199090823),(1340,73752887527039391577047172),(1341,14429741209),(1342,1103508366972747929),(1343,9445818456958974943392),(1344,85767746134044),(1345,9187550532977523703905),(1346,97868280225945),(1347,52896666541324006669254792),(1348,1720443783441211454),(1350,2535603292889062664218526616354896),(1351,73753108942018619788140721),(1352,1035925232349929606),(1353,1031423832416821381),(1355,107598678099293235598630948),(1356,9187491980684071280793),(1357,9187528000683587739782),(1358,1031427680908943508),(1359,118211594543254),(1360,115758927359171785233547332),(1361,6235715653377287422097),(1362,869281050014171284),(1363,1121499673456427156),(1364,122060220809351),(1366,73753035317191154062360708),(1367,968389381894496391),(1368,140754200436965),(1369,968373436022988947),(1370,1013394038731186312),(1371,9445746397715199697049),(1372,111225344864159680946511889),(1373,1135039063399170237),(1374,136905372475561),(1375,136905372737705),(1376,111225344864159681416273961),(1377,122060489285782),(1378,122060220711065),(1379,881448370657337264749968695332),(1380,1031423832416788613),(1381,11141300371),(1382,1044962118485704840),(1386,8560104498502420471974),(1389,70126220951341722831732870),(1396,761196308224721031),(1398,77380587633871626576560285),(1401,9445854488504772657305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695722,get4 s2695722 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695722 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac110898911cd 0xafe27e88928443 0xe0410382bd0d2d 0x152c262807706c2) (w 0x23f4316897b0882 0x1c3c3868a2b0446 0x174422484df0a82 0x1b0451c85870972)) (q (w 0x224c278852707b2 0xe4c1c783890bfa 0x15842f688770a5a 0x2adc46142078bfe) (w 0x11fc21e84370f12 0x224c1f683d91472 0x8e410388e7094a 0xe4c1c7825f0ff2))) (q (q (w 0x8842b085ed0712 0x81e104826111c6 0xcc410481dd0655 0xba0eec207066a) (w 0x28ac2a088cf0a4e 0x3141ed8a390942 0x8e40ee88e70c96 0xe4c1c7825f0ff2)) (q (w 0x238c2b085ed0712 0x81c110820904c2 0x97e2e988a483bb 0x98447182bf03b9) (w 0x776104822104be 0x314104c4391125 0x29c428188e70c96 0xe3c1c4820703ba)))) (q (q (q (w 0x140c47340c58726 0xac44f2829e83bb 0x81e15c8823037a 0x14dc29e85dd0c45) (w 0x97e13c83948443 0xafe1ca83cf12b5 0xcae05980bb0729 0x962197c0190cd1)) (q (w 0x239c4618a691536 0x224c45284310856 0x106445a4259871e 0x236412c889306de) (w 0x1a7a12cc8a5018a 0x75c0a34331808a 0x14e445284e909de 0x14ec06288d904b2))) (q (q (w 0x191c1f38596818b 0x14dc29c8a831186 0x35407841478a76 0xcd62d088e684b3) (w 0x7c41318265028e 0x51e062885903ee 0x9940a3851d0669 0x31442c81f703e2)) (q (w 0xc5c1038788828f 0x7ec0fb80dd01aa 0xd4429088e7018a 0x26042074207828e) (w 0x9c4155883e84c7 0x2164103879d066b 0xd4429088e7018a 0xcd41aa4207828e))))) (q (q (q (q (w 0x148447382070396 0x14e40de835109de 0x31442c853b071e 0x3341524147828e) (w 0xcd606e82a4840f 0x17ec2f082a9107d 0x884475435590b2 0xe0627984de8443)) (q (w 0x314141835511cd 0x10ee0668316879f 0x17ec2df829f0546 0xf3c3c481fb03ee) (w 0xf3e062828311ce 0x17ea240c2a90f11 0x1172252c3031492 0x117c110445d86a6))) (q (q (w 0x13c1ca422188a2 0x137e517883e89af 0x9942ca85038b4e 0x21641e781f703e2) (w 0xcd43e74547818a 0x105219ac3030612 0x17ac1af80dd1302 0x11fc243897b0f9e)) (q (w 0x230c05680a90e1a 0xcd41c088eb142e 0x238c2b08379116a 0x149c29488cf1126) (w 0x31442c82390a8e 0x23642f683cf09e2 0xe743c443cf828e 0x216415582b7107e)))) (q (q (q (w 0xe761e788e7018a 0x22d41e7839f11cd 0x7540e1439d873a 0x12455741d5807e) (w 0xa0c50a88e6873f 0x10021e7c39d03ae 0x51c0ea814104b2 0xc5a200c39d03ee)) (q (w 0x16f4501840f025e 0x7ec06a85fb01e2 0x7dc0a381d5018a 0xa0c473839d03ae) (w 0xc8c35783c483ab 0x8e450183031126 0x22d420081b111b2 0x2bc467814703aa))) (q (q (w 0x17ec2ee88eb05ae 0xa0c473839d03ae 0x31442c83cf107e 0x3341e487ce828f) (w 0x177447582d7028e 0x31442c82390bf6 0xf3c41f839d03ae 0x22d4200828311ce)) (q (w 0x31442c848103aa 0x169c0a3c3cf107e 0x21620eac0c510b2 0xa0c47380c50a06) (w 0x16542fd439d828e 0x75441f85e1073a 0x51c06281f104ca 0x31614188e703ee)))))) (q (q (q (q (q (w 0xf5427e8a8d119d 0x15842ff8893005e 0x14ec29c8a8311b2 0x117c2e9864911c6) (w 0x23ac32588c3114a 0x22d2017c5fd0c7e 0x18cc23f8483081e 0x17ec2de8a030606)) (q (w 0x117c4cd8729121a 0x43e780cd114a 0x285441f85d505ae 0xbc42c85ff0bda) (w 0x2a0c46c89c911d6 0x12920a3c53b0a72 0x17b425e84cd0362 0x1ca4486835111b2))) (q (q (w 0x20fc16b85ff00ee 0x238c0178859142a 0x23ac0a388c30c8e 0x20fc2d385fd1392) (w 0x51e0178859142a 0x51e0a389e9119d 0x51c3c4802f06a9 0x51e0b787ae805f)) (q (w 0x17442a083d51455 0x75422f88a483ab 0x236401784f11126 0x25ec53a89c483ab) (w 0x12e4394872f0e62 0xa0e215889283e3 0x17aa1a8c2cb09cd 0x17b4266435586c6)))) (q (q (q (w 0xa0e14188a4873b 0x11ea102c205005d 0x1774237862305ea 0xe4c1c4853d11d6) (w 0xcbc32482f58a6e 0x185a1e7c02f0a52 0x20fc110845d132a 0x13c42fc85e1114a)) (q (w 0x208c449820511b2 0xb2c29188cf0ba2 0x16641f58177067e 0xe241c785370a72) (w 0x230c2ff8649018a 0xf3c0178529065e 0x10e43c4422191c6 0x14a419788c30442))) (q (q (w 0x88601788e31126 0x252a1c4c93511d5 0x88c1a083d1057a 0x160c03b86130882) (w 0xd8451984cd0b0a 0x24343878731096e 0x1bcc47e837f12f6 0x17fc45283530986)) (q (w 0x17442a085ed0ac2 0x233c44984b90712 0x13c443b852d0a4e 0x88410288d9005e) (w 0xd0419782f48683 0x119c0a3833e85eb 0x7c403b86130596 0x82c06285d10a82))))) (q (q (q (q (w 0x13c42f685610bfe 0x88410288d9005e 0xd0419788c31046 0xab426f40c585ea) (w 0xd0441180c50f12 0x149c0ea88ce818b 0x23ac32588c3005e 0x135c3b041478c7e)) (q (w 0x91421f80f107f2 0x127451c8165019e 0x17b41c9838f08fe 0x22d41ea81471046) (w 0x192c4618893083e 0x81446c82210ac2 0x13c4062863f11d6 0x12453341d5805e))) (q (q (w 0x126131840f0826 0x107c45a81d501aa 0x192c46187ff1126 0x81411080c5028e) (w 0x51c1048788828f 0x316062864b1186 0x1dc2c2831d07d1 0x1c14316870d0e7e)) (q (w 0x15842a0870112f6 0xd4c55041478bfe 0x6c419a88a5099a 0x51c3f384b7116a) (w 0x15042f6856103ab 0x13c449a88eb0ba2 0x238c44980c510b2 0x149c46784b90a52)))) (q (q (q (w 0x816017852111b2 0x18f4461842b1149 0x81641182051126 0x23ac2e8854103a9) (w 0x12e42f68561040a 0x2364467889311c6 0x208c29085270a52 0x31442c802f09e2)) (q (w 0x3160e285a6805f 0x252a0eac47f0ff5 0x21c2102c5450a86 0x8260b380cf087e) (w 0xbe01781c503d1 0x18ba0eec78903ba 0x131a0f4c4850ad2 0x23da0cdc19b06ae))) (q (q (w 0xb4c30a420b860a 0x17fc51942218c06 0xc1c182897485eb 0xc1e53683e8860b) (w 0x3b43f283650e4d 0x77406a80f1087e 0xcd62de874c863b 0x3b407880530655)) (q (w 0xc5c15f434183ba 0x3bc0b3805300b2 0x7740fd81f70682 0x7ee23281dc83ef) (w 0x22d44a6832b03ed 0x77413881fb06f2 0x6141ca41f7865e 0xd043f780d30656))))))) (q (q (q (q (q (q (w 0x7dc0bd8379116a 0x1e720fbc32f03ba 0x3c418e87e504be 0xde445a80d5087e) (w 0x20fc155885902f6 0xbc473832f03ee 0x136a017c8c303ba 0x158451981dd8b56)) (q (w 0x7ee22a894a83ef 0x88e111822909b5 0x2822017c283005d 0xbec576422984f2) (w 0x115c168425f8c82 0x1852141c9f10d22 0xac05f42bf8a9a 0x2382168c86710e6))) (q (q (w 0xb6415f431d8b06 0x71e0e384b6857f 0x13b216cc02f0c15 0x6440fe432b8382) (w 0xa84151830d061e 0xecc2c14341805e 0x115c4f84357875a 0x59c3c8436588d2)) (q (w 0x64c0c8829e86f3 0x7f601781fc8713 0x1ba203ec02f00f9 0xbc173438f805e) (w 0xe4e01789f285cf 0x84a171c02f05c5 0xbc5374213805e 0xd76017835c872b)))) (q (q (q (w 0xbca1d9c02f0d91 0xbc4d942f3805e 0xfae0178718879f 0x932005c02f0015) (w 0xbc008424d805e 0x5601780148023 0x2a3a200c02f139d 0xbc49f4415805e)) (q (w 0x1196017881c88bb 0x1e9a017c02f024d 0x1b3a093c16f02f6 0x11be00a80110016) (w 0x117223dc0ab024d 0x120619f833b061a 0xb94179845d0e71 0x12e426242e58902))) (q (q (w 0x64c0c7829285e7 0x121625c84c68327 0x18ac034806b042d 0xde43d344c78246) (w 0x16c079437992ee 0x135e0688958899b 0x137e05880b70d99 0x139e0bd81710f35)) (q (w 0x140e2f381a713bd 0x14b618a831303f9 0xa342e281a7098d 0x14de2f282fb0522) (w 0x131c31583a900e1 0xa342e281a104be 0x23e45148a9d0246 0x97e2f282fb0172))))) (q (q (q (q (w 0x1da405a80bd0d95 0x131e13c879c8753 0x14e60b881790e8d 0x250229dc30d03f9) (w 0x14dc0d080710b8a 0x179414681230522 0xc3c29d407191f2 0x35c06d86cc8247)) (q (w 0x14ee2d583e88a6f 0x7f229ec64d0801 0x1612081c52d0206 0x5ec42545478ace) (w 0x7fe0ff855c8ad3 0x6c40de84db11ad 0xb8a2b5c5330a62 0x120624083950492))) (q (q (w 0x59c076457982de 0x35c4b2457d819a 0x2b6c276457f81b6 0x21122cbc5210b03) (w 0x24f42764599942e 0x16ae0b880ec8b3f 0xdc22d6c5211075 0xd041f545af846e)) (q (w 0x12022dac2710e0e 0xe4a301c1750c96 0x191c3ed4607940e 0x1406880be8c17) (w 0xf3c10a40bf8132 0x9c430346298522 0x95c17881e48c0f 0x8dc1b883c103fa)))) (q (q (q (w 0xa9429089070e2a 0xbc615182770b8e 0xa0a317c41b112d 0xe6c31681b70d0a) (w 0x250c39d821d047e 0xd9c1b482f50276 0x51c2f584b70812 0x102c2ff89d70ac2)) (q (w 0x12e45208a171096 0x223c44588950be2 0x14a42908527111a 0x101c31785e10bf6) (w 0x62420c8417038a 0xa0e20c8831083a 0x225c2fd85271119 0x175c2e6841b0832))) (q (q (w 0x244c03b42838506 0xe6e2b784ea86d3 0x15be1f083e50e11 0x2d408080a30521) (w 0x126c38440a384ea 0x18be02887e28937 0xa32327c6470bf9 0x1c5a32bc0b905ce)) (q (w 0x1c3455c46598516 0x151e10f85468cb7 0x1344267802d074d 0x95612a862e874f) (w 0x18be23984770029 0x1e32240c1750901 0xaa43c5466b8552 0xbc60de82f08cdb)))))) (q (q (q (q (q (w 0xba2cbc1bd0b2d 0x24f41a5402f8a5a 0x105c20c888a8cdf 0x19ce29389d28ce3) (w 0xca233ac0c70545 0x19ee23582df09ea 0x161a341c6731119 0x11d4384468587b6)) (q (w 0xc2452f468d88e2 0x1a5e123855a8d23 0x9842a981230671 0x1a8615487808d3f) (w 0x19a2351c0190f01 0x26415146af855a 0xa7c4ea83728d67 0x1b062af8a828d73))) (q (q (w 0x1aba364c5f10fc1 0xabc33446d3838a 0x141e28685068dcb 0x143608c806310f1) (w 0x5400580110d85 0x234427d88ca8dd3 0x1bae27c82f289f7 0x2a5a376c14f0f4d)) (q (w 0x33407846ef94c6 0xbf616082fc8df7 0x14b40fe82771441 0x1bfe1388ac88dfb) (w 0x1f9a192c3250829 0x17b41c044158be2 0x51e27981468703 0x15220cdc5d70335)))) (q (q (q (w 0x17b40f445498baa 0x14f60ba853c83d3 0x282a12fc17104bd 0x174450947178baa) (w 0x82624c82088e33 0x1a7a102c52f0409 0x64c1f546438c86 0xca6055832887d7)) (q (w 0x18a20fbc5ed03ed 0xbec03846298326 0x1a7e27986ee80e3 0xe820f8c4ff03e1) (w 0x13dc20a43a18806 0x97e23c825e8807 0x12da12ac15d04a9 0x141446d4415928a))) (q (q (w 0x13f43c544798a2a 0x126e24a849a8a0b 0x40a28ac2b30f19 0x252a133c52d04ce) (w 0x55c3b446ef8c0a 0x2ac3d5472d82a6 0x244450b86708e6f 0x1d062e382a08e73)) (q (w 0x13ea39cc41b0e71 0x16ec31344fb8e3e 0x5c406045c18b82 0x1d364fd884c8e3f) (w 0x7f2047c24d011d 0x1194045424d837e 0x1c52098c1050262 0x11e2908597008e))))) (q (q (q (q (w 0x21422cbc22d03f9 0xd2c38a47618552 0x584098434f869e 0x10a4518413180ca) (w 0x1e2620f877a8853 0x9a2263c0c7098d 0x1ec0454269948e 0x1ebe091838e8117)) (q (w 0x1dd23e7c1a1051d 0x223a3edc6af0b4e 0x11e623c889509fe 0x209440a84fd103d) (w 0xae43ba47e188f2 0x1f9e0e0829e8fc7 0xd9e2b183671245 0xc7629785310639))) (q (q (w 0x1b222b1c3cb00f9 0x15844bd890d0a76 0x1b262af88048a77 0x212a3f9c1bd0dc5) (w 0x5643a347f9883e 0x108c3bd47ff82a6 0xf5418e4805883e 0x117c460431d91c2)) (q (w 0x207622f88a29017 0x1aa2280c5011121 0x3c4058881f8fca 0x1eb427380ed087e) (w 0x14d4297871705be 0xd14207482381aa 0x14c428084da868b 0xc7444845018a66)))) (q (q (q (w 0x15ac4fb431d89e2 0x148446b85ed07d2 0x18d22b5c4f10a6a 0xa94131830308fe) (w 0x235c2728412904b 0x14d431a83e908fe 0x169c41e483f8a62 0x209441f8303052e)) (q (w 0x1c344bd890d0ad6 0x17ec42b88e1063a 0x17744c48a4d1182 0xc7606a8531142e) (w 0x228a2b5c0d513f1 0x22442e8888106a6 0x1b6446b8655119a 0x1cec47e853309e2))) (q (q (w 0x202a41fc5310c6a 0x14d403b87191046 0x202c32488e09017 0x20f4451871710ae) (w 0x20fc4f48a15119a 0x14bc31a873b0c5a 0xc0c0d885310a6a 0x18d618e88e90ad6)) (q (w 0x235c2f6877109b9 0x16f42fd84f109ca 0x11fc209840f06be 0x14cc29885350c6a) (w 0x15ac18181b101aa 0xe7c1df8a9a89bb 0x16f403a840f0822 0xa6426e85f90bfa)))))))) (q (q (q (q (q (q (q (w 0x230214cc0d50ad6 0x20bc3098823103a 0x1754412873b0c5a 0xa641518271107a) (w 0x14d4297831d11d2 0x3c214cc0d50a62 0xc7606a843f103e 0x71414c86e511c9)) (q (w 0x2acc53986a889bb 0xc72297c2c1058e 0x10dc44845338fde 0x8240bd83168ad7) (w 0x14bc299856b1182 0x1c0c28088d70382 0xc0c0d886310e7a 0x9c450782970546))) (q (q (w 0x35429885350ffa 0xc5e14c88e50bd2 0x14060bd82ab10ad 0xa6447284c7063a) (w 0x14c61fb87268a5f 0x140406a80f1063a 0xc7614c88e50a5e 0x208418e856b1181)) (q (w 0x239418b883d09ba 0x10cc45142998532 0xc762de840c862f 0xa643c383171121) (w 0x13c42fd42999166 0xca61a98328862f 0x1376464864711dd 0x304280c2710545)))) (q (q (q (w 0x132c455452f8376 0x229c55f876d113a 0x1aac3948323048e 0x17ea299c2d502a2) (w 0x29e44e8529014e 0x7427889690b0d 0x22ac2ee88a70bf6 0x1ac431687130996)) (q (w 0x91c1ed83230d5a 0x3340a980a7114e 0xb5444e80010f8a 0x14c1fc86c4814f) (w 0x25ec32d43db80b2 0x58c25b884d0eae 0x229c4b4889f1242 0x14a429381d9087e))) (q (q (w 0x17ec362888709e2 0x135c0d885bf04f2 0x22842f682070542 0x29a103c0cd003a) (w 0x213448f82070606 0x1e8c0b187571242 0x3bc29788471066 0x29e06686fb02b6)) (q (w 0x185c54484a11139 0x229c316873f157e 0xb5c25e87010e0a 0x227c45583c50bfe) (w 0x27a441985cd0bba 0x6c40ec8a150bf6 0x2884151884d0606 0x221c44d82790ea6))))) (q (q (q (q (w 0x16402983db0d8a 0x33400e88a1014e 0x1c1439f810a814f 0x177444f88ab078a) (w 0x76418185fb13d2 0xa8c150889b0362 0x9e406383f91142 0x14c3628887098e)) (q (w 0x81e05387c500b2 0x1844025890f10c5 0xb0c08d8108878b 0x242a161c12d013e) (w 0xf6e23884b302ce 0xe341f6858f0bf9 0x11c42ee8623070e 0x12bc1ed84a18c12))) (q (q (w 0x5a623884b302d2 0x1ce43be82b71099 0x213c15b877e87b7 0xf6c0968ac3098f) (w 0x12cc0b5816702d2 0x113c263412d88e2 0x59c0b483db025a 0x4b623884b302d6)) (q (w 0x4520b4c2b11069 0x354561416b9552 0xf6c218888887b7 0x6440fe44d78e72) (w 0x2aa408a84eb122e 0x154c2c7858b081a 0x41c08d85c10b72 0x12cc1c683f5089e)))) (q (q (q (w 0x131a083c471095e 0x5fc083811b8e72 0xf9c26b812d0966 0x1672263c471095e) (w 0x190c197452f886a 0x113c56182c30b72 0x131c39c876f0efe 0x14d626b84710966)) (q (w 0x16e418685910671 0x2b0c04f82c30212 0x5d409684af089e 0x5a419cc4710966) (w 0x182426389530a6a 0x85a0b4c73908e2 0x189c2dc81ef0bc6 0x2b0c04f82c30212))) (q (q (w 0x5f40b9811b089e 0xe3426b816907da 0x12cc2578609070e 0x5fa08dc12d08e2) (w 0x178c10b83e70672 0x42431385b903de 0xe1c561809f0586 0x11c425784b30c12)) (q (w 0xfb204fc44f025a 0xe3404f8173020e 0x11c425784b3070e 0x41e1f384a0813f) (w 0x85c084c673065d 0x189c3118219020e 0xe1c04f88b90bba 0x1ce423884af0c12)))))) (q (q (q (q (q (w 0x2afc19741078236 0xfb41ed88b9025b 0x1ce408d810702f2 0x12bc2598387071a) (w 0xf6c04f410788e2 0x285c454409f8252 0x20ca04fc107013e 0x5243a441078562)) (q (w 0x124c04f411b82aa 0x5a615888a8813f 0xcba0b9c5f90851 0x1ce43f6417d85ca) (w 0x19140be417f8fe2 0x9c435d83408587 0x219c1688099065e 0xb0e3f682c302ea))) (q (q (w 0x5a432285dd02e5 0x5a63be82c31066 0x22a20b9c8fd06b1 0xd02083ca17020e) (w 0x9c435d82d101b2 0x1fb43be8481020e 0x19140b4832f1136 0x285c21a8a3c820f)) (q (w 0xb0e1a9835882d3 0x285c37c8169020d 0x6441264107820e 0x5fa0b4c4bb09de) (w 0x5ec322817d14f6 0x112c24e4107820e 0x13120bec4130822 0x1cf447e8703038e)))) (q (q (q (w 0xbd42b0813b0e76 0x5fe2a085d10972 0x1d420e3c5c90819 0x107c44e424d87a6) (w 0xb963238a2e85a3 0x149c44f814706a9 0x28544508019102e 0xb944538a171156)) (q (w 0xcba172ca41109a 0x221a19cca150a42 0xcc2172c33905ca 0xa8c42387fb0956) (w 0xb9444d80d507d6 0x17841388a41145e 0x220c132807c85cb 0x291c0c183830776))) (q (q (w 0xcb4097849d0a9e 0x1f940dd833107ea 0x2e442387fb073e 0x283c14b85e10bf2) (w 0x16d413880d50546 0x17843f6889b01aa 0x19dc44e433985ca 0xb9619c82e5070f)) (q (w 0xb9441987531419 0xb5400043398f3a 0x1cd42d486bc87b7 0x22ac16f84cb0cbe) (w 0x121c1ed884d1312 0x112e197889c8853 0x66419c87c50852 0x1e8c32a889f0bb2))))) (q (q (q (q (w 0xc0c0e0881710fa 0x20cc15082a30f3a 0x218a19cc0a505ca 0x184416f8285125a) (w 0x2132214c89f0bb2 0x10a44558989054e 0x205c28e8199114e 0x195400d85fb113e)) (q (w 0x9ac05282e51066 0x2832135c3390b7e 0x1b24277444f9312 0x229c02780410f82) (w 0xc0c1ea848701e2 0x221c290881709e2 0x1f140b7851d114e 0x1060e082a50622))) (q (q (w 0x21340208a2d1139 0x20cc2908817054e 0xce42e385bf05ca 0x10613587a310fa) (w 0x17ea135c6491419 0x10619c85bf0082 0x1cbc2d98a750989 0x150416f80770852)) (q (w 0x1de44f85d90bfe 0xce644e83db1099 0x1dc4558a171312 0x148445388170332) (w 0xb9441984f10a3a 0x1e8c06687c5014a 0x195444f80d110fa 0x142c03b44298082)))) (q (q (q (w 0xce203bc89f0332 0x1dc45386a50c92 0x177440b88ab0caa 0x10a42fd85fd159a) (w 0x21f436287a30056 0x34406380e70f8a 0x20cc0528041019a 0x19dc44d404185ca)) (q (w 0x16f429085bf00ea 0x1de290844b0bf2 0x39e06a841f1135 0x119c4d64339910e) (w 0x2a940bb87a30f82 0x15041ea833901da 0x18fc32588ab113a 0x13c4020884d00ee))) (q (q (w 0x148440b851d114e 0x146444f85d9110e 0x14842d382e51066 0x22aa03bc2e51066) (w 0x20cc00082d71392 0x3343e2807705ca 0x10a62ee874c8673 0x7ea238c0770bf5)) (q (w 0x1524126823b05a6 0x1c4c28588630c26 0x1cec39f88170c5a 0x150434d83ab0e2a) (w 0x157c11981ed06e2 0x16fc2ef8a83113e 0x17542ff84710b76 0x17bc19c84291156))))))) (q (q (q (q (q (q (w 0x354066889b13b2 0xb9441988a310ca 0x28120fdc57700ee 0x8e43e087af02de) (w 0x142c1e38a27109a 0x7b41de8303054e 0x2a0c150889f0abe 0x20cc2dd85bf0bbe)) (q (w 0x17bc2bb807705ca 0x7ec20382f1102e 0x8dc01a41ed8fda 0xd60f581bf071e) (w 0x7ec01a81ed0bf5 0x1b04499403580ee 0x1ca4181890d0e82 0xd43d184cb0cbe))) (q (q (w 0x7ec03b82e51066 0x10a201ac4830bde 0xbc401a88ab0b4e 0xb9441987ed080e) (w 0x257a01ac07703f6 0x255c2fd81ed80be 0x1dc0fd80351136 0x205c019889a806b)) (q (w 0x1f1416b82a7078a 0x15f44558655109a 0xd444e8a1714d2 0x1dc02082e51066) (w 0x1f140538a0c806b 0x213416b80010083 0xb944198077143e 0x1a9444e88131156)))) (q (q (q (w 0x100201ac035114e 0xb5c00040778c92 0x1da11bc84d03f7 0x4b4168407782de) (w 0x8ee44380d51136 0xcc2126ca4d1155 0x8bc0e187bb0e3e 0x17e42df82a10546)) (q (w 0xe1c168c647157e 0xce617280350476 0x20cc53e826b0bf1 0xce444d82e5006a) (w 0x287c11b87c484d7 0x22741358529014e 0x20cc11d824d05a2 0x20ca053c03505ca))) (q (q (w 0x1d5a11bc2e503f6 0x2a43d1824702da 0x25a4243830907b6 0x17742fd84f1110e) (w 0xb9441982371156 0x3c405388a7006a 0x243c5194237840e 0x22ac2ff84870996)) (q (w 0x8dc42689551312 0xd445082e51066 0x8de10380a7114e 0xc24318890d0a65) (w 0x20cc2f685ff12d2 0x29c01a88a105ca 0x5e445587a30eae 0x22744b98a1702e2))))) (q (q (q (q (w 0x8de10380f1046e 0x11fc24680491135 0x2b422540498fda 0x13c43e87a2815b) (w 0x227407880ed0996 0x1f04426864b02ee 0x17e444380ad0486 0x227c31687130bbe)) (q (w 0xbd40bf873b0e7e 0x205c27f82e51066 0x25a445085ed114e 0xd411b8049014e) (w 0x12422788aa8093 0x1261728833046e 0x10fc152803f0d89 0x594188892104f2))) (q (q (w 0x2b602487c50ea6 0x20cc05680490081 0x221c073804185ca 0xcf40eb80868093) (w 0x22744b9864b14d2 0xd414e829b0092 0x77a043c84d0082 0x8e440b82070346)) (q (w 0x1504246813b02fe 0x177c524889f0246 0x29a445585f909e2 0x229c3f68a170c96) (w 0x1b1406687c5014e 0x226c2f880c701a2 0xd4450804101aa 0x226c1c38087109a)))) (q (q (q (w 0x169a01ac04101aa 0x20cc01a89e90a4e 0x22ac16b83c505ca 0xd4024889d142e) (w 0x354066889b0f8a 0x20cc05388a70082 0xb8c19d404185ca 0x264070404982ea)) (q (w 0x29e52485f8810f 0x1df2056c6490bf1 0x109c3be40e78552 0x1ce444e41a38082) (w 0x181c3e7812283af 0x1dfa103c29704e2 0x65427642379402 0x10ec4c8423b8322))) (q (q (w 0x1dbc0fc81f30712 0x644007858083e7 0x1b9c2484191832a 0x9362aa84d283f3) (w 0x104c04083c30271 0x4c20c86c48103 0x29ec3f8800f0012 0x13e40bf41398ede)) (q (w 0x4e609c87e882ff 0x6560ca818f1431 0x9ae26d89e709b1 0x4c09c84330d89) (w 0x24361800f0012 0xcba14dc013001e 0xda42c242d18a4e 0x150427985610bfe)))))) (q (q (q (q (q (w 0xce6316884885cb 0x130a19dc4570c2d 0xd2c4f5436986ee 0xd844a54371869a) (w 0x9c41c98aa686ef 0x13f42eb8a348713 0x10cc361438f87aa 0x104436280d50d96)) (q (w 0xd3614d834d0696 0xe2c1a6841912f1 0x1b0c14d8391070a 0x10944bc43ab8d8a) (w 0xe441c2838b069a 0x2aa21c2c9650536 0x344363438b8926 0x18b430c4391818e))) (q (q (w 0xd0413b81fc877b 0xf162498ac28787 0x26e015809b0695 0xf1e0788053065d) (w 0xe02200c0c90821 0xe72214c2e513a2 0xc0c30a843b921e 0x8e419f833d0596)) (q (w 0x17fc2e885410852 0xcd619a85f8867f 0xcd4214c5751069 0xef438743359066) (w 0xf941f0846e877b 0x113e49a88448897 0xb462ef82d10bf5 0x12e02580cd0f79)))) (q (q (q (w 0x12e02580d51069 0x79c3a7802b1569 0x11be02c8239048e 0x1854394890d0095) (w 0x1982025c5ff0a82 0x2034025872102e2 0x20ac16888390032 0x17ec4a385cd14d2)) (q (w 0x12c35288408097 0x20d412383c88097 0x103c3a787bd0e42 0x12ac0bc816702e2) (w 0x20ac2fe843f0282 0x17ec4a385bd14d2 0x12e35288410096 0x6c412184a5144d))) (q (q (w 0x29a44158147096e 0x17f4323884109e6 0xf262f682d11072 0x11bc0f181970d3d) (w 0x6c41e4880d00b2 0x15042798147096e 0x17f432388410e36 0xb4441c85d10bda)) (q (w 0x12c41d8a691056 0x251c31e85f48097 0x24a025c04b108a 0xf9c013c0f3004e) (w 0x9043a7817900aa 0x24e11c8abf101a 0x20cc3978a750585 0x20ec33087210c32))))) (q (q (q (q (w 0x20343a7852102f2 0x21042a08243048e 0x174402584f10126 0x24e16888390b32) (w 0x20cc39089db0cb9 0x20e42e880a5016e 0x1544dd874e8483 0x20c404985d101e6)) (q (w 0x114441c85410482 0xb4402584f10b32 0x1c841de82f68127 0x24c0bc81710e9e) (w 0x166416888390a82 0x2102049c83108a2 0x24e0498241825a 0x20cc1ba80d5087d))) (q (q (w 0x127c04989711062 0xdd650e839c8127 0xd541af8ac51069 0x2a6441581470bd6) (w 0xb4441c88310126 0x12c290883b0b32 0x9a049c019101a 0xf6411c874f02f2)) (q (w 0x11fc4a1813b0796 0x16441d85ff0126 0x150400c880d0a42 0x12c27882d11072) (w 0x9e12088310b32 0x295c13c86650229 0x1cac3f286cf07ee 0x104454d80748097)))) (q (q (q (w 0x17e42de85bf0182 0x12c07780f10956 0x12e24b80270e56 0x254197801d1075) (w 0x257c18488410362 0x17f42fd882b0c8e 0x12643de804b14d2 0x1cac168883908fe)) (q (w 0xbdc418401d804e 0x7436d88348097 0x1b3c3f28428803b 0x16ac07880b112ba) (w 0x7408781710e56 0xcfc2d6401d804e 0xb4441c8a690c96 0x906308844e8127))) (q (q (w 0x1c4c2fe84f10b11 0x1c8423586190e62 0x91c12088450a82 0x5c41e5874f0f32) (w 0x12cc257882b02f2 0x7416888391532 0x12a1aac8331082 0x1c8430c87310e26)) (q (w 0x25c40bc81710e9e 0xb4441c8541093e 0x175c12389ac8097 0x13c442088390a82) (w 0x91440643bd8796 0xef441589ad0126 0x150441985d70e9e 0x17f427882d11072))))))))) (q (q (q (q (q (q (q (q (w 0x114402584b50796 0x9161aa801d1082 0x42c2df80751069 0xcf448683030bf2) (w 0x24c38c82390e52 0x20e42a085ff135a 0x13c416883350f7a 0x12c25a83cb0bfa)) (q (w 0x203203ac01d108a 0x20ec41585210486 0x111c4d68a2b00ea 0x12d41e582450896) (w 0x742fe84f10096 0xd5422888330bae 0xb4441c88450a82 0x1b3a025c2411082))) (q (q (w 0x4b402540758192 0x1d606980748097 0x20ec049c1470bd5 0x1d4209887106be) (w 0xa0c19740758fba 0x20d441e85091066 0x20ac31e884500ea 0x12c32388410c96)) (q (w 0xb4441c8027003a 0x1814519401d9062 0x1afc34c86531372 0x7dc0d88824804f) (w 0x13840d882628097 0x12c23f841306be 0x1d632581088097 0x25ec53a83691245)))) (q (q (q (w 0x42e25c87290e5e 0x19f20fbc4f306b1 0x3741a242418c92 0x9c13542458622) (w 0xcd64bd890d004f 0xc1a1a2c4311061 0xc1e2b0897b121a 0x20421aac0cf1241)) (q (w 0x36415143598706 0x5cc387436984f2 0x13dc17b854102e7 0x25142c143bd8ba2) (w 0x51c27989228793 0x18b428944298bda 0x5cc2c2444791fa 0x2ae20b9c56109e6))) (q (q (w 0x28fc2f5444b8a12 0x1a4c368444f8d22 0xeb412383dd06d6 0x10a44a1813b0076) (w 0x1584279814709b6 0x15042ff84b90bda 0xf7615b88a886d7 0x264011803d0d89)) (q (w 0x34406386c48853 0xb04107859688df 0x1df2238c1df041f 0x68c44344818226) (w 0x1c4420841a39136 0x3743ce4491953e 0x133c10c828e8943 0xb044b044a58356))))) (q (q (q (q (w 0xb0405082968583 0x258204ec5e7013a 0x172c16282c90dbe 0x179c13884bb013a) (w 0x6fc25281fc813b 0x4c2f382710976 0x9c435942c1813a 0x86414a42c58582)) (q (w 0x130e2f381ab099e 0xb14261823303f9 0x4c04e82c109d6 0x253a009c2710976) (w 0x2762f381ad074e 0x1b1436384170d99 0x3e004800f0583 0xb0427680451355))) (q (q (w 0x9c425d809d0cde 0x1e82007c013001e 0x11642587c30d16 0x179c13884bb0949) (w 0x12ec0e0859e8583 0xcbc00742c584e2 0x27400982c5069e 0x3e0c882710976)) (q (w 0x9ca04ec36f0655 0x133c00582e90ada 0xb443d835b052a 0xb162f384bb0692) (w 0xb1426881ad0699 0x6fc16081fd0c1a 0x9c427684e90476 0x3c04e80130bce)))) (q (q (q (w 0x1884139423b8976 0x7f42e581bf0736 0xa54005860d07ea 0x134426783a706b6) (w 0x9c4160834b035a 0x12ec04e80130bce 0x3e007823b06da 0x240c781951559)) (q (w 0x262f384bb001e 0x932007c3f51395 0x179c0d6800b06b6 0x6561b4834c8027) (w 0x9c425d800f0026 0xdbc00484e50bce 0x2a4c337400f86da 0x139414d827106d2))) (q (q (w 0x139437140138012 0xd6c269423b8012 0x86a126c5e7035a 0xe4c0d5855700de) (w 0x48c19283690cde 0x1be2f38271061e 0x27d41268219149d 0x1bc1b4866f042a)) (q (w 0x9c425d80130476 0x24272829b0bce 0x2aec2694013801e 0x6b44a789f5005a) (w 0x9c425d83690cde 0x139428b829b0bce 0x3e00780130012 0xa8a009c2b90ef9)))))) (q (q (q (q (q (w 0x22a400986ff08de 0x146c28c8271102e 0x19ba009c00909ca 0xb613886ff0cea) (w 0x20643bf82b91171 0x172c164810d0e72 0xa8c0e5838d039a 0x9c425d829f127a)) (q (w 0xb428d85190bce 0x3c004829b09ca 0x41424a8808801f 0x3e0078012805b) (w 0x4e004851b0b41 0x5a2037c2b9101d 0xb841c9810d8466 0x179c13889610e0e))) (q (q (w 0x27b20b4c00f0536 0x6b62f381230726 0x26aa0e5c1490f21 0x8cc0d641cd81a2) (w 0x13bc14d82710fce 0x85600784bb0382 0xa6c14b8a0f0359 0xe4c175810c8437)) (q (w 0x2641d589f505c2 0x9c40b482150436 0x3e007829b0bce 0x9c437f81cd0755) (w 0x3543f140998166 0x106c427851b101e 0x4360078009109a 0x5a605a80bd0755)))) (q (q (q (w 0x3c004851b00dd 0x2641f5406f8026 0x43403787750133 0x4e00785e70026) (w 0x179c37f870b0131 0x145400780090a32 0x1464009882710ba 0x2600780090a36)) (q (w 0x3e3be87390efd 0x4e3ad814b0f91 0x25343ce81150821 0x2660b386fa80df) (w 0x26a086c0d50721 0x1754110409b831e 0x85606a8956831f 0x100210dc3f50715))) (q (q (w 0xc3c0d6422187ee 0x8ce2f88366835b 0x2b1a11dc5d70585 0x64c2da424d8bae) (w 0x5760ae82668327 0xc1a133c4fd0a75 0x13dc08542738bda 0x50e0a1850c8217)) (q (w 0xc34091845d15a9 0xa5614d81bd0fe6 0x404005c00b0755 0x7ac4a44101820a) (w 0x14a432489cc820b 0xb06091829e83d7 0x1b32161c4ad10b9 0x20c2162c0c901a6))))) (q (q (q (q (w 0x6c452842c9945e 0x24c25b82e186be 0x2854293888d028e 0x212c44882831112) (w 0x17b431e88990c96 0x178400d888f0ac2 0xc5c32388951062 0xcbc41885e1110e)) (q (w 0x148c52142e98592 0x9461f38250860f 0x20ea186c10710a9 0x237419782ab04be) (w 0x237415b8785142e 0x22aa12fc30d142e 0x3ba186c8990866 0x124408a80f10e3e))) (q (q (w 0x16f42058411153e 0x1e3c29085f31232 0x3543c74325861a 0xc962058325061a) (w 0x102a0b5c16b0639 0x2472195c78f01aa 0x251c24f85fd0552 0xcae414832b064a)) (q (w 0xd2619587f71051 0x17f448e844f09b9 0x11fc3ea834911be 0x1044207893706be) (w 0x177c46a85bd093e 0x102c1958829064a 0xcae0bc84cc864b 0x25ec25b82e10bd5)))) (q (q (q (w 0x15842f68ab90e1a 0x5e402d825885c3 0xc343c782e10ece 0x13c429388df11aa) (w 0x6c477891d1132 0x102c55f85f90bf6 0x641928829093e 0x7d60fa89d485c3)) (q (w 0x19ba186c2ad0f1d 0xc9613880bb0166 0x23221a4c4311131 0x23c21a6c2e11342) (w 0xd26455834d0692 0x84a1a7c6390e95 0x177c18342138782 0x5ae2de816a860f))) (q (q (w 0x20cc00e8a610ee5 0x744d18836803b 0xd6e32885f8803b 0x210a12ec06904b9) (w 0x76419801d068a 0xa5a039c3a500e5 0x721a2c6ff021a 0xbbc00e43678726)) (q (w 0xe2e23088aa85df 0xfaa1c8c6411305 0x26f41d5439b8b7a 0x105c00c888a874b) (w 0x1040568a7d1112 0x17f429488150482 0xa5a056c8950c92 0xcb41998aa701ca))))))) (q (q (q (q (q (q (w 0xeaa199ca2f04e2 0x229a1d3ca790166 0x2af435743c1882e 0x102e056877b0803) (w 0x102c00e8649145d 0x29dc1d5440b912a 0x141c14a84fa881f 0x3641d5429589e2)) (q (w 0xeaa248c0df08bb 0x7d41e14495818e 0x7d60918297054a 0xf0e3c784351155) (w 0x129601f803d0549 0x1c9a256c52f110d 0xfdc1b483e309c6 0xdc4374825b0432))) (q (q (w 0x10fc07883c503ea 0x3541d78a7f0766 0x2224256817b0a7a 0x19343f488870836) (w 0x1e8a0fac895020e 0x22b210cc45f08ce 0x1064456425b83ae 0xaa400e43719116)) (q (w 0x12ee020877c8767 0x2322261c4391351 0xa9c42844c785c2 0x13aa267c81b099b) (w 0x16ec52487150b5e 0x6e00d81bd0a42 0x26ac1d544d1865e 0x9c405d80b3021a)))) (q (q (q (w 0x73c1bf83f289a7 0x153c00e41998332 0xa440cb8350839f 0xd4613885e10602) (w 0xdfe3d187390f49 0xe92187c30f0dad 0x297446243a58922 0x17c20843f389a2)) (q (w 0x288426bc2a50b92 0x17c1b444dd81aa 0x7044c042218442 0x1dda0e0c3a50756) (w 0xcb42a7801d0b4e 0x16f42e485f90542 0x70421f805f0822 0x442543a58442))) (q (q (w 0x85c31582cb0856 0xd6424e8a47088a 0xdb42fc832d0ca2 0x98c00e85c50b7e) (w 0x14041518a51054a 0x8840e0843f074a 0x494268801b0976 0x10ac25d42178caa)) (q (w 0x85e10b877b065b 0x85e10b80d51351 0x134c507838907d5 0xa6c2f089a901aa) (w 0x10ac3e1436d880e 0x169c3df438982ca 0x98c02f8412874b 0x4bc26e405f81aa))))) (q (q (q (q (w 0x10fc1c483a500be 0x35411084bb0382 0x85c1b6801d0036 0x1de418884d680bf) (w 0x7400d87db01ba 0x17c10b876b06da 0xf6c3d0405f9332 0x1adc18783928383)) (q (w 0x105c25d421784e2 0xc3e153884a8443 0x267a1b6c4390efd 0x206a02fc05f0e66) (w 0x2ec1a843898566 0x1e040e683a70082 0x178445e888b0712 0x7341d3435184e2))) (q (q (w 0x109c44541cd84e2 0x214410b81cd0f02 0x22b42f0829b06a2 0xd440eb88c886a3) (w 0xacc3c041d7915a 0x734219878086a3 0x35426983ea839b 0x85c42882b30f02)) (q (w 0x101c445889d039a 0x206c14d85e103ae 0xebc26f8aa4839b 0xdc409387a701aa) (w 0x150428583530332 0x22f440d82a710a2 0x6660e6801d1116 0x740cc86af0f01)))) (q (q (q (w 0x26242674199839a 0x73400e81991192 0x195400d83f3113a 0x214200dc05f09a2) (w 0x6c062805f8482 0xce01986a0818b 0xcc1788039008d 0x31440d87f50a3a)) (q (w 0xce00d805f0036 0x7401cc51d1429 0xce00d8033008f 0x227a02fc6d30ee9) (w 0x6a062c5d30ba2 0x6a019c0330d4a 0x10e401941998cfa 0x163407f834a839b))) (q (q (w 0x14745418715013a 0xda40cc80330036 0x19240e6884a813b 0x85207fc01b0332) (w 0x7362fd80d503da 0x3fc3ba87770081 0x6c0cc86490066 0x6c28e81cc81ff)) (q (w 0x10ac01941cd8066 0x7b60e681d79112 0x27201cc0390035 0x7cc04ec4a10b8e) (w 0x740fd82a90ed6 0x192401981bd0072 0x85e07f801b0332 0x90601981ed0985)))))) (q (q (q (q (q (w 0x9043bd82b31029 0x3fc0f681d7042e 0x205c15980fe83af 0x7b60eb84bb03ae) (w 0x6a10bca150039 0x2743e24047808e 0x11c0fd81a30fda 0x75c07f8033037a)) (q (w 0xe41d9404783da 0x11c45d81cd0f1e 0x3fc00d81990c76 0x66431d8a650073) (w 0x107c01c40478036 0xbc42d3409d8066 0x101c0c8877b019a 0x1f0c00d851d0072))) (q (q (w 0x11c07f81fb013a 0x85c07f82a90066 0x1dfa00dc01b0a3a 0x29a445640338566) (w 0xa1426084f48073 0x1cd439486631256 0x11ac05582df0c2e 0x28bc00e40478ba6)) (q (w 0x15041a98446813b 0x64621f83aa81ff 0xbb43f786f7081d 0x6660b7898d0172) (w 0x2a0e6c0cf087d 0x18bc239800b8022 0x1941f6401188ee 0x40600281010242)))) (q (q (q (w 0x2232090c3d70ec5 0xb7c42481d7815e 0x90600f834e83db 0x1314141845b08da) (w 0x1744435823303ee 0x22344eb84f30972 0x224443081ed015e 0x1c0c39d862d11fa)) (q (w 0x22542ff8a330e7a 0x7b623f801b111e 0x11ac22d83570481 0x21ac2f581f7098a) (w 0x275c27984b90ba2 0x22544488861111a 0x125c3748397015e 0x1c4c0f688890926))) (q (q (w 0x1cfc47e862d0e06 0x17fc519873b0e7a 0x6c44788950f42 0xaa43c241ed88fe) (w 0x8ce487884883ef 0x7b4170424185ea 0xec10e809683db 0x1cec19c888c843b)) (q (w 0x6c44782f5015e 0xbb644a82e108fe 0x65c47e85d105e5 0x1cec44689d709e2) (w 0xbd405785fb05fe 0x178423f801b111e 0xbb416b801d0596 0x212a176c89505c2))))) (q (q (q (q (w 0x87409d42f18c06 0xa6c17682f08277 0x7b655f8a1703da 0xc1210ec41d110d) (w 0x2a5c2c286a70402 0x29d4389826b073a 0x1cbc39889ef121a 0x17b443589150e52)) (q (w 0x15042b081470972 0xd92100c5ff09e6 0xdac1d8826b0d32 0x1584279820108d2) (w 0x225417081470126 0x192c323863d1096 0x17b44488861093e 0x6c44784b90bae))) (q (q (w 0xbb415482c885db 0xe341dc847c8593 0xc740b5833f0706 0x212c4c48a2d05c2) (w 0x223c0f688950592 0x87417688890036 0xf7c10942c9910e 0xd1c18e816b0706)) (q (w 0xbb416485290c16 0x7b400d821d1112 0x12d2109c4bf110e 0xd7c1dc80930ad2) (w 0xbb42fc831d02d6 0xb8400d888f1112 0xde425942c9942e 0x2454246845108d6)))) (q (q (q (w 0x17fc2b0849f1286 0x5c40b3804485db 0x1bc4176404582f6 0xb5c204824085db) (w 0xbb4325884b0126 0x13cc4eb82c9008a 0x2afc50b889505c2 0x175c109877b05d2)) (q (w 0x6c44781ed097e 0xcfa022c1d7110e 0xcd20ebc64b02f6 0x1c6448a872907a6) (w 0x17b42b0854109e6 0x9a0f6c5ff0972 0x7b423184a30792 0x12e42f682f503d2))) (q (q (w 0x15842a085ff09e6 0x15140ce869e804f 0x3dc2fe41e9847e 0x13cc40140f78036) (w 0x9c487886a83db 0x27d400e40278ba2 0xb261f183908427 0x7205cc0b90039)) (q (w 0x9d400e4297852e 0x4f4107808884eb 0xbb635b801c827b 0x87e2b3821f0b0d) (w 0x720d0c1a10039 0xa4c00e428f851e 0x6a60d4801c8527 0x72148c2910039)))))))) (q (q (q (q (q (q (q (w 0xa3400e42eb85d6 0x2f605e801c851b 0x7205ac0b50039 0x2ec00e40b38166) (w 0xbc62f0801c8177 0x72179c5e50039 0x69400e43058bce 0x9c6138801c834b)) (q (w 0x72143c2870039 0x69c00e42898512 0x6ae0d5801c834f 0x7217dc2fb0039) (w 0x246400e42f985f2 0xce64ef801c866b 0x7217fc2ff0039 0xb9c00e43479386))) (q (q (w 0xc06180801c85cf 0x721a5ca410039 0x1c1c00e434f8dee 0xd961e7801c86af) (w 0x721b5c3eb0039 0x283c00e437194b6 0xe26508801c86f3 0x721c8c94f0039)) (q (w 0x1e7c00e439392c2 0xe96511801c872f 0x721d3c59b0039 0x2acc00e418d831a) (w 0xece549801c8763 0x721e4c8470039 0x1fbc00e43cf905a 0xf5e3f5801c87a7)))) (q (q (q (w 0x72060c27b0181 0xb6400e43db8dfe 0xf7e4b5801c85b3 0x720c9c1930039) (w 0xea400e43e38c0e 0xfae314801c8753 0x72051c0a30039 0x1c400e43ed8a06)) (q (w 0xfce32b801c80e3 0x72207c9510039 0x9ec17e4445937e 0x81e103801c84f7) (w 0x720d6c1ad0039 0x5a400e41eb83d6 0x26004801c82d3 0x7217ec5010039))) (q (q (w 0xc9400e44478e3a 0xd161a2801c864b 0x72199c3330039 0xe6c00e4295852a) (w 0x760cc801c8737 0x666454801b1141 0x9aa060c0c114ed 0x1b1a135c4b90ac2)) (q (w 0x70a22dc0db01ae 0x3c4151833103b2 0x14a40eb88b68663 0x6c45881071176) (w 0x192c2fc85df115e 0x4a445c8039065e 0x168c0ee4039915a 0x119c3cb84ca83bb))))) (q (q (q (q (w 0x11b62ff857a88cf 0xa4a127c739049d 0x1d7a0e3c31d038e 0x81a18ec5d305be) (w 0xf8c138894d06e2 0x10fc4b24207900e 0x5ec06a83d3075e 0x10ac08988c70f1a)) (q (w 0x23a1b8c4191172 0x7bc02e83e500da 0xd04041806f0e12 0x9e454f8727037e) (w 0xf144b283f706d2 0x35407883af087e 0x44c463878d02f6 0x22e409288070856))) (q (q (w 0xe4427405d8832 0xc02036c49f0073 0x1be19780bb034a 0x1d641de83531135) (w 0xca444d40838656 0x12e404180b70f4a 0x285c05788bb115e 0x2afc45b84fd00de)) (q (w 0x6c458832f008a 0x12e4194406d80da 0x23dc377406f89fa 0xf341e8890d07d2) (w 0x23fc379823d047e 0xd4c2eb823b02e6 0x158427b85ed0972 0xc0c21d87168107)))) (q (q (q (w 0x6c415182a504e2 0x15842ff8147096e 0x22ec047c5410bda 0x13dc0368a17021a) (w 0x22dc00d88b1008a 0x8cc1ce406d957e 0x22e4036832e8227 0xb4424f8039115e)) (q (w 0x117c1c7406d9172 0x1b44ce88ac82e7 0x5cc013406d9112 0x2e4148417388be) (w 0x2e407941bf85f6 0x8fe094806c8467 0xa5a168c1ad0549 0x24c434843298922))) (q (q (w 0x25e01d80968657 0xd940fe81ab05fd 0x86c08a41ab86f2 0x45600d838d14aa) (w 0x259a10dc22306ed 0x124c384422388ea 0x17cc218848086ef 0x22e21e6c4ad071f)) (q (w 0x123422743d18252 0x61e0c385ea87c7 0x19a402b805112c9 0x14611c82430112) (w 0xfa221dc471053d 0x15844bd890d03ba 0xfa621b877a83bb 0x1e041f489890f19)))))) (q (q (q (q (q (w 0x10b43c643e9820e 0xf3403a878c886f 0x21aa238c9a90f02 0x1cec3b4862d08d6) (w 0x11ce19f839d02ea 0x1e14239812d0f15 0x1e0c3be801b0c96 0x1e32239c77d0df2)) (q (w 0x23ec3c285e90036 0x1c64394890d073a 0x10ac20544758bfe 0x121c22f8475086e) (w 0x11c43c184730f02 0x1dac1f4878f0efa 0x19a21f4c3030622 0x180419d443787da))) (q (q (w 0xfc254808c8677 0x291415184130086 0xbc418385f901be 0x8ea046c271127a) (w 0xe2c3da423b89ee 0x5ec0c242198432 0x6b431f86b8830b 0xc1e138801b05de)) (q (w 0xce2f9806d0065 0xcc1c5c76d0cd1 0xcc4c4884e8067 0x1fc435783068067) (w 0x14ac2f9806d0efe 0x6c2ee863f0bee 0x1b411b43078066 0x8de183884f0be6)))) (q (q (q (w 0x116a183c1a70fbd 0xc243e3829705da 0x35c04344718606 0x11ce1d282970756) (w 0x1a1c353843904d5 0x4ac11283b5036e 0x19fc38182a30186 0x1d0c39e81b10076)) (q (w 0x2764535844f012a 0x13cc239852d0f8e 0xbb41c988af0342 0x1fc41f6827105fe) (w 0x22c445b85ed038a 0x1b43bf81570036 0x18f445684710be6 0x213c2ee8033046e))) (q (q (w 0x22201dc9350c7e 0x1d6401e809100e6 0x83c11a869701c2 0x27640c080a10606) (w 0xde422d85cb053e 0x69c14381b50372 0x55c00d88b10fe2 0x17cc036877f109e)) (q (w 0x1ce0d282cb115a 0x10ec296803d010d 0xa240dc847306f2 0xf4011843a807b) (w 0x1cc18082890372 0x187c17c836505f6 0x24d431f863d0076 0x17cc03685dd0fe2))))) (q (q (q (q (w 0xce11b8033116e 0x213a01bc06d006d 0x1b41b6403b8552 0x222408388ad0be6) (w 0x1b43bf80330076 0x2ec3ec40338be6 0xf60f386688077 0x222c2188301118d)) (q (w 0x227405d803b004a 0x614197403b847e 0xe1201dc0bb0076 0x1b0c0bd83d30696) (w 0x1b32039c17b07a6 0x8fc01d807307a6 0x5941fb844c810f 0x1b3416283b1010e))) (q (q (w 0xee11f803b00e6 0x1d6c334847f0e45 0x222c02780531002 0xccc027c0d301e2) (w 0x13c42f688c50ac2 0x85c26388bf0c92 0x1ce00d8989013a 0x222a043c1a70cd1)) (q (w 0x227403988c70862 0xf1a039c03b047e 0xec069807302f6 0x9d4149403b847e) (w 0x23cc01d40738166 0x30e4ff81208143 0x1c2070c1ad052d 0x11843d040718172)))) (q (q (q (w 0x9c4474121910e 0x225c448888d0036 0x10ac51588a0804f 0x227a095c3d50a82) (w 0x6c062812b0856 0x9c202821709e2 0xec05080e30312 0x10fc02983aa804f)) (q (w 0x23b451b840a818b 0x9e01d80a1004e 0x9c18280af040d 0x81a013c23f0142) (w 0x9c1a483351312 0x1c2013c23f0142 0x22a423087b302de 0x862038c4511312))) (q (q (w 0x8fc0138071003a 0x22a200ec03b0142 0x7ac013c89706e2 0x38200ec0a1003a) (w 0xf5c3b2403b81aa 0x38606a837880e3 0x2592013c0a1004d 0x14aa050c0c901a6)) (q (w 0x85c07181390076 0x9c04e86490036 0x19a200ec23f003a 0x12ec4544027815e) (w 0x4ae4c3801c8077 0xd2c0958a250039 0x60600e83870257 0x740c0812b0ce1))))))) (q (q (q (w 0x14e0298668803b 0x2a0403b857901ed 0x1ea203bc0e30272 0x19c2095c7ab067e) (w 0x1de03b81398c96 0xcf405386831521 0x30420c801b0272 0x102418189290bd6)) (q (w 0x43c17a839d091a 0xc74394890d12f6 0x223c03b801d0bfe 0x2b203bc01b0832) (w 0x1de20b80770832 0x642053c5ff0639 0x6c06a83af07f2 0x17cc03b806d0273))) (q (w 0x30c24384668303 0x7444587a10f86 0x5940bb80ad0aee 0x6040a0817b02de) (w 0x15b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436884902009806879),(1,1116961435118477405),(3,963857191877664901),(4,15504023604),(5,119860593524882),(7,139102583455768),(8,123709890871453),(9,8264852992934283845665),(10,119860593524883),(11,702641815212294172),(12,1843241),(13,2040039),(14,12953264180),(16,7674638256168252850309),(19,16711983144),(20,125355601207437),(22,68010157743385838343037070),(23,774712055513211030),(25,139104932773974),(26,136899466002496),(27,963836296726847541),(28,963854439339966528),(29,8053751832),(30,1044931881580167208),(32,16711360596),(34,136904298537032),(35,20771662180297450013018200686637498397),(36,77379554359468629844836509),(37,7748766898648363793219994589659239),(39,304928727009111969919415161768336543252576),(40,41209313416391296599083807866649845809),(41,84121834545192),(46,9150454321264422625311),(47,864774695634247721),(54,117658012811350),(55,309519165776233371479642120221),(56,74959304463334464452722704),(57,1098968479300739124),(58,136904567431361),(59,9187347827556468056149),(60,9298194926832661831741),(62,4422080338314117699579800034803847),(64,549710363109187388973622886534),(65,18777536203173552980152905003721826366),(66,1134992872836702269),(67,125905154768936),(69,62870046294216368882516103),(70,22747172972577265546821475556852847985790423195700),(71,45339330430530960849936449),(73,4612194981816908169281),(74,4169428086951623770150),(75,32039153918680209994088487),(76,123705729687688),(77,896314743211597958),(78,17181909044),(79,1153060607929049303),(80,9150553418602596302968),(81,6936691930377273630772),(83,1711436583582212125),(84,279807698175895012606894129200),(86,9187347827556468039752),(87,16711983273),(89,84122639949876),(90,86321663205428),(92,86321931657268),(93,84122639835188),(94,86321663090740),(95,85772041625735),(96,720661712555008053),(97,131951059804241),(98,6235720156976914776201),(101,87421443252359),(112,118209245290548),(115,83568521388085),(123,140754200428712),(126,14899929235),(127,1032479775865302696978226421820),(128,39881302521181483182598833949612605573),(129,549697972062271710891632468118),(130,1135012671898640540),(131,16980385985),(132,140754200338657),(133,7727890247903465320234632484626505),(134,84122774044758),(136,1153060608667254963),(137,4612194981816908103740),(138,136904298946775),(141,711647910324084761),(142,118211661512857),(144,85768417288264),(145,106115691282594),(147,869283249036984348),(148,1753209),(149,5192866379868791785364975447318556),(150,16712081633),(152,557121078272726585324201902213),(156,136903627374745),(157,1393950400484740346568480678151262675772178471),(158,36889910659587441266796815693953204360),(159,999895335282401430),(161,386578382959305066761281567924922548912145),(163,13245325257006199382081),(174,67101729398243836627697809),(180,86321663098932),(181,1103508367442895054),(185,2535581006945672002919285360599106),(190,8265109732204750291094),(191,37783285803521946684211241),(192,9187347831406638112853),(195,4501514517374651056198),(196,548888),(197,13208413752811003355174),(198,125905692500020),(199,1711436585125765173),(201,134150486130740),(202,118208641155204),(204,8053899348),(205,107598235323386772274356229),(207,10773132750418941878276),(208,95119098552372),(209,16711860308),(210,92919806599220),(212,95118292983860),(213,76473745600600582778961972),(215,1026915284316102788),(223,9335151477473183735860),(224,5755821039748016152607),(225,1035923583082487942),(227,8191322751509583790132),(229,5829873724570430832665),(230,968361891486441605),(231,75264044851091775717294132),(234,118208708272223),(235,616562148762605031712776577125),(238,15237519568823499866150),(244,287236245327359959558202499117),(246,13134644792563942072388),(248,7727890247903576009709022910128169),(249,12886237208),(250,1013416027151532104),(251,1035911484024561717),(252,2150173131189928875084353894891550),(253,563003284097769503),(254,102266259734690),(255,52290137339437320069726266),(256,20771540473459823321091086328200233025),(258,279807395833728110513388732462),(260,8523409190178344132761),(261,1720439936224075835),(262,1026918033095172228),(263,105016045478050),(264,2535603293493525574025291447631910),(265,1098981675117879348),(266,1121523864994103449),(267,16712007732),(268,138548934877277),(269,267898183950916897426692328735015453109226920657502252),(270,5839061017),(271,945897415690972116777551134767),(272,136895707930648),(273,9445872508951267483836),(275,13577312602188096593959),(276,7748348669620493910163),(281,720662262310830132),(285,13134568225872584286281),(287,14362550358),(288,4612194981816908365884),(290,122060220670111),(294,107598235323386772274618404),(295,8322211925),(296,72846082454832482526281868),(298,6383334645262242160775),(300,118208238657672),(301,139103255052384),(302,72845455256526777952116878),(303,1139537164662710374),(305,122060220448918),(307,15237519568272670400574),(308,8855301951524279926928),(311,83571004596248),(312,1466420),(313,15237519568823499931710),(317,7084410015748688412725),(321,6235476935654773530676),(325,3547457),(326,103365100077108),(327,1098981675118133300),(328,1098981675118002228),(329,1098976176620339252),(330,8855464082206618361908),(331,12751913012),(332,876630),(333,163),(351,114852565098911131977130029),(352,869292596161462434),(353,136353804714048),(356,1139543211977195725),(360,8449478071757395116084),(364,9335182999372375965748),(368,138555177050236),(369,869298643609600157),(370,4612194981816908087344),(371,851275997957562420),(372,1121520012541624372),(373,106115557072948),(374,136901815214132),(375,139101174472756),(376,16712114228),(377,16980549684),(378,1720443784716410974),(379,111225787599526599590420497),(380,139100905906228),(381,139100905775156),(382,11141300276),(383,136901815468084),(384,136900204724276),(386,16443547700),(387,9187509969790390550580),(390,1134990677303009321),(391,105557948538921),(395,16712106089),(402,896305396557455412),(403,864796144500588702),(404,118210251751476),(405,2292167330180651074158434042773535),(406,136895707815960),(407,1843368),(408,70428415296562457742614678),(410,134698496884788),(412,134153036398644),(413,14020088509750462554172),(416,106114818867350),(417,210013029646387),(418,1031428778540843060),(419,139098758094900),(420,2064508),(421,136904298733620),(422,16913473660),(423,103363288014900),(424,1008889885857685545),(426,968380033428299912),(427,1098976177224319028),(428,123160269267102),(429,9298280543613355819200),(430,105015844151461),(432,108203214796074095909396553),(434,1139514621251829812),(435,869298643609600052),(436,14429765779),(437,1098983872262209588),(438,963853889651261513),(441,1035932379846656168),(442,1607853794032148542),(443,74961702855361106359713912),(444,11745280052),(447,139102583488540),(448,4612194981816908103728),(452,9002812836675132104756),(453,139104932995112),(455,10201538633),(456,1031422181135917108),(458,9445602257235269124253),(459,118210453299252),(460,118209446723737),(461,950365084558983220),(462,1720443784716410942),(463,118211594215559),(464,3969690555134157295794631275832246199942234148),(466,12751790132),(467,75264044999736402614738996),(468,5608481308422950846488),(469,9798992004),(471,118208238657671),(472,968358592548855860),(473,1031422181739896884),(475,87971199082632),(478,309519165776233364882236907537),(480,131948912320599),(481,138548666663033),(482,123709756727446),(484,689132665597231156),(486,1245305),(487,125905088446516),(488,16644751446),(489,968361891083739188),(491,720660062750679092),(493,125904350126132),(494,136345079521305),(495,139098758258740),(497,34155954888303854171463711),(500,106115691118616),(501,604172774658065048909860995124),(505,6420205617060791918644),(508,126458266828947),(512,1121528811318845465),(513,13208364209366677250121),(514,136347495702601),(517,136902150586440),(519,1098981673708707892),(522,111527760786504077349265446),(532,83023128240212),(539,125906698272808),(543,87971199107205),(545,126035018123768025208995866),(546,139098758209588),(547,1098971227744149556),(548,4612194981816907989030),(549,111225344864158031679070225),(551,34155954888307702462160927),(553,9150292209824074612856),(558,118207634522244),(562,1013429776952729733),(566,63473172392115171305366972980250640415),(567,84122774044756),(572,131956831232041),(573,58336611337101117405700117),(578,107598678058758090038738980),(584,14429642884),(586,84122774061188),(589,9150598493085333971064),(594,12751806599),(595,96718234826097955610812433),(603,108203214782563847118823462),(605,16710795288),(606,4612194981816908087334),(611,138555176222816),(614,1008911876090142761),(627,1013398437112578076),(634,309517654471344368206515503124),(642,8855121760255218360344),(647,309521885785468468857410125844),(662,105014904504479),(664,8486515702030119624841),(667,1008893737839919200),(668,1013398437112283152),(675,945897415690972116777819766831),(676,14020088513050473570349),(677,107599010100150317097787465),(684,279805581928377254618262143007),(685,279805582186631672750512930848),(686,33551491928950896100589612),(689,4422070426331175033218964986585169),(690,136347495702615),(695,9150598490336890331256),(696,12885893184),(697,73750083410241861267726360),(702,123705729687700),(703,1116980128896811128),(720,11275280449),(731,130568490055422470280331314),(773,1121530463808921769),(775,1751958533056086060),(781,118208238657684),(782,2535581006341135292622127065735221),(790,3416445),(795,1117010915222290462),(807,136905372795105),(812,3023169),(813,124523528879920601868279825),(816,761196308493181061),(819,3252489),(820,1376296),(821,1116976278525190197),(822,1080947480969355317),(823,896314193254432900),(824,15033098325),(827,6510272596),(828,3547421),(829,20771479613851007436457157337637167124),(834,111225344864159682556985361),(838,9335169517714511872120),(839,126035018231867610875183154),(842,97866602324103),(843,279805582186631672750512799761),(846,3416373),(847,287236245327382478658266857508),(848,1008889885857685557),(849,83569326497816),(858,8855301943827497287845),(869,684627416702812184),(870,1008886589873487968),(873,3557105689),(874,130872307921278477994967060),(876,33249297426094277888819238),(878,16644243480),(880,657604719426961424),(885,107598678076772488547999780),(886,8264843959344669401113),(890,1134992872366907445),(893,87971601784968),(894,783720904035393689),(897,3449191),(898,3481959),(905,3481969),(907,14020088513050138124341),(914,9445818456959444811983),(918,702645111263600673),(923,8486204891529061244949),(942,12886147136),(944,1008911876090142745),(964,83569393983512),(969,9224471041622993944754),(987,12885696576),(1003,105559559241769),(1008,131956831748201),(1010,118207768764551),(1020,105559626539072),(1021,122060220457095),(1023,702640713217089569),(1026,10201342039),(1042,1720493266296815726),(1060,1711436585461653564),(1073,14020660528477266149436),(1077,1711436585461653596),(1079,1117010915222388856),(1082,126457663250599),(1090,1116976278525370453),(1145,991329),(1146,15034138745),(1147,1720439936224051259),(1149,1720443785051881534),(1150,3416421),(1152,122060220809369),(1153,711652310518341665),(1157,16644243576),(1158,3383679),(1165,9445872513900143747260),(1167,1013397337601654920),(1169,108203214782563847118823494),(1170,801728704871055495),(1171,96718234826099057001496593),(1172,869283249036984350),(1173,124826092412252981700476978),(1179,1013428127752511638),(1180,1720443785052012606),(1181,6494006103054195196039),(1201,8120885332),(1202,1116972980930379896),(1206,106114617516182),(1207,9297843613625530097688),(1213,3383655),(1214,107900983300638041969311782),(1215,136347495702613),(1219,991319),(1220,16980582593),(1223,711649014467035166),(1224,1335446),(1228,794649),(1229,1711436585662906428),(1232,16912449633),(1235,83569393868824),(1236,10201341976),(1237,127005539614855),(1240,1134993975838253151),(1243,16644751480),(1244,14610298741271156064322),(1251,855767502150860824),(1259,1080989263283986504),(1262,711647912471830561),(1264,85772108734599),(1265,16643792921),(1278,139104932921537),(1282,62870636653085369849487502),(1291,16980582625),(1293,8302025743298712887456),(1296,104465551319193),(1299,309520677302483314084187455536),(1301,309520072839564499570479824976),(1302,136905574064321),(1304,136347495620633),(1309,136347495604249),(1310,16643981337),(1311,3137895),(1315,105565935476894),(1317,13171538285660035973180),(1318,16980582641),(1320,118210788901017),(1321,12885426201),(1324,1035946125889290374),(1331,8486452625797618516102),(1332,136904768757953),(1333,14093821435703349223455),(1338,3449189),(1339,87971199090823),(1342,1103508366972747929),(1343,9445818456958974943392),(1346,97868280225945),(1347,52896666541324006669254792),(1355,107598678099293235598630948),(1359,118211594543254),(1361,6235715653377287422097),(1368,140754200436965),(1374,136905372475561),(1375,136905372737705),(1376,111225344864159681416273961),(1378,122060220711065),(1381,11141300371),(1396,761196308224721031),(1401,9445854488504772657305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695722 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c3248abd15e5 0x6162f9807700da 0x7142958a7d0bf5 0x1dc03681918036) (w 0x69e25f81850be6 0x33c1aa83f90189 0xfe2062c01b02ca 0x2ba20b2c01b0192)) (q (w 0x1cdc33d41ad81a6 0x6b41d586610256 0x740bd864b03ae 0x1dc03681650036) (w 0x19a41a984bf0be6 0x2b42848541034e 0x1bc09381388257 0x74215812b117e))) (q (q (w 0x17cc03b806d0036 0x16fc198412b815a 0x2314516817b14d2 0x4ac06a896d0856) (w 0x1b400d81a70cd2 0x61405685f300ee 0x28b421588c48257 0x61405688d10bbe)) (q (w 0x3143e541398256 0x10ac05640c5815e 0x22fc03a88ca834f 0x29c09340758036) (w 0xbd439d862d0302 0x69c03a8139003a 0x87c0a141ad8256 0x1cc433c890d0e26)))) (q (q (q (w 0x29c1ec87350e52 0x23043ad82df08d6 0x5ec0bb812708f6 0x6240d6848f0302) (w 0x13f42ff801d01c6 0x1d42f680ad0272 0xeaa053c12b034e 0x192c02787c9039a)) (q (w 0x29c49480c501ee 0x1d427e85610bda 0x5940958139034e 0x1dc03680ad030a) (w 0x26241a6404f8be6 0xcba027c041009e 0x78c3344075808a 0xb5c0d0833880ef))) (q (q (w 0xaf447b40a78596 0x152410d839c815b 0x18b44bd890d031e 0x118c22a870f0e1a) (w 0x150425c8a2b0b06 0x17b41ea85ff0baa 0x22c2062c4fd0ac2 0x144446e40f78036)) (q (w 0x4141b9412789fa 0x2592095c2710426 0x5143b5407180e2 0x72c3b44139829e) (w 0x5243c041398272 0x5a0a1c9030f92 0x1e420bbc6cd02a6 0x1e020a9c153029a))))) (q (q (q (q (w 0x263a0c0c72d0dda 0x2ec0598017028a 0x1f1420d87c6830b 0x54402a8748831f) (w 0x1d1a0d3c791131e 0x5140a5801700aa 0x29dc07980c7034e 0x249200bc14101da)) (q (w 0x9c400b8185017e 0x106c3ab40178282 0x1a5205fc7590eca 0x5c066818584e2) (w 0xeaa0d3c0170132 0x69c2be80bb0166 0x2e42be4017802e 0x2e407641a7802e))) (q (q (w 0x1c20d6c141002e 0x1c60a087d30296 0x9c417883890755 0x43420d846e836b) (w 0x2fc0a5818e821b 0x6d4038810d00aa 0x6b406a80d1018e 0x2e407981a70282)) (q (w 0x263a00bc141002e 0x4a038c6cd029a 0x1c41eb801393ba 0x50406680d1018e) (w 0x5443d34071802e 0xde41f987ff0eb6 0x2ec0758055004a 0xc6407181f30282)))) (q (q (q (w 0x1b3202ac071002e 0x3ac1cd81850452 0xbc40c940bf8172 0x2a8c2d088c7018f) (w 0x2fc3d381510eb6 0xc640a0807100aa 0x1684463410d802e 0x32e0658176830b)) (q (w 0x5443ad810d0166 0x5043e480bf0f4e 0x15403880170632 0x54c06587fe817f) (w 0x15400b80b90166 0x1540a080ec80ab 0x61202ac071017e 0x2e407580c700b6))) (q (q (w 0x5140a680130f4e 0x5c0388055024a 0x4c408f40138282 0x22a00bc065069e) (w 0x4c1e64055807e 0x1d140ab875a80e3 0x5540ac8780817f 0xbfc1ae893a8197)) (q (w 0x2d417380690d9a 0xde42968313017a 0x231c14b80c70546 0xbfa075c2710fea) (w 0x1a412a893b041a 0x2f41d482e7031a 0x31c15183790a5a 0x55c0f9878d052e)))))) (q (q (q (q (q (w 0x50418c827101d6 0x2fc0a18071021e 0xa7a075c0130196 0x14b41738025150e) (w 0xd5c148829300ca 0xea436582f1021b 0x43c13881f30f1a 0xbc405e810c823f)) (q (w 0x55c3fa88c70a6e 0x3ac06d80d7023e 0x9c40a180cb017e 0x1c400981410632) (w 0xf940088100817f 0x194010825107c2 0x8ac1d5807f017a 0xc5414f80d701b6))) (q (q (w 0x2f400b401184e2 0x35c06d82e70756 0x1ee2008c0110536 0x1f1a00bc76f0292) (w 0x5243c64065883a 0x1943e2407f8fa6 0x103c4c780df00cb 0x1fc0a482f105da)) (q (w 0x1c40a080bf0022 0xc1c3e540cb8026 0xbc430587d10226 0x8b4197801b0f9a) (w 0x192075c303045e 0x1192032c98f01b2 0x1940108007022a 0xe9414f822b0462)))) (q (q (q (w 0xb9c17d82e101d6 0x9c40a480cb0596 0x2fc008807f002e 0x1e00980710282) (w 0x1e0a00bc32f017d 0x12341b1844f015e 0x111a010c01b0f0a 0x1dfc06f84910752)) (q (w 0x114305878b0042 0xbc4003876b002e 0x4c0a0801100fe 0x1e05f8071021e) (w 0xea43658447065d 0x52c3b580db01ae 0x4c3c6874505e2 0x1c05f8071021e))) (q (q (w 0x1d5420c81a28023 0x46c3b280dd0eb2 0x1c4003801102aa 0xe9c20e8758800f) (w 0x6343ab86e10376 0xa8c29680bd016a 0x1d9414b80c71322 0x1c413881550236)) (q (w 0xcba008c007017e 0xa8c1d480178376 0x44010c78d018e 0x1c4087801304e2) (w 0x82008c007017e 0x1c4087801304e2 0x2b02010c007017e 0x1f1c13385610e1a))))) (q (q (q (q (w 0x1f843e187cd0fa2 0xa41e5852d011a 0x1ad4044809100d2 0xfc02181bb0cd2) (w 0x6c0a083190756 0xbfc05a80bd0606 0xa402a404385ce 0x182c55881c3039e)) (q (w 0xbfc02183e70c8e 0x2644151837905ce 0x6c1788297018e 0x2fc0a0831904e2) (w 0x840a48011000e 0x126c035808a8053 0x974296815d094a 0x10e1f3880700f6))) (q (q (w 0xb9c0d480a312c9 0xa5c02ac3150a5a 0x152021c8070086 0xa3a02ac297100e) (w 0x83427c8a27066a 0x281446980510cd2 0xb9c0c6806904aa 0xa5c18183150a5a)) (q (w 0xb42f685610ade 0x144d5807b11ba 0x10c4768055001a 0x52401487d3100e) (w 0x2fc00380110042 0x160a0827100e2 0x1e3d9814f0f19 0x9c40c080170545)))) (q (q (q (w 0x4c002813901b6 0x1e0c25e878a8023 0x2bc55f81b10ae6 0x24dc17e82e114ce) (w 0x7cc17880dd142e 0x5e00d87850632 0x114141860b0a09 0xa8c1bc81c30976)) (q (w 0x1e143c382f104e2 0x106425d40218036 0xb63bf80450053 0x4d403380230279) (w 0x14b41f581370266 0xb4007812b020a 0x8406b86cb0426 0x5443a280170efe))) (q (q (w 0xc6413881f30ed2 0x440c081390282 0x1c400382f10036 0x70a007c013000a) (w 0x5e13882a306f2 0x1ec404980af0f51 0xcbc022860b06c6 0xbc43d2837f05c2)) (q (w 0x1ec2010c01b0f56 0x6c405387a9097a 0xbc17080af157e 0x37450b82fd002e) (w 0x53c3ca87ab0042 0x1c00d82f1001e 0x4e40c0801100e2 0x88a002c013000a))))))) (q (q (q (q (q (q (w 0x26644d440078c82 0x4617981be801f 0x5fa009c5d30675 0x174415f40178bda) (w 0xb613882c08043 0x7a2017c50901fd 0x52c25340438bb2 0x146279808e808b)) (q (w 0x19a202ac5290cd1 0x95c334406584a6 0x1a60d0866880cf 0x19a2035c2490cd1) (w 0x149c334407184c2 0x1fe292866880f7 0x19a2044c51f0cd1 0x16c334408b8496))) (q (q (w 0x16602c866880b7 0x19a202bc0570cd1 0x764334408d834a 0x2460dc8668811f) (w 0x19a2051c1bd0cd1 0x74c33440a783b6 0x2f60dd8668815f 0x19a205fc1e10cd1)) (q (w 0x79433440c783be 0x35e0e281c28197 0x99206dc1c5035d 0x71429540eb838a) (w 0x4062f6846c81ff 0x193a074c0e90079 0x244171410580aa 0xc444c882a5066e)))) (q (q (q (w 0x1542fe410d81ba 0x45602a85fa821f 0x215208dc0590329 0x47e00d8785009e) (w 0x19e033808b03f9 0x14c0478acb0755 0x125c1bb408b80b2 0x8e42ac87d2811f)) (q (w 0x129415280c70afe 0x3441d5412b817a 0xeaa098c3b701e2 0x2c41d5413380a6) (w 0x2c630d843f075e 0x296209ac0d502de 0x354152811d073e 0xe61558038823b))) (q (q (w 0x25a02dc05b01e1 0x136c1ce85470616 0x1c04387873b09b2 0x4de2ff85ed0ac2) (w 0x227409cc4331115 0x50e16f8240827b 0x15844bd890d0095 0x222c218889c8097)) (q (w 0x4f43c0804f118e 0x9dc033414990a2 0x522065c3990196 0x2f41cc414b8556) (w 0x2ec05988f50d9a 0x35447a414f84e2 0x52c15a814f01de 0x1ec2fd414b8292))))) (q (q (q (q (w 0x22fc2b08403117a 0x22720a7c97b0036 0x8e40638197049a 0x12dc1bd81b10b0e) (w 0x12e42b085ed1246 0x6c45f8027117a 0x21d20a9c14b118e 0x24041cc8215077e)) (q (w 0x177c1ad41558036 0x1b5401e41578a46 0xaec13680670b6e 0x121427b888a807b) (w 0x1cec47e868f04fa 0x4c01e855d0c62 0x22741ff83fd07f6 0x150401088c500aa))) (q (q (w 0x17b43fa886d0972 0x52c463801b117e 0xe8c2ea82d7054e 0x4e2ff81490e2e) (w 0x157413e854d0991 0xff41fd803d1256 0x18cc220846907fe 0x1cbc4868a751272)) (q (w 0x1fd443680130e52 0x17542ff84b90bda 0x44c4628055113a 0x6c45f8027117a) (w 0x231c0a482a705ae 0x143c0ff40138296 0x9b413f8a850dfa 0x1234244892b0f92)))) (q (q (q (w 0x11fc48088ad07de 0x21b448689390c66 0x17fc25c85ed0fea 0x17ec2df85bd0baa) (w 0x44c4628055113a 0x6c45f8027117a 0x860a482a705ae 0x8439480131335)) (q (w 0x52416b814b118e 0x16fc08a40138baa 0x1f241728a21118a 0x4c1818309063e) (w 0x22f400d88bf05ae 0x231c0a482a7004e 0x105422540138296 0x58c152875b0362))) (q (q (w 0xc243e480cd0df6 0x9c45e85ed0606 0xe2c462856109e2 0x17ec445801b117e) (w 0xa9c00988c90bba 0x860a588c70292 0x1d6c49386590895 0x22f437d81630282)) (q (w 0xe2c4628561004e 0x2324445801b117e 0x231c0a482a70026 0x22b201ec0210296) (w 0x53c1af81b114a2 0x6c45f827303ba 0x19e2fd888b09e2 0x3540a98a3f1049)))))) (q (q (q (q (q (w 0x6c45f856109e2 0x1c3437985fb1116 0xe2c462802100ce 0xa9c00988c90bba) (w 0x4560a588c70292 0x20a0a7c36307c5 0x122c44e823d040a 0x1b64191820b091e)) (q (w 0x1c140d881410e7e 0x3540a9811501e2 0xf43e4814f115a 0x12e42f688c110da) (w 0x15842788027117a 0x17ec445801b117e 0x19c38686f30d56 0x17741c588c50042))) (q (q (w 0x52415380131192 0x161a01ec14b118e 0xa04190848506fa 0x19c379870d007a) (w 0x13c42b0888b0042 0x17741c585fb118a 0x22f400985d91192 0x22fc0a482a7004e)) (q (w 0x4e0a588c70036 0x1f2406a814f1159 0x22fc0a48a8506f2 0xbf2010c2710036) (w 0xbfc12d80af01aa 0x3fc328802106ca 0xc643fa8217013a 0x12fc2bb801b0292)))) (q (q (q (w 0x2ec046828c8043 0x231c0098020807b 0x158c0c140218296 0xfd41ac8ac101d6) (w 0x104c38681ef0626 0xde402581ab0822 0x3541a2866f0756 0x227412d824f02ca)) (q (w 0x55c00881310c22 0x9c10b827107b6 0x1fd427e8021117a 0x15dc00985ed0632) (w 0x6c45f85610292 0x46445814b118e 0xd64523807d0305 0x104420983f5025e))) (q (q (w 0xbf405c832501ae 0x3bc078829706f2 0x227433888ad01aa 0x27402a85950b26) (w 0x4c00888c5042e 0x1fd40a588c70036 0x1e02008c1490632 0x460088013827a)) (q (w 0x1e02010c0a30235 0x1f9400940678272 0xa9c18040838022 0xeac012802300b2) (w 0x222c21888c702ca 0x20c44e80110292 0xa8411780d68023 0x9613c80d906d2))))) (q (q (q (q (w 0x4644e801100cd 0x4445686711139 0x20e1a983bc80cf 0xf3a057c0d10929) (w 0x1cc1d540d1810e 0x29e0298059014e 0x17542a6819d0989 0x175416e854d1496)) (q (w 0xd9c048802c822b 0x125c392411b85d6 0x2e00a800a8263 0x5602980590755) (w 0xce202cc08b01e1 0x37c17e408b80d2 0xbe404540df817a 0x41c3c7408b85e6))) (q (q (w 0x4f612386848273 0x31a0a5c1710465 0x1220a7c29d041e 0x1260ba833d00d6) (w 0xa5a0a9c0d504c5 0x743c1415781aa 0x743be415990a6 0x520aec2af0572)) (q (w 0x22405180cb06d2 0x35406e876a8113 0x56c00a86fa8197 0x1584054415b82ca) (w 0x30c11380968153 0x1b6422782cd0e1a 0xc24000804b02da 0x16402184b9090e)))) (q (q (q (w 0x22343e185ed0ac2 0x3540ad888f0bf6 0x1dec00d85dd004e 0x101c14c82a9112e) (w 0x621588950856 0x25fa021c29b0111 0xc5a000c0010716 0x6000897f0bba)) (q (w 0x444384390075 0x1e1427e877a8003 0xec215812080b3 0x23c2000c2a90002) (w 0x17da001c0010006 0x227c044c5df00f6 0xc6444380c50ca2 0x21944518199093e))) (q (q (w 0x4001845f114e 0x1df204bc0011342 0x8643e282a902b6 0x117c001800103f6) (w 0x16f42df81548187 0xaa43c780c58bf6 0xc04b80c300aa 0x2c2000c2a70002)) (q (w 0x97c45f400381aa 0x2c602080e6812f 0x5b4025865b0eb5 0x15842f6825901aa) (w 0x13cc4458165002a 0x1a841538027117a 0x293400d8097118a 0x9204bca170002)))))))) (q (q (q (q (q (q (q (w 0x1a82006c01b001a 0x20c44540258002 0x1d6c0628055118a 0x6c45f800302da) (w 0x941538027117a 0x2c40008097098e 0x104c50d8874804b 0x126400d80dd04c6)) (q (w 0xc24089408382c2 0x9c154876b0f06 0x7dc058c2d70cda 0x20e082801b0106) (w 0x3cc06980b70755 0x5c40b2801501e2 0x131c01282a70106 0x960008451012e))) (q (q (w 0x1a84041ca17098d 0x9c02887a8812f 0x4143d880b101ba 0xa9c04b846b0f56) (w 0x6c00080e70d42 0xc240fc4051804a 0x51c089824106c2 0x1ea42f680750972)) (q (w 0x11a43d587ad0f62 0x131c37a846b08ae 0xa9c0828027142e 0x38c0c480410022) (w 0x101c00d802500a2 0x9633580118002 0x231c028c1710005 0x25e00880250002)))) (q (q (q (w 0x2a058ca4704f5 0x1904164809f0262 0x154408882a08017 0x23c00380b101aa) (w 0xc6400586410932 0x2e0bc805a800f 0x65c00a8269018d 0xd0c14282a506d2)) (q (w 0x2374486869d0146 0x11434b86ab0d5a 0x35400c800b0eca 0xb5418c88a90bb6) (w 0xc240a2847f11da 0x22a2022c4990fa6 0x13c40ee405b8156 0xac13486ab01d2))) (q (q (w 0x3bc48f88dd124e 0x28c21f87650606 0x2c15080150362 0x172400c82630cde) (w 0xb5418c890101fa 0xae14d841311da 0x12c43b283c50add 0x354015814102a2)) (q (w 0x1144003805b008a 0x231c01280970f66 0x22a2000c0010022 0x1ecc00088f108d6) (w 0x1e02000c011012e 0x10043be40118da6 0x217a012c001109a 0x43a015c85108be))))) (q (q (q (q (w 0x117c00840458c92 0x940158045061a 0x2132008c001149a 0x10e442840258056) (w 0x26243ba802b9096 0x4012405b8002 0x23bc22f88a6804b 0x26c422f87c4811f)) (q (w 0x117c4504097890e 0x25bc3be409f91be 0x30c21788aa8187 0x12dc169813a81a7) (w 0x218c2798541030e 0x1c0c2a48027113e 0xbd439d873d0c5a 0x17b406985ff08be))) (q (q (w 0x23c00d809f0ac2 0x40a047c4070532 0x57c086813f00ca 0x23c23f809701ba) (w 0x30c156829b0432 0x4402d80250292 0x278c46340118002 0x5aa008c0110f1a)) (q (w 0x6c20684af0772 0x50c3d140258b7a 0x16e0cc88a7113e 0x11ac3b484330f41) (w 0x194091405b80b6 0x124047c29b072a 0x9423f805b02ea 0x26242fc808905c2)))) (q (q (q (w 0x1144008890b0c96 0x127c04140258536 0x4012875c80b7 0x242c09680110032) (w 0x1743e940118022 0x118409a87b2804b 0x231c000885d0022 0x32400a40839152)) (q (w 0x25e00880f301da 0x114c050805301e1 0x22a423587b3016e 0x41c478817b012e) (w 0x442e80110106 0x27e14d8208812f 0x20e0418019012d 0x13c00087b710a1))) (q (q (w 0x12a04bc0110106 0x139c00140a181aa 0x2134170846b0f36 0x20c04b804f142e) (w 0x912000c0010022 0xa6c0fe40038932 0x20e14d83668023 0xb6204bc29b06c9)) (q (w 0xa6c29640b78536 0x32614d820e8187 0xc92016c29b0059 0xa6c16840d38536) (w 0x12614d804881bb 0x46a073c29b029d 0x101446340e98536 0x12c38640ed912e)))))) (q (q (q (q (q (w 0x1c3409e40fd8b0e 0x12e2f685610096 0x24341ce83030239 0x23742ff86170e52) (w 0x41c47885d50002 0x17445441039216 0x23b4081809f0fa6 0x41c47882df112e)) (q (w 0x3f202ec90b10ba 0x49c46e85610bda 0x1d941ec805d048e 0x225c48580d50016) (w 0x3f63d980ed11da 0xdbc077809b018d 0xa8c528801504d2 0x27c0058369054a))) (q (q (w 0x3f404dc0d50146 0x3b402e83191216 0x17607680190f66 0x3b445480030049) (w 0x8ea012c89710ba 0x14fc25c84f712fa 0x2c448d862511a6 0x17241af81b10542)) (q (w 0x54c0b385c30b7a 0x125c53f8a9f158a 0x22a42f680070d1a 0xc6444b805d0c82) (w 0x3b406a88dd004a 0x3e408040079216 0x304040409f8612 0x27c3e9849902ce)))) (q (q (q (w 0x46407a806100c6 0x1ca433c890d022e 0x21fc000899b0e6a 0x1d940a8890b05aa) (w 0x1ecc45480ab0baa 0x94005800711e2 0x242c07680d511ba 0xa9c02e890b0086)) (q (w 0x121c1954007804a 0x144076400b829a 0x232a003c0071216 0x1f0a012c4fd0a12) (w 0x285c3b040518382 0x3c50b87811312 0x42c515405d800e 0x18e2a0886b00c3))) (q (q (w 0x21ac2b085ed00c1 0x214c42a80618a82 0x10cc4504081804a 0x5d404780488157) (w 0x18c219889e8093 0x9405585610bda 0x131c2ea801b004e 0x184013878280c7)) (q (w 0x4031878500b2 0x17426385d50036 0x229a02cc007001e 0x16402ec78b0866) (w 0x4dc00187c280b3 0x21ac42581150c5a 0x275c10084f30972 0x22642ff8027111a))))) (q (q (q (q (w 0x101c44385db142e 0x225400d888f1122 0x1c00080591116 0x1a8c1568003801e) (w 0x102001c003001e 0x1c00180418856 0x14e4079405980ce 0x13d417b8047014a)) (q (w 0x1c3c2d985a50b62 0xd4c01785410c3a 0x9445088cb0bfe 0x284394402f85ae) (w 0xb5c017899b0bda 0x962ea80250102 0x2943d8809f022d 0x3bc0a081710fa2))) (q (q (w 0x152c06a82590132 0x1cbc33c890d14ea 0x185c08a87350e52 0x17fc16b84f70972) (w 0x9446d885b11a2 0x38c0c4804f0036 0x17540b28015004e 0x16450b849f098e)) (q (w 0x9600180070002 0x1d540b1816d00a1 0x222c06a82590096 0x101c1008899142e) (w 0x212c4488165002a 0x223427985d9009e 0x6c4478895004e 0xc0038001004a)))) (q (q (q (w 0x13c215884c8003 0x6402784cd054e 0x9600380030002 0x4012804f061d) (w 0x1dd2000c0070006 0x4022884b0872 0x193c4284003800e 0x402a8003008a)) (q (w 0xab44d34003800e 0x42bb840b0006 0xab43514025800e 0xc02f8003004a) (w 0x3c32787808007 0x1c15380550552 0x312001c0030002 0x13c3db402580aa))) (q (q (w 0x1f5a017c025054e 0x9401782a7009e 0x600380010006 0x26da001c4191151) (w 0x41c42e40078002 0xdb4444402591e2 0x19c000802f900a 0x19c3388676808b)) (q (w 0x11e000804500da 0x12e3c1804f10a5 0x226a01ac0350ef9 0x4028c8890866) (w 0x420e81a280b3 0x1dfa02cc059000e 0x13c3c5405f80da 0x424025406390b6))))))) (q (q (q (q (q (q (w 0x4e43bd84bb00de 0x12e08f804f0c96 0x18c02580291095 0x1c000805900be) (w 0x1a025c2a9008e 0x1d4000805f0052 0xa60258047000e 0x12e44a8419114d)) (q (w 0x1e8c027841d0ed1 0x18e00380010f4a 0x16e023805b000d 0x1eac01380930f51) (w 0x43d283630036 0x18c3cd801b0f56 0x1ec402d87a1000e 0xa602380190052))) (q (q (w 0xba023c0331175 0x4456800101c6 0x18e2118066805f 0x224446402f805e) (w 0xc6430882410ca2 0x120c033406f85ae 0x206017800100be 0x23e3bd804f1095)) (q (w 0x1bc4474093883e 0x1c00d8093083e 0xbc033805b00be 0x1fe202dc0810002) (w 0x19c02f8045009e 0xa9c0038001005e 0x19c02f83c100b6 0x64017c001005e)))) (q (q (q (w 0x13e055888e808b 0x221a02dc417116d 0x444d8035084e 0x192c024406f800e) (w 0x1c000884f0093 0x1bc20c802f0052 0x1bc024884a80df 0x1140178029000e)) (q (w 0xa400080368053 0xec1548028806f 0xa420c80748053 0xa6003802f006e) (w 0x19a017c6470111 0x24c03340378032 0x402f8029020a 0x1a022c00700b2))) (q (q (w 0x402c805f0126 0x19a022c045006e 0xa400381050442 0xa9c000805900be) (w 0x2a141984001808a 0x1e00d8167019a 0x2014c2b10001 0xe3c00040458556)) (q (w 0x36413c83408093 0x2224127888680b3 0x124014877a80bf 0xa401c80008053) (w 0x12602180288073 0x5ec1d7802104b1 0x124022885b0043 0x2282024c0390052))))) (q (q (q (q (w 0x124037c88f0862 0x10c46240498002 0xa401c8049117e 0x8404d80288087) (w 0xe402185770052 0x86033800100de 0x23cc01089870001 0x2010c00109aa)) (q (w 0x23cc00040398252 0x8429880148087 0x5601c802901aa 0x8600080450ae1) (w 0x962021c04300cd 0xe4014817b002a 0x415780430042 0x1dfa004c0090003))) (q (q (w 0x3242524015847e 0x8605e80bf00ee 0x43bf801d109d 0xe6000828e8053) (w 0xa32021c0010525 0x405940458002 0x1be00080ba8093 0xbc203ac001033d)) (q (w 0x417940778002 0x22600083048103 0xbba049c00104e1 0x417d40998002) (w 0x27e00083348137 0xa5a050c0010671 0x44e340a58002 0x2c600083468157)))) (q (q (q (w 0xbb2059c0010601 0x404140bb8002 0x25e00080968107 0xe42060c00106f1) (w 0x41d240cd8002 0x3b6000821281c7 0xec2077c0010319 0x41d940f38002)) (q (w 0x276000809c81eb 0xf6a07cc00107a5 0x405b40fd8002 0x40600083de816f) (w 0x1112081c0010325 0x41a541098002 0x436000836a8217 0xba2016c0010059))) (q (q (w 0x417e410f8002 0x34e00080d28223 0xa5208ac001042d 0x405a41178002) (w 0x46600083c8816b 0x2e208dc001072d 0x40b440b98002 0x48600081c6823b)) (q (w 0xca206ec00101b9 0x404341238002 0x76000801c810f 0x12046c0010119) (w 0x403440058002 0x38600080e080d3 0x29a039c00100e5 0x421b40a78002)))))) (q (q (q (q (q (w 0x34600080d0824f 0x52a01ec0010079 0x404541318002 0x37e00080de8117) (w 0x562074c00101d1 0x40ab41358002 0x1dec08788968003 0x4de26388f0821f)) (q (w 0x11641f880fb0885 0x22a207dc6050916 0x22e209cc84d0216 0x1fc01040f781ee) (w 0x229c3be81190277 0x4660688127010e 0xeaa09fc42d00cd 0x21c04480fd00e6))) (q (q (w 0x50606f86dd00e7 0x1cc3c5807f022a 0x106c00a414381be 0x23b409d8072828b) (w 0x9c09380870f1a 0x46608c8143028a 0x46415b80271151 0x50e15b81188277)) (q (w 0x4642198027112d 0x19a08cc1430276 0x2d41d5413b885e 0x2d6068809301ea) (w 0x1c40418091017d 0x229c426807f00e3 0x2fe08c8127010e 0x3d6013843510b9)))) (q (q (q (w 0x37c07480730eea 0x50e05f8119024e 0x1c4427841710a1 0x464093808700fe) (w 0x23120a3c143017e 0x50c05f814700b6 0xbc03882c280b7 0x464093808700fe)) (q (w 0x216a017c05b0286 0x49c08c802f01d2 0x37c03983cc805f 0x1c601180e680b7) (w 0x244060829f10de 0x24c02d88f1012e 0x16e0688127010e 0x1fe15083090c6d))) (q (q (w 0x37c03983dd0ef9 0xc0c03f40bf804e 0x1ca4486839d00ff 0x1ecc23580931336) (w 0x174c0a082b711ba 0x2d401380bf00b6 0x49c165800901be 0x258c454405b805e)) (q (w 0x2d6013805b1136 0x2d402d82b70289 0x4ac06480c6817f 0x3f40398053017a) (w 0xbc09382cb010e 0x22e400488dd000a 0x2d2017c05b017e 0x1e3402d88b9083a))))) (q (q (q (q (w 0x9e01380bf005e 0x30414f80710921 0x2132017c0930122 0x3a4039877501ea) (w 0x14e013812701be 0x244063842901b9 0x21c426808300d6 0x16e01380d1024e)) (q (w 0x4a400e88851171 0x16c02980270586 0x1cc20e877480d7 0x1ec0748021109e) (w 0x9c029805b00d6 0xad4010c087024e 0x8415a88a8804f 0x14c15984ba80a7))) (q (q (w 0x124408640538042 0x16e0498089019a 0x9c463897f00a5 0x1f2013c0210032) (w 0xe0c1c680eb0776 0x291c209803f0306 0xeac198811102fa 0x40400080e101a6)) (q (w 0x148c44a406b815e 0x1c603381150856 0x9a039c6510139 0x30a038c05300e2) (w 0x1ee3b589e101de 0x1c403ec0190041 0x3c07e806a80e3 0x240498067022a)))) (q (q (q (w 0xc6402d8021001a 0x49401380710aee 0x15dc18c8072801b 0x36006802700e2) (w 0x1f243e680a90f85 0x3c43fd847f025e 0xc0c06b807b007e 0x32c05281110182)) (q (w 0x11e418c805b0486 0x2401080710aee 0x6401082b3001a 0xacc00a40098042) (w 0x82004c0090042 0x240298417006e 0x213400e877c8013 0x10b4428400d8012))) (q (q (w 0x34004801d10ba 0x1e342168780804f 0x3603e800d004e 0x84426815d1151) (w 0x4ec00640278012 0x1eda006c07d004e 0x2401087d70012 0xd44cc889c804f)) (q (w 0x1e02004c00d0012 0x4ec013801d001e 0x2601080190012 0x3644e88f31151) (w 0x11416380690021 0xf41d5804901e6 0x43406984128023 0x2c41d540218102))))))))) (q (q (q (q (q (q (w 0x4fc00640278212 0xde049807e806b 0x3401a897f118d 0x19403480c6801b) (w 0xeac0468044806b 0x1641d5403d823a 0xfe06f8069011a 0x2cc081808d08b9)) (q (w 0x12603b80df023a 0x34029c0550229 0xc9a02ac00d00e6 0x407080110186) (w 0xcc3bd80df0116 0x34196800d00aa 0x3a019c0671332 0x4c019800f803a))) (q (q (w 0x226a009c033003a 0x291c06d403382e6 0x156037812f0142 0x2e402cc0d50205) (w 0x23ec0ea80d680b7 0x38448681110606 0x185c39480d50002 0x17fc22f805b010a)) (q (w 0x175c3bd8a4d1132 0x225444382b30bda 0x6c425888d111e 0x24006801300ee) (w 0x16e03b805a80cb 0x40c06089e101ad 0x269a034c0cb0222 0x10cc426406b8566)))) (q (q (q (w 0x194020806b0eea 0x19c007800d0026 0x4f4333804c801f 0x26e40e8819b049a) (w 0x25434486f30e1a 0x1a7c0d8854303ba 0x38c0cb81110606 0x9c01c84910062)) (q (w 0x175c1a4809b0162 0x1584049877d02e6 0x1e1412184b909f2 0xa6402d87750f06) (w 0x3403b801b0312 0x9e004800f0026 0x9c015c2b30055 0x15dc0c840278026))) (q (q (w 0x34009800f0063 0x3ec1d040398012 0x72416781b311fa 0x156c04a873b075a) (w 0xc24535844f0016 0x12e412184ff090e 0x1df403484610bae 0x1dd43c18769000a)) (q (w 0x9c03b801b0072 0x34009800f0312 0x154198400b8012 0x1643288021012e) (w 0x24c06a800101c2 0x2c3c280c5013a 0x3400980770036 0xac004800f0aee))))) (q (q (q (q (w 0x2641a4400b8026 0x48c3be80bb02e6 0x62409a811f07d2 0x2414c801d0632) (w 0x9e07f89fc8043 0x2c010813b113d 0xae004800f001a 0x9e004801b004d)) (q (w 0x22ac3e28487002d 0x84015811b0276 0x3c2bb800b004e 0x228200bc00d0026) (w 0x2c01080170276 0x2e007800d0036 0x4c1a880090061 0x5e006800b001e))) (q (q (w 0x65c18183750dd5 0xb2c05d80a10246 0x17442a081f11092 0x5c4288027098e) (w 0x22f445f85ed0ac2 0x6c00785770016 0x24009800d00ee 0x213c21c840a8017)) (q (w 0x17cc036877f0566 0x2c00988ad001a 0x22bc45988ad0066 0x2c434804701ee) (w 0x2e004800d0be6 0x3e00584210ac9 0x2c00780530781 0x2c1598220801f)))) (q (q (q (w 0x2c3fc800d001e 0x74210878c801f 0x4e005800f00c6 0x3c009841f0815) (w 0x107c02f400f8016 0x32009c00b080e 0x4c3088651013a 0x1e22006c00f0aee)) (q (w 0x3400e800b00c6 0x10f4446400b80ce 0x10fc099400d8012 0x59c06780f901e2) (w 0x4840728412801f 0x216c096885c8027 0x28c3c94017803a 0xfdc06c8369016e))) (q (q (w 0x37c04580ed0756 0x8600480810126 0x407083270021 0xc6436e801181be) (w 0x1e32013c00b0032 0x740084017802e 0x9c00b83cd0023 0x213200bc00b0032)) (q (w 0x7d2013c2b7086a 0x28f40058027087a 0x3c1e64017802e 0x3c485800b0032) (w 0xf440058019002e 0x5e0058019020a 0x64007c00f0021 0x17400b88b70016)))))) (q (q (q (q (q (w 0x1e6a00bc017112a 0x5a013c769003a 0xc087402b930e 0xe00580170056) (w 0x5c00182b71461 0xe0058019020a 0xae42e801d0f19 0xaa018c425002d)) (q (w 0x101c161801d04de 0x2c01881f48067 0x101c16180331462 0x640828003002e) (w 0xe00b804b0016 0x291c25580db0025 0xcc403780d30022 0x40708059000e))) (q (q (w 0x24c03b801b01aa 0x240058115013a 0x6400786dc8003 0x2003c0150016) (w 0xc8408940018632 0x2aa007c0030702 0x3c18183090196 0xb8400087830f0a)) (q (w 0x540038a170036 0x10a000c0090016 0x304437808d005e 0x285c0498021012e) (w 0x2c24f81370032 0x22e2003c2b7013e 0x415b8007008e 0xb6c01e87b2800f)))) (q (q (q (w 0x15c06340118596 0xc8c49382390eca 0x4442487350516 0x4441b4886f011a) (w 0x37c00788dd0146 0xc01b88d3000a 0x2415b800b0032 0x4618f82e4800b)) (q (w 0x2444f84331119 0xc6c1c080788027 0x5630880030642 0x460018011001d) (w 0x1240098015009e 0x2c00c80050036 0x3c18d8010800b 0x1c00288af01ee))) (q (q (w 0x60048001056e 0x16307868100e9 0x1e00185610315 0x4c4013846b0271) (w 0x1dd404780a700c2 0x13cc03b810b0bf6 0x4d4015811f0ba2 0x2400080030016)) (q (w 0x42c51d8138801f 0x2c000800f14a6 0x1600f8004801f 0x1242008c0010ae1) (w 0xb408880350046 0x7408383c28027 0x9200ac00b0022 0x127c00a8137142e))))) (q (q (q (w 0x4d200ac00b0002 0x12006c009001a 0x7b454b8547015a 0x80c47e870d0e7e) (w 0x1124380897b0e0a 0x17fc2b08211000e 0xc2a085cf0bd2 0x1e1421a88a0800b)) (q (w 0x6c4051800d000a 0x45c14c80450026 0x4400e803f01d2 0x2c00c80010aee) (w 0x3c0048003002a 0xe0058019002a 0x400180510051 0x2a001c9870003))) (w 0xec20c8003021e 0x872001c0030002 0x18001084e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  intro h28 h44 h63 h64 h91 h100 h106 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4009,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u44 Z2132 44),(R u57 Z3111 57)⟩,⟨⟨(R Z349 u69 69),Z4098,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1299 28),(R u63 Z2385 63),Z3488⟩,⟨Z645,Z1551,Z2655,Z3786⟩,⟨Z826,(R u37 (R Z1888 u5 5) 37),Z2875,Z3931⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u44 Z2229 44),Z3193⟩,⟨⟨(R u65 Z447 65),(R Z4117 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u44 Z2436 44),Z3568⟩,⟨Z719,(R u28 Z1617 28),Z2682,Z3854⟩,⟨Z920,(R u37 Z1911 37),(R u57 Z2916 57),(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u37 Z2278 37),Z3304⟩,⟨⟨(R Z510 u106 106),Z4135,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1475 85),Z2551,Z3645⟩,⟨Z777,Z1659,Z2764,Z3885⟩,⟨(R u91 Z982 91),(R u101 Z1996 101),(R u121 Z2939 121),Z3968⟩⟩,⟨⟨⟨Z261,(R Z4079 u100 100),Z261,Z261⟩,Z1226,Z2342,Z3337⟩,⟨⟨Z560,Z4154,Z560,Z560⟩,Z1527,Z2619,Z3735⟩,⟨Z807,Z1771,(R u63 Z2811 63),Z3913⟩,⟨(R Z1037 u92 92),Z2046,(R u121 Z2976 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u44 Z2175 44),(R u121 Z3137 121)⟩,⟨⟨Z400,(R Z4104 u100 100),Z400,Z400⟩,Z1320,(R u63 Z2394 63),Z3508⟩,⟨(R Z665 u69 69),(R u63 Z1563 63),Z2659,Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R Z2885 u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u44 Z2233 44),Z3208⟩,⟨⟨Z476,(R Z4121 u106 106),Z476,Z476⟩,(R u28 Z1406 28),Z2469,Z3613⟩,⟨Z748,Z1640,Z2691,Z3873⟩,⟨Z926,(R u101 Z1941 101),(R u57 Z2922 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R u101 Z2311 101),Z3308⟩,⟨⟨Z542,Z4139,Z542,Z542⟩,(R u85 Z1488 85),Z2566,Z3665⟩,⟨Z783,(R u101 (R u65 Z1692 65) 101),Z2768,Z3897⟩,⟨(R u28 Z991 28),Z2009,(R u121 Z2944 121),Z3972⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,Z1232,Z2346,Z3392⟩,⟨⟨Z602,Z4158,Z602,Z602⟩,Z1533,(R Z2641 u123 123),Z3756⟩,⟨Z812,Z1785,(R u63 Z2823 63),Z3918⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2058 u100 100),(R u63 (R u57 Z3000 57) 63),(R Z3994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R (R Z2220 u108 108) u123 123),Z3158⟩,⟨⟨Z404,(R Z4108 u100 100),Z404,Z404⟩,(R Z1337 u92 92),Z2404,Z3521⟩,⟨Z676,(R u91 Z1585 91),Z2664,Z3828⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),Z2901,Z3940⟩⟩,⟨⟨⟨Z88,(R Z4038 u100 100),Z88,Z88⟩,(R u85 Z1167 85),(R u44 Z2237 44),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z486,Z4126,Z486,Z486⟩,(R u28 Z1410 28),(R Z2483 u108 108),Z3617⟩,⟨Z761,Z1647,(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨Z936,(R u37 Z1969 37),(R u57 Z2926 57),Z3957⟩⟩,⟨⟨⟨Z173,Z4070,Z173,Z173⟩,Z1218,Z2329,(R Z3314 u127 127)⟩,⟨⟨(R u91 Z546 91),Z4144,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1504,Z2591,Z3689⟩,⟨Z791,Z1724,Z2793,Z3903⟩,⟨Z1012,Z2023,(R u57 Z2951 57),Z3977⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4087,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u91 Z1265 91) 121),Z2358,Z3445⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4165,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1540,Z2647,Z3763⟩,⟨Z816,(R Z1813 u100 100),(R Z2854 u127 127),Z3922⟩,⟨(R u85 Z1064 85),(R u57 Z2070 57),(R u57 Z3013 57),Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u85 Z1111 85),(R u44 Z2225 44),(R Z3182 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4112 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1378 91),Z2415,Z3528⟩,⟨Z697,Z1606,Z2675,Z3833⟩,⟨Z898,(R u37 Z1906 37),Z2909,Z3944⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u44 Z2241 44),(R u63 Z3237 63)⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,(R u28 Z1414 28),(R u57 Z2490 57),Z3632⟩,⟨Z772,(R Z1654 u92 92),(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R u121 Z2931 121),Z3962⟩⟩,⟨⟨⟨Z181,Z4074,Z181,Z181⟩,Z1222,Z2336,Z3325⟩,⟨⟨(R u91 Z554 91),Z4149,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1515,Z2615,Z3713⟩,⟨Z797,Z1734,Z2802,Z3908⟩,⟨Z1025,Z2030,(R u57 Z2955 57),Z3982⟩⟩,⟨⟨⟨Z309,Z4093,Z309,Z309⟩,(R u121 (R u91 Z1277 91) 121),Z2371,Z3458⟩,⟨Z621,Z1544,Z2651,Z3780⟩,⟨Z821,(R u44 Z1820 44),Z2862,Z3927⟩,⟨(R u85 Z1069 85),(R Z2112 u106 106),(R (R (R Z3101 u92 92) u108 108) u123 123),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z2135,(R u57 Z3112 57)⟩,⟨⟨(R Z352 u69 69),Z4099,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1302 28),(R u63 Z2388 63),Z3500⟩,⟨Z647,Z1553,Z2656,Z3787⟩,⟨Z827,(R u101 Z1889 101),(R Z2880 u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R u44 Z2230 44),Z3205⟩,⟨⟨Z455,(R Z4118 u106 106),Z455,Z455⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2437,Z3569⟩,⟨Z723,(R Z1630 u64 64),Z2684,Z3861⟩,⟨Z921,(R u37 Z1913 37),(R u57 Z2919 57),(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,Z2299,Z3305⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R u85 Z1481 85),Z2562,Z3649⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),Z2765,Z3886⟩,⟨Z985,(R u101 Z1997 101),(R u121 Z2940 121),(R Z3969 u100 100)⟩⟩,⟨⟨⟨Z262,(R Z4080 u100 100),Z262,Z262⟩,Z1229,Z2343,Z3339⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1529,Z2627,Z3737⟩,⟨Z808,Z1773,Z2812,Z3914⟩,⟨(R Z1039 u92 92),Z2051,(R u121 Z2977 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,Z2196,(R u121 Z3138 121)⟩,⟨⟨Z401,(R Z4105 u100 100),Z401,Z401⟩,Z1333,(R u63 Z2398 63),Z3509⟩,⟨(R Z669 u69 69),(R u63 Z1569 63),Z2660,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z2888,Z3936⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R u44 Z2234 44),Z3209⟩,⟨⟨Z478,(R Z4122 u106 106),Z478,Z478⟩,(R u28 Z1407 28),Z2471,Z3614⟩,⟨Z749,Z1641,(R Z2696 u100 100),Z3874⟩,⟨Z927,Z1958,(R u57 Z2923 57),Z3954⟩⟩,⟨⟨⟨Z160,(R Z4067 u100 100),Z160,Z160⟩,Z1215,(R u101 Z2313 101),Z3309⟩,⟨⟨Z543,Z4141,Z543,Z543⟩,Z1500,Z2567,Z3666⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),Z2770,Z3899⟩,⟨(R u28 Z994 28),Z2011,(R (R u121 Z2945 121) u123 123),Z3973⟩⟩,⟨⟨⟨Z288,Z4084,Z288,Z288⟩,Z1235,Z2348,Z3412⟩,⟨⟨(R Z612 u92 92),Z4159,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1537,(R Z2642 u123 123),Z3758⟩,⟨Z813,Z1787,(R u63 Z2824 63),Z3919⟩,⟨(R u85 Z1060 85),(R Z2059 u100 100),(R u57 Z3001 57),(R Z3995 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R (R Z2221 u108 108) u123 123),(R Z3179 u64 64)⟩,⟨⟨Z405,(R Z4109 u100 100),Z405,Z405⟩,(R Z1338 u92 92),Z2409,Z3522⟩,⟨Z678,(R u91 Z1591 91),Z2665,Z3829⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1901 101),Z2902,Z3941⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4039 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1168 85),(R u44 Z2238 44),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z488,Z4127,Z488,Z488⟩,(R u28 Z1411 28),(R Z2484 u108 108),Z3618⟩,⟨Z762,Z1648,(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨Z943,(R u37 Z1970 37),(R u57 Z2927 57),Z3958⟩⟩,⟨⟨⟨Z175,Z4071,Z175,Z175⟩,Z1219,Z2330,Z3319⟩,⟨⟨Z547,Z4145,Z547,Z547⟩,Z1507,Z2592,Z3708⟩,⟨Z793,Z1726,Z2794,Z3905⟩,⟨Z1019,Z2025,(R u57 Z2952 57),Z3978⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1268 121),Z2359,Z3446⟩,⟨(R (R Z617 u92 92) u108 108),Z1541,Z2648,Z3775⟩,⟨Z818,(R Z1814 u100 100),(R Z2856 u127 127),Z3923⟩,⟨(R u85 Z1065 85),(R u57 Z2080 57),Z3052,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4025,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1128,(R u44 Z2226 44),Z3183⟩,⟨⟨(R u65 Z440 65),(R Z4114 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u91 Z1381 91),Z2417,Z3563⟩,⟨Z700,(R u28 Z1607 28),Z2677,Z3835⟩,⟨Z899,(R u37 Z1907 37),Z2910,Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R u44 Z2242 44),Z3301⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,Z1447,(R u121 Z2516 121),Z3641⟩,⟨Z773,(R Z1655 u92 92),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨(R u91 Z970 91),(R u101 Z1986 101),(R u121 Z2932 121),Z3963⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z1223,Z2339,Z3327⟩,⟨⟨(R u91 Z555 91),Z4150,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1516,Z2616,Z3716⟩,⟨Z804,Z1757,Z2803,Z3909⟩,⟨Z1031,Z2031,(R u57 Z2956 57),Z3983⟩⟩,⟨⟨⟨Z331,Z4094,Z331,Z331⟩,Z1288,(R Z2377 u106 106),Z3460⟩,⟨Z622,Z1545,Z2652,Z3782⟩,⟨Z822,(R u44 Z1823 44),Z2863,(R Z3928 u100 100)⟩,⟨(R u85 Z1073 85),(R u44 Z2118 44),(R (R (R Z3102 u92 92) u108 108) u123 123),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2142,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z378,Z4100,Z378,Z378⟩,Z1313,(R u63 Z2390 63),Z3501⟩,⟨Z648,(R u63 Z1557 63),Z2657,Z3789⟩,⟨Z830,(R u101 Z1890 101),(R Z2881 u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),(R u44 Z2231 44),Z3206⟩,⟨⟨Z459,(R Z4119 u106 106),Z459,Z459⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2459 u64 64),Z3570⟩,⟨Z724,Z1634,Z2686,Z3866⟩,⟨Z923,(R u101 Z1935 101),(R u57 Z2920 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,(R u101 Z2304 101),Z3306⟩,⟨⟨(R Z536 u27 27),Z4137,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u85 Z1482 85),Z2563,Z3661⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),Z2766,Z3895⟩,⟨Z989,(R u101 Z1998 101),(R u121 Z2941 121),(R Z3970 u106 106)⟩⟩,⟨⟨⟨Z284,(R Z4081 u106 106),Z284,Z284⟩,Z1230,Z2344,Z3341⟩,⟨⟨Z592,Z4156,Z592,Z592⟩,Z1530,Z2630,Z3742⟩,⟨Z809,Z1775,(R u63 Z2814 63),Z3915⟩,⟨(R Z1040 u92 92),Z2052,(R u121 Z2979 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R (R Z2217 u108 108) u123 123),(R u121 Z3150 121)⟩,⟨⟨Z402,(R Z4106 u100 100),Z402,Z402⟩,(R Z1335 u92 92),(R u63 Z2401 63),Z3517⟩,⟨(R Z670 u69 69),(R u91 Z1580 91),Z2662,Z3826⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),Z2894,Z3937⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R u44 Z2235 44),Z3210⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,(R u28 Z1408 28),Z2476,Z3615⟩,⟨Z751,Z1642,Z2700,Z3875⟩,⟨Z929,(R u37 Z1959 37),(R u57 Z2924 57),Z3955⟩⟩,⟨⟨⟨Z163,(R Z4068 u106 106),Z163,Z163⟩,Z1216,(R u101 Z2317 101),Z3310⟩,⟨⟨(R u91 Z544 91),Z4142,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1501,Z2588,Z3668⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),Z2771,Z3900⟩,⟨(R u28 Z1000 28),Z2017,Z2946,Z3974⟩⟩,⟨⟨⟨Z289,Z4085,Z289,Z289⟩,(R u57 Z1242 57),Z2349,Z3424⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4162,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1538,(R Z2644 u123 123),Z3759⟩,⟨Z814,Z1808,Z2838,Z3920⟩,⟨(R u85 Z1061 85),(R Z2060 u100 100),(R u63 (R u57 Z3010 57) 63),(R Z3996 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R Z2222 u123 123),(R Z3180 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4110 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1339,Z2412,Z3524⟩,⟨Z680,(R u91 Z1596 91),Z2666,Z3830⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),Z2903,Z3942⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1169 85),(R u44 Z2239 44),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,(R u28 Z1412 28),(R Z2486 u108 108),Z3619⟩,⟨Z767,Z1652,(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨Z946,(R u37 Z1971 37),(R u57 Z2928 57),Z3959⟩⟩,⟨⟨⟨Z178,Z4072,Z178,Z178⟩,Z1220,Z2332,Z3321⟩,⟨⟨(R u91 Z548 91),Z4146,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1512,Z2594,Z3710⟩,⟨Z794,Z1729,Z2796,(R Z3906 u100 100)⟩,⟨Z1021,Z2028,(R u57 Z2953 57),Z3979⟩⟩,⟨⟨⟨Z305,Z4089,Z305,Z305⟩,(R u121 Z1271 121),Z2369,Z3449⟩,⟨Z618,Z1542,Z2649,Z3776⟩,⟨Z819,(R Z1815 u100 100),(R Z2858 u127 127),Z3925⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),(R (R Z3099 u108 108) u123 123),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u44 Z2227 44),(R Z3184 u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4115 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1384 91),(R Z2432 u127 127),Z3564⟩,⟨Z708,Z1608,Z2678,Z3840⟩,⟨Z901,(R u37 Z1908 37),Z2911,Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1191,(R u44 Z2243 44),Z3302⟩,⟨⟨Z502,Z4133,Z502,Z502⟩,(R u21 Z1449 21),Z2537,Z3642⟩,⟨Z774,(R Z1657 u92 92),(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨(R u91 Z971 91),(R u101 Z1987 101),(R u121 Z2933 121),Z3964⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4076,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1224,Z2340,Z3328⟩,⟨⟨(R u91 Z557 91),Z4151,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1518,Z2617,Z3719⟩,⟨Z805,(R (R Z1760 u100 100) u106 106),Z2804,Z3910⟩,⟨Z1034,Z2033,(R u121 Z2973 121),Z3984⟩⟩,⟨⟨⟨Z333,Z4095,Z333,Z333⟩,(R u28 Z1290 28),(R Z2380 u106 106),Z3463⟩,⟨Z630,Z1547,Z2653,Z3783⟩,⟨Z823,(R u44 Z1829 44),Z2866,(R Z3929 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 Z2128 44),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z2170,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z379,(R (R Z4103 u100 100) u106 106),Z379,Z379⟩,Z1319,(R u63 Z2392 63),Z3505⟩,⟨Z654,(R u63 Z1562 63),Z2658,Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R Z2884 u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u44 Z2232 44),Z3207⟩,⟨⟨Z465,(R Z4120 u106 106),Z465,Z465⟩,(R u28 Z1405 28),Z2465,Z3591⟩,⟨Z747,Z1636,Z2688,Z3868⟩,⟨Z924,(R u101 Z1937 101),(R u57 Z2921 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4065,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,(R u101 Z2307 101),Z3307⟩,⟨⟨(R u91 Z541 91),Z4138,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1487 85),Z2565,Z3663⟩,⟨Z781,(R u37 (R u1 Z1678 1) 37),Z2767,Z3896⟩,⟨Z990,(R u101 Z2000 101),(R u121 Z2943 121),Z3971⟩⟩,⟨⟨⟨Z285,(R Z4082 u106 106),Z285,Z285⟩,Z1231,Z2345,Z3353⟩,⟨⟨Z593,Z4157,Z593,Z593⟩,Z1532,Z2636,Z3752⟩,⟨Z810,Z1782,(R u63 Z2815 63),Z3916⟩,⟨(R Z1041 u92 92),Z2057,(R u121 Z2981 121),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R (R Z2219 u108 108) u123 123),(R Z3155 u127 127)⟩,⟨⟨Z403,(R Z4107 u100 100),Z403,Z403⟩,(R Z1336 u92 92),(R u63 Z2402 63),Z3519⟩,⟨Z671,(R u91 Z1584 91),Z2663,Z3827⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),Z2897,Z3938⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u44 Z2236 44),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z481,Z4125,Z481,Z481⟩,(R u28 Z1409 28),(R Z2482 u108 108),Z3616⟩,⟨Z760,Z1646,(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨Z932,(R u37 Z1961 37),(R u57 Z2925 57),Z3956⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,Z1217,Z2325,(R Z3311 u127 127)⟩,⟨⟨Z545,Z4143,Z545,Z545⟩,Z1503,Z2589,Z3670⟩,⟨Z789,(R u101 (R u65 Z1704 65) 101),Z2790,Z3901⟩,⟨(R u28 Z1007 28),Z2019,(R u57 Z2947 57),Z3976⟩⟩,⟨⟨⟨Z292,Z4086,Z292,Z292⟩,(R u57 Z1245 57),Z2354,Z3441⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4163,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1539,(R Z2646 u123 123),Z3762⟩,⟨Z815,Z1811,Z2839,Z3921⟩,⟨(R u85 Z1062 85),(R u57 Z2067 57),(R u63 (R u57 Z3011 57) 63),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u44 Z2224 44),(R Z3181 u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4111 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1340 u92 92),Z2413,Z3525⟩,⟨Z694,(R Z1603 u127 127),Z2674,Z3832⟩,⟨Z883,Z1905,Z2906,Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R u44 Z2240 44),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,(R u28 Z1413 28),(R Z2487 u108 108),Z3620⟩,⟨Z769,(R Z1653 u92 92),(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),(R u57 Z2929 57),Z3961⟩⟩,⟨⟨⟨Z179,Z4073,Z179,Z179⟩,Z1221,Z2335,Z3322⟩,⟨⟨(R u91 Z550 91),Z4148,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1513,Z2601,Z3712⟩,⟨Z796,Z1732,Z2798,(R Z3907 u106 106)⟩,⟨Z1022,Z2029,(R u57 Z2954 57),Z3981⟩⟩,⟨⟨⟨Z308,Z4092,Z308,Z308⟩,(R u121 (R u91 Z1274 91) 121),Z2370,Z3456⟩,⟨Z619,Z1543,Z2650,Z3778⟩,⟨Z820,Z1819,Z2859,Z3926⟩,⟨(R u85 Z1068 85),(R u121 Z2106 121),(R (R Z3100 u92 92) u123 123),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u44 Z2228 44),Z3188⟩,⟨⟨(R u65 Z443 65),(R Z4116 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2435,Z3566⟩,⟨Z718,(R u28 Z1611 28),Z2680,Z3841⟩,⟨Z904,(R u37 Z1910 37),(R u57 Z2915 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2276,Z3303⟩,⟨⟨(R Z507 u106 106),Z4134,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1470,Z2541,Z3644⟩,⟨Z775,(R Z1658 u92 92),Z2753,Z3884⟩,⟨(R u91 Z980 91),(R u101 Z1995 101),(R u121 Z2934 121),Z3966⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,Z1225,Z2341,Z3331⟩,⟨⟨(R u91 Z558 91),Z4152,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1519,Z2618,Z3722⟩,⟨Z806,Z1765,Z2806,Z3911⟩,⟨(R Z1036 u92 92),Z2045,(R u121 Z2974 121),Z3987⟩⟩,⟨⟨⟨Z334,Z4097,Z334,Z334⟩,(R u28 Z1291 28),Z2382,Z3467⟩,⟨(R Z643 u5 5),Z1550,Z2654,Z3784⟩,⟨Z824,Z1831,Z2869,Z3930⟩,⟨Z1076,(R u44 Z2130 44),(R u63 (R u57 Z3106 57) 63),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
