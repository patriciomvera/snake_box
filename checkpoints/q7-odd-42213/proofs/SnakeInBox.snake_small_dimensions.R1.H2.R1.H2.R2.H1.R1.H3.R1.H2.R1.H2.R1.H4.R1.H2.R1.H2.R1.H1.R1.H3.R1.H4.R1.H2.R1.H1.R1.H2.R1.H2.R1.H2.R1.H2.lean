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
private def s2696085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773776) (lf 57349) (lf 57349)) (lf 15503532199) (lf 7315529805) (lf 132507192058063)) (node (node (lf 95118293082253) (lf 589859) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 6376054867) (lf 16443547829)) (node (node (lf 10671562903) (lf 15302418532) (lf 10671562903) (lf 10671562903)) (lf 8120705077) (lf 6376054815) (lf 3375365)) (node (lf 1318945) (lf 11806208975238779502624) (lf 57731273498665) (lf 3244363))) (node (node (node (lf 78582687194285503361908741) (lf 117657945423896) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128104447402121) (lf 8707854109071898083468) (lf 132507192107241)) (node (node (lf 82209907429036952849072136) (lf 16644333688) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783057) (lf 8120967241) (lf 8389615675)) (node (node (lf 88520954929289) (lf 1925192) (lf 88520954929289) (lf 88520954929289)) (lf 16845889723) (lf 123710025113761) (lf 3359007)) (node (lf 123705863954577) (lf 581699) (lf 128108608659625) (lf 3514795))) (node (node (node (lf 4765048839) (lf 10469572636) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (lf 1482931) (lf 68725987057755) (lf 141304224522429)) (node (node (lf 837756402579759250) (lf 131956428636256) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 107598678076773038304280644) (lf 3391789)) (node (lf 319523) (lf 1630279) (lf 1925347) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 123155906297886) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 1080978823360118928) (lf 1126034062429536434)) (node (node (lf 10537345173) (lf 117660629778496) (lf 10537345173) (lf 10537345173)) (lf 846776247694688404) (lf 16980386013) (lf 141304224686305)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592287) (lf 61029942616103) (lf 3440961)) (node (lf 125905692598437) (lf 99135754491495030974873608) (lf 132507057627309) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (lf 15503515783) (lf 6241755149) (lf 1080995317913796782)) (node (node (lf 918828891648401540) (lf 15033172003) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622097) (lf 118211661586583) (lf 8121147479)) (node (node (lf 14429659287) (lf 1925315) (lf 14429659287) (lf 14429659287)) (lf 4362412057) (lf 123710025162959) (lf 3383707)) (node (lf 53328528793629) (lf 106115691323553) (lf 66527500754985) (lf 3440975))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957412) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 7674638247921714299016) (lf 105564391079976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 1794139) (lf 16980598971)) (node (node (lf 87971199107220) (lf 123159664394326) (lf 87971199107220) (lf 87971199107220)) (lf 68723570860061) (lf 141302345474209) (lf 3211559)) (node (lf 123705863938201) (lf 1630403) (lf 136905372803301) (lf 3424613))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 44535388905489) (lf 679987)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 1466515) (lf 53332555702301) (lf 9445872513899808129212)) (node (node (lf 15944730714125) (lf 15772450916) (lf 15944730714125) (lf 15944730714125)) (lf 106115557073053) (lf 107598678076773038304034852) (lf 3391797)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 62129722662989) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 131951999451166) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 1761491) (lf 8121131061)) (node (node (lf 99516339626117) (lf 12885778496) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 139103322218653) (lf 141303956250817)) (node (lf 17044242358287) (lf 106115691405471) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 99517413499013) (lf 1679555) (lf 8855504637150434525356) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 2751782949) (lf 14832771277) (lf 62129856946257)) (node (node (lf 25840603766799) (lf 15435874339) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 122060220711062) (lf 2039929)) (node (node (lf 10671546503) (lf 16644595832) (lf 10671546503) (lf 10671546503)) (lf 1405158271601672216) (lf 1008928926708908190) (lf 3457297)) (node (lf 53328528777233) (lf 141300197728417) (lf 62129454227497) (lf 3359067))) (node (node (node (lf 11074183301) (lf 138548666662936) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 14027448519) (lf 974965)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 14967087323) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 15772336214) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 1153045214564843680) (lf 3408169)) (node (lf 106113677861009) (lf 55530505183301) (lf 1117024664621465828) (lf 3359079))) (node (node (node (lf 13355835527) (lf 10940039198) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 62127843385361) (lf 2007251)) (node (node (lf 86321931657363) (lf 12080472116) (lf 86321931657363) (lf 86321931657363)) (lf 3557187605) (lf 12839492374438441861148) (lf 1720442135784570942)) (node (node (lf 85837127663781805736280084) (lf 15772467302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971885) (lf 130307766132901) (lf 3522869)) (node (lf 29139809902597) (lf 963883583311200390) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 684626317392527492) (lf 11275624488) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468943) (lf 14430134419) (lf 16980582645)) (node (node (lf 6641530511650192507012) (lf 138551351017536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819161239) (lf 139103053652125) (lf 1157563659344150720)) (node (lf 86441664369572614550798350) (lf 12819325087) (lf 1071984270166999238) (lf 3227975)) (node (lf 8412490009117514285188) (lf 1794255) (lf 7584211047) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 89464347790445215167578120) (lf 15906480325) (lf 13577312605488510992464)) (node (node (lf 113810124972175) (lf 1925283) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 6510272537) (lf 16712106216)) (node (node (lf 7895918115861830975622) (lf 15033172040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819341499) (lf 12986944728738600452128) (lf 3162395)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 62129453998121) (lf 3375457))) (node (node (node (lf 1543626759) (lf 98966515908636) (lf 1543626759) (lf 1543626759)) (lf 1433763) (lf 16040714439) (lf 1007735)) (node (node (lf 10403094675) (lf 15771959336) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 16846151899) (lf 114852565098911132447113276)) (node (node (lf 32437539397651) (lf 125359358771296) (lf 32437539397651) (lf 32437539397651)) (lf 106115557187765) (lf 15504023779) (lf 3195179)) (node (lf 8265006124671624773784) (lf 15369609413) (lf 893035) (lf 3539303))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 132506252353741) (lf 2056371)) (node (node (lf 10537312403) (lf 138550545711156) (lf 10537312403) (lf 10537312403)) (lf 93091568025196665124454420) (lf 139103322218715) (lf 14093861976347205419070)) (node (node (lf 103914654638235) (lf 16107044971) (lf 103914654638235) (lf 103914654638235)) (lf 9298010295745849426076) (lf 9003074085041039229092) (lf 3440955)) (node (lf 88253503491431971867082756) (lf 4899528773) (lf 132507057823949) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 12886237248) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 134154513055892) (lf 16980549861)) (node (node (lf 87421443301523) (lf 14362894422) (lf 87421443301523) (lf 87421443301523)) (lf 12752044182) (lf 6510338135) (lf 3252619)) (node (lf 122608365609119) (lf 4362592317) (lf 1908841) (lf 3490121)) (node (lf 10846892702916925472774) (lf 1053962173398220994) (lf 7584210991) (lf 105562780467216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125353990062096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 6241755205) (lf 132507192058031)) (node (node (lf 112710479126669) (lf 1335368) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 6376054855) (lf 2007221)) (node (node (lf 118208171548823) (lf 15435874371) (lf 118208171548823) (lf 118208171548823)) (lf 3557105689) (lf 6375989279) (lf 3391749)) (node (lf 18144022470681) (lf 106115691421873) (lf 62129454243913) (lf 3293515))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 97318121808009) (lf 1695823) (lf 141303419314385)) (node (node (lf 82209907429036952849055752) (lf 16912449571) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607919) (lf 6510157849) (lf 1007707)) (node (node (lf 88520954912905) (lf 16107044936) (lf 88520954912905) (lf 88520954912905)) (lf 1548349) (lf 141302345490593) (lf 3440927)) (node (lf 123708011454623) (lf 680003) (lf 136905372803303) (lf 3539297))) (node (node (node (lf 79187223900077411688054791) (lf 117658213859356) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1053944579064430754) (lf 1712209) (lf 1007667)) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 53332555816989) (lf 9445872513900345131228)) (node (node (lf 981886983818403986) (lf 136354475212896) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138605) (lf 107598678076773038304280612) (lf 3211569)) (node (lf 417827) (lf 56630151028807) (lf 2056427) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 125354929586206) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488437388) (lf 1728595) (lf 2007157)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319574692) (lf 15101304989) (lf 141304224686273)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228341791) (lf 108203214782563847118798918) (lf 3473729)) (node (lf 99517145063557) (lf 745549) (lf 139104127590605) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 7315496973) (lf 1080995317913600174)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446959) (lf 122060220809414) (lf 974951)) (node (node (lf 10671546515) (lf 16107044931) (lf 10671546515) (lf 10671546515)) (lf 8120705065) (lf 123710025162911) (lf 3522823)) (node (lf 35736342749201) (lf 141300197744817) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 10000375941) (lf 15771828248) (lf 10000375941) (lf 10000375941)) (lf 1044928033423917192) (lf 5302181903) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 11274838056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 6241869907) (lf 1135045110511911098)) (node (node (lf 84122707067016) (lf 125358687682646) (lf 84122707067016) (lf 84122707067016)) (lf 35738221977629) (lf 1153045214564942032) (lf 3227943)) (node (lf 106113677893777) (lf 1728707) (lf 132506789388457) (lf 3457381))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 62128917192781) (lf 111830139851395718072385586)) (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 68725987057693) (lf 9335178535360133824700)) (node (node (lf 51129237069845) (lf 131956697071716) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472877) (lf 128108474425509) (lf 3424565)) (node (lf 1466531) (lf 127008023109831) (lf 62129722662957) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 136350046027806) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 1794259) (lf 8389566565)) (node (node (lf 10537312389) (lf 15772155968) (lf 10537312389) (lf 10537312389)) (lf 1098981675319459988) (lf 16980353229) (lf 141303956119745)) (node (lf 52231030431771) (lf 12953575599) (lf 131407277777063) (lf 3178821)) (node (lf 125906229502117) (lf 1794253) (lf 9298240007368015970476) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 15906513101) (lf 62129856946225)) (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446953) (lf 999917328870719638) (lf 140754200461544)) (node (node (lf 118208171532423) (lf 16912449603) (lf 118208171532423) (lf 118208171532423)) (lf 1531963) (lf 1004422578034032798) (lf 3522833)) (node (lf 53330676293661) (lf 869299194305052832) (lf 66527500738633) (lf 3178845))) (node (node (node (lf 13221666949) (lf 10469269532) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 14966989007) (lf 1007733)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 14832853203) (lf 14020088513050675347516)) (node (node (lf 17044376608787) (lf 131955757547606) (lf 17044376608787) (lf 17044376608787)) (lf 68723570810925) (lf 1153045214430625952) (lf 3424553)) (node (lf 123705863905425) (lf 55530236715013) (lf 1080992019110461608) (lf 3408231))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 62128917192721) (lf 2007219)) (node (node (lf 99516071190675) (lf 15772057652) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834789) (lf 12839492372788972978204) (lf 1720442135784439870)) (node (node (lf 85837127663781805736280076) (lf 131956831289446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100905971869) (lf 128108474179749) (lf 3211577)) (node (lf 55528894308389) (lf 1035941177349128326) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 756683911430455428) (lf 12080021539) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 134155184259268) (lf 16712114405)) (node (node (lf 1237015) (lf 589891) (lf 1237015) (lf 1237015)) (lf 12752142502) (lf 9298167940976811278492) (lf 1157563658807279808)) (node (lf 86441664369572614550765582) (lf 12819226783) (lf 1071984270166999206) (lf 3293511)) (node (lf 8412526037914533249156) (lf 1925327) (lf 62129856897103) (lf 9663963152)))) (node (node (node (node (lf 1409392645) (lf 10201096216) (lf 1409392645) (lf 1409392645)) (lf 97318121824421) (lf 13758931085) (lf 13577312605488510992432)) (node (node (lf 927837191354310790) (lf 16107044899) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783081) (lf 8120885321) (lf 17181909224)) (node (node (lf 1253401) (lf 15301640264) (lf 1253401) (lf 1253401)) (lf 12685107355) (lf 141302345490653) (lf 3391773)) (node (lf 88521357598865) (lf 1153027620096835744) (lf 66527500509225) (lf 3408225))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 1532079) (lf 13893165199) (lf 974931)) (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14967070875) (lf 14020088509751603462204)) (node (node (lf 32437673615379) (lf 126458870415456) (lf 32437673615379) (lf 32437673615379)) (lf 106115557187741) (lf 8634112179769926238370) (lf 3244331)) (node (lf 8265006124671624773776) (lf 13758931077) (lf 909419) (lf 3195245))) (node (node (node (lf 40133315338247) (lf 13087522846) (lf 40133315338247) (lf 40133315338247)) (lf 15906218149) (lf 123709085556881) (lf 1859795)) (node (node (lf 12147925139) (lf 12885450816) (lf 12147925139) (lf 12147925139)) (lf 103915996995749) (lf 16980353243) (lf 141304224751857)) (node (node (lf 88521223348365) (lf 16108052592) (lf 88521223348365) (lf 88521223348365)) (lf 1564735) (lf 9003056068993060733092) (lf 3522875)) (node (lf 88255274414894044026257412) (lf 5436416071) (lf 132507057823917) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 1597475) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 1098999269451923604) (lf 2072821)) (node (node (lf 10268893331) (lf 15033172035) (lf 10268893331) (lf 10268893331)) (lf 104465551376534) (lf 6510338127) (lf 3293443)) (node (lf 105014031999119) (lf 35738356260913) (lf 62129454243941) (lf 3539273)) (node (lf 11745435815) (lf 1679437) (lf 7449927759) (lf 9664225296))))) (node (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 7315497029) (lf 132507191861423)) (node (node (lf 112711552868493) (lf 14362001443) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 103367511432038389123694614) (lf 991351)) (node (node (lf 10268893319) (lf 15436636262) (lf 10268893319) (lf 10268893319)) (lf 8120606761) (lf 123710025195735) (lf 3416479)) (node (lf 18144022470673) (lf 106115691421857) (lf 62129454243881) (lf 3342667))) (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 128104447385737) (lf 5436465223) (lf 141303419314353)) (node (node (lf 6493974569610265067656) (lf 16912769148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 8120967193) (lf 1007675)) (node (node (lf 720660063086346376) (lf 16643981384) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311931) (lf 141302345474257) (lf 3522847)) (node (lf 88521223381137) (lf 811075) (lf 132506789404841) (lf 3375461))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 62128917192783) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 68725718605853) (lf 9445872513900345131196)) (node (node (lf 981886983952621714) (lf 138553498501216) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138589) (lf 107598678058756990325784612) (lf 3244337)) (node (lf 811043) (lf 56630687899719) (lf 1941613) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 126454441230366) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 6107619411) (lf 8389599349)) (node (node (lf 10268876933) (lf 125357211287616) (lf 10268876933) (lf 10268876933)) (lf 1098981675319574676) (lf 139103322218701) (lf 141304224555201)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 4228243487) (lf 108203214782563847118798886) (lf 3506497)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 139104127590573) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 100344827939109294114897932) (lf 1076488969238724782)) (node (node (lf 1171471) (lf 15301640227) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 122060220809366) (lf 974935)) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (lf 8120705049) (lf 122610245099679) (lf 3375377)) (node (lf 53330676293663) (lf 141300197744801) (lf 66528037642341) (lf 3424599))) (node (node (node (lf 11074117765) (lf 131951596797976) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957384) (lf 7449731087) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 13087604776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 8255152219) (lf 2072701)) (node (node (lf 87971199107208) (lf 126458199326806) (lf 87971199107208) (lf 87971199107208)) (lf 68723839311925) (lf 1013431976714698912) (lf 3309863)) (node (lf 123705863938193) (lf 1859779) (lf 136904835899561) (lf 3506533))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 3020201997) (lf 62128917192777) (lf 2056437)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 4094074931) (lf 68725718491165) (lf 9445872510601273245884)) (node (node (lf 51129237069837) (lf 136354743648356) (lf 51129237069837) (lf 51129237069837)) (lf 139101174472861) (lf 125909316706469) (lf 3473717)) (node (lf 1859747) (lf 118211393151111) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 138549069316126) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 1728659) (lf 8389566517)) (node (node (lf 12147990677) (lf 131954281152576) (lf 12147990677) (lf 12147990677)) (lf 12819259559) (lf 14832738461) (lf 141303419248833)) (node (lf 86440483642843358226989070) (lf 12953575583) (lf 128108608413863) (lf 3342661)) (node (lf 125905692565637) (lf 1925325) (lf 9298226494919463764140) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 3288670245) (lf 14027432077) (lf 62129856913457)) (node (node (lf 96216999387271) (lf 1925155) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 6510272585) (lf 140754200461544)) (node (node (lf 14429708439) (lf 16913031292) (lf 14429708439) (lf 14429708439)) (lf 4228358203) (lf 1843297) (lf 3522835)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 57731139051561) (lf 3293533))) (node (node (node (lf 13221798021) (lf 10940022812) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 14027448463) (lf 958563)) (node (node (lf 82814444134824463330082835) (lf 125355600674856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7084346957107568115856) (lf 16846135515) (lf 14020088513050675216444)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810909) (lf 1859683) (lf 3522857)) (node (lf 123708011454617) (lf 55530505150469) (lf 1117020816129425576) (lf 3424615))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 132506252353743) (lf 2056419)) (node (node (lf 10268876947) (lf 131953475846196) (lf 10268876947) (lf 10268876947)) (lf 4094074917) (lf 12839492374438441746460) (lf 1720442135247568958)) (node (node (lf 85837127663781805736230924) (lf 136354877866086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7084401006900703232156) (lf 130307497435301) (lf 3359035)) (node (lf 55528894341157) (lf 1035945575395639430) (lf 110016824881924623630434348) (lf 3219847))) (node (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 120960373522580) (lf 2040053)) (node (node (lf 47830836371475) (lf 1597512) (lf 47830836371475) (lf 47830836371475)) (lf 12752142486) (lf 1826911) (lf 1157561459784024256)) (node (lf 88521357615255) (lf 864796144299262110) (lf 1044962122311188646) (lf 3375433)) (node (lf 8412526040113556504708) (lf 1794243) (lf 62129856897071) (lf 92368640737296)))) (node (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 92919941079177) (lf 14832738445) (lf 13577312605488242360368)) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 5839069209) (lf 2056315)) (node (node (lf 88520954929301) (lf 15435874376) (lf 88520954929301) (lf 88520954929301)) (lf 16845873339) (lf 123710025212065) (lf 3440925)) (node (lf 106113677910169) (lf 1597507) (lf 132506789404901) (lf 3440993))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 16040845519) (lf 974899)) (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 9224371956933029675162) (lf 141304224768189)) (node (node (lf 10404369013426366930962) (lf 15033262176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139101174472891) (lf 1876069) (lf 3309867)) (node (lf 1335331) (lf 15369543813) (lf 1941739) (lf 3211631))) (node (node (node (lf 22541129293829) (lf 10603790366) (lf 22541129293829) (lf 22541129293829)) (lf 12684992653) (lf 132506252353681) (lf 1859763)) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (lf 103915996995733) (lf 14832853149) (lf 141304224751841)) (node (node (lf 121508719763613) (lf 16643981419) (lf 121508719763613) (lf 121508719763613)) (lf 4362592315) (lf 9003074083391570215076) (lf 3375425)) (node (lf 99517413531813) (lf 4899528713) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 86321394720901) (lf 1335363) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 134155184144532) (lf 16980549813)) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (lf 4362510377) (lf 6510338079) (lf 3326211)) (node (lf 7010483411371519295630) (lf 4362592305) (lf 66527500755045) (lf 3162443)) (node (lf 96218610196615) (lf 5436448837) (lf 7449927727) (lf 9664266256))))) (node (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 7315628109) (lf 131407143362735)) (node (node (lf 112710479093893) (lf 14362632278) (lf 112710479093893) (lf 112710479093893)) (lf 62125695688745) (lf 122609976631495) (lf 8121147495)) (node (node (lf 118207768879239) (lf 1925187) (lf 118207768879239) (lf 118207768879239)) (lf 8120606745) (lf 123710025195679) (lf 3547567)) (node (lf 35736342749213) (lf 141300197744829) (lf 66527500755017) (lf 3391821))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 7449747535) (lf 9445818464107210014928)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833321) (lf 8120770585) (lf 16980599003)) (node (node (lf 720660063086346376) (lf 16912449608) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860085) (lf 123709890896033) (lf 3178789)) (node (lf 106113677893785) (lf 1614019) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 10134560903) (lf 125354795368476) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 53331750395977) (lf 811059)) (node (node (lf 1220629) (lf 12080185396) (lf 1220629) (lf 1220629)) (lf 1532083) (lf 68725987057741) (lf 9445872513900345000124)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 107598678076771388835266596) (lf 3375413)) (node (lf 1351843) (lf 56629748359175) (lf 68727060930661) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 15771877406) (lf 92919001325703) (lf 92919001325703)) (lf 4228259887) (lf 6107586579) (lf 8121131109)) (node (node (lf 12147957909) (lf 126456722931776) (lf 12147957909) (lf 12147957909)) (lf 1098977826827436180) (lf 123709890863261) (lf 141303956250849)) (node (node (lf 52231030448159) (lf 138555109113976) (lf 52231030448159) (lf 52231030448159)) (lf 12953575611) (lf 108203214755541699262988326) (lf 3522881)) (node (lf 125905424130181) (lf 1695949) (lf 9298240007368016167116) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 14027432133) (lf 1974385)) (node (node (lf 17043571204103) (lf 15302156388) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446957) (lf 118211594469526) (lf 7986798679)) (node (node (lf 14429642899) (lf 16643981379) (lf 14429642899) (lf 14429642899)) (lf 8120508441) (lf 122609976598687) (lf 3440913)) (node (lf 35736342732817) (lf 106115557105825) (lf 62129454227529) (lf 3473751))) (node (node (node (lf 13221601413) (lf 136349643374616) (lf 13221601413) (lf 13221601413)) (lf 1044931881915941000) (lf 100949364644900102929432590) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 11274879016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 104576584825608357357961242) (lf 68726792364093)) (node (node (lf 87971199090824) (lf 14362173526) (lf 87971199090824) (lf 87971199090824)) (lf 68723839311917) (lf 1153045214564941984) (lf 3375401)) (node (lf 123708011454621) (lf 1613893) (lf 136905372803241) (lf 3539301))) (node (node (node (lf 11208351879) (lf 10603487262) (lf 11208351879) (lf 11208351879)) (lf 90673421238059478307602444) (lf 53331750363153) (lf 2007267)) (node (node (lf 10182728842672787832836) (lf 126455917625396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3557187621) (lf 12839366271999406604316) (lf 1720442135784570974)) (node (node (lf 51131384569883) (lf 138553766936676) (lf 51131384569883) (lf 51131384569883)) (lf 103915996946589) (lf 130307766132933) (lf 3506485)) (node (lf 1351717) (lf 127008023044231) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 14698602707) (lf 7852564533)) (node (node (lf 12147925125) (lf 136352327729216) (lf 12147925125) (lf 12147925125)) (lf 12013854871) (lf 16980353181) (lf 1157563659344281792)) (node (lf 86441664369572614550798358) (lf 106115691307167) (lf 127008828350631) (lf 3211591)) (node (lf 125906229436549) (lf 1695939) (lf 1957999) (lf 3539327)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 7046832169) (lf 14832738501) (lf 62129856716849)) (node (node (lf 96217938927759) (lf 1335403) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 8120967255) (lf 17181909236)) (node (node (lf 14429642887) (lf 14362001480) (lf 14429642887) (lf 14429642887)) (lf 94905178124558541550665754) (lf 53332690051153) (lf 3178773)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 66528037642313) (lf 3318163))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 14966972615) (lf 958547)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320616) (lf 14832853147) (lf 14020088513050138345532)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 68723570745373) (lf 6913040483) (lf 3162411)) (node (lf 123708011454609) (lf 11953832472922519257092) (lf 1117024664621449384) (lf 3457383))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 123709085573265) (lf 2056403)) (node (node (lf 99516339626131) (lf 136351522422836) (lf 99516339626131) (lf 99516339626131)) (lf 3557072917) (lf 15101305051) (lf 1720439936224313406)) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (lf 9298023808194401632412) (lf 9003074085041039229124) (lf 3391803)) (node (lf 55528894275589) (lf 44535120453701) (lf 139104396091621) (lf 3375485))) (node (node (node (lf 15944059559941) (lf 12885426211) (lf 15944059559941) (lf 15944059559941)) (lf 16040468655) (lf 134155184259220) (lf 16712114357)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 11946737814) (lf 6510338139) (lf 3227907)) (node (lf 105014166282391) (lf 1581121) (lf 1071983720075411622) (lf 3424585)) (node (lf 1368103) (lf 1925339) (lf 7584211023) (lf 98965710602256)))) (node (node (node (node (lf 4630814725) (lf 10201137176) (lf 4630814725) (lf 4630814725)) (lf 97318121824393) (lf 15906480269) (lf 13577312604388730732592)) (node (node (lf 82208726765350394861289480) (lf 16643981347) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132503030849705) (lf 8120885273) (lf 1024123)) (node (node (lf 84122774184073) (lf 876616) (lf 84122774184073) (lf 84122774184073)) (lf 12819325083) (lf 141302345490641) (lf 3522845)) (node (lf 123705863954585) (lf 565315) (lf 136904835916005) (lf 3490145))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 1532067) (lf 16040714383) (lf 1007715)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 1810525) (lf 139105067180221)) (node (node (lf 87421711769747) (lf 15772418144) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 59930162274341) (lf 3326251)) (node (lf 303139) (lf 1026932878448541828) (lf 1958123) (lf 3375473))) (node (node (node (lf 40133315338245) (lf 117658348077086) (lf 40133315338245) (lf 40133315338245)) (lf 15906349229) (lf 1080987069898670284) (lf 1728691)) (node (node (lf 99516339658901) (lf 12885491776) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 15101305037) (lf 141304224751809)) (node (node (lf 6936696433977169445004) (lf 16644923512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592303) (lf 1892455) (lf 3408193)) (node (lf 95119098552453) (lf 5436416069) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 95117487743109) (lf 1597603) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 1761367) (lf 2007269)) (node (node (lf 87421443301511) (lf 15301640259) (lf 87421443301511) (lf 87421443301511)) (lf 4362510361) (lf 6376087583) (lf 3350935)) (node (lf 8191210140627843104918) (lf 4362575921) (lf 57731273498697) (lf 3195211)) (node (lf 11342766215) (lf 6241787981) (lf 110620845065368920025317422) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac36584ef1099 0x1a400b49698646 0x194c175496b80c6 0xb0417a42e185c2) (w 0x3a40f182e085d7 0x25be34f86d292db 0x57e12b825902bd 0x1f043d3c7db0f4d)) (q (w 0xa5430f854912e3 0x2224b9c1d30b22 0x193436449758836 0xd1417246c98d9a) (w 0x25de3ed87d88d9b 0x19742b949798f36 0x25f62f886d092f7 0x11dc2eb8033077d))) (q (q (w 0x19ec35386c308e6 0x2e40a0497f88d6 0xc6c0a2415782ae 0x11d20a2c16102c6) (w 0x11da0b0c47d0ca2 0x11d633d86c30cae 0x11f606980e3002d 0x1f5c4c0c7e50fc5)) (q (w 0x140435a86d31307 0x1f024c2c69f0d1a 0x1864358898792ee 0xb2416381429313) (w 0x1c243f186d69317 0x19dc33e8966931b 0x1b7c36e88e2931f 0x251437588f09323)))) (q (q (q (w 0x67c09649939322 0xda41b78242932b 0xdbe0ce812c86d3 0x1c6a4cbc5370ac5) (w 0x39c23b471b8fb6 0x26364c6875c9333 0x266e0da819d10c1 0x1f2c325499d825a)) (q (w 0x267447147098e12 0x6d40cf88568f97 0x1e3a3e5c12d0f96 0x23923c7c7b70f8e) (w 0x267645488ef0b5a 0x14643cfc7a10f3d 0x1d7c1c0499f8fda 0x268e34f86ce9343))) (q (q (w 0x12324d2c6710d2d 0x1a7c36849a78a16 0x26ae34189989353 0x20e24d6c7e50fad) (w 0x13e428c49af81ce 0x26ce15282429363 0x1a7c47686db11e1 0x26d636b86d30be2)) (q (w 0x231a4dbc0e7114d 0x1f943df49b981ce 0x18744dec7b11377 0x19dc33888d8937f) (w 0x270e07388d69383 0x1e0a4e2c7db0f81 0xf944e3c73d0f2e 0x7fc17b49c98462))))) (q (q (q (q (w 0x36c16282e49397 0x273e06d8016939b 0xbd24e8c2af0729 0xd1c36349d386b6) (w 0x1bfc39f49d58cfa 0x1944247473f8462 0x11da4ecc69913af 0x7fc17c49db88d2)) (q (w 0x277e16482f493bb 0x26ba4f0c199024d 0x19ec23b49af81c2 0xb0417249e389de) (w 0x279e128824293cb 0x5a3a4c7db0e91 0x1b224f4c8a11222 0x7ec17c49eb8bba))) (q (q (w 0x232c0da88c093db 0x24a40da88e093df 0x27ce29186c693e3 0x27d60e381c90455) (w 0xfe24fbc1a9024d 0x12324fcc4df09ae 0x1f943d849fb8a46 0x27fe35186d293fb)) (q (w 0x1b4a500c65f05ed 0x13942954a038c86 0x1cf639e8230940b 0x1b444ddc9bb0fc5) (w 0x282632986c2940f 0x4ba505c2af0731 0x5a506c1a701be 0xbda428c85110b6)))) (q (q (q (w 0x5a42dc1c90396 0x1f72507c10501f6 0x3bc4e74a118fa2 0x284e33a8698939f) (w 0x238250ac4cb0d69 0xcd419589370dbe 0x286614887fe942f 0x146250dc69f0d69)) (q (w 0x1a7c35941918322 0x287e25f86b4943b 0xe4a510c9830d65 0x5a511c27904e6) (w 0x1cc2512c0dd01a2 0x3740974a278fb6 0x28ae2b68a129453 0x1dda516c7d10f19))) (q (q (w 0xd941184a2f8fa2 0x1f3c37b4a3186c6 0x17aa519c0030e76 0x28d62ab855b04b6) (w 0x90a51bc6ab0cc1 0x1aaa51cc34106a2 0xb2433082f50642 0x1c143ec86b49477)) (q (w 0x28f631f85428e0b 0x1bf251fc2c105cd 0xb1406246fd8dfe 0x290619883808dff) (w 0xb941b882570485 0x290e16082eb05ce 0xb9407480d7002d 0x291e1638242948b)))))) (q (q (q (q (q (w 0x205a524c69f0d61 0x19c43794a4b85d6 0x293e1b38396949b 0x189a528c6730d25) (w 0x189c2f6862d04aa 0x1be437b800294a7 0x9e413983948def 0x18b420985ec8df3)) (q (w 0x171c491462d8c52 0x13f442f4a559236 0x10143584a5789f2 0x81c52382f494b3) (w 0xb041714a478392 0x297616088d294b7 0x235239ac7070e69 0x233446085c70dd2))) (q (q (w 0x2986339869894bf 0x1d42531c35b0da1 0x28cc11847078e0e 0x28ce0f58a5a8ea3) (w 0x150239dc73b0461 0x16544a54a658c7e 0x1e063c083e48b2b 0x90a533c3390485)) (q (w 0x1f1219fc34f067e 0xc4172434f8f8e 0x29ae12b82e494d3 0x1ff2536c6db0d29) (w 0x1562537c44d08a6 0xcfc5224a718bca 0x29160e482070582 0x11da539c3091161)))) (q (q (q (w 0x1c9a53ac0c7097e 0xef42ad4a778fa6 0x29ee01a801694f3 0x58432f846d05d2) (w 0x2aa174c9cf08ee 0x1f4c38c4a7d8102 0x29fe15480aa8e33 0x22c2540c3bd02c1)) (q (w 0xb243304a8389f2 0x1a7c35b4a8588da 0x22c417e88e08d6f 0x2a2603480a6950f) (w 0x4a2545c4ef08ed 0x1ac2512ca250332 0x11a42464a8d8b8e 0x58425f86b0951f))) (q (q (w 0x173c19986b29523 0x2a5614b83809527 0x299a54bc6770d31 0x95c1ab4a678686) (w 0x1b3c4dd861a9533 0xa1e2fc82871537 0x2a762ad84190ab1 0x150454fc3af02c1)) (q (w 0x11e2550c63f097e 0x1f943d24aa388d2 0x14041b086d2954b 0x2aa608082f4954f) (w 0x186a13dc27b0135 0x8442b34aab940e 0x2abe3758696955b 0x2ace1818ab19182))))) (q (q (q (q (w 0x2ad6009800f0231 0x296c51f80e906ad 0x43c00b81ef156f 0x8ec24e88e1022e) (w 0x2ae643c88dd0466 0x5c18c81ef14b5 0x45c08a810f06ea 0x2af624e88e09577)) (q (w 0x171c4728ab91576 0x1f8c3f287bf0c36 0x1a7c34585f10da2 0x264437388f111da) (w 0x239c46f858b0d2e 0xd6c55788dd10f2 0x2acc16082f705e6 0x1a5a55fc5150cea))) (q (q (w 0xd423c4ac18cee 0x1b3a562c2e71587 0x4dc4e44ac78be2 0x2a943f14ac9826a) (w 0x2b2e4dd861c954b 0xc3c566c49d1249 0x2b4656586ce959f 0x1e41f289c71461)) (q (w 0x2afc56749c780f6 0x7a43418a5a95a7 0x27a4533824315ab 0x45c087836706d6) (w 0x2b4c49a82f705e6 0x228447788d70582 0xc3c1818abf12be 0xaac3108262957f)))) (q (q (q (w 0xac2ba85770b6e 0x296c170864f0d02 0x45c08789e903d2 0xdac1218a6705ee) (w 0xbcc1b388a112be 0x1f443f445b78582 0x2b4e56689348c43 0x83447788d70b6e)) (q (w 0x2b5e33b8aae8b6f 0x1bac56cc6750d2d 0x237a56ec8c115b7 0x18446f4adf893a) (w 0x19dc5578ade95c3 0x1b9c34a4ae395ba 0xdd411b82b695cb 0x8dc1ba4ae784ea))) (q (q (w 0x28fc4604ae98466 0x1c002811895d7 0x19dc12b89e495db 0x2bb455a81f303e2) (w 0x2b8e1818ae283e7 0x1ea2577c65305e5 0x2bc63598a119422 0x3a452d831906ad)) (q (w 0xd45514af38062 0x2ba45798aeb15eb 0x45c08a810f002e 0x1a5c17b82f31322) (w 0x21e446088e10582 0xc0c28a8aaf11ba 0x2bde284848a95e7 0x23241b585a30c16))))))) (q (q (q (q (q (q (w 0x15d42bb88d31182 0x193c328867715de 0x2afc2db8ae315e6 0x8622dbc30f0606) (w 0x26d403087ef0e6a 0x82447388df0d16 0xb940e78031002e 0x9e41ba831914b6)) (q (w 0x11c427a850b06b6 0x7dc247849105d6 0x15e446e82c10392 0x296a39ac6970d32) (w 0x29a616089b594d2 0x86255fc8dd139d 0x1f6c3988ae195c2 0x19ac2e386b30fb2))) (q (q (w 0x2bac0e781ef11ca 0x5c5348323157e 0x1a7c39a8053021e 0x1b9c2bc88f111da) (w 0x238434b86991322 0x19d45588aaf11ba 0x7240fb83030a2a 0x2bd44f447318b6e)) (q (w 0x81413c82f5021e 0x72417382e514ce 0x1cda39ac2c112be 0x1cd20edc1db14ee) (w 0x123a39ac8d701de 0x2ac60878a7788e2 0x27a255fc469091d 0x2be60298ae3821e)))) (q (q (q (w 0x1cd63418735157e 0x2bee315856b0c5d 0x24d257ec63f0d61 0x1cc447788d70e6a) (w 0x1cc62db830f0606 0x25845334735959e 0xd241214acf868e 0x11443fb433b8676)) (q (w 0x1f943978ae08693 0x17c41ad86d10fc6 0x14c2bc88e705d6 0x7dc4e786990412) (w 0x1a7c33b88dd0392 0x1b9c47888ed0d1a 0xb940e78ac11322 0xb0433b851514b6))) (q (q (w 0x1cc439a8adb1182 0x1ec2570c3030b6e 0x159435989ad935a 0x1f6257fc5370b8e) (w 0x73c3598219144e 0x184575866b0b8e 0x167c46f89cf11ca 0x23740e481f70412)) (q (w 0x230433b86990af2 0x19ac57f4a278606 0x2c0602989ce95ff 0x73c1ad8a3f05d6) (w 0x1cbc3f482190da2 0x1ec43da87e50fa2 0x237c03083c50ad2 0x1a3451388e70be2))))) (q (q (q (q (w 0x15e447888ed0d3e 0x1a5c34c89910dce 0x230433b8ae10646 0x1cc439a8adb11ba) (w 0x7240fb83030a2a 0x7c417145b78b6e 0xb92398c2370586 0x289e5338735939e)) (q (w 0xbcc17b836b00aa 0x289a570c2c10752 0xea45708057040e 0x2b5c450895f0582) (w 0x15402b82f6944f 0x289e3418a269607 0x7bc1b58af905d5 0x1a0457082e70416))) (q (q (w 0xb0458188a112be 0x1aac3418660960b 0x1be417583470912 0x2c0c105823b06d6) (w 0x1a0c5704b078582 0xea4582853b160e 0xfc44e788a112be 0x83451383d307aa)) (q (w 0x2c0c56b88a10752 0x76c5184a278582 0x186c36885c70b9e 0x1cbc3df87e90432) (w 0x1f943e8886b0032 0x1ec43da811515f2 0x17c41b5856905d6 0x25541ea820b0d16)))) (q (q (q (w 0x25741d483c1041a 0xb04581889f1142 0x1cd20edc1f70d3e 0x76c1038a670d06) (w 0x2c0c450895f0752 0x76e2cc80610582 0x296c05b803113d1 0x182a39ac2c105ca)) (q (w 0x1a0c39a47b18872 0xbcc17b83870e6b 0x1bb44b3896303b6 0xc3c1818a270dca) (w 0x76e1608b0315ae 0x289e2fd85fd1391 0x16dc56b81db1249 0xd40f841db861e))) (q (q (w 0xc3c33a88d69463 0x76c46b8ab30606 0x15ca0edc30f0606 0x2b7c5794ab38a72) (w 0x230418788ef0cee 0x15b434c4ae18606 0xc0c460867715c2 0x16dc0ed830f11de)) (q (w 0x186c3e887c295e7 0x152c55b4af98f6a 0x12240878661002e 0x8ec13c86ab05d6) (w 0x19dc1d4820b0466 0x2aea2a5c2c11606 0x152c17982f71572 0xf541e985b307e2)))))) (q (q (q (q (q (w 0x1a644c886e711be 0xb045818af30d2e 0x21e446088eb0cee 0x16dc1d481db11de) (w 0x83428a8303061e 0x152e13c820a83b7 0x16de32f8a0105ea 0x16dc246843707a5)) (q (w 0x28044fd4ab78212 0x2adc0258057025a 0x21e446e820d0212 0xf54025812c93f7) (w 0x140442b819f0202 0x1a7c46e87e90d9e 0x1a2c28a899111e2 0x239c37388ed0be2))) (q (q (w 0xcd416c4ab791c2 0x6a406388c11076 0x2c0c096812b0582 0x8441ea804b00aa) (w 0x158c2b486470c6a 0x2adc3e8874b0f6a 0x206446e83c113f6 0x2644478857903b6)) (q (w 0x23b42f8868b0a2a 0x237a1eac8e70dce 0x1f943df861d08a2 0x1fe428086cf0fc6) (w 0x4b44ca81b310ae 0x187231ac69f0af2 0x1fe4228835b140e 0x12403188df05f2)))) (q (q (q (w 0x1a7c2bc81050c6a 0x11443df861c8e97 0x25ac3f187f90fca 0xbdc1ad82c90da2) (w 0xf142b481f705f2 0x17c4345887911ba 0x1a7c2bc863511be 0x1a2c28a899111e2)) (q (w 0x18d637388ed0be2 0xf142b186450909 0x40442b850111be 0x1e343da863501e6) (w 0x23b42f8868b0af2 0x12dc0a146358dce 0x14b40bf82c9058e 0x67c0808aa9144a))) (q (q (w 0xd6c27a850110ae 0x187436886cf0886 0x18d43e887c30fd2 0x15e443c88dd0e96) (w 0x14544c888f10d3e 0x1b9c47685f10d16 0x171c57c85648287 0x18d6024812c896f)) (q (w 0x123c2918a010b6e 0x50c47081090922 0x239c43c820d07aa 0x152a0a1c1db1032) (w 0x123c17b82f51606 0x17c457f43d58212 0x50c56c454b8d3e 0x14dc2f884b68287))))) (q (q (q (q (w 0x4bc01382e6896f 0x25c430d478d81c6 0x171c4b8c5430f87 0x230447281d30a6e) (w 0x1a6454b86630ce6 0x161428a899111e2 0x1a6c37388ed0be2 0x1a6a0a1c8e70286)) (q (w 0x17c42b149fb8dd6 0xe6c1b5833a940f 0xcec5274a258732 0x289415582a30486) (w 0x2ade31f8562949f 0x20942d485f11059 0x15e42b485670a6e 0x12be09b84ae9577))) (q (q (w 0x25c23d4c7d10f51 0x12dc33585c70422 0x1ed24b8c5f10a6e 0x1a7c56846218c42) (w 0x1ede3e387b695a3 0x59c0b5c16b02a1 0x2bce285853082cf 0xf5457cc10910b5)) (q (w 0x1154284853087ab 0x90c1b382f2960b 0x2c1e15182ab0416 0x25c20a1cadb0285) (w 0x24456449718d16 0x23c04887509613 0x5bc0b981350266 0x171c3594751830a)))) (q (q (q (w 0x27164e2861e9617 0x2c362a48a110d71 0x2c3e247856d05ed 0x940394b118212) (w 0x4b409482f70092 0x237c22887f89627 0x4bc09480fb12d6 0x1eaa58ac87911ba)) (q (w 0x11a458847ab8f8e 0x4b40128128962f 0xf3c29180171633 0x197c164848f091a) (w 0x21e446e8109162e 0x14a40728476962f 0xebc4b94b1b9632 0x14a43fc847308a2))) (q (q (w 0x15dc025812d0366 0x5c104874b0bde 0x19b443c88dd1636 0x14544c888f10b8e) (w 0x2b6434688df0d32 0x197c32e814315b6 0x47423b474b8592 0xa423c4b1b8a52)) (q (w 0x2c6c072812f163b 0x237432f874b141e 0x1d2e56d8ad910f2 0x1f143e387df1521) (w 0x4bc58a80290c3e 0x25ca3e2c5c70cda 0x14a43fc8451153e 0x283c07287c50366)))))))) (q (q (q (q (q (q (q (w 0x171c336887911ba 0x25ce01481608f8b 0x4ac0d9852900e6 0x35400b4a918252) (w 0xbdc1048a9101ca 0x2c5c470874b0f8a 0x239433a869911be 0x1a7c43c88dd041a)) (q (w 0x145456c899111e2 0x29823a5c14315b6 0x168c34d47c58b3e 0xc6454c4a918dce) (w 0x11f454cc2e705ca 0xbac17b8209148a 0x2712522c6770582 0x1acc3fc87d908a2))) (q (q (w 0x29a43c683230366 0x1a7c46f8a45141e 0xb0433b866b0b8e 0x1d2c4c888c111e2) (w 0x21e446e851515b2 0x2a44476859111d6 0x50c56d87c511ca 0x4a4069896a8287)) (q (w 0x90a3a5c1b3025a 0xe6c1b3836b0556 0x81c1794991872e 0x291656d8818938b) (w 0x207a54fc1db0286 0x2c5e4108b158936 0x11dc0b080c314f5 0x11e42a6853a94f7)))) (q (q (q (w 0x1aac41084690cc2 0xb9c53d84d7162a 0x20744098683139e 0xbcc10382051056) (w 0xce416082eb1637 0x204c4158a6706d6 0x20bc1828817068e 0x2c8605b82ea963f)) (q (w 0x25c4412868105d1 0x14a42c48831105a 0x288c41386e50dda 0x204c10382050df2) (w 0xbcc1828817103a 0xc1440b82c106d6 0xba61b38242840b 0xb0417b8117162d))) (q (q (w 0x822c4c305102e 0x2b2402e8077076a 0x1fc404980910ea2 0x6040db816f02e6) (w 0x17640888291036 0x5bc358814f0d65 0x1fc441681850b8e 0x1741cd80a50dda)) (q (w 0x1c0439280ed101a 0x1fbc3f287690fae 0x1a1434f896f0fc6 0x17633380c70a02) (w 0xb920a7c2c105e5 0x11fc08c8683016e 0x43c56a8016876b 0x90c17b83b51042))))) (q (q (q (q (w 0x16240a7836d06ce 0xb04415881d1026 0x53e1028305102e 0x124405e8b03002d) (w 0x2c5441743b5891a 0x5c2b78a3a8b13 0x2c0c28284870416 0x121e4108abf076a)) (q (w 0x207410686ad0b12 0x296c0f482c105ca 0x15be409882b0486 0x1b94380c4e10d91) (w 0x296c12d856f1062 0x1a0c409882b0486 0xc1440b836705e2 0x20bc58f814f040a))) (q (q (w 0x9401382e0840b 0xc1434188168adf 0x2c8400b4a23905e 0x28ec02982ea9477) (w 0x288c52d82e50062 0xb0458f814f040a 0x20644178305102e 0x2a7c0ed8813103a)) (q (w 0xb0407382e4829f 0x81631a847c83b7 0xfd451b4a239212 0x242451bc3ab075a) (w 0xbac029847d1477 0x76c19c834705ba 0x2b563c68a0e953f 0xb040da823d146e)))) (q (q (q (w 0x299c4848ad4963f 0xce41a381b5163e 0x6d40944ad58582 0x76c54f8ad5163f) (w 0x16f43628960953f 0xe6c12882430b86 0x90a567cacf14b6 0x296c1cd82511446)) (q (w 0x4a256ac1b513ca 0x2b545338909040a 0x17c42b24ad5836a 0x288c51b82049643) (w 0x2b54372838713ca 0x9e417882c106ce 0x2532102c1b5153e 0x9d44f34a238b3a))) (q (q (w 0x1ab43728ace93cf 0x4a254fc36b06ce 0x283a567c1b501ce 0xd9c54f8acf1476) (w 0x28ee0da82c10f1a 0xbca54fc0e708f1 0x187a51dc2c11476 0x2882567c6b1130e)) (q (w 0x19741734a218646 0x11a454f4ad58c9e 0x104c2994b238d06 0x1bf637e8002964b) (w 0x5440aa80791591 0x1a7c5674b27830a 0xe5a595c4511653 0x299a596c32306b6)))))) (q (q (q (q (q (w 0x1d2c5894b2f8546 0x28ea599ca0f1663 0xbda102c683040a 0x25ac0974a3b8412) (w 0x41407d847d166b 0xdac5334b378e96 0x2cca59cc39b0732 0xa543ff4b338f1a)) (q (w 0x2cf63468aa69677 0x9e459fc31906e9 0x24d408482f705d6 0x1d743f287e3167a) (w 0x23bc34f83610702 0x6045a0c86b0582 0x6a44268331033e 0x26125a1c20511de))) (q (q (w 0x41439a4b4586c2 0x1a0401381f0968f 0x2d2617282e10256 0xb2c1758ae91386) (w 0x8345a18b470582 0xd5a5a1c19f040a 0x94c15a8b478476 0x1a040f782e6856b)) (q (w 0x20240c58b4083df 0x21ac23e812f12d6 0x23bc080810501f6 0x83459883231222) (w 0x4ba5a0c2c11222 0x414507847d0ade 0x8345a18b411662 0x2cc610282c11222)))) (q (q (q (w 0xbca5a0c4e114f5 0x2d041734b4384fa 0xb04488811d020a 0xbac13c82f69683) (w 0x26341c04b4b8582 0x2d045a5498d8be2 0x257c1a883410486 0x2d06598898f12ce)) (q (w 0x90a5a6cae905d5 0x2d463548b4f9696 0x2d340f885d70d8a 0xfe25a6c2c105c6) (w 0x1364293851d0882 0x182419086c709ca 0x2c0c104804f06ea 0xb0417582f71696))) (q (q (w 0x24444af820d169a 0xb94071811d08fa 0xb04488819f1682 0x2cc44c78967040a) (w 0x834598898f1666 0x2cda304c2c11222 0x182414888090366 0x182610288ef1222)) (q (w 0x2384598c49b11bd 0x2cde29b85649667 0xc2c10281091665 0x2d2c59f4b338c12) (w 0xd045a74b4185d6 0xb94173825711d6 0xc6417543418582 0x95c0d4834106ae))))) (q (q (q (q (w 0x39c16082e505ce 0x1824102830b1666 0x29ac17343418d06 0x1d2c1a08b1294d7) (w 0xc2c46e82c11666 0xd06102820d0c12 0xd02304c2931319 0x14a453d43419582)) (q (w 0x11f4341878d05ce 0xb040828a0f08fb 0xbe2589c8dd0e97 0x2ba45a44b3386b6) (w 0x67c1758b499682 0x2c4c160820d0252 0x67c5a44b1381ce 0x2d2617582c10252))) (q (q (w 0x1d2a5a6c5230259 0xb2c4e1474b9222 0xc2c3a5820d1692 0x1d2e1a082051626) (w 0x270e1498291100d 0x167c0f8800b08f9 0x8ec18c82f30416 0x1b7410681a906ae)) (q (w 0x28fc53581050d32 0x11f633b82c105ca 0xeb451b831d0cc1 0x1e3450789090756) (w 0x19dc16082e508fa 0xd0410280e70dba 0x39c5a4431d8e96 0x816102831d041a)))) (q (q (q (w 0xe0418ec7690ecd 0xd841c043418fde 0x1d2e1ad82f288fb 0x187a139c27305f1) (w 0x14dc2b3476788a2 0x94415b4a37878a 0x2d2c5218b409627 0x28da5a4c2c105ca)) (q (w 0x96c3644a378d1e 0xd9c1b5824309c2 0x19f41a3839505c6 0x2d4e1608b4f8dca) (w 0x20ac5a982c11635 0xb9419c8a6706d6 0xa14341882b0582 0xdac58082f29637))) (q (q (w 0x20ac160881d14ce 0x7ac02e882496ab 0xdac121824504b2 0x203c410835b06ce) (w 0x45c026804705e6 0xc400b80530222 0xb0440e8b5505c6 0x20ac5a9883101e6)) (q (w 0xa1458d8683016e 0x20ac1428b4e809b 0x2d2c533405d8582 0xb0441582e51637) (w 0x7a458a8486969f 0xd9c533824305c6 0x207417582f71696 0x1a0c5a782c11056))))))) (q (q (q (q (q (q (w 0x136026805d041a 0x17608b810f002d 0x854187804d1031 0x1102026c205029e) (w 0x15b42b581f30132 0xfe411d820b0b3e 0x135c28d852506ae 0x14c53d84e309be)) (q (w 0x1b7434c88eb11ba 0x29ac1658aeb0d2e 0x26623f82c10cee 0xdcc0f98ab911bd) (w 0x26417983190486 0x1a5c36e88eb08fe 0x29ac40c82cb15d6 0x5a04cc2c10cee))) (q (q (w 0x238408b810f15ea 0x23741658aeb0132 0x237458040998cee 0x1fe404c881915c2) (w 0x1a5c37388ed052a 0x53c02688ef0cee 0x238204cc20d040a 0x2dc00b811715be)) (q (w 0xb0404c8a6905ca 0x19dc46e82051032 0x20ba04cc04d11de 0x18b20f4cacd15ae) (w 0x152c4b186ed0b6a 0x11a45624441929a 0x1102243c2c101de 0x255434584870d02)))) (q (q (q (w 0xbcc00b820704fa 0x24d41b58117021e 0x24444b381e914ce 0xb0410b8ad712be) (w 0x2641a183470646 0x53c1428213009a 0x20ba0f4c20d040a 0x45c39a4217959a)) (q (w 0x7a456b8217126a 0x26604c804d040a 0x273c024804f0149 0x23b414a87f90342) (w 0x237414286970dce 0xd5c12e81e98cee 0x2d0418c8a39067e 0x2d2c16082f705d6))) (q (q (w 0x110647586771692 0xdc4121825903d1 0xb8c4758b4905d6 0xb0417b8b4b0882) (w 0x13447786770132 0x2b20f4c205029e 0x238424885230a3e 0x124581804f093a)) (q (w 0x2ba40f887c50416 0xa543fc88df03d2 0x83434b86e711da 0x2d2c17b82eb050a) (w 0x206422082e314d2 0xb04102814f0132 0x53e02688ef0cee 0x2c6a05ec0bd0cc1))))) (q (q (q (q (w 0x2c0c4e741e992be 0x1a0c23482e5091e 0x20bc1608acd126a 0x1ff20f4c1e91222) (w 0x7a2220c923052a 0x81404c814f15ae 0x1b9c34b404d809a 0x19dc149882d0133)) (q (w 0xc24102830b105e 0x14c179414f809a 0x15a431086d683d3 0x121e34683c50be2) (w 0x15ae0858111002d 0x8141858ac1105d 0x58239ac04d0612 0x1a6451f81f30aa6))) (q (q (w 0x61c40680ed09c6 0xddc1918b410702 0x203c1b0847f0cee 0x20340c38a4083e7) (w 0x1d740f982e501da 0xd8455387e30fca 0xb0433b820d101e 0x1ed20f9c69f0d1a)) (q (w 0x188455d47b58fa2 0x82441383c512fa 0xbdc5a4835b139e 0x20ac40e837705d6) (w 0x7dc34682c10cee 0x2b3a520c2c105ee 0x19ac2e38b0d07be 0x73c53d8825097e)))) (q (q (q (w 0x15ac4e78a3f03de 0xc8c34c8a410222 0x1a7c1608677103a 0x209c10489ce9483) (w 0x90c0f5882512e2 0x2d2c17582f706e2 0x29a452d82e50ad6 0x207c2cc81f31482)) (q (w 0x1b743738831105a 0x19dc415881d0e6a 0x814160830b105e 0x7ce0a7804d0612) (w 0x273c23c8035147d 0x45c087801708d2 0x19dc40e83771682 0x2b422887f08ad7))) (q (q (w 0x1a2c024804f15a2 0x1f14413820b0be2 0x13d4291851f0e62 0xbdc1da837515ce) (w 0xb9402e8b4b05d6 0x20741bb856b14d2 0x20c434c85790582 0x1a5c373882d0dba)) (q (w 0x15b42db405d8cee 0xbdc248848d1606 0x207c02e81150a16 0x53c0f988210d32) (w 0xc2441786770582 0x834102804d0616 0x72c07382e6809b 0x228202ec683038e)))))) (q (q (q (q (q (w 0x174026414f95ae 0x204c187814e83e7 0x53e026887903e6 0x1a5c06f86dd06ad) (w 0x204c33b82e305ce 0xddc18583091142 0x72c0e3823f029e 0x11da026c04d046a)) (q (w 0x126c463414f89c2 0x816024801683e7 0x147e182804d03e5 0x15ae1a5833d0485) (w 0xb24247804b002d 0x2c64102456d8cbe 0x14e42ae4205825a 0x116c53f47358cfe))) (q (q (w 0xfe413d8073010a 0x12428285090486 0xed41b6836706d6 0x2c642b682f505ee) (w 0x2160848129025a 0x2314469851f1192 0xc1418588c113de 0xed6026820d0a2a)) (q (w 0xd6228fc57712a9 0x90a4b8c2330476 0xe64315836704be 0x74c5118626939f) (w 0x1cbc35c82190b8a 0x15c2313c66d0fae 0x288e529872f8a72 0x54c4e38465095d)))) (q (q (q (w 0x17443a883651592 0x1f7438e86b90ba6 0x1e4410c87330fa2 0x25343f281d30e42) (w 0x288c2bc859d0c4e 0xb1c58382f303ee 0xa14129838306b2 0x14c421b843d139e)) (q (w 0x257c4ae820d08aa 0xbf4477889f121e 0x61446b83350cda 0x1a7c2808423109a) (w 0x54e026897112ce 0x171c4aa87351299 0x2b4459485f10b8a 0x8662cc829508a2))) (q (q (w 0x23bc4af81531321 0x1bb402688d705fa 0x1a34280821912c6 0x259c33682fd11de) (w 0x135c1fc804d11ae 0x12fc27084e309be 0xa4492880902c2 0x4bc02c802700d2)) (q (w 0x283c435801901ca 0x257c0798101020a 0xbf447781b51222 0x54e1da804d11ae) (w 0x8661b582730731 0x1d3c3a881d105b1 0x1de43e887a10e46 0x16744aa41d18eee))))) (q (q (q (q (w 0xefc1f08559078a 0x11cc2218459075e 0x9ce49289110a66 0x1154298843d139d) (w 0x5a418b8a2686b3 0x85405180a100f6 0x1fa43a786d905b2 0x1f443d0870f0eb2)) (q (w 0x25543bb877903a2 0x15642bc859d04e6 0x110c22c84a9077e 0x14bc29984730a26) (w 0x24444ae835913f2 0x1a3423f889f121e 0x259c34f866d0646 0x21ac0c285010ad6))) (q (q (w 0x23bc4af833b109a 0x28602688d705fa 0x2b442f785f10a3d 0x166414a816988a2) (w 0x95c12f80a112c6 0x21ac1218501048a 0xe0c15d86530cba 0x24941ad836d06ce)) (q (w 0xbdc500804b1012 0x81400b896b05f2 0x2c64063805901aa 0x1a344888129025a) (w 0x54c10c856b12ce 0xbf4477895f036a 0x2861da804d11ae 0xd9c12182550e01)))) (q (q (q (w 0xe6c4af8219072e 0xbf447781b50142 0x54c1da804d11ae 0x19742cc816883a3) (w 0x5c17b804b124a 0x7444b380d5040a 0x2444094812d1632 0x26444b182850d1a)) (q (w 0x20241b6886b0a02 0xe5c1b382430552 0xe6c4af81530432 0xbf447781b50142) (w 0x2861da804d11ae 0xbd417c82c90409 0x73c03a826282d3 0x1acc16c80a30b8a))) (q (q (w 0x61415d829508a2 0xbdc4048925066a 0x384102896b109a 0x1f5c386874701aa) (w 0x140436987e30fca 0xe1c1c5886b0486 0xd6c1b6836706d6 0x4b4063805902d2)) (q (w 0x19b4488895f0252 0x259c4b1868d0d3e 0x54c05086e50dda 0x235c17e88ef036a) (w 0x24d2050c3b5009a 0x23bc0da80a1010a 0x257c48888d705fa 0x2161da804d041a))))))))) (q (q (q (q (q (q (q (q (w 0xa5447640a195b2 0x54e17e81430ff2 0xd8434f8341154d 0x270c19881d18d1a) (w 0x230442a883911b2 0x28436e86e702a6 0x67c0d481b3036a 0x54e042804d0302)) (q (w 0x4a212ac7690e49 0x3544b542738202 0x4044ca812906b3 0x2cf422888550fee) (w 0x23143e087e70c3e 0x58c0118a0e8707 0x20e44d78129025e 0x1ac41918331097e))) (q (q (w 0xe0c3ed87d90d66 0x1a7c462866b0b8e 0x2b4403483488707 0x21540728501025e) (w 0x1a344628101141e 0x25f40c783408693 0x25ac1ad83310fee 0x4b40b489af01aa)) (q (w 0x233c2f883490252 0x231c1c188cd0f8a 0x1a3434f82930af2 0x231446c88d51426) (w 0x1bac0a9804d1182 0x21405086e70dba 0x283c0728b3482d3 0x4b21a4c8dd01f6)))) (q (q (q (w 0x1fe41a4812906b2 0x50c46e88ed052a 0x1bac373816905fa 0x28604281530142) (w 0x19443298b1107a9 0x2a3a0a9c6970d36 0x35410241698212 0x4b458c856d05ee)) (q (w 0x54c0b485230252 0x83446288c90212 0x8160508085009a 0x4b414a83590ff1) (w 0x1b9c29188ed0252 0x2374084815302d2 0x81417e8a870286 0x2b6c0508085041a))) (q (q (w 0xc3c46b4085810a 0xc0c41740a1902e 0x2860508143860a 0x28440b830915b9) (w 0x29120a9c04d010a 0x2840a982fd0606 0x21e2042c04d010a 0xc1417e88a115b6)) (q (w 0x136026808510ea 0x2122042c69f154d 0x2102050c9570662 0xb9a0a9c9270662) (w 0x197c2ef85d71462 0x13844cc816108ea 0x15542f4420581ce 0x197c20c82e714d6))))) (q (q (q (q (w 0x13844cc816108ea 0x16f423a434981ce 0x81407384e10692 0x2ce45978990840b) (w 0xd66280896e8693 0x966016825903e1 0x9ea1c1c02f12e9 0x71c12c404f809e)) (q (w 0x9ee2e186aa84b3 0xf4a1dac5bf0c19 0xeb429d43d38752 0xf461d483d088cb) (w 0x82a1dfc3a7077d 0x16fc305420b8392 0x147e2de85e6895f 0x17aa29dc5bd0bd1))) (q (q (w 0x16f42f6456d8b7a 0x7c60e381f08b7b 0x296a0fac1c703e9 0x19dc51f45e78cee) (w 0x17ae0e389e68bd3 0x1b322dfc5bf0f61 0x16e42ea45ed81be 0x7e60e081f88bab)) (q (w 0x7621e4c3a10791 0xe7c1db41d9837e 0x17fe2dd85fe876f 0x29e2305c67914e1) (w 0x1a0c54f460d8cfe 0x1aae2bf8a368c4f 0x21235cc68b12f9 0x1a341ac40858d1a)))) (q (q (q (w 0x1b3611f873086b3 0x152a25bc57b096d 0xfd44bf454b8af6 0x1c3e33d89688e1b) (w 0x182238ec66b1619 0x1a2c4c646098d16 0x121e2c184868e47 0x290a392c5bb144d)) (q (w 0x15ec57f47319696 0xe37d80028e67 0x10a010c7030041 0x1c5405a40438e16) (w 0x1bee39b8230816b 0x93a118c7390461 0x1d5418b424f8e82 0x1c2e3ab83168e07))) (q (q (w 0xf9218bc75b062d 0x1dfc1f247158efa 0x1cde3c183e48e6b 0x10321f2c78507c9) (w 0x1e24217440d8f0e 0x192e3e6864a885f 0x1c0a390c7e50e41 0x1f6c01047038fca)) (q (w 0x93e3ed824e8043 0x1032385c7db0e15 0x1f6c325440d8fb6 0x1c463e387108c97) (w 0x1c4a38fc7690e3d 0x1da402147138ed2 0x2d63b480b48087 0x1bea18bc769062d)))))) (q (q (q (q (q (w 0x1f4c38a46fb8fa6 0x1ce63ea87ba8e2b 0x1cd2118c7d50461 0x1f3c39547358faa) (w 0x1d063e787708e57 0x1e523aac7970ee5 0x1e5c00147578f2e 0x1cde3cb87368007)) (q (w 0x5a3acc909002d 0xeac00b43ef87de 0xe9e1d380168757 0x5a3adc87b002d) (w 0xea400b439d873a 0xeb61d680168753 0x5a1f4c3e9002d 0x22b400b43f587ea))) (q (q (w 0x1dc648080168ed3 0x5a3b9c8f5002d 0x245400b477791ba 0x1df648680168ef3) (w 0x5a3bfc8f9002d 0x207400b4783920a 0x1e1e47e80168f0b 0x5a3c4c8c5002d)) (q (w 0x541fc4017907e 0x1e4643f83f8802b 0xfe2005c00b07f1 0x22643c840118022) (w 0x1d6644c875887f3 0x1d6a232c1cd08c9 0x21f41ce475b837a 0xeb60e683ac873b)))) (q (q (q (w 0x1da23c8c67714d1 0x223c3b8476990e2 0x1e5644187728ee3 0x1de23bbc8790eed) (w 0x22743be4779914a 0x1dfe443877e8efb 0x1e123c1c8930f05 0x222c3c347859026)) (q (w 0x1e2643a87888f0f 0xbe200bc835002d 0x1a2c25b4797948e 0x152e345854a896f) (w 0x1dda386c3eb0e19 0x7c23d0c10501f6 0x1ec61738a6b004e 0x2c008801513d1))) (q (q (w 0x3ec1d347bb92be 0x3ec4f447c7820a 0x19ac58547cd820a 0x1f4610085748f9f) (w 0x1f4e29d825f0d8d 0x11dc0b084190cae 0x1f5627084750cf6 0x7d215cc2750571)) (q (w 0xb14173425184a2 0xebc23c47d983ca 0x35407287688fb7 0xa5c2e387668fc7) (w 0x92c20289c88fcb 0x1fe62a185450b72 0x207646383c5119d 0xec403d84490819))))) (q (q (q (q (w 0x233a206c5d1099a 0xb9a224c8d50be2 0x20fe160883583c6 0x21ee19683311071) (w 0x21fe50081ff0755 0x14aa3e9c7d30d85 0x11b41d3489388aa 0x23160b089ab115b)) (q (w 0x237633386691199 0x23d646385931199 0x25dc35d8aa10f9d 0x1f942e387c10f4e) (w 0x2c240b948f98cd6 0x23f60b9809302de 0x240608280fb0ed1 0x241608280fb0f11))) (q (q (w 0x242649182970ff9 0xe5c15082a905d1 0xdac1cc42e98736 0xba42b582a1121b) (w 0x9d413f80a49223 0xb0c01882e2922b 0x2bf42a146cd8d9a 0x25a633587a712ee)) (q (w 0xb0e16186cd05c9 0xaa615482a10485 0x123a4b5c4f713fd 0x43406249758cae) (w 0xdb417a410d88e2 0xb044c6c11512ff 0x271e35486c69333 0xefa4e7c41b0115)))) (q (q (q (w 0x3b423b49e7806a 0x27fe077847693f3 0x2c00880150eed 0x281e29b8a06941f) (w 0x2232511c3630da5 0x289e0df81c50a86 0x244c518c5c70a81 0x28de1cf83a511fe)) (q (w 0xefa51fc69f0f9d 0x1ad220dc41b005e 0x171c5244a418d42 0x45c5714a438cd6) (w 0x99c13486d0948b 0xedc37e876c84cf 0x29023b6c39f003a 0xfc2b34325864a))) (q (q (w 0x9a41328b36807f 0x19f41a389e49483 0xf601e803e948f 0x150201fc3fd076d) (w 0xd1c52d43b78a6e 0x11a423d4a538cfa 0x299653286b294d3 0x1dc2538c035074d)) (q (w 0x29e600580150022 0x1b4a53dc687166d 0x71c5384a7f86b6 0x2a7e08a82fa94e3) (w 0x283a550c4f50921 0xf045504a0f91d6 0x2a9e35286d09543 0x2ae623c841709e5))))))) (q (q (q (q (q (q (w 0x15ca161c2c30485 0x1dfa301c603040e 0x24c400a800b0022 0x2b16522848c9577) (w 0x1b52161ca390585 0x188436ac6d70c72 0xd1407689e48daf 0x28442a04ae18d06)) (q (w 0x17441fe86b115c7 0x105c1df4ae78cd6 0x36c575c47708f2 0x1e440f84af5800e) (w 0x1b1257ec67714b6 0x2ba457e4aff8bbe 0xefa580c2eb1682 0x11dc23c84170016))) (q (q (w 0x13ec27b8780960f 0x16562cc859489ef 0x17a4584ca7108f1 0x2c3607785e89617) (w 0x90a22fc43108bd 0xb8a151c2ab0546 0x123a155c1cb038e 0x3bc00b4b11879e)) (q (w 0xd14170401781da 0x5e06d80169637 0x16da232c5c108c9 0x186a244c48910b6) (w 0xd3c2a18b37041e 0x2cd623883aa965f 0x2c4a59cc3731389 0x96405780a7012e)))) (q (q (q (w 0xec42e88540812f 0x128c49240a78cd6 0x10641df4b41894a 0xf2602083c8969f) (w 0x109621384250ac5 0x1aca5a9c1fb05e5 0x12544574b55865a 0x2d66374869a96af)) (q (w 0xb925adc4a1115d 0x1a7c4c44b5d81be 0x1a7c54d4b5f8be2 0x269254dc68b0be2) (w 0x19d423c4b618dba 0x171c34f8aaa96c7 0x27ce28e89f29557 0x1aa45a5837505e9))) (q (q (w 0x26dc1724b658582 0x2d9e33e82c10596 0x4245b4c49b1161 0x28e436e88bd1696) (w 0x81443888b916ce 0x816457867d10e2 0x1b0a5b3c78d1201 0x15ac1cb4b6b8bae)) (q (w 0x2db6080836d0432 0x4b4247804b0fc5 0x2dbe08484690252 0x144c1f5870d08c1) (w 0x14cc297843316de 0xa8c4864b7189c2 0x2dce4c8833d0ad6 0x1b944888b6d16e1))))) (q (q (q (q (w 0x22f418088a9036a 0x22e410288a716c2 0x2404175420590e2 0x1a041608a9903de) (w 0x137c2de8afa96db 0x23e40b088bb0a4e 0x4142c980350416 0xbac17988b503e2)) (q (w 0xd5c15a823b16da 0x29ac54c82e505ce 0x229c4db82c10d06 0x6cc3fa88af0602) (w 0x20dc0da88a90662 0xad610288bf0352 0xad615a8ad91179 0x22dc293c7c51169))) (q (q (w 0x26044bb86b90f9e 0xa5c1c0875d0ebe 0x1b9c45d869f06c2 0x2dc601a81f095f7) (w 0x1a0c0b08a6b05ce 0x229c16089b716da 0x14a457d88bd0602 0x1fd44548331056a)) (q (w 0x6cc0da8853106e 0x22fc0c0819f0352 0x1ec409742b5840a 0xb0445389b70d06) (w 0x24040944b75914e 0x229c16080df03de 0x2ddc4db8b6c96ef 0x81418088a716ea)))) (q (q (q (w 0x2d9a5bac377056a 0x19dc4db81290582 0x1243f149b7914e 0x2aaa5b3c90105ee) (w 0x1f142bb88b50bde 0x1ae42f88aca96ef 0x22c43468b77116e 0x123c1ad8451052e)) (q (w 0x18c02582f90fea 0x197c16487690092 0x1a7c45d8b670cba 0x1a5c34c86e70af2) (w 0x4a409686751202 0x2bec56c4b679202 0x2bee03487f50316 0x2bec5bbc0e5025d))) (q (q (w 0x2d9c58c810110a6 0x2dd445e89b7065a 0xad410288bf115e 0x26de0848128840b) (w 0x142457dc04b07a5 0x269a5b3c48d091e 0x2da445e49a78206 0x2b6c15a8b6f115e)) (q (w 0x22c2102c2051152 0x2da65b782b596ae 0x22c25b7c2051166 0x2d5c4594b75892e) (w 0x25e428c4b57840a 0xcd422986b512f3 0x22fc45d866d0d3e 0x1b7c37488370fea)))))) (q (q (q (q (q (w 0x2de60c081a70362 0x2dee17b80490255 0x12c400a4b7d9202 0x123402583a9086e) (w 0x105c480812b091e 0x22c44ed846916c6 0x19d443888b916ae 0x40c27e88529203)) (q (w 0x8144598469091a 0x8144598a8309ea 0x171c57186ba9507 0x4aa571c66f065a) (w 0x11a45b180290212 0x24064808b571162 0x9d4054862308bd 0x6ec1ba83eb0116))) (q (q (w 0xbe40bc851115d2 0xf3402b8051058e 0x2d5e247848d1606 0x22cc5bc8a13056a) (w 0x2dbc08e8123040a 0x240407087e301ca 0x2de423482b496f3 0x2de610288b315b2)) (q (w 0xad45abc46916ad 0x22cc50986970dbe 0x2de426588bf0cea 0x47409182051166) (w 0x20dc3f180e516de 0x48e541890101c2 0x2dd215ac1090919 0x1c143f347e38212)))) (q (q (q (w 0x132c19a896f0d3e 0x48c5ad88bc8e0b 0x2dca091c2051166 0x1a409749018dc6) (w 0x19c436f86969507 0x2dbe36d869696b7 0xa5c23e4b758ce2 0x424500848e88fb)) (q (w 0x2dfe21b83d296f3 0x1a040f84b81891a 0xb1405f85ed02be 0x11c2b782e10ed2) (w 0x69c50683450252 0x2e04247415f81be 0x4b25c1c4710adf 0x2e16031819b01fe))) (q (q (w 0xf0e2f983c30ac5 0x13f45c3c5f10da9 0x41c0964b8986c2 0x2e3625088bc9717) (w 0x22e451c87e31695 0x22f410288b310e2 0x48c45386830d2e 0x96c2aa8b708fc7)) (q (w 0x196432f86c50c4e 0x39c3f182e505c2 0x155609188a70d06 0x229c0edc68303b5) (w 0x2df453847e38246 0x197c23682e7006a 0x1f8c36089ab02c2 0x229c34180e70aaa))))) (q (q (q (q (w 0x154c0f845558246 0x284435d47e3806a 0x2a42d18b128d77 0x140dd804f0416) (w 0x1ec40f88aa905e6 0xf9c208841d0476 0x13cc1ab8b6d1532 0x189c0b0846b02ba)) (q (w 0x22cc5098b690fc6 0xb0453582e705ca 0x81437880e70d06 0x1bc62aa8123114e) (w 0x1e3409780470ed1 0x11b417283910252 0x2c4e34180e70cbe 0x29ac330854d03e1))) (q (q (w 0x11c097454d85ce 0x2db61c88b698252 0xb822a6c2c10a99 0xa401a812f0722) (w 0x105c27984b50a9a 0x57c58986271356 0x1a0c07382050de2 0x57e2aa8123114e)) (q (w 0x2e322a6c1030251 0x229c341815f0d2e 0x22bc10288b30246 0x57e53581f08247) (w 0x1a0c172420585ce 0x15c451585728aab 0x2c4e1b98aa88de3 0x37606e80690249)))) (q (q (q (w 0x22ba5b8c68d12dd 0x2df609188150946 0x1da25a1c2811685 0x276a41bc83701ae) (w 0x1da25c6cad90d82 0xbaa5c7c0ef01b6 0x82a0f4c2c103d2 0x14c3b44b9180a6)) (q (w 0x2e4e17a82f3016e 0x28c2563c68b158d 0x1862518c5370cd6 0x2e562f88ac71376) (w 0x22ba5c9cb9313c9 0x2e5e0918815094e 0x22cc5cb8ad71179 0x2b6c4594b9796fa))) (q (q (w 0x229c18388bd16fa 0x2e5e0918815172e 0x2e4a488c1b71221 0x229c33b82c10f22) (w 0x22a418688bd05fe 0x2e4e0918815172e 0x22f417f8ac1114d 0x20545cb88a9061a)) (q (w 0x14940b04b998246 0x17a43d8809714e2 0x214c5c781a10216 0x1b9c33b82c1167a) (w 0x2e6436e88bf0d3e 0x7a41758b7d1166 0xc3445e82ff114e 0x48c40a8b971152)))))))) (q (q (q (q (q (q (q (w 0x2e3c2348b0a812f 0x22f417f88a70cee 0x20545cb88a9061a 0x25c458810f0246) (w 0x26041a787e50fea 0x163c3e787d70fbe 0x1a7c37388bb0a7a 0xbac5cc86dd117e)) (q (w 0x7a44578b930646 0xc3445e82ff114e 0x48c40a8b971152 0x82c2938b7d1166) (w 0x229c16082f303d2 0x22a418688bd05fe 0x25e0918815172e 0x121a292c0e903dd))) (q (q (w 0x22c442983610a02 0x14943b4810f0216 0x22dc2a588b5115e 0x8cc11d820706ae) (w 0x2e4c0fb8323012e 0xb0417581e905e6 0x1b9c45d82ff114e 0x22f45cc86dd117e)) (q (w 0x20545cb88a9061a 0x25e5be88b30246 0x2d24087849d1161 0x22e4292876901ae) (w 0x19dc45782c110e2 0xc3445e82ff114e 0x48c40a8b971152 0x35c5c78a9881af)))) (q (q (q (w 0xbfc45386770582 0xc3445e8b990dba 0x48c40a8b971152 0x35e04b8b7d1166) (w 0x22ba243c117157d 0x14960918815093a 0x2c0c29284871161 0xbfc45382c101ae)) (q (w 0x48c40a8b971152 0x12442858b0081af 0x14961608b03022e 0x22dc2a5837f096d) (w 0x1b9c45d81f70412 0x22f45cc86dd117e 0x20545cb88a9061a 0x22d45be88b30246))) (q (q (w 0x288457e452781ae 0x4444298ae9010a 0x1494458852705ee 0x1a7c17f88a70582) (w 0x22d42e3866b012e 0x22fc37388bb01ae 0xc3445e8b990dba 0x48c40a8b971152)) (q (w 0x292292cb7d1166 0x1fc3c8802504a6 0x5dc121876914d6 0xdc459c810b02f6) (w 0x149416088711172 0x1f7c1a787e50fea 0x1ae445b88af0b1e 0xd6c34f87d71302))))) (q (q (q (q (w 0xbfc4538677012e 0x1b7445f80d7116a 0x22cc5cc86e71176 0x22a418688bd16fa) (w 0x1fe0918815172e 0x3a403e87b11229 0xdd41ab8769035a 0x2bf44588319021e)) (q (w 0x1fc4298ae9010a 0x22bc2c787e50fea 0x1f5c3ef8981069e 0xbfc45386770582) (w 0x1b7445f86e71176 0x22a418688bd1732 0x22cc0918815172e 0x35c45a809716fa))) (q (q (w 0x20dc172407d8a4a 0xb0419183310f22 0x22fc17f88a70cee 0xc3445e8b990dba) (w 0x48c40a8b971152 0x1fe2928b7d1166 0x1acc03e8b8f1691 0x19ac2e3852500fe)) (q (w 0x22fc34f80d7116a 0x2e6437386dd1176 0xc3445388bd0cee 0x22cc5cb88a905fe) (w 0x22e4091881516fa 0x15ec2a1407d90e2 0x11a4584407f8a6e 0x1bac2974097821e)))) (q (q (q (w 0x11cc019847681af 0x35a091c67501d3 0x1b451440d7836a 0x5ee2d383d282ef) (w 0x2e607280b90739 0x5120d6c1e505c1 0x2c1ce4087810e 0x1a043ec4145802a)) (q (w 0x149e0ce81288a4b 0x1b2a3fac34d0d8d 0x53a40ac67b09de 0x115c29848378cf6) (w 0x123421b848e90a7 0x123c21b851090e3 0x11dc20b84789153 0x22de55c8476916b))) (q (q (w 0x4a245ec2b1015d 0x19dc1724915834e 0x28a631085629443 0xe941d085f10d72) (w 0x2bf602688aa9573 0x28de47f866b146d 0x2b1a584c32d0f9d 0xe941d085f11452)) (q (w 0x1542464a298d3e 0x2c2e23480558916 0x123a59cc5d70ab1 0x16a434d4b7d80a6) (w 0x2e4e2808a28971f 0x2a2a5cbc0670459 0x11a4545c67b01c2 0x2dae33c8b6a9733)))))) (q (q (q (q (q (w 0x1b225cdc6570d8d 0x6d42974b25964a 0x11c40624b9d8dca 0x2e7e07e80d3058a) (w 0x5125d0c46d08ed 0x4ba0a2c9070022 0x14240a24ba38366 0x1541d44ba58a0a)) (q (w 0x2ea632b86c2974f 0x19ec207841308e6 0x2eb60cf85129757 0x18725d7c57b140d) (w 0xe725d8c29708a2 0x16bc34d4bb381aa 0x244a5dbc6e7176b 0x12544794a37946e))) (q (q (w 0x20f406f81289773 0x2ef60728bb29777 0x2efe33a80e113b5 0xe72302c6050c51) (w 0x122a5e0c06700da 0x19ec4ed4bc387a6 0x2f1e07389da978b 0x16da5e4c46f0919)) (q (w 0xf2c2ad839d03ce 0x194432d8471079a 0x42443e848d0922 0x2f2e25088fa879b) (w 0x243c1e68bcd974a 0x12321e6c8f314c2 0xf340a2846f179a 0x424530890f11e6)))) (q (q (q (w 0x11cc26f8bca879b 0xf345e5c4690cfe 0xf364798a61121e 0x1f6634080d30fb1) (w 0x2d9a5e6c2c905ed 0xb2423882f70402 0x8aa5e0c1091782 0x126c4794bcf8402)) (q (w 0xf361e68bd191ee 0xf361e68a61121d 0x2f4e5b08bb911f5 0x21625bdc10516f5) (w 0x2dec2db81011726 0x23dc3478bd31226 0x21f45b1865f08d2 0xa4c1c04bd59206))) (q (q (w 0xe3419a831d11b6 0x4b448987b90302 0xd6c3478bd30ace 0x2f5e47b81f70092) (w 0x197c2348a0105ea 0x2f6608283a50742 0xbd417b83d517ad 0x240c45583a50742)) (q (w 0x125447d4bd7820a 0xb625edc8f30a52 0x1dd438389fd155a 0x1fec22883e10ef6) (w 0x2f6c096805900c6 0xe941cf83a10d1e 0xe7e336810511e6 0x4b417c838d16ad))))) (q (q (q (q (w 0x12c02b851b0eeb 0x1dee08284871616 0x2f4c4898335073d 0x2f5c15d877b11ee) (w 0x230c41e8bd908e6 0x39407380e1073a 0x15e45ea80c701aa 0x242c48188ab0d2e)) (q (w 0x19cc2d485ad0f8a 0x10dc0a2439f879a 0x11cc247848d0962 0x243c08484691796) (w 0x243c5e888f3073e 0x236a1cfc67f073e 0x19c453643cd8602 0x20f625088f28ff7))) (q (q (w 0xf4a455c4b10a21 0x5e40964aad80ae 0x2c0c0248b010922 0x4242d9820b0dd2) (w 0x2ef2176c27905da 0x11cc07280e10ef6 0x2b64509846908f2 0x20f4487877b8cea)) (q (w 0x230a5dccbb911ee 0xcc4080819f1776 0x2143e78859065a 0x1e943d589810fbe) (w 0x242c46d869f146e 0x1a6437386eb0af2 0x244c1cf88ff0d2e 0x23dc5dc88fb16c2)))) (q (q (q (w 0x2ef21cfc6750ef6 0x1dee096812f020a 0x243a1e6c1b50799 0xbd25ddc39f0602) (w 0x12c5d94bcb8cbe 0x4242478b190252 0x23cc24d88f708d2 0x2eec46d81b50ef6)) (q (w 0xe7c4878bb911f6 0x138433d8472873f 0x2ece10082f68ef7 0x2eee073868305cd) (w 0x2eec0f18b7b0739 0xb04073862708da 0x23ec57e839f1186 0x6d45a4439d9772))) (q (q (w 0x2eec01a87c70252 0x241c43e80e70d06 0x4aa1cfc2c1073a 0x1ca019c0290066) (w 0x4ac09481b31782 0x2ef41ce81090066 0x230c1e6812c920f 0x12c5bc43cd8212)) (q (w 0x241c1e68afd8092 0x23ea1cfcbd1073e 0x14421cfc39f107a 0x15c3ba43cd87d6) (w 0x2b645de80e115fa 0x123c1ce80331426 0xe7c487810908d2 0x23ec479849511ee))))))) (q (q (q (q (w 0x22d425881448eeb 0x123c21b877513b6 0x42433a8469091a 0x23ec479849511ee) (w 0x2ef20a2c39f121e 0x148c45a812d0096 0x11a4246848f174a 0xe7c487867515b2)) (q (w 0x28da3bac109028a 0x21641de8085154a 0xe7443e81010f8e 0x1dd447b8b611226) (w 0x1b9c4858a130af2 0x51456c86eb11b6 0x231241ec39f121e 0x12fc10488c3135e))) (q (q (w 0x240c17b832d0662 0x281c15d86b30d62 0x1eac4fe87090fbe 0x28dc33585c70f4a) (w 0xe8c43e83a111fe 0x242c5098579074a 0x2b6437588db0dce 0x1a7c3ba88f70d1a)) (q (w 0xcc0a28b611226 0xe741cf890f107a 0x4a402480b8873b 0x67c4ca817f05f2) (w 0x2ae427a885906b6 0x1f144818a291726 0x1a3434f883d073a 0x284c37385791216)))) (q (w 0x244c3ba88f715b2 0xe7c487814516c2 0x5162d78a128173 0x1ca0bfc6e915b1) (w 0x4ac0948afd0362 0x39d8066 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,99515802632220),(16,126033025614159698469126149),(25,108312164221061),(30,108203214755541699262603271),(31,1459210814321369092),(33,130868802688602808906743815),(38,1843241),(39,113260906135695),(42,122060220809351),(46,12148039833),(62,1376296),(63,107598678099293235598630948),(66,1720443782971269151),(67,4462669916623847844076646281920645),(75,9002979472609989787782),(76,136905574195425),(80,9298194926832661831741),(83,107599010100150317097787465),(90,130869245464505973024653331),(92,1253443),(94,9224471039420614746259),(107,9187491980684071280793),(110,5903665252851260727429),(116,134155184259205),(134,7932901679850289528979),(145,136903963328645),(161,136349642825769),(162,16712081577),(167,1139544861244539028),(169,1134992872836702269),(171,837758051981418645),(175,604183654621506695800311414916),(176,14765555860),(179,703178657696796512912113115156),(180,14899929241),(181,5760439563852157033776580529463316),(187,761196308493181061),(189,9187528000683587739782),(191,16712081601),(200,106389051217826614903808017),(214,1031427680908943508),(232,37782141889192951520952351),(236,10773132750418941878276),(237,12617949337),(244,12752167047),(247,1031423832416747653),(248,1026915284316102788),(249,98964167385140),(250,1026919682631049348),(252,1324083581899038726),(258,73752887527039391577047172),(261,1035923583082487942),(267,136349643374679),(268,1153027619224289430),(280,14499618255385133416482),(295,126034501461787381667758092),(296,1026919682966593668),(298,3547423),(300,125355601207437),(307,1720442135784071215),(313,87971601784980),(317,138555311210682),(323,302093037066762025235068084265),(337,8892384591956164354210),(340,8633945523490613641361),(341,134153036538019),(346,122060220809369),(348,8855301951524280041616),(353,5132053815193616860833425233608866),(368,103366241058964),(372,77379886400860856299815057),(373,12752167062),(374,349851650142464504932508389413376065069209),(395,130870721258093759498174490),(398,3547457),(402,14020088509750529499195),(413,8633945525139679756445),(415,8633927506343123763357),(416,14130498728526183006240),(420,77380144839928223009882272),(423,3481969),(428,1720443782971244575),(436,8633945526239057166495),(439,869282149525799048),(449,108313439240333),(462,64987031690738457031917716),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(474,131407076245678),(475,107598678076773038438522948),(479,125358017388676),(481,886400735609443500039458119753),(484,12027664488512367419431),(486,1008928925903593630),(488,117661570228358),(489,126457663250566),(490,8486470663286946070681),(498,15053020595190753755202),(500,923326993851793540),(503,932334193106534532),(506,986377388634980484),(508,119860593524899),(518,126035128835749417312296977),(525,15302434957),(530,108203214755541699263078479),(535,126941269766614630185615374),(544,1080943080238358569),(548,1080990366486618164),(559,1080987069898653895),(562,15436906723),(570,1153060608667254932),(574,96718234826097955610812433),(579,14430027911),(580,8486470663838111170694),(599,131957436039342),(603,4612194981816907989030),(635,14610298741271156064322),(655,1135039063399366860),(658,1031423831812767891),(659,869282149525799060),(669,1080994217999302828),(677,4612194981816908087334),(678,968361891486441620),(682,103366241173652),(693,9335106449725394895010),(694,1135039063399170220),(695,1035946125889290374),(708,136349643104280),(714,1080989261941514281),(731,8486452625797618516102),(734,1135037413527748780),(735,131957435981998),(746,13429788193594314162220),(755,136901815607460),(756,136901345706132),(757,1053947328648847525),(758,9002880402216092672153),(767,13503521126143398363182),(769,1085495069049110703),(770,77380144848956864486310063),(772,279805582186631672750512873504),(773,9335097462319832473764),(774,1044961022799282309),(784,3137895),(787,115461875736729),(790,5192920853161189796119410466226348),(794,752189108969980039),(805,126035018231867610875183154),(853,13208332683068834390054),(859,1711436585126035516),(860,1720442135448969278),(861,13171538282360964087868),(868,1153060608667254972),(870,73752887558569537643544725),(874,210014103650366),(875,197369719930942),(888,1121527164670107874),(891,14647012050793696116740),(892,1153027620096827559),(893,14352044302795457003554),(894,15089733908562725355524),(895,7748447747163028619411),(896,1153060608667295932),(897,124826092160020613624643610),(898,309520677413105226231113490461),(899,3547445),(900,124826092412252981700476978),(901,126035017979635242799349786),(902,1153060609002799323),(903,626473226892776309469433274421),(904,3481873),(905,3547409),(906,14352044320389790793794),(908,3186971),(909,3416349),(910,2535603290470878943056945564057636),(911,3547421),(912,3383583),(913,279805582186631672750512930848),(914,274853821881965740856030101538),(917,3252519),(919,1071984270167023814),(920,73753108887959479394680980),(921,2535603293493525574025291447631910),(922,14499618272979467206722),(923,14942340130748496445506),(924,3219821),(925,14610298719827390726178),(926,14905446625006743552034),(927,15089914065743839068194),(928,3252551),(932,3416373),(933,11946737727),(936,3189150858733221330172583010611119795462086660),(938,3318087),(939,3318109),(940,129202415255684),(941,80273342496803),(947,111225344855152481691631633),(948,756685010740740136),(950,22972247214591635890520070),(952,1026900988382969956),(953,729663412976517192),(955,864771401797632064),(956,1134987379439861884),(957,139103322128580),(958,1080944183911415920),(959,963850593599782998),(960,14610298737421724516418),(961,1035908187637710950),(962,684627416702812184),(963,1008886589873487968),(964,810728206269186100),(966,9002826357370088792197),(967,2941271),(968,136901815607429),(970,80273342496840),(971,1053969319149797526),(975,3514721),(976,864775251229179968),(979,3416421),(980,3449189),(981,3481957),(984,73752887527039391577047177),(986,3449191),(987,3481959),(989,1117012568181407864),(993,13171484235866900856880),(994,16711999717),(995,887298197302730884),(997,5645379301272462032926),(998,1116976830361927800),(999,14020088513050473963580),(1000,1044962122311188649),(1001,633901773896676373164203933900),(1002,9445872508401713160340),(1004,1031423831812808851),(1005,134154512662597),(1009,1049447026616762533),(1010,911161652015335430037306875921),(1018,77380587633871626241056925),(1020,32519705015408352836630375904680141983094006906914),(1021,139104932995304),(1034,1139548160517439645),(1038,1035926876180766772),(1050,9002826357370692731013),(1051,139103322128532),(1055,1098977826223325317),(1064,711649014467035166),(1065,9445746397715132317841),(1069,1335446),(1080,118211594543254),(1085,810733703222796349),(1087,7785287196512965771396),(1097,9445818456959444811983),(1108,67708074128179038604476566),(1109,1008928926910234782),(1110,950367834143244420),(1114,134154513129620),(1115,76171329655755785660235924),(1118,72845455238512378637287560),(1122,66497598529826549673279620),(1134,125356406153333),(1146,1026919679208005684),(1148,3002106140506260349597222644973585),(1150,26125523834744210752942738446213621525698821931025),(1152,9335137997463043195040),(1154,810732055700734004),(1156,1080943080238489649),(1158,1153027619291521184),(1160,77380587561803585030471825),(1162,869281050014171284),(1204,126035128867289459990429732),(1205,1720439935351873598),(1206,846776247090651269),(1207,1720443785051881534),(1208,1135011022027219100),(1209,120956212289669),(1210,138003139313814),(1211,3416445),(1212,14056855885013754445856),(1213,1071984270166614182),(1214,14093861976347406819390),(1215,106114818760854),(1216,3383679),(1217,3137917),(1218,37783211921961260960677919),(1219,3121521),(1220,2535603292889062664220725840937040),(1221,119858781192347),(1222,118210453455007),(1223,134702322122872),(1224,77380144839928223479644320),(1225,1157562001754161216),(1226,1013397337601654920),(1227,108203214782563847118823494),(1228,118210453479583),(1229,869283249036984350),(1230,8597047495454515265576),(1231,14130642861308592652320),(1232,15347983837391013412896),(1233,1720443785052012638),(1234,17181942009),(1235,1013428127752511641),(1236,1720443785052012606),(1237,120960373399705),(1238,3121511),(1239,84122639171612),(1240,12986944727638753280032),(1241,70729281728435107755532450),(1242,1098981675319574661),(1243,118208238657684),(1244,84122639335476),(1245,3137905),(1246,3023207),(1247,13245271212161470431280),(1248,136905640345652),(1249,1080943079768596521),(1250,127006345150639),(1251,9445872510600199241915),(1252,2150158270771006118241827568320546),(1253,97867877499015),(1254,134153036538003),(1255,887303695062114436),(1256,9445818439365111021737),(1257,11946606655),(1258,9445872513898734166197),(1259,134704604430486),(1260,1121523864994103446),(1261,134155184300180),(1262,104464947265671),(1263,12751913107),(1264,5866771764703841648776),(1265,139102315061396),(1266,134153036538004),(1267,125358017388709),(1268,1116972980930379896),(1269,9445872508950931939516),(1270,104465350074518),(1271,6641553030194527731764),(1272,7895931627206777421888),(1273,76473782561664169179316385),(1274,127554691555464),(1275,8301741982433502462088),(1276,1098999269451800733),(1277,136904768757953),(1278,3383655),(1279,1098999269451800709),(1280,14161330326),(1281,1720439935150309427),(1282,9445872500154973159629),(1284,9445872513899808129203),(1285,9445818439365110866080),(1286,869294244422164616),(1287,981897982156210240),(1288,3121509),(1289,2040040),(1290,114852565098911131708653597),(1291,77682671352606235182931997),(1292,7895855029177391915049),(1293,1711436585662906428),(1294,1711436585663037500),(1295,14020520860264573075516),(1296,1121499673456427156),(1297,14093861976346131390495),(1298,77379886400854259230048413),(1299,13135108664975164244003),(1301,136904701436071),(1302,3449175),(1303,3449161),(1304,107599010140684363347304516),(1305,1099004215777730733),(1306,5111771407403575510474127448834244),(1308,9335106447525834768546),(1309,127005539614855),(1310,107598936367221066481573924),(1311,1711436585461653564),(1312,108203214755541699464142895),(1313,1711436585461653596),(1314,1117010915222388856),(1315,139101174407316),(1316,1711436585663037532),(1317,855767502150860824),(1318,9482747984900207149248),(1319,77380144839928221734797469),(1320,140754200363237),(1321,139101174407332),(1322,1080989263283986504),(1323,117658348167263),(1324,114852565098911131373248581),(1325,134153036538020),(1326,15772049460),(1327,636376444237482486235549663284),(1328,16712007909),(1329,1720480069204230254),(1330,7708197100478817945883887129886780),(1331,8633945525140149616802),(1332,1098999269787467924),(1333,1098977826827509908),(1334,1139547611298930920),(1335,79172421296209),(1336,108312969494662),(1337,963862685005914137),(1338,134154512211989),(1339,118210788769939),(1340,8634103167071704154212),(1341,108203325463028289376133158),(1342,62870636653085369849487502),(1343,1720480069204230238),(1344,125908846542981),(1345,720660062952104069),(1346,137455329886355),(1347,963875884648546357),(1348,62870046267194771252543621),(1349,139102315061401),(1350,114852565098911132782731356),(1351,14899929238),(1352,136905372786913),(1353,114852565098911132782338093),(1354,96718234826099057001496593),(1355,16712007861),(1356,623995531359238162279860240532),(1357,37783101313563761341874224),(1358,9003056068993060806820),(1359,968378385436033183),(1360,118207567093831),(1361,134154848600212),(1362,3137893),(1363,1720439936224051259),(1364,104465551319193),(1365,309520677302483314084187455536),(1366,126457663250599),(1367,136905574064321),(1368,14430027923),(1369,1071984270167023782),(1370,963859941059395735),(1371,108203399286036679835312198),(1373,981902380337037398),(1374,963875878273024025),(1375,14430027926),(1376,17181909173),(1377,1098993768873492613),(1378,9150584977888807780472),(1379,1720442135448969310),(1380,17613853160286055090968586459025743899),(1381,14130714927699528908848),(1382,136347495620633),(1383,2535603292889062655211326757535792),(1384,309520677302483314083717840944),(1385,136353804124185),(1386,124806717800596),(1387,136904298733749),(1388,2097401),(1389,16711950529),(1390,1121520014353498164),(1391,105558955261977),(1392,12953493661),(1393,2535581006341135292622127065735221),(1394,1121530463808979169),(1395,309521885896220999690805190733),(1396,105565935476894),(1397,1099003667498041476),(1398,963857191877664901),(1399,16443228326),(1400,13171538285660035973180),(1401,9445746393866908729503),(1402,1099003667498311827),(1403,1013428127752904902),(1404,14429741209),(1405,126457663250569),(1406,118207768764551),(1407,77380587633871627650302125),(1408,75264044851098923214028950),(1409,13356122247),(1410,9445818456958974943392),(1411,73753109099659451629682836),(1412,114852565098909482709688373),(1413,14899929223),(1414,136901345706117),(1415,8597223188074167943318),(1416,1040449725516660871),(1417,97868280225945),(1418,83571004596248),(1419,117657945710616),(1420,87971199107205),(1421,869294244891959444),(1422,1098993767732551813),(1423,1013416029299327124),(1424,108203214796074646000910374),(1425,118210654806169),(1426,77380587521268440410587296),(1427,25942836127355921462632720756362311845709443399697),(1428,309520072839564499569741529136),(1429,2535588436701712380475322136920081),(1430,1153027618216861757),(1431,38825129559574344707721234465485113576522139844649),(1432,105561237151808),(1433,11141300287),(1434,968389929234120836),(1435,108203214782563847118823462),(1436,76473561187228334476247204),(1437,7895855044022208176169),(1438,1720442133703827487),(1439,864796144500588702),(1440,16643792921),(1441,16040476847),(1442,37783211921961261162004511),(1443,9298023808193663434908),(1444,73753108937509520857546900),(1445,12148138134),(1446,9482639886408683274376),(1447,130307430326404),(1448,76473819410092127646138518),(1449,104465551450281),(1450,114852565098911132446892085),(1451,349848991503894099584394204040828529205380),(1452,136905372795073),(1453,16980582593),(1454,9002857884217955819673),(1455,309520072839564499570479824976),(1456,16980582625),(1457,136903292125332),(1458,9335183010368767377558),(1459,8486515702034146181257),(1460,87971199090823),(1461,9445872513900143747292),(1462,9482495752528909729927),(1463,139104933019889),(1464,1720443783441211454),(1465,77380587593333730224390304),(1466,16980582641),(1467,87971198992517),(1468,118210788901017),(1469,97866803740807),(1470,968389381894496391),(1471,126458804101254),(1472,8486470663288355209350),(1473,1035946121862733958),(1474,87421443252359),(1475,1720437186975481918),(1476,14093821435703349223455),(1477,968361891083649159),(1478,9335174031759096914068),(1479,140754200436965),(1480,1035923583082487959),(1482,36876406948852789460844624),(1483,8560081976655523029127),(1484,139102650605721),(1485,9445872510600199430332),(1486,9335065933273747693721),(1487,968373436022988947),(1488,134155183751315),(1489,1013394038731186312),(1491,67103316034428948330987652),(1492,9445872510601273245907),(1493,1153060607593423053),(1494,68010305583082145873928345),(1495,13208400243661388685382),(1496,111225344864159680946511889),(1497,127005539770518),(1498,140754200436905),(1499,136905372737705),(1501,99517749035161),(1503,1121517267924000921),(1505,8486502191235264528518),(1506,139102986625172),(1507,1098999269787345049),(1508,122060489285782),(1509,14161526934),(1510,11141300371),(1511,1044962118485704840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696085,get4 s2696085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b21cfc0e7148d 0xb9a1d0cafd16ae 0x7941d1c2c10d02 0x12341e78b34874b) (w 0x16a453047758922 0x216613b84ae907b 0x1f4243ec29b1365 0x160c1e148db8a72)) (q (w 0x4400a87848787 0x90a47dc82b0016 0x1b1c361825f0632 0xb4011822691ff) (w 0xc401282268047 0x1a7c19a8a14805b 0x241e08484909207 0x17fa46dc5a111b5))) (q (q (w 0x127444045ff8f7a 0x45c40887bd910a 0x39c5c6490b820a 0x128c24a8811110a) (w 0x2042489c6771102 0x1d6c44081050946 0x244c3c882e5016e 0x19dc1608b611112)) (q (w 0x26ce07181ee9227 0x2d2a503c3091021 0xc8405e4a159226 0x804121875b08ca) (w 0x22540de81dd03fe 0x2d9205ec6770582 0x213c489816516b6 0x21dc36f836d0d8a)))) (q (q (q (w 0x1d6c06988110612 0x2f4161825b10de 0x1e44172891305ee 0x225450a8a3905c6) (w 0x96e1608677037a 0x17c422989bf166d 0x2e1444d87f31386 0x281c5b0888916ea)) (q (w 0x22442c0868b0382 0x21dc446886f0412 0x1b3412d8b5b06ea 0xb8c48982f7017a) (w 0x285451c82e50f22 0x19dc16081bd112a 0x21dc0738a0684b7 0x794121886f06ce))) (q (q (w 0xb94171825b03d6 0x22540de8a151472 0xbaa12dc6770582 0x21ba12dc25b1226) (w 0x3bc3ad42c38612 0x1fce05b890b0d9b 0x17a43de8117012d 0x2d4a04bc7f30cee)) (q (w 0x36c54c47bd86d6 0x225453382eb067e 0x96c33b81bd1696 0x7fc36682c1012e) (w 0xb0419f8a9905ee 0xbac12d867714ce 0x225404b8b4b037a 0x6f453388770586))))) (q (q (q (q (w 0xcfe04b8b4b112a 0x2a205ec1e50179 0xb0a0adc0ad02b6 0x1e4417182f7017a) (w 0x19dc160833f05ca 0xb0e04b82eb1696 0x22442658209002d 0x26043ef8ac70d62)) (q (w 0x13f451387a50f56 0x226c44485c70b22 0x2f443786e90dd6 0x213c172879105ee) (w 0x2234335869f06da 0x21dc1b3824303d6 0x2d2c0de82eb0586 0xcfc1718895012e))) (q (q (w 0x96c45182c10cee 0x159a04bc6770d2e 0x7140e0868f078a 0x7ae2e38542817b) (w 0xb0e427835b1551 0x1edc3f580850da2 0x7140e085f10aca 0x21ba19fc68d0d3e)) (q (w 0xbaa366c5a7009a 0x1edc08487eb14c6 0x17c419f8565110a 0x226c36688910d16) (w 0x1a5c2bc88770dce 0x7140e08a9715ae 0x25c40886770582 0xcfe12d88a30d3e)))) (q (q (q (w 0x2b1c36884fd0585 0x17c42b287b70fd6 0xb0e34581c50382 0x151423183af0c4d) (w 0x6fc0e187a70c96 0xbb417546cd838a 0xf0434b810916f2 0x1ecc05e8567110a)) (q (w 0x2234440866b0d9a 0xb0c44d85af0b52 0xb040e281c10af2 0x1a7c04b88110cee) (w 0xcfc444825b1146 0x19dc34c88910d16 0x20cc26586b08587 0x1bcc3d585ed0fbe))) (q (q (w 0x19ac2e38697144e 0x168c2cf889b111a 0x22241618a970af2 0x25c408869f067e) (w 0xb0433b825b1146 0x289c50886b0812f 0x123a12dc88d0b8e 0x128444042c38212)) (q (w 0xcfe24d888085db 0x3bc41a45ed910a 0x45c4e546cd8d06 0x41407d875a8fe7) (w 0x213e05e8880906b 0x2aca485c36b13d9 0x14740944207840e 0x11a407389ab091a)))))) (q (q (q (q (q (w 0x129c44488110212 0x25c44f88810942 0x25e04b889f0bda 0x213a2f6cafd0259) (w 0x197c173484f8af2 0x4400a875a9227 0x1b5c2b2475b8016 0x2234335825a8daf)) (q (w 0x270e27a8ac6937f 0x281e34f84f90d9d 0x284644685c7144d 0x38416c83351065) (w 0x19b40df81c3018e 0x11da50ac09710e6 0x19b433a8a1f943e 0x28544bb809710e6))) (q (q (w 0x19fc50f4a298e92 0x287e04b88730cda 0x287c44685930a89 0x19b40e281bf075e) (w 0x25dc3d3809710e6 0x28540b08749142a 0x227c35a84bf0e92 0x118c44089771452)) (q (w 0x25c439866d0c96 0x20d250fc1c3038a 0x2d8c48a812f0052 0x20cc0d3849b113e) (w 0x287c196833510ee 0x118c4408749142a 0x25c439866d0c96 0x226a41ac1c3038a)))) (q (q (q (w 0x16bc4468a270b8e 0x21cc33685790b5a 0x21bc34c8915812e 0x1e9c04b88730606) (w 0xbfc4394a1f8cea 0x19b45084a27812e 0x227a508c09710e6 0x25c4398a1f060e)) (q (w 0x21ca41ac8351022 0x20d250fc09705fa 0x118c23b48358d3e 0x1a7c4df8709097e) (w 0x1ebc3d28707142a 0x2f4448859f1422 0x7140e18a131102 0x1ecc04b88730cda))) (q (q (w 0xcfc44f8675106a 0x28a62d18a12937f 0x28a4448884f0d31 0x20d43d989bf1136) (w 0x213e19f889f0cea 0x26fe19f8a13113d 0x22442d3830310dd 0x220404b8873017a)) (q (w 0x1ecc4278811137e 0x2f619f889f106a 0x20d604b830310e5 0x2f4427c5791425) (w 0x21ba05ec33f113e 0x98429d433f85fa 0x13a43634261883e 0x222424a8880937f))))) (q (q (q (q (w 0x28de05e88a316c2 0x19ec2708b9b029d 0x291e2198532829f 0x2dcc5d5843308c1) (w 0x6d44888b9d0a66 0x298e2708895037a 0x298a559c4db08e5 0x125c4444a638dca)) (q (w 0xc1c43b881114c6 0x228c51b889f0602 0x1a3404b8873017a 0x10dc10083d2817b) (w 0x424246848f05ee 0x289c43788110fe6 0x22143288653143e 0x16bc34c4a27817a))) (q (q (w 0x21cc19f8a27146f 0x1ba45da4a27812e 0x2ae6513887714c7 0x2b5e5138b5910ed) (w 0x1a5c328865307a9 0x2b5c2d188351022 0x21dc37480bd110a 0xf5655c886f144e)) (q (w 0xebc3bd84a31111 0x1e9c48a85451146 0x17c434585650f66 0x223444088910cde) (w 0x213c50985ad0b4e 0x6fc0e0883510de 0x226c04b8873038a 0x2f4442846907aa)))) (q (q (q (w 0x151406387da8b47 0x1ecc38387a705b2 0x1a2c19585650f72 0x224443b866f0be2) (w 0x16b42d386df111a 0x6fc0e181c10d2e 0x226c04b8873038a 0x20cc2bc867507aa)) (q (w 0x2f444284691516 0x21da0dfc5a31022 0x6fc4378b5b05fa 0x22320dfc09710e6) (w 0x16b41d784bf15c6 0x2854437847908ee 0x25c43981c5143e 0x2f4442867508d2))) (q (q (w 0x226c2bc85a31022 0x70e0df88a307aa 0x1d343d58915067d 0x228c04b88730386) (w 0x1a2c59041c3837e 0x1eac508859f1122 0x7043a3874d13fa 0x15e41ea889b038a)) (q (w 0x16b4084839c8383 0x11e423b84bf04b6 0x21dc34f81c1142a 0x6fc451866d0386) (w 0x226c04b88730af2 0x221433a846907aa 0x284c2d18811017a 0x706036812e837f))))))) (q (q (q (q (q (q (w 0x227a0e1c8950eb5 0x2c920e2c1bf05da 0x11c443f425b89ca 0x6f40da848d1632) (w 0xbb605e88850212 0x58c0b0867f0835 0x2bf41f4433f88ee 0x4a409681c301aa)) (q (w 0x6d458c85090a0a 0x21dc408810905da 0xc14180830710de 0x221404b8873037a) (w 0x22240df889f017a 0x18845634097838a 0x6f61c682f8817b 0x2e440d41bf825a))) (q (q (w 0x70e33a89da8173 0x29ea0e2c683178d 0x10445d542ed8afa 0xf5634189fe873b) (w 0x1f9220dc4db0e19 0x1a0c57a459f8b1e 0x1c360068b828b47 0x23123a3c66d1205)) (q (w 0xffc573475b81ce 0x1ee6372891087ff 0x1f23edc66b14c9 0x1a2c5d747e58616) (w 0x168e23685a29023 0x1c1240dc68d140d 0x2dc53b47058cda 0x20d60ee8a529067)))) (q (q (q (w 0x58a36bc68b0dad 0x16bc3fd426184c2 0x213e23286608ff7 0x238a437c6db1581) (w 0x10643644873809a 0x22062d7869490ef 0x22d401a8553077d 0x1ec403383aa910b)) (q (w 0x1ec60e3865f004e 0x14dc444c3c50ac5 0x22464a48a78911b 0x22562ef83510d91) (w 0x226e03381ff0455 0x4a244fc0e31505 0x2eea451c0fd01a6 0x57e073868302be))) (q (q (w 0x4ba462c2c10d99 0x13cc23d4903836a 0x24461f483f5074e 0x71c07386830f62) (w 0x7f60fe82268f63 0x4aa48aca3d0f9d 0x276e0738067020a 0x1ec235dc6bb00fd)) (q (w 0xd1c462822d172e 0x4ba3d8c1e5068a 0x1ec2111c38f0446 0x39c11181e50b46) (w 0x21f40fe82428447 0x22dc48883f700ce 0xd140e5865f058a 0xb9c1a183470672))))) (q (q (q (q (w 0x2314073868305c2 0x1ec61d5891083fb 0x231434183470b46 0x14c50681e5038e) (w 0x39c0fe821d0256 0x2446073868313ca 0x27fe42184cb126d 0x4ac4ed80fb0f61)) (q (w 0xd1c1a28223044a 0x7f40e3891103b6 0x76e0738683118a 0x7f624b84a1122d) (w 0x88e229844f1245 0x14ba112c6531765 0xcbc35a4345948e 0x1ec63798ad8865f))) (q (q (w 0x149606d85250b45 0x2446023804b0921 0x27224edcacb0da9 0x15142a184050b96) (w 0x17943614405812e 0x25c3a84a078fa6 0x283604b8ac88ea3 0x1c92508c097164d)) (q (w 0x25c3fc4725812e 0x1bf604b86fc8ff3 0xa37bc0970ded 0x25c39e4003812e) (w 0x23f604b88fc8e7b 0x1cea39fc0970e7d 0x25c37d473b812e 0x8c604b82308df7)))) (q (q (q (w 0x1db24e4c0971391 0x18f45014097812e 0x19c0ff822c8c7b 0xefc4f485ab0edb) (w 0x11dc23980e901aa 0x10dc28883eb09b6 0x11a4084848f091a 0x258c4928495126a)) (q (w 0x1f4a501c67b0a2a 0x12fc1fd822d0b42 0x14644e4806f0402 0x17dc37a880912aa) (w 0xa3c14b8b890c2e 0x259c33d8a030c1e 0x14540b28377105e 0x25ac4b785bb031a))) (q (q (w 0x2e436986a50d3a 0xd8436a8269050a 0x16b44a3469d89fa 0x293434c46f58b4e) (w 0x100c2a086f50d36 0x17dc30985191392 0xa3c30a8b890c2e 0x63428a83770c1e)) (q (w 0x18fc319896b0b76 0x1b5413486d30d4a 0x255a50ac4fd06c2 0x1a6432786710de2) (w 0x212c2648518943f 0x1c94513cb99088e 0x1fe424a82471266 0x254c4a589230bf6)))))) (q (q (q (q (q (w 0x169c2d6882d12ca 0x285450985790b5e 0x1d7c1c082690d3a 0x1d3c3a487ab0f3e) (w 0x25bc36a818d0e9a 0x1a9431f863312d6 0x2e41b084fd0da6 0x13245cc884a8e9b)) (q (w 0x1c9424a85191266 0x20b44a989230446 0x8c43a180b90532 0x21223a7c2690b76) (w 0x1254264892d1732 0x209c48e85191392 0x1d3c5c486170bee 0x1a944b585bb031a))) (q (q (w 0x1b5413480b90da6 0x255a3a7c4fd06c2 0x15023fcc9651712 0x1bd448e89c90762) (w 0x16ec5c485f70c26 0x1a9431f863312d6 0xd8436a82690da6 0x184e2d3857909fa)) (q (w 0x101c20581551095 0xec449985411732 0x252c4918725092a 0x1e9c309882d12a6) (w 0x1d3c3d1879b0e3e 0x16bc2d385ad0ff2 0x25bc36a818d0af2 0x1a9431f863312d6)))) (q (q (q (w 0x2e41b084fd0da6 0x17ec4a94a3d9426 0x91c51e4a478bee 0xbf403e874d05b2) (w 0x18cc31e830105fe 0x28f61b084fd0da6 0x7544998a271391 0x254c4a585fd092a)) (q (w 0x2e42dd882d1246 0x289e52387650f3e 0x11344e485c90c3d 0x17e437a891d03aa) (w 0x1fe45238a270e46 0x15e42d785a70b5a 0x25ac4b786d50b76 0x1d3416c80b90d4a))) (q (q (w 0xc0417f82fd00fa 0x13f436986330c7a 0x28f41c08763069e 0x289e509818d06c2) (w 0x146430f84071391 0x24944a6844d03aa 0x17e42fb89550b42 0xd3c2bc85bb0e46)) (q (w 0xe043b2879f0ec6 0x15042038518947b 0x7544e483b1088e 0x24944a685fb0bfa) (w 0x258c2d285ab12aa 0x1d943d3879f147a 0x15e42dd83810ebe 0x5545cc884c947b))))) (q (q (q (q (w 0x1254203840b126a 0x1e6c38f87a70a82 0x1c941d8869d0f46 0x16ac4aa8925129a) (w 0x25ac0c689630b4a 0x20bc05c863f0c66 0x1b542bc896f12ce 0xd8427e86d30d4a)) (q (w 0x1bc10082268817 0xa5c5c4880912aa 0x28f414282470816 0x1a9431f896b0daa) (w 0x1d3416c81cf0172 0xbfc41782fd00fa 0x1b4c3198301144e 0xd840c684fd0c7a))) (q (q (w 0x3145c088328817 0x11c417a8375063e 0x24941648495126a 0x7ec10087cd13d2) (w 0xa14117822900da 0x20bc44d816506ee 0x102412689c89067 0x249422785190146)) (q (w 0x2e640dd405980b2 0x125449a8109025a 0x249404e851502ca 0x13f42fd85fd00b2) (w 0x16641780b90b76 0x25ec03687cd05ed 0x8ba04ec201179e 0x258c404806f0562)))) (q (q (q (w 0x2744aa85f100b2 0x1d8c3b287110f3e 0x259c20588330702 0xb640e78a27105e) (w 0xbfc17e807d0e9a 0x18f40c683770602 0x25ac4b786d50bde 0x13f436986a50c66)) (q (w 0x2f1449a405986c2 0x113c28c8495097e 0x2760378809124a 0x1bf2051c2d700b1) (w 0x3240b781710072 0x5c2126c0cd0296 0x249201cc16f0072 0x42449a82b1892a))) (q (q (w 0x1d943cf809d0256 0x8b204ec967018e 0x253403782010b42 0x17dc202880912aa) (w 0x16ec14b86151712 0x1a9431f863312d6 0x1b5413482850da6 0xa1450184fd06c2)) (q (w 0x20bc4b3809d0702 0x6340b287a90602 0xbfc05c805912de 0x2761b084fd0146) (w 0x1e741c083010d39 0x63417f809d0ec2 0xbf403e409d86c2 0x11dc21b88aa880b)))))))) (q (q (q (q (q (q (q (w 0x1012204c469091a 0xc39e409d813a 0x18562d6894a8817 0x1a76001872d03f1) (w 0x1a7201ec0b1007a 0x5bc0b980b30076 0x2a3a01dc561007a 0x5ba01ec4691152)) (q (w 0x1c5a058c0b10166 0x2ce067813d0e32 0xf94067c42d02e1 0x16ec264814b049a) (w 0x151c2d7861482df 0x112c20083fd1426 0x16b42a2894a849b 0xff650985790b5e))) (q (q (w 0x185c308824f0e79 0xfa127c5bb0bf2 0x1dac12783fd07be 0x109c12687150e6e) (w 0x2cc0b781490a32 0x2e42dd80010072 0x1e7c3af84fd0162 0x9343c040018eca)) (q (w 0x5bc37b8519084e 0xe605885bb019a 0x6c00e824f07f9 0x9341f287370dfa) (w 0x33a00dc5bb084e 0x1e4c38c8715027a 0x287a01fc5bb09a6 0xff42a38b890dea)))) (q (q (q (w 0x146401f8403080e 0x2c436a85ef0036 0xe41b084fd031a 0x1d7c3b2879f0002) (w 0x18fc4b5896f0daa 0xbfc05c809d0d4a 0x1b4c31980a3080a 0xd8427e818d00b2)) (q (w 0x16b42a1894a8003 0xa3c50985790b5e 0x184c50f401b8496 0x25bc36a85ef1712) (w 0x159a01cc36109fa 0x248c00183c70076 0x16bc2d3801d12a6 0xe450983fd0af2))) (q (q (w 0xe04134801b0e7a 0x18fc36a85bb0002 0xbfc05c809d0d4a 0x18cc051840505fa) (w 0x1c8405889fd0da6 0xd8427e818d00b2 0x42426d803c8003 0x125449981c30037)) (q (w 0x16bc41689651246 0x1fe200ec5151426 0xa3c50f85a70e9e 0x1b542f7860f1712) (w 0x741b084fd12de 0x1eb418e879f0702 0x25bc0c681650f5e 0x7201cc36109fa))))) (q (q (q (q (w 0x1d743cc8381142a 0xbf420280390002 0x6340b282ff0172 0x31c1b084fd12de) (w 0x1a62000c09d00b2 0x3941d4401d8b4e 0x89420483cf0592 0x42457c8b7905ee)) (q (w 0x24d44aa882f0402 0x5ec09183a08073 0x123c01fc43709b6 0x4242348a8f007a) (w 0x1bcc413892d1732 0x1a5c34c85af0b4e 0x193c34c40598cea 0x15ca04ec5a70de2))) (q (q (w 0x28e29c82010b42 0x101428a811b0071 0x2c45a0882e8163 0x164251891c8163) (w 0x2c428a8377013a 0x4346868b0d0a 0xd8427e86d50bde 0x89a000c40502ca)) (q (w 0x151204ec1f700de 0x19bc29b881107b2 0x1fa43da87e70f4e 0x3541d08a708163) (w 0x19d4091847301c2 0x11a456c81c30212 0x2c428c84bf1256 0x1fb43cf8515089a)))) (q (q (q (w 0x2c60e784950af2 0x1bcc01e83af1565 0x2b6408486750a8a 0x24cc337853708d2) (w 0x14540e780b11296 0x12542bc87e70f4e 0x123c5cc803e8163 0x4243798a8f007a)) (q (w 0x16bc499846915b2 0x1c341d083f4807f 0x4245cc8123007a 0xf656c8af908d2) (w 0x24ac3ff809d166d 0x2b6401e86f2813b 0x17c428c84bf013a 0x2c401f844d052e))) (q (q (w 0xddc24a80590d16 0x1e7c3f487b50a2a 0x16bc2bc82850fda 0x13f40b285ad0b4e) (w 0xc7420282ff0702 0x6341b080010fde 0xb6409d8096807b 0x172435282bd0e16)) (q (w 0x1ca42a185450462 0x10411381f9039e 0x17c40378b3703ee 0x14dc408828b051e) (w 0x248c484868b0cde 0xf448f891d1236 0x1ed43f387a70e0e 0xbf41c082850fd2)))))) (q (q (q (q (q (w 0x16b42d385af0af2 0x43f7831d080a 0x1e1201ec18d06c2 0x11a455884870246) (w 0xf1428c8821097e 0x20b4408844d0782 0xf44138825103e 0x13f42d785a70b5a)) (q (w 0x1fb43cf87e90f6a 0x634000840505fe 0xfe15e82d8807b 0x207a01ec03d1425) (w 0x12c5bf4059889a 0x123c246812b0abe 0x24d408484690072 0x21340708925092a))) (q (q (w 0x25e41785150e8e 0x123c246855f16fd 0x24d408484690072 0x20bc28a8925092a) (w 0xa14417876d0073 0x15141eb8566813b 0x1e9c337857f0a6e 0x2c63f487b50fce)) (q (w 0x10141c081650139 0xc7417f8301007a 0x6341b080010fde 0x24942268962813b) (w 0xfc11840b38b56 0xa642b187430076 0x151412583b307ae 0x14dc0588a410a86)))) (q (q (q (w 0x258c2d289550d16 0x95427e844d089e 0x1f9c3d387ef0e0e 0x15e44ae87e90f6a) (w 0x2494059894d0cde 0x1a8409d870a8077 0x150439c82310baa 0xf5c3a187450dee)) (q (w 0x29042b38299078e 0x89c345853703ee 0x20242d2806f12aa 0x1134227844712c6) (w 0xb3c12381d7124a 0x2534337803b039e 0x1ed43f387a70166 0x15e44ae82850fd2))) (q (q (w 0x11cc2a981f48077 0xbe4113867b15d2 0x19c08281ff10fe 0xe4006800f000a) (w 0x25c25f8967105e 0x20bc04e803b0a32 0xbf420280b9007a 0xe04142830105fe)) (q (w 0x1fb418e89770f3e 0xddc00087ef0fce 0x13f41b081650596 0x15ec36b4001831a) (w 0x4b201cc5370be2 0x1cac0fc403b80de 0x11344ed403d8e76 0x25e226861c807f))))) (q (q (q (q (w 0x1e1a04ec5ad14c1 0x24fc00a800b0022 0x11c4087848c8163 0x33e20b88768167) (w 0x4ee11680270451 0x14ca09ec6591411 0x42417a4149836a 0xf4c248416f8cbe)) (q (w 0x8ec1aa424b8eea 0xf3c2ba424d8466 0x13449f424f8406 0xa6602583d084d3) (w 0xbda134c2691171 0x41c2f643d18212 0x3ec06a812887fb 0x4b405b812e8803))) (q (q (w 0x3ec08287588813 0x109e0368b76882f 0x2aaa223c69f12f9 0x129c49044c98be2) (w 0x151e3748b8e89a7 0x2c2c2b0c4691785 0x16ee2e789c88acf 0x24822e7c4951241)) (q (w 0xf0440845d58942 0xbcc5c882f48bdb 0x184607289028bdf 0x2482213c427082d) (w 0x1bac05886138946 0xfb61fb83f307da 0xfb4269c4d312bd 0x18560db853287db)))) (q (q (q (w 0x185e3ac841713bd 0x1a7606980e30eb1 0x18d2378c04d00f9 0x354095405380a6) (w 0x424096463581fa 0x57e160815e8deb 0x3a237bc4690ef5 0x1c46270867b08d2)) (q (w 0xbe238bca010919 0x126c49047198202 0x1ca608a82f88e43 0xdd2264c57b0991) (w 0x2bbc34c472b8202 0x18c3ac473986b6 0xd8439488668e77 0x2bec093472986b6))) (q (q (w 0xb045dd4743891e 0x12410f820a8e8b 0x1d3602b8b7c843f 0x8a23a7c44d1241) (w 0x11ca3b0c543039e 0x13d42b34765877e 0xfcc490844d172a 0x1a7c4a88a130af2)) (q (w 0x1ea4597476b8b8e 0x1f5c3ee87df13fa 0x1d3c5ca47818a6e 0x1a7c509857909f2) (w 0x1d3e374895b0b8e 0x111a3cec3c51021 0x28ac17c47ad8d16 0x424288848f06da))))))) (q (q (q (q (q (q (w 0x173c498846902d2 0x1bc449f83f707e6 0x20aa2e7ca130b4e 0xfb656c85cf07da) (w 0x24c22e7c17f12b5 0x16b44a4876b0e9e 0x1bac49f8a1312a2 0x20123a7c6df12c2)) (q (w 0x2c64096870d0e76 0x2b440ce8103052a 0xfdc1f984f50a22 0x11343a788b90d16) (w 0x24fc49084951262 0x25442e785f10dd6 0x2b6436f896107da 0x16da39dca130af2))) (q (q (w 0x1c5c246849100ae 0x1254498873b0212 0x1bac49f88991242 0xfb42e78ad90e9e) (w 0xfb4309882a87db 0xfb656c86eb127e 0x1f3c30d837b0d71 0x1edc4bb87bf0fd6)) (q (w 0x17c42e387b313fa 0x384279437b8d3e 0xe822dbc47316c6 0x40c247817b000a) (w 0x11a42b38b990a22 0x125449884a31056 0xfdc1f986dd127e 0x2b6449085a707da)))) (q (q (q (w 0x18620bdca131172 0x1e9c1a7854107ae 0x1ca422387e70fd6 0x223459b893103ee) (w 0x19ac2e3837b1022 0x1a2c2f8817b12c2 0x2524490895b0a6e 0x169c2d685af12a2)) (q (w 0x23ac50985791172 0x384094417b87da 0xfce17e8a5c8743 0xfde2e585c91391) (w 0x19d423483f30cc1 0x17042e184951262 0x24840bd83ed11d6 0x40c58c877487db))) (q (q (w 0x18c09643f3833e 0x8341f68268888f 0x12fc594417b82f6 0xfb602883d284d3) (w 0x19b429b81d303d5 0x134e0bd84d283d7 0x20aa2e0c5ab0de1 0x17ec36744d389a6)) (q (w 0xd7455344fb89f6 0x1a8419386b28b87 0x130422289c8864f 0x172634f8ac6888b) (w 0x1cf22e7c2bd0e15 0xe621aec35f06ba 0x2adc35c461386da 0x1b3e07384d28d43))))) (q (q (q (q (w 0x1a72385c0eb1501 0x134c094812d00ce 0x1b41ba86168e53 0x1ca4095819f00ce) (w 0x8f62698241047a 0xb0426986cd082d 0x904367823c8483 0x1c844af423d8de2)) (q (w 0x7043ac424182f6 0x1ca445181070d3a 0x8f40da82411262 0x1d6211ec6f109a6) (w 0x2c64096806701aa 0x6d437884270252 0x8f4469830111d6 0x24fc269817b12be))) (q (q (w 0x90622e862a847b 0x2b1c20bc63f0ac9 0x9bc2b244278be2 0x394095426f84d6) (w 0x5ec2ea895e89a7 0x69c1d0417b847a 0x1b841a989be847b 0x12b625687088743)) (q (w 0x2cda2eac30f00f9 0x5ec5a8420f841e 0x1a7610485748c2f 0xd9c1b581c90485) (w 0x1b360bd82f505ee 0x1b52367c6a51445 0x1b8c47147218bf2 0x72417947298dc2)))) (q (q (q (w 0x1b8446a473b8396 0x4143bc474f9196 0x1dae32a85568eb3 0x155e29c859d0aad) (w 0xda2121c17b0485 0x5ec3cb436982f6 0x1cc60bd87308f2f 0x28d2316c17b0c59)) (q (w 0x5ec53347f982f6 0xcee0bd833a900b 0xd22415c17b1449 0x5ec2f5434982f6) (w 0x20ce0bd89908bd7 0x28e22b5c17b0ad5 0x5ec5a4486782f6 0x2e0bd800a90ef))) (q (q (w 0xaa2174c17b05d1 0x5ec00842a982f6 0x560bd80148023 0xa8a44cc17b160d) (w 0x5ec48042a382f6 0x22e60bd8a4e9153 0x23fa3dcc17b0f71 0x5ec43e48d382f6)) (q (w 0x208c0d1880e82f7 0x6d4422487d9336 0x1bb41a448eb834e 0x2406005878891ff) (w 0xb04484c10112fd 0x24c608882f89243 0x1e0a49fc0fb0ef1 0x252600580150022)))))) (q (q (q (q (q (w 0x240205ac1330169 0x1562099c0150022 0x16ac480c1e10bb6 0x256e19e817a92a3) (w 0xe6c1cb836702f5 0x15ac0bd890c92bf 0xb9a19ec95f067a 0x1512486c1cb038e)) (q (w 0x117445e45458a6e 0x20c29d48bd8366 0x20e0b186cb0102 0x15224b0c06f025d) (w 0x2ad417b496b8b8e 0x4144ee497d8392 0xa7c153824292ff 0x1a040f28a5a9323))) (q (q (w 0xdcc1b882429337 0xdce4ad861286e3 0x20c365841f0111 0xb8432c81dd0742) (w 0x25b45ae81ad02c6 0x20e33e835301be 0x22646583a51271 0x2eca05ac2bf0169)) (q (w 0xd9c12140df8592 0xafe10082f2835b 0x22921d0c65d05e5 0x24c21d2c1c714a6) (w 0xdcc4af441f83fe 0x87a1b9c6e50346 0xe4c09281fb0402 0x87e1b681010e32)))) (q (q (q (w 0x7d20d6c36b0359 0x184e113822d0b56 0x1ae238cc06d0f29 0xc3440b495b8c7e) (w 0x236c2df80a292db 0x26fe37688b891b7 0x27761b686ed1415 0x238a4efc30111bd)) (q (w 0xc1c3c24a038602 0x28562fc861a9413 0x16ac2eb86790ed5 0x1b8c1ca476b96d6) (w 0xa6c19d4a1f855e 0x4a2415c95f1056 0x1cc2511c101033e 0x1e3c35547318202))) (q (q (w 0x1e3e2df85728d57 0x4a2512cb6111b1 0x2d843bc4a278352 0x16fa51ac10501f6) (w 0x1b3443b45bf8502 0x201251cc2c114d6 0x1b9c4404a3d8f7a 0x28f61608a3c948f)) (q (w 0x182a526c2990459 0x16b434c460b83c2 0x261e4c387ce949f 0x115e22b845b0f75) (w 0x27a222dc45d0a65 0x1b845b54a5d80ce 0x29962f88ab694c3 0x299e2eb85ab0ab1))))) (q (q (q (q (w 0x29de03380ff1329 0x1de253cc6e70d35 0x14aa53dc06d00ce 0xfac2098533175a) (w 0x104e3e986c307ce 0x2852541c31d0f91 0x291c2b6426784ce 0x156c2ac825f0832)) (q (w 0x16b433b8ad505c2 0x17342dd455b83ca 0x173614b87f68b77 0x4ca415c1af1055) (w 0x20ba50ac4d909ca 0xbfc4164a4785fe 0x2ad617f88249567 0xea255bc1cf00fd))) (q (q (w 0x2a942e44ab99606 0xa6621c8298954b 0x237a564c4590a65 0x16b45284acb85fe) (w 0x3ec082879494a3 0x71c0e4822895ab 0x2b9e22a83b495af 0x187257ac621170d)) (q (w 0xe2c3b64b0788a6 0xd845c34b2192fe 0x1c8e14b8722964b 0x208a593c1b50679) (w 0x299c44e4b2f85fe 0x1344114a67838e 0x2d26181807c966b 0x2d4617986f90bdd)))) (q (q (q (w 0x18f2444c68f1111 0xda23a5c2bb0e96 0x1b1636283950bbe 0x23025abc20d1691) (w 0x163c4b1486f90de 0xa6c1ca4b5d929a 0x2d96182807c8537 0xbca59cc6791671)) (q (w 0x5ec1164b73858e 0x260421349f593ea 0x40410c4b7d93fa 0x1ec5084b81833a) (w 0x9dc1034b8382aa 0x9de3c78574840f 0x1c23c7c8350359 0x443ca4b8d808e))) (q (q (w 0x2b5a5c7c0150016 0xdb439d4ad7855e 0x81c3038a4c9723 0x1f4446d80a30402) (w 0x177c12140a38a72 0x181e4c08a7e840f 0x4b23e1c7c300fd 0x13c43614a4d8202)) (q (w 0xc641aa44f18bc6 0xbe01789ce86ab 0x268a4d9c2c11365 0x199452449cf8d0a) (w 0x22f603788bc9493 0x13c2533c1cd14cd 0x1a3c44644f18cf2 0x132634584c8911b))))))))) (q (q (q (q (q (q (q (q (w 0x2a4a1bdc57b06f5 0x15ec0f54a7f8cda 0x13ee34584fa83d7 0x25aa4bec1cb12f9) (w 0x6bc4df496b8cd6 0x20e0d48082937f 0x2d5205ac0c90169 0x19ac54640c98cda)) (q (w 0xfce28583f2951b 0xfda2ddc5b90b75 0x1a2c5be43f78b72 0x21de48688768b73) (w 0x1f0a213c68b084d 0x16143c047c38af6 0x23f60c288fc8f03 0x223233cc67914cd))) (q (q (w 0x13a4041488d8afe 0x87e0ce821e8107 0x81a533c9bd166d 0x81e36386c90d52) (w 0x104a549c5011649 0x27a25aac6a709b2 0xfdc2a04037806e 0x233c2c388c696fb)) (q (w 0x20942be88269727 0x219c4e38242972f 0xc044b649c78cfa 0x1f4184881692db) (w 0x11b44f14b9b880a 0xc40b049e381b2 0x5f64c5817c973b 0x262e26d84eb0f75)))) (q (q (q (w 0x238a13ac2750485 0x79c3064ba585fe 0xea43e8460d8a72 0x103c1df4bab875a) (w 0x25f65c8897c881f 0xe9a566c49f1599 0x2e461fc8011002a 0x246a5d6c3bd0772)) (q (w 0x16562ca89230b22 0x2ebe26d84eb0265 0x37a5dac495103d 0x3943c340df81f6) (w 0x2ba415c4bb981aa 0x29760368a5c8573 0x1dea04ac0950149 0x541fc83ab074e))) (q (q (w 0x106c22c80110016 0x1b842708533068a 0x1e5e0d68796977b 0x11ca5e0c3bf0ef5) (w 0x2f0e33d84db08d6 0xb8a5e2c65f05e5 0xda432c8bc783ba 0xd1c15789d10d8a)) (q (w 0xeac078847a86d3 0xfe400a800b0022 0x11ee33d85e3175a 0x178e5a484051031) (w 0x1b1633d84ef0fe9 0x2dac3b586a71759 0x1fd60da8bbc8ed7 0x11ca4e8c49b1231))))) (q (q (q (q (w 0xc3c4114b6b8cae 0x81e2b58206979f 0x182c4c886050485 0x16ac2eb86550d52) (w 0x2bb45c686128c0b 0x1ee40d681fb13da 0xdce11982af06e6 0x2f02305c49f1629)) (q (w 0x184e270867b01d2 0x11ca302c6050ed5 0xe741fc8011074e 0x2d5432b80e501aa) (w 0x6d420987d50a66 0x252209c4e10cf6 0x6d41a2409580c6 0x1aa605b80f08cab))) (q (q (w 0x104e27086550825 0xd1c5e3853b0e01 0x19ec27087d30cb2 0xa8404a83a68e03) (w 0x3a42b5802f01aa 0x1b1c50386c508ee 0x1eec353846b1786 0x1954299839d08c2)) (q (w 0x2284270867b036a 0x25632b8612805f 0x1dea150c3b50c55 0x19ec5d6847b1752) (w 0xfe41d5439d89c2 0x1c2c32b84f10022 0x2eb41ce877b13c6 0x1e9c55b439d89c2)))) (q (q (q (w 0x6d4454447b844e 0x195644a89c689e3 0x2062362c49713a1 0xe7c5e7470b861e) (w 0xbca3b5c8cb11c6 0x2dac36347d38412 0xaac43a47d58cf6 0x1cc607387308557)) (q (w 0x22cc5b2830b0ed5 0x98440a476b892e 0x1f1c095426189de 0x1b8c1b4481582c2) (w 0x225624a88c686d3 0x26461a3878f143d 0x2dca4e8c1e514a5 0x1daa4fac9f506ce))) (q (q (w 0x1b94209476b8de2 0x15ac1c28b528827 0x1fd45984a078cbe 0x81c23f8372943f) (w 0x2644270867b1026 0x206440984970e52 0xdce362876b143e 0xdcc23f84131661)) (q (w 0xdce24f860b0d8a 0x1d6a209c0ef0f09 0x26e416088c516f6 0x13844418301118e) (w 0x182c1b9876b0936 0x181453043738d8a 0x1816307867909c2 0x237c44186e5164d)))))) (q (q (q (q (q (w 0x1b14305876b0936 0x181637086048cf3 0x222233cc3010cf1 0x39c044472992b6) (w 0x19e429e88231196 0x22624b876b06e6 0x26e40f289131355 0x2604394475b918e)) (q (w 0x1d6a394c5f113fa 0x138433c867b0936 0x182c3b583730112 0x195c1304089893e) (w 0xdce1de855c84c3 0x237a158c2b11285 0x1d6e36f8679892a 0x2b643b5c0890561))) (q (q (w 0x287e184807c92b7 0x1254529c499103d 0xd4360816094c3 0x57c0738bbb1442) (w 0x101441188cb0582 0x279a58ac8b30612 0x288432f8627116a 0x2eea4f3c0e705c2)) (q (w 0x26ac0b0865f0fc6 0x39c4f383510d82 0x2c544ad47e38cf6 0xc245da49e78ed6) (w 0x1f8c44a4b1580fa 0x279c58a84051426 0x1daa3f1c76b12b6 0x1dac56c87e30eb6)))) (q (q (q (w 0x1d6c5ad88e28eb7 0x1d6e378876b0fc6 0x33403b805f0041 0xbe2010c1d70766) (w 0x3bc0f7405f955a 0x336234848a80ef 0x1b520f7cbcb0919 0xbe438b835b09ea)) (q (w 0x1dae2388b668767 0x122a300c6010e5d 0x454547472f8ca2 0x86e10d83948fc7) (w 0x25924adc8ab0245 0x25a4f3c9450dce 0xb0417b4b158b32 0x123c28783d2964f))) (q (q (w 0xce41514b31891a 0xc6c0ac81408673 0x11820acc175017e 0x14ac1f583f10836) (w 0x5d626c852f0342 0x1bc20d0c3071191 0x224470441b976e 0x12f418d815696a7)) (q (w 0x1364353846b106e 0x14bc353867b0d8e 0x19820abc17509b2 0x1bc20bac1cb039a) (w 0xd2c3644b558276 0x14140ab45df8bbe 0x55a5b5c6e50d93 0x1b1a0abc6e50976))))) (q (q (q (q (w 0x24d225dc651140e 0x27ca503c821060e 0x1bc425d84bd0cf6 0x55c26c86a70dca) (w 0x89c2a881f482af 0x2bbc3618b8d045a 0x15ac0fd89ed15da 0x55c1a58385071e)) (q (w 0x1b9435384d913aa 0x6d40db81a316d6 0x6d45b5897d0de2 0xd2e34b8acc82af) (w 0x1b94443833d0de1 0xd2a0abc15716d6 0x55c25dc67b0dca 0x20bc3fa802e8aa3))) (q (q (w 0x15445b0802f8dca 0x20ba0abc1570112 0x12ee0448b610976 0x11a438880f1106d) (w 0x33c1a283f88aa3 0x1544270834d035e 0x1b9400988870dee 0x2b14284839c869b)) (q (w 0xfe649a84690e22 0x142406680b3174d 0xe762348711073a 0xe7441089d10341) (w 0x1b944e883f9069a 0x2d8437884bb02ae 0x2d8425d8a068343 0x271a1cec4bb1192)))) (q (q (q (w 0xd1c41a878f0536 0x12ec3728887073a 0x1c0214dc4e10de2 0xe941a38991019e) (w 0x521cec6e50d5a 0xbd42848385019e 0x1544164810f0166 0xe741a6882b067a)) (q (w 0x1b940d0829b0dee 0x68637884bb02ae 0x1c609d80710459 0x221a09dc4390c55) (w 0x424289429b95f2 0x96c2b58b810432 0x14bc1a2853308c2 0x13c40da81570dca))) (q (q (w 0xa6a0abc1a10f72 0x46c01781570112 0xbe27081a116c2 0x214a0abc073025d) (w 0x275c36141a18a12 0x43c1d3421992ea 0x83c2a1425b822e 0x1f9c3f487a70f6a)) (q (w 0x14dc2e485f11536 0x13ca107c5c70cd6 0x1a0c0b084790966 0x2eb426f84728537) (w 0x194c32f88b4867b 0xd3632f848a868b 0xe761d483ab0915 0x1e721d2c9af05c9))))))) (q (q (q (q (q (q (w 0xcc41d243f986f6 0x1bc21d2c2cb0646 0xcac00044398b4e 0x12ce2658b2888c3) (w 0x225dc6e91171 0x69c25d4001865a 0x13c60ef82268977 0x1a5a289c0b70231)) (q (w 0x68c4ee45518dd2 0x1b9653988208d87 0x216a380c0891191 0x8fc11c873b0e56) (w 0x12fc35b472b9026 0x2dfc247478f82c2 0x1ee6234810902d2 0x14fe1d7853f0f1d))) (q (q (w 0xf4a214c4291391 0x12042e4478f8862 0x1ecc3db864b0fd6 0x120629b869f0f3a) (w 0x125441acadb1115 0x204c3958af9110e 0x16062c0820e90a7 0x1e52429c8531105)) (q (w 0x214c4f4885b8936 0x240098af9110e 0xaaa429c813001e 0x22e643a83470cfa) (w 0x15b40e681c71539 0x5c173456d8ab2 0x5e0e3800f0396 0x15b24bacaf91025)))) (q (q (q (w 0x15b60e681c7046a 0x159c0ba83f104f5 0x214a4bec469047e 0xf242b149918946) (w 0x22e443c43c98aca 0x27461868307138f 0x20d44c8c9911105 0x27562718160906b)) (q (w 0x8fc4be850504f5 0x1bc24bec46902ea 0x15b62b689d78b5a 0x7340e4860f04ed) (w 0x104429741cd8472 0x222c21c81cc84ef 0x9ec0ba41cd9322 0xb9c07683568873))) (q (q (w 0x71c0e582350556 0x20d44eec875047e 0x186a4f6c6770596 0x15ec2f8869f130e) (w 0xd6c55349878b8e 0x1f5c39d803d1302 0x1f3c132828f0082 0x1a7c2a58987132e)) (q (w 0x225c1bd85f10d16 0xcb40e687830af6 0x4c41a877705fa 0x27b43c4800f0012) (w 0x3c0048013114a 0x223c339856c839b 0x2644445860f039a 0x7364c8888b16c2))))) (q (q (q (q (w 0x7342b6c9d113d1 0x4c00783770e56 0x20d616589c70012 0x1414447c4d70a5d) (w 0x9ec1c38385112f 0x11a411f81750e76 0xfc4282856082eb 0x222c341817484f7)) (q (w 0x8fc41a83571322 0x127c3c24175846a 0x27a40ba888700ba 0x3c0098009039a) (w 0x5d616586830556 0x229211ac30d13d1 0x1a0c00b42ab93a2 0x216a00bc175028e))) (q (q (w 0x27a400780130012 0x3c0098009039a 0x5d44ba877e82eb 0xc1c00780130012) (w 0x7344f480170f12 0x5e00780130012 0x123a0bac2c311f5 0x73600b83ab0752)) (q (w 0xe722b0c115091d 0xfd428a873b8a22 0x2eaa41ac01707de 0xf5c2a0485b8b4e) (w 0x204429b8b9512eb 0x1e543b885c70cd6 0x264634f85790b5a 0x19dc3b88b090f11)))) (q (q (q (w 0x1ed44c886990ce6 0x1f9c3f487a712ee 0x1da442d8783164a 0x2d843bc869f009a) (w 0x20d4058848b09ea 0xfbc1d483f510a2 0x158400b83ab07d2 0x8d400b83ab0752)) (q (w 0xeac1d482c28ac3 0xfa42b088fb0587 0x158600b83f507de 0x7321e1c3c31391) (w 0x19fc23c41cd8212 0x15c413e84ae8ed3 0x2014510427d8aea 0xc1c4f445718582))) (q (q (w 0x33428d8472906b 0x5c1d583a9074e 0x86c52d48518d06 0x1a0c1608a3d05e6) (w 0x158450786f110a2 0x5c1f483f507de 0x266439d421b86b6 0xfbc10d8561141e)) (q (w 0x86e00b83f507d2 0x86c3c481cd1411 0x86c33a87ba8437 0x5c1f483ef07ea) (w 0x1e14251879490a3 0x2abc058885b839a 0x283c428821b0f76 0xfd41f483ef0ac2)))))) (q (q (q (q (q (w 0x2b6c058421b802e 0xfbc2b08a0f10b6 0x214600b83e907ea 0x12fc42dc68308e5) (w 0x264600b83a70756 0x1bc24e3c0170739 0x2244340855d03ca 0x25dc3588a8d0b8a)) (q (w 0x271c27a896f0fce 0xe9c1fa83ad1322 0x86c00b83e907de 0x1de4332869f0d0a) (w 0x23ea10dc85113d2 0x224605884a51646 0xfa442889e90436 0x5c1fa83a707de))) (q (q (w 0x15840178a0e8437 0x5c1f483f507de 0x21444f488910436 0xfd41d383ef07d2) (w 0xc1c0ba421b802e 0x21444f4821b0f12 0xfa41f783a907ea 0x1dca0bac0170756)) (q (w 0x169c13e421b802e 0x15862d687f884fb 0xe9c313849d0f09 0xfbc0ba8abb0756) (w 0x86c00b83f507d2 0x9f613e87828ee7 0x192c03f82d30d65 0x1e743d987a712ee)))) (q (q (q (w 0x1a3c2e3866d0d3e 0x1dec05842d38a6e 0x1e0c16987708c97 0x1dec00e87790ac2) (w 0xeb430784950162 0x5d455d83ab074e 0x5c1fa83e907de 0x19d43b987890436)) (q (w 0x5d42408aba85a7 0x5c1fa83e907de 0x86c31b863b0c92 0x15843b8877905a6) (w 0x5c1d383e90cea 0x183c13e860f075a 0x5c1f783a9075a 0x5d424a8aba84fb))) (q (q (w 0xfd41f483ef05a7 0x9f4325821b002e 0xfa41f783a707ea 0x9f637880170756) (w 0xfbc13e82d30161 0x86c00b83f507d2 0xb4e33a85b684fb 0xfbc0ba849b1575)) (q (w 0x27a400b83f507d2 0x1520bac21b04fa 0x141402a421b8a12 0x16ec19b86b284fb) (w 0x117430a44818e7e 0x38c3bf45618dda 0x4143bf45b781a6 0x19c3bf461581f6))))) (q (q (q (q (w 0x79416f812b0b46 0x39c2aa42df83c6 0x78c30a82df0aab 0xb0418688210fca) (w 0x20845dd83011192 0xc0446482c1061a 0x1a4031877e85bf 0x19c036877e8c6f)) (q (w 0x192e4bb86b68c93 0x11e2300c3cb0c01 0xd45ce4771910a 0x2bc21a80a48ee7) (w 0x1dee2868bc8886b 0x2d8a321c6430f9d 0xc45b1478388d2 0x90a01ac469006a))) (q (q (w 0xbea3fcc6cd058e 0x2a1410082430642 0xbee08786030592 0x123c25884371759) (w 0x2a190c4690eea 0x2bda301c4ed09ba 0x11c11648518796 0x16941e78203091e)) (q (w 0x221626f8ac88407 0x2eb2448c5051791 0x190c16c49918a1a 0x1ebc3d587070fbe) (w 0x190e2e3866d00fe 0x29b23d7c2af0451 0x3844ea49c78b52 0x11b406d847693ab)))) (q (q (q (w 0x2ec1d449ed8d06 0x7437849f38062 0x1e744eb894e940f 0x255c5c387e90f6a) (w 0x1a5c34c89e7140e 0x2d842808361124e 0x2a3c57e8b4c93cf 0x29b603386f09413)) (q (w 0x3543bc8a35025a 0x21b2539cb6101ca 0x24dc539819f13ce 0x1a5c51a89931412) (w 0x39406a87790a2a 0xa44564a3596c2 0x27545b4812f08ee 0x1ee2456c1a909c6))) (q (q (w 0x279c49b81091412 0x288c43686f1003a 0x2d8428a8697146a 0x27544c9869693ab) (w 0x20744cb49d58a2a 0xf9c1f884f2903b 0x10cc208813293cf 0x1f1446744338962)) (q (w 0x231c2c78583119a 0x132c4d784769413 0x2aa442a4a35897e 0x1a7c369808506b6) (w 0x2cb426446d38d1a 0x260c3d64a73930e 0xc8c1ad86b3150b 0x29cc142839b0732)))))))) (q (q (q (q (q (q (q (w 0x29ce34f866b0b8e 0x1a62325c64b0f81 0x21a4ebc67313ae 0x2152043c3eb09ce) (w 0x2322273c0850202 0x2e8a273c4e70212 0xa5c11787f70062 0x139a018c06d050a)) (q (w 0x171c35987d71302 0x6a40bb44e78d3e 0x13445384e710f6 0x27ec46089d7119a) (w 0x139e34c89c10cc6 0x139e2738a9111a9 0x21ec464829703a1 0x6a424687f710aa))) (q (q (w 0x60429181b3033e 0x27ec460869b1632 0x139c34c89c10ca2 0x26a273ca9111aa) (w 0x1ce455542838506 0xdec59b81f70526 0x23542bd89fb1182 0x275c466869b0dce)) (q (w 0x73c3e147398d16 0x229c03680310456 0xdec59b81f70e72 0x235422485c70af6) (w 0x19ac345869b0dce 0x27ec46089d7119a 0x1a4a018c4e7119e 0xc446c89c10dba)))) (q (q (q (w 0x4bc01580ae8063 0x6cc034845d09cf 0x2edc45382910fee 0x6cc5bb4291850a) (w 0xa5c45387f700da 0xa4614888d50526 0x4bc0348b2b0fed 0x39446382910cd6)) (q (w 0x289425f88cd0b8e 0xa464eb80310af2 0x1fdc43d864b0b3d 0x171c14881b30352) (w 0x12fc51289d7119a 0x106c46a4291918e 0xa4656e82910c97 0x1e741e089071191))) (q (q (w 0x35c460837b1022 0x275c46688c70522 0xc42d388cf144a 0x139a06bc04d114e) (w 0x114414287f70366 0x13d45ca8a9b0886 0x1b4467869f01ae 0x171c02688a70b4e)) (q (w 0xc42bc89d7119a 0xc632588c7144a 0x2ac41648b0f07a5 0x241457e878908e2) (w 0x4b42918ad881af 0x1424018890501ae 0x24144d78a2681af 0x2dc2148c031028e))))) (q (q (q (q (w 0x1e244c080531666 0x4a43e780d50fae 0x35c291887b1192 0xa445098ad915ba) (w 0x1a7c27a8031120a 0x116a06bc9d7119a 0x35c325445b8366 0x3f43c440d7944a)) (q (w 0xdec40844e7820e 0x1dd41e088cf0c97 0x1a4e43a84e70922 0x2072148c29110f5) (w 0xdec2bd868d0892 0x236434988c9119e 0x235437588c10dba 0xc406b8ad90dce))) (q (q (w 0x241239cc9d7119a 0xa443e7481d8062 0xd841ac87e712ee 0x236434988c90d3e) (w 0x235437588c10dba 0xc406b8ad90dce 0x1d9a06bc9d7119a 0x1f7c14987f7069e)) (q (w 0x1e243e788a700c6 0x19d406a8331003a 0x1bac4608031135e 0x1b7446c869f0b8e) (w 0x275c466858f0e72 0x4a456c86e711aa 0x35c42a819f132a 0x2152018c8c7103a)))) (q (q (q (w 0x1a8c56340d78206 0x1dbc3a0873509ee 0x13de5ad88c08523 0x2152349c293007d) (w 0x128c4634739822a 0x13f406b8a8e8e83 0x48c27340d789ea 0x14641e084bf091e)) (q (w 0x1fb43da879f1022 0x64c06b8b870fd2 0x2e642d68839119a 0x11a43a088171426) (w 0x231c3fd88d5089a 0x22544648b5b1182 0x107c598474191b2 0xd6c1b08855022a))) (q (q (w 0x11a45ad88c10e82 0x157c44a88c911b2 0x1d062518816883f 0x270420f801d119d) (w 0x13de18484f6883f 0x23623b3c00501e1 0x13de20f88a709ee 0x232427b8109102d)) (q (w 0x1124349479f912a 0xfac1df89c711aa 0x270442a851106c2 0x23645ad88c10a2a) (w 0x107c45388cf0b16 0x16cc34c458b918e 0x162c2868bad16ea 0x3a406a8789079e)))))) (q (q (q (q (q (w 0x21c45d781c308e6 0x35c3cf8a8f091e 0x205c20f89c108d2 0x225446488d909ee) (w 0x109c0fb83b2883f 0x15a40fb8716884f 0x109c27a84910782 0x115422c8132884f)) (q (w 0x107c51288ca89ef 0x205c24e88c6883f 0x25d44cb458b8062 0x1f5c3ee89fd0f52) (w 0x16b452f46938a6e 0x284c06b8583172a 0x232456c8817119e 0x19d424a84a3003a))) (q (q (w 0x1a7c53188d5089a 0x2b6c465841f06ee 0x125446440d791ae 0x2b6c24a88ca8f3f) (w 0x139c58881cc8fdb 0xebc5b180d501ca 0x1f7410a87a90a92 0x11a451a8a8d1652)) (q (w 0x233452f866b0cea 0x166420f869f0f8a 0xd41b941cd889a 0x19cc234848f09ce) (w 0x15a42b283c10a6a 0x1fa42e282130f6a 0x2b1c5ca8ad1119a 0x233c224868b041e)))) (q (q (q (w 0x166420f869f039a 0x121a0e6c8d5089a 0x7343a0420f879e 0x229c1bb87ed1192) (w 0x2b6c4658ad90dd2 0x232427a87e2839b 0x73427e885509f2 0x235c56d88cb01ae)) (q (w 0x4540f740d7918e 0xebc3c141cd86da 0x84e14883c883df 0x25ba148c9fd1302) (w 0xcf409943418682 0x12e433043738cfe 0x2ee05b80bb091a 0x12d419080c10cc1))) (q (q (w 0x11a405d847708f2 0x155a05dc5390cfe 0xbea060cbad0bb2 0x93c30687891202) (w 0x166c453867f0af2 0x14e4463859711aa 0x93e43a88f51726 0x123a05dc0070175)) (q (w 0x1e2407883cf09ce 0xa0e21f828285f7 0x1242190c67f077d 0x3400387750f1e) (w 0x1a43c4887509ce 0x231c219879f00c6 0x1284463443f9196 0x5a22abc8cb0a93))))) (q (q (q (q (w 0x125c40b88c90866 0x3344644599894a 0x10c4463849b0b37 0x104421984d70266) (w 0x235a2ccc5991196 0x332306c5990b16 0x135c09947418862 0x1d0620884330e82)) (q (w 0x232c3a0860d1191 0x8c42dd85fe8c1b 0x9c419286b1065e 0x1b54318868b085a) (w 0x25dc4c0817312de 0x1e8c3cd879904aa 0x1a7c27e83610a32 0x2f24079873904e3))) (q (q (w 0x12fc22188d11186 0x235c20f84a90866 0x35c460860d032a 0x126446443258b32) (w 0xc963068325065f 0x13e436986530d2d 0x1e644c08817083e 0x40c1388854885b)) (q (w 0x23444618bc901e6 0x1462138c4a9083e 0x9c446484f9085a 0x137441c4271902e) (w 0x110c19282710326 0x235c3068433097e 0x9c62cc80d71182 0x183406b842d1181)))) (q (q (q (w 0x65c4d8859911ae 0x35c46084bf0886 0x4ba192c5990c1a 0xc943fb81a5087e) (w 0x9c440b84f301c2 0x1ab4208860d0a2a 0x166c2cc88d7083e 0x9c409984310866)) (q (w 0x33419743258822 0x9c40998431064a 0x9c630684110866 0x332192c8950c19) (w 0x284a197c41108be 0x2324138832f0c46 0x166446b8433064a 0xea138c60d0a2a))) (q (q (w 0x1bc44b689050366 0x27f44c086a08077 0x114c0c843258be2 0xcbe081836e8323) (w 0x191424583c10ac5 0x1424483436f88c6 0xf361f383cc885b 0x235a219c59d0c01)) (q (w 0x10fe356841f0a92 0xbdc10c8bb31559 0x177409e86f10212 0x1d3c50a86c90266) (w 0x235c380843f1196 0x86630786ad083e 0x9c629882710a5d 0x10fe164810f05ed))))))) (q (q (q (q (w 0x90615986ed0481 0x25ca159c0e51639 0x25ca08fc4e7023e 0x894378444381ca) (w 0x1e2406a8aeb16ce 0x4cc26f811f0886 0x5a4284850506e6 0x121a08fca6d08d2)) (q (w 0x47c46541338096 0x12c45c8411f8a92 0x3540e18783116a 0x123c438804b0f12) (w 0x235c33a8a8f0566 0x47e0848469023e 0x1862112c4a113dd 0x14142ab44a9937a))) (q (q (w 0x11a45d78473175a 0x199446c88dd0cc6 0x424234887102d2 0x139e07089f689bb) (w 0x47c0968225118d 0x26bc4f042258212 0xa041ba45999072 0x2c0c4bf862b058e)) (q (w 0x148c35983a90b8a 0x4ac096897701ca 0x1f943f382850c6a 0xd840c3896f0682) (w 0x215427b883910f6 0x232c4d3850509ce 0x1a7c11283770a92 0x21c427a821911b2)))) (w 0x11a443a8169091e 0x13743428109023e 0x433 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,563003284097769503),(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1335409),(13,9335061429124028678297),(14,136905574113449),(16,126034243265919892595023877),(17,792726454290980997),(22,792726454291046533),(23,16980385985),(24,1121520014354227252),(25,108312164221061),(26,136903627415685),(27,1116972980796063751),(28,4169428086951623770150),(29,68008718834283948372664372),(30,32038674249289998237229062),(31,279807698175895012606894129200),(33,130868802688602808906743815),(38,1843241),(39,113260906135695),(41,91819959591047),(42,122060220809351),(44,684609272277508120),(46,12148039833),(47,1035941177349095574),(56,70124191552762044587573382),(59,125906229543045),(62,1376296),(63,107598678099293235598630948),(65,9335065910730336477337),(66,1720443782971269151),(67,557134981030346132099586736261),(68,16979533911),(74,1139548709736685772),(75,111225344864159682557190192),(76,136905574195425),(78,16711983273),(80,9298194926832661831741),(81,8855482117503097421993),(83,107599010100150317097787465),(88,1008926177124515936),(89,14899929235),(90,130869245478019521155612691),(92,548888),(93,8523427206779433664659),(94,1616859344019447902),(96,73753367367593330296340685),(100,14020088513050138124341),(102,14899929286),(103,1153060606586691772),(107,106114952658996),(110,5903665252851260727429),(111,127004935659667),(116,134155184259205),(134,7932901679850289528979),(143,968372886199935028),(145,136903963328645),(153,14429528199),(157,77380144848943670346965168),(158,1153060608667254963),(161,136349642825769),(162,16712081577),(164,9445746396615688069273),(167,1153060607928795284),(169,1134992872836702269),(171,50780788071050128907092100),(172,103914654621847),(173,62870636581021727692275848),(175,1026920232118329476),(176,14765555860),(179,703178657696796512912113115156),(180,14899929241),(181,5760439563852157033776580529463316),(183,118211661512857),(186,80273342496881),(187,761196308493181061),(189,869296994543542434),(190,539799287709512536491860082830),(191,16712081601),(200,106389641527148872808505361),(208,9445746393866841620625),(214,106115691282594),(222,1157531218247688342),(223,9482495739884526026888),(224,761196308224704645),(225,136903963369620),(226,120960708944025),(230,122060220670111),(232,37782141889192951520952351),(236,10773132750418941878276),(237,1008912431551160473),(244,12752167047),(245,107599010140683813456879657),(247,136903627276357),(248,1026915284316102788),(249,98964167385140),(250,1026919682631049348),(252,1324083581899038726),(254,14362288225),(257,72846303995932842007011463),(258,73752887527039391577047172),(259,633901773675301922483341738146),(261,1035923583082487942),(263,15503908999),(265,2341921084627029097913831147843160515075747536734054318146),(267,136349643374679),(268,8892299016414203682868),(269,1013428127752904839),(271,7121289982101236686996),(273,131947905556497),(274,7932910683748794105908),(280,1769972931565568044),(282,9150242659781671657497),(286,106113409425558),(288,8892402629996791210129),(289,102266259734690),(293,67103316016394208050987140),(294,864795044384989340),(295,968372884052189236),(296,1026919682966593668),(298,3547423),(300,125355601207437),(301,968382232652865668),(304,626470203840244957347201654932),(307,945897415690972116777819766831),(308,547207280576154629906239193136),(311,108203214755541699262930991),(312,9445746397713320378420),(313,87971601784980),(314,860289795288826018),(315,9445746397715266904224),(317,1035951624051941510),(318,1013430327111729287),(321,131402243891334),(323,302093037066762025235068084265),(328,309054070058160568453506122377373036147669097920397378),(332,131406002446473),(333,76170591695908748156698772),(336,633898146602645627224366383278),(337,1085473625552068770),(340,869296994543485073),(341,89618520154137),(344,136354475212887),(345,1098993768068096133),(346,122060220809369),(348,8855301951524279926928),(351,127006345150633),(353,7932829618957179732100),(361,623997043697225914418342690969),(367,117655865049153),(368,103366241058964),(372,9445602263832338890897),(373,12752167062),(374,13208413752811003355174),(381,4685768996135675641728054066184244),(395,130870721258093759498174490),(398,3547457),(400,134703866224772),(402,124825944815775797152890942),(403,14020088509751603191861),(407,968380033428299912),(412,8892199942172083364002),(413,869298643609600157),(414,73752924618707915652055245),(415,8117513251718782230676),(416,309520676601304354207497060384),(418,13758783636),(420,9445818439364506828960),(421,140753863630873),(422,122060220711091),(423,3481969),(426,7084410015749225414812),(428,1720443782971244575),(430,1819512527936544812),(436,626471413245598849251845357727),(439,886432171443952325678225743955),(440,105014904504479),(441,69219305189670870863740980),(445,13245325257006199382081),(449,108313439240333),(462,8191322731717166416004),(463,139101174407321),(464,15235268774),(465,125906229428372),(466,73751153519571917215375421),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(473,1720493266296815726),(474,131407076245678),(475,107598678076773038438522948),(479,125358017388676),(481,32702415033070910310111986987623380248706257633324),(484,59489565169092874325779411905010057288),(486,123160269267102),(488,118209446723737),(489,126457663250566),(490,120960373399685),(498,15053020595190753755202),(500,923326993851793540),(502,126457663250575),(503,932334193106534532),(505,8523409190178344132761),(506,986377388634980484),(507,279807395833728110513388732462),(508,37783101291044112863666241),(510,118208238657671),(511,37783433336941040001228877),(512,10738671763),(514,11274821685),(516,87971199082632),(517,262463237744553761983627837444),(518,126035128835749417312296977),(519,125358352932996),(521,6678405983749633261592),(523,108203399286036679835312166),(525,16712081633),(527,136901278269492),(530,108203214755541699263078479),(531,7748766898648363793219994589659239),(532,2150170653798176453410861072367660),(534,1013428127551504537),(535,126941269766614630185615374),(537,1085494519158989007),(538,7637744768020833730696),(540,9298258011319554228387),(543,14429765779),(544,1080943080238358569),(545,120956547833989),(546,170159960956085300133604519592278347857964),(547,720660063086321799),(548,1080990366486618164),(555,9150598490336890331256),(557,9445818456959310045329),(559,1080987069898653895),(560,436884901539864605),(562,15436906723),(570,1153060608667254932),(573,69289579402852891287114965495422181477),(574,96718234826097955610812433),(576,37363872916020383205422857533858124810202204454941),(579,14430027911),(580,8486470663838111170694),(596,13245271212161739063376),(598,1022574140041488767624826994738),(599,131957436039342),(601,2535588436701712380478071385751581),(603,4612194981816907989030),(605,9187564022331297996953),(612,4612194981816908103728),(617,84122706968709),(627,1013396238090027144),(632,6494033129601170997381),(637,1720442134777831503),(649,7895918115861831000198),(655,1135039063399366860),(658,12148088979),(659,869282149525799060),(669,1080994217999302828),(671,114853413662641073013882917),(674,107598678058758090038738980),(675,136905372770497),(676,98964167467060),(677,4612194981816908087334),(678,968361891486441620),(680,136905574195393),(682,103366241173657),(683,123157382897716),(685,76171514145718367237251220),(688,1085491220019945617),(691,126458737123534),(693,1139516821281816738),(694,76473708409852867841654809),(695,1035946125889290374),(696,9187347842952919793812),(704,37783285803521946684211241),(708,136349643104280),(709,1121520014353686580),(714,131956697014313),(716,54407528636406967986192412),(719,111225787599526599590420497),(721,15302303891),(731,7896021699202881994838),(732,15237519568823500128294),(733,309519165997544756919495245870),(734,1135037413527748780),(735,131957435982015),(736,132506789388513),(737,1720439936224075835),(740,1720443784716410974),(742,6641476447008549404721),(743,126035017979635242799374362),(746,11275280409),(751,9445872508950931841197),(753,105564391800885),(755,136901815607460),(756,136901345706132),(757,105015844151461),(758,1612398075589746789),(759,1035932379846656168),(769,121509860581509),(770,1139543212245655721),(771,1860091657652715614),(772,279805582186631672750512873504),(773,10201538647),(776,1013416029299212421),(777,1139536065151516876),(778,963854443031330902),(779,9335183004320849477782),(784,3137895),(787,115461875736729),(790,633901471333153050184327233708),(794,118207768846472),(795,7895895594564756512854),(798,210013029646387),(801,309519165776233357734404456468),(804,7895967656007152246870),(805,4612194981816908169281),(810,77380587593326032837787810),(828,105559626539072),(841,63306876910825187903366614014541570121),(846,1044962122311188615),(852,6641530511650326749316),(853,12654930360857547841574),(859,1711436585126035516),(860,1720442135448969278),(861,2535588436701712375976671587041316),(865,1085491218207809695),(866,15033376855),(868,1153060607929049303),(870,106114818867350),(871,1720439935150284831),(875,33249297426094277888819238),(882,963862689435271233),(888,1843368),(890,118208238657672),(891,139103322169540),(892,1153027620096827559),(893,1751958533056086060),(894,1842008532686258180),(895,7748447747163028619411),(897,124826092160020613624643610),(898,37783285731459402226376733),(899,3547445),(900,124826092412252981700476978),(901,864774699459543081),(902,126458266828947),(903,626473226892776309469433274421),(904,139103322169477),(905,3547409),(906,14352044320389790793794),(907,122060220448918),(908,6235688627930359971912),(909,3416349),(910,2535603290470878943056945564057636),(911,3547421),(912,1720437186371239983),(913,279805582186631672750512799761),(914,33551491928950896100589612),(916,124825760307802112581509182),(917,12886237208),(919,134705074331846),(920,1098977825753653401),(921,2535603293493525574025291447631910),(922,14499618272979467206722),(923,14942340130748496445506),(925,4543799558062466193278737633558660),(926,1819512527466643500),(927,1842030525603495980),(929,569517405582639553224186708116),(930,12148048025),(931,1711436584387518493),(932,3416373),(933,210017861746739),(934,118211594215559),(936,389300641935207681905832873525591345864708),(938,3318087),(939,3318109),(940,9297848146915528573052),(941,139103523110999),(944,59155351767262780600931854200850915426),(946,9003038049645675249796),(947,6641530511650192507015),(948,125908175847572),(949,8486515702030119624841),(950,1044931881915850887),(952,1099006416277250196),(953,14765301893),(955,864771401797632064),(956,1134987379439861884),(957,120410952949910),(958,1080944183911415920),(959,963850593599782998),(960,7727890247903576009709022910128169),(961,136903627669652),(962,684627416702812184),(963,1008886589873487968),(966,9002826357370088792197),(967,126457864577158),(968,136901815607429),(970,80273342496840),(971,1040437628338716822),(974,13208377720165559361609),(976,864775251229179968),(979,3416421),(980,3449189),(981,3481957),(982,1720443784716410942),(983,8892375584755768672420),(984,1135044011402985664),(986,3449191),(987,3481959),(988,126458266853510),(989,1117012568181407864),(990,106114818891945),(993,287236245327382478658266857508),(994,16711999717),(995,887298197302730884),(997,5645379301272462032926),(998,1116976830361927800),(999,14020088513050473963580),(1000,1044962122311188649),(1001,127006345150599),(1002,1153060607593316540),(1004,1031423831812808851),(1005,940942028867007175288410374204),(1009,14899929247),(1010,11275280449),(1017,118209446748295),(1018,1139543211976958105),(1020,869290397138174102),(1021,139104932995241),(1026,869298644079460514),(1032,1612350795918647366),(1034,8117297059694409482372),(1037,1720443784515035223),(1045,9445746381769663594653),(1049,9445818439364976591008),(1050,9150242659781671559193),(1051,139103322128532),(1054,16712081637),(1055,1098977826223325317),(1063,9224471041622993944754),(1064,1040455223410835663),(1065,1335320),(1068,131957436039345),(1069,120960373522613),(1075,1139514621721690274),(1079,9335174030108284944436),(1080,118211594543254),(1081,105559559241769),(1083,1098983874342600852),(1085,810733703222796349),(1086,869283245211238424),(1087,7785287196512965771396),(1088,1153058410181042345),(1090,1153054010859167904),(1092,108202919607636519910301769),(1094,13208364209366677250121),(1095,1153045214564933792),(1096,123709756727446),(1097,9445818456959444811983),(1098,98962556772404),(1099,1153045214363574432),(1100,9003038048546163638420),(1101,1044928033289609351),(1103,815239503753126021),(1105,968373436425642131),(1108,1139543209829220512),(1109,1008928926910234782),(1110,9003024506957398745236),(1115,76171329655755785660235924),(1116,139101174259764),(1118,8892344046363163631756),(1122,12148088965),(1129,633901773896676362166604251298),(1133,1080990919531282601),(1141,869283249036984348),(1148,3002106140506260349597222644973585),(1149,981897982155882520),(1150,389300641935232441916208542080267184160785),(1151,8892344059559182352544),(1153,1013416029299310728),(1156,106114818760857),(1157,106114617516182),(1158,134152566628500),(1160,122060220211335),(1161,1098994319703179412),(1162,63145550647122476797166260155119534116),(1168,106115020087449),(1176,104464746012807),(1183,9297848146914723266684),(1188,1035947774888738918),(1192,9003096601389706879145),(1197,75263897416773867454840965),(1199,9445602263832808669344),(1200,761196308224704657),(1204,126035128867289459990429732),(1205,107599010140684363212816420),(1207,1720443785051881534),(1208,1135011022027219100),(1211,3416445),(1212,14056855885013754445856),(1213,1071984270166614182),(1214,9298258017917630865571),(1215,104464947290247),(1216,3383679),(1217,3137917),(1218,37783211921961260960677919),(1219,4612194981816908087344),(1220,2535603292889062664220725840937040),(1221,1139547059999326328),(1222,118210453455007),(1223,134702322122872),(1224,8449613206687204286623),(1225,1157562001754161216),(1226,1013397337601654920),(1227,108203214782563847118823494),(1228,118210453479583),(1229,125906699329705),(1230,8597047495454515265576),(1231,14130642861308592652320),(1232,15347983837391013412896),(1233,1720443785052012638),(1234,17181942009),(1235,1013428127752511641),(1236,1720443785052012606),(1237,120960373399705),(1238,3121511),(1239,84122639171612),(1241,125906229338245),(1242,1098981675319574661),(1243,118208238657684),(1244,84122639335476),(1245,3137905),(1247,1085491218207752349),(1249,1720497661390233703),(1250,127006345150639),(1252,262470492037476332793191841836),(1253,97867877499015),(1254,134153036538003),(1255,1720443785253339230),(1256,139099160649753),(1257,11946606655),(1258,1121530462734590076),(1259,16711983329),(1260,1121523864994103446),(1261,34156213156235533949059120),(1262,1135041259402190900),(1263,105561237028917),(1265,16979828883),(1266,134153036538004),(1267,1135030266232430748),(1268,1116972980930379896),(1269,9445872508950931939516),(1270,14765432979),(1272,7895931627206777421888),(1273,7342610376390283010182),(1274,1044941227764793480),(1276,1098999269451800733),(1277,136904768757953),(1278,3383655),(1279,9298122869238288588886),(1280,14161330326),(1281,1008911877768216629),(1282,9445872500154973159629),(1283,136905574113505),(1284,1121495270845915188),(1285,9445818439365110866080),(1286,2150128559605231334346751075393563),(1287,981897982156210240),(1288,3166850113202627131669033295454382120826470417),(1289,2040040),(1291,77682671352606235182931997),(1292,7895855029177391915049),(1293,1711436585662906428),(1294,1711436585663037500),(1295,11274821657),(1296,1121499673456427156),(1297,123705729687700),(1300,16712081639),(1301,136904701436071),(1302,3449175),(1303,3449161),(1304,107599010140684363347304516),(1305,1099004215777730733),(1306,73752223318122806643499060),(1307,136905574195369),(1308,1098977825753579668),(1309,127005539614855),(1310,869298644079419554),(1311,1711436585461653564),(1312,108203214755541699464142895),(1313,1711436585461653596),(1314,1117010915222388856),(1315,1116976278525190197),(1316,1711436585998581852),(1317,855767502150860824),(1318,87971601784968),(1319,136905574097065),(1320,140754200338601),(1321,83569393983560),(1322,1080989263283986504),(1323,117658348167263),(1324,114852565098911131373248581),(1325,134153036538020),(1326,9150346253019401756792),(1328,10201342039),(1330,108203399286038329102753862),(1331,111527760786504077349265446),(1332,1098999269787467924),(1333,1098977826827509908),(1334,123705326903431),(1335,79172421296209),(1336,108312969494662),(1337,77378373619193386508279909),(1338,134154512211989),(1339,1013402835562471559),(1340,136905372795105),(1341,9297920205609078169724),(1342,62870636653085369849487502),(1343,14020088513050473570349),(1344,125908846542981),(1345,3023169),(1346,1715940185089040446),(1347,963875884648546357),(1348,62870046267194771252543621),(1349,139102315061401),(1350,14020088513050473963612),(1351,14899929238),(1353,14093821435702678134815),(1354,96718234826099057001496593),(1355,16712007861),(1356,623995531359238162279860240532),(1357,37783101313563761341874224),(1359,968378385436033183),(1360,118207567093831),(1361,134154848600212),(1362,1607853794032148574),(1363,1720439936224051259),(1364,104465551319193),(1366,126457663250599),(1367,136905574064321),(1368,14430027923),(1369,1080947480969355317),(1370,1026904284635602997),(1371,107600485893726007131431013),(1372,896314193254432900),(1373,981902380337037398),(1374,963875878273024025),(1375,14430027926),(1376,17181909173),(1377,1098993768873492613),(1378,9150584977888807780472),(1379,1720442135448969310),(1381,105557948538905),(1382,16643711001),(1383,2535603292889062655211326757535792),(1384,309520677302483314083717840944),(1385,136353804124185),(1386,84122774044744),(1387,1085495066498506915),(1388,2097401),(1389,16711950529),(1391,105558955261977),(1392,12953493661),(1393,2535581006341135292622127065735221),(1394,1121530463808979169),(1395,8892407130297883828398),(1396,105565935476894),(1397,1099003667498041476),(1399,16443228326),(1400,13171538285660035973180),(1401,9445746393866908729503),(1402,1616854395545960510),(1404,14429741209),(1405,126457663250569),(1406,118207768764551),(1407,77380587633871627650302125),(1408,75264044851098923214028950),(1409,13356122247),(1410,9445818456958974943392),(1411,111225344864159682556985361),(1413,14899929223),(1414,136901345706117),(1415,8597223188074167943318),(1416,1040449725516660871),(1417,97868280225945),(1418,111225344864155832655675433),(1419,117657945710616),(1420,87971199107205),(1421,869294244891959444),(1423,1013416029299327124),(1424,9482671395114474217607),(1425,118210654806169),(1426,14093821435703147896863),(1427,12148064406),(1431,1008889885857685557),(1432,8486470663285670854790),(1433,11141300287),(1434,83569326497816),(1435,108203214782563847118823462),(1436,9335137996365948010660),(1437,7895855044022208176169),(1438,1720442133703827487),(1439,864796144500588702),(1440,16643792921),(1441,16040476847),(1442,37783211921961261162004511),(1443,9298023808193663434908),(1444,11274723353),(1445,12148138134),(1447,130307430326404),(1448,77379738826909367880007848),(1449,1139528366354800704),(1450,1044958820420599941),(1451,3557105689),(1452,136905372795073),(1453,16980582593),(1454,9150666049822886010953),(1455,309520072839564499570479824976),(1456,16980582625),(1458,11275280437),(1459,8486515702034146181257),(1460,87971199090823),(1462,9482495752528909729927),(1463,139104933019889),(1466,16980582641),(1467,87971198992517),(1468,118210788901017),(1469,97866803740807),(1470,3969690555134157295794631275832247299990831150),(1473,3166850113202627106908418604445470220431294481),(1474,87421443252359),(1476,14093821435703349223455),(1477,968361891083649159),(1479,119860593524808),(1482,36876406948852789460844624),(1483,8486529178192438960152),(1484,139102650605721),(1485,98967322034241),(1487,968373436022988947),(1488,134155183751315),(1490,1008911876090142745),(1494,125908712800453),(1496,111225344864159680946511889),(1497,127005539770518),(1499,136905372737705),(1500,1008890439170834528),(1501,99517749035161),(1502,139104395993248),(1503,1121517267924000921),(1506,14161526950),(1507,9002857884217955950761),(1510,11141300371),(1511,1008889887535661097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d40d985cd0681 0x21ec0c38169025a 0x42408f84e71072 0xd8410c88d50d0a) (w 0x67c13844dd8aae 0x21542a488cb0a16 0x1a441bb86ef09ba 0x9c611286ad0432)) (q (w 0x1fda26ec469134d 0xee3df8bb10076 0x26041928aa11649 0x233c22483610076) (w 0x35426e82fb10aa 0x15244658711106e 0x23645cc88c7044a 0x1a1410c88d504e2))) (q (q (w 0xee127810908d2 0x35c01886ad0f61 0x86601d88d7083e 0x26bc2cc88ab08ed) (w 0x1f5c30382f8844b 0x2334345866b1436 0x28a42d488cf155a 0x107c34f86750d32)) (q (w 0x28d410c82250662 0x123c43884f51196 0x19d454780311182 0xec46b80d7083e) (w 0xc6234811f0212 0x35c3798675140d 0x107c3568ad90d22 0xdec2bd89968077)))) (q (q (q (w 0x293c466411f8d16 0x122c37883c1023e 0x2354460867508d2 0x2b6434880d70de6) (w 0x233c224841f0d5a 0x1e9c518411f8076 0x1f9c50488cd075e 0x146c2e4837308e6)) (q (w 0x47c27a85050a12 0x2354379803b119e 0x1a4406b867508d2 0xee56c841f0d5a) (w 0xec33a8a371735 0x1a4406b88c10062 0x2a3c05b83a88077 0xefa05bc0cd1616))) (q (q (w 0x129c46340d7879a 0xec46b8031102e 0x47e00687668063 0x29a210cc6651439) (w 0x70a112c67f077a 0x93e2348123016e 0x9c63d389770fb5 0x2ec2140c281095d)) (q (w 0x188440842fb8b1e 0x94c13a4373964a 0x9d611382538632 0xc664388afb091d) (w 0xea626a83e309a1 0x1a721f1c1750ef9 0x5c44e441f879e 0xa0621e8280802f))))) (q (q (q (q (w 0x24d430584a7122d 0x2014519443d959a 0x2062224c681035a 0x28ea257c82f0fca) (w 0x45c51d44d1820a 0x11cc276811e89ab 0xfba26ec65f068a 0x17aa273c0d501ca)) (q (w 0x36c20944ed858e 0x13de34187308827 0x123a0d0c1b70341 0xf4e3f98bb307a6) (w 0x152626b84df0f75 0x5a158c6c50561 0x42430a455795ae 0x166e34189cc8b33))) (q (q (w 0x27ca2cec50b0fc5 0x46c21e45cd838e 0x104e0738412887b 0xc9a2f5c343178d) (w 0x4244ec43278cda 0x180633a89d48bff 0x1da213ec46f04f9 0xdac224446f88d2)) (q (w 0x81e37182068893 0x28e2043c007010d 0x160c3944607921a 0xc9634583248c1b) (w 0x1a4a30ac67512f9 0x18ec1b746318afe 0x18ee438874286df 0xf8a0c2c1851705)))) (q (q (q (w 0x133c52446638016 0x1a7c33285bb0902 0x120638a879307ca 0xbca119c233168d) (w 0x41c3c344cf835a 0x2b0446345bb81fa 0xf040fb8b788d03 0x26042e1803c8d27)) (q (w 0x1f5c145828f0082 0x1ccc4c3864b0517 0x156c0a9891b147e 0x1a2c2f880e7115a) (w 0x220c106801d123a 0x248c37588df123e 0x1b74493869f0dce 0x1a0437888c70cee))) (q (q (w 0x135c26f8b8e8ab7 0x1a7606c8ba08d03 0x2bca350c5a915c9 0x239a13bc50b04ee) (w 0x20c46746d3805e 0x2d844aa86f10602 0x2d844aa830d104e 0x8ec15b40838da6)) (q (w 0x141c4474237846e 0xade24e89268477 0x24dc15b86011061 0x231417f88d8856f) (w 0x123a283c5151326 0xdcc23983c104b6 0x2bac05b84f50a36 0x11a42ce886d0a0e)))))) (q (q (q (q (q (w 0x264c5db8965114a 0x744ab85150d2e 0xadc34c85ad129e 0x258212dc8bf0cea) (w 0x1a4c40845078366 0x2ec43df89fd166e 0x1bd2349c5f10d16 0x1a4c40581b300de)) (q (w 0x255c4a7825b1062 0x264c49385790b5a 0x1a5c34c801d12ca 0x22fc28a82b7176e) (w 0x220212dc04d0cea 0x67c09742b78dd2 0x1b4e4b886f88d27 0x1d6236ac495124d))) (q (q (w 0x1bbe41f86e781f6 0x8cc12146f98d06 0x1bfc2cd8a6b0636 0x1de2162c46d058a) (w 0xb0441f8a9912fe 0x1be434188a5058a 0xb1458f81da858b 0x125c4a242c58df2)) (q (w 0x1dc4509431b963e 0xe442aa82e10cbe 0xc6c4b38ad90252 0xe444f2431b8d06) (w 0x251424b896715b2 0x24fa37cc683036a 0xc6c34182c10f1a 0x1e3237cc6f916d2)))) (q (q (q (w 0x249a37fc2b30cbe 0x3f43bc47018936 0xb143784715820e 0x39c34188a5115a) (w 0x1bfc37342c5928a 0x1a0c0738129025e 0x1cc25889108e53 0x2c8c2348029116e)) (q (w 0x69c18d8937038a 0xb1428a86830362 0x716073812b0e52 0x39c2928a7b0255) (w 0xc6c0e288768637 0x259a0e2c68301ce 0x2a411b8a290fca 0x23c42f7809b0822))) (q (q (w 0x2a6411983570536 0x5744f386f90376 0x29ac53882590ee6 0x26cc4da89371776) (w 0x42416080fb020a 0x1a0c07386ef0dce 0x71409082c50a2a 0x229427b409b8e52)) (q (w 0x34c55c409b8136 0x244a0aec2c101c6 0x73c35d41c58ca2 0x171c17282e70646) (w 0x8de37889288467 0x13c214dc20113e9 0xb161b381ad02f6 0x17ba18dc3bb02c1))))) (q (q (q (q (w 0x19cc35043579686 0x162c01888c889e3 0x17be51487b08b17 0x232c01d88951191) (w 0x7cc464403b8b16 0x162e32986ca83e7 0xec46b803103e5 0xee21d83ec8063)) (q (w 0xe62045c4150115 0x7ce37483970672 0xce64d9859905d5 0xc21cbca0b0de1) (w 0xd1c01843ed900a 0x100e2018a58868f 0x14c426b84551575 0x1c0220ac8850a5e))) (q (q (w 0x86c008443b8112 0x1b84502421b84fa 0x1156328887684fb 0x94644d82510ed9) (w 0x14c64928089122d 0x942350cb1107c5 0xfa41dc83cf0b62 0xb04164847301d2)) (q (w 0x283c1e984df0ca6 0x424247889110e2 0x11a434888790de2 0x1b9e5328ac68d77) (w 0x20dc38880d507c5 0x137c18d46ef88d2 0x1c060838b108df3 0x206447186bb11c1)))) (q (q (q (w 0x183c25384a10936 0x1a0c09086fe8d77 0x1ca60bf89228dff 0xe44510811d05d5) (w 0xe3656082c1071a 0x1cc610280d307c5 0xf8c08b84991265 0x2d24416473981de)) (q (w 0x3ac06c83e28e83 0x18bc573862881b3 0x6bc271852e8c53 0x1d0e18380308a5f) (w 0x1d3e08b810f07c5 0xbac17c86d30ff1 0xcd440646d3835a 0x12402382f88eb3))) (q (q (w 0xa8c2f082a08093 0xf9c1b381ad06d6 0x1d9e36186f08543 0x182a3b4c743103d) (w 0x6b23b6c917036a 0x8041cc87af04ae 0x95e15785a512be 0x1bb43b683490ed1)) (q (w 0x1e523b4c8831246 0x4b409480d514da 0x1ff447e80f31632 0x12fc266825508b6) (w 0x14044b789850fde 0x6b41b6824510ba 0x199448f88f306b6 0x2104344802f124e))))))) (q (q (q (q (q (q (w 0x220c4198323137e 0x1db43b483970dda 0xe5e49186ed122e 0x2c144428897171d) (w 0x1e541ea874288b7 0x1a045c785050166 0x1d0a340c4690436 0x2cc3ca86f1118a)) (q (w 0x11a410d86810a12 0x1bb422d81b5103e 0xe5451e87428437 0x1c2150c2af0542) (w 0xa8410185a50402 0x86c22c86f1055e 0x116c0da81b7103e 0x248c376839708d2))) (q (q (w 0x2c8438c40719106 0x95c06f85a50536 0x2d9401842039106 0x1e5451d82c10437) (w 0x26dc0fe425795aa 0x246412b80e50537 0x95e491820300e2 0xe1c2cd83050061)) (q (w 0x95c16480fb05ea 0x95e4918203115e 0x80c12b83490435 0x249a101c8831246) (w 0xd6c1c2870515fe 0x28ec17c86590ca6 0x2b543ca87970412 0x13f40d388411106)))) (q (q (q (w 0x4aa10dc19d10ba 0x14c423481090566 0x2a8a12bc0e50cf6 0x42417a80330ca6) (w 0x249c38281fd06b6 0x13f434280e504ae 0x86c10481bc84af 0x1a1412b8ad50f2a)) (q (w 0x69c420819d10ba 0x20141c289c4837b 0x249a10dc2c10aaa 0x14c43428a570e0a) (w 0x1cc17a863506b6 0x3416480fb01be 0x86c01881bd000e 0x6740d381b11082))) (q (q (w 0x220c49187290406 0x81a003c0711232 0x249c33d85310036 0xd6c1b584fd0e0a) (w 0x67442e89191106 0x2d9200dc1a71082 0xbd4164879512fe 0x67442e825715aa)) (q (w 0x246400d81a71082 0x18b200dc91d0d0e 0xd5c56a89b30b6a 0xe141c782c105ea) (w 0xe7c2aa8a6b0722 0x26e416081db0d06 0xa6a00dc01b0062 0x2d940dec9191372))))) (q (q (q (q (w 0x1c400387290036 0x1ee40fe42039246 0x38414d420792fe 0x217427e87051082) (w 0x80c103835b06da 0x6c4548927037a 0x1ca4003891d0d0e 0x1c448c88831246)) (q (w 0x6e5708030800f 0x1c0dec4a5103d 0xeaa003c0711232 0x1a0c23b89ed0ee6) (w 0x81e21d89368407 0x24aa04dc09b1061 0xbfc018421b8112 0xa6e5a4803084af))) (q (q (w 0x15ca150c25b1289 0x193c57787d10b7e 0x7600e82010b4e 0x118401843498de2) (w 0x2bac06a82c286af 0x3943c1438588d2 0x1f1458883850066 0x2c42019c4690cea)) (q (w 0x28ec0ba43858226 0xb0407180d30b32 0xe5e5808030871f 0x24cc21dc4951245) (w 0x38c30389410212 0x19dc16084d10e62 0xdac4e2445b905a 0xf8c39c8a3a8a63)))) (q (q (q (w 0x14c42b880db01de 0x116c1608941002e 0x169c18488ec8b4f 0x250222dc8bb08b6) (w 0x16d61a485a78876 0xca2dfc74f0d41 0x16fa019c0170212 0x18b627789e30246)) (q (w 0x1d3c2df82c9161d 0xc401987408c9f 0x1f1400e834908b6 0x70a22dc5b51266) (w 0x11a431645b589de 0x197c515848e8c5b 0x7403e468185f2 0x5d41048a008d13))) (q (q (w 0x256c32746a18b7e 0x11a45098a8f10e2 0x1ce60b283490e33 0x7ba3a0c4130bd1) (w 0x1ea4406896b01d6 0x290c28c87dd0312 0x74c4b4879b09fa 0x12fc22687410062)) (q (w 0x11a401a8123103e 0x7be41285910b8e 0x1d0440c83571019 0x20c401a8b5b0c5a) (w 0x42408b874f03de 0x1a2422d87c50e72 0x21dc51d841283df 0xb0440781151332)))))) (q (q (q (q (q (w 0x15c443b43578cee 0xd5c084838f1696 0xd5e23f80170cee 0x4544c6836d0d01) (w 0x1a84238864e8ae3 0x742b885e28c5b 0x203c22d83570062 0x1c620f7c03303de)) (q (w 0x2a1abc3490ae2 0x11a4091887109d6 0x1ec433886990c5a 0x116c1a487190ef6) (w 0xd4586435786ae 0x7bc00e829b0ae3 0x20120f7c3570e9e 0xa6e16087910a62))) (q (q (w 0x9a21abc01d1691 0x1a42218a6f0882 0x8f40d38ad5025e 0x13c0d88a888c5b) (w 0x1ff4268890902ea 0x279c2798411083a 0x197c236846b178a 0x1e6c23c81610322)) (q (w 0x1c744b4835b075e 0x210419a84cb0e0a 0x171c33781d30c5a 0x2d6c49386750d3e) (w 0x1c141048b328323 0x35456a884102ea 0x1a340c880e501c2 0x207c5ad892709f2)))) (q (q (q (w 0xbf446f4191922e 0x6462ca891b0322 0x7bc2f7875b150d 0x8263e2801d0692) (w 0x2da407d806902e9 0x694034c129025e 0x1f7c51f441181c2 0xd5c24a8190883b)) (q (w 0x1f141a4845b03de 0x132c59d8ace8c5b 0x3542e3869f0c6e 0x4a449b812d1086) (w 0x11344108b5b047a 0xa5413446378cde 0x4bc2e387ff0886 0x2d6c072893700d2))) (q (q (w 0x19bc22686370b32 0x171c25940699042 0x12ce5ad893684d3 0x1ffc421829504d2) (w 0x208403481b1034e 0x11342ca866f0c5a 0xd240f783570322 0x1a6104845b0f8a)) (q (w 0x64403484951255 0x116c1a487c506ae 0x1a600e807d03de 0x1344398829b0bdd) (w 0x29841608677002e 0x1b0410141918eb6 0x1d142aa8ad90bde 0xc24410838f09a2))))) (q (q (q (q (w 0x2082104c2c111c2 0xa6c0af82698946 0x5c0c889170412 0x7bc034803100fa) (w 0x116c1a4801d0f8a 0x1e9c4bb891480d3 0x17ba0c8c5c70cd6 0x1cc20f7c6ad06ee)) (q (w 0x2462104c2c109a2 0x8241abc823093a 0x5c0f788e30536 0x251200bc9290cee) (w 0x5e49480170eb6 0x11a450985710c9d 0x2d244114017802e 0x2b3c25f844283df))) (q (q (w 0x4bc14a845100e6 0x10440708b691002 0x2464459884511d6 0xf6424242098d3e) (w 0xd641ad82f501e6 0x197c48488610a02 0x191416c80c708f2 0x25ac2a183af0c8e)) (q (w 0x1f843ee87070f52 0x64451f878b0fce 0x238c3468209066a 0x1d6c15082fd0b8e) (w 0x74c2c880331252 0x5c018866f1166 0x116c48c86751272 0x1a41a487c5003a)))) (q (q (q (w 0x7400b803103de 0x5e1a487c500d2 0x5a00ecb571031 0x2a5c01840179452) (w 0x1a618488208067 0xeaa0f7c25f0b79 0x18e09380dd00c6 0x19d406ec46908e5)) (q (w 0xc40768b1a824f 0x2c301831a8413 0xc6e56080308537 0x2c6409480d502e9) (w 0x11a40ce8103070a 0x6c4537851882eb 0x14fc0c843498302 0x6464bb85c704e2))) (q (q (w 0xf5407787731225 0xe16008866284e3 0xe121c7c4f50199 0x88c4034385802a) (w 0x136c27583848447 0xf562658842870b 0x209a22dc09d1235 0x260c51f44d185fe)) (q (w 0xd722b8c5c90a7f 0x1fc30d8755048e 0x1ea41a783c90f5a 0x1f743ef84251302) (w 0x1a2c52189890fae 0x171c2f8837b0a6e 0x11ea123c69f0af6 0x132402387e7050a)))))))) (q (q (q (q (q (q (q (w 0x7fc1ad82f70f5a 0x29543ca866b03d2 0x27446282c11236 0x248c00b891d0a4a) (w 0x95c5b0825b176e 0x95c56d88de84af 0x1bac0da8a7284af 0x152c1458986884b)) (q (w 0x237c196864b0192 0x295434f85f1084a 0x27430089231236 0x95c40f855b176e) (w 0x5c48f891d0d16 0x112c1484257841a 0x15ec54689890fae 0x14dc34585f10b8e))) (q (q (w 0x12a4109428b8d3e 0x13ec14584c70a2e 0x15ec29b868b0b92 0x84e2f885c70d3e) (w 0xa3c2e581d50f85 0xa3e5d684728517 0x290a148c57b1461 0x84e33582131306)) (q (w 0x11ee1c28bad024d 0xc2254c1030a4d 0x12c3c744fb936a 0xec0408a7d014a) (w 0x3b607680308a2f 0x1222292c45904f9 0xad438b849100ae 0x8cc01840578212)))) (q (q (q (w 0xbae17580308467 0x71434c85530409 0x11dc32f816104e2 0x1e4401842058cea) (w 0x30633f80c08913 0x57e341827102bd 0x177a293c0e50df1 0x774018454b8dc6)) (q (w 0xb8e171803083bb 0xc2173c2e70061 0xd0c01842e585ca 0x39e07380308687) (w 0x3c2170c2e10061 0x34c01840f18596 0x36e06d803081a7 0xc2071c0e30061))) (q (q (w 0x19dc01840ef81de 0x164633e80308ab7 0xc22cac6830061 0xb0401841e383c6) (w 0xb6e16d80308583 0xc216ec2dd0061 0xb2c0fa41e583ca 0xd4e1a9803083eb)) (q (w 0xc21a8c3510061 0x296c01845bd931e 0x179e2f380308bbf 0xc22f4c5e90061) (w 0x29ac01845ef9646 0x18b654c80308c07 0xc231bc8670061 0x2d2c018464f90ee))))) (q (q (q (q (w 0x19de3c680308cc7 0xc233ec2cb12e1 0x168c018468193ca 0x7a60f480308b47) (w 0xc2341c9ab0061 0xe7c0184689973e 0x1b065dd8030873f 0xc21d1c3a30061)) (q (w 0x76c01846e38fb2 0x1c5e451803083b7 0xc238cc89f0061 0x26cc018471d918a) (w 0x936165824c8e63 0xc230bc6170061 0x248401846078c0e 0x1d0651e80308e73))) (q (q (w 0xc23a1c99b0061 0x1554018476991fe 0xd5616583548aab 0xc22f5c5eb0061) (w 0x1954018436986d2 0xe961d280308cab 0x1aa202ec05d0061 0x216c01846a98596)) (q (w 0x189e31380308edb 0xc22cdc59b0061 0xb2c26e44498892 0x13de27b803089bb) (w 0x47a209c4130061 0x1dc018411f8596 0x1dd6593803080ef 0xc20e2c1c50061)))) (q (q (q (w 0x574018477d907e 0xce619c803082bb 0xc23a2c7450061 0x26c018438d871a) (w 0x7ce0f980308137 0xc22dbc5b70061 0x1bfc018445588aa 0x80e10180308dff)) (q (w 0xc2128c2cb04a1 0x27e4018427184e2 0x81610280308597 0xf22018c15f0061) (w 0x28a0afc5370be2 0x42c3bf40a38b42 0x35432443c98222 0x23f4079812d0252))) (q (q (w 0x1ffc10c86b5080e 0x1f9c45e825512ee 0x25bc122825d0fde 0x282c42f835b035a) (w 0x199447b892f0d86 0xc8c27a89bf1086 0x1a7c34288871066 0x24dc0da86ed082a)) (q (w 0x129c41086f1005e 0x1dfa20ac93300e2 0x4a417c80d500a6 0x70437846c38b32) (w 0x24a41bb89f101ca 0x35432486f08f13 0x1e242cc8129025a 0x1e261bb89f11252)))))) (q (q (q (q (q (w 0xbdc02982210415 0x120c4cb478b825a 0xd02241c5710be2 0x1db23c6c361052e) (w 0x19b42a48469175a 0xa3a3b6c3eb07ce 0x12fc3c8c4690cfe 0xfac1f3876d0d6a)) (q (w 0x20bc5d685ee8edb 0x1db44a187050946 0x25341f583e70d3e 0x25bc3f38977147e) (w 0x1db645682b08bdf 0x16e220bc639082d 0x25e43a3463989f2 0x39454047938996))) (q (q (w 0x2ba41aa86ca8f37 0x297417c8659132a 0x1f3406f82011766 0x51c26189430cf6) (w 0x1bf2261c4bf06ee 0xb640eb80df006e 0x1c0c3a4814b0272 0xaf41c0875d0ebe)) (q (w 0xf941fb835d0d4a 0x19bc487895d0e6e 0x130c2e584070656 0xde2e389670b8a) (w 0x25344b38aa512d5 0x21c44488bac81bf 0xb9a09cc4690dee 0x240a0a5c72f069a)))) (q (q (q (w 0x39c37181db0c92 0x39c33f868083af 0x8de0fe8236869b 0x6c409487190b31) (w 0xe445b4815687ef 0x189c56c83f7077a 0x75c0738237126a 0x24d45b68ad882af)) (q (w 0x1dc3bf823701ce 0x75c0ab865f08da 0x2dea0abc8e1069a 0x1e4c49b41d78cbe) (w 0x1ffc2278b5b14ae 0x69c4f881b11086 0x23840ab8181033a 0xd342cc8128869b))) (q (q (w 0x1e2447043f7922e 0xfdc49a81fd080f 0x27c40e0823687ef 0x157211bc3f703fa) (w 0x262409785c5004e 0xd343368929089a 0x15e4499869f0be2 0x24b448b89370dd6)) (q (w 0x2d6c56c8a130a8e 0x196c11b8935002e 0x1e6c1de84bf08f2 0x55c33f88e107ee) (w 0xd3628a8406846f 0x1bc407181e30bd1 0x130e47c87fe87ef 0xcb407285830a0e))))) (q (q (q (q (w 0x2d8404e89371256 0x95c5db893307ee 0xd3400b892d0de2 0xd6c54280c8869b) (w 0x7dc17b82f90582 0x17c434f837b166e 0x166449b85c70d16 0x95c2bf834d16c2)) (q (w 0x2edc4998017125a 0xd3629f87ac8193 0x24ac49a80c90de1 0x24d44eb8515080e) (w 0x3840bb8aea8193 0xdee2368aea82ef 0x102409780e50efd 0xfde037819b170a))) (q (q (w 0x5420a2c1451269 0x217c0c98a0d05ae 0x17cc20883f71086 0x18640ea87ff0bea) (w 0x1ea41a785430b3e 0x1f843ee87df0e3e 0x24bc57186b70762 0x19bc2bf853711ee)) (q (w 0x24cc22685c7065a 0x27449588e1028a 0x24b40648929122e 0x130a16bc935002e) (w 0x132c421841101c2 0xcb40a2893305ae 0x15fc47080c91252 0x24b448b809d1256)))) (q (q (q (w 0x210a0a2c935002e 0x28041c08a8b142e 0x217c01e810104de 0x2e242e183c703ee) (w 0x27f44c08811166e 0x2ec43e487bf063a 0x24a44978297032e 0x245c2bf8537041a)) (q (w 0xa2c345867b0d2e 0x24cc00b892d0be2 0x1fec04e892b0cde 0x32449a8145126e) (w 0x118442f419791c2 0x1ffc20883f71086 0x23840648929032e 0x51449b87fb1266))) (q (q (w 0x16644e54145926a 0x65e16080e30b6e 0x65c3be85990c9d 0x51649a81450ab6) (w 0x156c3a081970d01 0x1b7c4ff4197910e 0xe4c1ca81a70692 0x1e643df8097050a)) (q (w 0xbc452b85f10b72 0x160c064892903ee 0x245c0a282b71266 0x25e49a8017125a) (w 0xb1c0bd8ac3044d 0x25c16282f3178a 0x87c443859900da 0x19240954097828a))))))) (q (q (q (q (q (q (w 0xc7617b82d78592 0x14d42d681e10ab1 0xd6c01c86d71256 0x18642e282d705ea) (w 0xc740fb85b90f7e 0x242c3fc8a570be2 0x1134443821f012e 0x24cc2c180c91252)) (q (w 0x24b448b8145056e 0x192204bc935002e 0xe1c09282f50592 0x24d40a286970722) (w 0x69c0e04125812e 0x77c1218b5b0cfa 0xb1c177817b044e 0x6243c9421f80da))) (q (q (w 0xcec52b89371086 0x217c10f87bd0ad6 0x25c09285990202 0xadc48b8933089a) (w 0x65c0648929110e 0x24d433a8935028a 0x49633a8934812f 0x171c5af80e107a9)) (q (w 0x24dc336809d1256 0x24cc226858316b6 0x25c09282b7122e 0x24a400b892d032e) (w 0x25e0a289350192 0x17c4229829513b5 0x2dd449a41258b0a 0xa4c01f8916828b)))) (q (q (q (w 0x161427e88e106c2 0x24b42f880971162 0x3244948935002e 0x5144998b5b007f) (w 0x1ca20a2c937126a 0x1ffc3c98453089e 0x23840d381b11086 0x60404b8935080a)) (q (w 0x24a40b28a57028a 0x2a450c41978192 0x23419182590682 0x4840b984890bd2) (w 0xe5c0798599023a 0xcc2d486230c4a 0x25bc3f782550636 0x22c41c688e106c2))) (q (q (w 0x59452b8181012e 0x24a400b892d0d16 0x24d40cb81450192 0x24ac2248338811b) (w 0x2344998581007e 0x51404b88b1110e 0x324494816514ae 0x24d400b892d0d16)) (q (w 0x674543403f832e 0x13dc01f885f012e 0xfe01f885f110e 0x812046c0970809) (w 0x24a425f84cb135e 0x2a649a80970192 0x24d42ad803f0ced 0x16da090c08d0582))))) (q (q (q (q (w 0x166432782f700a6 0xddc01f82c10242 0x14e49a808d0ab6 0x236029839f11c1) (w 0x24d4073855b0d01 0x51656c89348243 0x26042e4873914ad 0x32449486b50fae)) (q (w 0x1a7c054805311c2 0x5c496808d126e 0x55c49540a9926a 0x1ba449980a90cd6) (w 0x24dc0908323028a 0x14c4708935011a 0x8dc07286c2811b 0x1eb40f5835b1256))) (q (q (w 0x25c4588017125a 0x2a649a8053007e 0x1ea405485511265 0x1d1c3eb87dd1302) (w 0x19d404680c91252 0x12cc49a805311c2 0x23649a805311c2 0x238444384bb1265)) (q (w 0x234421893500a6 0x14c07082368153 0x1602090c08d1086 0x384495827314ae) (w 0x22c406489290242 0x23442180a90d16 0x5c4968097007e 0x14c47084b3126a)))) (q (q (q (w 0xb7c0ab403f926a 0x16542f54053807e 0x25e18087ca811b 0xbaa054c5d5095d) (w 0x267c59240c98e9e 0xf6020803c8243 0xf920a2c35f0e41 0xf0a0abc4ff0a06)) (q (w 0x270c1b7419784de 0x27aa0f5c5f10c82 0x5c4a4420589ca 0x14143dd421f8f76) (w 0x96620a8934846f 0x98214ac19f1779 0x13a4070833f177a 0x33c04a42618352))) (q (q (w 0x19ec27087d50d8e 0xcac130884c812b 0x33e19188ef105e 0x208419582611085) (w 0x10f4067849b16a6 0x33e19180950dba 0x2d844358a5d0d25 0xdca130c83708da)) (q (w 0x1f1c22a42b78a02 0x39c341877302c2 0x1aac24242d78e8a 0x255407981f7078a) (w 0xa415f812b178a 0x118c469894d0eb6 0x1afc2eb8b4f0cbe 0x11d40b08837049a)))))) (q (q (q (q (q (w 0x2ef40d4867b029e 0x21ac37085010d1a 0x13843fa82d7052a 0x2284158849d105e) (w 0x2ba41aa8094829f 0x27a4378897f0c0a 0xb5c0a780e501aa 0xa543708bbd0352)) (q (w 0x127441788a10fea 0x284204ac2b109c2 0x187c2fc85f7006e 0x2d7417d85b107f6) (w 0x243c4a682510c26 0xa5c22880c712ba 0x1d8c1a7875f0e36 0x21341958963152a))) (q (q (w 0x228427082d701c2 0x3544f4897f06b6 0xde01788ef01ca 0xdc051860d12a9) (w 0x6cc4048a950eba 0x29dc096886b0302 0x25fc52e887f06b6 0x27a43e6809512c6)) (q (w 0x213419580e501aa 0xbc16b88ef01c2 0xac424e882f09c2 0xac437888a108fe) (w 0x20240c3847c806f 0x28e202850704c2 0xa5c03e85071011 0x28c16b414f8526)))) (q (q (q (w 0xbc47788a109c2 0x28c3b6884c8147 0x28e15888a10cf6 0x25345ae842316f9) (w 0x514319863f0d46 0x1b3c3cd85270016 0x98440a8501167a 0x26043d386f114ba)) (q (w 0x2284487875d0ebe 0x11b42708161075e 0x23bc01b883708d6 0x20bc04a8963005e) (w 0x51634682b1093a 0x58c3e680630705 0x21343cd85e50352 0xc8c19580cf0e1e))) (q (q (w 0x228424e882f05ae 0x13840b0802f11de 0xdc41b846d0cae 0x28a031c47f0562) (w 0x2544b18037028a 0xde031849d105e 0x193a031c0bd1021 0xc0416087f30826)) (q (w 0x165440c86910152 0x1e1204ac8190602 0x25458b40a38e3a 0x1fcc08780a2812b) (w 0x1a44054860b05be 0x25440c83010582 0x28e13a82f2812b 0x2a651f89830109))))) (q (q (q (q (w 0x27f44c084170d71 0x13f401c40bd8be2 0x1eb4418802f1046 0x1a2c59b87b70fd6) (w 0x128440f40cf8be2 0x20ba0b1c82f028b 0xbc411814516b6 0x9462a38162849b)) (q (w 0x208a130c0251545 0x3a40784145828a 0x194c16082c9068a 0x137c378882b07a6) (w 0x204c448887111f6 0x1d443f8427588d2 0xb1412a880d00d6 0x25bc37887ef1056))) (q (q (w 0x203c1ad88290172 0x204c0d6824506da 0x6412688310d0a 0x283415e83168527) (w 0x14dc2fe80a71392 0x26043d488270da2 0x1f843eb87dd10a2 0x12fc26b86b511f6)) (q (w 0xa419a86f902c2 0x5ec162871d005a 0xd9c1ad88290172 0x6b4122836d101e) (w 0x1a14335869f1026 0x164c234824d1062 0x20343788825103e 0x13d428184ff0a5e)))) (q (q (q (w 0x45c17887850526 0x203c13a80f3021e 0xb04046427586da 0x2344158758811b) (w 0x126c03887cf0de2 0x20841ac87e712ee 0x204c0d6835b04ea 0x209434f836d101e)) (q (w 0x20bc0a2824d1062 0x1e7440f408d95b2 0x5c3748827105a 0xd643f487b50b12) (w 0x2e5213ac8251062 0x15e427e85c700b2 0x284c4138823105a 0x1a7c00b86eb0dd2))) (q (q (w 0x1e9c3b086f080b3 0x171c06787e703ee 0x1bb441685b10f5a 0x14dc40f84a11046) (w 0x20bc3358827172e 0x2341ad838b00b2 0x203c1268831104a 0x147c13140cf86da)) (q (w 0x77c01680230df2 0x11a4100843f0b7e 0x128441186ed0de2 0x16441780cf103e) (w 0xe1c1c582751042 0x6b41ad8825011a 0x20c41b6880f1026 0x5c0b14023849a))))))))) (q (q (q (q (q (q (q (q (w 0x23646d86f080b3 0x208c04689510de1 0x16633f853900b2 0x176c37885ab0c51) (w 0x23640986ed0546 0x11ba067c0e90e9d 0xbc43a783bd005a 0x2d9c5568226805b)) (q (w 0x11a4016848f10e2 0x5ec0f0860b1042 0x2b6c417808d0de2 0x204c0d6802300b2) (w 0x20ba016c36b06ce 0x1112046c145013a 0x1ac419382870896 0x1a2c336869f172a))) (q (q (w 0x1d3c55f41458b0a 0x207c24a85171042 0x98c0f681ab1046 0xaa404081450b8a) (w 0x23403e81250fe2 0x20a440980b9105a 0x25dc382880d048a 0x208c27e896f0fce)) (q (w 0x944413868b1062 0x13f4382880d0676 0x209c345802d1046 0xd6c011844900b2) (w 0x204c0d6836706d6 0x934418836d101e 0x432016c0950047 0x12fc5a24059827e)))) (q (q (q (w 0x112436f8b508103 0x2361608017068e 0x1a6348803f00d1 0x1a4086c7fb00f9) (w 0x1a45ad88e080d3 0x221c5a4808c80d3 0x16cc348803f1042 0x5c33886df0d2a)) (q (w 0xfc372408d80d2 0x23604688e10d22 0x217c17584890791 0x144a092c35b06c2) (w 0x7a417583e30216 0x1d54251815e8217 0x9b421581f90e5a 0x1ed417b80f302e6))) (q (q (w 0x1fa40fb804104aa 0x2e241b980390fde 0x42c1b8885f14ae 0x1a0449581dd0af6) (w 0x1d0c16085e70912 0x24cc345820d110e 0x20840ca8017125a 0x24a40928691007e)) (q (w 0x19c4034808d0dba 0xe64d286df11c2 0x11c056808b0149 0x9fc39181190ffe) (w 0x6e4061835b04a6 0xf2433082f314ae 0xb6c23281fb0cc6 0x5c496888703ca))))) (q (q (q (q (w 0xfc41088e1032a 0x78c19189290d22 0xdc402385128083 0x7ec08586630146) (w 0x94051404785ba 0x17a416e81fb008e 0xd4431b83530082 0x1b7c36e80390d7a)) (q (w 0xfc3388887134a 0x23403489330d22 0x10617f88e08073 0x24a4348803f04d1) (w 0xe40208917005e 0xe6348803f1042 0x106281809302e1 0x6b411989c51259))) (q (q (w 0x180c49b84bf07da 0xb041cf80310d02 0x14c4958667110e 0x76c0738595007e) (w 0x128400388e10a2a 0x1e241bb803f11c2 0xc60258abe800f 0x322023c22f00f9)) (q (w 0x79403e404b8892 0x6b41a1855480d3 0x2be4160810905d6 0x29bc1114007800e) (w 0x23622482ea8117 0x28e58c806707c5 0x27a2056c1090cc5 0x111a061c0fd020e)))) (q (q (q (w 0x27403e40c98362 0x49616085548217 0x2da4097802707c5 0x58e2ca8606827f) (w 0x7ca0b8c2b1000d 0x1a440b84173871a 0xe4407d813e82e3 0x1d1456c82eb02e6)) (q (w 0x4941a1805d035a 0x4fc0b88924827f 0x4fc4a18007092a 0x1bfc481400782e2) (w 0x1da407d810507c6 0x17600381b500ba 0x4a209fc5010ae1 0x39c00381b500ba))) (q (q (w 0x176033807c800f 0x28a0b8c4fd0f25 0x674081832f0e1a 0x3f438640a3802e) (w 0x10944344173802e 0x5ee00b886510c2 0x218a02bc01700ad 0xc62051c09d0146)) (q (w 0x65623482b30e2a 0x4243dc874d037d 0x65456c81ab88d2 0x65600b8b5b0cea) (w 0x1a440ca86d5007d 0x116a0cacb5b0542 0x6e60ca85c7092a 0x1d1c42381a702ed)))))) (q (q (q (q (q (w 0x13f42e487e712ee 0xfc04e80a308d2 0x19d434880070372 0x5de0ca85c70c1e) (w 0x6542e38adb1271 0x1ad453a82d88373 0x2740dc41db8cda 0x113449c417782ee)) (q (w 0x15e4375891b0c32 0xa445098ad9013a 0x2760ca8161075e 0x23ac42286eb0735) (w 0x186430d844d050a 0x27407088410b06 0x1ac41918335097e 0x1f5c3d287bf0d66))) (q (q (w 0x27600381950cda 0x5ec4fd85ad10c5 0x206c3e580ff10c2 0x2dc1f1803f00ce) (w 0x1a441bb80d501ca 0x19e0ca811b10a6 0x218457586eb14a1 0x4a41f180f908da)) (q (w 0x46c43e81c116d2 0x17b4245417b8cea 0x13e401f80a308d2 0x183c348806702f6) (w 0x26042e484f513fa 0x1a7c2f88177013a 0x5a401f4067832a 0x13d403385010147)))) (q (q (q (w 0x5dc04e89810b92 0x17c40ca869f0d22 0x29340248bb880cf 0x2b6c04ec86104e6) (w 0x15c01f850110fa 0x1eb42e4835b09ea 0x19c0ca86910236 0x21841b6809c80af)) (q (w 0x46c280887d15b6 0xcd410881da813b 0x3cc11e8a01108a 0x191c32281f7090a) (w 0x24641e288890ad2 0x1bc433a8007032a 0x16142f8868b013a 0x1ed451687ef0e0e))) (q (q (w 0x25dc033807d0fd2 0x65434f80570fce 0x42418c81aa80af 0xfc34b8469013b) (w 0x19d4348801700ae 0x1a5c00b809c80af 0x2b4204ec4690cea 0x2104208808b0882)) (q (w 0x12543f389770e8e 0x27401f881b09f2 0x19c03e858500ae 0x1a44003868b0be2) (w 0xfa02bc60f032a 0x1a4404e8067892a 0x247456d893b0117 0x28a02bc057002e))))) (q (q (q (q (w 0x1bc204ec4f509f2 0xcf410f40a384ae 0x5ee1fe87b882ef 0x22e02b808b0e51) (w 0x25020cac0e11159 0x15c045817f15b6 0x2d940f0822680af 0x1c17c81ad0712)) (q (w 0x22e096811b10a6 0x1e4c1b588d312cd 0x250c22781bf05f2 0x22c42689251012) (w 0x22ac25c8473077e 0x21c427a83cd0a22 0x15c00380550e9a 0x6040da823d0192))) (q (q (w 0x214c1618107025a 0x22e19786350236 0x2afa064caf90585 0x41c04586531572) (w 0x22e31a80c9001e 0x420d5c22b00f9 0x2a9a0dcc4eb09b6 0x143405841bf862a)) (q (w 0x65c3d640b18a1e 0x27f44c0832714fe 0x13043e087bf12ee 0x14dc5af8619098e) (w 0x113434f866d0b8e 0x65e2c185f10d16 0x25520e0c0171259 0x2520efc5830b2e)))) (q (q (q (w 0x1b8410241e1861a 0x7b600b861483cb 0x1dda0f9c30d10f1 0x175418681f98aae) (w 0xf8c27889e9074e 0xf8c2e083a710a6 0x5242538784840b 0x52626f83e30dda)) (q (w 0x27a40a481f30e55 0x1e541d386ad03da 0x526102840f077e 0x9f4285837505e5) (w 0x103c0a488a5005e 0x72c1f18205077e 0xe9c11f82390392 0x7263fd88a08293))) (q (q (w 0x1e5424d841b1141 0xf8c1d381490efe 0x72e15583a68293 0x8fc18385950871) (w 0xefc1f581ed88d2 0x1dfc0e586ad074e 0x1ba42f189dc8397 0x2dd434c86970b5e)) (q (w 0x46c0e588a10cea 0x204a0e5c3a707c6 0xe9c3bf81cb0192 0x72e42983a68193) (w 0x1e540e5849d0191 0x7ce25287868193 0x7e20a4c1cb0292 0x3242d48b4905fe))))))) (q (q (q (q (q (q (w 0x72e1d3885307c6 0x29c459c8b5913b9 0xf8c2d48673075a 0x3260e580c9074e) (w 0x326064814913d1 0x5263958a1f10f1 0x72439589d10ef1 0x5260a4877907c6)) (q (w 0x7262b685af0aad 0x22e20e5c11b10a5 0x72403e41f996ae 0xf8c0e5878503f2) (w 0x17520a4c7790292 0xf8c183873b06d2 0x19ec0a483f507de 0x1de4044877f005e))) (q (q (w 0x7245ad87ba8393 0x5241f483f507de 0xb0c3bf41c98ef2 0x23ec02b89e90112) (w 0xfa41fa83ef0392 0xb0a0e4c7790292 0x2dd43dd41f98292 0xf8c0fc877f0112)) (q (w 0x5241f483f507de 0x2dd411a41498ef2 0x1ddc1f181490f0a 0xf220a4c7790392) (w 0x126c01b41c9822a 0x2c628580b0806f 0x159a0fcc0170e19 0x1c22a4205802e)))) (q (q (q (w 0x87e075829a8423 0xb2a060c3e70181 0x165413842238b2a 0x8be16084ce8457) (w 0xe920e3c1c70405 0x194c26e4203865a 0x8d6337828a8467 0x1a8211cc00705ad)) (q (w 0x1a2c373423d8e9e 0x9360c5878c847f 0x120a0bbc67f02ed 0x15ec0af42518d16) (w 0x95e2d7807c82bf 0x1f2131c2a500f9 0x77403e426d854e 0x9c6156807c83bb))) (q (q (w 0x1f213ac2af00f9 0x16ac03e427d8b5a 0xa1e2d0807c84ff 0x1f2145c5a500f9) (w 0xa7403e4293853e 0x1be037807c852b 0x1f2036c06d00f9 0x19403e406b80d6)) (q (w 0x78e0f1807c80cb 0x1f2110c22100f9 0x80403e41fb83f6 0x79e0f3807c8403) (w 0x1f210ec21d00f9 0x8a403e41ff83fe 0x89e113807c8453 0x82a03ec22d00f9))))) (q (q (q (q (w 0x8340f8420b841a 0x8b610685b283e3 0x1f2039c20d00e5 0x8042ba420d84ea) (w 0x1e5424d877e8537 0x29e20e5c1cb0586 0xfa4169429d84ae 0xfd435680c90756)) (q (w 0x27a414e811b10a6 0xa7e0a483e30396 0x214c1d580c90c4d 0x1ddc14f82fd0236) (w 0x72e0e589e900ae 0xc0c14fc2571425 0x72c3c283e30547 0xa9e10082f8854b))) (q (q (w 0x72c3c282a51069 0xaae13a83988553 0x1a62156c2570d35 0x156c1f182af84ae) (w 0x1dda159c9e90552 0x1e141f1830902fe 0xace15989e90396 0x72c3c284a70f29)) (q (w 0x14743b442bd8566 0x11cc25a81ed073a 0xf8c2ca84690cc2 0x52435683ad0192) (w 0xacc160830d0eee 0x32615481cb0f0a 0x72c3c282b303e6 0x9e0138149887e)))) (q (q (q (w 0x265a0a4c06d0291 0x15c47341ed8bf6 0x90a0f9c017104e 0x1f2136c26d0526) (w 0x190c2bc89550402 0x19b432382cf0a86 0x2f3415e42938b8e 0x886036805d0442)) (q (w 0x18ba11bc509046d 0x176413a86ed04fe 0x11405542bf88b2 0x1b43084045815e) (w 0x4b408282bc815f 0x17415e42c38812 0x6d41618401058b 0x237c36282cb815e))) (q (q (w 0xc14180860b0936 0x2bbc5e280ce85a7 0x79c11440cf85f2 0x33e10080ce85af) (w 0x2c641fe80d10579 0x4240d382db936e 0x5bc3a6856e834f 0x134a0b7c10905f2)) (q (w 0xbbe08482dd80da 0x214426b84df11f5 0xb44118469019e 0x80421f823d05de) (w 0x128425383050c1e 0x33e02e808a805b 0xbbe0ff811705f1 0x11a455f887100bd)))))) (q (q (q (q (q (w 0xc56180840680bf 0x237a18bc06f0259 0x35415e431d8d76 0x3fc07c82bc865f) (w 0x2de07580b681f3 0x197c2368b7b0565 0xce60f1874481ff 0x190a19ec0e90d51)) (q (w 0x24a2166c2cf059a 0x1dc48c849d0096 0x2a8a025c88b0c1e 0xb0402542cf877a) (w 0x2d7c31889188097 0x1a2c11584bf1486 0x171c2bd866b0be2 0x18c1ed8b948457))) (q (q (w 0xacc4948b0b09ea 0x1a4448c85a3093a 0x24e42e3857b0d3e 0x12e02589390456) (w 0x12c115cb5b1289 0x5fc4a0404b91c6 0x2462025c8e30096 0x12c1a3c943094e)) (q (w 0x24ec00b83468097 0x7ac384404b8096 0x7ae34589fd1302 0x1efc14883df0c31) (w 0xd1e2e3857f0f4a 0x20442e483c1071d 0x17c41a389fd1302 0x2b644a286e91282)))) (q (q (q (w 0x1274494893916b6 0x129c4a180171276 0xef43a743499232 0xfc427980b708f2) (w 0x8141278a8f07ce 0x24a423486751116 0x24642538943093a 0x8cc59843538d5a)) (q (w 0xee41e6898d022a 0x1d3a119c469002e 0x22ac279887101d6 0x11a43c181270962) (w 0x1a5c1c5815a86b3 0x70c22880f11002 0xec22f88ab07c2 0x7e418c805f0782))) (q (q (w 0xef43a7848f10e2 0x8cc0588359075e 0x28bc509827d00c2 0xd4c27a8ac70fd2) (w 0x19d408d86ad0d3e 0x151c4a0858308d2 0x24ec24e89290692 0x24642538943002e)) (q (w 0x250c471804b0456 0x109a01dc919094e 0x12e2f889fd1302 0x11a40028afd0115) (w 0x584221832080c3 0x12a41e688ab08ee 0x21c40308bb90256 0x208c084846902d2))))) (q (q (q (q (w 0x33a045c8e30076 0x24a2058c00508d2 0x250c04580cf8d8a 0x238c01d882300ae) (w 0x1f4163826c8077 0xc0401d408b87a2 0x41419c82bc82b7 0xc2c073812b01f6)) (q (w 0xb0a0adc03b02b6 0x9f434c422b96ee 0x24ec2f8888d1272 0x1dc2119c9fd002e) (w 0x151433780e708d2 0x18741428227039e 0x2cdc1ec83db03ee 0x1a642f8868b132e))) (q (q (w 0x5c49d810b1272 0x2ab2161c15b1286 0xf442ff8319886e 0x250215ac017056a) (w 0x42c49c834d053e 0xbf419680171276 0xc860ad89430076 0x2aa44a08653055d)) (q (w 0xd841be8861130e 0x24ec196832106b6 0xbf40858939002e 0xabe0ad89430076) (w 0x20040fb8a6705f5 0x404526819b05f2 0x1a2c1ad836110c2 0x17c42bc810b1272)))) (q (q (q (w 0x5c49d810d1282 0x251433886991232 0x250c01d82fd055e 0x2a0c17d432182b6) (w 0x66c0c08801152a 0x17c40858939149a 0x5c49d810d1282 0xbf415789451232)) (q (w 0xc840ad89430076 0x7dc5bc892885f7 0xc9405e82330782 0x24642bc80171276) (w 0x18841d940bd8d32 0x17c42bc81090586 0x1a6448c80171276 0xc8405e87bf0f4a))) (q (q (w 0x2514338810d1282 0x250c01d82fd055e 0xf1415b423382b6 0x4ac0ff8bb8856f) (w 0xadc49481090466 0x42c49c82fb10c2 0x250448c80171276 0xbf41578945021a)) (q (w 0x8ce0ad89430076 0xdfc2a283df0c39 0x1e943df823305aa 0x17c448c8321017a) (w 0x43434c89410af2 0xabc33789450ce2 0xec17e810b1272 0x56c4a180171276)))))))) (q (q (q (q (q (q (w 0x42415b8928817b 0xec589866310c2 0x8ce16080171276 0x1bcc11986370249) (w 0xec1bb888b0636 0x78c17041258c1e 0x2f4092423381c6 0x1dc2092c15b1286)) (q (w 0x156c073874501fe 0xabe39880ff8066 0x250c05e81251272 0x24a2092c91902b6) (w 0x218401a87730102 0x13dc3a280ff0406 0x250c2ad803b1116 0x24e433582b78582))) (q (q (w 0xcc5ba85a9128a 0x250c05e81251282 0x121c15940bd82b6 0xd42f441259572) (w 0x168c092803581de 0x24a401982c10b52 0x24642538943093a 0x2042019c8231116)) (q (w 0x2a3c1e084f515ea 0x7e4092415b957e 0xcc16080350e9e 0x129c24e89431252) (w 0x2f4411888b1232 0x2f4411803b05fe 0x278c07582b28067 0x11a42b740bd8b6a)))) (q (q (q (w 0x11a40188b308587 0xa41304031802e 0x1e1c08781f88053 0xcc33a80290266) (w 0x986100814883f3 0xcc01d87b90616 0x250c48c84a71046 0x4ce019813303f2)) (q (w 0x10fc17a82790415 0xea0fcc2c9021e 0xbf4157420b8612 0x24e406789430076) (w 0x33e10588230266 0x2b6450986db0459 0x24a40448943002e 0x9e6067853d0266))) (q (q (w 0x208c34882fd056d 0x2514335803b0416 0x24a415880cf04f2 0x2ee41bd40cf8266) (w 0x1b43c382b10cea 0x4cc494803300ba 0xd5c4944033819e 0xac213cc1330417)) (q (w 0x33c13c80330216 0x1f2019c1331252 0x33e17c82f709da 0x41608280fb0565) (w 0x3ec0d880730255 0xe8a039c2bd0802 0xa2c03e413380d2 0x1eac20e41b18402))))) (q (q (q (q (w 0x33e06781aa84f3 0x265c4d1826f0851 0x1a2c29b87250da2 0x7542a141ab8d3e) (w 0x2bc40eac66d0ba6 0x9be33683330ba6 0x8ba09dc4310275 0xade1a183ed03f6)) (q (w 0x2ca17dc1cf044d 0x52415e8ab10632 0x3220a4c05d00da 0x13640058011002a) (w 0x142444940c989ca 0x4ee09d848a8633 0x54008800b0579 0x11642f0862a8017))) (q (q (w 0xb2407883448023 0x3c6442800a802b 0x9dc11d8b050015 0x225c07841a38346) (w 0x1b415440f1960a 0x884096405d80ba 0x8ee0ee85de8443 0x9de0ff8065044d)) (q (w 0x1dd2154c3070129 0x8ea18dc1ff022e 0x12b211dc59106a2 0xbc41843218956) (w 0xcce14b8b06864b 0x94e1788253044d 0xbc64168597103d 0x2092175c10905d5)))) (q (q (q (w 0xf8a1a1c8e5000e 0xc82032c06500d6 0x3c15e406b8576 0x89a004c0130012) (w 0xc74476400f83ea 0x6f625081bc8027 0xb3a112c0eb0449 0x3940e542cf8cfe)) (q (w 0x424153816e8397 0x2bbc07482bc854f 0xbba18ec469087e 0x10fc02e432186da) (w 0xd1614582010116 0x203a0fac27f03e9 0xd121a4c109022a 0x19642c543458012))) (q (q (w 0xd4e5cc8a4686a3 0x2e645594357821a 0x44c599815a86b3 0x1d341dc83cd104a) (w 0x44e00b882708d2 0x1454089810b077d 0xd645cc82ff0227 0x93c0938123017a)) (q (w 0x12fc1a9835708d2 0x5e437a43538012 0x1745628357854e 0x1184435846901aa) (w 0x1741ab816886b3 0x291c230886b01aa 0x11a433d884d08ee 0x35438082b286af)))))) (q (q (q (q (q (w 0x12fc1ab435f88d2 0x47c161435786a6 0x5e40b743698d52 0x41c1e6836b825a) (w 0x35402e82a5077e 0x48c1b4810b06df 0x11a412781270386 0x12fc1a98357002e)) (q (w 0x18ea1a9c0090a2a 0x20bc07081030332 0x443582ff08d2 0x194c02c82bc86af) (w 0x11dc438877b043e 0x20bc07081030e02 0x21ac1ab82ff08d2 0x132c42684bf0002))) (q (q (w 0x1ec202cc35312ce 0x1a521abc3770a2a 0x16213ec67304fa 0x1621a9c35306ae) (w 0xad202cc353053e 0xad634c86510ca6 0x30621980c10f75 0x264202cc2fd00b1)) (q (w 0x6642a643538a1e 0x8b4509435790d6 0x42416d4371802e 0x70c091836885b7) (w 0x24ea1b4c01708d2 0xbf415640838106 0x2d8449c43818db6 0xd743a7815a8707)))) (q (q (q (w 0x24f44a085f1046a 0x48c0858b610706 0xbf400b808308d2 0x1ab41d487570702) (w 0x20e0a38059097e 0x13420a3c2fd053d 0xcb455a8ab30ae2 0x14242828bad09ea)) (q (w 0x5c1278127165e 0x2efc0a380090542 0x20e02c84bf0106 0x3600b800d03f1) (w 0xda20fccb610541 0x5ba041c083097e 0x5c49d815b06b6 0x95c4a0810b1272))) (q (q (w 0x48c2dd82fd1426 0x1745c5415b88d2 0x2b6406a82bd0a46 0x11a412781c30246) (w 0x56c17e82358012 0x20e02c84bf0106 0x13d41e083731299 0x2b14243886b0272)) (q (w 0x1c44234859d0e9e 0x20c523413992c6 0xb6e0d482da82b7 0x20c0ad80591286) (w 0xd56574835486bb 0x149436483190015 0xcf423b43738dc2 0x177409e82f4867b))))) (q (q (q (q (w 0x8dc0f283550212 0xddc1b986e10a16 0x1c0409c8954827b 0xc5a09cc4690dde) (w 0x4f409c41e58366 0x56c1ae84bf0273 0x4f602c80831286 0xd0413f8285001d)) (q (w 0x2ab4574868b0116 0xd14153895516ce 0xd842348377009a 0x240618abf10d6) (w 0x21ac2938187001f 0x13d4284850b046e 0x56c19580591286 0xd74426813d12ce))) (q (q (w 0x22e0ad81690106 0x2d740c8814f1341 0x25540bb835f129a 0x61c1b085ef0d16) (w 0x142c11b886b0a4e 0xcac27a85090a0a 0x5a44b1892508d2 0x213409e89670116)) (q (w 0x20c4a1815b06ba 0xa8c40c405980b2 0xab2041c05902fe 0x128c471408b8dd2) (w 0x1645ad881911be 0x49415d81da8187 0x2c540a282150d5e 0x25dc1a7881f14fe)))) (q (w 0x1fbc3f387eb0e0e 0x20b42f8869f0b92 0x2e441388291062 0x20c06180170606) (w 0xda434e84690246 0x12fc12784f50cea 0xee02c803b0012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,563003284097769503),(1,1823994134176776196),(3,12953264180),(4,163),(5,14631420108),(6,136903627268137),(7,1520415934703759667757953268544587582278137135483408785440),(8,77380144857960215316136109),(9,131954281226304),(10,7563971300326324076597),(11,2040039),(13,12953296948),(14,864774695634247721),(16,126034243265919892595023877),(17,106115691118616),(19,968365190423847046),(20,134154848116869),(22,8523364102501734883381),(23,16980385985),(24,1121514515386777737),(25,1835104),(26,136903627153460),(27,139104864624713),(28,139104932773974),(29,616561847342802360948954144809),(30,32039153918680209994088487),(31,117658012811350),(32,86441110967250403264249873),(33,130868802688602808906743815),(34,7674638256168252833927),(35,1044931881580167208),(36,12751806599),(37,124829523650766980271374439),(38,1843241),(39,113260906135695),(41,1031441972680376372),(42,122060220809351),(43,16711688345),(44,968339896823980085),(46,689131016530862120),(47,126458267156630),(48,118210453250183),(49,4501514517374651056198),(50,1080944184649654312),(51,963854440950669385),(52,125905154768936),(53,124828195341077384589451355),(54,84121834528808),(55,84122371432488),(56,1013416027151532104),(57,7121132344567728734249),(59,125906027847732),(62,1044931881714384936),(63,107598678099293235598630948),(64,66797763742192079183773727),(65,75264524570011684951531573),(66,1720443782971269151),(67,68009641239055924328562821),(68,16979533911),(69,136905372475432),(70,1031430428412788788),(74,105563317805080),(75,46246947236037755016749086),(76,136905574195425),(77,138546787024920),(78,84120693383263),(80,9298194926832661831741),(81,16711950408),(83,107599010100150317097787465),(84,37783101282029215551029279),(86,118209245290548),(87,1013416029299187752),(88,968380033025499176),(89,14899929235),(90,130869245478019521155612691),(91,999917325649158293),(92,548888),(93,8523427206779433664659),(94,9335174015812285546616),(96,74962293187207959471120504),(97,626472923775783132277783633973),(100,1139534415615680718),(102,14899929286),(103,1044926383082504232),(105,84122639949876),(107,8412724226536854765700),(108,131951932645510),(109,10000425012),(110,134155184300228),(111,41875712469343485468889497197154435108),(113,84122639835188),(115,10268876852),(116,134155184259205),(118,10537312308),(119,10000310324),(120,1153054010859249824),(124,87421443301508),(127,1121480428714131508),(130,84122774044792),(133,16711983144),(134,139104932995112),(137,338958294044843073244228244393905682186264),(143,702645114753835061),(144,2292167330180651074158434042773535),(145,136903963328645),(146,7932901681499019968632),(147,136903963369668),(153,125904013918248),(156,42041865961419186626150562866569682997),(157,633898146602609602275906805936),(159,37783101291044112863559711),(161,136349642825769),(163,136905371426869),(164,1035946122063978536),(165,8191322751509583790132),(167,614086267208272224519297966129),(169,1134992872836702269),(171,15053020597939398524959),(172,103914654621847),(174,896305396557455412),(175,7261909810680393186430861930250312),(176,14765555860),(177,10067542068),(179,703178657696796512912113115156),(180,14899929241),(181,5760439563852157033776580529463316),(183,126458267156633),(184,37782510891624570758094877),(185,136903627317395),(186,8523364142087241146481),(189,126458266910873),(190,539799287709512536491860082830),(191,16712081601),(194,386578382959305066761281567924922548912145),(202,1099002015009448089),(203,2535581006945672002919284488028213),(208,9445746393866841890961),(209,9445818456958974828703),(211,118210453282969),(213,4259929638040117430992961071562445587168575532),(214,106115691282594),(216,1085494515601571880),(220,139103053660295),(222,10201538657),(223,1720439936224043067),(224,136903559790678),(225,136903963369620),(226,116009483796532),(227,990882637664010292),(228,87421308928086),(229,84122639941766),(230,122060220670111),(232,37782141889192951520952351),(234,107599010100150317097590829),(235,116008745599111),(236,10773132750418941878276),(238,95118829191208),(239,1117019159009239113),(240,105563317805121),(241,90718635196456),(242,1013394038865403944),(243,125905155432488),(244,12751790132),(245,8377167517401550250443651259580466),(246,108203214755541699464388678),(247,1135037413527748797),(248,1026915284114505769),(249,136896043286552),(250,72846377589229610902921256),(252,136904298168416),(253,11745419304),(254,14362288225),(255,11208286248),(256,15503515688),(257,9002812832824961802301),(258,136904097587406),(259,138552827412601),(260,106113879220276),(261,123159664853088),(262,8892375584755567099944),(263,15503908999),(264,950343644082241588),(265,20771479608898945047914788972629917762),(267,136349643374679),(268,1711436585998581820),(269,1139536064412590180),(270,91820295004200),(271,119860593139845),(272,1049426684376432680),(273,120960373202996),(274,1031445275376590981),(275,792724804889280552),(276,1044931881714614312),(277,10738671752),(278,1080992019110461481),(279,869289297223893044),(280,1769972931565568044),(281,846760851511083048),(282,75263934296753961213272104),(283,9150598493086072537208),(284,120957151944756),(285,139099831173160),(286,8855477605101806321777),(287,115465624150917801633890374),(288,8892402629996791210129),(289,102266259734690),(291,20771540473459823321091086328200233025),(293,67103316016394208050987140),(294,309520677302411235046921068561),(295,1121518367771648162),(296,886402851229627825640715247676),(297,57733181494537814767894568),(298,3547423),(299,136905372803112),(300,9150598488136793063510),(301,138555177050236),(304,8523364120095532040232),(305,106114751766568),(307,945897415690972116777819766831),(308,963853889651261513),(310,1085469776657268776),(311,37783433336941040000999469),(312,106114751537192),(313,87971601784980),(314,132504104607784),(315,792723704102576168),(316,1607853794032132156),(317,1035951624051941510),(318,140754200338472),(319,132506789388328),(320,131957436178623),(321,131402243891334),(323,128108608659496),(325,132506789404712),(327,9003042553245839540430),(328,13134644792563942072388),(329,32521176962598593451168900026826404856824666062868),(330,97318524297256),(332,131406002446473),(333,1044962122311188520),(334,136905372737576),(335,16712081448),(336,138555176222816),(338,1121476580557750325),(340,105563317805109),(341,9445818439365110792232),(342,140754200436776),(343,1121522211565273140),(344,16644833367),(345,80273342496888),(346,136904768675993),(347,869298642803392552),(348,8855301951524279926928),(350,9798992004),(351,8892362091551488745512),(352,1466420),(353,126458266828934),(354,689131016531509288),(357,123708011388968),(358,37783101291044110581784596),(359,125908510998661),(361,8120885301),(363,8560320671284064198696),(365,123709487816857),(366,84122706944040),(367,117655865049153),(368,103365100077108),(369,1098981675118133300),(370,1098981675118002228),(371,1098976176620339252),(372,9445602263832338890897),(373,118210251923508),(374,13208413752811003355174),(375,118210251776040),(376,1080947481573662744),(381,792724803009445925),(394,7895895580817572413493),(396,9445818456959310553295),(397,118206560108584),(398,990910128273539206),(400,968380033428152360),(402,1013416029232005144),(403,1711436585125765173),(407,84122639843460),(409,111225344864159682557124625),(412,84121565429800),(413,869298643609600157),(414,73752592509726505716342837),(415,8117513251718782230676),(416,309520676601304354207497060384),(417,1026875694917255192),(418,8892371093249694539816),(419,124523971615292470328074313),(420,118207633670168),(421,140753863630873),(422,4612194981816908103740),(423,3481969),(424,1139540462862303411),(425,1031446924644360351),(426,7084410015747748888629),(427,74961333623207968008765470),(428,337595834091535290759144221318263083434013),(431,8523364120096337330296),(436,9187469458833348427829),(437,69521462844059393333575816),(439,2776755874882171536315148134307210266702946344),(440,136905305653289),(445,1099003663337283716),(450,139104328851662),(464,15235268774),(474,131407076245678),(475,107598678076773038438522948),(479,125358017388676),(486,123160269267102),(488,118209446723737),(490,7895909093815544946774),(502,869298643609600052),(503,932334193106534532),(505,8523409190178344132761),(508,37783101291044112863666241),(510,118208238657671),(511,37783433336941040001228877),(513,14020088513050675093573),(517,262463237744553761983627837444),(518,126035128835749417312296977),(525,16712081633),(527,1044962122311327879),(534,1013428127551504537),(535,126941269766614630185615374),(538,7637744768020833730696),(541,131948912320599),(542,16644751385),(543,14429765779),(545,120956547833989),(555,9150598490336890331256),(560,436884901539864605),(573,76473745650163821938663630),(576,4237311749011144477127889244471517599710527534),(596,968380033428299924),(603,4612194981816907989030),(612,4612194981816908103728),(618,127008022872199),(627,932334193576419462),(635,89071113412660),(637,1098981675117879348),(664,127006546477231),(669,1080994217999302828),(676,1117016417478754424),(677,1139543211641413805),(685,16712114228),(688,1085491220019945617),(696,4612194981816908365884),(712,16980549684),(714,2007092),(717,12617670708),(718,15101255839),(721,15302025268),(723,131956428636247),(730,1139547609352085652),(732,15237519568823500128294),(734,134698496884788),(735,8855477605106101403780),(740,1720443784716410974),(742,896314743211597958),(743,126035017979635242799374362),(751,134153036398644),(768,136904298406012),(771,134150486130740),(772,279805582186631672750512873504),(779,9335182999372375965748),(790,623995531359238160629116338228),(792,7727890247903465320234632484626505),(795,1139514621251829812),(796,124825760307802113252712486),(798,210013029646387),(805,4612194981816908169281),(807,1098983872262209588),(810,77380587593326032367927348),(817,11745280052),(828,105559626539072),(830,1135011021691519029),(836,968358592548855860),(859,1711436585126035516),(864,97867541979188),(866,15033376855),(870,106114818867350),(873,77380550483638713750618262),(874,138546787393623),(890,118208238657672),(892,123708816654469),(893,1751958533056086060),(895,689133765310586932),(896,1040449725516685447),(898,37783285731459402226376733),(899,3547445),(901,864774699459543081),(905,3547409),(907,968361891083739188),(911,3547421),(913,279805582186631672750512799761),(914,33551491928950896100589612),(916,136902150586440),(921,2535603293493525574025291447631910),(922,14499618272979467206722),(926,1819512527466643500),(927,1842030525603495980),(930,11007107124),(931,1711436584387518493),(933,210017861746739),(934,118211594215559),(935,131955824976004),(946,9003038049645675249796),(947,132506252222623),(949,8486515702030119624841),(953,14765301893),(957,120410952949910),(960,7727890247903576009709022910128169),(962,684627416702812184),(964,963876433397809238),(965,70428415296562457742614678),(967,126457864577158),(968,1031445275578392782),(969,37782510954689810357551133),(971,1040437628338716822),(973,125908846583941),(976,864775251229179968),(979,3416421),(980,3449189),(982,1720443784716410942),(984,1135044011402985664),(986,3449191),(987,3481959),(988,126458266853510),(989,1117012568181407864),(999,14020088513050473963580),(1001,127006345150599),(1032,1612350795918647366),(1034,8117297059694409482372),(1051,139103322128532),(1054,16712081637),(1063,9224471041622993944754),(1064,1040455223410835663),(1068,131957436039345),(1079,9335174030108284944436),(1080,118211594543254),(1081,105559559241769),(1099,1153045214363574432),(1100,9003038048546163638420),(1109,1008928926910234782),(1150,389300641935232441916208542080267184160785),(1176,104464746012807),(1205,107599010140684363212816420),(1211,3416445),(1213,1071984270166614182),(1216,3383679),(1219,4612194981816908087344),(1221,1139547059999326328),(1227,108203214782563847118823494),(1230,8597047495454515265576),(1236,1720443785052012606),(1238,3121511),(1245,3137905),(1247,1085491218207752349),(1252,262470492037476332793191841836),(1255,1720443785253339230),(1257,11946606655),(1263,105561237028917),(1265,16979828883),(1267,1135030266232430748),(1278,3383655),(1280,14161330326),(1281,1008911877768216629),(1289,2040040),(1293,1711436585662906428),(1297,123705729687700),(1311,1711436585461653564),(1312,108203214755541699464142895),(1313,1711436585461653596),(1314,1117010915222388856),(1317,855767502150860824),(1318,87971601784968),(1321,83569393983560),(1328,10201342039),(1340,136905372795105),(1343,14020088513050473570349),(1349,139102315061401),(1351,14899929238),(1353,14093821435702678134815),(1357,37783101313563761341874224),(1359,968378385436033183),(1363,1720439936224051259),(1367,136905574064321),(1369,1080947480969355317),(1371,107600485893726007131431013),(1374,963875878273024025),(1375,14430027926),(1378,9150584977888807780472),(1379,1720442135448969310),(1381,105557948538905),(1382,16643711001),(1385,136353804124185),(1388,2097401),(1389,16711950529),(1391,105558955261977),(1396,105565935476894),(1397,1099003667498041476),(1399,16443228326),(1409,13356122247),(1413,14899929223),(1416,1040449725516660871),(1417,97868280225945),(1420,87971199107205),(1434,83569326497816),(1435,108203214782563847118823462),(1439,864796144500588702),(1440,16643792921),(1442,37783211921961261162004511),(1450,1044958820420599941),(1453,16980582593),(1454,9150666049822886010953),(1455,309520072839564499570479824976),(1456,16980582625),(1459,8486515702034146181257),(1460,87971199090823),(1463,139104933019889),(1466,16980582641),(1468,118210788901017),(1469,97866803740807),(1482,36876406948852789460844624),(1484,139102650605721),(1490,1008911876090142745),(1503,1121517267924000921),(1511,1008889887535661097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3209ec1971049 0xec08583bf0642 0x70c091836901b2 0x12fc234824f024e) (w 0x2404180c30f62 0x20e520803c8077 0x2552061cb411285 0x3660fb82010b72)) (q (w 0xec061c0c3105d 0x12fc0748ac48077 0x14243c8414588d2 0x894562415b8a0a) (w 0x14c419d417788d2 0x3a43c7833f0ca6 0x2b14066805501d6 0x240d7852d08d2))) (q (q (w 0xaf442c82d680ab 0x107c21f85730796 0x64629c82010536 0x65e21f820116cd) (w 0x12fc33f815b0289 0x1be43dd41db8076 0x50411384bd004a 0x2bbc0d6836704c6)) (q (w 0x20444aa820110a2 0x2cc32683c10ee6 0x12fc0a280cd158a 0x1f5c4fe859d08d2) (w 0xcd40ed894d0f9e 0xbc4b3869f109a 0x2401d805911de 0x9413182268167)))) (q (q (q (w 0x73c18e86f9035a 0x10fc16c820f057a 0x15c406c874b12aa 0x260405984f5046e) (w 0x1f3c3f087d70e0e 0x24940ed894d16ba 0x12fc42680cb066a 0x259c4b1869f0cda)) (q (w 0xec02c88ef005e 0x152059c009105e 0x51602c88ef097e 0x56a0c8c2870321) (w 0x37a0edc145097e 0x18c5ca82d507ae 0x25342e3869f0ae2 0x3ac04340df92ce))) (q (q (w 0x80421f823d035e 0x258c5ae80df12aa 0x8dc0ed8925005e 0x2cc0a284f50a16) (w 0x50c01d805911de 0xcf408f824a810f 0x2423480e908ee 0x5641b383948167)) (q (w 0x2a3c25e80bf0282 0x11643dd80b30c9a 0x68c078852b0632 0xec37684bf08d2) (w 0x21c02c88ef04ea 0x2fe00489be8167 0x164477803b0166 0x5458140b3810e))))) (q (q (q (q (w 0x561618abf000a 0x14dc34f826f0e49 0x2724049842e81bf 0x1b641ef83d906ca) (w 0x1e9c3f581d50a82 0x2cdc3d987b70f6a 0x7ec121831301be 0x89c2e285e103ee)) (q (w 0x1be401580250842 0x5452287730776 0x255434585370afe 0x9d4336890f12ba) (w 0x11641fd84f50d3e 0x131411b82bf129a 0x2024059850b10d6 0xbc4b3884d0ac2))) (q (q (w 0x12fc043805911de 0x2bba015c0090076 0x3740048201035a 0xa2c31785e10832) (w 0x9d437684bf0056 0x8dc22c805911de 0x2fc01d80870166 0xec02c88ef010e)) (q (w 0x2b6c015c9250286 0x14540fc40878076 0x2ce01d802b0127 0x37600484bf049d) (w 0x2cdc54d83270105 0x23942bd85c700c6 0x25dc3da8a7f0216 0x13d42e487e70fd2)))) (q (q (q (w 0x17c4059869f01ba 0x23a447388ed0d16 0xac00b8059010e 0xac20d803b009a) (w 0x184159402b8076 0x11a423b80e901aa 0x23bc01584bf0cf6 0x213201dc96700b2)) (q (w 0x3f402e4063834e 0x20e015812f0252 0x250c01d84cb00c5 0xee02c88ef0056) (w 0x20c05880af065d 0x23bc015803b036a 0x241f9406380b2 0xec02680628107))) (q (q (w 0x18e081836a8077 0x49c0e1812306dd 0x5c25f8469049e 0x24015803b0216) (w 0x1b2c1aa816e810f 0xd4c2a7847b0d4e 0x5c5098b75045a 0x15c33a8127049e)) (q (w 0x48c152810710e2 0x240e180d508d2 0x20ec26588f1015f 0x15c02c88e3097e) (w 0x2efc043802b0076 0x166015803b097e 0x16402684bf0469 0x2b1a015c02b0076)))))) (q (q (q (q (q (w 0x25540c187ad02d6 0x26042ce819110d6 0x1ad43f087d70e3e 0x258c336802b0d3e) (w 0x259c19a882f0196 0xee42680c3005e 0x225c2a484570a65 0x61202cc1b70342)) (q (w 0x114430c85f90bee 0x1940878196810f 0x13c17d406588d2 0xa4c052843505b2) (w 0x20240db827100ca 0x19b4487895d010e 0xd3c3ee87a9124a 0x60c0aa80750fbe))) (q (q (w 0x32c383859d10d6 0x1adc3f0871f105e 0x259c19a89630b8e 0x2d7401580c3005e) (w 0x2134492803b129a 0x13e0ad81768077 0x87c21f85bf12a9 0x142428280d90b92)) (q (w 0xbc4b3805509ea 0x2604271846912c6 0x25345ae8a430fae 0xbc4b3802b009e) (w 0x30c271892512c6 0xee0a188ef0076 0x7aa027c50b0399 0x241214055859a)))) (q (q (q (w 0x1d600483ec80cb 0xba2043c0090c6d 0x241f740a58012 0x36600486168167) (w 0x1e5a06ec0090359 0x2440a40df8012 0x47e004865481fb 0x13da05dc0090175)) (q (w 0x2427341238012 0x506004822e824f 0x1b4a0a2c00902b9 0x240ca41598012) (w 0x236004808c82bb 0x2da0b5c0090471 0x2409240b78012 0x5de0048252824b))) (q (q (w 0xada0c8c00904d9 0xa402340098012 0xa613f867f03ce 0x11e145820116a9) (w 0x11c4aa857f0355 0x243c4ae8029129a 0x1784145862e808f 0x56411b8521002a)) (q (w 0x1ec0238a45158a 0x3c402c880900f2 0x249413a86ed08d2 0x5543eb898113fa) (w 0x60c0a88137026a 0x1a7c35a87e10e3e 0xbc4b3866d066a 0x21ac015882f0196))))) (q (q (q (q (w 0xec05f884d0ece 0x90200ac0c311de 0x97c02280ab0506 0xe641b680dd04ba) (w 0x1bb422e81b7014a 0xbfc0a180148077 0xe141474015905e 0x11623488710ef6)) (q (w 0x1e6c023c0bb0565 0x21c424683850a22 0x1143dc84691622 0x5433d810900c2) (w 0x2264074835e808b 0x11a4438877b070a 0x35c23940598206 0x1ee41c2805901d2))) (q (q (w 0x4240b4806110e2 0x5433d8469008a 0x35402e404591de 0x6740ba817a80b3) (w 0x6240b84079802a 0x1ec03c886a80f7 0x250c492844d12ce 0x3941674079909a)) (q (w 0x258c022807880f7 0x12c3df404591de 0x27428c40798c3a 0x21ac081804b0f32) (w 0x5401584610d16 0x77c4aa844d0326 0x258c4928045109a 0xb7415e404b9286)))) (q (q (q (w 0xa042bb409d879e 0x280432e809d0926 0x80421f82f905ee 0xbf402580150212) (w 0xb2c4774045808a 0x4e2025c04d002a 0x1a2c03c409d89c2 0xa5c0ef89550be2)) (q (w 0x79440484510096 0x258c49280150212 0x17341134079808a 0x17415c83cf0256) (w 0x10fc17c82f716f2 0x424100808303ca 0xddc00a80790107 0x11402680450096))) (q (q (w 0x30403d8046808b 0x1ee2023c4690e02 0x152a025c01500c2 0x274c31e40799316) (w 0x22ac22140a58576 0x31c03984a90256 0x1c1c4c080a505b2 0x250c3a387e10fae)) (q (w 0x424234887100c2 0xcd400a816909ea 0x19bc0e9807912ce 0x11a40238871129a) (w 0x37c0228345109a 0x23bc00a81090096 0x6d437680f0808f 0x5447780470097))))))) (q (q (q (q (q (q (w 0x27400a4047808a 0x11dc17e835880c3 0x2134023867b0372 0x1ce002801508d2) (w 0x202454f819b02f9 0x1c14227877b06b6 0x1184345879310d6 0x11c4268193124a)) (q (w 0x13d455f80510e9a 0x11a4438807312ce 0x543dc81690212 0x11a028c94312aa) (w 0x3a030c05100c2 0x167416e887109ea 0x54084846902d2 0x20240c7806112ce))) (q (q (w 0x11c195804503ca 0x540288109109a 0xbf40228015068a 0x69c00a400f808e) (w 0x482022c8ef001e 0x172023c18d09fa 0x146096812901a2 0x3844b3800106ad)) (q (w 0x11400780151732 0x3c00a82db1286 0x279c45582048003 0x454161400f86d2) (w 0x4f441840158642 0x2e44148827105a 0x5c5ad810b0946 0xbfc47640458002)))) (q (q (q (w 0x3ac089847280c3 0x16d405e84ef016e 0x11a40008671105a 0xe141a4887080e7) (w 0x4234807306d2 0x11340228819008e 0x5c2518827105a 0x4f2023c02b0002)) (q (w 0x11c379883104fa 0x2e44148827105a 0x400b80450946 0x163c4a340458a2a) (w 0x2d6c40c40478b06 0x8b434c407385fa 0x1ce181807280f3 0x45416780eb001d))) (q (q (w 0x5c011805f0e9e 0x3c17e8818801f 0x1e418180730a2a 0x402280170cea) (w 0x207c5ad8aca801f 0x246a022c00f0002 0x249c10980738216 0x23cc015847f008a)) (q (w 0x400b891d123e 0x207c181800f1246 0x2d845d2400f801e 0x3c5b0882316b6) (w 0x18c45af40458002 0x171c52185f10d16 0x11c47288e700f3 0x24ec03c8938813b))))) (q (q (q (q (w 0x5c0238675155e 0x11c17f809c808f 0xa8433680170216 0x203c1b087ac808f) (w 0x286c3eb859d1302 0x208c5578819065a 0x19b400b8047104e 0x182023c6750542)) (q (w 0x11c4168941155e 0x3c000802b0cea 0x91c0394045808a 0x2abc49388df0cda) (w 0x247c23f867516c2 0x24644918017123a 0x3c000802b008a 0x56c26f800a8057))) (q (q (w 0xc0c01540458a12 0x3e015800f166a 0xf341aa853b06a1 0x5e4581838515d2) (w 0x5a437a8abf10e2 0x2a2c084816f0f72 0x174085801708d2 0x4007805702e6)) (q (w 0x400780570f62 0x814093812e8057 0x8d428d85291616 0xac0b9805d15b2) (w 0x21c2015c00f0002 0x1ec1c280b3020e 0x1bcc1168a8b015e 0x5c2348ad91426)))) (q (q (q (w 0xac026817300ae 0x2062007c001001e 0x3c04588df0946 0x29e4471402b8002) (w 0x3c12b802b0116 0x5fc000402b8002 0x76015801d001e 0x7400781470001)) (q (w 0xae12b82b4803b 0x5c547803100c5 0x22ac3b240318206 0x5a44388005079a) (w 0x5c23486750f72 0x1454018883d0212 0xbf402b88728063 0x3c00e802b0062))) (q (q (w 0xe8414d40018002 0x2b4a007c2010516 0x24d200ec82f0002 0xae28a80010562) (w 0x8aa018c0d50395 0x11e0cf8a2300b2 0x249400080371269 0x1860e88966806f)) (q (w 0x6cc4048297006e 0x44b189350456 0x21ac42681870656 0x7416588ef008e) (w 0x182031c02b1286 0x354236814f106e 0xcac0c3806300ba 0x258c0008935109a)))))) (q (q (q (q (q (w 0x11c43582cb11de 0x18600e802b1286 0x14411580fb00b9 0xac4a180610352) (w 0xb2c00e4051803a 0x1f2030c02b1286 0x744142822703ea 0x144000893515d2)) (q (w 0x7fc17c886b11de 0x11c16e812b0062 0x6a4426832b0302 0x7401589430456) (w 0x23f2028c06111de 0x1fbc266828d04aa 0x2142808b4503a2 0x144079806386c2))) (q (q (w 0xcac01b89670cda 0x6cc0d48809109a 0x2574487822b0302 0x1844778001126a) (w 0xac4a1804710d6 0x173c4e44037803a 0xa2414682550082 0x1fbc3f384c5099a)) (q (w 0x2145a2869f03a2 0xcb4336818b06c2 0x4c40d4884d0083 0x20dc062812912ce) (w 0x11b407d82c91012 0xdc02e806f01aa 0x2574487804710d6 0xac4a18001126a)))) (q (q (q (w 0x13403088ef003a 0x210200ec02b1286 0x12543fe402b892a 0x245a01bc7ff1002) (w 0x4028ca6104d2 0x18e43df40618066 0x15e417c833303ee 0x1c8c1ad8a130202)) (q (w 0x13e442e819b006e 0x237c2f8832b08c2 0x60424a891d1246 0xfc019802b00ae) (w 0x7400b800100c2 0x19e000806680e7 0x884024835b0c11 0x9cc0808a4d0062))) (q (q (w 0x13e4230885d1426 0xcac033891d1246 0xac02b86790326 0x7400b8001007e) (w 0xae03980610066 0x4024cadb11c1 0x2b6c00e4067803a 0x19e0338adf00e7)) (q (w 0xaa03dc49d1245 0xfc410406780ce 0x23b402b882c80fb 0x267409f8856813b) (w 0x14545b082a1008e 0x1f4026801d1426 0xcd404e81f30002 0x145440c8b610542))))) (q (q (q (q (w 0x740338adb003a 0x27617f80678056 0x2192049c0930039 0x251c02380a58152) (w 0x5c41380170216 0x403e832b003a 0x6cc037822a8157 0x1404126880300df)) (q (w 0x192c412804710c6 0x2be1e2810b0d1e 0x1f4195801d0156 0x13400e80a30002) (w 0x274033802b0126 0x84144840a8147 0xd0407a80f7026a 0x18c020826f0fce))) (q (q (w 0x14040428361030e 0x1bc43488070d3e 0x1a3c4ac832b008e 0x252c29b857f0cda) (w 0x13400b89530216 0x28c491882d0126 0x19c04e80b900fa 0x86015801d0002)) (q (w 0x211a020c0930055 0x5c424810b0c96 0x21240008843078a 0x74039883b002e) (w 0x212c01580411082 0x86015804d0042 0xca015c039126d 0x2462020c02b092a)))) (q (q (q (w 0x15c015804114a6 0x10433c88e28083 0x106000801d0056 0x5c49d84951239) (w 0x18e17f8040808f 0xdc19989bb1525 0x6942f8857910ba 0x1740978a130332)) (q (w 0x11c40f89e301c2 0xcc00e80210056 0x1254020800100c6 0x4019801d0056) (w 0x7401580330daa 0x169c02082fd0002 0x24c000801d0056 0x408d8050806f))) (q (q (w 0x11e00089290083 0x11c031c4990065 0x19e08882bc808f 0x15c4379827d1235) (w 0x1be19683770d5a 0x403e84f90065 0x15c46f4073808e 0x2472042c495103e)) (q (w 0x5c042849500de 0xcc01b807d003a 0x1be0398001008e 0x1f403080570cf1) (w 0x7400080470066 0x1f421d806f05fa 0x11e00080470066 0x2b6c46f80011579)))))))) (q (q (q (q (q (q (q (w 0x206202bc01d008e 0x2b6c33a805702ba 0x15e00e8021008e 0x19d40ae406185fe) (w 0x209c057881e80df 0xcb4030807d00de 0x7400b800100ae 0xde02380370042)) (q (w 0xde01b804d008d 0x2aca02bcadb11d9 0x11c01b805700de 0xab4010c01d0042) (w 0x1044714037803a 0x8400e80370dd2 0x74010825714f2 0xaf201bc30305fe))) (q (q (w 0x134019404186f6 0xa740428032808f 0xdc000807d0042 0x21400e4061803a) (w 0x11c000803700fa 0xa7c00e400180c2 0x600082fd0042 0x67c0808b130f15)) (q (w 0x1284019401d802e 0xde18380008043 0x2382023c0210001 0xf42b24061805e) (w 0x18449b403d8ac6 0x1be180800080c3 0x2084416802d104d 0xb601b80010936)))) (q (q (q (w 0x260411f81670f59 0x1f843eb871f13fa 0xf0440683350d6a 0x3a406680eb097e) (w 0x19a433f8045059e 0x116000869f08d2 0x209429b8055068d 0x1a7c2f88669008a)) (q (w 0x1d3c027880f064a 0x8c177827b00be 0x157c178882d0552 0x126c4108047005a) (w 0xd1a022c0370002 0xb3c412853703d6 0x1d3c02280c705a2 0xc94011869f00be))) (q (q (w 0xb42af85f10552 0x11c334849b1042 0xdc416800105e2 0x1352016c001060a) (w 0x8a4013841f0cba 0x8041458275041a 0x1bb40d780f0804f 0xb40138818808b)) (q (w 0xc0401b8821104e 0xa644bd40278002 0x8c0d882f3001e 0x206413a828b0402) (w 0xb401b882708fe 0x3e0008301004e 0x206400083250041 0x1c944e74027806e))))) (q (q (q (q (w 0x1ad42e884c502ae 0x1a7c00086690432 0x29c0d54047866a 0x2d44fe87a908ce) (w 0x11c3f087d70fba 0x13e29b80010b0e 0x1ed423387250079 0x1f9c3f480b5081a)) (q (w 0x1a1c2c3804f0fde 0x13e39f85370002 0xbcc392806b0309 0x7dc01e81ed014e) (w 0x1c7c02189fd0f52 0x14dc3f087d70fba 0xf602d808f078e 0x1fa44e487b503d9))) (q (q (w 0x1ad402385d1098a 0xc1e3803d0432 0x19a439e873f009e 0x1a7c00086870b0e) (w 0xf7404f4003866a 0x1ad44cb8a41029a 0x1c4c4bb87b502da 0x1fbc3f387e904aa)) (q (w 0x17f41b280911352 0x434385870cd2 0x4ea01ec3350d3e 0x2e00581ef0a12) (w 0x44001831300c9 0xf9c37c83b5018e 0xa4412803d0016 0xaf40c0867d0032)))) (q (q (q (w 0x203415583950fe2 0xec40780f3021e 0x11a4022827b0dda 0xbbc010801500be) (w 0x9d401386ad0046 0x20a405c802d1032 0x4410800f0abe 0xe0008301006e)) (q (w 0x2e08782c90d99 0x2092008c53704dd 0x2c15e80110052 0x9c34f802305de) (w 0x161c016881904ea 0xdc0008821001e 0x41808003048a 0x418280010936))) (q (q (w 0x24e4017894e8007 0x3e03089288017 0x96447040118112 0x1c446f40159252) (w 0x100c2e883b68033 0x9e25280328043 0xe0018037103d 0x171c10c89ad04a1)) (q (w 0xc18a80008053 0xbe1a28002805b 0x6d41fe82610de9 0xbc03788ed006f) (w 0x239a017c02d0006 0xbc4a9806f0096 0x2502017c02d0006 0xb4017893b068a)))))) (q (q (q (q (q (w 0x20c001402f8006 0xbc3078003006e 0xb2c473402d805a 0xcc001806f005a) (w 0x6624d8018805b 0xb601682d30001 0xc09480590259 0x424130812a805f)) (q (w 0xde10780318062 0xb401dc4970001 0xdc470403d8abe 0x157c0fe802c806f) (w 0x2c4018402d8002 0x1bc01e8037005a 0x126c4ef402d8006 0xec01940318002))) (q (q (w 0xc600180310596 0x23843c481fd0001 0xc6018800300de 0x6ec14a855304ed) (w 0x11cc0708375077e 0x33c32982c7079a 0x2c0c0bc88ab01fa 0xb74438814903fe)) (q (w 0x1ee40b78169157e 0xb428a8469005e 0xbe01880030212 0x89c0678ae903e9) (w 0x42400281ff05de 0x2002c0310006 0xb1c0c840379406 0xc0ff800507a2)))) (q (q (q (w 0xb400187b90062 0x1dac02e40058062 0xc40018109005a 0xec0b280048077) (w 0x4a002c02f006e 0x16000800500de 0x25a009c02f006d 0x42400080130076)) (q (w 0x1401780310006 0xc05887b8800b 0xc140028031005a 0x4240b140018002) (w 0xaba001c00101ce 0x36c15e40058002 0xb0418d813300ee 0x3409240138002))) (q (q (w 0x291404688ee801b 0x14c410402d8612 0x4104402f8002 0x1a43a2881e8063) (w 0x4c017849b0002 0x43c08b8784806f 0xc40c8077011a 0xdc017830b0582)) (q (w 0x134362402f8002 0x10f2017c037005e 0xbe017830f0026 0xc49a804d0561) (w 0xbc41780e70266 0xb400940378002 0xbc1608077006e 0x4e01b843d0002))))) (q (q (q (q (w 0xb600084e30445 0x32017c10b0025 0x3600082c10d22 0x14201bc0571281) (w 0x1dc0068691000a 0x4009802f0582 0x1dc026800d0416 0x1a441608005005e)) (q (w 0x2382002c0010026 0x360008821000e 0xb9a009c00105c5 0x4172402f8002) (w 0xf600082e08077 0x34a021c00101d9 0x406d40458002 0x12e00080e2808f))) (q (q (w 0x762027c00101dd 0x418840538002 0x15e000855a80ab 0x165202cc0010b21) (w 0x4160405b8002 0x17e00085bc80bb 0x292a030c0010bbd 0x403a40698002)) (q (w 0x1be000862c80d7 0x198a039c001010d 0x42d140758002 0x20e00081e880ef) (w 0x1a22042c00109f5 0x436040878002 0x23e0008716811b 0x362048c00110dd)))) (q (q (q (w 0x430340938002 0x276000811e812f 0x193a04fc0010b35 0x409140a38002) (w 0x2ae0008140814f 0x512057c0010389 0x43a240b18002 0x26e000809a8167)) (q (w 0x1bfa05ac0010421 0x40e340b78002 0x6e000801a8173 0x52a05dc00101cd) (w 0x400340bd8002 0x2fe00081e2800f 0x772060c00102d5 0x407f40c58002))) (q (q (w 0x2b600080ac818f 0x8ea065c0010465 0x418d40cd8002 0x260008008819f) (w 0xce201ac0010069 0x41a140d18002 0x600082ea81a7 0x24d206ac2a112cd)) (q (w 0x25441740d78382 0x5da06cc377012b 0x1d4179874f004a 0x2a9a012c05d03f6) (w 0x21415e40db86c6 0x78206ec05b013e 0x13c15e40df8006 0x2fc01740e1808e))))))) (q (q (q (q (q (q (w 0x28a071c05b009e 0x38c52282bd008e 0xc4178309019e 0x37e02e80df00b6) (w 0x37e06f82df1269 0xaf4023810f0145 0x16c02e80cf01c6 0x2384001870b008f)) (q (w 0x192051c0df11de 0x21c01e831f018a 0x11606582bd008a 0x37201ec0bf0079) (w 0x2602e80cf0012 0xf615e804f0079 0xf2027c0090145 0x1c0de403d813e))) (q (q (w 0x1c0278bcf0146 0x9c006404f8146 0x30c0518377009e 0xa7c013c0a3000e) (w 0xbdc0ff80e0809f 0x9c02787b080cb 0x13c0238038809f 0x13e0048039804e)) (q (w 0x9c01c808b1265 0x2adc0184087809e 0x132c3e088430f4e 0x245c22680790c32) (w 0x21c2bd85f10b8e 0x35c49589290cd6 0x1a4401c804f0056 0x492018c005004e)))) (q (q (q (w 0x1dc348805d006a 0x25a01ac005004e 0x128c39440398212 0xfc410830911c2) (w 0xc449480270d22 0xf54521404f806a 0x171c2f887810036 0x1a2c18488e1009e)) (q (w 0x24ac49488210cd6 0xd4015803f01ae 0x1401386910062 0x34402d8aea804f) (w 0x41400280bb016a 0x9c24b882f01a2 0xd60ff89308063 0xc601380630061))) (q (q (w 0x31a01fc10d0135 0xfc416804f81a2 0x9c01880630d22 0xc414f87b0807f) (w 0x9a018c03f0d5a 0x2dbc491403f8562 0x9c04d849500ae 0xc60188309007e)) (q (w 0xc4476809111e1 0x20442e4031807e 0x2dec10180a70172 0x2ec335805d0166) (w 0x11fc24a80511236 0xfc013800500ae 0xc601386790062 0x20ba028c20712cd))))) (q (q (q (q (w 0xc40318007092e 0x12543944079804e 0xc6013803100f2 0x144a6821b129d) (w 0x1a44027881e80f3 0x141b8404f892a 0xfc031860f009e 0x25a013c0270062)) (q (w 0xc602e805b00ca 0x246a013c0270065 0x322019c005094e 0xe404e80b1085a) (w 0x9c3708059015a 0x2c0f088e4807f 0x24ac01f80270a2a 0x2e002894b129e))) (q (q (w 0x9c00580991299 0x144a780591296 0x11fc5b080788017 0x14013894f0016) (w 0xfe20d894c8017 0x1449580031049 0x252c013803f0066 0x1b407c404f800a)) (q (w 0x218a031c129025e 0xcc4032c4bf168a 0x57442380c11446 0x199406988250176) (w 0x13c013805b0016 0x126c038400b800a 0x9c005830d11ca 0x252c01f8005009e)))) (q (q (q (w 0x82005c005004e 0xb12010c57d0cce 0x40c047812d1632 0x474248403f833e) (w 0x804427404f817a 0x11c4087843f0126 0x33c0668085057a 0x166002805900ba)) (q (w 0x40568b3f0089 0x11a022c007019e 0x1340048027009a 0xb7c00a406d804e) (w 0x9c28a806d126a 0x56013804d053a 0x24ca01fc03f0089 0x23b2001c0150006))) (q (q (w 0xc416830d0012 0x544998027009a 0x258c56d80468007 0x13400a89330006) (w 0x2ec0314003804e 0x440284009833e 0x102008c47f0a2a 0x4bc5b48129016e)) (q (w 0x1402d80bb033e 0x203c0038856802b 0x2034003883a80a3 0x20a400388e880c7) (w 0x1e624f800280e3 0x2ec57581d70081 0x38c02d8377012a 0x2b34002804d00ba)))))) (q (q (q (q (q (w 0x13414e80270006 0x1c4174041804e 0xc020801911de 0x126c0014019804e) (w 0x23bc376834a8103 0xc02d801900f2 0x13414e8041004e 0x2044914019804e)) (q (w 0x302020c01912c6 0x21a41988b45097e 0x57400a866b1096 0x15c001800b0c02) (w 0x2e01380410032 0x2c416807b0005 0x9c28a80370032 0x13a001c0190082))) (q (q (w 0x114574852303e2 0x743c5804b0162 0x42400080ad0072 0x2b6402e8057002e) (w 0x600280271426 0x362005c2df00f9 0x2c013804d007e 0x61bb8000802b)) (q (w 0xc264837f0699 0xd841a480688033 0x2094413801906b6 0x2d8400b825b0002) (w 0x14013800b002a 0x2fc012802e8003 0x1640398075148a 0xc3078b6100ba)))) (q (q (q (w 0x9c28a80d5009a 0x24d2005c30d00be 0x4186800b0056 0x641be89868017) (w 0xddc02340158006 0x5200ec027009a 0x35c00ac01906f2 0xc34005801d1256)) (q (w 0x14a000c0050002 0xbb2005c6fb0e4e 0x2a00cc0030be2 0xcc069400b803e) (w 0x99c0df800a803b 0x1efc3f5829100fe 0x27f43db82490f4e 0x1ccc00c84b70f66))) (q (q (w 0x1994342869f0be2 0x1202005c0030b8e 0x23dc3d389770042 0x17c406d826b0d3e) (w 0x217c27f85030d0a 0x1eb41ad82f90392 0x1634497800b03ee 0x13402e80e31256)) (q (w 0x1454036800f0b92 0x140018001004e 0x1dbc1ff87348033 0x1ecc3e0815f0c32) (w 0x217c28184ff0032 0x17241ad82f90392 0x38c34f85c70f5a 0x1a1447b84a700ba))))) (q (q (q (q (w 0x7dc29b85f1001a 0xc2c6892f0016 0x1454036800f1256 0x14013804d0002) (w 0x73c1918012801b 0x1e9c4bb807f147e 0x171c335800d0fce 0x145400780031256)) (q (w 0x402e802700b6 0x182006c00500da 0x80403580ab018a 0x174006892d0a62) (w 0x2384013804d00b6 0x24d2006c00100da 0x4036800d0092 0x22404d4001804e))) (q (q (w 0x9c008830d0002 0x302006c6910002 0x16c004820300ca 0x13400686650002) (w 0x1741bb81e1004e 0x804179400f800a 0x1bc05488650023 0x2ec004815d0406)) (q (w 0x1ab4000800300b6 0xddc0f08027009a 0x34007801500ba 0x3e002801d0013) (w 0x1bc17c821d0255 0x2ec0ae87a1011a 0x174071805b1032 0x2c13284c88027)))) (q (q (q (w 0x1f4c028882706ca 0xcdc01e8231006a 0x163402e83230652 0x1d4c0388003001e) (w 0x18c003802300aa 0x1ab402680130036 0x2e0048027001a 0x2c0148011104d)) (q (w 0x400980070046 0x9c026800d0d5a 0x3c2c6805d0012 0x1e000849f0006) (w 0x25aa004c0a10149 0x73c2bc832304f2 0x2bc1d786990076 0x10c01681610cbe))) (q (q (w 0x9c02d800309c6 0xc408282168017 0x1c02e800101c6 0x352006c027009a) (w 0x1c013851516c2 0xfe4412400f801a 0x4001881f104e 0x38c082800f002e)) (q (w 0x1c006803100ba 0x127448d4011800a 0x54a00ac0050002 0xc325834d078a) (w 0x2400786ad0002 0xd6c00880150016 0x1dc08281190106 0x11fc00180e30062))))))))) (q (q (w 0x5c02e80070002 0x1400786ad001a 0x2b6c56f80128007 0x1ab40068001004e) (w 0x19a000c003001e 0x174071803100ee 0x9c02680050002 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3909,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z971 91),(R u37 Z1908 37),Z2838⟩,⟨⟨Z287,(R Z3993 u100 100),Z287,Z287⟩,(R u85 Z1170 85),(R u44 Z2171 44),(R u121 Z2981 121)⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u28 Z1407 28),(R u63 Z2401 63),Z3329⟩,⟨Z777,(R Z1630 u64 64),Z2651,Z3665⟩⟩,⟨⟨⟨Z61,Z3930,Z61,Z61⟩,Z1025,Z1957,Z2886⟩,⟨⟨Z378,Z4012,Z378,Z378⟩,Z1216,(R u44 Z2240 44),(R u57 Z3112 57)⟩,⟨⟨Z596,(R Z4109 u100 100),Z596,Z596⟩,(R u85 Z1488 85),Z2470,Z3460⟩,⟨Z812,(R u37 (R u1 Z1672 1) 37),Z2677,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3949 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),Z2009,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z446 65),Z4035,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2332,Z3200⟩,⟨⟨(R Z665 u69 69),Z4137,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1533,Z2562,Z3528⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u101 (R u85 Z2745 85) 101),Z3827⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,(R u85 Z1112 85),(R Z2060 u100 100),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u106 Z498 106),Z4069,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1335 u92 92),(R u106 Z2367 106),Z3304⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,(R u63 Z1563 63),Z2601,Z3616⟩,⟨Z922,Z1841,Z2795,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z982 91),(R u37 Z1914 37),(R Z2854 u127 127)⟩,⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1190,Z2211,(R u57 Z3002 57)⟩,⟨⟨(R u91 Z548 91),Z4094,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u28 Z1411 28),Z2413,Z3341⟩,⟨Z781,Z1640,Z2656,Z3683⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1037 u92 92),(R u37 Z1969 37),Z2907⟩,⟨⟨Z402,Z4019,Z402,Z402⟩,Z1222,Z2276,(R u121 Z3138 121)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4124,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1510,Z2477,Z3500⟩,⟨Z816,(R u101 (R u65 Z1698 65) 101),Z2684,Z3778⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),Z2024,(R u57 Z2928 57)⟩,⟨⟨Z465,Z4040,Z465,Z465⟩,(R u121 (R u91 Z1277 91) 121),Z2344,Z3208⟩,⟨⟨Z676,Z4143,Z676,Z676⟩,Z1540,Z2567,Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),Z1787,Z2765,Z3832⟩⟩,⟨⟨⟨Z178,Z3977,Z178,Z178⟩,(R u21 Z1133 21),(R u121 (R u106 Z2093 106) 121),(R u57 Z2950 57)⟩,⟨⟨Z502,Z4073,Z502,Z502⟩,Z1339,Z2371,Z3308⟩,⟨Z735,Z1582,Z2619,Z3620⟩,⟨Z926,(R u101 Z1890 101),Z2802,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z991 28),(R u101 Z1933 101),Z2862⟩,⟨⟨Z308,Z4003,Z308,Z308⟩,Z1199,(R (R Z2221 u108 108) u123 123),Z3052⟩,⟨⟨(R u91 Z555 91),Z4098,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u28 (R Z1415 u27 27) 28),(R Z2432 u127 127),Z3395⟩,⟨Z792,Z1648,Z2660,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3938,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z408 1),Z4024,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u101 Z2304 101),(R Z3179 u64 64)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1516,(R Z2486 u108 108),Z3509⟩,⟨Z820,Z1724,(R Z2694 u100 100),Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3962,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),Z2030,(R u121 Z2933 121)⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,(R u28 Z1291 28),(R Z2352 u42 42),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z694,Z4149,Z694,Z694⟩,Z1544,Z2580,Z3570⟩,⟨Z897,(R Z1813 u100 100),Z2770,Z3861⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3982,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1145 21),(R u121 Z2106 121),(R u121 Z2973 121)⟩,⟨⟨Z506,Z4077,Z506,Z506⟩,(R u91 Z1384 91),Z2375,(R Z3313 u127 127)⟩,⟨Z748,(R u91 Z1591 91),(R Z2641 u123 123),Z3645⟩,⟨Z932,(R u101 Z1895 101),(R u63 Z2811 63),Z3895⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,Z1012,(R u101 Z1937 101),(R Z2880 u64 64)⟩,⟨⟨Z335,Z4008,Z335,Z335⟩,Z1205,(R u44 Z2230 44),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z560,(R Z4105 u100 100),Z560,Z560⟩,(R u85 Z1475 85),(R Z2459 u64 64),Z3441⟩,⟨Z804,(R Z1657 u92 92),Z2666,Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3944,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z437 65),Z4029,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1232,(R u101 Z2316 101),Z3183⟩,⟨⟨Z624,Z4133,Z624,Z624⟩,Z1527,(R u121 Z2516 121),Z3519⟩,⟨Z826,(R u106 Z1755 106),(R u37 (R u21 Z2710 21) 37),Z3792⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R u85 Z1108 85),Z2051,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z492 106),Z4048,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1313,Z2358,(R u63 Z3237 63)⟩,⟨⟨Z700,Z4154,Z700,Z700⟩,Z1551,Z2589,Z3593⟩,⟨Z904,(R u44 Z1820 44),Z2791,Z3874⟩⟩,⟨⟨⟨Z261,Z3988,Z261,Z261⟩,(R u85 Z1166 85),(R (R u106 Z2167 106) u108 108),(R u121 Z2977 121)⟩,⟨⟨Z539,Z4084,Z539,Z539⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u63 Z2388 63),Z3322⟩,⟨Z760,(R u28 Z1607 28),Z2647,Z3658⟩,⟨(R Z957 u27 27),(R u101 (R Z1904 u69 69) 101),(R u63 Z2815 63),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u37 Z1910 37),Z2839⟩,⟨⟨Z288,(R Z3994 u100 100),Z288,Z288⟩,(R u85 Z1171 85),(R u44 Z2175 44),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z545,Z4089,Z545,Z545⟩,(R u28 Z1408 28),(R u63 Z2402 63),Z3330⟩,⟨Z778,Z1634,Z2653,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1027,Z1958,Z2902⟩,⟨⟨Z379,Z4013,Z379,Z379⟩,Z1217,(R u44 Z2241 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z602,(R Z4110 u100 100),Z602,Z602⟩,Z1500,Z2471,Z3463⟩,⟨Z813,(R u37 (R u1 Z1677 1) 37),Z2678,Z3764⟩⟩,⟨⟨⟨Z113,Z3951,Z113,Z113⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z447 65),Z4036,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),Z2333,Z3205⟩,⟨⟨(R Z669 u69 69),Z4138,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1537,Z2563,Z3546⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,(R u101 (R u85 Z2746 85) 101),Z3828⟩⟩,⟨⟨⟨Z172,Z3973,Z172,Z172⟩,Z1128,Z2064,Z2946⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,(R Z1336 u92 92),(R u106 Z2368 106),Z3305⟩,⟨⟨Z723,Z4162,Z723,Z723⟩,(R u63 Z1569 63),Z2615,Z3617⟩,⟨Z923,(R u37 Z1875 37),Z2796,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u37 Z1915 37),(R Z2856 u127 127)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1191,(R (R Z2217 u108 108) u123 123),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u91 Z550 91),Z4095,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u28 Z1412 28),Z2415,Z3349⟩,⟨Z785,Z1641,Z2657,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3935,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1039 u92 92),(R u37 Z1971 37),Z2909⟩,⟨⟨Z403,Z4020,Z403,Z403⟩,Z1223,(R u37 Z2281 37),(R Z3155 u127 127)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4125,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1512,(R Z2482 u108 108),Z3501⟩,⟨Z817,(R u101 (R u65 Z1703 65) 101),Z2686,Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z2025,(R u57 Z2929 57)⟩,⟨⟨Z471,Z4041,Z471,Z471⟩,Z1288,Z2345,Z3209⟩,⟨⟨Z678,Z4144,Z678,Z678⟩,Z1541,Z2571,Z3566⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z2766,Z3833⟩⟩,⟨⟨⟨Z179,Z3978,Z179,Z179⟩,(R u21 Z1140 21),(R u121 (R u106 Z2096 106) 121),(R u57 Z2951 57)⟩,⟨⟨(R u106 Z503 106),Z4074,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1340 u92 92),(R u106 Z2372 106),Z3309⟩,⟨Z740,(R u91 Z1584 91),Z2627,Z3632⟩,⟨Z927,(R u101 Z1891 101),Z2803,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z994 28),(R u101 Z1934 101),Z2863⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,Z1200,(R Z2222 u123 123),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z556,Z4099,Z556,Z556⟩,Z1447,(R Z2434 u127 127),Z3399⟩,⟨Z793,(R Z1653 u92 92),Z2661,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3941,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z2915 57)⟩,⟨⟨(R u1 Z411 1),Z4025,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1228,(R u101 Z2307 101),(R Z3180 u64 64)⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1518,(R Z2487 u108 108),Z3510⟩,⟨Z821,Z1728,(R Z2696 u100 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),Z2031,(R u121 Z2934 121)⟩,⟨⟨Z488,Z4045,Z488,Z488⟩,Z1293,(R Z2354 u42 42),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z695,Z4150,Z695,Z695⟩,Z1545,Z2583,Z3582⟩,⟨Z898,(R Z1814 u100 100),Z2771,Z3866⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3983,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1156 85),(R (R u106 Z2164 106) u108 108),(R u121 Z2974 121)⟩,⟨⟨Z512,(R Z4079 u100 100),Z512,Z512⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2379,(R Z3314 u127 127)⟩,⟨Z749,(R u91 Z1596 91),(R Z2642 u123 123),Z3649⟩,⟨Z933,(R u101 Z1896 101),Z2812,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3926,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1016,(R u101 Z1938 101),(R Z2881 u64 64)⟩,⟨⟨(R Z352 u69 69),Z4009,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1213,(R u44 Z2231 44),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z565,(R Z4106 u100 100),Z565,Z565⟩,(R u85 Z1481 85),Z2464,Z3452⟩,⟨Z808,(R Z1658 u92 92),Z2667,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z440 65),Z4030,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u101 Z2317 101),(R Z3184 u64 64)⟩,⟨⟨Z630,Z4134,Z630,Z630⟩,Z1529,Z2537,Z3521⟩,⟨Z827,(R u106 Z1756 106),(R u37 (R u21 Z2716 21) 37),Z3811⟩⟩,⟨⟨⟨Z148,Z3968,Z148,Z148⟩,(R u85 Z1109 85),Z2052,(R u121 Z2942 121)⟩,⟨⟨(R u106 Z495 106),Z4065,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1319,(R u106 Z2361 106),Z3301⟩,⟨⟨Z708,Z4155,Z708,Z708⟩,Z1553,Z2591,Z3596⟩,⟨Z908,(R u44 Z1823 44),Z2792,Z3875⟩⟩,⟨⟨⟨Z262,Z3990,Z262,Z262⟩,(R u85 Z1167 85),(R u106 Z2168 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u91 Z541 91),Z4085,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R u91 Z1393 91) u123 123),(R u63 Z2390 63),Z3325⟩,⟨Z767,Z1608,Z2648,Z3660⟩,⟨(R u91 Z967 91),Z1905,(R u63 Z2823 63),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),(R u37 Z1911 37),Z2842⟩,⟨⟨Z289,Z3997,Z289,Z289⟩,Z1182,Z2196,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u91 Z546 91),Z4090,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u28 Z1409 28),Z2409,Z3331⟩,⟨Z779,Z1635,Z2654,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3932,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1031,(R u37 Z1959 37),Z2903⟩,⟨⟨Z400,Z4014,Z400,Z400⟩,Z1219,(R u44 Z2242 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z612 u92 92),(R Z4111 u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1504,Z2475,Z3467⟩,⟨Z814,(R u37 (R u1 Z1678 1) 37),Z2680,Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3952,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2019,(R u57 Z2926 57)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,(R u121 Z1271 121),Z2339,Z3206⟩,⟨⟨(R Z670 u69 69),Z4139,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1538,Z2565,Z3547⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,Z2753,Z3829⟩⟩,⟨⟨⟨Z173,Z3974,Z173,Z173⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u57 Z2947 57)⟩,⟨⟨(R u106 Z500 106),Z4071,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1337 u92 92),Z2369,Z3306⟩,⟨⟨Z724,Z4163,Z724,Z724⟩,(R u63 Z1573 63),Z2616,Z3618⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2797,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,Z1931,(R Z2858 u127 127)⟩,⟨⟨Z300,Z4001,Z300,Z300⟩,Z1196,(R (R Z2219 u108 108) u123 123),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z551,Z4096,Z551,Z551⟩,(R u28 Z1413 28),Z2421,Z3392⟩,⟨Z787,Z1642,Z2658,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3936,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1040 u92 92),(R u37 Z1974 37),Z2910⟩,⟨⟨Z404,Z4021,Z404,Z404⟩,Z1225,(R u37 Z2284 37),Z3158⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4126,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1513,(R Z2483 u108 108),Z3505⟩,⟨Z818,(R u101 (R u65 Z1704 65) 101),Z2688,Z3782⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1082 21),Z2028,(R u121 Z2931 121)⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,(R u28 Z1289 28),Z2349,Z3210⟩,⟨⟨Z680,Z4145,Z680,Z680⟩,Z1542,Z2577,Z3568⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,Z2767,Z3835⟩⟩,⟨⟨⟨Z181,Z3979,Z181,Z181⟩,(R u21 Z1141 21),(R u121 (R u106 Z2100 106) 121),(R u57 Z2953 57)⟩,⟨⟨(R u106 Z504 106),Z4075,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u91 Z1378 91),(R u106 Z2373 106),Z3310⟩,⟨Z745,(R u91 Z1585 91),Z2630,Z3641⟩,⟨Z928,(R u101 Z1892 101),Z2804,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1000 28),(R u101 Z1935 101),Z2866⟩,⟨⟨Z332,Z4006,Z332,Z332⟩,Z1201,(R u44 Z2228 44),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u91 Z557 91),Z4100,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u21 Z1449 21),Z2435,Z3410⟩,⟨Z796,(R Z1654 u92 92),Z2663,Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3942,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R u101 Z1988 101),(R u57 Z2916 57)⟩,⟨⟨Z429,Z4026,Z429,Z429⟩,Z1229,(R u101 Z2310 101),(R Z3181 u64 64)⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,Z1519,Z2488,Z3515⟩,⟨Z822,Z1731,(R Z2697 u100 100),Z3787⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),Z2045,(R u121 Z2939 121)⟩,⟨⟨(R u106 Z489 106),Z4046,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u28 Z1299 28),(R Z2355 u42 42),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z697,Z4151,Z697,Z697⟩,Z1547,Z2586,Z3589⟩,⟨Z901,(R Z1815 u100 100),Z2777,Z3868⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,(R u85 Z1157 85),(R (R u106 Z2165 106) u108 108),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z525,(R Z4080 u100 100),Z525,Z525⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2382,(R Z3315 u127 127)⟩,⟨Z751,(R Z1603 u127 127),(R Z2644 u123 123),Z3652⟩,⟨Z934,(R u101 Z1898 101),Z2813,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u101 Z1940 101),(R Z2884 u64 64)⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,Z1214,(R u44 Z2232 44),Z3105⟩,⟨⟨Z592,(R Z4107 u100 100),Z592,Z592⟩,(R u85 Z1482 85),Z2465,Z3454⟩,⟨Z809,Z1659,Z2674,Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z441 65),Z4031,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),Z2325,Z3188⟩,⟨⟨(R Z643 u5 5),Z4135,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1530,Z2541,Z3524⟩,⟨Z830,(R u106 Z1758 106),(R u101 (R u85 Z2736 85) 101),Z3820⟩⟩,⟨⟨⟨Z153,(R Z3969 u100 100),Z153,Z153⟩,(R u85 Z1110 85),Z2057,(R u121 Z2943 121)⟩,⟨⟨Z496,Z4066,Z496,Z496⟩,Z1320,(R u106 Z2362 106),Z3302⟩,⟨⟨Z713,Z4156,Z713,Z713⟩,(R u63 Z1557 63),Z2592,Z3614⟩,⟨Z920,(R u44 Z1827 44),Z2793,Z3876⟩⟩,⟨⟨⟨Z284,Z3991,Z284,Z284⟩,(R u85 Z1168 85),(R (R u106 Z2169 106) u108 108),(R u121 Z2979 121)⟩,⟨⟨Z542,Z4086,Z542,Z542⟩,(R u28 Z1405 28),(R u63 Z2392 63),Z3327⟩,⟨Z771,(R u28 Z1611 28),Z2649,Z3661⟩,⟨Z968,(R u37 Z1906 37),(R u63 Z2824 63),(R Z3906 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z980 91),(R u37 Z1913 37),Z2851⟩,⟨⟨Z291,Z3998,Z291,Z291⟩,Z1189,Z2207,(R u57 Z3001 57)⟩,⟨⟨Z547,Z4092,Z547,Z547⟩,(R u28 Z1410 28),Z2412,Z3339⟩,⟨Z780,Z1636,Z2655,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1036 u92 92),(R u37 Z1961 37),Z2906⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,Z1221,(R u44 Z2243 44),(R u121 Z3137 121)⟩,⟨⟨(R Z613 u108 108),(R Z4112 u100 100),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1507,Z2476,Z3488⟩,⟨Z815,(R u101 (R u65 Z1692 65) 101),Z2682,Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z2022,(R u57 Z2927 57)⟩,⟨⟨Z459,(R Z4038 u100 100),Z459,Z459⟩,(R u121 (R u91 Z1274 91) 121),Z2343,Z3207⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,Z1539,Z2566,Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),Z1775,Z2764,Z3830⟩⟩,⟨⟨⟨Z175,Z3976,Z175,Z175⟩,(R u21 Z1131 21),(R u57 Z2083 57),(R u57 Z2948 57)⟩,⟨⟨(R u106 Z501 106),Z4072,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1338 u92 92),Z2370,Z3307⟩,⟨⟨Z734,Z4165,Z734,Z734⟩,(R u91 Z1580 91),Z2618,Z3619⟩,⟨Z925,(R u101 Z1889 101),Z2800,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u101 Z1932 101),Z2859⟩,⟨⟨Z305,Z4002,Z305,Z305⟩,Z1197,(R (R Z2220 u108 108) u123 123),(R u57 Z3013 57)⟩,⟨⟨(R u91 Z554 91),Z4097,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u28 Z1414 28),Z2426,Z3394⟩,⟨Z791,Z1646,Z2659,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3937,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1041 u92 92),Z1983,Z2911⟩,⟨⟨Z405,(R Z4022 u100 100),Z405,Z405⟩,Z1226,Z2299,Z3178⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4127,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1515,(R Z2484 u108 108),Z3508⟩,⟨Z819,Z1712,Z2691,Z3783⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3961,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1102,Z2029,(R u121 Z2932 121)⟩,⟨⟨(R Z481 u42 42),Z4043,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u28 Z1290 28),(R Z2351 u42 42),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z681,Z4146,Z681,Z681⟩,Z1543,Z2579,Z3569⟩,⟨Z883,Z1811,Z2768,Z3854⟩⟩,⟨⟨⟨Z184,Z3981,Z184,Z184⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R u57 Z2955 57)⟩,⟨⟨(R u106 Z505 106),Z4076,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u91 Z1381 91),(R u106 Z2374 106),(R Z3312 u127 127)⟩,⟨Z747,Z1587,Z2636,Z3644⟩,⟨Z929,(R u101 Z1894 101),Z2806,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z1007 28),(R u101 Z1936 101),Z2869⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,Z1202,(R u44 Z2229 44),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨(R u91 Z558 91),(R Z4104 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1470,Z2437,Z3412⟩,⟨Z797,(R Z1655 u92 92),Z2664,Z3756⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1230,(R u101 Z2311 101),(R Z3182 u64 64)⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,Z1520,(R u57 Z2490 57),Z3517⟩,⟨Z823,(R Z1734 u42 42),(R Z2699 u100 100),Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),Z2046,(R u121 Z2940 121)⟩,⟨⟨Z491,Z4047,Z491,Z491⟩,(R u28 Z1302 28),(R u106 Z2356 106),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z698,Z4152,Z698,Z698⟩,Z1550,Z2588,Z3591⟩,⟨Z903,Z1819,Z2790,Z3873⟩⟩,⟨⟨⟨Z258,Z3987,Z258,Z258⟩,(R u85 Z1159 85),(R (R u106 Z2166 106) u108 108),(R u121 Z2976 121)⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u63 Z2385 63),Z3321⟩,⟨Z756,Z1606,(R Z2646 u123 123),Z3654⟩,⟨Z936,(R u101 Z1901 101),(R u63 Z2814 63),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3928 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R u101 Z1941 101),(R Z2885 u64 64)⟩,⟨⟨Z374,Z4011,Z374,Z374⟩,Z1215,(R u44 Z2233 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z593,(R Z4108 u100 100),Z593,Z593⟩,(R u85 Z1487 85),Z2469,Z3458⟩,⟨Z810,(R u37 (R u1 Z1666 1) 37),Z2675,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1069 85),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2329,Z3193⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,Z1532,Z2560,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),Z3826⟩⟩,⟨⟨⟨Z154,Z3971,Z154,Z154⟩,(R u85 Z1111 85),(R Z2058 u100 100),(R u121 Z2944 121)⟩,⟨⟨Z497,(R Z4067 u100 100),Z497,Z497⟩,Z1331,(R u106 Z2366 106),Z3303⟩,⟨⟨Z718,Z4157,Z718,Z718⟩,(R u63 Z1562 63),Z2594,Z3615⟩,⟨Z921,(R u44 Z1829 44),Z2794,Z3877⟩⟩,⟨⟨⟨Z285,Z3992,Z285,Z285⟩,(R u85 Z1169 85),Z2170,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z543,Z4087,Z543,Z543⟩,(R u28 Z1406 28),(R u63 Z2398 63),Z3328⟩,⟨Z773,(R u28 Z1617 28),Z2650,Z3663⟩,⟨(R u91 Z970 91),(R u37 Z1907 37),Z2829,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
