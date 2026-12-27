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
private def s2695197 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9298023808194401632412) (lf 86871082516496) (lf 9518817198302440767492)) (node (lf 117108257235077) (lf 132506252353681) (lf 14228676692) (lf 117108257235077)) (node (lf 106113677893785) (lf 6913040483) (lf 106113677893785) (lf 106113677893785)) (node (lf 1450033) (lf 210014909087838) (lf 1450033) (lf 1450033))) (node (node (lf 13221601413) (lf 106115691421873) (lf 10940022812) (lf 13221601413)) (node (lf 88520954929301) (lf 5839069209) (lf 14227783764) (lf 88520954929301)) (node (lf 125906229469349) (lf 57731273269289) (lf 125906229469349) (lf 125906229469349)) (node (lf 132503030800529) (lf 3227943) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 92919001391241) (lf 98530627489893313900199942) (lf 10604036126) (lf 92919001391241)) (node (lf 88521223397525) (lf 68725718556701) (lf 16912449622) (lf 88521223397525)) (node (lf 92919941079177) (lf 139104127590573) (lf 92919941079177) (lf 92919941079177)) (node (lf 3557105689) (lf 3293515) (lf 3557105689) (lf 3557105689))) (node (node (lf 7674566190327676371080) (lf 7315628109) (lf 11274993704) (lf 7674566190327676371080)) (node (lf 35736342749209) (lf 6376087583) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685025453) (lf 8389599349) (lf 12685025453) (lf 12685025453)) (node (lf 68723570745373) (lf 3482023) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 1597573) (lf 4228341791) (lf 123154966773776) (lf 1597573)) (node (lf 6641530511650192507012) (lf 14765695124) (lf 1925315) (lf 6641530511650192507012)) (node (lf 123705863905425) (lf 130307766132901) (lf 123705863905425) (lf 123705863905425)) (node (lf 62126769446953) (lf 1720442135247568958) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 9597689991) (lf 869299194305052832) (lf 116558702215196) (lf 9597689991)) (node (lf 84122707067016) (lf 8120868937) (lf 14227955796) (lf 84122707067016)) (node (lf 8412490009117514285188) (lf 132506789388457) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 93091568025196665124454420) (lf 3326251) (lf 93091568025196665124454420) (lf 93091568025196665124454420))) (node (node (lf 95118293082253) (lf 12175328519692063703106) (lf 1597603) (lf 95118293082253)) (node (lf 1302559) (lf 139103322218715) (lf 15301804132) (lf 1302559)) (node (lf 1044931881915957412) (lf 7449927759) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8120705065) (lf 3514795) (lf 8120705065) (lf 8120705065))) (node (node (lf 10134659219) (lf 14832738501) (lf 116560312827956) (lf 10134659219)) (node (lf 35736342732817) (lf 123710025195679) (lf 35736342732817) (lf 35736342732817)) (node (lf 12684992653) (lf 7852433461) (lf 12684992653) (lf 12684992653)) (node (lf 103916399665309) (lf 3219847) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1335443) (lf 12819325087) (lf 105563317338136) (lf 1335443)) (node (lf 10268893331) (lf 5839052823) (lf 14227767368) (lf 10268893331)) (node (lf 319523) (lf 13208337187768711561254) (lf 319523) (lf 319523)) (node (lf 106114751783057) (lf 141303419248833) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 11208417415) (lf 1153027620096835744) (lf 138548935098396) (lf 11208417415)) (node (lf 17044376608787) (lf 6510157849) (lf 138552693194836) (lf 17044376608787)) (node (lf 11745435815) (lf 1941613) (lf 11745435815) (lf 11745435815)) (node (lf 12617949332) (lf 3375425) (lf 12617949332) (lf 12617949332))) (node (node (lf 43432789811215) (lf 1695939) (lf 704547) (lf 43432789811215)) (node (lf 86441664369572614550765582) (lf 139103322218709) (lf 983147) (lf 86441664369572614550765582)) (node (lf 1433773) (lf 1974385) (lf 1433773) (lf 1433773)) (node (lf 94905178124558541550665754) (lf 3408231) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 86321931657363) (lf 16040845519) (lf 13087801408) (lf 86321931657363)) (node (lf 53330676293649) (lf 123710025212065) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228243495) (lf 14020088513050675347548) (lf 4228243495) (lf 4228243495)) (node (lf 139101174472885) (lf 3441021) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 9463472261) (lf 4362592317) (lf 123155503644696) (lf 9463472261)) (node (lf 10671546515) (lf 5839167513) (lf 1925192) (lf 10671546515)) (node (lf 29139809902597) (lf 57731273498697) (lf 29139809902597) (lf 29139809902597)) (node (lf 97318390276241) (lf 3440913) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 92918464454791) (lf 1026932878448541828) (lf 116558836432926) (lf 92918464454791)) (node (lf 120407194837147) (lf 14967070875) (lf 876630) (lf 120407194837147)) (node (lf 1384489) (lf 68727060930605) (lf 1384489) (lf 1384489)) (node (lf 1368215) (lf 3424585) (lf 1368215) (lf 1368215))) (node (node (lf 113810124972175) (lf 5436448837) (lf 983075) (lf 113810124972175)) (node (lf 8191210140627843072142) (lf 139103053717661) (lf 16912449656) (lf 8191210140627843072142)) (node (lf 1417261) (lf 9445818464107209818288) (lf 1417261) (lf 1417261)) (node (lf 68723570860061) (lf 3375473) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 117110136283283) (lf 132506252353743) (lf 123158187999296) (lf 117110136283283)) (node (lf 106113677910169) (lf 1153045214564942032) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226791) (lf 140754468831452) (lf 12819226791) (lf 12819226791)) (node (lf 103915996946589) (lf 3441023) (lf 103915996946589) (lf 103915996946589))))) (node (node (node (node (lf 1106053) (lf 9298010295745849426076) (lf 9664266256) (lf 1106053)) (node (lf 117110136316053) (lf 1080978823360118928) (lf 704579) (lf 117110136316053)) (node (lf 123705863938201) (lf 1876069) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737416622097) (lf 210014909087806) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 11074183301) (lf 106115691421857) (lf 98966515908636) (lf 11074183301)) (node (lf 88520954912905) (lf 8120885273) (lf 123159530176596) (lf 88520954912905)) (node (lf 99517413499013) (lf 66528037642341) (lf 99517413499013) (lf 99517413499013)) (node (lf 8855234388183685070992) (lf 3162411) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 684626317392527492) (lf 13826056386) (lf 10604183582) (lf 684626317392527492)) (node (lf 86322065875085) (lf 68725718491165) (lf 125359358771296) (lf 86322065875085)) (node (lf 97318121808009) (lf 8855504637150434525356) (lf 97318121808009) (lf 97318121808009)) (node (lf 8120606761) (lf 3342667) (lf 8120606761) (lf 8120606761))) (node (node (lf 7674638256168252850316) (lf 14027432133) (lf 123156577386536) (lf 7674638256168252850316)) (node (lf 35736342749201) (lf 6376054863) (lf 35736342749201) (lf 35736342749201)) (node (lf 15906250925) (lf 8121131109) (lf 15906250925) (lf 15906250925)) (node (lf 106115557187765) (lf 3252619) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1204359) (lf 12953575611) (lf 9664659472) (lf 1204359)) (node (lf 7822122132367603810436) (lf 14295793812) (lf 983107) (lf 7822122132367603810436)) (node (lf 123708011454617) (lf 129757943210148) (lf 123708011454617) (lf 123708011454617)) (node (lf 62125695639569) (lf 141304224686305) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 10134560903) (lf 1153027620231151792) (lf 10469687324) (lf 10134560903)) (node (lf 87971199107208) (lf 5704851481) (lf 15772319828) (lf 87971199107208)) (node (lf 8412526040113556504708) (lf 15638233256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103915996881045) (lf 3506485) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 918828892453707908) (lf 1695949) (lf 589859) (lf 918828892453707908)) (node (lf 17044242358287) (lf 123709890977949) (lf 138553766936676) (lf 17044242358287)) (node (lf 1044928033423917192) (lf 7449927727) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8120705049) (lf 3391845) (lf 8120705049) (lf 8120705049))) (node (node (lf 10403094675) (lf 13758931085) (lf 12080300084) (lf 10403094675)) (node (lf 53330676293661) (lf 123710025097375) (lf 53330676293661) (lf 53330676293661)) (node (lf 15906349229) (lf 1024123) (lf 15906349229) (lf 15906349229)) (node (lf 139100906021045) (lf 3375485) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1597587) (lf 12819226783) (lf 10201137176) (lf 1597587)) (node (lf 87421443301511) (lf 6510272597) (lf 704584) (lf 87421443301511)) (node (lf 1351843) (lf 1908841) (lf 1351843) (lf 1351843)) (node (lf 132504104607919) (lf 3227907) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 7305658333200028598407) (lf 581699) (lf 10940039198) (lf 7305658333200028598407)) (node (lf 32437673631771) (lf 8120967193) (lf 15033172054) (lf 32437673631771)) (node (lf 11342766215) (lf 68727060930661) (lf 11342766215) (lf 11342766215)) (node (lf 12148048020) (lf 3522881) (lf 12148048020) (lf 12148048020))) (node (node (lf 87420906365063) (lf 1794255) (lf 1335382) (lf 87420906365063)) (node (lf 87421577519247) (lf 123709890928797) (lf 1925240) (lf 87421577519247)) (node (lf 1532077) (lf 13577312605488510992464) (lf 1532077) (lf 1532077)) (node (lf 12819341499) (lf 3424615) (lf 12819341499) (lf 12819341499))) (node (node (lf 99516071190675) (lf 8781650092566125265038) (lf 12885491776) (lf 99516071190675)) (node (lf 88521357631633) (lf 141302345490593) (lf 88521357631633) (lf 88521357631633)) (node (lf 3154436111) (lf 14020088513050675347516) (lf 3154436111) (lf 3154436111)) (node (lf 106115557073053) (lf 3359103) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 10000343173) (lf 4362592305) (lf 10201530392) (lf 10000343173)) (node (lf 10671546503) (lf 6510272585) (lf 16107044936) (lf 10671546503)) (node (lf 88253503491431971867082756) (lf 62129454243913) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106114751766673) (lf 3440927) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 92919001325703) (lf 56630687899719) (lf 10603905054) (lf 92919001325703)) (node (lf 837756402579759250) (lf 122060556427418) (lf 1925206) (lf 837756402579759250)) (node (lf 2751782949) (lf 68726792429645) (lf 2751782949) (lf 2751782949)) (node (lf 12752044182) (lf 3490121) (lf 12752044182) (lf 12752044182))) (node (node (lf 82209907429036952849072136) (lf 6241787981) (lf 1335416) (lf 82209907429036952849072136)) (node (lf 1318945) (lf 9298167940976811278492) (lf 1318945) (lf 1318945)) (node (lf 3288703013) (lf 9445818464106941382832) (lf 3288703013) (lf 3288703013)) (node (lf 35738221977629) (lf 3408241) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 99516339658901) (lf 123709085573265) (lf 12885884992) (lf 99516339658901)) (node (lf 123705863954585) (lf 1153045214564941984) (lf 123705863954585) (lf 123705863954585)) (node (lf 11745419407) (lf 140754468831420) (lf 11745419407) (lf 11745419407)) (node (lf 139100905971885) (lf 3473791) (lf 139100905971885) (lf 139100905971885))))) (node (node (node (node (lf 1204357) (lf 1564735) (lf 116557896908816) (lf 1204357)) (node (lf 99516339626117) (lf 1744981) (lf 1597526) (lf 99516339626117)) (node (lf 123705863938193) (lf 107598678076773038304280644) (lf 123705863938193) (lf 123705863938193)) (node (lf 35737416605713) (lf 210014908956734) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13221666949) (lf 141300197744829) (lf 13087506460) (lf 13221666949)) (node (lf 720660063086346376) (lf 8120967253) (lf 125358553464916) (lf 720660063086346376)) (node (lf 125906229502117) (lf 62129454227529) (lf 125906229502117) (lf 125906229502117)) (node (lf 3959857203) (lf 3244331) (lf 3959857203) (lf 3959857203))) (node (node (lf 42333143965709) (lf 44535120453701) (lf 12080930868) (lf 42333143965709)) (node (lf 6936696433977169445004) (lf 105180088500219139439820828) (lf 15033368672) (lf 6936696433977169445004)) (node (lf 128104447385737) (lf 7584211047) (lf 128104447385737) (lf 128104447385737)) (node (lf 8120606745) (lf 3178845) (lf 8120606745) (lf 8120606745))) (node (node (lf 7674638256168252850312) (lf 14832771277) (lf 11275272232) (lf 7674638256168252850312)) (node (lf 53330676293663) (lf 6376054815) (lf 53330676293663) (lf 53330676293663)) (node (lf 12684992677) (lf 8389566565) (lf 12684992677) (lf 12684992677)) (node (lf 106115557187741) (lf 3449251) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1335431) (lf 12953575599) (lf 10939990040) (lf 1335431)) (node (lf 7822230220957683957892) (lf 120960574849172) (lf 1597560) (lf 7822230220957683957892)) (node (lf 123708011454609) (lf 13208364209916567371846) (lf 123708011454609) (lf 123708011454609)) (node (lf 62126769446929) (lf 141304224686273) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 11208302727) (lf 1153027620231151776) (lf 123155772080156) (lf 11208302727)) (node (lf 87971199090824) (lf 8120868889) (lf 131955623329876) (lf 87971199090824)) (node (lf 1368103) (lf 893035) (lf 1368103) (lf 1368103)) (node (lf 103366241058964) (lf 3391803) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 17043571204103) (lf 1679555) (lf 1335368) (lf 17043571204103)) (node (lf 86441664369572614550798358) (lf 139103053766869) (lf 983142) (lf 86441664369572614550798358)) (node (lf 1044931881915957384) (lf 132507191861423) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8120508441) (lf 3424613) (lf 8120508441) (lf 8120508441))) (node (node (lf 84672462880915) (lf 15906611405) (lf 123157382692916) (lf 84672462880915)) (node (lf 35736342700049) (lf 122610177917086) (lf 35736342700049) (lf 35736342700049)) (node (lf 4228259887) (lf 1007675) (lf 4228259887) (lf 4228259887)) (node (lf 106115557138605) (lf 3391869) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 873787397950718084) (lf 864796144299262110) (lf 116558433779736) (lf 873787397950718084)) (node (lf 10671562903) (lf 5839167561) (lf 15033172040) (lf 10671562903)) (node (lf 1368227) (lf 62129454243941) (lf 1368227) (lf 1368227)) (node (lf 132503030849681) (lf 3350935) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1122313) (lf 1614019) (lf 13087522846) (lf 1122313)) (node (lf 50029859676187) (lf 8120770585) (lf 15301640278) (lf 50029859676187)) (node (lf 11745419399) (lf 62129722662957) (lf 11745419399) (lf 11745419399)) (node (lf 1564839) (lf 3547567) (lf 1564839) (lf 1564839))) (node (node (lf 96216999387271) (lf 1794243) (lf 15033720928) (lf 96216999387271)) (node (lf 7010483411371519295630) (lf 139103322218701) (lf 16912449643) (lf 7010483411371519295630)) (node (lf 1532079) (lf 13577312605488510992432) (lf 1532079) (lf 1532079)) (node (lf 12685107355) (lf 3457383) (lf 12685107355) (lf 12685107355))) (node (node (lf 117108257235091) (lf 1712209) (lf 116561118134336) (lf 117108257235091)) (node (lf 123705863954589) (lf 123709890896033) (lf 123705863954589) (lf 123705863954589)) (node (lf 11879702695) (lf 14020088513050675216444) (lf 11879702695) (lf 11879702695)) (node (lf 139101174472877) (lf 3383707) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 11074084997) (lf 4362575921) (lf 138548666662936) (lf 11074084997)) (node (lf 711652314142883974) (lf 8120967255) (lf 983112) (lf 711652314142883974)) (node (lf 99517413531813) (lf 62129454243881) (lf 99517413531813) (lf 99517413531813)) (node (lf 132504104607917) (lf 3522847) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 84122371432581) (lf 56630687948871) (lf 123155906297886) (lf 84122371432581)) (node (lf 981886983952629915) (lf 1810525) (lf 16107044950) (lf 981886983952629915)) (node (lf 3288670247) (lf 139104396091621) (lf 3288670247) (lf 3288670247)) (node (lf 4362510377) (lf 3162443) (lf 4362510377) (lf 4362510377))) (node (node (lf 82209907429036952849055752) (lf 6241755205) (lf 16912769148) (lf 82209907429036952849055752)) (node (lf 18144022470673) (lf 1826911) (lf 18144022470673) (lf 18144022470673)) (node (lf 4094042157) (lf 1007715) (lf 4094042157) (lf 4094042157)) (node (lf 68723839311925) (lf 3441009) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 117108525703317) (lf 132506252353741) (lf 589891) (lf 117108525703317)) (node (lf 123705863954577) (lf 1153045214564843680) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819226767) (lf 140754468700348) (lf 12819226767) (lf 12819226767)) (node (lf 139100905971869) (lf 3539327) (lf 139100905971869) (lf 139100905971869))))) (node (node (node (node (lf 1335429) (lf 4362592287) (lf 9664380944) (lf 1335429)) (node (lf 117110136283269) (lf 14765695172) (lf 15033983072) (lf 117110136283269)) (node (lf 123708011454621) (lf 107598678076773038304280612) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737416572945) (lf 210014103650366) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 4765048839) (lf 106115557105825) (lf 10469572636) (lf 4765048839)) (node (lf 87971199107220) (lf 6510256153) (lf 14227914836) (lf 87971199107220)) (node (lf 125906229436549) (lf 62129454227497) (lf 125906229436549) (lf 125906229436549)) (node (lf 1482805) (lf 3309867) (lf 1482805) (lf 1482805))) (node (node (lf 86321394720901) (lf 99135754491495030974873608) (lf 12886237248) (lf 86321394720901)) (node (lf 8117288054694580748428) (lf 123709890978005) (lf 138553498501216) (lf 8117288054694580748428)) (node (lf 792726454291169416) (lf 7584210991) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4362412057) (lf 3318163) (lf 4362412057) (lf 4362412057))) (node (node (lf 7674638256168252833928) (lf 15906513101) (lf 12080185396) (lf 7674638256168252833928)) (node (lf 35736342732825) (lf 6375989279) (lf 35736342732825) (lf 35736342732825)) (node (lf 15906218149) (lf 8389566517) (lf 15906218149) (lf 15906218149)) (node (lf 139101174472891) (lf 3187075) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1597575) (lf 12953575583) (lf 98966247473176) (lf 1597575)) (node (lf 1237015) (lf 120960574849172) (lf 16913031292) (lf 1237015)) (node (lf 303139) (lf 13208364209916567371814) (lf 303139) (lf 303139)) (node (lf 106114751783081) (lf 141304224555201) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13355786375) (lf 1153027620231053472) (lf 10469965852) (lf 13355786375)) (node (lf 1269787) (lf 8120967241) (lf 14228062292) (lf 1269787)) (node (lf 10846892702916925472774) (lf 1941739) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12617949348) (lf 3440955) (lf 12617949348) (lf 12617949348))) (node (node (lf 25840603766799) (lf 1794253) (lf 14228414548) (lf 25840603766799)) (node (lf 86441664369572614550798350) (lf 123709890928845) (lf 16912449638) (lf 86441664369572614550798350)) (node (lf 10994736881380318609442) (lf 131407344681134) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 4228358203) (lf 3359079) (lf 4228358203) (lf 4228358203))) (node (node (lf 1220629) (lf 14966989007) (lf 12080578612) (lf 1220629)) (node (lf 53330676293657) (lf 1843297) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449485359) (lf 2072701) (lf 7449485359) (lf 7449485359)) (node (lf 106115557138589) (lf 3416479) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 4630814725) (lf 1581121) (lf 10201251864) (lf 4630814725)) (node (lf 10268893319) (lf 8120885333) (lf 876616) (lf 10268893319)) (node (lf 1351717) (lf 66527500755045) (lf 1351717) (lf 1351717)) (node (lf 106114751766697) (lf 3383707) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 84122371432583) (lf 1613893) (lf 10603790366) (lf 84122371432583)) (node (lf 87421711769747) (lf 1794139) (lf 835670) (lf 87421711769747)) (node (lf 783718705347707014) (lf 68727060930637) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1564823) (lf 3211591) (lf 1564823) (lf 1564823))) (node (node (lf 96217938927759) (lf 1053962173398220994) (lf 1925283) (lf 96217938927759)) (node (lf 8191075032088930599054) (lf 123709890863261) (lf 16107110512) (lf 8191075032088930599054)) (node (lf 1053944579064430754) (lf 13577312605488242360368) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1548349) (lf 3506535) (lf 1548349) (lf 1548349))) (node (node (lf 99516339626131) (lf 62127843385361) (lf 12885606464) (lf 99516339626131)) (node (lf 88521357598865) (lf 141302345474209) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819243183) (lf 14020088509751603462204) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472861) (lf 3408255) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13221568645) (lf 11806208975238779502624) (lf 86871887822876) (lf 13221568645)) (node (lf 1253401) (lf 8120885321) (lf 16912449608) (lf 1253401)) (node (lf 99517145063557) (lf 66527500754985) (lf 99517145063557) (lf 99517145063557)) (node (lf 132504104607913) (lf 3178789) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 92919001325701) (lf 56630687883271) (lf 125354929586206) (lf 92919001325701)) (node (lf 1286173) (lf 68725718605853) (lf 983126) (lf 1286173)) (node (lf 3288670245) (lf 139104396091565) (lf 3288670245) (lf 3288670245)) (node (lf 8120705077) (lf 3195211) (lf 8120705077) (lf 8120705077))) (node (node (lf 6493974569610265067656) (lf 7315497029) (lf 11274879016) (lf 6493974569610265067656)) (node (lf 35736342749213) (lf 6376087639) (lf 35736342749213) (lf 35736342749213)) (node (lf 11879686309) (lf 811059) (lf 11879686309) (lf 11879686309)) (node (lf 68723839311901) (lf 3457393) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 99516071190661) (lf 123709085556881) (lf 1597512) (lf 99516071190661)) (node (lf 123708011454623) (lf 1153045214430625952) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040583343) (lf 1153060608667254972) (lf 16040583343) (lf 16040583343)) (node (lf 7084401006900703232156) (lf 85771570872336) (lf 7084401006900703232156) (lf 7084401006900703232156))))))
set_option maxRecDepth 65536 in
private def p2695197 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136e250829d0945 0x136c15282970965 0xdc01e801489b7 0x48c0fc81ac89bb) (w 0xdac1c24123810a 0xf2e1f783ca89bf 0xfbc1f644e187b6 0x138e1a2838287db)) (q (w 0xa2419e80250471 0x2ea272c379050e 0x5205dc0c100d6 0xfca060c07300fe) (w 0x13a61f584e787ea 0xdac1728375070a 0x13b61f683da89d7 0xe1a277c35306e2))) (q (q (w 0xc321cbc39707e6 0x20c14444f18602 0xe5e1cb83b089e7 0x10a227ac3f507d5) (w 0x55a211c4230106 0xfd41ec4197832e 0x11bc04184ae89ef 0xe9c1e383c089f3)) (q (w 0x6c21d3c14f0492 0x7c41be43c180f2 0x53c1ca83a8878f 0xea609981ba872b) (w 0x108c03d807d08d1 0x116c24680148847 0x7f60fe81b089f7 0x11da27ec1310375)))) (q (q (q (w 0xdf227fc4b30216 0xb1c12b42f385e6 0xfd41e74501859e 0x13de27b83f28a07) (w 0x67c11745058706 0x40403d80ac8a0f 0x10cc21a80148203 0x25c04880148867)) (q (w 0x14261f283f0886b 0x8a2285c36b06e5 0xe4a0bcc17902ea 0x600083a507c6) (w 0xe4e0f581fb02ad 0xdc2286c0770361 0x82c116450f86d6 0x97e12f83708a23))) (q (q (w 0x6ba000c001029d 0xe940a74513824a 0x14560f18156874b 0x7a60fc81e902ad) (w 0x6c21efc3e107bd 0x5940d840238046 0x146602480628a2f 0x87a28dc0b700d9)) (q (w 0x7b428a451d831a 0x147e0b282008a2b 0xe1617282070709 0xccc282c50506a9) (w 0x8c0d74521868a 0x148e1a283808047 0x2d605980b5074d 0x12721abc4f706ad))))) (q (q (q (q (w 0x149e0e685258542 0x12721abc3570701 0x149c25f43818556 0xf941fc4527839a) (w 0x5440a982148a53 0x14001809c82a7 0x85628483cc813b 0x7960f281f302ad)) (q (w 0xc3c1b984f5079d 0x7ce1b283010666 0xe4426b83270a41 0xd2c1d3432786d6) (w 0xf941ee43498692 0xccc18783d306aa 0xdac1a281f28697 0xc041a2834a879f))) (q (q (w 0x2b400e81b28697 0x13841aa43dd80fe 0xd1418644f5860e 0x8c410681e48a13) (w 0x7942884521845e 0x14840ce819302ae 0xf361f283cc8a23 0xd94199813b09e9)) (q (w 0x4ee1a283010696 0xd5a1e9c52907a5 0xf841ea435786d6 0xf8614a84c087ab) (w 0xbf41ac8271069d 0x2d602780b4869f 0x2c4026804f0001 0x37406680d10166)))) (q (q (q (w 0x13619983728003 0x13e25883e1093d 0x2c6055801b014d 0x6cc0d881d30a3d) (w 0x29c03984dc87c3 0x55a27ac1090156 0x8c4105820d033a 0xa7c209451f845a)) (q (w 0x14a620d84170a43 0x1052295c20b02ad 0x740d6452d852e 0x149c294452f8036) (w 0x3c04b84f48a4f 0x6bc0af81a3026e 0x8a411683910272 0x14520d1c10b02f2))) (q (q (w 0x14c60608229826a 0x12ea299c2970909 0x4d428a8535852e 0x14c2299c5330182) (w 0x14cc04184810956 0x134c11484fa8a63 0x68c039807f0a62 0x8a61ee84348347)) (q (w 0x6e4298c10b014d 0xc9c26c41a38346 0x49411884c9071e 0x68a0dcc4cd02be) (w 0x4ec25e41a3836a 0x12d41c783910982 0x6bc0af81250462 0x82c10681570a2a)))))) (q (q (q (q (q (w 0x6e40d741258976 0x81426981570a2a 0x129a09dc20d0416 0x121421a41b9852e) (w 0x12dc18f8124864f 0x49608583270376 0xa5c18fc29f0921 0x42c05380830a67)) (q (w 0x14e614b84808a6f 0x42c1ee85370249 0x20c14541b7836e 0x6ec21a82350a72) (w 0x42c1ee8125036e 0x6de13382fe824b 0x29a29bc1930a29 0x4ec0dd42298452))) (q (q (w 0x30421a80ab005a 0x8a4246810b00fe 0x49209dc48d0216 0x14e419341258346) (w 0x49409d41a3886a 0x8342698156824b 0x8c411781e303da 0x30426e80ac8277)) (q (w 0x78e27a80970122 0x123426b818b0816 0x604085813b0722 0x8bc10685148277) (w 0x4ec09242298462 0x20c29a84aa8277 0x12241ee8435014e 0xa2a193c10b0452)))) (q (q (q (w 0x68c21a8083046a 0x13740c584068347 0x1012244c485097a 0x120425684dd0316) (w 0x1cc0418489052e 0xf740d180a70156 0x4ec19383910216 0x110a092c1250302)) (q (w 0xe1425f413b89d6 0x87c1d883f507e6 0x110c23d836b040e 0x77c07d80db0347) (w 0x49423d8103085e 0xfce10384ea864f 0x6ca100c1550401 0x38c0d14127824e))) (q (q (w 0x30405684dd0816 0x25404b80910886 0xfd60eb848d08f6 0x1274244c295097d) (w 0x14d605384f90957 0x2b21fac1a707ea 0x25c21a80c10a5e 0x69c19383f50a6a)) (q (w 0x1272193c125091a 0xb4414443f5852a 0x14ee25584ae8a73 0x286050853d8a72) (w 0x54017802904e5 0x2f412b806d069a 0xb5416482f505e2 0x87a014c33d06f2))))) (q (q (q (q (w 0x4a2017c345072e 0x2a40d9801d0052 0xa60ab810301f6 0x90c195827906b5) (w 0xbc26b848d0272 0x81c26684bf05ca 0xde417a8358817b 0x5f401980bd067a)) (q (w 0x4d40dd817702fe 0x135c01480a30182 0x133425f82e5005e 0x7ac0ab82070142) (w 0x134c09c81d703f6 0x1364092847b091a 0x3ec22180db064e 0xce19f837a8053))) (q (q (w 0xcc094833d06f5 0x13dc1c34033835e 0xc741a282e506aa 0xdec26684bf0662) (w 0x4e4103803309ae 0x6c403f844308f6 0x136409280fb0052 0x10d429a4029864e)) (q (w 0x12340d3802907ba 0x102c08481e28053 0x11ec2468029030e 0xa5c23a4029824a) (w 0x28614f84728067 0xc0418740a388ee 0x72409280a2817b 0xa5c23b40298052)))) (q (q (q (w 0x145c0d940a388ea 0xb94103802e826b 0xf7417b8288805f 0x11dc14b847502fb) (w 0x11c404b84350182 0xbdc144803282ff 0xca0bfc17f014e 0x11ec0bf847b0106)) (q (w 0x3040be403388ee 0x5f61fa84ae8183 0x123404b84350182 0x13641c584d68183) (w 0x13340eb81a3005e 0x3ec22180db0362 0xfd427c417f814e 0x61c0bf81a70347))) (q (q (w 0x123406084f50816 0xcc0e484bf0066 0xeca014c029024a 0xce1fe821f076a) (w 0x149a060c1750375 0x149420d40298052 0x106a0bfc4bf024b 0xa5c22741878532)) (q (w 0x114c08981b30106 0x116a0f1c02908b6 0xa40f1840d039a 0x78e14f84668053) (w 0x78a10fc02d0029 0x55a121c1c30052 0x87a139c1f503ce 0x11aa10fc0ab0162))))))) (q (q (q (q (q (q (w 0x90e01481c30486 0x55410142f587ea 0x5ac0ab415582a2 0x80e11783590416) (w 0x30610680c1045d 0x4ee102820f0275 0xeac00081190351 0xeec1f283c90736)) (q (w 0x8ec26640018772 0xa1c13a8237048e 0x80a08cc49d05fe 0x80e13c82fd04e2) (w 0x11406581d10691 0x6a409f805d00b6 0xebc1fc83ab0712 0x41f283c90732))) (q (q (w 0x46426683b90776 0xadc11c830b0626 0xa1c176827504fa 0x80c28082fb05fe) (w 0x1164245848d09a2 0x13641b5836703ae 0x110c06e82e504e6 0x11ec26981e5085e)) (q (w 0x6014846f037a 0x2b400fc01f0515 0xbd4257405b8102 0x42c246843500b6) (w 0xa423781bd08f6 0x4ec0dd405b8486 0x136400582c1026e 0x794139842f011a)))) (q (q (q (w 0xa1406084d303ae 0x1272005c46f06d2 0xdec26c835704ee 0xb940cd81630816) (w 0x110c0ab831d068a 0x604107820b09ae 0x134c118822d0a3e 0x4f4022805c811b)) (q (w 0xf5c1c483110692 0xf941e4839907f2 0x46415b83b90776 0x140412b835f034a) (w 0x80c000827504fa 0x122c24684d1069e 0x9cc26c836b08b2 0x133424e823b0642))) (q (q (w 0x10bc22180dd05ca 0x6f423d84d303ca 0xd5a000c02908de 0xd14022c18b04ee) (w 0x5940b5800109ae 0x110c0ab82e502b2 0x83c10582210642 0x6ec205849d040a)) (q (w 0x12bc03a821f09ba 0x234139800b09b2 0x123426981390182 0x29c03780b1099a) (w 0x42c02d80ab006a 0xa423781bd08f6 0x55409b40018486 0x6ec10f802d00e2))))) (q (q (q (q (w 0x2e05580a7044a 0xd60bc802d026d 0x137420580450939 0xb941fa84af00ea) (w 0xd40dd820f0886 0x135c18e83450016 0x41c7839109b2 0x4e402d80a70156)) (q (w 0x6f423d810b091a 0x90c266802908de 0xe12000c243097e 0x2e103836b0066) (w 0x126a019c295093d 0xed41ce4035852a 0x103c0e6846e808b 0x70c0e0841a80b7))) (q (q (w 0x6014800100b6 0x422281c308b5 0xdac1c240018052 0x8a429b851e8053) (w 0x17611a823880b7 0xd0a037c115026d 0x44c094408d865e 0x456089812a8197)) (q (w 0x902088c111025d 0x43c08d41198466 0x46e18a834a821f 0x1392094c315079d) (w 0xc540f9412b84aa 0x4de1d1814e825f 0x92209cc3ad03a1 0xefc124413b877a)))) (q (q (q (w 0x4fe1e18248827b 0x4da09cc3ef0271 0xf9c09d413787ce 0x4f61f4813c8277) (w 0x520a7c3e30741 0x8d400a415584a2 0x596126801482c7 0x520bcc2550029)) (q (w 0x120400a418b88fe 0x6f623880148353 0x520e0c48f0029 0x121c00a41d1890a) (w 0x56212801483cb 0x95a009c01304ad 0x2412b41f38892 0x3e00782568013))) (q (q (w 0x62a0f9c45703e5 0x113c0d4418b889a 0x6f622381bc8353 0x7420e0c45d0381) (w 0x11540f241d188a6 0x56210801483cb 0x6f2095c24f0255 0x32a101c0970122)) (q (w 0x87e0d98135003a 0x24007801309f5 0x2440b1422189a6 0x24427d4225812e) (w 0xd940264229812e 0x2340b5837c809b 0x8ce09081b282d7 0xde211ac11f0365)))))) (q (q (q (q (q (w 0x2d4068416b82d6 0x2d60688051019a 0x8b40c8819b0a55 0x834117419b8462) (w 0x66c1398191046f 0x9b40b3808c8337 0x2361bd837d035e 0x12a0afc15f0195)) (q (w 0x21c144404b84d6 0x8e6180850882cf 0x126029804900bd 0x132120c3330609) (w 0xccc287424386d6 0x5bc1c1424786ca 0x7c40d8416d82da 0x926180830482df))) (q (q (w 0xe0a126c1f1035d 0x3c0e8425186da 0x95625d80130012 0xc1212bc3d3070d) (w 0xcec12c8371042a 0x9a402e425986ca 0x1e402ec2890516 0x64c0ab4005800a)) (q (w 0x6540314079833a 0xacc158849c8327 0x9e0138118832b 0x66032801900c5) (w 0x13ba031c07b03f9 0x141208cc34506d6 0xbca0cec33306d6 0xa7c23041fd85e2)))) (q (q (q (w 0x9cc03c823684d3 0x119203cc51f03ce 0x1e2134c45f04d2 0xf40564079871a) (w 0x3dc04980aa84d7 0xd141c34093806e 0x9c604181b084db 0x2b210ac21506ed)) (q (w 0x32a13ac0a70056 0xd9412040cb826a 0x5d403742418602 0x66e086819a84ef) (w 0xc1a0fcc1f90a25 0xa22145c301062a 0xdf2012c287004a 0x10405241f783ee))) (q (q (w 0x68403340f781ee 0xc14270835280cf 0xac601d814c8343 0xa1a0dbc1b706fd) (w 0x3ec176426384c6 0x8e618a8238856f 0xa1a160c0730465 0x20c0d942f185a2)) (q (w 0x5be041816e85e7 0xbd6039807f0351 0x10020cbc18f032d 0x49a17bc0f101ca) (w 0xa7c225430b80fe 0x21c11a431188a2 0xc4618884588627 0xbfa12bc257061d))))) (q (q (q (q (w 0xfc056426f84de 0x6de16a81b6863b 0xbd216ac3d30a45 0xc5c05e42f58106) (w 0x98e1328262817b 0x962095c2cd0255 0xe3c0cd425984b6 0x9960e482688337)) (q (w 0xc32190c11d0499 0x1fc13543278476 0x20c06582f284d7 0xcae08580ac8197) (w 0x5e40b182db0519 0x44c041828d82ca 0xec04b80a885b7 0x854145432f8106))) (q (q (w 0xc4c15882da842b 0x2b2158c1ef03e2 0xac20a1c2270286 0x20c0a18121000a) (w 0x7c4002828c8287 0x40409081130626 0xbcc0a080a90062 0xc604181b10106)) (q (w 0x2a419780910519 0x7c40f78143028a 0xbcc089803104e2 0x124a018c0830626) (w 0xbea080c29d055e 0x3f406b414384de 0x9fc13d800881af 0x5ac1a08378828b)))) (q (q (q (w 0x2d618880b483df 0xe92137c3110729 0xc4409b428d8622 0xac618883a6826f) (w 0x95a14dc29b0939 0x95e1808345062a 0x446146814f0221 0x53e09d83c50589)) (q (w 0x14cc24982a90941 0x2ac03480ac851b 0xc461b584e285b7 0xac20cec3450339) (w 0x20419543138672 0xcc604080ac865f 0x29a19cc00104d1 0xa7c24c433d80ea))) (q (q (w 0x67618a819c867f 0x148a11dc23b0471 0x69409c434186d6 0x696107822e8273) (w 0x8be25d833f09a5 0x11e219fc0810151 0x7021a1c38b071a 0x8bc0ab4349812e)) (q (w 0x7a611781e882af 0x16a1a5c22f0a29 0x8bc28f405b845e 0x9ce1178272869b) (w 0x221a7c22f0725 0x8bc0074009845e 0x4e1178012801f 0x144203cc22f00f1)))))))) (q (q (q (q (q (q (q (w 0x8bc0cd4357845e 0x65e11781968337 0x16a0a2c22f0289 0x26c0dd422f8722) (w 0xd6e0f3819686b3 0x8c4116820b032d 0x9cc0cb8236845b 0x6ca0cbc22d03ce)) (q (w 0xa0403341e78226 0x10405640678212 0x8de04b83a88463 0x55a1afc121035d) (w 0x692108c2130422 0x8cc26141a586b6 0x82c0ab435b88da 0xda609983588417))) (q (q (w 0xe3c07f81a50459 0x82e106820a834b 0x51c0a683290229 0xd761ae84e2845b) (w 0xd5a1b6c21309f9 0xe4428343578722 0x6fc2394371841e 0xd1e1a3835486ef)) (q (w 0xdee0cf838d0455 0xdfe04a80fb014d 0xe0e04d809909f5 0x1a400180970115) (w 0x6c41a783e08117 0x136276804c870b 0xe1e13d827f0441 0x13ea1c4c28105fd)))) (q (q (q (w 0xe4024438d8076 0xbfc15b82f88073 0xde4125824f04ce 0x5b41a3404982d6) (w 0x56e0ad835482d7 0xc4a01cc1990071 0xb5c009416d866e 0x45c14541998596)) (q (w 0x99e13e82fe8497 0x9b215bc0950885 0x42c0cb426d840e 0x132419284d68627) (w 0x8ae0c7822a864b 0x30219bc1c304d1 0x82a060c0f9012a 0xac02140f98642))) (q (q (w 0xc8604a80aa8087 0x12a0ffc1d303fd 0xd8428740218042 0x19e02080668097) (w 0x5b2083c10706ad 0x79c1c2416d865a 0x2d606e80b483cf 0x9b201cc0f30071)) (q (w 0xa5c1fa40dd85ca 0xcb61a7837c81e7 0x2e4069814500c1 0xbac02c80d881a7) (w 0x3660bb815680b3 0x34e02380f501a5 0x18207ac2a30a49 0xfc1c6414580a6))))) (q (q (q (q (w 0x15602a805e82ef 0x4c0f9816305e1 0x4ac13e800f0012 0xe2c16882ff0286) (w 0x17e16682868027 0x4a0f9c2d903ed 0xa7c24a41f78216 0x7360e6841884fb)) (q (w 0x8b2143c27306f9 0x4c427e809d0086 0x67c0d2819b0416 0xa8c29041a582a2) (w 0x1261688048845b 0x50a02ac03700a9 0x1540b142cd8216 0x9cc01080750322))) (q (q (w 0x7bc0f98289004a 0xa0c110805f06fa 0x42c16682ff04c6 0x92a010c45b05a2) (w 0x42c03c40558796 0x1e614e827c80bf 0x11b423c816f0399 0xa7423183370392)) (q (w 0x7c407c837a82c7 0x736090824c8323 0x58a035c06b0111 0xe3c02440898672) (w 0x58e0fb80a08093 0xb4420681a5050d 0x103414e83430322 0x1e404481630822)))) (q (q (q (w 0x58c02480a082c7 0x126151822d00f2 0x6fc050c4f308cd 0x8b4024829f05a2) (w 0xe3c189404980f2 0x22414f8473089a 0x58e0df8079045a 0xd6a0d2c35d064d)) (q (w 0xc0c20c846d0106 0xa74044804902c6 0x140c27381a48093 0xa7c0504089868a) (w 0x8b402482d102c6 0xa6c26240498546 0x3ac07883fe8143 0x94c095828281e3))) (q (q (w 0xe04257812b849e 0x3f407d82f90836 0x11d20b1c2c905f6 0x3cc02484150396) (w 0x11dc0e58416834b 0x3fc07d8163034a 0x124a0b1c2c905f6 0x69625580f30552)) (q (w 0x424095c12b0519 0x7be16482f905f6 0x7ce23a804908ed 0x11ac15d81eb0175) (w 0x7ae16480490a72 0xdf40f581cb0829 0x7bc095810d03e6 0xb2417d82f902c6)))))) (q (q (q (q (q (w 0x71420a41eb834a 0x9403582ba83e7 0x7ac0d381f30a72 0xbe40f7812b020a) (w 0x960d282c905f6 0x14e415d81d50175 0x941be84af0592 0x6940b182c905f6)) (q (w 0x12fa012c38f0572 0xaea035c417038a 0x9601282c903fa 0x5340a383090229) (w 0x13f404e83790086 0x88c11382730262 0xb241e3802503ea 0x42c08680ff071e))) (q (q (w 0x71422d40258672 0x12ba021c40d088a 0x10c012409d838a 0x42c1c782c9078e) (w 0x10e0cb8338804b 0x2ee012838f08a6 0x7dc010410d81ea 0x861c7841b095e)) (q (w 0x43605d80f3021a 0x434024844f0085 0xe3c01280bb01e6 0x114c079844e804b) (w 0x11a4024846e8177 0x113c024845a821b 0x49602481248257 0xce40f881910119)))) (q (q (q (w 0x432046c12b071e 0x49420a808d013a 0x7340e2810c811b 0x2340928415095e) (w 0x11ac035808d8672 0x8ac196409d811a 0x114c04e81f101f2 0xb4419c808d071e)) (q (w 0x124a046c08d0942 0x3cc20b80f30556 0x304176408d811a 0xbfc14181b704e6) (w 0x941c782fb0286 0x2340cd805f0216 0x114a02fc0bb004b 0xa1401080250092))) (q (q (w 0x86046809f00be 0x8416880bb0085 0x86046810b071e 0x75c0ef84230361) (w 0x3fc1b84025834e 0x3cc02484a28087 0x6fc179844480bf 0x114c14b81a90226)) (q (w 0x440068007037a 0x27608982f2811b 0x23622d808d0819 0x114c27d829f0315) (w 0x1e00680070022 0x3618780270619 0xd52008c2d3051d 0xc541a2836b009a))))) (q (q (q (q (w 0x91418240278666 0x55414f8254809b 0x13ec003817902ca 0x7841b940bb8316) (w 0x9ba060c26f02da 0x3e60ec81e102d6 0x3fe048809703a1 0xa34002803b03a1)) (q (w 0x47c09081ab0152 0x14138828c800b 0x105c132811f01fe 0x160df846b0396) (w 0x105c00282f30519 0x160df846b0396 0x43601d803f03a1 0x42089c2cf04cd))) (q (q (w 0xec19c401180fa 0x4ae1698288824b 0x13c20a1c1090711 0xfc428183cd009a) (w 0x7a026c30107d6 0xd84285401f8102 0x9b41e9823882ab 0x6c01581a882c7)) (q (w 0x2440d4401b80d2 0x58406c4069812e 0xba406b40d983a6 0xad424940d78172) (w 0x58607a84bf045a 0x596105834b0a25 0x1de03b80850175 0x5e620480e30879)))) (q (q (q (w 0x2820c8c0fb0641 0x27c0b040a180f2 0x16607e805882c3 0x22207ec20d02c9) (w 0xc6402640898636 0x2600480ba809b 0x12a05bc0b9016e 0xd840b680c1058a)) (q (w 0x4ec1e2813f06d6 0x3060a882008097 0x11ea09dc0f30949 0xa040c940a38146) (w 0x3cc02484a682a3 0x10a4024843082cb 0x64e084823082db 0x2e605c82cb0575))) (q (q (w 0x65e11a80910691 0x4d40ea80c102ad 0x702060c06d0782 0x30411a83e1046e) (w 0xcc258819708ba 0x30429880308183 0xce01984b1032e 0xce2060c29f093d)) (q (w 0x1304041812b0066 0x40426c4033898e 0x852019c04f0066 0x6c40d981d7022e) (w 0xce425941578666 0x11bc0f1846a832f 0x69628383388337 0x66a0d4c34b0335))))))) (q (q (q (q (q (q (w 0x97412f41ab83e2 0xb1c13c8254836f 0x44e08982fb05fa 0x2e209dc0490275) (w 0x7140cd40b985d2 0x70604880ba837b 0x73615182ad0941 0x74e21582970851)) (q (w 0xae016802b0375 0x104a0dcc1b9096d 0x42c11641bd837a 0x16c0de41d58926) (w 0x113424d839103aa 0x1d4092818a80b7 0x23c05880ab014e 0x1140a18403016a))) (q (q (w 0x13ac1fe82bd0586 0x56421b82e509be 0x11f4102820b041e 0x8424f8361092e) (w 0xd340eb8107084e 0x16c0d28391089a 0x126c1c8849303aa 0x124414b849280b7)) (q (w 0x40424a40b180b6 0x30426040b18162 0x496019841c8183 0x12ca0a1c165096d) (w 0x4ec25a405f80be 0xb2c00780088277 0xa0a004c2d70332 0xc05b80c7008e)))) (q (q (q (w 0x31e2748242816f 0xc5412041658682 0x8e011819a8317 0x56e19a815b060d) (w 0x66a0abc1570335 0x59c065407b80f6 0x135402484a88197 0x47608e819a82cf)) (q (w 0x66a0ccc1af0335 0x48c0cd41a58366 0x6be0d8819a8247 0x66a0d8c1ed0335) (w 0x6b40cd40838106 0x216042819a835b 0x66a039c0730335 0x21c0cd407f80fe))) (q (q (w 0x47e08f819a810f 0x452090c1210335 0x7ec0cd4115834e 0x6f60f4819a8367) (w 0x66a0eac52f0335 0xf840cd4135826a 0x77e1a7819a83b3 0x66a093c1270335)) (q (w 0x7e40cd41e1843e 0x7a6279819a83c7 0x66a0b7c16f0335 0xbcc0cd41eb85ea) (w 0x7be119819a83db 0x66a0f8c2c10335 0x9ac0cd40318062 0x7d6185819a83e7))))) (q (q (q (q (w 0x66a031c0630335 0x14340cd41e783ce 0x7ee1af819a83f3 0x66a0fec22f0335) (w 0x69c0ff420184e2 0x96012819a834f 0x66a04ec09d0335 0x1dc0cd40fd81fa)) (q (w 0xce019819a80ef 0x66a0ffc2350335 0x32c0cd4125824a 0xc041a2800c8197) (w 0x26c04c81d0801b 0x29c03a810c8133 0x98405a808f0156 0xfb4203815506ea))) (q (q (w 0xff41fb8067008a 0x82c26f815902d2 0x10c283843b040a 0x10ac1b084830972) (w 0xd340eb82dd020e 0xe44089836b08a6 0x84260828d0216 0x16c15a84170672)) (q (w 0xce2021c4bd051a 0x13fc1468081063a 0xce202dc4b3042e 0x29c0558075021a) (w 0x12cc146805b01fe 0x16e25f821709fe 0x19e02480f30871 0x4140ba817b00c9)))) (q (q (q (w 0x74c2174065837a 0xc4086832a8137 0x65a082c08303e2 0x11dc08284bf0202) (w 0x31e0638310820b 0xa3425f80050209 0x3f40dd4105897e 0x10e02184be81fb)) (q (w 0xdf2083c0fb0025 0x14e4050410d85a2 0x69c08641138a76 0x13ec19c823702a6) (w 0x7a4089808100ea 0x41c1c580130206 0xb44150841b03ee 0x1332009c53b0142))) (q (q (w 0x102c28e83b10112 0x81405580db0212 0x4c26b823702ee 0x20403a84fb0452) (w 0x11ec03e842f03b6 0x106c168802103d2 0xce429d80a10542 0x64c20540138142)) (q (w 0x2260c4818d04d2 0x4e05080130a79 0x13ea083c2d50471 0xdb40de81f90046) (w 0x7fa011c36908b6 0x8e0118383010a 0xa2086c22d0009 0x106a089c24309d2)))))) (q (q (q (q (q (w 0x9a20aac419054a 0x144067415983f6 0x55c25b405185ce 0x5bc06584c1057a) (w 0x12fc08284b506c6 0xbbc14680310106 0xabc05884bf08ee 0x16c10b84bf08ee)) (q (w 0x2c609082688063 0x102a065c0730349 0xa4c25740cf83e6 0x4860188201098a) (w 0x486090820109b5 0x2b4053801d0381 0x48408581ad04ea 0x55e05080308243))) (q (q (w 0x29a04ec09d089d 0x55c08581f50452 0xb9415b81ba82d3 0x13240948165025a) (w 0x7f426b84cd02d2 0x75c018845b0416 0x4840d580330362 0xcaa094c1570216)) (q (w 0x24404b80bb003e 0xb940b2416982ae 0x2540b484a50872 0x4840d5803303ae) (w 0xce0188129052e 0xcc27e81e10149 0x27410581a90216 0xc40ab8129052e)))) (q (q (q (w 0xce2019c1210362 0xce0ab803303de 0x55c0858169014d 0x129c01984ac8243) (w 0xa5c04e81fd0242 0xc40ab810b0252 0xc404185328067 0x68c018409d8066)) (q (w 0x9a2018c033013a 0x1f409540338076 0x1f60a582688077 0x100204ec1cf04a1) (w 0x13ea090c0e901be 0x4403440cf819e 0x24404b8015044a 0x79407580148023))) (q (q (w 0x3ac072841e80d3 0x5406f843281d7 0x10ea094c07f00e6 0x1002095c439052e) (w 0x107c21980e9007a 0x5401e83fe8297 0x2440a580df01c6 0x36c0538275015a)) (q (w 0xdc090809a802b 0x20c094808b0156 0x101200ac0db002a 0x22e203840b052e) (w 0x79c041809b01d2 0x85c01b802b0426 0xde00a8191002a 0xdfc03f80730175))))) (q (q (q (q (w 0xdfa00ac015006e 0x84201bc01500f6 0x29a04dc02b026a 0x48606d801500f6) (w 0x36c22180e3019d 0x3fc14b8010819f 0x22c071812a8023 0x33c008803d003e)) (q (w 0x23409080970122 0x5405f8217013e 0x5403d80ad006e 0x394219401181b6) (w 0xbdc0bc401583ca 0x24400a81f3003f 0x4406d8095012e 0x29400e81a4802b))) (q (q (w 0x7600a80db00fe 0x29404d851b03c9 0xde04f808d00f6 0x3dc01ec2650989) (w 0xdc21680e90812 0x85c06d8015003a 0x24c034407f8022 0x102403f807300d3)) (q (w 0x10f401b842d01d2 0x54008821701b6 0x1a40784037803a 0x4403d807301d6) (w 0x36c053401d803a 0x7600a8037003a 0x1ec05280410079 0x37c072801f085a)))) (q (q (q (w 0x4400a801d0192 0x9fc0a2401181b6 0x16406a800f0186 0x14c05c81b5005a) (w 0x75406980c4801f 0x440864015808e 0x1314077841a803b 0x2da00fc011003a)) (q (w 0x54413d827f0012 0x15c04280470032 0x11c0f080608013 0xe1c0118085024e) (w 0x84c02b80b90706 0xe0c04280148033 0x5600c8007037a 0x5422180e10835))) (q (q (w 0x7c00e801101b6 0x74008841a802b 0x64076840a8033 0x5600e8015005b) (w 0x13ea016c01d0059 0x8440de812303f2 0x13ea01bc45b0426 0x1bc13b851b0012)) (q (w 0x1dc01b81bb0046 0x3c03281ae8013 0x662007c1bb0056 0x78c01c851902be) (w 0x3c1098211037a 0xc02980d7070e 0x384221845b0012 0x7c00a802d0032))))))))) (q (q (q (q (q (q (q (w 0x106a001c0db003a 0xc00e842f01ce 0x3cc0b340038022 0x3e14f80128013) (w 0x92008c0f302d9 0xc54006401383ba 0x5608e8268801b 0x9a200cc18f04d1)) (q (w 0xca4134401d833e 0x8e0208268803f 0x9a2012c03f04d1 0x4c4134402d823e) (w 0xe60a08268806f 0x9a201ec13304d1 0x51c134403f8292 0x11e0a682688083))) (q (q (w 0xe0c0c0802f0885 0xf401581bb0082 0x14e012832e805f 0xb6c05580970175) (w 0x166048833c80af 0x18620e80490829 0x19602b80330175 0x12ca034c025067d)) (q (w 0x15a037c4c500f2 0x2c40d240578662 0x1de010847480e7 0x42c02c805300c9) (w 0xcc01280ba80a7 0x6cc00a8198804b 0x16604080ba802b 0x1312032c01f0229)))) (q (q (q (w 0x6a203dc41b032a 0x1c0ef407f800e 0x21600382108103 0x3f2045c00701b1) (w 0x1d40124007800e 0x29c0388024811b 0x13408c40718156 0x1361998247068a)) (q (w 0x24e12e825b0341 0xdac11e82e3020d 0x24e1308092812f 0x26e17780a1097d) (w 0x15a02cc07500b1 0x23607d837f011a 0x3e24e800f097d 0x3c04fc00b09b1))) (q (q (w 0x15c084840b031a 0x37c0ed84d7097e 0x11ec0468443085e 0x13140bf84af00a6) (w 0x14e404f40a58136 0x29401280750112 0x12fc21781db01be 0x110c029847b09ae)) (q (w 0x26c26284af011a 0x244012408982fe 0x224081807100ae 0x5fc04d84c5095e) (w 0x12ba038c4bf07ea 0x13140bf80530912 0x19402340898136 0x54c00581810082))))) (q (q (q (q (w 0x110c23d8071097e 0x2a402c803d0376 0x76c06d808d00d2 0x131402b8103085e) (w 0x22423d817f0136 0x61402280b4808f 0xfcc00583fd0586 0x23c103802905ca)) (q (w 0x3c26c8367008e 0x40c205842f03b6 0x122c02b80db0212 0x22423d84bf09a2) (w 0x13140468443093a 0xac2007c17f0136 0x61402280510272 0xfdc15f82c30306))) (q (q (w 0xfcc1b5800b07fa 0xd9c07182070052 0x2bc081842f03ba 0x14e403680a709b2) (w 0x8c03a80910816 0x234221800f004a 0x131425f84d10916 0x22423d817f0136)) (q (w 0xa54257400b893a 0x425f849d0016 0x1ba005c09b098a 0x714005400f8002) (w 0x960a184ce8047 0x12c2010c02108ed 0x84260402980ee 0x11e0df800a8043)))) (q (q (q (w 0x146005829f00d5 0xa2010c0210965 0x17c01082970092 0x12cc02184768053) (w 0x6dc19d82488087 0x166159806e80af 0x8e02880230825 0x2a028c0f300c1)) (q (w 0xa7c1bb405f853a 0x17c03740618016 0x14e011806100a6 0x11dc02d81010015) (w 0xa340298023008e 0x2e00581c30016 0x8e0058105082d 0x2c05881ed0825))) (q (q (w 0x1e2023c023053e 0x11e02380230002 0xfc03e808b0055 0x584023402b807a) (w 0x12fc00080a0808f 0x11c20d808300e6 0x11da023c1610016 0x14e00584170062)) (q (w 0x69202dc00b0331 0x2c0d7405f8016 0x196005808680c3 0x1fa034c00b021d) (w 0x2c0ec406b8016 0x1c6005808080db 0x7d203ac00b03d9 0x2c03140778016)))))) (q (q (q (q (q (w 0x1e6005812480c7 0x20a03ec00b03d5 0x2c003407f8016 0x20600580b0800f) (w 0xb2018c00b0061 0x2c001402d8016 0x20e00581e88007 0x562043c00b0195)) (q (w 0x2c03940898016 0x2e005801480e7 0x1f400ac01f0055 0x20402384ad082a) (w 0x2ea015c0730112 0x21e0408077010e 0x21a047c2970045 0x20420d84d7002a))) (q (q (w 0x56015808f0112 0x5402381cb095d 0x2460e580148057 0x24401583810029) (w 0xae153806e802b 0x740358037007d 0x12b423a801f003b 0x540448081008e)) (q (w 0x11dc1498478807f 0x7c00e80a280df 0x540448081008e 0x5401a84bc802b) (w 0xc7c2574015807e 0x23a00ec0470942 0x10200fc01d0396 0xcc01e802f0116)))) (q (q (q (w 0x75c0408077010e 0x133400180150112 0x7200ac01f097e 0x5420d84bf0532) (w 0x6c0034015803e 0x1ac00c80370082 0x224040804708ea 0x12fa003c01500e6)) (q (w 0x28c1468031030e 0x1e0038015008e 0x1c02381c9095d 0x660008006802b) (w 0x6e00381c70045 0x54149800f000d 0xc420a40078036 0x3e003804708ea))) (q (q (w 0x3c003803100dd 0xac00c800f02aa 0x8241284007803a 0x1e00c8006801f) (w 0x56032802d00bd 0x11dc00cc005097d 0x85c02c80528037 0x6c018807b0036)) (q (w 0xdc10981ba8037 0x7e01e8358803b 0x106a00dc0a10035 0x30426c402380a2) (w 0x132409d84ca8057 0xfcc21f402d800e 0xd8c02b402f857a 0x140214033862e))))) (q (q (q (q (w 0x1600d82ef097e 0x214030801f00f9 0x74027800b00e2 0xa4015400b812a) (w 0x1fc02e401d85de 0x1c00080150a52 0x7e00d800501ea 0x140be85330009)) (q (w 0xc420d4005803e 0x28c018852d08f6 0x67410e80c6803f 0x86c0134029800a) (w 0xa410c80050052 0x4dc1cf8068804f 0x141a280bc8053 0x27400b80288057))) (q (q (w 0xfec0c5828b02d6 0xf540ae83cb07b2 0xac08d83d10a06 0xd841b58345025e) (w 0x12a00bc0050666 0x120c1e583ed0066 0x3c0b8828506d6 0x10ec17082e7068a)) (q (w 0xc4410281bb0132 0xc8c25c8017025a 0x41468015096a 0x6c17780210682) (w 0x3e00380050032 0xd4c1db82590279 0x3c1e883db001a 0x26421d82e705c2)))) (q (q (q (w 0xc441a082050376 0xad400a836b0666 0xd140298483051a 0x12e400b812d0602) (w 0x8425a80050646 0x6c000801905de 0x75c02d400d800e 0xfb41458243022e)) (q (w 0xd9400683f70796 0x8400284b50666 0x1c00c801b05de 0x442006c4bf096e) (w 0x3340ad81730166 0x1141e583df01a2 0xfec12b823f0522 0x81c0b183fd07ee))) (q (q (w 0x2c03382e501ba 0x12403180110002 0x6c14b80790046 0xd1419183630012) (w 0xc0168301000a 0x6c00e81cb001a 0xbc0414003804a 0xa5c252808d0026)) (q (w 0x40018361001a 0x26003810d0036 0x23400981130881 0x40068297000a) (w 0x24013810d0036 0x2401381b90006 0xe405440098006 0x80c03a806d0376))))))) (q (q (q (w 0x54208807f0076 0x2c01885288017 0x6c001836f0002 0x600682a30012) (w 0x2400081cd003d 0x3d40114001801a 0x6c26c82d10106 0x3400080f3095e)) (q (w 0xfdc02a805a8007 0xdac0b2852303ae 0x14001833306ca 0x2600380010992) (w 0x4fc0a780f90485 0xb7c1f683d907f6 0xf4428183d50126 0xc0411d804d0012))) (q (w 0x6c1778345012e 0xdac24584d1001a 0x1324001833306ca 0x40028351064a) (w 0xa1424e84cd000e 0x4006817d0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2695197 : (runProg 5 (evenMask 217) (s2695197,get4 s2695197 0) p2695197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h63 h64 h91 h100 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695197 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1550,Z3897,(R (R u1 Z18 1) u5 5)⟩,⟨Z500,Z2057,Z4082,Z500⟩,⟨Z815,(R u57 Z2490 57),Z815,Z815⟩,⟨Z1182,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z68 65),Z1634,Z3942,(R u65 Z68 65)⟩,⟨Z592,(R u44 Z2232 44),(R Z4114 u107 107),Z592⟩,⟨Z924,Z2657,Z924,Z924⟩,⟨Z1227,Z3501,Z1227,Z1227⟩⟩,⟨⟨Z184,Z1787,(R Z3974 u115 115),Z184⟩,⟨Z698,Z2348,(R Z4131 u107 107),Z698⟩,⟨Z1018,Z2797,Z1018,Z1018⟩,⟨(R u28 Z1408 28),Z3668,(R u28 Z1408 28),(R u28 Z1408 28)⟩⟩,⟨⟨Z401,(R u37 Z1913 37),(R Z4024 u107 107),Z401⟩,⟨Z783,(R u63 Z2398 63),Z783,Z783⟩,⟨(R u85 Z1104 85),(R u57 Z2947 57),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1520,Z3830,Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u63 Z1569 63),Z3909,(R u65 Z23 65)⟩,⟨Z506,(R (R (R Z2166 u105 105) u108 108) u122 122),Z4094,Z506⟩,⟨Z821,Z2580,Z821,Z821⟩,⟨Z1200,(R u63 (R Z3237 u59 59) 63),Z1200,Z1200⟩⟩,⟨⟨(R u65 Z115 65),(R Z1653 u92 92),Z3950,(R u65 Z115 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R u44 Z2237 44),Z4118,(R (R Z615 u92 92) u108 108)⟩,⟨Z932,Z2686,Z932,Z932⟩,⟨Z1313,Z3525,Z1313,Z1313⟩⟩,⟨⟨Z287,(R u37 (R Z1888 u5 5) 37),Z3992,Z287⟩,⟨Z724,Z2358,(R Z4145 u124 124),Z724⟩,⟨(R Z1037 u92 92),(R u63 Z2823 63),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u28 Z1412 28),Z3763,(R u28 Z1412 28),(R u28 Z1412 28)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1936 101),Z4039,(R u65 Z434 65)⟩,⟨Z791,Z2412,Z791,Z791⟩,⟨(R u85 Z1110 85),(R u57 Z2956 57),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1532,Z3868,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1591 91),Z3925,(R u65 Z31 65)⟩,⟨(R u91 Z541 91),(R u44 Z2179 44),(R Z4103 u100 100),(R u91 Z541 91)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2618 u59 59),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1216,Z3310,Z1216,Z1216⟩⟩,⟨⟨(R u65 Z128 65),(R Z1658 u92 92),Z3959,(R u65 Z128 65)⟩,⟨Z619,(R u44 Z2241 44),Z4122,Z619⟩,⟨(R u91 Z967 91),Z2753,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3614,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z309,(R u101 Z1894 101),(R Z3997 u107 107),Z309⟩,⟨Z749,Z2367,(R Z4156 u124 124),Z749⟩,⟨(R u85 Z1060 85),Z2859,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1470,Z3786,Z1470,Z1470⟩⟩,⟨⟨Z486,(R u101 Z1998 101),Z4066,Z486⟩,⟨Z797,Z2465,Z797,Z797⟩,⟨(R u21 Z1140 21),(R Z3179 u64 64),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1539,Z3876,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 Z1607 28),Z3931,(R u65 Z62 65)⟩,⟨(R u91 Z550 91),(R u44 Z2227 44),(R Z4109 u100 100),(R u91 Z550 91)⟩,⟨Z897,Z2650,Z897,Z897⟩,⟨Z1220,Z3394,Z1220,Z1220⟩⟩,⟨⟨Z173,(R Z1761 u100 100),Z3970,Z173⟩,⟨Z648,(R u101 Z2317 101),(R Z4127 u107 107),Z648⟩,⟨Z989,Z2768,Z989,Z989⟩,⟨(R u123 (R u91 Z1387 91) 123),Z3654,(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨Z335,(R u37 Z1906 37),(R Z4011 u124 124),Z335⟩,⟨Z775,Z2374,(R Z4165 u124 124),Z775⟩,⟨Z1076,Z2909,Z1076,Z1076⟩,⟨Z1510,Z3826,Z1510,Z1510⟩⟩,⟨⟨Z495,Z2045,Z4070,Z495⟩,⟨Z809,(R Z2482 u108 108),Z809,Z809⟩,⟨(R u85 Z1166 85),(R (R Z3205 u122 122) u125 125),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1543,Z3883,Z1543,Z1543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1551,(R Z3906 u100 100),(R u65 Z19 65)⟩,⟨Z501,(R Z2060 u100 100),(R Z4083 u107 107),Z501⟩,⟨Z816,Z2541,Z816,Z816⟩,⟨Z1190,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z69 65),Z1635,Z3944,(R u65 Z69 65)⟩,⟨Z602,(R u44 Z2233 44),Z4115,Z602⟩,⟨Z926,Z2658,Z926,Z926⟩,⟨Z1231,Z3517,Z1231,Z1231⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z1812 u100 100) u107 107) u115 115),(R Z3978 u124 124),(R Z189 u100 100)⟩,⟨Z702,Z2349,Z4133,Z702⟩,⟨Z1027,Z2802,Z1027,Z1027⟩,⟨(R u28 Z1409 28),Z3670,(R u28 Z1409 28),(R u28 Z1409 28)⟩⟩,⟨⟨Z403,(R u101 Z1932 101),Z4025,Z403⟩,⟨Z785,(R u63 Z2399 63),Z785,Z785⟩,⟨(R u85 Z1106 85),(R u57 Z2948 57),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1527,Z3854,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1580 91),(R Z3915 u124 124),(R u65 Z25 65)⟩,⟨Z507,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z4097 u124 124),Z507⟩,⟨Z822,(R (R Z2589 u113 113) u122 122),Z822,Z822⟩,⟨Z1201,Z3304,Z1201,Z1201⟩⟩,⟨⟨(R u65 Z116 65),(R Z1654 u92 92),(R Z3951 u107 107),(R u65 Z116 65)⟩,⟨(R (R Z616 u92 92) u108 108),(R u44 Z2238 44),Z4119,(R (R Z616 u92 92) u108 108)⟩,⟨Z934,(R (R (R Z2697 u100 100) u115 115) u124 124),Z934,Z934⟩,⟨Z1331,Z3569,Z1331,Z1331⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1889 101),(R Z3993 u100 100),(R Z298 u69 69)⟩,⟨Z735,Z2359,Z4146,Z735⟩,⟨(R Z1039 u92 92),(R u63 Z2824 63),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u28 Z1413 28),Z3776,(R u28 Z1413 28),(R u28 Z1413 28)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1938 101),(R Z4040 u107 107),(R u65 Z437 65)⟩,⟨Z793,Z2417,Z793,Z793⟩,⟨(R u85 Z1111 85),(R u63 (R u57 Z3106 57) 63),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1533,Z3873,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1596 91),(R Z3928 u100 100),(R u65 Z32 65)⟩,⟨Z543,(R u44 Z2224 44),(R (R Z4104 u100 100) u107 107),Z543⟩,⟨(R u85 (R u65 Z862 65) 85),Z2647,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1217,Z3321,Z1217,Z1217⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1672 1) 37),Z3962,Z139⟩,⟨Z621,(R u44 Z2242 44),(R Z4124 u107 107),Z621⟩,⟨(R u91 Z970 91),Z2764,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3619,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z331,(R u101 Z1895 101),(R Z3998 u107 107),Z331⟩,⟨Z761,Z2368,(R Z4157 u124 124),Z761⟩,⟨(R u85 Z1062 85),(R Z2880 u64 64),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),Z3787,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z488,Z2009,(R Z4067 u100 100),Z488⟩,⟨Z805,Z2471,Z805,Z805⟩,⟨(R u21 Z1141 21),(R Z3180 u64 64),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1540,Z3880,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1611 28),(R Z3937 u124 124),(R u65 Z63 65)⟩,⟨(R u91 Z555 91),(R u44 Z2228 44),(R Z4110 u100 100),(R u91 Z555 91)⟩,⟨Z904,Z2653,Z904,Z904⟩,⟨Z1222,Z3463,Z1222,Z1222⟩⟩,⟨⟨Z175,Z1773,(R Z3971 u107 107),Z175⟩,⟨(R Z665 u69 69),(R (R Z2325 u105 105) u125 125),(R Z4128 u107 107),(R Z665 u69 69)⟩,⟨(R u28 Z991 28),Z2770,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z3658,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨Z378,(R u37 Z1907 37),(R Z4012 u124 124),Z378⟩,⟨Z777,Z2379,Z777,Z777⟩,⟨(R u21 Z1077 21),Z2910,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1512,Z3827,Z1512,Z1512⟩⟩,⟨⟨Z497,Z2046,(R Z4076 u124 124),Z497⟩,⟨Z810,(R Z2484 u108 108),Z810,Z810⟩,⟨(R u85 Z1167 85),(R (R Z3206 u122 122) u125 125),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1544,Z3884,Z1544,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1553,Z3907,(R u65 Z21 65)⟩,⟨Z502,Z2117,(R Z4084 u107 107),Z502⟩,⟨Z818,Z2562,Z818,Z818⟩,⟨Z1196,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1196,Z1196⟩⟩,⟨⟨(R u65 Z70 65),Z1636,Z3948,(R u65 Z70 65)⟩,⟨(R Z612 u92 92),(R u44 Z2235 44),Z4116,(R Z612 u92 92)⟩,⟨Z927,Z2659,Z927,Z927⟩,⟨(R u57 Z1242 57),Z3521,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z262,Z1819,Z3984,Z262⟩,⟨Z718,Z2351,(R Z4138 u124 124),Z718⟩,⟨Z1031,(R u63 Z2811 63),Z1031,Z1031⟩,⟨(R u28 Z1410 28),Z3742,(R u28 Z1410 28),(R u28 Z1410 28)⟩⟩,⟨⟨Z404,(R u101 Z1933 101),(R Z4031 u124 124),Z404⟩,⟨Z787,(R u63 Z2401 63),Z787,Z787⟩,⟨(R u85 Z1107 85),(R u57 Z2951 57),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1529,Z3861,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1584 91),Z3921,(R u65 Z26 65)⟩,⟨Z510,(R (R Z2168 u105 105) u122 122),(R Z4098 u124 124),Z510⟩,⟨Z823,(R Z2615 u59 59),Z823,Z823⟩,⟨Z1202,Z3305,Z1202,Z1202⟩⟩,⟨⟨(R u65 Z117 65),(R Z1655 u92 92),Z3952,(R u65 Z117 65)⟩,⟨(R (R Z617 u92 92) u108 108),(R u44 Z2239 44),Z4120,(R (R Z617 u92 92) u108 108)⟩,⟨Z936,(R u37 (R u21 Z2710 21) 37),Z936,Z936⟩,⟨(R (R Z1335 u89 89) u92 92),Z3591,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z305,(R u101 Z1890 101),(R Z3994 u100 100),Z305⟩,⟨Z747,Z2361,(R (R Z4151 u115 115) u124 124),Z747⟩,⟨(R Z1040 u92 92),Z2842,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u28 Z1414 28),Z3778,(R u28 Z1414 28),(R u28 Z1414 28)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u101 Z1939 101),Z4041,(R (R Z455 u89 89) u105 105)⟩,⟨Z794,(R (R Z2434 u107 107) u127 127),Z794,Z794⟩,⟨(R u21 Z1131 21),(R u63 (R u57 Z3118 57) 63),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1537,Z3874,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1603 u127 127),Z3929,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z544 91),(R u44 Z2225 44),(R Z4105 u100 100),(R u91 Z544 91)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2648,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1218,Z3328,Z1218,Z1218⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1692 65) 101),Z3968,Z141⟩,⟨Z622,(R u44 Z2243 44),(R Z4125 u107 107),Z622⟩,⟨(R u91 Z979 91),Z2766,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u123 (R u91 Z1385 91) 123),Z3620,(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩⟩,⟨⟨Z332,(R u101 Z1898 101),Z4000,Z332⟩,⟨Z771,Z2369,Z4158,Z771⟩,⟨(R u85 Z1066 85),(R Z2881 u64 64),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),Z3789,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z489,Z2011,Z4068,Z489⟩,⟨Z807,Z2476,Z807,Z807⟩,⟨(R u85 Z1156 85),(R Z3181 u64 64),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1541,Z3881,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 Z1617 28),Z3938,(R u65 Z64 65)⟩,⟨(R Z560 u107 107),(R u44 Z2229 44),(R (R Z4111 u100 100) u124 124),(R Z560 u107 107)⟩,⟨Z920,Z2654,Z920,Z920⟩,⟨Z1223,Z3467,Z1223,Z1223⟩⟩,⟨⟨Z178,Z1782,Z3972,Z178⟩,⟨(R Z668 u69 69),Z2329,(R Z4129 u107 107),(R Z668 u69 69)⟩,⟨(R u28 Z994 28),Z2790,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u28 Z1405 28),Z3661,(R u28 Z1405 28),(R u28 Z1405 28)⟩⟩,⟨⟨Z379,(R u37 Z1910 37),Z4014,Z379⟩,⟨Z779,Z2382,Z779,Z779⟩,⟨(R u21 Z1078 21),(R u57 Z2923 57),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1513,Z3828,Z1513,Z1513⟩⟩,⟨⟨Z498,Z2051,(R Z4079 u100 100),Z498⟩,⟨Z812,(R Z2486 u108 108),Z812,Z812⟩,⟨(R u85 Z1169 85),(R (R Z3207 u122 122) u125 125),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1545,Z3886,Z1545,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z1563 63),(R Z3908 u107 107),(R u65 Z22 65)⟩,⟨Z505,(R (R (R Z2164 u105 105) u108 108) u122 122),Z4086,Z505⟩,⟨Z819,Z2563,Z819,Z819⟩,⟨Z1199,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1199,Z1199⟩⟩,⟨⟨(R u1 Z104 1),Z1646,(R Z3949 u100 100),(R u1 Z104 1)⟩,⟨(R (R Z614 u92 92) u108 108),(R u44 Z2236 44),(R Z4117 u115 115),(R (R Z614 u92 92) u108 108)⟩,⟨Z929,Z2660,Z929,Z929⟩,⟨Z1288,Z3524,Z1288,Z1288⟩⟩,⟨⟨Z284,Z1841,Z3988,Z284⟩,⟨Z719,Z2356,Z4139,Z719⟩,⟨(R Z1036 u92 92),(R u63 Z2815 63),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u28 Z1411 28),Z3756,(R u28 Z1411 28),(R u28 Z1411 28)⟩⟩,⟨⟨Z405,(R u101 Z1934 101),(R Z4038 u100 100),Z405⟩,⟨Z789,(R u63 Z2402 63),Z789,Z789⟩,⟨(R u85 Z1109 85),(R u57 Z2953 57),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1530,Z3866,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1585 91),Z3923,(R u65 Z27 65)⟩,⟨Z512,(R (R Z2169 u108 108) u122 122),Z4100,Z512⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2616 u59 59),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1213,Z3306,Z1213,Z1213⟩⟩,⟨⟨(R u65 Z118 65),(R Z1657 u92 92),(R Z3958 u124 124),(R u65 Z118 65)⟩,⟨Z618,(R u44 Z2240 44),(R Z4121 u124 124),Z618⟩,⟨(R Z957 u27 27),(R u101 (R u85 Z2736 85) 101),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3593,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z308,(R u101 Z1891 101),Z3996,Z308⟩,⟨Z748,Z2366,(R Z4152 u115 115),Z748⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2858 u115 115) u127 127),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u21 Z1449 21),Z3784,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z459,(R u101 Z1986 101),(R Z4047 u124 124),Z459⟩,⟨Z796,Z2435,Z796,Z796⟩,⟨(R u21 Z1133 21),Z3158,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1538,Z3875,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1606,(R Z3930 u107 107),(R u1 Z45 1)⟩,⟨(R u91 Z546 91),(R u44 Z2226 44),(R Z4108 u100 100),(R u91 Z546 91)⟩,⟨Z883,Z2649,Z883,Z883⟩,⟨Z1219,Z3341,Z1219,Z1219⟩⟩,⟨⟨Z172,Z1712,(R Z3969 u100 100),Z172⟩,⟨Z645,Z2276,(R (R Z4126 u107 107) u115 115),Z645⟩,⟨(R Z985 u115 115),Z2767,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u123 (R u91 Z1386 91) 123),Z3644,(R u123 (R u91 Z1386 91) 123),(R u123 (R u91 Z1386 91) 123)⟩⟩,⟨⟨Z334,(R u101 (R Z1904 u69 69) 101),Z4008,Z334⟩,⟨Z772,Z2370,(R Z4162 u124 124),Z772⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2884 u64 64),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1500,Z3791,Z1500,Z1500⟩⟩,⟨⟨Z491,Z2030,(R Z4069 u107 107),Z491⟩,⟨Z808,Z2477,Z808,Z808⟩,⟨(R u85 Z1157 85),(R Z3184 u64 64),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1542,Z3882,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1630 u64 64),Z3940,(R u65 Z65 65)⟩,⟨Z565,(R u44 Z2231 44),(R Z4112 u100 100),Z565⟩,⟨Z923,Z2656,Z923,Z923⟩,⟨Z1226,Z3488,Z1226,Z1226⟩⟩,⟨⟨Z181,Z1785,Z3973,Z181⟩,⟨Z671,Z2339,(R (R Z4130 u107 107) u124 124),Z671⟩,⟨(R u28 Z1000 28),Z2794,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u28 Z1407 28),Z3663,(R u28 Z1407 28),(R u28 Z1407 28)⟩⟩,⟨⟨Z400,(R u37 Z1911 37),(R Z4022 u100 100),Z400⟩,⟨Z780,(R u63 Z2394 63),Z780,Z780⟩,⟨(R u85 Z1103 85),(R u57 Z2927 57),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1516,Z3829,Z1516,Z1516⟩⟩,⟨⟨Z499,Z2052,(R Z4080 u100 100),Z499⟩,⟨Z813,(R Z2487 u108 108),Z813,Z813⟩,⟨(R u85 Z1170 85),(R Z3210 u122 122),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1547,Z3896,Z1547,Z1547⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2695197 ok2695197)
