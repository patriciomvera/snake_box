import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2676425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 417827) (lf 126455112319016) (lf 417827) (lf 417827)) (lf 680003) (lf 6376087639)) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 1532079) (lf 125357748158536) (lf 1532079) (lf 1532079)) (lf 8560262142083443769540) (lf 9076870067985174806694)) (node (node (lf 117110136283283) (lf 3539315) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 123709085573321) (lf 16040960177)) (node (node (lf 33537319477269) (lf 109961632350236) (lf 33537319477269) (lf 33537319477269)) (lf 16845873339) (lf 48934106603593) (lf 16712016089))) (node (node (node (lf 873787397950718084) (lf 3211559) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 15772057652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 117111747322053) (lf 1004422578034032798)) (node (node (lf 25840603766799) (lf 3342667) (lf 25840603766799) (lf 25840603766799)) (node (lf 11611185293) (lf 126458199326806) (lf 11611185293) (lf 11611185293)) (lf 1925325) (lf 16712016103)) (node (node (lf 47830836371463) (lf 3506559) (lf 47830836371463) (lf 47830836371463)) (lf 11363716796102272647188) (lf 6107603027) (lf 1007715)) (node (node (lf 846764701413179532) (lf 109961766567966) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115557187741) (lf 136903762043081) (lf 114852565098911132447113276))) (node (node (node (lf 13221666949) (lf 3522861) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137479) (lf 12885450816) (lf 56628540137479) (lf 56628540137479)) (lf 47834058006599) (lf 6913040483)) (node (node (lf 7674566190327676371080) (lf 3277149) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702695) (lf 15772467302) (lf 11879702695) (lf 11879702695)) (lf 7315496973) (lf 893035)) (node (node (lf 88520954929301) (lf 15771762704) (lf 88520954929301) (lf 88520954929301)) (lf 9076653868811560468630) (lf 102762974726248130400632900) (lf 1728691)) (node (node (lf 35736342749213) (lf 1597475) (lf 35736342749213) (lf 35736342749213)) (lf 4362592311) (lf 9150562459341049888920) (lf 1024065))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331929608) (lf 14362001475) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 127008023044231) (lf 1062975421309026468)) (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 14027448519) (lf 15906480301)) (node (node (lf 10404368998033204142098) (lf 15033630816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953395353) (lf 103367511432038939215151126) (lf 974935)) (node (node (lf 123705863954577) (lf 1335403) (lf 123705863954577) (lf 123705863954577)) (lf 35738356260913) (lf 51133398294557) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 138549740404776) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 6376054815)) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 136352864600136) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 117108257235077) (lf 3449251) (lf 117108257235077) (lf 117108257235077)) (lf 3691405331) (lf 14027448465) (lf 15906513073)) (node (node (lf 85837127663781805736280084) (lf 125354795368476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 66526426882121) (lf 8389615707))) (node (node (node (lf 4630585349) (lf 3375401) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 12214362166) (lf 125906229502117) (lf 125906229502117)) (lf 117111478853765) (lf 6510288929)) (node (node (lf 96216999387271) (lf 3424597) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906218125) (lf 125359358771296) (lf 15906218125) (lf 15906218125)) (lf 1794243) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 86871082516496) (lf 87421443301523) (lf 87421443301523)) (lf 12685058213) (lf 6107586579) (lf 811059)) (node (node (lf 88521357615255) (lf 125354929586206) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472885) (lf 136904298930389) (lf 16980590780))) (node (node (node (lf 4764803079) (lf 3309875) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 56630687948871) (lf 1876069)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 11745419407) (lf 16644923512) (lf 11745419407) (lf 11745419407)) (lf 15906480325) (lf 1941739)) (node (node (lf 14563877015) (lf 10604445726) (lf 14563877015) (lf 14563877015)) (lf 12953510057) (lf 102762974726246480931749908) (lf 8121131061)) (node (node (lf 53330676293663) (lf 13423108168) (lf 53330676293663) (lf 53330676293663)) (lf 4228309039) (lf 6376087635) (lf 8389599329))) (node (node (node (lf 22541129293829) (lf 3277117) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879653541) (lf 15301640259) (lf 11879653541) (lf 11879653541)) (lf 1646665) (lf 61029808365607)) (node (node (lf 46731190509587) (lf 3178861) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783057) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 120407194837147) (lf 1925272) (lf 120407194837147) (lf 120407194837147)) (lf 864791196094234776) (lf 122610110881991) (lf 7986667575)) (node (node (lf 123705863938201) (lf 16912449571) (lf 123705863938201) (lf 123705863938201)) (lf 12953575613) (lf 53332555767837) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 13087703092) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 112710479126669) (lf 3457353) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 876621) (lf 66527500738633)) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (lf 12550856883) (lf 123709085556881) (lf 130857723101360)) (node (node (lf 103914654638235) (lf 10603487262) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977629) (lf 66526963769417) (lf 8255135803))) (node (node (node (lf 4630814725) (lf 3522857) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 117659958689846) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907840311429) (lf 123710025113761)) (node (node (lf 113810124955783) (lf 3359063) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 136904835899593)) (node (node (lf 118207768879239) (lf 98965710602256) (lf 118207768879239) (lf 118207768879239)) (lf 30239992635415) (lf 14698602707) (lf 2023651)) (node (node (lf 122608365592731) (lf 11274616867) (lf 122608365592731) (lf 122608365592731)) (lf 139100905971885) (lf 136903762026649) (lf 1007679))) (node (node (node (lf 4765048839) (lf 3473717) (lf 4765048839) (lf 4765048839)) (node (lf 127005338427527) (lf 12885778496) (lf 127005338427527) (lf 127005338427527)) (lf 118211393167559) (lf 107598678076773038304280612)) (node (node (lf 3422740499) (lf 3342691) (lf 3422740499) (lf 3422740499)) (lf 16040452239) (lf 1695823) (lf 1941613)) (node (node (lf 14563877013) (lf 12080840756) (lf 14563877013) (lf 14563877013)) (lf 16711606441) (lf 972894631594852500) (lf 7852564533)) (node (node (lf 10625756967207516225552) (lf 14362632278) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115691405471) (lf 16846151899) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8560081976655523119240) (lf 1925187) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877768) (lf 108203214782563847118569510)) (node (node (lf 46732801187861) (lf 3211631) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 16040714383) (lf 13503516619794991923246)) (node (node (lf 981871590655615122) (lf 10469269532) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 9076798002144061571270) (lf 16577781975)) (node (node (lf 106113677861009) (lf 105564391079976) (lf 106113677861009) (lf 106113677861009)) (lf 12953559217) (lf 68725718556701) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 1008928926708973774)) (node (node (lf 918828892453732493) (lf 3195211) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063703106) (lf 15638257893)) (node (node (lf 30238650327059) (lf 3359103) (lf 30238650327059) (lf 30238650327059)) (lf 33538661720085) (lf 15101206673) (lf 958547)) (node (node (lf 720662262378037388) (lf 100066161770526) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810925) (lf 119311441764505) (lf 2072701))) (node (node (node (lf 10000375941) (lf 3260715) (lf 10000375941) (lf 10000375941)) (node (lf 30239321546759) (lf 12214689846) (lf 30239321546759) (lf 30239321546759)) (lf 8412634141899923931268) (lf 123709957996704)) (node (node (lf 82209907356971112272592904) (lf 3490135) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228243471) (lf 15772450916) (lf 4228243471) (lf 4228243471)) (lf 7315497029) (lf 16712016041)) (node (node (lf 118208171532423) (lf 13087408144) (lf 118208171532423) (lf 118208171532423)) (lf 11437512784544503578646) (lf 51133264076821) (lf 2056403)) (node (node (lf 8191210140627843072142) (lf 12214255651) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1564735) (lf 136903761928345) (lf 7449862207))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 13422362691) (lf 22542605918217) (lf 22542605918217)) (lf 118210990497927) (lf 130307497435301)) (node (node (lf 12013707411) (lf 3506533) (lf 12013707411) (lf 12013707411)) (lf 26941189333009) (lf 6375989319) (lf 15906676941)) (node (node (lf 1269787) (lf 1597592) (lf 1269787) (lf 1269787)) (lf 16711688373) (lf 48934106488855) (lf 8121147495)) (node (node (lf 88521357598865) (lf 15302156388) (lf 88521357598865) (lf 88521357598865)) (lf 105015911309471) (lf 1126021967331868826) (lf 3260675))) (node (node (node (lf 110512261111943) (lf 3547567) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994736881380318609442) (lf 16913031292) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 128107132035271) (lf 9076870068535266394278)) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (lf 11879653521) (lf 53331750395977) (lf 131407143362735)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (lf 8254873627) (lf 9076798002144061472918) (lf 2039929)) (node (node (lf 7084274890716363292816) (lf 116559507521576) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 869299194305052832) (lf 53332690001999) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 155653) (lf 155653)) (node (lf 811043) (lf 11275165736) (lf 811043) (lf 811043)) (lf 811075) (lf 52232909938719)) (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (node (lf 1532067) (lf 126457259802696) (lf 1532067) (lf 1532067)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 14027448521) (lf 16040730801)) (node (node (lf 51131384602653) (lf 116558702215196) (lf 51131384602653) (lf 51131384602653)) (lf 12819325083) (lf 66526426882133) (lf 136905708339416))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 1843297)) (node (node (lf 43432789811215) (lf 3342673) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218149) (lf 15772336214) (lf 15906218149) (lf 15906218149)) (lf 1695939) (lf 15638257865)) (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025196665124454420) (lf 5704933395) (lf 1007699)) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 119311441666201) (lf 139105067180221))) (node (node (node (lf 13221798021) (lf 3457327) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 13087801408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630151028807) (lf 106993846205060452603936802)) (node (node (lf 7674638247921714299016) (lf 3342685) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879702671) (lf 136354877866086) (lf 11879702671) (lf 11879702671)) (lf 14027432133) (lf 909419)) (node (node (lf 10268893333) (lf 136349106503696) (lf 10268893333) (lf 10268893333)) (lf 12953510069) (lf 102762089264516544363790356) (lf 1126035161941164210)) (node (node (lf 53328528793629) (lf 1335363) (lf 53328528793629) (lf 53328528793629)) (lf 4362592303) (lf 1794139) (lf 991329))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 14362894422) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7896134315035445444742) (lf 1062977070777794724)) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 14966989007) (lf 139104127590605)) (node (node (lf 10404369013426501148690) (lf 15302066276) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711688361) (lf 103367511405016791359471638) (lf 974903)) (node (node (lf 123708011454623) (lf 1925283) (lf 123708011454623) (lf 123708011454623)) (lf 4362592317) (lf 68725718605853) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3440927) (lf 286739) (lf 286739)) (node (lf 1859747) (lf 100067638165556) (lf 1859747) (lf 1859747)) (lf 1859779) (lf 123710025195735)) (node (node (lf 24740957921293) (lf 3342663) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094042157) (lf 138551887888456) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443753096) (lf 66527500755017)) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (lf 92484965266054652776169490) (lf 123709085556937) (lf 130857723298000)) (node (node (lf 85837127663781805736280076) (lf 126454307012636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026805) (lf 53332287332425) (lf 8389615675))) (node (node (node (lf 4630618117) (lf 3408169) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 13087719478) (lf 125906229436549) (lf 125906229436549)) (lf 125907571875973) (lf 106389051217826615441096736)) (node (node (lf 96217938927759) (lf 3473749) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (lf 1925339) (lf 16712016101)) (node (node (lf 118207768879251) (lf 9663963152) (lf 118207768879251) (lf 118207768879251)) (lf 12685058197) (lf 14430150867) (lf 679987)) (node (node (lf 88521357615247) (lf 126454441230366) (lf 88521357615247) (lf 88521357615247)) (lf 106115557073053) (lf 123709622493337) (lf 139105000063164))) (node (node (node (lf 4764852231) (lf 3375413) (lf 4764852231) (lf 4764852231)) (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (lf 56630687883271) (lf 55531981545509)) (node (node (lf 1543675923) (lf 3162467) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 16912449643) (lf 16040452263) (lf 16040452263)) (lf 13758931085) (lf 1958123)) (node (node (lf 88520954912905) (lf 1245219) (lf 88520954912905) (lf 88520954912905)) (lf 12953510041) (lf 102762974726248130400518164) (lf 8389566549)) (node (node (lf 35736342732817) (lf 14227767331) (lf 35736342732817) (lf 35736342732817)) (lf 4228309023) (lf 8255135771) (lf 8389599297))) (node (node (node (lf 40134925950981) (lf 3326269) (lf 40134925950981) (lf 40134925950981)) (node (lf 11342749833) (lf 15302418532) (lf 11342749833) (lf 11342749833)) (lf 40136939708425) (lf 108203214782563847118798918)) (node (node (lf 46732801122323) (lf 3195245) (lf 46732801122323) (lf 46732801122323)) (lf 12953460911) (lf 13893165199) (lf 1957999)) (node (node (lf 120409073901723) (lf 16644243576) (lf 120409073901723) (lf 120409073901723)) (lf 1116998272919437480) (lf 119311441649815) (lf 16712130791)) (node (node (lf 106113677893777) (lf 16912769148) (lf 106113677893777) (lf 106113677893777)) (lf 106115691421857) (lf 68725987057693) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 109963242962996) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 123710025097375)) (node (node (lf 112710479093893) (lf 3490121) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094009357) (lf 126458065109076) (lf 4094009357) (lf 4094009357)) (lf 745551) (lf 66527500738601)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 6863008549520194945170) (lf 14027432081) (lf 130857454665904)) (node (node (lf 103914386186389) (lf 10940039198) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311925) (lf 123709622509781) (lf 16980599003))) (node (node (node (lf 78582687194285503361908741) (lf 3162411) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (lf 125908377182341) (lf 123709958062288)) (node (node (lf 113811198697607) (lf 3408215) (lf 113811198697607) (lf 113811198697607)) (node (lf 4228243495) (lf 138553498501216) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 136904835899561)) (node (node (lf 118209782161559) (lf 100065222246416) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 14430134419) (lf 2023635)) (node (node (lf 7010483411371519295630) (lf 11275624488) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971869) (lf 136904298930377) (lf 909375))) (node (node (node (lf 10134560903) (lf 3506485) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 15772155968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007486189767) (lf 107598678058756990325784612)) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715618958) (lf 5436465223) (lf 68726792429645)) (node (node (lf 10805780617) (lf 12215058486) (lf 10805780617) (lf 10805780617)) (lf 16711606425) (lf 117112082825364) (lf 7852433461)) (node (node (lf 88521357631641) (lf 15033172003) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 14967070875) (lf 3195139))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 385069) (lf 16643981379) (lf 385069) (lf 385069)) (lf 99135754527527676485861384) (lf 128108608413863)) (node (node (lf 46732801122309) (lf 3244399) (lf 46732801122309) (lf 46732801122309)) (lf 12953460909) (lf 8781650092566125265038) (lf 16040911055)) (node (node (lf 981886983952629915) (lf 10940022812) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228358203) (lf 8191327264458147414166) (lf 16577781943)) (node (node (lf 123705863905425) (lf 11274838056) (lf 123705863905425) (lf 123705863905425)) (lf 12953559201) (lf 105181121531399715726917660) (lf 3522833)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 125356405981236) (lf 55528894275589) (lf 55528894275589)) (lf 55531042021381) (lf 1008928926708973726)) (node (node (lf 918828892453707908) (lf 3244363) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 1695949) (lf 136904835916005)) (node (node (lf 47830836371475) (lf 3383707) (lf 47830836371475) (lf 47830836371475)) (lf 11363464594523139899412) (lf 8265082710607389065360) (lf 958515)) (node (node (lf 846764701413228692) (lf 105563719991326) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570810909) (lf 123709622509769) (lf 8389615677))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 15772074038) (lf 56628540153895) (lf 56628540153895)) (lf 8412670170696942895236) (lf 1013431976446263456)) (node (node (lf 82209907429028706310520840) (lf 3539287) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 5167947789) (lf 15638012073)) (node (node (lf 118209782210711) (lf 109960827043856) (lf 118209782210711) (lf 118209782210711)) (lf 11437512780695877238806) (lf 48933972254741) (lf 2056371)) (node (node (lf 8191210140077751713934) (lf 12215148598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362592315) (lf 9150593986187843240136) (lf 14093861976347205419070))) (node (node (node (lf 13355835527) (lf 3473719) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 13423370312) (lf 26940786663433) (lf 26940786663433)) (lf 127007083520135) (lf 1062977070778040516)) (node (node (lf 14161191059) (lf 3539301) (lf 14161191059) (lf 14161191059)) (lf 35737416622097) (lf 7449731143) (lf 15906676909)) (node (node (lf 17044376608787) (lf 13423018056) (lf 17044376608787) (lf 17044376608787)) (lf 12148088985) (lf 52232641372183) (lf 8121147479)) (node (node (lf 106113677910169) (lf 15435874339) (lf 106113677910169) (lf 106113677910169)) (lf 105015642808479) (lf 53332555817045) (lf 3293443))) (node (node (node (lf 92919001325701) (lf 3178821) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433773) (lf 116561655005256) (lf 1433773) (lf 1433773)) (lf 128106595147913) (lf 8781695141208057757862)) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (lf 12953460881) (lf 44535388905489) (lf 1076488969238724782)) (node (node (lf 33537051025429) (lf 105563585773596) (lf 33537051025429) (lf 33537051025429)) (lf 94905178124558541550665754) (lf 9076798001593970114710) (lf 13872496543863466164312)) (node (node (lf 1335331) (lf 117659019165736) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 6510338135) (lf 3277077))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 15771959336) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 6376054863)) (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944579064430754) (lf 13422649416) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 15101206735) (lf 15906709713)) (node (node (lf 51131384569869) (lf 117658213859356) (lf 51131384569869) (lf 51131384569869)) (lf 12550824091) (lf 53332287348809) (lf 2056315))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 138550545711156) (lf 125906229469349) (lf 125906229469349)) (lf 112713432342661) (lf 6510338137)) (node (node (lf 9961593105864873598982) (lf 3375445) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12684992653) (lf 136353804124246) (lf 12684992653) (lf 12684992653)) (lf 1794255) (lf 15638257833)) (node (node (lf 47832446984199) (lf 10201726992) (lf 47832446984199) (lf 47832446984199)) (lf 11363716799950764670996) (lf 6107619411) (lf 1007667)) (node (node (lf 86441664369572614550798358) (lf 117658348077086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 136903762043033) (lf 16980590828))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687899719) (lf 15504023779)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 876643)) (node (node (lf 88520954929289) (lf 138548129792016) (lf 88520954929289) (lf 88520954929289)) (lf 12282405017) (lf 102762974726248130400632852) (lf 8121131109)) (node (node (lf 35736342749201) (lf 1597603) (lf 35736342749201) (lf 35736342749201)) (lf 4362592287) (lf 6376104027) (lf 991297))) (node (node (node (lf 22541129293831) (lf 3178813) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879653543) (lf 15033172035) (lf 11879653543) (lf 11879653543)) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 16040730831) (lf 139104127590573)) (node (node (lf 87421711769747) (lf 15436284006) (lf 87421711769747) (lf 87421711769747)) (lf 16711688345) (lf 103367511432038939215052822) (lf 7986798679)) (node (node (lf 88521223381137) (lf 16643981347) (lf 88521223381137) (lf 88521223381137)) (lf 4362575921) (lf 53332555767885) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 123710025195679)) (node (node (lf 42333143965709) (lf 3375433) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315267629) (lf 117661971955796) (lf 7315267629) (lf 7315267629)) (lf 647245) (lf 66527500754985)) (node (node (lf 117108525670533) (lf 3506553) (lf 117108525670533) (lf 117108525670533)) (lf 12282405043) (lf 14027432137) (lf 130857723297968)) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064504349) (lf 66526963769429) (lf 1007707))) (node (node (node (lf 2483200005) (lf 3424553) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 109963377180726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 123710025179345)) (node (node (lf 113810124972175) (lf 3490133) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288719399) (lf 15033262176) (lf 3288719399) (lf 3288719399)) (lf 1053962173398220994) (lf 15638241481)) (node (node (lf 87421443301511) (lf 10939924496) (lf 87421443301511) (lf 87421443301511)) (lf 846776247694688404) (lf 14698586323) (lf 111830139851395718072385586)) (node (node (lf 105014166282395) (lf 136350046027806) (lf 105014166282395) (lf 105014166282395)) (lf 139101174472877) (lf 136903762026697) (lf 16980476092))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 125357211287616) (lf 100617059360903) (lf 100617059360903)) (lf 98531217785703672605851654) (lf 57731139018789)) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (node (lf 12819226767) (lf 16913358972) (lf 12819226767) (lf 12819226767)) (lf 15906480269) (lf 1925347)) (node (node (lf 10805780629) (lf 1335448) (lf 10805780629) (lf 10805780629)) (lf 16711688375) (lf 118761551708356) (lf 8389566517)) (node (node (lf 53328528777233) (lf 14228414548) (lf 53328528777233) (lf 53328528777233)) (lf 4228243487) (lf 104576584825608357357961242) (lf 8120967233))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749925) (lf 15435874371) (lf 15637749925) (lf 15637749925)) (lf 99135754527527676485877828) (lf 108203214782563847118798886)) (node (node (lf 29139004465157) (lf 3244397) (lf 29139004465157) (lf 29139004465157)) (lf 11879702673) (lf 16040845519) (lf 7449927759)) (node (node (lf 120409073868947) (lf 16912679036) (lf 120409073868947) (lf 120409073868947)) (lf 1116992775226982552) (lf 135804653068487) (lf 16712130775)) (node (node (lf 123705863938193) (lf 98967321215016) (lf 123705863938193) (lf 123705863938193)) (lf 12953575601) (lf 68725718556749) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 122610245099679)) (node (node (lf 774704907479523460) (lf 3539273) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7315365933) (lf 14227955796) (lf 7315365933) (lf 7315365933)) (lf 876623) (lf 57731139051561)) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1482805) (lf 15101206729) (lf 129757943038128)) (node (node (lf 103914654638229) (lf 92369580261406) (lf 103914654638229) (lf 103914654638229)) (lf 35738221912093) (lf 119311441764553) (lf 16980598971))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172896167502018) (lf 1013431976446263456)) (node (node (lf 927837190414786694) (lf 3424599) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3154436111) (lf 126459138850916) (lf 3154436111) (lf 3154436111)) (lf 7315529805) (lf 128108474212521)) (node (node (lf 118209782145171) (lf 105562780467216) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 8191075032088930599054) (lf 12080021539) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905906333) (lf 123709622395033) (lf 778303))) (node (node (node (lf 13355786375) (lf 3522869) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 136352327729216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 113812943986823) (lf 107598678076771388835266596)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 6376005711) (lf 13429788191944845393964)) (node (node (lf 14563877001) (lf 12886147136) (lf 14563877001) (lf 14563877001)) (lf 12953493673) (lf 118761551593620) (lf 2023543)) (node (node (lf 106113677910173) (lf 15033720928) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 14698569883) (lf 3227907))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 110510650499207) (lf 110510650499207)) (node (lf 483375) (lf 16644595832) (lf 483375) (lf 483375)) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 10182836931262867980292) (lf 3285391) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686289) (lf 1712209) (lf 16040911023)) (node (node (lf 981886983818403986) (lf 92369446043676) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254890043) (lf 9076798002144061571222) (lf 16577650871)) (node (node (lf 123708011454617) (lf 13087604776) (lf 123708011454617) (lf 123708011454617)) (lf 106115557105825) (lf 1826911) (lf 3391763)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926090784102505085681668) (lf 1008928926708908190)) (node (node (lf 1171471) (lf 3260747) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 123159664394326) (lf 15906250925) (lf 15906250925)) (lf 1679555) (lf 128108608659657)) (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (lf 11363716799950764785700) (lf 1728595) (lf 974931)) (node (node (lf 846764701413228684) (lf 10603749406) (lf 846764701413228684) (lf 846764701413228684)) (lf 95509714830349899919687708) (lf 136904298930391) (lf 68727732019293))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (node (lf 56627600613383) (lf 136351656640566) (lf 56627600613383) (lf 56627600613383)) (lf 8412670172895966150788) (lf 123709555343520)) (node (node (lf 82209907429036952849072140) (lf 3359067) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7449468943) (lf 138553766936676) (lf 7449468943) (lf 7449468943)) (lf 7315628109) (lf 136904835670185)) (node (node (lf 118209782145159) (lf 125353990062096) (lf 118209782145159) (lf 118209782145159)) (lf 11437512784544503480342) (lf 64327403610133) (lf 1859795)) (node (node (lf 1318945) (lf 12885426211) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 8265118743802991411352) (lf 1024121))) (node (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 10920940892388331929636) (lf 14227767363) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127008023109831) (lf 1062977070778040484)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 5302181903) (lf 16980484301)) (node (node (lf 32437673631771) (lf 14228324436) (lf 32437673631771) (lf 32437673631771)) (lf 16711590057) (lf 103367511432038939215151174) (lf 8121147447)) (node (node (lf 123705863954585) (lf 15436374118) (lf 123705863954585) (lf 123705863954585)) (lf 864796144299262110) (lf 53332555816989) (lf 3326211))) (node (node (node (lf 110511187370117) (lf 3227973) (lf 110511187370117) (lf 110511187370117)) (node (lf 1532077) (lf 117661166649416) (lf 1532077) (lf 1532077)) (lf 119311039013061) (lf 9076843046387410583718)) (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 53331750363153) (lf 16040960233)) (node (node (lf 51129237069845) (lf 10469531676) (lf 51129237069845) (lf 51129237069845)) (lf 12819341499) (lf 1777753) (lf 16712130793)) (node (node (lf 303139) (lf 123156577386536) (lf 303139) (lf 303139)) (lf 565315) (lf 53332690001951) (lf 3211543))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 136350717116456) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 52232641437727)) (node (node (lf 7379454313395251101828) (lf 3227975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 15772221512) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 123709085573265) (lf 15906709681)) (node (node (lf 85835946946058649289785356) (lf 123155772080156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 16845856923) (lf 66526963769431) (lf 1024123))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130181) (lf 105565330604086) (lf 125905424130181) (lf 125905424130181)) (lf 125908377215173) (lf 6510338129)) (node (node (lf 87420906365063) (lf 3391829) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 1925327) (lf 136904835915977)) (node (node (lf 10256632915856606773254) (lf 85771570872336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12148170901) (lf 5839151123) (lf 811091)) (node (node (lf 86441664369572614550765582) (lf 123155906297886) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021021) (lf 123709622493385) (lf 139105000063164))) (node (node (node (lf 1543577607) (lf 3277107) (lf 1543577607) (lf 1543577607)) (node (lf 100617059377319) (lf 116561118134336) (lf 100617059377319) (lf 100617059377319)) (lf 47833655336967) (lf 8634112179769926238370)) (node (node (lf 7674638256168252833928) (lf 3490145) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 16643981419) (lf 12819226791) (lf 12819226791)) (lf 14027432077) (lf 1007723)) (node (node (lf 10805780631) (lf 10470227996) (lf 10805780631) (lf 10805780631)) (lf 16711606453) (lf 102762974708232082422267924) (lf 8121131093)) (node (node (lf 53328528793617) (lf 13422362659) (lf 53328528793617) (lf 53328528793617)) (lf 4228341815) (lf 8255152219) (lf 794689))) (node (node (node (lf 40134925950983) (lf 3244349) (lf 40134925950983) (lf 40134925950983)) (node (lf 15637749927) (lf 15033983072) (lf 15637749927) (lf 15637749927)) (lf 8486466157489704943750) (lf 61029808365639)) (node (node (lf 29139004465171) (lf 3539303) (lf 29139004465171) (lf 29139004465171)) (lf 11879702697) (lf 14966972615) (lf 139104127393965)) (node (node (lf 102815008792731) (lf 1245291) (lf 102815008792731) (lf 102815008792731)) (lf 16711491737) (lf 103367511432038389123694614) (lf 7986798647)) (node (node (lf 106113677893785) (lf 16644333688) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779502624) (lf 68725987057749) (lf 3522821)))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 123710025162959)) (node (node (lf 86321394720901) (lf 3408201) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094009381) (lf 123159530176596) (lf 4094009381) (lf 4094009381)) (lf 630851) (lf 57731273269289)) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 15101206733) (lf 1071986469257216176)) (node (node (lf 88521223397525) (lf 138548935098396) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977645) (lf 66526426865737) (lf 1007675))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 116560447045686) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 117111747289221) (lf 123710025179297)) (node (node (lf 96217938911367) (lf 3539285) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228259887) (lf 15772418144) (lf 4228259887) (lf 4228259887)) (lf 1679437) (lf 15638241449)) (node (node (lf 118208171548823) (lf 92368640737296) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 14295916691) (lf 2056439)) (node (node (lf 122606352326811) (lf 138549069316126) (lf 122606352326811) (lf 122606352326811)) (lf 139101174472861) (lf 119311307448473) (lf 1007711))) (node (node (node (lf 4764917767) (lf 3424565) (lf 4764917767) (lf 4764917767)) (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (lf 98531217821735768159698950) (lf 107598678076773038304280644)) (node (node (lf 1812127763) (lf 3309923) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 1062963875027648652) (lf 2056427)) (node (node (lf 10268876937) (lf 11275534376) (lf 10268876937) (lf 10268876937)) (lf 12282306713) (lf 118761551708308) (lf 7852564565)) (node (node (lf 10625756967207516225564) (lf 14362001443) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115691405495) (lf 14967070931) (lf 3162371))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879653513) (lf 15436636262) (lf 11879653513) (lf 11879653513)) (lf 99135754527523827993837576) (lf 108203214755541699262988326)) (node (node (lf 46731190509573) (lf 3342701) (lf 46731190509573) (lf 46731190509573)) (lf 11879686313) (lf 14966972559) (lf 7449927727)) (node (node (lf 837756402579759250) (lf 86871887822876) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998272785121432) (lf 135804653068439) (lf 16712130743)) (node (node (lf 123708011454621) (lf 100066832859176) (lf 123708011454621) (lf 123708011454621)) (lf 12953575585) (lf 51132995575837) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 117659824472116) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 122609976598687)) (node (node (lf 918828891648401540) (lf 3162443) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238059478307602444) (lf 15772319828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 876635) (lf 66527500509225)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 123709085524113) (lf 958563)) (node (node (lf 6936696433977169445004) (lf 98966650126366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33538661785629) (lf 136903762043093) (lf 1135045110511911098))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 7822338331541218279556) (lf 123709958062240)) (node (node (lf 927837191354310790) (lf 3473751) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7449468967) (lf 15301697636) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 16712016073)) (node (node (lf 100615985488007) (lf 9664225296) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503578662) (lf 1744981) (lf 2056419)) (node (node (lf 8191210140627843104918) (lf 12080930868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 136904298930329) (lf 8255168575))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 107598678076773038304034852)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 7449747535) (lf 16980484325)) (node (node (lf 7969714099905612644488) (lf 1245251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953493657) (lf 1761367) (lf 991351)) (node (node (lf 123705863954589) (lf 15301640227) (lf 123705863954589) (lf 123705863954589)) (lf 106115691307167) (lf 16846119067) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 3522881) (lf 110511187370119) (lf 110511187370119)) (node (lf 876603) (lf 16912449603) (lf 876603) (lf 876603)) (lf 128106595147973) (lf 9076870068535266394310)) (node (node (lf 10182981046450943836164) (lf 3342703) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12953460905) (lf 53331750412361) (lf 16040714415)) (node (node (lf 981886983952621714) (lf 98966515908636) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341811) (lf 9076770979996205891734) (lf 1117028512710705334)) (node (node (lf 123708011454609) (lf 109962437656616) (lf 123708011454609) (lf 123708011454609)) (lf 12953460897) (lf 53332690034775) (lf 3490067)))) (node (node (node (node (lf 1597587) (lf 3326245) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 12080472116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681079912863791333380) (lf 1008928926440472734)) (node (node (lf 17043571204103) (lf 3293515) (lf 17043571204103) (lf 17043571204103)) (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 1794253) (lf 128108608659625)) (node (node (lf 30238650327047) (lf 3441023) (lf 30238650327047) (lf 30238650327047)) (lf 11363716799950764785684) (lf 5839167571) (lf 974899)) (node (node (lf 846763051944411276) (lf 13087522846) (lf 846763051944411276) (lf 846763051944411276)) (lf 95509714830349899919622172) (lf 123709622509721) (lf 8389500989))) (node (node (node (lf 11074183301) (lf 3457325) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 1859683)) (node (node (lf 97317584773257) (lf 3178845) (lf 97317584773257) (lf 97317584773257)) (node (lf 91277957943850287122137102) (lf 15435915366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6241755149) (lf 9150634525732254580904)) (node (node (lf 6715326495144419672198) (lf 126453501706256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93696104730988573316399126) (lf 51132995510293) (lf 1859763)) (node (node (lf 18144022470673) (lf 12886237248) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211743) (lf 9150593986187843240088) (lf 1024097))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 10920940888539839889416) (lf 14228676692) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 118211393151111) (lf 1044961022799544484)) (node (node (lf 12013756563) (lf 3408231) (lf 12013756563) (lf 12013756563)) (lf 26941055115281) (lf 7449731087) (lf 16980484269)) (node (node (lf 50029859676187) (lf 14362542166) (lf 50029859676187) (lf 50029859676187)) (lf 16711590041) (lf 103366625961301253300994070) (lf 974951)) (node (node (lf 106113677910161) (lf 1925155) (lf 106113677910161) (lf 106113677910161)) (lf 1581121) (lf 68725718605909) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3260741) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433763) (lf 123158724870216) (lf 1433763) (lf 1433763)) (lf 114912455598217) (lf 9076870068535266164902)) (node (node (lf 117108525670547) (lf 3506547) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 12396644407632502292496) (lf 16040960209)) (node (node (lf 51131384569883) (lf 13087506460) (lf 51131384569883) (lf 51131384569883)) (lf 12685107355) (lf 53332287348821) (lf 16712130777)) (node (node (lf 319523) (lf 125355600674856) (lf 319523) (lf 319523)) (lf 581699) (lf 6510338079) (lf 3244315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b4622285850ab9 0x2352569c51f0ac1 0x1c742af48d5922a 0x246c458455f8aca) (w 0xcea38ec88d0acb 0x238c42e866f0e52 0x22dc45c87e30fca 0x1114347823b0abe)) (q (w 0x246c42b47e38ed2 0xf2411a833695ab 0x205c41b821f04f2 0x1f3c3ea87d10fae) (w 0x2d256bc763001a 0x1cfc33c4ad985a2 0x10421c4adb8e6a 0x1e942a6854f0dae))) (q (q (w 0x5ba56ec52d0f26 0x5da0c7c18f01ae 0x2b7e0cc81a106fe 0x2b86309860d0959) (w 0x2b8e38f872b0ac1 0x2b963d287390a9d 0x48c573c3010671 0x147c2c0854495d3)) (q (w 0x246648d891895d7 0x2bb6094812d0041 0x1604577c1230ac5 0x15e2578c51f0ed2) (w 0x11442b9c5730e66 0x10a42a845798c1e 0x1c843dd4af38222 0x29541b389f095eb)))) (q (q (q (w 0x289436b8a1a95ef 0x2a6c36b8a9095f3 0x2bf639787a495f7 0x2acc52b81e3135d) (w 0xd6c1ab89f095ff 0xf441eb82849603 0x16c42dc8a7a87a3 0x2a242d78a989607)) (q (w 0x16b44ae4b039606 0x2c16581896b12b6 0x2c1e2dc85b714fd 0x2c1c55885b51511) (w 0x256c2d989609613 0x153a585cb0912d6 0xd9c4f64b0d8216 0x246c4524b0f9446))) (q (q (w 0x2bd43354b119162 0x2c4e48a887095eb 0x281a58ac36515ed 0x2bde57b8b1506c2) (w 0x2c5e0fa81db134d 0x1cb258ccb110a8d 0x281a47dc7eb11f6 0x213a58dc35b06be)) (q (w 0x168c54e484f9212 0x16d453e4b1d94fe 0x22da58ecb1d0b3e 0x212a58fc8e311f2) (w 0x2c8e19b8b2195aa 0x1eea592c7270ca5 0x1f8647087e1123e 0x25aa593c915114d))))) (q (q (q (q (w 0x2ca64ad89630d62 0x196a595c6d70cb5 0xd3c5134b2d8d6a 0xd844f74b2f93e2) (w 0x2552597cb2f0696 0x2cbc4a9894f0692 0x231e46488c69663 0xf9c589cb131099)) (q (w 0x58a59ac31b1667 0x15da0b1c5cb06f2 0xd8c4b5437988ae 0x172e57b894f12aa) (w 0x152440289091151 0x18442ba418d831a 0x253c1aa8954900b 0x10842a648a99602))) (q (q (w 0x29142da8a4a966f 0x2cee58d8b0e9673 0x21ba59ec4590ae5 0x1a145544b3f9236) (w 0x2d0e0f3896e9683 0x21ba093c7fd024d 0x213c19247fd95aa 0x2cd41f3871b10e6)) (q (w 0x26341b38974966b 0x266c1b08994968b 0xae415a8336968f 0xae60e981b4856b) (w 0x18f25a4c857066d 0xc041904b4b8a2a 0xc9438d831a969b 0xc9636b87ac8637)))) (q (q (q (w 0x2c04506836113d9 0x20ec462889e9603 0x2b3a5a7c2790932 0x11640104b518f7e) (w 0x2d561d487a896a7 0x150e2a187190a95 0x20f22a5c3890f51 0x2d3241ec2790fbe)) (q (w 0x24544834b239646 0x14ac2a74b57909a 0xc043ae8b2296b3 0x2d6e39486529647) (w 0xa125aec3b30f51 0x74c4ca4b5f8f2a 0x121c261848896c3 0x2d9648a884c96c7))) (q (q (w 0x29d64f38a750041 0x2d9e1a783671479 0x214a5b4c6dd0f59 0xc845b5c8ad1192) (w 0xc045b7c54716db 0x16e45524b718ea6 0x169453e4b738b46 0x22aa5b9cb731512)) (q (w 0x151c5bac8d711f2 0x1f1c2e54b778ca6 0xc8c395854896f3 0x2df646488ac96f7) (w 0x28325bfc75316dd 0x2d4a5c0ca1903ea 0x79c5254b53880e 0x74c4d34b8383d2)))))) (q (q (q (q (q (w 0x1b443d64b8583d2 0x2e263058b3c970f 0x23725c5c6110ae5 0x2e3e4698b8d9236) (w 0x19ba5c8c6d70e15 0x1e4c2ec4b93971e 0x2e5e3958546972b 0x292a41dc83b04f1)) (q (w 0x13a437d4b998f8a 0x1b7c17787149737 0x2e7e3e28954973b 0x1e0c5d0c72f0f51) (w 0x264c4cf80209747 0x4bc098812b133f 0x298c57689a4974b 0x245a576cba513a2))) (q (q (w 0x1dac3c1484f909e 0x15f45d2c673122f 0x2c4e589831e974f 0x28525d4c08102ad) (w 0x254a5d5c95d06be 0x282a5d6c951068e 0x2eb65d6835306be 0x2ebe4ad858b12b9)) (q (w 0x20aa5d8c3c1066d 0x21ca426c84d122a 0x1862416c82d1212 0x6cc27388738ba6) (w 0x1fa445d4bb38372 0x197a5dac85f0ace 0x17ec2ae4bb7884e 0x2eee395831e9773)))) (q (q (q (w 0x1dac5dec5ad0f05 0xb043894bbf8ce6 0x95c1a68bc184a6 0x1de43e385cb12aa) (w 0x1b44924bc3840e 0x2f1e48187d4978b 0xa125e4c00d106e 0x226a5e5c3a50762)) (q (w 0x2f1e24c800d178e 0x101c23184e11785 0x19d45df8ba50b2e 0xc725d2c67300be) (w 0x240c44d4bbf8602 0x2f363b08bb89787 0x2f3e4538915111d 0xcda5e8c1690bb1))) (q (q (w 0x2f563b18bd38602 0x2f5e1d383b50509 0x1f725ecc2150ca5 0x1c9c32747dd8fbe) (w 0x2f6e46488b88fbf 0x85412e4bdd90ba 0x2f561e08bd497bf 0x15125f0c24f17ad)) (q (w 0x2f8e3a985e901e2 0x1e5425686e70509 0x2f5c3d687a90f26 0xf2c0ea894897cb) (w 0xc041d7833707f2 0x924127895306d2 0x81c5f282c70582 0x2f9618a89690466))))) (q (q (q (q (w 0x2f945f3c7bf12d9 0x101c3c185bd08a6 0x155c33986230ed6 0x251c45c87e510ba) (w 0x22c43f588a517c6 0x10fc2fd87610aba 0x2e9c5d2895d0a3e 0x2e9e3e389548fcb)) (q (w 0x1f945f2c95106b2 0x1c34262851a8fcb 0x188c0dc81df0e26 0x85434a865683bf) (w 0x1b4436b89630826 0x1fac46987530e1a 0x25241e5833710ae 0xb1c1608be703be))) (q (q (w 0x172c1b182530592 0x1d8c18087c712aa 0x8cc1038779065e 0x256c22e867500be) (w 0x1e0c2b4856b08ae 0x19cc3b587e512be 0x77e5d2895d17ca 0x77c4a9834d174d)) (q (w 0x85434a865283bf 0x29342098a448a37 0x147c3b4855c8ad3 0x1f962cb87828ad7) (w 0x2ba25d2cbdd0abd 0x9941294ae98ed2 0x2f7419d4be98582 0x224e464889297d7)))) (q (q (q (w 0x325f6c4130a81 0x2d223eac7d70faa 0x2c445dc47d78fd6 0x1fae28f87610a8a) (w 0x2d2616382c107f1 0x1ba25dcc4f50e15 0x1ba63868713098a 0x26962fd85ff1349)) (q (w 0x2fbe50984131435 0x2fc651a84131459 0x217a418c7e91061 0x924142485f8fd2) (w 0x1fa63f4885497e7 0x9e242acbc904f1 0x1ca419b4837906e 0x226e44d84989793))) (q (q (w 0x8ba5fac8d5111d 0x2912117c329053e 0x23544154bf78f8e 0x2ec63b18bb097f3) (w 0x22425fdc7c71419 0x37c189489191f2 0x2ffe5e7854697fb 0x1972600c08f0341)) (q (w 0x10342a34c038dca 0x301e3e389f0980b 0x1f3e3e887cf0019 0x212a3e8c34d14ad) (w 0x23e44174c098aca 0x302e28f8bcc905f 0x295a606cbeb0ac5 0xefc19e4c0f8f8e))))))) (q (q (q (q (q (q (w 0x81c5f44c118ed2 0xcf438f833497d3 0xcf62d68462866b 0x291a38fcb3f1161) (w 0x3942a74b3f8f8e 0x3056219865e9827 0x155260bc7bf1535 0x3942a94c198866)) (q (w 0x30760b280e29837 0x92e513824b13e1 0x101c3c187e50679 0x1d4c2f487ea867b) (w 0x232446c86568fd7 0x1fae07887ea983f 0x20a2610c35303bd 0x16943c14c239236))) (q (q (w 0x77c339876b184b 0x81c12b8bc0984f 0x17c203846309c2 0x19cc3bc87c7162a) (w 0x309c61081df0cea 0x2f062dc87828ceb 0x77c339876b0cea 0x19ce3b48c0c83bf)) (q (w 0x19d63a980f11625 0x1d0a589c52b0ae9 0x2d2606c387070a 0xe6c4bd42c98592) (w 0xcfc5ee85629843 0x16c43c14c278ed2 0x30ae590831e9853 0x234a616c52b0aa1)))) (q (q (q (w 0x193c42b8c2f9236 0x30c6394865090af 0x48c6134c338642 0x13143864c358796) (w 0x114c2de4c378e26 0x1c9c3354c3988ba 0x2ac0624c3b8ac6 0x30fe2f88544987b)) (q (w 0x31060ae815f169d 0xf72621c909123d 0x19f213ec27b04fa 0xf763b5869b0c8a) (w 0x15c25e7cbcf08e5 0x182c2b84c458c1e 0x14cc2bb4c478a62 0x15da624c775026a))) (q (q (w 0x1512317c57b0c5e 0xa12625cad31622 0x151a1d0c3a10756 0x29342b48c4d8e9e) (w 0x314648a88de989f 0x11ba629c7270cdd 0x1c9c2b34c558e3a 0xcfc395856698af)) (q (w 0xcfa62cc85b116e 0x247c42d87bb0e4a 0x2384471890911f2 0x2324472866e867f) (w 0x2dea45cc8b90e52 0x247e078839b0be2 0x1d942b188b9184d 0x48c3048c589173))))) (q (q (q (q (w 0x142c31e4b7b8796 0xcfe19f866c984f 0x193a2e6c15f0b99 0x1b443d34b7596ea) (w 0x22f448d880298b3 0x14940af85cd0312 0x173662188e08313 0x28445108ae1132d)) (q (w 0x22f647c88e29007 0x151a453cc51114d 0x11a428f8bef0b02 0x1414307863a91c3) (w 0x2b86305863691c7 0x29ea46ecc2311b9 0x28442a4c238d6e 0x69c0ae815b013e))) (q (q (w 0x22b204fc1bf034a 0x214448f40a1983e 0x23e446b41bf9156 0x8cc21f867c915b) (w 0x247e629856291af 0x241260fc7bd12d9 0x10342414c438aca 0x2c4e2c98b1298a3)) (q (w 0x316e34b868d1505 0x2b3262ec6d70f4d 0x317e36786c90f4e 0x22c2630c7bd1535) (w 0x104c2b18653185e 0x2a2a617c641088a 0x1ef451f4c638f7a 0x319e05781b898cb)))) (q (q (q (w 0x32634c4c50c79 0x8ec56147dd8fba 0x31b6305857298d7 0x2b32637c06d08e5) (w 0x1f0452a4c718f7a 0x15040be81a498e7 0x2424452880b0a8e 0x158445888b51236)) (q (w 0x1d3c28f85810826 0x202e3de8a5682fb 0x11ba458c6410cd9 0x21e443b48b597fe) (w 0x2426320866e90ef 0x7040be4bff888a 0x31de171894298eb 0x1eb25ffc76517fd))) (q (q (w 0x11142374c798546 0x1454351848898f7 0x251c63a896298fb 0x31fe3e0896c98eb) (w 0x27aa640c58115a5 0x1ef45124c838f7a 0x321e2fa8636990b 0x32261d683a30509)) (q (w 0x30fe3a980f1187d 0x312a645c6450ced 0x11142ae4c4b8a3e 0x203e43c880e991b) (w 0x31f2050c0a10a81 0x2f0c43e445b88b6 0x19825e1c41f0932 0x28da63ec7a50e6e)))))) (q (q (q (q (q (w 0x8c2647c9ab0246 0x2b62648c03b0542 0x16416444f189e2 0xb261028c9080b3) (w 0x1e5a189c2090625 0x1b2c37d47978d9e 0x119e20384668df7 0x191a232c40708c9)) (q (w 0x101c23146478816 0x10d6202843488c7 0x10f229ac4090a69 0x101421b443d880a) (w 0x10e62028438886f 0x15e221dc4050875 0x81c12945798b36 0x956103825484a7))) (q (q (w 0x8b2118c2050461 0x1b2c5cd422d840a 0x8be102822e95b3 0x2ff23f2c76d0fc9) (w 0x1b0436a4385870a 0x9160ff82448dab 0xc2a121c1ff0485 0xff420f430b8402)) (q (w 0x113e1ff844e883f 0x872226c3ff0899 0xff420e421d83fa 0x1bc636186f0883b) (w 0x87a321c6c50c85 0x7f4110421f83fa 0x2d363a48b4c8443 0x2ffa5cdc57f1815)))) (q (q (q (w 0x1d945684bfd8d0e 0x2c563bc8b1495a3 0x146a591c7491645 0x48c608451b8ea2) (w 0x6fe3a581be97ff 0x2b725bdc76316f5 0x1d7c57a4add8952 0x626301818895eb)) (q (w 0x30ba19fc767067d 0x7f456b4c0b8eca 0x1f6e3ed800c95af 0x323e9c7d30019) (w 0x1f9c019400d8fb2 0x1f663fa80d28067 0x9e2069c7f701a5 0x20d413c47e79066))) (q (q (w 0x9e641c82788feb 0xa5a3fbc83f052d 0x210c15f42979082 0x20ce423830a857f) (w 0xdea185c8490615 0x218c1bd483590c2 0x20e644b849886f7 0x126241fc8990931)) (q (w 0x227c24c4841913a 0x126645084989087 0x190a423c8cd0c85 0x233c321484991a2) (w 0x190e465864290c3 0x1cb2431c8fd0e59 0x23fc39648979202 0x202648d88088e5b))))) (q (q (q (q (w 0x1f6241ac91b1069 0x24541bd47d9922a 0x218e48a886286f7 0xafa3fbc8f90fed) (w 0x232440642bf91f2 0x34e46480d2901b 0x1fca403c879100d 0x21e401947f390f2)) (q (w 0xa5e43c82968067 0x20e23f3c9110fcd 0x244432148399222 0x206648988188c87) (w 0x1f4a43cc91311d5 0x244c3fa47d39226 0x20fe489883e8feb 0x208a40dc9031035))) (q (q (w 0x240c43e48239206 0x221e481888690fb 0x21fa423c903108d 0x23d4006487f91ea) (w 0x9e647a8278801b 0x2202420c8f51081 0x23144444881918a 0x1f6e46287da9113)) (q (w 0x207a421c8c51085 0x21b4413481f90da 0x21ae436886a904f 0x82251c4a30041) (w 0x101401044098812 0x21b64e08020880b 0x821fdc3fb0041 0x102c0104407880e)))) (q (q (q (w 0x127624e80208817 0x82254c4a90041 0x29ac010489993ea 0x227e52d8020913b) (w 0x82450ca5f0041 0x29e401048c59486 0x232e53180209193 0x82466ca2b0041)) (q (w 0x256401048cf94de 0x23ae533802091a3 0x8247aca110041 0x25fc01048f99272) (w 0x7e00f84ac8043 0x12b247ec9c50959 0x6c2564015802a 0x12b64f188fc8037))) (q (q (w 0xe12323c20b0c8d 0x7ec43643858412 0xfee4e183fa90db 0x2122205c20b0815) (w 0x80c43048498406 0x190e101864290c3 0x2262423c203108d 0x276444e48999366)) (q (w 0x227e4e4889e913b 0x2312450c9cd1141 0x27ac46448c5937e 0x232e4e888ca9193) (w 0x233a466c9bb1199 0x253446848cf93ba 0x23ae4ea88ea91a3 0x23e247ac9b711e9)))))))) (q (q (q (q (q (q (q (w 0x25cc01048f9925a 0x1fae2bf87ea8043 0x302a47ec49f15b9 0x85461948ff8d0e) (w 0x2ba43fe83e69203 0x85432b47fd877e 0x8545ad831c9207 0x116e03b845a9223)) (q (w 0x155429784290811 0xe4c4c749138a9e 0x1a4c54049158722 0xc0c42a491b8d2e) (w 0xc7c109892d860a 0x109c24549398636 0x25fe28a89598d5a 0x1d445b288d51221))) (q (q (w 0x6c00f8a749223 0x122a4e0cac9002a 0x271635685150856 0x278e1df81230671) (w 0xeda4fac85f0671 0x1e9438a879505de 0x284635786d70f5a 0x1222515c3cb15d1)) (q (w 0x29ea521c5150d76 0x2a4252dc5830b12 0x2d3a52fc7470e8a 0x194c360828d0972) (w 0x111450e4a638ca2 0x160c5694a679426 0x14143194a6b8eb6 0x1d143a48a1a94df)))) (q (q (q (w 0x1ff61c887fc94f3 0x2b761808c2b15d1 0x21ec20e4b5b877e 0x148c2908bc69817) (w 0x2c9c5cb831e978f 0xa745af4c1196ca 0x215214ec7ad0f52 0xa125afc237047a)) (q (w 0x582174c2f105d2 0x1ce42bb40cf819e 0x30ae11d88b085e3 0x30be0ff81fd04b9) (w 0x1e4c30a853117a1 0x324618483389867 0x151a649c82f1215 0x1e543d44c9581ca))) (q (q (w 0x3266265809a992f 0x270264dc23b0cdd 0x231264ec6170c2a 0x327e00a801b003e) (w 0x275a650c2390675 0x328e0fe82030ca2 0x306a59ec1391679 0x203c0d24c1b881a)) (q (w 0x10041fe8540994b 0x32a647486d4994f 0xfe2655c6c11072 0x6a656c6df07a2) (w 0x1f9c422445f88be 0xf1c19b42e585ca 0x1dc422b8570908b 0x32c614686d4995f))))) (q (q (q (q (w 0x1942422c3071089 0xb2c5e54cb38d8a 0x19ba65ac2070d96 0xab419a4cb78e52) (w 0xabc19b4cb9855e 0x7fc0fe825e9977 0x32fe027866e997b 0x330615882ad1161)) (q (w 0x242a661c3a90659 0x19043bd8651115a 0x32fa662c7450eb2 0x19043274cbf809a) (w 0x12dc25e8656998f 0x32b665687ac9993 0xcb4665c73b0f51 0x19da667c3a9199b))) (q (q (w 0x18fc3284cd188ae 0x24263ac890899a7 0x32ca66ac6d10f49 0x10c2024cb38d82) (w 0x3366127834099af 0x227266dc02d04bd 0x337600a801f0036 0x337e295859506f1)) (q (w 0x2432458c7591161 0xbec6564ce19126 0x2724543893b1342 0x81466b493b9516) (w 0x2a1e5298c9e9343 0x13ca64fc20d0cad 0x2b428486f308ba 0x7c20345098c2e)))) (q (q (q (w 0xb5c16e883a995b 0x1bd4127867885af 0x5400d88ca99af 0x30a551caa3003e) (w 0x4f42bb4ce3816e 0x1502672c77508b2 0x1f1c52a4ce78a42 0x31aa675c7c319d3)) (q (w 0x1d9c6154c6b8d02 0x237646e826099db 0x8ec3298bf904bd 0x1e4c3d44bf98c82) (w 0x33c63c989c099df 0x1a2461584db0cdd 0x30ae11d87670c82 0x33ce2ca852b195d))) (q (q (w 0x19f433b82cb0509 0x1ea436f87370f2a 0x115c2444cf58f5a 0x270267cc6a319ef) (w 0x2cda67dc5030a1a 0x153a67ec52b0b2a 0x1e543d34cff8202 0x340e37a867e9a03)) (q (w 0x10e2682c01b1341 0x1f1c5134d07802a 0x342e42f88e69a13 0xf9a3ebc7d71051) (w 0xecc666482d905a 0x20a456a8bb09a1b 0x14ac2cb854e9a1f 0x344e1d98b689a23)))))) (q (q (q (q (q (w 0x1d9c11d88dd0cdd 0xa1246ec6890c82 0x15ea68ac2f305d6 0x11646564d17887e) (w 0x1d9c64d4cad88a2 0x346e212848a9a33 0x34765b1843d090d 0x19f433b82cb04a5)) (q (w 0x191e36686469a3f 0x1b3624480370901 0x1202690c7bf14ad 0x4042a84d23887a) (w 0x349e08b83349a4b 0x1e0a62cc38918b1 0x16843b68d298d6e 0x34b629984089a57))) (q (q (w 0x153a697c30f0659 0x2972698c7a90656 0x132421c4d33994e 0x23645be85409a6b) (w 0xef411f83369a6f 0x90419d43bd8ece 0x135c269866a9a73 0x34ee21f846c89af)) (q (w 0xffc1fe846d14b1 0x34fe06e81769a7b 0x184c6a0c5010c75 0x6d416680b49a87) (w 0x3516252860d036e 0x282204ec09d0189 0x1f145034d478f7a 0x352e3e089f09a93)))) (q (q (q (w 0x1e926a6c5f50ab9 0x1f045044d4f8dae 0x354e5be85489aa3 0x20126aac41308dd) (w 0x21a6abc59f025e 0x1464287801b002a 0x35663e189fc810f 0x17d43138d3b0ae1)) (q (w 0x34ee03b84088c4f 0x356e2ba84e708c9 0x35763b685330aee 0x28026afc12314d5) (w 0x107a6b0c9f70d16 0x2b426b1c7cf10f6 0x8a432e4d6598a6 0x104c0504d678db6))) (q (q (w 0x19dc0ef86788143 0x2fb63a78bec9ad3 0x196a6b5c6450cb9 0x15da6b6c69b0c8a) (w 0x1d945694d6f8a56 0x35ce27a87109ae3 0x1e926bac2911955 0x14ac2a64d778e76)) (q (w 0x35ee2098b769af3 0x35f62d384270a99 0x30ea6bfc59316b1 0x1c5261dc565171a) (w 0x5fc0d24d818a2a 0x36165ba85469b07 0x361e30785010c65 0x15126c4c5150c75))))) (q (q (q (q (w 0xcda2e4c5c50b92 0x24126c5c1ff0402 0x19143a14d8d95aa 0x224c31381a49b1f) (w 0x1a5446d88d9101e 0x11946c78a690a36 0x1db41b3857113e6 0x100c1fe87cd14e6)) (q (w 0x189e52c83bf0392 0x162c6c7c54f14b9 0x692313ca590c4e 0xce442e880d0bfe) (w 0x1d9c08b81c9077e 0xf0419c4d919452 0x267409789569b27 0x29b42ba81591b22))) (q (q (w 0x17543b6857108ae 0x28a418085d30b42 0x365631b8a649b23 0x51c0a181170c4e) (w 0x1db42ba812f133a 0x50c6c88d948287 0x5642ba8957028e 0x174c2ea85d7094a)) (q (w 0xc541c28a290eda 0x50c2d289568287 0x1534020854e8287 0x36461b289568c4f) (w 0x50e0a18d979482 0x283c6ccc35f12ad 0x18da0a1c1431b37 0x1f045204d9d83ea)))) (q (q (q (w 0x36863e38a409b3f 0x329e2f3874b194d 0x153a6d1c4f50c71 0x16cc31b4da58b52) (w 0x36a628a86329b4f 0x189c6d5c0d707f5 0x36b62ea85b10a9e 0x36be2db81dd0c6d)) (q (w 0x174c3e38a6512ae 0x255c2db86369b63 0x6940de81c914ca 0x18242b388bb101e) (w 0xffc6d8899d0246 0x1da42e981590802 0x36b44ab41c98782 0x36c62db8d9c9b5b))) (q (q (w 0xebc50787eb12f9 0x329c53b87a916aa 0x15fc5e688b3164e 0x29744ab8db114ca) (w 0x29840e48a411b5a 0x28a420083ff0286 0xc7a0a1c5d30bae 0x2f3453041c996d6)) (q (w 0x36ae0848daa9b5b 0x18da6d9c36113e5 0x15aa6dac1f50afa 0xffc2b288fb0f5e) (w 0x36ca6dbc4030802 0x22342368db98d2e 0x296431c84f51b6e 0x16ac2da8a6114ba))))))) (q (q (q (q (q (q (w 0xc043a486370b3e 0x7d43ae83fd07fe 0x29cc3e18a651b6a 0x36d651485d30286) (w 0x283a586c5ab1619 0x36d66da8db786ae 0x18ca6ddc7bd14ed 0x255a6dec5150b36)) (q (w 0x10a42aa4db59b6a 0x1f0c5324dbf821a 0x370e2138a589b83 0x29a43a286910c9d) (w 0x100c1fe86d10dae 0x371e2c78a589b8b 0x29026e4c5190c71 0x145452c4dcb8f8a))) (q (q (w 0x373e3e28a729b9b 0x50e6da8a410286 0x2bbe20083ff15dd 0x194a6dac4530ced) (w 0x329445d4dd18d26 0x540498ade994b 0x24e53883fb02e2 0x526e9c6110c6d)) (q (w 0x18442bc86350a16 0x35026eac59f025e 0x40c0494d418c1e 0x29c41fd8dd502e2) (w 0x3342049c59f1a82 0x32942b34cd18ee2 0x1824652c40107fe 0x11bc34b89f29baf)))) (q (q (q (w 0xff41ff806300f6 0x7c00a83fa80f7 0x1dea6edc5051bb3 0x3c418f4ddd9b72) (w 0x79c0ed81709bbf 0x1ec670877a9bc3 0x55c03e8a590d2e 0x11ba03dc3fb1bc2)) (q (w 0x378e1fe83ff0d2e 0x37426f2c7710aed 0x1d2420183fd042a 0x115c3228d1e9ba3) (w 0x29645368a690ee2 0x1a0c34b868d0d26 0xa8c1164de793e6 0x15446f18dc29bd3))) (q (q (w 0x1ec0ab80e100c6 0x29a44ce811703b6 0x224c6e88aef0ac6 0x241448688d50aca) (w 0x1d7420083ff120e 0xd5c50787491b56 0x36b66d68a649b87 0x10041ff85ab0b32)) (q (w 0x37ae2be89050aca 0x15746f6c5f50c71 0x1de41ff8a610b76 0x15f448285650eba) (w 0xebc3d64def8802 0x29dc4be8dc51be3 0x167c5328ca70bd2 0x1b449b81f11bde))))) (q (q (q (q (w 0x1a5c236846f09ea 0x23541fe83ff08d2 0x34cc52e890d1126 0x15f44838b271bd6) (w 0x16d42d18dac994f 0x10041ff8ca714b2 0x36cc2be89050aca 0x36b66e18db2994f)) (q (w 0x36b46e1cb5914c1 0x16246e14dad9b56 0x36ca6d6cdab1b5a 0x29642138a691ba2) (w 0x15541ab8a0f1b5a 0x329c48388d51b56 0x16342f48d329b5b 0x7d40f38a6512fa))) (q (q (w 0xf2c4ce4d3394ba 0x160c2b14db3825e 0x45c19c8db314c2 0x36ce3ae840107fe) (w 0x2674078816512f9 0x160c577854700f6 0x370e3ae83fd0802 0x326a1bcc77106f1)) (q (w 0x1ea264dc40307fe 0x1f46e34dc5875e 0x1d0c299840900f6 0x326c53686450ee2) (w 0x55c6e18a611bce 0x218c53487851b66 0xe144f983011ba2 0x270c1ab8361141e)))) (q (q (q (w 0x217c3ae84030802 0x2e342b288d5121e 0x34cc52e8ca7120a 0x2c9c51481431b5a) (w 0x5c203dcdcb120e 0x29945308a591baa 0x16342c1858f0206 0x39406b854707f6)) (q (w 0x36b452e8d3300f6 0x10045388907164e 0x372c0a18a2907fa 0x3504613801e80f7) (w 0x163c5328a590126 0x50c538857d0b1a 0x34ce1b08de68127 0x28a43ae80930ef6))) (q (q (w 0x2d62049c07b1b96 0x36ce6d58dad8b32 0x24e6d9809314b9 0x363a699cd331b95) (w 0x34cc3bd857d0b1a 0x378453280d701c2 0x1d740a1809303ea 0x24e03d8dcb1452)) (q (w 0x18f41fd8501003d 0x1554210842903ea 0x297452c8a651b56 0x15f42c185890b0e) (w 0x3732210ca710ef6 0x18f41b089f30d2e 0x143c6ed458d83ea 0x16d46dc8a589a67)))))) (q (q (q (q (q (w 0x29842108dc10b1a 0x1d740a1807b0126 0x36da03dcdcb1452 0x1ee6e5807b0e92) (w 0x1542049c6590aa5 0x1ec4ab4421884e 0x16363668d2280f7 0x22ea32cc3ad0f4d)) (q (w 0x1f1c53249f593ea 0x100c1fe8bd89a47 0x1e143b188fa97b3 0x55a6d5c4030802) (w 0xd608181a1006a 0x18f430984c50029 0x526d9c5b71b5e 0x36bc31e86130a1e))) (q (q (w 0x5d40eb89570b6e 0x36de538837f02ee 0x5dc0eb8db312ad 0x29c43d687a90f2a) (w 0xe1c3d44db39b6e 0x36dc6d98175070f 0x29cc0a18da114ca 0x29cc6c883fb00f6)) (q (w 0x141c31d4db380f6 0x36e63f488da9b6f 0x85432a8dc38642 0xe1a32ac40307fa) (w 0x15da1c3c17506fe 0x15d26e3c57509ce 0x2ea26e6c76d0b2e 0x16dc4ab41d983b2)))) (q (q (q (w 0x23ec425831e9753 0xe443a980f11bab 0x376e20184010602 0x363e5d48d8f1b36) (w 0x255c28c85b70c79 0x32940de81c5126e 0x5944ce81230c12 0x3840ac8d8f12fa)) (q (w 0x32961e080d70ec6 0x15d43078b69003d 0x29c46528a610b3a 0x329669180dd01c2) (w 0x365a402c59d1009 0x1ea43978785194a 0x35c2d8854e994b 0x1e143d24d8f81c2))) (q (q (w 0x1da46c78a5d1bb6 0xedc153835f141e 0xdfc0b2897d06be 0x17f46ca4d8f9482) (w 0x2bbc2b3857d0bea 0xc044f1885d17b6 0x48c1d98191141e 0x1da46c7899d02e6)) (q (w 0x29041bf840107fe 0x11ec3508d5c8bfb 0x35c0c881570f06 0x3843b685a50aee) (w 0x2014691447b81ba 0x374070876d02e6 0x29042fe8a6108f6 0x255c652837f06ca))))) (q (q (q (q (w 0x29cc0a18a291b66 0xd946cf414380f6 0x1d9c3478c9a88f7 0x20165388d328bfb) (w 0x1ec539847b14ed 0x1a843c1407b8286 0x375a23dc76b0287 0x1a6c48b4ca58796)) (q (w 0x1ee03d89569a67 0x2f665ec82151b85 0x1762b8805d0ae9 0xd945078bd51481) (w 0x217c4ab823b06be 0x1a0c4f98c9b11ce 0x28a43508a6d0d72 0x14ac2cb805c9937))) (q (q (w 0x1db43c14d8f8eda 0x36ce406885c9b2b 0x326c3b68c2512ad 0x326e271801a984b) (w 0x1e0a6e1cb69086d 0x376e3b68dd78b3a 0x30926f0c6d70cb9 0xc72612ca290ec6)) (q (w 0x75c31b4de78a96 0x37be5d48a649bd7 0x188c2de83651b41 0xc945344df39bde) (w 0x37cc2d889569beb 0x37cc2dc89569be7 0x19726f9cc2508f6 0x37e63d38df78652)))) (q (q (q (w 0x1b5c3c1872f0e62 0x37f62fa86329bf7 0x37fe36b86dd0871 0x1ea2700cae50aaa) (w 0x1e0c089872f0326 0x2f644f986b906ce 0x283c53486870ea2 0x2f662348e0101ca)) (q (w 0xc941bf819302e9 0x5c47e8e0117b2 0xc042348def001e 0x64e5368d99141e) (w 0x174c271850f0035 0x26725ecc6370c7a 0x2bc42fa89571b5e 0x36662c083ff0ad6))) (q (q (w 0x17f44ab836713e5 0x29946cc88b7117a 0x64e536819314ba 0x29c44ab81dd17b1) (w 0x174c271862097b3 0x367a6ccc6370c7a 0x36644ab8daf83ea 0x29940c98a7717b2)) (q (w 0x32920c9ca611bde 0x1da40ac8d99037a 0x26740918def14ca 0x217c5d84bd994c2) (w 0x18f40d78632994b 0x64c52c8bd90a2a 0x30946f98a651bde 0x18da0c9ca2900f6))))))))) (q (q (q (q (q (q (q (q (w 0x36446d04bd98ba6 0x319c14241938326 0x309653889c307a2 0x319e3ca85d702e9) (w 0x16646c8c1070a9d 0xe6c18f4d998a56 0x37be281848a9b43 0x29ca6f9c7390f51)) (q (w 0x153a700c1930f86 0x1a5c3bd4e038baa 0x373e0c98dce9c0b 0x78c0dc812d12ad) (w 0x5bc1eb80af0ba6 0x1ea41bf8c8902ea 0x29c44e18dcf1482 0x5c6338e0114ca))) (q (q (w 0x353431b43d780f6 0x241465385651a9b 0x381e3ae840107fe 0x1dec4f986931be9) (w 0x29041d78e0706c2 0x1d743a385831b9e 0x7a4514819314e6 0x373e7008a6507ae)) (q (w 0x18f431b84c91935 0x153c2aa87390f4a 0x29742d581071c06 0x1ec53881e91b9e) (w 0x255c7008a6507ae 0x15ec262845e87af 0x5dc30881390c72 0x1cbc39c87950bae)))) (q (q (q (w 0xebc3d687a9002e 0x5c222fca7103de 0x1ea20b8c5d30c22 0xeb43d44c9b86fe) (w 0x78c0b58c251b9f 0x326c0b74c258272 0x319c1c38c251937 0x372c22f801702e2)) (q (w 0x64c53983d714c2 0x1ee7008a6500f6 0x5c6397873900b9 0xe1e0d28db30671) (w 0x218a1ebcc690f59 0x184459e445f8602 0x3096180831e967b 0x1a5c3bd8ce11bc5))) (q (q (w 0x29cc03d8dba98cf 0x108c241407b8326 0xbdc38a41938a16 0x33861d4832498d3) (w 0x329e52e8747194d 0x29642be875d1bb9 0x329c52e87470b6a 0x28a44ab8dcb0b56)) (q (w 0x36ce3e58a40994f 0x2f2c6c082c50e15 0x36bc53b83250dae 0x36be53889c30a2a) (w 0x29642c7806d18cd 0x24dc3ae87471b5e 0x319e4f98a2903e6 0x2bbc34b806d18a9))))) (q (q (q (q (w 0x109c5308a590b12 0x42c58685550a56 0xd6c4f98c6714ba 0x7740f9899d126e) (w 0x28a43ae83fd07fe 0x2012633c957194e 0x1e943c988058036 0x14143de8a770dae)) (q (w 0x36be538863d0a1e 0x2974530852b1619 0x15526eec58f0b12 0x36ba6fac10b084e) (w 0x18f2633cca718ce 0x13d44ab893703e6 0x29646f18d3d00da 0x36bc6ee89569b5f))) (q (q (w 0x27cc2fe88e51126 0x1ab43578a6d14b2 0x28a463386830d32 0x7d46e548e5994e) (w 0x14cc0714c678c7a 0x38e09580fb061e 0x296428a8ca718cd 0x2e2400d4ddd9bba)) (q (w 0x37744ab4b898af2 0x255c0ee899c9bbb 0x1a4c3bd4aef95de 0x38063ae877a9bc7) (w 0x255a701c52f0a9d 0x319e653851518ce 0x1b544ab81f51b65 0x123e247881f11de)))) (q (q (q (w 0x18f42478daf0439 0x193c69e829109ea 0x243446a88930ca6 0x29643488e01120e) (w 0x29a43a28ddd18ce 0x100c1fe800711ca 0x1e18a8ca71452 0x340210ec01b1bb1)) (q (w 0x29c440242918dae 0x1d746f1448f8a0a 0x876538821c900b 0x2e22472c07d1389) (w 0x1dc09884590326 0x271607281568327 0x2e263a385830ef5 0x2e52680c52f0841))) (q (q (w 0x18c0ab4d3d8c16 0x31745344daf822e 0x2bbc31e4db38d22 0x29b40428cf914c2) (w 0x29a46e8868513e6 0x29643ae8c5d0a2a 0x29dc6d9c9571b66 0x1e143bd83890f36)) (q (w 0x23ec4568907063e 0x22ac59387e90aca 0x3942a388af114a 0x1d7420183fd0802) (w 0x297450787490602 0x22ac4568db28f37 0x1d241fe84010a8e 0x7a40cd4db394ba)))))) (q (q (q (q (q (w 0x3746078895712fa 0x241c3bd8dab1b65 0x151c4528b270aca 0x1ec1fe84011ba2) (w 0x283c3a483010eba 0x329c003879b14ba 0x7242a3479b9452 0x37461fe84011b67)) (q (w 0x3c44be83af1b95 0xc043cd83891ba2 0x1c50787491452 0x8723cdcdbb14ba) (w 0xc7a6e8c60b0c1e 0x39431e8aef1812 0x153c28a8a610712 0x23f43c98d3d0f52))) (q (q (w 0x1ec29687bd14ee 0x28a41808ca70eba 0x1e6c0038a0f0e92 0x1c4c35d89f295df) (w 0x87417586f70caa 0x32245348439091e 0x1ea436886d70992 0x195653889c30f4a)) (q (w 0x87431984ed0e25 0x1a0c3d684c9091e 0x241418f877b0712 0x1e546d58d151096) (w 0x189c2a680e50caa 0x1d7453889c30a9e 0x30d232ac7490602 0xfac4ce82d30466)))) (q (q (q (w 0x18f4319861309de 0x123c10e82eb0dee 0x1ea453086dd1912 0x195439c852b0f4a) (w 0x1ef43e28a771482 0x100453889c307fe 0x283c6538aef0602 0xfae3cd8a29000e)) (q (w 0xfea32ac05d080d 0x15cc098812b0c4e 0x16244ab8a610a56 0x138c28084e114b2) (w 0x2ed451543fb8c66 0x2674530879b8246 0xfec2fa86130c1e 0x283c3ae840107fe))) (q (q (w 0x10041ff879a87f7 0x309c10e49c38eba 0x1c1fd81dd0c1a 0x162452c8a29194e) (w 0x2672534c3eb12ae 0x1c5078a691386 0x18f24e1c5f51452 0x1f1452081f50986)) (q (w 0x182c10e854d12ae 0xfec4e18a610a56 0x28a4653800707d6 0x153439c87a49387) (w 0x29c626184c514d3 0x29c410e852d1729 0xfec4e186331b76 0x329c00383eb00f6))))) (q (q (q (q (w 0x115c33f40079452 0x319c52c43fb8ee2 0xfac0038a5d0b1e 0x297433a83e6800f) (w 0x5344f98d1105c6 0xefc1c8862106ce 0x29044ce893712fa 0x7d40ee81f303d2)) (q (w 0x283c180863d037a 0x127c24d863306be 0x19d635c878287d7 0x1c53983eb12ad) (w 0x17f453643eb9452 0x17f635b86a114b2 0x267249bc3011b25 0xffc306879b8f36))) (q (q (w 0x1e6a4bec5f50802 0xffc4be821d0c26 0x374453085f50802 0x29b431987671b36) (w 0x1c53983eb08f6 0x36c46cf43eb9452 0x1e6e4ab800714e6 0x123c3c987050f49)) (q (w 0x1e6c53b83eb0f06 0x123a3cdc00714e6 0x1cbc399807b0bb2 0x1e0a03dc3eb0f36) (w 0x8ec536876b0bfa 0x22dc42f88bd066a 0x48c1e585671176 0x8743b4860d133a)))) (q (q (q (w 0x17d46e884e314c2 0x28a420083ff00f6 0x123e1f5800714e6 0x1da41ae897d141d) (w 0x1c33a8a728bfb 0x87233ac48f13e6 0x298403d84e30bfa 0x123c4f986750eda)) (q (w 0xfac0038a731452 0x29cc5d483eb0a1e 0xe4c18e4007800e 0x876299837880f7) (w 0xfae6cb80071a45 0x31a247c1071a21 0xecc19240918122 0x29cc0038dc0818f))) (q (q (w 0x1394386400787d6 0x1bdc38643eb8e2a 0x17f612b86be89cb 0x15cc03b84e30905) (w 0x11942b846758262 0x25f62d78df48f37 0x36b24cec1170675 0x109c6bc49c38216)) (q (w 0x29661a58dca9453 0x196a530c5310ae9 0x1cf4536c65f1bd2 0xd4c52c8a7294ef) (w 0x2bbe28a848a94b3 0x34025cac6090ab9 0x241c3bd4ba981fa 0x319e2fa8da29813))))))) (q (q (q (q (q (q (w 0x193a653c7750681 0xc5c4314cd599aa 0x348e24f861c9a03 0x1a6bcc2e307cd) (w 0x132421e4a5994b2 0x22826c9c4810d9a 0x2a5c00d8015003e 0x15d42308d2c952f)) (q (w 0x2282696c7710ae6 0x2e6a6cbc0f90206 0xb9c3864b9b8892 0x366e3d68bd70dea) (w 0x122c274805508cd 0x1dc423144678902 0x11ba6cfc6790cf6 0x2ff42228da384b2))) (q (q (w 0x337e3b88cde9b57 0x8b26d8c5a90f05 0x196c14f8dbb8086 0x1cdc6e5c65d1b83) (w 0x374636b83250f4a 0x1f726ecc3b312f5 0x23426eec0eb01e6 0x25a400a801b003e)) (q (w 0x34f62988d3c9bc7 0x6a1c1c38302e9 0xce26f4c5010a16 0xdf41424ae395c6) (w 0x36419383129beb 0x24b6496831e864f 0x1e9a0dac3830369 0x158a1c1c737075e)))) (q (q (q (w 0x217c2b2833b00a2 0x381e092890f120a 0x1ea269c4d30899 0x320203dc1fd0402) (w 0x2ba4091885d17b6 0x2f544de4e098ed2 0x1ee3a6807a9c17 0x274a47fc51f11fd)) (q (w 0x4cc2bb4e0d8f8e 0x38463de89e49c1f 0x7f4709c4130ca5 0x1f0c4f24e158406) (w 0x38663e289e49c2f 0x1f144de4e1b868e 0x387e3e189d29c3b 0x26f2710c7bd13d1))) (q (q (w 0x7cc06247cb8f96 0xd0c4de4e238a32 0x7fc5d84e1b9c36 0x363419d4e258402) (w 0x8040ff8d0e9b1b 0x6c00f886c9a1f 0x146431e486d802a 0x24ac714c1f31c4f)) (q (w 0x24ae6878c2f05c6 0x8a437a82910509 0x1b5c32e870b0652 0x276c4eb85150c8a) (w 0x1a5c3468693138e 0x26c44de892b0d06 0xd7c1ad835713ca 0x386c4dc89df03f6))))) (q (q (q (q (w 0x2e24652890e9257 0xd5c4d889bd0d2e 0x271c10081ff06b6 0x386c4dc875d0b6a) (w 0x16ac4e5859f139e 0x252c49585b713ca 0x32961148c029257 0x387a687c35f1295)) (q (w 0x24ae68789e51256 0x8043a5851f10c5 0x24ac7104e1b8406 0x340a495cd0f13ca) (w 0x1e1c70d4d038492 0x19ec2708d9e9a1f 0xc8c1cd89709b3f 0x7f410080e5020e))) (q (q (w 0x386e49589b50e9a 0x194c32886d30839 0x1d3410181fd000a 0x2792369c92b136a) (w 0x26c2710c69306ca 0x1b4c7108e2b86c2 0xc8407b87fb10fe 0x8041c9839b137a)) (q (w 0x1d340fe800b000a 0x2d9446a892b136a 0x16bc21089d7063a 0x1d340fe8201138e) (w 0x2d9470d892b136a 0x13a423140059396 0xfe2369c6790017 0x362c61783b905aa)))) (q (q (q (w 0x1dec487885f1062 0x27944d885890d2e 0x26d43a6836506c2 0x1fee4de81e71256) (w 0x25c43fd834b1371 0xc744de83890736 0x2d940fe800500f6 0x26d43a688630a3a)) (q (w 0x252c10082031256 0x382c4da40058f0e 0x1442c89b91256 0xd94708400583fe) (w 0x2792002c94b000a 0x141a9834b0f96 0xd9470540059296 0x1ee49589b503fe))) (q (q (w 0x343c42c47cb9c22 0x26e2002c0050f96 0x1ef44f2800506a6 0x1f2e2d98782800b) (w 0x275a002c0051295 0x1e144f487fb9a9e 0x1fee34987fa9a1f 0xfe44dc83b91b15)) (q (w 0x26f44b881e70696 0xb541c483e501e2 0x1fa4617831d0642 0x1fec5c4890f1062) (w 0x2b5400289e903fa 0x80c10088fb0f0a 0x147c49589b50ea6 0xf8c5e943e59296)))))) (q (q (q (q (q (w 0xd841a789bd1372 0x1fee49589b503fe 0x2e2448787e9063a 0x26d43a981fd0402) (w 0x16d45a54e0b9256 0x2bba70dc9c71c23 0x1a444e380850b6a 0x1d4c2a3840d1a1e)) (q (w 0x343e341892b136a 0x276c4eb86d71b35 0x38444e3868b0d22 0x343c078897103d2) (w 0xd844de87cd13a6 0xf944d88e0b0d06 0x144f489df03f6 0x80447d8ad50b06))) (q (q (w 0x24ac4da87530406 0x2e1a0fdc94b0a3e 0x7ec4f243e58712 0x38ac34b8e1a83f7) (w 0x26f40f387c313a6 0x252c07889710f8a 0x212c48283210ef6 0x1d4c0fe820103f6)) (q (w 0x27942c1892b136a 0x1a4c62e89d683f7 0x25c43fd89b092e3 0xc743bd894b0712) (w 0x26d43a981fd0402 0x23ec48387851256 0x2294593885f0fd2 0x27942c181fb115e)))) (q (q (q (w 0x144f482030402 0x24ac4da87530a3e 0x271c70a89d683f7 0x218c42c8bd48ff7) (w 0x80c10081ff0f0a 0x2f524b8c92b136a 0x8046f34d0f95aa 0x24ac4da875303fa)) (q (w 0x343e687884a9bcf 0xd944de89711bce 0x7fc4a583531372 0x24ac4da87530a3e) (w 0x7ee00289e903f6 0x252a4b8c3531295 0x382e4de8de786ca 0xc6c4258ad517aa))) (q (q (w 0x153c4dc838901ca 0x1cbc399876f0f52 0x7f40ff85a91b62 0x7ec4e5892b136a) (w 0x26f4706800513d2 0x1ce42a94de79bce 0x379a3d5c7ab1c1b 0x10343d54e1b8d56)) (q (w 0x194c07283890da2 0x2354190831d1946 0x2ff447388df0fd2 0x271c4eb89db0ea2) (w 0x7fc35e86b30d52 0x26d410181fd0402 0x27a40fd89cb1256 0x1eae6f38683000a))))) (q (q (q (q (w 0x26440ab81db1379 0x48c03183e101ca 0x30bc190831d022e 0x1fa46c5833b197a) (w 0x8040ff885f1062 0x1a0c49589b503fa 0x26c46f389711372 0x7ec4e585b10f56)) (q (w 0x26f4687831c8f57 0x1ce43d383650712 0x25c44dc820103fe 0x1944368800513d2) (w 0x7f410187ab11b6 0x26d43a88de70d06 0x2b5403d4ca39256 0x154407283211096))) (q (q (w 0x236c329840d1946 0x7f410085b10f56 0x26e40fd89cb0406 0x1d446f3868312e2) (w 0x1ee4a5892b136a 0x1ee03d8e1b13ad 0x29c4309860d10d9 0x277c2d5863d0c6e)) (q (w 0x38944de81db1c3e 0x7fc19d81231322 0x27a40fd89cb0402 0x1eae03d89e5000a) (w 0x252a4b8c08502ad 0x37cc2a747ab8f56 0xe2470f89918b56 0x2d945a6831d01ca)))) (q (q (q (w 0x7f410087ab10b2 0x144f481fb1396 0x26d403d89e50e92 0x18f2002c94b1256) (w 0x7d46ce81fb89c6 0x27941a58e1c8f57 0x144dc894b00f6 0x1ee3c68862800b)) (q (w 0x14544f4c5a70c79 0x163b080049947 0x252a65ec6951c29 0x16944a54d8b86ce) (w 0x1fea6f3c005139e 0x1e0c34186ab0d6e 0x1db442888ad1bce 0x26d43a98005139e))) (q (q (w 0xf8461747fb9256 0x236c42f883117a6 0x271c4ed8cbd0ece 0x1adc35089b913ae) (w 0x1e0c1a986830d56 0x1fec18e894b0b4a 0x1db40fe820103fe 0x26c43a98005139e)) (q (w 0xf8649589b51b16 0xd4c33787671371 0x97c329894b08d6 0x21445c6882f115a) (w 0x80c0fe81ff1096 0x7fe49589b50ea2 0x1d440ff8c130641 0x1a844eb89c713b6)))))))) (q (q (q (q (q (q (q (w 0x1f9434186ab0d6e 0x24ac4da81fd0402 0xf844e585970a56 0x1f920fec005139e) (w 0x272c0fe89b10d72 0x382c00289cf07c2 0x21b20ffce1903fb 0x7f470b420193be)) (q (w 0x876095821c8407 0x274a0ffc1ff1379 0x10c21b43e18406 0x1b7428787148ff7) (w 0x24ae2d1837890db 0x26c60f985190c75 0x273c1f0859f0c6d 0x7d40ff49b5800a))) (q (q (w 0x7fe4a583e1136a 0x38721f0c3af16d1 0x804287863d03ea 0x274c2cf860f0c16) (w 0x273c0ff894b0406 0x160fe89e5000a 0xe140b487970e85 0x29644ab41fd981a)) (q (w 0x806201886083ff 0x2122101c403108d 0x100c32143858806 0x190e2958dcc8807) (w 0x28a2423c59b1679 0x16bc5d448498b2a 0x8762d1821c90c3 0x116a4a5c5a712fd)))) (q (q (q (w 0x1a14484445b8b6a 0x22c634288b09213 0x2e224abc76b1ad1 0x1d14402497f8eb6) (w 0x23962da88e4900b 0x244a4dac6a51a05 0x1da44f149138b4e 0x240e3a889029373)) (q (w 0x33123fec1c10ff9 0x5c6ae49bd8d0a 0x64e2d18192938f 0x23fa4e5c59b1b0d) (w 0x1d4c60848ff8b02 0x21e2828086939f 0x381a4e9c7651875 0x1d4448049d78ed2))) (q (q (w 0x276e3448bf89203 0x187a4efc6a51b35 0x19fa30dc61b094a 0x33b230fc67b0e62) (w 0x14bc67f467b8d12 0x23fe3a788fe8cff 0x3742043c515010d 0x1a4c55a49e38d56)) (q (w 0x179424c49e58d1a 0x1d4432945e58bb6 0x24a514c641042a 0x1ea43d68ccd0e72) (w 0x3412049c10f0766 0x1c4c37b8a59803e 0x10e4136826908fa 0xa1402184c90462))))) (q (q (q (q (w 0x814151854f0aa6 0x1b3c39c87950f26 0xecc5ae8ccd0f5a 0x316c6b0410f821e) (w 0x9b65e2895a84d3 0x240a59ecd010a8d 0x23545c4c91107ca 0x2ea6348877b120e)) (q (w 0x21525e2c9cf120d 0xabc1b980cb197e 0xcec12e8321063a 0x217c41887e917a6) (w 0x1411d87670602 0x974145831c86e7 0xc0441887e906e6 0x1f5c12e43738476))) (q (q (w 0x1d9c3448cc10576 0x1f6a15dc67b0476 0xcec0178cbf0196 0x235456a83210ca6) (w 0x1d44415882916ca 0x190419780070602 0x8ec34482150ece 0x9419047d7800a)) (q (w 0x1c18087e906e6 0x148c44b4373865e 0x32c43ed841d0f12 0x298c014846b0972) (w 0xdcc46d86530ca2 0x1f5c12f825d0092 0x20ec3f3888111d2 0x30ac19780070ea2)))) (q (q (q (w 0x1d9c11d86890cde 0x85418082bb0c82 0xaee002867b0d86 0x14a63c88529112d) (w 0x1e2c20e8bc7112d 0x12e444d8cab10fa 0x1484605441d800a 0x1e4429488970f9e)) (q (w 0x12e414682bb083a 0x236c329865108d6 0xcbc003875106e6 0x97433d86c31856) (w 0x1a24337825f0092 0x1432087670476 0x14a61c288fa883b 0x15023c4c21b0641))) (q (q (w 0x147c2c08413179e 0x1f5e0028d628f23 0x68400881d702ed 0x5de1648231033e) (w 0x255a42ac35f12a9 0x2d7243eca870de6 0x229c5fe48978f26 0x22b46d58652914f)) (q (w 0x22944558b8d1122 0x19042c0851f17da 0x13243d648e98e9e 0x151c6ee85e494c7) (w 0x2f3e002875317da 0x1d441908db90ca5 0x18e428a85c097f3 0x2f243364c0b8c6e)))))) (q (q (q (q (q (w 0x2b0a336c2b1055e 0x19aa5e4c75b0eca 0x3036320866b888a 0x1eb2608cab919b9) (w 0x18ca615c6df0762 0x18f2617c5150b4e 0x30ee28a85a703de 0x32ae3b284450ac5)) (q (w 0x1da45fe8d0b0675 0x6ec0e98174997b 0xc2419d41bb8372 0x1fe407a4cc1823a) (w 0x88207ac0050f9e 0x310c4bf4cc58512 0x1d745184c4394d6 0x1da45524cdd8eb6))) (q (q (w 0x2aca66eccdd147a 0x164453e4ced8f7a 0x7c47c4cff8b0e 0x23e64a0801b002a) (w 0x3d20fdc1fb0c6d 0x18e24a0c11d024a 0x164c2a64d038a1e 0x357646a89009a0b)) (q (w 0x66c16682a51be9 0xae60db82b90332 0xb363b88457188d 0x35861e581230669) (w 0x2d3a6b1c88b0899 0x35a600286010c0a 0x362e28885070029 0x310204fc005013d)))) (q (q (q (w 0x1449c4c41800a 0x2d7e0028b5e9273 0x323e7c0050f9d 0x143e9400d800a) (w 0x2f1e0028bc68fa7 0x1f523eec0050fb9 0x143ed47d5800a 0x20ee002883a8fb7)) (q (w 0x20da41ec0051079 0x143f34837800a 0x1fd600287f48fcf 0x2d3a13cc00504f1) (w 0x1416b4b4f800a 0xb9600282e485af 0x3772496c0051259 0x16645524005800a))) (q (q (w 0x16c44af4d9b92d6 0x25726cdcd9b0b2e 0x29d26e6ca8d0b4a 0x90a07cc0f90206) (w 0x20ea6e8c7db104a 0x366c6e64ddd8fb6 0x8544fd4dcd8ef2 0x20c4924de7953e)) (q (w 0x194425c86d49beb 0x8543a886411452 0x382e3e787ec9c0f 0x23aa6bdc6411af5) (w 0x2abc00f80150036 0x1b74286870a955f 0x385e3ee84989c2b 0x386627b844108d9))))) (q (q (q (q (w 0x14cc3ba81350ae9 0x387636b87149c37 0x1f0c4b689610a2a 0x6bc0d04e1f8f7a) (w 0x854190419f833e 0x172c4a98301035f 0x38864b58955069a 0x18f2712c5890ab9)) (q (w 0x682715c1f50b3e 0x2fca716c2a9054e 0x17540ba4bf3840e 0x11047124e2f81c2) (w 0xe12712c7570c0a 0x38c62228447000a 0xeda093c7d3024d 0x3d2719c27b0502))) (q (q (w 0x17dc44d4e358196 0xaa404c45f78bf2 0x1d4c1c88dde8133 0x29f42c78a8c9c6f) (w 0x103c70b4a5b94b6 0x38ee2d785549c73 0x31c271ec4290212 0x2b2436486cf0f4e)) (q (w 0x196c3fd865c9c7f 0x390e10a82629c83 0x221e44d88870899 0x324e3bd8c9304c1) (w 0x1e6a722c23b17a5 0x1e6e3b68d8f0a56 0xaea723c23b04c1 0x391418e83c7052a)))) (q (q (q (w 0x2b545b2875f0602 0x23543288829171a 0x1a2432082151056 0x18f2725c25d1c93) (w 0x213418e4e4d83ee 0x1d4410a830104c6 0x358e3ee8d62909b 0x128425384ab1bc5)) (q (w 0x1b2436787a48943 0x12ae01b8438894f 0x1b3e32e8dbb0cb5 0x38fa727c11d0ac1) (w 0x128625083f106ca 0x101a71fc5190e15 0x317a06bc04101ae 0x226a62fc3890726))) (q (q (w 0x1f5407a85e10bde 0x394e12c8bb09ca3 0x39562ce85b308c5 0x189a682c52b1a09) (w 0xa543284e578a56 0x129c5664e59851e 0x12862508a530f82 0x8ec10a87511c95)) (q (w 0x104c5144acd8d12 0x35962228d649c97 0x247a038ce0b00e1 0x1f8a48fc44b024a) (w 0x32dc19b4e0b8246 0x396e42f8b8d196f 0x29ac2a281171389 0x2e346b249c58a3e))))))) (q (q (q (q (q (q (w 0x17c2324a6b8aca 0x397634788e89acb 0x1b2436584a10e19 0x1b26106831a8943) (w 0x1b2e3278bf508d9 0xc725facb210639 0x119272fc2150ea2 0x1d445fa4e6180b6)) (q (w 0x317c1808bf5842a 0x28841e087671c8a 0xd4c1af8a531476 0x2b0455c896906ca) (w 0x1ae435086ab140a 0xfc11644a18942 0x18442c9863492d3 0x104c2ef8ce6940b))) (q (q (w 0x84416e82629443 0x85c20d86529477 0x8f4225890894a7 0x2ae630284989213) (w 0x18d2560c87707cd 0x8e43ea4c5f8a2e 0xeec41d4e63906e 0x25c0d043bb8786)) (q (w 0x30660868c189ccb 0x128456484a718e1 0x129e09287d48943 0x854320837304bd) (w 0x2b262098b2486e7 0x20ea592c0f30fa9 0x1441304c718422 0x38d2733c44d0092)))) (q (q (q (w 0x1d6c621855d009e 0x24142b285830a3e 0x23ea734c1ff12fe 0x9de36382771066) (w 0x20ce42088c10be5 0x121c24285150b7d 0x16fe24985f2890b 0x385a735c4190a81)) (q (w 0x8ec33d8cc10d86 0x28fc1a18a568d87 0x37661d48dd89cdb 0xc2a737c78d11f5) (w 0x32d467a430b86ee 0x1dcc35183410cee 0x26fc5138a4f061a 0x33d2186c4a10ad2))) (q (q (w 0x28b435186dd095a 0x1cbc3c98343146e 0xc341d48b550f5a 0xee418588fb0c7e) (w 0x246418a87470f76 0x1d6c2c1855d087e 0xc2e25085650a3e 0x1a8c12786f50c3d)) (q (w 0x12844df87a91796 0x98c1568244861b 0x1ef4565437784be 0x39ce028825e9ce3) (w 0x387273ac1ef1815 0x9cc1224e1d8d5a 0xddc662822104c2 0x1f6c410881d0443))))) (q (q (q (q (w 0x103c6b14e778fa6 0x391c662825e9cf3 0x1f6c6b1881d0476 0x97c66282609cf7) (w 0xa423587d69cfb 0x3a0615b82609cff 0x3a0e10a83910635 0x9e61cf827910d1)) (q (w 0x1b52434c7c51419 0x17ca742c31b052a 0x180455c4e87892e 0x145c00a80969573) (w 0x1b8c3c985c10a02 0x18e40d086370552 0x7bc6f883af0f52 0x86418d42a98942))) (q (q (w 0x1a8c2424e89871e 0x1b5c6f8448580c6 0xa745a483409d17 0x12843d483f90e5e) (w 0xb2469788c49d1b 0xd40ab81a100ee 0x2ce40f481051bb2 0x292c522897b14ae)) (q (w 0x177c5cf87c5141a 0x192462181170bc2 0xd1451341058826 0xc32697c11d0593) (w 0x10fc513830b0f0a 0x13442098a450c92 0x15742248a4f09b6 0x147c3ad85830aca)))) (q (q (q (w 0xc360ee8e108617 0xc2c747cd5f1336 0x34bc3ed87dd0932 0x7fc5258a4514ae) (w 0x15942ae804f022e 0x106c28f875b0b06 0x12dc3e2830b8826 0x21a4621897f120a)) (q (w 0x15140828b9f0f7a 0x25fc4838b270a8e 0x4163a385830a3e 0x3a4635185150901) (w 0x77424086a31355 0x3a4e2da8e110a2a 0x84437783071075 0x19044de867b11f6))) (q (q (w 0x1b746f14e95971a 0x1f6c74a8d6309a2 0xd0c3688953023a 0x2d543d687850f26) (w 0x1d6c4a8896d0752 0x384274ac04f03fe 0x28645f78e979702 0x310c3a38e9506ae)) (q (w 0x25fc48285650aba 0x192428f875b0b06 0x3a661ef84130836 0x2c9c2a381050f7a) (w 0x160c28f897f120e 0x1b0c6b141058e8e 0x23ec068800d04ee 0x1b1c24a84970d8a)))))) (q (q (q (q (q (w 0x7fc20d8413020a 0x12dc5c6890f10be 0x241c59385450a8e 0x15942ae804f0e8e) (w 0x1d6c2c1897f120a 0x882082cc430a3e 0x20e444d88171046 0x1f7408e822084ef)) (q (w 0x125624c881f104e 0x258c4a88ce1183d 0x1f5a24bc7c512aa 0xcc473e46c39a5e) (w 0xe1440e881f91f6 0x289c08e87dd0fb6 0x283428f85c7068a 0x11042358445092a))) (q (q (w 0x13c25b8a0d0d86 0x205c4138220892b 0x1252110c403070a 0x310c0ff87470f8a) (w 0x15942ae890f1062 0x1d6c2c1897f120a 0x3a3c51344958a3e 0x28345258a45068a)) (q (w 0x125420a87c50d87 0x12564bf89050aca 0x88447d85c704ed 0x207a110ce7701a2) (w 0x9de1c2881d0b8e 0x113447d88890401 0x97a40fc4930b8e 0x111411d87d70062)))) (q (q (q (w 0x110470b48239cfe 0x16d40ec4827882a 0x151424a854683b3 0x25fc3a38907164e) (w 0x41424b851f0b06 0x286474b8a12892b 0x1114697c3df06ae 0x25fc48285650aba)) (q (w 0x39de28f875b0b06 0x34bc20a84410441 0x241428f875b0e8e 0x12dc4bf890f1062) (w 0x2d547364221809e 0xd2c5054d2f87be 0x23ec3c28d2f1cdb 0x107c068887b0806))) (q (q (w 0x884014846b1cfe 0x13c25b87471cee 0x25fc48285650aba 0x310c28f875b0b06) (w 0x2acc57f8e1081a3 0x1eec3c28b551516 0xcc440f888709b6 0x1f5c018825f0666)) (q (w 0x39fc1ef89190eb6 0x12dc027811d1046 0x1f743ed82768443 0x39fc28f8415104e) (w 0x12dc027811d1046 0x28647498a1284ef 0x47441182770442 0x20c43a380d11abe))))) (q (q (q (q (w 0x10fc25b840d121e 0x24142b2855d009e 0x147c3ad858312fe 0x12543de81ff1886) (w 0x2c9c2a28547092e 0x160c4bf8747120e 0x2942068c1050a3e 0x287c3e2810586ae)) (q (w 0x346068822192ce 0x34213bc37511f5 0xb244aa40d18f86 0x33343688c9e8807) (w 0x17bc70b44958f5a 0x343224bc0ef0bc2 0x25ec01180c70462 0x291422084971cd2))) (q (q (w 0x357c4cd81dd1c22 0x295c1a28c2b144e 0x1ef45288a4b12aa 0x32c07281ff0f8a) (w 0x24142b2855d009e 0x147c3ad858312fe 0x9466d481f9886 0x94016826290f7)) (q (w 0x207e40f80d0805b 0x1b1636386c511f5 0x1b1e0ee81f31251 0x1d1c670849512c5) (w 0x307a494c3570752 0x3944948aff86ae 0xc5440f80d10a7e 0x207e4bf890711aa)))) (q (q (q (w 0x15a2164c7c50591 0x774494c6491c22 0x2ce44e24c9f9496 0x2c9c2a0806308d6) (w 0x15942ae8747120e 0x147c3ad8583120a 0x23ec3c6882699b7 0x1b0c1988385081e)) (q (w 0x327c662825f0476 0x2c9c2a0890f1062 0x20743ee8747120e 0x160c2ae804f0fb6) (w 0x2944621851f0eb6 0x357c4cd81dd19b6 0x25fc52589050aca 0x1e3437887ba8d87))) (q (q (w 0xc2c20f44938926 0x2e7c3ee8883104e 0x2c9c2a0802f0196 0x13c0ff881f120e) (w 0x241428f85650aba 0xc540688c4312fe 0x29443a3875b0b06 0xc2c2468e788617)) (q (w 0x391c11a83330926 0x77466d86c304c2 0x1f7447b8a4b1336 0x2e7c1648d5f0f32) (w 0x1d6c2ae804f1232 0x2c9c2a0802f03fe 0x243c418881f120e 0xc540688c430196)))))))))) (q (w 0x15943a3851f0b06 0x1262164c97f120a 0x1f14164430b881e 0x1b0e3e2880a8593) (w 0x2c98592 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1491011),(5,1076477972109123718),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(22,10920940892388331790341),(25,130868728892618215167950853),(26,65288930955623952536486021),(44,113260906021007),(46,9076798002144061571207),(56,21763099804354644795244548),(61,126034870648897925869617202),(67,8634089656273023074441),(72,62871706577752443885592712),(73,1139536614101786781),(76,1067465272343003277),(78,7674638256168252801039),(79,389300641935207681905832873525591345864708),(80,19275996696640531480412628307396861988),(99,139103590326429),(103,10404368998033204142103),(104,3407744426338527382975780057587732),(105,129660319644891343849947155),(107,7342691439533838475398),(113,968373436022988947),(122,19949194611137382822494212),(124,9150292209824074612856),(130,99516070846528),(135,1139536064345972893),(147,19949268407121976427069444),(161,136905708331224),(177,1270082716897075218),(184,1130525566757953671),(187,37887561961829607508515083702670434452),(190,160630060596891669320068071977207424327702),(196,2474681780119004701627357191184404),(198,19275672131039408277628379748389519372),(199,837758051981418645),(201,70730610069669692843434119),(207,8228094621026117386380),(215,93091568209844249846685716),(218,4503234731599910820776388678795406),(221,4503234731298638596562915014361230),(223,128150748948012475185659933),(228,12581201908815595192340),(236,68009493660596985775947921),(239,1121523314164293729),(253,123709555335328),(254,5111776354931606614421562975297691),(255,67),(256,222108194734179),(257,218259904036963),(270,1040449724912705683),(271,10773348923201055662084),(272,8121049140),(278,810742502202318980),(279,125357010518181),(280,1026915284316102788),(289,10847144907794660253702),(290,10847144912193109417990),(293,8523260544995784310824),(297,819750800968704134),(298,1035923583082487942),(308,1035937876733272169),(310,900803498021822473),(315,1022574140041488761575499587634),(316,307041168638452088749129302044),(318,105565935476894),(328,139103590383803),(331,130870204740245898366582796),(334,9335106446975810519202),(340,344406966037087996774185218892144567320724),(346,11437512780695877312527),(348,38884421972781735581290032291088875668),(349,886396201694690895436865437737),(351,128452426897000134244352014),(356,31905143430960668945324383376551616553),(358,8523409192380991725769),(363,14905446628855839596585),(370,32038895664264827462058000),(372,8633945523490613641361),(376,9261373529272213880982),(389,1010191111911886874112713859138),(390,123708548309145),(393,837769598330101906),(397,1387141674136010772),(402,16980418748),(403,102266796662933),(410,1396149973036613654),(414,75264709114047156589224070),(415,2231322579063310946018978504687638),(441,4828598669015099560052797649971023293461110822),(443,6004321182859828938078344638955526),(444,8523368657784919367830),(445,126035017979635242799349786),(449,1139540463332106397),(450,224307217989731),(451,2393557084698662332589892580884502),(464,8633945525139679756445),(477,1819512527936544812),(478,11437445232199360462895),(488,8633945526239057166495),(491,9335065929974206136480),(494,1121523316177813670),(496,139101979811997),(498,16979435581),(501,129757943029936),(509,8781695141207319584934),(513,105565263495222),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(526,59488956659663841706005026728650768388),(527,11953940561512800755716),(528,8449581680390569533588),(538,1026937276964864197),(539,954875284611965060),(540,1026932878649892996),(541,1026937276696404100),(542,1026937276964839556),(550,12027736546106405347334),(551,12027736550504854511622),(557,1040455222470844551),(559,1032478869355459468289500438581),(561,963883583378350214),(562,1035941177416278150),(563,591805464962424588981524570308),(573,16711999704),(578,5030609574689117785028225318191113),(583,1121514519010713753),(585,945896811080416288833016414254),(586,7221164273386064983183097988948036),(587,2150165700526935801809428260470790),(588,15053020595190753755202),(590,923326993851793540),(592,235),(593,932334193106534532),(595,119989097627488584571437060),(596,986377388634980484),(597,1026932878649893001),(598,119860593524899),(617,12027736547755672788998),(619,108203214755541699263078479),(626,1062977069301235887),(632,131401304367238),(644,1040449725315408017),(653,107598124629397786098835497),(660,8377645362256788207715756328763442),(666,981902380739747986),(673,12544200349672429617172),(677,16980590653),(687,12617996333166656798742),(690,3383639),(692,8412616123095850721344),(693,103366625961301253502320695),(697,999917878962077846),(700,1013428127551529110),(710,574473094970082798742581878982),(735,105181121531399714988720156),(740,102762974739760578751537172),(741,8053588008),(742,3137895),(754,123314344747336099095494722),(763,119687567288493311217205314),(766,9150634525732254580777),(781,123160269340830),(783,1071984270166769830),(787,118761551708293),(791,74357239909522245437104278),(801,1121518367436087446),(803,15436906723),(810,4990022473165680938140083596443780),(812,1139548160517480621),(821,886400735498763035597200875593),(822,7261870196598804012843447135625254),(825,217903744076384856869003640854),(826,534855084371945943980223701127),(829,13208364209366676987945),(831,118761551470739),(865,16913006713),(866,15237542093418975084594),(867,1013398437112299536),(868,1387199398966370324),(869,19275996696640531701773554442528407620),(870,8560262142083443769477),(871,71335183677961894102401192),(873,4990047236500344315685013342699654),(874,1639378441399271468),(884,76171108339870595208839340),(888,1648378493358686254),(893,131407076245678),(910,2810185),(911,2810177),(918,129359564235807841105625138),(964,93091568209844249846513669),(968,2353017036080536666313911580565512),(971,138555311210682),(973,616563660990074482535658275016),(981,1013428677307277465),(997,1121531562716569801),(999,1751936540138848260),(1000,1135044007576961088),(1001,1769950938648330244),(1002,1787965337157812228),(1003,247610980104290664207699984388),(1004,126033542186047456325828627),(1005,1823994134176776196),(1006,1842008532686258180),(1007,107598678076773038304157764),(1008,13245311748956566044734),(1009,255044061096568090691153240086),(1010,136904768676053),(1011,1751958533056086060),(1012,3547445),(1013,3579060210201176481821),(1017,3547409),(1018,1769972931565568044),(1019,128452353101016640017170444),(1021,954875284611965093),(1022,26296534901074886576562205),(1025,8302039248048467902494),(1026,13872496534515737878569),(1027,3547421),(1028,3383583),(1030,3514655),(1031,3547423),(1036,3219749),(1037,3252517),(1039,30077191149060060225650116411525865513),(1041,27038940069584979865303311522569000223425096204294),(1043,144294679154210597108698960016868626284550),(1046,10957658747848140128288),(1047,3481897),(1048,3547433),(1049,2515281263158786803703400460992540),(1050,124826092160020613624643610),(1051,1783483730447679532),(1052,14352044320389790793794),(1053,1819512527466643500),(1054,1842030525603495980),(1055,14499618272979467206722),(1056,14794766178158820032578),(1057,14942340130748496445506),(1058,1396180759630766118),(1059,1013428127148531847),(1060,125908511531209),(1062,257522055762161382530610438152),(1063,3121461),(1066,136902084042816),(1067,93998262606108460088836164),(1071,3547447),(1072,1031441426146336915),(1073,126035018231867610875183154),(1076,105565196853300),(1077,3350845),(1078,1139538264174731440),(1081,1008928926440472731),(1083,3547457),(1084,3219821),(1085,10920940888539839766533),(1086,5050894465311299344973452158967872),(1087,3285317),(1088,3318085),(1091,2150187984958800258232302042628102),(1092,3318087),(1096,3481929),(1097,3514697),(1099,139102919237789),(1100,756685010740740136),(1101,14610298737421724516418),(1102,1026900988382969956),(1103,900800198816596040),(1104,954843394345042004),(1107,12581143384562709635110),(1108,12147228712),(1110,3481957),(1112,13208413752811003355174),(1114,19275915527383199544317861489042161672),(1116,17282053251296826546188019068156821526),(1118,3481959),(1122,864771401797632064),(1123,3514721),(1124,1134987379439861884),(1125,963850593599782998),(1126,819735405523927094),(1127,1035908187637710950),(1128,83572682702980),(1130,3416421),(1131,9076843046387409543207),(1134,31133566412661804285370376),(1136,6896583820305423996690734640431124),(1137,1013428677844263072),(1138,1031448023216103557),(1140,2109625644956638050465994297081897),(1141,1008886589873487968),(1146,810728206269186100),(1148,981897982155816976),(1149,124826092412252981700476978),(1150,1139531116745236680),(1151,31133566489239492302766102),(1152,881506399244266231986032812052),(1153,107598382910851808959569961),(1156,108203325431501441642864647),(1160,126034354072493372836585513),(1161,8301994210401719582854),(1162,1134992872366907445),(1163,136904768807128),(1164,3383679),(1165,1026930674324283433),(1167,59489889687644719326815724926044258311),(1172,557131052021409835766078021696),(1173,8523364151435908554902),(1174,419247152002633912475140212974032112369668),(1179,11437512786193771044886),(1180,419247152002633912475140212974033521770502),(1181,495234353321644931647052955664),(1184,215421516141055859897210675204),(1189,1031448024021803144),(1195,9187550532977523703905),(1196,8449581680390435315848),(1204,810742502202318997),(1208,65289410611503914898604180),(1214,1031441426146566297),(1215,1693419987324821589),(1224,9335065928323797557396),(1230,11437661434118532382758),(1231,711649014467035166),(1232,108312969494662),(1234,117658348167263),(1240,1013431976445812881),(1242,1108012515215138985),(1244,11437373174605322534943),(1246,4464598511229095051300),(1248,1117012568181407864),(1249,118211795656857),(1250,31243388918662352765689780744907946384138489749589),(1251,75264118746180302954217619),(1253,123709488226505),(1255,126033763704625420093005844),(1257,1022571721747150195846537592854),(1259,113944505517494023846510599),(1261,287233222680611878381157646344),(1263,76473266007797403948957853),(1265,1139547610291798184),(1266,1035953266741813289),(1268,1013427028107010208),(1274,12654997893409333985302),(1282,8302003224201131196575),(1288,76473007636265341965115548),(1296,841837009926021082789779775561),(1300,107598235332395619655786537),(1301,1396163716932083743),(1309,89464348029149190027550728),(1313,8302007721203017785480),(1321,881448370657337264749968433157),(1324,8634058124478226407589),(1325,963886881912594521),(1327,125358553636981),(1328,9076798003793396162710),(1329,139101979844796),(1331,8486403092793753395252),(1332,1139540462594072772),(1333,8376927351593283010995480424947750),(1334,70126147164355531113824388),(1335,123709958062287),(1336,1139529467276435661),(1338,1116972980930379896),(1339,70126147096801536703266948),(1340,125356406153333),(1347,981897982156210240),(1355,981901280825409620),(1361,981902380337037398),(1367,1008926177124515936),(1372,15053020597940136804418),(1376,15975173135897138167840),(1380,881448370657337257603008897060),(1382,3800484172986658979881),(1384,103366958043230825345597513),(1385,103367511432038939215175702),(1386,3383607),(1387,3456759802112509794809503356636015011421011972),(1388,131407076188334),(1389,1071984270166614182),(1390,287228385538451353318900097044),(1391,65892360838755939798630540),(1392,1013430327178879136),(1393,6937351642940008283642415571984406),(1394,1139540462594072724),(1395,11437512784544503603222),(1396,11437373172956055117855),(1397,102762974726247580644745236),(1398,689133764974657566),(1399,8560302678878136598664),(1400,103366367693365725098336287),(1401,7969952822025367494789),(1402,945894392933638166542572634174),(1403,84120693112872),(1404,1067452076055625780),(1405,1067469668241670228),(1406,16980566252),(1407,138551418593401),(1408,84116934918184),(1409,977365239832674376),(1410,119305065365576),(1411,1121515614495309896),(1412,977365239832772680),(1413,119305065463880),(1414,1013427028241064089),(1415,810732053619703848),(1416,2810197),(1417,9076811516241478590614),(1418,136899465838632),(1419,869283249036984350),(1420,103669669072943054303297556),(1421,99516070953000),(1422,977365238222078024),(1423,2941271),(1424,2548021),(1425,36572293687334791633207316),(1426,119989023840511190087385094),(1427,3416405),(1428,1049422284114919496),(1429,1139538264443338948),(1430,8707894651363880632489),(1431,84116934934568),(1432,4295409704),(1433,11400380605617169367072),(1434,160950945671151468505186172948),(1435,972894631594926281),(1436,8006751703237483102272),(1437,84120693014568),(1438,4650168178185767948605416452004964240816775205),(1439,116561118240852),(1440,8412724170455587283040),(1441,7121168378863580069916),(1442,702645662562713628),(1443,711652858059358238),(1444,869298093920936096),(1445,123709555286176),(1446,11363739315200122454036),(1447,262470492037476332793191841836),(1448,138555109081185),(1449,7933005284632488460420),(1450,139104999710901),(1451,3088693),(1452,118761685950612),(1453,287228385649131817761157406740),(1454,139104999612573),(1455,2150190453584585897409895756611588),(1456,6198831174628346757150),(1457,8560262140434176327816),(1458,3416373),(1459,92919001186358),(1460,16980222140),(1461,2793781),(1462,12581201904967103053844),(1463,2352977417163207235219136799080468),(1464,217903139613466042355362856980),(1465,977365239832690760),(1466,103065206253218178899132484),(1467,19275915559573569796066474858350149652),(1468,8053858344),(1469,15643230826159879274527),(1470,3514709),(1471,217903139613466041255649902612),(1472,6641553030194527731764),(1473,725165861937872960),(1474,725165861937872926),(1475,16980082797),(1476,1032549596496473782450599141417),(1477,8302007728899599098006),(1478,3383655),(1479,2941285),(1480,1139541563179573456),(1481,107900983300638041969311782),(1482,103367511405016791359471647),(1483,102762974708232081482604564),(1484,123158188204128),(1485,12618036870511105581135),(1486,1139538263033618601),(1487,12886147193),(1488,16980566204),(1489,1139547610493419708),(1490,11474298200596664598550),(1491,12886147169),(1492,42039289830448918179461424814307581993),(1493,136903425425460),(1494,16710549556),(1495,954873082366664793),(1496,1396151622304153638),(1497,554661822473859659052858130574),(1498,93998336330025013019721750),(1499,8560320698775009566884),(1500,130857723297873),(1501,11363716812595618291732),(1502,1121531562716471497),(1503,11363716799950899028004),(1504,1121531562716373145),(1505,2150183033198643116711202311913476),(1506,113944505508479128345944084),(1507,262468981064678267941168398340),(1508,136354877857879),(1509,9335106447525834768546),(1510,12618009843965539008582),(1511,31058091870267404045425355146334599523536998932486),(1512,9224371956382669463709),(1513,11437512784544503603238),(1514,1396151622304178214),(1515,9335106447525364908189),(1516,1013430327178428571),(1517,3514711),(1518,2810167),(1519,89464348029142593159110694),(1520,626468390562096917905585488029),(1521,102762273731957281459183645),(1522,136899399000116),(1523,16912679009),(1524,100067437764742),(1525,12654997889560707645462),(1526,102762421323925919114084425),(1527,8412616116498780954676),(1528,8412616117598292582454),(1529,8634116660276118233255),(1530,11474329710398611537961),(1531,109964048474184),(1532,257522057164172478927826354196),(1533,105565196656692),(1534,13208332683068834390054),(1535,11437373174605322436639),(1536,6936696433976766767237),(1537,9335097462319832473764),(1538,102765963206874462404886548),(1539,105564391350312),(1540,15348236069760230293592),(1541,74961702850856957378822296),(1542,886400735498763035597402202185),(1543,138551351017569),(1544,1026940575633997924),(1545,118761551708181),(1546,8560320698775009263749),(1547,138552692973652),(1548,1031443076219117701),(1549,117112081784853),(1550,63475173286816934754680979),(1551,16912679033),(1552,7084252354570109820981),(1553,1121524414547656776),(1554,11363716799950899027988),(1555,1013428677173125280),(1556,1121531562716471449),(1557,16980025517),(1558,972895731307806868),(1559,123709958037705),(1560,107598678076773038303895588),(1561,1139531116677685405),(1562,217903744076384856869003640863),(1563,130857454641328),(1564,69823731201487537983512728),(1565,1013427027637182621),(1566,62870636662092569238446216),(1567,102763306749625409194074141),(1568,2150128559605231334346751075393563),(1569,4464580491881843695638),(1570,74357239914028594649227462),(1571,9076811514592278274246),(1572,972895730301067411),(1573,2393611563733162676467502080507924),(1574,102762421305909871135719444),(1575,6896583826352857004366684597256212),(1576,7969930299079226622021),(1577,108203214755541698256355366),(1578,103669226351078687398985736),(1579,103367511454560235886788630),(1580,139104999022653),(1581,1035937873579024425),(1582,139105000005820),(1583,8302034751047320469649),(1584,138552693170260),(1585,138551887863880),(1586,138550679904310),(1587,123705796321361),(1588,1062977069368484009),(1589,41211057931422660685249863994376003623),(1590,8302021240249378193558),(1591,812120101089506725772176728081),(1592,122105418945716624359235621),(1593,136352327770232),(1594,2542497314087175180741930169622711463319953430),(1595,9150233644881339097129),(1596,139100838797477),(1597,812120101642945084477399400456),(1598,1139540463466348708),(1599,16912678977),(1600,103367511432038389325045782),(1601,16912769145),(1602,138550545686580),(1603,123709554950239),(1604,9335106449725394895010),(1605,9076870068535266418886),(1606,846786653983331405525146026057),(1607,8486322015906839584791),(1608,11437512784544503349267),(1609,2454463750953809558977229491585032),(1610,102764192319443386287931460),(1611,16980082875),(1612,887303695062114436),(1613,9335178488075764588690),(1614,9150589481488032718968),(1616,93696104699460626541625351),(1617,123709353959584),(1618,9335097462319832539309),(1619,7932955736241568268438),(1620,1747464832456163372),(1621,103366958002694580072947734),(1622,579421832775745762476176982148),(1623,8523395679932775022793),(1624,1639378441399271473),(1625,13134604256868827963428),(1626,1139542110049312935),(1627,7261870196598804012851694345314342),(1628,1396146124343336982),(1629,93696104699460627078701094),(1630,255046176679795867854066466838),(1631,108203214755541699262603271),(1632,11437512798288398827539),(1633,9334921795542864658580),(1634,10773348927599706152964),(1635,107598678076773038438522948),(1636,107598678058756989990314020),(1637,16980082867),(1638,1139514071965794452),(1639,1139516820744863892),(1640,8781695141208057897161),(1641,107602773289988398068310052),(1642,881489781753175892616410841156),(1643,9076843046387410460847),(1644,74357461157846294518423702),(1646,136353804632183),(1647,1040449725718405270),(1648,139103590424757),(1649,4219251282054889266484086431613062),(1650,7969961829224622252167),(1651,102762974726249779869425732),(1652,136352327729249),(1653,16644571233),(1654,138553498476640),(1655,16980336828),(1656,9335183041156771053688),(1657,1040453574143418569),(1658,626472017450429907409703501986),(1659,70126220906306276918108296),(1660,8523368657784785150088),(1661,1117012568382709880),(1662,118211795853513),(1663,963880279541031001),(1664,8458066897759923964227587458506773),(1665,123709957972128),(1666,123709488275652),(1667,70730573144651400432124101),(1668,105565330874422),(1669,2941239),(1671,1391648022676807718),(1672,136903627808916),(1673,139101979713693),(1674,1053948428160475298),(1675,9076798001593969721415),(1676,108202698242201285109932073),(1677,70125667467949770584162437),(1678,574473094970082794893887996036),(1679,609136625549358428175966994566),(1680,138551350796352),(1681,1008928925903593630),(1682,7969952822025031950483),(1683,1396198901773951014),(1684,136905708208329),(1685,16711868617),(1686,69823657410009289765077124),(1688,9335178519965427450037),(1689,136904701681880),(1690,1067478469435760772),(1691,107900909459610304393134148),(1692,93696104915636158038458375),(1693,63778253305456582278062212),(1694,1139534415481462938),(1695,981886983952621719),(1696,8302007728900203421856),(1697,8302007724501753921695),(1698,557139212270719285252192338054),(1699,138549740380200),(1700,136350716665896),(1701,105564391579688),(1702,6937141222754447454880367416852550),(1703,16980590821),(1704,138549739921448),(1705,129661574212671980068962324),(1706,812120101569158107083049582600),(1707,9076811512392851906713),(1708,123156577591336),(1709,4990042280206309504225034221305990),(1710,1032535084037082625523725967380),(1711,103367622112502831582208031),(1712,1396163716931960863),(1713,252563344724350999821138575364),(1714,1035941177416278183),(1715,1044961022799421613),(1716,262472003526792244406432153644),(1717,1062977070912282788),(1718,1121526065091354820),(1719,9076770979996407218326),(1720,103366958029716727928627222),(1721,130857722839121),(1722,37480722203628425615786021),(1723,16980476083),(1724,96716463925156081215733777),(1725,19275915564526236647572706930163220500),(1726,1031448024021876937),(1727,123709488275604),(1728,1062977070509400240),(1729,5801001907481576369783034735730710),(1730,19275996696640531701773557191911440404),(1731,1013428677844263113),(1732,1013431976446206112),(1733,8634089656273022886021),(1734,13909376486572957155350),(1735,1121518367436087431),(1736,972894631594533017),(1737,586853704731496090487578239174),(1738,136904768684247),(1739,7822126636516986896468),(1740,118211795460249),(1741,119311306784854),(1742,1013431976446140569),(1743,589329584920792349826102902918),(1744,93091900318791571029073940),(1745,6652887868124980829597840940785701),(1746,1121520016569286804),(1747,1121520017173192864),(1748,123709958062281),(1749,487338849888236706186831970438570788069413),(1750,118211795427476),(1751,7969714099905477402633),(1752,1121531562716569813),(1753,2352977417163207235222985291218964),(1754,74357719601440902302261449),(1755,8302034751047723122833),(1756,2924853),(1757,887308094182588581),(1758,123709958054089),(1759,972894630990553221),(1760,584377824689863841435209760933),(1761,9335007374382420426884),(1762,139104999710877),(1763,9076770979996205965462),(1764,123709957603473),(1765,71335183677961894706446504),(1766,136903760986196),(1767,139104999710893),(1768,252559716987521837668862312452),(1769,1013428677843878047),(1770,2474746160557239841457292339200020),(1771,1121531562716569815),(1772,1139514621720789020),(1773,136904768757975),(1774,262463237744553761983627837444),(1775,93091568137790504300855325),(1776,1139538264443338916),(1777,119860593524888),(1778,8523368657784919343254),(1779,8412679160296561352741),(1780,8634089656273023344775),(1781,1013431976445862045),(1782,123709018079327),(1783,8560262141533687939208),(1784,139104060186781),(1785,16980271292),(1786,905316444035686416),(1787,8707908163813707849909),(1788,76473782525639220854014133),(1789,9335174025162966892725),(1790,123709555343455),(1791,1139541011276013700),(1792,13872496542763149099063),(1793,118761551200403),(1794,113643491687329513744179241),(1795,7383678546517717019819654160678953),(1796,232759024658503399257558917151),(1797,255044061096568090691153240095),(1798,138003005079700),(1799,74356907868128918665355417),(1800,123708548317337),(1801,881448370657337264749968695332),(1802,1139541563179376841),(1803,262470492037476332790507159556),(1804,812120101421584155593287475268),(1805,999917878961954963),(1806,1139536613766406320),(1807,8560320685028630790265),(1808,762617007808680656023199326228),(1809,8301827550826086908040),(1810,12618117929806504517705),(1811,123709554950289),(1812,123709554892945),(1813,1013428127618572441),(1814,1067448230181314708),(1815,116010960257179),(1816,2028486098790218399601680219283477),(1817,864795044384989340),(1818,19949194611138482535448580),(1819,11363577191111095369757),(1820,17614096571487847391846150224063021060),(1821,959377234703098004),(1822,117111478493317),(1823,1071986469257355409),(1824,71335183677961896250147016),(1825,89464348029142593159110664),(1826,93696104915640006664953897),(1828,89767022214937607485693993),(1829,881444743842984925567394422825),(1830,1013428677374386321),(1831,846786653651262990050518294547),(1832,17614157418716658088526419101206233092),(1833,93694149344588813329276937),(1834,9187491977934352736390),(1835,118761685950597),(1836,107598678058756990325727277),(1837,8783305932520772082984367411355686),(1838,255046176864326375480163336233),(1839,11363649245956354228265),(1840,1035941177416278159),(1841,17613609726801645310645872814238875652),(1842,505136361888357663348114980996),(1843,6612798422729536300421297610293289),(1845,841834289289484093616735010893),(1846,869293694397104180),(1847,124825944829283296694911026),(1848,16912425067),(1849,89464347894028006462652423),(1850,614086269754220194849526882456),(1853,221502997016559089918075834167429225614762821153767428),(1854,6004316231099598000573751083728900),(1855,247610980067397176060280905734),(1856,89464606297067675128766472),(1857,93091014645392451370721300),(1858,901313440463150630997365915668),(1859,105181121580940961096761372),(1860,11363649248705133256724),(1861,139103590424733),(1862,5131927532009950005767965443883158),(1864,8523409190730717511876),(1866,169908038320344048603910940637236738376201579441573237680463077380),(1868,17630746311220605319765781646159774966440387837993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202e1a1835712a5 0x33844b18bed1d29 0x24142b2855d1886 0x2c9c2a0802f0eb6) (w 0x147c40f897f120e 0xc5406885830e8e 0x207e4b387990592 0x207a16cc2d9106d)) (q (w 0x124a40fc2c906ae 0x39f441382350666 0x20c4209840f088a 0x1f7447b8919121e) (w 0x157402787db103a 0x160c4bf89050aca 0x327e621851f0eb6 0xb26164881f15fd))) (q (q (w 0x207e107838f0635 0x31f266dc2c910d1 0x111436b8377041a 0x147c5228c4f08d6) (w 0xa341314c4f881a 0x8544808e0700c6 0x3a4420f8483149e 0x313c23485b50a2a)) (q (w 0x243c3f488310f8a 0x10343cc843f11aa 0x1d1c2a28547096e 0x23bc4418907164e) (w 0x13c3e988210fba 0x25fc48285650aba 0x310c28f875b0b06 0x33863e28a50989f)))) (q (q (q (w 0x2932627c1ff189d 0x8541c487c5064a 0x313c1828321063e 0x25fc3a3890f0fd2) (w 0x9d41e38492989f 0x1f5c4118ad7104e 0x1f7410a820f11ee 0x217c180811d169a)) (q (w 0x246448787e91062 0x24142b2855d009e 0x151c25b8c430eb6 0x147c2c187470a8a) (w 0x124e4bf8907164e 0x7fc2498c4f1731 0xe24192482399c2 0x1f1418d8a4d189f))) (q (q (w 0x151c41182130836 0x2c9c48787e90e8e 0x25fc28f8583120e 0xc945f0867c9047) (w 0x29343b986450d32 0x29142228ba9149e 0x160c3ad87471c22 0x2f8625089bf087e)) (q (w 0x195c4888295073d 0x14fc5f04d0d91aa 0x147c2c185650aba 0x289c3ad897f120a) (w 0x2f86078897b1706 0x293c12786f50d01 0x11145eb872f0e6e 0x29142b483251a9e))))) (q (q (q (q (w 0x12844df843f1c22 0x25ec5c18be10a82 0x241c5938747144e 0x147c2c185650aba) (w 0x3c43ad897f120a 0x39ba411c8230f8a 0x104c20788271c62 0xdaa5f0c0eb0a3e)) (q (w 0xdae1648779065e 0x336c1b588231731 0x39b44a84823973e 0x8ec26d86f099b7) (w 0xc1c3c783370f76 0x3a6213ac275078e 0x327a697ca1f0f32 0x24142b2855d08d6))) (q (q (w 0x147c3ad858312fe 0x27140318e7a88d7 0x284c20f85b5091a 0x1f744418d2f08d6) (w 0x7fc3a3853f005e 0x241c593890f1062 0x24142b2855d009e 0x147c3ad858312fe)) (q (w 0x336c62180cb143e 0x28641ef89511702 0x11ae164882301a2 0x125c2208e111425) (w 0x157402781ff1c6a 0x160c4bf89050aca 0x287c4a8851f0eb6 0x23d24e2cc430196)))) (q (q (q (w 0x66c1e881650032 0x37c41d783f91c5a 0x3bc016897705aa 0x11ac2a089c50046) (w 0x39466d8d5f132e 0x3444a88a191702 0xb242c1851f0e8e 0x241c593890f1062)) (q (w 0xf7c4bf89050aca 0x2402016c4a11046 0x251a068c2151d0a 0xc9441383af0bc2) (w 0x23bc0688963083e 0x1fa40ff87dd1106 0x157402788d5121e 0x310c3ad89050aca))) (q (q (w 0x151c25b89670f32 0x147c2c187470a8a 0x11ae4bf8907164e 0x78c4e2cccb1d19) (w 0xc7c4a4838907aa 0x253408b83050236 0xc6c6278962993f 0x327c23582130836)) (q (w 0x310c48787e912a6 0x147c2c187470a8e 0x11ae4bf8907164e 0x2d34249c2130925) (w 0x1fa40ff846b193f 0x11ae4b3897f121e 0x256c4b2848506ed 0x1de410a8bed137a)))))) (q (q (q (q (q (w 0x195c206853f0a6e 0x1d1c1928963042a 0x3cc3e98821075e 0x37c436881ff01d6) (w 0xdb2242c0f1128e 0x1de42358485065e 0x2c9c48788310aae 0x13c21f890711aa)) (q (w 0x25fc48285650aba 0x310c28f875b0b06 0x1eec1588e8088d7 0x23ec1818837079a) (w 0xddc1c285c7041e 0x1f5c73f8445104e 0x243c3f4883101a2 0x151c25b891911aa))) (q (q (w 0x241c59387470a8a 0x20843ee88ef0faa 0x15942ae804f0fa6 0x1d6c2c1897f120a) (w 0x28e2158cc430a3e 0xac409344858696 0x15942ae804f03fe 0x1d6c2c1897f120a)) (q (w 0x28d2158cc430a3e 0x332e19285c78696 0xc7c10a8cdb8712 0x1fa415883050642) (w 0x12143a38799121e 0x336c18d448592fe 0x1fa424282130836 0x160c3a38547121e)))) (q (q (q (w 0x25fc4838b270a3e 0x2d343628492890b 0x1d6c3a384850602 0x1fa448281ff0a3e) (w 0x2fc2242c97f121e 0x7d40ab834b0b6a 0x98c65889bc8927 0x1064249806306ee)) (q (w 0x25fc48788310b06 0x8545c4864911de 0x1e644bf890711aa 0xebc1a589788927) (w 0x124c07889bd9996 0x3ac07987d31042 0x157402780e5000a 0x160c4bf89050aca))) (q (q (w 0x310c08b851f0eb6 0x1c2249c1ff090a 0xa4c05ec263017a 0x1eea149c1ff0516) (w 0xa4c1cf83c70f1e 0x134c6b184db09ba 0x136e0ff87d510ce 0xc7426d84131751)) (q (w 0x1e643a38215083a 0xa4c18e4b898602 0xf1c41b80a5041e 0x12c46b18e450792) (w 0x220c5f0841f091a 0x3cc3ea87f1000a 0xc0436281ff01d6 0x83c56b47f18a3e))))) (q (q (q (q (w 0x1e143d448838602 0x97411d838511f6 0xc741c4839f0516 0x1b145c482751106) (w 0x124c6af8301039e 0x222c47b881510ce 0x3cc07580050faa 0x1d1c235848501e2)) (q (w 0x20c442f82c903fe 0x2e3448787f30fd2 0x15942ae804f1232 0x1d6c2c1897f120a) (w 0xf7c3cc8c430a3e 0xac2235c02d1046 0x85420d8321060a 0x147c2a3890f0fd2))) (q (q (w 0x160c4bf8907164e 0x313c18f44858e8e 0x84c15883050927 0x25fc3a3890f0fd2) (w 0x1e6455684851552 0xac4627831a8563 0x243c3f484851552 0x327c4bf8aad0f32)) (q (w 0x25fc48787e903fe 0xd2c51942b1955a 0x220a5c4c961090b 0x11a42dd4883842a) (w 0x18c11d815709b6 0xe7c145826304ba 0x9d40e78883063a 0x219c5c48d5f0602)))) (q (q (q (w 0x222c47b8b83102a 0x3ac00289870faa 0xac407280f101e6 0xb42358aad12c2) (w 0x1de43cc882307be 0x7fc2ab87470a6e 0x1fa4418885f022e 0x13c48c890f0fe6)) (q (w 0x25fc48285650aba 0x310c28f875b0b06 0xb41648c84805b 0xb261a58a3e8563) (w 0x1b0c3de846b92da 0x2fc63c6889a9047 0x25fc48787e9193d 0xb41b58822989f))) (q (q (w 0x2324053806086d7 0x66c0d08165011e 0x8ec26d806d128a 0x98c12e80630466) (w 0xf7c0e7839f0516 0x26bc4c7836b03ea 0xe243de8ab312da 0x219c13a8883063a)) (q (w 0x1f5444588f7102a 0x39407880f3000a 0x357c180811d189e 0xb41588e711046) (w 0x24642ae843f009e 0x20c43f487f30aca 0x243c482811710be 0x1d6c3a3897f1886))))))) (q (q (q (q (q (q (w 0xb60ff85830a3e 0xccc1cf828b04b9 0x1f0c016408f8782 0x143c00d80b4805b) (w 0x18e40dc85050a32 0x110420f40a78942 0x22fc460883910fe 0x80213ac4b70be6)) (q (w 0xac622084451086 0x2aa44b18e111501 0x2aa44b1898903d2 0x136e0f48e1086d7) (w 0x226a248c4911d0d 0xb622efc5ed0bbe 0x1ab433142d985be 0x1c412f48158dae))) (q (q (w 0x1f5441b82d9055a 0x2ce474842ad83fe 0x292c4aa8a45149e 0x16fe24685be9047) (w 0x7fc5af82ad04b9 0x151c25b87d69073 0x84c5a648678a8a 0xc2c2a0487f81e6)) (q (w 0x2f60ff80bc8617 0x62a460c17b07cd 0x171c4b14c4f83a2 0x205452245c7949a) (w 0x327e0078096902b 0xc941c486c918f9 0x111c41346c98dae 0x4840024827881e)))) (q (q (q (w 0x103c41384990ac6 0x3622665c0eb0a3e 0x180c6654cdb8b6a 0x7744b74ccb8c0e) (w 0x357e0248e729a5f 0x158c026804704bd 0x33247354d5f9abe 0x1b242e34d898932)) (q (w 0x11ae2358a569c0f 0x381e2a3840d1c0e 0x266c4d48e8b12dd 0x1e4c4de8a8692df) (w 0x18e46a7850f0a0a 0x261a2e3c1dd0b8e 0x26f65548a4b1d16 0x25544a382a912c5))) (q (q (w 0x14dc4b789bd0b8e 0x11ac07880e50aae 0x147c2fd86091c0e 0x1f5447642a98bea) (w 0x332420d830501a2 0x8542a285470642 0x18043028d8881a3 0x32cc6af80d1000a)) (q (w 0x1de43e282a9042a 0x160c28f875b0e8e 0x1fa4418802d03fe 0x241c46a8b27121e) (w 0x3464bf89050aca 0xaa610783970635 0x22fc2b1811d0f9d 0x171e25b85f304ea))))) (q (q (q (q (w 0x220c069c11d01a5 0x217c486838d02fe 0x1d6c48286c510fe 0x1514180831f13ae) (w 0x2c9c28f85830e8e 0x243c3f48b4d120e 0x17ec2e348ed92fe 0x15142a385c911da)) (q (w 0x21fc2b28907164e 0x2414362890f0fd2 0xc044eb87470eb6 0x23b628f858312fe) (w 0x25be19d823b1ac5 0x48c3038ccb0ac6 0x26f607583010a3e 0x2b5c1e3878f1069))) (q (q (w 0xc66180820f0632 0x8ec72287b90ce1 0x9cc05282929997 0xe1447d8375073e) (w 0xc6418e82739996 0x58424c840f0962 0x73c3f886010c0a 0x1b145c68565137a)) (q (w 0x14078851f0602 0x20043e788651022 0x3ac3e987ef001a 0x1edc294429383fe) (w 0xdd619d83390476 0xdd42ad846d04e5 0x73c0b08319063a 0x17cc2df84b30c12)))) (q (q (q (w 0x1f1414985410b8a 0x2c9c3f9883110be 0x24344498b8d120e 0x1d1c3ad89050d8a) (w 0x204400288c301e2 0x3440087cf10ca 0x23b407587d30fde 0x243c3f4887f005a)) (q (w 0x160c4bf830113ae 0x5860ff80d10a3e 0x29320e7c55b12dd 0x17ec0b04273902a) (w 0x17142f94161805a 0x106455c42939992 0xc0436282930a82 0x230c07882150a3e))) (q (q (w 0x39aa18cc1ff000a 0xc642fc85f70bca 0x2d3407580050faa 0x1b144eb8161042a) (w 0x1d1c068830110fe 0x7fc2c1851f0eb6 0x243c3f48905005a 0x25fc48388d5164e)) (q (w 0x29145c18cda81a3 0x5864aa897b1496 0x11ba068c7bd01a1 0x19c218cc44700ce) (w 0x302c4b045298476 0x17e62fd802c8bef 0x39f420f88811039 0x158c023804d08e2)))))) (q (q (q (q (q (w 0x11e00084d909aa 0x19c73e804d0ac5 0x210c5e1881d088e 0x2832023c001008e) (w 0x1364a88a0b0696 0x125a20fc7370cb5 0xb8c49247f181d2 0x13440584029023)) (q (w 0x205606887c5009b 0xac440ec7b711f5 0x47418485630672 0x105430284990fba) (w 0x28346ce85b51426 0x254450f80470f8a 0x17d40ff875b1432 0x1594487883110be))) (q (q (w 0x17244868893120a 0x1d1c2a28547096e 0x241c593851f0b06 0x1a6432d42b192fe) (w 0x220608e8c9090ff 0x293240ec309103a 0x23b65aa87a50dae 0x97c22683310ac5)) (q (w 0x1f7401884150052 0x147c100881d11f6 0x97a4b7c6050aca 0x33043ee80310052) (w 0x25bc3c288ec937b 0x126444289bd0476 0x147c0238843107e 0x23b6302856503fe)))) (q (q (q (w 0x23b4082c10512cd 0x217c3ad82b10f8a 0x224c482890f1062 0x151c25b85c9121a) (w 0x147c2c187470a8a 0xac64bf8907164e 0xa2c16f81d1030d 0xc4014802b04c6)) (q (w 0x58c3e287dd1ad2 0x8044b7881d0f1e 0x20044de82350476 0x210424c8813110a) (w 0x18144198843107e 0x18241588acb008e 0x15142a385c9096e 0x160c28f875b0e8e))) (q (q (w 0x201c418885f03fe 0x15944838b27121e 0x25fc4868893120a 0xbc4138d628057) (w 0xac60128472808f 0x8e441fc0491cf9 0x8e441f85629083 0x206640c87d3024a)) (q (w 0x21fa41fc40f0899 0x287457c887f8c8a 0x128414248ed9436 0xf4625083d0850b) (w 0x2f5a374c4a10dd1 0x12841d0496f8942 0x2ae62508c888743 0x52565c4a11795))))) (q (q (q (q (w 0x128414e40158942 0xba625082e8853b 0x7a00dc4a10035 0x128467a401f8942) (w 0x2f0e2508d0695f3 0x3452043c4a1010d 0x12846564bcb8942 0x64e250819297af)) (q (w 0x37a24efc4a113bd 0x12846c54c0b8942 0xae625082b89913 0x2fca52cc4a114b1) (w 0xa2417244a18942 0xc1c40d8cb905b2 0x275c6af88411cce 0x20644428047104e))) (q (q (w 0x243c418885f0a3e 0x11e01789050aca 0x804444883f1085 0x4140238009103a) (w 0x24140ff851f11da 0x1804206890f10be 0x25fc015855b0c0a 0x11e3a3875b0b06)) (q (w 0x284c158c4b30561 0x125c2da88331282 0x254450f8a0d1b3a 0x32c3cc81ff1432) (w 0xc941b5483f824a 0x3764259846d06d7 0x20fc08284971066 0x1d6c2b180cb024a)))) (q (q (q (w 0x24142b285f503fe 0xac3e2890d1126 0xb4302860101a2 0x25fc4838b270a82) (w 0x147c12b8799102a 0x23ea24bc5830e8e 0xac407a483f860e 0x7fc18c87f11066)) (q (w 0x3bc6ec836a8563 0x32e4144883686d7 0x210473383071036 0x358c44289d71abe) (w 0x1d6c158836b1032 0x243c418885f03fe 0x243444989050aca 0x2c9c2a086050c02))) (q (q (w 0x1d1c28f897f120e 0x41424b855b0b06 0x1e6440a802b0f8a 0xa2612b802d01a2) (w 0x11cc12d82590fed 0x20f4444839d089a 0x12fc25e84b310d6 0xdd411a83c70402)) (q (w 0x3304440881d1066 0xa2400480e9019a 0x24140ff875b020a 0x224c487885f1216) (w 0x34401587c5121a 0x2c9c2a086050c02 0x1e6440a897f120e 0x156c2c187470a3e)))))))) (q (q (q (q (q (q (q (w 0x33612b802d092e 0x284c15887b51101 0x287c5068d9d0b6a 0x15040668a1912a2) (w 0x160c3ad87470a3e 0x2c9c487885f0bea 0x25fc4868893120e 0x1f1406888150056)) (q (w 0xb430286010f32 0x211416c40cd84ae 0x7fc3ea807104b6 0xb641458c4e80e3) (w 0x23ec3c78163055a 0x33140388e7d0662 0x205c00688010faa 0xa5a100c1ff0f9e))) (q (q (w 0x29441d80bd0302 0x1edc19b823504b2 0x20c442f88fb0f1e 0x2f60ff87db0fe6) (w 0x9741068cc304e5 0x7420c0c2ff0662 0xa3c052818b0176 0x98c1308ad7046a)) (q (w 0x23ec05e878f02c6 0x12e425d82010302 0x41424c84b1081e 0x201c418885f0e8e) (w 0x14fc20680e50fe6 0x32c00688010fba 0xe1447681ff005e 0x20643ee87ef1026)))) (q (q (q (w 0x158c06581251282 0x334206802f008e 0x7fc2c1875b0a3e 0x24142b2890f1062) (w 0x2054304802b12fe 0x18043cc87c501a2 0x3612b802d0c0a 0x73c19b87b90a51)) (q (w 0x9cc1d4832d05fe 0x103c038825d041a 0x3943e281050932 0x26f420686050c02) (w 0x247c3e788171cfa 0x160c4828565171a 0x1d6c42f8cc103fe 0xac017800d0476))) (q (q (w 0x243c418802d01a2 0x95c3cc881512fe 0x103c66d8a12808f 0x254450f8b810932) (w 0x7fc4de80471432 0x1f1406888310bea 0x217c01686050c02 0x3411d891f121e)) (q (w 0x25fc4828565171a 0x160c3ad8257102a 0x1fc40828a1e808f 0x11c2a0887b01ea) (w 0x3411d8cc1123e 0x147c01587c50c0a 0xb42c1875b0e8e 0x20c442f81ff01a2))))) (q (q (q (q (w 0x15944838b27121e 0x20544bf8905171a 0xb42fd82570f32 0xc1c13b400d84ae) (w 0x11e12b85f88057 0x2960ff80cb024d 0x28944b6835714ad 0x3412b80d10f7a)) (q (w 0x2ee3c5883e801b 0x2c5c4b081e31291 0x32e00a88f4817b 0x292a006c7c50019) (w 0x3364b08a1906ae 0x13207ac601110d 0x3d2026c25701a2 0x33042b1823b09b2))) (q (q (w 0x1d6c28f8009023a 0x35a2004c1ff0b06 0xc1c19a82110792 0x4944eb82391abe) (w 0x181444d87d501eb 0x106c20c80090c02 0x2c9c2b28bed0a82 0x241c482885f1062)) (q (w 0x147c0268805121e 0xb42c1875b0e8e 0x26006825703fe 0x1fc2082c7f10a8d) (w 0x34406640f581ea 0x378a066c257008e 0x1e4c26285c10a02 0xd5c31c86370f5a)))) (q (q (q (w 0x2bfc1d480cd16aa 0x17d43bc85570a6e 0x11c0168609017a 0x96466440cd84ae) (w 0xac43f88cc11066 0x2fbc18c847311c2 0x18e42da84f51426 0x33450c89511b3a)) (q (w 0x3443ad8747017a 0x1ef432485f503fe 0x243c42f80090b8a 0x224c48388d5164e) (w 0x160c0268805121a 0x18143048047001a 0x32066c257005a 0x18244cd81dd1252))) (q (q (w 0x292c12b8955005a 0x20ca093c047019a 0x1ef40ff875b01ea 0x20c442f80090b8a) (w 0x11c4828565121e 0x151c12b802d0c0a 0x241c593851f024e 0x160c006804d100a)) (q (w 0x376424a402d8e8e 0x151c072802d0bde 0x3345068a57024e 0x20144838b2711aa) (w 0x1d1c28f8009009a 0x3412b80d10b06 0x7c46640098f7a 0x1f14004400d802a)))))) (q (q (q (q (q (w 0xb600f88c88013 0x142c2808c0b002a 0x1363ed8c70808f 0x5400f801b119d) (w 0x3441108008819b 0x3464a7800984ae 0x275a07ac43f0ac5 0x135423641278602)) (q (w 0x2c44655416389b2 0x21435d8aee8303 0x7c00d80ca839f 0x5400f88988197) (w 0x8060ed8b4283a3 0x6e2110c6410ca1 0x2c609680b1036a 0xb600a801b0059))) (q (q (w 0x290a0dac5b512e1 0x198a12dc5b5010a 0x158a139c6af0dae 0x16d40e74277888e) (w 0xa263208652839f 0xab64a380f112a1 0x261a13bc12504ed 0x3602158cb851a5e)) (q (w 0x2d844ba42ff8d76 0xb9c17782848663 0xdd635d827106d7 0x80610081d31335) (w 0x25ea1cec1e31331 0x317a226c1f503d2 0xf6414244978b6a 0xb541f343d987b6)))) (q (q (q (w 0x29607980a48963 0x1e9c38a82c51595 0x12e636e850d1c2a 0x5400f801b0041) (w 0x12fe14f87ac8977 0x1c4a0b2c1650571 0x41226ac5150d76 0x1d1c28f8441104e)) (q (w 0x249a082c5e10b06 0x74226cc1e903e6 0x170661381d18036 0xa12006c01b0019) (w 0x1b4432843cf879e 0xe761ce8a328b8b 0x17e64a880091151 0xc2e3f887dd0615))) (q (q (w 0xc2a0b2c12902c9 0xf3a185c0ef01d2 0x1f0c52543cf87a6 0x1e2e3e18a1887a7) (w 0x17e60048b010bf1 0x11ba121c2b70485 0x1ede20a8547004a 0x38e20b2c1dd02c9)) (q (w 0x2c9c3db47b9882a 0x1ede4868893120e 0x17e23f7c38500f5 0x75c2fb45f98f8a) (w 0x14dc15689611292 0x141431c45f7862a 0x243e28b308fef 0x26fc4ef8a4e9003))))) (q (q (q (q (w 0x204e3e286c312f6 0x353c35786d7083d 0x20664b68963102b 0x1bea40dc7c312c1) (w 0x7a40da481d8a06 0x1ee43ee87ee907b 0xab23f7c4150826 0x378a41fc5371cea)) (q (w 0xd8452548418c1a 0x6d41b08a449087 0x378a0dac2b11086 0x184c306819f099a) (w 0x25b441f8df1075e 0x25844a48955055a 0x1ea0cfc0e5036a 0x38b473241b58c82))) (q (q (w 0x7646f88c27006a 0xd61d781db0b6a 0x11b43ee84b30931 0x243444987b90f6e) (w 0xc432587d683b3 0x16d62a38321096e 0xcc4325ce1113f9 0x3c42fb819f13ee)) (q (w 0x1de42ab81d90b6a 0x1c09383150012 0x28ac59387e9065e 0x17d43e187bd0f8a) (w 0x1ebc43186050c02 0x45c44089070a3e 0xc043da83390ab6 0x3804487885f0eb6)))) (q (q (q (w 0x17e43a385831002 0x282401a89fc83b3 0x25d40b080d1132a 0x394078819f13ee) (w 0x7642a085450f72 0x1ed44408339022e 0x155c2fa86010c0a 0xc54004875b0ef2)) (q (w 0x1c28f81270602 0x28ac4838b27065e 0x160c700890f10be 0x1f1440085f90e8e) (w 0x1eea01ac7c30f7a 0x20da0b0cbd30486 0x8640b083c9078e 0x293432786570e42))) (q (q (w 0x1b0c40986d10dae 0x1f4c41083610f8a 0x1d6c079853f0faa 0x111448c88d50012) (w 0x15ac4838b27020a 0x147c09389050aca 0x1c01a8c43023a 0x3804487885f065e)) (q (w 0x20042fc87470b06 0x18341f08de283b3 0xab44b685f70c26 0xc544b0894912aa) (w 0xcc65e583f88487 0x1b7c0cd83d102ce 0x28244ba83af1be2 0x7644d9899513e2))))))) (q (q (q (q (q (q (w 0x151c07282430562 0x389422281050fde 0x243ad87790aae 0x1c28f81270602) (w 0x28ac4838b27065e 0x1ef43e2890f10be 0x24142b2856b0f86 0x4742c187471c02)) (q (w 0x20042fc80351886 0xc54078819e820b 0x9c41b08df4833f 0x2e449d82f70d76) (w 0x208c0c18185017a 0x134c2f980730466 0x1fb45e9823f056a 0x1ec441b888b1186))) (q (q (w 0x1f743ea87cf0f1a 0xe2414788630056 0x103425b820d0062 0x151c190831f0b6a) (w 0xc0428f8557033e 0x10fc593832f000e 0x27dc0ed8e1080e7 0x3444ca89f113fa)) (q (w 0x1d6c3bc810500e6 0x241c28f81270012 0x217c51587f30fd2 0x1f0c3de87c5121e) (w 0x380448285650ad6 0x47408b85830e8e 0x20042fc80351886 0x27f426d89f680e7)))) (q (q (q (w 0x2f840cf897501a2 0x1cc2a0854501e2 0xd42b58c43022e 0x28ac3e287bd0f86) (w 0x241442f8b270aca 0x49c003890f120e 0x200419783011c02 0x1de428f85570bf2)) (q (w 0x242c1875b0e8e 0x38043628904806b 0xd2467040738602 0x280c2fc80731472) (w 0x1d6c2c18009006a 0x2ff2004c51f0e8e 0x19f201accab163e 0x1f0456740738da6))) (q (q (w 0x142c21284828173 0x1064046818c81a3 0x2f6c6b8408d8bde 0x286c45388e0820b) (w 0x6161118c02824f 0x4a6094812d14e9 0x3d2096c6f50cf1 0x184c4e040f58aca)) (q (w 0x67e20c8832831b 0x1c420ecc6130fed 0x6045f642238dee 0x1abc32e41818a3e) (w 0x1b9414242438dae 0x109621f856684e3 0x2fb40b180251ca1 0x224c5be856b08de))))) (q (q (q (q (w 0x49446988d90aca 0x35ec47f8653023a 0x1d3c28f8641088a 0x34dc32941638826) (w 0x1d3c6c244b78e9e 0x11b43758bb889a7 0xce229fc445181a 0x90445c45b590b2)) (q (w 0x2dd42a045f78896 0x1b163a78cd48bf3 0x1b4e4bb83af1419 0xa144e086f709a9) (w 0x1e543c986dd06d6 0x2e744f387a90f5a 0x27023d7c6bb0a2a 0x2c4413b47b182d2))) (q (q (w 0x151a3dbc51f17da 0x111c62a47d78052 0x10da3f7c76904ee 0x197426187f3844e) (w 0x1acc3d287370cb6 0x22f44908af48d67 0x1bb42ae88b717b6 0x17e2400c4490c0a)) (q (w 0x104c320853f0da2 0x22ac44888a5171a 0x25aa29fc51f17da 0xd7400482571676) (w 0x13d431f86ca8bf3 0x26d4389812d087e 0x25bc1b584a10dea 0x1b2e3b586b9074e)))) (q (q (q (w 0x1e5414284a10259 0x2cec4a844a18e6e 0x17e62fc800904ae 0x2cf2409c7c71431) (w 0x32ac47f88b3164e 0x104c2c087530a3e 0xc5c32948238c82 0x2c9c46a88630a8e)) (q (w 0x86c5b843178ea6 0x210e21f855c907f 0x2116280850b1381 0x2632435c4471c2d) (w 0x20f607280f1107a 0x36ca442c0090171 0x14144e048878ea6 0x279c15c863902d2))) (q (q (w 0x2952444c1e91a06 0x172a442c009110a 0x241ef88e184ae 0x143c31e4885910a) (w 0x183430989c111db 0x143438a48fb8c6e 0x247e3e0895491ff 0x247a493c5b31695)) (q (w 0x25b2494c88506ce 0x25c6442893b86ce 0x25c24bbcb651c6d 0x1da451b49299252) (w 0x2f744dc49718eca 0x1efc525497f95e2 0x17c44a349bd8f82 0x28e628286fa93af)))))) (q (q (q (q (q (w 0x221644283631251 0x258a494c36712c5 0x112470b4aef86ca 0x9c23744498896) (w 0xe2c42f889115ae 0x221c45788ab071e 0xc043a98b710a8e 0xe3e4bb8858804f)) (q (w 0xc8443380310a8d 0x25de3a98b65164e 0x151256bc5db104d 0x2c9c71b8547033e) (w 0x9d20cfc75316ca 0x151c2a285630062 0x2c9c5ed8e370642 0xce442c885d16ca))) (q (q (w 0x9d618087530a3e 0x2b4a41fc41b107d 0x18244d649f593ea 0x2ddc394832295e3) (w 0x67c2da43238ea6 0x147c30286010782 0x28f466e85b58602 0x26b40a4888895ff)) (q (w 0x26340f486370c12 0x25ac2fc80e501e2 0x2c460048ab10bea 0x2cf6004834f12d5) (w 0x17e42ab8b1115fe 0x2453988850f32 0x2c4644489ac95ff 0x26341a78a3d0246)))) (q (q (q (w 0x17d400480e501e2 0x2dac1914b43822e 0x1f7420d821b0a8e 0x181c090811b0932) (w 0x26b41c8808d0c06 0x7cc0ee898d1286 0x1d4c28f81bd03d2 0x11b2046c00914e6)) (q (w 0x37ac31c8b0b09ea 0x22ac1c88891131a 0x2ac43a98547110e 0xc8e58586368243) (w 0x48c4d681210826 0x23459e8a3d0602 0x238457f855b1686 0x25ac2fc851f1562))) (q (q (w 0x19ca046c5f50012 0x232090c2410896 0xd3c51e408d8bf6 0x2b4c45d885f126e) (w 0x25ac2fc808d0ec2 0x73c54442418012 0x309a0e7c40d0826 0x112e5588a891616)) (q (w 0x2412b82410b95 0x126403d88b28483 0x190422288010ad6 0x12bc36e89df1586) (w 0x764444860d1382 0xf0409289ad000a 0xd3c51e83010246 0x29cc3a9851f0ec2))))) (q (q (q (q (w 0x2214072808d13ce 0x2a24078898d03d2 0x2ac41208117107a 0x172c00485f912d6) (w 0x582301c00904ae 0x1b441de84d30e42 0x1f6c3d6883b1042 0xe2c42f89190fa6)) (q (w 0x229410c821b0712 0x151c5b88887115e 0x5861e083010ea6 0x8666a1860d1381) (w 0x2a24585844b1bd6 0x77453981610826 0x221a0b0cab112d6 0x5844c68391039e))) (q (q (w 0x48c092811d135a 0x1d841a78a3d0602 0x22142fc82570a3e 0x24558808d12d6) (w 0x95c2e586030482 0x95c5bc408d8012 0x9d2046c08d0012 0x5863b486010782)) (q (w 0x2bc20e7c00916cd 0x73c4b5424183ba 0x143c67841cf8012 0x18e413ac1d91a9e) (w 0x18244d680091576 0x2412080090bea 0x22144b5808d1562 0x77419142418012)))) (q (q (q (w 0x27d2191cab112d6 0xef618087690782 0x353c38a879506d5 0x279c35786d704ea) (w 0xc8c22582188c07 0x25ac0ee8a891616 0x77430142199562 0x2ac41de8123135a)) (q (w 0x2aec12081cf12d6 0x2444285f9011a 0x60e0c18d82811b 0x2412b808d0b95) (w 0xdac272408d8f8e 0xfaa0e7c3a712de 0x1b5c0e7829106d6 0x2342e541cf8d5e))) (q (q (w 0xa12046c00904ae 0xd0439f8311025a 0x1e92120c77307b2 0xc8e3718423083e) (w 0x9e21d3c7931b89 0x16d40b043bd851e 0xfae1b3895282c3 0x1dac4da896f15f1)) (q (w 0xd9c4a6894712ca 0x158c655843f0d72 0x147c49b885d17b6 0xd441f580f10ec2) (w 0x6641da8c9e883f 0x1e4c0b487a91a8a 0x75c0ec8dc91bc6 0xd9c4b089471292))))))))) (q (q (q (q (q (q (q (q (w 0x4940028499095e 0x3c4072841f022e 0x181430485f503fe 0x22141a883eb0c02) (w 0x107e04685f90bf6 0x25844a38deb1291 0x2420f8b0b06ce 0x17d42fc80f1011a)) (q (w 0x28da20fc6090bf6 0x16dc31d45b586a6 0x378c3658cee8c0f 0x38b436b86dd1252) (w 0x18ee4a689df0da2 0x12cc334807b1065 0x2f542a0846d15ea 0x2c9c44888bd1242))) (q (q (w 0x22cc45b8bdb10be 0x1114400856b1176 0x1d4c28f863b12ca 0x7640ff80e50f32) (w 0x251c4b0894903ae 0xf044fa812306ce 0xfac3b08301083e 0x3c4442808d06a2)) (q (w 0x104c40c407b8bf2 0xd9c3cc807b081a 0x256a03dc885011a 0x25240eb807b124e) (w 0x48c1b38961128e 0xfac18083c113ea 0x3c43b0808d06a2 0x28da03dc41f0bf2)))) (q (q (q (w 0x1f1c03d441f86a2 0x11b427d806e80f7 0x223c3f6849908de 0x20fc0cf87cf0fba) (w 0xc040ff87b9004e 0x49408e855b004f 0x147c302860102c2 0x22143cc85f904ae)) (q (w 0x1be0ff807b0ec2 0x218c3dd866917a9 0x2f6c3c6885f1242 0x15ac01388bb1166) (w 0x2320b0c4451002 0x1bc1f544fb86ce 0x1a037c08d06a2 0xe2457c463b86a2))) (q (q (w 0x9c3dc843f110e 0x9e180894d0f32 0x104c334c7dd0709 0x1d4c4438dd5082a) (w 0x2da40ec8de28d97 0xe241c8894703ae 0x170e2e1878d0d96 0x17cc01887cf117d)) (q (w 0x38dc19085470a8a 0x22ec45987e9164e 0x9c24684410ad6 0x147c4b2876b0b86) (w 0x22143cc875304ae 0x23435c896100f6 0xc044fa811d024a 0xf0470489490ec2))))) (q (q (q (q (w 0x49408e81610bf2 0xfac18083c113ea 0x1d4c12b851f06a2 0x1ec3b087990bf2) (w 0x13ec442808d0c76 0x14546fe402780de 0x90c436843c8063 0x1b34240826b04de)) (q (w 0x67a037c5151486 0x15ac4598977036a 0x49408e806f087e 0x2594400803113ea) (w 0xc041e087310ed6 0x256c1f586b90f06 0x14dc1a889611616 0x17e43a980090a3e))) (q (q (w 0x18ec03d87610f32 0x9c27d8885011a 0x28cc3e58a2c804f 0x1ae420f83510ed6) (w 0x5862d9803080f7 0x122c233826f0e25 0x22cc5938547081a 0x1bc21f81610aba)) (q (w 0x14542d987830e62 0x19945198a2d0d72 0x147c2ab853700f6 0x1ee1a887610ea6) (w 0x2592013c7c7004d 0x2354362416186ce 0x208c4598785033f 0x104c3b2851f1956)))) (q (q (q (w 0x1e1436241b58c82 0x256a135c8d5062e 0x2c2c3c183670d7a 0x1904209826a84df) (w 0xc5e3bc88e084d7 0x10721f5c2050485 0x212c20d841f971a 0x1904724832117f2)) (q (w 0x12361808753042a 0x158227dc2131105 0x342c03845c397d6 0x2b34724825f083a) (w 0x17ce11d8301042a 0x1572090c1250241 0x2b542b28b8d1996 0x104c5b7463b8ec2))) (q (q (w 0x2f32362c753042a 0x212c3c68565104e 0x147c18f88870d96 0x151a365c7610ea6) (w 0x2df45e6854515ae 0x147c42588530aca 0x217c01584fa8e7f 0x1572015c8af114a)) (q (w 0x1e3c413872d17b6 0x15142a3839f0bb6 0xe14432802b17c6 0xa3c10987dd0f9e) (w 0x494365873f0642 0x17ec3b08753023a 0xa3e28f83010d8a 0x1fa418f83bd0641)))))) (q (q (q (q (q (w 0x17a41e383c91176 0xa3c62589f515a6 0x17ec18087610ea6 0x84c334802a851f) (w 0x22bc3f4831f0642 0xebc57c402b8602 0x2f345f1843f128e 0x212c429856516fa)) (q (w 0xe164b2894d0a3e 0xc84015821310cd 0x47409283851c42 0x1d843a981ff0a3e) (w 0x1e0c58585cb0602 0x25943b5895b0d4e 0x197a1c2c77906ca 0x258c106840d0e6e))) (q (q (w 0x388419085470f52 0x251c3f48b27075e 0x2b4c2f488bb1166 0x1d4c28f83851896) (w 0x2c2c2fd83010ec2 0x1dac4ad86a70f06 0xe163bc836512ca 0x2be42eb8c391bc5)) (q (w 0x25340cd87a907c2 0x7544b2839f875e 0x16cc29b81231292 0x1dac4ad86a70f06) (w 0xc5415680e512ca 0x25240ea839e877b 0xab41de89f50796 0x16cc2fd838501ca)))) (q (q (q (w 0x256c35387831616 0xc043b083150a6e 0xd944b2876b0ef2 0x188c2de8142870b) (w 0x11a43b585570a6e 0x1be43c08678877b 0xa146f18b4903f6 0x1cdc3c98795099a)) (q (w 0x37c43d48e2d0342 0xebc1de896103de 0x253418a80e5055a 0xe141b289650ed6) (w 0x8e42238672877b 0x8cc21f8672888f 0x378a2ebc6790cee 0x1b9437182850df2))) (q (q (w 0x1ea43d687930f2a 0x1a6c32285d7129a 0x25943b586c512c6 0xf722edc51f0602) (w 0xc7c165884b01ea 0x175c2ed83891572 0x1dac4a687610ea6 0x1b144b186450d36)) (q (w 0x3d64b2851f0602 0xb2e27384e10c71 0x8b40078d1f1caa 0x103432d865f0dca) (w 0x49401580bd0a8e 0x1e0c07a811d0246 0x258c4b0869b0c8a 0xe141de86c5051e))))) (q (q (q (q (w 0x1e6428f89650ed6 0x1d4c18a81ff062e 0x172c180832f0ec2 0xc7207ac3650ef2) (w 0x39141e384fb011e 0xc0442f88310fd2 0x258c18a89e2811f 0x3cc3a987610be6)) (q (w 0x3ac28f83010242 0x1c45be87d6870b 0xc8412e825f10a6 0x20ac72283c709f6) (w 0x1d4c0ff897710b2 0x1c6246823b0602 0x2c2c4b080bd0c6d 0x170c2fa85fb0c12))) (q (q (w 0x1de41c28071023a 0x147c18081210ec2 0x278c4b143858476 0x18ec4698e4b077b) (w 0xd9407a8385088a 0xc5c3bc851f0b96 0x1a9c5e040f5862a 0x219468643858ed6)) (q (w 0x2b4c3e783c71166 0x1d4c28f844713ea 0x3cc07883010ec2 0xf76209821501d6) (w 0x1e4c5b486a110f9 0x2f3a27dc7a90e6e 0x223c4298e1916fa 0x13ec1c48911063a)))) (q (q (q (w 0x85420983dd024a 0xc043a987990a3e 0xe14522831713e2 0x293227dc5fb149e) (w 0xc5427d85db93c6 0x16dc0a144fb862e 0x293c3b584fb1496 0x1a6c2db87828287)) (q (w 0x1b141478a4d1496 0x29143b583010a3e 0x1e640a18a4f070a 0x30720a1c31713e2) (w 0x1e0c4628a770e6a 0x55c358807700fa 0x15042dc8a4d081a 0x2b442f28a450be6))) (q (q (w 0x80445788bb1736 0x45c091808f1336 0x1d4c18a85fb0b86 0x39411d89550ec2) (w 0x2194078897b000a 0x4840ff80f30f9e 0x3ac28f830113e2 0x11142858a448403)) (q (w 0x22ec306856b150e 0x170c091808f1336 0x18dc0fd863d0bea 0x8045258b830b6e) (w 0x3ac4bd87cf10ca 0x1d4c3cc80f101e6 0x147c18081210ec2 0x7fc4aa81430476))))))) (q (q (q (q (q (q (w 0x23e18b80f513e2 0x474038873f0925 0x1d4c0ff85fb0b86 0x147c18081210ec2) (w 0x8062468a4d0476 0x15142a3817f0b8d 0x2c9c3ec8bdb063e 0x216442e860116ca)) (q (w 0xc08e8cc10b86 0xc043b087530a3e 0x7ec3068a868007 0x7741c483d70c6e) (w 0x30d4425899b063e 0xc03884450c76 0x12341008a4b0b6e 0x50c090823b011e))) (q (q (w 0xc0407a895513e2 0x7fc18b87990a3e 0x254a001c7610ea6 0xe145164071869a) (w 0x13f4637408f946e 0x1a843558ab481eb 0x8061b280708287 0xd4c51343178006)) (q (w 0xc5c27dc9550927 0x20c420f40038006 0x85432888db11a6 0x254218bc3010c82) (w 0x171e1b2841f86b2 0x2fbc47446518006 0x49a334c4691436 0x2832093ca1b0e9e)))) (q (q (q (w 0x1cb64aa86cb86be 0x2f8a001c0030ca2 0x19463a980f116da 0x1c52005c00b1a3d) (w 0x197423e8dbb05e6 0x1a9c36b86450cb6 0x1b143948b768e7f 0x1f5e35387ca8d8b)) (q (w 0x1d4c10a84130d89 0xff61fe87b88d8b 0x196c32e83ad1b75 0xc6a3ecc6d718ba) (w 0x27d23f6c7e90a96 0x240240cc6090796 0x1eb43f488d50da2 0x147c2b088bb1166))) (q (q (w 0x1fa418d48218ec2 0x208456983891176 0x2402411c2150ec2 0x1f2a41ec31b07ca) (w 0x2f642ec47cb8d62 0x104c26948638c1a 0x21961b2896689a7 0x2942335c7650cd5)) (q (w 0xe001886590ca 0x187a22fc75308bd 0x1a0c1cf48678de6 0xf2c4b2894903aa) (w 0x147c2e189f50476 0x1d8431185370f06 0x254c1b1894f0bf6 0xd9415680e5069a))))) (q (q (q (q (w 0xe7a43ec68306b2 0x1a0c1b287830c46 0xe7e0ea836512ca 0x196c5e5847d0e29) (w 0x258c36b82910706 0x48c4a4839f0d12 0x39415683af10fa 0x14dc3c185bd06b2)) (q (w 0xd8c4a786230aae 0xd344a98301129a 0x2be21c1c68306ca 0x2f341d7839f887e) (w 0x212c3288565128e 0x1de428f8e21042a 0x25341b1894f0ea6 0xd941a689530602))) (q (q (w 0xe0e00183830d06 0x25941c1873f12c5 0x14dc3c185bd06b2 0xd941b186230aae) (w 0xef21c1c0030d06 0xd644a783830d12 0x2544001836506c6 0x176a1c1c36506b2)) (q (w 0x172c2dc8a450d2a 0x1a0c3bc878306ce 0xc541c189550006 0xe0c4aa835f141a) (w 0x176e32685468707 0x2c2c2e586950779 0xd8c1ac87830ef2 0xc341838306ca)))) (q (q (q (w 0x292c2db8954877b 0x1a0c1c18783077a 0xd944b243838006 0x1a242e543bd8ed6) (w 0xc3bc83bd0e7f 0x1f644b143bd8706 0x1a0c1ac836306ca 0x36ea3ecc7310e5e)) (q (w 0x196c32e83ad0752 0x258c36b8c5d10fb 0xa441c7310e5e 0xef61de83830fb2) (w 0x8b239fc7790e7d 0x196c32e842b053e 0x1a3c52286d718ba 0x1de42e5836706be))) (q (q (w 0x2554398872f0d06 0x1dac527873f149a 0xe1c183bd0006 0x18fc3d387010bad) (w 0x2f2c41d8e590f2a 0x23541fc87db063a 0x8e407980eb0fd2 0x22cc1dc83c70792)) (q (w 0x27d42e188211176 0x1d4c28f85fb15a6 0x1c4a1c1c2150602 0x33ec5e583bd8de6) (w 0x279c3c987951382 0xebc1f087a90baf 0x147c380c651131a 0x8541a58a3d0602)))))) (q (q (q (q (q (w 0x23450383571446 0x7d4708473f8012 0x2a2439f8ab10fb3 0x15aa39fc00912d6) (w 0xe7c38ec46f0e3a 0x16ec08b815700c6 0x14dc31185fb0706 0x155c1a58cdd147a)) (q (w 0x79c072841308d2 0x1b14078898d075e 0x288c28f808d140e 0xe0e00489e706ae) (w 0x2be43c982cb1381 0xf841c18ab10f52 0x3c44c683af03ce 0x7fc28f873f0d8a))) (q (q (w 0x288c0468a0713ce 0xe0e004896b06ae 0xe7e4d681d90f61 0x22b41318cb11205) (w 0x22bc45584f91062 0x11042f28bcf0f22 0x1403188ef0e3a 0xf7408b812502ae)) (q (w 0x14dc31185fb0b76 0x104c10a87530aae 0x281c54486c501ca 0xf7628f8009011a) (w 0xf442fa8e091359 0x1c141fc86390772 0x279c6f887070dbe 0xf7455845bb875e)))) (q (q (q (w 0x3c44c681e70b76 0xe0c3518a890d8a 0x281c0ff87990a3e 0x28f41ab8a23011a) (w 0xc004896b0696 0xe0e00180091586 0x108c6dd85d70cb1 0x191436b865b0cba)) (q (w 0x2aec54483dd8d3a 0x23456183570706 0x16ee001800912d6 0x312c027811d0055) (w 0x3c45f185e90fd6 0x1a641f08e40809f 0x3c44c686450dae 0x14dc2dd8469051e))) (q (q (w 0x281c56181ff0f32 0x28f41ab8a23011a 0xe0c55d896b0696 0x13a147c0030012) (w 0x2062027c7530a3e 0xeb453145bb8246 0x19740218dbb086e 0x191436b86990cb6)) (q (w 0x5440b281ba8baf 0xb0c0fd86130292 0xf4414289c107f2 0x1b8c37287930f2a) (w 0x279c1d78df10f52 0x80c22f416583ea 0x1ea41548785106e 0x22cc1e383c90fd2))))) (q (q (q (q (w 0x147c2b089f51176 0xfe20ddc0f10602 0xf4414281b90586 0x367437287950292) (w 0x6ec2fa87ad0f52 0x1b8c67841bb83ea 0x1ee43d687a909a2 0xac2a285470bc2)) (q (w 0x147c0dd8125023a 0x2634078875313ce 0xc042dd89ad02ca 0xd2c51e855719ba) (w 0xae1ab8a231576 0x6ee19c87b515a5 0x209c3dc86050ad5 0x15142f081bb023a))) (q (q (w 0x2b542b28b7d04ee 0x221c18f884b10a6 0x2634078802b0712 0x26b4015c21902ca) (w 0x2aec1478ab10b76 0x281c0ff851f0706 0x1d4c2ab8cdd011a 0x28f41ab8a230602)) (q (w 0xc004896b0696 0x6ee6e2898c82cb 0x594397851f0ca2 0x8541a58a3d0602) (w 0x281c4b583571446 0x80e0018009011a 0x86436280f10375 0x234503851f0406)))) (q (q (q (w 0x5942dd89ad0e5e 0x33741ab8a230602 0x25ac1a58a3d0aae 0x31720ddc0030012) (w 0x17ec027898d075e 0x1cbc0468a0703fe 0x33741ab8a2302ca 0x25ac1a58a3d0aae)) (q (w 0xc00481bb1576 0x13c0158ab0809f 0x7fc28f81bb1576 0x26b43a9808d140e) (w 0xd5c51183010b76 0xd2c51e855719ba 0xae001800912d6 0x1da4027c3010b75))) (q (q (w 0x6ee160861e82cb 0xf7455d82150e01 0xc042e5831506c2 0x147c4b5834b147a) (w 0x1a0c0018ac31512 0x13c51e42038056 0x8644d687610696 0x80e001896b0406)) (q (w 0x172c34a85d71575 0x14dc234896b06c2 0xac10183150006 0x25aa101c0031586) (w 0x1dc53a428f86ae 0x10ac115865e8587 0x80c1478a228707 0x8ac6e142038006)))))))) (q (q (q (q (q (w 0x1e4c3798a58851f 0xeb41798c5d0e1a 0x197432d84231b76 0x1a4c4b186450dae) (w 0xfe2179c683129e 0x1bd41e886519572 0x2f428a84d5173a 0x13c4a487c312c2)) (q (w 0x95c4a6875b1662 0x1d6c027465985ee 0xbcc34186588cbf 0x80c18a896512b6) (w 0xbac14e42f38056 0xf4436f8d808cb3 0x1c064d48aa90d3b 0x1a4c5a3869d13f9))) (q (q (w 0x196434183f90e02 0x1c5232cc75b009e 0x2f2c2118a590a06 0x1a7632e865b0f26) (w 0x191436b8c5d0522 0x275232cc6830cb2 0x2f432c87019c22 0x28ca32cc75b009e)) (q (w 0x19661a586590fb2 0x1cfe4fb85d71235 0x1cfc17987c30cb1 0x14dc0158203062a) (w 0x27f43498aa88cb3 0x1c3428a86d70f23 0x2ae23d8c6830e26 0x1f0c3d886f50e02)))) (q (q (q (w 0xbcc32c83f307e2 0xac10183150e7e 0x37844ec46598a6e 0x81410589b30d26) (w 0xd8432c47018d06 0x1cdc34e465985e6 0x1a7636b8c5d0522 0x2f2c6c087c31555)) (q (w 0x279436b869d0746 0xd844ee86831402 0x80c01586591506 0x1a4c4b142f385e6) (w 0x1a0c4ad894f0d3a 0x1a4c50d46598e02 0x27b239fc3571602 0x284a3d8ca1b0d26))) (q (q (w 0x1a7432e865b051e 0x196439f86450dae 0xac34185370e02 0x1c3232cc2f30406) (w 0x1cfe36b8bcb0dea 0xea44db87b11572 0xac34186590746 0x254232cc2f30406)) (q (w 0x95c17988a906c2 0xd844a646598cb2 0x25941ab8a1c8f63 0xa3a179c2f30cb2) (w 0x175c32e865b0752 0x9a44ff86450dae 0x370c32d428f8d06 0x191412186d7044e))))) (w 0xcb3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9335173945988599160896),(2,15089819494550180372486),(3,1491011),(4,66527433515093),(5,40878608940755437874414784485063458950),(6,981897982156128310),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(19,51081027056884454653599809),(21,5131927506619408376015316696342592),(22,1135026966690889852),(24,123709555286111),(25,130868728892618215167950853),(26,255046176716752421241219235862),(35,9298172442926567202940),(38,17614319630945720442027993338986151940),(39,35666558697448434051751967),(44,113260906021007),(46,9076798002144061571207),(55,5132024102214711849660006673203369),(56,136902150914102),(57,609136625549358436973267959942),(61,344407130973323464635732476211788429828116),(67,1013429776952918153),(70,74959636293042663672438869),(71,9187298287959023353910),(72,62871706577752443885592712),(73,1139536614101786781),(76,1067465272343003277),(78,7674638256168252801039),(79,389300641935207681905832873525591345864708),(80,19275996696640531480412628307396861988),(82,25691666153878105062809606),(83,557140121105045931358617329814),(88,4503234736435614099234905578946695),(92,138555109081153),(93,1022576255735541137062188507191),(94,106113677393950),(99,139103590326429),(101,981897982156111924),(102,1035947774888738918),(103,10404368998033204142103),(104,68010047270111171421732997),(105,1062178850868946647605405974547),(107,7342691439533838475398),(113,968373436022988947),(122,812120101421584147895967621137),(124,9150292209824074612856),(130,129661094606334912478486550),(135,1139536064345972893),(144,31133086873891925379137543),(147,4624835079179773564950567679475732),(148,9150301217023463555192),(150,9076843046387410395302),(161,136904834859108),(176,136904634081382),(177,1182081070102621323906698701715227506674925604),(178,3247018816873397919775),(184,1130525566757953671),(187,37887561961829607508515083702670434452),(190,160630060596891669320068071977207424327702),(192,255046176864330880180107681814),(193,708130115659372115451963482134),(194,9335097462319832473769),(196,2474681780119004701627357191184404),(198,74961702855362755492569208),(199,837758051981418645),(201,8449622213886123122823),(207,1032518466545938241309106675780),(215,93091568209844249846685716),(218,42038944992342920971059411685986443286),(221,8781695141206178537647),(223,128150748948012475185659933),(228,12581201908815595192340),(231,9335083939422497161373),(232,981897982156013608),(236,123708950970527),(239,1121523314164293729),(253,123709555335328),(254,5111776354931606614421562975297691),(255,67),(256,16711688246),(257,5131927510850722531642813646020672),(268,1116980126816141384),(270,1040449724912705683),(271,10773348923201055662084),(272,107598678076773038438522916),(273,1062963875161702575),(278,810742502202318980),(279,125357010518181),(280,1026915284316102788),(288,574474000446782233771974582422),(289,1139536614974103716),(290,10847144912193109417990),(293,8523260544995784310824),(297,819750800968704134),(298,1035923583082487942),(301,1013420430365892761),(308,1035937876733272169),(309,567633027253073910914024390960517946613813),(310,900803498021822473),(311,9187586527132476244040),(312,9335119980315284979874),(313,1139536612960837796),(314,626472621728840736692625465464),(315,846786653429897554816993255431),(316,307041168638452088749129302044),(318,105565935476894),(322,102266259734690),(324,107598678058758090038738980),(327,5131974576753941799110387325239336),(328,139103590383803),(329,484619914428539040190036082064241027481628),(331,130870204740245898366582796),(334,1139514071697440930),(340,11363433064927097757716),(342,810733705034899477),(344,725163659088871452),(346,11437512780695877312527),(348,4503096072946298853675777888796820),(349,886396201694690895436865437737),(351,128452426897000134244352014),(353,74960817096355656603041912),(356,1135013219238117430),(357,123708951290016),(358,8523409192380991725769),(363,14905446628855839596585),(364,14610298719827592028177),(370,32038895664264827462058000),(372,869296994543485073),(376,9261373529272213880982),(377,5131927506619334525988077184811072),(383,1062973220607885481),(389,31058203380797880962463520292804664081700152844294),(390,123708548309145),(393,837769598330101906),(395,2353026940507951205470604561293316),(396,812120101089538250969568321543),(397,1387141674136010772),(401,1139538264443166921),(402,16980418748),(403,102266796662933),(408,7121298999747663904928),(410,1396149973036613654),(414,75264709114047156589224070),(415,2231322579063310946018978504687638),(437,102266461036706),(441,4828598669015099560052797649971023293461110822),(442,60755385385630143480086664),(443,6004321182859828938078344638955526),(444,8523368657784919367830),(445,126035017979635242799349786),(449,8560320698774204096645),(450,136904701452441),(451,2393557084698662332589892580884502),(455,11474257655553352679453),(462,7121262956101197283358),(463,614086269089894183576984813598),(464,869298643609600157),(467,139102919336093),(477,1819512527936544812),(478,1044962121103302832),(487,869299743725289634),(488,869299742987010207),(489,123158188204096),(491,9335065929974206136480),(492,860288145685758111),(494,5132063717807273762735238409420920),(496,139101979811997),(498,16979435581),(501,1139536614974103715),(509,8781695141207319584934),(510,262470492295739760873408970758),(513,105565263495222),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(526,59488956659663841706005026728650768388),(527,136902150914100),(528,8449581680390569533588),(530,103370499912668569754288150),(538,1026937276964864197),(539,954875284611965060),(540,1026932878649892996),(541,1026937276696404100),(542,1026937276964839556),(547,1785067471473855427935320284512263),(548,2150190460839210870385628521054212),(549,9150508386452532625480),(550,1013398437112578076),(551,12027736550504854511622),(557,1040455222470844551),(559,1032478869355378396349382189109),(561,963883583378350214),(562,1035941177416278150),(563,591805464962424588981524570308),(565,138546787123254),(573,16711999704),(578,1008912429671514166),(582,257522661737839312978049310740),(583,1121514519010713753),(584,12839492380485957165084),(585,1121501870599700534),(586,7221164273386064983183097988948036),(587,8302034742798231740561),(588,15053020595190753755202),(590,923326993851793540),(592,626473529050426283463456137378),(593,932334193106534532),(595,119989097627488584571437060),(596,986377388634980484),(597,1026932878649893001),(598,119860593524899),(600,11806713380046446755872),(603,2109620692289786548737523050905636),(604,76473782507609977058140322),(605,981897982155915292),(607,139104060022949),(617,2190757759251544668354817846485012),(618,1071980419862626473),(619,108203214755541699263078479),(620,1013398437112283152),(621,123708548292761),(626,1062977069301235887),(632,131401304367238),(637,136902083084342),(644,1040449725315408017),(653,107598124629397786098835497),(660,886400735498763035595321565225),(666,981902380739747986),(671,315801644968585758288468606885020849315913),(673,12544200349672429617172),(677,16980590653),(687,12617996333166656798742),(690,3383639),(692,8412616123095850721344),(693,103366625961301253502320695),(697,999917878962077846),(700,1013428127551529110),(710,574473094970082798742581878982),(730,1121522761320939574),(733,35666558697448434051727391),(735,12839492374438441771036),(736,557138912105511412872586199080),(737,2393557092557860895833533362520086),(738,107603142224867673034735652),(739,16711688244),(740,102762974739760578751537172),(741,8053588008),(742,3137895),(747,626467483794048822777889587368),(749,6896306499068711555916249155543060),(751,119688268305299409180672066),(754,123314344747336099095494722),(761,10779868162833929425655771954512818024634363461636),(763,2109625641027444646747068654862343),(764,761165517469425716),(766,9150634525732254580777),(769,626472621728840714702392909944),(771,9187491980683265704089),(781,123160269340830),(783,1071984270166769830),(787,118761551708293),(791,74357239909522245437104278),(797,68623504908037309383305790953674416169),(801,1121518367436087446),(803,15436906723),(805,7416347810339836657704),(808,76471679389618445088997536),(810,4990022473165680938140083596443780),(812,626467786099367270521226363049),(815,36573253062159405932781599),(820,37886648971121421084241755067770109993),(821,108202919607636519910301769),(822,7261870196598804012843447135625254),(825,217903744076384856869003640854),(826,534855084371945943980223701127),(829,13208364209366676987945),(831,118761551470739),(846,76473118411310325072101538),(857,626472924218568073432918458537),(865,16913006713),(866,2109620689267213718255721400049684),(867,1013398437112299536),(868,11364333886018043682836),(869,1121501870599700532),(870,8560262142083443769477),(871,71335183677961894102401192),(873,9334903780586948034588),(874,1639378441399271468),(884,9298230997419579277484),(888,1648378493358686254),(893,131407076245678),(896,1139503075641204841),(910,17281870709610393791848183182953734152),(911,2810177),(918,136902083084340),(927,626467786099367260074926268578),(964,93091568209844249846513669),(965,123157382897716),(968,8412724196295184293984),(971,138555311210682),(973,616563660990074482535658275016),(981,1013428677307277465),(983,76473708689106284932571256),(984,12953395363),(987,2393574424927373626794650898980871),(997,1121531562515243209),(999,1751936540138848260),(1000,1135044007576961088),(1001,1769950938648330244),(1002,1787965337157812228),(1003,1121531562649460937),(1004,123708548587673),(1005,1823994134176776196),(1006,1842008532686258180),(1007,107598678076773038304157764),(1008,13245311748956566044734),(1009,255044061096568090691153240086),(1010,136904768676053),(1011,1751958533056086060),(1012,3547445),(1014,15976019915980706971668),(1015,2109588502523850122465329180377095),(1016,262471398990104467994314973190),(1017,69218825511269061470003365),(1018,1769972931565568044),(1019,123709957988512),(1021,954875284611965093),(1022,26296534901074886576562205),(1024,292185285143085369020371296318),(1025,8302039248048467902494),(1026,13872496534515737878569),(1027,3547421),(1028,3383583),(1029,12953493558),(1030,3514655),(1031,3547423),(1032,684626312559992873),(1033,123157382438964),(1034,139103590449321),(1037,15033630841),(1038,1076486768806142126),(1039,11363487112520941248532),(1041,344383037336691058227065364348861931503636),(1046,10957658747848140128288),(1047,3481897),(1048,3547433),(1049,2515281263158786803703400460992540),(1050,124826092160020613624643610),(1051,1783483730447679532),(1052,3300654586388159914529773949965984495220867076),(1053,1819512527466643500),(1054,7221300466432589933459888379559956),(1055,250090487439994155311661481989),(1056,8302039249149591019672),(1057,103370499912668569821438034),(1058,9150598490336890790008),(1059,1013428127148531847),(1060,125908511531209),(1062,257522055762161382530610438152),(1063,3121461),(1066,136902084042816),(1067,93998262606108460088836164),(1071,3547447),(1072,1031441426146336915),(1073,75566165747154572461473951),(1074,16710983744),(1075,1044962121036120230),(1076,105565196853300),(1077,17614096576439607659686152916426702852),(1078,1139538264174731440),(1081,1008928926440472731),(1083,3547457),(1084,3219821),(1085,10920940888539839766533),(1086,626468995062080380993931813032),(1087,129757876101316),(1088,11437512798288868728851),(1089,76473671827138935516233828),(1091,217903139613466045104142041108),(1092,5030594721824542446639245962674296),(1096,3481929),(1097,3514697),(1099,139102919237789),(1100,756685010740740136),(1101,14610298737421724516418),(1102,1026900988382969956),(1103,900800198816596040),(1104,954843394345042004),(1107,12581143384562709635110),(1108,12147228712),(1110,3481957),(1112,13208413752811003355174),(1114,19275915527383199544317861489042161672),(1116,17282053251296826546188019068156821526),(1118,3481959),(1120,792301272474824569175759085589),(1122,864771401797632064),(1123,3514721),(1124,1134987379439861884),(1125,963850593599782998),(1126,819735405523927094),(1127,1035908187637710950),(1128,83572682702980),(1130,3416421),(1131,9076843046387409543207),(1134,31133566412661804285370376),(1137,1013428677844263072),(1138,1031448023216103557),(1140,2109625644956638050465994297081897),(1141,1008886589873487968),(1142,123709555318944),(1146,810728206269186100),(1148,981897982155816976),(1149,9150598489234090483832),(1150,1139531116745236680),(1151,1062977069167222960),(1152,881506399244266231986032812052),(1153,107598382910851808959569961),(1156,108203325431501441642864647),(1160,126034354072493372836585513),(1161,8301994210401719582854),(1162,1134992872366907445),(1163,136904768807128),(1164,3383679),(1165,1026930674324283433),(1167,12886147197),(1173,8523364151435908554902),(1174,419247152002633912475140212974032112369668),(1179,11437512786193771044886),(1180,419247152002633912475140212974033521770502),(1181,138555176591484),(1184,215421516141055859897210675204),(1189,1031448024021803144),(1195,9187550532977523703905),(1196,8449581680390435315848),(1204,810742502202318997),(1207,1139514621251829917),(1208,126456051982423),(1211,4649841501463635461889897146382433668370153478),(1214,1031441426146566297),(1215,215427259202862901175739891743),(1224,9335065928323797557396),(1230,11437661434118532382758),(1231,711649014467035166),(1232,108312969494662),(1234,117658348167263),(1240,1013431976445812881),(1244,11437373174605322534943),(1246,15033958525),(1248,1117012568181407864),(1249,118211795656857),(1250,626455997559808350312398586006),(1251,75264118746180302954217619),(1253,123709488226505),(1255,126033763704625420093005844),(1257,1022571721747150195846537592854),(1259,702645113142878293),(1261,287233222680611878381157646344),(1263,9335115477814028288157),(1265,1139547610291798184),(1268,1013427028107010208),(1274,2393557092557860909348180870971414),(1282,8302003224201131196575),(1288,76473007636265341965115548),(1296,841837009926021082789779775561),(1300,107598235332395619655786537),(1301,1396163716932083743),(1308,1076486769879949486),(1309,89464348029149190027550728),(1321,881448370657337264749968433157),(1325,963886881912594521),(1327,125358553636981),(1328,9076798003793396162710),(1329,139101979844796),(1331,8486403092793753395252),(1332,1139540462594072772),(1333,8376927351593283010995480424947750),(1334,70126147164355531113824388),(1335,123709958062287),(1336,1139529467276435661),(1338,1116972980930379896),(1339,70126147096801536703266948),(1340,125356406153333),(1347,981897982156210240),(1355,981901280825409620),(1361,981902380337037398),(1367,1008926177124515936),(1372,1139516821281816738),(1376,15975173135897138167840),(1380,881448370657337257603008897060),(1381,1139514621721690274),(1382,3800484172986658979881),(1386,3383607),(1388,131407076188334),(1389,1071984270166614182),(1390,287228385538451353318900097044),(1391,65892360838755939798630540),(1392,1013430327178879136),(1393,6937351642940008283642415571984406),(1394,1139540462594072724),(1395,11437512784544503603222),(1396,11437373172956055117855),(1397,102762974726247580644745236),(1398,689133764974657566),(1399,136904500060260),(1401,7969952822025367494789),(1403,84120693112872),(1404,76473634933671680831619234),(1405,1067469668241670228),(1406,16980566252),(1409,977365239832674376),(1410,119305065365576),(1411,1121515614495309896),(1412,977365239832772680),(1413,119305065463880),(1414,1013427028241064089),(1415,810732053619703848),(1416,5030594721824468641646903213096990),(1417,9076811516241478590614),(1418,136899465838632),(1419,869283249036984350),(1420,103669669072943054303297556),(1421,99516070953000),(1422,977365238222078024),(1423,2941271),(1424,2548021),(1425,36572293687334791633207316),(1426,119989023840511190087385094),(1427,3416405),(1428,1049422284114919496),(1429,1139538264443338948),(1430,8707894651363880632489),(1431,84116934934568),(1432,4295409704),(1433,11400380605617169367072),(1434,160950945671151468505186172948),(1435,972894631594926281),(1436,8006751703237483102272),(1437,84120693014568),(1439,116561118240852),(1440,8412724170455587283040),(1442,702645662562713628),(1445,123709555286176),(1446,11363739315200122454036),(1447,262470492037476332793191841836),(1448,138555109081185),(1449,7933005284632488460420),(1450,139104999710901),(1451,3088693),(1452,118761685950612),(1453,287228385649131817761157406740),(1454,139104999612573),(1455,2150190453584585897409895756611588),(1457,8560262140434176327816),(1458,3416373),(1459,92919001186358),(1460,16980222140),(1463,2352977417163207235219136799080468),(1465,977365239832690760),(1467,19275915559573569796066474858350149652),(1468,8053858344),(1469,15643230826159879274527),(1470,3514709),(1471,217903139613466041255649902612),(1472,6641553030194527731764),(1473,725165861937872960),(1475,16980082797),(1476,123158255108150),(1477,8302007728899599098006),(1478,3383655),(1479,2941285),(1480,1139541563179573456),(1481,107900983300638041969311782),(1482,103367511405016791359471647),(1483,102762974708232081482604564),(1484,123158188204128),(1486,1139538263033618601),(1487,12886147193),(1488,16980566204),(1489,1139547610493419708),(1490,11474298200596664598550),(1491,12886147169),(1492,42039289830448918179461424814307581993),(1493,136903425425460),(1494,16710549556),(1495,954873082366664793),(1496,1396151622304153638),(1497,554661822473859659052858130574),(1498,93998336330025013019721750),(1499,8560320698775009566884),(1501,11363716812595618291732),(1502,1121531562716471497),(1503,11363716799950899028004),(1505,8412697195593711812805),(1506,113944505508479128345944084),(1507,262468981064678267941168398340),(1508,136354877857879),(1509,106115355779234),(1511,31058091870267404045425355146334599523536998932486),(1512,9224371956382669463709),(1513,11437512784544503603238),(1514,1396151622304178214),(1515,65894390187793823386845316),(1517,3514711),(1518,2810167),(1519,89464348029142593159110694),(1521,102762273731957281459183645),(1522,136899399000116),(1523,16912679009),(1524,100067437764742),(1526,102762421323925919114084425),(1527,8412616116498780954676),(1528,14610375307411482837058),(1530,11474329710398611537961),(1531,109964048474184),(1532,257522057164172478927826354196),(1533,105565196656692),(1534,13208332683068834390054),(1535,11437373174605322436639),(1536,6936696433976766767237),(1537,9335097462319832473764),(1538,102765963206874462404886548),(1539,105564391350312),(1540,15348236069760230293592),(1542,886400735498763035597402202185),(1543,138551351017569),(1544,1026940575633997924),(1545,118761551708181),(1546,8560320698775009263749),(1547,138552692973652),(1548,1031443076219117701),(1549,117112081784853),(1551,16912679033),(1552,7084252354570109820981),(1553,1121524414547656776),(1554,11363716799950899027988),(1555,1013428677173125280),(1556,1121531562716471449),(1557,16980025517),(1558,972895731307806868),(1559,123709958037705),(1560,107598678076773038303895588),(1561,1139531116677685405),(1563,130857454641328),(1565,1013427027637182621),(1566,62870636662092569238446216),(1567,102763306749625409194074141),(1568,2150128559605231334346751075393563),(1570,74357239914028594649227462),(1571,9076811514592278274246),(1572,972895730301067411),(1573,2393611563733162676467502080507924),(1574,102762421305909871135719444),(1576,7969930299079226622021),(1577,108203214755541698256355366),(1579,103367511454560235886788630),(1580,139104999022653),(1581,1035937873579024425),(1582,139105000005820),(1584,138552693170260),(1585,138551887863880),(1586,138550679904310),(1587,123705796321361),(1588,1062977069368484009),(1589,41211057931422660685249863994376003623),(1590,8302021240249378193558),(1591,812120101089506725772176728081),(1592,122105418945716624359235621),(1593,136352327770232),(1594,2542497314087175180741930169622711463319953430),(1595,9150233644881339097129),(1596,139100838797477),(1597,812120101642945084477399400456),(1598,1139540463466348708),(1599,16912678977),(1600,103367511432038389325045782),(1601,16912769145),(1602,138550545686580),(1603,123709554950239),(1604,1013429776952729733),(1605,9076870068535266418886),(1606,846786653983331405525146026057),(1607,8486322015906839584791),(1609,2454463750953809558977229491585032),(1610,102764192319443386287931460),(1611,16980082875),(1612,887303695062114436),(1613,9335178488075764588690),(1614,9150589481488032718968),(1616,93696104699460626541625351),(1617,123709353959584),(1618,9335097462319832539309),(1619,7932955736241568268438),(1620,1747464832456163372),(1621,103366958002694580072947734),(1623,8523395679932775022793),(1625,13134604256868827963428),(1626,1139542110049312935),(1627,7261870196598804012851694345314342),(1629,93696104699460627078701094),(1630,255046176679795867854066466838),(1631,108203214755541699262603271),(1632,11437512798288398827539),(1635,107598678076773038438522948),(1638,1139514071965794452),(1639,1139516820744863892),(1640,8781695141208057897161),(1641,107602773289988398068310052),(1643,9076843046387410460847),(1644,74357461157846294518423702),(1646,136353804632183),(1647,1040449725718405270),(1649,4219251282054889266484086431613062),(1650,7969961829224622252167),(1651,102762974726249779869425732),(1652,136352327729249),(1653,16644571233),(1654,138553498476640),(1655,16980336828),(1656,9335183041156771053688),(1657,1040453574143418569),(1659,70126220906306276918108296),(1660,8523368657784785150088),(1661,1117012568382709880),(1662,118211795853513),(1663,963880279541031001),(1664,8458066897759923964227587458506773),(1665,123709957972128),(1666,123709488275652),(1668,105565330874422),(1669,2941239),(1671,1391648022676807718),(1672,136903627808916),(1673,139101979713693),(1675,9076798001593969721415),(1676,108202698242201285109932073),(1677,70125667467949770584162437),(1678,574473094970082794893887996036),(1680,138551350796352),(1681,1008928925903593630),(1682,7969952822025031950483),(1683,1396198901773951014),(1684,136905708208329),(1685,16711868617),(1686,69823657410009289765077124),(1688,9335178519965427450037),(1689,136904701681880),(1690,1067478469435760772),(1692,93696104915636158038458375),(1693,63778253305456582278062212),(1694,1139534415481462938),(1695,981886983952621719),(1696,8302007728900203421856),(1697,8302007724501753921695),(1699,138549740380200),(1700,136350716665896),(1701,105564391579688),(1702,6937141222754447454880367416852550),(1703,16980590821),(1704,138549739921448),(1705,129661574212671980068962324),(1706,812120101569158107083049582600),(1707,9076811512392851906713),(1708,123156577591336),(1709,4990042280206309504225034221305990),(1710,1032535084037082625523725967380),(1712,1396163716931960863),(1713,252563344724350999821138575364),(1714,1035941177416278183),(1715,1044961022799421613),(1717,1062977070912282788),(1718,1121526065091354820),(1719,9076770979996407218326),(1721,130857722839121),(1722,37480722203628425615786021),(1723,16980476083),(1724,96716463925156081215733777),(1726,1031448024021876937),(1727,123709488275604),(1728,1062977070509400240),(1731,1013428677844263113),(1734,13909376486572957155350),(1735,1121518367436087431),(1736,972894631594533017),(1737,586853704731496090487578239174),(1738,136904768684247),(1739,7822126636516986896468),(1740,118211795460249),(1741,119311306784854),(1742,1013431976446140569),(1743,589329584920792349826102902918),(1744,93091900318791571029073940),(1745,6652887868124980829597840940785701),(1746,1121520016569286804),(1747,1121520017173192864),(1748,123709958062281),(1749,487338849888236706186831970438570788069413),(1750,118211795427476),(1751,7969714099905477402633),(1752,1121531562716569813),(1754,74357719601440902302261449),(1755,8302034751047723122833),(1756,2924853),(1758,123709958054089),(1759,972894630990553221),(1760,584377824689863841435209760933),(1762,139104999710877),(1763,9076770979996205965462),(1764,123709957603473),(1765,71335183677961894706446504),(1766,136903760986196),(1767,139104999710893),(1768,252559716987521837668862312452),(1769,1013428677843878047),(1771,1121531562716569815),(1772,1139514621720789020),(1773,136904768757975),(1774,262463237744553761983627837444),(1775,93091568137790504300855325),(1776,1139538264443338916),(1777,119860593524888),(1778,8523368657784919343254),(1779,8412679160296561352741),(1781,1013431976445862045),(1782,123709018079327),(1783,8560262141533687939208),(1784,139104060186781),(1785,16980271292),(1787,8707908163813707849909),(1788,76473782525639220854014133),(1789,9335174025162966892725),(1791,1139541011276013700),(1792,13872496542763149099063),(1793,118761551200403),(1794,113643491687329513744179241),(1797,255044061096568090691153240095),(1798,138003005079700),(1799,74356907868128918665355417),(1800,123708548317337),(1801,881448370657337264749968695332),(1802,1139541563179376841),(1804,812120101421584155593287475268),(1805,999917878961954963),(1806,1139536613766406320),(1807,8560320685028630790265),(1809,8301827550826086908040),(1811,123709554950289),(1812,123709554892945),(1813,1013428127618572441),(1815,116010960257179),(1817,864795044384989340),(1819,11363577191111095369757),(1821,959377234703098004),(1822,117111478493317),(1823,1071986469257355409),(1825,89464348029142593159110664),(1826,93696104915640006664953897),(1828,89767022214937607485693993),(1829,881444743842984925567394422825),(1830,1013428677374386321),(1831,846786653651262990050518294547),(1833,93694149344588813329276937),(1835,118761685950597),(1837,8783305932520772082984367411355686),(1838,255046176864326375480163336233),(1839,11363649245956354228265),(1840,1035941177416278159),(1841,17613609726801645310645872814238875652),(1857,93091014645392451370721300),(1860,11363649248705133256724),(1861,139103590424733),(1864,8523409190730717511876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19643dac36112c5 0x25923dcc6830a6e 0xa3c3dc87eb86c2 0x14dc23486970d22) (w 0x1c3436b87b48f73 0xbdc3d88ab90dea 0xa3c3dc87eb0f6b 0xbcc23486970d22)) (q (w 0x80c01586830a6e 0xc7c0bf80d28057 0x147c078854512ee 0x2ada069cb270602) (w 0x1a0c4f086930d3a 0x5fc1b08a0282ff 0xc563800912ce 0x2ada0bfc02b150a))) (q (q (w 0xd8450186930e7e 0x27840bf83a31572 0x243418abf12ce 0x5fe001802b158e) (w 0x280c55b87b50cb1 0x5fc23486970d22 0x2b1c55f80090d06 0xae00185370056)) (q (w 0x48443d80eb0be5 0x3924180823b091a 0xd5c1a58a23147a 0x281c4b587650a3e) (w 0x2aec3a78ac7011a 0x2a244f3869d02ff 0x22f4529841c8407 0x216442d88d5105e)))) (q (q (q (w 0xc0410a86410e9e 0x80c356817e851f 0x1a7455d417f9512 0x172c34189e70d12) (w 0xc544802b02fe 0x256c34e896282ff 0x1a744ff4203929a 0x80c1b089f71366)) (q (w 0x1a3434280090d06 0x5fe015817f0012 0x80e09182191359 0x2b545be833b17c6) (w 0xc0418f884b10a6 0x147c1a58a3d0476 0x1d4c078896b0eca 0x26341c4802b0b96))) (q (q (w 0x5fc1d48a23075e 0x387c4b142f38006 0x192c4fb465992b6 0xfc43e1865906c2) (w 0x1a34341817f07e6 0xac17980090d0a 0xbce1928aba82ff 0x28f431d88d31c96)) (q (w 0x1a3c222851f0696 0x25ac0bf802b0b96 0xd5c511464b8006 0xc4b5864b0cb3) (w 0xc7c31d884a8c97 0x1a3c1a58a3d0602 0x1d4c07884450a3e 0xea44c685cb1446))))) (q (q (q (q (w 0xac3258389075e 0x192e001896b02fe 0x5fc325868b0011 0x2e1c480402b8056) (w 0x1a720bfcb6511aa 0x145470e464b8d5a 0x1cfe3258aa88d3b 0xf4419847b594fe)) (q (w 0x5400d889e8663 0x1bd426a47b9803e 0x206634a86c48fd7 0x208638686f51571) (w 0x104c3a788d50929 0x22161488bca904f 0x1c343c986f3150d 0xa7c14c8a6318ba))) (q (q (w 0x191432e86cf0cb6 0x1a345268a4f0dae 0x22fe34182570d26 0x292c59c81dd1695) (w 0x266c4aa87c3148a 0xc52a8a0d0cbe 0x2445f8b310056 0x197e015800314aa)) (q (w 0xc6a433c45310cd 0x22cc3f489cf0c9a 0x1e546a7464d9176 0x130c4ef8a1091c3) (w 0x90c32d8227086e 0x293452786d70c8a 0x26fc23486910d16 0x197c45f89f10d06)))) (q (q (q (w 0xac52a80090a6e 0x140c1de42278006 0x143436e87148487 0x1e541b58243150e) (w 0x293c3d489bf0f26 0x1a0c34989f10d0a 0x29540048691148a 0xf4a1dec02b0006)) (q (w 0x2b2c37a82e709aa 0x27c411389bf077a 0x293c3488a450d26 0xc52a80090d0a) (w 0x140c38543bd8056 0x1e4c1428a870dea 0x1b5c4df8c5d0522 0x1c3423a81ba87a7))) (q (q (w 0xf4c56586f50e16 0x1914652865b0846 0x1a5c3468a45149e 0x6ee36b8683137e) (w 0x1c5465a847f06e9 0x1a2c1738a450e1a 0x31745278acb074a 0x9cc32e87370c8a)) (q (w 0x1b5c0dd89f1044a 0x1a0c4df83bd149a 0xc0158a550012 0x10fc6c94003844e) (w 0x22cc38a855d0057 0xe4459a817f05aa 0x18240e083c501e2 0x136c28a89ad131a)))))) (q (q (q (q (q (w 0x25ac5588219042a 0x14dc58589171446 0x6ee3b080030a3e 0x2be2113c7c70005) (w 0x279c3c989c108a6 0xc3e381ba84e7 0xdd611389608377 0xe961c2876b0fae)) (q (w 0x1c52139c72f04e5 0x157416a843f1b26 0x3c41c8864d166a 0x263430481c1078a) (w 0x86428a84db135a 0x8541138b0b1562 0x1d841d28a2312d6 0x6ec001851f0a6e))) (q (q (w 0x1bcc25682848377 0x1e4c3ca89570dea 0xe9636e86df0e6e 0x1eb41dec6df0509) (w 0x1ea439b879519ae 0x245c3e38b0a87a7 0xc0dd8a8908ff 0x1a843518a888377)) (q (w 0x1f5c1138aa88c9b 0x19340dd8abb0ed6 0x193423f80028377 0x2dc0408e2288ff) (w 0xb5417182431286 0xf1407881c1166a 0x116c4d6898d1c66 0xf7c558821909b6)))) (q (q (q (w 0x25ac51183890c9a 0x197e1768c3c816f 0x288c10a87c7016d 0x2aa205bc00308fe) (w 0x2aec3b587d70f8e 0x2de00181bb016e 0x187c120813708c5 0x25bc0eb824f03b2)) (q (w 0x6ee1a9895a826f 0x6ec1b487c71611 0xf7c05b8a89122e 0xb0a05bc64d0006) (w 0x1bcc6da424180fa 0x4b4160870c8587 0x2c1c1b4447f8dea 0x1e0c1138b0a91df))) (q (q (w 0x1adc0dd49018ede 0xa3c72241bb9202 0x249e1e086891203 0x2402494c95312ca) (w 0x249c51649b58782 0x28ca4f0ca811506 0x1e0a4f2c97909b6 0x89c5d088ef91de)) (q (w 0x6ec4f086b71423 0x1d8405b800307be 0x1e0c2d988129487 0x204e35b80030ede) (w 0x290c50986b71422 0x882508c00307be 0x1b4445682218d12 0x85418d87a510a2))))) (q (q (q (q (w 0xc344944a438ea6 0x28dc555804f1356 0x279252cc9710006 0x290c0788929136a) (w 0x25c40018a590d12 0x26245b280d2936b 0x391426d885910ba 0xc041e089630242)) (q (w 0x26d455a8a351552 0x1adc11388ef0e5e 0x6ec003897113c2 0xc1ef851f0ea6) (w 0x34e5088389016e 0x21720ddc8131425 0x18246b08123020a 0x28641b4830d132e))) (q (q (w 0x6ec505823b044e 0xf7c0698a13143a 0x622069c0b70006 0x46c22485e10f1a) (w 0xe440e088230aba 0x136c4d6898d0c12 0x106c20c896b0432 0x147c0bf8b771166)) (q (w 0x1d4c5448a73158e 0x190434482150006 0x136c4c641059562 0x5fe078896b0237) (w 0x2a241138ab1020a 0x250c1718b34820b 0x26b40de81f3078a 0x2a244b582191c22)))) (q (q (q (w 0x2ac41c482150006 0x2b0c5e48105044e 0x34c5118abb016e 0x288c1138ab102fe) (w 0x317205bc0d31512 0x1b5c39787311b96 0x278c05b40d38d56 0x1b3c14c865c820b)) (q (w 0xdbc58489b082ff 0x1bec14d84ed05fa 0x5fc39b864518ba 0x1a7428a870b058a) (w 0x2a2435686d71562 0xc1ef822702ff 0x265205bc0b7020a 0x27bc1b4804f061a))) (q (q (w 0x16cc3c187550ede 0x1adc4f6800307be 0x41411389fc820b 0x2de05b8a0713ee) (w 0x1dbc3c183530b79 0x1d4c10a80a0820b 0x9b423740a18d2a 0x259444982ed088a)) (q (w 0x335c37b88d90e26 0x378c14286570a0a 0x1e4c3ca86d10dbe 0x1ea45b487ad0e6e) (w 0x14dc0828353129a 0x1a543b784690aae 0x16d44b241898826 0x157430480a48377))))))) (q (q (q (q (q (q (w 0x9ac44788b30632 0x1a840dd8445036a 0x1b1410a84130312 0xcbc3a9851f0d2a) (w 0xd4c4b140a58ec2 0x2522052c0a50313 0x187c09b843f172a 0x1d842ab824f0dea)) (q (w 0xa661da894d12de 0x16fc03684b309fd 0x14fc20cc46f08da 0xab414c81bb088a) (w 0x155c29b810506a6 0xcbc23487990a3e 0x4163b084130d2a 0xa66222841911d1))) (q (q (w 0x230c08286a10376 0x7fc18c80051146 0x2444078888f1166 0x147c34a86c50826) (w 0xe2419787530f32 0xed437a8136820b 0x4140c4413792de 0xb1c5d940a5814a)) (q (w 0x2abc14284eb025a 0x1cdc3c987950dbe 0x5243d487ad15f2 0x27542ab876b122e) (w 0x240455586a116d2 0xf0402789a70562 0x3c43b08a3312c2 0x147c00186950d8a)))) (q (q (q (w 0x6261ef8368820b 0xc0c485b71745 0x13c4bc42c7820a 0x1c1431e82b103d2) (w 0x1a8449485b70f5a 0x2943b08105058e 0xc34a86c501e2 0x18fc09641058a3e)) (q (w 0x22b43b586a10a36 0x107411988511556 0xc045ea896f063a 0x8544ea8a33130e) (w 0x244446f882b10b2 0x36ba158c6950712 0x25e413181b503d2 0xc0c18082d7146e))) (q (q (w 0x124446d87e9063a 0x1e9436880a11206 0x16dc48b87830e5e 0x8543a987990312) (w 0x1f6c41580f101ca 0x1446180f301d6 0x104c488888f0632 0xc34a86c5000e)) (q (w 0x183404340a18a3e 0x45c31e863702ae 0x13c49b81e91356 0xa643b08a371316) (w 0x28435089290b6e 0x228c46187610562 0x21644478319000a 0x3cc08283891222))))) (q (q (q (q (w 0x1b1420980e501e2 0x1d4c3cc851f0d2a 0x89c05280070006 0x2f6c6a64087816e) (w 0x2862228e4510ba 0xf043b4851f0286 0x2ad2082c0031552 0x77408289170142)) (q (w 0x13c4b189a90b6e 0x28d455487690782 0xc28f80a5010e 0x2542027c227016e) (w 0x16dc1b4408786a6 0x193a050c6a1122e 0x17bc46a87cf1952 0x250446f8125023a))) (q (q (w 0x85c0938bfd006a 0x58c320823b0422 0x282c0508a1d0cd2 0x28643a78695010e) (w 0x287c5078a1b17de 0x1e6428f8227009e 0x2dc234800307be 0x197453187fa806b)) (q (w 0x1b5c62e87370cb6 0x278c01a404f8d56 0x21e1a9894e806b 0x77427a85f50c0d) (w 0x22cc4ca846d0aba 0x1114135897f111e 0x27f40508a010d0e 0x1da4180894f044e)))) (q (q (q (w 0x147c209808713de 0x21e4f6800307be 0xd404389e313fd 0xc645e74035816e) (w 0x147c4498b7d1c32 0x195a043c4130d2a 0xc741c48695170e 0x104c46c851b0e52)) (q (w 0x2b1c539808710a6 0x210a043c2150ea6 0x26b4459861f0c12 0x244412786f50ec2) (w 0x155c1c4896f026e 0x1dcc4f383d313ce 0x139c1278680814b 0x1e5431c89c1050a))) (q (q (w 0x1c1437e87370f26 0x2da43d687a90dbe 0x1bc2082c77313ce 0x17d43dd855d0882) (w 0xb5c6e483bb0f1e 0x1b45ef894305ba 0x23dc4128377048a 0x247418c80050fb6)) (q (w 0x1d84415888f1166 0xe244b789110556 0x1a544f38a73158e 0x3ac0798413042a) (w 0x26340438ab103d2 0xc40c896b01e2 0x294082832f0a3e 0x7a4209869508d2)))))) (q (q (q (q (q (w 0x3c44c680871562 0x199428f881912d6 0x1bc41e087ba814b 0x23dc39082930b7e) (w 0x1428d8bed1186 0x214c18c88ad16fa 0xaac447891d10a2 0xe244b78911063a)) (q (w 0x1d4c4f38a730f32 0x263420982150d2a 0x147c001881901e2 0xe7a082c3010cca) (w 0x240c46d885f1372 0x2da43d6819b0da2 0x28f466e8301020a 0x104c34a8557014a))) (q (q (w 0x21c55881e901ca 0x20644b580f1131a 0x11b2052c51f0006 0x1594449855d18ce) (w 0x111472588d311b2 0x7a40528ac31792 0x25ac4c680871562 0x1a54209881901e2)) (q (w 0x89c55840878a3e 0xbca082c035014b 0x18144194127810e 0x2df42ae8aeb0b92) (w 0x1b2442588530aca 0x1e6428f840d081e 0x24e209bc6230ea6 0x22bc03387e9103e)))) (q (q (q (w 0x147c09b8547116a 0x270209bc0030ea6 0x2b7c13a81d9099e 0x31f411680110076) (w 0x50e6a787930dae 0x45c2fa86091621 0x58e2228cab0aba 0x228c46185bf09fd)) (q (w 0x11b4002806d0966 0x22442a0831908de 0x58c45988b7164e 0x25ac0f48143081a) (w 0x2b0c222813701ca 0x1cdc36786830d32 0x25bc6a782ab0ec2 0x1e6428f8179076a))) (q (q (w 0x1d4c4f38a73158e 0x188c0438abb0dae 0x281c08281270712 0x41605b80351446) (w 0x2d7a09bc6991ad5 0xc0c33788b500d6 0x111446f8729060a 0x2b0c34189cf110e)) (q (w 0x31f409b865d081a 0x1e541db8287053e 0xf7c28f8d4f0e6e 0xc3a98a73158e) (w 0xe240438abb0dae 0x288c4c680f1024e 0xd450381050ec2 0xe144b04035816e))))) (q (q (q (q (w 0x1a24246408794fe 0x4163b587d6816f 0x1404093c6130c65 0x58e3ca82708287) (w 0x1b3a0c4c6e30f49 0xda20dac7a50e6e 0x1582122c7cb0ede 0x7a431e424f97ba)) (q (w 0x58c3d6426b8b6e 0x32320b1c96f0f52 0xdf41db42718eca 0x1b9425f8c0284eb) (w 0x22cc394819e850f 0x1da42098c8113ea 0xa4e107831c833f 0x33c214cc1031801))) (q (q (w 0x2c2c22587a903f6 0xa7e558896b03d2 0x38607085d50a69 0x3262158c125088d) (w 0x133404c42c7807a 0xb5e0838d968133 0x395a166c59b0599 0x1a8c43342f38b26)) (q (w 0xdde3448a288633 0x38021bec7691981 0x1da4440439f8e92 0xeee0eb8a04876b) (w 0x24da20cc1f3092d 0x82c1f544478ec6 0x11263a48c2487d7 0x2f1a161c6a30585)))) (q (q (q (w 0x1d443c444018802 0x12363b28c0c8897 0x392a248c5970f35 0x1d2470244978d2a) (w 0x12fe3b38e448967 0x14a21ffc3ff1ac5 0x1d3c52944ff8ece 0x14fe3a78a208a6b)) (q (w 0x60213bc76904ed 0x1a841d241818b02 0x15763b28a6a874b 0x9ba058c0170161) (w 0x1da43db426f8ef2 0x16f609285f68b6b 0x16ea2dfc75f1001 0x74c15c45bb8ed2))) (q (q (w 0xae611f866c83a7 0xc5a2e4c74f16ed 0x1da42e143178d12 0x17563b489f48b87) (w 0x10722fbc6871b55 0x1d145d4441d842a 0x24e049810e8c0f 0x3972087c6870919)) (q (w 0x1d44724448d8826 0x2c625280b08cd3 0xa3a2dac5810b69 0x1d9c15c428f8d12) (w 0xc5e3a883168573 0x1ba303c4130c0d 0x104c626406f8d76 0x1b1628f88a70cdb)))))))) (q (q (q (q (q (q (q (w 0x37e2364c3470069 0xc545d646cf8dae 0x1cbc39886ce8f13 0x1f1c4b0478d8f96) (w 0x4143dbc35f0f37 0x183431947d78006 0x204e0a18de29003 0x48c4a488199002)) (q (w 0x2c9c6028480903f 0xcd445c8859087e 0x145439784b9103e 0x1f1c58589610f06) (w 0x147c4b1874f0d12 0x8ec4a680030782 0x1f5c35b835f12ca 0x37ea3ebc0350f12))) (q (q (w 0x1adc3eb87c71616 0x256a3ebc0350006 0x1f5e01a87d706be 0x1f5c40fc35f129d) (w 0xca409b47d7806a 0x1e92411c6d7009e 0x1aac194865d0e6e 0xa194c6d7009e)) (q (w 0x8d402647b78f6e 0x1e3c5d885350b92 0x9b2026c7250e42 0x134c13086d11c7e) (w 0x19dc30f863f0466 0x15ac3dd843f0dd6 0x20c434a84690ec2 0x229448c8565115e)))) (q (q (q (w 0x394a390c51f0cda 0x12d426986570e52 0x11b403587dd0932 0x1d3c34a8413116a) (w 0x22b444888af10be 0x1e9a412c66d1156 0x1bd439b86d11596 0x1ca430f867d09a6)) (q (w 0x156c19a83390466 0x18043028825087e 0x217c1da86950ec2 0x9dc00183c1115e) (w 0x147c33688a50aca 0x1c4c28c8924904b 0x1c8437582d505c6 0x9dc02688250f76))) (q (q (w 0x159448c88ad076a 0x22bc45288ab10be 0x147c20986950cda 0xc1e081ff0ec2) (w 0x1dac1af8967129a 0x208c4b147218d42 0x11a429b835f0e42 0x1b1611d86c48e43)) (q (w 0x1c841af896512c6 0x14dc19487890f6e 0xd43eb881f08d2 0x1eb43ca83bc8e43) (w 0x1e264b783bd8f52 0x1ede28186f70e25 0xd44505822700f5 0x176c190407b8e42))))) (q (q (q (q (w 0x22cc3f48b2712ee 0x1ba2edc7531176 0x4742ed856b087e 0xcbc00385370baa) (w 0x4844b3802712b6 0xc428f80030602 0x4140b0826f0e62 0xf041b3895b12c2)) (q (w 0x89c58582270006 0x2542018c72100f6 0xd74390803106ce 0xd444a940318e42) (w 0xb9c38a407b86ce 0xaac3c441218d66 0x47471b8dd1128e 0x2f5413b8301107e))) (q (q (w 0x15944a8894d088e 0x22941b3885f0fd2 0x147c3368687115e 0x1ec0ff800304ae) (w 0x221c206881482c3 0x258c180804f0712 0x11a428f853712a2 0xd9c4b3802702c2)) (q (w 0xc390803100f6 0x12fa018c72106ba 0x245c55541618772 0x15f41a98a33124e) (w 0x1adc2bf89610ec2 0x9be2bf858114fe 0x2e8a2eac6b1122d 0x21645b2831f0712)))) (q (q (q (w 0xc042ea8aab097e 0xd4c3588a330782 0x25843a9826f1552 0x15f44fe8a7f1432) (w 0x2102137c57f0b02 0x75c6f581fb184e 0x176e3b78d288bab 0x253c4ad81051252)) (q (w 0x1d842c0857d12a2 0x218c06646b384de 0x323c0ee8d43184e 0xc844258ad5088e) (w 0x280404782150602 0x1ccc397810506a6 0x1b44233870a811f 0x22b41bb8221081a))) (q (q (w 0x14541c8831b10a2 0x155c4f7821513ca 0x1e0c047810506a6 0x350c2e044678e9e) (w 0x2d6c4ca81dd1002 0x136c28a8b450722 0x23c23389270b83 0x1d3c3b0857f0b02)) (q (w 0x23e018857d0f06 0x22f4385802b0cdd 0x2ffc19f885b0dd6 0x14544cb81230c12) (w 0xae1e08761061a 0x2874344823b0c82 0x14dc04789ed175a 0x41435986490afa)))))) (q (q (q (q (q (w 0x23e35b803104de 0x27dc50980a113c1 0x19243598353011e 0x9bc3b083df0b02) (w 0x9144b1408f8062 0x34c55a424592b6 0x1ace59084be88cf 0xe441e08301063e)) (q (w 0x136c0698989146a 0x1e0c233875306a6 0x119e1ef8245020a 0x1d4c23385c113dd) (w 0xf7c047824506a6 0xc42be826f0b02 0x119c0698a1a88cf 0xc4047857d0f06))) (q (q (w 0x1e4c3dc44678d6e 0x7a40fd87a907ae 0x38dc18f89810712 0x2a0c25f885916ca) (w 0x1d4c18083c11a66 0x27dc5098a2d1502 0x23c122835308ce 0x16042be83df04de)) (q (w 0xd94525408f8062 0x20bc20e424592c2 0x156427f426f971a 0x8ec42c88df0676) (w 0x2ca444187ca88cf 0xd344a980b712c6 0x256c4aa810512ca 0x23c1228951129e)))) (q (q (q (w 0x170601885810afe 0x1c861a98365144d 0xd9458a80b7149d 0x91408285c10e42) (w 0x916018857f011e 0x914390c3651419 0x2912122c08f0b82 0x170412287d786ca)) (q (w 0x9160188581011e 0x1e0c1b280d31499 0xd94526481f8afa 0x1f5c40f86b11047) (w 0x160404785c1048a 0x1564337408f8062 0x1d9442c88df066a 0x156628a8818848b))) (q (q (w 0x1bac43784b10e25 0x2ffc0e0833f15aa 0x15644a481230c12 0x145425c87a90712) (w 0x1a24320823b129a 0x1cbc5ae89470782 0x4144b286b70f06 0xd1c4a9858112b6)) (q (w 0x12c62be857f12c2 0x258c2e0cb290f19 0x25842c0895b0962 0x2552258c0310afe) (w 0x23c4a784b106b2 0x204a047c08f06be 0x20047198ad91c2a 0xe245ad89490baa))))) (q (q (q (q (w 0x14dc28a806f0f52 0x1cbc1b181050ea6 0x1ec35e87830e62 0x25444ad89610b96) (w 0xc42bf85810afa 0x23c1b3808f04ae 0xd02018c08f06ba 0x632047c72f0e76)) (q (w 0x1f1c558418d8c1a 0x12c6018896a8683 0x12c23c6c0310149 0x12c23ebc035069e) (w 0x672400c78d061a 0x37240b48103012e 0x6344e086df1112 0x111c5b487ad022e))) (q (q (w 0xe4442f81d9131a 0x19b444388af0712 0x7744008a890826 0xc04001878d0962) (w 0xc451187d7147a 0x180c55d41038a3e 0x1e3425881dd0206 0x12c2081c031006a)) (q (w 0x26b40b2803516ce 0x40e0188a230206 0x32923ebc6ad1655 0xa4462e82850e6e) (w 0x1ab438582c51596 0xa4655d869d0dae 0x28f408183450961 0xb7462048018062)))) (q (q (q (w 0x1eec11a83e709be 0x35840d281a70306 0x21dc42f880f1242 0x1c9445d8bdb0bde) (w 0x48c2dd85611896 0x8644d686090382 0x89c55884db131a 0x29cc563851f140e)) (q (w 0xc40083c10ec2 0xc43a784b108d2 0x137e258810306b6 0x1c9628585010029) (w 0xb14407cacb0539 0x2ac428a869d0e16 0x2aec35686d7044e 0xc44f3810309be))) (q (q (w 0x1c2c37a8aca89bf 0x8ac21b850f14c6 0x1a6432281370cb6 0x396c45248138dae) (w 0x31bc4a14819915e 0x203a40fc4f50a32 0x1f5441b87110556 0x134c29a82110da2)) (q (w 0x2b1c39483070ca6 0x207c45689e714e6 0x19b445588910d2a 0x130436a44d38826) (w 0x85c0198a3b0cae 0x20c443c87d300d6 0x134c19b40338d2a 0x110437586f1056e))))))) (q (q (q (q (q (q (w 0x1d84081856b0f76 0x1a5402689190f1a 0x9dc01988f1158e 0x217c1da88a50aca) (w 0x22ac45688010782 0x104c28f866d115e 0x29cc00184df1512 0x18e2019c7990062)) (q (w 0x17d430489ad03ba 0x1a5440f84b10066 0x147c33688ab1122 0x137c544878d0826) (w 0x2a2440086c50062 0x40c58d803109be 0x17841fe40338962 0x206408e85470a8a))) (q (q (w 0x8ec2de85bf1172 0x263456184450d1e 0xd6c0638813140e 0x147c29b80331576) (w 0x1d8408189e7158e 0x2a2400188010782 0xc4258878d09be 0x136685866e8067)) (q (w 0x1114347823b066e 0xd6c4098a071586 0x1c6c38b874f1576 0x279c29b84b10066) (w 0x20041e087610206 0xc426f8a890006 0x38a44a140338f1a 0x85459a806b85c6)))) (q (q (q (w 0x7040bf83c51576 0x8644c689ad0722 0x281c544896b09b6 0x15f451183df1562) (w 0xc401985810afe 0x9de1a28a3c8207 0x16042bf896b0406 0x40e08180330062)) (q (w 0x69c04081f30139 0xb5417188091286 0x85418d8b351096 0x288c1c8817f1576) (w 0x70428a83df140e 0x2a244b584db131a 0x15fc5588219135a 0x27601880330b02))) (q (q (w 0x10fc1f3871f0acd 0x2741a2896a82ff 0x8644d68609078a 0xc401985810afe) (w 0xb0412942038206 0xade35183190486 0x1ea46c9838902fd 0x18cc31087930f4a)) (q (w 0x155c22d86a3056e 0x1d842be851f0a6e 0x136c4c681c10a2a 0x18241e28a8912d6) (w 0x15fc5588219135a 0x40c01880330b02 0x56c6ee417f8406 0x694108804902ba))))) (q (q (q (q (w 0x203412e82610cde 0x1bbc29a882f117a 0xcfc46a885b10ba 0x190434482451ac2) (w 0x2b1c0bf8ac30476 0x40c3b08a0714e6 0x25ac26d898d0382 0x26b41e286091512)) (q (w 0x16042bf8ab10432 0xc41018a3d0066 0x27403582910c92 0x8644d68609078a) (w 0x25ac2be89e70a2a 0x1604544857f1562 0x40c0188a070066 0x20428b8c50813b))) (q (q (w 0xada040c9430a92 0xd2c4b5410388b6 0xc404e8a5502ff 0x60c04f80808407) (w 0x84c21f829f131a 0x2f6c1908567041e 0x21745b28b27101a 0x2b74574838910b2)) (q (w 0x28f418083cb0246 0x2b1c28f87530406 0x2a244b5857d14e6 0x26b43048761140e) (w 0x16042bf8ab10432 0x295432c80310066 0x206018896b013a 0x25ac5448e111561)))) (q (q (q (w 0xc401985810afe 0xe445ad8b66813b 0x7a40fa898d14aa 0x2ac410c89ad013a) (w 0x25ac2c080810afe 0xc451187530066 0x2761c8898c8067 0x2044b5835b0065)) (q (w 0x15fc4b040318062 0x2064b082270067 0xd7c01a418386a6 0x2aa2107c0810407) (w 0xd940698a4b124e 0x1adc04387831556 0x28644fe85b908d2 0x15fc1af8a330ec2))) (q (q (w 0x21e0408183041e 0x60e2bf858114fd 0x80a107c5bf0fe1 0x20604080870306) (w 0x204558857f044d 0x1e5415181768103 0xecc44b87ad199a 0x1b244a9408796ba)) (q (w 0x60e3d1847e82ef 0x2fb445588ad0929 0x89e209874f0407 0x134436e80150461) (w 0x89c3f887ad1856 0x1ea439d8793065a 0x251c4b3832f000e 0x21c082895b12c6)))))) (q (q (q (q (q (w 0x31c425b422781ca 0x12da148c729060e 0x187c31f843f1b46 0xa4419b8233025a) (w 0x22bc455885f1122 0xaac209869517da 0x78432f429f8dea 0x1c74031826d0a32)) (q (w 0xa7c3f884410c0a 0x4943ed82271596 0xcbc00387690a3e 0x1a843b580030782) (w 0x258c209869512ce 0x256c4a380e901de 0xd7c043894d020a 0x235c2b1422781ca))) (q (q (w 0x21644598737066a 0x1da428f88270f52 0x16d43ed829e856f 0xcbc00387690a3e) (w 0xc8603387ee853f 0x18140cf87370305 0x2b2c14f83210fe2 0x3bc0748227056e)) (q (w 0x258c4a386950826 0x253428f86a112ce 0xc1e0832f000e 0xd7c082895b0ed6) (w 0x31d20c1c0e5010e 0x60c4a486090246 0xf043b4810512b6 0x21c1af894f0006)))) (q (q (q (w 0x12e42ac418381ca 0x67e35b87830e5e 0x1824091824f1ac1 0x67c4a442278ed2) (w 0x12344ad8b0b044e 0x8ec2de85bf0fe2 0x258c4a389650d12 0xf044a7818312ce)) (q (w 0x25340bb832f000e 0x39428f808706be 0xc04086230062 0x17044ad4177806a) (w 0x11a419441838c92 0xd404085370306 0x5de01a835f02ee 0x2402127c5db12b5))) (q (q (w 0x1a2412789530796 0x4142ea89651292 0x258c4a882ad0ec2 0x28b2127c94f12b6) (w 0xcea14fc1e91c22 0xa3c11d85f3024a 0x1a2407580f30602 0x2a145408a131506)) (q (w 0xade29e858109b6 0xa7c15b8e1113ed 0xd4c0f4847b12e2 0xa7e2be8581049e) (w 0xade50580f112f1 0xca64c080f11425 0xed650e80f11315 0x1a2432089270055))))) (q (q (q (q (w 0xae11d87690a6e 0x11fe50d80f11311 0x125650680f112f5 0xadc35b83650056) (w 0x11fc1c283b506a6 0xae2c083290afa 0xac4ba80f1161d 0x204018824f053e)) (q (w 0xae0bb85810afa 0x48c38586eb067d 0x193c4a486d10c12 0x235428a86b7033e) (w 0x14ec29e83c1048a 0xc5420f8955129a 0xd1c4a9823b0c82 0x4144b286890afa))) (q (q (w 0x253c4b1858112b6 0x5dc040802b06be 0x67e4f1802b8062 0xac0cf835f0305) (w 0xae04081770b02 0x25ac0f48b4b1511 0x263401a857d0b02 0x2040188a2301e2)) (q (w 0x39404341778056 0x21e0bb80810062 0x2b1c22087f10405 0xc844c6874f14e6) (w 0x3940bb8345147a 0x104c50386950a3e 0x2043118b091576 0xac018808712d6)))) (q (q (q (w 0x60c6f6856a8307 0x209c44788b3103e 0x2c242098a070d2a 0xd1451e8abb0c46) (w 0x5dc4b5808103ba 0x60e015803101ca 0x250c44a81cb1581 0x67e31c8dc9103e)) (q (w 0x250c21f806d0e39 0x1cdc17682c10d02 0x1b743d287110e5e 0x281c040818d0c5a) (w 0x67a0e5c6f50056 0x26340e58dc918ee 0x2c242098a070d2a 0x28f41e08abb0c46))) (q (q (w 0x25ac04081dd068a 0x2b2c1c48003010e 0xac4f381770306 0x96425a8656833f) (w 0xce42ad846f08da 0x217c44888ad1762 0x226c14888af1156 0x181430087f10616)) (q (w 0x60c56582ab033e 0x1d843a789e7158e 0x1f6c3ea80030782 0x5dc1a28a3d0642) (w 0x188c58486950826 0x2aec503896b0102 0x263407480ef0a3e 0xac5398031010e))))))))) (q (q (q (q (q (q (q (q (w 0x2b0c107848c8307 0x28f41e083210306 0x29cc563851f068a 0x1a54001898d02ee) (w 0x188c5848413140e 0xc4043896b0102 0x9da0c1c02b1576 0x7041e2817d0246)) (q (w 0x60c0bec9ad0c12 0x2aec04086231612 0x21c4b5898d02ee 0x60e01587610006) (w 0x21dc41b839507cd 0x8e411a88bb0faa 0x48c11383070ac2 0xf141a28a3d0b76))) (q (q (w 0x1ac4d686090382 0x204311851f0432 0x5dc5038a73158e 0x263407480ef12d6) (w 0x1d840018031010e 0x23ea0cfc1830056 0x67c0be81cb83ba 0x5dc55d80810306)) (q (w 0xc043896b131a 0x6920bec02b0ec2 0x2b54406886f1182 0xffa0c1c1c110ba) (w 0x250c0d385670146 0x21bc0f988090aca 0x20dc1ca83e71c22 0x8ec11a83070faa)))) (q (q (q (w 0x60c6b089b90472 0x29cc56381c100d6 0x48c3048a89140e 0x1d84035c2770796) (w 0x29543118219135a 0x5f42be858106ae 0x25ac0bb80810a3e 0x21c4c680e901de)) (q (w 0x18e2043c0310056 0x25aa051c1d7031a 0x22f465b417d8056 0x60e45d88b710be) (w 0x1c6c38b804d1761 0x60c13886010616 0x8ec2df85bd1032 0x11141a28a3d0782))) (q (q (w 0x2b0c5e4898d0d1e 0x14dc01a8813018e 0x29cc56380310a3e 0x11a40438a0713ce) (w 0x188c10c85810006 0xd60be802b0102 0x26343118b0900d5 0x89a035c761018e)) (q (w 0x2b0c1a28a3d0476 0x3a403584691026 0x14dc063898d01de 0x279c04080310a3e) (w 0x26b40be8087140e 0xc0bb802b006a 0x2b2c3258a54833f 0x3bc07482c500d6))))) (q (q (q (q (w 0x1a7428a898d0e16 0x147c36b80c70d5a 0x21c4f380810062 0x5dc01a89ad02fa) (w 0xac0cf85811512 0x17540b289488057 0xd64a882ad0b66 0x1cf43168bd11bc5)) (q (w 0x1c4c0eb81d90e6e 0x92437a8949025a 0x1b74173876b08f6 0x25940b2878913be) (w 0x25444a682ad0d0e 0xd444a9803512b6 0xc4b380270d06 0x1ae01883750056))) (q (q (w 0x258c0b186d70241 0xd444a9803500d6 0x25344b380270d06 0xac29b800306ea) (w 0x1ba013c031055a 0x26e442e8bdb084a 0x252439886090246 0x17543c187690602)) (q (w 0x256c03d85cb0d7a 0x15f42c0803312a2 0x147c29b82ad004e 0xd9c01582570062) (w 0x9e015835d0056 0x136c5444033814a 0x25ac01980f1131a 0x277a01ac0270062)))) (q (q (q (w 0x1a1c0c68ac30dba 0x180c0a48abb1112 0x26b40f489e70396 0x2b1c04680e502ca) (w 0x2d9c01980f1131a 0x9c018896b0056 0xce0138a23006a 0xd612b8b1b12d5)) (q (w 0xce01980270056 0xc459d80f10235 0x2a242bf8ab104ae 0x9c019896b0b02) (w 0x246c4fb40278056 0x27f43468aaa8057 0x160c3e280028063 0x1a444ff4003804e))) (q (q (w 0x10da015c91b0056 0x18da019c4750986 0x370409b406b8c1a 0x2d04555406f8c8a) (w 0x258c342896480f7 0x2b2c64b82848103 0x276434289dc810f 0x29639b87a8811b)) (q (w 0x228418c833d0cf9 0x64103820b13ce 0x3be351801d0026 0x46e4b58b050f05) (w 0x20f2090cdb114fd 0x5de10a8b6511aa 0x3a2418d821b1259 0x2d946ae417d8ea2)))))) (q (q (q (q (q (w 0x2a640828a8e833f 0x80e3c987a4834b 0x692107c0ff1c05 0x8663b586a7177a) (w 0x10cc60a803f0aa9 0xb0c36e84ac8473 0x2943b986a307a6 0x93e3d487930f5a)) (q (w 0x3120cfc693033d 0x2b605681b909c6 0x316371842d0cc1 0x1ea212cc1130a9d) (w 0x2cdc4e04291874a 0x211214fc7390f26 0x1fc313848b0a5a 0xe5c41d42b78852))) (q (q (w 0x130c21c430b871a 0x6be3a881ae8643 0xca63b586a71779 0x1ac19ecc271bc5) (w 0x188c4a480bd1a86 0x18f45388de2867f 0x252405e806b03f6 0xb8c13143518c46)) (q (w 0x35dc3828ada86eb 0x6c00f8404870b 0xe56219842d095a 0x2f0c00f84090aa5) (w 0xe96256801b002a 0x11cc238841110d5 0xebc1488df0876b 0x1f3c3fc80f687a7)))) (q (q (q (w 0x149c72740f783fe 0xf2411a8bd287ff 0x3f408488ea8823 0x4960928ca0883f) (w 0x12b420484050a99 0x143c00d8015003e 0x384431e81fb11fa 0x30c472f44258b56)) (q (w 0x1e9455486d1042a 0x306c48844339a9e 0x1b7c19844b182ee 0xcc63d487ad0f2a) (w 0x12d607380ed0fb5 0x2a5a25bc4390a99 0x12d418544b982d2 0xf8425c819a8617))) (q (q (w 0x394185898303b2 0x2a5a25ac389152a 0x12e61c483d703f6 0x6ba260c3011cbd) (w 0xe1c42c817b16ca 0x5ee091830115d2 0xd2c51e83cb0b96 0x1d841c4864b1576)) (q (w 0x26b40f3898d13ce 0x134e4b58a5503b6 0xf7455d8bf515d1 0x28f4180831504ae) (w 0x26b426fca3d0796 0x25ac0ed84d30696 0x66a269c5cb14aa 0xe1c4c68159020e))))) (q (q (q (q (w 0x1d841e5812302f6 0x5ee1c48a3d0602 0xe240bd83311359 0x187a0bdc9e70696) (w 0x3f423a840504a2 0x2704296854f0a9a 0x1bd43db8e150e26 0xcc41d18ab91796)) (q (w 0x38f40bd84df135a 0xf7455d84d30696 0x295432685cb04ae 0x11ec4b589e71512) (w 0x16142c3857d0f8e 0x94618a86250c52 0x1b5c32583ad0369 0x119c3d9824487bb))) (q (q (w 0x1a243208e5f16ca 0xf72233c23b0602 0xc5a1eec6ad13ce 0x7c4368894300d2) (w 0x1a2412f817b0f5a 0xe24334823b042a 0x2aec1a58a3d08ce 0x29542e5825707ba)) (q (w 0xc5431286290f8e 0x2b0c2c28a8912d6 0x5ee1288bc90b0e 0x12fa045c08b052d) (w 0x235411041f190be 0xaec3d388df0da2 0x119c1cb838d0712 0x29344bd8751042a)))) (q (q (q (w 0xd946c88a4f144e 0x152c23342978afa 0x25944aa888312a6 0x1d54399872f052e) (w 0x1f1c12b8bbd0ede 0x2ef45bc825701a6 0x94418a85870d6e 0xd945fb425182f6)) (q (w 0x16140bd825112b6 0x288c1ab8ce882f7 0x5ec2c3825192d6 0x134e1b286ca852f) (w 0xd7c50944df8f8e 0x137e26f8be48a4f 0x112a0bdc17b052e 0x14b42a6429781da))) (q (q (w 0x6bc076841c8a6b 0x216c5b2882f117a 0x1c4229dc30110b2 0x1ec44d9453d89c6) (w 0x14746098adc8a8f 0x21745ed85610e32 0x2aea2a4c12315d2 0x156629d8a8907ba)) (q (w 0x364455d853b1319 0x89c544851d07ba 0x281c11d84bf0fc6 0xd8409183cb062a) (w 0x17ec0bd89ad12d6 0x156419d42279586 0x8ec18083150fc6 0x174c0ba43dd940e))))))) (q (q (q (q (q (q (w 0x101405781b90366 0x1534313854f01fa 0x6cc2778618815f 0x2bc2968e2f036e) (w 0x76c1b083dd022e 0x2ae44c683d112d6 0x155c1d783ad0746 0x17ec4f387610c46)) (q (w 0xf761b0896a82eb 0xcbc2acc31506d9 0x158e0ed83308ab7 0x89c0ba83dd0ab6) (w 0x5d656189e702f6 0x2cc22a8cfb09e5 0x27042028d350dee 0x1ce43c9854d0c4e))) (q (q (w 0x83c3c487a9064a 0x2ce4f383e11be2 0x5d60ba817f1479 0xe242fd83cb0a91) (w 0x15261a58a3c844f 0x1d844d6896b044e 0x33ec29680ae844f 0x1a8c71e87130252)) (q (w 0x1ba094c6f513ce 0xed2037c6d70d32 0x18ac20b84410bba 0x1b427e80f508e2) (w 0x38bc0d943b58d2a 0x8cc19d8117015e 0x7341da40af85a6 0x2bc05581cd9286)))) (q (q (q (w 0x159444888c707fe 0x212c428885315aa 0x2a240378abb1cbe 0xd2c51e83010252) (w 0xf74503896b03b6 0x2f2c37a822707a2 0xeb41d18ab9131a 0x1d8418a8389075e)) (q (w 0x17ec4f38ac714e6 0x1fd407682a8815f 0xaf437888f10fa6 0x137402587230f76) (w 0x248c0d3855f0ac2 0x5745b2880d17b6 0x216442e885f02b6 0xf2c0918ae9070e))) (q (q (w 0x4a62a4804b8602 0x70c1ee8a0712d6 0x186c4d680b3131a 0x29cc3b086230aae) (w 0x2bc33285fb158e 0x56e0ea83308167 0x2bc059856312d5 0x1f0c0bd89e702ea)) (q (w 0x382c51e40af99d6 0x25ac0018b030696 0x2ba2059c5fb140e 0x5d61e58123174a) (w 0x26b44b583610165 0xd840948a068167 0x29cc1d7898d0386 0x12a094c5fb158e))))) (q (q (q (q (w 0x34d2025c5fb0386 0xc942a981a1007a 0x26346f8810703ce 0x2f6c2b0851d0096) (w 0xf2c0918ae910ba 0x15242fd8ac714e6 0x26b405981290b5e 0x25ac3b083df15ee)) (q (w 0x3d405689428167 0x1e4c2a9840d072a 0x397c55d8d4f0e72 0x8ec2ae884b111a) (w 0x6e2094c3010d1e 0x2ac05681b310e6 0x224446383ff039a 0x212c42888530aca))) (q (q (w 0x2b0c0378abb1cbe 0x5240aa81510252 0x2ae44c683d11796 0xe241d783ad0746) (w 0x29cc3b086230aae 0x2c0c0ed85fb158e 0xc541b08a070006 0x2cc1a58a3d0602)) (q (w 0x279c0ed833113ce 0x5ec3e1896b0166 0x2b8a056cceb015e 0x243c482885f0aca) (w 0x942057c75b0ef6 0x34d2056c0ad0f86 0xc9c18985530022 0x1b7c14d87108167)))) (q (q (q (w 0x289c1c889788253 0x6ce0918948834f 0x6c20481130aa5 0xe54256801f002a) (w 0x34d42a641c38dc6 0x5d20e6c7a50c4e 0x5d64ca89f7088a 0x26cc4ec8acd13b9)) (q (w 0x3582113c2d51796 0x8ec4a389630a76 0x25944a782519292 0x21ec0d7429b875e) (w 0x88446d88310fd2 0x1d443448215062e 0x28aa154c23b0602 0x2adc02542bd95aa))) (q (q (w 0xaf44258e5f1312 0xa6c4a789490cca 0xc043b48389075e 0x251a14dc32f000e) (w 0x1da44b389490096 0x253c128832f000e 0x5d435b87b68097 0x26cc50081d10f12)) (q (w 0x2594154896282eb 0x1e543c9822702ea 0xf846f887a90da2 0x269414d804b07a6) (w 0xd3451a404b8aae 0x12e025807082eb 0x12a113c6b71779 0x1f52025c36513c6)))))) (q (q (q (q (q (w 0xf1c41b82e500d2 0xdf40928411051a 0x14ec1548bd304be 0x8ec3348acd0d12) (w 0xcbc00383010ed2 0x1b446694251842a 0x21443868957115a 0x2ae41f8831d0dea)) (q (w 0xa3635087510712 0x1a5414682910f59 0x2594350876b0236 0x251c4b1821504a2) (w 0x1de4001894d12ce 0x46e4a7830107be 0x26cc4ec82a913b9 0xebc6f883310da2))) (q (q (w 0x1c408d83d303aa 0x12e4f183650096 0x12c4a883650159 0x397a025c0ad02f6) (w 0x46e18082a918b2 0x293a0bdc7c71499 0xf8c72f428d8f8e 0xc0442f87e9097e)) (q (w 0x25ec0838ae48523 0x1b0436887c704a2 0x16c41a98d090552 0x34c3c14251815a) (w 0xa34128817b0d56 0x301c05685b108f6 0x2fec0258ba70096 0x1dfc0e6404b8096)))) (q (q (q (w 0x2e9a0bdc72f0e66 0x12c0e6c36706c6 0x1e4c1ca404b815a 0x353a128cd4f102a) (w 0x1c9c026428d8f26 0x2152026c6730676 0x2b43e3829b86b2 0x328c69a404b8096)) (q (w 0x1ea42a6862707e6 0x2b639787330f4a 0x109215ec01f0225 0x1ce4219432783ea) (w 0x235448787e90962 0x1034481433b920e 0x1ce4368855306fb 0xed61c487a90f5a))) (q (q (w 0x23540bb80e50676 0xdf429a433b920e 0x38543868aaf0da2 0x22b435186f50f6e) (w 0xc7423388511556 0x1d841c483f11572 0x15f410a804b13aa 0xb0c555437d8602)) (q (w 0x1b4436e8aaf0552 0x2943d6872f0f26 0xd2c519837d0f52 0x1dec2c4896114fe) (w 0x1d243b0804b0676 0xdf61a589608677 0xf4618e83011711 0x10445a681250615))))) (q (q (q (q (w 0x1fa41e887610602 0x1d245568a6510be 0x2aa43c8833a87a7 0x12c50c8ab113fa) (w 0xf76193894e8677 0x1ce439485c50f49 0x85446a84b11cbe 0x23540bb80e5076a)) (q (w 0x241c3f48963076b 0x29e448d877b121e 0x25ac2d3857d064e 0x1d8419d83dd064e) (w 0xe9400a82bc87c7 0x18f40fd88fd0a1e 0xc9c1d783f31946 0x20e4034825e857b))) (q (q (w 0x259418183971212 0x6bc4b38947124a 0x237c46d87e90636 0x8540bb89031056) (w 0x8cc4b589630d26 0x44c06480d5011e 0x30ec12781f707de 0x103469a84691946)) (q (w 0x153c2a6862701ca 0x1eb43d486d10e72 0xdb41ee83e3057a 0xc9c4a8833b064e) (w 0x1ce42a640698676 0x241c3f483b4811f 0x36e418d40c9921e 0x1b440728903049f)))) (q (q (q (w 0x14d43d2854f081a 0xc0e10a87930a5a 0x103437b8d7308d9 0x8340628661155e) (w 0x24343f4889307a2 0x1624222877b121e 0x1cdc3c986ad14fe 0x1d2436b8d4f036a)) (q (w 0xfc41d683891432 0xc455589d51572 0x58455540c580de 0x83458b813707f2) (w 0xd2c51983d31456 0x1dec487896110be 0x1ed444285890d2e 0x27543248761018a))) (q (q (w 0x1b5c6f8898713fa 0x31650c8ab10e92 0x58633089690aa5 0x1c4437b894d1571) (w 0x25345e541b58a0a 0x88a0dac3a3036a 0x88e1d18ab91796 0x1e4c0b081b50729)) (q (w 0x1e941d687370e72 0x1b5c06283270f5a 0x2ac2034c04b00d2 0x316034804b1732) (w 0x10940b0c14d0a9d 0x1dea0dac36f0b56 0xc0e06483030afa 0x3b441c82df0115)))))))) (q (q (q (q (w 0x397c18d8909060a 0x234c41887e9171a 0x1a8c527822111b6 0xdc438887130da2) (w 0x13b409483b705fa 0x11347198621126a 0x136c61781dd03e6 0x255452284250a2a)) (q (w 0x854064877b0b12 0x294452688bf0606 0x1a42ab87c513e2 0x29e43ad8389018a) (w 0x6d2045c06910d2 0xb7e03480c50a5a 0xc0e3a88b650769 0x26b44a183c51af1))) (q (q (w 0x10940e581f3037a 0x21c41b783058b56 0x288c50383890606 0x2fc17e433b94aa) (w 0x114c12184890582 0x2b0c2d38ca30632 0x1a0c34a86891512 0xb7c4e085050676)) (q (w 0x31403486dd0dbe 0xc144b540bf940e 0x281c1c4830310e2 0xb7e52a8abb1446) (w 0x2b0c2d382c3053d 0xb7c34a86891512 0x2fc3d2872f0e6e 0x1a40458a071576)))) (q (q (q (w 0x934513408b818a 0x266c2518a2b00c2 0x139c07e81410296 0x189c4aa861309de) (w 0x15f431981fb0a9e 0x324181877b10b2 0x2a1c45f82850a0a 0x28344f889bf149a)) (q (w 0xc12030ca790f8a 0x25ac2d58d91013a 0x2a2204eca0710e2 0x1a0c34a8ac304e6) (w 0x27446a83030442 0x2aec52a8751042a 0x1e4c0308a071446 0x1b7436f87390f2a))) (w 0x1eb43d487610da2 0x18606280690116 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,15089819494550180372486),(3,1491011),(4,66527433515093),(5,40878608940755437874414784485063458950),(6,981897982156128310),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(19,139096274690133),(21,1026930677478531177),(22,1135026966690889852),(24,8486511172590022500448),(25,954878033323925636),(26,136351589933176),(35,9298172442926567202940),(37,139102515896407),(38,19608222563468536569923854163635388438),(39,9335174023512558469308),(44,113260906021007),(46,9076798002144061571207),(48,76473708702623680347570263),(52,76473708635058690820735063),(53,1013430327178428575),(55,9335092958717722132648),(56,136902150914102),(57,609136625549358436973267959942),(61,8486529217774857560160),(64,1035953268822319209),(67,1139510223205400738),(70,1035953269560516713),(71,138003206545604),(72,62871706577752443885592712),(73,139102516584605),(76,130302598054029),(79,389300641935207681905832873525591345864708),(80,75264155680188201428222120),(81,74961702787801061480702072),(82,16980402364),(83,557140121105045931358617329814),(86,76473671809142132414521537),(87,2454458795566506023752210066104342),(88,67103020661321796974485639),(89,4807495641106408451693006390984883),(91,31133566480215799031472148),(92,138555109081153),(93,1022576255735541137062188507191),(94,106113677393950),(98,76473708684609281838088279),(99,139103590326429),(101,981897982156111924),(102,1035947774888738918),(103,10404368998033204142103),(104,68010047270111171421732997),(105,9335174033409303806120),(107,7342691439533838475398),(112,117661972979867),(113,968373436022988947),(119,9076838526290880299092),(122,812120101421584147895967621137),(123,3099179116718851145732),(124,9150292209824074612856),(129,69823768049933640136982681),(130,136904701649097),(135,13208364209366677250121),(141,762647537981720837778584281129),(144,75264709114047156185727048),(146,93696104843578564000686087),(147,1013428677374501023),(148,1139541561568633005),(150,9076843046387410395302),(155,129757876101284),(161,1013428677307343007),(173,9334921799390081573021),(176,972894631594565785),(177,1139536611484385437),(178,3247018816873397919775),(184,1130525566757953671),(186,1121521664493649974),(187,126039851215756278637076500),(189,9335174033409236967624),(190,51177428023221085793878941840464576518),(191,136352395354232),(192,31133566511758590756855830),(193,849262534098836176721727119398),(194,9335097462319832473769),(196,139105000005837),(198,9150598493085333971064),(199,837758051981418645),(201,8449622213886123122823),(207,126034981293335217824931860),(210,8523350635683787833428),(211,7084369465202650300469),(215,11363649242107862130708),(217,711652309847171095),(218,626472621581212741459324076200),(221,136904633532470),(223,128150748948012475185659933),(225,5132036482521540800242596785127576),(228,12581201908815595192340),(229,9150598489234023325816),(230,16711491681),(231,9335083939422497161373),(232,981897982156013608),(233,549694344805174999790585561236),(236,123708950970527),(239,1121523314164293729),(248,15975344272682642743337),(253,123709555335328),(254,5111776354931606614421562975297691),(255,67),(256,16711688246),(257,16980476123),(263,118761551274131),(268,9187518990730251731028),(270,1040449724912705683),(271,10773348923201055662084),(272,107598678076772488547999780),(273,76473265890690621108625570),(275,136905708183753),(278,810742502202318980),(279,125357010518181),(280,1026915284316102788),(284,8560320698775210991749),(288,9150490368207477612664),(289,1044962121036144816),(290,8437739917780722073242583626604582),(293,8523260544995784310824),(295,1607818055877165076),(296,1139536614101991593),(297,819750800968704134),(298,1035923583082487942),(300,534854480019622002423021846660),(301,1013420430365892761),(308,1035937876733272169),(309,1121520016233308313),(310,900803498021822473),(311,8621046651157975999391358970568708),(312,103366958029716727928602697),(314,7084410015749225414812),(315,1116992223658836022),(316,307041168638452088749129302044),(318,105565935476894),(322,102266259734690),(323,1139538264443338925),(324,107598678058758090038738980),(326,16980418779),(327,93997782959226897801060393),(328,130870020457462092513321001),(329,93091568025196665124528169),(331,11363649242107862032389),(332,6936696433977102311557),(333,16711589952),(334,1139514071697440930),(335,626473529124141192270933729400),(340,3984960646211910934569),(342,810733705034899477),(344,217903744076398367667885776903),(346,11437512780695877312527),(347,5030612053893889987726438007087224),(348,108210298305266000844955695),(349,886396201694690895436865437737),(350,626466576952128180761667281076),(351,128452426897000134244352014),(353,1108012517094449353),(355,108313439338637),(356,1135013219238117430),(357,123708951290016),(358,1040455223679312073),(363,707149264137011284),(364,14610298719827592028177),(370,32038895664264827462058000),(372,869296994543485073),(376,9261373529272213880982),(377,123709488275589),(383,1062973220607885481),(385,126039851706650290509226025),(386,53174251895112628210673572425148891177),(389,262463237855265752723526688774),(390,123708548309145),(393,837769598330101906),(395,32644797613767974375989252),(397,1387141674136010772),(400,1026935627428962436),(401,1139538264443166921),(402,16980418748),(403,1139534415078629529),(404,136904701550793),(408,9334921799390081581215),(410,1396149973036613654),(414,68010121106629811141607576),(415,8302007721202682101790),(416,136354475212865),(424,76472860098353095052034078),(437,102266461036706),(441,4828598669015099560052797649971023293461110822),(442,89464347867006408698503176),(443,13134545706772720951337),(444,8523368657784919367830),(445,126035017979635242799349786),(446,123158255820896),(449,8560320698774204096645),(450,9335124485015967522982),(451,2393557084698662332589892580884502),(455,11474257655553352679453),(458,1031444175731146949),(462,7121262956101197283358),(463,13872496536165005320245),(464,869298643609600157),(466,68916815457829984342179988),(467,139102919336093),(477,8302003224201131188381),(478,139100838805666),(487,869299743725289634),(491,9335065929974206136480),(492,860288145685758111),(496,139101979811997),(498,16979435581),(501,139103590228131),(509,8781695141207319584934),(510,262470492295739760873408970758),(512,32039670540121858879045636),(513,105565263495222),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(520,11437512780696078639145),(524,1013431975439179921),(526,7261835529744121302002566739337220),(527,8265100695865148883040),(528,8449581680390569533588),(530,1139534415078359193),(538,1026937276964864197),(539,954875284611965060),(540,1026932878649892996),(541,1026937276696404100),(542,1026937276964839556),(547,1396151622304178198),(548,11363739317949035880468),(549,11363649242107861958661),(550,1013398437112578076),(551,12027736550504854511622),(557,1040455222470844551),(559,1032478869355378396349382189109),(561,963883583378350214),(562,1035941177416278150),(565,138546787123254),(573,16711999704),(575,8412526031313100775445),(578,1008912429671514166),(582,31133566511758590756855849),(583,1121514519010713753),(584,75264118773201901591314632),(585,1121501870599700534),(586,7084360458005006254101),(587,107598198429891477224464425),(588,15053020595190753755202),(590,923326993851793540),(592,626473529050426283463456137378),(593,932334193106534532),(595,119989097627488584571437060),(596,986377388634980484),(597,1026932878649893001),(598,119860593524899),(601,113643491687314119574593577),(602,23112503762721255109132544204644845269085434585094),(603,68916741670855888527229060),(604,626465669999509052205881262141),(605,981897982155915292),(607,11437445230550093045801),(608,11363649245956488470569),(617,136899465838644),(618,1071980419862626473),(619,108203214755541699263078479),(620,1013398437112283152),(621,123708548292761),(623,16710901812),(626,1062977069301235887),(632,131401304367238),(637,136902083084342),(639,108202919607636518030991401),(644,1040449725315408017),(653,107598124629397786098835497),(659,1121506268646277172),(660,886400735498763035595321565225),(666,120411020501188),(669,93997782959210404992327709),(670,1071986468653228208),(671,102763306808175503287689289),(673,12544200349672429617172),(675,12953346088),(677,16980590653),(684,1116992774421545013),(690,3383639),(692,8412616123095850721344),(697,999917878962077846),(700,1013428127551529110),(710,574473094970082798742581878982),(733,3247018816873397895199),(737,232759326963785807757710770198),(739,16711688244),(740,2109620692289638961272484285153300),(741,8053588008),(742,3137895),(747,626467483794048822777889587368),(751,119688268305299409180672066),(754,123314344747336099095494722),(763,59489605696771159777096836939048624165),(764,761165517469425716),(766,9150634525732254580777),(771,5131749246880417996583131498848297),(783,1071984270166769830),(787,118761551708293),(791,74357239909522245437104278),(797,68623504908037309383305790953674416169),(801,1121518367436087446),(803,15436906723),(805,9335083936125573103778),(808,76471679389618445088997536),(810,4990022473165680938140083596443780),(812,1116998820728602676),(820,10957829906074121445417),(821,108202919607636519910301769),(822,102762421305909871135760404),(826,534855084371945943980223701127),(829,13208364209366676987945),(831,118761551470739),(846,1139536614907257008),(857,11400551742402673942569),(865,16913006713),(867,1013398437112299536),(870,8560262142083443769477),(871,9335178528762594345141),(873,9334903780586948034588),(884,9298230997419579277484),(888,1648378493358686254),(893,131407076245678),(896,1139503075641204841),(912,1121495273529933876),(914,1013429776953188485),(918,136902083084340),(927,626465367140761254057028124768),(964,139099899183261),(965,123157382897716),(971,138555311210682),(973,15033630785),(981,1013428677307277465),(983,76473708689106284932571256),(988,981897982156275784),(997,1121531562515243209),(1000,1135044007576961088),(1002,1787965337157812228),(1003,1139536614974365892),(1004,123708548587673),(1005,1823994134176776196),(1006,1842008532686258180),(1007,107598678076773038304157764),(1008,13245311748956566044734),(1010,136904768676053),(1011,1751958533056086060),(1012,3547445),(1013,8523409182482702393513),(1014,15976019915980706971668),(1017,69218825511269061470003365),(1019,123709957988512),(1021,954875284611965093),(1022,26296534901074886576562205),(1025,8302039248048467902494),(1026,13872496534515737878569),(1027,3547421),(1029,12953493558),(1030,3514655),(1032,684626312559992873),(1033,626467483794107376170584940706),(1034,139103590449321),(1036,844310773941694655622130622502),(1037,15033630841),(1038,1076486768806142126),(1040,626468995062089370050976153762),(1041,1121521661809295424),(1046,10957658747848140128288),(1047,3481897),(1048,3547433),(1050,124826092160020613624643610),(1051,1783483730447679532),(1053,1819512527466643500),(1059,1013428127148531847),(1060,125908511531209),(1062,257522055762161382530610438152),(1063,3121461),(1067,93998262606108460088836164),(1071,3547447),(1072,1031441426146336915),(1074,16710983744),(1076,105565196853300),(1078,1139538264174731440),(1085,10920940888539839766533),(1086,626468995062080380993931813032),(1087,129757876101316),(1090,9335083931727190958242),(1096,3481929),(1097,3514697),(1100,756685010740740136),(1101,14610298737421724516418),(1102,1026900988382969956),(1103,900800198816596040),(1104,954843394345042004),(1108,12147228712),(1110,3481957),(1112,13208413752811003355174),(1118,3481959),(1122,864771401797632064),(1124,1134987379439861884),(1125,963850593599782998),(1126,819735405523927094),(1127,1035908187637710950),(1128,83572682702980),(1130,3416421),(1134,31133566412661804285370376),(1136,16980418747),(1137,1013428677844263072),(1138,1031448023216103557),(1141,1008886589873487968),(1142,123709555318944),(1146,810728206269186100),(1148,981897982155816976),(1149,9150598489234090483832),(1150,1139531116745236680),(1151,1062977069167222960),(1152,2393581855892634949342602126073897),(1153,107598382910851808959569961),(1161,8301994210401719582854),(1162,1134992872366907445),(1163,136904768807128),(1164,3383679),(1167,12886147197),(1171,292184982837829966172917243945),(1173,8523364151435908554902),(1174,419247152002633912475140212974032112369668),(1181,138555176591484),(1184,215421516141055859897210675204),(1189,1031448024021803144),(1196,8449581680390435315848),(1207,1139514621251829917),(1214,1031441426146566297),(1224,9335065928323797557396),(1230,11437661434118532382758),(1231,711649014467035166),(1232,108312969494662),(1240,1013431976445812881),(1246,15033958525),(1248,1117012568181407864),(1249,118211795656857),(1250,626455997559808350312398586006),(1251,75264118746180302954217619),(1253,123709488226505),(1255,126033763704625420093005844),(1257,1022571721747150195846537592854),(1259,702645113142878293),(1261,287233222680611878381157646344),(1265,1139547610291798184),(1268,1013427028107010208),(1308,1076486769879949486),(1325,963886881912594521),(1327,125358553636981),(1328,9076798003793396162710),(1329,139101979844796),(1331,8486403092793753395252),(1332,1139540462594072772),(1334,70126147164355531113824388),(1335,123709958062287),(1336,1139529467276435661),(1338,1116972980930379896),(1339,70126147096801536703266948),(1340,125356406153333),(1347,981897982156210240),(1355,981901280825409620),(1361,981902380337037398),(1367,1008926177124515936),(1372,1139516821281816738),(1380,881448370657337257603008897060),(1381,1139514621721690274),(1382,3800484172986658979881),(1386,3383607),(1390,287228385538451353318900097044),(1391,65892360838755939798630540),(1392,1013430327178879136),(1394,1139540462594072724),(1395,11437512784544503603222),(1396,11437373172956055117855),(1398,689133764974657566),(1399,136904500060260),(1401,7969952822025367494789),(1403,84120693112872),(1404,76473634933671680831619234),(1405,1067469668241670228),(1406,16980566252),(1410,119305065365576),(1413,119305065463880),(1414,1013427028241064089),(1417,9076811516241478590614),(1418,136899465838632),(1419,869283249036984350),(1420,103669669072943054303297556),(1422,977365238222078024),(1423,2941271),(1424,2548021),(1425,36572293687334791633207316),(1426,119989023840511190087385094),(1427,3416405),(1429,1139538264443338948),(1430,8707894651363880632489),(1431,84116934934568),(1432,4295409704),(1433,11400380605617169367072),(1434,160950945671151468505186172948),(1435,972894631594926281),(1437,84120693014568),(1439,116561118240852),(1445,123709555286176),(1446,11363739315200122454036),(1447,262470492037476332793191841836),(1448,138555109081185),(1449,7933005284632488460420),(1450,139104999710901),(1451,3088693),(1452,118761685950612),(1457,8560262140434176327816),(1458,3416373),(1459,92919001186358),(1460,16980222140),(1463,2352977417163207235219136799080468),(1465,977365239832690760),(1469,15643230826159879274527),(1470,3514709),(1471,217903139613466041255649902612),(1472,6641553030194527731764),(1473,725165861937872960),(1475,16980082797),(1477,8302007728899599098006),(1478,3383655),(1479,2941285),(1480,1139541563179573456),(1481,107900983300638041969311782),(1483,102762974708232081482604564),(1484,123158188204128),(1486,1139538263033618601),(1487,12886147193),(1493,136903425425460),(1494,16710549556),(1495,954873082366664793),(1498,93998336330025013019721750),(1499,8560320698775009566884),(1501,11363716812595618291732),(1502,1121531562716471497),(1503,11363716799950899028004),(1505,8412697195593711812805),(1506,113944505508479128345944084),(1509,106115355779234),(1512,9224371956382669463709),(1514,1396151622304178214),(1515,65894390187793823386845316),(1517,3514711),(1519,89464348029142593159110694),(1521,102762273731957281459183645),(1523,16912679009),(1524,100067437764742),(1528,14610375307411482837058),(1532,257522057164172478927826354196),(1533,105565196656692),(1534,13208332683068834390054),(1539,105564391350312),(1540,15348236069760230293592),(1543,138551351017569),(1544,1026940575633997924),(1547,138552692973652),(1548,1031443076219117701),(1551,16912679033),(1552,7084252354570109820981),(1553,1121524414547656776),(1555,1013428677173125280),(1556,1121531562716471449),(1557,16980025517),(1558,972895731307806868),(1559,123709958037705),(1561,1139531116677685405),(1563,130857454641328),(1565,1013427027637182621),(1567,102763306749625409194074141),(1568,2150128559605231334346751075393563),(1570,74357239914028594649227462),(1571,9076811514592278274246),(1572,972895730301067411),(1577,108203214755541698256355366),(1579,103367511454560235886788630),(1580,139104999022653),(1581,1035937873579024425),(1582,139105000005820),(1584,138552693170260),(1585,138551887863880),(1586,138550679904310),(1588,1062977069368484009),(1589,41211057931422660685249863994376003623),(1590,8302021240249378193558),(1591,812120101089506725772176728081),(1593,136352327770232),(1596,139100838797477),(1597,812120101642945084477399400456),(1598,1139540463466348708),(1599,16912678977),(1601,16912769145),(1602,138550545686580),(1603,123709554950239),(1604,1013429776952729733),(1605,9076870068535266418886),(1609,2454463750953809558977229491585032),(1610,102764192319443386287931460),(1613,9335178488075764588690),(1614,9150589481488032718968),(1617,123709353959584),(1619,7932955736241568268438),(1621,103366958002694580072947734),(1623,8523395679932775022793),(1625,13134604256868827963428),(1629,93696104699460627078701094),(1630,255046176679795867854066466838),(1631,108203214755541699262603271),(1635,107598678076773038438522948),(1639,1139516820744863892),(1640,8781695141208057897161),(1644,74357461157846294518423702),(1646,136353804632183),(1647,1040449725718405270),(1649,4219251282054889266484086431613062),(1650,7969961829224622252167),(1651,102762974726249779869425732),(1653,16644571233),(1654,138553498476640),(1655,16980336828),(1657,1040453574143418569),(1659,70126220906306276918108296),(1660,8523368657784785150088),(1661,1117012568382709880),(1662,118211795853513),(1663,963880279541031001),(1664,8458066897759923964227587458506773),(1665,123709957972128),(1666,123709488275652),(1669,2941239),(1671,1391648022676807718),(1672,136903627808916),(1673,139101979713693),(1675,9076798001593969721415),(1676,108202698242201285109932073),(1677,70125667467949770584162437),(1678,574473094970082794893887996036),(1680,138551350796352),(1681,1008928925903593630),(1682,7969952822025031950483),(1683,1396198901773951014),(1685,16711868617),(1686,69823657410009289765077124),(1688,9335178519965427450037),(1689,136904701681880),(1690,1067478469435760772),(1692,93696104915636158038458375),(1693,63778253305456582278062212),(1694,1139534415481462938),(1695,981886983952621719),(1696,8302007728900203421856),(1699,138549740380200),(1700,136350716665896),(1701,105564391579688),(1703,16980590821),(1704,138549739921448),(1705,129661574212671980068962324),(1706,812120101569158107083049582600),(1707,9076811512392851906713),(1708,123156577591336),(1709,4990042280206309504225034221305990),(1712,1396163716931960863),(1714,1035941177416278183),(1715,1044961022799421613),(1718,1121526065091354820),(1719,9076770979996407218326),(1722,37480722203628425615786021),(1723,16980476083),(1726,1031448024021876937),(1727,123709488275604),(1728,1062977070509400240),(1731,1013428677844263113),(1734,13909376486572957155350),(1735,1121518367436087431),(1736,972894631594533017),(1737,586853704731496090487578239174),(1738,136904768684247),(1740,118211795460249),(1741,119311306784854),(1742,1013431976446140569),(1743,589329584920792349826102902918),(1744,93091900318791571029073940),(1746,1121520016569286804),(1747,1121520017173192864),(1748,123709958062281),(1750,118211795427476),(1752,1121531562716569813),(1755,8302034751047723122833),(1758,123709958054089),(1759,972894630990553221),(1762,139104999710877),(1763,9076770979996205965462),(1766,136903760986196),(1767,139104999710893),(1769,1013428677843878047),(1771,1121531562716569815),(1772,1139514621720789020),(1773,136904768757975),(1775,93091568137790504300855325),(1776,1139538264443338916),(1777,119860593524888),(1778,8523368657784919343254),(1779,8412679160296561352741),(1783,8560262141533687939208),(1784,139104060186781),(1785,16980271292),(1787,8707908163813707849909),(1791,1139541011276013700),(1798,138003005079700),(1799,74356907868128918665355417),(1800,123708548317337),(1801,881448370657337264749968695332),(1802,1139541563179376841),(1805,999917878961954963),(1811,123709554950289),(1812,123709554892945),(1813,1013428127618572441),(1817,864795044384989340),(1819,11363577191111095369757),(1821,959377234703098004),(1822,117111478493317),(1825,89464348029142593159110664),(1830,1013428677374386321),(1839,11363649245956354228265),(1840,1035941177416278159),(1841,17613609726801645310645872814238875652),(1857,93091014645392451370721300),(1861,139103590424733),(1864,8523409190730717511876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1846a787390369 0x2ff2030c069018a 0xd5c4b040698476 0x12c55887c51496) (w 0xf2c057408b80c2 0xf7c454409d8c12 0x169c6b0833e815f 0x2fe4b286bf0476)) (q (w 0x76204ec1230139 0x215a062c949017a 0x1a8c4b280bf0c82 0x16242a6895b081a) (w 0x1c4c062809d0afa 0x21c5e585050dee 0xd5c4a6880b1bc6 0x2d543c987950e72))) (q (q (w 0x2bc34987450da2 0x30ac1d487ad0dba 0x267c0f18330815f 0x6c00a801f095a) (w 0x12c0578962817f 0x25ac045806106ae 0x912057c06106ae 0x190411d864f11aa)) (q (w 0x16245228103149e 0x266c54383cb013a 0x14b420684c90da2 0x2c342aa8ae503ba) (w 0x1a4c08585ab084a 0x27c452689550e8a 0x22c030832f0f8a 0x1f1420140c9815e)))) (q (q (q (w 0x32605780610192 0x48c19a823318d5 0x2b5431984e704ee 0x270443785050dee) (w 0xe2436e83c5060a 0x26b4399873d0a5a 0x72c586899115ca 0x21c503810b0b56)) (q (w 0x30a081cc2b13ce 0x7e417680750152 0x15341638b37031a 0x169c6518c2f0a2a) (w 0x2954081896a80eb 0x18404580af0192 0xc941d48b9e8153 0x2a46a78739161a))) (q (q (w 0x2c344b5808b00c2 0x22c0548d4f0e72 0x2ae41de406180c2 0x1841b089608117) (w 0x140c24440a98096 0x2ac40548b98815f 0x139414240a98096 0x1cdc3ca818506d6)) (q (w 0x2ae2064c6af0dae 0x187a081c2f709ca 0x1d0c3bb86a50492 0x3c31f831308c6) (w 0x103421c864f0022 0xe2418f80e50aa6 0x14b43d287a90da2 0x52e140849f0f26))))) (q (q (q (q (w 0x7c05f83af0225 0x2fe19383a5002a 0x2fc36e850f0e21 0x2fe17b84d50296) (w 0x5c06c89130165 0x14b43d287430626 0xc9c6f140b38f26 0x2594087895a8297)) (q (w 0x2cc0a5886d0d76 0x1bac37a86470eee 0x1fa446a8b8d017e 0xe7c4878907120a) (w 0xbdc2ab809d0602 0x29e40458281064e 0xc9c4a840bf865e 0x52c05f89628297))) (q (q (w 0x1ddc05940bf864e 0x135431086f50c8e 0xd444ad81a3185e 0xcbc05f857d0b12) (w 0xa0419382f70aae 0xc9c1a489530116 0x2043f5895a8167 0x258c17b83270d22)) (q (w 0x2a404580b3064e 0x2ce030835500c2 0xc9c025809d0189 0xbdc28287130d06) (w 0x256a05fc08b0dee 0x2fc4a940c58b12 0x13540628a790692 0xc9c17b808b0dee)))) (q (q (q (w 0x2a403080b306aa 0x2ce0548327129a 0x2a4059832712d5 0x2b9436e83a48167) (w 0x143c31940bf91fa 0x23f45438621018b 0x25542d5842503ba 0x14b40b0414b8aae)) (q (w 0x6162d381dd0c42 0x52c6518c2f12aa 0x7e20a5c7c50aae 0xbe414e81b592de) (w 0x76626a825b05ce 0x2cc2122c627096d 0x10940ee899b013a 0x1a442c4874504ae))) (q (q (w 0x1f144aa8a4d148a 0x13b427381d884e7 0x169c6518c2f0286 0x52c3e289bf04e6) (w 0x188406289c08297 0x25ac2d581cb11fa 0x184054814b0aae 0x20c67141cb8166)) (q (w 0x44c0fc801705f2 0x65428a81851c66 0x40403a8a74830b 0x26c0c28087161a) (w 0x634296854f032a 0x2e743d286dd1382 0x1aec617829f056e 0x169c28a8ca30f5e)))))) (q (q (q (q (q (w 0x52c4f385570396 0x1d603080a90166 0x1c4c16a87fd16cd 0x48c5da84468203) (w 0x2b0c2228b670397 0x263428e81010d4a 0x16ac21281e9048a 0x25ac5118a8914aa)) (q (w 0x17d430984ed135a 0x4063b085050936 0x40431985ab12d5 0x2cc0a580750a0a) (w 0x52c01a80610152 0xd605480b300c2 0x96c17382f90369 0x50c27684e709aa))) (q (q (w 0x169c65187af185e 0x52c4f38075006a 0xd605480610166 0xfac6a780c904a1) (w 0xd6030803500eb 0x18613887270cd5 0x44a054c5ab0f55 0xd944b040b381aa)) (q (w 0x40602580350193 0x52e14888e700d1 0xd7c23d8a191556 0x12c4fe80350b62) (w 0x12c5258aa912c2 0xd9c0258960836b 0x29fc01a8101036a 0xd4c4b041018096)))) (q (q (q (w 0xd408081b59466 0x1cdc6fb41018096 0x1b5c6a7832513c6 0xd408081d98d56) (w 0x4041b389608203 0x46a080c04b006a 0xd943978a4b1a1e 0x28cc50c823b044e)) (q (w 0xd9c1a9835f13fa 0x9ce3b7822684b7 0x2aac554825b12c1 0xd43bc81010432) (w 0x2caa025c04b0006 0x109c3588bbd0e62 0x12e01a81010096 0x254409183011979))) (q (q (w 0x16a41b2835112b6 0xc0c46f80688203 0x8ec0808a0d148a 0x293a080c7790b96) (w 0x13ea10cc965064e 0xa6c080425b8402 0x96c2d4847b0432 0x1b7439c82448203)) (q (w 0xaf410cc7ad0f52 0xd4080804a84ef 0x1ea469a808e8203 0x23e19581110f5a) (w 0x1da418b81cb1329 0x72e45e8b7a8223 0x27b44cb823b00d2 0x284a088c4450222))))) (q (q (q (q (w 0x44608889f70552 0x262c148c2e30ff9 0x280450e89ab127e 0x18cc01185f50222) (w 0x147428286d11a6a 0x369405f8ae50aaa 0x7740f981e9029a 0xf7c1978369084a)) (q (w 0xf9a088c5a908f6 0xf1414dc2e310e2 0x69c4cc89330606 0x7740f981e913de) (w 0xf7c2128353037a 0x13bc0618810853f 0xdc01e87b307ce 0x34d42a58633037a))) (q (q (w 0x1ce428281fb0e0e 0x369405f8ae50aaa 0xf62d4817b0f06 0x91446d87390fd9) (w 0x1d4436886dd0442 0x22b41bb4221842a 0x5f42a68851081a 0x1eb43d283890e72)) (q (w 0x8f401e80e50442 0x237c5fe810f046e 0x259c4ad830310e2 0x2eb40dd829f129e) (w 0x12c2d4847b0222 0xf60ff8101006a 0x30a087c505024d 0x7e401b811189de)))) (q (q (q (w 0x1c1c69a82c70c66 0x155428281fb021e 0x23c61580bf15ca 0xf4049835f011f) (w 0x5ec3c1810107be 0xf601a804b0b52 0x26a449e82911311 0x7740f981e9146a)) (q (w 0x29344b1842506a6 0x2fe2d48a1b04ee 0x24c1af8359011d 0x16a40bd8783017e) (w 0xd4025803d13fe 0x16a40bd87830d72 0x36c201ec0350096 0x23e3558d4f0e5e))) (q (q (w 0x2fe1ca81c314d1 0x6c080c4ad0811 0x83c60c87390312 0x2fe1ca80bf0a9a) (w 0xd4025808f0079 0x1cbc6a7817a807b 0x12c01e86831b62 0x5341b4403d806a)) (q (w 0x36946988ca3015a 0x16a439787330ede 0x13bc06181f8815b 0xf40568226824f) (w 0x442056c0350096 0x7e40c282f90106 0x7a041c1950a2a 0x26c04181430c1a))))))) (q (q (q (q (q (q (w 0x328c61781950226 0x369459b8627054e 0x1cbc39987a90f4a 0x1af41ae83631b62) (w 0x16a42ab80ad06ce 0x20e01e80350096 0x20c6be87330f95 0xd601a804b007a)) (q (w 0x1f0c54c836512b9 0xd454780350006 0xd45478b3f0006 0x49425a403d8006) (w 0x10441808b4d063a 0x1d6c0018a5d042a 0xea4198404b83c6 0x268c0f1804b142a))) (q (q (w 0x217c4fc89cd013a 0xf43bd890f0fd2 0x296c3ad869114be 0x29ec54885571532) (w 0x2572025c0350006 0x12c041ca2f0696 0x291a025c0350006 0x2a64025809b8f8a)) (q (w 0x2572025c0350006 0xd43e28a4706c2 0xd454c804b0006 0xc4ae404b8006) (w 0x2a4a056c365006a 0x27e418a814b0142 0xd40018a47065e 0x21a050c0ad1756)))) (q (q (q (w 0x28453d40ad9856 0xd4001804b1522 0xd4c4ae40a1807a 0x12c0508111945e) (w 0x2572050c003006a 0xc01a812586ce 0x18ea025c04b0142 0x12cc4828b8d18a6)) (q (w 0x8ec22286970eb6 0x2841ab8a148143 0x29ec2ab8a5b12ba 0x28601a800313f2) (w 0x20a0a1c8130bad 0x27340a18a930142 0xd454c803d0096 0xd454c809b0006))) (q (q (w 0x20e02581d90006 0x1c542828203152d 0x1b5c35782f710da 0x20c01e804b0006) (w 0xd4001809b006a 0x2860928a988097 0xd400180830096 0x20c411d83728097)) (q (w 0x12c3ec895c8107 0x49601a8003007a 0x192c34e82eb1571 0xd4092809a8297) (w 0x1acc08d409b8006 0x1e0c3978bab0237 0x16cc54983c11846 0x11a404d8a99034a))))) (q (q (q (q (w 0xf44fc86230096 0xd45488125148e 0x308c3c1417d8006 0x26c54c85b30ede) (w 0x12c234817d145e 0x5f601a8003007a 0x1cbc39886cf01a5 0x1f1454c86b10f96)) (q (w 0xc0928a4702fa 0xf601e804b006a 0xd4001809b0141 0x32cc0414035807a) (w 0xebc0ad403d842a 0x20e03683748097 0x21f204dc6a30485 0x1b5c6a783250e6e))) (q (q (w 0x49617682848143 0x15320adcdd90da5 0x38ea0bec4270b5e 0x4742534185884e) (w 0x1314261865a8313 0x293c3428a4c834b 0x70e0848a768377 0x1202101c40d18f9)) (q (w 0x378a110c48b00aa 0x143400a42378a1e 0xccc33842438a06 0x21a14fcb8d13a6) (w 0x2b2043cacb18f2 0x24aa140c2830502 0x1cac2e442b78266 0x85434a841317f2)))) (q (q (q (w 0x14ac2c98570857b 0xbe61f987ac85bf 0x1bcc64543038dba 0xc4e5dd8544860b) (w 0xc5e54d87bf151d 0x3da18cc2351cc5 0x1f5444d85df0bc6 0x70c2a640f783fe)) (q (w 0x252c54541c38aaa 0xcc65598a9b157a 0x15d42bb861708c9 0x19dc02f82528677) (w 0x213c3d042538cf2 0x1d3407885f1063e 0x59432c433f8736 0x2b3c2c087c114aa))) (q (q (w 0x9e51e89ad004e 0x1d2c07881c9187d 0x84c20a8b6e8393 0xdfc0c8816e8427) (w 0x1ea41a8c1a901ba 0x1c146ca895e86db 0xa121b7c7930f4a 0x359423282d30032)) (q (w 0x129453085730ee2 0x36a438486ff12be 0x5ac0d481ad0356 0x18cc31b81dd006a) (w 0x1e4c3d287a9054e 0x6a469e895e8353 0x6a631b81dd006a 0x1ea20d5c28302dd)))))) (q (q (q (q (q (w 0x5c23241918322 0xdfc1a8816f0ae6 0xf2c59141ad8f52 0x266c24a8a27141a) (w 0x114119820d0f8a 0x1c1437f84a91b3e 0x1eb414182810132 0x5040a2816f014a)) (q (w 0x17406e83510266 0x34f40d6877114c2 0x7a46ce81a90a62 0x18dc0f98d4f086a) (w 0x127c3c984a50c66 0x292204ccda90a6e 0x367404c81418f8a 0x64469e40998006))) (q (q (w 0x257a0a2c7930c6e 0x7e40a2816f8006 0x146404c81a90c6e 0x163c4ad41918c66) (w 0x253c0cf888e854f 0x1eb41a4846d0da2 0x3741a8813f087e 0x1dc4530857100ba)) (q (w 0x34f43488413035a 0x257c4b189510a62 0x18cc27a84a512b6 0x36a415380030352) (w 0x1e4c5aa82ad1a9e 0x26431b819103de 0x1dc41b68a608133 0x67e69e8191835a)))) (q (q (q (w 0x18dc3c984a50321 0x5160a28d3d0352 0x18cc0a2836f1549 0x1ea20c8c0990006) (w 0x14540c841ad87e6 0xd7c50b41918c66 0x27ec55086d10552 0xd9c23d87a51462)) (q (w 0x353c5528a9f06a6 0xc041c7844685a7 0x67c1694351947a 0x2640c881e91b52) (w 0x18dc3c984a50006 0xd454640998352 0x67e01a8a488323 0x153c2ec837f031d))) (q (q (w 0x1ea40c887930a5a 0x6a431b8793028a 0x26631985150132 0x516104820b0e85) (w 0x326a0c7c01d0355 0x336414241a98f26 0x11946e781ab879e 0x3740b680df0af6)) (q (w 0x7bc0c781a9002e 0x1dd469e84a503c6 0x2642cd85310f26 0xeb43d642098c16) (w 0x6ac1b6c6df05a7 0x5b406f857b08ca 0x12940d4801701ba 0x2642cd85310eea))))) (q (q (q (q (w 0x194206fc60b1a7a 0x329a055c0ab05d2 0x2ac02c84f1070a 0x6e42bd805b08ca) (w 0x12940b583d50276 0x37a02cc5310eea 0x34f43c980591b8a 0x182c31c80990b36)) (q (w 0x14c43ba8793028a 0xc50b40598412 0xd44e840ab942a 0x1641a5895e81bf) (w 0x11442b84059806a 0x164c179825882db 0x7ec25641a98a56 0x6a41d781ef14c6))) (q (q (w 0x27444e685931a0a 0x312420241ab803a 0x9dc67e8ce517ae 0x14ac2c98d0505e6) (w 0x309a104c95f00b2 0x183c3fb42598606 0x6ac104895c85d3 0x82602c80350686)) (q (w 0x183c16f8e1b0ca9 0x14ac2c982f3017e 0x1a0c05042df8eea 0x16416f895e8607) (w 0xd0c0d5820912ba 0x331a0d5c03500b2 0x13a438842098826 0xdbe0b781aa85bf)))) (q (q (q (w 0x5b6307859b02d9 0x30221b8c34d12d5 0x258c4a8875702ee 0x1d1c1568177929e) (w 0xdc401581ab054e 0x5da1b9c3490686 0xac0d582a70e8e 0x5de1a4834306e2)) (q (w 0x68426682e91bc5 0x37c40f7817701ca 0xdbc02c8373075e 0x66c09d8d3e82ef) (w 0x541e78115138a 0x14dc02c84ad003e 0x7bc0d5834306de 0x1e546f886e50dc6))) (q (q (w 0x25a0d0c3af0f52 0x34fc0ce819b0072 0x141c270857b0276 0x1e540d0860f0c72) (w 0x1ea437186e50e72 0x1641d78df103de 0xc9201cc36f0eea 0x14144a686d70446)) (q (w 0x834101409782ee 0x1fa41c4831b139e 0x1b8c48789070f5a 0x253c4ad8de30966) (w 0x25c3ab82ad054e 0xd0c01c837100b2 0x25440d5834902ee 0x50c13440398686)))))))) (q (q (q (q (q (q (q (w 0x166c6a040978e02 0x10145eb8e908287 0x6c00f8015019a 0x166c12c41778b36) (w 0x378a0cec36f0072 0xe42cd819d1b0e 0x2a7a01cc05906de 0x1664fd8aa50d26)) (q (w 0x2a5a0cec7751c1d 0xe20d0caa30006 0x8544ed40398696 0x138400d84648357) (w 0x38ac2878a968407 0x167c31b860b03f6 0x31f423f422383ea 0x12ec72f84c50986))) (q (q (w 0xc74078820d12ea 0x96618087530892 0xe7c2c7850f0f71 0xe241d7825884d3) (w 0x31bc2098c1084b3 0x74447c86d70b1e 0x9643d683d70f72 0x243c48687e91126)) (q (w 0x96627a81fb04d2 0x25e12c80970055 0xd9404b850f1381 0x18dc30581fb1c56) (w 0x25e11181f50b3e 0xe404b850f0019 0x18dc3058e2b03f6 0x32a006c1f50b3e)))) (q (q (q (w 0x7ec305800d0a1e 0x167c0fa8e2b0c6e 0x7ec71580cb0a22 0x7d42cf86370c16) (w 0x25c713800c812f 0x3629b859f03ea 0x7d400684250445 0x25e3078db6801b)) (q (w 0x262006c3570019 0xd8400640998c16 0x88e468800d8fb2 0x2641118d870035) (w 0xfcc53142238b36 0x309c28580530906 0xbc212cc4590b36 0xba63d282698e5e))) (q (q (w 0x96422c859b0dba 0x88e006822311a2 0x966111800f027d 0x1872178c03516a1) (w 0xc762b985770b9e 0xf6409d8265194d 0x191434d86768693 0xe542a6436f8ed6)) (q (w 0xa4e1cc829286e3 0x35521b9c6a50941 0x1f0446243758b1e 0xe163e288c486ff) (w 0xe3e5188003145d 0xb8c036882d04c5 0x1494300827084c7 0x81c105867c8733))))) (q (q (q (q (w 0x27443b88457074b 0xed601a8a16875b 0x27aa1dec6ab14d9 0x1ef44ea89bf0446) (w 0x4c00e87c30f8a 0xf3e3e089ea8447 0x64009801d06fd 0x741a988cc86ff)) (q (w 0x2efa1e8c0190026 0x25ca1e9c3c10d66 0x228429d87391b22 0x227449384bf0236) (w 0x365423d86ab119e 0xd7c47a83671132 0x1d8c1e0837f13d6 0x7446285a507a2))) (q (q (w 0xaea1bfc0190026 0x216c16e838b117a 0x85425f8acd07a6 0x743a883671132) (w 0xf441e080190026 0x641af88f5118a 0x3ba15dc01d0026 0x3be4ee89e70ed6)) (q (w 0x118c0778003079d 0x1a8433e86790de6 0x81c15d89dd0ed6 0xdfc4e888c50416) (w 0x74009801913ce 0x197436b83ce81df 0x81407789d90d56 0x644f388c50416)))) (q (q (q (w 0x2534077c01d0026 0xb7636b81368577 0x1ca1bfc3950871 0x1ce10582070032) (w 0x7400c80130709 0x11b215dc2bb040f 0x27221c5c4d70886 0x814341868b176e)) (q (w 0x1b8c33043cf8416 0x81436b866087a3 0x3ac59243d38416 0x2d420c846487ab) (w 0x18440dc857309d6 0x2d613f80190b3e 0x1f0c13fc36513cd 0x19941dc80b513aa))) (q (q (w 0x232c15d899303b6 0x4c5768019003a 0xd844d940b5929a 0x253405a84bf07b3) (w 0xd8415d40b58576 0xd944a643dd929a 0x1a343bd43e38576 0xffe1f189e687df)) (q (w 0x24141ee889907de 0x1d9c3a980b515aa 0x2d60098019003a 0x23633283cf0119) (w 0x82c10286ad176d 0x15b427581b8879f 0x641e7833b08ca 0xdc2201c52b0cca)))))) (q (q (q (q (q (w 0x15cc20cc6150c2e 0x226425f83b90806 0x166429581db06c2 0x74009894d0576) (w 0xf41ec44038032 0x23545c68403113a 0x243c483890510be 0x29d404687670ef6)) (q (w 0x4c4a682bb06ca 0x29d43a48019003a 0x2bb405a88a106ca 0x64009801d1196) (w 0x2d64c982bb129a 0x2752010cda10041 0xf744d943d98f92 0x241c46a890f007a))) (q (q (w 0x2343bd8905171a 0xb5c010403d8ece 0x64009801d01ca 0x103463d889e8043) (w 0x55c2aa818500c6 0x64009801d0b56 0xf44ec802107b2 0x243c48687e91126)) (q (w 0xd404689eb0ef6 0x264c0ed83010ece 0x9fc29b82bb129a 0x9fa010c2bb129a) (w 0xf615d894d0e92 0x8ec6c640218042 0x29d444c808d0ef6 0x4c00e836506c2)))) (q (q (q (w 0x1d9c15d894d0032 0xc0401e8021022e 0x1a342a34021816a 0x273413f82bb0012) (w 0xaec4a680b50042 0xf611189c88043 0x217c046c3cb097d 0xd8444c83ef121e)) (q (w 0x843b382bb129a 0x4c1f18a750e92 0xf2010c019003a 0x232c00689d50b22) (w 0x64009801d006a 0x8464182bb129a 0xd2c466402187fe 0x64009801d0042))) (q (q (w 0x26da010c2bb129a 0x253415d802106ae 0xf63e18a748043 0x12440a284a50f2d) (w 0x2d629582830eda 0xc04425826f10a1 0x2d43058796830b 0x1db429581450506)) (q (w 0x5161658462816b 0xe243938b870c9d 0x16742b842238cda 0x4bc5c5426f8eda) (w 0x183c02e427f8b3e 0xb2e305805c8507 0xb5e52a80350171 0x39321ecc035159d))))) (q (q (q (q (w 0x4242a843ff8a32 0x7261cd81c88807 0x2c9c46a8ac90a81 0x117418244338e9e) (w 0x10d630a8a60860b 0x1da411d84450099 0x1dc422e8c448883 0x114e2978d24888f)) (q (w 0x118e16e87f310fd 0x3a42233c60b14c1 0x10a4201447188ae 0xddc11d8b928807) (w 0x61223fc6890c82 0xc0472f847f082e 0xefc57444178ece 0x22f462985668907))) (q (q (w 0x8ec3478b7b0306 0x48c30487611412 0x1abc38a448b888a 0x4ac2bb44918db2) (w 0x2f5c2288014892b 0x12862168554893f 0x18dc31e850f1005 0x129e2db81a303ba)) (q (w 0x18cc0a384e10ae5 0x2832258c60f03f6 0x289225ac3650f82 0x285c25bc4b5006a) (w 0x16dc35587830eda 0x1160a680448977 0x1ccc3b686270155 0x16dc25a8a250f06)))) (q (q (q (w 0x18f40a9804489ab 0x8bc26484cd098a 0x1192022c7a90f4a 0x18f40a3862f0d42) (w 0x1ce426a877d001e 0x12c404c80cb008a 0x16dc25d8367076a 0x264065850f144a)) (q (w 0x28942db83b50962 0x134c3e084d50d6e 0x23741a98a0a808b 0x28745338a1300da) (w 0x12ec50d86a10d6e 0x2520a9c36713da 0x133c13587ad054a 0x32c21d850f0dba))) (q (q (w 0x2ac04c860f1a56 0x289471480450976 0x2ef2055c5b7096a 0x285c3998d3502a6) (w 0x34442a78ae50aaa 0xb8c0558425029a 0x12ec2db8e291262 0x289459d8721008a)) (q (w 0x349a022c779096a 0x10fc414857315aa 0x1b4055c8dd04c2 0x28743418a130476) (w 0x285c23d8d951a56 0x2eb417183bf096e 0x27b44cb893109a6 0x16dc1b384a71362))))))) (q (q (q (q (q (q (w 0x11602284bb1436 0x2fea0a9c00f0225 0x37c2117c95106ca 0x14ac2a686271a6a) (w 0x23b406542a58b2e 0x2542065c09911c6 0x1161178a19008a 0x1674117c6ab0f05)) (q (w 0x167423d44a78eda 0x1dd409d8b12896b 0x12ee1838318896f 0x1ba2269c43f09fd) (w 0xeae1d083ab0dea 0xdbc33c805f0289 0x1dac3e5869b0c8a 0x19e402f8be8828b))) (q (q (w 0xe840cd405f8cee 0x3840fe416782ce 0xbac55c888481c3 0x15d42e8874283fb) (w 0xc1206cc0d501b2 0x1b6443f43058ee2 0x165c295857086df 0x32fc69c44d58eda)) (q (w 0x137603e8d3a89af 0x127a272c49b1a45 0x1a6418244e790da 0x11cc024844e860b) (w 0x11846f2404988da 0x190c06a8406889f 0x288a230c4d51b1e 0x54a239c0450f16)))) (q (q (q (w 0x35c2ec4153802e 0x118468840d78a9a 0x118629585970c4e 0x19b226acd9b0a9d) (w 0x24ec50444e98fbe 0x13c61a08a5489df 0x258227ac20505b9 0x1ef453a44fd8f7e)) (q (w 0x295a28cc8c90a0f 0x10c41e8451d8f8a 0xcb21e8c22b002a 0x2572114c2290762) (w 0x147c0e4416f82de 0x2a640018aa48a4b 0x13342658d6c8a8f 0x3f408484a2899b))) (q (q (w 0x101435184868a93 0x7dc04b454b880e 0x7de37382d2812f 0x81436b86ad0cb9) (w 0x119c644420b8416 0x3be10380ee85a7 0xa62103c611096d 0x81404341e583ca)) (q (w 0xa662d38b36810f 0x1252165c5310595 0x166c23844958a66 0x73e1f581ce88e3) (w 0xfba1bac69106e9 0x1d3c10443eb8eb2 0xfbe3a78e128413 0xdca149c74d0525))))) (q (q (q (q (w 0x167c25843738e5e 0x11fe3b3847e8963 0x60a20ec3010839 0x1d9c40c41838ece) (w 0x5de2568176896f 0x10ca231c6d708c5 0x1d9c48044338826 0x154e3b389268aa3)) (q (w 0x110214fc767053d 0x1d9c26b44418d1e 0xe961d28af889af 0x1322adc58f0c0d) (w 0x3cc109404d8eca 0x2a2c3458ac48427 0xc3ec86c28abb 0x94a2afc003183e))) (q (q (w 0x94e38786790582 0x1ef4361836112d9 0x1a5c52245638006 0x1a5c504456b93e2) (w 0x157c2b187bd1516 0x1572004c0090006 0xbdc015455d8f7a 0x10240ce88cc8057)) (q (w 0x32ec12e419d880e 0x4ac09888ea8abf 0x1d1c2c7877a8ac7 0xa40128bf88adb) (w 0x19a45df825f030a 0x85432083010476 0x8940198252804b 0x19143b886770456)))) (q (q (q (w 0x4de34c887f026e 0x9ba115c0351541 0x183c4e586330406 0x1eb439c86dd019a) (w 0x167404c81950f52 0x143c06642538456 0x264129863d03f6 0x271a129c22b0b3a)) (q (w 0x18c456f819901ba 0x9ba06ec59d0c22 0x1ce406e817108ca 0x1314263850b0f4a) (w 0x37624d859d0132 0x29ba0ccc26b12c9 0x131e066826f8c1e 0x167404c819901ba))) (q (q (w 0x293a06ec2530456 0xf5c0f781998f8a 0x1192129c0dd1586 0x18cc0b885710a16) (w 0x5c639c872f0936 0x2b0c12983af0331 0x8ac04c84c701ba 0x8ac2cf896481bb)) (q (w 0xe245b440dd81ba 0x2a6c0048aa68333 0x295a115c5ab0b3e 0xb2129c3651c6e) (w 0x1ac0fd83d78a1e 0x2512263c5b703ba 0x263c3fe82e31c4e 0x182c2a78aa7020e)))))) (q (q (q (q (q (w 0x18dc0fd802d0a5a 0xd9452b84ef0b6e 0xd4c51f835f144a 0xa44553402d935e) (w 0x18c44c78643128a 0xb40f4814703e6 0xd4c51f89af0a1e 0x28941b28a5709de)) (q (w 0x1adc6ed402d86be 0x147c58c8caa8aff 0x147c2c0866c8b07 0x16462db847a8b0f) (w 0x95c4d7848b158a 0x2132245c3c109de 0x1a5472145b18d2a 0x774263863c8b67))) (q (q (w 0x122e4b685b70916 0x18f2263c43f08dd 0x369a023c5b7008e 0x11e0ee80470c1a) (w 0x16d60ee85b71ba5 0xd9451f848b14ad 0x2a9c545848b86a6 0x354a023c0470b6a)) (q (w 0x136c4c745b98e4e 0x122c545830104a6 0x2a9c574885916ca 0x26bc1e5835f144a) (w 0x94e1a98a3f008e 0x2af4198814f0841 0x21ea0a7ca9b1516 0x53c0d7841d0d12)))) (q (q (q (w 0x2b1411d82270e66 0x22f41298a9b0652 0x216442d8b65105e 0x2a9c2458ae91516) (w 0xf2c2db84ef0c46 0x28fc1808047135e 0x53e1af8a2506a6 0x16dc688814d0c79)) (q (w 0xb60a78047005a 0x38dc4a28b650535 0x263c48a81bd03e6 0x16dc277826b0c7a) (w 0x26bc1e5836514ae 0xd4c51f8301008e 0xb454d835f144a 0x51c23383d6805b))) (q (q (w 0x18dc30583d6808f 0x1db42db84b1008e 0xdc2016c02d029e 0x22f420e40478a56) (w 0xb6016896c829f 0x1722129c7d1147d 0x2b3a14dcb7f0e52 0x2aca198c02d0012)) (q (w 0xf5e56783310f86 0x25b2245c7c3159d 0x2acc60783d706ca 0xd9452b43318662) (w 0x2efc1858b4c87af 0xd5c28e430b8e92 0x12c6559802d159e 0x122e258835f0915))))) (q (q (q (q (w 0x1514290852307f9 0x12f420044b18a86 0x12f620985430cda 0x492217c42f0aa9) (w 0x75c31e412585ea 0x1fe03f8d1a83af 0x11cc1da859f0195 0x1144348a228197)) (q (w 0xed6287849085eb 0x25445c080cb1909 0x11451182f507be 0x55a022c4730c46) (w 0x13ac73040cb825e 0x11ce256849e85eb 0x8d442f88310abd 0x2a42878aa28923))) (q (q (w 0x23f455344eb8c7a 0x296c54e84eb0f7a 0x2a72275c57d19fe 0x13ac3ec84ef8f86) (w 0x2a8a275c95f0282 0x1abc1da8103051a 0x27441d18bcb0dae 0x3c42128a8c8207)) (q (w 0x29f228ec98512be 0x1a143488aa10fd6 0x2f2c55c8103153e 0x316a081c9d10746) (w 0x1644fd806f0296 0x2d94483877b0206 0xe241d7851d0892 0x1d2418a877913a2)))) (q (q (q (w 0x1be19280391462 0x257a081ce0d1b89 0x2a342098a7d09b6 0x1b44481840d0206) (w 0x6bc072851d1be2 0x243c48387e911aa 0x1bc54f8059100a 0x28c4180877913f6)) (q (w 0xd844af40598072 0xd5c4af405980b2 0x2a745538059008a 0x1f143e187bd1492) (w 0x257a02cc4eb0eae 0x153a02cc05903ea 0x164277406f8afa 0xe44599831e80b3))) (q (q (w 0x502081c0f10602 0xea4022414180b2 0xb2c141801a863f 0x191434c8d668507) (w 0xea62c98ae08747 0x1e3c18383c706f5 0xdee3058c2e860f 0x12ea227c131089d)) (q (w 0x1efc19843098612 0xcc454d44bb8006 0x13be3df84eb954e 0x10845db803f0779) (w 0xfe2d686b7084e 0x2072210c035147d 0xfb43868715059e 0xeae1f883aa859f))))))))) (q (q (q (q (q (q (q (q (w 0xb541c482cf07f1 0xaa456680250da2 0x253c19489650d12 0x1adc1a6895306c6) (w 0x34c27742cf8ea2 0x14dc18a822f0eda 0x16840b784ee87db 0x258c29b83ed07e3)) (q (w 0xd944ad83630b8e 0x1cc4399803e87db 0xfb4582895d045e 0x171c18a877912c6) (w 0xfb61b2895b06c6 0xb3e4ad82cf12b9 0x117c07988df0839 0x190405b86690f0e))) (q (q (w 0x5bc4b2851f09d6 0x1d543b6876b12be 0xd344a987830a6e 0x256c1b1894f0d6e) (w 0xb3c29b83f1059e 0x171c1b2895b07da 0x256c5858b4a859f 0xd94167877912c2)) (q (w 0xfb651c870c859f 0x36044a386d1067d 0xc0435b84fd03de 0xfdc1a689530f0e) (w 0xb3e1b282cf12b6 0xaa4344879f0049 0x1ccc01f8963067f 0xca411389650e62)))) (q (q (q (w 0xc543a682cf12ba 0xd8c1a68953129e 0x25b201fc36512b6 0xfe1b2803f006a) (w 0x256c01f8d2b12bd 0x2f4201fc5c706ca 0xae415f42cf8c1a 0xf2415a86ef047e)) (q (w 0xad61ab8044847f 0x11215cc4550901 0x115c36642bf8686 0x183c27943298d46) (w 0xe460f434388a2 0x14ac14c43578696 0xfde3de84ea87e3 0x4d46248467093d))) (q (q (w 0x36f209ac7750b36 0x5b425684558c16 0x1a8c1d644eb8a56 0x1b5c0fe8714875b) (w 0x59c5e544ef8d32 0x33b20b3c1d505d6 0xd402c41d58f86 0x13f601a8a9c89e7)) (q (w 0x14761ab834b1035 0x262290c035153d 0x10c400a45238b3a 0x15160168ab28863) (w 0x18f22afc7c11495 0xd7c02245118a22 0xd4c1a689548b43 0x4ec16986348b7b))))) (q (q (q (q (w 0x1c9c14d42d38c22 0x1f042a2429b857a 0x1122dfc035057b 0xf141314347868e) (w 0x214c2dc851a8b83 0x3c40df831b115a 0x6fe2f882150736 0xc6e0da859112a5)) (q (w 0xb41a68353123d 0x36c41a98ddb02de 0x6d418d86a10ed6 0xc6e3e0802c836b) (w 0x6d228dc7bf0369 0x146c21041b58f8e 0x28c42d289528843 0xa6a210c47b0842))) (q (q (w 0xa6e2098695042a 0xd4c1a681b512a9 0x89c54041b58842 0x1bcc22e861e8843) (w 0x16e621b83bc8a37 0x20ea0cbc4cd032d 0x1fa424880bb0526 0x1d2c1f788db11a6)) (q (w 0x2ee10a86950602 0x1336180821517f1 0x14ac2e2c5970a99 0x7346d889608b93) (w 0x1aa43b5836712ba 0x17461b2895e839b 0x5bc4b68363123d 0x7360e6853706ce)))) (q (q (q (w 0x1f1c4b0859d122d 0x7361b381cd0d52 0x2c540e6836312a9 0x18f20e6c257039a) (w 0x7bc57088e3046e 0x258c20981bf128e 0x414699804512b6 0xd944a7896106b2)) (q (w 0x25822eac74b039a 0x17562ea85a50b3a 0x25241d580e10335 0x7bc05d863f02ca) (w 0x39407582ad0fb6 0xc0414d82130562 0x1dac3508359008a 0x14dc3cc832f000e))) (q (q (w 0x259c2be86490e96 0x1da44a681cd129e 0x16dc4af851f036a 0x17543bc847b1616) (w 0x65c2dc40bb8192 0x5c00783a1022a 0x3840a2800b0dea 0x251c0f781651292)) (q (w 0xcbc28f85810392 0x19140e685370f32 0x1dac34d807306ca 0x6d4022830108d2) (w 0xfc57785d106b2 0x2e2ea80c90176 0x3241b28db112b9 0x1dac00586a100e7)))))) (q (q (q (q (q (w 0x2ee25a816e8017 0xd6413b40c98a6e 0x1cc4ae869b0b52 0xd944b081050192) (w 0x2e3b5800b0a8a 0x247a039c5a908f5 0xcd2064c96d0016 0xcbc00383390612)) (q (w 0x32403980ba81c3 0x7746e9407392c2 0x2e005855e8177 0x151423d85a509f9) (w 0x2622005c0730016 0x2a064ca911c6e 0x11ea005c0730b22 0x12ec52440738b4a))) (q (q (w 0x291a039c00b00e6 0x1a843b580731852 0x3d4219888e80e7 0x1ce1b2807281eb) (w 0x2c039803517cd 0x7340ec8be6820b 0x4b208ac00b00e6 0xe943c480a503be)) (q (w 0x2f9c350876b075e 0x4544b1829b055a 0xd64022894d129e 0x1f945d7895d039a) (w 0x4144af86a112aa 0xfc005807308d2 0x153a039c07312aa 0x1f1c03941058a5a)))) (q (q (q (w 0x1c94366400b8016 0x142c2808a8680e7 0x40600a8100822b 0x51652585bf1539) (w 0x29220b2c1ed0a21 0x4020cbca470006 0x1f1c2a241b58036 0x73601f8a448393)) (q (w 0x1120efc7c1154d 0xd9c4ad430986ba 0xe864de8a5686bb 0x253a1d2c76d188d) (w 0x76413b43ab86ca 0xd6401f84690b52 0x238c47681d083b3 0x1de41ef85ca83a3))) (q (q (w 0x106c10d8bf884ef 0x7ac17d80908437 0x7ae2cd863c8123 0x19d21acc6a307f5) (w 0xb3403943fb88a2 0x16bc21381c288a3 0x11ee1d58d4a8387 0x27c44fd80351aa1)) (q (w 0x57441a44b58756 0x4643ea88370f1e 0x2b545c6833909ae 0x86c42582db05c2) (w 0x3c41c88e370206 0x26544978975077e 0x7740f981e90c82 0x129c0e889ff037a))))) (q (q (q (q (w 0xeac4f88a0313e6 0x1d9c3c186830a46 0x27bc180800b1402 0x1d4c23d8a0906a6) (w 0x1db44a7835f008a 0x27e210dc4b50b3a 0x74410d814d16b2 0x253c23d8a090a46)) (q (w 0x351a0e8c4b50b3a 0x86e0e88a07001a 0x253a16dc1d11a91 0x27ec16d89f10436) (w 0x281c3de8a09006a 0x86e6ac81d183a2 0x86c50383ab180d 0x1120e8c1d113fa))) (q (q (w 0x424217421b861e 0x48c22041098b56 0xb860988cde85b7 0x112085c10b0089) (w 0xc54089430f865a 0x3ee07d80448227 0x112195c32b0089 0xd6c022432d86aa)) (q (w 0xd161a2804486ab 0x1121adc315076d 0xc541b44225844a 0x8b618a822c86bf) (w 0x1121b4c3b30089 0x344c02243ab8762 0xece33f80448763 0x1121dbcaf30089)))) (q (q (q (w 0x25f402243bf999e 0x11ee5aa8044885f 0x112071c0e30089 0xc5453b44b59386) (w 0x31e06380448a03 0x38ca049c0930089 0xc54156450b862a 0x34e18a80d2855b)) (q (w 0x9d21c1c3830089 0xc5405f4275862a 0x21e0438044817f 0x112140c2810089) (w 0xc541de40ad815a 0x2ce18a80b2877b 0x1120d4c3150351 0xf44022445388a6))) (q (q (w 0x8a6114804487a3 0x1120a9c31502a5 0x122c0224137826e 0x1161d180448917) (w 0x112a0e1c3150385 0x2a9218ac41b172e 0x2c54943a38282 0x9c544441b9532)) (q (w 0xc046ef4027954a 0x1c5426186628897 0x5ec3c144c38db2 0x14462cd8cf682f7) (w 0x29d2023c593008d 0x14ac67283570c4e 0x4d22afc34d0b36 0x157c09ac01d07e2))))))) (q (q (q (q (q (q (w 0x145c0fc86368abf 0x38f400a860b0c66 0x5b42cd82071b7e 0x33f42af852b0eea) (w 0x341427584048a2f 0x14ac67287750a2e 0x4d667e81350b36 0xa644e5837b02ed)) (q (w 0x35c00f41778a56 0x44c2bc8573003a 0x166c39786270166 0x15da06bc3f10a56) (w 0xa0c09f846708e6 0x17620b6c59b02da 0x15e40c784ad0c16 0x5b4397813f080a))) (q (q (w 0x15e4636801a831f 0x30ba141c4590b36 0x63c14cc2830ade 0x166c0b686270a9a) (w 0x63e1f881350a56 0x7c30580d714c1 0x5c1d980d50af2 0x30ba00bc3f10b36)) (q (w 0x5e00b818f0c22 0x153420281310505 0x166c71e80fd0042 0x35e1f881770a56) (w 0xe120bbc3f10531 0x1db40bb8a751876 0x5c07f859b1b7e 0x14541dd417781ae)))) (q (q (q (w 0x5c07f817702da 0xfc409a852b01ae 0x5e295859b0a9e 0x8ba06bc2f705fd) (w 0x136425c40d381a6 0x2b34012853b05c6 0x1d44344823b17aa 0x2a3404c800d148e)) (q (w 0x16dc0698a91006a 0x168454c836713f2 0x1ca468c40ff9532 0x106a09acb8d066e) (w 0x14cc12c417789e6 0x166c00684470af2 0x96618f8324831f 0x1cd43a0821b02d9))) (q (q (w 0xbcc6ff8d0482db 0x2aca141c0170f5a 0x27545258a7f0e7e 0x2a9c1038a3e8533) (w 0xbfe54d8ab3135e 0x291c4cd8207033d 0x298c1bf419f8072 0x78c55c809903f6)) (q (w 0x164c682801705e6 0x28c44cc89bb144e 0x292a0cfc19f145e 0xbfc0cf89d50116) (w 0x295c1ab8ab2833f 0x67e0cf8035147e 0xfe2103c0030661 0x26ec1ce8ab9053a))))) (q (q (q (q (w 0x1474519429d8072 0xd2214ec46b053a 0xbfe177836b0622 0x6dc142816b014d) (w 0x26fc0cb86110276 0x99c1f68b9c814f 0x95c5138ca70496 0x29c36f8d770dbe)) (q (w 0x65c09d89bf05fe 0x14dc2358a4b144e 0x7744aa40a79336 0x29e4cd8a4b014e) (w 0x6e402d82d3080d 0x1b1c13f859f0a66 0x1b44aa89351aae 0x29c4f8856b1926))) (q (q (w 0x1d1c3ab8a450b1e 0x1dd45258611137e 0x14dc23581970276 0x1fa02dc99b144e) (w 0x1d04653825504ce 0x102408a810108ae 0x386c53085730aea 0x16c2cd88470af2)) (q (w 0x292c30887750276 0x26fc4cd8a27032e 0x67c29b846b053a 0xf341e482af0566) (w 0x16e1dc82ab0786 0x1d4c5b28b270625 0x29e17b83b480ff 0x108c36c86ad0cb5)))) (q (q (q (w 0x168c09881568203 0x1744524411580ee 0x5ae1a98a308277 0xe241c987ad154d) (w 0x97c0148376832f 0x21440c2882f115a 0xaa436881970982 0x379c0b586890476)) (q (w 0x2a7c0058aa113f6 0x2a942d08aa506ce 0x2a92014caa50276 0x34c0ef416b8ba2) (w 0x5ac52485b70b42 0x2a941b38aa50052 0xa43e38a9c8053 0xddc017841c81a7))) (q (q (w 0x4ea017c301035e 0x504069caa501a6 0x5ae2e883a28277 0x2a920c2c0350281) (w 0x13744ac4197806a 0x67e1e785af10c2 0x6d20dbc6ad0385 0x2cb424384c509c2)) (q (w 0x1cf42d784270d6a 0x21841e784dd0a5a 0xd4069419f833e 0x6da0e1c185036b) (w 0x5f60be842f033e 0x1cf429782390225 0x5f4213854d0aaa 0x37bc00d419f8d5a)))))) (q (q (q (q (q (w 0x1404204810100f2 0x3064107873d0a5a 0x1ab421383cf0a9a 0x140c15c4079833e) (w 0x10242a6419f8036 0x109c03c8453079e 0x67c2868220836f 0xe0c39e83b6833f)) (q (w 0x109c0cf81b683bf 0x1e6356807903be 0x1e603c84270a69 0x7520cfc2f11549) (w 0x16540c280790b4e 0x13f40ea41b780f2 0x88636b81d483bf 0x2a942d382f11561))) (q (q (w 0x1e42d68595036e 0x8e640a80a080f3 0x3692125c445053d 0x119212ac425029a) (w 0x1db42ce83a50596 0x18cc0b88202853b 0x127a0b8c7390ae2 0x81a101c479099e)) (q (w 0x129414e42b38f82 0x3cc18a429d8016 0xb2e3f4844a8573 0x21fc4b284bf04b1) (w 0x258c48786d710be 0xf2c34b84130ada 0x1d5c206895312b6 0xe7c5ab8b4c85a7)))) (q (q (q (w 0xbfe001805885e3 0x642188c0030052 0x257a0c8c311064e 0xcf20c8c191006a) (w 0x50e2cd80990286 0x35c17b84e71b25 0x166c04c80170d76 0x127a06bc14b0a2a)) (q (w 0xc462cd809916d2 0x4406a8231061d 0x15e41a18057027e 0x364c6f1816d0dfa) (w 0xc443d686df0dba 0x35c0e88551063e 0x52c4b589630102 0xcbc3328d2b0a2a))) (q (q (w 0x26400b895d129a 0x2f41e581e30b36 0x188c0c8800d0286 0x36041fa8a6280af) (w 0x378c35184710dba 0x78c02b8965031e 0x342cd80990286 0x65a02bc32f0322)) (q (w 0xfcc192408189e6 0x1ce40d640d583f6 0x126c02b80d5048a 0x164c0cb40d583f6) (w 0x164c27980d50b52 0x9bc0b740d581aa 0x35e06a81fb03ea 0x13ca0a1c36103a1))))) (q (q (q (q (w 0x1de42ac814b801a 0x37c4156416d865e 0x82426b86d1097a 0x63e18086410572) (w 0x12c42f085ef169d 0x1f9c40b821f0002 0x112c178838d072e 0xcbc0038947055a)) (q (w 0x243c3f489670e92 0x1d742b68907164e 0x63c4b181cf0003 0x1d242688301047e) (w 0x243c3f4885f12ce 0x2e3448388d5164e 0x5b412b890b120a 0x256c06a895d0ada))) (q (q (w 0x15f40a5875d00ae 0x16c000418f81ae 0x1be41198163066e 0x191434f86770cfa) (w 0xc043cc862312c6 0x243c42f894d09a2 0x612b875d0ada 0x251c15682230895)) (q (w 0x7bc3fb405b8826 0x1dc422e800100b6 0x23540b6818f12ca 0x243c48387e9164e) (w 0x256c3a4875d0ada 0x5bc307895d00ae 0x35406b857d0296 0x258c18289648003)))) (q (q (q (w 0x5bc00086910d16 0x35402b814b12b6 0x258c20981aa8003 0x25c2e5826d094e) (w 0x1d4c005859d12ca 0x256c0b7895d12d6 0x406a805707be 0x25c00681b4812f)) (q (w 0xac43640018002 0x2641b887b90057 0xd453e852b0b26 0xd740ec40978d06) (w 0x256a04bc0971512 0x29ec0018a7d001a 0xe0008057012e 0x25944b180a708c5))) (q (q (w 0x1a443458057001a 0x25e001869703a2 0x1a2c04b82ff02ed 0x1d429040978006) (w 0x2fc0158bc280eb 0x3468285930132 0x1a440e8809700ea 0x1a0c00080570d2e)) (q (w 0xdcc0e8402b8006 0x1a1c34a87a51586 0x270455d8d3503ee 0x1f9404c89e7017e) (w 0x1a0c68282f30b26 0x2c0664075801a 0xa744b540979382 0xac0068687012e)))))))) (q (q (q (q (q (q (q (w 0x21b402b80010006 0x2aea053c68305ee 0x29c0e840bf9bb6 0xc34180bf0d2a) (w 0x10c421b40a78056 0x7f411c879310da 0x129c36b89e70f4a 0xac03a8683014e)) (q (w 0x1d602b80010006 0x29e2a382510141 0x1a0c05383630605 0x1d41b18196814f) (w 0x1a5429040bf8056 0x1d405380bf03a2 0xe00080030056 0x2702015c03502d5))) (q (q (w 0x344b540758c16 0x46f140a78056 0x1b7417c863c817f 0x16742918237017e) (w 0x4015800d014e 0x2fe2c7895c8057 0x2fe05f82a714f5 0x1124066c2ad12b9)) (q (w 0x1b741f087ad0712 0x2fc3bd890f0fd2 0xc3a4875d00ae 0x371402d40d58056) (w 0x378c3c98d4f12c6 0x1fa4000805712b6 0x241c46a8b27121e 0xc3a4875d0ef6)))) (q (q (q (w 0x2fc06a895d0056 0xac0a5802b00ae 0xebc00f81128007 0xa0c1d4854f11da) (w 0xc9c179852b0b26 0xd402c828307e6 0x6000802b0006 0xae4ae8003856a)) (q (w 0xc9412285a90101 0x1eb402b82830dba 0x423d8739063e 0x4196402b8056) (w 0x183c223817080b3 0x25aa02dc7390e5e 0x171c4b54081854e 0x325205fc0010006))) (q (q (w 0x8c432783bf0e4e 0x1b7460880150826 0x11ec3c9832506da 0x20418f87ad0da2) (w 0x1d1c02b80030b8e 0x241c46a8b270002 0x74434b802b0ada 0x35605f875d00b2)) (q (w 0x4fc35f845d0c5d 0x4400781e30e26 0x1fdc2828bcb0dee 0xa8c102860f0462) (w 0x3941df80870dae 0x171c0018057065e 0x1ce4397831f0f5a 0x164000847b0f2a))))) (q (q (q (q (w 0xb4c274401181aa 0x1fdc0f1894912c6 0x3543078011064a 0x15b44838b2711aa) (w 0x171c040832f0d2e 0x1640e880570006 0xac05f87470eba 0x418f87ad0da2)) (q (w 0xe001805712b6 0xc17f85c70a8d 0x6000802b0a6e 0xe2d486b902f5) (w 0x2a92008c1dd0849 0xe23480350006 0xc2a3836702dd 0x49a001c0350282))) (q (q (w 0xdc31e8633021e 0x34d438387051546 0x155457282c70992 0x24c1d5832b11fa) (w 0x16a40bd821906be 0xcbc0b78035154a 0xe00184690002 0x61400180350051)) (q (w 0xa622285288007 0x4f412683db194d 0xde55c87ac8057 0x28c202bc6870411) (w 0x1665198a2f0012 0x1de4040c0d312bd 0x146028846e810f 0x3842049c0870745)))) (q (q (q (w 0x1ab421e40bf83e6 0x742069c3fb0912 0x844ee40d5844a 0x35e1d6854a8043) (w 0x29d2087cd0b1a31 0x3d2093c12b0262 0x3d634a858b0826 0x9e2ab8009004d)) (q (w 0x4fe54781b714fd 0x10720a5c30903a1 0x19a446980f3171a 0x38aa0b1c497016e) (w 0x105c554416b8a1e 0x72c5fe416d9466 0x155c10e80d682e3 0xb2c09f40d78b46))) (q (q (w 0x9427f8aa911ce 0x28cc3a4836103a2 0x2840b6413f92c2 0x258409f836103a2) (w 0xebc4c3831f0712 0x2ae437a8aab0dd6 0x8e2050c43f13aa 0x29fc36b8c6908ea)) (q (w 0x284345803100f6 0x275455c86f51556 0x742050c51d0063 0x2d8c557413f8ab6) (w 0x1cf42e784dd0586 0x2aba0b6c6a313aa 0x2e420bbc6170c2a 0x18720bdc5150d5a)))))) (q (q (q (q (q (w 0x1f0c475418599de 0x64615a8384831f 0x2c25380b50875 0x155c1d68020816b) (w 0x129c28c41ad880a 0x6d64d0840b1bc2 0x6de01c80011199 0x10140da86990041)) (q (w 0x1e6405a8506836b 0x29d205ac1ad080a 0x6a419541cb8f8a 0x6dc476819501de) (w 0x2d44f582191afe 0x6d421d84390b26 0x101205ac405035a 0x232428380ef87c6))) (q (q (w 0x63c05a88cb006a 0x232a05ac0ef14ea 0x16642a640ef806a 0x273446880df0a56) (w 0x227a06fc8c9016a 0x29d43ab83ad027e 0xad41b2802107ba 0x234405a83d3113a)) (q (w 0x232415d80df040e 0x23240db818e8043 0x2d42e480ee81bf 0x128c25480df1382) (w 0x37e4648021093a 0x2322077c7cd14e9 0x1714077413f806a 0x341447580210812)))) (q (q (q (w 0x232c05a80df118a 0x6dc1c240df827e 0x4fe35d81d081df 0x23243e180ef11d5) (w 0xa3c3b3899c81df 0x15dc11d889d0602 0x16940e883bd033a 0x101c05a840b06ce)) (q (w 0x1db404b88a10812 0x37c0d080ef1382 0x128c24e88c90952 0x234204bc8d10042) (w 0x21a05ac0970b42 0x740104087806a 0x37e30881768043 0x1042077c20b0c95))) (q (q (w 0x1d7457341778ec6 0x67627a84ee831f 0x100a048c5130121 0x1d4c22541a18b5e) (w 0x36606d80d88353 0x5c206dc5810b05 0x1d4c1094171888a 0x963448024835b)) (q (w 0x80a0dac74d037d 0x1ef404b41b788ee 0x73e1b381d0837f 0x60402b879d1a01) (w 0x7442fc86410eca 0x22dc45e88910bee 0x22cc46a828901b6 0x1a1c28f85811956))))) (q (q (q (q (w 0x36e20982070e96 0x7420c0c6b903a1 0xbdc0e841d985de 0x80e35781d083ef) (w 0x742102c6a503a1 0x9940e8420985ce 0x21604281d08417 0x742109c34f03a1)) (q (w 0x91c0e8421984ce 0x88e12481d0843f 0x8b20e8c35503a1 0x95c17e422584ae) (w 0x8c612b835e845b 0xe1201ec0b50079 0x232401e88eb0002 0x72a01ec0b514ea))) (q (q (w 0xafc46240b5816a 0x25c01e88cd016a 0x168c0428486807b 0x29140be8a46812f) (w 0x4fc24340b5949a 0x2e3c1f74085810a 0x2efa0e5c64117fa 0x63a11bc90f0fd2)) (q (w 0x6fc0c842398796 0x23143e0803c8323 0x23440c88a7506ca 0xb542d981f6807b) (w 0x6fe28a85108323 0xfc5248d2b1489 0x25941b28a4e847f 0x82414242478016)))) (q (q (q (w 0xf7c675424983b2 0x19c028825e849b 0x1d2028c88f1056 0x167431b40678c1e) (w 0x9462ce826e80eb 0x133c150803b0449 0xee28786d90cc2 0x45c09982391465)) (q (w 0xe2426082228473 0xd6433b80a50116 0x75452586eb04af 0x27543ab87c50f76) (w 0x99635184570ee2 0x1a8c22b877104ad 0x1bd437f803684af 0x27543e28a4b04ae))) (q (q (w 0x9943c38ab3006f 0x17d41e58b651246 0x2aa4519885910be 0x10ac09982390ae2) (w 0x90c243831d0a62 0x68c194807d0a06 0x1a8c22b87710b46 0x24ac0b68d2c8473)) (q (w 0x115c10e82390ac6 0x5b62d189d50ee2 0x23ac26e850301a5 0x12546b78577063a) (w 0x34e2b185a313aa 0x46c3e281431495 0x2aac55487bd1566 0x168c2b1826902da))))))) (w 0x34c3ba8a330796 0x752069c1a309ca 0x10ac2b182691a9e 0x42c5a3010a))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139103321989175),(1,9335079445721493610551),(2,15089819494550180372486),(3,1491011),(4,123703179010133),(5,2040039),(6,1139534415212847257),(8,1139534415078351001),(10,119860593524869),(11,123709488275657),(13,119860593524871),(15,119860593524883),(16,89619191332988),(18,35062649252999981638787113),(19,614086268942419310728731877461),(20,7261394825205866787606221319233577),(21,7932924208295196221575),(22,138555177050236),(23,7261984144513478249273217291558953),(24,42041683437065122646802528441948119136),(25,954878033323925636),(26,2072663),(27,3434659164715042123939580036287452970167492661),(28,139103321989303),(29,69219342114681466223239209),(30,9798992004),(31,16711688264),(34,127008962355252),(35,8449622215536330580174),(36,54504960150234700260387877024921362500),(37,1139516819469754525),(38,2109625641027444592700024500305942),(39,9335174023512558469308),(40,1029997548003702126206439948295),(43,13134568225872584286281),(44,7896161326732369723446),(45,75868397197554630463709384),(46,9076798002144061571207),(47,74357719601440902302056625),(48,7261949422343466637973225424478281),(51,9150598493086072537208),(52,108202661339699891323461673),(53,1013430327178428575),(55,117112082432089),(56,136902150914102),(57,70125999554385140944257157),(58,1121520017173307552),(60,15369674953),(61,8486529217774857560160),(63,126033911292098154500366356),(64,14362280022),(65,89464347903048400192700433),(66,4645226461361011664647871712198696),(67,16980582614),(69,139101174349986),(70,11437445226701668032543),(71,1139547610292166869),(72,923344037020311688),(73,1753174),(75,70125630542932577147363368),(76,1139534415481471191),(77,127007486189744),(78,36574286156390378747912223),(79,389300641935207681905832873525591345864708),(80,5132041435188613604346011772199008),(81,74961702787801061480702072),(82,16980402364),(83,1139547060267655288),(84,1013427028039835801),(85,2475676756727030871907466699316289960468070408),(86,139099899183156),(87,8560262141533687955592),(88,67103020661321796974485639),(89,5756068781163868618805),(90,7084238830028674629696),(91,31133566480215799031472148),(92,138555109081153),(93,1013428677843869849),(94,106113677393950),(95,123708548259985),(98,123709958062285),(99,139103590129716),(100,762639980793634386975482355762),(101,65289927079805032363884680),(102,954848893110493205),(103,10404368998033204142103),(104,68010047270111171421732997),(105,2542589882689843797279393399156965426768289823),(106,125905154768936),(107,69823399088004176815374468),(108,74357276821028091041325203),(109,3800484190580992712726),(110,1139537164662710374),(111,1004420928095117408),(112,6287839163020111044943508718927876),(113,968358592548855860),(119,1139536613296578748),(122,250093207781356225952919879697),(123,2535563671855190644012429787316228),(124,9150292209824074612856),(125,84122639949876),(127,626465669777864345963482218551),(128,125909249663177),(129,2352969983477604496554597858672669),(130,120411020501140),(132,1013427027905290373),(133,117108257234996),(135,93997819861729392307134505),(136,136903425425462),(137,5756068780064155664437),(138,7933005263191407755399),(141,626473221542612510257459929129),(144,75264709114047156185727048),(146,102266460979345),(147,9150553418602596302968),(148,1139541561568633005),(150,9076843046387410395302),(154,68627683121558699099494753616242483238),(155,589330793846625478553500041268),(157,14362550358),(159,15638011944),(160,14362288214),(161,12953264168),(162,1121519466880434272),(165,16710533160),(167,1052338497703708889209842769924),(169,702645114753835061),(173,1139514613868953628),(176,972894631594565785),(177,31133566480225694770438185),(178,1013428677172764817),(179,7121240438657044947092),(181,1013428127417245849),(182,4685791280568314802816189118980127),(183,139102583947416),(184,31133566489232894025056287),(186,1121521664493649974),(187,1396146124611772457),(189,1139541562978214089),(190,125908377215129),(191,136352395354232),(192,16712015912),(193,103669226418631032005124134),(194,9335061430222936572062),(196,14647106643980540108804),(198,9150598493085333971064),(199,11437526295343385714710),(200,89467631891887675096342536),(201,8449622213886123122823),(203,139104865665144),(204,16980222013),(206,1139537714687377601),(207,136353804124257),(208,959382182840967301),(210,1044961022799651021),(211,7084369465202650300469),(212,11363577188362450542621),(213,287233222680611878381962993672),(214,217903139613488559253786796037),(215,11363649242107862130708),(217,711652309847171095),(218,309515538334565630801816657949),(219,584378126515440842473337012364),(221,8486529200182671515712),(223,8560329705424642711688),(225,16980295833),(228,138555176222785),(229,257522661737848336671320621092),(230,136902620020800),(231,16711360552),(232,10268082216),(233,549694344805174999790585561236),(234,16913268857),(235,1013428677374107805),(236,11879686184),(239,123159664599136),(242,846763051877277829),(245,1013428127618637984),(248,15975344272682642743337),(251,12953460776),(253,123709555335328),(254,1139536612759576738),(255,67),(256,16711688246),(257,15638241320),(258,15638257704),(259,8322211925),(260,11879702568),(261,11879637032),(263,118761551274131),(265,12282175528),(268,15637733416),(269,12013690932),(270,1040449724912705683),(271,100617059360808),(272,130307497656441),(273,127005338427432),(274,774709854475821097),(275,136905708183753),(276,9335083923479846879284),(277,9298172442373052661881),(278,7084346957107567919145),(279,136905708314840),(280,864791194214244393),(283,13909367482122817151012),(287,136894969610304),(288,9150490368207477612664),(289,119860794826885),(290,8412688192243150454984),(291,16710942784),(292,102266460979240),(293,8376907544552654404374836162322487),(294,16643792961),(295,1607818055877165076),(296,136904298913999),(297,1135044003617046582),(298,9335174021313602404505),(300,139103590424628),(301,16710631478),(305,2109551357672841624852033526038545),(308,1130522268155822230),(309,1121520016233308313),(310,900803498021822473),(311,123709555400911),(312,103366958029716727928602697),(313,136903493492919),(314,7084410015748688412725),(315,16711688232),(316,307041168638452088749129302044),(318,105565935476894),(319,1013428126947205273),(320,16980074548),(321,1139534415213011132),(322,102266259734690),(323,1139538264443338925),(324,107598678058758090038738980),(326,16980418779),(328,215421213909605466986906886161),(329,11363757328498919055401),(331,11363649242107862032389),(332,67706782432692284393324608),(333,30528623955072463600427028),(334,1121520016971981000),(335,8376907544552654404374835960995895),(338,626472923923357118407934222493),(340,3984960646211910934569),(344,217903744076398367667885776903),(345,5839167553),(346,12953264180),(347,8523364151435908800665),(350,138555175993409),(353,1108012517094449353),(356,1135013219238117430),(358,1040455223679312073),(359,9224385467181551575197),(363,136352327729239),(364,14610298719827592028177),(365,255042247670882120309248696351),(366,139103724937380),(367,1062963875161890992),(368,8523364153085175996551),(370,32038895664264827462058000),(372,9335115469570778382486),(377,123709488275589),(378,126457260597391),(386,127008962699471),(387,1878034033922203674),(389,51177732271744540592822693277680771078),(390,123708548309145),(395,138553499222100),(396,2150098843603716459575852614696964),(397,138555177050177),(398,609134207144267341509550129302),(400,1026935627428962436),(401,1139538264443166921),(402,16980418748),(404,8523368657784785150085),(405,12684795956),(410,1396149973036613654),(413,4990042280206309504225031536951430),(415,37783211971508552973328425),(416,136354475212865),(418,12282175540),(419,16711606324),(424,614073270037942501373718536214),(429,7084401006900166230069),(436,139100905775156),(438,16980123821),(439,127008962617540),(442,99136381775375726545518600),(443,13134545706772720951337),(444,8523368657784919367830),(446,123158255820896),(451,2393557084698662332589892580884502),(453,59489605733910268203474826212166672452),(455,1139528367697477686),(458,1031444175731146949),(460,12618036867212637823049),(463,13872496536165005320245),(464,138553499058240),(467,139102919336093),(468,1013430327111753888),(472,139101979516980),(473,118761551192116),(488,76473007717344430653481012),(490,14647097636781151133702),(491,1135044005563695168),(492,136347764326487),(496,139101979811997),(498,16979435581),(501,13872496542763081990185),(507,138552828133497),(510,262470492295739760873408970758),(511,123709555220625),(512,32039670540121858879045636),(523,255046176163273525740431646761),(524,69219231393690126019870879),(525,116556286443604),(527,8265100695865148883040),(528,9187586559574310420552),(530,1139534415078359193),(536,1031444175261311109),(537,1032473428561973812063675949092),(538,9076784491345179041942),(540,1026932878649892996),(544,255042247670882120309248696342),(548,11363739317949035880468),(550,1013398437112578076),(551,8523368657784918974599),(552,574474001996506921287833665669),(554,123709756727497),(557,1040455222470844551),(559,1032478869355378396349382189109),(560,1121518367436087458),(563,9076811514592278274198),(573,139104999710772),(575,31133566412668951580811305),(577,11437373174605322559519),(578,1008912429671514166),(581,138548733771828),(582,31133566511758590756855849),(583,1121514519010713753),(584,1072091741169988442425332670500),(585,1121501870599700534),(586,9076770979995400216723),(587,107598198429891477224464425),(588,15053020595190753755202),(592,1031443076219510932),(595,136904567431383),(597,1026932878649893001),(601,113643491687314119574593577),(602,118211795427380),(603,103064763508823717417771046),(605,6510272597),(607,11437445230550093045801),(608,11363649245956488470569),(609,1044961021390094500),(611,99139259480963673385107464),(614,257522057164172480027539349524),(617,108206203155103788065808425),(618,959382179283927126),(619,886458763716739102561779728391),(621,123708548292761),(622,7785431311701242953865),(623,16710901812),(626,123160269267102),(632,136354475802744),(637,136902083084342),(638,139103255052384),(644,1040449725315408017),(645,864795044049289269),(653,1044962121573064870),(654,12953510009),(657,1139547610023682263),(658,37782178881774034973245469),(659,1121506268646277172),(669,93997782959210404992327709),(670,1071986468653228208),(671,102763306808175503287689289),(673,12544200349672429617172),(674,138555176222816),(676,7859245309593845407878),(680,257522661737839316826474324009),(681,31133566480221296723927081),(686,1135033563357323369),(689,8265109703064537825376),(690,3383639),(692,8412616123095850721344),(694,13872496543862660702281),(697,999917878962077846),(703,136904298913993),(707,12544240881519320178708),(710,574473094970082798742581878982),(720,16711360564),(728,250085953045711798476992749576),(730,1121520016703086745),(733,3247018816873397895199),(734,16711606336),(736,2109551357672767752304596720279569),(737,232759326963785807757710770198),(739,16711688244),(740,136903627808964),(741,8053588008),(742,3137895),(751,119688268305299409180672066),(754,123314344747336099095494722),(766,9150634525732254580777),(783,1071984270166769830),(787,118761551708293),(801,1121518367436087446),(803,15436906723),(820,10957829906074121445417),(829,13208364209366676987945),(846,1139536614907257008),(865,16913006713),(870,8560262142083443769477),(888,1648378493358686254),(893,131407076245678),(918,136902083084340),(964,139099899183261),(973,15033630785),(1002,1787965337157812228),(1003,1139536614974365892),(1004,123708548587673),(1005,1823994134176776196),(1006,1842008532686258180),(1008,13245311748956566044734),(1010,136904768676053),(1012,3547445),(1021,954875284611965093),(1027,3547421),(1030,3514655),(1040,626468995062089370050976153762),(1041,1121521661809295424),(1047,3481897),(1048,3547433),(1050,124826092160020613624643610),(1051,1783483730447679532),(1053,1819512527466643500),(1060,125908511531209),(1071,3547447),(1074,16710983744),(1078,1139538264174731440),(1085,10920940888539839766533),(1097,3514697),(1112,13208413752811003355174),(1118,3481959),(1122,864771401797632064),(1130,3416421),(1134,31133566412661804285370376),(1136,16980418747),(1137,1013428677844263072),(1138,1031448023216103557),(1141,1008886589873487968),(1142,123709555318944),(1149,9150598489234090483832),(1150,1139531116745236680),(1151,1062977069167222960),(1164,3383679),(1167,12886147197),(1174,419247152002633912475140212974032112369668),(1184,215421516141055859897210675204),(1224,9335065928323797557396),(1246,15033958525),(1248,1117012568181407864),(1253,123709488226505),(1259,702645113142878293),(1268,1013427028107010208),(1336,1139529467276435661),(1338,1116972980930379896),(1347,981897982156210240),(1367,1008926177124515936),(1372,1139516821281816738),(1382,3800484172986658979881),(1386,3383607),(1390,287228385538451353318900097044),(1392,1013430327178879136),(1394,1139540462594072724),(1396,11437373172956055117855),(1403,84120693112872),(1405,1067469668241670228),(1406,16980566252),(1410,119305065365576),(1419,869283249036984350),(1422,977365238222078024),(1423,2941271),(1424,2548021),(1425,36572293687334791633207316),(1427,3416405),(1431,84116934934568),(1434,160950945671151468505186172948),(1448,138555109081185),(1449,7933005284632488460420),(1457,8560262140434176327816),(1458,3416373),(1460,16980222140),(1465,977365239832690760),(1470,3514709),(1473,725165861937872960),(1478,3383655),(1484,123158188204128),(1487,12886147193),(1493,136903425425460),(1506,113944505508479128345944084),(1517,3514711),(1519,89464348029142593159110694),(1521,102762273731957281459183645),(1523,16912679009),(1528,14610375307411482837058),(1547,138552692973652),(1552,7084252354570109820981),(1558,972895731307806868),(1561,1139531116677685405),(1563,130857454641328),(1568,2150128559605231334346751075393563),(1572,972895730301067411),(1579,103367511454560235886788630),(1580,139104999022653),(1582,139105000005820),(1584,138552693170260),(1585,138551887863880),(1586,138550679904310),(1593,136352327770232),(1599,16912678977),(1603,123709554950239),(1614,9150589481488032718968),(1619,7932955736241568268438),(1623,8523395679932775022793),(1640,8781695141208057897161),(1646,136353804632183),(1651,102762974726249779869425732),(1653,16644571233),(1657,1040453574143418569),(1660,8523368657784785150088),(1661,1117012568382709880),(1662,118211795853513),(1665,123709957972128),(1666,123709488275652),(1672,136903627808916),(1675,9076798001593969721415),(1676,108202698242201285109932073),(1678,574473094970082794893887996036),(1680,138551350796352),(1685,16711868617),(1690,1067478469435760772),(1703,16980590821),(1707,9076811512392851906713),(1709,4990042280206309504225034221305990),(1712,1396163716931960863),(1719,9076770979996407218326),(1722,37480722203628425615786021),(1723,16980476083),(1727,123709488275604),(1735,1121518367436087431),(1737,586853704731496090487578239174),(1738,136904768684247),(1740,118211795460249),(1741,119311306784854),(1742,1013431976446140569),(1746,1121520016569286804),(1750,118211795427476),(1752,1121531562716569813),(1758,123709958054089),(1763,9076770979996205965462),(1766,136903760986196),(1769,1013428677843878047),(1771,1121531562716569815),(1773,136904768757975),(1776,1139538264443338916),(1777,119860593524888),(1784,139104060186781),(1785,16980271292),(1802,1139541563179376841),(1812,123709554892945),(1813,1013428127618572441),(1839,11363649245956354228265),(1857,93091014645392451370721300),(1861,139103590424733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676425 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe241d781a9130d 0x1ef43e28a4b0532 0x12fc42c8b6503aa 0x2aac23483cb010a) (w 0x5f4547864902da 0xc7426e80ae810b 0x1dd40998c490aee 0x68c35680851466)) (q (w 0x66a042c5a313aa 0x2be1c483931706 0x6d211cc8bd005d 0x356c6b741b58826) (w 0x14ac2be841884af 0x99e1be8a4a84cb 0x2a3c20f852b00dd 0x25841b28ab10b1e))) (q (q (w 0xb92037ca7f1496 0x19a412f829500da 0x8540128acd0552 0xbd40dc428f8476) (w 0xa3c55482650ae6 0x5dc25f83b9078e 0x99c5198749155a 0x2aac3458131056a)) (q (w 0x2a3c295806f089e 0x2ac453f857d0b1e 0x292c58b89a706ca 0x2bf402e428f92c2) (w 0x75413286d700bb 0x20bc45e802f1552 0x216442d8b6511aa 0x28cc4d38143051e)))) (q (q (q (w 0x113c55582b504ce 0x163c547852b00de 0xd945588a7f0afa 0x172132ca4b12c2) (w 0x13b429e405d8a56 0x1b5c0fe805d0c3a 0x2aa40ea88fd00bb 0x235441788bd005e)) (q (w 0x12fc42c885b16ca 0x9940d183cb0286 0x14ac037844f1556 0x275453f858f151e) (w 0xad41338a330afa 0x292c4b083651562 0x269c67e80de80df 0x2ac415a817d01a6))) (q (q (w 0x15cc0078a4b06ca 0x2584098806f08b2 0x39405b42658afa 0x34c58b8143022a) (w 0xd9455882b51552 0x3c1338a331496 0x4c403784590ae6 0x994547857d12c2)) (q (w 0x269c5b180de81a7 0x2ac415a80850d5a 0x15cc03b8a4b06ca 0x2584098806f08b2) (w 0x1a8c55541158afa 0x99408a8d1d01a6 0x15f4007807708b2 0x90a03bc06f12c2))))) (q (q (q (q (w 0xf4366812f086a 0x115c3b886a3134e 0xad42be816d043a 0x292c4b083651562) (w 0x32a069c07700de 0x50a065c9a7162e 0x1ec06583cb0aa2 0x10ac0208a8f1552)) (q (w 0x15f403e84870852 0x25841b28ab1056a 0x1bc1338a331496 0x50a020c0d31556) (w 0x2aa43de8ab30236 0x99c51983cb010a 0x292c1b28ab1056a 0x9a40698aab00de))) (q (q (w 0x15f44b080410ac6 0x2aa420681aa810b 0x2d8c080848100c6 0x269c0a180df0a1a) (w 0x15cc24a8731010a 0x15f4020856311d6 0xad41338a330e92 0x292c4b083651562)) (q (w 0x34c555807700de 0x107c05b8a8e8083 0x21ec0a7408581ca 0xf2c25f8b2310b6) (w 0x97c03180850196 0x8ec55482150cd2 0x15f4341813f0d5a 0x2ac415a82671466)))) (q (q (q (w 0x1bc525896106ca 0x4060698aab00ee 0x50c087c10f097d 0x45615a86850c82) (w 0x10ac01980310e15 0x7543eb80ef0dae 0x50c346810f0c7e 0x28cc08a8aa902fa)) (q (w 0xd9455882b504ce 0x2aac0378a4b12c2 0x404020843f01a6 0x7f4018870c8067) (w 0x27540ea80ef0dae 0x1bc13381010082 0x292c4b083651562 0x97c03180ca8063))) (q (q (w 0x2aa410a8669010a 0x50c346823b0062 0x34c55580330796 0x15f41338a3300ee) (w 0x25841b28ab1056a 0xd9455881df1496 0x1f14018ca4b12c2 0x2d9446a82388067)) (q (w 0x2aa442c885b0cd2 0x36542d086ab097e 0xd4c51983c1010e 0x2c55580310afa) (w 0x73c0198ab11566 0xf7c4de80331562 0x8c40c040318062 0x35dc01540339b2a)))))) (q (q (q (q (q (w 0x13240a9861d0f12 0x15342a78dc70872 0x1db4007813d1b1e 0x23f46ca86ab0a56) (w 0x83c086803c801f 0xc44b0402b9a22 0x10629582568063 0xcec02ac0551add)) (q (w 0x18e3b6800b0a56 0x51202ac05300a9 0x3da037c55706ca 0x1de5c688930716) (w 0x1bc558855703bd 0x21601a81d480df 0x11a42c68b1d12c1 0x33cc06f81848197))) (q (q (w 0x1bd40ea8ab90196 0x88403d84570136 0x275452580850282 0x1a0c38a84c90e26) (w 0x1f1452581f70f8a 0x2aa40ce81d4810b 0x292c34686931556 0x25c4b0409b8f8a)) (q (w 0x1b5c03d8457012f 0x1c5404281d509fa 0x1f14525809b03ee 0x28404b40858d06) (w 0x1ec36b80ef0e1a 0x25e27e81f70d06 0x1e9a04dc6450fad 0x28637f86f51572)))) (q (q (q (w 0x28430f82230115 0x25c22b879313aa 0x292c34181d509fa 0x140c2868aaf0f8a) (w 0x26c0ea4097810a 0x1a343498aab1552 0x2c840c74097812e 0x11ec1e58aa9006e)) (q (w 0x45c06f89a71a9e 0x14c43c98379195e 0x140c2868aaf09fa 0x26e0ea851d1466) (w 0x1e4c04d8d4f00f5 0x140c2868aaf03aa 0x292c042809708fa 0x1e4c050407b8f8a))) (q (q (w 0xc140d2870d155e 0x75427e819d0dae 0x7dc5558aa90c8a 0x29fc34b868b0d22) (w 0x292c34189d500f6 0x138416f407b8f8a 0x1a8c01b8d92810b 0x104c53f8b1d08ae)) (q (w 0x2aac3d686d10cae 0x2a3c0a1802f042a 0x1d2427e80351b32 0x235448787e91062) (w 0x2aa44828b8d120e 0xd2c519839f064a 0x258415a803100f6 0x97c03282e4806f))))) (q (q (q (q (w 0xc2c073831917be 0x6bc2488397071a 0xa5c41884c1042a 0x261c0a183010fd2) (w 0x243c1928aa9006e 0x1d5c1a58a33073e 0x1ec0188aad14ca 0xde4b082b507be)) (q (w 0x6a40728dad151d 0xe7c48787e90892 0xe2415a84fd0062 0xdc24283af130e) (w 0x2e640ea807b12c2 0x4c00c8020806f 0xa241c58d748043 0xe7a02bc64100ae))) (q (q (w 0xc9203dc749046e 0x7f434c86d71042 0x814111812c812f 0x28609f88fe8137) (w 0xf201bc7c3006d 0x5600a801b003e 0x196c6f0886d0ff5 0x353c1c087370492)) (q (w 0x1b5c3cc8021064a 0x1784673401b8406 0x23545c6889300ae 0x241c482890d164e) (w 0x1c2c10486fa803f 0x1c4202bc13f0142 0x28637d8129045a 0x291c0008039145d)))) (q (q (q (w 0x103426382e88197 0x25446284cf0262 0xd6c0b983d101c6 0x18f4449827b1706) (w 0xfac287890d0142 0x16c0368d57150e 0x2bf439b87390f2a 0x1b5c6a783250036)) (q (w 0x24d404c87470c46 0x32c2c7859f1c52 0x345228a4f0d16 0x1f1401b80350282) (w 0x18f42878a8680b7 0x7c2b640d391c6 0x11341378a87095e 0x16c526856901a6))) (q (q (w 0x2914527858f0d16 0x167c00681ff0132 0x1d1c01a81410f32 0x1d5c01b87c50196) (w 0x1c442fe8248803f 0x7c5cf405b8e16 0xe601c895281cf 0xdc00f80e70002)) (q (w 0x10c41438224803f 0xdbc34c864505ba 0x2f141cf401b8036 0x39c14d8b2e81cf) (w 0x6c52685690d22 0x29142c7801f01e2 0xe24069844d0196 0x1f141378a8716d2))))))) (q (q (q (q (q (q (w 0xd40a0859f0132 0x224c1ba401b806e 0x1a043bd843f121a 0x1a64160806d149a) (w 0x1c2c388809b0d06 0x2b43d286f50e6e 0x2a1c28786dd0036 0x38a404c826f126a)) (q (w 0x1d1c3cc80210b3e 0xd40a0801f0ee2 0x32c522858f0eae 0x89200dc0370f8a) (w 0x6c4aa401f8086 0x3401c401b8f8a 0xdc00d80398002 0xc8a00dc0350282))) (q (q (w 0x142c05040438d5a 0x255428a84db017e 0x1b745b4851500ae 0x166c04c89cb150e) (w 0x6c01b80350282 0x4ac4aa409b8f8a 0xca41748053118a 0x14543518457037e)) (q (w 0x2644e58a870dba 0x45c17440538b36 0x8ec68c8335087e 0x2e34487885f0796) (w 0x1f8445840d3920a 0x84462040e78eae 0x20c4403825d030e 0x6dc68c808911ce)))) (q (q (q (w 0x3be11d8641087e 0x62a07bc14705d1 0x1f74403849902be 0x3a429c88e700ca) (w 0x346446e80230112 0x10fc5a981b701de 0x385438882d501ee 0x1dec07386eb0dda)) (q (w 0x289c1e5823b01a6 0x2fc0718935068a 0x6f42fa80cb0e8e 0x266c5288a410c7a) (w 0x6ec1c484af0eae 0x10c5268a4f0c82 0xaac0ad851500ae 0x5cc3cc8021015a))) (q (q (w 0x18445b483690502 0x26c3d287851b7a 0x1f1454386dd00a6 0x6c2cd80991396) (w 0x255401b80350282 0xd40a080390f8a 0x154061401b806e 0x12d41d981f9007a)) (q (w 0x1bec168850b058a 0x18440ca879500b6 0x23b42658afd0f4a 0x91469a8321018a) (w 0x1de4141826f072a 0x35fc29587990042 0x26468282f3002e 0xd40a0801b0b26))))) (q (q (q (q (w 0x3f401e4021806e 0x1f144aa8023889e 0x164c6bf852b0042 0xd40a0801b05e6) (w 0xd40a08039006e 0x76438a401b806e 0xf2010c2030db6 0x8201cc8e50326)) (q (w 0x42c39e80950076 0x128436c854d099e 0x143c0848e29072a 0x862d588ed03d2) (w 0x25b201dc01b0d85 0x7bc68140438036 0x2594014895a80a7 0x143c37087108053))) (q (q (w 0x4c00c803c80ab 0x1ef40214013803a 0x7600d855c8033 0x6c01b87bd0455) (w 0x15e00d83f68087 0x318a032c01b18c1 0x10c31b40898036 0xec01b801903ea)) (q (w 0xec0a180188087 0x28fc04689ae812b 0x243c42f87bd158a 0x10c30880950966) (w 0x15c3ab801b006e 0x10e04480650b1e 0x52046c1430075 0x183c305809b91da)))) (q (q (q (w 0x16ac6ce40bf8b26 0x32e47180148187 0x62069c01b18c9 0x10c01d80370186) (w 0x12fc3d9806081cf 0x15945c687bd158a 0xe7c487890510be 0x74044801b0b12)) (q (w 0x1860fa8018803b 0x25400e8141017e 0x10c069803b006e 0x6200ec0e70bea) (w 0xec00e8043856a 0x741a5803a803b 0xea404d401d8032 0x5204ac59311c6))) (q (q (w 0x2af457086990986 0xe2403d84c1041a 0x238c00e803b07f2 0x243c3f48697006e) (w 0x1d5c044858f0966 0x1c0c715407b8036 0x2af434c864500be 0xbec4a2806d0322)) (q (w 0x20c400e877100f6 0x163c259890f01a6 0x2343ab808900ca 0x7d400d822b00ae) (w 0x17e00c80370076 0x119c03dc16b0029 0x17c1dc818f022e 0x217c00e877101a6)))))) (q (q (q (q (q (w 0x238c04684b3121e 0xec0fa822b00ae 0x1942c78019006e 0xd2c00d87570112) (w 0x5200ec0190076 0xb2202fc06b0c26 0x1a5c02f89af013a 0x23b40a08589011a)) (q (w 0x8ac00e80c3012a 0x7d43a480890036 0x6601b803b0032 0x7d44718ae100f5) (w 0x10c3de80188037 0x27a402b40198076 0x6401b851503d6 0x6601d803700c2))) (q (q (w 0x764b0806f1539 0x24b201bc50f0029 0xad44a9403b87aa 0xc041494043944e) (w 0xe446cc898680af 0x1961c98c2080c3 0x8a035c2150865 0x6046ca40238a56)) (q (w 0x5432380d880df 0x1046e38cfd1092 0x14ac05981530226 0x82c37d8c368083) (w 0x1ee653821f0432 0x22610a824f06ed 0x1cdc6f0801f0cb5 0x3c015401f9a9e)))) (q (q (q (w 0x3e0098d2b0b2e 0x165c68886270081 0xae3b6800b0a56 0x222020c6ab0fc9) (w 0x103407284cd034e 0x190434485c91a22 0x1aac36b801e811b 0x2540ca8282803f)) (q (w 0x2aa4548809b9afe 0x3940cc8088813b 0x3444313840d0872 0x34ac29585c90b2e) (w 0x4c3c4827b003e 0x9ec00f809d12ba 0x2aaa04ec0130f12 0x3fc51740b381ba))) (q (q (w 0x2cc2478353151e 0x376c54740bf8016 0x2fc04e81810fca 0x2763e3800b0166) (w 0xdc05fc4550539 0xaf2069c25104d6 0x2aa204ec7c7013a 0x1bc519801f0aa6)) (q (w 0x2cc4b085a506a6 0x4c3c4827b0016 0x249410a85c081b3 0x6f44ad89631292) (w 0x5941c4826b0c7a 0x1a0c5b4850f03ae 0x148c3c1806f002a 0x364253859d04a2))))) (q (q (q (q (w 0x2743e3876d1a56 0x257204ec7c7057a 0x49402a40d98056 0x2843ca82850df6) (w 0x143c5b487a50a16 0x2c12880150dba 0xf7c02ac0130a46 0x1f044b0854501bb)) (q (w 0x25842ce806e81cf 0x39e04e87c701ce 0x224074c0411551 0x1034030800b1556) (w 0x172468880e5039e 0x37415e4089951e 0x2260e7808901bb 0x29fc355829b1551))) (q (q (w 0x16940188d2b1b2a 0x16944c3806f01e2 0x39c04481cf01ba 0x25ac018c7c7013a) (w 0x18dc28780668113 0x167c0f4809d8c7a 0x1f1c558808901bb 0x9f413a40e78062)) (q (w 0x264137801481df 0x1bec02d40c5818a 0x843d280230f2a 0x2a6400b8d7f05e6) (w 0x274318860b0c1e 0x167c06280670dba 0xb7455d40178026 0x28459a820d042a)))) (q (q (q (w 0x864a183df05c6 0x28f438882d50205 0x16e3a9807b0df6 0xb5408182131479) (w 0x35dc02d82050e2a 0xd4202dc7530dba 0x8203dc1170266 0x5c03d805b01e2)) (q (w 0x2da41e2850b01de 0x7cc31889ad0dba 0x183c3088067037a 0xe441ef80c5013a) (w 0x39c00bc59f131a 0x1f1c0188ab10112 0xca010c0310172 0x2bea007ca47001e))) (q (q (w 0x28bc368841b0552 0x3c1a68df1054a 0x1bc69580210f32 0x260a007cd950d56) (w 0x2592007c00f0056 0xc6005807102c6 0x3c4aa803392c6 0x155c010823f00de)) (q (w 0x2582007cd950d56 0x5e4015895d0bd2 0xd341d0400f801e 0x2b1423f8abc80b7) (w 0x11fc519407b947e 0x1ec3df8aab1552 0x139409c8d6f087e 0x11a43f284390302)))))))) (q (q (q (q (q (q (q (w 0x16c1d0822f007e 0xac107840d007a 0x2c29585c90c4e 0x3c01083170eda) (w 0x292c2f38a5680b7 0x25b42f3896080f7 0x3e007805b0113 0x138c27687810e25)) (q (w 0xbac1f083a7002a 0x251a02dc0130116 0x155c02d8dcd0bd2 0x3c010895512c2) (w 0x1ee03d8a4680b7 0x25b2045c597182d 0x16c4b0808b0bce 0xcc4ae400f801e))) (q (q (w 0x8fc355895500b7 0x842ab806f1b2a 0x1be009800f08c2 0xca025c0130095) (w 0x373413b836d003e 0x842ab823f12aa 0x22418b401f80de 0x4c0078461003e)) (q (w 0xaa41f28024801f 0x2142bd401f8ea2 0x3e007896a80df 0x11e305860f008d) (w 0x1c2042c9d712b9 0x21401640018002 0x18f40f7802b0002 0x94405f80150a1e)))) (q (q (q (w 0x2554007896b0b3a 0x49c6e340018042 0x366c313854d072a 0x1e4c4c685e91532) (w 0x353c1d78afd0e72 0x29542ab83250dae 0x1a242668a3c801f 0x1034561834b0c82)) (q (w 0x189c2a680e50046 0x2a642958d9b09aa 0x8452a80010aae 0x2262e98d16810b) (w 0x13dc4e0846d0a62 0x1408b85e509a2 0x217c44980510672 0x236c46c88d50336))) (q (q (w 0x104c14d865701ca 0x155c2be8b730d2a 0x8543a88ac703fe 0x29542f4898d03ce) (w 0x1dc418080010042 0x2702045c2a91586 0x2766e385750ba6 0xe1c0f281c71285)) (q (w 0x56404e8117024e 0x37cc22780f90336 0x1d8c56187710116 0xf2c2ff83010552) (w 0xd2c36889ad147a 0xf846f881e70096 0x2142f4898d075e 0x2b3c0a1800f1576))))) (q (q (q (q (w 0x2ac40108a550002 0x2007cab10f7e 0x6a025c02115ee 0x8452a800f0b3e) (w 0x23f41ca400f8002 0x11641a9808d149a 0xf40988d6f1b8e 0x1724688862701fa)) (q (w 0x17ac5238a570a56 0x16943b6897b0bd2 0xd940108a4b048e 0x6e0258001001e) (w 0x289c042c01f1499 0x1ec6ca83530d56 0x1694025801b091e 0x4007824706ca))) (q (q (w 0x94249401b8042 0x2934016875100ca 0xd9412384a700aa 0x3c00d80d3039e) (w 0xa12000c0210002 0x4c0e9400f8026 0x8600980ac8037 0x7f2016c01309b9)) (q (w 0x4c2a4404b8026 0x1ee009816680cb 0x25a045c01316a5 0x4c02e408d8026) (w 0x164c02380c48027 0x17622b8450808f 0x8e2a786270045 0x9fa04bc301035d)))) (q (q (q (w 0x2bdc4b5409d89a6 0x2aec1f48c5c815b 0xbd439784170372 0x2a242b98575087e) (w 0x155c6cd852b1586 0x2fe4b581db025e 0x7c2a6842d1575 0x55c62e84aa81cf)) (q (w 0x1943978389185a 0x32742ba80bf0162 0x366c295812f03b6 0x2b92058c55712d6) (w 0x2aec00986d700ca 0x26b41e584bf0a76 0x2b407389c10162 0x28f452a898d11fa))) (q (q (w 0x2a646cd852b1586 0x2ac45a8855712d6 0x19bc22184008027 0x1054207872709ae) (w 0x214c5be854317c6 0x1fc0d4885911be 0x162c07887670602 0xc941cd8ace80cb)) (q (w 0x1a3c55d80650712 0x4c05681630476 0x2a244c68ac70002 0x4e5618a3d1562) (w 0x155c6cd852b0045 0x2aea011c96b1532 0x3c42c5808d0536 0x2954544898d0046)))))) (q (q (q (q (q (w 0x2ac400980ad16a2 0x4e52a896b0696 0xf2c3d9809d1359 0x212c56a8b8d097e) (w 0x28f457b868f0352 0x2a644c6839b1512 0x2b3c56181f5012a 0x29544b58013001a)) (q (w 0x7d42cf8dd28047 0x1bac64387ba80ff 0xf2c19b82330cf2 0x1e1c3b1807f135a) (w 0x2b5448c86450d32 0x6a40da884b1576 0x8c180877115ee 0xe6c54c817f147a))) (q (q (w 0x340fa8acf012a 0x25ac52a80130b3e 0x1f1c006ca89131a 0x5e00b896a8027) (w 0x4c558800d0172 0x1e400f8aba801b 0x33ea009ca3d001a 0x12c36b8715051a)) (q (w 0x3c405b8abb0d5a 0x344c680131532 0x2b451e8ac314aa 0x29541a58ab116a2) (w 0x4e558824d12d6 0xde467d802d19f1 0x1dc42d1812f086a 0x68453a4023843a)))) (q (q (q (w 0xb610e82e10a56 0x8cc08b851b0639 0x212c56a83370672 0x2340788abb012e) (w 0x1efc567802d1532 0x28f418087630796 0x1dc435185a3131a 0x2ac422b8023135a)) (q (w 0x340098a5515ee 0x1cf4161402d92d6 0x168c09982b7063a 0xb203fc4570ee2) (w 0x8c558807f0f8e 0x4e4b5800d0026 0x3400987d912d5 0x2e400b8012801b))) (q (q (w 0x1ba006c00d14aa 0x32744e0872f0e72 0x30cc02586d718ba 0x9e2009c3af07c2) (w 0x94157828b078e 0x2aec56686890aa2 0x366454c8e8b0ea6 0x28f40bc8ac7159e)) (q (w 0x25ac0068a550696 0x2b0c55887bf015a 0x47c08c87d4802f 0x5e1a080168047) (w 0xb600680dd12d5 0x25ac00680dd002d 0x2ac412680ac802f 0x85407a89428097))))) (q (q (q (q (w 0x4c4e08abb0a12 0x3400083e11866 0x2a644b5812f002e 0x2d44006896b1b32) (w 0x13c40258ab11512 0x13e45f887ba8027 0x12647980490de2 0x11b40cd8df30111)) (q (w 0x12426884f71382 0x5dc19c888b022e 0x247407283d5000a 0xa6c0288859111e) (w 0x85434a841300d6 0xc043b183cb0bfe 0x23451e858b1576 0xd2c1d783e11532))) (q (q (w 0x29cc00085571b32 0x5c3b88665158e 0x2d444b5800d03ce 0x12c00989ad14aa) (w 0xb41a08a891562 0x29437f8cd0800b 0xf84046858d1be2 0x115c2d18d99075e)) (q (w 0x1efc5678ceb0d46 0x25ac0028017001a 0x1cc53a400d9562 0x1a8c00682cd08b6) (w 0x142d1821d08ae 0x251a002c96b002e 0x2552006c38900ca 0xaa009c00504ee)))) (q (q (q (w 0x1455e8017854a 0xb400f896c805b 0x1aac12387bf0026 0x58c4ae401f800a) (w 0x7c016c24712c6 0x14355803f0026 0x5e00b8004803f 0x1aac00b87bf04a5)) (q (w 0x257200bc01f000a 0x7c00b81750062 0x1401f80130d56 0x341d7804e802f) (w 0x25944b3803f009e 0x8ec5f3895d0016 0xfc00589650d1e 0x1f9401f802d0fca))) (q (q (w 0x4c000801700e2 0x7bc0154001800a 0x1aac02d8961012a 0x129c019400d807e) (w 0x343f2896112ba 0x4c002803f0002 0x129c3cd400192aa 0x1f1c6eb8960801b)) (q (w 0x2009c76d0302 0x26c06c40178f8e 0x5c4b08c7f0a6e 0x251a00bc0050002) (w 0x32a00fc0cd1d06 0xa7400f816503da 0x24943e389610b3a 0x236c41887e90106))))))) (q (q (q (q (q (q (w 0x85400b895d092e 0x25944ad89630d1e 0x14005800d0026 0x60028d2b0002) (w 0x293c6ca86ab0109 0x16942498d210016 0x282006c365039e 0x1eb4265850b0182)) (q (w 0x1b74538814d0a9a 0x153c08383650016 0x363e3800c8027 0x37c17a80130579) (w 0x190c6b780631b8e 0x16943b6800b0a56 0x16d452581cf025e 0x2aa2009c365001a))) (q (q (w 0xd4c3558a3302c6 0x2c55585a51b2a 0x29fc0e78013151e 0x252009c00d0b6a) (w 0x5e29585a502c2 0x21645b284c101d1 0xf140308a33097e 0x2aac4d38a4b06a6)) (q (w 0x5e1b2800b002e 0x129c52681630925 0x29145278a4b148e 0x15200fc3650016) (w 0xd940058aab0166 0x2aa406980c88057 0x235441788bd005e 0x12fc42c885b16ca)))) (q (q (q (w 0x365435583010782 0x38a4499402d8b4a 0x125c46d88310106 0x28b45178a35042a) (w 0x1aac015802d1466 0x16946ca83530d06 0x4c00b801f057a 0x469581cf001a)) (q (w 0x160cf8001800a 0x4006c3d91549 0x5e00081968027 0x7e24d85050145) (w 0x4a015c3ff1285 0x8ec02640138f82 0x4c056402d8602 0xc621280b88027))) (q (q (w 0xaa00dc1690035 0x2d944068057013e 0x2b7442c885d01da 0x26b409183cb15d2) (w 0x1d341cd85f5031a 0x29c4768acf0186 0x2a945638a7303ea 0x2ac42d580130002)) (q (w 0xae4c6896b000a 0x7cc4d682911285 0x25ac0008aa503ba 0xc400980051562) (w 0x25ac4c6802b14aa 0x2702015c0051562 0x16ac47680a9020a 0x2b3c639810703d2))))) (q (q (q (q (w 0x28f401581e9084a 0xae4b580051562 0x6e0c6801b1381 0xfe441b83890075) (w 0xce402b83b9078e 0x8d445d885f0fd2 0x1d4c18085c30ac2 0x248a018c2070a3e)) (q (w 0x1a643dd8ac303e2 0x1b6438887150dd6 0x14558850f0026 0x2df429f80ce8067) (w 0x397c4258853106a 0x1e1c1e380331576 0xc40c487ff0b76 0xacc52a80530bea))) (q (q (w 0x81c292898d03d2 0x29cc56382b112d6 0x2a942c0851f035a 0x1455880130002) (w 0x92c414403b8602 0x1a0c34c82611586 0x1c4438a83330dd6 0x455286d90066)) (q (w 0x14558850f0026 0xcc2d88aba8067 0x1b43c3803b05b2 0x14c2fa80310312) (w 0x26340f482b314aa 0xac44b582070a4a 0x147c0d68a73158e 0x4c0008aa50b02)))) (q (q (q (w 0x4e18080051562 0xe2405781b107f1 0x1ec00d80530026 0x14944c681e9003e) (w 0x295410383010b02 0x4552896b0566 0xff2009c0051562 0x12dc0c185410732)) (q (w 0xc622285810a3e 0x4c00d80911285 0x26340aa8151003e 0x1455885810a4a) (w 0xacc52a82070602 0x4e0008aa512d6 0x4a00dc1e911f5 0x25ac013801b0292))) (q (q (w 0x1604292898d19ba 0xc040028ab11512 0xac54c8207147a 0x2952009c001154a) (w 0xd456787c10696 0x4c4b58001154a 0x1f043ec8a548027 0x25ac0098017159e)) (q (w 0x21a002c0051562 0x25b2009c0050002 0x208c4b1401787ae 0x25741b28a468037) (w 0x40438544803f 0xc0416d4027800a 0x6cc1b2899a8057 0xae18084410056)))))) (q (q (q (q (q (w 0xce4cd83651291 0x26f201ac8ed00bd 0xd431b403b807e 0x353c39b8de0806b) (w 0x4e00982bc8093 0x8c201ac5a90069 0x4c002404b807e 0x1e43558120809b)) (q (w 0x21c00b404f8842 0x14600080050f7e 0x1dbc11840538f8e 0x1401f895b044e) (w 0x1cbc62c802480ab 0x1adc3c187510552 0x7341238017016a 0x5e5828005007e))) (q (q (w 0xa012c03f09f5 0x254c3e085451a9e 0x25546d8872f0ede 0x740e7818104ee) (w 0x255202dc0050002 0xac01a81dd03c6 0x140008081048e 0x1860ee803480bf)) (q (w 0x13ea02fc7c100bd 0x17c00282010f82 0x14c00e805b004e 0x2c8424140278002) (w 0x2c55a89ab0982 0x16e0008081000a 0xfc0e7801312a9 0xaa402d4013800a)))) (q (q (q (w 0x1ccc3688389009e 0x5342a78ae51322 0x23c0088017084a 0x742d4854500aa) (w 0x4600980050002 0x2d200bc04b0009 0x1401f8247067e 0x1f0419780170e9a)) (q (w 0x9c02980130022 0x256c13989528023 0x1ccc12a82bc8027 0x4c1a98a2d044e) (w 0x740138011004a 0x46002800100a6 0x257408880ff0579 0x740088a93003e))) (q (q (w 0x4002800b00a6 0x425d80808023 0xacc2e540138022 0x5e00080810022) (w 0x1bb41388b1f0051 0x1a3c3b284690c0a 0x212c3d9829e804b 0xf1c1e4883b00ae)) (q (w 0x2c01285df0062 0x8ec43282070ea6 0xb408e87db0312 0x14123868f088a) (w 0xc0415881ff035a 0x404080110a3e 0x7ec01b4025802e 0x1ccc16785b704d6))))) (q (q (q (q (w 0x11344bd87830e5e 0x149401283650b6e 0x4410383010056 0x4c00e80170102) (w 0x1435582470002 0x1da009c00504b6 0x72c46988d9047a 0x19042f680eb01e6)) (q (w 0xa6c2098215092e 0x1a3c009801b091a 0x1443282470eca 0x5c0408011040e) (w 0xacc04040138002 0x4e00880130002 0x14009803f123d 0x40408011040e))) (q (q (w 0x14009803a802f 0x440008081040e 0x149426d897a8037 0x7342de8a270602) (w 0x40408011040e 0x1400b8013007e 0x4410387c10036 0xd2008c0010102)) (q (w 0x315a009c033017a 0x18241e5810f0306 0x5e091823b0eca 0x7400f82010026) (w 0x16142c084450d1e 0x2044aa803f04ee 0x1412380110002 0x111434780168037)))) (q (q (q (w 0x20bc45e802f016a 0x216442d8b6511aa 0x18411d80331ac2 0x91c040801f09f6) (w 0x74002801b06ca 0x5e2e5800100a2 0x248c2b386670f75 0x217442f845f17b6)) (q (w 0x48c1e58d6110b2 0x8ec18680330c12 0x1e1c0e685bd144e 0x5c103851f0b02) (w 0x442e58051003a 0x404082470eca 0x6002801b06ca 0x2001c08f0005))) (q (q (w 0x600c8053009a 0x1603e821d0079 0x116c002805d01ad 0x4600085a0800b) (w 0x122a00bc0010969 0x5e00080170386 0x295c00c81c9159d 0x642e38ace8037)) (q (w 0x2ac200dc01b0002 0x6c00c8ceb008e 0x412c401d8082 0x7600d801d004b) (w 0x406a82030091 0x7400c800c804f 0x5e00b896c801b 0x5c006801d010d))))))))) (q (q (q (q (q (q (w 0x5e000814a801b 0x25aa006c7c10019 0x6452a401d8032 0x72015c00d0053) (w 0xae000802b056a 0x2552016cad50269 0x401585a10b8e 0x4c42bb400d801a)) (q (w 0x2d42015c03d0116 0x641268a55004a 0xbe0008baa804b 0xc6000800d1755) (w 0x96012800109bd 0x2a62019c0010b8d 0xc600680310032 0x3ea01ac00103a1))) (q (q (w 0x419540378002 0xf6000821a8077 0xd1a020c00106d1 0x41d840478002) (w 0x12e00080e28093 0x2502026c001018d 0x4396404f8002 0x14e000834480a3)) (q (w 0x8202ac0010501 0x411440218002 0x16e000852680af 0x11202ec001026d) (w 0x415a40458002 0x6000804280bf 0x2ac2013c0270035 0x13400d40438032)))) (q (q (q (w 0xdc02b800e809b 0xe447082c5007a 0x44021869d02f6 0xe62cf8e28806f) (w 0x346462e843f04d1 0xf9c08b87290712 0x2e3443a8335066e 0x984414882f15aa)) (q (w 0xe44a182e300da 0x2a244d6868f0382 0x167c05d8019131a 0x1d9c1e080370086) (w 0x4ec008804d0476 0x6c0128031040e 0x17c0088029004e 0xa6253801c804f))) (q (q (w 0x34013896102de 0x31ca013c01b004a 0xde008805f0032 0xb611d87670059) (w 0x258201bc037004d 0xa601280370052 0x244b58033123d 0xf601989548013)) (q (w 0x2584014800912bd 0x9c0188025006e 0x2aac00580428013 0x3a013c009004a) (w 0x34022805d0dea 0x3c00c8ac2801f 0x1b5c04988e1094e 0xc43e0801b040e))))) (q (q (q (q (w 0x4452a80270012 0x72007c05f0032 0x2400789650016 0x3e01180e08013) (w 0x28cc25380191479 0x289a011c0250012 0x28fc51e87c10066 0x34011838f00b2)) (q (w 0x2a22004c0250012 0x2952006c95b00b6 0x57418340238022 0x9e01e896a804b) (w 0x644b580530011 0x10a004c009008e 0x17c00e402999d6 0xa6008801d8052))) (q (q (w 0xcc00e87c700a1 0xa44b0401d803a 0xec3d4401d803a 0x258a014c2270e5e) (w 0x2400c8abb0022 0x167c35180048013 0x2da404c80ca800b 0xc62cf804103d2)) (q (w 0x312007c00f106d 0x10fc06840338b3e 0x21bc0158241005a 0x5cc1f387390096) (w 0x1541c487a515fa 0xcc0338b690dba 0x26401880051586 0xe44a182e30b3e)))) (q (q (q (w 0x94007402b8022 0x85c437887115aa 0xaac13183e70422 0x19c5b480210712) (w 0xb8c0158a890066 0x2b1c4a1898d038a 0x7400880390062 0x3e0d183c10ec6)) (q (w 0x2b0a012c59f0175 0x1a54344800d000a 0x14c4d68a3d001e 0x6c01a8011004a) (w 0x1f040ff8009003a 0x1241288014800b 0x19ea007c57f053a 0x1c4437587bb0b9a))) (q (q (w 0x1e940fc878505da 0x378c28786dd0c7a 0x31412880210bea 0x254c00b857f053a) (w 0x25943af859d008e 0x3e00e800f0016 0x249413682e30155 0x15fc308807503c2)) (q (w 0x259411d8ddb0d06 0x5c02389530016 0x3c18d400b8b3a 0x11c4a983c10016) (w 0x64040800512d6 0x16004801d07be 0x64013805f0045 0x17c16b4005800a)))))) (q (q (q (w 0x2e00c800512d6 0xa46d2400f802e 0x2c11387330636 0xc18d4015803a) (w 0x54006801112a6 0x2c3bc80050aae 0xacc0174003803a 0xe001800b000a)) (q (w 0x11a4008803f12a9 0x5c40098954802b 0x188c00a800d0022 0x743bc80050012) (w 0x3c00582470476 0x2c9c02785868023 0x72c46f85f1042e 0x3403480db091a))) (q (w 0x4400f8207002a 0x91c00086890476 0x1de400280090006 0x11c003800f0016) (w 0x16 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h63 h64 h92 h110 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4027,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),(R u63 Z2394 63)⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨(R u85 Z1066 85),Z4106,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1865,Z2646⟩,⟨⟨Z495,Z3841,Z495,Z495⟩,(R u57 Z1239 57),Z2042,(R u120 Z2889 120)⟩,⟨⟨Z683,Z3949,Z683,Z683⟩,(R u85 Z1482 85),Z2225,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3500,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z908,Z4045,Z908,Z908⟩,Z1749,(R Z2434 u127 127)⟩,⟨⟨Z308,Z3670,Z308,Z308⟩,⟨(R u85 Z1108 85),Z4126,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1892 101),(R u120 Z2678 120)⟩,⟨⟨Z530,Z3885,Z530,Z530⟩,(R Z1312 u28 28),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R Z723 u110 110),Z3969,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1529,Z2257,Z3183⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z956,Z4065,Z956,Z956⟩,Z1770,(R u57 Z2490 57)⟩,⟨⟨Z401,Z3746,Z401,Z401⟩,⟨(R u85 Z1156 85),Z4149,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1915 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z592,Z3913,Z592,Z592⟩,Z1393,Z2138,(R u121 Z2944 121)⟩,⟨⟨Z780,Z3990,Z780,Z780⟩,(R u63 Z1560 63),Z2273,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨Z139,Z3589,Z139,Z139⟩,⟨(R Z1014 u28 28),Z4083,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1811,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z450 65),Z3787,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,(R u101 Z1985 101),(R u120 Z2795 120)⟩,⟨⟨(R Z640 u5 5),(R Z3931 u12 12),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 Z1437 92),Z2193,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z812,Z4007,Z812,Z812⟩,Z1608,Z2336,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4032,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),(R u63 Z2401 63)⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R u21 Z1077 21),Z4111,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1869,Z2651⟩,⟨⟨Z500,Z3861,Z500,Z500⟩,(R u57 Z1251 57),(R u120 Z2047 120),(R u120 Z2901 120)⟩,⟨⟨Z694,Z3953,Z694,Z694⟩,Z1500,Z2231,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z4051,Z927,Z927⟩,Z1753,(R u64 Z2454 64)⟩,⟨⟨Z332,Z3710,Z332,Z332⟩,⟨(R u85 Z1112 85),Z4133,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1898 101),Z2682⟩,⟨⟨Z539,Z3897,Z539,Z539⟩,(R u92 Z1325 92),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨Z751,Z3973,Z751,Z751⟩,Z1539,Z2261,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z4069,Z969,Z969⟩,Z1782,Z2541⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R u85 Z1167 85),Z4157,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u92 Z601 92),(R Z3919 u12 12),(R u92 Z601 92),(R u92 Z601 92)⟩,(R u92 Z1425 92),Z2142,(R u57 Z2950 57)⟩,⟨⟨Z787,Z3994,Z787,Z787⟩,(R u63 Z1571 63),(R u37 Z2287 37),(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z153,Z3602,Z153,Z153⟩,⟨(R u92 Z1026 92),Z4087,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1818,Z2607⟩,⟨⟨Z466,Z3810,Z466,Z466⟩,Z1216,(R u101 Z1996 101),Z2804⟩,⟨⟨Z648,(R Z3935 u12 12),Z648,Z648⟩,(R u92 Z1441 92),Z2201,(R u57 Z3015 57)⟩,⟨⟨Z816,Z4013,Z816,Z816⟩,(R u92 Z1633 92),Z2342,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4037,Z896,Z896⟩,Z1724,Z2415⟩,⟨⟨Z288,Z3656,Z288,Z288⟩,⟨(R u21 Z1083 21),Z4116,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1876 37),Z2661⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,(R u121 Z1274 121),Z2052,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z700,Z3961,Z700,Z700⟩,Z1512,Z2240,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4055,Z932,Z932⟩,Z1757,Z2470⟩,⟨⟨Z344,Z3716,Z344,Z344⟩,⟨(R u21 Z1133 21),Z4138,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1906 37),Z2687⟩,⟨⟨Z547,Z3901,Z547,Z547⟩,Z1355,(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z766,Z3981,Z766,Z766⟩,Z1544,Z2265,(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z981,Z4073,Z981,Z981⟩,Z1796,Z2563⟩,⟨⟨(R u1 Z420 1),Z3774,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1171 85),Z1958,Z2753⟩,⟨⟨(R u92 Z607 92),(R Z3923 u12 12),(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 Z1429 92),(R Z2167 u122 122),(R u57 Z2955 57)⟩,⟨⟨(R Z802 u12 12),Z3998,(R Z802 u12 12),(R Z802 u12 12)⟩,Z1582,(R u101 Z2316 101),Z3318⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3615,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1038,Z4092,Z1038,Z1038⟩,Z1843,Z2619⟩,⟨⟨Z478,Z3820,Z478,Z478⟩,Z1222,(R u101 Z2000 101),(R Z2829 u56 56)⟩,⟨⟨(R Z666 u69 69),Z3941,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1447,Z2217,(R u121 Z3039 121)⟩,⟨⟨Z820,Z4019,Z820,Z820⟩,(R u92 Z1643 92),Z2348,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z4041,Z901,Z901⟩,Z1729,(R Z2429 u127 127)⟩,⟨⟨(R Z297 u69 69),Z3663,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1103 85),Z4121,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u120 Z2674 120)⟩,⟨⟨Z524,Z3880,Z524,Z524⟩,Z1305,(R u120 Z2057 120),(R u57 Z2917 57)⟩,⟨⟨(R Z719 u110 110),Z3965,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1518,Z2253,Z3158⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z944,Z4059,Z944,Z944⟩,Z1761,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z375,Z3722,Z375,Z375⟩,⟨(R u21 Z1143 21),Z4143,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1911 37),(R u120 Z2691 120)⟩,⟨⟨Z556,Z3905,Z556,Z556⟩,(R Z1364 u28 28),Z2130,(R u121 Z2940 121)⟩,⟨⟨Z775,Z3985,Z775,Z775⟩,Z1553,Z2269,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z4079,Z992,Z992⟩,Z1800,Z2586⟩,⟨⟨(R u65 Z440 65),Z3782,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1188,(R u37 Z1969 37),(R u120 Z2791 120)⟩,⟨⟨Z618,(R Z3927 u12 12),Z618,Z618⟩,(R u92 Z1433 92),Z2179,(R u57 Z3001 57)⟩,⟨⟨Z808,Z4002,Z808,Z808⟩,Z1591,(R Z2325 u110 110),Z3323⟩⟩,⟨⟨⟨Z177,Z3620,Z177,Z177⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4100,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1850,Z2642⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,(R u120 Z1227 120),Z2022,Z2851⟩,⟨⟨Z671,Z3945,Z671,Z671⟩,(R u21 Z1467 21),Z2221,Z3052⟩,⟨⟨Z824,Z4023,Z824,Z824⟩,(R Z1656 u128 128),Z2387,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4028,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),Z2395⟩,⟨⟨Z186,Z3641,Z186,Z186⟩,⟨(R u85 Z1069 85),Z4107,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1866,Z2647⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,(R u57 Z1242 57),(R u120 Z2043 120),(R u120 Z2895 120)⟩,⟨⟨Z687,Z3950,Z687,Z687⟩,(R u85 Z1487 85),Z2226,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨Z922,Z4047,Z922,Z922⟩,Z1750,Z2435⟩,⟨⟨Z309,Z3696,Z309,Z309⟩,⟨(R u85 Z1109 85),Z4128,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1894 101),(R u120 Z2679 120)⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,Z1313,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z724,Z3970,Z724,Z724⟩,Z1530,Z2258,Z3193⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4066,Z959,Z959⟩,Z1771,Z2511⟩,⟨⟨Z402,Z3749,Z402,Z402⟩,⟨(R u85 Z1158 85),Z4151,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1932 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u92 Z594 92),Z3915,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1421 92),Z2139,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z781,Z3991,Z781,Z781⟩,(R u63 Z1562 63),Z2276,(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨(R Z1015 u28 28),Z4084,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1813,(R Z2593 u122 122)⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,Z1199,(R u101 Z1986 101),Z2796⟩,⟨⟨(R Z644 u5 5),(R Z3932 u12 12),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1438 92),Z2194,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z813,Z4008,Z813,Z813⟩,(R u64 Z1610 64),Z2339,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4034,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1704 65) 101),Z2409⟩,⟨⟨Z261,Z3651,Z261,Z261⟩,⟨(R u21 Z1078 21),Z4112,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1870,Z2655⟩,⟨⟨Z501,Z3862,Z501,Z501⟩,Z1256,Z2048,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z695,Z3954,Z695,Z695⟩,Z1501,Z2234,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3509,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,Z4052,Z929,Z929⟩,Z1754,Z2457⟩,⟨⟨Z334,Z3712,Z334,Z334⟩,⟨Z1129,Z4134,Z1129,Z1129⟩,(R u101 Z1901 101),(R u120 Z2684 120)⟩,⟨⟨Z542,Z3898,Z542,Z542⟩,(R u92 Z1326 92),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,Z1540,Z2262,(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z971,Z4070,Z971,Z971⟩,Z1785,Z2551⟩,⟨⟨(R u1 Z408 1),Z3765,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1168 85),Z4158,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z602,(R Z3920 u12 12),Z602,Z602⟩,(R u92 Z1426 92),Z2143,(R u57 Z2952 57)⟩,⟨⟨Z791,Z3995,Z791,Z791⟩,(R u63 Z1572 63),(R u37 Z2296 37),(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z157,Z3604,Z157,Z157⟩,⟨(R u92 Z1029 92),Z4088,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1822,Z2615⟩,⟨⟨Z469,Z3811,Z469,Z469⟩,(R u120 Z1217 120),(R u101 Z1997 101),Z2806⟩,⟨⟨Z660,(R Z3937 u12 12),Z660,Z660⟩,(R u92 Z1442 92),Z2205,(R u121 Z3027 121)⟩,⟨⟨Z817,Z4014,Z817,Z817⟩,Z1635,Z2345,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4038,Z897,Z897⟩,Z1726,Z2417⟩,⟨⟨Z291,Z3658,Z291,Z291⟩,⟨(R u21 Z1084 21),Z4117,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u37 Z1879 37),Z2662⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,Z1282,(R u120 Z2053 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z703,Z3962,Z703,Z703⟩,Z1513,Z2250,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z61,Z3517,Z61,Z61⟩,⟨Z936,Z4056,Z936,Z936⟩,Z1758,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z345,Z3718,Z345,Z345⟩,⟨(R u21 Z1140 21),Z4139,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1907 37),Z2688⟩,⟨⟨Z548,Z3902,Z548,Z548⟩,Z1358,(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z771,Z3982,Z771,Z771⟩,Z1545,Z2266,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,Z4074,Z983,Z983⟩,Z1797,Z2565⟩,⟨⟨Z429,Z3775,Z429,Z429⟩,Z1180,(R u37 Z1959 37),Z2770⟩,⟨⟨(R u92 Z608 92),(R Z3924 u12 12),(R u92 Z608 92),(R u92 Z608 92)⟩,(R u92 Z1430 92),(R (R Z2168 u110 110) u122 122),(R u57 Z2956 57)⟩,⟨⟨Z804,Z3999,Z804,Z804⟩,Z1584,(R u101 Z2317 101),Z3319⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3616,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u21 Z1044 21),Z4097,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1844,Z2630⟩,⟨⟨Z479,Z3821,Z479,Z479⟩,(R u120 Z1223 120),Z2009,(R u120 Z2838 120)⟩,⟨⟨(R Z668 u69 69),Z3942,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1449 21),Z2218,(R u121 Z3040 121)⟩,⟨⟨Z821,Z4020,Z821,Z821⟩,(R u92 Z1644 92),Z2353,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z4042,Z903,Z903⟩,Z1732,(R Z2431 u127 127)⟩,⟨⟨(R Z298 u69 69),Z3665,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1104 85),Z4122,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1889 101),Z2675⟩,⟨⟨Z525,Z3881,Z525,Z525⟩,(R Z1309 u28 28),Z2059,(R u57 Z2918 57)⟩,⟨⟨(R Z720 u110 110),Z3966,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1519,Z2254,(R u64 Z3162 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z945,Z4060,Z945,Z945⟩,Z1762,(R Z2486 u128 128)⟩,⟨⟨Z376,Z3724,Z376,Z376⟩,⟨(R u21 Z1144 21),Z4145,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1912 37),(R u120 Z2692 120)⟩,⟨⟨Z557,Z3906,Z557,Z557⟩,(R Z1365 u28 28),Z2132,(R u121 Z2941 121)⟩,⟨⟨Z776,Z3986,Z776,Z776⟩,(R u63 Z1557 63),Z2270,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,Z4080,Z995,Z995⟩,Z1801,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z441 65),Z3783,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1190,(R u37 Z1970 37),(R u120 Z2792 120)⟩,⟨⟨Z619,(R Z3928 u12 12),Z619,Z619⟩,(R u92 Z1434 92),Z2188,(R u57 Z3002 57)⟩,⟨⟨Z809,Z4003,Z809,Z809⟩,Z1596,Z2330,Z3325⟩⟩,⟨⟨⟨Z181,Z3632,Z181,Z181⟩,⟨(R u85 Z1060 85),Z4103,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1854,Z2643⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,(R u120 Z1228 120),Z2024,(R Z2858 u127 127)⟩,⟨⟨Z677,Z3946,Z677,Z677⟩,Z1470,Z2222,(R Z3076 u28 28)⟩,⟨⟨Z830,Z4024,Z830,Z830⟩,Z1659,(R u63 Z2388 63),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4029,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),(R u63 Z2399 63)⟩,⟨⟨Z187,Z3644,Z187,Z187⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4108,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1867,Z2649⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,(R u57 Z1245 57),(R u120 Z2045 120),(R u120 Z2897 120)⟩,⟨⟨Z691,Z3951,Z691,Z691⟩,(R u85 Z1490 85),Z2228,Z3105⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z4048,Z924,Z924⟩,Z1751,(R u64 Z2441 64)⟩,⟨⟨(R Z326 u5 5),Z3707,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u85 Z1110 85),Z4130,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1895 101),(R u120 Z2680 120)⟩,⟨⟨Z532,(R Z3895 u12 12),Z532,Z532⟩,(R Z1314 u28 28),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z747,Z3971,Z747,Z747⟩,Z1533,Z2259,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z87,Z3545,Z87,Z87⟩,⟨Z962,Z4067,Z962,Z962⟩,Z1773,(R u121 Z2516 121)⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,⟨(R u85 Z1159 85),Z4152,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1934 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z596,Z3916,Z596,Z596⟩,(R u92 Z1423 92),Z2140,(R u57 Z2948 57)⟩,⟨⟨Z785,Z3992,Z785,Z785⟩,(R u63 Z1563 63),(R u37 Z2278 37),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨Z147,Z3598,Z147,Z147⟩,⟨(R u92 Z1020 92),Z4085,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1814,Z2594⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,(R Z1206 u56 56),(R u101 Z1987 101),Z2797⟩,⟨⟨Z645,(R Z3933 u12 12),Z645,Z645⟩,(R u92 Z1439 92),Z2195,(R u57 Z3013 57)⟩,⟨⟨Z814,Z4011,Z814,Z814⟩,(R u64 Z1621 64),Z2340,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3465,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,Z4035,Z883,Z883⟩,Z1712,Z2412⟩,⟨⟨Z262,Z3652,Z262,Z262⟩,⟨(R u21 Z1080 21),Z4114,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1873 37),Z2656⟩,⟨⟨Z503,Z3863,Z503,Z503⟩,(R u121 Z1265 121),(R u120 Z2049 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z697,Z3958,Z697,Z697⟩,Z1506,Z2235,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z4053,Z930,Z930⟩,Z1755,Z2466⟩,⟨⟨Z335,Z3713,Z335,Z335⟩,⟨(R u21 Z1130 21),Z4135,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u120 Z2685 120)⟩,⟨⟨Z543,Z3899,Z543,Z543⟩,(R Z1339 u122 122),(R u121 Z2096 121),(R u57 Z2929 57)⟩,⟨⟨Z753,Z3978,Z753,Z753⟩,Z1541,Z2263,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z4071,Z979,Z979⟩,Z1788,Z2557⟩,⟨⟨(R u1 Z414 1),Z3769,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u85 Z1169 85),Z4159,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u92 Z603 92),(R Z3921 u12 12),(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1427 92),(R (R Z2164 u110 110) u122 122),(R u57 Z2953 57)⟩,⟨⟨Z792,Z3996,Z792,Z792⟩,(R u63 Z1573 63),Z2299,(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨(R u92 Z1030 92),Z4089,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1839,Z2616⟩,⟨⟨Z476,Z3813,Z476,Z476⟩,(R u120 Z1218 120),(R u101 Z1998 101),(R u63 Z2823 63)⟩,⟨⟨Z663,(R Z3938 u12 12),Z663,Z663⟩,(R u92 Z1444 92),Z2213,(R u121 Z3028 121)⟩,⟨⟨Z818,Z4017,Z818,Z818⟩,(R u92 Z1637 92),Z2346,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4039,Z898,Z898⟩,Z1727,Z2421⟩,⟨⟨(R Z294 u69 69),Z3660,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u21 Z1085 21),Z4118,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1880 37),Z2663⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,Z1288,(R u120 Z2054 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z709,Z3963,Z709,Z709⟩,Z1514,Z2251,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z4057,Z941,Z941⟩,Z1759,(R Z2483 u110 110)⟩,⟨⟨(R Z349 u69 69),Z3719,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1141 21),Z4141,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1908 37),Z2689⟩,⟨⟨Z554,Z3903,Z554,Z554⟩,(R Z1362 u28 28),Z2112,(R u121 Z2938 121)⟩,⟨⟨Z772,Z3983,Z772,Z772⟩,Z1546,Z2267,(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,Z4076,Z985,Z985⟩,Z1798,Z2566⟩,⟨⟨(R u65 Z434 65),Z3776,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,(R u37 Z1960 37),(R Z2777 u56 56)⟩,⟨⟨(R u92 Z611 92),(R Z3925 u12 12),(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1431 92),(R (R Z2169 u110 110) u122 122),Z2999⟩,⟨⟨Z806,Z4000,Z806,Z806⟩,Z1585,(R u101 Z2320 101),Z3321⟩⟩,⟨⟨⟨Z174,Z3617,Z174,Z174⟩,⟨(R u21 Z1050 21),Z4098,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1845,Z2639⟩,⟨⟨(R Z480 u12 12),Z3823,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u120 Z1224 120),Z2011,(R u120 Z2839 120)⟩,⟨⟨(R Z669 u69 69),Z3943,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1456 21),Z2219,(R u121 Z3041 121)⟩,⟨⟨Z822,Z4021,Z822,Z822⟩,Z1646,Z2382,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z4043,Z904,Z904⟩,Z1734,(R Z2432 u127 127)⟩,⟨⟨Z300,Z3666,Z300,Z300⟩,⟨(R u85 Z1106 85),Z4124,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1890 101),Z2676⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,(R Z1310 u28 28),Z2064,(R u57 Z2921 57)⟩,⟨⟨(R Z721 u110 110),Z3967,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1523,Z2255,Z3166⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z946,Z4062,Z946,Z946⟩,Z1763,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨Z377,Z3733,Z377,Z377⟩,⟨(R u21 Z1145 21),Z4146,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1913 37),Z2693⟩,⟨⟨Z558,Z3910,Z558,Z558⟩,(R Z1366 u28 28),Z2133,(R u121 Z2942 121)⟩,⟨⟨Z777,Z3987,Z777,Z777⟩,Z1558,Z2271,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u28 28),Z4081,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1808,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z443 65),Z3784,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,(R u37 Z1971 37),(R u120 Z2793 120)⟩,⟨⟨Z621,(R Z3929 u12 12),Z621,Z621⟩,(R u92 Z1435 92),Z2191,(R u57 Z3003 57)⟩,⟨⟨Z810,Z4004,Z810,Z810⟩,(R Z1603 u127 127),Z2333,Z3327⟩⟩,⟨⟨⟨Z182,Z3635,Z182,Z182⟩,⟨(R u85 Z1062 85),Z4104,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1855,Z2644⟩,⟨⟨Z489,Z3835,Z489,Z489⟩,Z1229,Z2029,(R u120 Z2886 120)⟩,⟨⟨Z678,Z3947,Z678,Z678⟩,(R u85 Z1475 85),Z2223,(R u92 Z3087 92)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4025,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2389,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4031,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2400⟩,⟨⟨Z190,Z3645,Z190,Z190⟩,⟨Z1076,Z4109,Z1076,Z1076⟩,Z1868,Z2650⟩,⟨⟨Z498,Z3859,Z498,Z498⟩,(R u57 Z1248 57),Z2046,(R u120 Z2898 120)⟩,⟨⟨Z692,Z3952,Z692,Z692⟩,(R u85 Z1493 85),Z2229,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z925,Z4050,Z925,Z925⟩,Z1752,(R u64 Z2443 64)⟩,⟨⟨Z331,Z3708,Z331,Z331⟩,⟨(R u85 Z1111 85),Z4131,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1896 101),Z2681⟩,⟨⟨(R Z533 u12 12),Z3896,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u92 Z1317 92),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z749,Z3972,Z749,Z749⟩,Z1536,Z2260,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z967,Z4068,Z967,Z967⟩,Z1774,Z2537⟩,⟨⟨Z405,Z3762,Z405,Z405⟩,⟨(R u85 Z1166 85),Z4156,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1935 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u92 Z597 92),(R Z3918 u12 12),(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1424 92),Z2141,(R u57 Z2949 57)⟩,⟨⟨Z786,Z3993,Z786,Z786⟩,(R u63 Z1566 63),(R u37 Z2284 37),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨Z151,Z3601,Z151,Z151⟩,⟨(R u92 Z1024 92),Z4086,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1817,Z2606⟩,⟨⟨Z465,Z3792,Z465,Z465⟩,(R u120 Z1215 120),(R u101 Z1995 101),Z2799⟩,⟨⟨Z647,(R Z3934 u12 12),Z647,Z647⟩,(R u92 Z1440 92),Z2196,(R u57 Z3014 57)⟩,⟨⟨Z815,Z4012,Z815,Z815⟩,(R Z1627 u28 28),Z2341,Z3338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,Z4036,Z894,Z894⟩,Z1723,Z2413⟩,⟨⟨Z284,Z3653,Z284,Z284⟩,⟨(R u21 Z1081 21),Z4115,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1874 37),Z2657⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,(R u121 Z1271 121),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨⟨Z698,Z3959,Z698,Z698⟩,Z1511,Z2237,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,Z4054,Z931,Z931⟩,Z1756,Z2468⟩,⟨⟨Z343,Z3715,Z343,Z343⟩,⟨(R u21 Z1131 21),Z4136,(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1905,(R u120 Z2686 120)⟩,⟨⟨Z545,Z3900,Z545,Z545⟩,Z1341,(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨Z754,Z3979,Z754,Z754⟩,Z1542,Z2264,(R u64 (R u63 Z3214 63) 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,Z4072,Z980,Z980⟩,Z1791,Z2562⟩,⟨⟨(R u1 Z417 1),Z3773,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1170 85),Z4165,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R Z1957 u110 110),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u92 Z605 92),(R Z3922 u12 12),(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1428 92),(R (R Z2166 u110 110) u122 122),(R u57 Z2954 57)⟩,⟨⟨(R Z800 u12 12),Z3997,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1580,(R u101 Z2313 101),Z3317⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3614,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u92 Z1032 92),Z4090,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1842,Z2618⟩,⟨⟨Z477,Z3817,Z477,Z477⟩,(R u120 Z1221 120),(R u101 Z1999 101),(R u63 Z2824 63)⟩,⟨⟨(R Z665 u69 69),Z3940,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1446 92),Z2215,(R u121 Z3029 121)⟩,⟨⟨Z819,Z4018,Z819,Z819⟩,(R u92 Z1638 92),Z2347,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4040,Z899,Z899⟩,Z1728,Z2426⟩,⟨⟨(R Z296 u69 69),Z3661,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1102,Z4119,Z1102,Z1102⟩,(R u37 Z1885 37),Z2667⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,Z1296,Z2055,(R u57 Z2916 57)⟩,⟨⟨Z718,Z3964,Z718,Z718⟩,Z1517,Z2252,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,Z4058,Z943,Z943⟩,Z1760,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨(R Z352 u69 69),Z3721,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1142 21),Z4142,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1910 37),(R u120 Z2690 120)⟩,⟨⟨Z555,Z3904,Z555,Z555⟩,(R Z1363 u28 28),Z2117,(R u121 Z2939 121)⟩,⟨⟨Z773,Z3984,Z773,Z773⟩,Z1547,Z2268,(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z4077,Z989,Z989⟩,Z1799,Z2567⟩,⟨⟨(R u65 Z437 65),Z3780,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1187,(R u37 Z1961 37),(R u120 Z2790 120)⟩,⟨⟨Z613,(R Z3926 u12 12),Z613,Z613⟩,(R u92 Z1432 92),Z2170,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z807,Z4001,Z807,Z807⟩,Z1587,(R u101 Z2322 101),Z3322⟩⟩,⟨⟨⟨Z176,Z3619,Z176,Z176⟩,⟨(R u21 Z1057 21),Z4099,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1847,Z2641⟩,⟨⟨(R Z481 u12 12),Z3825,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u120 Z1226 120),Z2016,(R u120 Z2842 120)⟩,⟨⟨(R Z670 u69 69),Z3944,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1458 21),Z2220,(R Z3050 u127 127)⟩,⟨⟨Z823,Z4022,Z823,Z823⟩,(R u92 Z1649 92),Z2383,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z4044,Z906,Z906⟩,Z1735,(R Z2433 u127 127)⟩,⟨⟨Z305,Z3668,Z305,Z305⟩,⟨(R u85 Z1107 85),Z4125,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1891 101),Z2677⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,(R Z1311 u28 28),(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨(R Z722 u110 110),Z3968,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1524,Z2256,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z4063,Z954,Z954⟩,Z1765,Z2488⟩,⟨⟨Z396,Z3742,Z396,Z396⟩,⟨Z1154,Z4148,Z1154,Z1154⟩,(R u37 Z1914 37),Z2697⟩,⟨⟨Z559,Z3911,Z559,Z559⟩,Z1367,Z2135,(R u121 Z2943 121)⟩,⟨⟨Z779,Z3988,Z779,Z779⟩,Z1559,Z2272,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1013 u28 28),Z4082,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1809,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z449 65),Z3786,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1194,(R u37 Z1974 37),(R u120 Z2794 120)⟩,⟨⟨Z622,(R Z3930 u12 12),Z622,Z622⟩,(R u92 Z1436 92),Z2192,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z811,Z4006,Z811,Z811⟩,Z1606,Z2335,Z3328⟩⟩,⟨⟨⟨Z183,Z3637,Z183,Z183⟩,⟨(R u85 Z1065 85),Z4105,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1857,Z2645⟩,⟨⟨Z492,Z3840,Z492,Z492⟩,Z1235,(R Z2035 u56 56),(R u120 Z2888 120)⟩,⟨⟨Z681,Z3948,Z681,Z681⟩,(R u85 Z1481 85),Z2224,(R u92 Z3088 92)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4026,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),(R u63 Z2392 63),Z3445⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
