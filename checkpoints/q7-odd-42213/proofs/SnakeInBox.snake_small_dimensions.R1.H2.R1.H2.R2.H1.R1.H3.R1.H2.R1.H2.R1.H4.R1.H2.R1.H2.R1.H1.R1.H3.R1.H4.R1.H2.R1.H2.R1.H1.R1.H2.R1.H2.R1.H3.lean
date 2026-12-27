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
private def s2665302 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472877) (lf 3227907) (lf 9518817198302440767492)) (node (lf 5704425491) (lf 1695949) (lf 109961632350236) (lf 5704425491)) (node (lf 6509830161) (lf 999917878962176150) (lf 15033983072) (lf 6509830161)) (node (lf 11879702697) (lf 57731139051561) (lf 11879702697) (lf 11879702697))) (node (node (lf 13221666949) (lf 106115691421857) (lf 3490077) (lf 13221666949)) (node (lf 118208171532423) (lf 14966972615) (lf 14227767331) (lf 118208171532423)) (node (lf 1859747) (lf 136903762026697) (lf 15302574180) (lf 1859747)) (node (lf 1387141674136010772) (lf 1941739) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 40134926016521) (lf 125907840344261) (lf 3342663) (lf 40134926016521)) (node (lf 120409073901723) (lf 14027432137) (lf 123156577386536) (lf 120409073901723)) (node (lf 127005875364007) (lf 6375989279) (lf 16913358972) (lf 127005875364007)) (node (lf 16711606453) (lf 16040911023) (lf 16711606453) (lf 16711606453))) (node (node (lf 927837190414786694) (lf 118210990497927) (lf 3482023) (lf 927837190414786694)) (node (lf 86441664369572614550798350) (lf 1744981) (lf 15033876576) (lf 86441664369572614550798350)) (node (lf 1053944579064430754) (lf 8634112179769926238370) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 16845856923) (lf 137454121795762) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 1597573) (lf 139100905906333) (lf 3350935) (lf 1597573)) (node (lf 5704687637) (lf 1053962173398220994) (lf 16644276252) (lf 5704687637)) (node (lf 123705863954577) (lf 1777753) (lf 16913031292) (lf 123705863954577)) (node (lf 11879686313) (lf 128108608659625) (lf 11879686313) (lf 11879686313))) (node (node (lf 9597689991) (lf 12953460897) (lf 3408169) (lf 9597689991)) (node (lf 1261025489326342152) (lf 14966972559) (lf 15033172003) (lf 1261025489326342152)) (node (lf 55528894308389) (lf 16846151899) (lf 16913186940) (lf 55528894308389)) (node (lf 1387141674136010772) (lf 1941613) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1155085) (lf 125907571875973) (lf 3244363) (lf 1155085)) (node (lf 981886983952621714) (lf 14027432081) (lf 109963242962996) (lf 981886983952621714)) (node (lf 1384489) (lf 122610245099679) (lf 1384489) (lf 1384489)) (node (lf 16711688373) (lf 16040960209) (lf 16711688373) (lf 16711688373))) (node (node (lf 82209907429036952849072136) (lf 7896134315035445444742) (lf 3219847) (lf 82209907429036952849072136)) (node (lf 8191210140627843104918) (lf 1531272257522401300) (lf 16912924796) (lf 8191210140627843104918)) (node (lf 15906218149) (lf 1062977070778040516) (lf 15906218149) (lf 15906218149)) (node (lf 68723570860085) (lf 16980598971) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 1335443) (lf 106115691405495) (lf 3178765) (lf 1335443)) (node (lf 117108525670533) (lf 15906480325) (lf 11274616867) (lf 117108525670533)) (node (lf 123708011454621) (lf 123709622509781) (lf 16644636744) (lf 123708011454621)) (node (lf 11879653521) (lf 136904835915977) (lf 11879653521) (lf 11879653521))) (node (node (lf 13355835527) (lf 1630403) (lf 3244331) (lf 13355835527)) (node (lf 1261056276323008520) (lf 53331750363153) (lf 1925283) (lf 1261056276323008520)) (node (lf 6641602578041397330052) (lf 68725718605909) (lf 138553498501216) (lf 6641602578041397330052)) (node (lf 12148056213) (lf 15906676941) (lf 12148056213) (lf 12148056213))) (node (node (lf 112709673787525) (lf 7822338331541218279556) (lf 3539285) (lf 112709673787525)) (node (lf 85837127663781805736230924) (lf 15101206673) (lf 125356405981236) (lf 85837127663781805736230924)) (node (lf 11879653543) (lf 106389051217826615441096736) (lf 11879653543) (lf 11879653543)) (node (lf 136352328237236) (lf 130857454665904) (lf 136352328237236) (lf 136352328237236))) (node (node (lf 10134659219) (lf 99135754527527676485861384) (lf 3383707) (lf 10134659219)) (node (lf 18144022470673) (lf 117112082825364) (lf 123158187999296) (lf 18144022470673)) (node (lf 11879702695) (lf 128108608413863) (lf 11879702695) (lf 11879702695)) (node (lf 68723570810925) (lf 16980590828) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 13221568645) (lf 864796144299262110) (lf 3473689) (lf 13221568645)) (node (lf 2080563219) (lf 5436465223) (lf 1491107) (lf 2080563219)) (node (lf 319523) (lf 136904298930391) (lf 15436775508) (lf 319523)) (node (lf 12148170899) (lf 16712016073) (lf 12148170899) (lf 12148170899))) (node (node (lf 4899020807) (lf 55530505183301) (lf 3506485) (lf 4899020807)) (node (lf 50029859676187) (lf 15101206735) (lf 98967321215016) (lf 50029859676187)) (node (lf 100617059377319) (lf 68725718556749) (lf 2031846) (lf 100617059377319)) (node (lf 12282290327) (lf 15906480301) (lf 12282290327) (lf 12282290327))) (node (node (lf 17043571204103) (lf 118211393167559) (lf 3457381) (lf 17043571204103)) (node (lf 846763051944411276) (lf 14698602707) (lf 12886392896) (lf 846763051944411276)) (node (lf 1532077) (lf 123709957996704) (lf 1532077) (lf 1532077)) (node (lf 12685107355) (lf 2056371) (lf 12685107355) (lf 12685107355))) (node (node (lf 12013756563) (lf 7969930299079227113608) (lf 15436218384) (lf 12013756563)) (node (lf 2214830097) (lf 122610110881943) (lf 16644571200) (lf 2214830097)) (node (lf 16040452239) (lf 1071984270166999206) (lf 16040452239) (lf 16040452239)) (node (lf 139100906021045) (lf 1024097) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 139101174472861) (lf 3252619) (lf 1106053)) (node (lf 3557007381) (lf 1794253) (lf 116558702215196) (lf 3557007381)) (node (lf 6510092321) (lf 972895731106496662) (lf 1884355) (lf 6510092321)) (node (lf 106114751783057) (lf 15638257893) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13221798021) (lf 12953559217) (lf 3359007) (lf 13221798021)) (node (lf 118209782210711) (lf 16040714439) (lf 14228414548) (lf 118209782210711)) (node (lf 1351717) (lf 136904298930377) (lf 1884374) (lf 1351717)) (node (lf 169328817643556) (lf 1958123) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 4899282953) (lf 112713432342661) (lf 3539273) (lf 4899282953)) (node (lf 120409073868947) (lf 114912724066449) (lf 15436415016) (lf 120409073868947)) (node (lf 127005875298439) (lf 123710025195735) (lf 16913465468) (lf 127005875298439)) (node (lf 12953510057) (lf 16040714415) (lf 12953510057) (lf 12953510057))) (node (node (lf 927837191354310790) (lf 127007083520135) (lf 3252619) (lf 927837191354310790)) (node (lf 86441664369572614550765582) (lf 1531274456747122756) (lf 15302312036) (lf 86441664369572614550765582)) (node (lf 12685025453) (lf 1876069) (lf 12685025453) (lf 12685025453)) (node (lf 9224227824150620029082) (lf 16712016089) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1204359) (lf 7084401006900703232156) (lf 3457285) (lf 1204359)) (node (lf 46732801187861) (lf 14027432133) (lf 116558836432926) (lf 46732801187861)) (node (lf 123708011454623) (lf 6510288981) (lf 14362935368) (lf 123708011454623)) (node (lf 106114751766673) (lf 16712016103) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10134560903) (lf 869299194305052832) (lf 3424553) (lf 10134560903)) (node (lf 1261056276323024916) (lf 16040714383) (lf 15033720928) (lf 1261056276323024916)) (node (lf 125905692598437) (lf 14698569883) (lf 125359358771296) (lf 125905692598437)) (node (lf 12685058227) (lf 68726792429645) (lf 12685058227) (lf 12685058227))) (node (node (lf 15944059559941) (lf 125908377247941) (lf 3293515) (lf 15944059559941)) (node (lf 1286173) (lf 15101206729) (lf 116560312827956) (lf 1286173)) (node (lf 10920940888539839889416) (lf 122609976598687) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16711590057) (lf 15906709713) (lf 16711590057) (lf 16711590057))) (node (node (lf 7674638247921714299016) (lf 8486430125394151096454) (lf 3391869) (lf 7674638247921714299016)) (node (lf 8191210140627843072142) (lf 118761551708356) (lf 109964048269376) (lf 8191210140627843072142)) (node (lf 15906349229) (lf 1062977070778040484) (lf 15906349229) (lf 15906349229)) (node (lf 35738221977645) (lf 16846119099) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1597587) (lf 106115691372719) (lf 3457297) (lf 1597587)) (node (lf 117110136283269) (lf 13758931085) (lf 12080021539) (lf 117110136283269)) (node (lf 123708011454609) (lf 119311441764553) (lf 14363033684) (lf 123708011454609)) (node (lf 12953460881) (lf 16712016101) (lf 12953460881) (lf 12953460881))) (node (node (lf 13355901063) (lf 1728707) (lf 3309867) (lf 13355901063)) (node (lf 1269787) (lf 12396644407632502292496) (lf 2031651) (lf 1269787)) (node (lf 8412490009117514285188) (lf 51133398294557) (lf 15436906596) (lf 8412490009117514285188)) (node (lf 846776247694688404) (lf 15906676909) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 95118293082253) (lf 8412634141899923931268) (lf 3318163) (lf 95118293082253)) (node (lf 103914654638235) (lf 14430150867) (lf 15436513332) (lf 103914654638235)) (node (lf 15637749927) (lf 123710025113761) (lf 15637749927) (lf 15637749927)) (node (lf 136351657132200) (lf 129757943038128) (lf 136351657132200) (lf 136351657132200))) (node (node (lf 12013707411) (lf 128106595147973) (lf 86871082516496) (lf 12013707411)) (node (lf 2214846481) (lf 118761551593620) (lf 125357211287616) (lf 2214846481)) (node (lf 11745419407) (lf 127008828350631) (lf 11745419407) (lf 11745419407)) (node (lf 68723570810909) (lf 139105000063164) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 11074117765) (lf 1581121) (lf 3490073) (lf 11074117765)) (node (lf 2080563207) (lf 14027448519) (lf 12885426211) (lf 2080563207)) (node (lf 1351843) (lf 136903762043081) (lf 15772319828) (lf 1351843)) (node (lf 12550856883) (lf 16712016041) (lf 12550856883) (lf 12550856883))) (node (node (lf 4899020805) (lf 55531042054213) (lf 3522869) (lf 4899020805)) (node (lf 102815008792731) (lf 123709085573265) (lf 12215189544) (lf 102815008792731)) (node (lf 127005338443943) (lf 51132995575837) (lf 16913318012) (lf 127005338443943)) (node (lf 855784546461073558) (lf 139104127590605) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 25840603766799) (lf 127007486189767) (lf 3539301) (lf 25840603766799)) (node (lf 846764701413179532) (lf 14430134419) (lf 13423263816) (lf 846764701413179532)) (node (lf 1532079) (lf 1013431976446263456) (lf 1532079) (lf 1532079)) (node (lf 16845873339) (lf 1859795) (lf 16845873339) (lf 16845873339))) (node (node (lf 14161240211) (lf 8560262142083443769480) (lf 16644177936) (lf 14161240211)) (node (lf 4362346525) (lf 122609976631495) (lf 138551351017536) (lf 4362346525)) (node (lf 26941189333009) (lf 1044962122311188646) (lf 26941189333009) (lf 26941189333009)) (node (lf 139100906021021) (lf 1024065) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1204357) (lf 139100905971885) (lf 3293443) (lf 1204357)) (node (lf 5704491029) (lf 1794255) (lf 14362574876) (lf 5704491029)) (node (lf 106113677910173) (lf 999917878962077846) (lf 2031683) (lf 106113677910173)) (node (lf 12953460911) (lf 136904835916005) (lf 12953460911) (lf 12953460911))) (node (node (lf 4764917767) (lf 12953559201) (lf 3408159) (lf 4764917767)) (node (lf 118209782145159) (lf 13893165199) (lf 1753123) (lf 118209782145159)) (node (lf 29140078370853) (lf 1117012018962530504) (lf 1753195) (lf 29140078370853)) (node (lf 169328817643540) (lf 1925347) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 110512261111943) (lf 125908377215173) (lf 3162443) (lf 110512261111943)) (node (lf 837756402579759250) (lf 15101206733) (lf 16644374568) (lf 837756402579759250)) (node (lf 6715398561535624495238) (lf 123710025162959) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16711688375) (lf 131407143362735) (lf 16711688375) (lf 16711688375))) (node (node (lf 1187857) (lf 127008023109831) (lf 3449251) (lf 1187857)) (node (lf 88521357615255) (lf 12544200349672429617172) (lf 1884342) (lf 88521357615255)) (node (lf 12684992677) (lf 1603340847951945796) (lf 12684992677) (lf 12684992677)) (node (lf 1548349) (lf 16712007896) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335431) (lf 4362592287) (lf 3514795) (lf 1335431)) (node (lf 117108525670547) (lf 15906513101) (lf 15436333086) (lf 117108525670547)) (node (lf 106113677893777) (lf 5973385289) (lf 123158724870216) (lf 106113677893777)) (node (lf 12953460909) (lf 15638257865) (lf 12953460909) (lf 12953460909))) (node (node (lf 13355786375) (lf 581699) (lf 3457321) (lf 13355786375)) (node (lf 1261056275651919880) (lf 53331750412361) (lf 15301640227) (lf 1261056275651919880)) (node (lf 125906229502117) (lf 16846119067) (lf 15436873824) (lf 125906229502117)) (node (lf 12685058213) (lf 13429720636300764741676) (lf 12685058213) (lf 12685058213))) (node (node (lf 42333143965709) (lf 125907840311429) (lf 3211601) (lf 42333143965709)) (node (lf 85835946946058649289785356) (lf 123709085524113) (lf 14362771508) (lf 85835946946058649289785356)) (node (lf 10920940892388331929608) (lf 1008928926708908190) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16711688361) (lf 130857723297968) (lf 16711688361) (lf 16711688361))) (node (node (lf 7674638256168252850316) (lf 1646665) (lf 3416479) (lf 7674638256168252850316)) (node (lf 1318945) (lf 118761551708308) (lf 116561118134336) (lf 1318945)) (node (lf 3288719399) (lf 1044961022799544484) (lf 3288719399) (lf 3288719399)) (node (lf 35738221977629) (lf 2072701) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 873787397950718084) (lf 106115691372703) (lf 3375385) (lf 873787397950718084)) (node (lf 810733704834072708) (lf 1062963875027648652) (lf 12080930868) (lf 810733704834072708)) (node (lf 864779649745649808) (lf 136903762043093) (lf 123159530176596) (lf 864779649745649808)) (node (lf 7084346957107568115856) (lf 15638241481) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 13356032135) (lf 1859779) (lf 3391797) (lf 13356032135)) (node (lf 17044376608787) (lf 123709085573321) (lf 2031779) (lf 17044376608787)) (node (lf 1368103) (lf 68725987057749) (lf 16644866148) (lf 1368103)) (node (lf 12282388647) (lf 16980484301) (lf 12282388647) (lf 12282388647))) (node (node (lf 112710479126669) (lf 8412670172895966150788) (lf 3514795) (lf 112710479126669)) (node (lf 103914654638229) (lf 14698586323) (lf 16644472884) (lf 103914654638229)) (node (lf 10994736881380318609442) (lf 123709958062288) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 136352328220840) (lf 2056419) (lf 136352328220840) (lf 136352328220840))) (node (node (lf 14161191059) (lf 128107132035271) (lf 116557896908816) (lf 14161191059)) (node (lf 4362346527) (lf 119311441748167) (lf 15436611648) (lf 4362346527)) (node (lf 16040452263) (lf 131407143297191) (lf 16040452263) (lf 16040452263)) (node (lf 106115557187741) (lf 16980590780) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13221601413) (lf 11806208975238779502624) (lf 3522841) (lf 13221601413)) (node (lf 118208171532435) (lf 14966989007) (lf 1597603) (lf 118208171532435)) (node (lf 1368227) (lf 123709622493385) (lf 16644735060) (lf 1368227)) (node (lf 6863008549520194945170) (lf 15638012073) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 2751602697) (lf 55530236715013) (lf 3408193) (lf 2751602697)) (node (lf 120407194837147) (lf 14027448465) (lf 105564391079976) (lf 120407194837147)) (node (lf 127005875314855) (lf 68725718556701) (lf 2031723) (lf 127005875314855)) (node (lf 12953510069) (lf 139104127590573) (lf 12953510069) (lf 12953510069))) (node (node (lf 96216999387271) (lf 113812943986823) (lf 3178861) (lf 96216999387271)) (node (lf 17044242358287) (lf 14698569875) (lf 14228570196) (lf 17044242358287)) (node (lf 1925295) (lf 123709555343520) (lf 1925295) (lf 1925295)) (node (lf 16845889723) (lf 1859763) (lf 16845889723) (lf 16845889723))) (node (node (lf 7748434236364146507923) (lf 8560262142083443753096) (lf 98966515908636) (lf 7748434236364146507923)) (node (lf 6509830173) (lf 122609976533143) (lf 14228676692) (lf 6509830173)) (node (lf 26941055115281) (lf 1071983720075411622) (lf 26941055115281) (lf 26941055115281)) (node (lf 139101174472885) (lf 794689) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1335429) (lf 139100905971869) (lf 3326211) (lf 1335429)) (node (lf 5704425477) (lf 1794243) (lf 125354795368476) (lf 5704425477)) (node (lf 123705863954589) (lf 999917328870719638) (lf 2031811) (lf 123705863954589)) (node (lf 11879702673) (lf 128108608659657) (lf 11879702673) (lf 11879702673))) (node (node (lf 4765048839) (lf 106115557105825) (lf 3211559) (lf 4765048839)) (node (lf 819742003734659206) (lf 16040845519) (lf 1753251) (lf 819742003734659206)) (node (lf 29139809902597) (lf 14967070931) (lf 2031830) (lf 29139809902597)) (node (lf 169328347742228) (lf 2056427) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 110510650499205) (lf 117111478853765) (lf 3195211) (lf 110510650499205)) (node (lf 981886983952629915) (lf 123709085556881) (lf 105565196386356) (lf 981886983952629915)) (node (lf 8486285992611741450374) (lf 123710025162911) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16711606441) (lf 1076488969238724782) (lf 16711606441) (lf 16711606441))) (node (node (lf 44533509398541) (lf 127008023044231) (lf 3187075) (lf 44533509398541)) (node (lf 7010483411371519295630) (lf 1531274456747122708) (lf 2031798) (lf 7010483411371519295630)) (node (lf 11611185293) (lf 1603338648727093284) (lf 11611185293) (lf 11611185293)) (node (lf 35738222026805) (lf 16980599003) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 1597575) (lf 4228243487) (lf 3547567) (lf 1597575)) (node (lf 117110136283283) (lf 14027432077) (lf 16644292638) (lf 117110136283283)) (node (lf 123705863938193) (lf 6510288969) (lf 15436677192) (lf 123705863938193)) (node (lf 11879686289) (lf 15638257833) (lf 11879686289) (lf 11879686289))) (node (node (lf 11208351879) (lf 1614019) (lf 3162411) (lf 11208351879)) (node (lf 1261056276323024904) (lf 53331750395977) (lf 1884323) (lf 1261056276323024904)) (node (lf 125906229436549) (lf 1126021967331868826) (lf 16644833376) (lf 125906229436549)) (node (lf 12685058197) (lf 16980484325) (lf 12685058197) (lf 12685058197))) (node (node (lf 9887797121270329483268) (lf 125908377182341) (lf 3391829) (lf 9887797121270329483268)) (node (lf 85837127663781805736280084) (lf 14027399313) (lf 123157382692916) (lf 85837127663781805736280084)) (node (lf 10920940892388331913224) (lf 1843297) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 105565331554472) (lf 130857723101360) (lf 105565331554472) (lf 105565331554472))) (node (node (lf 7674638256168252833928) (lf 99135754527523827993837576) (lf 3539325) (lf 7674638256168252833928)) (node (lf 2214846493) (lf 972894631594852500) (lf 14362869824) (lf 2214846493)) (node (lf 3288719375) (lf 1062975421309026468) (lf 3288719375) (lf 3288719375)) (node (lf 33538661785629) (lf 1711436585126035516) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 78582687194285503361908741) (lf 105015642808479) (lf 3408153) (lf 78582687194285503361908741)) (node (lf 1237015) (lf 1695823) (lf 1490979) (lf 1237015)) (node (lf 303139) (lf 123709622509769) (lf 125358553464916) (lf 303139)) (node (lf 12282405043) (lf 15638241449) (lf 12282405043) (lf 12282405043))) (node (node (lf 1122313) (lf 1613893) (lf 3473717) (lf 1122313)) (node (lf 32437673631771) (lf 14027448521) (lf 16912769148) (lf 32437673631771)) (node (lf 1324083581831888902) (lf 53332555767837) (lf 1925350) (lf 1324083581831888902)) (node (lf 12819292327) (lf 16980484269) (lf 12819292327) (lf 12819292327))) (node (node (lf 1171471) (lf 1468216364241534982) (lf 3539297) (lf 1171471)) (node (lf 720662262378037388) (lf 14295916691) (lf 138550545711156) (lf 720662262378037388)) (node (lf 1433773) (lf 123709958062240) (lf 1433773) (lf 1433773)) (node (lf 12819341499) (lf 2056403) (lf 12819341499) (lf 12819341499))) (node (node (lf 10403111059) (lf 8560262142083443769540) (lf 14362476560) (lf 10403111059)) (node (lf 6509830175) (lf 122610110881991) (lf 15772155968) (lf 6509830175)) (node (lf 16040583343) (lf 1071984270166999238) (lf 16040583343) (lf 16040583343)) (node (lf 139101174472891) (lf 16980476092) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 11074183301) (lf 12953575613) (lf 3391773) (lf 11074183301)) (node (lf 118209782145171) (lf 14027448463) (lf 13422362659) (lf 118209782145171)) (node (lf 1466531) (lf 136904298930389) (lf 15034138720) (lf 1466531)) (node (lf 1482805) (lf 893035) (lf 1482805) (lf 1482805))) (node (node (lf 4899086345) (lf 117111747322053) (lf 3440961) (lf 4899086345)) (node (lf 120409073885339) (lf 123709085556937) (lf 14362673192) (lf 120409073885339)) (node (lf 100617059360903) (lf 6510338079) (lf 2031851) (lf 100617059360903)) (node (lf 12282405033) (lf 16040911055) (lf 12282405033) (lf 12282405033))) (node (node (lf 96217938927759) (lf 127008023060679) (lf 3309933) (lf 96217938927759)) (node (lf 86441664369572614550798358) (lf 8043744303020015894674) (lf 1753270) (lf 86441664369572614550798358)) (node (lf 1532067) (lf 15504023779) (lf 1532067) (lf 1532067)) (node (lf 12550824091) (lf 1728691) (lf 12550824091) (lf 12550824091))) (node (node (lf 1220629) (lf 12175328519692063703106) (lf 105563585773596) (lf 1220629)) (node (lf 4362346513) (lf 999917878962176198) (lf 1753155) (lf 4362346513)) (node (lf 35737416572945) (lf 1908841) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115557073053) (lf 3195139) (lf 106115557073053) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def p2665302 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182235c46d08d5 0xf741bc454582f2 0xebc010825287bb 0xf9c1f882eb05da) (w 0x764064454785aa 0xc122a4c0d701b6 0xbba2a5c34504b2 0x13422a6c093048e)) (q (w 0x107a2a7c4d7075e 0x11b421e441f88da 0x113e236844e8aa3 0x68410e85510869) (w 0x154612f83028343 0xfda11fc23f05d5 0x10342104553875e 0x10861fc8542881b))) (q (q (w 0xbb22aac2610029 0x81c1fa455785a6 0x156e23684348ab3 0x141e25a85070029) (w 0x15522aec3b507ed 0xf9c19745558462 0x10e420680cc8abf 0x10ce2198154819b)) (q (w 0x158621a846d0851 0x10ae2158465087d 0xf8221fc24506d9 0x118c200446587d6) (w 0x582231c0010862 0xcba0fcc1f9040a 0x8240b04563817a 0x1024203420983f6)))) (q (q (q (w 0x6660cc807c880f 0x9fc20884670889 0x10460cd83e08813 0xf3414d83b90511) (w 0xf92222c23107a2 0x5440a24565862a 0x103c20e456782e2 0xb8a2b4c0b1083b)) (q (w 0x21423e456b8476 0x100c20080008adb 0x100e20b80b08803 0x1192137c38104dd) (w 0x10c137456f85b2 0x4ee09d816084df 0x552207c40f0875 0x10c40aa443b88c6))) (q (q (w 0x1126224827e8863 0x105a231c0370161 0x69a21ac43508da 0xff426c446d8112) (w 0x15ce0e6813d0ae3 0x6722b6c0890ad9 0xef41b5419d80f2 0x11140b183f68aeb)) (q (w 0xfa41448161076a 0x6d41f083a707ce 0xdd41b8811d0462 0x6d60a0826506e6) (w 0x6d417ac2f507c9 0x67419741b586e2 0x4740a2815b0392 0xfd20cec3e7006a))))) (q (q (q (q (w 0xf840ce81cf0356 0xf341da828907ce 0x9941ba823105ee 0x4740a2817102ba) (w 0xdcc2b981b5006a 0xbd41b883e506e2 0x113c20b414586e2 0xff40e284fa82bb)) (q (w 0x5161fc814509d2 0x10640b8c4610859 0x6ae08b846c833b 0x159a0dac19b03c5) (w 0x71426f42f5823a 0xff4197c4ef05ef 0x82a0a2c14506e3 0x1fc176437382d6))) (q (q (w 0x10b6127836c8833 0x52a222c3f909d1 0xbca236c1290702 0xb4c1804567849e) (w 0x7840ef83e08ae7 0x1860b9806083bf 0x15de1b6829106d5 0x15e61e8828d0799)) (q (w 0x5660ab81590431 0x15ee16c834305fd 0x15f604f82db0605 0x141a2bfc23b05d1) (w 0x7fc0b04581813e 0xd7c1bc41f583ea 0x160e15f835c83ff 0x161615c834506b5)))) (q (q (q (w 0x10ea2c3c34306ad 0x2dc05a805900b6 0x16607880df01c6 0x15ca02dc46108b1) (w 0x101c00040b58622 0x38e0eb821881bf 0xf82078c3fb09f1 0x9041b4421983b6)) (q (w 0x7dc0b044078762 0xd7c1bb443b8402 0xfc41ea836e88b3 0x6c0b3813286df) (w 0x1516155854482cf 0x59a030c02f00c1 0xe8c1e341678236 0x9ae118826a878f))) (q (q (w 0x9a211ac23506c1 0x8cc16f42698462 0x956117825485bf 0x94a128c22f04a1) (w 0xc5c2a54253845e 0x51e08e814686c3 0x4c2099c11b0265 0xe7c1d641318236)) (q (w 0x4de08c8136875b 0x151a116c22d04ad 0x10140004257850e 0x61ff8000850f) (w 0x55200bc40b002d 0x111c13f4155885e 0x9fe225827e87ff 0x104a202c4710845)))))) (q (q (q (q (q (w 0x118400b440b88c2 0x104e22a841a802f 0x20aac46702a9 0x11a41ff400188d2) (w 0xa1e229828687ff 0x5213fc45304fd 0x8bc00a42338466 0x8c61188014845f)) (q (w 0x5220dc4fd0029 0x140c00a44238a12 0x562808014885f 0xa22009c0130511) (w 0x241444447893a 0x3e00782888013 0x8d2144c4b1088d 0x128c20d42358242))) (q (q (w 0x108e25b84228837 0x52217c4af085d 0xa0c12b40158956 0x111e09481a684af) (w 0x68e2ad81290345 0x2400780130a0d 0xae41aa444b8a7e 0x1156185851c88a7)) (q (w 0xb92230c08505c9 0x156c0d2415d82ba 0x62c0c1816088cf 0x62e1eb83028307) (w 0xf9c1a482d90ac5 0x11c60de84e688d3 0x127604080990155 0x9c2255c3e907e9)))) (q (q (q (w 0xbb2138c0430476 0x28428344b18626 0x2942c0409d813a 0x13f6021814a8143) (w 0xfd2258c2d30961 0xbc2280c1b307b2 0x10c058450385a6 0x151e0a081ba8a13)) (q (w 0x152e16983130aa1 0x8c22a8c1050191 0x117c1d645638026 0x5041bc427f84fe) (w 0x284180445f8782 0x98405283028ae7 0x16261fe84f88b03 0x16221bec26506f9))) (q (q (w 0xb04225447188e2 0xc4c11f458b856e 0xfa41f9458d85a6 0x163e0e084d887e7) (w 0x94a2c8c47107fa 0x10ac10e45938012 0x165610385008857 0x165e169831505d9)) (q (w 0x2ba2ccc2070ab9 0x582057c14d033a 0x13a20a6c18d030a 0x7242c8418d866a) (w 0x9842b1419d88e2 0xe9411a426184b2 0x9ec00c8276846b 0x9ee12a82768033))))) (q (q (q (q (w 0x9e2177c08f05dd 0x11e02382430586 0x90e18d839907c9 0x8b213cc2db0465) (w 0xeac1b2422d8882 0xc3c28842398472 0xd9614882528587 0xfc21adc2b506b5)) (q (w 0xec41e943ab875e 0x13e204804e8883 0x102618082a104d5 0x1ba238c2db0606) (w 0x4b41b5405380a6 0x5141bc45638766 0xd7c1b5414586ee 0x166e16983028b23))) (q (q (w 0xfc2230c23b08c1 0xb4c175459d87b2 0x155e18885568b3f 0x11822d0c2cb07a5) (w 0xad41aa4461861a 0x8417642b5868a 0xcdc17245a385d6 0xc5c1aa42e5810a)) (q (w 0x91c17945a58596 0xb441ac45a78122 0x96e12d83768b53 0xd6a2d5c34706ad) (w 0x22c0d2435b868a 0x16b60b481308117 0xfd22d7c20307ed 0x6413d45b18406)))) (q (q (q (w 0x16841658317076a 0x16ce207845a84f7 0xa8618082a10605 0xb922dac3150601) (w 0xe2c1f242e58616 0xe161c283e48617 0x16de17f80330601 0xf922dcc2d3062a)) (q (w 0xebc1b545bb8632 0x16fe128836c8b7b 0xdaa2e0c10706ad 0xed412945c3835a) (w 0xadc13e45c5875e 0x17260ec83f48b8f 0x3122e5c20107e9 0xf5c2db45c98b92))) (q (q (w 0x173e16b82ec8b9b 0x157a2e8c3af07e5 0xf5c1f8455f8686 0xa2c14685d385d6) (w 0xb2402a806e8517 0x167e122859e8bab 0xda22ebc2d90601 0x16b61ed836d0b5a)) (q (w 0x9dc00c829104a9 0x24009841a8033 0x9e212ac51b001e 0x9e6182830104ce) (w 0x4c220dc31f07c9 0xda40b2851b8046 0xfc41ea836b0bb3 0x11fa2edc3af0aa6))))))) (q (q (q (q (q (q (w 0xb642af447f840e 0x45c08c84fc8abf 0x45c11d83668233 0x17760e084b289fb) (w 0x2c20ffc14103fd 0xb441ae45df807a 0x17762ee84968bc3 0x2c22f1c29104a1)) (q (w 0xa8c13445e581f2 0xc8c1f245e786f2 0x127c27e84ac8bd3 0x13f614e835c895b) (w 0x17ae165831d06b9 0x14222f6c1c7092d 0x12a424f80890206 0x129418483190636))) (q (q (w 0x12b2081c5dd0926 0xf941bf83930732 0x10e402d84130206 0x6ac2f68491086e) (w 0x46202dc5dd0926 0x69a081c43702e2 0xe6424f81030832 0x124c08b856506fe)) (q (w 0x128418a82d30bba 0x1592081c4a500b6 0x128408184910736 0x125a02dc4a500b6) (w 0x16e02d849b038a 0xf4a081c02304a1 0x12ca08bc3b5058a 0x80c2ae405b80b6)))) (q (q (q (w 0x5c616985b48233 0x11c20d5c3130b3d 0xc5c15a44198016 0xc341c0827088e3) (w 0x12461c985da84e3 0x36c00281070191 0x59e0b3813301b2 0xfda249c3e70ab1)) (q (w 0x16cc1b344978522 0x8141fb4367834e 0xc741aa4205876e 0x13f41ab449b8596) (w 0x12861628358893f 0x15ea252c31105d5 0xaec00444a984be 0x16c02c44ad858e))) (q (q (w 0x602d800080b3 0x100206fc05b01bd 0x16c143440180b6 0x10ce02d8432850f) (w 0x552218c05b0861 0x32406c405b80b6 0x326002801f0036 0xf4a0aac10d0455)) (q (w 0xc3428e44b3875e 0x4ee08e813a89fb 0x9e613c826b0609 0x55e0ab815b0415) (w 0x53a045c1ed0115 0xd41bb43058252 0xd61d283a306f2 0xbd22cfc0f30161))))) (q (q (q (q (w 0xe2c29b42f5838a 0x16d6089835c8b67 0x16cc1bc803505e9 0x14fc29b83a50746) (w 0xe841d383f0806b 0xe9616984a485eb 0x15021d3c2d30b45 0xd427b83fb05ea)) (q (w 0xd61d083a3079a 0x119a17ac1230351 0xc413543a18112 0xd62d980348747) (w 0xb8e11d833105c5 0x159a02dc05b08b9 0xd429f43cd8122 0x117616883ce806b))) (q (q (w 0x4da233c1fd08fd 0x4de0a5814f02da 0x16ba0b6c3950965 0xb2c13b447f875e) (w 0x50c1bd44a5871a 0x4de21381368967 0x154a0bdc17b0861 0x1122213c1a503ca)) (q (w 0x5ea198c3390662 0xbd41b7417b82fa 0x5f61d7855303ca 0x7be09281ef0351) (w 0xbd61af838306d1 0xce626884d30a9e 0x8220b0c03502c1 0xd40fa4209806a)))) (q (q (q (w 0x10c601a843a83eb 0x220fcc03503f1 0xd40c14009806a 0x3e01a800e8307) (w 0x164a009c0350025 0xd40a6443b806a 0x98601a8260829b 0x4ea256c0350959)) (q (w 0x4c2114035806a 0x4c007842e8277 0xecc1b544d18012 0x24007813a89ef) (w 0x79c0f584328277 0x5960b283f683cf 0x7ae109821102c1 0x37e040808701bd))) (q (q (w 0x8aa15cc2b906b1 0x179c1bd4433829a 0x14fe04284888a6f 0x15d22a0c3fb0a85) (w 0xf041bc412b8256 0xaec163844a8a9f 0x164e1e183ce8acf 0xdb41b580210bc5)) (q (w 0x11f410184c68b67 0x17760e684c68bb7 0xfa40b080350a9d 0xafc225403587aa) (w 0x16e02d83ac8bc7 0xd7210bc2170375 0xb041e943ad858a 0x15a62b484508bcf)))))) (q (q (q (q (q (w 0x17b61fd83f909e1 0x16c22a7c54f02c1 0x4242d445ef87ce 0xe2c1c985328be3) (w 0x17ce1c984e28a67 0x17a2080c1010bbd 0x103c22343918722 0x163c26345e988a2)) (q (w 0x8040fe851a898f 0xdb228dc36906d6 0x8aa124c249025e 0x14c0f5422b8862) (w 0x5b6165816c80a7 0x53221ac4350351 0xedc0b0458f8ba2 0xe2c1c685108ba3))) (q (q (w 0x96e1df825a8beb 0x5820d0c17f0341 0xe0c2c845f788be 0x17e620b81008b23) (w 0x82a2fdc3bb07e1 0x5942ba41d783ae 0xcac16f4165877a 0x66c20881e300f6)) (q (w 0x78e18b84a880f7 0x96a105c311074d 0xfb419c425b871a 0x5b60b6827a8657) (w 0xfd41fb83e90ba1 0x2c2104c20904f7 0x6ea19cc0ff007e 0xff4297438d87b2)))) (q (q (q (w 0x2ae07d80aa874f 0x14041f4816902cd 0x1564103849307ee 0xd7c2ec859082cf) (w 0x7e4255816082d3 0xf661ea83f4877b 0x154a1f6c55b088d 0x5a61c183af02d2)) (q (w 0x1372208c08d0b9d 0xfb42014447838a 0x10b400f82f28953 0x254176401f849e) (w 0x79e0f381a48957 0x16a2046c08d0a0d 0xf2c1ee4501821e 0x4c11743dd8b3a))) (q (q (w 0x93c1258289001e 0x4c11982f08497 0xa2400780090876 0x4740a082088877) (w 0x600081368ab3 0xfd41f8819b06e5 0xbaa09bc38d0376 0x15840d4419b84a6)) (q (w 0x158616a82ea86e7 0x11ea0e9c19f03a5 0xfc28845758bf2 0x141b2459188f6) (w 0xedc0b183ce8b53 0x8cc04a82f082c7 0xa240098009001e 0x2c22e7c3bb0496))))) (q (q (q (q (w 0x4c04a4435886a 0x95c162843b0012 0x8942f5835d093e 0x5342c942258406) (w 0x9ea0a6c1f70862 0xb141aa41f78862 0x66e2d1819a84f7 0x135221dc0710129)) (q (w 0x154406c4593837a 0x12441ea85c28aa3 0xe4c1d783ab0aa6 0xed41eb819a8923) (w 0x8942e1c3f707ea 0x92c2e785d2844b 0x3c14482328b9f 0x10441e683d70bf6))) (q (q (w 0x173e12585cf05d6 0xef22e8c19f039d 0xf5428d4205840a 0xef61d783ab0aa6) (w 0x176a28dc18702c1 0x6c098446788ce 0x9f401682768037 0x6d610881b484fb)) (q (w 0x56e0af815b0409 0x4a41c0823b06cd 0xd9e1df84588423 0x1dc0ec80d30189) (w 0xf92069c3f501ca 0x3961f383f10796 0x175a062c15f0189 0x157c1ab83e701a6)))) (q (q (q (w 0x34c072852681a7 0x4841f040d386aa 0x3d423940e5823e 0x44062411f81fe) (w 0x7661f385c8818b 0xf2e0f5854702c1 0x1e4183826b0b96 0x76400580770186)) (q (w 0xa140858111018a 0xc5c16c83e70abe 0xfda062c34301a6 0xf2c22cc3b70402) (w 0x30c03c830704d6 0xa140ec800b00ee 0x157c069831705b2 0x60c11540798686))) (q (q (w 0xf740dd405f80be 0x9ac02f80610a8a 0x28c07583070062 0xb6414280c1042a) (w 0xc42d880788063 0x34c18b855f07ce 0xf9c072834306b2 0x149a018c0c505b2)) (q (w 0xc6018805f838a 0x12aa03cc25905fd 0x30616983110416 0x44424b849f0511) (w 0xc441d280c10406 0x30600884a70946 0x1604130857d045d 0xe9410582250b1a)))))))) (q (q (q (q (q (q (q (w 0x149c01882d30622 0x3040e2851d038a 0x6a060c031037a 0xa541fb836f0402) (w 0x6e15f82410776 0x173a061c1c50a39 0xc441058573068a 0xc40e2852705a6)) (q (w 0x3060de80c10186 0x30e17084fd0a21 0x60a062c2a3079d 0x7da072c22307e6) (w 0xc5c03c41838426 0x156c2134079868a 0x135404483ed0a6a 0x76606081c5037a))) (q (q (w 0xfd414f80610719 0xd1c101835901d6 0x3e404b848f0912 0x2c405680ed01e6) (w 0x135404481d9082e 0x60c01e80c1037a 0x18602f81c508f6 0xf3a056c0890421)) (q (w 0x10c410f838d02ea 0xeec1fb80e507e2 0x112c28880ad0a6a 0xd741a2831705f2) (w 0x159c08980c106b2 0x1840de84d50062 0x18602f81c5096a 0xfdc2ce82210375)))) (q (q (q (w 0x2a409a8097076a 0xfb420b84290296 0x22400d85350252 0x11ec01e80ed033e) (w 0xad422585830226 0xc2406080c30062 0x7140e184c500c2 0x6e0e2859300be)) (q (w 0x640b6822707ed 0x162c12f831706ba 0x14d41c085390a22 0xdfc26283bd06fe) (w 0x30417080310036 0x6602f81c50386 0xba200dc34706b1 0xc5c1ad4031889e))) (q (q (w 0x8bc13084a480bf 0x3c009800909a2 0x3c1354061862e 0x8bc1d240c18536) (w 0x95400780130512 0x34a072c2c7095a 0x62c1f840d38686 0x29404f822e81f3)) (q (w 0x5d612582ea8297 0x53a01ac38f0069 0x1060bf80410856 0x53e08e812106f5) (w 0x48408e800d0a6d 0x46c1ca843e8307 0x46c2bb418b8242 0x3541ae41218242))))) (q (q (q (q (w 0x3fc2ef41d9892e 0x84618c82fe8403 0x16da109c3450b6d 0xb442da421f8686) (w 0x88e13283668443 0x6a2112c3b106d1 0xbba113c08303e6 0xd0c2eb422b85ae)) (q (w 0xa7e1a4824a84ab 0x2215ac25f0949 0x18a12cc26104b2 0x90c264406382f2) (w 0xff42ee4179899a 0x118411b832a84c3 0x135c2b4833705ca 0x12e40bc8043061e))) (q (q (w 0x11f42b680fd04c2 0x9860018094846f 0xa8420c826b05da 0xb9616983150606) (w 0x168c174c43b05d9 0xc54169830b05ca 0x5e413682370996 0xf041044179899a)) (q (w 0xf640a24237892a 0x32c233838b046e 0x51626b83fd02f2 0xbac2d183650b5d) (w 0x134a0bcc31505a6 0xe4c1f24145828a 0x43c1ae42378632 0xbbe18c830a85cb)))) (q (q (q (w 0x51426784d3099a 0xc3e05180b4828b 0x51626a83f90289 0x51426782ef09a5) (w 0x163a0a2c4cd09aa 0xf82177c1850862 0x1c403983010652 0x92c1d882f480e7)) (q (w 0xca6051830685eb 0x3a2031c2ab00c5 0xbfa155c0a3020a 0x55217fc31505a6) (w 0xe0c11141558326 0xcae0c9845c8447 0x16e40b880710461 0x2c130417185fe))) (q (q (w 0x168c0b8859684c3 0x152a0b8c2d3062a 0x4aa123c2470296 0x1212095c35f0712) (w 0x26c20042ff8106 0x98c25943498132 0xe1c1af856284c7 0x58416e846486b3)) (q (w 0x12dc12d845f0276 0x6660dc81988277 0x108c0cb83b10275 0xe1c1af82630492) (w 0x5dc0dd413b86b2 0x9a20bbc14103fe 0xa8c0dcc013080e 0xb6c005835f06f6)))))) (q (q (q (q (q (w 0x96c009435985ba 0xdac148825104b7 0xd7c03d81ad06da 0xb6c16b83d7000a) (w 0xd641bc400585ba 0x161af8005036e 0x6ec151809f0371 0xfac005837b06f2)) (q (w 0x65c00283e103ba 0xa4412d400b86be 0x6c42d9836d06d6 0xfac0058199011e) (w 0xd7c00283e103be 0x158c0b04005832e 0x14008835f0282 0x5840d884f68017))) (q (q (w 0x440cb807102ee 0x6ca03dc35f000a 0x5ae096836b02d6 0x153a0ccc3a709f1) (w 0x14005807b02d6 0x160cb835f0022 0x6cc0b082df0431 0x9a42d983b3050a)) (q (w 0xc097824906d6 0x1ee0de81988017 0x4740a1800b0461 0xd7c1bc837703fe) (w 0x8ba005c005032e 0xdb401085b304c6 0x65c1af812d02d6 0xf241aa4021800a)))) (q (q (q (w 0xc9c141825106d2 0x1ec0ee83e105be 0xcc0e081bb064a 0xd7c131814306f6) (w 0x4760058005032e 0x474096c1c10a0d 0x4760108161000a 0xf84004832706a9)) (q (w 0xc940ed83bf0792 0x70412681b300f6 0x9241b6836b0b66 0xd7c0b0811d025e) (w 0x1ee010800b032e 0xcc118824904d1 0x5041e2817706f6 0x140cb835f00f6))) (q (q (w 0x70425a400b8016 0x60a005c00b00f7 0x894007411d8316 0x7741f082d50496) (w 0xdd413480330376 0x117c2b18161032e 0xefc005811d06be 0x50c09785068067)) (q (w 0xdb4216822e82d7 0x5dc0e0816a82ef 0x14019837b0286 0xce005811d06be) (w 0x50c118812f02ed 0x141af837906ee 0x520a1c00b023a 0x4ec13b831d07f2))))) (q (q (q (q (w 0x8c41b483af0792 0xcc1318249048a 0xd7c005811d0286 0x4bc096400b800a) (w 0xd7c0028177002b 0x99c259403380f6 0x9341df800880f7 0x541b6411d845e)) (q (w 0x840b0856f023a 0xdec1bb814f0282 0x1ec0198005032e 0x17da00ac35f0016) (w 0xdb412680090ade 0x65c0108231025e 0xd7c03d8033000a 0x16005801504ca))) (q (q (w 0x1c08d81210b7d 0xcc00a825f000a 0xe0c1af800b00f6 0x2e04185e4800b) (w 0x8fa00ac347061d 0xb6410f4021863a 0x1ee18b82b48067 0xaaa072c2bb01c9)) (q (w 0xa24030411b842a 0x476044803080c3 0xfac0fa80bf0369 0x78c1208060817f) (w 0x1342030c07b0446 0x161c072407b858e 0x148a072c10f06ba 0x1ea090c10f0b0e)))) (q (q (q (w 0x43c090835d0576 0x1ec18c853880f7 0xa2c0ec407b8a46 0x5c42cb834509a2) (w 0xc6406984af074a 0x30410841218a46 0x13441a2847106aa 0xfdc1eb83b50183)) (q (w 0xc6406980d507ea 0xb14268412d8a46 0x34c096835d093e 0x1062096c5230632) (w 0xd4c2a480d700ee 0x84203bc319068e 0xf5c03b85cd04d6 0xa3414782bf07e2))) (q (q (w 0x1de140831901a6 0x130c29981290341 0x224246820d0736 0x11e41ae80ed020e) (w 0x148c18c83e500f6 0x134c10184f503ca 0x1ee0908519040e 0x134406bc34508a5)) (q (w 0xc64069807b00ee 0x30203bc12d0a46 0xfdc1eb83b50632 0xc64069807707ea) (w 0x16ea03bc5390a46 0xe04182407b8732 0x48616981748183 0x15fa096c3190a51))))))) (q (q (q (q (q (q (w 0xc2c29d412f889e 0x70426f412d825a 0xb8419280ad099a 0x724293413b84da) (w 0x2240a1c4cd0283 0x178423b414f89de 0x4ec058820101da 0x67428f8043061a)) (q (w 0x4ee20e80ad099a 0x1fc04281670909 0x5241fd85290276 0x2b4266819d0a3e) (w 0x59c28f413b86c6 0x2142668485033a 0xd8c0a4807f0112 0x2c40978416810b))) (q (q (w 0x50e0568142825f 0x59e09d84510afd 0x14a4042814309de 0xc340b34085861a) (w 0x50c0a084ee8287 0x15aa0a0c0ad099a 0xa6401284010662 0x110c228827104de)) (q (w 0x204043814f0276 0xc3411d852509fe 0x37c1164025810a 0x3fc0bf80ae8103) (w 0x8e41ff844d0566 0xb8c14c8081004e 0x114422d827104de 0x9409d819d0886)))) (q (q (q (w 0x13340428141029e 0x13fc1868043015a 0x9611d83810a4a 0xe8a013c18f0a35) (w 0xa2412c4081854a 0x21e0fe8144810b 0x3a012c0250a25 0x161a057c0330426)) (q (w 0x7240a240df8622 0x4ee12182f681ff 0x4ee09d81c509b5 0x39a0a0c25d04ed) (w 0x512073c0e90552 0xb4c01040e9837a 0x50e04183ec8043 0x9620a7c22906b9))) (q (q (w 0xc5c04f857d04aa 0x59e1a185a4813f 0x5ae16980790512 0x78417885a90aa1) (w 0x36606c83d7065a 0x5a60e681c902d1 0x73c09580350755 0x124201ac1690932)) (q (w 0x136201ac0350396 0xc6426f412b87f6 0x11120b4c4e1070a 0x13ea01ac169006a) (w 0x7140e383f90922 0x34a0b4c3fd006a 0x4b429841758632 0x60e1fd84f082ef))))) (q (q (q (q (w 0x60c18c83fb09dd 0xe142488177038a 0xd40e38169006a 0x5a6163835c806b) (w 0xc60588031082d 0x142a0c1c3470b81 0x12fc2908513015a 0x13b405684ea831f)) (q (w 0x2b4243419989e6 0x6740a241a18902 0x6b61fd8176833b 0x145412180ad0a19) (w 0x14ac1c5851f0aca 0x71c27041b1806a 0x6c60d881b38982 0x6c40dac1c10289))) (q (q (w 0x2b409d41b189c2 0x12ec0a28149039e 0x137a0dbc1cd0392 0x6e60d8838b0b76) (w 0x16ec1c8818f0289 0x70420d8035038e 0x66425e41bd8716 0x6c40de81b88393)) (q (w 0x15c20dcc3fd0363 0xd40d884e3036e 0xc2c26f831509ba 0x7220e7c1c7037b) (w 0x73c18583150372 0x6f40e08145038a 0xdc40d84035806a 0xc6c1b84035806a)))) (q (q (q (w 0xd618581b1006a 0x5a2012c0250a41 0x10c2544169821e 0x42e08585aa8363) (w 0x5120dcc5ed02ed 0x17b427d41bd8396 0x131401a84c28383 0x2560cf80948393)) (q (w 0x512047c08f0289 0x24c0a241af835e 0x6fe0df81448127 0x7520cbc1970289) (w 0x67c0e841cb833e 0x4c60cf8130839f 0x5120e8c2070289 0x16640a241d583f2))) (q (q (w 0x7762a6814483b3 0x5120efc19f0b59 0x67c0ab41e18926 0x78e2ca814482af) (w 0x4da0fac2490289 0x67c0eb4137833e 0x56e0ad814483af 0x10ea0fcc2050289)) (q (w 0x8ac0a241fd833e 0x8060cf82e883ff 0x5120cfc19f04c1 0xd428c4005800a) (w 0x4940d441458a3a 0x2e01f800a824b 0xd7201fc1110911 0x17c18b85870bc6)))))) (q (q (q (q (q (w 0x486188812080bf 0x6a628880c30a11 0x141a046c5a70119 0xc5c16985810b46) (w 0x8404f4205838a 0x816102809f8022 0xd54166811506ad 0x542d380090686)) (q (w 0x8141698079062e 0x5ac11740158b1a 0xb4c2c08015074a 0x562c6809f062e) (w 0xc0a04fc5a303f9 0x2bc0538255010a 0x54169831700f2 0x95400940158042))) (q (q (w 0x8418b807106c2 0x541a3849a8043 0xb4c18b82ed0042 0x8608384a0802b) (w 0xe92038c0870aa5 0x541fb820b0b8a 0x21622782e680f3 0x9041d8839506d1)) (q (w 0x29e1fe851e810f 0xf6c16b801f0129 0xe5412282eb05e6 0x1142e3800e803f) (w 0xb540ef8233010e 0xbac1e6841107b6 0x7c1ca82450316 0x3c15b8140803f)))) (q (q (q (w 0x62c11982ea808b 0x21e122801f03fe 0x11602282c104f9 0x2be0fa83db03b9) (w 0x2bc1228045010d 0x158200fc395003e 0x149a00fc01f048a 0x7e00f83210626)) (q (w 0x69a022c0890671 0x21e044836b0246 0xc642bd803304d5 0x9d414a82588067) (w 0xd41428032815f 0x48e0e883f68067 0x112a0a0c1cd0391 0x4fc10b416b8686))) (q (q (w 0x6fc0e4413f814a 0x6360c684dc8317 0xf941918491031d 0x137c0e381b50836) (w 0x25c0718136831f 0xbfc07681090152 0xb4417285e102ae 0x30409a817f08ee)) (q (w 0x68c20b842908da 0xc7c0da85c303ca 0x148428580250086 0x13bc0c783930732) (w 0x137c0e380190392 0x722012c32f014e 0xdcc06040a7837a 0x3d424740c18252))))) (q (q (q (q (w 0x3d607d848881c7 0x10ba084c3b70245 0x141a091c4b5006a 0xfb420b4135806a) (w 0x63e1ce81c8826f 0x2fa008c0110245 0xa0417a40bf82be 0x16e1cf805a8247)) (q (w 0x1ca0afc01502d9 0xe7c13f407380ea 0x5b60e281b680eb 0x2ba022c30d0089) (w 0x36406d40af84e6 0x36e1cd81c881b3 0x7220c4c1890391 0xe3c0e441a7872e))) (q (q (w 0x6f60e181c8836f 0x7220c8c1910391 0x5440e441818302 0x54e0a981c882a3) (w 0x72209cc1390391 0x5240a3413d827a 0x4ce0a48132828f 0x652098c1490261)) (q (w 0x5240e541958292 0x70e0a481d2837f 0x4720a4c1490ba1 0x4d4217411d861a) (w 0x13bc12184ea826b 0x17a417341c78276 0x6240c081608393 0x62610d85888303)))) (q (q (q (w 0x2320b5c34502d5 0xb4c18982ed0b02 0xed42af844a811b 0x72e1fd83d30a86) (w 0x139a0e6c31901ad 0xa403641bd837a 0x10242cd402980de 0x74e01a852c80df)) (q (w 0x52406d41dd8a5e 0x167409f414987ca 0xa440cf834d0412 0xbac17682a104a6) (w 0xb4c00180a50b72 0xe12b83e50726 0x165c20880910269 0x1be169806e8123))) (q (q (w 0xae015802d0b35 0x312016c1e90349 0x3400840a58536 0x7406c4007800e) (w 0x4614e8306801b 0xf1a00ec18f0bcd 0x4d2062c3cf036e 0x26004800f0026)) (q (w 0xda42de81170205 0xeac0ed83d50302 0x69c1d780070aa6 0x58c0ca83ce801f) (w 0x6426e4013878e 0x8c09840d989da 0x40e08884a08047 0x4c616283b9079d))))))))) (q (q (q (q (q (q (q (w 0x42a09fc3ad0011 0x37c09f410b8622 0x47209fc3110b0a 0xbf402341638476) (w 0xbc0b98146808f 0x51e0d38440805f 0x39a0aac20302a9 0x46421980090176)) (q (w 0x1c082820308d2 0x36e06d83e48177 0x6ac004823500e5 0x25403782a10b1a) (w 0x1be16981fd033e 0x54c0a883c70af1 0x112a039c1bb0272 0xa7a04ac2230246))) (q (q (w 0x25429a40e78696 0x8c1b440958702 0x8e1d583d50b7a 0x90c18a80030121) (w 0x168c0374003800e 0xd416983150b2e 0x4161c985648123 0x8e1c983af0045)) (q (w 0x155c09f80d500f1 0xd403b852c81ab 0xca091c3fd00ef 0x48c0d6413982ce) (w 0x2b4295412387fa 0xf540b241518046 0xedc29583f10726 0x90c2868151015a)))) (q (q (q (w 0xf1c013813082a7 0x55c00983e902c2 0xed4162855d07e2 0x5d401a81cd0012) (w 0x5dc10d8013800e 0x36a013c3fb03a6 0x9c098c1d30632 0x1472013c12307fa)) (q (w 0xff4013852f01aa 0x10f2091c0270a82 0x11ec0bf821d0742 0x8342ae816903ca) (w 0x35c24780e30896 0x220b2c18301a6 0xd1c08380210572 0x2c41d08416820f))) (q (q (w 0x7941f3810701c6 0x2b429a85530756 0xc2418b85110086 0x1120b2c08902ca) (w 0x14d42888163082e 0x11ec0c08147003a 0xed4162816903f6 0x34c06b844b0aba)) (q (w 0x38c231401d800e 0x6441a3816b0baa 0x11423d8501021e 0x47420b410f8112) (w 0x3c29a823b021e 0x7418483170a22 0x14bc00ec2e102ca 0x9c08ec12307fa))))) (q (q (q (q (w 0x5aa091c0270a82 0x51e1ae8357058a 0x6fa0acc15903ad 0x4f40dd41638436) (w 0x51c0e782f900e6 0x5641da859d068a 0x1ce1a3816b0aba 0x4540c880c5022d)) (q (w 0x15740ab816300e6 0x5ac2a082c5076a 0x1ce10d8345068e 0x6a420b855b0115) (w 0x14bc18883170a3a 0x122404180f507fa 0x22062c0270246 0x4f613d80d301ae))) (q (q (w 0x1cc06281478a82 0x9c1fe852f0246 0x48c0398146818b 0x51e01383fd0a5e) (w 0x1ac0f380490199 0x7b4070805702de 0x72c0db85388093 0xd0410e80490166)) (q (w 0xdc212843d041a 0x11423d819105a2 0xa5c01c849d050e 0x2c401d83490892) (w 0x7b41d084170156 0x123c29e85050106 0x105c022847b0be2 0x1444199833b0742)))) (q (q (q (w 0xc2418883170a3a 0x3d40f680c5028e 0x14bc09180730912 0xbb2013c02707fa) (w 0xc0a44039813e 0x5e426e400389da 0x90c0138003038a 0x120a001c3e50726)) (q (w 0x138a001c0030122 0x66401dc1c5015a 0x36c121800305c2 0xf941c98027038e) (w 0x137419b81508007 0x2440cc81c508b2 0x71c1c980030196 0x9c12180db07ca))) (q (q (w 0x1160e281c08007 0x11427483f90a59 0xe0018027006a 0x116278833509f5) (w 0xf42024c03509e9 0x2414e82a707c6 0x7dc0c281190bde 0xcdc0d04057800e)) (q (w 0xc540118057028a 0x145202bc4590636 0x50402b809f82a6 0xc18a80270092) (w 0x11602284ec80af 0x14b418a81c50319 0xc5402b8045006a 0xea001c0270006)))))) (q (q (q (q (q (w 0x5140a084590046 0x5c401381c70092 0x14b2011c0070006 0x11401a81c5031a) (w 0x9c00181710046 0x7c40924003800e 0x14e42ac837c8047 0x7dc08c844b0786)) (q (w 0x1c10183d90bde 0x53201dc02709f2 0x92c0a580a50022 0xeac0be83e7049e) (w 0xb4c2a983af05de 0x2c420b855b000e 0x7c28882c30086 0x6c2008c02709f2))) (q (q (w 0x1ba00fc5110586 0x12c417585a3048e 0x14d400f80458626 0x122407e80830022) (w 0xc169852f0076 0x2941834011800e 0x93c12580e7013a 0xbbc1d5817d07ce)) (q (w 0xee00382d3075e 0x4600180110385 0x11600382d30089 0x9c02bc1bd09f1) (w 0x13e400881bc80df 0x402008c0270006 0x7ac0aa847b026e 0x154c29a81bd09ce)))) (q (q (q (w 0x80c044845508b2 0x4428e83370912 0x9c00184f90a5e 0xc2978421000e) (w 0x4600c84e68007 0x2761a183450241 0xbb401c819f04f1 0xe600382d30b46)) (q (w 0x14741ae833d007d 0x150c00a83170596 0xc4401c403f8022 0x12c11e80168073) (w 0x2a404c809b0002 0x89c20b8429086e 0x25429a81290346 0x14e401c8343013a))) (q (q (w 0x35c24780ed08f6 0xc44085813f0442 0xcf404181f30a3a 0x442a185050912) (w 0xfc288806f0086 0x6001802709f2 0x5e05e811b0385 0x156c0b083b3010d)) (q (w 0x6a422f8417017e 0x5c24780f309ce 0x40c280844b08f6 0x88c1af83830112) (w 0x4fc28e80ad0a6a 0xe600385110222 0x6a420b855b010d 0xf4c0c9847b01e6))))) (q (q (q (q (w 0x5ac24782c50762 0xe0c1af8039068e 0x22405685350a72 0x4088813f0a3a) (w 0x13e401f851100de 0x17ca000c003004e 0x641f280d902da 0x24422340198632)) (q (w 0x24162835d0222 0xc18c81cd0272 0xcf40d040398002 0x24400c812d0072) (w 0x50409d811104da 0xb141ae8237004e 0xc640e681390012 0xd427a80030002))) (q (q (w 0x1622000c0270002 0x139a001c52f037a 0x2342734019808a 0x16c40068252804f) (w 0x80c2a985af0a06 0x28c05d400d8232 0xea01cc1c3042a 0x10c05884170ab6)) (q (w 0xec0d885348077 0x49c05c804e8077 0x107c21a80cf01a2 0x2c420b855b03de) (w 0x50c29a403f8106 0xac401f81e50aa6 0xcfc1a882af055a 0x14f4000803b091e)))) (q (q (q (w 0x107422b84170a0a 0x20c07e80430162 0xec042851c8077 0x10c05884170002) (w 0x1444210808301fa 0x21416785748077 0xe541d782ef07a6 0x72429a403f800e)) (q (w 0x400c851d007e 0x122427c803b0106 0x14bc210852f0006 0x115201dc52f0312) (w 0x14bc01d82c30032 0x3740bd80688033 0xf402580a90692 0x3dc00f403b816e))) (q (q (w 0x154c247807f0a6a 0x14bc1018039001a 0x108427c80190006 0x11fc210400d8a5e) (w 0x3428e80ad0a6a 0x1444297801909f2 0x3629781890006 0x64c086805302a9)) (q (w 0x11ec01b84e7059e 0xfb420b81010162 0xfc247853501ee 0x115427c80010072) (w 0x34013851d0112 0x1c29780030032 0x14bc0c4852f0842 0x37c2b3835c8007))))))) (q (q (q (q (q (q (w 0x167a006c1130622 0x6ea00cc47b0b22 0x20419483df005e 0xd8412a8008803f) (w 0x1c0ea4027862e 0xde0038258805f 0x2ba01cc00703f1 0x1c2aa403d800e)) (q (w 0x1b4031832a800f 0x70c02b40298052 0x83c1a08058807f 0x12c026805b00ea) (w 0x8c01683ef0172 0x11ac20280cf01a2 0x105c20a841f0ab6 0x8e0f980830152))) (q (q (w 0x8c04b809d0169 0x141429e800106c6 0x15c02180110a86 0x11ec076810b091e) (w 0x4fc0888489001a 0xea011c00309f2 0x103406780d100ce 0x10dc21c840b0826)) (q (w 0x10c09480c1044e 0x14d2016c1f30106 0x11ec244802d0046 0x3424780ed0222) (w 0x14f4000810b027e 0x13e400885430a0a 0x3628880570006 0x11ec24782d10035)))) (q (q (q (w 0x6a400580ed01de 0xc0008085082e 0x3428e808909fa 0x7a005c0570a22) (w 0x84075844b0446 0xd1c10a80a3002e 0x14740568535007e 0x44402b8511001a)) (q (w 0xc27c800b0912 0x6e0428416802f 0x13f400080650032 0x1444006851d0112) (w 0xa200cc017091e 0xb4408883b100aa 0x5ac280401f8326 0x13e400c847b003e))) (q (q (w 0x147405685350006 0x122402b8511001a 0x14e2005c0170016 0x36005800300c2) (w 0x14e42fa814f0b41 0x9b400083ef0752 0x12240f982cb062e 0x103c23780110a86)) (q (w 0x3429a8129044e 0x15c00885430912 0x36001800b09f2 0x2c006811100bd) (w 0xc02005c00309f2 0xc44105820100e6 0x2c001851d05a6 0xc4404e813c801b))))) (q (q (q (q (w 0x2a007c003001e 0x3c2a0401787f6 0x103c045400f8016 0x66288846108a2) (w 0x3200bc0170a85 0x122400785350032 0x43a006c00b0002 0x13f4044823b02ba)) (q (w 0xc00080d50a3a 0x3c29a85410016 0x36288800b001a 0x147427e801b0351) (w 0x1cc09e400f8a22 0x5c00183110016 0x122407a8083001e 0x36006800b0002))) (q (q (w 0x1504006811d0015 0xdc0af400d8016 0x3e18b80d3022e 0xc00680730b49) (w 0x7400540178016 0x3400b80150a3a 0xe00585410006 0x22407d80850805)) (q (w 0xd40e284e48017 0x145200ac003001b 0x13d200bc52b015a 0x560018035002a) (w 0x6611b83fd0365 0xff40dc8237013d 0x6411b821b020a 0x6e1fe81308033)))) (q (q (q (w 0x4a00ec3fd0029 0x86c00181dd01aa 0xc00d8003035a 0x121a00fc01d002a) (w 0x145c186800b00ee 0x15740f280408017 0x122c08f8009041a 0x3940c180d708ea)) (q (w 0x32c00940218906 0x2c09480ad0042 0xc6401985bb06fe 0x6410d8043002e) (w 0x6b401a850f0036 0x4001801d003e 0x60018243002a 0x9429440038a4e))) (q (q (w 0x4197400b87f6 0x4001800b0006 0xe16480088003 0x4f2005c469020d) (w 0x28c01340138622 0x5e000818a802b 0x29a00cc00100e1 0x4074401b8002)) (q (w 0x13e400c8420803b 0xff426340198312 0x6600c800101fe 0x6ba00fc001011d) (w 0x404940218002 0xa600081968047 0x6d2016c00103a1 0x401740378002)))))) (q (q (q (q (w 0xee00081d8805f 0x78201fc0010339 0x40f140418002 0x12e000815a808b) (w 0x1201cc0010071 0x408440058002 0x138411b84e68003 0x150a00cc4df0032)) (q (w 0x1429c404d82ee 0xaf400140058032 0xdc002400380d6 0x8c09a40058032) (w 0xfc2974019803e 0x7c1fe8048803f 0x7c0e9801f001a 0x1140648132803f))) (q (q (w 0x138c01b85348047 0x734004403f800a 0x2603d80330076 0x169200ac27b0029) (w 0xce016855d02d6 0xac02e81870005 0xbc1498019022a 0xe942ab813f0336)) (q (w 0x1406982d300f2 0x10c09740038622 0x66288853f01ea 0x13e2015c3190279) (w 0x5c273402f8092 0x14400340178036 0x84007807d007a 0x3e40c380c705f6)))) (q (q (q (w 0x9ec1da80390096 0xc5c06980270aba 0x11c0b540078052 0x45400380a10b4a) (w 0xc5c165835d0066 0x1e1a7804d00f6 0x139c00383470029 0x8a003c07b062e)) (q (w 0x8ec021803100fe 0x12c28880e30186 0x400480410a3a 0x600280d5005a) (w 0x144428e84fd0031 0xdc2724005807e 0x40018005006a 0x5c1a7804d007e))) (q (q (w 0x600f821b000e 0x2c009802b0009 0x5c0038001068e 0x7c1a7804d0436) (w 0xbc00680108003 0x7c1a7804d0002 0x401285268003 0x600f834f009a)) (w 0x139c000801d01e1 0x3401b812a8007 0x10006 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2665302 : (runProg 5 (evenMask 217) (s2665302,get4 s2665302 0) p2665302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h59 h63 h64 h92 h110 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2665302 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1541,Z3321,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z463 12),(R u101 Z1889 101),Z3949,(R u12 Z463 12)⟩,⟨(R u12 Z795 12),(R Z2219 u123 123),Z4086,(R u12 Z795 12)⟩,⟨(R u120 Z1215 120),Z2663,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z70 65),Z1635,Z3456,(R u65 Z70 65)⟩,⟨Z556,(R u101 Z1995 101),Z3995,Z556⟩,⟨(R u85 (R u65 Z875 65) 85),Z2263,(R Z4125 u43 43),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1309 u25 25) u28 28),(R u101 (R u85 Z2736 85) 101),(R (R Z1309 u25 25) u28 28),(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z160,Z1750,Z3651,Z160⟩,⟨Z660,(R u120 Z2049 120),Z4025,Z660⟩,⟨Z980,(R u63 Z2402 63),Z4159,Z980⟩,⟨(R u92 Z1424 92),(R u120 Z2839 120),(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩,⟨⟨(R Z349 u69 69),Z1800,Z3830,(R Z349 u69 69)⟩,⟨Z748,Z2117,(R Z4056 u27 27),Z748⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2537,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1493 85),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1546,Z3328,(R u65 Z23 65)⟩,⟨(R u12 Z475 12),(R u101 (R Z1904 u69 69) 101),(R Z3958 u60 60),(R u12 Z475 12)⟩,⟨Z812,Z2223,Z4100,Z812⟩,⟨(R u120 Z1221 120),Z2677,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z115 65),(R u92 Z1649 92),Z3509,(R u65 Z115 65)⟩,⟨(R (R u12 Z586 12) u28 28),(R u101 Z1999 101),Z3999,(R (R u12 Z586 12) u28 28)⟩,⟨Z898,(R u101 Z2316 101),(R Z4131 u43 43),Z898⟩,⟨(R (R Z1314 u28 28) u58 58),Z2753,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z247,Z1754,Z3665,Z247⟩,⟨(R Z670 u69 69),(R u120 Z2053 120),Z4038,(R Z670 u69 69)⟩,⟨Z989,Z2421,Z989,Z989⟩,⟨(R u92 Z1433 92),(R u120 Z2888 120),(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨Z378,Z1813,Z3868,Z378⟩,⟨Z773,(R (R Z2141 u41 41) u58 58),(R Z4063 u27 27),Z773⟩,⟨(R u85 Z1109 85),(R Z2588 u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1507,(R u121 Z3138 121),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1580,Z3372,(R u65 Z31 65)⟩,⟨Z503,(R u101 Z1937 101),Z3981,Z503⟩,⟨Z819,Z2250,(R Z4111 u60 60),Z819⟩,⟨(R u120 Z1227 120),Z2681,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1698 65) 101),Z3521,(R u65 Z127 65)⟩,⟨(R (R u12 Z591 12) u28 28),Z2029,Z4008,(R (R u12 Z591 12) u28 28)⟩,⟨Z930,Z2335,Z4139,Z930⟩,⟨(R u92 Z1328 92),(R u120 Z2791 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨Z286,Z1760,Z3715,Z286⟩,⟨Z697,(R u120 Z2057 120),Z4042,Z697⟩,⟨(R u92 Z1020 92),Z2457,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R (R u120 Z2910 120) u128 128),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1844,Z3881,(R u65 Z434 65)⟩,⟨Z779,(R (R Z2168 u110 110) u122 122),Z4070,Z779⟩,⟨(R u85 Z1156 85),Z2630,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1518,(R (R (R Z3205 u110 110) u122 122) u128 128),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1603 u127 127),Z3436,(R u65 Z65 65)⟩,⟨(R u12 Z513 12),(R u37 Z1959 37),(R Z3986 u27 27),(R u12 Z513 12)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2255,(R Z4117 u51 51),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1271 121),(R u120 Z2690 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u12 Z150 12),Z1724,Z3569,(R u12 Z150 12)⟩,⟨Z622,(R u120 Z2045 120),Z4017,Z622⟩,⟨Z967,Z2346,(R (R Z4151 u51 51) u60 60),Z967⟩,⟨(R u92 Z1375 92),(R u120 Z2795 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨Z305,Z1796,Z3780,Z305⟩,⟨(R Z722 u110 110),(R u121 Z2102 121),(R Z4050 u27 27),(R Z722 u110 110)⟩,⟨(R u85 Z1062 85),(R (R Z2485 u110 110) u128 128),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u85 Z1481 85),(R u121 Z2941 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z449 65),Z1866,(R Z3911 u51 51),(R u65 Z449 65)⟩,⟨(R u12 Z788 12),Z2203,(R Z4076 u60 60),(R u12 Z788 12)⟩,⟨(R u85 Z1171 85),(R Z2642 u123 123),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1533,(R u64 (R u63 Z3267 63) 64),Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1542,Z3322,(R u65 Z19 65)⟩,⟨(R u12 Z471 12),(R u101 Z1891 101),Z3950,(R u12 Z471 12)⟩,⟨(R u12 Z796 12),(R Z2220 u123 123),(R Z4090 u51 51),(R u12 Z796 12)⟩,⟨Z1216,(R u120 Z2674 120),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1643 92),Z3460,(R u65 Z71 65)⟩,⟨Z557,(R u101 Z1996 101),Z3996,Z557⟩,⟨Z883,Z2266,(R (R Z4126 u43 43) u51 51),Z883⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z161 12),Z1751,Z3660,(R u12 Z161 12)⟩,⟨Z663,Z2050,(R Z4027 u51 51),Z663⟩,⟨Z982,Z2409,(R Z4165 u60 60),Z982⟩,⟨(R u92 Z1425 92),(R u120 Z2842 120),(R u92 Z1425 92),(R u92 Z1425 92)⟩⟩,⟨⟨(R Z352 u69 69),Z1801,Z3854,(R Z352 u69 69)⟩,⟨Z749,(R (R Z2138 u41 41) u58 58),(R Z4057 u27 27),Z749⟩,⟨(R u85 Z1104 85),Z2541,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1496,(R u92 Z3098 92),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1547,Z3334,(R u65 Z25 65)⟩,⟨Z478,(R u101 Z1932 101),Z3970,Z478⟩,⟨Z813,(R u12 Z2236 12),(R Z4104 u43 43),Z813⟩,⟨Z1222,(R u120 Z2678 120),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z116 65),(R Z1656 u128 128),Z3510,(R u65 Z116 65)⟩,⟨(R (R u12 Z588 12) u28 28),(R u101 Z2000 101),Z4000,(R (R u12 Z588 12) u28 28)⟩,⟨Z922,(R u101 Z2320 101),Z4133,Z922⟩,⟨(R u92 Z1315 92),Z2770,(R u92 Z1315 92),(R u92 Z1315 92)⟩⟩,⟨⟨Z258,Z1755,Z3668,Z258⟩,⟨Z671,(R u120 Z2054 120),Z4039,Z671⟩,⟨(R Z1013 u28 28),Z2426,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u92 Z1435 92),(R u120 Z2897 120),(R u92 Z1435 92),(R u92 Z1435 92)⟩⟩,⟨⟨Z402,Z1814,Z3874,Z402⟩,⟨Z775,(R (R Z2164 u110 110) u122 122),Z4067,Z775⟩,⟨(R u85 Z1111 85),(R Z2589 u122 122),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1511,(R u121 Z3150 121),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1584,Z3395,(R u65 Z32 65)⟩,⟨Z505,(R u101 Z1938 101),Z3983,Z505⟩,⟨Z823,Z2251,(R Z4114 u43 43),Z823⟩,⟨(R u120 Z1228 120),(R u120 Z2684 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1703 65) 101),Z3524,(R u65 Z129 65)⟩,⟨Z618,(R Z2035 u56 56),(R Z4011 u60 60),Z618⟩,⟨Z932,Z2336,(R Z4141 u51 51),Z932⟩,⟨(R Z1339 u122 122),(R u120 Z2792 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z287,Z1761,Z3756,Z287⟩,⟨Z700,(R u121 Z2093 121),(R Z4043 u51 51),Z700⟩,⟨(R u92 Z1024 92),Z2470,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u92 (R Z1444 u76 76) 92),(R (R u120 Z2911 120) u128 128),(R u92 (R Z1444 u76 76) 92),(R u92 (R Z1444 u76 76) 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1847,Z3897,(R u65 Z440 65)⟩,⟨(R u12 Z782 12),(R (R Z2169 u110 110) u122 122),Z4071,(R u12 Z782 12)⟩,⟨(R u85 Z1167 85),Z2636,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1519,(R (R Z3206 u122 122) u128 128),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1606,Z3437,(R u65 Z67 65)⟩,⟨(R u12 Z517 12),(R u101 Z1985 101),Z3987,(R u12 Z517 12)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2257,Z4119,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1274 121),(R u120 Z2691 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u12 Z156 12),Z1726,Z3570,(R u12 Z156 12)⟩,⟨Z647,Z2046,(R Z4018 u27 27),Z647⟩,⟨Z969,Z2347,(R Z4152 u51 51),Z969⟩,⟨(R Z1393 u123 123),Z2796,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z308,Z1797,Z3783,Z308⟩,⟨(R Z723 u110 110),(R u121 Z2106 121),(R Z4053 u27 27),(R Z723 u110 110)⟩,⟨(R u85 Z1066 85),(R Z2486 u128 128),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u85 Z1482 85),(R u121 Z2942 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1869,(R Z3915 u60 60),(R u65 Z450 65)⟩,⟨(R u12 Z789 12),Z2207,Z4077,(R u12 Z789 12)⟩,⟨Z1188,(R Z2644 u123 123),Z1188,Z1188⟩,⟨Z1536,(R u64 (R u63 Z3268 63) 64),Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1544,Z3325,(R u65 Z21 65)⟩,⟨(R u12 Z472 12),(R u101 Z1895 101),(R Z3951 u43 43),(R u12 Z472 12)⟩,⟨Z806,(R Z2221 u123 123),(R Z4097 u60 60),Z806⟩,⟨(R u120 Z1217 120),Z2675,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1644 92),Z3462,(R u1 Z103 1)⟩,⟨Z558,(R u101 Z1997 101),(R Z3997 u43 43),Z558⟩,⟨Z894,(R Z2273 u76 76),(R Z4127 u43 43),Z894⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z177,Z1752,Z3661,Z177⟩,⟨(R Z665 u69 69),(R u120 Z2051 120),(R Z4031 u60 60),(R Z665 u69 69)⟩,⟨Z983,Z2413,Z983,Z983⟩,⟨(R u92 Z1427 92),Z2851,(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩,⟨⟨Z353,Z1808,Z3861,Z353⟩,⟨Z751,(R Z2139 u41 41),(R (R Z4058 u27 27) u51 51),Z751⟩,⟨(R u85 Z1107 85),(R (R Z2562 u49 49) u58 58),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1500,(R (R (R Z3099 u122 122) u123 123) u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z1563 63),Z3337,(R u65 Z26 65)⟩,⟨Z492,(R u101 Z1934 101),(R Z3974 u51 51),Z492⟩,⟨Z817,(R u12 Z2238 12),Z4105,Z817⟩,⟨(R u120 Z1223 120),(R u120 Z2679 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1672 1) 37),Z3512,(R u65 Z118 65)⟩,⟨(R (R u12 Z589 12) u28 28),Z2016,Z4001,(R (R u12 Z589 12) u28 28)⟩,⟨Z927,(R u101 Z2322 101),(R Z4134 u51 51),Z927⟩,⟨(R u92 Z1325 92),(R Z2776 u56 56),(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨Z262,Z1757,Z3690,Z262⟩,⟨Z692,Z2055,(R Z4040 u43 43),Z692⟩,⟨(R Z1014 u28 28),(R Z2432 u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u92 Z1438 92),(R (R u120 Z2907 120) u128 128),(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩,⟨⟨Z403,Z1818,Z3875,Z403⟩,⟨Z777,(R (R Z2166 u110 110) u122 122),Z4068,Z777⟩,⟨(R u21 Z1130 21),(R Z2591 u122 122),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1512,Z3158,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1585,Z3432,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z506 u76 76),(R Z1957 u110 110),Z3984,(R Z506 u76 76)⟩,⟨(R Z824 u76 76),Z2252,Z4115,(R Z824 u76 76)⟩,⟨Z1229,(R u120 Z2685 120),Z1229,Z1229⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1704 65) 101),Z3564,(R u65 Z130 65)⟩,⟨Z619,Z2042,(R Z4012 u60 60),Z619⟩,⟨Z936,Z2341,(R Z4145 u60 60),Z936⟩,⟨(R u92 Z1369 92),(R u120 Z2793 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩,⟨⟨Z288,Z1763,Z3763,Z288⟩,⟨Z709,(R u121 Z2096 121),(R Z4047 u60 60),Z709⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2482 u110 110) u128 128),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 (R Z1446 u76 76) 92),(R u121 Z2939 121),(R u92 (R Z1446 u76 76) 92),(R u92 (R Z1446 u76 76) 92)⟩⟩,⟨⟨(R u65 Z441 65),Z1850,Z3907,(R u65 Z441 65)⟩,⟨(R u12 Z783 12),Z2198,(R Z4072 u51 51),(R u12 Z783 12)⟩,⟨(R u85 Z1168 85),Z2639,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1529,(R (R (R Z3207 u110 110) u122 122) u128 128),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1627 u28 28),Z3439,(R u65 Z68 65)⟩,⟨Z551,(R u101 Z1986 101),Z3992,Z551⟩,⟨(R u85 (R u65 Z868 65) 85),Z2260,(R Z4121 u60 60),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1282,(R u120 Z2692 120),Z1282,Z1282⟩⟩,⟨⟨(R u12 Z158 12),Z1728,Z3615,(R u12 Z158 12)⟩,⟨Z648,(R u120 Z2047 120),Z4019,Z648⟩,⟨Z971,Z2348,(R Z4156 u60 60),Z971⟩,⟨(R u92 Z1421 92),Z2797,(R u92 Z1421 92),(R u92 Z1421 92)⟩⟩,⟨⟨Z332,Z1798,Z3810,Z332⟩,⟨Z735,(R u121 Z2109 121),(R Z4054 u27 27),Z735⟩,⟨(R u85 Z1068 85),(R (R Z2487 u110 110) u128 128),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R u85 Z1488 85),(R u121 Z2943 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z455,Z1870,Z3944,Z455⟩,⟨(R u12 Z790 12),Z2214,Z4082,(R u12 Z790 12)⟩,⟨Z1194,(R Z2646 u123 123),Z1194,Z1194⟩,⟨Z1539,(R u64 (R u63 Z3274 63) 64),Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1545,Z3327,(R u65 Z22 65)⟩,⟨(R u12 Z474 12),(R u101 Z1898 101),Z3953,(R u12 Z474 12)⟩,⟨Z807,(R Z2222 u123 123),(R Z4098 u60 60),Z807⟩,⟨(R u120 Z1218 120),Z2676,(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R u1 Z104 1),Z1646,Z3500,(R u1 Z104 1)⟩,⟨(R Z559 u76 76),(R u101 Z1998 101),(R Z3998 u43 43),(R Z559 u76 76)⟩,⟨Z897,(R u101 Z2313 101),(R (R Z4130 u43 43) u60 60),Z897⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 (R u85 Z2746 85) 101),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z180,Z1753,Z3663,Z180⟩,⟨(R Z668 u69 69),Z2052,Z4035,(R Z668 u69 69)⟩,⟨Z985,Z2415,Z985,Z985⟩,⟨(R u92 Z1429 92),(R Z2858 u127 127),(R u92 Z1429 92),(R u92 Z1429 92)⟩⟩,⟨⟨Z369,Z1811,Z3866,Z369⟩,⟨Z771,(R (R Z2140 u41 41) u58 58),(R (R Z4062 u27 27) u60 60),Z771⟩,⟨(R u85 Z1108 85),(R (R Z2565 u49 49) u58 58),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1501,(R u121 Z3137 121),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z1573 63),Z3339,(R u65 Z27 65)⟩,⟨Z495,(R u101 Z1935 101),(R Z3978 u60 60),Z495⟩,⟨Z818,(R u12 Z2241 12),(R Z4107 u51 51),Z818⟩,⟨(R u120 Z1224 120),(R u120 Z2680 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1692 65) 101),Z3517,(R u65 Z126 65)⟩,⟨(R (R u12 Z590 12) u28 28),Z2022,(R Z4004 u51 51),(R (R u12 Z590 12) u28 28)⟩,⟨Z929,(R Z2325 u110 110),(R Z4138 u60 60),Z929⟩,⟨(R u92 Z1326 92),(R u120 Z2790 120),(R u92 Z1326 92),(R u92 Z1326 92)⟩⟩,⟨⟨(R Z270 u5 5),Z1758,Z3708,(R Z270 u5 5)⟩,⟨Z694,(R u120 Z2056 120),Z4041,Z694⟩,⟨(R Z1015 u28 28),Z2435,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u92 (R Z1441 u76 76) 92),(R (R u120 Z2909 120) u128 128),(R u92 (R Z1441 u76 76) 92),(R u92 (R Z1441 u76 76) 92)⟩⟩,⟨⟨Z405,Z1842,Z3879,Z405⟩,⟨(R u12 Z778 12),(R Z2167 u122 122),(R Z4069 u43 43),(R u12 Z778 12)⟩,⟨(R u21 Z1132 21),(R Z2592 u122 122),(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1517,(R (R Z3183 u58 58) u61 61),Z1517,Z1517⟩⟩⟩,⟨⟨⟨Z61,Z1596,Z3433,Z61⟩,⟨Z512,Z1958,(R Z3985 u27 27),Z512⟩,⟨(R u21 (R u1 Z836 1) 21),Z2254,Z4116,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1265 121),(R u120 Z2686 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z141,Z1712,Z3568,Z141⟩,⟨Z621,(R u120 Z2043 120),Z4014,Z621⟩,⟨(R (R Z962 u27 27) u51 51),Z2342,(R Z4149 u51 51),(R (R Z962 u27 27) u51 51)⟩,⟨(R u92 Z1372 92),(R u120 Z2794 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩⟩,⟨⟨Z300,(R (R Z1791 u43 43) u51 51),Z3764,Z300⟩,⟨(R Z719 u110 110),(R u121 Z2100 121),Z4048,(R Z719 u110 110)⟩,⟨(R u85 Z1060 85),(R (R Z2484 u110 110) u128 128),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2940 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1865,(R Z3908 u43 43),(R u65 Z443 65)⟩,⟨(R u12 Z784 12),Z2201,Z4074,(R u12 Z784 12)⟩,⟨(R u85 Z1170 85),(R Z2641 u123 123),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1530,(R (R (R Z3210 u110 110) u122 122) u128 128),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u92 Z1633 92),Z3452,(R u65 Z69 65)⟩,⟨Z554,(R u101 Z1988 101),Z3993,Z554⟩,⟨(R u85 (R u65 Z873 65) 85),Z2261,(R Z4124 u43 43),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1288,(R u37 (R u21 Z2710 21) 37),Z1288,Z1288⟩⟩,⟨⟨(R u12 Z159 12),Z1749,Z3616,(R u12 Z159 12)⟩,⟨Z654,Z2048,(R Z4024 u43 43),Z654⟩,⟨Z979,(R u63 Z2392 63),(R Z4157 u60 60),Z979⟩,⟨(R u92 Z1422 92),(R u120 Z2838 120),(R u92 Z1422 92),(R u92 Z1422 92)⟩⟩,⟨⟨Z334,Z1799,Z3816,Z334⟩,⟨Z747,Z2112,(R (R Z4055 u27 27) u43 43),Z747⟩,⟨(R u85 Z1069 85),(R u121 Z2516 121),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u85 Z1490 85),(R u121 Z2944 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z459,(R u37 (R Z1888 u5 5) 37),Z3946,Z459⟩,⟨(R u12 Z794 12),(R Z2217 u123 123),(R Z4083 u43 43),(R u12 Z794 12)⟩,⟨Z1199,Z2647,Z1199,Z1199⟩,⟨Z1540,Z3319,Z1540,Z1540⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2665302 ok2665302)
