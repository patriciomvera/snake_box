import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2722816 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1044931881915957412) (lf 136903762026697) (lf 126454038577176)) (node (lf 17043571204103) (lf 103366241173652) (lf 131407143297191) (lf 136353669906516)) (node (lf 100615582834823) (lf 869299194305052832) (lf 1859795) (lf 100615582834823)) (node (lf 1318945) (lf 15906611405) (lf 3244331) (lf 1318945))) (node (node (lf 13221666949) (lf 12684992653) (lf 14832853205) (lf 10604232734)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 15638257893) (lf 138553901154406)) (node (lf 1261021641035644936) (lf 112713432342661) (lf 2040040) (lf 1261021641035644936)) (node (lf 106113677910161) (lf 14027448465) (lf 3244363) (lf 106113677910161))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 14967070879) (lf 12214362166)) (node (lf 46731190542357) (lf 106115557138589) (lf 1925347) (lf 46731190542357)) (node (lf 102815008792731) (lf 127008023060679) (lf 8523849793) (lf 102815008792731)) (node (lf 99517413531813) (lf 1744981) (lf 3342701) (lf 99517413531813))) (node (node (lf 7379454313395251101828) (lf 11879653521) (lf 15504023779) (lf 15436636262)) (node (lf 117110136283269) (lf 106115691405495) (lf 16040911023) (lf 117110136283269)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 3457297) (lf 6936696433977169445004)) (node (lf 88859811120685952352403462) (lf 999917878962176150) (lf 117657408552976) (lf 88859811120685952352403462)))) (node (node (node (lf 1204359) (lf 1433773) (lf 16711884953) (lf 10201579544)) (node (lf 96217938927759) (lf 1499191) (lf 1071984270166769830) (lf 126458199326806)) (node (lf 118208171532435) (lf 1614019) (lf 1040505) (lf 118208171532435)) (node (lf 18144022437905) (lf 5436465223) (lf 3473717) (lf 18144022437905))) (node (node (lf 4765048839) (lf 1433647) (lf 139103053766813) (lf 13087604776)) (node (lf 1812127763) (lf 68723570860085) (lf 16712016101) (lf 1032299)) (node (lf 88520954929289) (lf 125908377247941) (lf 16980599003) (lf 88520954929289)) (node (lf 10805813401) (lf 114912724066449) (lf 3391829) (lf 10805813401))) (node (node (lf 40133852274697) (lf 35737416572945) (lf 122610245099679) (lf 138550679928886)) (node (lf 99516071190675) (lf 139101174472861) (lf 13429788191944845393964) (lf 99516071190675)) (node (lf 120409073868947) (lf 118211393151111) (lf 3162371) (lf 120409073868947)) (node (lf 125906229469349) (lf 1531274456545656852) (lf 3187075) (lf 125906229469349))) (node (node (lf 24740957921293) (lf 12550840499) (lf 59930162274341) (lf 16912449603)) (node (lf 7822230218758660702340) (lf 106115691307167) (lf 16040960209) (lf 7822230218758660702340)) (node (lf 8117414157133615890572) (lf 1679555) (lf 3490073) (lf 8117414157133615890572)) (node (lf 127005875314855) (lf 14564384981) (lf 9664708624) (lf 127005875314855)))) (node (node (node (lf 78582687194285503361908741) (lf 7315234829) (lf 14698569883) (lf 117658213859356)) (node (lf 113811198828687) (lf 104465887019158) (lf 57731273498665) (lf 138552827412566)) (node (lf 118209782210711) (lf 1613893) (lf 1040487) (lf 118209782210711)) (node (lf 35736342732825) (lf 16040714439) (lf 3408193) (lf 35736342732825))) (node (node (lf 13355786375) (lf 12819243183) (lf 16980353229) (lf 11275321384)) (node (lf 10403111059) (lf 68723570810909) (lf 128108474212521) (lf 16912466044)) (node (lf 972865490711134356) (lf 7822338331541218279556) (lf 1711436585126035516) (lf 972865490711134356)) (node (lf 12953329817) (lf 1712329) (lf 3539285) (lf 12953329817))) (node (node (lf 110511187370119) (lf 12953460911) (lf 14966988961) (lf 126456722931776)) (node (lf 117110136283283) (lf 139100905906333) (lf 16980484301) (lf 117110136283283)) (node (lf 981886983818403986) (lf 1646665) (lf 3252619) (lf 981886983818403986)) (node (lf 125906229436549) (lf 990910679573217428) (lf 3441021) (lf 125906229436549))) (node (node (lf 95118293082253) (lf 1482805) (lf 130307766132901) (lf 117661166649416)) (node (lf 17044108140563) (lf 1581121) (lf 130857723297968) (lf 17044108140563)) (node (lf 86441664369572614550798358) (lf 1794243) (lf 3522845) (lf 86441664369572614550798358)) (node (lf 819750800968704134) (lf 16711885015) (lf 98966247473176) (lf 819750800968704134)))) (node (node (node (lf 13221568645) (lf 15906250925) (lf 51133398294557) (lf 13087522846)) (node (lf 44533509398541) (lf 12819341499) (lf 66527500738633) (lf 138553766936676)) (node (lf 1253401) (lf 55531042086981) (lf 843831) (lf 1253401)) (node (lf 106113677910173) (lf 1712209) (lf 3408201) (lf 106113677910173))) (node (node (lf 11208417415) (lf 16040452263) (lf 139103053717661) (lf 125356405981236)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 9150634525732254580904) (lf 7748434236364146507923)) (node (lf 17044376608787) (lf 56630687899719) (lf 139105000063164) (lf 17044376608787)) (node (lf 1351717) (lf 14698586323) (lf 3457381) (lf 1351717))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 122060556402848) (lf 14228676692)) (node (lf 117110136316053) (lf 69823350956087) (lf 139104127590573) (lf 117110136316053)) (node (lf 85837127663781805736280084) (lf 12101532530700077006856) (lf 3457285) (lf 85837127663781805736280084)) (node (lf 1026919682631049348) (lf 1761367) (lf 85771570872336) (lf 1026919682631049348))) (node (node (lf 918828891648401540) (lf 1387141674136010772) (lf 1062975421309026468) (lf 138551887888456)) (node (lf 118207768879251) (lf 106115557105825) (lf 129757943038128) (lf 118207768879251)) (node (lf 87421577519247) (lf 15906513101) (lf 3211559) (lf 87421577519247)) (node (lf 10920940888539839889416) (lf 136903762043033) (lf 109961363914776) (lf 10920940888539839889416))))) (node (node (node (node (lf 1106053) (lf 1044931881915957384) (lf 119311307448473) (lf 15771828248)) (node (lf 25840603766799) (lf 99517749035156) (lf 1071984270166999238) (lf 138552693194836)) (node (lf 118207768879239) (lf 106115624206496) (lf 1859763) (lf 118207768879239)) (node (lf 18144022470681) (lf 15906480269) (lf 3309867) (lf 18144022470681))) (node (node (lf 13221798021) (lf 15906349229) (lf 16980353243) (lf 14362001443)) (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 16712016103) (lf 15436071014)) (node (lf 1261025489527685128) (lf 125908377215173) (lf 2040024) (lf 1261025489527685128)) (node (lf 10805829777) (lf 14027448465) (lf 3293515) (lf 10805829777))) (node (node (lf 40133852209159) (lf 1450033) (lf 14967038159) (lf 13087719478)) (node (lf 46730922074117) (lf 139101174472885) (lf 1941613) (lf 46730922074117)) (node (lf 120407194837147) (lf 118210990497927) (lf 8523817025) (lf 120407194837147)) (node (lf 95119098552453) (lf 186923151433796) (lf 3482023) (lf 95119098552453))) (node (node (lf 7379454317793297612932) (lf 12953460881) (lf 1053968771944571074) (lf 1925187)) (node (lf 6641530511650192507012) (lf 106115691405471) (lf 16040714415) (lf 6641530511650192507012)) (node (lf 8117414157133615939732) (lf 8560262142083443753096) (lf 3375385) (lf 8117414157133615939732)) (node (lf 100617059377319) (lf 972895731106496662) (lf 125353990062096) (lf 100617059377319)))) (node (node (node (lf 1597575) (lf 1532077) (lf 9150562459341049888920) (lf 86871887822876)) (node (lf 113810124972175) (lf 105015642841239) (lf 1071983720075411622) (lf 14362173526)) (node (lf 118209782145171) (lf 1630403) (lf 991335) (lf 118209782145171)) (node (lf 35736342749209) (lf 14027448519) (lf 3506485) (lf 35736342749209))) (node (node (lf 9597689991) (lf 3288719399) (lf 14832804045) (lf 117659019165736)) (node (lf 10134659219) (lf 35738221977645) (lf 15638241481) (lf 1925246)) (node (lf 119307280507017) (lf 117111747289221) (lf 16980598971) (lf 119307280507017)) (node (lf 10805813393) (lf 1712333) (lf 3424597) (lf 10805813393))) (node (node (lf 40134926016521) (lf 106114751783081) (lf 14967087313) (lf 12214845494)) (node (lf 117108257235091) (lf 103915996946589) (lf 16980484325) (lf 117108257235091)) (node (lf 837756402579759250) (lf 127008023044231) (lf 3187075) (lf 837756402579759250)) (node (lf 125905424130181) (lf 121510599237781) (lf 3219847) (lf 125905424130181))) (node (node (lf 42333143965709) (lf 12148170899) (lf 1603340847951945796) (lf 16913031292)) (node (lf 7822230220957683957892) (lf 105015911309471) (lf 15906709713) (lf 7822230220957683957892)) (node (lf 1302559) (lf 1794253) (lf 3522841) (lf 1302559)) (node (lf 127004935774343) (lf 119311441764553) (lf 85772107743256) (lf 127004935774343)))) (node (node (node (lf 9463472261) (lf 11879686309) (lf 9224371956933029675162) (lf 136349911810076)) (node (lf 783713206245908614) (lf 100617260679318) (lf 66527500755017) (lf 14362329174)) (node (lf 118209782145159) (lf 55530505183301) (lf 1040471) (lf 118209782145159)) (node (lf 35736342732817) (lf 13893165199) (lf 3440961) (lf 35736342732817))) (node (node (lf 10134610055) (lf 16040468655) (lf 14832738461) (lf 13087703092)) (node (lf 14161207443) (lf 106115557187765) (lf 16712016073) (lf 14161207443)) (node (lf 972865490711134344) (lf 8412634141899923931268) (lf 139105067180253) (lf 972865490711134344)) (node (lf 12953329809) (lf 14027399313) (lf 3318163) (lf 12953329809))) (node (node (lf 110512261111943) (lf 11879702673) (lf 14832836769) (lf 136352327729216)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 16980484269) (lf 99516339658901)) (node (lf 981886983952621714) (lf 12101532530700077023300) (lf 3293443) (lf 981886983952621714)) (node (lf 810742502202318980) (lf 972894631594852500) (lf 3383707) (lf 810742502202318980))) (node (node (lf 112710479126669) (lf 169328817643556) (lf 1062977070778040516) (lf 125357748158536)) (node (lf 17044108140551) (lf 11806208975238779502624) (lf 1071986469257216176) (lf 17044108140551)) (node (lf 86441664369572614550798350) (lf 1053962173398220994) (lf 3359007) (lf 86441664369572614550798350)) (node (lf 1035923583082487942) (lf 14564384921) (lf 105563317338136) (lf 1035923583082487942)))) (node (node (node (lf 10000375941) (lf 12684992677) (lf 68725718556749) (lf 117658348077086)) (node (lf 82209907429036952849072136) (lf 12685107355) (lf 66527500738601) (lf 15301853284)) (node (lf 10330320810210796666888) (lf 55531042021381) (lf 712759) (lf 10330320810210796666888)) (node (lf 10805829789) (lf 1513254010252525584) (lf 3457353) (lf 10805829789))) (node (node (lf 13355901063) (lf 12819226767) (lf 139103053652125) (lf 136351522422836)) (node (lf 1220629) (lf 139100906021045) (lf 893035) (lf 1220629)) (node (lf 32437673631771) (lf 56629748359175) (lf 139104999932092) (lf 32437673631771)) (node (lf 29140078370853) (lf 14295916691) (lf 3539301) (lf 29140078370853))) (node (node (lf 110512261111941) (lf 12953460909) (lf 122060556337312) (lf 14362001475)) (node (lf 99516339626117) (lf 69823350956063) (lf 139104127393965) (lf 99516339626117)) (node (lf 85837127663781805736230924) (lf 114912455614661) (lf 3514795) (lf 85837127663781805736230924)) (node (lf 1368103) (lf 122610110881943) (lf 86871082516496) (lf 1368103))) (node (node (lf 918828892453732493) (lf 1387141674136010772) (lf 1062977070777794724) (lf 13422805064)) (node (lf 87421443301511) (lf 869299194305052832) (lf 2056419) (lf 87421443301511)) (node (lf 8191075032088930599054) (lf 14832738501) (lf 3408169) (lf 8191075032088930599054)) (node (lf 10920940892388331929608) (lf 14564368585) (lf 116558433779736) (lf 10920940892388331929608))))) (node (node (node (node (lf 1204357) (lf 1044931881915941000) (lf 16711885001) (lf 136349643374616)) (node (lf 87420906365063) (lf 846776247694688404) (lf 1071984270166999206) (lf 14228111444)) (node (lf 118209782161559) (lf 106115489988768) (lf 1728691) (lf 118209782161559)) (node (lf 18144022470673) (lf 8707854109071898083468) (lf 3391797) (lf 18144022470673))) (node (node (lf 7231862348606289805445) (lf 15906218125) (lf 14832853149) (lf 16643981347)) (node (lf 7674638256168252850312) (lf 1548349) (lf 15638257865) (lf 16643981419)) (node (lf 1261025489527668744) (lf 117111478853765) (lf 16712007896) (lf 1261025489527668744)) (node (lf 12953329823) (lf 14027432137) (lf 3342667) (lf 12953329823))) (node (node (lf 40133852209157) (lf 26941189333009) (lf 14967038111) (lf 117659958689846)) (node (lf 46732801155093) (lf 106115557073053) (lf 68726792429645) (lf 46732801155093)) (node (lf 120409073885339) (lf 127007083520135) (lf 8389599297) (lf 120409073885339)) (node (lf 125905692598437) (lf 186923151433748) (lf 3252619) (lf 125905692598437))) (node (node (lf 1155085) (lf 7084346957107568115856) (lf 1876069) (lf 16643981379)) (node (lf 7822122132367603810436) (lf 106115691372719) (lf 1076488969238724782) (lf 7822122132367603810436)) (node (lf 8117414157133615939724) (lf 12175328519692063703106) (lf 3408153) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 999917878962077846) (lf 126453501706256) (lf 127005338443943)))) (node (node (node (lf 1597587) (lf 1532079) (lf 14967087323) (lf 98966515908636)) (node (lf 113811198713999) (lf 105015642742935) (lf 1908841) (lf 15772336214)) (node (lf 100615985488007) (lf 1728707) (lf 991319) (lf 100615985488007)) (node (lf 35736342749201) (lf 14966989007) (lf 3522869) (lf 35736342749201))) (node (node (lf 10134560903) (lf 3288719375) (lf 16980353237) (lf 136350717116456)) (node (lf 12013707411) (lf 35738221977629) (lf 15638241449) (lf 138555109113976)) (node (lf 119307280490633) (lf 125907840311429) (lf 16846119099) (lf 119307280490633)) (node (lf 12953329821) (lf 14027432081) (lf 3473749) (lf 12953329821))) (node (node (lf 40134926082057) (lf 11879702697) (lf 14967087265) (lf 12885450816)) (node (lf 99516339626131) (lf 139100905971885) (lf 15906676941) (lf 99516339626131)) (node (lf 981871590655615122) (lf 7896134315035445444742) (lf 3195139) (lf 981871590655615122)) (node (lf 99517413499013) (lf 119311307415701) (lf 3391869) (lf 99517413499013))) (node (node (lf 9887797121270329483268) (lf 12550856883) (lf 1603340847951945764) (lf 1032259)) (node (lf 7822230220957885309060) (lf 105015642808479) (lf 15906513073) (lf 7822230220957885309060)) (node (lf 17044242358287) (lf 1695939) (lf 3391773) (lf 17044242358287)) (node (lf 127005875364007) (lf 119311441764505) (lf 86871619387416) (lf 127005875364007)))) (node (node (node (lf 10000343173) (lf 12685025453) (lf 1810525) (lf 138548935098396)) (node (lf 927837190414786694) (lf 104465886920854) (lf 66527500754985) (lf 15772450916)) (node (lf 6715326495144419672198) (lf 55531042054213) (lf 1040439) (lf 6715326495144419672198)) (node (lf 35736342700049) (lf 16040714383) (lf 3547567) (lf 35736342700049))) (node (node (lf 11208351879) (lf 12819226791) (lf 16980353181) (lf 109963242962996)) (node (lf 12013756563) (lf 106115557187741) (lf 16712016041) (lf 12013756563)) (node (lf 972865490711117960) (lf 8412670172895966150788) (lf 139104127525053) (lf 972865490711117960)) (node (lf 7084274890716363292816) (lf 1712273) (lf 3514795) (lf 7084274890716363292816))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 14832771233) (lf 138551351017536)) (node (lf 99516071190661) (lf 9298010295745849426076) (lf 15906480301) (lf 99516071190661)) (node (lf 1286173) (lf 99135754491495030974873608) (lf 3326211) (lf 1286173)) (node (lf 1026915284316102788) (lf 990909030104334484) (lf 3244417) (lf 1026915284316102788))) (node (node (lf 112711552868493) (lf 169328817643540) (lf 1062977070778040484) (lf 126457259802696)) (node (lf 30238650343447) (lf 106115691421857) (lf 130857723101360) (lf 30238650343447)) (node (lf 86441664369572614550765582) (lf 14027432133) (lf 3408159) (lf 86441664369572614550765582)) (node (lf 1384489) (lf 136903762043081) (lf 10201096216) (lf 1384489)))) (node (node (node (lf 11074117765) (lf 11611185293) (lf 51132995575837) (lf 136350046027806)) (node (lf 97317584773257) (lf 16845873339) (lf 57731139051561) (lf 15772467302)) (node (lf 10330320810210796666888) (lf 117111747322053) (lf 2039929) (lf 10330320810210796666888)) (node (lf 106113677910169) (lf 14027448521) (lf 3539273) (lf 106113677910169))) (node (node (lf 13356032135) (lf 16040583343) (lf 69825364353055) (lf 138550545711156)) (node (lf 46730922074131) (lf 139100906021021) (lf 1941739) (lf 46730922074131)) (node (lf 50029859676187) (lf 98531217821735768159698950) (lf 139104060407996) (lf 50029859676187)) (node (lf 55528894308389) (lf 14698602707) (lf 3178861) (lf 55528894308389))) (node (node (lf 110512261243017) (lf 11879686289) (lf 122060287901856) (lf 14362894422)) (node (lf 117108525670533) (lf 69823216705567) (lf 9298226494919463764140) (lf 117108525670533)) (node (lf 103914654638235) (lf 8560262142083443769540) (lf 3547567) (lf 103914654638235)) (node (lf 56628540153895) (lf 122609976533143) (lf 109960827043856) (lf 56628540153895))) (node (node (lf 918828892453707908) (lf 103915996881045) (lf 1892455) (lf 117661971955796)) (node (lf 100615985504407) (lf 106115624304816) (lf 2056403) (lf 100615985504407)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 3457321) (lf 8191210140627843104918)) (node (lf 10920940892388331913224) (lf 16711885013) (lf 117657945423896) (lf 10920940892388331913224))))) (node (node (node (node (lf 1597573) (lf 10994736881380318609442) (lf 14564270233) (lf 138548666662936)) (node (lf 96216999387271) (lf 103366241058964) (lf 1044962122311188646) (lf 125358687682646)) (node (lf 100615985488019) (lf 581699) (lf 137454121795762) (lf 100615985488019)) (node (lf 35736342749213) (lf 1695823) (lf 3424565) (lf 35736342749213))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 139103053766869) (lf 1032227)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 15638257833) (lf 16644923512)) (node (lf 84122774184073) (lf 125907571875973) (lf 16712007896) (lf 84122774184073)) (node (lf 106113677893785) (lf 14027432137) (lf 3211601) (lf 106113677893785))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 14966972575) (lf 136351656640566)) (node (lf 46732801187861) (lf 139101174472877) (lf 13429720636300764741676) (lf 46732801187861)) (node (lf 120409073901723) (lf 127008023109831) (lf 211114689265784) (lf 120409073901723)) (node (lf 99517145063557) (lf 186922681532436) (lf 3449251) (lf 99517145063557))) (node (node (lf 15944059559941) (lf 12282405043) (lf 59930430971941) (lf 16644595832)) (node (lf 7822230220957885309074) (lf 106115691372703) (lf 16040960233) (lf 7822230220957885309074)) (node (lf 8117414155484147122316) (lf 1695949) (lf 3473689) (lf 8117414155484147122316)) (node (lf 100616656707719) (lf 999917328870719638) (lf 136349106503696) (lf 100616656707719)))) (node (node (node (lf 106662426886276) (lf 128655344124076) (lf 14832853147) (lf 13087506460)) (node (lf 113810124955783) (lf 104465887019174) (lf 57731273498697) (lf 136353804124246)) (node (lf 118208171532423) (lf 1859779) (lf 991287) (lf 118208171532423)) (node (lf 18143888220177) (lf 14966972615) (lf 3350935) (lf 18143888220177))) (node (node (lf 11208302727) (lf 11879702695) (lf 14832803997) (lf 138549740404776)) (node (lf 14161191059) (lf 68723570810925) (lf 136904835899593) (lf 16644030584)) (node (lf 720660063086346376) (lf 125908377182341) (lf 2072701) (lf 720660063086346376)) (node (lf 10805780625) (lf 14027432081) (lf 3490133) (lf 10805780625))) (node (node (lf 92919001325703) (lf 106114751783057) (lf 14967054497) (lf 117660629778496)) (node (lf 117108525670547) (lf 139100905971869) (lf 15906676909) (lf 117108525670547)) (node (lf 981886983952629915) (lf 8486430125394151096454) (lf 3227907) (lf 981886983952629915)) (node (lf 125906229502117) (lf 990910679573217476) (lf 3416479) (lf 125906229502117))) (node (node (lf 86321394720901) (lf 12282388627) (lf 1603338648727093284) (lf 1597566)) (node (lf 1237015) (lf 864796144299262110) (lf 130857723298000) (lf 1237015)) (node (lf 86440483642843358226989070) (lf 1794255) (lf 3490077) (lf 86440483642843358226989070)) (node (lf 127005875298439) (lf 14564384969) (lf 92369177608216) (lf 127005875298439)))) (node (node (node (lf 11074084997) (lf 11879686285) (lf 68725718605909) (lf 10470015004)) (node (lf 927837191354310790) (lf 855784546461073558) (lf 57731273269289) (lf 136354743648356)) (node (lf 7895918115861830975622) (lf 55530236715013) (lf 843863) (lf 7895918115861830975622)) (node (lf 88521357631633) (lf 8781650092566125265038) (lf 3342663) (lf 88521357631633))) (node (node (lf 13355835527) (lf 11745419407) (lf 139103053717709) (lf 117659824472116)) (node (lf 14161240211) (lf 139101174472891) (lf 15638012073) (lf 14161240211)) (node (lf 1269787) (lf 1630279) (lf 139105000063196) (lf 1269787)) (node (lf 319523) (lf 14430150867) (lf 3391845) (lf 319523))) (node (node (lf 110510650499205) (lf 11879686313) (lf 122060556402896) (lf 12885934144)) (node (lf 117108257235077) (lf 35738356211743) (lf 139104127590605) (lf 117108257235077)) (node (lf 85835946946058649289785356) (lf 12101532526851584983048) (lf 3350935) (lf 85835946946058649289785356)) (node (lf 1026919682362613892) (lf 990910679573102740) (lf 83572547584016) (lf 1026919682362613892))) (node (node (lf 774704907479523460) (lf 169328347742228) (lf 1044961022799544484) (lf 136352864600136)) (node (lf 100615582834835) (lf 106115691323553) (lf 130857454665904) (lf 100615582834835)) (node (lf 88521357615255) (lf 14832771277) (lf 3522847) (lf 88521357615255)) (node (lf 10920940892388331929636) (lf 119311441666201) (lf 13087473688) (lf 10920940892388331929636)))) (node (node (node (lf 11074183301) (lf 15906218149) (lf 68725718556701) (lf 138549069316126)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 66527500509225) (lf 136354877866086)) (node (lf 1261025489527685140) (lf 125907840344261) (lf 16712007896) (lf 1261025489527685140)) (node (lf 10805829785) (lf 1712335) (lf 3195211) (lf 10805829785))) (node (node (lf 1122313) (lf 16040452239) (lf 14967070935) (lf 12080627764)) (node (lf 29139004497941) (lf 106115557138605) (lf 1958123) (lf 29139004497941)) (node (lf 87421711769747) (lf 118211393167559) (lf 8523849849) (lf 87421711769747)) (node (lf 55528894341157) (lf 14430134419) (lf 3309933) (lf 55528894341157))) (node (node (lf 7379382255801213173892) (lf 12953460905) (lf 120960776274080) (lf 15302418532)) (node (lf 117110136348821) (lf 69823216607263) (lf 16040911055) (lf 117110136348821)) (node (lf 103914654638229) (lf 7969930299079227113608) (lf 3326221) (lf 103914654638229)) (node (lf 56627600613383) (lf 999917878962176198) (lf 116557896908816) (lf 56627600613383))) (node (node (lf 1171471) (lf 103366241173668) (lf 128108608413863) (lf 15772319828)) (node (lf 118208171548823) (lf 106115624304800) (lf 2056371) (lf 118208171548823)) (node (lf 8191210140627843072142) (lf 13758931085) (lf 3162411) (lf 8191210140627843072142)) (node (lf 792726454291169416) (lf 14564368537) (lf 125354526933016) (lf 792726454291169416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x36c0e682cb050d 0x1ace1338290839b 0x17322dbc5cf0b6d 0x8fc04a45cd8b9e) (w 0x140e28184848d6b 0xf4426580210665 0xee42948537079e 0x110c19f83e48d6f)) (q (w 0x1aee05f82748d73 0x1af6137826d02a1 0x18f631e84cb0c71 0xb8e17182e9041d) (w 0x1642174c5cf0ad9 0xec422b456d8b9e 0x161e2e385868d7f 0x16122d4c5cf0b51))) (q (q (w 0xf8a2b6c2f30ada 0x171c2d546c18682 0x171e22283e08b57 0x9ea361c31d079d) (w 0x161e17985930b0e 0x83a259c4b30a4d 0x97c182425584aa 0x1b161d8845e8b27)) (q (w 0x15ba363c4cb0a79 0x16cc2d1455b8ab6 0x15be10383650b06 0xa02364c1e70525) (w 0xb0c29d46cb84d6 0x1b3e1db83d08d9b 0x1aba368c2cf0a75 0x14ac10746d38a26)))) (q (q (q (w 0x10e621c83d08dab 0x161236bc213041d 0x199c00746d98b9e 0x1b6e268853c8ccf) (w 0x16d42c546dd8876 0x9dc2d7c5af0dbf 0x170c2d646e1878e 0x1b8e23783c70b72)) (q (w 0xa52372c2cf0501 0x11141f246e783c6 0x1bae26584ee8dd3 0x104a376c5050525) (w 0x156c0ab46ef8a52 0x10c422b41578b16 0x160e2c182068de3 0x1392379c4350da1))) (q (q (w 0x186400746f58722 0x1b9613386e48c33 0x69e0d382c90609 0xbee11a822f05f5) (w 0x1bde2c285cf0af5 0x175a296c52d0a0d 0x17142a746f98096 0x83a2e2c0010b02)) (q (w 0x148237dc2bb059a 0x10a420946fd88fe 0x135c23944138286 0xaf4168820e8dff) (w 0x11be0de846e85a3 0x83a2aac5570aa9 0xa0c14082eb0436 0x1b2a2abc2670d66))))) (q (q (q (q (w 0x9b410746cb819a 0x1c0e29485068e03 0x11ca382c2e105fd 0x15742b54707899a) (w 0xb8a384c1250ad7 0x6641828303058a 0x1c3618a83c28e17 0x1742306c0c10c19)) (q (w 0x153c00045ab8b56 0x8bc17e454f8aa2 0xde426e4551846a 0xd5a2e8c4f109ee) (w 0x5040be470f893a 0x14b61de852c8283 0x18e2387c04d0e1d 0xa4231ac635062a))) (q (q (w 0x9fa31cc1ed0e02 0x794107470184ce 0x15762ae858c8e23 0x1c022c6c5c5040d) (w 0x160410345c5839e 0xd5e02683568b03 0x83a2d0c5a106c9 0xae410747138566)) (q (w 0xfc09242b98596 0x1c5e26584748e2b 0x16162c285cf0ac9 0xa022dbc5b70b31) (w 0x86c14045cf803e 0x166e2e1859a8e33 0x314306471b8ace 0x1c6e38d81248c1b)))) (q (q (q (w 0x159238ec4d908e9 0x1524000471f8b52 0x170c2be45498a96 0x47a2bec5670a97) (w 0xf12390c3c50e3e 0x9b415147238e3e 0x4942c282768e4b 0x1ca619784768e4f)) (q (w 0x1b7e2b486df04e9 0xf5a395c25d0145 0xedc1f0472d865e 0x25611b80948e5f) (w 0xf4a389c2bf0e25 0x84c0ea4731876e 0x1cd620f83c48e67 0x148a39bc4a90a41))) (q (q (w 0x84c13f473987e2 0x84e10c853909fe 0x15ba39dc2510605 0x148a39ec13b027a) (w 0x128c290473f87fa 0x82410582ee8e83 0x1400181168e87 0x1d1e22183de8e8b)) (q (w 0x173e13385cf0e01 0x1d261de843f07bd 0x1d2e08583bf07c5 0x199a3a6c315078d) (w 0x113c1f1474f8216 0x11c2ee475187ce 0xb141074753809a 0x96c10742b5856a)))))) (q (q (q (q (q (w 0x1d5612d8304858b 0x14923abc7230239 0x9fa257c405095e 0x1496105826903aa) (w 0x1d6601d803d0525 0x1212202c4050965 0x8d40f9475b88c2 0x1d7628286ed0522)) (q (w 0x9e23afc02f0265 0xb9415a47618562 0x1c123b1c303060a 0x96c128820f056a) (w 0x94438947058ec6 0x1d5615f87548ecb 0x1d9e21883a508bd 0xb8a2d5c5ab0a61))) (q (q (w 0x1da617f830504b6 0x117231ac635078d 0x110c22e476b888a 0x109422c476d873e) (w 0x20c2c6476f887e 0x5d409d81390102 0x16e2040c18502e2 0x5409840838b86)) (q (w 0x8bc18141398266 0xc1412c82e282e3 0xb94162417585fe 0xb1617f830505c2) (w 0x83a2c6c1ed051d 0x114c1f045b985c2 0x1dce1f4872e8ee3 0x1dd600a8017050d)))) (q (q (q (w 0x1dde24f84950ce9 0x9a436bc2310dad 0x1de61828281050e 0x1dee1db80d907a5) (w 0x1cf22aac5550001 0x6140ac815b00d2 0x61621f83e480d3 0x944181823d09e9)) (q (w 0x118425084868efb 0x1e0601782928eff 0x1c4a3c1c1ef0525 0x1e16182830305ca) (w 0xbba3c3c08902fd 0x74414142ef8532 0x8e611c828e8f13 0x99c35982350525))) (q (q (w 0x1e36295820f0f17 0xbbe359878b05dd 0xbba38cc7190505 0x99c140878b0aae) (w 0xec425283608aaf 0x69417183028f1f 0x2400180e48f23 0x1e5601c828e8f27)) (q (w 0x1cea3cbc42d07a1 0xb1c15b820f05ca 0xb1c15b820e8e77 0x1cd606387348f33) (w 0xb56104820d05a9 0xf4a3cdc4610905 0x16542bb479d8032 0x1b4e28686d28aef))))) (q (q (q (q (w 0xb123c7c3450f1d 0x11e23b2c7850eca 0x14e23c2c53709f6 0xa043bc84ff097a) (w 0x1a623bcc2c305fe 0x7523cfc679062a 0x1ad23d0c01d043a 0xd404a46b5872a)) (q (w 0x139625f84e4812b 0x118a1a7c30b069d 0xc2c1a6430f861e 0xcd61848334869b) (w 0xcca198c3090661 0xfbc35c43338612 0x12f625e84dc88c7 0x1dea26ec4bf0de9))) (q (q (w 0x12ec26446b987da 0x131e25d84c68993 0xcf20dbc1b703c1 0xb3410941e1860e) (w 0x5d60d081748427 0x20d0c3710d6d 0x153400043078aa6 0x462ac80108003)) (q (w 0xd92103c57f040d 0x168c1b2433d8b3e 0xd962d283648a9b 0x15822a9c5d30ae5) (w 0x170c00845598b86 0x15862da85688023 0x81a2b4c5950ae1 0x172c00042078b92)))) (q (q (q (w 0xcf62e5833c8003 0x1532183c5b3060d 0x163c2af454d8b66 0xdb61b6800e8abf) (w 0x3a186c30d001d 0xc2c00743098612 0xda61b4800e8617 0x3a1b8c371001d)) (q (w 0x197c00745718c52 0x15fe32c800e8ae7 0x3a2c7c66b001d 0x197400745958cde) (w 0x168e321800e8b3f 0x3a2d2c661001d 0x18cc00745b38bee 0x3e307800e8b6b))) (q (q (w 0xdca006c00d06e5 0x2c1b94007800e 0xdce31c82948017 0x9da0d0c36b0341) (w 0x6f413945c3837a 0x1726028878e84e7 0x172e24f849b0ce5 0x199a139c6d904e5)) (q (w 0x1a9c003800b001a 0x1a6c18a867a8ba7 0xb6c16b864a8bef 0x99c0e3828285af) (w 0x19ec24c869a8c1f 0x18ce2a186b08c53 0x79c18646398a8a 0xe7c22b46438dda))))))) (q (q (q (q (q (q (w 0x93c12c85b88cb3 0xc0a2dcc30505fe 0x1e64127865d85ca 0x7c13f465f8b72) (w 0x149629282690cc3 0xbfc1098231041e 0xf22335c779060a 0x1c6c1ac466f8182)) (q (w 0x1ade38f83c88ce7 0x1b6413a46f5824a 0x14ec10c86d48e37 0xb0c33542198a7a) (w 0x7c10f81d48cd7 0x14ec27f827f0502 0x149414046d58a7a 0x93c107426984d2))) (q (q (w 0x13f41f1424f84b2 0x11241de841284b3 0x42405c44138a52 0x33409f826b077e) (w 0x4441738290827f 0x1126323861d04ce 0x149605e80f1023d 0x14ea3bcc5a90789)) (q (w 0x10dc361477b8a56 0x1e8e07083d08f1f 0xd66026831506b1 0x1aac003800b0b29) (w 0x1e9e08985948f4b 0xa023a7c1130e9d 0xb0430a47a984ce 0xb0c3d447ab8586)))) (q (q (q (w 0x9fc00f81d48f5b 0xb0c38047af8f5a 0x1ece27f853a8f63 0x8c18447b5850a) (w 0x1ee602681248f6f 0x7523ddc1ed052d 0x1eb400f853d09a6 0x15ca3dec2c30f62)) (q (w 0x15ce003800d0016 0x1efe1db83eb0d81 0x1f06092857d03f9 0xa5a3e1c251041d) (w 0x3418547c58222 0x15342df84c68f8f 0x13840f684848a9b 0x1c005859e8b7f))) (q (q (w 0xbf2346c68d001a 0x1d3c1f047c985ca 0xd0c08983e28f97 0x1f3e1a083608f9b) (w 0xe9c2e947d1894a 0xf4c1bd83328fa7 0x1406887d587a2 0x1f6629585388faf)) (q (w 0x1d0c38085cf03a9 0x1eda177c6b305de 0x16a41e347db8016 0x1f7e16787b48fbb) (w 0x1e96355800d0f49 0x48a3f0c2cf0db9 0x1f0a091c1fb0afa 0xd2c1f1457d84b6))))) (q (q (q (q (w 0xcfc1a187c68f87 0x1f8e12980a28f8f 0xc3a3f2c0d10615 0x641ae430f8982) (w 0xcd41ae47e786c2 0x198633082808fd3 0x15c19083a906bd 0xea61fa84b28643)) (q (w 0xfd61a1811307c9 0x28a259c3bf0619 0x16323f5c2530112 0x165c0f047ed85da) (w 0xc4c262846a83c3 0x13161be83328627 0x165e05280130145 0x12123f7c1e3051d))) (q (q (w 0x2c40a946fd8dfa 0xfe61fc85228fe3 0x14ea3f9c39d08b9 0x102429147f5889a) (w 0x1fe626585368fef 0x4cc075800900c1 0xb123fdc1390262 0x41409842c58e76)) (q (w 0x2c00380608e77 0x13e23fec3b50756 0x134c29e47ff899a 0x200e02a81349003) (w 0x201608286ed07c5 0x201e1f0838f069d 0x4d2254c4a90a4d 0x752404c131005a)))) (q (q (q (w 0x11d2405c2830e32 0x120a406c4cf039e 0x118423a46fd8dfa 0x8e611e8238901f) (w 0x1aca408c3b707c5 0x19ba3cac2670f2a 0xedc1e7466f862a 0x123c18a86e29027)) (q (w 0x2056216853c8dc7 0x197a40bc3b109f1 0xb2c2e2465f8366 0x171608988108597) (w 0x2066221839d08ad 0x206e1f783b108b9 0xc1417f829f0dad 0xf3c01083d0903b))) (q (q (w 0x20860d88458903f 0xa1c140826b0f6d 0x209605f811e9047 0x19b2413c5af04e9) (w 0x115a334c6690a7e 0x19b2414c3b107de 0xed422d466d8a86 0x1936336864c9057)) (q (w 0x9d2336c81d050d 0xb2429e481d818e 0x6760ce8130905b 0x1b3a417c2c90a75) (w 0xec43f346cf87da 0x1f9c3f448318682 0xec41f784d10fd3 0xe8422e4833902e)))))) (q (q (q (q (q (w 0xf841c783e2906b 0x171e1f885c6906f 0xf4a41cc19f0261 0xf5a41dc3d106f6) (w 0xec1f0483d8856 0xd241f2483f87be 0x21061d5845e8693 0x1482421c19b08b1)) (q (w 0x13441994845896a 0xfac3c748478996 0xa6c29d478f876e 0x143c32048498296) (w 0x213616185929097 0x2e2427c1b10c99 0x3e4064826b077e 0x1f6626587d884d7))) (q (q (w 0x1bba428c1030691 0x20fc18546ef887e 0xf3c27e853690a7 0x12d625a852690ab) (w 0x190428d87390cb5 0x1b02320c84b0cca 0x1cc053484b877e 0x138c2784857875e)) (q (w 0x12e60fa84b890b3 0x204a367c0d90d9d 0xef41f048138646 0x198c162866890b7) (w 0x1906427864d0c82 0x404028c0510265 0x198e28282908c9b 0x19063fb86410cc9)))) (q (q (q (w 0xa4a334c42d079d 0xc4402484f83d2 0xdf419a4805805e 0x15fa19ac35d0fce) (w 0x19fc0058007001a 0xf841a584b28aff 0x92c12a44b387ca 0x2c00685b284ab)) (q (w 0x1bba301c603000e 0x54233fc423077a 0x60c412429f853e 0x7400981fe8ddf) (w 0x7c00a81fe8027 0x217614f817a904b 0x217e08283f307c9 0x188a361c42b0d85))) (q (q (w 0x188e31387390a26 0x1b22430c10507c5 0x142431346c98226 0x1d6a311c6230c4a) (w 0x11c092462583da 0x1d6e40281328c4f 0xa0a402c42d0d9d 0x73c38e48638a0a)) (q (w 0x219e1be833090cb 0x1b12434c18f0249 0xe3422f46c5880e 0x21ae1728294871b) (w 0x212a02cc0590269 0x8c198484b81f2 0x13441d584f890db 0x6bc1da845c90df))))) (q (q (q (q (w 0xedc1f4879690e3 0x17d632085f490e7 0x212a320c3eb1025 0x101c2e4481387ee) (w 0x68621381a08b93 0x1ff21acc49d06b1 0x1407647fd873e 0xeec3eb40e781ce)) (q (w 0x1f5e1d887fc81db 0x1f6a3fec1c10f61 0x1be42fc47db801a 0x1040fc46f98ea6) (w 0x66c0a9404183be 0x7540b38169000a 0x10a436841df8f42 0xc3c28344298a52))) (q (q (w 0x194428886568da3 0xdf429e484b8946 0x212e425852090eb 0x15ca43bc37b10d9) (w 0xb3429e45738d2a 0xfec22b469589a6 0x3e42ca48798762 0xc075487b8206)) (q (w 0x3843f2487d8012 0x200e06a88028fcb 0x21fe07c80c90261 0x22061ff81b10269) (w 0x192a441c53f0f49 0x221e28488858a1e 0x2226286850f0c89 0x2224323851b0d1d)))) (q (q (q (w 0xe361c684589113 0x222e1d5843308b5 0xf92446c3e90cd1 0x1d22447c02d0062) (w 0xe8400348918682 0x188c0404893875a 0x1cf6311873c8103 0x1522034c62300d1)) (q (w 0x188c00045498c46 0x155631185548003 0xc1a2a7c6230a9d 0x188c2c143078c46) (w 0x160631185808b07 0x15ba103c623040d 0x6f4315456f8c46 0x54c0b346238d0e))) (q (q (w 0x54e002801f003a 0x59e1df810b07c1 0x21d244ac4cb09f1 0x5c100487586f6) (w 0x13fc29b48978406 0x142428586a29133 0x6c41f9845e9137 0x2dc2088150913b)) (q (w 0x546082872e816f 0x1046259834f07c9 0x1cbe104820d05a5 0x227e0f5834b090d) (w 0x207203dc22500f5 0x100c1eb4225855a 0x1bf2192c32501ae 0x6f40fe44038946)))))))) (q (q (q (q (q (q (q (w 0x207608282928dfb 0x482450c5110d55 0x7740fd48a3818a 0x162c2b086ee83bb) (w 0x1bbe0d9845e83f7 0x1aaa201c4030d4d 0x130425f84030a12 0x1d7a201c8a10d3a)) (q (w 0xedc44640398072 0x10b41db881e897f 0x1a7637683e08983 0x11aa353c03d069d) (w 0x31438d46ab8106 0x11ac2db83528ddb 0x1c6e01b834e8b6f 0x9d23afc3150de9))) (q (q (w 0x105c1e1488d854a 0x81c2de43c3862a 0x22861738302840f 0x1cb2416c4351059) (w 0xed427a40dd81ba 0x229625681d88e5b 0x192a3efc4350fbd 0xb0c36a48a78f5a)) (q (w 0x22ae29f86569153 0x7e40fe822b036d 0x1ec400f80e4836f 0x19b40b0422b8f5a) (w 0xb0414387a1035a 0x2252143c40308ca 0x14fc32a466d8956 0x22b61618304912b)))) (q (q (q (w 0x22be0de82ad04f5 0xa5a458c5430c2d 0x100c180821905f6 0x12941d8835c85f7) (w 0x22d62a186089167 0x1e3245bc0d30dc9 0x7bc243478d8806 0xb84172820e9173)) (q (w 0x6da45dc4030522 0x150c44a41b78af2 0x91612285808af3 0xbea2c0c1b11159) (w 0x105c2d042fb8f66 0x91c12244178836 0x187c21a860a848b 0x1ac4453863e848f))) (q (q (w 0x187e27d84728837 0x225623084a108e5 0xb8a107c403041d 0x100c1b942e38806) (w 0x1c2e201870a86e7 0xb422e8c4030ba1 0x100c15c42d18806 0x1c4e20187128573)) (q (w 0x1d8a15ac4030569 0x100c3b447638806 0x1d9620187648ed3 0x5d236bc4030dad) (w 0x100c3c841758806 0x1e6620187988f23 0x155a37dc4030df5 0x100c00345578806))))) (q (q (q (q (w 0x19ae201866a800f 0x8622dcc4030b71 0x100c12742198806 0x2e201800a849f) (w 0x1f5a006c4030019 0x100c2be47d78806 0xb1620182c48afb 0x1f1a382c4030e09)) (q (w 0x100c32f47c78806 0x95620182548cbf 0x1f6a449c4031125 0x100c38847db8806) (w 0x16d600385b48807 0x168a388c79905fd 0x20aa453c007001a 0x342c748ad8346))) (q (q (w 0x3400585a4917b 0x92c15a45a5800e 0x6b40d2860a917f 0x3400585b49183) (w 0x230e15b82548b6b 0x15c6003800d0ae1 0xc1417f82e104a9 0x1e6412a865c918b)) (q (w 0x5fa32ec8c5056e 0x23e07d808f10ba 0x3ee003800b1179 0xa9e15382ab0b05) (w 0x17c2155c1950bb1 0x160e30685eb018e 0x83a42ec39908ad 0x1c0245ec24d04ae)))) (q (q (q (w 0xbac10748c78392 0xb2446248c985da 0x230c45048cb835a 0x34005800e9143) (w 0x86c29e48c3800e 0x33406d85b2919b 0x9bc42740cd8bd6 0x15c60058570919f)) (q (w 0x83a453c00b114d 0xbf43e488d185c2 0x1ff4161825f0f93 0x2356133884e91a7) (w 0x2312467c8cf0b29 0x2342450c1a51142 0x229410148d185ca 0x101c32648a583fe))) (q (q (w 0x2f40618554880f 0x19360d882c48aab 0x235e30388a10be5 0x83a46cc39f08b5) (w 0x187a0a0c8c90282 0x187e3fc84ad0996 0x232e30388cb0bd5 0x236e44b81d90401)) (q (w 0x1d8a46ec1ad0e09 0x16aa3b1c8c5117e 0x16ae39a841f0562 0x199a41cc0fd1071) (w 0x181245fc10d020e 0x121a462c6130182 0x102409848df8eb2 0x30430448e18352)))))) (q (q (q (q (q (w 0x22ec2ab48e38c2e 0x1d8a38cc2670e32 0x4040724763835a 0x1c72072c0ab0006) (w 0x138424241c5838a 0x109621285d291cb 0x239e1d083ad0ba5 0x174a474c3b508bd)) (q (w 0x138c27a48eb888e 0x23b626c820e89c7 0xd92477c37b0661 0x8443343658aaa) (w 0xc12433c47708ea 0x23c60d287910436 0x210a415c1ab1055 0x15043294843886a))) (q (q (w 0x23d62a086ae91e7 0xc2a212c4330849 0x16bc11248f78eb2 0x81e10384c68b5f) (w 0x174a263c5410d59 0xe9c27c48f98756 0x23ee28986b0874f 0xbfa112c6d90449)) (q (w 0x10c42e948c19182 0x134c10748fd8846 0x24061ec888891ff 0x1f22481c8e5041d) (w 0x14f43e4c25f09a6 0x241e0638616920b 0xc1417f82310431 0x6f418a86e09213)))) (q (q (q (w 0x128c28b86a28dc3 0x18f2485c5130a42 0x114c36a463d88ca 0xa4a486c2c30cd6) (w 0x197c3a9490f8156 0x24462ae85c28ea7 0x1b4a489c4050cf5 0x74423b46d39216)) (q (w 0x1e64180490b864e 0x245e0d8866a922b 0x1a60ad806b00d1 0xa3a392c52b0e49) (w 0x1b7c092491991a2 0x2476023891b831e 0x17a336c3b10cd9 0x78c46d491f805a))) (q (q (w 0x24862c2827a91b7 0xbf43ecc7d90af9 0x1ec416181cf11a2 0x1bfe18f86fe9247) (w 0x1e92492c4d109f1 0x129433b492789be 0x13443d249298946 0x11b6248846c9257)) (q (w 0xcdc2db492d8106 0x83a2dbc3990986 0x13ec295892f8b7e 0x203e250880e9263) (w 0x23b2499c0fd0265 0x10ec29b48ed8a56 0x23b429e443b89ae 0xb4a476c2d10a76))))) (q (q (q (q (w 0x233438e42d38532 0x10d4476471d89b2 0x1ee1c1807a919b 0x542448c3ef1121) (w 0xfa4260415187da 0x11be248846e8983 0x23a0eec49503b9 0x19b4419408f8012)) (q (w 0x23e1b7808e892b 0x20ce16784350da9 0x14ec29e852b11fd 0x49247fc2d111db) (w 0x23fa49ac1950092 0x24b42c448ff886a 0x223636c888c925b 0x502475c44111d5))) (q (q (w 0x1a0a0c8c90f0e 0x47a3c3c3a5073a 0x87c0ef411f8322 0x10a429e87b50a56) (w 0x77e21a86f3059e 0xcc226dc4db000d 0x1b92198c35b06ea 0x83a1adc5eb019a)) (q (w 0x14ea372c6fb0ef6 0x6f439346f389f6 0x1dee36c85c28e4f 0xeee06783bb0871) (w 0x28a21cc01f07ad 0x224c04f47b5849e 0x5fa0a1c14302f2 0x15fa045c4470116)))) (q (q (q (w 0x7620bcc4230862 0x24de1008897043e 0x50a49cc231041d 0x9d20a1c06f0336) (w 0xdd419942a7854e 0x24f628a86ae9277 0x140e44c84eb0a05 0xca4005800d0611)) (q (w 0x6b4484493f865e 0x600081b69283 0x27a0dbc2c91281 0xeac4534941810a) (w 0xc3418486689287 0xeac0058007001a 0x1b1422f838d0342 0xdca362c3ff085a))) (q (q (w 0xccc334437391a2 0x1bde37b827a8667 0x1e6429a82f909c5 0x109c1dc83ce928b) (w 0x13c42658936884f 0x19da201c4a70806 0x13d249bc5e70092 0xf524a3c4d3042a)) (q (w 0x1c005830d01c6 0xf5626b893f001a 0x24fa490c9210249 0x187e3fc861f0a52) (w 0x138a4a4c1b10d89 0x252e15b87990afa 0x1eba4a6c0470235 0x23b23d7c2c304ce))))))) (q (q (q (q (q (q (w 0x216410748ed8f32 0x13ec29581c5117a 0x22920e2c4ad0996 0x1b9c25b8745123e) (w 0x197c46888db03c6 0x2166104825f1142 0xcca168c2d10369 0x187a199c42d103e)) (q (w 0x38a0e2c7f9038a 0x13f4199461f8156 0x22f640a853b09a2 0x215246dc4e509e9) (w 0xf56216893f07aa 0x13f421d800b0619 0xf5433483bb01ba 0x15fa06ec42d127e))) (q (q (w 0x1fdc2fd43bb8756 0x10ee34a86e487ab 0x19ea2bfc253041d 0xd5a249c6a30926) (w 0x740e943398672 0x1e6417a87ee86af 0x10b40e245fb8a0a 0x19a6106843a838b)) (q (w 0x1a561db83e907bd 0x13d2331c66307c1 0x22643cc82f90472 0x1a9211cc4d10a7a) (w 0x1e6a372c7390a12 0x1b94354479b89be 0x41414b46a98d16 0x120c01e81f08dcb)))) (q (q (q (w 0xacc2be403d890a 0x7c63aa87690f22 0x1cd606388270e69 0x52a0b8c23502e1) (w 0x5dc058829b02ba 0x6861d881a0846b 0x216a3c8c4230d7d 0x1b4c347867f02ee)) (q (w 0x147a3f7c42308b2 0x108c275c53709d6 0x108c22b87ef0a52 0x1fbe28486928a3f) (w 0x147c369817710b6 0x1fba0bbc42308b2 0x147c36981770cfe 0x216c082888682ef))) (q (q (w 0x193c2a186928a3f 0x1b4c21188210a3e 0x19fc0ae853a8a3f 0x576211852908b2) (w 0x574410c6d30fdd 0x147c0bb8459036a 0x5762118457076a 0xd4c2f7877b0b31)) (q (w 0x45419b853d0f92 0xf7c41f80b1046a 0x19fc24c831510b6 0x17f42ff85f1077a) (w 0x5dc22b83990bf2 0x160c3fc87910da6 0x5740d685290d9a 0xd4e28f842308b2))))) (q (q (q (q (w 0x14f417084ed05f9 0x2c411a81150296 0xef433f885b107e 0x11640d6817708ae) (w 0xc54339414b8846 0x1a1c33880490932 0x160c1a9814b0bc2 0xed40ae86cd035a)) (q (w 0x11640c085290ff2 0x1b4c21184570732 0x1a3a0a5c7910a3e 0x1454323415d89d6) (w 0x216c11a853a82ef 0x52c0ae82358cfe 0x115c22c85290da6 0x14a411a414b8846))) (q (q (w 0x19f20aec42308b2 0x108c22b81a10da6 0x176a0a5c15d0296 0x106a0aec1950316) (w 0x686144852f0a12 0x83a11ac5291091 0x20021a9c8d10f76 0xf9c1a78353058e)) (q (w 0x240588149016a 0x6940d680b1846a 0xef433f842306de 0x2d621f814b07de) (w 0x19fc1de836f0161 0x10fc211814b07de 0x22412789148163 0x1ad428182968293)))) (q (q (q (w 0xdc1a78149012a 0xb9c088817f07ce 0xde1de836f028e 0x15f426988d10601) (w 0x2c4164882d028a 0x52c1f7867f006e 0x2d421f842308b6 0x2563698636806f)) (q (w 0x80c0ff847103b1 0x2c402981168163 0x1b9c147874504de 0xbd417c879903c6) (w 0x1b3429d8537058e 0x2c636f811a80a7 0x1a2205ac37301de 0x2fc02380b50a16))) (q (q (w 0x17842fe868f0c56 0x60436686370c22 0x6c402984050366 0xb1c1528037034a) (w 0x1b4c29484230a76 0x494376856480a7 0x14ec33e82a5016b 0x1a4c284868f0e7e)) (q (w 0x17f433880bf0092 0x1b3431b86110bc2 0x60429480370846 0x14c36981b10366) (w 0x108c4174037858a 0x19aa01bc0370a52 0x216447640538cba 0xbf20a2c42d11a6)))))) (q (q (q (q (q (w 0x59c115414784aa 0x10b4226867d0293 0x14c41988a9121a 0x1a12029c6d31246) (w 0x8d634081d98a12 0x12fc40a87bf0989 0x82416381f3046a 0x1ce408588bb0526)) (q (w 0x93e1378009000a 0x3bc0ed886b11d9 0x15942bd811b03f2 0x126c05f818f0ef6) (w 0x6dc347861103f3 0x188c216873f008e 0x17f431585e10d0e 0x1b4c12786370cfa))) (q (q (w 0xf7a127c65f00a6 0x1ce411a4301867e 0xdce36982358cfa 0xfa426080e30f2d) (w 0x11c0fc4399876e 0x1a1c34786110c46 0x18dc2fe862b0bc2 0x10b439f81b70732)) (q (w 0x1b4c32f824f06e6 0x110c46c41f980a6 0x1e141638356849f 0xc7c26b83850a7a) (w 0x110c06e4357874a 0xedc1f484c10f96 0x59c429441b8d1e 0x130406e84430d2a)))) (q (q (q (w 0x106a06ec3b707d2 0xdc06e873f0fde 0x1b4c02981f906e6 0x14a06ec1c500a7) (w 0x3206ec0dd028a 0xa4422182f510ea 0xe64137810b02ce 0x12fc46987630cba)) (q (w 0x14c01b80dd07d2 0x8ac08588ba80a7 0x8d206ec2670ffa 0x53a029c6d300a6) (w 0x42c14880b905c2 0x14f205cc26f077e 0xf8c226830b09b6 0x5161f7846307c2))) (q (q (w 0x24120e2c5f7078d 0x1a9c22183e108a6 0x197401b81450ea2 0x13f43e48538828b) (w 0x22ec14982f5028a 0x1974364884f0522 0xdc3b188a10172 0xbd43738798828b)) (q (w 0x1fd43b8853a83f3 0x51427f850503f2 0xa2c0a341458cba 0xa8c12a414784da) (w 0xfc3ab423585fa 0xbdc146821f03fe 0x14ec20a823511a2 0x53432e81810a72))))) (q (q (q (q (w 0x3bc01b88a10ec6 0x4c1134147828e 0x14cc1ef830b0386 0x8d627e844d08a6) (w 0x174c145c5090f49 0xa3411a88ec8547 0x95417e82e511a2 0x183432e81470a56)) (q (w 0x1d8c05c81130ec6 0x51e0a280371142 0x1c1c983910481 0x113422983df0616) (w 0xde400342358862 0xdce1ef84570716 0x19ea1bcc5090bd1 0xde402483998a12))) (q (q (w 0x134400343c7926e 0xa8a1b9c3730886 0x1ce41b9836d06d2 0x18f431a42a3846a) (w 0xc54235437384ea 0x1b642d483728837 0xfbc1e3811d0aca 0xa3c11a88990546)) (q (w 0xbe43cc85fb03c6 0x44c0a382a505ea 0x183405c814501de 0x197c0c080dd01ce) (w 0x14bc3b188a10cba 0x1ce402983c1006e 0x95417c8724823b 0x114c34e414585ee)))) (q (q (q (w 0x7e427f87f50a76 0x197408986c903ce 0x4c3e48226828f 0xe4427a40138386) (w 0x115430183e50387 0x14f4218844d08a6 0x2e40a681450f92 0x14c1e080dd01ce)) (q (w 0x232c0aa82f111ae 0x47432e80370a5e 0xbf44688013051a 0x16cc32e814d028a) (w 0x37407380b9028e 0xbc446b80530782 0x14bc08e88cb02aa 0xb740b74013806e))) (q (q (w 0x107420c873d0ade 0x15a413c8069037e 0x1fc2dd85770aba 0x180c120841b070e) (w 0x134427385f90bfe 0x123426184b7095a 0x3bc14788971132 0x7e411481e3046a)) (q (w 0xa9417a87990bf6 0x17d436986a90026 0x6042c185ed0c12 0x5142f8865f0bae) (w 0x51c2d9865d029a 0xf0406e80e70172 0x55417888d700a6 0xdc297811d1196))))))))) (q (q (q (q (q (q (q (q (w 0x1a6284868e8027 0x4c3698693108a 0x2e6422868e8027 0x184431b860d1235) (w 0x1b4c15282c90586 0xa3c22987b281bb 0x476172855105fe 0xbf438884530431)) (q (w 0x1364343411d823a 0xb120a2c53d0ef6 0x22a431b414788a6 0x18ac29e814509b2) (w 0x23440928565028e 0x197c2f080dd023a 0x17f431584050ea6 0x14c36985230026))) (q (q (w 0x3143d68636823b 0x1a4a0a2c6d30176 0x51408e806980d2 0x47602986d30bfa) (w 0x37430d82e71181 0x1d4c2f08189031e 0x208434784050cbe 0x1b4c2fe862b023a)) (q (w 0x242206ec01300a6 0x6040c4818f048e 0xb943cc82e70a5e 0x51617288ec823b) (w 0x1a5c3d8877b0c75 0xc020a3c4d9043e 0x9da0a6c44307de 0x248c23c863b0372)))) (q (q (q (w 0x53433b83150d2e 0x51c29c84fb09fa 0x105447e86f50622 0x4942b286d9028a) (w 0x47439c88ff118a 0x1e6446880dd00a6 0x49208ec04705ca 0x10d4309818f0e46)) (q (w 0x5160628047082a 0x13fc10c8551051d 0x18ea0a3c53b05fa 0x51c152891d0586) (w 0x14c0db8613118a 0x51e08e80dd0e72 0x248c3d7821305f9 0x51c0a2863b0586))) (q (q (w 0x179c08e801300a6 0x18b432f80dd0e72 0x47606e87390026 0xfd40b387e70619) (w 0xfbc1ce833f029a 0x47430241458886 0x1a6a08ec0dd0e72 0x170c31f41478a12)) (q (w 0xf242d8855d0a12 0x24340a4416f8c1a 0x37400980530782 0x5bc28485f68293) (w 0x18c20c4c14702df 0x6260c481b78a12 0x6240dfc5090c11 0x4c02984430292))))) (q (q (q (q (w 0x10d420a811d01ba 0x34115816e8293 0x5242b886030ae6 0xdc20a8431086a) (w 0x4c08e80530782 0x18fc370867a8293 0x160c08e816f8a12 0x4c0a487bd00a6)) (q (w 0x4740db811d028e 0x1b742b941478026 0xb240d68037049e 0x5bc06e8149028e) (w 0x1ef408e8053036e 0x16d20b7c0130292 0xe0c1278603018a 0x6b40b780bb02d2))) (q (q (w 0x1ef40a382c9105a 0x4c02980370292 0x4443f8414781ba 0x234407482fb02c6) (w 0xf0401b800d000e 0x6b4029892301ba 0x14ac41684d909ae 0x1e2074c2c90a76)) (q (w 0x1fc40b281630036 0xe841c583e70222 0x14ac074844308b6 0x14ec26b84d909fa) (w 0xdc164882d035a 0x252c363401b81ba 0x1e60a3839f0996 0x49429e888d0ac9)))) (q (q (q (w 0x18c43d286f909ae 0x17a2074c5090c12 0x3a43048617031e 0xd4a074c5830a12) (w 0x116c15b82c707b6 0xeb429e889908be 0x142444d87a509ae 0x6cc08e80dd006e)) (q (w 0x47401b807901d2 0x4c0a389230036 0x6c07381a100a6 0x51c491811d0782) (w 0x1de42bd401b80a6 0x188404585e880f3 0x15ac0928183031e 0x19ec3d285b1009a))) (q (q (w 0x3a628483c50c2e 0x1c8430b81830c41 0x52607781110a12 0x16c402681830e11) (w 0xf1430b867b0c42 0x3a417381638a12 0x37401b81b70292 0x160c2188415023a)) (q (w 0x51c491801b086a 0x58a074c0530026 0x6fc07481b7034a 0x6c20a84350b06) (w 0x47400981471246 0x10c41ab401b80a6 0x51e077872081d3 0xfbc40c8463082a)))))) (q (q (q (q (q (w 0x160c07481498516 0x37400980371246 0x60408e80530036 0x1eb430640e9835a) (w 0x1dec34d41638176 0x49428485650c7e 0x1ef40db8379008e 0x3a40b181490862)) (q (w 0xdc0c081b3035a 0x14c06e801b0026 0x110c3f940e9823a 0x1d9c145814987de) (w 0x6c1f7803701d2 0x22ca074c11d01ba 0x1c2d283090f8e 0x4761f7800b001a))) (q (q (w 0x10c43b383a50471 0x58e06e801b07de 0x130c23689110b75 0x251425285390c02) (w 0x12ac2ff4165837a 0x8ac2c185f102ca 0x5140b3843509fa 0x20641ce814d0292)) (q (w 0x17bc0b186030886 0x37400d83ef01d2 0xdc02983c10026 0x1b4c34640138c9a) (w 0x3ac03081348037 0xf7c280848a806f 0xdc3b6800680a7 0x6c43fd810301f2)))) (q (q (q (w 0x108c21a843107e6 0xe341dd889c806f 0x6c41f98459087e 0xfe428788f881bb) (w 0x116421f838d113a 0x4c4a181b107e6 0x116421f889d071a 0xdc074c1b107e6)) (q (w 0xc2c18683de806f 0x112c449800b001a 0x108c21883f30742 0x110c44388fc82c7) (w 0xfcc0d8801308ba 0x58c01b416587f2 0x3a40b280e90782 0x110c41a803681d3))) (q (q (w 0xfcc0d8842d02f2 0xc2425f403781d2 0xdc36280dc82c7 0x20d201bc1b101d2) (w 0xb0c3ec40dd8886 0xde01b8581122e 0x49c1a781850019 0x2294201887d01d6)) (q (w 0x82442683f31292 0x8f40d38171041a 0x6c401b824b0606 0x3ae1d5889c81d3) (w 0x168a074c0e90862 0x202407c887b0a2a 0xfcc00980e90262 0x209402c40e98362))))) (q (q (q (q (w 0x6c4125817101d2 0x52a02cc03707e6 0x1e642c940e9887e 0x1db401b81b100b2) (w 0x229a01bc3f30362 0x1d9c0a485d30a1e 0xfcc1fc80e9006e 0x206a01bc0130362)) (q (w 0x1aba02cc445034a 0x14240bb40f9910e 0x14da07cc73901f2 0x42c184412784b2) (w 0xac435d414b8226 0x59e21583ce82cb 0x16520b4c5051075 0x132c407416f8a86))) (q (q (w 0x5e606286e082e3 0x11620c4c37708b1 0x68621f818f8842 0x1ba20d3c1950c4d) (w 0x228a0fcc3f301fe 0xfa41e74213809a 0x87e20083ce8433 0x23a113c71f0e99)) (q (w 0x20fa047c447033e 0x10fc41f42298886 0x8d61da86ee8457 0x8e606480d50b3d) (w 0x90607b81010b3d 0x1e6a123c2b10e69 0x1cfc357424b868e 0x8c21c424f8d0a)))) (q (q (q (w 0x424087859484ab 0x43e36986928213 0x96645d826d041d 0x2fc13b80f503f5) (w 0x10840a687a483f7 0x9b61f583b70d86 0x127c230889f0c61 0x9de33d848d0926)) (q (w 0x1e9213cc7c31135 0x110c21f893f02ce 0x72c2ca4167876e 0x19ec24f82770c62) (w 0x1a14136864084ef 0xbfc171862084db 0x221a145c1810306 0x1f0412182fd11a2))) (q (q (w 0x10b4363428b8516 0xa2c146c6570c72 0x18c430b8277009a 0x73c06f80d104fa) (w 0x2ec0dc86850392 0x9de127826d0cf6 0x10bc30f84b31135 0x104213ec3cb02ce)) (q (w 0x38c30f8009073e 0x116422b81ad0517 0xa3413e83e902ce 0x57c145428d803e) (w 0xfa40b3845908ae 0x9dc00f828d04fa 0x9b412786850c12 0xfb40b3815084db))))))) (q (q (q (q (q (q (w 0x93c342826d110a 0x10341c7893e82a3 0x59e1db84b307c6 0x8c136c14b110d) (w 0x93c1db815107a6 0x59c44d42778d0a 0xf4c1e8802304ee 0x93c0a88685076e)) (q (w 0x59e08587a682a3 0x54634283e902a1 0x1d1a13bc01f0e61 0x1084003427d868e) (w 0x221a145c2550856 0xfa413e828b02ce 0x9da145c89b076e 0x110c1a4427787d2))) (q (q (w 0x108406887a50b2a 0x75c1e783d30856 0x9de1f483b704ee 0xedc06882790b29) (w 0x9dc01181d707d2 0x1a140a8824f0516 0x108423187da83af 0x75c1e8883b0faa)) (q (w 0xa2c1f482770046 0x54434283b7049e 0xedc360889a83af 0x9b401183b70faa) (w 0x192a13bc3e90046 0x182430b81fb109e 0x32c06780ad0c7e 0xf8c1a585950fca)))) (q (q (q (w 0xf3401183b70372 0x75c44d862104ee 0x2b6342824f02a2 0x2b444d84450965) (w 0x54413b83cd0046 0x8c1368685049e 0xb410140ad849e 0x129c1a581eb07c6)) (q (w 0x5462158840819f 0x10dc0b388370f49 0x109c1e983cf003e 0x18e432b401f876e) (w 0x233a00fc01f03d7 0x97c067889702ce 0x226c25381e9003e 0x75c05683b7110e))) (q (q (w 0x1a141f48685049e 0x2b62868692803f 0x1d8200fc24f003e 0x15b413a40cf817e) (w 0x7ee21f885a83af 0x1042127c3411165 0x13541d3426d888a 0x1f1c19f800684ef)) (q (w 0xa2e194883c84f3 0x23a2146c23f012d 0x9e41f142a3835e 0xb0e1d78924856f) (w 0x1f52162c00301c5 0x1ce404a42c78c3e 0xb261f884a8812b 0x13e4277825109c9))))) (q (q (q (q (w 0xb9c088866285bb 0x1da412882b485c7 0x22520ccc70b0332 0xf9a128c93f099a) (w 0xe5414642b58222 0x254284863a851b 0x128412542f58c7e 0x9bc08582928497)) (q (w 0xbee131872c85ef 0xb1217ec0d70f39 0x85449c42c58012 0x7fe0ff82ff8532) (w 0xc0607880f30a9d 0xa5a188c3451171 0x8f60f68625047a 0xa6613382990501))) (q (q (w 0x2bc14c80b30d65 0x1ea405586b28167 0x2cc283829d0542 0x83a059c26708c2) (w 0x2cc23081ed101a 0xa64133890e8533 0x11d411182848653 0xca4481833f839e)) (q (w 0x99c23080b30532 0x242c43387888167 0x23bc239429983a2 0x1bec26589310a76) (w 0x7bc243803b047a 0x118443282670622 0x132c1848472847b 0x99c2308299047a)))) (q (q (q (w 0x14fc2ca423d8166 0x219c18883088653 0x73c19f84770042 0xcfe059826708c2) (w 0x99c23081ef11bd 0xd2629f8666868b 0x16541a9c58f0a42 0xa6411e80b3068a)) (q (w 0x2a11ec26708c2 0x141c1dc893f0e0e 0xd3401d82970542 0x203410782670902) (w 0x137c11e84610b7e 0x7c1a4858e8077 0xc2214cc1ef03a2 0xa62150c4770e52))) (q (q (w 0xa841e084cb0a42 0x2cc01d848703de 0x1edc239823d08c2 0xec24381ef0542) (w 0xee11e80b308c2 0x7bc18581d10541 0x2cc23084850906 0xfec1ae41ef847a)) (q (w 0xc8c185847309d2 0x7bc01d83111216 0xee0598461047a 0x24c42418353124d) (w 0x73c185836906e2 0x141c05982a103a2 0x1184133803b076e 0x7be1a588b8839f)))))) (q (q (q (q (q (w 0xc2419684df000d 0x249c2658352847b 0x11dc23981d106d2 0xcfc107852d047a) (w 0x99c243848303da 0xec0f781cf0166 0x14b449741ed88c2 0x74423b832d000e)) (q (w 0x2cc133833f0616 0xd1c23081ef039e 0x1c0a01dc03b03da 0x128401d40b3877a) (w 0x73e0c5860a8077 0x17f20f6c1130f05 0x1b4c347423d8da6 0x3760d980dc8533))) (q (q (w 0x5c2150c0bf10d1 0xc46265889510ee 0x1b24427834f07c5 0x67c20489328647) (w 0x108421585d2865b 0x9060828240867f 0x20aa045c1a30115 0xfec36141a3886a)) (q (w 0x8ae1de822a868b 0xce2127c3ef049d 0x4043ad4339892e 0x5060cb81408693) (w 0x7aa0cbc0c50fb9 0x8bc01e41eb8af2 0x185a01ec4f3090a 0x14fc3514247848e)))) (q (q (q (w 0xd361cf83968697 0x92c448831f0239 0x168a08ec47d049e 0xc7e185830d10c2) (w 0xf21a9c6d30d0d 0x120c0e881c90662 0x128444a880f08c2 0x11140c4876a807b)) (q (w 0x4cc018826c8313 0x7e41f9819f0272 0xed43f1419f81fe 0x74621a88e88393) (w 0x1592136c4430cb1 0x11040c74331832e 0xd5e422862e831f 0x1a821b9c49d0df9))) (q (q (w 0x149c34885170946 0x1fa21bbc4090e72 0x1a421bcc35d06f6 0x1a821bdc51b0e72) (w 0x155c08b85170fda 0x1400187ab0572 0x30440582810c2a 0x99c34886070176)) (q (w 0x1d043504005812a 0x1d342d6859b0672 0x7d434c879f000a 0xddc30383570cf2) (w 0xff434183f10d22 0x1a82002c37b0c92 0x254002803b0a2e 0xfc4348837b0c92))))) (q (q (q (q (w 0x1cdc3708698800b 0xff43418005018a 0x19e41bb860706ae 0x1542002c4050a46) (w 0x23ec348409585aa 0x35406488f6822f 0xfdc028433984ce 0x99c14940518206)) (q (w 0xdde28486b086af 0x1a441bb83f90d59 0x89c092437b91f6 0x186a1c1c191044f) (w 0x15f418241f183e2 0x11940d682c104d2 0x1a24288869284d3 0x464205838d8e82))) (q (q (w 0xe0a1c7c3510782 0x7d41434383809a 0x184406286370176 0x1a4a143c64f0182) (w 0x74430843918a82 0x69c0c081910bc2 0x15ac026838f024a 0x18420d3c3910d22)) (q (w 0x2ec06081d183be 0x7d41c88691034e 0x69e23281790c6e 0x31406081d10c6d) (w 0x74623281f50176 0x22220efc04d044d 0x1a441c780130a46 0x69c2d8874c844f)))) (q (q (q (w 0x744113864f071f 0x9a430841d18d22 0xc540fa83c9083e 0x193c0bc863703a2) (w 0x3d40f84227871e 0x4840c087650c8a 0x89c2d8856b024a 0x18dc026838f0c9e)) (q (w 0x105c386412182f2 0x1c3c1c480270a9e 0x69c2ce85b106b2 0x196c05e80c3050e) (w 0x9e0e883150d16 0x2f619d831306c9 0x48a061c55503c1 0x169c1cd81950492))) (q (q (w 0x30c0148313067a 0x1c3c1e18389017a 0x16742d885bb06b2 0x4841438027034e) (w 0x1a2c32d804d03a2 0xf5a013c315093a 0x9742bf40298656 0x30e038872a817b)) (q (w 0x1c6a090c44310bd 0x1b1c36a41238726 0x74638982f4834f 0x75a0f0c5150d25) (w 0x7c606381d7855a 0x1ab2013c0270cf9 0x8a40054227800a 0xfa40d042298456)))))))) (q (q (q (q (q (q (q (w 0x9761da80a48343 0x10ac01442698462 0xa1e08187c28053 0x5960b285850541) (w 0x148425185110ce9 0x33a189c4051226 0x962195c4c3125a 0x23443598295012a)) (q (w 0x12941a087e6812b 0xfbc1d8889b04b3 0x96e12d82768677 0x117a13bc33b1041) (w 0x184219dc45d081a 0x220c07d433d8a1a 0xd663b282f481f7 0xa56017802d0529))) (q (q (w 0x42c0a5830b06b9 0xca42c7414b8226 0x1d2c0fd82788617 0x2a1aec3ef0216) (w 0xfbc089822b08c6 0x4c1ae830a86cb 0xc2e13b882106ca 0x1f3428281130521)) (q (w 0x135446d436587de 0xb8446882e50afa 0xd9c1d8836505c3 0xa441b382e086cb) (w 0xd941b4826f0216 0x1a82170c3b108fa 0x4c252834b8696 0xd2e009834a86cb)))) (q (q (q (w 0x1414184802f052d 0x1b0412787d10e96 0x96c468834b0682 0x93e1f783b106ca) (w 0x93c089810b06d1 0x9dc185882105c2 0x19e429f867a849f 0x181a13bc24f0026)) (q (w 0xeb422f42e186f6 0x4943ee85648617 0xd9622288428697 0x1bd21c4c6d30c21) (w 0xb942c6438f8322 0x162a0800485cb 0xe4626f83470911 0x12f20a5c14b0d81))) (q (q (w 0xa0417a43938446 0xe563c387e68503 0x1e8c070825510c5 0x27c10b807c84ab) (w 0x3041c1407d814a 0x9e0138686813f 0x24d2060c1ab0615 0xaaa10bc0c50aca)) (q (w 0x10cc06042ab8322 0xb0616082f48183 0x18c428987390c55 0xe0e49f83ce8617) (w 0x6721cdc3b70299 0x198417a40ff81fe 0xc2c0db862c833b 0x2942cb8062836f))))) (q (q (q (q (w 0x37e06f82f480c7 0xbd2185c3ab0de1 0x1acc17a40d381a6 0xe862e782f4873b) (w 0x35e1ff80d70051 0xbd21d2c4a109f1 0x9fc17a41c18382 0xa0e14182f484ff)) (q (w 0xbd20e6c1cd05e9 0xafc17a42b38566 0x36606c82f4857f 0x38a142c28505e9) (w 0x36c17a40e384e2 0x32606482f481b7 0xbd2068c0d105e9 0x38417a40d581aa))) (q (q (w 0x71e0e382f481c3 0xbd2133c26705e9 0x9c40e942bb8576 0xb3e16782f483a7) (w 0xbd2166c2cd05e9 0xae417a43b98e02 0xeee3aa82f48573 0xbd21dec77505e9)) (q (w 0x1bec17a43c38d72 0xf1e3c582f4878b 0xbd216ac27105a9 0x4fc17a43c98892) (w 0xf2e30782f4827f 0xbd21e6c7e105e9 0x1e5417a40ed81da 0xbbe17782f487a7)))) (q (q (q (w 0xbd2165c2cb05e9 0x9ac17a43d79046 0xf8e40282f484d7 0xbd21f2c6cf05e9) (w 0x21fc17a43e78852 0xfd640182f487d7 0x1cba073c27101cd 0x1e3417a43fb84e2)) (q (w 0x100645b82f487fb 0xbd2201c7df05e9 0x33417a440b8e32 0x103646a82f4819b) (w 0xbd220bc6cb05e9 0xd6c17a441b918e 0xb4e13882d286b7 0xbd2213c66905e9))) (q (q (w 0x9c430f44298876 0x10de40582f4885f 0xbd2163c271058d 0x155c17a403b8076) (w 0x9c613882c48873 0xbd201ec03d05e9 0xce417a42c586ae 0x8e611c82f48673)) (q (w 0xbd20d3c1a705e9 0x6ec13d425584aa 0x434083859e8377 0x12602482a085eb) (w 0x133427c837508f5 0xd5e3fb868e8543 0x1b4c30d43759042 0x11061f787ce8877)))))) (q (q (q (q (q (w 0x53a224c1ad0c25 0x1f4c22f414f881e 0x5241f784250ede 0xfa41db83828897) (w 0x11363dc86768707 0x194a229c443067d 0x195418e821f1156 0xd1222ac3b70f1e)) (q (w 0x207c3334345876e 0xfbc1db87cd049e 0xd141ae424f8e7e 0x131c357424f849e) (w 0x115410f863908bb 0xedc1ae878f063a 0x1e3c319435d849e 0x11542a2824f08aa))) (q (q (w 0x115410f845d049e 0x93c1db878f063a 0x1c21f86be843f 0x87c1db814d07de) (w 0x87e18f85b2829b 0x199c29f81630b1d 0x1f340a685950752 0x5361ae83ef076e)) (q (w 0x8a408a81fb056d 0x614005411587de 0x58e1a183ef08c6 0xd140a683b70229) (w 0x118c0fd800c822b 0x5361a283ef0156 0x53408a844510f1 0xc240818162822b)))) (q (q (q (w 0xfbc19280cb079e 0xf4408a8345076e 0xcfa08ac3b707de 0x10ac1d4839b01f6) (w 0x3ee08a842d0842 0x456211843104f1 0x12fa0a6c19b1115 0x3ec40a84c1108e)) (q (w 0x616284865682c7 0x184a114c7410ca6 0x6c41ac424f867a 0xeb403a87b4856f) (w 0x25c19185d300c2 0xfcc0fd8133106e 0x82c10483bf0362 0x414333826f1176))) (q (q (w 0xd22030c16b06a2 0x18603081b107e6 0x18408283f30271 0xed403140618362) (w 0x191c030868e812f 0x23f422f40618da6 0x1cfc01341398eda 0x9e31583130e6e)) (q (w 0x31449a406980d2 0x1d24115834e8413 0x82e3a0836f07e2 0x1b6a115c2cf0a79) (w 0x1d9c3d243138862 0xc761f780e90292 0x1a5a18fc7390c09 0x1ce40f043238e72))))) (q (q (q (q (w 0x786287893d0da6 0x1b4c1ab80690bf9 0x2e636980698172 0x22f2192c43f0ba5) (w 0x7fc147433d885a 0xd0e45a85f283ff 0x9a1a2c0150e61 0xbf44404027908a)) (q (w 0xedc1f680d90faa 0x9aa17ec37501f6 0xc2416082b3029e 0x3fc1e183e507ae) (w 0x202207fc0d907da 0x53e1f680d90362 0x53c07f832f05f9 0x6da07fc3750786))) (q (q (w 0x5dc357414f840a 0xfcc39d80f8840b 0x3e61ba80d50362 0xfac1bd83290ccd) (w 0x1ce40d8803707e6 0x9fa07cc37501f2 0x1f0c0fe85050372 0xfc027812d036e)) (q (w 0x97c0db41fd8206 0x117c1c0877c84bf 0x812135c1d10fae 0x6c41f983490e72) (w 0x7740fe86a284ff 0x2ec29f868500f2 0x1e602781b7007e 0x7762e5877f0eed)))) (q (q (q (w 0x77429f80790c95 0xc1422f8243082a 0x6dc01880390fae 0x10fc221800b04d6) (w 0x4cc1a4804f111e 0x1441bd88090206 0x9fc0d8803707e6 0x13e1ba80ff01f2)) (q (w 0xf1a028c3f50bcd 0x24040274079820a 0x3aa027c2b70fee 0x1bdc1b940eb8866) (w 0x78c0ff40f9837a 0xf2c0ce8015078a 0xae200ac1c704ce 0x3fe133828f03c6))) (q (q (w 0x40e30d850d0c39 0x17b2028c0510ccd 0x17aa0eec191030e 0x18620e7c1dd039e) (w 0x354064800f030e 0x7f6286861a83bb 0xfcc12781870205 0x1542ed41038812)) (q (w 0x64e30586190326 0x63400780550bb1 0x4d407b8193030e 0x3e0c081311012) (w 0x77407280390525 0x99c081800f01b2 0x14342f3400f8302 0x99c3c040398bc2))))))) (q (q (q (q (q (q (w 0xdd2072c00f01fa 0x39419682990a1a 0x6040478407033e 0x143411c408f801e) (w 0x35406483f30cce 0x3f40978133065a 0x8e428685d281cb 0xdb410f83710fee)) (q (w 0x354064812d06d2 0x2b2064c1190512 0xfcc14c83f30a86 0x39406488390812) (w 0x3e0c0800f011e 0x10e2047c3f31041 0x3c06982f101fa 0xfcc41088f4815b))) (q (q (w 0x34c0c088e10262 0x326007840106f6 0x60430e818d00a1 0x356286824080a3) (w 0x15401c818d03f9 0x4ac3fb805101aa 0x324082810101ee 0x100431c4051815a)) (q (w 0x4d420488f5001e 0x1004069837b00a2 0x22d4007c181001e 0x150c31040518316) (w 0x50c0b0405180a2 0xae202ac06f077a 0x23241ce80550fd6 0x2b606d81cd00de)))) (q (q (q (w 0x167c064c02f1281 0x232415c8071082e 0xbd41ce8293078e 0xed4133850d015a) (w 0x14428e81810072 0xbc40078343032a 0xc340f6889a8073 0x23240e688f7056a)) (q (w 0x444222813f073a 0xe613380510072 0x146044806f0391 0x14445f8405012d) (w 0x22408681e3045e 0x14613382ed051e 0x6a02ac0db00a9 0x1541b8836906da))) (q (q (w 0x41c08681110572 0x44c21d405180a2 0xae40c584170c32 0x334089823c80ab) (w 0x99c0aa80550502 0x60401c80510572 0x62c302406f801e 0x1b5c12e40718c3a)) (q (w 0x834019802d07a6 0xee420b80550c32 0x604028818b0742 0x18a02ac00f0072) (w 0xed420280a5005a 0x60411d8231108a 0x12bc04b4063801e 0x99c30c80ab086e))))) (q (q (q (q (w 0xecc10588928113 0x8dc04485970e8a 0xf4c14780ff045e 0x62c02a82b900c6) (w 0x604028807104ce 0x1202ac00f0072 0x1ba002c15506b6 0xcc01683d304d2)) (q (w 0x182403880050006 0x3c01c805100aa 0x145c2fe40058302 0x63430085ed0222) (w 0x3c30285d70e82 0x1792019c0050072 0x4443a085e10a2e 0xcc0ca815d0bce))) (q (q (w 0x1772002c039000a 0x178c0dc86e3080a 0xae416585df0772 0xf1c46480bb01be) (w 0x1d041ce840b0bca 0xe40ca815d0bce 0x1d342fc4033800a 0x7dc2bd85a9080a)) (q (w 0x6e412485ff0922 0x23241dc81b70596 0x76c15c83d503ce 0x2ec06f80cd0bda) (w 0x6343008293078e 0x175c3a0839d0816 0x3c13380330c0a 0xce002803902aa)))) (q (q (q (w 0xed405287370e65 0xbc01a81e70772 0xf1c06d80cd0572 0x99c302840b0526) (w 0xe40aa800f0302 0x322017c033000a 0x1cdc0f982ef0f42 0xae41dc83b5108a)) (q (w 0x99c3a08293078e 0xcc002818105e2 0x23ac039894080a3 0x30c4648141052a) (w 0x199a02ac3b5010a 0x232415c81cd082e 0x187402a839d05da 0xcc017818b00a2))) (q (q (w 0x160c08039000a 0xbe30981910c09 0x1d405186d70771 0xa7c0bd84471186) (w 0xbac464810d0012 0x1e0403e4009810a 0xc133800906d6 0x28a004c085021a)) (q (w 0xed400482150442 0x6040c882ab010a 0x3c00281cf1192 0x2600782f10686) (w 0xbc205873f0f25 0x140e7810d0012 0x6444584009801e 0x434004839c8067)))))) (q (q (q (q (q (w 0x260078005039e 0xbc41a180050065 0x12d43ae4033801e 0x1d0408885c707e2) (w 0xbc00481cf047a 0xe600780050066 0x99c14983c703e5 0xe2408883f1096a)) (q (w 0xbc3a080390322 0x140e780090066 0x134c1154005801e 0x2bc3214009886a) (w 0x10341fe830f0a0e 0x106c1338281033a 0x59a007c3b90382 0x67400780338a86))) (q (q (w 0x54019400f84ce 0x208400783c5078e 0xec2d481c4801f 0x134092889b0aca) (w 0x108c37940158cf6 0x51c23140338166 0x105421a88e3002a 0x1a143d281a70232)) (q (w 0x58c0db80050a86 0x99c00788210066 0x1652002c8870626 0x12dc0db400f8a12) (w 0xe618a81968067 0xda41b887390035 0x1b4c1c6401b86da 0x1561b3825080a3)))) (q (q (q (w 0x2462031c4350455 0x12ec103406f84ce 0x1d607d849480e7 0x6da03ec4bb0a99) (w 0x7040db408584ae 0x25e25681b68113 0x6da052c4b1036d 0x9840db40ab894e)) (q (w 0x2be12681b6815b 0x6da02ec05d036d 0x78c0db40b3838e 0x3260f281b68187) (w 0x6da066c1e9036d 0x16c0db40d38396 0x3560f381b680b7 0x6da06dc201036d))) (q (q (w 0x7d40f940df8406 0x3de0fa81d481cb 0x99207ec1f503a5 0x97c06f40ff83ea) (w 0x6e00d86668203 0x5c17b800f801e 0x40e1d88440802f 0x41e04280af041d)) (q (w 0x17602e803306c1 0x174a086c4430649 0x13e435684d10cfe 0xfc4136412b8a82) (w 0x4be1db8218825b 0x4c62f380ad09f1 0xae053802b0145 0xe1410e801d01f9))))) (q (q (q (q (w 0x761d584cd08f2 0x2072053c2290ca1 0x201c4084133819a 0x4fe40f842e826b) (w 0x50647b85c50035 0x204209ac3b70269 0x641a240318062 0xb601680308033)) (q (w 0xc606680ab01bd 0x36a0a1c2a904e9 0x70a0a3c28f05fe 0x30c037415d8716) (w 0x36a061c2bf03a2 0x5c434d41618112 0x59e026889b0e4e 0x5ee05580c911c9))) (q (q (w 0x13920c3c033074d 0x3a0c5c4f50156 0x1e003800b001a 0x21b2005c4310846) (w 0x41c239871710de 0x1b1c3fc829d09f6 0x226a006c0970996 0x6d20c6c00d0622)) (q (w 0x118c1ca805d0212 0x2bc27284dd119a 0xc7407486eb015a 0xfbc1d8811d0cda) (w 0xbc44108097031a 0x138401e405d8a86 0x1fe449880fd078a 0xc4438e80230d8e)))) (q (q (q (w 0x12842308171112a 0xf602e84cb1136 0x42443d809d0369 0x23342318361072a) (w 0x1bac11984e509ba 0x12ac336831d01d2 0xf41f783b1023a 0xf62a182f11042)) (q (w 0x1644179813305ad 0x188415d8617044a 0x90c08381810352 0xa9422f8899088a) (w 0xeac268830b10de 0xfcc07487a50626 0x17605585431042 0x13e42d684c30d55))) (q (q (w 0x17a41da80ad0e9a 0x3140cb8565126a 0x16dc27b41098a86 0x1384057848909e2) (w 0x172099c0ab0192 0x42430483f304da 0x150c05581330852 0x241c07c405d9042)) (q (w 0x8bc37288848213 0x10a427084f505fe 0x117c44c81a90212 0xc4c1d584d1054a) (w 0x17a43d2804b0492 0x20841f982a301d2 0xf9c495404b8a86 0x27c30b406380c6)))))))))) (q (q (q (q (w 0x12c304817900c6 0x12025c5430cf6 0x24404681b5059e 0xfcc30481790852) (w 0xd1c46c839708ae 0x12c221839f09be 0x19ec178882100ba 0x33444240058a86)) (q (w 0x24a025c0ab0722 0x21440fc8053046e 0xd1c1a683f310e2 0x1341c740538886) (w 0x12c029860911c6 0x108c0058617124e 0x1420a8431086a 0x19ec2fb86291136))) (q (q (w 0x162a1869b1042 0x13944a380ff09e9 0x111409482d08097 0x13bc185812709c2) (w 0x1fa41bc809d0a7a 0xd04081833509f2 0xec418e889b094a 0x1a1401e800507de)) (q (w 0x1641082f10a86 0x13bc27a84b9020d 0x1760ae83de807b 0x225438e802301f9) (w 0x34250846102e2 0x140c240638996 0x2360098886800b 0xb40504005800a)))) (q (q (q (w 0xf8c07681b5001e 0x139411f83fb0466 0x11140af852b007a 0xc2c0a8837f0a6e) (w 0x24fc19984c51276 0xedc28e816304da 0x130407d842d10e6 0x141f480e9097e)) (q (w 0x32c0b740919042 0x24e1f483b7050e 0x2ac27081670851 0x182405e82c309ea) (w 0x19ec00f8093036a 0xccc05d83c10a86 0x60426285370a56 0x21cc19e845f02be))) (q (q (w 0x24fc49d8457088a 0x3a41db809104fa 0xfa425f84c101f6 0x29c4108005085a) (w 0x16046809108fa 0x25c267808509f1 0x3642808077003a 0xa2c26683cf070a)) (w 0xeac06b82a3127e 0x761ff81510352 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911604467305548626650698080924291088388),(2,2072697),(3,14631420108),(4,139099832033332),(5,16980353230),(6,9335083946572208734248),(7,9798992004),(8,128450877253388956818538501),(9,16980123831),(10,33234411887577828120422632914491219988),(11,7932924201697455186054),(12,972895731307323525),(13,80273342496888),(14,69219120722231783035871385),(15,11073994836),(19,136903559659545),(20,972894631258914949),(21,7674638256168252833927),(22,972895731307323527),(23,9150287705672744706081),(24,1040432131048800296),(25,15638011944),(27,139102650900633),(28,15385039467770274029593),(29,127008962437172),(30,614090199279714842849350058170),(32,89464348038143194538647559),(36,10330505473189151449105),(37,42041622584879716089621190415668609065),(39,12953264180),(40,2040022),(41,1071983719337287833),(42,1040457422635442381),(44,118210990448799),(45,110510113595432),(46,71334814684527579455152304),(48,74960521948436179303448607),(49,76473081517832624288628789),(52,14362280022),(55,869295344940531764),(56,9150296712871999447073),(57,4021840609816753848364),(58,9335097454621573562544),(60,968374536943902772),(61,130302598054029),(62,32946918338680239438708780),(64,389300641935207681905832873525591345864708),(65,3481957),(68,95118829191208),(69,932349587141869713),(71,14563876985),(74,9298028308494554464406),(75,15638241320),(82,128108474212392),(85,15638257704),(86,11879456808),(87,11879702568),(88,18135842793220184280825864),(89,90718635196456),(90,25691887514808089223266312),(91,116010960257179),(92,1753208),(96,118761014403217),(97,869298644212678696),(100,127005338427432),(102,127005875298344),(103,11363757328497979400217),(104,117107988783156),(105,125905155432488),(106,100616522227752),(109,1044931881714614312),(110,972895730905129105),(111,1044931881714384936),(112,117107988668468),(113,5756068780064155664437),(114,1035923583015108649),(115,954848893111279669),(116,139102919524567),(117,968386632779800729),(118,8412688192242478899252),(123,1026915284114505769),(124,250085953045702788528489005064),(125,14430150857),(128,1044941227563221032),(131,12483698728),(134,1117015317564457080),(135,1753214),(138,1139532216189657287),(139,16913186940),(142,127008962699465),(143,10330469431197724491796),(144,968387732627185817),(145,126457260597391),(149,41210773920737527883741130128368795713),(150,136903963369679),(151,120960709206212),(152,74962108724259270552780816),(153,69821922911600524665585704),(154,69521204589672051367919750),(156,76473708648581586209734776),(159,4462664967283387007182228157538357),(160,534855084593225797072973758584),(161,1387177408666705940),(162,1044953324943122615),(163,70124671231164953828556840),(164,118211393167520),(165,4706091021635264689054720682549380),(166,122059549302941),(167,1044931881580167208),(168,118761551667360),(169,544759510679549850211432243333),(171,93391733318650081631698956),(174,129756265242800),(176,8560081978854545457192),(177,139102651064508),(178,4611924725152235003912),(180,972894631259168916),(184,139103724937380),(186,106115489849489),(187,136351656697976),(188,3726625148993387438105),(189,127008761045032),(195,1062962225491607592),(196,972895730770641055),(197,71335220476863453962027048),(199,986407079945437343),(204,12953313437),(206,103366039478324),(208,120410953392288),(209,139103120367761),(221,11363464594522804396052),(223,10201538584),(232,106115557081140),(235,19647332203720034750799892),(236,14228070484),(239,30528513220547232219209748),(240,55),(245,16913006713),(246,1040449723704950919),(247,8560329705974398378119),(248,25692072022792769380810781),(253,120411020517526),(258,16644489336),(260,84627943648315083336130577),(261,136903896260808),(263,12483674284),(265,84627943648308485461057558),(267,125731421515212475276140561),(274,1878047778220187677),(275,16912449656),(282,120960776151185),(290,14610298719827592028177),(291,702630819491651637),(293,127008962699471),(298,990910679572586548),(300,8523368657784785150085),(301,1044947826982265005),(303,12953460776),(307,12282388532),(310,120960776331471),(312,702645114753835061),(313,1878056573977665577),(315,106115153993800),(316,981902929958609095),(321,97867541938228),(322,846774597487591476),(323,8523368657784918974599),(326,131402243891334),(332,16644751480),(336,1044961021390094500),(339,122112871452844249915441172),(346,8191322758108935544991),(354,100616455241780),(355,37887379407770423859072113561675268149),(356,16711983319),(358,139100905906228),(359,139100905775156),(361,7084410015748688412725),(362,1135011021691519029),(366,8707908164362255843521),(368,16912449560),(369,8191327264457006440607),(370,1040437629077045423),(372,3416349),(379,118209782268051),(381,130857722978449),(384,14647012049144898576388),(387,1823994134176776196),(389,139103120851149),(393,16980222140),(399,118207701516312),(400,7969916788280344584325),(401,125358754955364),(405,4807240592208833571637136569114649),(408,1265558229099126809),(409,76472970778817538450620616),(412,896316941429547060),(413,120411020460192),(415,1117014217918627960),(421,3136252754899148898312),(425,15302574180),(427,117658012811350),(428,106115154313268),(434,1139529467410243741),(443,16912449657),(444,574473095154568256077478568134),(449,8449599697538193727694),(457,1135037413527748797),(460,13422764104),(466,1062976521022079152),(468,16711868617),(476,103366375276596),(477,106114483224628),(478,103363288014900),(482,139100905914420),(483,100617059221556),(484,74961333785319406343454750),(486,139101979516980),(499,139102919041076),(508,16711868569),(509,864795044049289269),(510,9335183005420361007156),(513,1139500876215517236),(517,100615381483572),(520,549710667369995835210221011076),(521,1139531116677685405),(530,1117014217448464504),(531,139102986395700),(532,139102986289204),(540,864791743836618804),(548,1116998821265473564),(549,9150553444991479554168),(550,693321382779867144933582512148),(553,9150589484787306242168),(558,138555109081153),(561,118211393167510),(566,13134568225872583925796),(567,13134545706772720951337),(604,9150634525732254580777),(607,139102651064516),(608,139102651064453),(611,1135043454063018049),(612,1639378441399271468),(625,1062963875161702575),(626,131407076245678),(658,10330559504839942021139),(676,1751936540138848260),(677,3481897),(681,3383583),(684,3481873),(685,3514653),(687,3350797),(688,3514649),(707,160950945671151468505186172948),(717,3481929),(720,14610298737421724516418),(725,563009332753899549),(727,1535774206540029981),(732,869298094457749649),(740,127007083143303),(742,3416445),(744,9298230997419579277484),(745,1117012568181407864),(819,1116972980930379896),(822,139103590490288),(823,102762421323924269040902169),(842,122060220833990),(859,1265562078530797588),(862,981885336094474395),(867,139103590645948),(872,1126026365982359730),(873,87),(876,3416373),(878,139101979771037),(885,1139541563179573456),(886,1878047777884643353),(895,9335097462319832735945),(898,106115154313373),(906,1261083214357930004),(913,154487558414356),(923,2040037),(924,2040023),(929,105565935476894),(933,972895730301067411),(935,9150553435095270719608),(940,109413689344135),(943,250091696365773224897927086088),(950,118761685901472),(951,986407080079655069),(953,122060220833942),(956,229254349103124),(994,7932955736241568268447),(997,614085362838499057492575682680),(1000,8523368657784785150088),(1012,574473094970082798742581878982),(1020,139105000005852),(1023,1044961021591658672),(1032,972895731307823254),(1033,1040449724912705683),(1035,129757942980784),(1039,990910679573217413),(1040,1753209),(1044,122060556394697),(1048,8560329700476840386693),(1061,16711680064),(1067,7563957791726800871560),(1070,122060556402769),(1079,139103791849648),(1081,139102651064468),(1091,1491065),(1100,139104060407987),(1101,1884281),(1110,122060555935889),(1111,93091014645392451370721300),(1122,9150287705672744869909),(1128,106115691372716),(1132,122060556329120),(1134,12953510045),(1137,702645113209921557),(1139,1117012568382251128),(1144,106114684592287),(1145,1116998269227999352),(1150,1139547059999326328),(1168,18135842811238431282331656),(1172,128108607766600),(1179,9150485859658302169097),(1182,16643981367),(1190,84626320150167019860426769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722816,get4 s2722816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x17a03bc00503d5 0x38c0b4405f877a 0x544003408584de 0x63c3b68006811b) (w 0x2461f481a50312 0xfa43b681a10119 0x24e0028376811b 0x1db43b780eb000d)) (q (w 0x23c123809d8362 0x1dc0df882103b2 0x2082047c0930a7e 0x6c4047809f811a) (w 0x2482047c077037e 0xac405f86210306 0xfc30b81b911e2 0x33408088dd01b6))) (q (q (w 0x1dc055825f110e 0x24c29f808f1136 0x7643828246814f 0x221c049853f00ee) (w 0x5942f4409f813e 0x27c0d681b30c2e 0x24c29f80a7009a 0x23e1cc8077011e)) (q (w 0x13840bd84610ba1 0x2ac1dd830503a2 0x7b402f409f84be 0x192413380c30062) (w 0x45c04f81b30a2a 0x226c02780050d62 0x16047807704be 0x192c066816100dd)))) (q (q (q (w 0x97c002853f0a1e 0x1dc047889b0156 0x23c1ac8886800b 0x238c00a403180ee) (w 0x5400f83b8802b 0x192c13382e503a2 0xc40c081ad0a1e 0x6fc00280930a7e)) (q (w 0x1dc44d808f009e 0x117c1c08006800b 0x561f781490676 0xd4403b8277110d) (w 0x2241dc4005800a 0x35408982c4803f 0x7e166801e8063 0x2ac05780c901bd))) (q (q (w 0x1be1ee832080bf 0xd601a823701c9 0x6a03bc0970ffd 0x6e1db80cb050e) (w 0x1a5c12580550ba5 0x5c434b4055893a 0x2340af81628113 0x1a04263808f90e6)) (q (w 0x24e39c86af0e72 0x92417986ed0b21 0x1b7406082a50bce 0x187403885d305b6) (w 0x18141b280e904da 0x53446c8006813f 0x2d2053c4450336 0xa9429480a700e2))))) (q (q (q (q (w 0x5e434b86c70ff2 0x27c1f78677009a 0x85a04fc605018a 0x61c34b86770072) (w 0xaf42f3810700ee 0x1b7426883ab0182 0xe6074826d0ba6 0x43442b80710e29)) (q (w 0x68c0d580ad088a 0x181406282090bce 0x1a5c18a833100ef 0xe41f78677001a) (w 0x27e1e08605013e 0x131c39c8093082a 0x5e434b40938e72 0x24c35740af8cee))) (q (q (w 0xeac08640938e72 0x117405ac13908b2 0x24c05ec3f30352 0xb4a049c739082a) (w 0x191c14880c18e86 0xc4c1ed88990a2a 0x1abc08680b509a2 0x2bc34040c3888a)) (q (w 0x394260832100c6 0xa3c08983dd0e9e 0x43426888990522 0x30c22781b502ee) (w 0x1abc18980c107f6 0x1114302845d021a 0x62c437406385e2 0x18c06181b5015a)))) (q (q (q (w 0xeac268831307f6 0x110c222810d08ba 0x8942b2406385e2 0xfa41f78681089a) (w 0x184c30280bf005e 0x1a057c7390126 0x30618580e904da 0x18c05780c388ba)) (q (w 0x2be20a87390126 0x1ce404980630185 0x1940ab40c3882a 0x1fc11680a1054e) (w 0x1a7a032c2ad02e6 0x4ac055807f8a22 0x10f41798065026e 0xfc2ba859105b6))) (q (q (w 0x8242f380ad076a 0xe1c0218525060e 0x49402283010b42 0xab43768565023e) (w 0x151c3528665017e 0x22b430e83010baa 0x82409285e7008a 0x107c3768565023e)) (q (w 0x1a0433b8419083a 0x2bc06183e907de 0x2fc01782ad0cca 0x24c03186130c0a) (w 0xf42021c4150e72 0x139401e4045827e 0x7429b801b0a56 0x1a0407d88730982)))))) (q (q (q (q (q (w 0x2d4228843f0886 0xfcc060810d09a2 0x6e40de80888037 0xbc4124804b0b0e) (w 0x90c0f8401d8bce 0x12e27284f5007b 0x12c055803d09f1 0x31c00e403d89a2)) (q (w 0xb6c1fd801b007a 0x114430e84d10626 0x11140868181035e 0xbc406080b50886) (w 0x6e1f98613055a 0x1ce40218093082a 0x1ce43578739098e 0xf615781ba803b))) (q (q (w 0x4e0f080130c8d 0x10e21f84430705 0xf4402282710821 0x9b4022c3b7103e) (w 0x184c20f868107d2 0x194c00986ad082a 0x23740bb404b803a 0x74329804b00cb)) (q (w 0x1d62025c6af06a2 0x4d44088003010a 0x1a7c28886ae8007 0x13e41be812e810b) (w 0x107c34080850156 0x4c35684150c26 0xeac00e865304be 0x1abc032804b021a)))) (q (q (q (w 0x1122025c01d0ca6 0xec4340845f083e 0x1ab420a80fb07de 0xcac16e40898026) (w 0x114434b84b9037a 0x181434f80450086 0x23430980130d5a 0x112049c3e904da)) (q (w 0xc5c008404587d2 0x3c4079800100ce 0x15942bd85890236 0x1a5c0de8273019e) (w 0x10fc021851500aa 0x179c049847d008a 0x9b430e81810d5e 0xfa4048808d046a))) (q (q (w 0x107c05f82b10d02 0x1ab433284150c26 0x19dc025804d0026 0x181400e86530112) (w 0x403286ae8003 0x639c801d0ca6 0x6c420f808d0d01 0x194c00080370d5a)) (q (w 0xfcc04e4011803a 0x194c0088613006f 0x41fc8001003a 0x5b4122809a8003) (w 0x11c033811b0602 0x239c22f40118276 0xfa406e81a1067e 0x2fc058401d8366))))) (q (q (q (q (w 0x11fc3e240458562 0xd414b404b856a 0xd609182b50a0a 0x191c07a87230425) (w 0xb8a02ac605018a 0x7ec0034065888a 0x112044c3ef08c6 0x640a7409381ea)) (q (w 0x13e200cc09701a6 0xe00184d50156 0x5741aa833f10b9 0x14c4261846908ce) (w 0x1b642e6859b04f6 0x46c34b85650ace 0x1f2c07783370032 0x97c00087730d2a))) (q (q (w 0x184c15880bf0cee 0x1ab449e864711ba 0x6041f483b70026 0x194c00e8937011a) (w 0xc04a40198c0a 0x434228804501de 0x740c089370032 0x97c30283e9011a)) (q (w 0x24f432388dd0c26 0xe32980130d5a 0xac051828d05f5 0xb9c46882210446) (w 0xed40d985b90606 0x1de42b280488033 0x19dc00080030d02 0x23743098605017e)))) (q (q (q (w 0x24f432380190bce 0x1ab2001c65304be 0x3ec34080130b56 0x540d686130986) (w 0xec412f8033102e 0x252001c6530006 0x24c309401984b6 0x23430e8181035a)) (q (w 0x4c35686050122 0xe9434f402b8ca6 0x144426183b504c6 0x184c0b285ab0bce) (w 0x1a5c30e81990d5e 0xac340817900aa 0x4c35680010c8e 0x1814001804d0ca6))) (q (q (w 0xb7c21e80808057 0x19c035807300fa 0xf40a18531027a 0x17342a9815902b6) (w 0x15942b182e90db2 0xf615880bf0236 0x3bc3b984530085 0x1a940008465007a)) (q (w 0x13400986ad0cca 0x24430e86050006 0x184c00e85e70302 0x116329808d035a) (w 0x5640ad80990021 0x162c2ac85610ab6 0x6f407c80cf0b12 0x4615880bf009a))))))) (q (q (q (q (q (q (w 0x4434b80450d5d 0x6040d685e70c26 0x244046801d0c3a 0x181433286a50002) (w 0xc32980130d5a 0x86c15040118cee 0xd410780070096 0xa6c20786bd016e)) (q (w 0x22c0be817f05aa 0x1114173817508b6 0x179c30e83b504c6 0x12407781810306) (w 0x1de42b28213089a 0x194c009800102aa 0x5e434b80c50056 0x181433b80110d02))) (q (q (w 0x237401540118006 0x194c00886130cee 0x3bc023803c8023 0x13340d980890bce) (w 0x1a9400082dd002a 0x11940c183b10cca 0x1a7c28c8647028a 0xc02c861d023a)) (q (w 0x181432980130d5a 0xe35780110956 0x146401f87d10d3d 0x6200ac1830126) (w 0x24a412c87e90e9e 0xd44288869f0682 0x4c1d883ef01f6 0xc00a86470d5e)))) (q (q (q (w 0xfbc00986ad0c26 0x194c02c861d0762 0x112a001c6050022 0x194c0088003035a) (w 0xb1c03183e08007 0xedc1f484c1085a 0x302008c0030d02 0x561f4842d0086)) (q (w 0x15941cf82090261 0x1a0400686ed11fa 0x181400184cb002a 0xa00ac0970cee) (w 0x7635780198a82 0x184c156801508b9 0x16bc33740158006 0x1ab2015c6050cee))) (q (q (w 0xac008801d803a 0x430980150d2e 0x23c00640118006 0x44001845d086a) (w 0xc5435b8076801b 0x40478681018a 0x1a5c22e80030c0a 0x19dc0018011001a)) (q (w 0x1a04391844c801b 0x10b403180c08023 0x4400e83e90006 0x4309802f017e) (w 0x36302800d0006 0x23c340809f0d5d 0x11740068003086a 0xecc03d400d8006))))) (q (q (q (q (w 0x34c012836308f6 0x46052805b064e 0x18c37f85010f95 0x5143a788fd0112) (w 0x4400683ef0006 0x3ec07383ef014a 0xb640eb4011801a 0x19b400882430c8e)) (q (w 0x181407d8681018a 0x1abc001802f0c26 0x9e403a4011801a 0x561f780e910de) (w 0x96414811506f1 0x5405681b5088a 0xec401981390022 0xfbc07d800305e2))) (q (q (w 0xe2008c01d001a 0xfbc0018605086a 0x4400680fb0d02 0x4600186af098e) (w 0x146427281450c8d 0x474375869f0466 0x341d8866d0956 0x2a44a6806c803b)) (q (w 0x16f42e085490abe 0xc6418d82110992 0x1a7c237804108da 0x314332848d094a) (w 0x18c414402b837a 0x191c015814511fa 0x156c0ac815b0a2a 0x162c2a580830ac2)))) (q (q (q (w 0x7434b88af0b12 0x314000852f0d5e 0x181400680fb0d02 0x184c156802f0022) (w 0x6435640018006 0x27a000c6af0002 0x3ec3408003086a 0x131c00680010d5e)) (q (w 0x1872000c0030d5e 0xfcc144806500c2 0x19dc32982050002 0x23f426f80528007) (w 0x400186af0036 0x1504001400d810a 0xe357800d0d5a 0x204c2e482590ccd))) (q (q (w 0xc1fb83b1010a 0x401b80038002 0x2f43b68424801b 0x6a41f9800d0ca6) (w 0x639c80010006 0xd5c2fe40038532 0xc0008050801b 0xe1d780068003)) (q (w 0x29a000c0050001 0x10b406040118826 0x7bc007401987d2 0xe4c221805c8037) (w 0x444044401d800e 0x4621a80108057 0x24f201ac0050d5d 0x13c3274037800a)))))) (q (q (q (q (q (w 0xa0a01cc0010bfa 0x4142403d8002 0x10600080d0807f 0x99a021c00101c1) (w 0x416740458002 0x1260008358808f 0xf1a025c0010789 0x41e440518002)) (q (w 0x15600083cc80a7 0x67202cc00101d9 0x41f3405b8002 0x18600083fc80bb) (w 0x102a031c0010805 0x421340658002 0x1ae000842880cf 0xea036c0010871))) (q (q (w 0x419c403b8002 0x1d6000825480e7 0x22027c001009d 0x405940098002) (w 0x1e6000807880ef 0xc200fc001003d 0xb2401b40018002 0xc400280b88063)) (q (w 0xb2400286468063 0x144c32240378062 0xc43258031006e 0x2841d180028063) (w 0xec002807e8007 0xc639b80350062 0xde0208043001d 0xee02180770079)))) (q (q (q (w 0x3c020810b00d9 0xee02280010076 0xd4a01ec10500c9 0xcc01240418062) (w 0xc400c83ef0762 0x110c0058066804b 0x5600a8025020e 0x9634380050645)) (q (w 0x1ac03981210015 0x3da01ec079007a 0x92031c06302a6 0xf6402040258062) (w 0xe7c2714025804a 0x106025800b0a6a 0xb8439c803d02ed 0x4b4003403d8a82))) (q (q (w 0xea4105843500aa 0x12c1298040800f 0x3401e831e8083 0xfe4329400d800a) (w 0xe4002831f009e 0xc2c015400d801a 0x18406686d08057 0x3c1df810b05ee)) (q (w 0x114000801f00b6 0x140400d400f8062 0x20c41a0814b0e96 0x6e1d883ef094a) (w 0x20a200ac0330029 0x10d402386dd021a 0x21c1298002803f 0xdfc01b81b5005a))))) (q (q (q (q (w 0x21cc04683330096 0x3a41db8163097e 0x77a001c3e90062 0x46433b88c5005e) (w 0xbe4258652805b 0x1a0418a813300fd 0x191c007803b0096 0x9439c80150cee)) (q (w 0x1aa00ac2f1044e 0x2e231800b00a2 0xd7c0118021007d 0x3a41d8831304f2) (w 0x1bc086402187de 0x15c01080411052 0x7c0da800b0e9e 0xea41f783b10272))) (q (q (w 0xaa005c045044e 0xfbc323800b088a 0x18a005c2270752 0xc54026834b0176) (w 0x1a04033867700e2 0x11c004800700ba 0xc408c808f086a 0x940168680800f)) (q (w 0x1c00180098e72 0x2c00a8227004a 0x22001c11905e2 0xc22280110032) (w 0x46417880150016 0x4c0054003844e 0x4a003c2270752 0x1454001802f0e72)))) (q (q (q (w 0xe0028227001a 0x17c0668017028d 0x3c000869f0096 0x19dc022849d091e) (w 0x148428a80070c8e 0x89c0348003091a 0x140068119004a 0x446e88f28003)) (q (w 0xe00285150c8e 0x1d7a003c01b00fd 0x46434088c5083e 0x108400e40098c26) (w 0x10c03a802905f2 0xfa402c814100b6 0x6cc49b8009076e 0x19dc2a086530092))) (q (q (w 0xc3098183000e 0x94323861d008a 0x42978005001a 0xe39c80310a2a) (w 0x1ce40b5805311e5 0x400285150006 0x14013868e8003 0x6369800d0002)) (w 0x1ce40874003806a 0x30002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h92 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722816 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1037 u92 92),Z2263,Z3933⟩,⟨Z305,(R (R Z1337 u92 92) u122 122),Z2639,Z4121⟩,⟨Z546,(R Z1656 u128 128),(R u121 Z2942 121),Z546⟩,⟨Z777,(R u101 Z1939 101),Z3521,Z777⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1110 85),(R u112 Z2356 112),(R Z3980 u127 127)⟩,⟨Z402,(R u85 Z1488 85),(R u120 Z2674 120),Z4152⟩,⟨(R (R Z589 u28 28) u44 44),Z1751,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R (R Z589 u28 28) u44 44)⟩,⟨Z811,(R u112 Z2046 112),Z3665,Z811⟩⟩,⟨⟨Z149,Z1180,(R u112 Z2412 112),Z4051⟩,⟨Z472,Z1538,(R u101 (R u85 Z2745 85) 101),Z472⟩,⟨Z647,Z1799,(R u64 Z3268 64),Z647⟩,⟨Z920,Z2117,Z3817,Z920⟩⟩,⟨⟨Z190,(R u120 Z1227 120),(R u121 Z2516 121),Z4090⟩,⟨Z505,Z1580,(R u120 Z2839 120),Z505⟩,⟨Z718,Z1869,Z3395,Z718⟩,⟨Z962,(R Z2219 u123 123),Z3908,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),(R u112 Z2268 112),(R Z3939 u127 127)⟩,⟨Z334,Z1341,(R Z2645 u123 123),Z4126⟩,⟨Z551,(R u101 (R u65 Z1692 65) 101),(R u59 (R u57 Z3000 57) 59),Z551⟩,⟨Z782,(R u37 Z1959 37),Z3568,Z782⟩⟩,⟨⟨(R u1 Z104 1),Z1129,Z2365,Z4021⟩,⟨(R u1 Z417 1),Z1507,(R u120 Z2684 120),(R Z4160 u127 127)⟩,⟨Z596,Z1755,(R u121 Z3137 121),Z596⟩,⟨(R u112 Z816 112),Z2050,Z3708,(R u112 Z816 112)⟩⟩,⟨⟨Z159,Z1199,Z2421,Z4063⟩,⟨Z488,Z1542,(R Z2777 u56 56),Z488⟩,⟨Z663,Z1809,Z3317,Z663⟩,⟨Z924,(R (R Z2143 u44 44) u58 58),Z3866,Z924⟩⟩,⟨⟨Z261,(R u121 Z1268 121),Z2560,Z4099⟩,⟨Z509,Z1587,(R u120 Z2888 120),Z509⟩,⟨Z723,(R u101 Z1890 101),Z3437,Z723⟩,⟨Z971,(R u112 Z2250 112),(R Z3917 u127 127),Z971⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1086 21),(R u101 Z2320 101),Z3951⟩,⟨Z346,(R (R Z1390 u92 92) u123 123),Z2651,Z4131⟩,⟨Z557,Z1712,(R u59 (R u57 Z3010 57) 59),Z557⟩,⟨Z789,(R u101 Z1996 101),Z3615,Z789⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1157 85),(R u112 Z2369 112),(R Z4033 u127 127)⟩,⟨(R u65 Z443 65),Z1519,Z2689,(R Z4167 u127 127)⟩,⟨(R Z614 u92 92),Z1760,(R (R Z3183 u58 58) u61 61),(R Z614 u92 92)⟩,⟨(R u112 Z822 112),(R u120 (R u112 Z2054 112) 120),Z3715,(R u112 Z822 112)⟩⟩,⟨⟨Z176,(R u120 Z1217 120),(R u112 Z2470 112),Z4072⟩,⟨Z495,Z1546,(R u120 Z2793 120),Z495⟩,⟨(R Z669 u69 69),Z1818,Z3322,(R Z669 u69 69)⟩,⟨Z929,(R Z2166 u122 122),Z3876,Z929⟩⟩,⟨⟨Z287,Z1288,Z2580,Z4104⟩,⟨Z513,Z1606,(R (R u120 Z2907 120) u128 128),Z513⟩,⟨Z747,(R u101 Z1898 101),Z3458,Z747⟩,⟨(R Z983 u81 81),(R u112 Z2255 112),Z3923,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1106 85),Z2336,Z3968⟩,⟨Z369,(R u85 Z1475 85),Z2661,Z4146⟩,⟨Z565,Z1729,(R u59 (R u57 Z3014 57) 59),Z565⟩,⟨Z806,Z2011,Z3653,Z806⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),Z2374,Z4042⟩,⟨Z455,Z1532,Z2697,Z455⟩,⟨Z619,Z1773,(R (R Z3206 u122 122) u128 128),Z619⟩,⟨Z883,(R u121 Z2096 121),Z3780,Z883⟩⟩,⟨⟨Z181,Z1222,(R (R u112 Z2484 112) u128 128),Z4082⟩,⟨Z501,Z1560,Z2797,Z501⟩,⟨Z694,(R Z1844 u44 44),Z3334,Z694⟩,⟨(R Z934 u81 81),Z2170,Z3896,(R Z934 u81 81)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1313 u25 25) u58 58),(R Z2592 u122 122),Z4112⟩,⟨Z542,Z1646,(R (R u120 Z2911 120) u128 128),Z542⟩,⟨Z761,(R u101 Z1934 101),Z3500,Z761⟩,⟨(R Z1013 u28 28),Z2259,Z3928,(R Z1013 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1040 u92 92),Z2264,Z3935⟩,⟨Z308,(R (R Z1338 u92 92) u122 122),(R Z2641 u123 123),Z4122⟩,⟨Z547,(R (R Z1657 u92 92) u128 128),(R u121 Z2943 121),Z547⟩,⟨Z778,(R u101 Z1941 101),Z3524,Z778⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),(R u112 Z2358 112),Z3997⟩,⟨Z403,Z1496,(R u120 Z2678 120),(R Z4153 u127 127)⟩,⟨(R (R Z590 u28 28) u44 44),Z1752,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R Z590 u28 28) u44 44)⟩,⟨(R u112 Z812 112),(R u120 Z2047 120),Z3668,(R u112 Z812 112)⟩⟩,⟨⟨Z150,Z1182,(R u112 Z2413 112),Z4052⟩,⟨Z474,Z1539,Z2753,Z474⟩,⟨Z648,Z1800,(R u64 Z3271 64),Z648⟩,⟨Z921,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3830,Z921⟩⟩,⟨⟨Z191,(R u120 Z1228 120),(R Z2537 u81 81),Z4092⟩,⟨Z506,Z1582,(R u120 Z2842 120),Z506⟩,⟨Z720,Z1870,Z3432,Z720⟩,⟨Z967,(R Z2220 u123 123),Z3910,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),Z2273,Z3940⟩,⟨Z335,Z1379,(R Z2646 u123 123),Z4127⟩,⟨Z554,(R u101 (R u65 Z1698 65) 101),(R u59 (R u57 Z3001 57) 59),Z554⟩,⟨Z783,(R u101 Z1985 101),Z3569,Z783⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),(R u112 Z2366 112),Z4024⟩,⟨(R u65 Z434 65),Z1511,(R u120 Z2685 120),(R Z4161 u127 127)⟩,⟨Z600,Z1756,(R u121 Z3138 121),Z600⟩,⟨(R u112 Z818 112),(R u120 (R u112 Z2051 112) 120),Z3710,(R u112 Z818 112)⟩⟩,⟨⟨Z160,Z1213,(R u112 Z2463 112),(R Z4064 u127 127)⟩,⟨Z489,Z1543,(R u120 Z2790 120),Z489⟩,⟨(R Z665 u69 69),Z1811,Z3318,(R Z665 u69 69)⟩,⟨Z925,Z2156,Z3868,Z925⟩⟩,⟨⟨Z262,(R u121 Z1271 121),(R (R Z2562 u49 49) u58 58),Z4100⟩,⟨Z510,Z1591,(R u120 Z2897 120),Z510⟩,⟨Z724,(R u101 Z1891 101),Z3439,Z724⟩,⟨Z972,Z2251,Z3918,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1103 85),Z2325,Z3958⟩,⟨(R Z347 u69 69),(R (R Z1391 u92 92) u123 123),Z2655,(R Z4132 u127 127)⟩,⟨Z558,Z1724,(R u59 (R u57 Z3011 57) 59),Z558⟩,⟨Z791,(R u101 Z1997 101),Z3616,Z791⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1159 85),(R u112 Z2370 112),Z4037⟩,⟨(R u65 Z447 65),Z1527,(R u120 Z2690 120),(R u65 Z447 65)⟩,⟨(R Z616 u92 92),Z1761,Z3192,(R Z616 u92 92)⟩,⟨(R u112 Z823 112),(R u112 Z2055 112),Z3756,(R u112 Z823 112)⟩⟩,⟨⟨Z177,(R u120 Z1218 120),(R u112 Z2474 112),Z4076⟩,⟨Z497,Z1547,(R u120 Z2794 120),Z497⟩,⟨(R Z670 u69 69),(R Z1839 u44 44),Z3325,(R Z670 u69 69)⟩,⟨(R Z930 u81 81),(R Z2167 u122 122),Z3881,(R Z930 u81 81)⟩⟩,⟨⟨Z288,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2588 u122 122),Z4106⟩,⟨Z517,(R Z1627 u28 28),(R u120 Z2908 120),Z517⟩,⟨Z748,(R u101 (R Z1904 u69 69) 101),Z3460,Z748⟩,⟨(R Z985 u81 81),(R u112 Z2256 112),Z3925,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1107 85),Z2346,Z3971⟩,⟨Z378,(R u85 Z1481 85),Z2662,(R Z4147 u127 127)⟩,⟨(R Z586 u28 28),Z1732,(R u59 (R u57 Z3015 57) 59),(R Z586 u28 28)⟩,⟨(R u112 Z807 112),(R (R Z2035 u48 48) u56 56),Z3656,(R u112 Z807 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),Z2375,Z4047⟩,⟨Z459,Z1533,(R u37 (R u21 Z2710 21) 37),Z459⟩,⟨Z621,Z1775,(R (R Z3207 u122 122) u128 128),Z621⟩,⟨Z894,(R u121 Z2100 121),Z3783,Z894⟩⟩,⟨⟨Z183,(R u120 Z1223 120),(R (R u112 Z2485 112) u128 128),Z4083⟩,⟨Z502,Z1563,Z2799,Z502⟩,⟨Z697,Z1845,Z3337,Z697⟩,⟨Z936,Z2203,Z3897,Z936⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1314 u28 28) u58 58),(R Z2593 u122 122),(R Z4113 u127 127)⟩,⟨Z543,(R Z1653 u92 92),(R u121 Z2939 121),Z543⟩,⟨Z772,(R u101 Z1936 101),Z3509,Z772⟩,⟨(R Z1014 u28 28),(R u112 Z2260 112),Z3929,(R Z1014 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1041 u92 92),(R u112 Z2266 112),Z3937⟩,⟨Z331,(R Z1339 u122 122),(R Z2642 u123 123),(R Z4123 u127 127)⟩,⟨Z548,(R (R Z1658 u92 92) u128 128),(R u121 Z2944 121),Z548⟩,⟨Z779,Z1957,Z3564,Z779⟩⟩,⟨⟨Z87,(R u85 Z1112 85),(R u112 Z2359 112),Z4011⟩,⟨Z404,Z1500,(R u120 Z2679 120),Z4156⟩,⟨(R (R Z591 u28 28) u44 44),Z1753,(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z591 u28 28) u44 44)⟩,⟨(R u112 Z813 112),(R u112 Z2048 112),Z3670,(R u112 Z813 112)⟩⟩,⟨⟨Z156,Z1188,(R u112 Z2415 112),Z4055⟩,⟨Z475,Z1540,Z2770,Z475⟩,⟨Z654,Z1801,(R u64 Z3277 64),Z654⟩,⟨Z922,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3854,Z922⟩⟩,⟨⟨Z247,Z1229,Z2541,Z4097⟩,⟨Z507,Z1584,(R Z2858 u127 127),Z507⟩,⟨Z721,(R u37 (R Z1888 u5 5) 37),Z3433,Z721⟩,⟨Z969,(R Z2221 u123 123),Z3911,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1066 85),(R u101 Z2304 101),Z3944⟩,⟨Z336,Z1384,Z2647,Z4128⟩,⟨Z555,(R u101 (R u65 Z1703 65) 101),(R u59 (R u57 Z3002 57) 59),Z555⟩,⟨Z785,(R u101 Z1986 101),Z3570,Z785⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1132 21),(R u112 Z2367 112),Z4031⟩,⟨(R u65 Z440 65),Z1512,(R u120 Z2686 120),Z4165⟩,⟨Z606,Z1757,(R u121 Z3150 121),Z606⟩,⟨(R u112 Z819 112),(R u112 Z2052 112),Z3712,(R u112 Z819 112)⟩⟩,⟨⟨Z161,(R u120 Z1215 120),(R u112 Z2465 112),Z4065⟩,⟨Z491,Z1544,(R u120 Z2791 120),Z491⟩,⟨(R Z666 u69 69),Z1813,Z3319,(R Z666 u69 69)⟩,⟨Z926,Z2158,Z3874,Z926⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1274 121),(R (R Z2563 u49 49) u58 58),(R Z4101 u127 127)⟩,⟨Z511,Z1596,(R u120 Z2901 120),Z511⟩,⟨Z735,(R u101 Z1894 101),Z3452,Z735⟩,⟨Z980,Z2253,Z3919,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1104 85),Z2329,Z3959⟩,⟨(R Z349 u69 69),(R (R Z1392 u92 92) u123 123),Z2656,Z4143⟩,⟨Z559,Z1726,(R u59 (R u57 Z3012 57) 59),Z559⟩,⟨Z794,(R u101 Z2000 101),Z3620,Z794⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R u112 Z2371 112),Z4038⟩,⟨(R u65 Z449 65),Z1529,(R u120 Z2691 120),(R u65 Z449 65)⟩,⟨(R Z617 u92 92),Z1763,Z3204,(R Z617 u92 92)⟩,⟨Z824,(R u120 (R u112 Z2057 112) 120),Z3763,Z824⟩⟩,⟨⟨Z178,Z1219,(R u112 Z2476 112),Z4077⟩,⟨Z499,Z1551,(R u120 Z2795 120),Z499⟩,⟨Z671,Z1841,Z3327,Z671⟩,⟨(R Z932 u81 81),(R Z2168 u122 122),Z3889,(R Z932 u81 81)⟩⟩,⟨⟨Z289,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2589 u122 122),Z4107⟩,⟨Z518,Z1635,(R (R u120 Z2909 120) u128 128),Z518⟩,⟨Z749,(R u101 Z1932 101),Z3462,Z749⟩,⟨Z989,Z2257,Z3926,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1108 85),Z2347,Z3978⟩,⟨Z396,(R u85 Z1482 85),Z2663,Z4149⟩,⟨(R Z587 u44 44),Z1749,Z3052,(R Z587 u44 44)⟩,⟨Z809,(R u112 Z2042 112),Z3660,Z809⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),Z2402,Z4048⟩,⟨Z463,Z1536,(R u101 (R u85 Z2736 85) 101),Z463⟩,⟨Z622,Z1791,(R (R Z3210 u122 122) u128 128),Z622⟩,⟨Z898,(R u121 Z2102 121),Z3810,Z898⟩⟩,⟨⟨Z187,(R u120 Z1224 120),(R (R u112 Z2486 112) u128 128),Z4084⟩,⟨Z503,Z1569,Z2804,Z503⟩,⟨Z700,Z1865,Z3339,Z700⟩,⟨Z945,Z2214,Z3906,Z945⟩⟩,⟨⟨(R Z298 u69 69),Z1331,Z2594,Z4114⟩,⟨Z544,(R (R Z1654 u92 92) u128 128),(R u121 Z2940 121),Z544⟩,⟨Z773,(R u101 Z1937 101),Z3512,Z773⟩,⟨(R Z1015 u28 28),(R u112 Z2261 112),Z3930,(R Z1015 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 (R Z1059 u5 5) 21),(R u112 Z2267 112),Z3938⟩,⟨Z332,(R (R Z1340 u92 92) u122 122),(R Z2644 u123 123),Z4125⟩,⟨Z550,(R u37 (R u1 Z1672 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z550⟩,⟨Z780,Z1958,Z3566,Z780⟩⟩,⟨⟨(R u1 Z103 1),Z1128,Z2361,(R Z4015 u127 127)⟩,⟨Z405,Z1501,(R u120 Z2680 120),Z4157⟩,⟨Z593,Z1754,(R (R (R Z3104 u92 92) u122 122) u128 128),Z593⟩,⟨Z815,(R u120 Z2049 120),Z3690,Z815⟩⟩,⟨⟨Z158,Z1194,(R u112 Z2417 112),Z4062⟩,⟨Z478,Z1541,(R Z2776 u56 56),Z478⟩,⟨Z660,Z1808,(R u64 (R (R Z3285 u48 48) u56 56) 64),Z660⟩,⟨Z923,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3861,Z923⟩⟩,⟨⟨Z258,(R u121 Z1265 121),Z2554,Z4098⟩,⟨Z508,Z1585,(R u120 Z2886 120),Z508⟩,⟨Z722,(R u101 Z1889 101),Z3436,Z722⟩,⟨Z970,(R Z2222 u123 123),Z3915,Z970⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2311 101),Z3948⟩,⟨Z344,(R (R Z1389 u92 92) u123 123),Z2650,Z4130⟩,⟨Z556,(R u101 (R u65 Z1704 65) 101),(R u59 (R u57 Z3003 57) 59),Z556⟩,⟨Z788,(R u101 Z1995 101),Z3613,Z788⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),(R u112 Z2368 112),Z4032⟩,⟨(R u65 Z441 65),Z1518,Z2687,(R Z4166 u127 127)⟩,⟨(R Z612 u92 92),Z1758,Z3158,(R Z612 u92 92)⟩,⟨(R u112 Z821 112),(R u120 Z2053 120),Z3713,(R u112 Z821 112)⟩⟩,⟨⟨Z175,Z1216,(R u112 Z2468 112),Z4069⟩,⟨Z492,Z1545,(R u120 Z2792 120),Z492⟩,⟨(R Z668 u69 69),Z1814,Z3321,(R Z668 u69 69)⟩,⟨Z927,(R Z2164 u122 122),Z3875,Z927⟩⟩,⟨⟨Z284,(R u121 Z1277 121),(R (R Z2565 u49 49) u58 58),(R Z4102 u127 127)⟩,⟨Z512,(R Z1603 u127 127),(R (R u120 Z2906 120) u128 128),Z512⟩,⟨Z745,(R u101 Z1895 101),Z3456,Z745⟩,⟨Z982,(R u112 Z2254 112),Z3922,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1105 85),Z2335,(R Z3960 u127 127)⟩,⟨(R Z352 u69 69),(R Z1393 u123 123),Z2657,Z4145⟩,⟨Z560,Z1728,(R u59 (R u57 Z3013 57) 59),Z560⟩,⟨Z805,Z2009,Z3651,Z805⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2372,Z4040⟩,⟨(R u65 Z450 65),Z1530,(R u120 Z2692 120),(R u65 Z450 65)⟩,⟨Z618,Z1765,(R (R Z3205 u122 122) u128 128),Z618⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2093 121),Z3776,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z180,(R u120 Z1221 120),(R (R u112 Z2482 112) u128 128),(R Z4078 u127 127)⟩,⟨Z500,Z1559,Z2796,Z500⟩,⟨Z692,(R Z1842 u44 44),Z3328,Z692⟩,⟨(R Z933 u81 81),(R Z2169 u122 122),Z3895,(R Z933 u81 81)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2591 u122 122),Z4111⟩,⟨Z541,Z1640,(R (R u120 Z2910 120) u128 128),Z541⟩,⟨Z751,(R u101 Z1933 101),Z3467,Z751⟩,⟨(R Z1011 u28 28),Z2258,Z3927,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1109 85),Z2348,Z3979⟩,⟨Z401,(R u85 Z1487 85),Z2667,Z4151⟩,⟨(R (R Z588 u28 28) u44 44),Z1750,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z588 u28 28) u44 44)⟩,⟨(R u112 Z810 112),(R u120 (R u112 Z2045 112) 120),Z3663,(R u112 Z810 112)⟩⟩,⟨⟨Z141,(R u85 Z1171 85),(R u112 Z2409 112),(R Z4049 u127 127)⟩,⟨Z471,Z1537,(R u101 (R u85 Z2742 85) 101),Z471⟩,⟨Z645,Z1796,(R u64 Z3265 64),Z645⟩,⟨Z901,(R u121 Z2106 121),Z3816,Z901⟩⟩,⟨⟨Z189,(R u120 Z1226 120),(R (R u112 Z2487 112) u128 128),Z4088⟩,⟨Z504,Z1573,(R u120 Z2838 120),Z504⟩,⟨Z709,Z1866,Z3380,Z709⟩,⟨Z946,(R Z2217 u123 123),Z3907,Z946⟩⟩,⟨⟨Z300,(R (R Z1336 u92 92) u122 122),Z2630,Z4119⟩,⟨Z545,(R (R Z1655 u92 92) u128 128),(R u121 Z2941 121),Z545⟩,⟨Z775,(R u101 Z1938 101),Z3517,Z775⟩,⟨(R Z1036 u92 92),(R u112 Z2262 112),Z3932,(R Z1036 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
