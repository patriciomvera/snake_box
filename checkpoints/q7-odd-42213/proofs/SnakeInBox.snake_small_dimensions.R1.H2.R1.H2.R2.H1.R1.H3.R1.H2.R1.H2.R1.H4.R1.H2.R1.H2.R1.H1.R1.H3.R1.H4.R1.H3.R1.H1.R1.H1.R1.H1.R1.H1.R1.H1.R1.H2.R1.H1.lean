import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569962 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (lf 1384489) (lf 15906513101) (lf 69826572574823)) (node (node (lf 110510650499205) (lf 2064414) (lf 110510650499205) (lf 110510650499205)) (lf 16040452239) (lf 51132995510293) (lf 16712016057)) (node (node (lf 1237015) (lf 16913317990) (lf 1237015) (lf 1237015)) (lf 1116994424628740248) (lf 139103322218701) (lf 3277079)) (node (lf 51129237069845) (lf 8412670170696942895236) (lf 1603340847750594628) (lf 3293509))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 7449731087) (lf 140203773452463)) (node (node (lf 112710479093893) (lf 123157516910646) (lf 112710479093893) (lf 112710479093893)) (lf 91882494582086001678942224) (lf 122609976533143) (lf 1720444884832075870)) (node (lf 47832446984199) (lf 851282596235411612) (lf 69825498701855) (lf 3522845)) (node (lf 10551960982613777399822) (lf 118210990497927) (lf 130857454854310) (lf 3293515))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 62127843418185) (lf 132507192107217)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (lf 33538661834773) (lf 136903762026697) (lf 141304358969569)) (node (lf 1261021641035644936) (lf 69823216607263) (lf 1008928926708973774) (lf 3195179)) (node (lf 29139809902597) (lf 119311039013063) (lf 136904835899593) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 16912678936) (lf 22541666164741) (lf 22541666164741)) (lf 3288719375) (lf 132506252353741) (lf 811091)) (node (node (lf 29138736029701) (lf 139652204838996) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091751) (lf 14967087323) (lf 3318163)) (node (lf 7969714099905612644488) (lf 1614019) (lf 123710025113761) (lf 3424567)) (node (lf 30239724199943) (lf 12175328519692063703106) (lf 1958123) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 15906611405) (lf 69826572574767)) (node (node (lf 92919001391241) (lf 2031651) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 12544200348022960848916) (lf 8523833403)) (node (node (lf 17044108140551) (lf 2031851) (lf 17044108140551) (lf 17044108140551)) (lf 4094124083) (lf 139103053652125) (lf 3424537)) (node (lf 103914654638235) (lf 56630151028807) (lf 1062977070777794724) (lf 3293511))) (node (node (node (lf 13221568645) (lf 3244411) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 16040730831) (lf 9372022478413690945710)) (node (node (lf 113809185431687) (lf 16644489270) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 118761685827734) (lf 14093884496544365527102)) (node (lf 100615582834835) (lf 4228341791) (lf 69825364418639) (lf 3227941)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 130857387475110) (lf 3342673))) (node (node (node (lf 10134560903) (lf 16912613392) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 53331750363153) (lf 141303419363505)) (node (node (lf 82814444134824463330082835) (lf 13422649416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136125476) (lf 123709622395033) (lf 141304224686305)) (node (lf 153933305774088) (lf 139650796044462) (lf 1843297) (lf 3326251)) (node (lf 55528894341157) (lf 128106595147913) (lf 136905372803241) (lf 3277149))) (node (node (node (lf 40134926016521) (lf 123155772080156) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 123709085524113) (lf 2072825)) (node (node (lf 46732801187861) (lf 15033262176) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 53332555817045) (lf 3449251)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 123709890896033) (lf 3391803)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 13429734148749316948012) (lf 3457381)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 5436465223) (lf 110620845065368920025317422)) (node (node (lf 7379454313395251101828) (lf 16644374568) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941055115281) (lf 1761367) (lf 17249050845)) (node (node (lf 47830433718279) (lf 16644964464) (lf 47830433718279) (lf 47830433718279)) (lf 12685107355) (lf 53332690034775) (lf 3244315)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 1612349146651181094) (lf 3424585))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 16040845519) (lf 62129722499121)) (node (node (lf 10035389090457605750796) (lf 14227767363) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1080961229026328720) (lf 136903762043093) (lf 140754603065566)) (node (lf 118209782161559) (lf 8523341879) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 303139) (lf 44535120453701) (lf 136905372803303) (lf 3473749))) (node (node (node (lf 13355835527) (lf 109961363914776) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 84672462880915) (lf 139651399532616) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674136010772) (lf 9150593986187843240088) (lf 1157564758855909600)) (node (lf 101715631349911) (lf 21475344444) (lf 193520556818524) (lf 3375413)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 9150666052579048063144) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 139648446742556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 8855378520966094717072) (lf 2072805)) (node (node (lf 117108257235091) (lf 139653010145376) (lf 117108257235091) (lf 117108257235091)) (lf 104465886920854) (lf 53332555702301) (lf 3383707)) (node (lf 50029859676187) (lf 97926090784102505085681668) (lf 9445746397716005191840) (lf 3408193)) (node (lf 100616656707719) (lf 6241787981) (lf 139104396091597) (lf 3408231)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 128105521225897) (lf 6375989319) (lf 132507192058031)) (node (node (lf 86321394720901) (lf 16644472884) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 47832446984211) (lf 17047683198) (lf 47832446984211) (lf 47832446984211)) (lf 4094074909) (lf 69825498701911) (lf 3375389)) (node (lf 34636696870935) (lf 98531217821735768159698950) (lf 131407277777095) (lf 3162443))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 7674638247921714299016) (lf 2031683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959873587) (lf 123709622509721) (lf 141304359002361)) (node (lf 963853893275631750) (lf 69823216705591) (lf 140202833862871) (lf 3457321)) (node (lf 1368227) (lf 1477220814650114056) (lf 136904835915945) (lf 3408215))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 29139004465171) (lf 14227955796) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036711958) (lf 6241869851) (lf 3227907)) (node (lf 119307817394313) (lf 565315) (lf 123710025212113) (lf 3506485)) (node (lf 56628003282983) (lf 8560262142083443753096) (lf 909419) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 15033171998) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 6107619411) (lf 17249018089)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (lf 136901614297241) (lf 139103322218715) (lf 3244301)) (node (lf 120409073885339) (lf 112713432342661) (lf 6913040483) (lf 3522881)) (node (lf 127005875298439) (lf 7315628109) (lf 8855504637150434525356) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 14832738501) (lf 62129856897103)) (node (node (lf 92919001325701) (lf 17046683678) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 1531274456545771588) (lf 141303956054201)) (node (node (lf 17044108140563) (lf 139653412798566) (lf 17044108140563) (lf 17044108140563)) (lf 1116994424494424216) (lf 123709890863261) (lf 3293463)) (node (lf 10478164998020038606868) (lf 8412670172895966150788) (lf 1603340847750594596) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 100949364644900102929432590) (lf 9372026984762366017742)) (node (node (lf 1171471) (lf 125356540198966) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 122060287959238) (lf 1720444884832075838)) (node (lf 84022336846697872777953286) (lf 1135011022429913260) (lf 69825364451415) (lf 3359007)) (node (lf 10551960982613777367054) (lf 127007083520135) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 62128917192781) (lf 141303419363561)) (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 119311307448473) (lf 141304358904033)) (node (lf 153933305790484) (lf 140200551866551) (lf 1144037465621479638) (lf 3244331)) (node (lf 55528894308389) (lf 128107132035271) (lf 136904835899561) (lf 3359067))) (node (node (node (lf 40133852209157) (lf 139648178307096) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 123709085556881) (lf 811059)) (node (node (lf 46730922074117) (lf 16644751446) (lf 46730922074117) (lf 46730922074117)) (lf 105015777091735) (lf 14967070875) (lf 3326211)) (node (lf 7969822190145161576596) (lf 1630403) (lf 141302345490593) (lf 3473719)) (node (lf 56628540203047) (lf 1695949) (lf 1941613) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 1333088032240467976) (lf 15906480269) (lf 69826438291535)) (node (node (lf 110511187435657) (lf 2031779) (lf 110511187435657) (lf 110511187435657)) (lf 3288719377) (lf 1531274456545656852) (lf 8255135803)) (node (node (lf 30238650343447) (lf 2064491) (lf 30238650343447) (lf 30238650343447)) (lf 8254890043) (lf 9298167940976811344076) (lf 3473689)) (node (lf 103914654638221) (lf 56630687899719) (lf 1892455) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3277179) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 14027448463) (lf 1974385)) (node (node (lf 113261375774854) (lf 16912924726) (lf 113261375774854) (lf 113261375774854)) (lf 132503030800529) (lf 122060220711062) (lf 141304358887647)) (node (lf 118207768879251) (lf 8523341883) (lf 52232641437727) (lf 3309861)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 136904835916005) (lf 3375445))) (node (node (node (lf 11208302727) (lf 139647641436176) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 62127843385361) (lf 132507057856721)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125460) (lf 136904298930329) (lf 141303956250849)) (node (lf 84122774184073) (lf 4228358193) (lf 53332690051153) (lf 3522863)) (node (lf 55528894275589) (lf 128107668971721) (lf 132506789159081) (lf 3293533))) (node (node (node (lf 40134926082057) (lf 131951865233436) (lf 40134926082057) (lf 40134926082057)) (lf 7449468943) (lf 132505178546321) (lf 2040037)) (node (node (lf 46732801122309) (lf 131956428636256) (lf 46732801122309) (lf 46732801122309)) (lf 104465954168998) (lf 51133398294557) (lf 3482023)) (node (lf 1269787) (lf 46734143692805) (lf 141302345375905) (lf 3277117)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 13429720636300764741676) (lf 3506533)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 6376005711) (lf 110621361574202983892762670)) (node (node (lf 15944059559941) (lf 16912810024) (lf 15944059559941) (lf 15944059559941)) (lf 62125695672361) (lf 52232641372183) (lf 16980484317)) (node (node (lf 47832447000599) (lf 16913399920) (lf 47832447000599) (lf 47832447000599)) (lf 1548349) (lf 69825498701915) (lf 3277083)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 1612345298024710182) (lf 3457353))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 16040714383) (lf 1657386792662171728)) (node (node (lf 10035389090457605750792) (lf 15033172035) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3691421747) (lf 119311441764505) (lf 140754603065534)) (node (lf 118209782145171) (lf 4228243487) (lf 123710025195735) (lf 3375401)) (node (lf 319523) (lf 40136939708425) (lf 132506789404873) (lf 3490133))) (node (node (node (lf 11208417415) (lf 116558433779736) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 1794139) (lf 3162371)) (node (lf 119307280507017) (lf 175926021685296) (lf 1585320401457348688) (lf 3391797)) (node (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 8855486620552901755048) (lf 3342687))) (node (node (node (lf 84122371432583) (lf 12214255646) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 5839167571) (lf 2072789)) (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297269) (lf 51132995575837) (lf 3178761)) (node (lf 10404369013426366930962) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 3440961)) (node (lf 127005875314855) (lf 7315529805) (lf 139104396091565) (lf 3424615)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 7449731143) (lf 140203907735759)) (node (node (lf 95118293082253) (lf 16912908340) (lf 95118293082253) (lf 95118293082253)) (lf 7583703081) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 30238650327047) (lf 17047715966) (lf 30238650327047) (lf 30238650327047)) (lf 11658617006051033448476) (lf 53332690001951) (lf 3391773)) (node (lf 52228882882575) (lf 118211393167559) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 62128917192783) (lf 1657386792661942320)) (node (node (lf 7674638256168252850316) (lf 2031811) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 136903762043081) (lf 141304359002353)) (node (lf 963870385950048390) (lf 69823216705567) (lf 140202833862863) (lf 3506473)) (node (lf 1351717) (lf 1477224663142154248) (lf 128108608430249) (lf 3424599))) (node (node (node (lf 22541666164743) (lf 10201423896) (lf 22541666164743) (lf 22541666164743)) (lf 1433647) (lf 123709085556937) (lf 1007715)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 1396146124410372118) (lf 6376087635) (lf 3252619)) (node (lf 119309428072601) (lf 581699) (lf 141302345490653) (lf 3522869)) (node (lf 30239321546759) (lf 647245) (lf 876643) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 15435874334) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 5839151123) (lf 17249018073)) (node (node (lf 117108525670533) (lf 15435915366) (lf 117108525670533) (lf 117108525670533)) (lf 136901614280857) (lf 123709890977949) (lf 3457297)) (node (lf 102265051635858) (lf 117111478853765) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 6715398561535624495238) (lf 7315496973) (lf 9298240007368015970476) (lf 3178861))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 15906480325) (lf 62129856897071)) (node (node (lf 110511187370117) (lf 12215148598) (lf 110511187370117) (lf 110511187370117)) (lf 3288719401) (lf 1531274456545771540) (lf 1153058409375531192)) (node (node (lf 30238247673875) (lf 16107044971) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 139103322218653) (lf 3375385)) (node (lf 10478164998020038557708) (lf 1630279) (lf 1603336999258325028) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 25840603766799) (lf 126456051843126) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 999917878962077846) (lf 1720444884831944766)) (node (lf 84023517438318590189256710) (lf 1564735) (lf 52232909938719) (lf 3440927)) (node (lf 88521223381137) (lf 127008023109831) (lf 127558852591782) (lf 3359055))) (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 53331750395921) (lf 132507192074449)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 33538661720085) (lf 136903762026649) (lf 141304224751857)) (node (lf 1261021641035644936) (lf 140200551833775) (lf 1144037465621479630) (lf 3260715)) (node (lf 55528088969221) (lf 114912455614601) (lf 128108474212521) (lf 3178845))) (node (node (node (lf 22541666230281) (lf 10469228572) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 132505178579089) (lf 679987)) (node (node (lf 46732801155093) (lf 16913186902) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 122060556427418) (lf 3350935)) (node (lf 7969822186296669536392) (lf 1613893) (lf 123709890961617) (lf 3506487)) (node (lf 56628003266567) (lf 1794253) (lf 62129722662989) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 110512261177481) (lf 2064419) (lf 110512261177481) (lf 110512261177481)) (lf 7583703087) (lf 121510330671253) (lf 13946306040904549089338)) (node (node (lf 47830836387863) (lf 2064619) (lf 47830836387863) (lf 47830836387863)) (lf 94905178124558541550665754) (lf 9298154428528259072156) (lf 3490073)) (node (lf 6936696433977169445004) (lf 47833655336967) (lf 61029808136231) (lf 3375433))) (node (node (node (lf 13221601413) (lf 3342715) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 14966972615) (lf 62129856946257)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 123709622509781) (lf 141304358887615)) (node (lf 100615582834823) (lf 4228309039) (lf 69825364418591) (lf 3211559)) (node (lf 88521156264080) (lf 8486466157489704943750) (lf 128108608659657) (lf 3391829))) (node (node (node (lf 13355786375) (lf 10200793112) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 62128917192721) (lf 141303419117745)) (node (node (lf 10403094675) (lf 16644636744) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 136903761928345) (lf 1157564759124410608)) (node (lf 119307280507029) (lf 175926021685296) (lf 1585320401457348688) (lf 3178801)) (node (lf 88255274378863047984037892) (lf 128107132035209) (lf 136904835670185) (lf 3342685))) (node (node (node (lf 79790579942186610048679940) (lf 16644276252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91277957943850287122137102) (lf 132506252353681) (lf 2040021)) (node (node (lf 86321931657363) (lf 16644833376) (lf 86321931657363) (lf 86321931657363)) (lf 104465954168982) (lf 53332555767885) (lf 3514795)) (node (lf 17044376608787) (lf 55531042086981) (lf 9445746397716005191888) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 139104396091621) (lf 3539301)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 128104447402121) (lf 7449747535) (lf 140203907735783)) (node (node (lf 42333143965709) (lf 123157382692916) (lf 42333143965709) (lf 42333143965709)) (lf 3288702993) (lf 1540282755446358086) (lf 16980484285)) (node (node (lf 30238650327059) (lf 139654083887216) (lf 30238650327059) (lf 30238650327059)) (lf 4094124085) (lf 53332690034719) (lf 3293467)) (node (lf 8117414155484147122316) (lf 98530627489893313900199942) (lf 1612349146650951718) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 123709622509769) (lf 140754602934462)) (node (lf 118209782145159) (lf 8523341871) (lf 140202833862875) (lf 3408169)) (node (lf 811043) (lf 44535120453641) (lf 132506789404841) (lf 3539285))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 114912858284177) (lf 9445818464107209818288)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 34638307581975) (lf 6376104027) (lf 3187075)) (node (lf 119307817394325) (lf 21475344432) (lf 193520556818512) (lf 3424565)) (node (lf 1368103) (lf 8560262138234951729288) (lf 9150666052578913616040) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 13422362654) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 6107603027) (lf 2072757)) (node (node (lf 86321931657349) (lf 16644866148) (lf 86321931657349) (lf 86321931657349)) (lf 101717107875993) (lf 12839366271999406604316) (lf 3211529)) (node (lf 102814874558611) (lf 117111747322053) (lf 9445746397715736690848) (lf 3473729)) (node (lf 127004935774343) (lf 6241755205) (lf 139104127590605) (lf 3457383)))) (node (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 5302181903) (lf 140203907735727)) (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 62125695639569) (lf 122610110881991) (lf 69827243532351)) (node (lf 47830836371463) (lf 139100906021021) (lf 69825498701903) (lf 3440925)) (node (lf 52231030431767) (lf 127007486189767) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 53331750412305) (lf 1657386792527724592)) (node (node (lf 7674638256168252850312) (lf 2064451) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 119311441666201) (lf 141304359002337)) (node (lf 1253401) (lf 69823216672815) (lf 140202699612375) (lf 3522857)) (node (lf 29140078370853) (lf 1477224663142137864) (lf 132506789388489) (lf 3473751))) (node (node (node (lf 40133852209159) (lf 131951596797976) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 132505178579145) (lf 1007699)) (node (node (lf 29139004497941) (lf 16644735060) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036613654) (lf 6376087579) (lf 3260675)) (node (lf 119309428007049) (lf 680003) (lf 141302345490649) (lf 3359031)) (node (lf 56628540153895) (lf 745549) (lf 1007723) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 16107044894) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 6107586579) (lf 17249018041)) (node (node (lf 7822230218758660702340) (lf 131956831289446) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614182553) (lf 121510733455517) (lf 3358995)) (node (lf 119859250946194) (lf 125907571875973) (lf 1876069) (lf 3178821)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 9298226494919463764140) (lf 3244397))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 13758931085) (lf 69826572574799)) (node (node (lf 110512261111941) (lf 15302156388) (lf 110512261111941) (lf 110512261111941)) (lf 26941189333009) (lf 1531270608053633044) (lf 8523833435)) (node (node (lf 47830433718291) (lf 2031723) (lf 47830433718291) (lf 47830433718291)) (lf 4228358203) (lf 121510330736797) (lf 3408153)) (node (lf 88521223397525) (lf 47834058006599) (lf 1603340847750348836) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 43432789811215) (lf 131953610063926) (lf 43432789811215) (lf 43432789811215)) (lf 97318390276241) (lf 122060287959190) (lf 1720444884026638398)) (node (lf 84023517546408279781031942) (lf 4228341815) (lf 69825364451359) (lf 3522847)) (node (lf 123705863938201) (lf 127008023044231) (lf 1071984270166769830) (lf 3178833))) (node (node (node (lf 9597689991) (lf 16644177936) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 62128917192777) (lf 141303419363537)) (node (node (lf 5570224147) (lf 126457259802696) (lf 5570224147) (lf 5570224147)) (lf 11363464594523139899412) (lf 136904298930377) (lf 141304224751841)) (node (lf 153933305790472) (lf 105015844192430) (lf 1144037465621446862) (lf 3309867)) (node (lf 29140078338053) (lf 119310502125705) (lf 136905372803273) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 132506252353737) (lf 1666398938913718322)) (node (node (lf 29139004465157) (lf 126458870415456) (lf 29139004465157) (lf 29139004465157)) (lf 105015642742935) (lf 1810525) (lf 3416479)) (node (lf 7969822190145161576584) (lf 46734412161093) (lf 141302345474257) (lf 3522871)) (node (lf 56628540137479) (lf 1794255) (lf 62129722662957) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 1333091880732491784) (lf 1695823) (lf 69826438094895)) (node (node (lf 110512261243017) (lf 2064547) (lf 110512261243017) (lf 110512261243017)) (lf 3288703017) (lf 990910679573102740) (lf 17249050861)) (node (node (lf 30238247673863) (lf 17046683755) (lf 30238247673863) (lf 30238247673863)) (lf 12819341499) (lf 1826911) (lf 3522841)) (node (lf 8117288054694580748428) (lf 56629748359175) (lf 1612349146651181126) (lf 3408201))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 16040714439) (lf 62129856946225)) (node (node (lf 26939175854089) (lf 13422362691) (lf 26939175854089) (lf 26939175854089)) (lf 1080961229026328744) (lf 119311441764553) (lf 141304358756543)) (node (lf 118207768879239) (lf 4228309023) (lf 69825364353055) (lf 3227943)) (node (lf 123156108116112) (lf 1646665) (lf 128108608659625) (lf 3424597))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (node (lf 10403111059) (lf 16913072200) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 9150593986187843240136) (lf 1157564759124345056)) (node (lf 88520954929289) (lf 175926021685296) (lf 1585320401457348688) (lf 3211569)) (node (lf 95119098552453) (lf 8560262142083443769540) (lf 9150666052579048063176) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 16912711708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 8855446076609906966728) (lf 2039989)) (node (node (lf 99516071190675) (lf 16913268832) (lf 99516071190675) (lf 99516071190675)) (lf 101167352037526) (lf 53332555767837) (lf 3547567)) (node (lf 32437673631771) (lf 55531042021381) (lf 8302034753247350751392) (lf 3375425)) (node (lf 100617059377319) (lf 5436448837) (lf 132507057823949) (lf 3359079)))) (node (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (lf 101716705222793) (lf 5436465167) (lf 132507192058063)) (node (node (lf 9887797121270329483268) (lf 131953475846196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703085) (lf 1540282755446358038) (lf 16980353213)) (node (node (lf 47830836371475) (lf 2064632) (lf 47830836371475) (lf 47830836371475)) (lf 4094074925) (lf 53332690001999) (lf 3326235)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 13208364209366475784230) (lf 3539273))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 53331750412361) (lf 13577312605488510795824)) (node (node (lf 7674566190327676371080) (lf 16107044931) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 136904298930391) (lf 140203706269886)) (node (lf 819738705199775878) (lf 8523341855) (lf 123710025162959) (lf 3424553)) (node (lf 1351843) (lf 1477224663142154308) (lf 136904835915977) (lf 3359063))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 46730922074131) (lf 126458065109076) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973036711974) (lf 8255152219) (lf 3195139)) (node (lf 101715094446217) (lf 21475328048) (lf 193520556802128) (lf 3473717)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 893035) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 14227767326) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 5704933395) (lf 1876181)) (node (node (lf 117108525703317) (lf 16913301604) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297257) (lf 12839352759550854397980) (lf 3293449)) (node (lf 120407060603027) (lf 125907840344261) (lf 9445746396616225063072) (lf 3506497)) (node (lf 127005875364007) (lf 7315497029) (lf 139104127393965) (lf 3506535)))) (node (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 7449862223) (lf 140203773452495)) (node (node (lf 112711552868493) (lf 116560447045686) (lf 112711552868493) (lf 112711552868493)) (lf 7583703057) (lf 119311441649815) (lf 69826438225983)) (node (lf 47832447049751) (lf 139100905906333) (lf 53332689936415) (lf 3490077)) (node (lf 10551960982613777399830) (lf 127008023060679) (lf 130857454854342) (lf 3260747))) (node (node (node (lf 1543626759) (lf 9663922192) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 53331750395977) (lf 132507192107241)) (node (node (lf 7674638256168252833928) (lf 2064579) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661834789) (lf 136903762043033) (lf 141304358969585)) (node (lf 1261021641035644936) (lf 69823216672799) (lf 140202699579599) (lf 3162411)) (node (lf 55528357437477) (lf 114912455614661) (lf 132506789388457) (lf 3490135))) (node (node (node (lf 40134925950983) (lf 16644243480) (lf 40134925950983) (lf 40134925950983)) (lf 4228259887) (lf 114912724066449) (lf 1007667)) (node (node (lf 46731190542357) (lf 16913170516) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 3293443)) (node (lf 6789122479188201341064) (lf 811075) (lf 141302345490641) (lf 3408183)) (node (lf 56627600613383) (lf 745551) (lf 1941739) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 2031646) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 1744981) (lf 16712016089)) (node (node (lf 7822230220957683957892) (lf 16644882534) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1116994424628740264) (lf 139103053766813) (lf 3211543)) (node (lf 1286173) (lf 8412670172896167502018) (lf 59930162274341) (lf 3227973)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 1957999) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a321e5c3cb08dd 0xe2c24a468d8bba 0xe4428b8494923b 0x248641187d8923f) (w 0x11cc24b49238e12 0x249e32e86a4924b 0x42494c5bb07a5 0x1f9a495c079010a)) (q (w 0x24be407892d905e 0xb2a498c51b0935 0x14fc251493381ca 0x24de41987b6926b) (w 0x20cc3ae49398f1a 0xb6449ec7051277 0x24fe07282b30286 0x250620384030329))) (q (q (w 0xd14359827b05e1 0x1a6418e831f0472 0x251608981429287 0x5ea4a3c6010d45) (w 0x5f20c3c187019a 0x25260c781970622 0x125c4a5c9370e09 0x1a9432f82d8929b)) (q (w 0x1bb441b8765129f 0x25463dd87bf0dd2 0xb624a9c665092d 0x20c24aac11f0566) (w 0x47c24c49579066 0x254424b495988e6 0x256e239811f0a5a 0x257629b839b0949)))) (q (q (q (w 0x226a498c10d1261 0x258644c895f8cd2 0x258e3378675122d 0x23124b2c5790b1d) (w 0x23324b3c4cd0996 0x259e4b388ed0992 0x217c42884c710ad 0x20bc38d496992ce)) (q (w 0x25ae41987aa8e37 0x208c38e496d8f6e 0xb1c0c2896f8eaa 0x25c64178770858f) (w 0x20c44b9c8330fa9 0x121a4bbc55512eb 0x206c333497992da 0x208c3aa481b8de2))) (q (q (w 0x1fd440a87bc8eab 0x25f649d875092f7 0x1a124bfc6150d65 0x19842c249818b9a) (w 0x261641787ac9307 0x25cc3db49878fae 0x16924c5c54f1313 0xe7c2d2498d83e6)) (q (w 0x1f763ef87dc931f 0x264e2aa89918eee 0x25c43a9499586a6 0x154a4cbc34d12e3) (w 0xb324ccc83b0fba 0x12a24cdc6e70ea6 0x208c3d7499d873e 0x1c760c284890e3a))))) (q (q (q (q (w 0x1ebe24a865d0d41 0x1a924cfc3a10949 0x20cc3b749a18662 0x48e37f81229347) (w 0xb5c37fc93b0edd 0x1d5416849a586aa 0x1a123aac34d0ee6 0xdd424749a78b8e)) (q (w 0x26ae3ae82d69353 0xb324d6c4670aed 0x1ae446849af8566 0x20cc40649b1919e) (w 0x257e337895e9367 0xd52370c6e10e05 0x1bb438f47038dfe 0x26d633988dc8e3f))) (q (q (w 0x1f443d049b78cd2 0x26e611783e10e8e 0x26ee33a86691131 0x1eba4dec1f105dd) (w 0x4220ec41d0842 0x1b943a444218742 0x249c2444749845e 0x26fe1d084a88f5f)) (q (w 0x16124e0c1f105d1 0xc941aa49c38cc6 0x271e4c88354938b 0xff61ea83fd07ad) (w 0x1d4a4e4c24d0471 0x22ec00849cb905e 0xbf445448bb9116 0x17c434c49cd85ea)))) (q (q (q (w 0x1d624e8c509139f 0xb344e9c7b30fbe 0xacc4ebc48713ab 0x12f426688e293b3) (w 0x233425f88c293b7 0x20543d848c393b6 0x161424389dd8fd2 0x27864c3855693bf)) (q (w 0x20c24f1c3430471 0x279e1aa89e59346 0x122a4f4c97106ad 0x1f7c3d949eb93c2) (w 0x10861b1842093db 0x1a624f7c1a710f1 0x14cc4cf49f18bc6 0x27d641987ee93e7))) (q (q (w 0x15b24fbc6870d49 0x199424349f98a02 0x1d1e3a3822e93f7 0x88a4d9c9b31061) (w 0xac24fec5bb03ea 0x7cc17749ff849a 0x138420183ea9403 0x280e2ba8577085a)) (q (w 0x88c110834513fd 0x27fe2dd81f305d2 0x163a502c17709c9 0x1962503c6f10fde) (w 0x125a504c5f30552 0xbbc4424a0b924e 0x95432848858372 0x42506c5cb044a)))))) (q (q (q (q (q (w 0xd42507c12d0252 0x1d7416d4a118dfe 0x27a41684a138de2 0x26a250ac1c30536) (w 0x22c0b04a178a0e 0x286e19882d69433 0x28761988a1105ad 0x1d4c50fc82f0e69)) (q (w 0xa6c16482091443 0x34c0b24a238386 0x5a2513c101144b 0x283c4958a2981ea) (w 0x3b44954a0f8252 0x24ae507816702c6 0x283e39b88230ee5 0xb2a515c3191439))) (q (q (w 0x208c3dd4a2d8cca 0x1254518c837145f 0x28d619b83549467 0x1f6451bc8230f21) (w 0x155451dc3bb1473 0x20dc4118760947b 0x290641086d8947f 0x1cda521c0030e86)) (q (w 0x1f642aa4a459046 0x1e723c8c7910dd2 0x29061f080031482 0x25ce2aa89730eb9) (w 0x1e72523c2b30591 0x146424a4a499042 0x1eb4417878e9497 0x269619889a4949b)))) (q (q (q (w 0x1e344d5c6f11355 0x294633182d6949f 0x2da529c2b305ad 0xc7c11c4a55813a) (w 0x9e40554a57863a 0x29660e1858484f3 0x155452dc9750d49 0x1b8a52ec3370a42)) (q (w 0x19842c046e38dca 0x1eb43f384830dcb 0x1f7c3df4a5f8dce 0x1542531c76514c3) (w 0x70c1044a658faa 0x1edc3788a6494cf 0xcc45294a65892a 0xcc44b98a5294d3))) (q (q (w 0x19a4430497383aa 0x13bc074848494d7 0x29be4c3855094db 0xd42538c4730929) (w 0x155a539c2cb12e2 0xb843594a75888e 0x1a1424e86b094ef 0x9bc10881fa893b)) (q (w 0x1cec14d820c94f3 0x111c1dd87950dda 0xb6a53dc06b0ddb 0xacc24d8a7d94c6) (w 0x1f7c3ca4a7f8226 0x1c3a541c73b1503 0x2a160a4870f8dde 0x1552543c06b0775))))) (q (q (q (q (w 0xda42414a89889a 0x1b6c36c80029517 0x2a3638381488db7 0x11cc242896d1495) (w 0x287e50f87ac951f 0x17f2548c6650909 0x17f632886570802 0x2272549c7491015)) (q (w 0x1cda54ac8a306d2 0x1bbc39e49219242 0x1d9e37787668e7b 0xeea54bc331149d) (w 0x3944d74a99888e 0x1bbe377875a935f 0x155a3adca43045d 0x111c1db4a439472))) (q (q (w 0x1d0e3a1822e9537 0x204a54ec79d07c1 0x2a7e3ed8813902a 0x2a62550c5570c7a) (w 0xeda551c4471486 0xda4552c5571472 0xda41db4aa7888e 0x23dc35c88f89553)) (q (w 0x1ae435f89129557 0x246c3628914955b 0x19a44674aaf955a 0x2ace334891a9563) (w 0x2ad62fe8233068d 0x244c55bc4471551 0x226c1598a4f156a 0x22ac0fd866f0422)))) (q (q (q (w 0x9dc170890d11ee 0x12743598669064a 0x6e41c28ab11566 0x16742cd805703aa) (w 0x1640a442e1873e 0x2ae60858880956b 0x2ae40a180e512bd 0x1c2c44981f31156)) (q (w 0x111c55487930dd6 0xe140ea8aaf14f6 0xb8455589b10cd2 0x20bc38342e1873e) (w 0x19ac17046eb8ea6 0x26c614d8a6685c3 0x1d4c3d689fb0599 0x1c1c373c6e71557))) (q (q (w 0x24b439a4abb8292 0x2afe07282cc957b 0x2b06085833f127d 0x1c2c3c9c8150f25) (w 0x2aa41598a969587 0x2b165618148952f 0x2b1e5548ac30285 0x26823c8c7911551)) (q (w 0x1d744188a1b0cbe 0x2b262aa87d50de2 0xd52565c099032d 0x2b1454c4acd8ee6) (w 0x248c2ab4ac580d6 0xbcc1764acf8292 0x2b4e08582dc95a3 0x394529893d0291))))))) (q (q (q (q (q (q (w 0x2b5e32f86a495ab 0x120a56cc9850e0d 0x2b4c4404adb89da 0xcc40ea8ad38eba) (w 0x1b4c0014add9156 0x19bc44d46d38daa 0x19ac47b46d58566 0x2b86467836915bf)) (q (w 0x129a571c5211101 0x224c28782250d06 0x1ac08081bb124e 0x24fc55f848700b2) (w 0x19bc44d80e515aa 0x1d84374883715c2 0xcc446781d51436 0xd5414186d51156))) (q (q (w 0x1bc43a8876f0f56 0xcc41cf859b15ba 0x2b22341c2e11156 0xa0c32b843515c6) (w 0x1b56198876f06aa 0x1a0c36a86f115a5 0x166c0ea88ab0662 0x1a0e17089130b3a)) (q (w 0x3941b481c31575 0x1ac335895f11ee 0x233c34181f31126 0x29ec4494683873e) (w 0x2a5c47b46d583e6 0xe14455866b12be 0x1a0c22382e103aa 0x23da170c39f119e)))) (q (q (q (w 0x1ba6335895f0386 0x233c34186d505c1 0x7541c2839f0cd2 0x1dc41ab42e194d6) (w 0x1b5619788808d07 0x1c2c53dc8150e71 0x2aee0868880952f 0x1bc43828ac98286)) (q (w 0x24c444046f18f6e 0x13bc2a84931870a 0x2b5653e849895a7 0x257c49880e50de1) (w 0xb861708a6b11ca 0x50a378c6ef157d 0x2b76242893195b2 0x1dcc384c8230e11))) (q (q (w 0xd54572c14315c3 0x13bc5378a6c95cf 0x29e60dc8a7894df 0xb82574c4731495) (w 0xcac54942e18cd2 0x1a8435282690c22 0x52437582cc9527 0x268e4d187b695d7)) (q (w 0xbb2576c33710e5 0x3840a44aef8cfa 0x2bce0e1820a95e3 0x19b433482e111bd) (w 0x2bd63b8835085c3 0x155257bc51b1101 0x51a57cc49b1312 0x146c57c4afb9586))))) (q (q (q (q (w 0x2a1654287e095fb 0x2d405e809d08dd 0x26442ab4aff834a 0x178c32789129323) (w 0x1f941db8587088e 0x2ba43db88330f1a 0x23dc48d86e906d2 0x237c47288cf1126)) (q (w 0x19ec334866b0d62 0x58c0d2886e9603 0x161a581c0d301d2 0x1ecc2f187df0fd6) (w 0x249c14184870ca6 0x20bc39a88350412 0x11244248b031556 0x246c3678791086a))) (q (q (w 0x143c35786e906d2 0x237c467889311ee 0x19a43358325094e 0x75425f813115de) (w 0x15242ce859b070a 0xb8417c81f312be 0x2ba42238aae8f23 0x1ece3c787b9076e)) (q (w 0x17a4001805f0dd9 0x209441087fb0db2 0xb243cc879d0492 0x13a4276866307c2) (w 0x29642c380db01d6 0x1eb43f38aab0906 0xda43d9882f0ea6 0x224c47b84730dd2)))) (q (q (q (w 0x22f448588e5119e 0x19a433588df111a 0x7543c883a9081e 0x7cc02b8363070a) (w 0x109458046d992be 0x1a1425f83a9085a 0x15c1b183850db2 0xbe40f9859d0b36)) (q (w 0xc9456646d985c2 0x1b3c39b86b71046 0x18ac2a4829b1362 0xa6451a46ed83aa) (w 0x24ac0d288491102 0x1dbc3d58a6d10de 0x2abc57487b71066 0x133417c81b90dda))) (q (q (w 0x1a6c2a346ed88e6 0x1ef424d47378a92 0xbb439c8101102a 0x246c55786af1362) (w 0x23dc37687370a1e 0x19ac46f88e51126 0xe7426686850cd2 0xd8c1c281d5073e)) (q (w 0x19b40f9895f0b3a 0x1bb62cd82e105f2 0x1b6239bc6691219 0x227236cc66d0dda) (w 0x1d8c3ca8a69156e 0x1ce439d88150fbe 0x20cc39946ed9362 0x26c43c8c75d0ea7)))))) (q (q (q (q (q (w 0x1e7619f895a8f2b 0x1a9c2aa84150c21 0x209c40188810a42 0xa3c18a822f0e82) (w 0x242c4468355143a 0x1f543b783310566 0x208c41b875d1066 0x1d760ea8a690ec2)) (q (w 0x22023b0c2b31455 0x29b23d9cad5023e 0x1f9e23984ef13c2 0x1efc3ef876514d1) (w 0xbf4342480395d2 0x9dc1d481fb099a 0x246c35886b3085a 0x6e40ea88e51006))) (q (q (w 0x166c02b8363070a 0x22ac4af82e10b3a 0x19a433688df0db2 0x244c376891a9007) (w 0x8c413b85fd0d66 0xbf453c81fb1126 0x200c1cf84bf0d0a 0x15c1c281b903aa)) (q (w 0x257c170859d0b36 0x19ac47b890d0db2 0x17f6334866d11be 0xe140ea86ed0eb9) (w 0x15c0dc81fb04b6 0x23dc10088931156 0x19a433688df0cd6 0x21bc0d280be8ddb)))) (q (q (q (w 0x1d8412a81d30056 0xaac3298089044a 0x111c22489131092 0xaf40dc81d5086a) (w 0x19f4376889312e6 0x19a4455866b119e 0x293a015c66915c6 0x111c5548881065e)) (q (w 0xe7c467802b155e 0x166c1c2858b03aa 0x19ac47b82e10b3a 0x22ac159866d11be) (w 0x17f44af86d90cd2 0xe140ea87b28057 0x239423988ab0566 0x19a433688df0056))) (q (q (w 0x58a015c95f0db2 0xcbc52942e181a6 0x1b6619b86a48bfb 0x5a2191c3110645) (w 0x133417e86ed811e 0x1d8614c83568ebb 0xb7e16f8a630931 0x18d23d9c131094d)) (q (w 0x10b41d448039366 0x1a1424e84cd0d62 0xbf40fd490d86c6 0x1acc13b890d05f2) (w 0x243602b81b91566 0x257c4558a7f11c9 0xb2a495c66910c2 0x1bfc16e497392fa))))) (q (q (q (q (w 0x754495497d86aa 0x1674358850f070a 0xb7449e81429257 0x2254469810b01ca) (w 0x1ac429c88791142 0x1acc192866d03aa 0x215c29c86b0912b 0x1674337892b112a)) (q (w 0x22562ce8a770056 0x10b41d484c711dd 0x1a1424e86690d62 0x166c02b8363112a) (w 0x2434559802b0b3a 0x52224ec59b0b3a 0x83439c88150e16 0x23c4363891a912b))) (q (q (w 0x15ba363c49d0056 0x178c31a490d884a 0x24f639e82089257 0x1ce440a870b028d) (w 0xd5a515c20d0e73 0x20cc3f24a4f95ca 0x1ae436088ee94ef 0x1276015849d0d8e)) (q (w 0x160a363c52d0db1 0x29e616686d98cc6 0x29fe32b84010ca1 0x83244ac06b1129) (w 0x196c3544aab80d6 0x19842c74ab78b1e 0x1a82572c49915c7 0x5c44dc4b018c02)))) (q (q (q (w 0x29dc4184b0382de 0x2c1e4d9863a960b 0xd22584c823106d 0x4e21a4c2310466) (w 0x128a09cc007000a 0x14cc2514b0b8a6e 0x2c3e09984a8961b 0x1eda588c1331175)) (q (w 0x25b42424b138ea6 0x1c3c0a04b15924a 0x2c665618140962f 0xbba58dc82f0fe1) (w 0x189a58ec05500ae 0x18344dc4b1f885e 0x19842c94b218c16 0x2c9649c83b89647))) (q (q (w 0x1fcc31a88231021 0x2ca613b81fc964f 0x1642595c80d0c75 0x12c0b34b27964e) (w 0xbb458e8b28965b 0x2ca609884a905de 0x164a597c92f0c69 0x1efc33187df0fee)) (q (w 0x2cc632d858e8f7f 0xb7e24c87bf05bd 0x1efe280845b0aed 0x160226fc17109bd) (w 0x20cc38c49dd93ba 0x5c426f81830f86 0x2c243f944df88f2 0x1f0e4b588308e33)))))))) (q (q (q (q (q (q (q (w 0x1eb23fac8150fe9 0x4c444247ad9636 0x14dc2ba48319652 0x13ec2b8496b88ae) (w 0x1d4c3f74b098a66 0x1fbe0428a288ea7 0x16a258dc0a51605 0x2cce2ff8b29870a)) (q (w 0x14b44404b3583aa 0xbba59bc8e51236 0x166e09884a90b36 0x2ce60ea810105dd) (w 0x58a3f4c8150fd1 0x1a1259dc167004a 0x169259ec6cb0b62 0x2d060ea8b3f870a))) (q (q (w 0x235a518ca311249 0x1eda5a1c8db0c02 0xda424c858514ee 0x272253bc5790716) (w 0x1342d249c984e2 0x2d1e22583bc968b 0xef2371c6e30005 0x7e41774b4980d2)) (q (w 0x278e1a289e29697 0x121c2418181033d 0x20cc41187ab0e4a 0xda424b87b70f76) (w 0x9ec17547b788e6 0x1a9a3ddc3450d66 0x18041a98b4d93ca 0x2d463b88352969f)))) (q (q (q (w 0xf5a5a9c5790b21 0x14e42534b558746 0x1c002813a96af 0x14b419b8b4e8277) (w 0x75419282e896b3 0x2d76300863496b7 0xd4c3bcc77b0ef1 0x2d864f182ec96bf)) (q (w 0x2d8e1c585790b25 0x2d96424829d1225 0x2d9e23385b307ad 0x1fca5b4c7190d4d) (w 0x11cc58a47f39046 0x1c9e3bd87269047 0x269a58ac5990d61 0xe8c5b349a7898e))) (q (q (w 0xb6419286b496cf 0xf84524877e96d7 0x1de41aa477f86e6 0x220408f88aa9493) (w 0x233c1b488f696db 0x13e027827896df 0x188a13cc5e10c51 0xd8c1d646238bc2)) (q (w 0x18962f08624875b 0xea21d5c3630755 0xd841bf43a986c6 0xe0e1b0838286ff) (w 0x25721c0c3610701 0x6e40fd4629896a 0x7fe0dc81fe83f7 0x189a0fec1b903f9))))) (q (q (q (q (w 0x177c2fc46278bc2 0x177e2ef85fa8bf3 0x1ba20e9c1b703a5 0x6dc4e445fb8cd2) (w 0x17862f08b1e8dd3 0x17aa4aec6cb134d 0x175c2f445eb8bae 0x7a60d981e88bd3)) (q (w 0x7aa0f6c1b303d9 0xd641b941b38366 0xdce1ad839483d7 0xe5a1cac35b0731) (w 0xd641b8439786b6 0xe662ec861286e3 0x15ea308c5d90c21 0x6c40e6457b8bb6))) (q (q (w 0x73603d89fc8363 0x2832309c4bb137d 0xd8450149a78552 0x1076294841c937f) (w 0x2c8226fc52509bd 0xb4c41849c98bb2 0x1b7e36f80029063 0xa36bc6d70005)) (q (w 0x1bf406440038dba 0x1b7639f822e8193 0x8ba37ec741045d 0x1d2c136422f8e8a) (w 0xc363b4830c84db 0xf8239fc79907c1 0x1e7c1f047418f36 0x1d2e3d083e08e8b)))) (q (q (q (w 0x108a1f0c7a307c1 0x1f8c2bd44238f4a 0x1da640e86668af7 0x1a32333c81f0ccd) (w 0x20b434647999056 0x1a36414868c8f37 0x322391c8330e45 0x20cc21140c99066)) (q (w 0xc36417830c8847 0x1bea3b4c82f0ed1 0x1f7c38646fb902a 0x1c863bd87208e1b) (w 0x1b72136c77b04d9 0x209439f46dd904a 0x1b5e41386d68e7f 0x1d0237ec8270df9))) (q (q (w 0x20843944741904e 0x1cbe410872e8e53 0xa3bdc8210f0d 0x201c1174003900e) (w 0x1d164038744845f 0x1c5237bc7d10ded 0x1f443c047158fa2 0x1e1e3e887888f03)) (q (w 0x1b7a3c4c7d10f95 0x1f443a546df8fa2 0x1c5e3b687168e97 0x421b0c3610021) (w 0xfa4008436386c6 0x4645f801087d3 0xfaa007c00f07d5 0x341f540098012)))))) (q (q (q (q (q (w 0x6d60da857a801b 0x29e2008c88f0021 0x1bfc1a643eb8386 0x161a2bdc32f12aa) (w 0x270c164476d8386 0x1e45b3479f8386 0x1e8e18c886e8f43 0x1e9615b82b50eb5)) (q (w 0x1f2e16882cb0382 0x1e7e4e5892d0f3d 0x24006800f1175 0xdf41ec47d19212) (w 0x22ea3efc5bd08ce 0x83a3f1c12d0252 0x19a42fd88cf00d2 0xcbc08f82d8900f))) (q (q (w 0x20763b382d8902b 0x9340e9481f907a 0x16ec0e688218442 0x185432841cd83ea) (w 0x9fc1a348258b6a 0x22b2413c6b10d6a 0x2052414c337065e 0x115c2b6482b8566)) (q (w 0x322417c53b105b 0x1ba2064c2b702da 0x88c11082eb0686 0x68a374c1f30b6a) (w 0x68c053819f1636 0x15ee18c857a814f 0xcbc159897312a9 0x22fe4a889249067)))) (q (q (q (w 0x26824b9c9e90591 0x10d405f49c38d12 0xdc63be837093fb 0x280e23b84751481) (w 0xef2506c0df0915 0x2b642454a79888e 0xef258fc1491637 0x110c5504a439486)) (q (w 0x2d9e28784aa9643 0x272c4c289fb0595 0x7640ef875a96e3 0x2dd60ea820896e7) (w 0x1b6a5bbc059017d 0x144c4fb4b79820a 0x10ec22183e093ef 0x2df60ee8b5296f7))) (q (q (w 0x1ac25bfc5150aa1 0x15525c0c5ff0a1e 0xd5a34fc63b0d3e 0x176431a4b838536) (w 0x1c3c40c4b858bae 0x1f8440c869e970f 0x49c00187008d3f 0x1d2c3ff85ea9713)) (q (w 0x27dc4ba85509717 0xb625c6c4e90a26 0x2e460828b8f8576 0x15425c9c4e90905) (w 0x27c25cac4e90a26 0x13a45bf4b9789ce 0x35c081814296ff 0x255c49384849733))))) (q (q (q (q (w 0x15443eb87d5130a 0x2e7629e87d09737 0x24ec242866505b1 0x50c3838705130a) (w 0xcbc43f4b9f8216 0x2e8e19b887e9743 0x1daa5d2c52110fd 0x24d218dc31b045e)) (q (w 0x2e8c1aa476b8736 0x1de451a4ba78ef2 0x2ea629085550fc2 0x2eae2bc86010b1d) (w 0x2eb61c2839f11fe 0xef25d7c65f05ad 0x2fa5d8c06b06d2 0x155a5d9c0990102))) (q (q (w 0xcec3524bb58886 0x2dde5bb81488677 0x2ede02d8109028d 0x51a5bcc10f16f1) (w 0x42c16c4bb980d6 0x253e4ab894e9777 0x2ef63f087d50ece 0x1a8a588c1351621)) (q (w 0x1a9a5dfc25f04c6 0x17a25e0c25f04c6 0x2f0e2eb873f0ff6 0x1cfc3d34bc58486) (w 0xe7c25147a7889e 0x2f2612185e8978f 0x1ac25e5c6bb0d61 0x176c2c14bcd8c2a)))) (q (q (q (w 0x2f3e35d86b48bb7 0xb5a5e8c6630b25 0x10c2c94bd384be 0x98c12e8b5297ab) (w 0x184071814897af 0x106420f858e97b3 0x2f560208bd497b7 0x6825eec5790b01)) (q (w 0xfe42c34bdf82e6 0xfe45e24be187ea 0x2f243a48800978b 0x17643504be38bae) (w 0x1a2435245dd8bba 0x9840d14be58656 0xfe42c04be784be 0x2fae1cf859e97d3))) (q (q (w 0x1a825f6c6150b66 0x2fbe28e8555082a 0xd822edc5d70bb5 0x9845ef4bf18066) (w 0x2fce00e820a97bf 0x31e06b80c70909 0x2fd60e28061041d 0x83a5fbc70d0285)) (q (w 0x169a54bc149152e 0x196c5f74bf98c2a 0x6de0db8bf097f7 0x297a5f8c50f0949) (w 0x2fc25fec3ef07e6 0xccc1aa4bf1870a 0x300634486a297ff 0xd8a601c61b0d61))))))) (q (q (q (q (q (q (w 0x248c0a34c05801e 0xa141478746980f 0x302e0fb85a09813 0x28e41de4c0d8c32) (w 0x255c3524a398aaa 0x4d42544c0f8ede 0xdd41e84c118742 0x14f402487d108ba)) (q (w 0xe843b584a30952 0x304e4f186b486eb 0x155a60ac77906a1 0x77c2c94a3b9476) (w 0x303e6078350982f 0x120a5f2cbe51371 0x1dcc1a84c1988ea 0x2b840a44c1b8e12))) (q (q (w 0x307e4ab86a6983b 0x1f425a6cb4d06a9 0x2f62610c50909fe 0x24ec4a74c238e1e) (w 0x161455e820a929f 0x82a55ec57903ba 0x106c2c94c2583ba 0x309e0ee857916fa)) (q (w 0xf5a614c3850949 0x1f42615c5b3073e 0x246a616c45308ba 0xd52617c8810a42) (w 0x2f6436d4c1d983a 0x2f325dbcbb71732 0x1d9c3fc4bd98d7e 0x1474289874a9863)))) (q (q (q (w 0x14742898a9c9867 0x2e4e23a8b928a27 0xd324d5c9ab0e65 0x1f52507c20d141e) (w 0x20f43534c1f983e 0x30de0fe82ee986b 0x40461cc3850955 0x52449185549877)) (q (w 0x30fe08588aa987b 0x3012620c3a70951 0xb62602c39b0742 0x154a621c76f1276) (w 0xf62622c63d153e 0x1292623c45f06f2 0xe0c1ea4c49873e 0xcc44a74c4b87fa))) (q (q (w 0x167c13d81fa929f 0x1c245664c4d8b4a 0x4045de8554959b 0x2060408c46989f) (w 0x311e1eb8029079d 0x1212628c383079d 0x31562a88c53930e 0x1ac462bc27f0c49)) (q (w 0x4d42524c598d6a 0x25d43504c5b8742 0x2740cb49758aa2 0x148419b8b4c98bb) (w 0x31863f9877298bf 0x10dc1db84190aa9 0x2ffe1458bfe98c7 0xb62632cbd706a9))))) (q (q (q (q (w 0x31a60858c67865e 0x1552635c3850945 0x1141b94bdb97b6 0x1fac4f6848286e7) (w 0xcb40f182d698db 0x1054208858e98df 0x22ba5edcbdb18e3 0x31ce1ad8359076e)) (q (w 0x128a63ac51f0aa9 0x16cc2cf4c778a7a 0x12742d04c798c2a 0xeaa63dc69b0b3e) (w 0xea263ec599085e 0x31fe02a842d0942 0x154a640c4490aa9 0xcc41a84c83888a))) (q (q (w 0x321e2288574990b 0x1a9a644c6250d65 0x204c31d4c8b9076 0x323e4f68488991b) (w 0x242648c04d0755 0x11b4230800d0012 0x2d160258b449927 0x5922f7c5ef0cb1)) (q (w 0x125a64ac2ef0096 0x7f264bc5511312 0x326602b827b0b3a 0x326e07a807d02d1) (w 0x18f264ec1310951 0x146c64b4c9f889a 0x129c21683aa9943 0xe242c74ca38952)))) (q (q (q (w 0x18043534ca58c06 0x32a619b8521194f 0x32ae31d8a9f0aad 0x163a656c36913d5) (w 0x2e061c5891d1702 0x1df6369877d03d5 0x106c30486891371 0x255c24a86a70d4a)) (q (w 0x2c8c48e4caf926e 0x32c649b89249647 0x32ce2cf802b0b41 0x1552645ca611915) (w 0x25b45454cb58a36 0x24dc24b4cb7923a 0x155452e87d50cba 0x28361b48a0c9973))) (q (q (w 0x32ca52dca5b0aa1 0x181c3504cbb8b56 0x32fe1238bc2997b 0x181c1c3841d0845) (w 0x163a20ec957126e 0x330e24d8cc192f6 0x2b925a3c067168d 0x1962572c93713ea)) (q (w 0x1c643514cc588ce 0x33264ee8486998f 0x160a665c3690915 0x119c2ba4ccd8af2) (w 0x1212668c4b5199f 0x126226dc4d509b6 0x2fdc3ac4cd38226 0x335658d814297ef)))))) (q (q (q (q (q (w 0x50a514c0831451 0xcbc1aa4cd781ba 0x1464198895099b3 0x2b4e28c8ad299b7) (w 0x328266ec9371495 0x12d42b64cdf823e 0xdec2474ce188ce 0xd6c54d40fb81f6)) (q (w 0x11b42b9448f86b2 0xe742cf4a9b8d92 0x15ba672c61f19c7 0x14dc4864ce7886a) (w 0x2860508948921b 0x15ba674c0590771 0xb2a675c53708a2 0xe7c1ea4ced81d2))) (q (q (w 0x31466238c5099df 0x331423384b50be2 0x207640e87c099e3 0x58249ec93d0fd9) (w 0x8e07a81970046 0x15d2679c6691171 0x1bbc3f64cf588b2 0x129c21684a899ef)) (q (w 0x42c5de855099f3 0x25bc0c14cfb865e 0x1d44165496f8596 0xacc5dd4cfd9036) (w 0x1d5c3f485849777 0x3406621835099ff 0x22f2681c29906a9 0x1e4c1dc4cf399e6)))) (q (q (q (w 0x2eee19f8bba9a0b 0x341e2518055094d 0x2842684c4e302f9 0x12ec2544a11865e) (w 0x12dc2544d0b80a6 0x34361d385a500a6 0x15c2687c0530951 0x17fc2d34d11834e)) (q (w 0xee449c8cd29a27 0x345e19882d89a2b 0xacc3b44d198566 0x116c1bb83d09a37) (w 0x18a44f9800c9a3b 0x347e29c856c93e7 0x1f7a690c2710ca9 0x34744f947df810a))) (q (q (w 0x27ce03c812f0742 0x13922efc2590bbd 0x14d42724d1d8a66 0x349604283d09a47) (w 0x18ea2d3c39f0b4d 0x31ca225c29f0896 0x31ce2c787f71502 0x30d2693c29b0c75)) (q (w 0x342c2d24c358ece 0x31362db839f189a 0xd7c1ad860118e5 0x342e4bb86a698e7) (w 0x1194694c09d017d 0x34b628d85509a57 0xbc2697c3ab0945 0x119c1ec4d31864a))))) (q (q (q (q (w 0x34d618c83509a67 0x59a69bc1f30441 0x34ee0968d3980f2 0xd4a64ac12d1929) (w 0x18045a64d3d8536 0x10d42b94d3f8536 0xc40b24d418a1e 0xc3c34c40298052)) (q (w 0x35160268c9c9a87 0xbb26a3c283069d 0x19ac1c04d49864a 0x353625e899c9a97) (w 0x13246a7c08f02cd 0x300e29d8c029aa3 0x7b26a9c4b916ad 0x5dc0684d558e5e))) (q (q (w 0x311c20283829aaf 0x254c16d4405879e 0x9d613a86269ab3 0x1236018848d0705) (w 0x2d8c1c582030771 0x357617b89809ab7 0x357e06d80eb0dc5 0x3268ec4f91a39)) (q (w 0x1aca6b0c45108b6 0x1e941654d6393c6 0x4c425c84a48f4b 0x359e20883969acb) (w 0x35a63b28a611249 0x2a224aac955023e 0xcdc544c29f138e 0x35b619787029ad7)))) (q (q (q (w 0xbaa53bc47314ed 0x306c0a14d6f83e6 0x19414c8c1c9837 0x35c62908550983b) (w 0x26f22cdc59b1061 0xda42c24d73826a 0x35de2908b9a9aeb 0x35e623681ab0179)) (q (w 0x16426bdc4350aa9 0x28fc3514b6996d2 0x2d9a6bfc3311afb 0x143c5804b67870a) (w 0x360e22485569b03 0x36162d0842f0751 0x361e096807702bd 0x1a126c4c61518f5))) (q (q (w 0x13244d64d8b8996 0x363618989f0935b 0x363e20582590bf1 0x133a376c4c90dd9) (w 0x36460b1815f011e 0x1d7a5dac4ed1769 0x23c0b0499b9336 0x109e21385769b27)) (q (w 0x1da26cac33706a1 0xfc427b4d978d0e 0x104432e8a4a89ef 0x16c46c44d9997de) (w 0x2236334888c9b13 0x28926cdc12b1339 0x22344444d9d80b2 0x22362f986989113))))))))) (q (q (q (q (q (q (q (q (w 0x367e2f884610cb1 0x36860f982f505dd 0x368e25386af05d9 0x177a0dac35f0369) (w 0x100c246435f8816 0x123635d897e8817 0x1e822efc4bd1b35 0x1b0c41747a18992)) (q (w 0x25fe25a8cea905f 0x361a3efc4c90fbd 0x3640644ceb85ea 0x328e0058ca28193) (w 0x7324f9c4bd13e5 0x175c5c541cd800a 0xdd625783749717 0x1072649c4571925))) (q (q (w 0x146465c441d8a52 0x33c63648cf09973 0x150e2a183e70a8d 0x2ff203dc07b0399) (w 0x119c64941cd87e2 0x107621c841c8a8f 0x2ff61ea80311895 0x324e448808d108d)) (q (w 0x361e27484ed07c1 0x2e026cdc57914b1 0x65a5c0c7f10f72 0x369634c8d8f9b1e) (w 0xc1c0618bd50eb5 0x82416682c904be 0x1cf43778a5305b6 0x22240ee82b30ece)))) (q (q (q (w 0x82411f82c88eb7 0xacc39e86ef0eb6 0x26ac104475b83ba 0x2df40ee8bd704d2) (w 0x2f5406186de9357 0xb342c282db003e 0x1ccc4e5892d1276 0x15e467982b30e6a)) (q (w 0x2f5e44481dd0386 0x1bbc3ad80170599 0x2f223adccf30566 0x16142c183f70c5e) (w 0x82c104875b0fda 0x1d1c36e87fb17ae 0xacc4d5857903ba 0x22245be85d90386))) (q (q (w 0x1a2c23e86669357 0x2f261fb8bc288fb 0x199c369847506e1 0x26ac5e4868b08fa) (w 0xecc1fb862f0486 0x1d6c3f685850b06 0x2df42ec8c2719e6 0x164c105803d0412)) (q (w 0xdc6444857903ba 0xb3223ec1b51035 0x22243be46678396 0x1df635e86b08eb7) (w 0x1e4c3f48d5b0b09 0x2a2c3d587b113ea 0x35625e4c57908e6 0x361a5ebc93b126e))))) (q (q (q (q (w 0x222454584871abe 0x33fe67f82cc984f 0x35660a1894b1249 0x1a8436f86090e8d) (w 0xb3432f82b7056a 0x356e44485e70afe 0x163a528ca510b21 0x36a62bc8da78716)) (q (w 0x7c603b81f10441 0x3fe005800501fd 0x125408383911481 0x14c2520c889124a) (w 0x12623a0c7410f9e 0x17942c047cf8716 0x46415d82da9b57 0x36b613383988577))) (q (q (w 0x17a26d7c6210b45 0x19842c28581048e 0x109e2138570848f 0x36c612e82670c75) (w 0x15ca65ec65d1979 0xfaa6d9c4510a76 0x90c5c54db5925a 0x2c026dbc6330c76)) (q (w 0x310c1a7497792ee 0x492621c3310566 0x49616c82d70082 0x26e2583cb070d4d) (w 0x16142c183f70bce 0xe7c5864db99112 0x1a1c29186a09b77 0x36fe3c583969b7b)))) (q (q (q (w 0x222429185291371 0x24ce15a89329b83 0x370e2aa83f10aa1 0x2c0a549c8891525) (w 0x22244e44b039112 0x1f2e44487ca9393 0x1b4a5b9c88916e5 0x222400146d39112)) (q (w 0x1b5e44486d68007 0x1b8a501c8891405 0x222436d46e39112 0x1b7e44486de8db7) (w 0x29a3a3c8890e8d 0x22243a440a79112 0x1d0e44487428e93 0x1bf236ec8890db9))) (q (q (w 0x222411746fd9112 0x2e264448b88845f 0x26e25f2c88917c9 0x222460449b99112) (w 0xc6e444831a9813 0x2f8a5dbc889176d 0x22245bc4be39112 0x32be4448cae96f3)) (q (w 0x357a3d2c8890f49 0x12cc47148899112 0x131442a4d5f90be 0x74a42acd5f0962) (w 0x3d445d4d5f8692 0x2b5c5394dc581da 0x6ca6e3c3370a42 0x1b8a6e4c6df0e62)))))) (q (q (q (q (q (w 0x3640cf81a1007e 0x68206cc0e70302 0x5cc01fc19f007e 0x36427b80db1112) (w 0xf8439f87170f8a 0x15442aa8dc3082a 0x1f743b787230bb2 0x16b45f540d98eee)) (q (w 0x184436d880481cf 0x2474525841b071a 0x1e9c14a89b88303 0x13de08e8496852b) (w 0x371c1a88cf301b1 0x1a9c4fb86a50d12 0x29ca06cc521066e 0x1124424473f81ca))) (q (q (w 0x22241f047c5919e 0x36460a883c900b 0xfdc2f440d9866e 0x70c2bc8d9b0b06) (w 0x15e43008b68982b 0x371e36986f29b87 0x1c445ef4dcb80e2 0x2f7e36f86db0e8e)) (q (w 0x37360d2808902cd 0x373e3a1872f03d1 0x18ea6e8c447160d 0x13a462a4dd3888e) (w 0x14643534dd58a22 0x22ec03b81669baf 0x193a6ecca290fc6 0xf826edc5f108ba)))) (q (q (q (w 0x10c2088ddd8dc6 0x153400f836d0186 0x12142418495124a 0x20ec4c28a2f0fba) (w 0x14642398835106e 0x37861938c089bbf 0x378e21b8387076d 0x183419e8d7d14a5)) (q (w 0x4cc2534d7d83c6 0x379e0e182cc9bcb 0x9e11180270439 0x95e12c8257032d) (w 0x6d26f4c2c50b0d 0x37ae1c5838d1112 0x3562091c6d70245 0x8d41904ded821a))) (q (q (w 0xe9c2d24def8462 0x12f450c4df183ea 0x145c2888a9c9433 0x37d613186109be7) (w 0x28461978a1105b1 0x3772676c31919d9 0x44c16c4df786ce 0x198c52c4df98566)) (q (w 0x37f60e1820e9bf7 0xe5e54e877b072d 0x5a26ffc13105dd 0xb62700c1670196) (w 0x774529499b9336 0x381607281449c07 0x160a614cc290b29 0xe2c1db493d927a))))) (q (q (q (q (w 0x2f5e0898bd69c0f 0x57a6dfc6e31b7d 0x46424b4e0981ea 0x14e0298b2c9c17) (w 0x3c609580f102c9 0xd8a596c13102cd 0x6940b080f501da 0x1cde39b89089c1b)) (q (w 0x26e2484c0550759 0x2dc43f84e0f865a 0xc5418b87489c23 0x385604583d69c27) (w 0x385e15a82b716e5 0x34ba70cc6db0a25 0x12f470a4d2f9a0e 0x38761b48d9a9c37))) (q (q (w 0xbc270fc1c1041d 0xe2c5914e218202 0x1be6e3806e9647 0x27d45e8cbd105ad) (w 0x32440b04e238ece 0x2dcc1044e258952 0x343e02b8d0e9c4f 0x2c8e49b89f51645)) (q (w 0xeaa714c7491015 0x18144dc405780ae 0x38b616283569c57 0x38be533875316a5) (w 0x1f5432d89f51b4d 0x1804223855512ee 0xdbc52049778a32 0x111c28c854c9483)))) (q (q (q (w 0x38ce0728b709c63 0x38d62f385e51371 0x2c0240fc953103d 0x1fcc6d34a339466) (w 0x2c0451988370cc2 0xb226d3c38b0c02 0x2a1453a4e378386 0x38e61b48486950b)) (q (w 0x2dc271dcb790e85 0x164a71ec0e506d2 0x1b7c6044e3f96e6 0x7141b785849c83) (w 0x17436b874e9c87 0x3002722c2a100c6 0x73431e4e478656 0x31c5c44e498bca))) (q (q (w 0x3936234856e9c97 0x1b6a727c74916f5 0x18f2728c74303b6 0x4443714e538536) (w 0x18436d4e55820e 0x396614b834e9caf 0x155a72dcb7b0aa9 0x1bf43964e5d89da)) (q (w 0x39861f8863c9cbf 0x1d1a72fce5f0365 0x30cc731c3350656 0x399e59889469ccb) (w 0x6f43e54e698c02 0x12e43d94e6b85a2 0x39be5ca8bc29cdb 0x2c04738c65b0b21))))))) (q (q (q (q (q (q (w 0x2644a44e738c02 0x39de2e586509ceb 0x382273cc1d51361 0x48436d4e098106) (w 0x39f619387429cf7 0x9a613282690b21 0x1c0207cc0f902c9 0x1b7a092c1250006)) (q (w 0x10f44dc470183b6 0x92431e4e7f97fe 0x353e25e8d4e9d03 0x29b24c1c3691305) (w 0x364a741cced0cca 0x26147414e85897a 0x3ac36d4e838dde 0x1d2c0df87469d0f))) (q (q (w 0x107c209863a837f 0x3a2635e86b4883f 0x395437183930931 0xdb45f484829d17) (w 0x1d143e484f497d3 0x3a3e1ef84f49d1b 0x7b26b3cd670929 0x3a46105820f04ba)) (q (w 0x82a749ce551b0d 0x18cc4824e95808a 0x6c1d9875a9d2f 0x6c1d9877e9d33) (w 0x136c24c81450832 0x121424383f5124a 0x2dcc4d844db88e6 0x3a76132834e9d37)))) (q (q (q (w 0x3a7e0e1831905a1 0x1552750c36d15b5 0x7241684ea38822 0x1b244d64ea5862e) (w 0x16cc23383ce9d4f 0x17b42de86589d53 0xdac1c38ddc9d57 0xe440ec89b89d5b)) (q (w 0x3ac66aa87429d5f 0x2d6e7398b5b194d 0x2fca759c1f90b49 0x741074bf3802e) (w 0xa1c3a1401d802e 0x6f418b82d0850f 0xcee344833a9d6b 0x1a9420d868707c1))) (q (q (w 0x3ae63a48eb78d4e 0x3ab46f586871035 0x36c239836906ce 0xb4412485e89bd7) (w 0x1a9a75dc1c307d6 0xc1c3524ebd8c12 0x69c4d64ebf8d12 0xa4c1448742935b)) (q (w 0xa1e14882868513 0xa4618b83151c4d 0xa1c12e806f0415 0xa1e67986db0e86) (w 0xa4e19483330e85 0x822713c3db1d1d 0xa1e6798b73050e 0x1a2e3a1868b1035))))) (q (q (q (q (w 0x121424383f50eb5 0x135c185879a9d1f 0x1e6e16a834e89af 0x3ab61b3838d1d59) (w 0x26b2760caf711dd 0xf474a49ad8a0a 0x10401c820a9d2b 0x18f274ace950932)) (q (w 0xfe47304ec387ee 0x107e20f84d51d1a 0x39865bd8ec307c1 0xa1a15fc2bf1035) (w 0x1a7423e481b856a 0x11f616d82d903ba 0x1a765f084d509e9 0x3b0e1c6805f0771))) (q (q (w 0x1df2762c12d0021 0x4645c74ec78c42 0x8e639b8238971f 0x26fa4a1c7371285) (w 0x1cdc52b49bf8e6e 0x278e39b89e294af 0x1ba25b0c73716c1 0x1cdc00446e98e6e)) (q (w 0x3639b800c8013 0x151a007c737001d 0x1cdc60245478e6e 0x304e39b8c12980b) (w 0x358a4f9c73713e5 0x1cdc6b04d638e6e 0x33cc06181228e6f 0x358619687468187)))) (q (q (q (w 0x42764c6011a4d 0x1cdc0048ecb801e 0xeda766c45b08a2 0x1f3a767c4190826) (w 0x172c699496d92da 0x102c2b64ed1811e 0x3b4e2e584671a66 0x19c43be86411b49)) (q (w 0x189276ac5730d32 0x10a4320814d1402 0x5362b985710d32 0x126276bc0990069) (w 0x347654ed9807a 0x13246c94ecb8012 0xc5418b87469b27 0x17b62f685889db7))) (q (q (w 0x3b4276ec38d0931 0x15e42c24ed18992 0x3b4e2648ed29dbf 0x2a743a0816d0db5) (w 0x39444b44dd89ba 0xe74494489790ba 0x48476e445588aa 0x27be4f788649253)) (q (w 0x20fe43281a5107d 0x1a62432c9e305d5 0x13240b24edd94ae 0x295c76a4ee1811e) (w 0x295c0a68ed58d7a 0x1af435a83450efa 0x4340a1414d85ea 0x270609689c09dc7)))))) (q (q (q (q (q (w 0x3b9615282a90471 0x121a773c3331371 0x14c41fa87d31112 0x3932298c4d50e82) (w 0x3b4c77047418992 0x351c10d47d3811e 0x3ba607580c29da7 0x10b4775c42f0d61)) (q (w 0x10c42a04eed875a 0x250a2a0c6b50d66 0x187476e4eef8be6 0x1aec7774ef18c82) (w 0x65c1518a569ddf 0x3bce22f809d017e 0x17cc11282510d31 0x3bd635d85cb0552))) (q (q (w 0xf6402a85bb0759 0x3bde29d856107a2 0x1ac2762cec51155 0x16ec2b084510c4a) (w 0x3a3a77cc3d507a2 0x7241644efb8042 0x16ec4c64efd862e 0x3b1e7638ed49dff)) (q (w 0x250a11ec23d06ad 0x3c0635e850504ae 0xe646d6832d14a5 0x185415486509b5b) (w 0x118c7654f038b6a 0x3b1e2828ec69e0b 0x6ca783c36f1bb9 0x132469d41b384ce)))) (q (q (q (w 0x37de1b58df69a77 0x3c2606b80e30dc5 0x3ada785c6090d45 0x15e45f44f0d8dc6) (w 0x3a32787c92d130a 0xe445808f118d0e 0x1a9632d86a49e27 0x3c563518df5069d)) (q (w 0x3c5e36484570ae5 0x65a5dfcbbf069d 0x2c9424a4f1994ae 0x69c6c94f1b8716) (w 0x294c0d986a69b27 0x1d0c19e8eb68367 0x8412286e30db6 0xb3416583f51d7e))) (q (q (w 0x91667982b3090e 0x3afe28281a70299 0x2d8a780cf0116c1 0x169278ec7cf12f6) (w 0x16826c2c5b91b0a 0x37c42f45e18bc2 0x19a44404f1f90da 0x3c8e26389809e43)) (q (w 0x3c960d384cb02c5 0xf4a793c96312c1 0x2a7c31d4f2986ca 0x3cae28d887e953f) (w 0x4b409486690021 0x3cbe296887e9e5b 0x314a798c3f51d19 0x2b4e2398ad309de))))) (q (q (q (q (w 0x1c724dec9bd1175 0x256279836d012a 0x39ca518ca310d8d 0x1ef453087f51076) (w 0x3cce00986de98a7 0x1f4279ac6190b41 0x118c3e84f3789f6 0x2b644a24f3988b2)) (q (w 0x15da4a2c473090e 0xdb47464ad988da 0x217c78f8adc9e77 0x2a2c22489e09e3f) (w 0x146466d892493c3 0x3cf678787d699b7 0x26143868a6109b5 0x21fa79fc75f0eca))) (q (q (w 0x18045984f41823e 0x172436586849663 0x16e43108c7a9e87 0x20c03b80109e8b) (w 0x3d265b689249e8f 0xf627a5c6db1be5 0x312c1f184250706 0x18b631683b69e9b)) (q (w 0x16127a7c7791031 0x261c7184c6d98da 0x262452549879516 0xa7c5ac49899c62) (w 0x3d460ea822096b3 0xb627a9c97b1b51 0xdb46364f558ebe 0x2c5e58b87c09eaf)))) (q (q (q (w 0xb7a06fc0df1289 0x2be216fc39303ce 0x251628b843b0722 0x16427accca11101) (w 0x74a7adc60503c6 0x3d761268d85000a 0x29dc78e81bb1ea1 0x3d741114f1d88e6)) (q (w 0x27742414f518442 0x2086410822293bb 0x226a7aecf4f06a9 0x1e346f14f5f92c6) (w 0xcc44ad887e9ec3 0x2c927b2c8a91ec7 0x295a592c929071a 0x20ec55b4f6784fe))) (q (q (w 0x12543de8a610fea 0x2ade1c885290c16 0x2a2a7b4c4cb1e85 0x140c79b4f6b93da) (w 0x2dbc6748f1c9e6f 0x1ef43c9838b11ee 0x33a623988cf0f9e 0x16127b6c4cd1301)) (q (w 0x24b43b484870586 0x72c4ec42c3930a 0x1e9419a8bbe9edf 0x1bbc1688ea50396) (w 0x2dc43b888350f6a 0x3cb47924bbf890e 0x3a443781a71452 0x28c27b8c4cb01a6)))))))) (q (q (q (q (q (q (q (w 0x246c2488881166e 0x2ff41c28a329463 0x17340478ee10a5a 0x36a2519c8cf1102) (w 0x180451983691c22 0x28c40808da11202 0x11cc23f88ab1ee2 0x2202518c4cb1236)) (q (w 0x28c44adc33112b6 0xe1424a4a319236 0x23c59b83d51467 0x121c1b28b6f0b9a) (w 0x1d443ac893713da 0x11cc2488f710596 0x256c4554e118996 0x28c432f8e1112b7))) (q (q (w 0x3d1a518c91b1e4e 0x132c0b38f2501da 0x3cb44ad4e11834e 0x1e8c0d38a291c22) (w 0x246c79384cb1462 0xf6421283ac92b7 0x2cdc6f64a3187aa 0x3c9c07284911102)) (q (w 0x1b2c489895b10c2 0x2eaa4adc9170d82 0xafc3d54e118716 0x330a15fc48713be) (w 0xf82661c5290722 0x44c49f4f739caa 0xbf445588610662 0x3c9c48d895b05ee)))) (q (q (q (w 0x256e47b89170d82 0xbba7bac0550021 0x26f210ac15f042a 0x116c3e849bd81da) (w 0x3de64a982ca9eef 0x24dc38689ed09b5 0x361226dc7510eb2 0x19ac4ad4f7b83e6)) (q (w 0x364c436495b922e 0x23fa6c9c0d301d2 0x3df60ea81f316c6 0x26e27bfc1a50eb9) (w 0x68c353841504d6 0xc5427684e91972 0xcdc393883b062e 0x1f0453080d91942))) (q (q (w 0x11cc08089251102 0x22027c0c519117a 0x3d4c48e4f8381b2 0x3b458e83629ea7) (w 0x23c0b28bfd01ea 0x27247a988cf099a 0x21bc7c18317062a 0x11fc27784ed09d2)) (q (w 0x23dc45e888f08e6 0x2b4a7c1c51905fa 0x11cc65b4ad381d2 0x2ff41c28a8e996f) (w 0x1334047816501a6 0x24047c18cb7119e 0x172428c8f811402 0x3c9c23f86cf1236))))) (q (q (q (q (w 0xbf447b895b11de 0x3dfc4244a8f922e 0x1554223844d119e 0x21bc49b80f50faa) (w 0x3b1428d8a6f124a 0x11cc08081291102 0x32d47744f7f85a6 0x1f6c243849917aa)) (q (w 0x1e4c4c2893713ea 0xe2c554878f0f1a 0x15e42398369088e 0x109401483d89f0b) (w 0x2ff458e83ad1e9a 0x1734266808f02ca 0x28044808f85119e 0xb4c5478aad1efe))) (q (q (w 0x23bc793849108fe 0xbf409e88f712b6 0x2db466d4029922e 0x22ac4ad88ef1236) (w 0xec56a4a8f8052 0x2492592c38d164a 0x361c6f98de31272 0x36c07588890db6)) (q (w 0xc9c7074f4d89da 0x1d9c3c982d91bc6 0x27643da87b10392 0x13b42748f4d090e) (w 0x11cc1598369164a 0x22f42398f591c1f 0x2be27acc1011e4e 0x146c4248385089a)))) (q (q (q (w 0x4ec44081a51896 0x173408084910eba 0x3dd209dc08f099a 0x4ec0658bfd01ea) (w 0x4ee04784cd0b9a 0xacc53689d319d9 0x3d6409d88ce9eeb 0x3dd443788f708fe)) (q (w 0x4ee2398f271156 0x22ac45e8b6d1c1d 0x337c4404e0f9e4e 0x337e23988ab1c1e) (w 0x11344408b6d15f9 0x37345fe8849070a 0x1734266808f02ca 0x21bc09d8cdf119e))) (q (q (w 0x22ac5478aad1eea 0x3c9c239847f0052 0xbf447b895b11de 0x25e448e4029922e) (w 0x220209dc47306d2 0x2ab657b8a8f9bda 0xa44308f2701ca 0xeda014c95b11de)) (q (w 0x19ac014495b9272 0x9bc0ff4029922e 0x2bf6112822103ff 0x272266fc1d505b5) (w 0x146c6f64dcd862e 0x3d6619789549c1f 0x22ac4408f758a36 0x3e1e30389b89eff)))))) (q (q (q (q (q (w 0x262e223898b1239 0x33027c4c6071b7d 0x369c1c5891d0cb6 0x3e2e30085191983) (w 0x23fa7c6c44d0aad 0xa4a7c7c38b1402 0x359c2a64f918db6 0x3e4e22e86589acf)) (q (w 0x34da7cac5350fa1 0xbf47b44f978376 0x333e2638cce9ed3 0x33b27ccc50f12a5) (w 0x3c8c5b74f9b9396 0x22aa7cec2f70cd6 0x24ec2438f9d1056 0x50c3838705130a))) (q (q (w 0x21840728881021a 0xa479384731ed2 0x2eac48d4f9d922e 0x1eac4c289f51702) (w 0x2dbc2398f71090e 0x15e479188cf0716 0x170c47b85b91202 0x170e17e84cb0d0a)) (q (w 0x25664ac8a631029 0x170c45582b31102 0x233c2dc89010716 0xbf42658f230d0a) (w 0xa4793891310c2 0x3d422e1cf9d122e 0xbdc0f98f7b168a 0x33227a8c66b0b72)))) (q (q (q (w 0x15e41c58da90c5a 0x27d43c98f511202 0x233c24387ab0f62 0x19ac79188f716de) (w 0x18b6239849105ee 0x2204664c32f127d 0x244c31688ab0226 0xaf47ce85c301ca)) (q (w 0x170e48b80291e4e 0x3e0a316c2fd1ed9 0x3e0465b89130b92 0x23bc23985191f16) (w 0x19ac47b88cf0b86 0x245c3168f511202 0x124479382bd0052 0x309c5918f609b53))) (q (q (w 0x26140ea851b023a 0x2e0408082ef1102 0x23bc23985c919d2 0x233c17e88bd0b86) (w 0x3d44480857916de 0x124479382bd0c5a 0xa448b866b11ee 0x244a5c0cda91236)) (q (w 0x23dc4808b811f0a 0x1244169866b1ea2 0x170c4778f27057a 0x245c430862d119e) (w 0x170c4778f7f0052 0x2ab447740299e4e 0x3c9c01480e50b86 0x26341e382228053))))) (q (q (q (q (w 0xe446ee45c383e6 0x2fa4746462d8726 0x1a9c32d86870c0e 0x24b441d8a8b0d8e) (w 0x24943dc8a61130a 0x40443f852d066e 0x3a443681a7042a 0x22e4793847301a6)) (q (w 0x404500421591da 0x24dc43f852d124a 0x173c10a84870f56 0x23341b4857d08e6) (w 0x1b2448886bd1232 0x329a10ac02911da 0x1b1a556ce110e32 0x24b441d85850cb6))) (q (q (w 0x34dc3dc8a610376 0xda40808153124a 0x28040948dd90a5a 0x54e074886d034e) (w 0x125435383851a25 0x121c3d5893712ae 0x2ab447f81f302a6 0x85443f852d066e)) (q (w 0x1af436489191222 0xa4793847311da 0x3c6a0a9c8cd06d2 0xda4239813b1b3a) (w 0x16d436842158a32 0x2f9432f8efc955b 0x182c37782c31076 0x1f043dc8a610c1a)))) (q (q (q (w 0x24747a984ed09d2 0x11cc47f8579196e 0x23341b488b91e4e 0x146c2a4869b155a) (w 0x309a161c15310fe 0x28dc6f18aa9071a 0x32d43eb87d9130a 0x246435d8911088e)) (q (w 0x3c9c239887f0586 0x23341b488b90052 0x40478e42c382a6 0x11cc78d821500b2) (w 0x211a10ac51906d2 0x376465c81a50892 0x233450081010252 0x29bc436821511fe))) (q (q (w 0x2334239851910fe 0x11fc2488549099e 0x2ab67c288fe842b 0x73c1c28daf0561) (w 0x69428d8d3715f2 0x376443f8083004e 0x7cc08081290fc6 0x1f9c4368aad1402)) (q (w 0x246435d8911088e 0x152426782c3042a 0x124423f82d302a6 0x233442f80291e4e) (w 0x1af47b1891882a7 0x21fa10ac8ed0052 0x22a410a82c39eea 0x23d20a9cf2702a6))))))) (q (q (q (q (q (q (w 0x54c0148af98ce2 0x2e0601d83ba82a7 0x18242dd8f971b71 0x23fc32d86870c0e) (w 0x329c363833b0d4e 0x1ee4530892d1076 0x32de19b852d1172 0x21b4423831916b1)) (q (w 0x28040d381ab11fe 0x32dc49281011aa2 0x23c793887f0a5a 0x3e6c3af4b599222) (w 0x1b245ac8f64996f 0x9ac5f24ce98052 0x20ec0d186a7082e 0xfc43e08a610e4e))) (q (q (w 0x11cc65c8ca1124a 0x2f9619b8b8d0a32 0x22ec4e08d5f03e1 0x364470489c181da) (w 0x5d44a083829a27 0x22ec3268ee507a6 0x23c44581f1044a 0x13b47ab41758b96)) (q (w 0xba40ea8b691392 0x1a6c0dd81d30692 0x27220f8c5790afa 0xe145b48a6509da) (w 0x7c4110817503aa 0x23c45c847308fe 0x2e342e585190afa 0x3cf42a841758af2)))) (q (q (q (w 0x4c3718d8707c2 0x23fc55b815502ea 0x2e3428c84731402 0x47418a8313066e) (w 0x2f940808d13022e 0x22e443f80d9062e 0x2b4c43686d10b96 0x1a6c2be8ce911da)) (q (w 0x11fc2488f27057a 0x59407a89c082ab 0xc5c5f2810102aa 0x22e415e887f01b2) (w 0x2b4c436857d011e 0x1b442e58f2711da 0x5567b28ce90d36 0x3ca20bac44d0c75))) (q (q (w 0x139c27f8483185a 0x3a3c010848683e3 0x19364e58985059a 0x556014815515f1) (w 0x2ecc15180991e31 0x10d42268847034a 0x139c49b87d5196a 0x222c2398ca1124a)) (q (w 0x21b4151c0f50a36 0x1f8c43f851b14de 0xb2a4a0c10108e6 0xc9c18a82df1112) (w 0x1da41f087450f32 0xacc23989cb1e1e 0x205216fc5791e4e 0x1da628d87459ad2))))) (q (q (q (q (w 0xacc381c70305b1 0xcb475089b88f33 0x261477e8799064e 0x21fa3ccc2b31396) (w 0x250445482b30ed2 0x27060148f270202 0x124423f89bd1b21 0x21fc28d8a6f10da)) (q (w 0x23b44e08f2708e6 0x35244e38cb494cb 0x694423844d053e 0x146c537886d14ca) (w 0x23b423989c110fe 0x1de45ff49c79e4e 0x32d418a87e10e8e 0xa4c226829f132a))) (q (q (w 0x69436d86df108e 0xa8c704811d022e 0x29bc43689c70026 0x3c9c239887f0a36) (w 0x222c5b0823b1172 0x23b435d89111382 0x55401489190d7a 0xacc16f8f54932b)) (q (w 0xa7c1aa42df9e4e 0x205640a887e9383 0x47c3b44a658ebe 0xb0c454476990fe) (w 0x23b479389950587 0xa40aa89190d7a 0x27320a9c85f02a6 0x5560a9885f042a)))) (q (q (q (w 0x372441c88131b61 0x1cb41988a690366 0x1e4c5c042158dae 0x24a41c687bd15aa) (w 0xacc3b481549253 0x3c9c42f8153139a 0x121c79d848482a7 0x5564e5898519da)) (q (w 0x20d23b4c36d1e0d 0x2adc65383e11b2e 0x36b431949958af2 0x297c2bc875f101e) (w 0xf842f2836d13ba 0x27764058d8716f6 0x33725c0c36f1edd 0x1a9c0d987ab0b1a))) (q (q (w 0x33762398ddf0906 0x24b42f48de9069d 0x20d4113825d0ef2 0x2adc0d98dc9107a) (w 0x29a466e84ed1b0e 0x2004198820108e6 0x48436b872d1112 0x3c9c06d80eb19b6)) (q (w 0x2ba42768eb699d3 0x2614530883d0906 0x11cc3af87650ece 0x27dc3e18b929a27) (w 0x22241988d1319d2 0x1f0e7938cdb0242 0x3adc0d98a631495 0x11cc1f08ddf156e)))))) (q (q (q (q (q (w 0x2492531cf270402 0x78c345481d903a 0xb5c77e8d670af2 0x1d9c37789370fae) (w 0xacc3da87ab130a 0x15fe2bf86348d17 0x2ba4353858d0365 0x29a4396893712ae)) (q (w 0x1eac0e587670dae 0x11cc24389d90f6a 0x336c08c81210662 0x183c12e8b4c8367) (w 0xcc41008a691b92 0x91457449d99172 0x272c4c28a61107a 0x27643af87650ece))) (q (q (w 0x11cc1f08a63156e 0x1cb4371836d0662 0x3c9c0d9836f0dae 0x46445c81210402) (w 0x1a2c242424599b6 0x1b6c3c5824509d2 0x11cc0d9836f0dc6 0xebc45c8f270402)) (q (w 0x336c08c81210662 0x1d246ea8e5a848b 0x24624ecc473062e 0xa435e8cdb9e5e) (w 0x197c15f8bbe99d3 0xafe15b87690cc6 0x1c1c3dc8ed90289 0x33a447647698222)))) (q (q (q (w 0x121c7988484977f 0x12141b78e9299d3 0x2efa6afc473090e 0x3946ac4bbf9e56) (w 0x35a614b83569acf 0x21fa6cbc6091699 0x3c9c6cec0e51bda 0x2ba20a9c153177e)) (q (w 0x383c43f4bbf9d46 0xed41eb88cc9b53 0x155402c8385086a 0x24dc3eb814915d2) (w 0x1ed43d589850e1e 0x4f4248854909a2 0x53466d44d188fe 0x69c282850f1116))) (q (q (w 0x14c419782de99b7 0x11cc54584d51c4e 0x3b1c47f896d1e4e 0x22e401484731232) (w 0x21b4476850f1116 0x14c614f8c4285bf 0x196c162806d1e2a 0x2a2c5f4869d077a)) (q (w 0x3c3c3c9876f107a 0x24ec3b38985125a 0xf8416c875f0ec6 0xb7c29485230662) (w 0x1b4c3e6880b0de6 0x22a415989291112 0x25a421a836919b6 0x14140d385710ae6))))) (q (q (q (q (w 0x36c07480eb10da 0x3c9c100847301a6 0x217c0a988b90052 0x246216fc8ed0a1e) (w 0x1f8c29680830dd2 0x1f3c47f8a0110fe 0xda424387ab126e 0x1a7617a8473119a)) (q (w 0x88448c82e70d69 0x1f8c43f80330a5a 0x23c2e587d31da2 0xbd4287857d0d3a) (w 0x2804067817a8d3b 0x116c3e886251a46 0x23344b4856d08a2 0x121c242836909ce))) (q (q (w 0xd0c1a2877d05ea 0x217c4768ebf0d6a 0x198c16743439116 0x35442e747cd93be) (w 0x89410d81f305ce 0x15940b345cf85ea 0x9543f180bf0d32 0x173c0e7825104a6)) (q (w 0xa7c42381ab0112 0x1ed43bc83530506 0x3afc43683190686 0x246435a832513c6) (w 0xbd434e89111e5e 0x222c0148f2708e6 0x143c2be885f02a6 0x3d52128c2df11da)))) (q (q (q (w 0x14a4291833102aa 0x2daa0aac2b308e6 0xda424387b50ece 0x14140d3857112d2) (w 0x21fa1a1c2b308e6 0xd0c43683191422 0x22a415981551232 0xa479382df04a2)) (q (w 0x143c42f81531172 0x14043e8415591da 0x10a43e8425189f2 0x1efc2b8857509f2) (w 0xb7e47688cd12d2 0x336c1a1cf411151 0x3b4a2b2c0e910da 0x21b418c87cd0376))) (q (q (w 0x16419285730a0a 0xedc1dc82e9086a 0x1bbc4fa87931efa 0x1ed43d587b10ef2) (w 0x35444668369090e 0x124c080850f08e6 0x1f322e7c2f50aca 0xdbc0e5848713a6)) (q (w 0x47408b83e10dc6 0xc6404a85250a56 0x6ac436884710fe 0x1a7645c8473034e) (w 0xd0c42f85cf11d9 0x23b40aa85650d3a 0x217c0a980291e4e 0x79c1c98ad482ab)))))))))) (q (q (q (q (q (w 0x55679581548acb 0x13640b983150699 0xcdc0d1819f015e 0x1bcc389806d10fe) (w 0xef41c686d30006 0x26143c98a8b076e 0x1ee43de87790e4e 0x11cc48c89250f82)) (q (w 0x36c0aa88b90402 0xda42b9843501d6 0xa4282857112d2 0x3c9c074886d034e) (w 0x2be0a988ed10be 0x207436d81c91cf9 0x23fc1598b2514ee 0x3b5476388a904b6))) (q (q (w 0x25a41b480af1d7e 0x222c45c84730ae2 0x36c069815502a6 0x69c014850501d6) (w 0x23b479380e910da 0x3c6c47f40af90be 0x16a22e7c0591402 0x272420788ff0752)) (q (w 0x3bf42ff8be91d1a 0x2b5c353865b0d0e 0x3c9c248833b0d8e 0x11cc4668a8b1172) (w 0x23347be887f066e 0x22a44e68ceb0dda 0x24b43fa883b1a32 0x29843b386ef130a)))) (q (q (q (w 0x24943e087b90f7a 0x21b40d380d31232 0x1a764768f2701d2 0x1bb609480a10fc5) (w 0x141444582f51e02 0xacc3a246f3834e 0x21fc3e886f31152 0x2bc34e853b0a6a)) (q (w 0x3c9c06980e910da 0x23b40aa885f0052 0x1a767688b58815f 0x27341b28369119a) (w 0x261468c84871152 0x24943e087b90ece 0x1bce79384731232 0xc943be87b705bd))) (q (q (w 0x1ad443f8ebf10da 0x2bc379802902a6 0x222c42f815511da 0x1c94517892485bf) (w 0x6ac4238095014e 0x278c18c823b05be 0x3afc35a886d064a 0x222c45c8f2708e6)) (q (w 0x1bcc014887f02a6 0x23b442f8155015e 0x23344b487be814f 0x32c43d542df91da) (w 0x11cc1b48725890e 0x1c9623987248e8b 0x3b842dd80ff0759 0xd9477b83d907a2))))) (q (q (q (w 0x23c22d81a70e4a 0x1d14466896905be 0x29c29d85350fa2 0xaf4248847f05ea) (w 0x1bcc0a980291e4e 0x217c0aa88ed015e 0xacc5d0881c814f 0x55479380a71152)) (q (w 0xbd42e7815e814f 0x34c0aa84730686 0xda4074886d034e 0x29c0808d93119a) (w 0x2be793885f11da 0x1eac49b8f8f0929 0x173e2398369090e 0x1f3424a81cb1e19))) (q (q (w 0x1eac377893712ae 0x3c9c23984870f6a 0x1a72379c9191172 0xc6404a86f306ca) (w 0x47408b886d108e 0x21fc0d381ab066e 0xbd42e788cd1aa2 0x24640808f2708e6)) (w 0x23b40aa885f0686 0x2e7c0af014e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,138548264091780),(14,1333091880732368901),(17,544758906216522944908151144581),(19,8560118009301034123397),(20,1135000021944164437),(21,1121523314164293729),(31,10551960982613777399815),(39,13825794191),(41,7969822193993922060423),(43,1035941177416278183),(55,178283313818643190094904737796),(61,69823878703367138647023751),(64,8560262140434175893637),(74,250089580634926464646554746897),(80,544759511306622050728527675525),(83,5030456037479153618155795369885718),(87,5030456037479153618155795369885717),(97,16321605477540953281576964),(99,12544200348019135275027),(100,124824616379946375282081811),(108,572010483016966175),(111,3210116312180875042841),(115,1071983720276877513),(120,65289927318509556509859976),(124,65289853400911829846261893),(125,8117540287063193264261),(127,954862087519248519),(145,163424406791147737239764647940),(146,421964425521710937570674693505602948218884),(156,117657945956485),(157,31133566520765790011596820),(166,347130055658815803393863585041862202990745),(169,9482743439510144213077),(170,614069340512591993854027800600),(186,13577312605487772336145),(192,31241013747733101957821688735509081228391831715844),(195,102265387180181),(216,10773348923201055662084),(217,1416234810301726839448864548010525579949703188),(218,224307217989731),(219,108312969494662),(223,17614319690372888063741565640026431525),(230,1878056575655616589),(233,1026919682631049348),(244,10846928735012546469894),(245,11953940561512800755716),(246,10847144912193109417990),(248,3791471090716486428303947950476205055042822226),(253,819750800968704134),(254,1035923583082487942),(255,1035927981732978822),(266,28318010474430930146720917413661227673253734039556),(279,1806001728584532012),(284,102266259734690),(286,175925887344677),(290,2765566019723319243524882480767161582081204244),(291,110025384171170425272369220),(296,1139547060267884750),(299,8744747577974843482260),(308,1612345298024652847),(310,130870278536229392593764366),(314,1144046262788145329),(316,1144045712428351662),(323,3300654586221377625692393813007578311145078788),(324,14610330271413866733609),(328,402911936794586906575333554695848488747012),(329,1783483730783207455),(330,152464114477142015958780081212700852887598),(337,23112760206314626321927955445046797112340556013590),(349,1396163716931960851),(351,1416241616613598121519510662701530259516456966),(353,9150404769024272146485),(355,227799103071384261606796066828),(367,633901773822713712494573584408),(368,7969822190145161576469),(390,126035017979635242799349786),(397,32038784983802034472189980),(401,1135011022027194523),(413,1720444882952609823),(417,136351656370199),(420,17047216301),(431,138554573168781),(432,887298196832829572),(433,896305396087570564),(440,59488956659663841706005026728650768388),(441,12027664488512367419431),(442,77078171670978891817230471),(447,1026937276964864197),(448,1026937276696404100),(449,1026937276964839556),(458,12027736550504854511622),(459,2150187984958800258232302042628102),(460,13503584176538181550126),(468,963883583378350214),(469,1035941177416278150),(470,1035945575865442438),(485,72544146368541726703468748),(496,15053020595190753755202),(500,986377388634980484),(501,107605761626495690282967060),(510,8560262140434176327816),(514,586853704731496090487578239174),(517,125359158239381),(526,15237582624165011775561),(527,7464206540632769634497637359419420),(528,7933005284632488460420),(529,124825649582289029129879566),(531,9445746396616225054880),(549,1657386792661884945),(554,69823103940122639177228424),(574,562214267069036816479660004715971211501590),(582,1148557009375518910),(583,1477242806694649923),(590,1121523314164293758),(616,56663373932356309899070863391345287188),(619,1837537925454864445),(621,6267527041043050268294787979460628),(622,171519927146443689855739045378319745859588),(623,302085178237183191116553625620),(635,12617996332616565121031),(649,119688342092277903713206338),(664,38387564007171352424529937),(672,9445881506804203700414),(673,139653010940118),(675,8892344073304956797065),(690,31133049957870936080433159),(701,3209981195945246973981),(703,111225344864158031410495525),(717,70427898954367079189643417),(723,8781695141207319584934),(737,574474001701291445070431912105),(743,5152346108668036879677005610262552),(749,195720251220004),(750,210015244607582),(751,1040449724912705683),(752,76775645027646453677670566),(756,1639371844329504812),(757,1639370194458083372),(758,9335137996365947764900),(759,77380144830940816776732848),(764,1080994217999302828),(765,16710443045),(766,1396146124611698719),(776,13503521126143398363182),(777,1121514518205350023),(785,1144046262788341966),(786,1080995317645164718),(787,1144046262788145326),(788,1013428127551529110),(790,2150190460839210870385628521054212),(806,567607605098280528745254893184366885879814),(819,11363649242107861958661),(833,27917778992),(837,19887948865574590597077244497570412697355029281352406746439686),(838,1783494729926393914),(847,130568674500334762670415920),(850,1720444883288440894),(867,1720444884831887391),(873,1751936540138848260),(874,16911949879),(875,1769950938648330244),(876,1603340847750209572),(877,1787965337157812228),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(882,1603340847750471748),(883,15384967400829044949012),(884,77077913371508819166044296),(885,2531609),(886,41210530539249016756421330105202303124),(887,3547445),(888,15975263202941212065817),(891,3318025),(893,3481873),(894,1769972931565568044),(895,2629943),(896,122406174453919455710953476),(897,279253416822571030),(900,3449113),(902,3514649),(903,3547417),(906,3318043),(907,3350811),(908,3137895),(909,3416349),(910,227806659927749087301724176396),(911,3514653),(912,3547421),(913,3383583),(915,3547423),(916,3252517),(919,3252519),(923,1013429776953188487),(924,163279154626568),(926,3547433),(927,3136225748696426758169),(928,68010268698594047796912273),(929,1783483730447679532),(930,30528845325015145781575700),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(937,2941225),(938,2287666510257906286612),(941,247610980104290664207699984388),(942,9187383865151929393300),(944,175925887311889),(947,3547447),(948,15348082927575582801927),(949,1148536666665377993),(950,13134568224770857803817),(956,3547457),(957,3252551),(958,1148557009174143198),(959,2150183033198643116711202311913476),(960,3318085),(963,3318087),(964,3318109),(968,2548009),(969,3481929),(970,11474383776134128279590),(972,38091568499922374379845407611085020871180587237398),(973,11806186453391546572823),(974,572004987136565279),(975,15385039458423552778281),(976,8892371098750474723463),(977,138548934582325),(978,51177427936563469212387987540404125700),(979,2271892346101135253292025345753104),(982,2941269),(983,7748722306208515335563014614532116),(985,999917878961954969),(989,1153061704688918703),(993,15438527294091883468384049079990805987022319575061),(994,1135017066924613713),(997,51177427936563469212387987541813526534),(998,6247232247505349376508004915249172),(999,12618036865013211799574),(1000,136354073264332),(1006,3514721),(1007,8892362091551219982469),(1009,1116993323170717828),(1011,3579060210201847570461),(1012,3481957),(1015,65289410679057909577621637),(1017,3449191),(1018,3481959),(1025,1724940787072729136),(1026,2150158272886700134584118252052486),(1027,10921593997897654149137),(1033,3481969),(1034,1396252229765619762),(1037,27038962370325525408277374165328610927216661938180),(1038,28412966877252667945926678),(1039,115767265224433358701256726),(1040,574473093789347041394067308676),(1041,3468402264857574031380),(1042,77380661380311127124476073),(1043,1153061707239080118),(1044,139650191056927),(1045,1396163716932083743),(1046,77380144799411771899838671),(1047,9408924968811891458255),(1048,69521204589656107308613785),(1049,3210003715043230998548),(1055,725163654659670032),(1066,119311306506264),(1074,9408668240540165521570),(1090,101166009729078),(1092,15089819494550180372486),(1094,9445872508950931800237),(1098,2693440830086247030804),(1099,8855247886883912065045),(1117,136349240836228),(1119,38386863152510234679238678),(1121,119307279974472),(1156,1035945575865442455),(1158,68010194893611054185111712),(1166,12618036868861838114889),(1167,12618036870511105556559),(1168,2892073),(1169,2892057),(1170,1540282755446382614),(1171,1720444882952806462),(1173,1657454962584436784),(1174,3416421),(1175,3023205),(1176,187468410437652),(1177,11363577188362718978073),(1178,1148536666665377990),(1179,3383639),(1180,2810185),(1181,3383607),(1182,32644723813277031559643172),(1183,3136225745947647483926),(1184,2821381861122674891883483853980787613268353077),(1185,5192928284428129117191315299475606),(1186,4169428084752130891798),(1187,14093884496544566927422),(1188,66498963579883003948712076),(1189,2810137),(1190,1265563178176757782),(1191,1860056471401062422),(1192,12655038443398636167190),(1193,1540282755446104086),(1194,28412966877252667945951263),(1195,3383679),(1196,3210116313280386842655),(1197,1544778657552711748),(1198,1121528813467541688),(1199,2039860),(1200,1474612),(1201,181),(1202,1612349146651205702),(1203,119307280056392),(1204,119303454654488),(1205,77380144799408473029337248),(1207,27807507699143586152136724),(1208,2629941),(1209,270245118056202276),(1210,4686022494356415168604),(1211,4685981958111478079561),(1212,1544781406935744532),(1213,2941271),(1214,279253416688271382),(1215,8302025743298712903840),(1216,9445854480807251869865),(1217,13134536690778379984932),(1218,3416405),(1219,2576145824641596667782114608562249),(1220,314470925711973432398193434694),(1221,279805582297442758076450619465),(1222,1044962120432017577),(1223,1044962121573015718),(1224,176478126571600),(1225,176478126587984),(1226,37269708003083375317310067850161392406552744804402),(1227,169878707732528),(1228,1724931989905834064),(1229,18740379584593130716053524),(1230,1040450275608436886),(1231,8191327264457543041159),(1232,1720444884831944759),(1233,2810177),(1234,571987392601653286),(1235,633898146676301985933656662152),(1236,8117540287063462060180),(1237,886396201694690895436865437737),(1238,77380587593328782958895257),(1239,11363577185613537116185),(1240,10920981453922841731110),(1241,3137905),(1242,16980574292),(1243,2072660),(1244,262470492037476332793191841836),(1245,2072628),(1246,5030493198954663239095543972143236),(1247,77379554463061318557016224),(1248,175929444253713),(1249,1720444882952609847),(1250,21476401200),(1251,2765597331019144241013912603148936906007044181),(1252,314470321470415540720478142508),(1253,3416373),(1254,101716168220726),(1255,9445872508950931939516),(1256,9445872508949925167261),(1257,2793781),(1258,1535756613347213332),(1259,25692699239112873404039188),(1260,32154296157679423551377293703472011075471580446740),(1261,119310501748822),(1262,37269696852710776011423773145685025602453794906165),(1263,30528992889958886600376340),(1264,30528956027997586780135441),(1265,1148522920622260386),(1266,3137857),(1267,25703202864),(1268,20737130544),(1269,3579082728199984545812),(1270,3514709),(1271,725163659088871452),(1272,1153060607593250925),(1273,8449622213886123122823),(1274,3383655),(1275,1720444883154198590),(1276,77380587521269540660576461),(1277,1531270607113969684),(1278,6493974569610130817105),(1279,42374010715938123311217990281892855944),(1280,1040432681274646678),(1281,262468981064678267941168398340),(1282,999920078253432979),(1283,1860047126156558406),(1284,77380587593332631719485609),(1285,115465033918152339079282710),(1286,102762421323924269040902169),(1287,2287666507508657471496),(1289,1860016886029533206),(1290,4169419057209629024276),(1291,7969952819276588228756),(1292,64987179116064012466552977),(1293,1396185707164614694),(1294,571990141716283430),(1295,2793769),(1296,2531625),(1297,34155880916661281571020838),(1298,7969822186296669437973),(1299,7969822186295728988181),(1300,65288783422205409042309253),(1301,1771072099553237975048),(1302,1387154318989631508),(1303,3449175),(1304,574473699433001609407595872390),(1305,1540340480276619346),(1306,175930383663135),(1307,3449161),(1308,3579091732649990455304),(1309,3579082725450735730696),(1310,3579091732649990471688),(1311,3137847),(1312,255924466300163609241788862052647153520837195420868614),(1313,3579082725450735714312),(1314,3449129),(1315,1387141674270367780),(1316,29058646064),(1317,12618144956902162448454),(1318,2793801),(1319,270242367599198228),(1320,108210298332287599078989862),(1321,1396149973036736550),(1322,62871706505693199774892168),(1323,1139514621251829917),(1324,13134536697924198768681),(1325,4686022487209388245054),(1326,572024229395562527),(1327,15385071001765033975876),(1328,3514711),(1329,167856229626106673764344738274105292743016478859992316589346578438),(1330,1873633790266892338),(1331,10920927384338698674214),(1332,1396185707164639270),(1333,16711352344),(1334,12544222866021097578525),(1335,3579091735399373381661),(1336,1540282755446382662),(1337,279256165802983444),(1338,1585329197751697481),(1339,31133566489239492302766102),(1340,12101573072442572177416),(1341,3481897),(1342,1544764912113598486),(1343,9445818464106941358256),(1344,3514697),(1345,2695465),(1346,34155733486834873408847880),(1347,12101424440460527869977),(1348,508960090515554321),(1349,12544240884268099321929),(1350,228700096462856),(1351,9297582399349047107604),(1352,1531274456545517588),(1353,7748194942241286634894017040072748),(1354,8412616117598292582454),(1355,1771072098453726330888),(1356,12101573072442572193800),(1357,76473450434700800018350225),(1358,14610298737421724516418),(1359,1589832798251384880),(1360,4169450602750603296816),(1361,4169401060404648001544),(1362,3579082725450735730756),(1363,34155881083315910609543238),(1364,12101519022650443767878),(1365,10920801280799883444249),(1366,337598325582612150507249241716553217908760),(1367,141303955308656),(1368,16711745608),(1369,17047691390),(1370,153940822007828),(1371,4685936913318104653886),(1372,138542156292119),(1373,138544303775767),(1374,31133566403654604560826376),(1375,11363577184513824161817),(1376,4685855830930679390233),(1377,2695449),(1378,34155733401264832295149588),(1379,250089580561121479450496778260),(1380,1261146439967514644),(1381,66497856775238581375606917),(1382,18858098736),(1383,3579082725447514095624),(1384,1121500773102297238),(1385,4685909891720541544477),(1386,26297162157928486757777430),(1387,1720444882952634419),(1388,77380144799410672119316625),(1389,12544222866021097775172),(1390,3394583760612538630164),(1391,16913473636),(1392,2629913),(1393,1612349146651058246),(1394,15237506057473788264470),(1395,279249566853939220),(1396,12618144956902162473030),(1397,1955580071587468181512),(1398,100064081469494),(1399,1157562006184059030),(1400,1261037034399662085),(1401,10920927384338228887560),(1402,27917795388),(1403,138544975437911),(1404,16980574308),(1405,180871340670984),(1406,574473698252265855907775185030),(1407,39881383643390443131807643919503704200),(1408,14093884496544566927454),(1409,2150128559605231334346751075393563),(1410,3137893),(1411,38387564232372776082063408),(1412,77379554476576516559077533),(1413,1013428677844263110),(1414,1013430327178879174),(1415,972895730301067411),(1416,1117010917370028164),(1417,2810153),(1418,9445881511752878506183),(1419,1544748417559986184),(1420,1481698022776799240),(1421,1265562078530797588),(1422,109413756493959),(1423,3394583752915957219336),(1424,4169450602750603272240),(1425,15237474527328594370598),(1427,34156213174254881468710950),(1428,130857387212871),(1429,1855545176266244144),(1430,65289927187904618030112904),(1431,1607847196761096240),(1432,13208440781556264263750),(1433,127004733988935),(1434,127001042673703),(1435,139654889914463),(1436,101167350997015),(1437,7969822190145161576581),(1438,9187564043226247266488),(1439,127558852329543),(1440,127558851551271),(1441,8855473099851636269140),(1442,127558852092039),(1443,12101573059248096747537),(1444,12101424440460393652241),(1445,1040432681274491015),(1446,572017632124321840),(1447,38387564200847577482494000),(1448,228702579818544),(1449,1612349146651205670),(1450,70126220906302428157116551),(1451,1148541614534877334),(1453,7748766889280406320438368174661726),(1454,13577375657532561612848),(1455,238048428654640),(1456,9408668240540165488790),(1457,13208332683068834390054),(1458,1135039057156775977),(1459,118207567093831),(1460,38387453520385336395939878),(1462,138550679625751),(1463,1135032463845400645),(1464,15384967400829514850324),(1465,2150190453584585897409895756611588),(1466,1333157302144147492),(1467,693309292636407484270724194324),(1468,14647012062339038109700),(1469,123314603042287727034376258),(1470,13208364209366676987945),(1471,1585320401255964703),(1472,30528513261087326856183813),(1473,175929444237353),(1474,202317723689008),(1475,3023129),(1476,212945636025492529259076435972),(1477,32946918338680239438708780),(1478,572010485097603134),(1479,1396163717401862163),(1480,1396149973036507155),(1481,1531277205727518788),(1482,1585336894333083733),(1483,1153060605445120093),(1484,1261054626988498963),(1485,38386973864503724162400276),(1486,9408956492909435797708),(1487,27808430076882417189330964),(1488,16643514423),(1489,16644038719),(1490,136347965464671),(1491,238060911452208),(1492,572010484359102495),(1493,13208440776058035019846),(1494,886440029462153668466744107109),(1495,1396183508611162150),(1496,99135643833552435346219033),(1497,62871559003799854209179781),(1498,1585329197751640141),(1499,119996218156275477900419097),(1500,1261048030589820950),(1501,11437553313092724842521),(1502,13023973324872827199510),(1503,871613155500394659892387553359),(1504,1720444882952527919),(1505,33853944744784538091667500),(1506,33853944758301934177763377),(1507,1040453574210543817),(1508,255046176864326375480163336233),(1509,1148557009375576286),(1510,1153061708514517214),(1511,1148557009375445182),(1512,108210298300744259745538086),(1513,11437229051170506792998),(1514,1612345298024325127),(1515,15237433991081509568537),(1516,1148554810352263390),(1517,13209454080476299665487),(1518,1603340847884836932),(1519,214020291254243630300654520572190951052600703864324100),(1520,1603336998922854436),(1521,33853944681723146380099628),(1522,2576128492271751886425417639518230),(1523,10551960975468025602070),(1525,1071984270166909129),(1526,1148550411634532553),(1527,14094897809210108289103),(1528,972895727079120967),(1529,1333088032240345093),(1530,10920927381589449711621),(1531,169876224393236),(1532,9408924972660920205478),(1533,14094897809208564785231),(1534,574473094970082794893888102536),(1535,175925014814737),(1536,1720444884026376251),(1537,1153061708514468047),(1538,65894390187793823386845316),(1539,194065480204296),(1540,1819512527466668073),(1541,1071984270166646959),(1542,1085495069048758447),(1543,572024229194088508),(1544,972895730502393991),(1545,9445881505702342918306),(1546,901327947130237140924564340777),(1547,13208332681418425835527),(1548,1531274456948449348),(1549,279256163923705876),(1550,279245718563225617),(1551,1589840494832894014),(1552,1139547059999326365),(1553,1950105370647273477),(1554,10920936392636995239944),(1555,3791270980257251462960290220463081835398078470),(1556,886432171481282684980134993958),(1557,72846304000439192561197192),(1558,1117025213370474697),(1559,139654888955999),(1560,2941239),(1561,122408425186410819356295234),(1562,1400689310483333182),(1563,69520023853914703256535174),(1564,122060220317767),(1565,122060219670551),(1566,3579091732646768836616),(1567,1135007163736072215),(1568,1040450275608019079),(1569,4685743240939995267094),(1570,34156139337734042524713008),(1571,8560262142083443769477),(1572,8523395679932774949014),(1573,574473094970082794893887996036),(1574,9187518998432269648040),(1575,45641635600347819841929271),(1576,574473094970082798742581878982),(1577,12655038453846748413990),(1578,3579091739247865643028),(1579,1080995317645164735),(1580,9445881515601102094542),(1581,8191327264457543311495),(1582,66498484090639526938181777),(1583,572017632325533727),(1584,2941249),(1585,12987985061900918005828),(1586,13209309965288424849455),(1587,1396146124410314774),(1588,1396146124410314777),(1589,122060287959111),(1590,30528992921485734199197732),(1591,1396172513025081391),(1592,1612345298024800335),(1593,7379269648765816537155),(1594,1585320400517718047),(1595,1148538315999994054),(1596,1148550411634417862),(1597,1148554810150944999),(1598,1076488417469587590),(1599,122608969900183),(1600,1585320401457192977),(1601,12986944728738600427537),(1602,175930383761463),(1603,77379554490087314904653984),(1604,77380661375804227284615342),(1605,1544804498559189054),(1606,1914091971422060592),(1607,15827720793143261036564),(1608,1035941177416278153),(1609,1117003217700716560),(1610,7969822202789545279623),(1611,3579091739247999860758),(1612,131404995559591),(1613,65288783381671362860032133),(1614,972895730301067417),(1615,13577312604388260708369),(1616,3579082729299630088214),(1617,8486475169636828758163),(1618,13208377720165357969481),(1619,14093884491596093440062),(1620,14093884491596093464607),(1621,4169459609949858037808),(1622,30528956027997586645917716),(1623,4605276765716465124106420426129301742576713772),(1625,1121527164670107745),(1626,1585320400987488287),(1627,1400666216913584157),(1628,4685909891720205819926),(1629,1121527164602982497),(1630,14093884491595489370191),(1631,33853944744784538091667493),(1632,314470926191638321759169167433),(1633,38387453520385335926317078),(1634,77380144848956865694474416),(1635,1616862093402554430),(1636,3136194219649267867670),(1637,12544240884268099248148),(1638,1603340847884836900),(1639,77380440019376194692128928),(1640,77380144799411771564171424),(1641,12617964804669589348377),(1642,3394583752915957235732),(1643,1261037034668236822),(1644,175925551824927),(1646,8559156300310410178852242140219540681691479973491405367439603222001803270),(1647,1396207697397170198),(1648,77380144799411771899830473),(1649,1071984270166843593),(1650,1148545463832142025),(1651,8302034753247350358097),(1652,56494339993988603185526910993064755220),(1653,6752269527285920596103),(1654,1387155418031472669),(1655,70126220906306276448305288),(1656,42041724001885539835292774635983650992),(1657,67),(1658,77379554490087314904318097),(1659,2924853),(1660,118761685901462),(1661,38386973864503722148880409),(1662,36875853429412795251048468),(1663,30528992813381748808515604),(1664,279256165937201174),(1665,175926021529617),(1666,1914069978505052168),(1667,122060287959175),(1668,122608030015634),(1669,4685968444013859700798),(1670,9187523510829600923783),(1671,118761685573767),(1672,77379554490089514531528857),(1673,555392499129436203248796644688209918836798),(1674,215426352508498191853126098952),(1675,1396185707164614678),(1676,1396185707164639254),(1677,15385134050509878386741),(1678,1139534415481462938),(1679,77380661308244735987212496),(1680,77380144857966262831538351),(1682,65289669010057028514816133),(1683,1657386792661942313),(1684,62871706577752443885592712),(1685,72845344589573134576918664),(1686,1585320401323089951),(1687,8486502191785355886792),(1688,100616455241791),(1689,72846340934460285912645768),(1690,175926021627933),(1691,70126220762173494038659208),(1692,65289410679057909309161607),(1693,68009493773203469805756551),(1694,1441214007326769193),(1695,4685981958111276548137),(1696,9445746396612466040913),(1697,9445872506202152755387),(1698,7969961814377993674887),(1699,175933739221052),(1700,101167351906367),(1701,1121512868871184516),(1702,1040449724912705686),(1703,64987179224159200287596694),(1704,68009493773195773224362134),(1705,1148541614467260566),(1706,14647174191377277050886),(1707,986374640124461203),(1708,3468379745755899019284),(1709,285874471558497082084549377007780925935262207957843972),(1710,9445854480807251861673),(1711,462801633332184017079218392570527962292244),(1712,14905446627756328017964),(1713,9445881514498435940514),(1714,8302034750497363517593),(1715,3468379745757778092054),(1716,175929444237357),(1717,4685981954812741410833),(1718,170977749499935),(1719,1040435979876753577),(1720,1585336894333091871),(1721,968375087236718727),(1722,13134536697925339783204),(1723,38386973855492675073204244),(1724,72846082459332233862955144),(1725,193528073035870),(1726,4686022490505305563183),(1727,1400689311288770615),(1728,14094316844858177626215),(1729,1585320401322975249),(1730,75264155630653002701127814),(1731,123314344747336099095494722),(1732,140204444623079),(1733,9445854489604955504793),(1734,1153060607592603709),(1735,594282856124500891624589729940),(1736,41210611658986026705938331489403060372),(1738,175930383761439),(1739,4685981953161326624815),(1740,945892588104301574292467490895),(1741,13134545706772720951337),(1742,9150008446759370924057),(1743,77380587593332632860598448),(1744,1040432130579177622),(1745,77682892722613245707739286),(1746,5192923328738667914020240177209492),(1747,38387896287281850478157897),(1748,9150021957558252806164),(1749,13134590742771008118852),(1750,906265805156997957200971751477),(1751,9408884439712303276198),(1752,1657386790648406055),(1753,77380661308244735383117984),(1754,126041880375618785197236244),(1755,7464206541841843005539712053641282),(1757,8523409192380991725769),(1758,1720444884026613847),(1759,252563344724350999821138575364),(1760,2576128491667288936085707345477676),(1761,38387564200851427920691238),(1762,1116979029519540358),(1763,1193490186344906756),(1765,178283314408939000453610389508),(1766,2576140873485644109582157144866869),(1767,262460819745340580137078677510),(1768,314470926191611300160465256496),(1769,13577312605487772540976),(1770,3579078225700204462100),(1771,14093884489946423287870),(1772,5030572427419925521217902966153362),(1773,77380587593335931865243849),(1776,14905446627756126642217),(1777,12101501009351378804804),(1778,999917878961954963),(1779,11363649242107862130708),(1781,37726427255218218923819748748294928732881879736326),(1782,3468379745756301697044),(1783,103915929854108),(1784,1044962121572753543),(1785,119687567288493311217205314),(1786,13503521126143398363185),(1787,2150158272886700121074969509773318),(1788,11437373172956055117849),(1789,13134536681430517702697),(1790,10920927384338698674184),(1791,968375087236694169),(1792,7969822190145161552008),(1793,11437445230550093045801),(1794,10330559516384411435016),(1795,12101528030949210136644),(1796,55616823422432118175875205),(1797,12617996332616565317651),(1798,4381493223491685054086858595696774),(1799,3579060210198559006740),(1801,1842030525804879918),(1802,70125667467947571359719569),(1803,2150190453584401461496005454520324),(1804,2576128492272046993798198600974340),(1805,70125630574459423940616337),(1806,107598198429891477224464425),(1807,10920711208807335788549),(1808,104465886920727),(1809,130881457447797740938911782),(1810,4665489063924219245439207366377620),(1811,1567305453124837404),(1812,1652879341253935148),(1813,18777597050402363529304283675741339692),(1814,1441181021038223381),(1815,33249260523574189116170278),(1816,106390158108042179981795401),(1817,15384967400829514850329),(1818,2292182188181463838263381710028846),(1819,11363649245956354228265),(1820,12544240880419607224340),(1821,2150098843603716468584700197396484),(1822,126034243319974085320417305),(1823,487301963791058876397327476192998517260292),(1824,262463237744567271133242507268),(1825,13134536697925339521029),(1826,152458630924802334858062705820768063848457),(1827,210015244632123),(1828,126044094007425630628061232),(1829,462799306878925532512718438117670727499780),(1830,68010268698602296885641361),(1831,2292174757820739162940200808988716),(1832,17613609726801645310645872814238875652),(1833,1657386792527724585),(1834,15089828501747556081668),(1835,119988322751631005075972102),(1836,1441214007326769197),(1838,1585320400853270605),(1839,262474118076930293647676858374),(1840,67798091991571342324599619614803509296),(1841,1819524075560099884),(1842,314468810091802611547632033836),(1843,945894393560868001294238400574),(1844,115465624213973144219205694),(1845,6247244621162532862840330308976646),(1846,1013431976378949785),(1847,58488607957887477777472231329696858156),(1848,1612356293946564646),(1849,115465624213973144219402278),(1850,544759509646401568347849367685),(1851,77380144857966262361653417),(1852,10921224654903010828329),(1853,119989097627488584571437060),(1855,435579043897361968613270922093486078681105),(1856,13577312588992682000429),(1857,15976758422209103831069),(1858,64987179156600257604927636),(1859,119989023840511190087385094),(1860,1148557008301703358),(1861,8296352310013454361379438493581316),(1862,262472305979671133941301526556),(1863,56494218272293882079899336603882012676),(1864,732949363068065805943653335046),(1866,103374078441400680801665031),(1867,13577884562641187070032),(1868,247610980067397176060280905734),(1869,3300664114626740771555920539435111211285495812),(1870,1441184869329002535),(1871,11363649242107258052628),(1873,1585320401457242183),(1874,1387164214124453908),(1875,76473450434699699231654041),(1876,72846304040972138493558980),(1877,77380587593330982452273328),(1878,2150158273491421285300415744196626),(1879,144296839210555928168030771995941166981159),(1880,262474118076966323544475885574),(1881,1044962120432017543),(1882,1387137825308483604),(1883,8276168942867201469388755357417534),(1884,519972560299795231398191772130998684598316),(1885,7383678602128599860976832399876116),(1886,14093884491595489198127),(1888,138553498263639),(1889,12101455965657785245703),(1890,9297848146915528572982),(1891,5172640916414822477991840629104788),(1892,13577375657532225880105),(1893,138553096519884),(1894,1135030815786934473),(1895,1477232909882040388),(1896,8892344063958235553945),(1899,59243416400319521383055493),(1901,1819512527668027438),(1902,77380587570808034231074973),(1903,1603338098971279396),(1904,68009493773195772754575508),(1905,1261055726500126740),(1907,2150158270771006118244577152696351),(1908,210466129132569437224426446854),(1909,1153061707239252167),(1910,9445881510102470025350),(1911,5172640919436952383953338451075222),(1912,5192928284428313670220789434302621),(1913,344402313252265481938918461655029602459784),(1914,5172640919436952465024179795992712),(1916,2854842513307583069908455193471538873542910088),(1917,462800636086631481998646253099472864296966),(1918,1387164214124494893),(1919,1040442028130230441),(1921,77380661380311127124451497),(1922,9298172442926567243921),(1924,15089819494548301324294),(1925,14093884496544566591535),(1927,15385048483766427336781),(1928,2576170584953502760916402861260828),(1929,34894767842420658075216700596825962143745850228764),(1931,76473450434700800018735264),(1935,74959156884855732812005398),(1936,2039838),(1938,75263934134592488791523476),(1939,52),(1941,136345952182359),(1942,1121496922798088324),(1943,136347965448279),(1944,262472305979671133940831764508),(1945,1824030971037630470),(1946,1085495069048692902),(1947,1117016417478754461),(1948,1117016417277452433),(1951,6308091860250353609142682482032660),(1952,136345280765975),(1953,9187564039927108141225),(1954,1148554809680715945),(1955,1135000025098764425),(1956,12618707953585297743957),(1957,2150175607069896720337864199553028),(1958,1182071540534528581732253659408761626233577478),(1959,3023169),(1964,3468379745757912539167),(1965,13208377720165357772847),(1966,24763678768),(1967,2064436),(1971,9335128966624020021405),(1972,1121528813467279513),(1973,15827761329388399509577),(1977,2150158273491163044391430960373764),(1979,9150598490336890831049),(1980,846844077627690166491336065044),(1981,75264155630653003640676486),(1982,886440028281417914967325859913),(1987,21103786620225480697436294949256937516),(1988,21103786620224271107511375665716838404),(1990,1585329197751697425),(1992,262463237929012188374643032068),(1993,77380144848956864352297136),(1994,9408956494009484296396),(1996,1540353673946095638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569962,get4 s2569962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec29a85f70fa1 0x14140d3814d1286 0x53644582f516c2 0x1eac4fa8f7d05dd) (w 0x35444668369090e 0x40417a80af08e6 0x17de476885f014e 0x18b40b884eb0305)) (q (w 0xbbc0f988ff092a 0x1c8449b87cd0396 0x121c3da87ab0dde 0x1a7645c8f2708e6) (w 0x3be407f89ff1dd9 0x25a40478ee11da2 0x1a741b28369119a 0x17dc0d58847012a))) (q (q (w 0x45c0a6886d0632 0xbd45b0887f0462 0xaf4239849108fe 0x217c0a9888b1e4e) (w 0x29c08088ed02aa 0xd0c01485cf015e 0xc5c5f24095814e 0x22e443f80a781b2)) (q (w 0x2592057c9191e4e 0x358c47f85ff0c5a 0x222c45c8ef50dd2 0x278c2698540829b) (w 0x3c3c0f88ef5029a 0x1ee43de89850fea 0xa42398491124a 0x3ac06d81531116)))) (q (q (q (w 0x172c79380e910da 0x3bb40a6c6e911fe 0x7c64a089110dd2 0x1f8c6ec8083099e) (w 0x11fc6c88ceb0252 0xa42a481530922 0x21b406980af05ea 0xeda2e7cf2701d2)) (q (w 0x11247a683bd007a 0x17de23983691516 0x1e4c2fb81f11199 0x24943dc87bd130a) (w 0x15240a988b90922 0x211c05782f50052 0x3c9c074886d034a 0x53e09685cf029e))) (q (q (w 0x28220f8c8891b0d 0xa42e5814d0782 0xa8c4e3414d82a6 0x23c0b2814d1222) (w 0x26143c985f7119a 0xa449287b90f7a 0x211c06985491172 0x21b42e7887f034a)) (q (w 0x53c5b08f2701d2 0x53617a888b015e 0x3bb46b18ef107a5 0x24442e586e91dea) (w 0x222c248812d1282 0x26f20a7c08f05ea 0xd940a78d911c12 0x26143a28487119a))))) (q (q (q (q (w 0x249441187b909ce 0x1524239849108fe 0xa7c64f42a385ea 0x3bd42f189110783) (w 0x23c0a78b611286 0x1d1424388cd06ca 0x1ef427389851026 0x11cc49288230f72)) (q (w 0x69442382f51116 0x2bc0a98f270546 0x21b2057c14d0052 0x3c9c23980af14de) (w 0x55442f8f270586 0x1c8c0d040af812a 0x2ffc0a6c1730ede 0x1b6c3a38711014a))) (q (q (w 0xc5c18a8b8d0dbe 0x21fc06c8337023a 0x21b445c81a5108e 0x3ac06d891915a6) (w 0x12045c68a62814b 0x222419887c306da 0x36c07586df0e62 0x3c3c41a414f9e4e)) (q (w 0xa8e2398ca7132a 0x12045bd8d130429 0x3ac06d820109d2 0x85679388890662) (w 0x1f42161c5091de5 0xdb422a8a6309a6 0x29a222ac8b906ca 0x120c689868b19ba)))) (q (q (q (w 0x23fc10a82c308aa 0x58426783af0546 0x53c54488470112 0x1b7c36d878b0e62) (w 0xacc19881211112 0x3ac0528d91139a 0x124423f80d301b6 0x22e4014820108e6)) (q (w 0x21b408085491116 0x296793891915a6 0x6cc1b482451199 0x22e47938201139a) (w 0x2da20a7c0a51232 0x23fc0ea85791392 0x13b445c8da105de 0xc5c18a8b9b1152))) (q (q (w 0x21fc06c8337023e 0x2464052814f1baa 0x2960808f2708e6 0x27320a7c3271ac1) (w 0x34c0808d911e82 0x6ce23f84910a92 0x278430d8e771199 0x274427384ff0fa2)) (q (w 0x222c77785f30552 0x2a244884215863e 0xa4c074886d042a 0x273436d8b610476) (w 0x21fc08f811d1152 0x21b40d981a5108e 0x11cc06d80e901d6 0x222c45c80291e4e)))))) (q (q (q (q (q (w 0x6ce052810102a6 0x30b43f384ff10d9 0x172c77a8a09086a 0x23fc09d88cd011e) (w 0x8562f982a9104a 0x3b46ec89c7099d 0x2444537886d1c12 0x27345b08d91042a)) (q (w 0x11cc248847f1152 0x54c44580291e4e 0x2940808f410a92 0x1eb45a942158366) (w 0x139c2ff81d5090a 0x172c77a89a70446 0x23fc09d88cd011e 0x2d842f982a91e06))) (q (q (w 0x222c23988a9139a 0x4040a980291e82 0x250a09dc1b3014a 0x121431e84e70bc6) (w 0x1f5c3ed89851026 0x211c14f844d0aaa 0x222c537886d034a 0x4ec10a83431222)) (q (w 0x3c9c23980a50366 0x2bc08081530052 0x25642f8155012a 0x2be2052c95910fd) (w 0x329a04ac029012a 0xc4c0cb40af866e 0x54e2968dec8277 0x556292852b1e61)))) (q (q (q (w 0x1c1c4c284871bda 0x21fc086814315ba 0x39445c847302fe 0x23fa0d9cf27012a) (w 0x12641c2862d1dfe 0x24dc06488cd06de 0x13cc2758e3d16e2 0x335c78f87070e0a)) (q (w 0x21b418c887f021a 0x4f445c84730366 0x36a4793809501ca 0x22a4793809501ca) (w 0x2dc477d82d08193 0x2be20d9c9cb130a 0x21fa064c0290192 0x25406481131992))) (q (q (w 0x19a401440959e4e 0xbdc5004029812a 0x8562208e8c8193 0x3302122c4cb0ae9) (w 0x1c140a142a38c02 0xb0e088839315ca 0x12545da8b7f0c59 0xd0e4fa8370864f)) (q (w 0x159222aca7d092d 0xda44eb44cf8242 0x275424245258386 0x1d644f68a6c8acb) (w 0x17de490820e8b9f 0x120434c85e30ed9 0x4045ad468b89ce 0x24dc4fa8957092e))))) (q (q (q (q (w 0x1ba62248b488d3b 0x1fb43f2873d0685 0xacc2bc81c30b06 0x1acc21886b48687) (w 0x13342e086848de7 0x1c9623989868e23 0x3aea3a2c8131ba5 0x277a3d6c9cb125a)) (q (w 0x149629287b78cc6 0x3cfc4e581c3135d 0x3940898df90ebe 0x1c3c10181448f7f) (w 0x136c22a87c1135e 0x11cc08982b3124a 0x2c5c49247c381ca 0x51423e87048f9b))) (q (q (w 0x26bc0de82030e92 0x136c19c833d05b6 0x44c15987bf1e7e 0x149223ec0e508e6) (w 0x1f0a26dc1c306d2 0xd646fb447d88fa 0x14b419f881c8f7f 0x24b42f183ea8f87)) (q (w 0x1f043dc86990dde 0x11cc411849709ce 0x121c6ad83ea8fa7 0x1bbc4c2892d1076) (w 0x1ee4530806100b6 0x11cc24b87cd0f82 0x1bbc16847e381ca 0x1f4c49283130f82)))) (q (q (q (w 0x36341f547d38386 0x173c16847e785a2 0x195e30b86568b9f 0x1f4461686170c9d) (w 0x1f0a349c4ff0d26 0x76c22a47c3823e 0xacc3e1481d8242 0x209630489b88f87)) (q (w 0x29ec3fa8e4306e1 0x15e43af8763125a 0x39ca490c2b30386 0x21fa494c9f512ae) (w 0x2e5c1f549418f86 0x272c4c2892d090a 0x17862f085a492b3 0xb424b6c4671d55))) (q (q (w 0x114c32b49878dd6 0x26562f98d628caf 0x3940a9c15310fd 0x16c42d988cc934f) (w 0x33cc7518d5e937b 0x27b43ee8a4b0bba 0x1d443ac893712ae 0x70c07282d11ab2)) (q (w 0x21fa4e3c51908e6 0xb443ac870d1dc6 0x19424e6c1c301ca 0x22a24eac5f3049e) (w 0x21fc4ea8d6312aa 0x1854246850f064a 0x21fa4eac88b179a 0x27fe18989e181b2))))))) (q (q (q (q (q (q (w 0x211c055808b1af1 0x1d5414182990cae 0x21b46f7833701d2 0x23b44d687a110fe) (w 0x217c44c8313137a 0x1d1c3078b4c8caf 0xdbc36f8c091cc6 0x4440838d5f090e)) (q (w 0x356418b831509a2 0x241c23980e5138e 0x532268c5191172 0x1c4c62f8a3504d6) (w 0x1b7c0018c090e8e 0xc5c18a8b8d023a 0x146419b80d9014e 0xe06d80eb15a6))) (q (q (w 0x2504454414d90fe 0x7ec4ca869884d7 0xe8c3e8827709c2 0x33942cf8ddb0b42) (w 0x2f3430a848d13aa 0x13920fdc88b0d76 0x185c67143a382f2 0x8e42a183a289cb)) (q (w 0x1a4c3e886990be6 0x1524569886d13a2 0x246444589bb0922 0x1a4e60684e50cd2) (w 0x26ec4d689a710bd 0xe1475447138cd2 0x121c2968365092a 0x25a449b89ed10fe)))) (q (q (q (w 0xb444e687510eb2 0x1c4c43680e90632 0x70c239869311da 0x19a446689191376) (w 0x24644dd826b137a 0x9bc32846938cd2 0x21b452b86191e6a 0x1a544e6865715a6)) (q (w 0x222c4de86930626 0x24644dd81c3119a 0x694694426f8cd2 0x317c14c88470116) (w 0x2952328c5ff0c92 0x13c156808b034a 0x1f4432885a10ca6 0x222c11c83a3185a))) (q (q (w 0x2eca329c87f09ca 0x281442383e9034a 0x194462f87d10532 0x222c2ff86470c92) (w 0x20ec56b82cc8ca3 0x12543e08a610dde 0x7e4328859f070a 0x404329834905e2)) (q (w 0x150c19b8003014e 0x11cc2488c0d10fe 0x13940e188b9120e 0x217c569886d0a32) (w 0x23d448c88ed09a2 0x1b24348868f04d6 0x23d40fd891904de 0x26f433489bb119a))))) (q (q (q (q (w 0x7e60728c54814f 0x249424280030185 0x1cf449b89ed1d2a 0x33cc3f687e50fd6) (w 0x7ee239851903f2 0x1fa474588011d75 0x1ed43d882b70dde 0xdb41b784850aca)) (q (w 0x11cc0e1857913be 0x2484701426b81ca 0x358a268c33104df 0x139652b831f0c3a) (w 0x13b4274862d1495 0x11cc3f281fb126e 0x48a0fdc0db01d6 0xadc49b8a7b1d2a))) (q (q (w 0x33f43a8875706de 0x11cc16887d313be 0x33cc0e180d90a32 0xc943aa4543938e) (w 0x194e1c985928ca3 0x217a32bc9e515ad 0x1a3e79588991b3a 0xc54143811710fd)) (q (w 0x1212348c907062e 0x1fa44f68ccd172e 0x1a4416887570eb2 0x1ee41b78e95124a) (w 0x11cc4ac89df0e6a 0x1a4e35d85790386 0x200439a892d1829 0x18ac08e88890d22)))) (q (q (q (w 0x21fc07581c31172 0x194c1434691862e 0x1f043de873d0fea 0xc545b98691124a) (w 0x70c45c8907062e 0x1a4c06d80eb0af2 0xf842698c2c8d23 0x31b41b2836d07a6)) (q (w 0x247c24a8d87070a 0x15e445c890708e6 0x2b430e82ac8e27 0x31c4227864f0cb2) (w 0x153c2f1823b086a 0x1f543458ccd182a 0x24dc4968f0f0fea 0x70c31587b90f7a))) (q (q (w 0x20043d486bb0af2 0xab63dd8c36815b 0x3441e781771859 0xab41c188bb02ba) (w 0x1c4c1c2808500f2 0x47444480ad092a 0x22e4239847f0202 0x21fc06981c3119a)) (q (w 0x1a4c074886d13a2 0x23d447f8f2b027a 0x77c32940d18d76 0x1ef405687f51112) (w 0x22e423980d1124a 0x3cac09e86930af2 0x2d7a056c8f511fe 0x305432a87ed0506)))))) (q (q (q (q (q (w 0xc944f1823b0be6 0x18ac3e885410c36 0x358a068c6bb1116 0x1aec34c8eef0c7e) (w 0x13fc61680d0855b 0x4744448801055a 0x222c45c84910202 0x3a443689d110fe)) (q (w 0x351c32a40d18d76 0x1f442a0861b064a 0x178c21a869909fe 0x1f543458ccd0a9e) (w 0x1ee449b8779125a 0x2b406889250f82 0x3a443689d10d22 0x1244347813d0d26))) (q (q (w 0x23fc44c81c3119a 0x3cac2a488f5014e 0x173a056c6690d76 0xc4c272886d01d2) (w 0x70c4458473015a 0x1aec334889911ea 0x3b8c4ac8706815b 0x60a068c47301ca)) (q (w 0x15b438f84dd09ce 0x143c29587591d2a 0x1cd43dc836f06da 0x25644ef869305a2) (w 0x26b443680e90632 0x11cc068885f12d2 0x15e40e188b9120e 0x21fc46684670d76)))) (q (q (q (w 0x18b208ec91911da 0x143c4928495022e 0x12144b484eb0ada 0x24dc38689ed1dc6) (w 0xdb434b87510eb2 0x3a44ef82d106de 0x47418984e510da 0x2b4476846710fe)) (q (w 0x241c23989190d76 0x70c466888b1172 0x29c47f85791132 0x2902056c66911ea) (w 0x375408884ed0f72 0x35640fc895913be 0x15e40e1847301ca 0x1fa45e18ccc823b))) (q (q (w 0xb342b2875709d2 0xc5c18a8287056e 0x70c4ef836d06de 0x27c466641f98af2) (w 0x1d5c2b287e909ce 0x7e42a182d10cbe 0x1ee43f88bd5123e 0x11cc4ac87d30e6a)) (q (w 0x146408e85790386 0x2f544bd8a4a823b 0x472061c0c30086 0x22e4483862b029a) (w 0x302449e411d85a6 0xc5415b86df16e6 0x1bbc1688eb5157e 0x1a642f18ccd0fda))))) (q (q (q (q (w 0x277c1b7826b09ce 0x70c3dc8e950af2 0x53623989590e6a 0x18b4275868709bd) (w 0xc643e98495022e 0x26b443f886d0a5a 0xdbc1b6814d10be 0x11cc4ac89df0f72)) (q (w 0x233445c89070c56 0x45e47685790386 0x3a442f89ad10d9 0x23b408b814d81ca) (w 0x38ba08bc8cd023a 0x27245b986df1812 0xc5c18a8111020e 0x14644e38d591baa))) (q (q (w 0x70c4ef836d06de 0x2f0a08ec57908e6 0x24b41f5848509d2 0x7e439a89cb130a) (w 0xdb4525891f0086 0x15e423981c313be 0xadc36941f9862e 0x1fd416687fb17aa)) (q (w 0x1ee43de86ef0f5a 0x9ae2bc81c30f82 0x33343438bc506ad 0x1fa43b88cfd0aca) (w 0x48c3ab89cb056e 0x7e402180d905a2 0xdbc1358a4b123e 0x11cc0e189df06da)))) (q (q (q (w 0x2f0a08ec11d0af2 0xfac18a89c91986 0x1bbc49682d11d6a 0x208c3e087b909d2) (w 0x277c1b6811d124a 0x14642bc81c308e6 0x30c2408c96823b 0x3ac0fd80031b36)) (q (w 0x23b428c811d01ca 0x241c31584730d92 0xe2bc81c31172 0xcdc42382990ea9) (w 0x217c753887f0356 0x27b424284e702a6 0x233423982d10eb2 0x27fc47683130386))) (q (q (w 0xb4c0568003022e 0x226447a80a711fe 0x27fc476814d0cd2 0xb4c0568003022e) (w 0x23fc47a88cd1132 0x2052001c0a70cd2 0xc45482b31242 0x19a444c88f511fe)) (q (w 0x2462001c671014e 0x19a444840a793c2 0xad471f40038006 0x75457940ad856e) (w 0x378c7618c268187 0xda42398a8113da 0x75459483b6822f 0x30242f48a67087e)))))))) (q (q (q (q (q (q (q (w 0x3a5444486df1002 0x1f4449b87930c2e 0x2a2c27f87ab0f62 0x18ac4e8868b0d32) (w 0x3a443680db01d6 0x23fc39d847309b6 0x3bf42c385e31c3a 0x198c16483150626)) (q (w 0x1d641b487eb14b2 0x70c48388b9022e 0x60449c8de2823b 0x14643508a930c1e) (w 0x3bf408e86bb1232 0x296470e86630cb6 0x45c41d87590fd6 0xda445c89070c56))) (q (q (w 0x11cc26d80db01d6 0x168c2968a32822f 0x186448c887f0f72 0x295c272879f03ee) (w 0x476364888b0626 0x185c78b842d0b3d 0x303411c81790fa2 0x274434c81910be6)) (q (w 0x1414364888b023a 0x12541c38610823b 0x398c344850f0d52 0x211c1478c091536) (w 0x3a440f6806914ce 0x222436f880b0e62 0x1e3c3dc88351d86 0x1e7c12d89190e6a)))) (q (q (q (w 0x18ac1898a5709ca 0x70c44588b9120e 0x1b2406d80eb06d2 0x45c47681a70a0a) (w 0x39442f80e910da 0x48e169847309b6 0x299c11c83051811 0x1b7c2d481d503ee)) (q (w 0x24dc24a8e95070a 0x1fb43f2850f0e7a 0x192c31f876d0ae6 0x48c34c85e30be6) (w 0x222c45c8907023a 0x3ac06983690386 0x69c28286c901b6 0x3a4436811711da))) (q (q (w 0x11cc26d80e510be 0x1e7c532411d8b16 0x48e15983690626 0x1db43f687671029) (w 0xacc09186990bc6 0x1b241b4811d1152 0x21b408b88ed0a0a 0x47623984db01d2)) (q (w 0x2a0424a8d41076d 0x38743f287eb126e 0x69c08e88ff0716 0x45c47686c90a0a) (w 0x394074885f10da 0x2be4239836909b6 0xc33488991122 0x11cc28c8c548007))))) (q (q (q (q (w 0x299c3a98592822f 0x358c3108a56823b 0x70c451888711f2 0xc7c16582d10566) (w 0x203c31a41238626 0x1cf449b8e94829b 0x1e7c34141539112 0x25642f1814c8303)) (q (w 0x41c0d9414d8d32 0xd5c52782c30ee2 0x33320fcc31908e6 0x9cc15741fb965e) (w 0x176a135c0bf016e 0x1dba143c5dd160a 0x28d419b8317195e 0x2a5a156c51901b2))) (q (q (w 0x1da415f42c380ca 0x11cc2428565130a 0x2f821c1c5230a52 0x107c746880f125a) (w 0xe0e29485230706 0x75c1f5c6df1db5 0x29a45c78e95069e 0x24ec49b8a7b0ee2)) (q (w 0xb343a887571396 0x11cc1598b810662 0xadc40d444f8386 0x13763998751059a) (w 0x75c4d8879114a5 0x1e6c49244df865a 0x1d444e589370ee2 0x1b7c76d82c91446)))) (q (q (q (w 0x70c14d8473103a 0x26c2295c4df0566 0x4840ed87990e6a 0x145c28889dd1112) (w 0x36c07584730a56 0x1ef22a0c29b19e6 0x2dec24b8607191a 0x11cc4448ee91b0e)) (q (w 0x13a428c80e519e6 0x1cd43dc8e948a87 0x1cf45178e948acb 0x3e1a2c3c83d106e) (w 0x161c35085cf8c12 0x161418b83150cb6 0x150c2b2892d0f3e 0x120427684e9055a))) (q (q (w 0xa1c295829b08e6 0x36c67985190386 0x1e7c5a8428781d6 0x1b7c1f08edb06da) (w 0x33cc06d80eb1112 0x76c3ca8d18855b 0xcc426f82ad0242 0x178c31c41218536)) (q (w 0x44402d87cc855b 0x176e0838d668a87 0xd3c75a83350f95 0xe4c62984948c23) (w 0x398c645462d83be 0x11cc77486df092e 0x39467980db01d6 0x2c4c103463f8a32)))))) (q (q (q (q (q (w 0x10c02080391496 0x18fe62f863e840f 0x75c3538a3f14d1 0x2e2a329cedb0c12) (w 0xfce693863507e6 0x1b7c76d86090c7d 0xc5c67980db01d6 0x3ac36f86530c7f)) (q (w 0xa6c28c8cf301b6 0x1a0e1988d3e8ca7 0xe2c48e848112b5 0x111c239868b9316) (w 0x132c0d385768d1f 0x1a4e3798c888d23 0xfca190c30f0641 0x1ec437788131d6a))) (q (q (w 0x33a41f9c29b0f6a 0x33b234bc5290a46 0xa1c39246a98566 0x37ac1598ee8850f) (w 0x24dc51a8483124a 0x1f541c68779130a 0x38c44c487e10fae 0x14640728cf308e6)) (q (w 0x17941498eb6871b 0x222436d8ee90bce 0x159424a89250eda 0x261449b89570fd2) (w 0x70c23987ab0f62 0x33cc075852b06d2 0x482369c0db01ca 0x378c40241218a46)))) (q (q (q (w 0x120427684e91d86 0x1c9602f8a988e27 0x145c2888df71d5a 0x1f7438984830a9a) (w 0x204440b8985146e 0x36c2238473101e 0x1e340de81528a23 0x181c5c583e10f2e)) (q (w 0x18f427684e90e26 0x11cc288838d1a4e 0xa1c2238cf30536 0x17744d98b8482a7) (w 0x54e14d851902a6 0xa1e2f28b2f17c1 0x83c24a83b51a4d 0x20e439e8a2f1026))) (q (q (w 0x3a346de883d106e 0x394a143c29b050e 0x17942208be1125e 0x10743038b2a871b) (w 0xa3476d441d8872 0x145e5418a788a23 0x1dd41aa833313b1 0x146c39d8a7b0fba)) (q (w 0x355414945dd862a 0xdbc03747138666 0x26141668487056e 0x2a241aa87711396) (w 0x1cc419787128e63 0x17744d8820f0076 0x70c50a83171c1e 0x2be4239851b0536))))) (q (q (q (q (w 0x22e4483858b10fe 0x226444880031222 0x180c71545dd8cd2 0x3abc50384dc8e63) (w 0xc543988e2f03be 0xa6c6ea8a15062e 0x15e44ef836d06de 0x21fc70781c308e6)) (q (w 0x244444888b9120e 0x10323a9c8ff1132 0xddc284845f013a 0x1d4c57c47698bea) (w 0x177633480030bba 0x34438389cb0245 0x3e52068c57d1dc6 0x69c2b882df1b66))) (q (q (w 0x344091c85f12d2 0x23b435e88cd0a0a 0xf42068c91910fe 0x1f4422d83d90b32) (w 0x1ad437986b30a6a 0x25a41b286510d7a 0x83c771848700b2 0x1d6453d870d13da)) (q (w 0x21b418c82d10eae 0xa6c23981c301a2 0x246443f88ed119a 0xc488889115f2) (w 0x34633488990bba 0x4346f6815515b9 0x5fc282812308e6 0x1af446688b9120e)))) (q (q (q (w 0x3884492412391da 0x1acc49b850f04f6 0xc943a886b50d26 0x15ec3aa82d11152) (w 0xa6c091886d0632 0x277c43f88ed0d7a 0x244447f84730af2 0x17740688af90386)) (q (w 0x246444880031132 0xec38940d18cd2 0xd544d8820f062e 0xa6c3bc873d06ae) (w 0x13dc44441238386 0x1f8465a8b7f16f6 0x21fc28d81230f82 0x162c45c890708e6))) (q (q (w 0x241c2a081559222 0x22440018af91222 0xd5a2eec6691132 0x1f7419346519326) (w 0x1ccc39d8327926e 0xa42349c51b08e6 0xc9c3bb4291858a 0x1a4c14883570ede)) (q (w 0x177447f887f0a36 0xa6c45c890708e6 0x3ac44880031222 0x19a444c80d101b6) (w 0x109c16f8f94864f 0x1af40d385050ae2 0x21b419388ed12d2 0x34407280e910be))))))) (q (q (q (q (q (q (w 0x34633488991232 0xc5c18a85cf0299 0x13b42748a150626 0xa6c239811709ce) (w 0x244445c890715f2 0x45e34d85490da2 0x182424a8e491d71 0x1f0440c883d0ee2)) (q (w 0x11cc0918355169a 0xc5c19b852d0536 0x3d45654123862a 0x22e44838122829b) (w 0x1d54091c87f0b16 0x70c227887f066e 0x244414d88b9120e 0xc44c889101a2))) (q (q (w 0x195c53942df8cd2 0x2be22eec34f064f 0xb4216fc66905be 0x41c3a886df1db6) (w 0x7640ef87e30d3a 0xdbc14d86011c5e 0x70c239857913be 0xc64195873e8caf)) (q (w 0x148c1c18dc1057e 0x217c18186570a52 0x22e422788a908e6 0x38bc0ec81df120e) (w 0x70c0fd85e50bce 0x224444c829b0c02 0xafe00186691222 0x2eac6de8e471d5d)))) (q (q (q (w 0x4f426e89f512ae 0x179c2f2836f057e 0x38bc0fd89df03be 0x241c23981c30af2) (w 0x226408b829b1172 0xb7c47f86011122 0x34400186691222 0xe0e2398696857f)) (q (w 0x1eac74780611c3d 0x176c2a1869d0e66 0x11f40fc88a90706 0x241c239885f0606) (w 0x226408b829b1172 0xb7c47f86011122 0x34400186691222 0xe441f941f9857e))) (q (q (w 0x24dc4ab84951b7a 0x36f21c8c6010f56 0x1fec27a85eb1006 0xcd473186dd0f12) (w 0x1b740ec820c87e7 0x17ac1e887fb00b2 0x204c24a8635070a 0x20e421a873d145e)) (q (w 0x329c583883d106e 0x12141b283f507e6 0xc541c18391090e 0xa6c2398319062e) (w 0x3c4c24a43f38c02 0x1842227c93712ae 0xfd4227876f0ea2 0x18b41c88487090a))))) (q (q (q (q (w 0x180414d84730706 0x1d540e0877e8707 0x27a4735444f956e 0xfd4275844f066a) (w 0x18b41c88487090a 0xa6c45c890708e6 0x259c1f983831e5e 0xb7c47f82bf03f2)) (q (w 0x224445c8907022e 0x244406888cd1132 0x1f0208bc0030cd2 0x18fc1038497174e) (w 0xa6c483847305a6 0x194a0fcc2c50a32 0x7e44548331103a 0x146448384730582))) (q (q (w 0x344448811713c2 0x19a444c80031222 0x14ac294812083f3 0x3ac45c89070246) (w 0x24444488af901b6 0x226408b80d10006 0x2b5c16441218cd2 0x1dbc3b889571396)) (q (w 0x3cbc43f8337069e 0x12547c486a68247 0x1dbc49b895709ee 0x21fc2968337069e) (w 0x22e4239858b0242 0x244406888910536 0x45c06d80eb0006 0x349a090c6691132)))) (q (q (q (w 0x24a440c850f19ce 0xa445b987330e7a 0x180414d8317062a 0x1b7c7318b4e840f) (w 0x6f4797829b0c5a 0x48447f82070246 0x23b44b48505034e 0x36c42f886d03f2)) (q (w 0x45c07280e901d6 0x22e4483847301a2 0xc488829b1132 0x2be2068c6691122) (w 0x34444c889109b6 0xb2a08bc66908e6 0xacc1988121932e 0x7e60d38da48247))) (q (q (w 0x55447686bd0a0a 0x39442f80d30afa 0x55616980e910da 0x3b1a103c31315f2) (w 0x14ac476850f034e 0x222c45c89070a82 0x217c06d80eb01a6 0x2464074886d01ca)) (q (w 0xafe488889115f2 0x22a444c81170006 0x246444882070cd2 0xc33481171132) (w 0x24b470e8af8840f 0x81c47f82910e6a 0x34414d88b9120e 0x3ac00189111122)))))) (q (q (q (q (q (w 0x19a444c811701b6 0x1b1c2c386de840f 0x3a3430486871db6 0x1b4c545838d050e) (w 0x11cc47a887f0a5a 0x36c07588b9120e 0x54c14d841d058a 0x19c407488911222)) (q (w 0x45c00180d1040e 0xbc20a9c6691132 0x7dc6d786b718fe 0xc7c52b89e30c42) (w 0x222c2ea88f502aa 0x19c4074886d1122 0xafc4544155875e 0x34408b891902aa))) (q (q (w 0x55633480031132 0x23b427386bd03f1 0x23d41b48aad1792 0x7e647f885f1222) (w 0x7e2103cf2b0d1d 0x24ac4a141f98ce2 0x1f443de86ed1026 0x17fc2878535123a)) (q (w 0x278c6b186b50de6 0x14140d381f9063e 0x11cc10388ed0d7a 0x34c488829b1116) (w 0x3a443680e510be 0x23d20fcc2d311fe 0xacc05242078bea 0x23fc1c581f91152)))) (q (q (q (w 0x2244001891902aa 0x19a444c811701a2 0xb240de8746814b 0x1a9c56b86df0c12) (w 0x255c4e584f70676 0xd3c3b78771126e 0x21fc14d852d066e 0x224448880eb01b6)) (q (w 0x54c23989071172 0x226408b80a50006 0x12d46dd40038cd2 0x34629e84aa814b) (w 0x367a08bc6bd1805 0x12cc07841538d92 0x5560d5874081e3 0x25b20fcc6cb199d))) (q (q (w 0xd7450142878d92 0x90e1218be2857f 0x1ba160c3590eb5 0xd6c6df406f99e6) (w 0xd761ad8e9885bf 0x13921c1c0e51dd1 0xd643bf438d8d76 0xd6e1ad83968723)) (q (w 0x38d21cbc5bb0b85 0x42c66443f38bae 0x113e2ec8730883b 0x3752143c28719e1) (w 0x70c1b8447988f2 0x11f61ac8e6086e3 0xa4220fcb85083d 0xf41ae401d803a))))) (q (q (q (q (w 0xd765c2847c8523 0x1a1223ec4d51d19 0x19c0a444db899a 0x139617e8d8a89bb) (w 0x13ae4fa8a7b06e1 0x13de22d84510011 0x148e3da8e230f55 0x1c12294cc310b25)) (q (w 0x38a41cc452b9426 0x5a420583d08733 0xc9e19383508817 0x137c4d887011db5) (w 0xf4e02c83d28a83 0x270228bc517041d 0x161e22685439322 0x219a2c9c07d02c1))) (q (q (w 0x1a942c245c381d2 0x1cd4399892d12ae 0xe33a80028b0b 0x1ef43b387f517a1) (w 0x268c49245db8f82 0x184673889468beb 0xcc43068c3518dd 0x18b62c388468c43)) (q (w 0x18fe14b828d0e91 0x19a448380950005 0x25607281428007 0x21921f5c0eb07d5) (w 0x69c07f465383e6 0x19d60808d188caf 0xc9a347c31913c1 0x19b446046939746)))) (q (q (q (w 0x1a760e18aea8d2f 0x70c4e5892d0fcd 0x1ade4a681428d4b 0xadc0838bf70599) (w 0x398c6cb87468da7 0x11ec08386b68ddb 0xc5418b86ec8d6f 0xb440e587a48ddb)) (q (w 0x144437646f39d4a 0x1c064e58db48ddb 0x83c01dc03b03d9 0x1cb401d47139362) (w 0xc5418b82650dfa 0x1d0614289b88e63 0x15523a9c003136d 0x248c0a1475b953e))) (q (q (w 0x146c08685550eff 0x1e3618a8c088a37 0x14441aa47918dbe 0x1e56731851186a2) (w 0xb7a3ccc1d505dd 0x263216fc4990832 0x10662dc8f7b00aa 0x1bca138c2710471)) (q (w 0xcdc19347a9851a 0x1eee14b8e628f5b 0x1bca3d4c7a9069d 0x1eec1ab46f39db6) (w 0x89c76d47bb86a2 0x22ea3cac7950f76 0x8f416847bb81e6 0xa5c091423d862e))))))))) (q (q (q (q (q (q (q (q (w 0x6a454d4123862e 0x1f36716820e8f97 0x30221a7c2c5069d 0x1f4e1ab83510656) (w 0x31a23f1ca05001d 0xe344e847e78566 0x1de439e87cc9007 0x4e609c81d28f9b)) (q (w 0x382a0e9c1bd0e85 0x1994164447b88f6 0xcf40eb8a52900b 0x205618c8c849017) (w 0x34c1078a2105a1 0x206e0b3816300b2 0x38da411c9971c6d 0x27d44d548658566))) (q (q (w 0x272c49b8f7890cf 0x221e0a187070e0a 0x226642380671199 0x379a491c7511bcd) (w 0x1fb439e86ef17e6 0xacc0e18343199a 0x261c0a4434383ba 0x24be57d83ba9257)) (q (w 0x2b5416d86610a51 0x24e666f85a48a53 0x2f3249eccf705a1 0x2ce45b149418a6a) (w 0xe2c49b89f50936 0x221e0868886929b 0xb224acc29916a1 0x13c42ab495b9db6)))) (q (q (q (w 0xa141aa44f1887e 0x254440f8a0a92cf 0x259a40fc33f023e 0x36f43a54951866a) (w 0x369c32e82a292cf 0x25a64e286b28547 0x15524b6c06115e1 0x25ee4ab89371b32)) (q (w 0x125424b804306b5 0xd061a086a686b7 0x125636f8c6f0de5 0x3a5a24bc1191cf5) (w 0x24e24c3c5d70bb2 0x1b7a249c3850926 0x47c4a749398cce 0x1174004411f8a5a))) (q (q (w 0x6a4726498988a6 0x240c1a188f89323 0xa8436e874c8687 0x1a42fb85548e9b) (w 0x17fc3bc89688bef 0x11242fb49698fc2 0x2e8c48c45f78532 0xd5c4b88e36932b)) (q (w 0x17fc3ad49718632 0xedc59a8dd2932f 0x1cd43c7880f14ce 0x14b440f49a3888e) (w 0x269e0988d4c903f 0x26ae29c84b50945 0x261e4828447130d 0x1ad24d6c4bf0951))))) (q (q (q (q (w 0x12dc29c868505c6 0x26f6334890a9367 0xda467f866513bd 0x26f448349c58386) (w 0x3e604280f8937b 0x10bc63e895d0c49 0x1ac42518d07068a 0x14e436086850d6a)) (q (w 0x4c46a94625896e 0xc9428786a6938f 0x128a4e6c2e9094e 0x2c7a4eac4b50736) (w 0x1a9a4ecc36b00c6 0x28b424249dd866e 0x27962db859e93bf 0x39424f4c51f0aa5))) (q (q (w 0x1b2c48949ff83ae 0xa6c4b84a0391de 0x25e1fd809692e3 0xb22503c66911bd) (w 0xea2504c2091c2e 0xbbc30b849f163a 0x275a30bc5a10b4a 0x3162505c1c106d6)) (q (w 0x6240bd4a118d7a 0xd2188c0cf0622 0x8cc12c8255030e 0x17e41df83c506c6) (w 0x1a6433884a31a0e 0x129c01ac0cf0622 0xd411b817a830f 0xf9468e84a7019e)))) (q (q (q (w 0x15c40d3856d08ce 0x341c1d5403589f2 0x30340dc8238846f 0x341c09b83ab0b42) (w 0x192c32084a70946 0x5e40c486990be6 0x15b42b883e71a3a 0x6b20bcc4f9140a)) (q (w 0x8cc33885f908da 0x33c188817b0d32 0x15b42b883e5094e 0x11c2067cd1d09f2) (w 0xf9c06781a902f2 0x13e42b6857107ca 0x5e633488e2819f 0x3472067c003019e))) (q (q (w 0x19a444588e3030e 0x15c41f280cf08ce 0x33e00184f90ada 0xc334803511c5) (w 0x32dc68c4035819e 0x24640bdc8a90566 0x54459e89bb10da 0x2f3425381010262)) (q (w 0xd423881791a5e 0xc06781a70356 0x15b42b883e507ce 0x6ca001c9b709f2) (w 0x238a01ac665056e 0xda45ee40cf8ea6 0x61e29b89d482f3 0x1a6424385e30dc9)))))) (q (q (q (q (q (w 0x321a0c4c985125a 0x33d20d9c4b50a6e 0x14cc00141b98a6e 0xc460358c0684b3) (w 0x38c0a4801b0915 0x1f5c4c287e10e1e 0x187c1d2859e877f 0x4d40998360878b)) (q (w 0x11b629c8e8886c3 0xafa2f9c5ab0b3d 0x122c24280390036 0x1e9a2fcc1430292) (w 0xfca145c28b051a 0x1a2435386090c0e 0x1b1c29683370d0e 0x1d2440085ea8c83))) (q (q (w 0x1b1e18c80d88c97 0x1b964d6802b05dd 0x14a400c4cb1679 0x9dc0fe8c950cae) (w 0x132c7b482ed05de 0x16e469b405385f2 0x2f6448d48e385ee 0x27143308e389377)) (q (w 0x284e2e384da93ab 0x284a510c669111d 0x28844454a338d7e 0x290629c877c9443) (w 0x31c4525c389076d 0x36c075812494ab 0x3a1417f41258566 0x36c7434a6382c6)))) (q (q (q (w 0x29be23b848494cb 0xeaa53ec50f18d5 0x34c0b44a93884a 0x2a6e7ae8dd29533) (w 0x317a54fc0e513a9 0xdcc2c74aad8c02 0x1b6433343738b22 0x1b660e589cb125a)) (q (w 0x1d5a569c29b152d 0x13ae159875109d6 0x128a2c0c9f10b01 0x19a445d49f1896e) (w 0x38c36f4ad58022 0x9ec31340d781ae 0x395a572c5a50b3e 0xadc15a828900b6))) (q (q (w 0x70c6f38a670416 0x1dee3bd837295d7 0x341a57dc06b1c09 0x1af40014b058a6e) (w 0x33b407489fa9627 0x319258bc9851396 0x2b52134c57904d2 0x1cdc0078b258012)) (q (w 0x394443473788b6 0x16dc1ce8c50910f 0x3540e186d29653 0x24b44c184828da7) (w 0x1ce41074983930a 0x2cae14d8dd28e73 0x10ae05f842b0169 0x14a2597c29b0411))))) (q (q (q (q (w 0x51a59ac1dd0716 0x14ae02e81e70a56 0x128a59cc57919fd 0x3092218c59f0862) (w 0x1040a3459f80d6 0x13f40044b3d80ba 0xe945854b4f8a0e 0x2d4629984a69617)) (q (w 0x65a5acc545094d 0x2ce20c7c18f0646 0x19842c043238386 0x24b471984870626) (w 0x10e410a4581930a 0x8846878afc842b 0x1f8474187d68873 0x2d7e3348af89673))) (q (q (w 0x2d8e15980dd14e5 0xcc45b4c2b314e5 0x1e8c07485dc96d7 0x2c542514b8190de) (w 0x14e425b86c10c4a 0x2d5a58ac6810c4b 0x129a4d9cb151366 0xd5258ac6b505c6)) (q (w 0xe6c0044b858526 0x10a45944b8f980a 0x27964f28ae507c6 0x126a188c3110aa9) (w 0x44c49b8bd71682 0x54421284a48937 0x2ca629b84270ada 0x2861f285030141)))) (q (q (q (w 0x2df25a0c2810155 0x1de46814b97998e 0x2ece0768f24974f 0xd425e2cbbd0aa5) (w 0x35ea4c9c50f1326 0x1dec3a14bc9977a 0x7745d78b968ef7 0x2df65be87f90ece)) (q (w 0x300431a81d907e5 0x27d44ab881316a6 0x1dbc3ba85270a5e 0xa6c19b8355169a) (w 0x398c21d8966972f 0x17942f3863b1072 0x2d4c593880d0fea 0x180428c89291b86))) (q (q (w 0x148468549298af2 0x1d9c3f98a5092cf 0x24b41238e3894a3 0x2a4c2ba4b27930a) (w 0x12dc29b8b0513e2 0x7140718a9693e3 0x16dc0c38ae4838b 0x18c1de4a93873e)) (q (w 0x20f45288836960b 0x16dc3424a518d46 0x1dfc2ab4baf898e 0x8de11b8c76979b) (w 0x2d020f4cb3d03d1 0x17436d44338866 0x12f43d94b3d80c6 0x2f4621289349683))))))) (q (q (q (q (q (q (w 0x399a126c24d0ca5 0x194e30089f512ae 0x27725eacdc700d9 0x2e3c25249dd8a42) (w 0x128c1c2858e97af 0x9ec2d2458f8cc2 0x188c313839f0b5a 0x188e03c83d084f7)) (q (w 0x2f2a508c5391421 0x2b6a30dc61b0a7e 0xf41ca4adb86ce 0x15325ecc3b7077a) (w 0xbba5f0c51d086e 0x1342544be38266 0xe142878a3c97cb 0x26e25f4c4a9094e))) (q (q (w 0x30ec1dc4417882e 0x2fde0d4856e97e7 0x2aa600c43718e9 0xcc4681427d84fa) (w 0x3a45168a6c9807 0x1f5c4c287e10dde 0x29b613f8626945b 0x69c00380f50141)) (q (w 0x2bc38c8baa8143 0x224c17e88608e33 0x25ee28c897a9757 0x93e187824f04e1) (w 0x33e425483c91921 0x1403b882084e3 0x133425f866f1b0a 0x4247c8430f8b72)))) (q (q (q (w 0x42436d43c98206 0xfd416048218206 0x33fa160c487090a 0x121c33283f58cc2) (w 0x301e53685a0980b 0x7dc605827f05e1 0x302e1d38eb283ef 0x2d324f3c9e70d45)) (q (w 0x23ba606c3370a5a 0x244c44988cf1656 0x3e626180f8982b 0x35cc50083ab0951) (w 0xd4e12483528987 0x309625c85330ae9 0x25a067c669019d 0x14d458940978496))) (q (q (w 0x5360d2814c9627 0x26b23e5c5050f95 0x12ec4ce49ad8262 0x175e2eb864a984f) (w 0x2ca2218c3a50861 0xacc1b8464b8972 0x260e1b4898286e3 0xa2a161c2990585)) (q (w 0x33e4712422d845a 0x282e0758a0a8517 0x14aa531c4bd14c5 0x1840e2452b821e) (w 0x8b61168294838b 0x1602092ccf30249 0x3cc4d4429581ca 0x2dc13980aa8b03))))) (q (q (q (q (w 0x39444d4273817e 0x95c0c749a990c2 0x3cfc16d418f86be 0x1f0c44042578566) (w 0x1b0c4a0435f9136 0x207e40f88808f87 0x128a1e9c36507a5 0x1b2c56c49418a72)) (q (w 0x51c0878f0895b3 0x10fc72e4b298292 0x2f4e5e982089863 0xc1e184830705b1) (w 0x3442184c5ad131d 0x2004029498f89f6 0x1af42b8405385f2 0x14dc2b74c358a72))) (q (q (w 0xa543834c3788b2 0x4ee273813a9877 0x280c48d83190a61 0x2202298c5490d82) (w 0x314e159810118ce 0x2204336841d11bd 0x319e33688de98cb 0xb740b6824113fd)) (q (w 0x1c7c0c182c70eaa 0x1d643d183051276 0x33b40e183470ea2 0xb4c45e890b1756) (w 0x21bc07488810566 0xf0c63e42dd864a 0x23dc00982dd0d0a 0x1ad433583e904fe)))) (q (q (q (w 0x341c080812b0d62 0x3b2c4c784a7161a 0x91427383ff17a2 0x14e4360888f0ae2) (w 0x218433688df096e 0x224c7b4891284ff 0x1dc41a68299053e 0x1e8c1978ced1396)) (q (w 0x6ac43788811092 0x19b446f827f034e 0x22aa13fc2b310c2 0x189434242dd98ca) (w 0x257c13f88ab05f2 0x9fe36084b710c2 0x22ac182cc6512bd 0x1b0425b89b304fe))) (q (q (w 0x3a43d18a7284ff 0xcc44af82b3068f 0x22ac437827f1236 0xfa61cf89008787) (w 0x18960338b19168d 0x21bc58b870719ad 0x39431288490352 0x15dc2998f049367)) (q (w 0x139c4728571084e 0x24c471c848b08e6 0x26cc07286251092 0x11cc4bc87ce884f) (w 0x244c33f84269263 0x17344678b6f0b92 0x23dc33688df0cf2 0x30fa213c95f0cd6)))))) (q (q (q (q (q (w 0x19fc67c88810986 0x109c08086810b9a 0x25e601488e4884f 0x19b446f890b084e) (w 0x237c4858978884f 0x195c0b24b178cda 0x33e413883ab02ce 0x19b44b18b170952)) (q (w 0x1a042dc85cd0cfe 0x21ba32bc42710c2 0xd1e15981a7068e 0x2c6619f87a3064d) (w 0xeac06984a30a1e 0xd1c4f881691452 0x3d1c4558ad5067e 0x4c4097891b1102))) (q (q (w 0x237c4af827f0256 0x1a0433c867f0cda 0x109c43085b90b9a 0x237c48589790cae) (w 0x2cdc7ac44278cda 0x4ac45588e51102 0x28a432bcf471e5a 0x13940d386c102d2)) (q (w 0x26a44378bab0996 0x258c06980e901ca 0x109c33688df12be 0x20c32b46799126) (w 0xbf427281690d82 0x19b446f895f0996 0x34644554657884e 0x4438281331276)))) (q (q (q (w 0x16403a807f028a 0x10e40dd8cfe8cff 0x15e42c582d30566 0xc4c56587a28d03) (w 0xcdc66a8c1b09ce 0x35cc099888115aa 0x212433f86811156 0x15243428a030c4a)) (q (w 0x246c25b88f7084e 0x2dbc49888e504fe 0x19b446f88cf0cd6 0x18964af865710c2) (w 0x189416ec2f705b9 0x189632b886112be 0x12dc32bc93111c9 0x237c3358b6f119e))) (q (q (w 0x195c46f467f8cda 0x14c44554657919e 0x6ac098886f1092 0x280c4d98861034e) (w 0x19b446f895f0a92 0x22ac198893e9263 0x1394342886105ee 0x195c13f891b1262)) (q (w 0x233c5b786250cfe 0x19b446f866b12be 0xb745d54625884e 0x17943a542dd9126) (w 0x1dbc3f2879517ba 0x1c64329852f0a4e 0x157c6234931866e 0x2b5449883850946))))) (q (q (q (q (w 0x22ac6b981331102 0x257c45e890b18ca 0x9fc48d866b11ee 0x131c21386851406) (w 0x1a0445549318a92 0x24c44308131011e 0x23dc263842712be 0x15ac1ec46818cd6)) (q (w 0x1d76263808f0eba 0x194c14f876f1469 0xf5423483851092 0x2b5419b808707b2) (w 0x22ac6b981331102 0xd943ae886118ca 0xb743428a030d02 0x257c2a4827f1236))) (q (q (w 0x224c2638679084e 0xa648580288d03 0x2c5a3aec66d11be 0x19e444986250d02) (w 0x28c40988afc8c4b 0x1540088031005e 0xc60a580cb17fa 0x4bc56a802f0871)) (q (w 0xc45b786570262 0x21845d584cb0296 0x109c33688df0cd6 0x32c2c586791126) (w 0x318451a40318c4a 0xa0c300888116a6 0x8841128a0303aa 0xbdc09b40558d0a)))) (q (q (q (w 0x195c13f891b00aa 0x23dc2a48b6f0cfe 0x109c33688df0cd6 0x15448d4137827a) (w 0x131c58b827f05ba 0x14012802f026e 0x32c018813d01fa 0x19b44b185490c4a)) (q (w 0x109c33588f712be 0x301a012c6791126 0x7cc6b786c10d96 0xc62638d5d05ee) (w 0x2c5c0c38c651156 0x220202ac42712be 0x4de46f80cb883a 0x7cc6b78f43180d))) (q (q (w 0x2c2c18288ab05ee 0x52e21384b704fe 0x24dc24d849319a5 0xacc3da87ab0ece) (w 0x106423988ab1c72 0x154467814b11ca 0x237c33588f712be 0x38e202ac4270cda)) (q (w 0x3804008414b88e6 0x52c467808f00f6 0x261416587a31452 0xcc43af83471396) (w 0x257c4b182b318a6 0x19b446f866b11ee 0x1394360891b0996 0xe74018407b884e)))))))) (q (q (q (q (q (q (w 0x1ec455898d0832 0xb2a018c42711ca 0x1d7c51489cb0f46 0xcdc1598c53068e) (w 0x4ac44088ab0022 0x246c0188131025e 0x2eac26584e50d82 0x94480805510c2)) (q (w 0x19b446f895f0cf2 0x21ba012c893084e 0x2b543b78bb31a6a 0x158c4558b3b129e) (w 0x21845d584e51b42 0x129c287842712be 0x224c25b83371882 0x94440827f1236))) (q (q (w 0x22ac17b84c28063 0x224c4ce803118ca 0x12dc0128cf912be 0xc946e18a028063) (w 0xbbc176868503aa 0x1c64501405585ee 0xb2e632886080f7 0x154455807b09ca)) (q (w 0x143c44080311202 0x12a4253891b070a 0x257c2a484b704fe 0x224c213866b11ee) (w 0x1d744494025804a 0x22aa012c02511ca 0x224c5d582f71572 0x2ecc58c4031804a)))) (q (q (q (w 0x58c59d80d315aa 0x2804455810b10c2 0x220403d89011a1a 0x246c1c2850f0ac6) (w 0x9fc25484a70d0a 0x25e40808549096e 0x237c21380250062 0x19ac336895f11ee)) (q (w 0x1dba012c8931216 0x255463340318ca6 0x143c440832f12be 0x19b43ce88de80ab) (w 0x176c48e407b9102 0xb7623981dd0716 0x2dbc54580df08f9 0xebc45e890b11ee))) (q (q (w 0xe141dc40df88e6 0xe1c0e680de873b 0x1ac68a8bb1124a 0xda42be84730226) (w 0x1d8c3c9875f130a 0x1e8a06fc76514c2 0x257c2b8879f034e 0x139c06f88610996)) (q (w 0x15243af89851516 0x1ec48d86c100aa 0x1561b4802508e6 0x1544af882b1101) (w 0x140c437405595be 0x272c7668ced0aee 0x20ac02a875f119e 0xbe40a888ab0566))))) (q (q (q (q (w 0x9fc47284cb12be 0x37e29d85351d96 0x2ebc04283ad0815 0x4b4796814b119e) (w 0x20cc3ac88ab13da 0x239401287a31d3e 0x37c33588f704fe 0x15dc281886f01d2)) (q (w 0x257c29d85351d96 0xbaa0e6c8df0996 0x22ac1928a7b16ea 0x3a7c2bd87550eae) (w 0x212407482990f46 0xe1e0d381ab10de 0x21245a48a83100d 0x118c4678b6f16ca))) (q (q (w 0x73421a8ecd08c2 0x19ac2fd88f7070e 0x14ec29a8ecb01be 0x9fc472895f004a) (w 0x3a429240df91be 0x263c4678b6f10de 0xffc62b8ecb0b6e 0x9142b884290c8a)) (q (w 0x9fc472847312be 0x23dc01285fb0d0a 0x132c35a86b10cd6 0x7341c38880839b) (w 0x9433585fb11ee 0x73613f88e512be 0x1e8c19280e90ea9 0x2d940e186b510de)))) (q (q (q (w 0x3b3423488f7131e 0x15446781f90cd6 0xbe40a888ab048a 0x132c4af8025039a) (w 0x220202ac27f11ca 0x319c23f805501be 0x17ec1c388f680ab 0x20cc45582f90cd6)) (q (w 0x21bc44080e90632 0x9fc4728025034e 0x37e4af866d11be 0x22ac14d80531225) (w 0x943d188331036 0x132c0b180d3057a 0x257c336827f11ca 0x15406f80250bf6))) (q (q (w 0x52c50f8dfc80a7 0x151c23188cf16ca 0x14c2818691079a 0x16429d85351d96) (w 0x59c0e688f701a6 0x804335868502c6 0x2394265895f004a 0x19b446f805504fe)) (q (w 0x3624489405381be 0x36c07589010a82 0x23dc6f389211c6e 0x1d8c4e58a7b0cd6) (w 0x22ac159882b0ebe 0x22f4485805305f2 0x9fc472895f004a 0x14e440866d11be)))))) (q (q (q (w 0x15617c807b1155 0x102c250842d1211 0x22c122857702ce 0x1c4426581ab08d2) (w 0x1ecc45540df975e 0x2df4472850f039b 0x132c19b8c0d169a 0x180438888f71102)) (q (w 0x2404029891b1226 0x257406f8b65175e 0x2dbc29240df804a 0x11cc33585fb11ee) (w 0x19b446f802511ca 0x323a1d6c0df119e 0x33fc27387590cc2 0x118c15985771bce))) (q (w 0x3b2c45588f716de 0x2d442cd866b0bf6 0x3bc44d83ad0372 0x2440d5816301a6) (w 0x9410080070016 0x132c342866d11be 0x781be 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9445872500154973249752),(3,5192920855578561594779335054745737),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,138548264091780),(14,49183586034495471994059271813457944594),(17,544758906216522944908151144581),(18,138555177050152),(19,8560118009301034123397),(20,138549807210581),(21,1121523314164293729),(24,11843381714603527946302),(26,69288037731720674820661510648021286918),(29,10847144912193109417993),(31,10551960982613777399815),(39,13825794191),(41,9445881522199446954137),(42,9298280511171923533911),(43,1035941177416278183),(55,21761550277852453192908804),(61,1135044003818561591),(64,8560262140434175893637),(74,1261054628464893974),(75,1207024624592855044),(80,1013422626637553797),(82,1040455223679312073),(83,1144050651304001589),(86,487301963791058876397327453678848872620036),(87,14093884491596093440031),(97,10921224648302719737864),(99,12544200348019135275027),(100,1121523313090568342),(101,1134953839032967193),(103,2072790),(104,1148538315932745878),(107,14942245541958624911366),(108,572010483016966175),(111,77380550735869432558977177),(115,1071983720276877513),(120,7933059319581075726472),(124,7859218300090709098629),(125,8117540287063193264261),(127,954862087519248519),(139,1148557009375469775),(142,255046177085610725577148669990),(143,1860056470931300383),(144,2287666510258040602644),(145,4685981931720245878804),(146,51509329334359951176778211917119528966),(155,1135023658021330969),(156,68916667735239912647229591),(157,5903665250101810143293),(165,12544240881519320178708),(166,8117414155484079988869),(167,1819512527802261548),(169,9335137996365679403184),(170,8302034753246343667857),(186,13577312605487772336145),(188,13134568225872584286281),(189,74960116002953724585811990),(192,3726548580652896616489),(195,123709488226505),(196,8458398706495536186236740628414484),(199,623994324093756118122775158932),(216,10773348923201055662084),(217,9445746393866841956512),(218,224307217989731),(219,108312969494662),(220,77379554463065167384281233),(223,17614319690372888063741565640026431525),(226,3726625135248686653445),(230,9298158931028575723574),(233,119687567112829833253822501),(244,727993370600644480115839131673),(245,11953940561512800755716),(246,10847144912193109417990),(248,2150175606465360032561456377667590),(251,1044962119425319062),(252,9187564039927510933664),(253,34156213174254881670037540),(254,1035923583082487942),(255,1035927981732978822),(259,1139547061073059940),(266,2292174757518618429041629762961436),(278,18611342099260499994968271632409772081),(279,1806001728584532012),(283,631418941461512557183219908808),(284,102266259734690),(286,1441321209106374676),(289,4132561606655657517102),(290,77380439947316950446899353),(291,110025384171170425272369220),(294,631419242290852760208438239394),(295,105016045478050),(296,1139547060267884750),(299,144296340689205325230561376870629021761556),(300,9445872500154771898583),(308,1612464595372122159),(309,594274089346039146732810502280),(310,130870278536229392593764366),(311,31133566480219647456485417),(312,8597218685024631701641),(313,62871743399174749788635270),(314,1144046262788145329),(316,1144045712428351662),(317,76775645059170552631640265),(318,113262516625542),(319,1148556460156526807),(323,5132046386948807711423298992128176),(324,14610330271413866733609),(325,569517707998534876020811677844),(328,3689691127350883926025),(329,1783483730783207455),(330,8458398706495535794414775813185561),(337,4685981958111276752969),(342,13577871053491706396720),(349,1396163716931960851),(351,32039670540121858879045636),(352,6896266878942124277306173086023684),(353,184667377609375761),(355,227799103071384261606796066828),(357,1135044005496021045),(366,255044061059665595344949272617),(367,56826565860819630663410164219372421124),(368,7969822190145161576469),(386,138555175657497),(387,1396149423549374486),(388,1040457422434017446),(390,126035017979635242799349786),(391,616563963442894801631710593177),(392,29319919473868719998050326),(397,32038784983802034472189980),(400,860291444757594268),(401,31133566403653505653219348),(403,4685896367176086364180),(413,1720444882952609823),(416,14093884489946221633567),(417,628943061603883831368224251945),(419,623989787817725670651104518197),(420,17047216301),(423,11806195459491289669653),(425,1441211808303415341),(429,56826647007791321735487001621160362056),(430,1010270297401675909507230244912),(431,9297969730907368235063),(432,7932987261437885997188),(433,896305396087570564),(440,886454532439467932373360123908),(441,886463599641378489965073776712),(442,77078171670978891817230471),(447,1026937276964864197),(448,1026937276696404100),(449,25691666153878105062809606),(451,2810200179720597110290051143614137474440527903),(454,77078356138405333248000157),(456,262473514794756239832910438404),(458,12027736550504854511622),(459,69823472874997517238272169),(460,311994441502579288907440308268),(462,1477290084083990536),(465,999920078253678749),(468,963883583378350214),(469,1035941177416278150),(470,5192920855578561729904366506647572),(479,1589821251701121029),(480,1657386792527863825),(481,76171514127698471236632661),(482,1148545463832207567),(484,262463237929012188375112933380),(485,72544146368541726703468748),(489,8560226109437931724809),(496,15053020595190753755202),(500,1135025317087862886),(501,2150145887743282344719585862893574),(505,279807395833728110513388732462),(506,30528439411059537521967124),(510,8560262140434176327816),(514,586853704731496090487578239174),(523,2150158271677700482952799449350159),(524,75264155630653003640676503),(526,382836208453279769),(527,911158024610646750848495255580),(528,7933005284632488460420),(529,124825649582289029129879566),(533,7637744768020833730696),(536,1044962121640239311),(537,16040190086),(549,1657386792661884945),(551,279808000370424893023302664236),(554,28412966863738020437475350),(566,1148557008301646014),(572,436899197473169428),(573,1540282755446136851),(582,1148557009375518910),(583,1477242806694649923),(586,28320028682343657189770624113516424199377566875652),(587,14647106643980540108804),(590,1121523314164293758),(615,3800421137435417001991),(616,38387195256953955764576297),(619,1837537925454864445),(621,9445854489603344892057),(622,1261048029516038161),(623,4169419054460850004009),(629,93393320049403090404974596),(632,1585320400316342301),(635,1013429776953188485),(648,14906410425567597281333),(649,119688342092277903713206338),(651,279803768023152502811975254024),(653,3579060207449779937300),(657,12581143367518601535526),(660,31133049903827740552118294),(661,3800358072196891090951),(664,5213203265182212684183946672652305),(672,402913099930017104501879787373371544715268),(673,4169401060405117698065),(690,15348082927576656674823),(703,111225344864158031410495525),(704,66498890031623881197068435),(706,89767428034296182422880292),(707,508960090381336593),(711,108207052182773762571952211),(713,65287897906426778783719557),(717,70427898954367079189643417),(719,89464311009554755215458329),(723,8781695141207319584934),(737,6715317451105015078933),(743,2576145827664243249198766473297964),(747,4021840609816753848364),(750,38386863039906499495591956),(751,1040449724912705683),(752,9372026980913873535142),(756,1639371844329504812),(757,1639370194458083372),(758,9335137996365947764900),(759,77380144830940816776732848),(761,1121527164602982598),(762,1445707163271602198),(763,3579091728799552012305),(764,6896712543703496560642099014475796),(765,16710443045),(766,1396146124611698719),(776,945894393560868001294238335014),(777,1121514518205350023),(779,596757225156464094129975386278),(781,1148557009375387855),(784,4685936917164583174191),(785,65289669010057028514816135),(787,1144046262788145326),(788,1013428127551529110),(790,9150233641035196235838),(799,1842034377115516977),(800,945824577578258403048146092063),(805,77379554481079565893968025),(806,567607605098280528745254893184366885879814),(808,436900846270644272),(809,15237582624166085443646),(819,11363649242107861958661),(826,1396198906136027189),(833,4685981958111276490793),(837,18777434768839893415060978288512540693),(838,1783494729926393914),(839,1116962533086240797),(840,77380439947315850935247001),(841,9150157069393687126036),(843,136902620119112),(846,30527332525343722908581896),(847,130568674500334762670415920),(850,1032519373351505834276999733268),(852,1387155418165714973),(859,423386195406520339),(867,572010482547023901),(873,3726634145196720463891),(874,16911949879),(875,1769950938648330244),(876,15385071001762416197637),(877,1787965337157812228),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(882,616563962963130836376729337953),(883,15384967400829044949012),(884,12101501001654058950673),(885,2531609),(886,122106193763037307189305397),(887,3547445),(888,15975263202941212065817),(889,8194856082979735404881305390972934),(891,3318025),(893,3481873),(894,1769972931565568044),(895,2629943),(896,15385071001762416369684),(897,279253416822571030),(900,3449113),(902,3514649),(903,3547417),(905,402943173855401091906987157937316591640612),(906,3318043),(907,3350811),(909,3416349),(910,227806659927749087301724176396),(911,3514653),(912,3547421),(913,3383583),(914,99136086609449551411879943),(915,3547423),(916,3252517),(919,3252519),(920,262474118261465293877613486089),(923,1013429776953229513),(924,1771072098453726347272),(926,3547433),(927,3136225748696426758169),(928,2150158270771006118241827769647145),(929,1783483730447679532),(930,15680241429890661425200),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(934,277330607474187983474303238160),(937,2072663),(938,2287666510257906286612),(941,4169459609949992255536),(944,175925887311889),(947,3547447),(948,9335083938325132976273),(949,1148536666665377993),(950,13134568224770857803817),(956,3547457),(957,487302628465916385529830490323858858819628),(958,1148557009174143198),(959,194065480204308),(960,3318085),(963,3318087),(964,3318109),(966,14905446626656480796713),(968,2150098844510337059828526384988164),(969,3481929),(970,14906410433264648798261),(972,101167351906343),(973,11806186453391546572823),(975,15385039458423552778281),(976,8892371098750474723463),(977,138548934582325),(978,51177427936563469212387987540404125700),(979,2271892346101135253292025345753104),(980,435612607228813711523005747352084238467078),(982,4685896366076104794132),(983,7748722306208515335563014614532116),(987,30528513261094473547677716),(989,9150544413602230616196),(991,262470492295739760873408970758),(993,1148550411634614491),(994,1135017066924613713),(997,9335137992517186986129),(998,15975119085003753037832),(999,12618036865013211799574),(1000,136354073264332),(1001,14906410433264178659369),(1006,3514721),(1007,8892362091551219982469),(1009,8191345273908451582099),(1011,1396146124611641369),(1012,3481957),(1015,65289410679057909577621637),(1017,3449191),(1018,3481959),(1024,9187564043226247004313),(1025,633902378470253114877692625053),(1026,1387154318989631524),(1029,11437553313092724973609),(1033,3481969),(1034,1441221703438344221),(1038,28412966863738020437499911),(1039,138546988638263),(1040,14647012049144898576388),(1041,30527664611779644701933609),(1042,21103786620225480697445307646606786604),(1043,1153061707239080118),(1044,139650191056927),(1046,77380144799411771899838671),(1047,9408924968811891458255),(1048,69521204589656107308613785),(1055,725163654659670032),(1066,119311306506264),(1074,11363649245956488470569),(1075,1022569606016082725675769102377),(1090,101166009729078),(1091,28412966877251568299925529),(1092,15089819494550180372486),(1094,9445872508950931800237),(1098,2693440830086247030804),(1099,8855247886883912065045),(1100,1117002668414541833),(1117,136349240836228),(1119,38386863152510234679238678),(1121,119307279974472),(1137,9187518980837935972488),(1158,68010194893611054185111712),(1166,12618036868861838114889),(1167,12618036870511105556559),(1168,93997782959226897801060393),(1169,15200572009439448866836),(1170,1540282755446382614),(1171,1720444882952806462),(1172,21103786607845174016140737987578560550),(1173,2213847999418284015624),(1174,3416421),(1175,2951807853050911178760),(1177,11363577188362718978073),(1178,1148536666665377990),(1179,3383639),(1180,8215138491070938470153360337158150),(1181,3383607),(1182,1607818055877165076),(1183,3136225745947647483926),(1184,1148541614534877382),(1185,5192928284428129117191315299475606),(1186,4169428084752130891798),(1187,14093884496544566927422),(1188,66498963579883003948712076),(1189,2810137),(1190,1022594089789398637279674294345),(1191,1860056471401062422),(1192,175930383654953),(1193,1540282755446104086),(1195,3383679),(1196,1873531533873455121),(1197,122112871452837652644347940),(1199,2039860),(1200,1474612),(1201,181),(1202,1612349146651205702),(1203,4685968444012920029215),(1204,1589911423063810096),(1205,77380144799408473029337248),(1206,1261037035473543173),(1207,27807507699143586152136724),(1208,4169419053361137000477),(1209,270245118056202276),(1210,4686022494356415168604),(1211,4685981958111478079561),(1213,15238595941778422685775),(1214,279253416688271382),(1215,8302025743298712903840),(1216,9445854480807251869865),(1217,15385039471619370197028),(1218,3416405),(1219,1657456611449118793),(1220,1085487370991116421),(1221,279805582297442758076450619465),(1222,1044962120432017577),(1224,68010268698602296885616785),(1225,1004356048586784828),(1226,17047683135),(1227,8818052627323681374256),(1228,1724931989905834064),(1229,18740379584593130716053524),(1230,1040450275608436886),(1231,8191327264457543041159),(1232,1720444884831944759),(1233,69124541297239046761304260922891960361),(1234,571987392601653286),(1235,1040449724912951449),(1236,1135006072345108501),(1237,1148541614467653830),(1238,1121514518004293785),(1239,11363577185613537116185),(1240,10920981453922841731110),(1242,16980574292),(1243,2072660),(1244,262470492037476332793191841836),(1245,9298280541963484381310),(1246,107),(1247,77379554463061318557016224),(1248,175929444253713),(1249,1720444882952609847),(1250,30528992889953937791459348),(1251,1148541614467506329),(1252,314470321470415540720478142508),(1253,3416373),(1254,7748415323678461416582051009650798),(1255,9445872508950931939516),(1256,9445872508949925167261),(1257,2793781),(1258,102762421292392473237463060),(1259,25692699239112873404039188),(1260,3394583755664736288773),(1261,119310501748822),(1262,1720444884026662943),(1263,102770058275970783923052564),(1264,1116962533086298165),(1265,1148522920622260386),(1266,42208039780443733308574319003521589446),(1267,572024230267830320),(1268,12986944727638283509791),(1269,3579082728199984545812),(1270,3514709),(1271,725163659088871452),(1273,8449622213886123122823),(1274,3383655),(1275,1720444883154198590),(1276,77380587521269540660576461),(1277,1531270607113969684),(1278,6493974569610130817105),(1279,2150098843603716459575852614696964),(1280,1040432681274646678),(1281,1157563659410341984),(1282,999920078253432979),(1283,16711843924),(1284,3434717672510510550702773716087641512719187972),(1285,25692699261630871540932613),(1286,102762421323924269040902169),(1287,2287666507508657471496),(1288,77078356133924276428005582),(1289,9445854494551147217049),(1290,4169419057209629024276),(1291,7969952819276588228756),(1292,64987179116064012466552977),(1293,1396185707164614694),(1294,571990141716283430),(1296,163),(1297,34155880916661281571020838),(1298,7969822186296669437973),(1299,7969822186295728988181),(1301,1771072099553237975048),(1302,13023838211936069525533),(1303,3449175),(1304,574473699433001609407595872390),(1305,9408961006403728113817),(1306,175930383663135),(1307,3449161),(1308,3579091732649990455304),(1309,3579082725450735730696),(1310,3579091732649990471688),(1311,3137847),(1312,1148557009174143191),(1313,3579082725450735714312),(1314,3449129),(1315,1387141674270367780),(1316,29058646064),(1317,12101528027100852330564),(1318,2793801),(1319,270242367599198228),(1320,38387896273771049448300582),(1321,1396149973036736550),(1322,108210962383546307593183300),(1323,1139514621251829917),(1324,13134536697924198768681),(1325,4686022487209388245054),(1326,572024229395562527),(1327,15385071001765033975876),(1328,3514711),(1329,5030569956677744839870975373918356),(1330,14647097636781151133702),(1331,10920927384338698674214),(1332,1396185707164639270),(1333,16711352344),(1334,1144046262788145343),(1335,1531274456545263635),(1336,1540282755446382662),(1337,279256165802983444),(1338,1585329197751697481),(1339,31133566489239492302766102),(1340,12101573072442572177416),(1341,3481897),(1342,118761684983879),(1343,9445818464106941358256),(1344,3514697),(1346,34155733486834873408847880),(1347,12101424440460527869977),(1348,508960090515554321),(1349,12544240884268099321929),(1350,228700096462856),(1351,9297582399349047107604),(1352,1531274456545517588),(1353,76775977105068579213729993),(1354,8412616117598292582454),(1355,1771072098453726330888),(1356,7969822190145161461781),(1357,4169459609948582821936),(1358,14610298737421724516418),(1359,102762421292392473237463065),(1360,4169450602750603296816),(1361,4169401060404648001544),(1362,3579082725450735730756),(1363,34155881083315910609543238),(1364,12101519022650443767878),(1365,10920801280799883444249),(1366,4685981958111477760031),(1367,141303955308656),(1368,16711745608),(1369,17047691390),(1370,153940822007828),(1371,4685936913318104653886),(1373,138544303775767),(1374,31133566403654604560826376),(1375,11363577184513824161817),(1376,4685855830930679390233),(1377,2695449),(1378,34155733401264832295149588),(1379,250089580561121479450496778260),(1380,1261146439967514644),(1382,18858098736),(1383,3579082725447514095624),(1384,1121500773102297238),(1385,4169148828035968040968),(1386,9798992004),(1387,1720444882952634419),(1388,75264524615085071063580817),(1389,12544222866021097775177),(1390,3394583760612538630164),(1391,16913473636),(1392,2629913),(1393,1612349146651058246),(1394,9372026980913873797318),(1395,279249566853939220),(1396,12618144956902162473030),(1397,419277059774614987902954369941925930410004),(1398,100064081469494),(1399,1157562006184059030),(1400,1261037034399662085),(1401,10920927384338228887560),(1402,27917795388),(1403,138544975437911),(1404,16980574308),(1405,84627943648308485461057558),(1407,39881383643390443131807643919503704200),(1408,14093884496544566927454),(1409,2150128559605231334346751075393563),(1410,12101424440460393521157),(1411,38387564232372776082063408),(1412,77379554476576516559077533),(1414,1013430327178879174),(1415,972895730301067411),(1416,1117010917370028164),(1417,1148557008301678808),(1418,77380661294731738014490807),(1420,623968932592692992414297874452),(1421,1265562078530797588),(1422,109413756493959),(1423,3394583752915957219336),(1424,4169450602750603272240),(1425,15237474527328594370598),(1426,981897982155833478),(1427,8458666058924995897986391237754900),(1428,123622995615119366364012552),(1429,13577312605487772540969),(1430,65289927187904618030112904),(1431,1333127614860410916),(1432,13208440781556264263750),(1433,127004733988935),(1434,31133049917338539434254358),(1435,139654889914463),(1436,1589824000480419869),(1437,7969822190145161576581),(1438,14647043593583743614985),(1439,127558852329543),(1440,999917328266616985),(1441,8855473099851636269140),(1442,127558852092039),(1443,12101573059248096747537),(1445,1040432681274491015),(1446,572017632124321840),(1447,995412629462950021),(1448,1013430327178879126),(1449,1612349146651205670),(1450,70126220906302428157116551),(1451,1148541614534877334),(1452,76775054668777454925627542),(1453,7748766889280406320438368174661726),(1454,13577375657532561612848),(1455,2072676),(1456,9408668240540165488790),(1457,2287666511357753401369),(1458,1135039057156775977),(1459,118207567093831),(1460,279256165937225748),(1461,571990141716307988),(1462,138550679625751),(1463,1135032463845400645),(1464,15384967400829514850324),(1465,2150190453584585897409895756611588),(1467,693309292636407484270724194324),(1468,14647012062339038109700),(1469,123314603042287727034376258),(1471,1585320401255964703),(1472,623968932592693008907576451120),(1473,175929444237353),(1474,14611262516536061296671),(1475,3023129),(1476,212945636025492529259076435972),(1477,32946918338680239438708780),(1478,572010485097603134),(1479,8043748802220925706402),(1480,1396149973036507155),(1481,1531277205727518788),(1482,1585336894333083733),(1483,314470926191638325606050242591),(1484,1261054626988498963),(1485,38386973864503724162400276),(1486,9408956492909435797708),(1487,27808430076882417189330964),(1488,16643514423),(1489,16644038719),(1490,136347965464671),(1491,238048428498961),(1492,572010484359102495),(1493,1135044007710490648),(1494,886440029462153668466744107109),(1497,75263934134592488791523475),(1498,1585329197751640141),(1499,119996218156275477900419097),(1500,1261048030589820950),(1501,11437553313092724842521),(1502,13023973324872827199510),(1503,871613155500394659892387553359),(1504,1720444882952527919),(1505,33853944744784538091667500),(1506,314466089898014505589604278294),(1507,1040453574210543817),(1508,63171059984759941667151894),(1509,1148557009375576286),(1510,3579082725447514112020),(1511,1148557009375445182),(1513,767612286896954306927079505956),(1514,163420175329391131706479656964),(1515,549711271869839665271319838870),(1516,812187196989031197201966637124),(1517,13209454080476299665487),(1518,1603340847884836932),(1519,214020291254243630300654520572190951052600703864324100),(1520,12987079838376689000521),(1521,968375087236694163),(1522,972895727079465095),(1523,10551960975468025602070),(1524,65289927034734946330157064),(1525,1071984270166909129),(1526,1148550411634532553),(1527,14094897809210108289103),(1528,972895727079120967),(1529,99140108531082375989485576),(1530,10920927381589449711621),(1531,68010268698602297355378833),(1532,9408924972660920205478),(1533,14094897809208564785231),(1534,574473094970082794893888102536),(1535,175925014814737),(1536,1585320400450560031),(1537,1441221703438245905),(1538,102762421292389724458352660),(1540,1819512527466668073),(1541,1044962121572868231),(1543,572024229194088508),(1544,972895730502393991),(1545,9445881505702342918306),(1546,111230473644546102981361774),(1547,13208332681418425835527),(1548,1531274456948449348),(1550,279245718563225617),(1551,1589840494832894014),(1552,1139547059999326365),(1553,1950105370647273477),(1554,77379554476575966333501593),(1555,1121523315238314134),(1556,886432171481282684980134993958),(1557,72846304000439192561197192),(1558,1117025213370474697),(1559,139654888955999),(1560,1585320400853246025),(1561,122408425186410819356295234),(1562,77078356066364783855329440),(1563,68010194893611054184792209),(1564,122060220317767),(1565,5699991000398908616757949638287385),(1566,3579091732646768836616),(1568,1040450275608019079),(1569,4685743240939995267094),(1570,34156139337734042524713008),(1571,8560262142083443769477),(1572,8523395679932774949014),(1573,574473094970082794893887996036),(1574,9187518998432269648040),(1575,45641635600347819841929271),(1576,574473094970082798742581878982),(1578,3579091739247865643028),(1579,1080995317645164735),(1580,9445881515601102094542),(1581,8191327264457543311495),(1582,66498484090639526938181777),(1583,572017632325533727),(1585,12987985061900918005828),(1587,16913473620),(1591,1396172513025081391),(1593,7379269648765816537155),(1594,1585320400517718047),(1595,1148538315999994054),(1596,1148550411634417862),(1597,1148554810150944999),(1599,122608969900183),(1600,1585320401457192977),(1601,12986944728738600427537),(1606,1914091971422060592),(1609,1117003217700716560),(1610,7969822202789545279623),(1611,3579091739247999860758),(1612,131404995559591),(1613,65288783381671362860032133),(1614,972895730301067417),(1616,3579082729299630088214),(1617,8486475169636828758163),(1618,13208377720165357969481),(1619,14093884491596093440062),(1620,14093884491596093464607),(1621,4169459609949858037808),(1622,30528956027997586645917716),(1625,1121527164670107745),(1626,1585320400987488287),(1627,1400666216913584157),(1628,4685909891720205819926),(1629,1121527164602982497),(1630,14093884491595489370191),(1631,33853944744784538091667493),(1634,77380144848956865694474416),(1637,12544240884268099248148),(1638,1603340847884836900),(1640,77380144799411771564171424),(1642,3394583752915957235732),(1644,175925551824927),(1648,77380144799411771899830473),(1654,1387155418031472669),(1655,70126220906306276448305288),(1657,67),(1660,118761685901462),(1661,38386973864503722148880409),(1663,30528992813381748808515604),(1664,279256165937201174),(1665,175926021529617),(1666,1914069978505052168),(1668,122608030015634),(1669,4685968444013859700798),(1675,1396185707164614678),(1676,1396185707164639254),(1677,15385134050509878386741),(1678,1139534415481462938),(1679,77380661308244735987212496),(1680,77380144857966262831538351),(1682,65289669010057028514816133),(1683,1657386792661942313),(1684,62871706577752443885592712),(1685,72845344589573134576918664),(1686,1585320401323089951),(1687,8486502191785355886792),(1688,100616455241791),(1689,72846340934460285912645768),(1692,65289410679057909309161607),(1693,68009493773203469805756551),(1694,1441214007326769193),(1697,9445872506202152755387),(1698,7969961814377993674887),(1700,101167351906367),(1701,1121512868871184516),(1702,1040449724912705686),(1703,64987179224159200287596694),(1707,986374640124461203),(1708,3468379745755899019284),(1714,8302034750497363517593),(1716,175929444237357),(1717,4685981954812741410833),(1718,170977749499935),(1720,1585336894333091871),(1722,13134536697925339783204),(1723,38386973855492675073204244),(1726,4686022490505305563183),(1727,1400689311288770615),(1728,14094316844858177626215),(1729,1585320401322975249),(1731,123314344747336099095494722),(1732,140204444623079),(1735,594282856124500891624589729940),(1738,175930383761439),(1741,13134545706772720951337),(1745,77682892722613245707739286),(1749,13134590742771008118852),(1750,906265805156997957200971751477),(1752,1657386790648406055),(1755,7464206541841843005539712053641282),(1762,1116979029519540358),(1765,178283314408939000453610389508),(1766,2576140873485644109582157144866869),(1767,262460819745340580137078677510),(1768,314470926191611300160465256496),(1771,14093884489946423287870),(1776,14905446627756126642217),(1777,12101501009351378804804),(1778,999917878961954963),(1779,11363649242107862130708),(1783,103915929854108),(1784,1044962121572753543),(1785,119687567288493311217205314),(1786,13503521126143398363185),(1789,13134536681430517702697),(1790,10920927384338698674184),(1791,968375087236694169),(1792,7969822190145161552008),(1793,11437445230550093045801),(1795,12101528030949210136644),(1798,4381493223491685054086858595696774),(1801,1842030525804879918),(1802,70125667467947571359719569),(1803,2150190453584401461496005454520324),(1804,2576128492272046993798198600974340),(1805,70125630574459423940616337),(1806,107598198429891477224464425),(1811,1567305453124837404),(1815,33249260523574189116170278),(1817,15384967400829514850329),(1820,12544240880419607224340),(1821,2150098843603716468584700197396484),(1822,126034243319974085320417305),(1824,262463237744567271133242507268),(1825,13134536697925339521029),(1826,152458630924802334858062705820768063848457),(1829,462799306878925532512718438117670727499780),(1831,2292174757820739162940200808988716),(1833,1657386792527724585),(1834,15089828501747556081668),(1836,1441214007326769197),(1839,262474118076930293647676858374),(1842,314468810091802611547632033836),(1844,115465624213973144219205694),(1846,1013431976378949785),(1847,58488607957887477777472231329696858156),(1848,1612356293946564646),(1850,544759509646401568347849367685),(1852,10921224654903010828329),(1855,435579043897361968613270922093486078681105),(1856,13577312588992682000429),(1862,262472305979671133941301526556),(1869,3300664114626740771555920539435111211285495812),(1870,1441184869329002535),(1871,11363649242107258052628),(1874,1387164214124453908),(1880,262474118076966323544475885574),(1882,1387137825308483604),(1886,14093884491595489198127),(1888,138553498263639),(1889,12101455965657785245703),(1890,9297848146915528572982),(1892,13577375657532225880105),(1893,138553096519884),(1894,1135030815786934473),(1895,1477232909882040388),(1899,59243416400319521383055493),(1901,1819512527668027438),(1902,77380587570808034231074973),(1903,1603338098971279396),(1905,1261055726500126740),(1907,2150158270771006118244577152696351),(1909,1153061707239252167),(1918,1387164214124494893),(1924,15089819494548301324294),(1925,14093884496544566591535),(1928,2576170584953502760916402861260828),(1936,2039838),(1939,52),(1942,1121496922798088324),(1945,1824030971037630470),(1947,1117016417478754461),(1948,1117016417277452433),(1954,1148554809680715945),(1956,12618707953585297743957),(1957,2150175607069896720337864199553028),(1959,3023169),(1965,13208377720165357772847),(1967,2064436),(1971,9335128966624020021405),(1973,15827761329388399509577),(1977,2150158273491163044391430960373764),(1979,9150598490336890831049),(1990,1585329197751697425),(1993,77380144848956864352297136),(1996,1540353673946095638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4419f83471675 0x166c25483a71156 0x94100895f04e2 0x1a1444080531236) (w 0x1c33688df0996 0x2db419f88be800f 0xb82077c8811156 0x17ec1d688f7070e)) (q (w 0x1c472895f0cd6 0x19b446f8881004a 0x200448040078996 0x83c47b8a7716ca) (w 0x1cf403e866b0bf6 0x249407787c11e5a 0x246c01288e5166e 0x233c33688df00a6))) (q (q (w 0x1c080805901be 0x29ec5b2820e84e3 0xb6448087630b62 0x1f419f82b3157a) (w 0x4445588f716de 0x4c44af866b0bf6 0x40402482710256 0x246c0128059000e)) (q (w 0x19b446f888100a6 0x1e06f84cb0d0a 0x5a408080d31335 0xcfc159834702ce) (w 0x257c2fd859b1156 0x14c48d80250402 0x1a1433688df1102 0x2a62024c0070996)))) (q (q (q (w 0x17ec1d688f7070e 0x124472895f0cd6 0x9433688df000e 0x2392003c8810996) (w 0x1c029891b00aa 0xbe40d383c28093 0x19b446f8049000e 0x21bc0748b1881bf)) (q (w 0x143c29b8ecb0a06 0x246c06f8245184a 0xbe4455888100a6 0x226c33688df0092) (w 0x256206fc00705f6 0x6ac67688491396 0x1a442bb886f0f46 0xcfc265802501be))) (q (q (w 0xacc44080531236 0xbec44d82f91156 0x37e33688df000e 0x19ac5228dfd11ed) (w 0x212403483550ee6 0x11842318b65048b 0x14cc7668ecb119e 0x9432583470ae2)) (q (w 0xcfc17d889b0996 0x246c00382f91156 0x237c024888100a6 0xb62138c0df0cda) (w 0x2c24080886f196e 0x1c0a170c2b3094e 0x10945b284a50202 0xb84765845708b2))))) (q (q (q (q (w 0x9c42ac83ff0ad2 0x12433688df01be 0x22ac44d833f0566 0x220400382f905f6) (w 0x132c01280531236 0x340c37f8d18800f 0x12946b281011156 0x12622c84251092)) (q (w 0x5343b78d031091 0x4449d83130f46 0x4bc0958d191886 0x118c12240538202) (w 0x2d447668ecb119e 0x159c501829b00a6 0x1b0448d855f0092 0x9426580070a92))) (q (q (w 0x1c2af84cb039a 0x24045a580108093 0x3bc1518bb31676 0x246c26588cf00aa) (w 0x15ac2a48a030d82 0x4206fc8e5000e 0xbe469d87e31676 0x340c3b7811f1156)) (q (w 0x37c22d84691092 0x157c2b384cb004a 0x1b0448d852d0ad6 0x23da06fc8e5000e) (w 0x261406985f313aa 0xa8c3b881631202 0x21244678d0300aa 0x1164212842908a2)))) (q (q (q (w 0x2e042b584cb01be 0x246c02488e50a5a 0x1c501829b0d82 0x340a02ac0250a92) (w 0x116406fc8490bea 0x394c32088f6839b 0x204c41d83a90be6 0x298409689010bfe)) (q (w 0x3bc1518b070f7a 0xa6c45e88cf124a 0x3be08088e50a5a 0x22ac17c87ef1e59) (w 0x2124681876f023e 0x4040e680ef08d2 0x132c2968b8100aa 0x942a48a030536))) (q (q (w 0x124472856b086a 0x220400386c11236 0x15619b88808093 0x3be00386c11236) (w 0x126077804912bd 0x22ac5c08131166d 0x22044248531066e 0x246c0d381ab10de)) (q (w 0x1c501829b0d82 0x257c08080250a92 0x5a403e80de81df 0x2cdc19b8b8101ea) (w 0x4c4796888111ca 0x1b0448d84cb05f2 0x15240038a030536 0x3bc4af8101004a)))))) (q (q (q (q (q (w 0x21241c28e1481bf 0x1ee03d88e4823f 0x1b0448d80df1156 0x8cc0be41cd800e) (w 0x1f404c826b031a 0x14c07a884909f6 0x4bc09580111a06 0xc4c3d1876f039a)) (q (w 0xcc468c8c431276 0x257c07780df1156 0x246c36582010202 0x1c501829b0d82) (w 0x14e02480250a92 0x24404e8d4b0819 0x24040768d4d031e 0x143c2ad86831702))) (q (q (w 0x4467c84a71d96 0x9414d86cb0402 0xd1c15e804908fe 0x280c360891b0662) (w 0x14c5a88549000e 0x19f459d40498996 0xcc41a38be50092 0x14c00386c11236)) (q (w 0x19f40b340498996 0xcc41a380530996 0x12400386c11236 0x1c360891b00f6) (w 0x59c02582ee8093 0x754507407b85f2 0x4407682ef0f46 0x58c59d805900f6)))) (q (q (q (w 0x1ee17c829b02ce 0x69c5c084a7166d 0x22ac02a807b0ac6 0x1b0448d84cb0092) (w 0x15240038a030536 0x319c4af8053004a 0xf3c2018c50800f 0x1c18288608093)) (q (w 0x1f3c4a58afa80a7 0x198c378407b88e6 0x70c54f89c50f6a 0x233c4af809181ca) (w 0x23dc0038861004a 0x1cf46fe40df98ce 0x37e33580de81df 0x23943aa81331a61))) (q (q (w 0x221c64c82830022 0x1e8c3278cc5009a 0x140c20480811a66 0x143c2168ecb137e) (w 0x2b640fc84e10092 0x226c33584670402 0x19b446f866f1352 0x942a48a030bf6)) (q (w 0x14c45584c71102 0x218406f89130b8e 0x33341f44049800e 0xa0c66285e3080a) (w 0x9fc48d8337069a 0x1c343b88ee311ca 0x1d5c3ac89cb0fd2 0x119c43787a31d3e))))) (q (q (q (q (w 0x237c33789a91136 0x17ec33588f70cda 0x220401285491406 0x37c48985c7098e) (w 0x122026c00710c2 0x2b2024c04d0352 0x24b44fa8de71c86 0x83c39a87331396)) (q (w 0xe141cf89010af2 0x42026c8bd1216 0xc5c0268b0f188e 0x304448d83370eaa) (w 0x26a444d846704fe 0x23dc33688df0cde 0x19444085fb0cd6 0x212414c800710c2))) (q (q (w 0x22ac26380250092 0x37c48985c700a6 0x15b47cc8de68093 0x1c1427389cb126e) (w 0x4347718add0e0e 0x220402488e508e6 0x237c44d89a911ee 0x19b4233866f0cd6)) (q (w 0x942a489131406 0x37c263800710c2 0x1363db89d68093 0x14e0038ac910c1) (w 0x254c70b805b05bd 0x2fd41078665056e 0x29ec6f38ea515d6 0x1c1438589cb126e)))) (q (q (q (w 0x22f448580530e0e 0x2184024829b075e 0x9406f81c3000e 0x239400388611576) (w 0x2e5c440405395be 0x14e029895e80cb 0x220419b80311469 0x246c012829b070a)) (q (w 0xf3a018c04904fe 0x2c347668ecb06ee 0x131c2e081870062 0x19447b403181be) (w 0x246c45e86010062 0x14c012804904fe 0x18ac54980de8063 0x2402024c27f0092))) (q (q (w 0xc602980490062 0x1c4b189a918cd 0x12f462440078062 0x111c65a88808063) (w 0x185a024c00711de 0x25ea029c1f3072e 0x196382870f0fc2 0x14643e087e1177d)) (q (w 0x2b446f3889a8103 0x6c48b82c11b96 0x375c32f8325090e 0x2ba4530883b17de) (w 0x105421e84370f56 0x22f42aa897b0822 0x204377851908e6 0x226c6f38892815b))))))) (q (q (q (q (q (q (w 0xa4448b8ad10192 0x1a84192865f090e 0x104420d89011a16 0x24dc4ab8ae9123e) (w 0x2b43eb87d5130a 0x146423980810dde 0x2b600389168103 0x32608981dd04ad)) (q (w 0x52206fc0ad1d81 0x40435b80650102 0x23bc28c8d590222 0x308c3e04065815a) (w 0x1941f0835b1caa 0x315423c8d5909da 0x146423988bd1216 0x2ba2032c0ad11de))) (q (q (w 0x1de45178d03023e 0x154353883d106e 0x1a1465986470bfe 0x146448b84cd05f2) (w 0x26ba040c0ad11de 0x1c3c37781450406 0x39449284550f82 0x43615984730226)) (q (w 0x44e44985fb122d 0x27fc22382490c6d 0x120c1ee820903d6 0xc2c26b868d0512) (w 0x6d465d8d1b0bfe 0x240445e890b11ee 0x1b6c2a08783130a 0xb3444480eb01b6)))) (q (q (q (w 0x1cf437788130592 0x242c3e087b90f7a 0x11cc40e8917117a 0x2b447788930566) (w 0x242c2a0411f8226 0x1e6c4d84145917a 0x291c4e587710536 0x137c76d4145828a)) (q (w 0x51439a89cb0592 0x22f448580eb0dbe 0x47c7a441458566 0x275208fc0df05a6) (w 0x47a0c6ca8b03e2 0xb6a08fc89b06be 0xacc0ee8921028a 0x63e1b784ea828b))) (q (q (w 0xaec0a289d7059a 0x133c44981dd1242 0xb020a2c4730566 0x27b415d820b0036) (w 0x1d5c3ac893b14f6 0x7744eb82cd0ea2 0x6d623982b3099e 0x82c104829d00dd)) (q (w 0x24ec5b682da839b 0x3ac06d81cd0e66 0xb4c0a281b501ca 0x47c267889303ba) (w 0x516239889b0566 0x2c8c0e6cadb1be5 0x11cc39a8733130a 0x282c08c86db165e))))) (q (q (q (q (w 0x22f44858145166a 0x47c267889303ba 0x2b4477889b0566 0x73416e414588e6) (w 0x125c36f814f0a46 0x242c59a838b0232 0x133c44981dd117a 0x11cc05688ef0566)) (q (w 0x19343b7834e839b 0x53c16b875f1276 0x70c159890b0536 0x22f40e086df037a) (w 0x133c0ee811903e3 0x6f40e684730566 0x121a0fcc8930382 0xf540f8836501b6))) (q (q (w 0x261453d820d00b2 0xe143af87630536 0x13340fc852905b6 0x11cc15984cf03ba) (w 0x6f40e688cf0b82 0x70c47b89170382 0x26a406441cd9126 0x5140e181cd10c2)) (q (w 0x224c45e890b023e 0x3ac3c840c99136 0x29ec16482cd0412 0x242c3af87631396) (w 0x133c44981dd117a 0x44c239889b0566 0x242c18b814e823f 0x29ec6f08208828b)))) (q (q (q (w 0x1b7c0a28a470eae 0x51645e890b01d6 0xdac1b38f4b1645 0x6d400d8370829f) (w 0x27d453d814f0416 0x275c16687510eae 0x242c08f8e03028a 0x133c44981dd117a)) (q (w 0x2b4477889b0566 0x6d208fc11308e6 0xaec06d8b351242 0x774089811f0232) (w 0x44e44d82b31126 0x14641c28bf91235 0xaec23d849903aa 0xb343a8893b126e))) (q (q (w 0x23bc239811901b6 0x245c2d882b3015a 0x143c28c89ba8233 0x47e48b80ad11de) (w 0x1d4449b8b3f14e1 0x245c2d882b3059a 0x375a0a7c901023e 0x2fe42d1891b0bfe)) (q (w 0x24dc4ab8a71070a 0x245c2d880ad11de 0x1d444ad41b5823e 0xacc48582d5036a) (w 0x1bbc4ad41b583aa 0x1b7c0da89250f82 0x76c0eb814f01d6 0xacc45e890b03aa)))))) (q (q (q (q (q (w 0x226c4808119023e 0xb243c68208836b 0x1d7c3b189cb14f6 0x3ac0a286df05ae) (w 0x51615988bd1216 0xecc46784cd07a9 0x29ec538820b00b2 0x1d443ab802b126e)) (q (w 0x275c166814f06ca 0x16c408c81b5028a 0xacc239881d122e 0x240408f810d10c2) (w 0x226c06489130226 0x17ec05688ef1126 0x3264b18893122e 0x2a3a086c6151965))) (q (q (w 0x3d7c15e88611352 0x12c5fe8c948227 0xbbc13b81fd163a 0x133433582f915de) (w 0x1f045d387a68097 0x325c4928cb909da 0x22045c6804b0202 0x2044808055156e)) (q (w 0x44c17c8a13155e 0x11cc23f88bd1216 0x32445580ad11de 0x171c1d788930c56) (w 0x2b44778af7122e 0x356408f89008103 0xaf443089a900f6 0x20446788931ebe)))) (q (q (q (w 0x23dc2fd8a7680f7 0x246c6c4866b1202 0x245c04088cf1126 0x1f14273814c8227) (w 0x32e465083130f46 0x3b14440811301b2 0x11cc080807b0252 0x32445580ad11de)) (q (w 0x30a03dc0811ebe 0x16402a82ef0b0a 0x3a443781a502be 0x17dc026884901a6) (w 0x233c47b8b6f0386 0x19ac48b40c385f2 0x20403d80c30227 0x224c06488ab1ebe))) (q (q (w 0x23bc28c8473122e 0x25343f2407b815a 0x240447b8e1d15ee 0x1ec48d8d890cd6) (w 0x224c05688ef05f2 0x3d7c48b80c91156 0x2b7a03dc081119e 0x245c03d88610122)) (q (w 0x20446788931ebe 0x17c077879680f7 0x26144d140819d86 0x99c60a40c386d2) (w 0x1e7c40b8a671db6 0x1e5c3c78a810e7a 0x1b7c061818d1bc6 0x13407580db0102))))) (q (q (q (q (w 0x242c1d783690ba6 0x2b44778473117a 0x70c03d89130536 0x1ba077c89311ee) (w 0x83c037c01d0ec2 0x24b43bc873d0aca 0x39407580db0fda 0x70c239804d1dbe)) (q (w 0x39406d806e8233 0x1b8c23c835c80df 0x1d2c76d8a14823f 0x1d644f6848509d2) (w 0x1bc08f82b7059a 0x299c107891f03b2 0x1dc439a87b9101e 0xdbc1b681c308e6))) (q (q (w 0x38ba037c29b0232 0xad470b84e9089e 0x26144e58de7090a 0x70c4968ccd0bce) (w 0x7600e8a08823f 0x1f744928d2d0705 0x74399873b126e 0x36c24086db1be6)) (q (w 0x24b466685e7023e 0x70c239806f1396 0xa6c08c836f06da 0x77c1c9811c803b) (w 0x16dc4808579003a 0x242c47b80ef119e 0x23bc0648917117a 0x1ec489829b015a)))) (q (q (q (w 0x3ad45c5406f9126 0x305472984810c06 0x1bbc3c988131c0e 0x1f043de84e909da) (w 0x111c06f891d1316 0x16ac2e08901119e 0x11cc45e806f0afa 0x1ec4898893122e)) (q (w 0x122037c0ad11de 0x244c48b89370faa 0x2bdc48e404980f6 0x2b447784730092) (w 0x245c037895e8093 0x740ef892880df 0x242c4bb811311ee 0x244c14d88ef117a))) (q (q (w 0x1ec337889b1126 0x3be48b80c9015a 0x19bc43089a900c9 0x224c48b80c91156) (w 0xbe426d406581de 0x22ac48b88cf00ca 0x1a6c367806f0192 0x3742032c0ad00f6)) (q (w 0x19465980550bfe 0x245c28c80ef1202 0x244c14d80ad11de 0x156037889300f6) (w 0x3b6a032c2bd1ebd 0x1e7c40b8a671b62 0x1e5c3c78a810e7a 0x2040c686df1bc6)))))))) (q (q (q (q (q (q (q (w 0xa6c23983690186 0x265c65d4081888e 0x242c04080ef91ee 0x111c449829b117a) (w 0x1ec48980ad11de 0x36c07580df122e 0x2402040c0651136 0x11cc06f80810d16)) (q (w 0x244c05688ef088e 0x30c0a5408180f6 0x224c14d80df01de 0x244c05688ef088e) (w 0x2404040891700f6 0x12648b895f0092 0x28c2040c70f176d 0xdc0948ec5010a))) (q (q (w 0x46400e804b06ca 0x19ac26688f70d0a 0x124445e890b05f2 0x324455891708fe) (w 0x244c14d80ad11de 0x233c037889300f6 0x12e4808f5f0092 0x70c00e805b152d)) (q (w 0x16c515401d8536 0xe42061c1df0222 0x1f84243891f176a 0x1c143878985126e) (w 0x2b4c0a481c10e0e 0x3dca077c47908e6 0x25448f8111976a 0x261438789370fae)))) (q (q (q (w 0x44e23987b50f56 0x13b408389450721 0x44c24384850582 0x7406180ef00c2) (w 0x12c43089a908f2 0x11cc45e890b1202 0xa6c05688ef0192 0xaf4024807b1226)) (q (w 0x220200ec8931ebe 0x1ec489843b0a36 0x3d7c07280ad11de 0xf8436986e28097) (w 0xfdc59040c38722 0x39423c80c309da 0x1f5c08880948187 0x121c3da89850e1e))) (q (q (w 0x16c030804b0186 0xa6c23988bd1216 0x11e444980491226 0x2b4477807b01ca) (w 0x17ec569404b9ebe 0x244c48b80e50096 0x12e4498f5f00f6 0x127462384350eb5)) (q (w 0xbb417581291d8a 0x1a1465985ff0d5a 0x218417c84cd01be 0x124467801d0096) (w 0xa6c03780551236 0x324455807b1226 0x245c05688ef1126 0x1cc008401d8052))))) (q (q (q (q (w 0x4ac008402980fa 0x11dc3df4011825e 0x126245848508ea 0x12e09784bd1a71) (w 0x15625c812b16ad 0x122c71c83f9057d 0x12d45e3406f86d2 0x2edc5c2407b8a72)) (q (w 0x18140ec8590815b 0xcdc2908a5a8187 0x37e08d86de8193 0x3be1d0808b1c19) (w 0xf9c2854107894a 0xe24552411187c6 0x14dc6b24113886e 0x4247844119874a))) (q (q (w 0x2a7459e8149028e 0x41a08ecb9907c2 0x300408e4107897a 0x164a08ecb7f1862) (w 0x98c2ca411f81ea 0xcbc4e0412984ba 0x52e1f38c58828b 0x75c3b3873d17a5)) (q (w 0xacc18c8120829f 0xce4186412181d2 0x237a0c6c6890572 0x1b244fc41b589de) (w 0x76e1978b68839b 0x5840b1808905fd 0x7c629f8b9c83bf 0x7e61db8b330c75)))) (q (q (q (w 0x2c02104cc4115a9 0x4bc620420d9662 0x239400e88de848b 0x379c0c78322803b) (w 0x31c5b9418f8566 0x14f450284208493 0xe7c3118ad484af 0x129a133c4bd0bbe)) (q (w 0x177c418426b8a7a 0x12c6a78b3b15aa 0x2b52138c131097a 0x311a13fc1350266) (w 0xf3a148c5b3073e 0x4d4099836106c6 0xa76526848a826b 0x1f4a151c3151265))) (q (q (w 0x33ba15cc9511db6 0xb9425442bb8976 0xb5600388ee8583 0xf1c13a824d11c5) (w 0x26342d08397085e 0x7cc17b85b91442 0x26043568a6c849b 0x26342d0824d085e)) (q (w 0x7cc17b85b905d6 0x127c3568684849b 0x2804217841914da 0x16e4175898d0b42) (w 0x22ac12681f305ee 0xb766198794849b 0x22aa126c6690499 0x118c2bb42df8cd2)))))) (q (q (q (q (q (w 0x1ba43e6879685c3 0x139c0c442e580d2 0x6260a48b1f0e0e 0x281a003c669000d) (w 0x3dac3ac42eb8cda 0x82613f820885f7 0x72182c6691225 0xd1e3a9830b8cda)) (q (w 0xd1e1a3866911c9 0xd544d88731041d 0x70c3b887351706 0xe7c4f2434f8536) (w 0x29aa1adc5b70976 0x24ba1aec2df05f2 0x2fa4080831114fa 0x24447b431180d6))) (q (q (w 0xd8646788df06bf 0x16460283650575 0x70c1a78a97130a 0xa6c46f80e511ee) (w 0x224c33683610b6e 0xc14126866b0b16 0xd1c4de82f312c2 0xaee16f866906ba)) (q (w 0xd6a179c4470621 0x32cc25186850d56 0xd6e2db84bb073e 0x9341aec6691125) (w 0xaec37282de849b 0x4c4535437794d6 0x23021bbc2df06ee 0xe0e613866d05e6)))) (q (q (q (w 0x258c4b0866906c1 0xe0c1c3c47f06c3 0x19ac6138377060a 0xd841bb4383849a) (w 0x12c4126866b184e 0xa6c39c43618706 0xe0e08081c300d6 0xc421adc66d06b5)) (q (w 0x111c1c188d50962 0xc144b189610d2e 0xaec1ad836106ee 0xddc1c3824d0cd6) (w 0x93433582bb06b6 0xc541958822849b 0x198402642bb856a 0x19a400e4311938a))) (q (q (w 0x936126834686b7 0x23ba1b0c435188d 0xe0e00383778cd2 0x37450a424d849a) (w 0x4e447143878632 0x28041cf83c70552 0xc3c2d280530c2e 0x19ac17b81f30d0a)) (q (w 0x9342d882df0cde 0xe0c01582c080a7 0xe7c34285a505be 0xd1c12685b10976) (w 0x4e625f86848057 0x233c048886105f2 0x23dc44988df0056 0x19ac3368669068e))))) (q (q (q (q (w 0x16c416f866f12c2 0xc42015c053049a 0xd8a029c3690386 0x26346058649004e) (w 0xe0c12685b11966 0xb7c17b8be30056 0xe0c09886e48583 0x319a187c2df05f2)) (q (w 0x23dc4b189610122 0x239418788610cd6 0x93401586c5119e 0x224c0f982c0861f) (w 0xb7c44788e5061e 0xb06126802b0d8a 0x93401586c50615 0x2672160c2c10922))) (q (q (w 0x1b1416f801d026a 0x191c33d866d0582 0x28842d883831966 0x7209ac24d0056) (w 0xb0436281350522 0x32cc323867b0cda 0xac12685b10706 0x4d615989708057)) (q (w 0x492126c29f0ca1 0x29a416681258082 0xcc43b386ef1a32 0xc5c2e742c18566) (w 0x1a9c51f8d188617 0x128c254850f0202 0x49416b430f8662 0xfaa092c2b305b2)))) (q (q (q (w 0x346416482cd0236 0x33cc3b386ef0582 0x2ce42ab42c18566 0x6943d1897285af) (w 0x73c01782b102d2 0x9c11082830376 0x12740958ad50106 0x3d1435584a3094e)) (q (w 0xacc5598d8918f6 0xbf434286690056 0xbe2dc8df1097e 0x804012c0250d9d) (w 0x1a6c2dc86850cd2 0x19a465982d482d3 0x355c2a242b18b72 0xb2416687a301a6))) (q (q (w 0x143c353883d0dde 0x6ec1b1812b094e 0xc3c2ce821d004e 0x1b2c15885ff0c92) (w 0xbc34d833102d2 0x1a143348df10862 0xacc53582fd097e 0x16e4015866f12c2)) (q (w 0x129a013ca21068e 0x4bc56a402f8256 0x1e3a017c02f094e 0x2d520b4c6e91306) (w 0x434559421d968a 0x16c41c1802b0662 0x19ac33488f6821b 0xc3e40f88e48563))))))) (q (q (q (q (q (q (w 0x36c0a7c14f0581 0x237c6ba80530fda 0x70c15988cf1216 0x1a8c0a7883c8623) (w 0xc44029865b01b6 0xacc467890b11be 0x32cc2ff866d0386 0x4346c48ab30b62)) (q (w 0x9c44982b10056 0x237a086c4910706 0x233c06980f700a6 0x1940868960829f) (w 0xac6c48ab3061e 0x25f40eb8eda821b 0x404440832f1046 0x1b7c42481a502c2))) (q (q (w 0x3ac172805900be 0xda4029851701b6 0x21bc0a7866d11be 0x434489829b12e2) (w 0x233c4b082b30386 0x33cc44980651216 0xac401580270706 0x436284894880cb)) (q (w 0x6fa032c66900c9 0x196c31e85830886 0x27dc4d089c307e6 0x181c4ab892d1026) (w 0x1dc43ba85d90c12 0x33cc1aa8b4d0ede 0xd6a0a7c3310536 0x29ac03284bf098a)))) (q (q (q (w 0xb4c626801c80cb 0x19b4032802b004e 0x13dc62340278cd2 0x189c14080ba80cb) (w 0x3459241bf84ea 0x6a4170400d801e 0x2c240dc800c83af 0x2fda0dcc1a903ae)) (q (w 0x181c685427588c6 0xb8621b8d0a8503 0x199432e8d7f05b1 0x14fc358430f8662) (w 0x12ec46743118c3e 0x307c2a8401d803a 0x7426088ce86b7 0xd8e18c8b62803b))) (q (q (w 0x199a1c5c9850091 0xe4e0318af10dd6 0x342a1cbc3f513ad 0xe5a1d4c4370c1e) (w 0x3841c943978396 0xeb618a8a728727 0xaa1d9ce5f14d1 0x19a446f80270196)) (q (w 0x1372013c66d12be 0x34ba015c0e50e0e 0x14321e1c4a31dd6 0xf8c2b68575034e) (w 0x393c68543c787ce 0xf3619886010c42 0xa5c2f381c903f5 0x75e28181d683f7))))) (q (q (q (q (w 0xf3e41e87f91cd1 0x33fa1eec76714a5 0x25d21f4c36f0396 0xe2421143eb8cba) (w 0x3de07b8a1687eb 0xfde28384af0b01 0x1921ffc5b30b4d 0x3942fc4403814a)) (q (w 0x73623081cc880b 0x102630e8d210d65 0x8de1f3853d046d 0x8f2205c98515b5) (w 0xaf407e441981ba 0xc0e15e830281fb 0xbfa180c2bd0601 0xaf407f42ff857a))) (q (q (w 0x108e15e8dee81ff 0xc82212c2bd112d 0xaf45314321857a 0x10c615e89a8884f) (w 0x199a0efc2bd03bd 0x2afa15ec36f13f6 0x6c00c84870cca 0x15e430083728873)) (q (w 0x115607a8ed686e7 0xacc16d880b1c75 0x7040de8a530672 0x78c14689a4837b) (w 0x361c1df8bb48383 0x1b7c1e6851d1866 0x48c76d83151c26 0x39439f8105021e)))) (q (q (q (w 0xb72087c93f171a 0xb8c31443398ef2 0x1cda171c46d1422 0x2940a543bf88a2) (w 0x14e42ba8cd1077e 0x2c247bb85768297 0x6ce0d984b51e6e 0x99a1e6c673122d)) (q (w 0x1eea133c39f1a4a 0x12bc3b5445181f6 0x116e067891688af 0x24621b1c32f06c5) (w 0x19b448b44698d26 0x14045c744738ce6 0x1574255447989f2 0x26144ef447b8952))) (q (q (w 0x664529447d9396 0x15da0ccc2b305b6 0x1d0216dc96b04a2 0x1f5c1aa8c6316fe) (w 0xc6a249c7710f1e 0x1d9c1a88d19060e 0x2392183c3310ef2 0x1fd473840cf819e)) (q (w 0x18043b18a510637 0x342a24bc33114d2 0x1fa476f44998c02 0x366c00f83708937) (w 0x1d8a00fc2b31bce 0x2ab443f431b8636 0x80c70b82cc893b 0x127e2998d2e8407)))))) (q (q (q (q (q (w 0xcea260c03d0dc5 0x2664057433b8a42 0x13162238d0a8987 0x373a263c3bf0ad9) (w 0xd4c31a44cb808a 0x39426e4353852e 0x133e19a8ebc899b 0xeda092c0e50249)) (q (w 0x338226bc367087e 0x2e1c22544db8d92 0xde01b804889bb 0x294a26fc1330955) (w 0x2f3a19ec33d03c2 0x299402444e1864a 0x122c1f785f889cb 0xd761ae889087df))) (q (q (w 0x180432e8d810b1d 0x13de2048a5689d7 0x142622e85f113a2 0x852285cb8f1269) (w 0x32040364215888e 0x1b5c54e86f51d9e 0x1ba036c0db14ca 0x1b2037c98518c6)) (q (w 0x26145c9806f01ca 0x3d9c34c406f8bca 0x141435e8a4108da 0xedc01e806e8a33) (w 0x3ac15e406f888e 0xedc01e806c857b 0x111c5c98a7909da 0x1c1c3eb811c807b)))) (q (q (q (w 0x1af458984c680db 0x273a263c4b50a72 0x14cc3e8451b8a02 0x1496334887e8a47) (w 0x2442294c66910bd 0x126c3d8452d8cd2 0x267a24dcccb06d2 0x4bc24888cd1186)) (q (w 0x25b436f82b88a63 0x27d44ab86108a6b 0x12d44c8453b8c02 0xedc00b84c08a83) (w 0x1b545294017877a 0x6d60da886e8983 0x18607080611255 0x275c4e48b5303d5))) (q (q (w 0xa3c102878109da 0xadc06384770656 0xd441ab82b9172a 0x1ac02d80610a6a) (w 0x27b43a889f51256 0x50c4e587710fba 0x18616887590e1a 0x17e20f5c3eb18a9)) (q (w 0x1dc43b989850e12 0x110c21d81eb05ba 0x1d1438541eb9956 0x2b1444a81490b1a) (w 0x43a102c29b00d6 0x43e15981c10662 0x17c147c0450771 0xfae18c83268573))))) (q (q (q (q (w 0xd721e8c98907a1 0x4bc45d4225844a 0xda40b445358256 0x151e0f88bca82d3) (w 0x5a203bc07706b9 0x4ac65141698386 0xd722acc4bf004e 0x177c56a42218442)) (q (w 0x146e364851a8ab7 0x158e29e853f0019 0x384c4dc8b7b18e9 0xf940864565862e) (w 0x159e3618d1e821b 0xa522b4c5cb06b9 0x69408f429586d2 0x9d62818274823f))) (q (q (w 0x11522b5c53f178d 0x12d40a5445580fa 0xe662ec83988297 0xa1a133c4bd04cd) (w 0x12f4077428788e6 0xfa607583e881df 0x10e2126c44d0499 0x18045cb40e381c6)) (q (w 0xb9614c82e48873 0x15de169888516c1 0x1a1417ec2fd06b9 0x16062e4835c8af7) (w 0xd72153c2a706b9 0x73c1ae42a98552 0x160e2e6835c839f 0xd722c2c5bf06b9)))) (q (q (q (w 0x17141ae458d8b5e 0x16462da835c8b1f 0xd722c9c5bb06b9 0xaac1ae42f785ee) (w 0x85e10b835c8557 0xd72152c2a506b9 0x8441ae42198432 0x226044835c8423)) (q (w 0xd72046c08d06b9 0x20c1ae408f811e 0x1fe03f835c8107 0xd7203ac07506b9) (w 0x84c1ae42f585ea 0x7be0f7835c8427 0xd720fac1f506b9 0x7441ae41f383e6))) (q (q (w 0x21e043835c83a3 0xd7210dc21b06b9 0x87c1ae42238446 0x7f610081fc843f) (w 0x1752157c201055d 0x8042e8435d8402 0xc0e10083028b37 0x2cf2100c20105fd)) (q (w 0x23c1ea42ff8206 0x15a41ea45a7897a 0x17c72045ab811e 0x16c641e89f68b5f) (w 0x16d60f98591043d 0xbd40418be315a9 0x16e617a8dfe8b6f 0x35e06b8a6f0dbd))))))))) (q (q (q (q (q (q (q (q (w 0xcb61968acd1651 0x5416386650e39 0x33ea00cc0190036 0x14746c3401b8a42) (w 0x8e2163c5570aaa 0xdfa11cc2a9054a 0x4ac04c8455021a 0x145a152c1a50a6a)) (q (w 0x4ec3cf437f8536 0x4ee0e183691306 0x22a43c583710729 0x1142088be31112) (w 0x82c1de83b903aa 0xda439a878f0fe2 0x4ea022c0eb0386 0x103c0bb800f013a))) (q (q (w 0xc4c18b8bc30322 0x2e4c3b684e709da 0x261449689830f3e 0x1cc1bf8ad5008a) (w 0x33cc02c815d00fa 0xda406784b911da 0x21b40d280d30386 0x2374461805301d2)) (q (w 0x21fa007c13d10aa 0x1aec21b891914ba 0x11648b89111786 0xf140f887e315a9) (w 0x18ac1ae86d11816 0x2740af8201008a 0x6940a6813b0a6a 0x178c34c82e5108e)))) (q (q (q (w 0xc5c48b88ff0cb6 0x1db427384ed0626 0x1e7c5c98e1d14b2 0x33cc4c2892d1306) (w 0x70c1b4857d11da 0x14c074886d01a6 0x124c6008ee6808b 0x241c43f87d706d2)) (q (w 0x2bcc2d78a668277 0xc5c274813a82bb 0xc5c09d4177862a 0x17a43b6413b862a) (w 0x2f643d884470fd2 0x5dc09d83df1832 0x5745b9878f06d2 0x36c18a83170e6a))) (q (q (w 0x29943fe80eb120e 0x4ee02988890f16 0x4ec1ed843f17b1 0x1e3c1b488890f16) (w 0xc5c39a815d16e6 0x3ac48380db062a 0xc540ae82b900a6 0x3ac06d8369120e)) (q (w 0x4ee3c7873500a6 0x1cd402f828f0415 0xbec164405f8f1e 0x104415a82bf1b0e) (w 0xef41dc8c09087e 0x22240e183691bfa 0x14c06d80eb0dbe 0x106c59585e882ef))))) (q (q (q (q (w 0x38743b6839507b6 0xad416487570fd2 0x6460e183690452 0xd7432186191db9) (w 0x30842f185a90b4a 0x1d5c3f489170eda 0x82e1b4857d1116 0x82c4328e9d03d9)) (q (w 0x21b4207838911fe 0x1b5c396877101d2 0x75436f8c09070a 0x22243c5819102ba) (w 0x70c02f8a650ffa 0x1cd4407813b06d2 0x241c02980db01d6 0x2014545415d99e6))) (q (q (w 0x366c3f487b10eae 0xed40ae8d8717b2 0x5dc02988890f16 0x4ec1b481c300be) (w 0x33cc48387350f1e 0x1fa46fd82c882bb 0x120c3da87b10dde 0x135c21b82bf1b0e)) (q (w 0x17c444815d076e 0x241c679878f0276 0x14c07581c306d2 0x3c17288468277) (w 0xda4029813b008a 0x215446e88c313b6 0x33c25c88ed027a 0x20ec3fb820c801f)))) (q (q (q (w 0x23344618bd6819f 0xf9c1f184911116 0x1da40f8810682bb 0x211c080891902ef) (w 0x270416c8ca9122e 0x20343bc876712ae 0xcbc159888b1032 0x6ec53282cc8323)) (q (w 0x7540f3821f0e86 0x17f41418297062a 0x1bbc66c835118de 0xcbc15987790ece) (w 0x7441be845483db 0x1da40f881070a6a 0x20f465489171232 0x222c047858f03da))) (q (q (w 0x380a083c8b9120e 0x82e197829b1ada 0x82c08383c1108d 0xe8464e41078322) (w 0x12f409881651b8a 0x27a20c8c2f5011e 0x15a41eb420d8876 0x14dc2914229811e)) (q (w 0x4240818bde851f 0x237415e8b95012a 0x26143ee8a350ce6 0x1de438787270dde) (w 0x241c41e88351076 0xc5448b83371172 0xae636380d9062e 0x2b9c2aa8be7082d)))))) (q (q (q (q (q (w 0x200a15fc1a316fe 0x10ec77342fb8d76 0x1c143918555057e 0x50c38787e116fe) (w 0x2fc02380ba857f 0x59c0968ad4808f 0x3b456a412d9c02 0xdc618b8e5886bb)) (q (w 0x59c0b18d4506b9 0xe5659d81638262 0x10a410e8c4715a9 0xe7c07385ad04f6) (w 0x3ee5a780fa843b 0x3ec63b84fd04ad 0xd140fe425788ae 0x2b542ef8be305da))) (q (q (w 0x594042808f00f2 0x7cc2dc40798262 0x12a458e83aa810b 0xd16013813105f2) (w 0x24b453d87f5003d 0xede3af87631396 0x2e0a1a2ccf90689 0x2c0c0c143b98ede)) (q (w 0x105e35f857a877b 0x105a22ac4650171 0x75461444178b02 0x255c5ad89cd0a1e) (w 0x210a241c60113ea 0x194a249c3371a06 0x135e4ab8ca717e2 0x15a10ec5df0439)))) (q (q (q (w 0xa0c1114057885a 0x24f470e442d83aa 0xcc1ea44fd8386 0x7542cb83851896) (w 0x87a019c223044a 0x16da0eac1d50376 0x9dc0fe43d583e6 0x4cc5f182ed03fb)) (q (w 0x8940ff822084ef 0x1604154822483ff 0x145e2c685a48443 0x209a291c1dd092d) (w 0xe8e29e84ff0746 0x5e476f8a55197d 0xeac06845a98af2 0x34629e8b410262))) (q (q (w 0x2b5458780571bc9 0x1dc04181590b6e 0x5662b48f9280af 0xeae28084f90019) (w 0x128a27cc5371059 0x140629b83a50972 0x2441384011a85 0xbc73682590ada)) (q (w 0xc441d5846d0972 0x11e44d540098a72 0x304a188ca21098e 0x27cc56a4401911a) (w 0x5440ff44798fbe 0xde428680d1094e 0xe842108d33036e 0x14e42b48229011e))))) (q (q (q (q (w 0x69c02a8467096a 0x237c1af886081a3 0x1dc0418ad482a3 0x10ac02780b48107) (w 0xa9c112822304a6 0x1b7c28840b58112 0x23220ffc3c9036f 0x18fc1f04223930e)) (q (w 0xf6240803c84a7 0x5e06d8481002d 0x3a021afc60307e9 0x2e4c2d4423f847e) (w 0xfd617a8b2c8743 0x290428284290ae5 0x10a629c86bd1422 0x2f404e80a90019))) (q (q (w 0x116400640a9808e 0x3292054c0a908c6 0x73400640bd8cc2 0xe8c284800c88b3) (w 0x1b7a231c6bb0c36 0x31d2284cedb057a 0xa7c0ba450d8876 0x372c5ff874282eb)) (q (w 0x38c5cc81091042 0x14f427f84008adb 0x186c17d838d001a 0x33cc2b642fb8d76) (w 0xe36072823d0546 0x3421d5c61b0755 0x12d42338575078e 0x14e43618ce10756)))) (q (q (q (w 0xbd43f7812c81a3 0x4b626481a7011e 0x321d5c36d1b55 0x288428184fb0a16) (w 0x14e43618ce1096a 0xa0c02c8224878f 0x10064b288f6844b 0x16842d283a70865)) (q (w 0x1af40044433809e 0x169c1be855a8013 0xc240fa839f0b26 0x15ac1fe800c8613) (w 0x164c04784bd18ee 0xa0c4fe44c9873e 0x2ff227dc6350c66 0xe3c39244ff8b36))) (q (q (w 0x2b675a80ac8a07 0x3172219c43315fd 0xa6c056450b834a 0x31dc1bc800c815b) (w 0xe7c2b58267005e 0x1da42cd4379897a 0x30c4600874a8ab7 0x99401d456d96fe)) (q (w 0xee0e18a67041e 0x1b0c08b800308b1 0x15423c40038a72 0xca42b6874680ab) (w 0x4c40778e1a822f 0x11660338e4484cb 0x1d603a807f15a9 0x108203fc10303fd))))))) (q (q (q (q (q (q (w 0x23c07c84a901e2 0x3c625782f50262 0xba207cc6731225 0x9fc17641ff83e6) (w 0x11e62c285ee85d3 0x68c0d080c502e5 0x57a0d0c0a302e7 0x3b220d1c2f50262)) (q (w 0x70c4c14575888e 0x27241a089b88b37 0x168633488a88683 0xf2a294c1310a51) (w 0x10ac076817d07ca 0x65c0c983f5017e 0x69404d8089016a 0x8cc141829f108e))) (q (q (w 0x2aa45b385548137 0x2d6223878f0fae 0xd120bec6691231 0x18f21a2c4bf0262) (w 0x204c3ee8a7900de 0x1dd43bb82bd146e 0xda44e589850ee6 0x26c47a80b506aa)) (q (w 0xc7c334867110be 0x111c2a4852916c2 0x217a037ca2119e6 0x1ba04dc2f705ea) (w 0x26c29482ed064a 0x2d615a83ac80df 0x147c61e82ff057d 0x13a414682530e86)))) (q (q (q (w 0x7e215ac44709da 0x23fc51b881303e6 0xd5422787730eea 0x23d41b482b51536) (w 0x13a45b0823b0ce2 0x39405a844709da 0xad20fcca211172 0x7e40808ae7052e)) (q (w 0x19a407280b51172 0x4763ee811c83f3 0xaf63b987770e12 0xaf41aa83710569) (w 0x7e417b88b9056b 0x45a0fcc0e5016a 0xccc07282bd047a 0x1c3c3f087071396))) (q (q (w 0xf2208bc09519e6 0x22e43bc86ef047a 0x30f417b87e100c6 0x4040ce82ed0aaa) (w 0x14940fc8325022e 0x139c223806f01ca 0x2d415a406f8a5a 0x1bc0be41f981ca)) (q (w 0xf22037c9bd0b42 0x4040098b610476 0x7e4192811705d2 0xd1443041179442) (w 0x22ac17b8881022e 0x245c48d88bd1226 0x1312037c9bd00de 0x22d208bc51d0c0e))))) (q (q (q (q (w 0x1474140417d98e6 0xb1c3ee80ce8503 0x94c3a4851d0712 0x1d6a067c447052e) (w 0x1804067869f0672 0x33e19a832b088e 0x1f641298a37091d 0x2ea42aa8281062a)) (q (w 0x1494290833701b2 0x26f427684e9088e 0xad61d782d300de 0x1fcc0a483b50251) (w 0x20f441b89b90e1e 0x342c5a686a7086e 0x2d419383171392 0x9a433588f28253))) (q (q (w 0x10dc3bc87f31372 0x2774685883d106e 0x36418b83151392 0x23f443e8521066e) (w 0xad445b8911004e 0x1bc4de84ed09d2 0x5d215ac3af05a6 0x2332174c9c11e9e)) (q (w 0xe3404a42ff8cd2 0x1de438786ef130a 0x155461e87e10fae 0x38c0a4431f81ca) (w 0x20844e589850e12 0x144457387710ee6 0x2d43a58a9d04a6 0x10ec18f432b81ca)))) (q (q (q (w 0x26f4292832b0a3e 0xb3a19cc6691172 0x272c3798035038e 0x293c3b881091042) (w 0x94c4dc8e1306ae 0x10ec5bd874b153a 0x384c527403581ca 0x147c0ce8d8704a6)) (q (w 0xca41998035063e 0x13a407283390a4a 0x19a445c89bd09da 0x19a40c8885f056a) (w 0x94a0e3c2b505fe 0xad66858b4d0876 0xb741298c8d0ee9 0xad2167c51d0a96))) (q (q (w 0xbfe05a83270616 0xc2e334819110bd 0x21fa0e3c1c70a59 0x33cc334890703f2) (w 0xebc03786691742 0x28dc3ee803c83f3 0x1dc43b98777130a 0x1c9c0d0403d81d6)) (q (w 0x2243f0871515fe 0x15943a3840f0a3e 0xa7c1468253108e 0x241c0bf85490506) (w 0x20246d641a1862e 0x24ec3ee856d0a1a 0x2a6c3b78777089e 0x29cc18b81a119b2)))))) (q (q (q (q (q (w 0x241c15983af016a 0xd4418a81a08673 0x149419c803d06aa 0x217c48384ed09d2) (w 0x33cc1d7806f0cd2 0x1bc3348ba103f2 0x180454d41a1875e 0x33cc4de88a504a6)) (q (w 0x26e43048a9a83f3 0x9c0fc43ad84a6 0x2d41d681231152 0x229208bccf3022e) (w 0xcc406788a9004e 0x33e67980e5022e 0x2294300896710e5 0x48c1d64117804e))) (q (q (w 0x1d2c3ca803d016a 0x111c27684e90502 0xf408b88a8807b 0x13b4067844719e6) (w 0xcc4576403d89d2 0x71c0d089bd007a 0x2614071403d8a5a 0xcb43b88b791396)) (q (w 0x94c4dc851115ce 0x13a46c3874b153a 0xc5c07280b509da 0xc7a067c2b30e7e) (w 0x33c21d887f0a3e 0x33cc3348ba1120e 0x299449c40cf8b42 0x79c08a88f50e86)))) (q (q (q (w 0x17f416c858f062a 0x1bbc0f6851106a2 0xa5c14687790ece 0x147c286875b0fc2) (w 0x241c159843b0c06 0x29945394117865e 0x17f463781e71c26 0x2a74288876f1276)) (q (w 0x13b42748d870e96 0x45c0d0c32f0566 0x23c264887f11fe 0x246448388cd10be) (w 0x33cc2d080cf0cd2 0xbfa01ec03d038e 0x13b427480b5059e 0x860108390819f))) (q (q (w 0xbfc067851d1049 0x13b42748123016a 0xc5415a40cf8662 0x241c43f852101b2) (w 0x34040208a1c822f 0x181c6c38e130dc6 0x36c07581170c12 0x241c27684e9019e)) (q (w 0x19a445483310566 0xf60e38cf3007a 0x18845a6843d0e99 0x106198851d1a16) (w 0x8f201ec03d0a59 0x492067c7790dde 0xcc406c83510dfe 0x49628e83a8822f))))) (q (q (q (q (w 0xf720e3c36f072d 0x1a9c5a6883d04ba 0x7e6198851d0c1e 0x19a4129cac110fd) (w 0x1d9c01c83b28503 0x106c3f08bbd147a 0x10dc68582c71392 0x384c76d89b91866)) (q (w 0x2dac18b8331016a 0x78c18d8d7c856b 0x78e15989c918de 0x22e436d811510fd) (w 0x10c6828762859f 0xb3c021c33d0072 0x71e15981c706d2 0x71c16c8b270ebd))) (q (q (w 0xcc4159862b06d2 0x1d2c54e87ff16be 0x22e448382b503f2 0x13a4276803d0cd2) (w 0x10dc3f082c6838f 0xc5c70989b90582 0x152c5e042b5862a 0x25f43c9883d002e)) (q (w 0x78402187630ece 0x7e46c38889067a 0x120408b82c5056a 0x241c24881c701b6) (w 0x13a427686691172 0x10200bc2810662 0x10d462740419392 0x10447f8c2b133a)))) (q (q (q (w 0x18ac76d89b91866 0xcc415988b9120e 0x128a020c317011e 0x30b4016819509c6) (w 0x30ac2d58c4b17fa 0x23c2b4839f0612 0x29a40ea82cc805b 0x20f414187670dde)) (q (w 0x3b6c61986a7169a 0xb447f89c903c6 0x2dac05a8313062e 0xcc415988b9120e) (w 0x23fa021c08f0ad2 0xc54016804103c6 0x10c08b8313062e 0x217c00b88c3119a))) (q (q (w 0x22e423f84910502 0x13a4276803d0cd2 0xcbc4c9401789ce 0x102443f8827086a) (w 0x27441898a57063a 0x186c1d187d10be2 0x22a400b89190d76 0x5e510803d0cd2)) (q (w 0xd940dd85850bd9 0x38f45b882d111ea 0x1dc4016c9cb01ca 0xa84524404186a2) (w 0x30f42aa80670fc2 0x1bf461984370e9e 0x10418b8edb1372 0x241c3158ba3016a)))))))) (q (q (q (q (q (q (w 0x472021c0e51172 0x1a9c41e883b0e1e 0x21fc15e83551bea 0x3943158ba50252) (w 0xbec48c8043066a 0x22e43a58809002e 0x13b401e8669120e 0xcd40928a2109d2)) (q (w 0x5c17d89190086 0x13b401e8669119a 0x23fa021ca2109d2 0x10dc68589c9010a) (w 0xc5c76d89b91866 0x2d445c890713c2 0x9843938172823b 0x18341a08b4d107a))) (q (q (w 0x4a62908125844e 0x5fc6c3871710fe 0x21447f88b9120e 0x24645d1811d016a) (w 0xf4334801705f6 0x5ce51084e909da 0x18340b9851d05c1 0xbec48c8ba3023a)) (q (w 0x19a400b808511fe 0x288427484ed007a 0x241c70989e0823b 0x5ce51082fb1232) (w 0x147421b860b1a15 0x20e42908340832b 0x18342ca87f510fe 0x7941c7822b044e)))) (q (q (q (w 0x361c08e888902e6 0x2e8c04288ff032a 0x241c00b82fb1232 0x13b401e86691172) (w 0x10c42f8a2109d2 0x82021c669119a 0x272c5b882d11d4a 0x20f45fd8bda8043)) (q (w 0x265208ec7e10ff2 0x5c01e866905f6 0x8457a41739442 0x13a46c389b91c26) (w 0x317a010c0b509da 0xc7c20a843d0542 0xc5c37e874f10fe 0x18ac010851d064e))) (q (q (w 0xbec48c88b9120e 0x3940b980b5075e 0xf433480430616 0xffa0e3ca21002e) (w 0x23fc62f81f30bfe 0x148418f8125045a 0x5fc6c3871710fe 0x241c31584ed09d2)) (q (w 0xebc17d89191172 0x288418580e5016a 0x2d7c15c887e824b 0x49428e860f0d4e) (w 0x10c1858173038e 0x19a400b82fb1232 0x2daa00bca21007a 0xc5c3a6403d822e))))) (q (q (q (q (w 0x342c1938b4d087a 0x2d4010851d0c16 0x67c08186de8043 0x26da021c511007e) (w 0x1a3c48c4017802e 0x21b427789b6822f 0x1f4200bc669002e 0x1dac12b8451142e)) (q (w 0x49651084af06ea 0x84c108827914fd 0x5ce17882ed03de 0xff20cfc017122d) (w 0x368c13f84a1010e 0x12ec2c182f70d0a 0x27d420041c78ac6 0xe2430187d50cd6))) (q (q (w 0x242c45e81a10a1a 0x12620eac0271202 0x7540378521066e 0x111c33688df036a) (w 0x9c4808913119e 0x5c4408017033e 0x1434773832a80df 0x1ddc3f082a3047a)) (q (w 0x1c1c386870f1396 0x40443084310286 0x22043428da31682 0x22f445582f7038e) (w 0x12ec2c189131216 0x13b406581d59236 0x78633688df09d2 0x20645a9842d0c75)))) (q (q (q (w 0x7b421d86030ff2 0x23c47b88810342 0x7845d588610cd6 0x240448588bd03aa) (w 0x13b42748913004e 0x6862c1866d11be 0x218417b810f1155 0x1a6c367857b0d0a)) (q (w 0x1bc2c184bb0342 0x22f448589011226 0x5c2a4866d11be 0x28e2037c19f004e) (w 0x1ff421b851f167a 0x5e423b82471786 0x2614496823d090e 0x39415e806d1396))) (q (q (w 0x19ac47b8b6f1102 0x9c480890b117a 0x237c27684e9119e 0x22aa036c62b0cda) (w 0x4e443040cb8196 0x18ac557806d1756 0x1c5c094406d8b02 0xc540ca8d871372)) (q (w 0x13a406c8337062e 0x5fc440812989da 0x22f433681b511be 0x233c01389011216) (w 0xbdc065406d80da 0x16043158aaf0d0a 0x1b433688df0976 0x10443f985968197)))))) (q (q (q (w 0x8b412e88370af2 0x19ac62f89dd11ee 0xc5c18a80211392 0x30bc06c8337063e) (w 0xebc48588bd1102 0x1a6c07284ed09d2 0x237c06580271202 0x86036862b0cda)) (q (w 0x1fcc019828318bd 0xc544e489dd106e 0x15e444080d9062e 0x23dc55784e909da) (w 0x19ac342808f11be 0x845d588610cda 0x22f4480806d0976 0x9c037862b0b02))) (w 0xbc017033e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9408979020803848470743),(3,2040033),(4,9408979015306290323609),(6,14631420108),(7,74961407392141272873869353),(8,1135025313866244228),(11,968327252440162344),(12,227806659116024777021059047429),(13,4685909894467307167769),(14,138555176984648),(15,7261984144513478249273217291558953),(17,544758906216522944908151144581),(18,9482770506747238809640),(19,2040039),(20,1134991228535971977),(21,15348073915430404825105),(22,69291141344009564150183887721757736985),(23,999917878961709188),(24,8523395679382079217814),(26,84566322259472694372942767886255173111950324193812505),(27,841840031871594702192673103892),(29,6004321182255329175322427245592617),(30,38386973828471077174960181),(31,10551960982613777399815),(32,42041866000992461397572031498422648857),(33,3568508533570152864880517755315958945715265540),(34,4650042971224365591230644622627169906027044905),(35,7674638256168252833927),(36,841831266642862133021270769670),(37,7933005276386017091719),(38,30528513261094473681895444),(39,13825794191),(41,3726625148993387438100),(42,77077913362524162047418521),(43,569517405213601089508321861672),(47,15348019869485292093447),(48,1416241616946047097328128825200651091870687252),(50,70125999554385140944257157),(58,80274080735272),(59,84121834545192),(60,631414709962808406561548083348),(61,1148544913673740489),(63,435580207154340537261977561919741984030724),(64,130880867070920388507852825),(65,84122438541352),(66,1040449723704746024),(67,110510113595432),(68,84122371432488),(70,110510650499112),(71,110511187370024),(72,3726625148993387438105),(74,1261054628464893974),(75,1207024624592855044),(77,101717106819096),(80,1013422626637553797),(82,1040455223679312073),(83,1144050651304001589),(84,557138910629564697202163515527),(86,3568538506166218326058950428907607129158000660),(87,14093884491596093440031),(90,34088820318228),(94,13208377720164351336521),(97,13208377720165357707305),(99,12544200348019135275027),(100,572024229395660831),(103,238047824551956),(104,42374030995879101583064096006571499560),(107,1002834193910409017964586123268),(108,572010483016966175),(111,122406174453913957079072772),(113,102770058244427991996243973),(115,1071983720276877513),(119,532374972757682964120619630737),(120,64987622022585859697745960),(123,7969952819276588228761),(124,16107872368),(125,7969952819826344042629),(126,7822104116319625445429),(127,954848892909838389),(131,185596552041516749444097203553291659402414202972184607),(134,76472121976357778191696012),(135,21103786607845173868512730656763453465),(136,1135030266232471759),(137,3800466178930859647044),(139,1144050651303944221),(140,8523409190181364228249),(142,1945624864925425743),(143,7969700589106730508421),(144,3136225745947647672349),(145,4685981931720245878804),(146,631424382328681600865206345885),(148,172881056756109267229115274790503453024284),(150,8301940157310250983464),(154,4169419054460849954845),(155,1135023658021330969),(157,69124886313603875675416192000958308393),(162,1441214006856769553),(165,9445881507353758081184),(166,8117414155484079988869),(167,38387564191842029642637353),(168,76170739305865938347663401),(169,9335137996365679403184),(170,8302034753246343667857),(172,77380144848942020676681768),(174,74961592138863465479716936),(177,534855083523314630902953484420),(180,250093207781356225953725227025),(185,42540448193913255228372542967554162728),(186,1657386792662081553),(187,347130056125328553927908776856918005301393),(189,74960116002953724585811990),(190,8486403063658440163395),(192,3726548580652896616489),(195,123709488226505),(196,5192923313017946177983409226416136),(198,15385156547615750807578),(199,31133566480215799031472148),(200,74961333821382844891734056),(202,4685936918815461417022),(204,11437229052819035906075),(209,64986515033277358788378664),(216,10773348923201055662084),(217,77380403053824954267336861),(218,1135023664799686749),(219,6490650879656382500862965567242244),(220,77379554481080116186423441),(222,51510160965148391471071185977613787161),(223,628946084324630586615332479116),(224,4685981958108659204143),(226,3726625135248686653445),(227,77078208483402245138210856),(230,9335137992517187469517),(231,95118829854760),(232,125905155432488),(233,119687567112829833253822501),(235,9445746394416463192209),(237,270246217769017364),(239,5030572426814613989120105539313717),(244,727993370600644480115839131673),(245,1416251146015577951321759936586684650110525460),(246,4828427140117550644139780800386148337126277151),(248,1148554259388358860),(249,127005875298344),(250,127004801294376),(251,1044962119425319062),(253,4169459613248996679725),(254,1035932928863944745),(255,8523251547150365147176),(256,1116994424627699753),(257,419245490406791950403391823703690264518660),(258,34155954870281757134102548),(259,1139547061073059940),(260,8523368657783106977924),(261,4169428061660104695839),(262,12987016787981905813535),(264,101716705206312),(266,279806488844215496011892146204),(267,101716704960552),(268,128105521225768),(269,6789194543930004275240),(270,628946084029577262529404018841),(271,8560081975006121230376),(272,75264524430411644328280104),(273,1657456617690325089),(274,8560118002695910260745),(276,72845750562080487002808360),(279,1806001728584532012),(283,9408875425917187055816),(284,1085469776657268776),(287,1657386790648520749),(289,4132561606655657517102),(290,1040450275608043655),(292,31058091872988832152401219494363735365369504915460),(294,508960090515537937),(295,105016045478050),(296,1139547060267884750),(297,9150157064445549256729),(299,631415616694129672019758039197),(300,9445872500154771898583),(306,4706051405135639287200120034238609),(307,8523364150336397279385),(308,1612464595372122159),(309,1148538315999994006),(310,130870278536229392593764366),(311,31133566480219647456485417),(312,7933005276387560652953),(313,62871743399174749788635270),(314,8302034751047588880529),(315,69521167556555819269013545),(316,1144045712428351662),(317,76775645059170552631640265),(318,113262516625542),(323,626470506219336878835113705648),(324,14610330271413866733609),(325,569517707998534876020811677844),(327,1117016417613045964),(328,72846304000439192561197189),(329,1783483730783207455),(330,8458398706495535794414776148729881),(334,1481734860644581396),(337,1387155418434150425),(338,2821381865609468521241940515221413378556854417),(339,97318390079528),(340,132503030833192),(341,132503030603816),(342,13577871053491706396720),(343,1080961229026328617),(344,2039908),(348,7768776934845196772956357292974105),(349,4685927890723740713001),(351,10323037385190202501307625255202574572624629907476),(353,184667377609375761),(357,1135044005496021045),(362,16913473632),(363,3579082728199984422941),(365,5192923331156999191128809966010528),(366,6490685544094578573011241157541941),(367,16711598134),(369,5172640919135090053105432059650231),(370,29319144656563433552125969),(372,508967237542461457),(373,2039892),(377,65289926868101759647424537),(378,101717107744808),(379,136901614297128),(381,77078356138419626899161245),(382,136901614051368),(383,172882219891452808143875012748716827648020),(384,1116994424628510773),(385,1116994422614433833),(386,16712073328),(387,1072094461326869549436589277206),(388,8523427204579470811176),(390,126035017979635242799349786),(391,572017631386066966),(392,1148557008301646025),(400,860291444220592181),(401,31133566403653505653219348),(403,4685896367176086364180),(405,153825243944835673332947835660829995556889),(412,835857084840086867208604293721145282274284216552664751610208842932244),(413,1720444883153936415),(416,4259615213976105121872004117032728697103548447),(417,628943061603883831368224251945),(418,1121514518138511513),(419,2040022),(420,17047216301),(423,1030000268751009668307635052585),(425,13578244852260778000429),(429,4685968444013859799102),(430,707149264137011332),(431,1022572628404580881875769827342),(432,8560262138234951213137),(433,247727118644125721),(440,1441214007326711853),(441,7261909813400476280563777573339208),(443,16711942240),(444,77077544396111992436891801),(447,34155733401263732783611912),(448,1026937276696404100),(449,2039904),(451,4169419053360532922393),(453,1032474032692810695355735900166),(454,31060478331787853088125497008949655189886819557385),(457,3726571094802541256709),(458,534855083523314630902953484438),(460,38085258954455229361668140),(462,1477290084083990536),(464,32705069130762810877915055136893758455988162691138),(465,77380661434344975730393245),(469,13134590742771008184397),(475,11474338740137988890665),(476,226506979115049),(478,3166850113202627131669033295454389267786342420),(479,123709689569481),(480,1657386792527863825),(481,77380661330763833635692744),(482,1148545463832207567),(483,9408924968811555791005),(484,262463237929012188375112933380),(486,2031829),(487,15938558898967048405054),(488,596752993362621062023832731781),(489,8560226109437931724809),(490,69823399006939383589814312),(496,15053020595190753755202),(500,3726683702385613094917),(501,4685896367175616405524),(503,6896712543703496560643748416135188),(505,279807395833728110513388732462),(506,65289927183388373549121576),(507,7933059331129169125523),(513,574474001996506921287833665669),(514,6896712543703496560642099014705177),(516,9445881516151260446895),(517,15385021453372368724041),(523,9408961006404734492712),(524,11807303344999421419545),(526,382836208453279769),(527,911158024610646750848495255580),(528,7933005284632488460420),(529,103915594154037),(530,8855121764102300934165),(531,5030569956677744749795134334468149),(532,631425893449107672498221351069),(533,7637744768020833730696),(536,1134990674685763605),(537,2676405244246179578295527960539914060791160968),(540,38387564200851426041471007),(549,1657386792661884945),(551,279808000370424893023302664236),(554,72845344589564887233036424),(555,1148536116775346377),(556,18610672720312785016853357644136726537),(557,2031830),(561,631425893485933593454875787421),(564,9372062933833113575444),(566,1148557008301646014),(569,213),(572,77380144817418472820965416),(573,1157548813722370198),(574,15384998935372755279892),(577,8377170021391663199715618162876519),(582,1148557009375518910),(585,96722330359103527628120095),(586,28320028682343657189770624113516424199377566875652),(587,4685981958108659228710),(589,31133566511757490439618580),(590,9150157079841933631536),(591,69521536649081426923864264),(608,1396254426641375270),(609,314470925933356883129806749727),(611,9408979012007419896009),(612,9408879927316784029736),(613,262464748901864310168371920935),(614,10330559527381406785553),(615,1720444884227964975),(616,38387195256953955764576297),(619,1022603762376758858507896021054),(621,76473450434700800018800841),(622,1265573625080651793),(623,999917328065290387),(624,1148557009375445055),(626,65969835572562788519445135619644628998),(629,945894396844847822923050573907),(632,1585320400316342301),(635,5192928284428313656703392140247197),(636,77380144799410672119767247),(637,911172231297010827590720405612),(638,255046176606008894308208680980),(639,337599989490963278019469639706959309504553),(640,1040455223410811033),(641,99136086636484343516962823),(644,462835196440499537138417886210280858468358),(645,66498484090637877402304657),(648,14906410425567597281333),(649,119688342092277903713206338),(651,1040457421292879912),(652,77078356115907128467931293),(653,1139543211977056444),(657,4685981958108659228713),(661,3800358072196891090951),(664,9150584977884982599752),(666,1117010915356762244),(669,15237582624166085378086),(672,68010268698601747129802897),(673,4169401060405117698065),(675,77078356169959121633337548),(684,1121514518138265747),(685,42041865998561317367248743642151657513),(690,3925084980185476497829640486501333848859983903),(691,77077913344507014826090704),(692,132506789158952),(693,9408879927867479810249),(698,111225861386503995550933033),(699,1148519072331563158),(703,111225344864158031410495525),(705,136904835670056),(707,508960090381336593),(710,128108608659496),(711,128108474212392),(712,132506789404712),(713,128108608430120),(717,126034243351505880654192681),(719,89464311009554755215458329),(728,1945624864522723390),(730,72846303851798961427906600),(732,968374536339922984),(737,6715317451105015078933),(747,4021840609816753848364),(750,38386863039906499495591956),(751,1040449724912705683),(752,9372026980913873535142),(756,1639371844329504812),(757,1639370194458083372),(764,6896712543703496560642099014475796),(766,1396146124611698719),(777,1121514518205350023),(781,1148557009375387855),(784,4685936917164583174191),(788,1013428127551529110),(790,9150233641035196235838),(819,11363649242107861958661),(826,1396198906136027189),(839,1116962533086240797),(846,30527332525343722908581896),(850,1032519373351505834276999733268),(852,1387155418165714973),(867,572010482547023901),(875,1769950938648330244),(876,15385071001762416197637),(877,1787965337157812228),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(883,15384967400829044949012),(886,122106193763037307189305397),(887,3547445),(889,8194856082979735404881305390972934),(891,3318025),(893,3481873),(894,1769972931565568044),(896,15385071001762416369684),(902,3514649),(903,3547417),(905,402943173855401091906987157937316591640612),(909,3416349),(911,3514653),(912,3547421),(913,3383583),(915,3547423),(916,3252517),(919,3252519),(926,3547433),(927,3136225748696426758169),(929,1783483730447679532),(933,14942340130748496445506),(938,2287666510257906286612),(941,4169459609949992255536),(947,3547447),(949,1148536666665377993),(950,13134568224770857803817),(956,3547457),(957,487302628465916385529830490323858858819628),(958,1148557009174143198),(959,194065480204308),(963,3318087),(964,3318109),(969,3481929),(970,14906410433264648798261),(972,101167351906343),(975,15385039458423552778281),(976,8892371098750474723463),(977,138548934582325),(978,51177427936563469212387987540404125700),(980,435612607228813711523005747352084238467078),(982,4685896366076104794132),(983,7748722306208515335563014614532116),(991,262470492295739760873408970758),(993,1148550411634614491),(997,9335137992517186986129),(998,15975119085003753037832),(1000,136354073264332),(1006,3514721),(1011,1396146124611641369),(1012,3481957),(1015,65289410679057909577621637),(1017,3449191),(1018,3481959),(1033,3481969),(1034,1441221703438344221),(1040,14647012049144898576388),(1043,1153061707239080118),(1044,139650191056927),(1047,9408924968811891458255),(1055,725163654659670032),(1074,11363649245956488470569),(1075,1022569606016082725675769102377),(1092,15089819494550180372486),(1100,1117002668414541833),(1117,136349240836228),(1121,119307279974472),(1158,68010194893611054185111712),(1168,93997782959226897801060393),(1169,15200572009439448866836),(1171,1720444882952806462),(1174,3416421),(1181,3383607),(1182,1607818055877165076),(1183,3136225745947647483926),(1184,1148541614534877382),(1185,5192928284428129117191315299475606),(1187,14093884496544566927422),(1188,66498963579883003948712076),(1191,1860056471401062422),(1195,3383679),(1202,1612349146651205702),(1204,1589911423063810096),(1207,27807507699143586152136724),(1215,8302025743298712903840),(1217,15385039471619370197028),(1218,3416405),(1224,68010268698602296885616785),(1232,1720444884831944759),(1235,1040449724912951449),(1238,1121514518004293785),(1239,11363577185613537116185),(1240,10920981453922841731110),(1242,16980574292),(1243,2072660),(1244,262470492037476332793191841836),(1246,107),(1248,175929444253713),(1249,1720444882952609847),(1251,1148541614467506329),(1252,314470321470415540720478142508),(1253,3416373),(1256,9445872508949925167261),(1257,2793781),(1259,25692699239112873404039188),(1260,3394583755664736288773),(1262,1720444884026662943),(1265,1148522920622260386),(1267,572024230267830320),(1269,3579082728199984545812),(1270,3514709),(1271,725163659088871452),(1274,3383655),(1275,1720444883154198590),(1279,2150098843603716459575852614696964),(1283,16711843924),(1286,102762421323924269040902169),(1288,77078356133924276428005582),(1289,9445854494551147217049),(1290,4169419057209629024276),(1292,64987179116064012466552977),(1293,1396185707164614694),(1296,163),(1297,34155880916661281571020838),(1298,7969822186296669437973),(1299,7969822186295728988181),(1302,13023838211936069525533),(1305,9408961006403728113817),(1306,175930383663135),(1307,3449161),(1309,3579082725450735730696),(1313,3579082725450735714312),(1314,3449129),(1315,1387141674270367780),(1317,12101528027100852330564),(1319,270242367599198228),(1323,1139514621251829917),(1327,15385071001765033975876),(1330,14647097636781151133702),(1331,10920927384338698674214),(1332,1396185707164639270),(1333,16711352344),(1338,1585329197751697481),(1341,3481897),(1343,9445818464106941358256),(1346,34155733486834873408847880),(1347,12101424440460527869977),(1348,508960090515554321),(1349,12544240884268099321929),(1350,228700096462856),(1352,1531274456545517588),(1354,8412616117598292582454),(1355,1771072098453726330888),(1360,4169450602750603296816),(1361,4169401060404648001544),(1363,34155881083315910609543238),(1365,10920801280799883444249),(1366,4685981958111477760031),(1367,141303955308656),(1368,16711745608),(1369,17047691390),(1370,153940822007828),(1375,11363577184513824161817),(1376,4685855830930679390233),(1377,2695449),(1379,250089580561121479450496778260),(1383,3579082725447514095624),(1386,9798992004),(1387,1720444882952634419),(1389,12544222866021097775177),(1391,16913473636),(1392,2629913),(1393,1612349146651058246),(1394,9372026980913873797318),(1395,279249566853939220),(1399,1157562006184059030),(1402,27917795388),(1404,16980574308),(1405,84627943648308485461057558),(1407,39881383643390443131807643919503704200),(1410,12101424440460393521157),(1411,38387564232372776082063408),(1414,1013430327178879174),(1415,972895730301067411),(1416,1117010917370028164),(1418,77380661294731738014490807),(1421,1265562078530797588),(1423,3394583752915957219336),(1437,7969822190145161576581),(1438,14647043593583743614985),(1440,999917328266616985),(1441,8855473099851636269140),(1443,12101573059248096747537),(1446,572017632124321840),(1448,1013430327178879126),(1449,1612349146651205670),(1452,76775054668777454925627542),(1454,13577375657532561612848),(1455,2072676),(1461,571990141716307988),(1463,1135032463845400645),(1465,2150190453584585897409895756611588),(1467,693309292636407484270724194324),(1468,14647012062339038109700),(1471,1585320401255964703),(1473,175929444237353),(1476,212945636025492529259076435972),(1478,572010485097603134),(1479,8043748802220925706402),(1480,1396149973036507155),(1481,1531277205727518788),(1484,1261054626988498963),(1485,38386973864503724162400276),(1487,27808430076882417189330964),(1489,16644038719),(1490,136347965464671),(1492,572010484359102495),(1494,886440029462153668466744107109),(1498,1585329197751640141),(1500,1261048030589820950),(1501,11437553313092724842521),(1502,13023973324872827199510),(1505,33853944744784538091667500),(1506,314466089898014505589604278294),(1508,63171059984759941667151894),(1510,3579082725447514112020),(1514,163420175329391131706479656964),(1516,812187196989031197201966637124),(1518,1603340847884836932),(1519,214020291254243630300654520572190951052600703864324100),(1520,12987079838376689000521),(1521,968375087236694163),(1525,1071984270166909129),(1526,1148550411634532553),(1529,99140108531082375989485576),(1535,175925014814737),(1537,1441221703438245905),(1540,1819512527466668073),(1543,572024229194088508),(1544,972895730502393991),(1547,13208332681418425835527),(1550,279245718563225617),(1552,1139547059999326365),(1559,139654888955999),(1561,122408425186410819356295234),(1562,77078356066364783855329440),(1563,68010194893611054184792209),(1564,122060220317767),(1565,5699991000398908616757949638287385),(1568,1040450275608019079),(1569,4685743240939995267094),(1570,34156139337734042524713008),(1571,8560262142083443769477),(1573,574473094970082794893887996036),(1578,3579091739247865643028),(1579,1080995317645164735),(1581,8191327264457543311495),(1583,572017632325533727),(1591,1396172513025081391),(1595,1148538315999994054),(1596,1148550411634417862),(1599,122608969900183),(1601,12986944728738600427537),(1609,1117003217700716560),(1613,65288783381671362860032133),(1618,13208377720165357969481),(1619,14093884491596093440062),(1620,14093884491596093464607),(1621,4169459609949858037808),(1622,30528956027997586645917716),(1630,14093884491595489370191),(1637,12544240884268099248148),(1638,1603340847884836900),(1642,3394583752915957235732),(1644,175925551824927),(1654,1387155418031472669),(1657,67),(1660,118761685901462),(1664,279256165937201174),(1665,175926021529617),(1668,122608030015634),(1675,1396185707164614678),(1676,1396185707164639254),(1677,15385134050509878386741),(1678,1139534415481462938),(1683,1657386792661942313),(1684,62871706577752443885592712),(1685,72845344589573134576918664),(1694,1441214007326769193),(1700,101167351906367),(1702,1040449724912705686),(1707,986374640124461203),(1716,175929444237357),(1717,4685981954812741410833),(1720,1585336894333091871),(1723,38386973855492675073204244),(1729,1585320401322975249),(1735,594282856124500891624589729940),(1738,175930383761439),(1741,13134545706772720951337),(1745,77682892722613245707739286),(1755,7464206541841843005539712053641282),(1762,1116979029519540358),(1766,2576140873485644109582157144866869),(1778,999917878961954963),(1779,11363649242107862130708),(1792,7969822190145161552008),(1804,2576128492272046993798198600974340),(1805,70125630574459423940616337),(1806,107598198429891477224464425),(1811,1567305453124837404),(1815,33249260523574189116170278),(1817,15384967400829514850329),(1820,12544240880419607224340),(1822,126034243319974085320417305),(1829,462799306878925532512718438117670727499780),(1839,262474118076930293647676858374),(1842,314468810091802611547632033836),(1846,1013431976378949785),(1847,58488607957887477777472231329696858156),(1850,544759509646401568347849367685),(1852,10921224654903010828329),(1855,435579043897361968613270922093486078681105),(1862,262472305979671133941301526556),(1869,3300664114626740771555920539435111211285495812),(1871,11363649242107258052628),(1874,1387164214124453908),(1880,262474118076966323544475885574),(1882,1387137825308483604),(1901,1819512527668027438),(1918,1387164214124494893),(1925,14093884496544566591535),(1928,2576170584953502760916402861260828),(1936,2039838),(1939,52),(1945,1824030971037630470),(1947,1117016417478754461),(1948,1117016417277452433),(1965,13208377720165357772847),(1990,1585329197751697425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x860e1893d1b35 0x1f82019cb150d09 0x253c491406d8f9a 0x1be45481010566) (w 0x32e14d84471751 0x4e6466809116bd 0x241c48c8ba305fd 0x39427684e91172)) (q (w 0x5e648883cd11ba 0xd3c17686af0d49 0xafc080810b1152 0x2d7c50a8317062a) (w 0x241c287817910fe 0x13b409e83031172 0x245c1e688dd01ca 0x5e648884e7002e))) (q (q (w 0xc5c18a82bf10fd 0x2d7c2558a150202 0x39427688b9120e 0xf3446e8139073e) (w 0x5c48888ff122e 0x3b6c527417982f2 0x1d2c1958333033a 0x21fc0cec0e50a3e)) (q (w 0x22e44838179033f 0xf3446e84ed09d2 0x5e600b89110536 0x68651082fb08c5) (w 0x2b5c4eb83d30d39 0x3940e182b9124e 0x211c2358b5f066e 0xe7c0728337183a)))) (q (q (q (w 0x21fc0d089190b66 0x24645d288ff0272 0x13bc43681790342 0x245c1e688dd0272) (w 0x10ec1954179802e 0xafc22783c90eb6 0x28540e28317062a 0x2d7c0eac29b01ca)) (q (w 0x21fc48888b9120e 0x237448b84ed09d2 0x67c00b83cd02f2 0x22e448389110536) (w 0x237427684e9002e 0x2043a1419f879a 0x317c4ee8285107a 0x36418b83151392))) (q (q (w 0x13b40d0891910fe 0x21b448388b909d2 0x23740bc813909de 0x67c00b8917079a) (w 0x5e64db89168103 0x4ec1bf80590089 0x23342a484910386 0x217c0bc848116be)) (q (w 0x244448b80170102 0x7860298b5e833f 0x5c466819f122e 0x203c1e0419f82f2) (w 0x1db40d2892d108e 0x24442be85e31b1e 0x211c2878a8883c7 0x7c4454850b065e))))) (q (q (q (q (w 0x1a6425186d1134e 0x15240c0831303c6 0x12f41cf89110536 0x5c069848110fe) (w 0x2d7c0bc84ef10da 0x245c0cf808110be 0x33641a741e389ce 0x22a20f2c29b0ee2)) (q (w 0x379c15981ef934e 0x2d7c48381e51396 0x21fc0fcc91111fe 0x245c00b819f03c6) (w 0x78e47f808110be 0x355c0f8840f0a89 0x14d456a84a71786 0x1f418983170a16))) (q (q (w 0x1e7c423876d00e6 0x3c172892d008a 0x22e42a484910276 0x245c5af88cd01a6) (w 0x2f24623400f8c56 0x269c56a81011152 0xe7c2ef82450952 0x16cc2908337097a)) (q (w 0x3c0d0891910fe 0x245c00b84e70902 0x13b4274808110be 0x3e0bc84ef10da) (w 0x245c00b81e11199 0x3532022c00f02f2 0x148457c89a700de 0x1140d0891910fe)))) (q (q (q (w 0x245c00b81e3001e 0x13bc436808110be 0x3a6a007c8ff02f2 0x1fb418b83150e7a) (w 0x11614d8d9b0302 0x1d6a037c1a51431 0x93418b8315089e 0x143c0778847089a)) (q (w 0x12f445c84a70952 0x28840bb40739442 0x22a4098807280fb 0x13b4274829b0416) (w 0x3c0bc84ef10da 0x217c0cf80171222 0x9ba039c87f0102 0x19c445488f5065e))) (q (q (w 0x241c094891905f6 0x13bc43689171172 0x3c00b807302f2 0x12a2094c87f1442) (w 0x211c0a6853501de 0xc544e48c5f0532 0x22e406c8313062e 0x68443f8a211232)) (q (w 0x124409488cd1186 0x217c48b801709ce 0x21b427684e90102 0x1cc007817909de) (w 0x12fc17c8394801f 0x240c065887a80e7 0x9c33489008103 0x3a0bbc00f0253)))))) (q (q (q (q (q (w 0x242c022418185d6 0x39d400840459226 0x21240d2802902c2 0x233c2ac823705ca) (w 0xa625f80d3004e 0x3ac06d804515bd 0x1ca022ccf30902 0x82c44140738262)) (q (w 0x1163348044833f 0x220414d819d03a9 0x15920cec8bd137a 0xba440b83330fba) (w 0xc54226844f1a4e 0x69450a8849062e 0x67443080731102 0x13b427488bd1156))) (q (q (w 0x19a4022818f137a 0xccc1948034808b 0x2b7a01ac43b0656 0x1161828669008a) (w 0x764377811d1371 0x71454b8e2f0406 0x1a9a08ec9c90386 0xd2c6198701106a)) (q (w 0x4741428c090486 0x18418b83151392 0x19a40da40618386 0x60423f8045023b) (w 0x1160bb800f002e 0x70c19186650099 0x1643808a8c833b 0xd9420683d90bc6)))) (q (q (q (w 0x14f4006809d033a 0x171c23580330ed6 0x22ac557891b1092 0x18416188cf003a) (w 0x10c44308151031e 0x70c33488bd1216 0x18ac27382b10afa 0x7627684e908fe)) (q (w 0x36462f82bb1b99 0x69442488810532 0x33cc26888ab00e6 0x2dbc014819c80c3) (w 0x23dc030891b09ce 0x1302014c4e909da 0xbe445581dd1242 0x18448d80291466))) (q (q (w 0x74334866b11ee 0x11fc08e84ed09d2 0x3c0bb80450302 0x5e1c1800f802e) (w 0x133200ecae11469 0x19d426b402989ba 0x1b7a022c3311276 0x20f437987671722)) (q (w 0x188465381e70ea2 0xcc424b804507d2 0x3a32030c5790566 0x1dbc249411d87f2) (w 0x1cc24189ef034a 0x148c450813105f2 0xf620bbc4bf02fe 0x2c13b4181956a))))) (q (q (q (q (w 0x380456a41b5804e 0x71604787ef0096 0x5c48b80171369 0xd94719877083ab) (w 0x62c14c840d069a 0x75c18982db108e 0xcdc4e885f108c2 0x96427c887f0fa2)) (q (w 0x4e20c5c6c910be 0x4e642f818b096a 0x23d446682950055 0x211c11c847902b2) (w 0x17c423081d7063a 0x96427c87d113a2 0x34aa015ca210d92 0x6a4155828f156a))) (q (q (w 0x39426688470f96 0xda461d815990be 0x12d4466867111ea 0x217c36481390056) (w 0xa6c20f80ae8273 0x379c20f8ad68317 0x255c4e5881316be 0x28d43b787710eea)) (q (w 0x5fc45c887f066e 0x244414d885f01ca 0x3c47681d50272 0x2dda0ebc01709ce) (w 0x2d3441e82830e1e 0x15bc04e850f194e 0x30dc24f8f390fa2 0x180401488470352)))) (q (q (q (w 0x78646680e50b16 0x17845728c7f03ed 0x10a0f1c1f30b1a 0x1ed40e587790e4e) (w 0x23d41b48e39009a 0x13d423a84d903c6 0xc9c1f686ed0f12 0x23b42878537051e)) (q (w 0x39445c8907001e 0x233419b89110d36 0x10e00b8ac11152 0x2d441c28101158d) (w 0x15bc0068435161a 0x2d1a026c1a904ea 0x1320e5c4cd1586 0x72c42381a9186e))) (q (q (w 0x10c33888f506d2 0x5fc46681e111fe 0x21fc19b81d701ca 0x217c0ea81391222) (w 0x5c273800f11da 0x211c0d48d28809b 0xefc141829f1926 0x143c299828f169a)) (q (w 0xfc41fc863883c3 0x135429788131d1a 0xa7c51a8b4d0eea 0x139c0f08541108e) (w 0x5fc45c890711da 0x164c5f541e3866e 0x78c2ff860111fe 0x4e4488887f009a))))))) (q (q (q (q (q (q (w 0x139c00788ed03aa 0x81a026c1d7002e 0xc4c41a8699052a 0x157443f87ad015e) (w 0x23fc072850f051e 0x251a0f1c4b5119a 0x255c24381f18cba 0x5243838705130a)) (q (w 0x4145bc8b3d06d6 0x24fc0e080b50e86 0x39415983310246 0x2a404c8ad48383) (w 0x107a054c1a90856 0x28d45a687751026 0x1d405441f7866e 0x52438783ce8153))) (q (q (w 0x30426f8b3d070a 0x2fc04e800c8183 0x1d40d48f390152 0x1c3c0f4853a8407) (w 0xfe43198819101a 0x80c26982151d1a 0x1f243968e270182 0xa3411786fd0e86)) (q (w 0x22a40fb8283052e 0x21fc19b8ac1016a 0x1804014884703c6 0x5fc45c890711fe) (w 0x4e4488885f01ca 0x23340eb84e703aa 0x3c476804d096a 0x40423d4029802e)))) (q (q (q (w 0x137c054828315ce 0x3ce42b987d1074a 0x1407e40a98352 0xf8c03a810d04e6) (w 0x9f405d4005813a 0x2f8c13982f1042e 0x274002800b0266 0x217c79c80a907c6)) (q (w 0x50a002c1a903e6 0x1e3c36c870f1042 0x389c5ec83f30f2e 0x1bf43a187c90f0a) (w 0x85414b828d045e 0x26142848e3c8017 0x182408481031396 0x28d40fb8ae70ee2))) (q (q (w 0x19c447a83690016 0x22e4483849109a6 0x2d40bf858b119a 0x21fc48880e5066e) (w 0x4e402684b50052 0x139c00788ed10be 0x1332005c01703aa 0x14423829f003a)) (q (w 0x2b0402188a90016 0x2334014887f066e 0x24440eb804d096a 0x3c47684e70272) (w 0x754072847f02fe 0x5c48b801710be 0x2e3388916800b 0x2334048801d91ea))))) (q (q (q (q (w 0x10e17d89168053 0x288442f841d1152 0x10d42c58bd8809b 0x15cc21487851c4e) (w 0x2cf40d486d70f8e 0x2e64423806300ba 0x1c1c3c781cb0312 0x23d434a829506d2)) (q (w 0x146433886bd119a 0x5fc45c8491098e 0x244429c885f01ca 0x1448c887f009a) (w 0x139c00788ed03aa 0x5c48b8a21002e 0x1362878c0e800b 0xb6c2b88461051d))) (q (q (w 0x69c48b80758d92 0x23b400280a98972 0x2ee00b84e7001e 0x2c3c02c839d1199) (w 0x4340b0806f03be 0x1dcc0698481146e 0x143c0d38d3d0bba 0x14d448c887f066e)) (q (w 0x2374147809d0142 0x139c0dc86cd0ce6 0x3c47685390972 0x2ec488829b000a) (w 0xabc02340c1802e 0x34246e28233046a 0xc4c0c98197019a 0x139c00281a70182)))) (q (q (q (w 0x2742998f390176 0x5c00788ed051e 0x175c2bc8d1a808f 0x85427d84750d0e) (w 0x1145838835101a 0x23fc30080af0c42 0x386c2d18315119a 0x1442ee81230566)) (q (w 0x22a414182190422 0x2fc05b827301a6 0x2240b3816107ea 0x6fc33988dd008e) (w 0x6e479c809d0d9a 0x12e40bf88b9120e 0x14cc29b850f034e 0x246443f833707da))) (q (q (w 0x14d405d89110a72 0x23b4273828f0142 0x11e00b8005001e 0xb241868a6503a5) (w 0x2d7a028c9cb0bba 0xc5c18a8eb11362 0x13644d0803f00a2 0x19cc74688dd0d0e)) (q (w 0xfb40bf88b9120e 0x181c3048771051e 0x18043b98a450e46 0x255c56b829f169a) (w 0x11c4238d030ede 0x2ec488887f066e 0x23b429c89190a1e 0x5c48b8017001e)))))) (q (q (q (q (q (w 0x4f404d8162807f 0x255c78889a080a3 0xd545a6876f0c0e 0xa7c01f80511152) (w 0x28419b8047108e 0x14e4147891907da 0x5fc45c89070a1e 0x1443f81a70972)) (q (w 0x2ec488800f11da 0x326c017403f802e 0x69c25c8e6d0402 0x4640188470808f) (w 0x19d459d40c18262 0x28406082011152 0x204c0c588ff005e 0x1dbc3ba893b12ae))) (q (q (w 0xcdc02388471a06 0x244443f817f1172 0x69c01f856f0176 0x5c47680050972) (w 0x245a023c4e7001e 0x11c060c919186a 0x23b400284b9034e 0x11e273800f002e)) (q (w 0x1ca4152857d0361 0x63452387430376 0x96c3af82971396 0xc4c52b8d191886) (w 0x3d408f814d0202 0x5ac454802f0026 0x3ce40448d1d07ea 0x15bc48889071322)))) (q (q (q (w 0x15c434d86cd0ce6 0x33651084b9034e 0x26c0988b3b00a1 0x14bc08e4051827a) (w 0x1804057863909aa 0xc405084708137 0x243404d88ff005e 0x204c68c8101094a)) (q (w 0x1dbc3ba893b12ae 0x334423829f06aa 0x5fc45c8907066e 0x10d405d891110fe) (w 0x22a4273803f0ade 0x12e40d3804700a2 0x5c002800f11da 0x1425c81a70182))) (q (q (w 0x3c00b88ed09ce 0xbe1a48320800b 0xc64287853908d1 0xc6436885f01ba) (w 0x12b425a802911b9 0x5c42f800f11da 0x96427c800c807f 0x245c023c6c9039a)) (q (w 0x14018803f0137 0x139c00b800f11da 0x14018809a807f 0x139c00b800f11da) (w 0xb43b88d948137 0x102016c319122e 0xb448c846d064a 0x2374466891710fe))))) (q (q (q (q (w 0xfc04d84ad096a 0x14436885f0632 0xb600b800f11da 0x3c2c4dc8ea515f1) (w 0x13cc39f82a30cbe 0x255c4e5867311ba 0x1dbc3b884d50a5e 0x21fc19b8d950f5a)) (q (w 0x37418c88b9120e 0x2444002886d10be 0x5c48b8017005a 0x2d7c71e8af4805b) (w 0x11b446e88cd064a 0x245c18c8673098e 0x139c42f802d1232 0x14436800f11da))) (q (q (w 0x70c57c402d802e 0xfe42382990eaa 0x195404dc2830241 0x2ee0b982791152) (w 0x167409085b91151 0x164432c864f0506 0x2ee2f884a90176 0x306080813102f5)) (q (w 0x30405d80e9007d 0xcdc211802f136e 0x6ac2b0887f0a36 0x1d43648537051e) (w 0x12e44368319008e 0x143c1f5402f8d36 0x26d201fc87f066e 0x39b4454404781d2)))) (q (q (q (w 0xfe01f831916d6 0xb4002886d008e 0x245c007801711da 0x1f0c11b4005802e) (w 0x20bc2338461001a 0x10bc62b40478ace 0x1df423689410012 0x245c25c80470a72)) (q (w 0x23b401680051232 0x16273800f002e 0x1c1c3c78bf30281 0x229c560887c801f) (w 0x26bc2cf88c0802f 0xb60ee8223037a 0x11e25d85830d09 0x2e3a05dc8130559))) (q (q (w 0xdac58240fd9aae 0x4761228dc48233 0x2b3a08fcf5b0ef5 0x233442388990892) (w 0x95c283800c8243 0x2884257812508ae 0xf9c1cd83d08247 0x3ee07d808706f6)) (q (w 0xe4031807f10fd 0x1c3c5e680cf0292 0x111c53a87e10ef2 0x22e447688cd1222) (w 0x21fa092c005120e 0x4ce02e81470212 0xccc1498edb1ad1 0x1b7c36d851110fe)))))))) (q (q (q (q (q (q (q (w 0x49407080d50266 0x29d43f087790e1e 0x22e447688cd1222 0x1542092c005120e) (w 0x1f843ca8bb51866 0x4ce386870f0eee 0x1c44c287d71f19 0x1b840938001018e)) (q (w 0x392a000c0390dee 0x1dc44e5898501c6 0x25401c80010f2a 0x607281330292) (w 0x4038c3371aed 0x2dfc01a400181ca 0x522063cbb50aae 0x1bbc4c28095071a))) (q (q (w 0x1f843eb87790e1e 0x39443f80e3818e 0x4941d783cd11ba 0x22e448380051222) (w 0x21fa092c8ed10be 0x49e42f886d06c6 0xd442a884f11cc9 0x272c3bb87e10832)) (q (w 0xc64383870d0e1e 0xadc062896e8267 0x52401c80631712 0xc6436381330286) (w 0x143c27040c581ba 0x3142a880411232 0x22e448380050922 0x237448b8319145a)))) (q (q (q (w 0x217c4368127079a 0x106466812511da 0x6e002801b10fd 0x13da062c1db10fd) (w 0x1f442f889d108ca 0x246435d861b0746 0x394090891704a6 0x23b400283cd11ba)) (q (w 0x1162090ca2105a6 0x50c0a482630206 0x1f843bc870f06aa 0x14846b8831706b6) (w 0x1443f80d9066e 0x4ce466862b1172 0x11643a18821028d 0x1de43878a3504c6))) (q (q (w 0xc5c18a835b0fc2 0x36419b85211ae2 0x4cc07080d510fe 0x23b445c8907000a) (w 0x2462099c8cd0c56 0x48445481330086 0x217c09280411442 0x1bbc06787a48083)) (q (w 0x1ed412f80390032 0xd441ab80950292 0x1dc4383841307de 0x28b423e85510aae) (w 0x241c00283cd11ba 0x6606e83191172 0x12a407983f701f9 0x22a46088b1115aa))))) (q (q (q (q (w 0x12bc48c80fb0036 0x288400c886d0246 0xe6038887e8037 0x245c021c1a11232) (w 0x1400d88dd01ca 0x494020801910da 0x2a1200dc8ed10be 0x379a020c8cd00d6)) (q (w 0x1c64e589851522 0x104035806d14e9 0x2b2020c29b119a 0x1f843bc870f0dde) (w 0x39443f8095818e 0x1041d783cd11ba 0x22e448380051222 0x10600d88ed10be))) (q (q (w 0x6642f801911d9 0xa2056c3371735 0x6443689170086 0x1041e688dd01ca) (w 0x6c476885f000a 0xdac14e81188033 0x18a45a8800c8037 0x28844a14029896a)) (q (w 0x10e5108a568083 0x2e3a079ca2113c5 0x288412740fb9442 0x3be51080ee81fb) (w 0x146208cca210841 0x288406841219442 0x48e51082fa81a3 0x3c2092ca2104c9)))) (q (q (q (w 0x274c06b40f19442 0xd5c14b828d0f4a 0x4ce23e87710f2a 0xda458f805d00c6) (w 0x22e44838005136e 0xc6442f80dd119a 0x1ea20a0c8f510da 0x2c7c3b886ef00ba)) (q (w 0x28341b48e3d0f6a 0x246423689b7064a 0x22e448380050282 0x217c06e88cd0032) (w 0x245c47a886d0632 0x12120a0c9110016 0x1c144c2895703e2 0x1efc37341438e0e))) (q (q (w 0x6c43b885270a5e 0x1b7c39587950dda 0x5245cc805d00c6 0x6da0a3c31701ca) (w 0x1de4084810300c6 0x1ed419b8cd5163e 0x3941b4848b10fe 0x241c002867311ba)) (q (w 0x2444466885f1172 0x87a081c67111ea 0xa9c12a859d0b32 0x6a407984ab0852) (w 0x211c02c88a90202 0x72c0078b9f19aa 0xc9443f80e506d2 0x11b409088dd052a)))))) (q (q (q (q (q (w 0x14e433986bd0efa 0x19c447a81031232 0x217c00c80050a0a 0x245c0a08911119a) (w 0x23fc04b8bdc801f 0x6ec59e85b50df2 0x61415588a9056e 0x19c3548ced05a2)) (q (w 0x1fa402c889900c6 0x1ec458f86ef0e42 0x22e450683690f6a 0xc6442f80dd119a) (w 0x21b400588f502f2 0x562033c00f000a 0x237407283691636 0x6442f80050ce6))) (q (q (w 0x19c00588f5122e 0x26d2007c8cd001e 0x217c33888f50122 0x3e48b800f119a) (w 0x26e2033c1271151 0x3c2c752848906da 0x19944ab89cb130a 0x1dc4293852f0cbe)) (q (w 0x1eb405a873f0ede 0x24607283371b2a 0x22e4483800510fe 0xc6423988dd10be) (w 0x19c447a891110da 0x234173821a812f 0x18a456a82a7039e 0x379407982e3035a)))) (q (q (q (w 0x1ec0a58a1118b6 0x246429c86bd08da 0x3c25a8067012e 0x3ec14340678032) (w 0x12d4364825902a6 0x1ec15581ac80f7 0x1b24233856905b6 0x6400784b500ce)) (q (w 0x6ec1124067922e 0x1dbc55f813f146a 0x1d9449d89cb0e1a 0xacc3f3810b0ebe) (w 0x217c07288a90602 0x1dd421a80ba80f7 0x7441aa83d90b12 0x2b5414f808706fa))) (q (q (w 0x264462d8de5108e 0x39c47f860103c2 0x163c03d818704f6 0x2374488887f066e) (w 0x131c48c84b508e6 0x3c00c80670a0a 0x184297811e810f 0x23fc3fa86010af2)) (q (w 0x1ec3f385930ec6 0x12d41d784911152 0xc5c0728337016a 0x3c23988dd0122) (w 0x241c45c885f0032 0x15fc2444061800a 0x272c4c28813157e 0x197c32e87710eea))))) (q (q (q (q (w 0x211c14f89e706aa 0x23fc30081e11322 0x39425a80050b26 0x64007847311ba) (w 0xd8203dc06710be 0x236300863b175a 0x23447f839f0805 0x1dbc3ba89f51026)) (q (w 0x211c56a829f06aa 0x12d44c88c5b1bca 0xe7c0f985a2811b 0x7842ff860111fe) (w 0x23d4030807b011a 0x246443f8337010e 0x640078505098e 0x18648b891100ce))) (q (q (w 0x12d442f85050055 0x64007847311ba 0xae48b806100ce 0x2444005838711e9) (w 0x2e436802b10be 0x61c128803109b5 0x245c0058019001e 0x16c7858eb08017)) (q (w 0x379c4d8820f0cbe 0x255c4e58a451776 0x1dbc3b887731276 0x10e40488a35062e) (w 0x70c15d887f066e 0x19c426388f51232 0x244414d89170a0a 0x39445c8907000a)))) (q (q (q (w 0x64007847311ba 0xae005802b10be 0x11cc46e85050271 0x2c01583c71232) (w 0x2e48b8019001e 0x144db8a2d0aad 0x23b446684470632 0x3e43689171222)) (q (w 0x31200cc0851151 0xc641e688dd01d2 0x120c40681748057 0x14fc0ae40318c02) (w 0x27c22f80b880b7 0xa9c02d87d10156 0x15dc1358231035e 0x59407f868f1232))) (q (q (w 0x23c17a827101e2 0x22a409884bd075e 0x21b4476800f0056 0x30c1de40618016) (w 0x3a46768eb50cc6 0x21fc10683cd11ba 0x9ac02d87d107da 0x272c3ee868f1232)) (q (w 0x1dc43bb89f50e36 0x18414d83570ede 0x23fc01588a90262 0x244445c8907000a) (w 0xebc476886d0632 0x186005800f097a 0x19e00584c9022d 0x19dc4e586a911b9))))))) (q (q (q (q (q (q (w 0x4d45c188f50ee2 0x18403381ef0632 0x21b400588ed001e 0x271c48c400f9222) (w 0xae015886c80c3 0x184074803f0015 0x22a4005847311ba 0x3e436800f0056)) (q (w 0x2be2015c05311e9 0x1aa43ac89ed1996 0x23740748005119a 0xfe48b886d079a) (w 0x6bc154809f08a9 0x4c417a83f50aee 0x10fc7378bdc80c3 0x27ac08987e90fae))) (q (q (w 0xda40e487b1130a 0x292a033c49b1996 0xfec5e1807b886e 0x60c0c28bdd02e2) (w 0x1ec439087930fd2 0x23d466583690f6a 0x18ac45c887f0ce2 0x15dc11d88ed119a)) (q (w 0xc6448b813105ea 0x45c46e80e911fe 0xfc45488ed079a 0x14005886d001e) (w 0x23fc27e8b5e810f 0x3a418c88cd010e 0x245c43683cd11ba 0xbc67c8250810f)))) (q (q (q (w 0x4c400780031232 0xfc45480870972 0x26c53f403f8016 0x123446e8547064a) (w 0x29c35d86730c2a 0x23b40438319001e 0x164400c891710da 0x66043800f0016)) (q (w 0x23b4043c11710d9 0x19c4074802a811b 0x2334436867311ba 0xba00cc9170032) (w 0xfc48b402b84a2 0xbc2808250807f 0x12e400780031232 0x245c01f800b0032))) (q (q (w 0x1b6c04982a08007 0x90437e87430e9e 0x5bc0b681e7069a 0x31bc18c8199065e) (w 0x1dc40c181850566 0x1d644e5893b0e3e 0x237407486a90ea2 0x241c45c8005079a)) (q (w 0x21b418c800f0c56 0x13c03087d08033 0x4c42dc805b04d6 0x23c43f80191152) (w 0xc25e83af001e 0x23b404388ff0016 0x24ec2fe887e8033 0xf3446e86a90ea2))))) (q (q (q (q (w 0x299a017c86d03ba 0x1fec5b986dd050a 0x92c2f4816f02da 0x1c7c6668183030a) (w 0x1d641b78a7b0fd2 0x70c74f80210eae 0x241c45c867111ea 0x3a41f683190c56)) (q (w 0x1f441e688dd122e 0x4c402d826b10fe 0x21c00c802f1152 0x3c436800511fe) (w 0x2c00184bd075e 0x31e4046401991da 0xc0078019073e 0x18a4015800e8033))) (q (q (w 0x2374436800b0182 0x245c001801908e6 0x2d0445440219232 0x34402a88f5031e) (w 0x2c47f80210a72 0x11cc46e80e9001e 0x8643680030032 0x177c3d082911175)) (q (w 0x12f400c84670042 0xe005800f0006 0x21fc007c5210985 0x111c47f80051232) (w 0x6646688ed1222 0x241c06980371b89 0x16461c83ba8043 0x103c29f802102be)))) (q (q (q (w 0x12cc46e8003000a 0x28dc3eb89850016 0x147c1af402b8fb2 0x261457f80210146) (w 0x143eb87d50056 0x23b448884470006 0x57c25988dd119a 0xce2015c00b0112)) (q (w 0x139453283db07be 0x31bc0f383150e86 0xcbc2fe837106a2 0x1de448388b90566) (w 0x1f5c4c287e10ece 0xbe48884470aae 0x34c01080bd0909 0xde22385428043))) (q (q (w 0xc0d282a70055 0x352401b402b8016 0xbd44768911000a 0xac423800b0262) (w 0x22a409882f50aee 0x12cc2ab88dd005e 0x23fc001800b000a 0x1a6c4668911088e)) (q (w 0xae476801910fe 0x27d402b802102c9 0x4c417a8051130a 0x155c45487d70faa) (w 0x21fc0158179005e 0x23fc001800b000a 0x1a6c4668911088e 0xa4a00cc8ed0032)))))) (q (q (q (q (q (w 0xd54281831709ca 0x1de44c28a371706 0x180c3f087d70fb2 0x5e443f8cab0aae) (w 0x244422380190536 0x23fc48388b9000a 0x26e200cc8cd11da 0x19743eb860d0816)) (q (w 0xd6c18b8315032a 0xcdc0648b8d0aa2 0xe2a010c52101b2 0x1f5c1c783890f9a) (w 0xa646c18a3b0fc2 0x21fa015c0690892 0x141e688dd0042 0x246446689071172))) (q (q (w 0x28dc1d0402f91fe 0x1f644c2892d13ea 0x143c2a787d70faa 0xc742048827086a) (w 0x27442f883690086 0x19c43e888f507da 0x186c35d81230746 0x5e431588b9122e)) (q (w 0x233447f8003000a 0x664768019005e 0x1fcc083837311e9 0x20dc21d86310f0e) (w 0x32a40078c5f0dda 0x237443f852101b2 0x64445489170ce6 0x2c48380050922)))) (q (q (q (w 0xbe30083af0006 0x2464017829b0939 0x1b8a017c91111da 0x2cc05883e1002a) (w 0x79c08a819b0a2a 0x17f416c820d0aa6 0x1ddc49d86fb0fba 0x2704226876f0eea)) (q (w 0x5619782b3053e 0xde42380ef0951 0x9ac3e883ed002a 0x241c45c800500b6) (w 0x64445484bd075e 0x245a01fc00b0006 0x2640a6842b1842 0x27041418847034a))) (q (q (w 0x24ec189876f19b2 0x40429a82d91a02 0xacc43f832f007e 0xc04781911152) (w 0x21fa01fc9110016 0x10e01f89110416 0xc5c2eb8e7905e1 0x2e0c5ff86af0652)) (q (w 0x1de439e80411a06 0x154c62287e10bc6 0x106226829b0a1e 0x1f403780ef09fd) (w 0x2d0402088470116 0xc00289171842 0x21fc488817908fe 0x9ac3e883ed007e))))) (q (q (q (q (w 0x22a4098805b097a 0x23fc01788ed0086 0xbe0058019075e 0x3d408c86711895) (w 0x23c2b484bd01da 0xe6c114403f8ce6 0x1b6a020c4bd08a6 0x39fa021c11b022a)) (q (w 0x253c2a9876f088a 0x13e2908331177a 0x1d644ab89ed0f5d 0x2d7c333836f0ea2) (w 0x13c08d804314ca 0xacc48388b909a6 0xc5418b85210662 0x211c5ac891701b2))) (q (q (w 0x22a425e800500de 0x10401f867311ba 0xc0c8887f122e 0xfe47689190016) (w 0x211c22289f71cfd 0x5342a9876f107a 0x14d45de894f060e 0x1d0c610803f0202)) (q (w 0xc4c18b8315122e 0xcc429080d90c42 0x241c45c80051232 0x21fc45482b302fe) (w 0x10447680030322 0x68448b403f8016 0xfe001803f0083 0x38041eb87ef0231)))) (q (q (q (w 0x16f4045846b034a 0x7c60188f5108e 0x24b453d87f50ede 0x1d7c3b1893b1396) (w 0xacc0ee82011436 0x2c25e800305a6 0x27dc641834080ab 0x1ddc30589570fba)) (q (w 0xa646818c5f0ede 0xdc02bc3370a42 0x21fc06c8317062a 0x246402a88a90262) (w 0xc48388b9000a 0xfc00584bd11da 0x10447f8019005e 0x660018019005e))) (q (q (w 0x178c20686710701 0x157c050809d09f6 0x22406681b9051e 0x1414339844b108e) (w 0x18040228917101a 0x69c25c80511152 0x2444001800b0032 0x245a017c8cd11fe)) (q (w 0xbc48c80378852 0xc0058019034e 0x245c2828074805f 0x2c25c81a7007f) (w 0xfc01740418006 0xc00c81a70972 0x28c136402f8016 0x175c05b883d03b2))))))))) (q (q (q (q (q (q (q (w 0x38740ab809d015e 0x23740b187d10a1e 0x8c1458c370ade 0x10d422085050ce6) (w 0x245c1898315108e 0x34f46818b5d1a4e 0x1dbc3f2880d06a6 0x2d4443f833709ae)) (q (w 0x180429188a90262 0xc0d384b91232 0x233447f80190016 0xdc01789110536) (w 0x2c0018019034e 0x640d384b9007e 0x14c2011c00b0006 0xebc2138dc503c2))) (q (q (w 0x4b4454832f034e 0xc00c802310fe 0x23fc48886010016 0x5544e08846805f) (w 0x28449d828f0ede 0xbc08085351a2e 0x6cc48c86cd0a0a 0x22a419782b3034e)) (q (w 0x64011887f025a 0xbe488800b0006 0xbc01bc311122d 0x6402080190046) (w 0x211c2ad8124805f 0xa43b783bf1a06 0x22a409884d716a2 0x24643668523066e)))) (q (q (q (w 0x21fc0d381b30972 0x6400580030046 0xdc01788ff1222 0x1fba014c0190046) (w 0x18a409885350402 0xbc01480a91e6e 0x6425c81a70046 0x23d200cc0030016)) (q (w 0x14846b540238a2e 0xa60d2887f108e 0x211c45483310b0d 0x1403b808907aa) (w 0xe2017c0190016 0x12cc46e891901a6 0x3ac06d80de806f 0x155c5cd8bbd0dda))) (q (q (w 0x22a4414852101b2 0x22e401b81a310fe 0xa44668447120e 0x2c00184b311ba) (w 0x244448c802f000a 0x4740b0403791da 0xdc014802f0073 0x64001800b1232)) (q (w 0x8a014c8ed1222 0xe9c0fa89eb06d2 0x244422380d31b8a 0x8e25988dd11da) (w 0xc00581a50c59 0x7fc454402f800a 0x21fc0178325065e 0xbe00c800b02b6))))) (q (q (q (q (w 0xde2c683c50865 0x23d466582c51305 0xd441418847006e 0x22a41978cd90b0e) (w 0x26143f087790346 0x8c43f85570fae 0xc00c84b311ba 0x111c014802f0016)) (q (w 0x1446688ed1222 0x211c0a288a88047 0x8c03b808907aa 0x21fc2ab87e10ef2) (w 0x2c2238019000a 0x8e46688ed1222 0x22a2014cc411b89 0xde17a802f99b2))) (q (q (w 0x59403b83d5005d 0x1f843bc8029006e 0xc00580050aae 0x69401c40298032) (w 0xa414f88470112 0xc005802310fe 0x233448884470032 0x434237402391da)) (q (w 0xa0c48b80bf0856 0x2f12014c09919b2 0x694014402f8a42 0x161c3f088470ef2) (w 0x22a46e2832f0aae 0x4bc29a887f0106 0x111c011812b0262 0xc00580051222)))) (q (q (q (w 0x3362011c8ed119a 0x46c3bc872717be 0xc543f080eb01b6 0x15445cd8bbd062e) (w 0x246429080d9171a 0xa619789071172 0x151c4e880fd14fd 0xde30a848d0d76)) (q (w 0xf3446e802910fd 0x22a4001817f000a 0xa600c800b010a 0xc0148037122d) (w 0x6401188ed0b22 0xf6c01d85ea8047 0x1b741cc872d0ff6 0xca419983170dfa))) (q (q (w 0x1cf466c83551706 0x32ac55087e10ef2 0xa6c22380cb0aae 0x12442cd813a8053) (w 0x23b44668023000a 0xde29a81608047 0xf3446e80230039 0xcbc02684a6803b)) (q (w 0x12e402888a910fe 0x8e001800b034e 0x404187862f1885 0x122c32e82c50046) (w 0x26144c18a5f1516 0x12e402888a9000a 0xc005801d034e 0x397a011c8cd06d2)))))) (q (q (q (q (q (w 0x129c28784cf1386 0x17f416c81010236 0x1dc43af883506e2 0x2448c8b5f0046) (w 0x5e4488858b120e 0x6443f832f0566 0x69c25c80511152 0x245c001800b003a)) (q (w 0x1640a680368047 0x340c1078313108e 0x34c3b887351a7a 0x2d7c0e180530b36) (w 0x2448c887f066e 0x69c25c80050a0a 0x5e400580190006 0x8c14d88cd003a))) (q (q (w 0x822004c9171222 0x104004402381da 0x3ccc6254009803a 0x1bb4339811b022a) (w 0x2e9406c8917005e 0x10d448388b9000a 0xe7c00584bd07ae 0x7619880090032)) (q (w 0x7447680a5077d 0xf5c48c88a910fe 0x23c18484c9134e 0xe7c00584bd0b26) (w 0x7648880190012 0x1d0c522872f0e25 0x53c18b86090ee6 0x21fc06c8c5f146a)))) (q (q (q (w 0x2e9447a81c30576 0x162c4838919043a 0x64004800b097a 0x23b400e89110536) (w 0x27fc52289b0806f 0x219477e8773062a 0x7bc14d82b319b2 0x3ac06d81e51396)) (q (w 0x241c45c81f916be 0x21fc00e89110b16 0x31dc3e880f711ba 0x6401b856b073e) (w 0x2400584bd0006 0x8c1004037922e 0x101c45d810d0096 0x14144bf87d10142))) (q (q (w 0x742ef84bd0d9a 0x99c00181a70366 0x6401b80a5077e 0xde2001c0090016) (w 0x2941df80030a72 0x2400c800b006e 0xbc21a82908007 0xcfc25481010a6a)) (q (w 0x1448c89a71152 0xc43f839f097a 0x23b400580090032 0x1e8403288ba803b) (w 0x16cc5f6801d014a 0x12f42ef839f0006 0xe00580190012 0x12142fc82dd1979))))) (q (q (q (q (w 0x18046528db68013 0x198423a800910b2 0x255c4098485137a 0x1de4387898513ea) (w 0x1f843eb87d50fb6 0x5f44f5855706ce 0x3c43b4009888e 0x235c46d88c1088e)) (q (w 0xc2588027000a 0x39465680088017 0x36c5ea4009888e 0x66010884c801f) (w 0x5f4004885b10b2 0x200ec027088e 0x22bc46488c7021e 0x9c248801d10a2))) (q (q (w 0x8e010887c803b 0x23f445b89051196 0x9c002800b003a 0x174099400b8006) (w 0xcdc0a18149028e 0x239c47488b310f2 0x12c446980e5004e 0x276425b8857096e)) (q (w 0x12c4469885701ca 0x9a4265401d896e 0x25945a981fb0382 0x1bbc4fa82a30c02) (w 0x122c3da87ab0ef2 0x23ac072801d06d2 0x23a446288d311ce 0x1400588571166)))) (q (q (q (w 0xc25b84b1004e 0x121405e84048017 0x1c3c4c289f506ce 0x1f843eb87d513d6) (w 0x238453a80e5088e 0x23c4487891511a2 0x1400588631206 0xc25b84b1004e)) (q (w 0x9c10288d68017 0xa2419d8b88803b 0x204c36d8bb9005a 0x1c3c39e86ef12ae) (w 0x1f543ed838f0ece 0x29d46558aa30fc2 0x38406a844700d6 0x236445888d7003a))) (q (q (w 0x236c46080271686 0x12c4004801d90a6 0x62004c0270922 0x12c400e801990b6) (w 0x2164223817d0922 0x7aa004c0270012 0x231c30080e50536 0x2442888af1192)) (q (w 0x1244258801d004e 0x11dc1c78e188013 0x1f842428a870a9e 0x1c2c38789850f26) (w 0x2c7c0a483670e0e 0x305a016c01b00d6 0x27d424280490cc2 0x1c1c3828437130a))))))) (q (q (q (q (q (q (w 0x2c7c0a4802d0762 0x2414465842500d6 0x2442e88fd116e 0x9c2588491003a) (w 0x3ad415182488013 0x1bbc4c28afb1556 0x2064407870f0e7a 0x22cc00d829b1a4e)) (q (w 0x12c446980e511d2 0x9c25b88e70c02 0x27d457184848037 0xec43838705130a) (w 0x39400d8b1f0292 0x234c462885700d6 0x239c47586010962 0x2601384b70012))) (q (q (w 0x234447080e50409 0x218c48188f1122a 0x9c002800b0012 0x2600184b70962) (w 0x1de4067807f10ed 0x2b3c3f0805d00c6 0x23644588a75179a 0x2afa005c8db088e)) (q (w 0x8fc332872b0362 0x11f4409848501ae 0x1f6c02e86ef130a 0xda41b587e10fae) (w 0x27ac53a8acf06b2 0xa005c00b088e 0x12c4005401b8cd2 0x6c48980050006)))) (q (q (q (w 0x740728a06803b 0x218200ec0030962 0x7600e802d8036 0x22bc00280e310e9) (w 0x230407288cb1192 0x7442880030962 0x7600184b706ee 0x29d4102829b00d9)) (q (w 0xde54288fc805f 0xe62ab89691955 0xbc46b403b8536 0x81401b402f80d6) (w 0x244c035802f01ca 0x9c258866910c2 0x145423a8c54805f 0xe42218875006a))) (q (q (w 0x232445786b90536 0x230446780e51196 0xddc258802f10a2 0x1425b8009003a) (w 0x19b400140098006 0xbe3358002803b 0x19b400580e511bd 0x244c00d8003000a)) (q (w 0x244a005c02d0036 0x62016c66905e6 0x214c013885919e6 0xd601680198cda) (w 0xd443186b90075 0x2184016885d088e 0xc002800b005a 0x2ac400140098012))))) (q (q (q (q (w 0x6c16a40098012 0xf0a004c0090006 0x3402005c5390d82 0x8c46d402d944e) (w 0x161c1c7800e8047 0xcbc55389eb1486 0x237c1b483e91102 0x33cc15988f70af2)) (q (w 0x27aa007c447027a 0xda44558131144a 0x240400788f7140e 0x20c3358027088e) (w 0xbf425f86690ab2 0xb54334866d1226 0x2400180050cd2 0x67a007c0031562))) (q (q (w 0x9c04040358a46 0xa443d4035806a 0xde4de80270053 0x2f8456d84e50a25) (w 0x1f7427585030a9a 0x26144fa8957146e 0x203c4068811102e 0x1ca01cc4470aea)) (q (w 0x21c4425803b834a 0xdc0158039115a 0xd44de8a0705ae 0x33cc25f84470cda) (w 0xbe424183b8806b 0x21a445083190262 0x239c47881770a46 0x1c01384bf006a)))) (q (q (q (w 0x140018009001e 0x244c3398022806b 0x241401388fd19e6 0xd4003891511d6) (w 0x239a011c003000a 0x2202014c8fb0052 0x9c33480290416 0x212401d886e806b)) (q (w 0x111c01582d71156 0x19b40148a07137a 0x23bc01380350cd2 0x12fc013800b0cd2) (w 0x240028023060a 0xc558800f0006 0x33cc4de810e8013 0x240448d886111be))) (q (q (w 0x6c33688ef004e 0x444f400b8006 0x33cc42788ad1142 0x19b4367804705ee) (w 0x124400589bd0036 0x140018009075e 0x236a000c003000e 0x2454169801d002e)) (q (w 0x11a005c00110ba 0x229c17b86690d9e 0xc00480010016 0xb2a000c003000e) (w 0x31a005c0030cd2 0x368c07281010efe 0x19b4023888111be 0x22f445582d505ee)))))) (q (q (q (q (q (w 0x26f425d8669075e 0x14005866910c2 0x244c00180090002 0x21ca000c0030cd2) (w 0x254440400b955a 0x244c45e88df01ca 0xebc4de866d0cd2 0x140008a6b0706)) (q (w 0x11a000c0030012 0x3e17e8669004a 0x76a00bc1c71681 0x7619782b3005a) (w 0x743d181a50389 0x1fb41d580151092 0x2204455857903da 0x244c47b890b11be))) (q (q (w 0x33cc01382d51202 0x19a4336866b011e 0x5c25d82fd0b06 0x2c456400f801e) (w 0x1ccc18a88668017 0x23e42f389b11446 0xacc291834303ba 0x23e43cc89b0802b)) (q (w 0x1dbc3b98483148a 0x20fa00bc29b06ae 0x2acc0988aad0062 0xbe413880170632) (w 0xa6c25d800b0262 0x9c0078129002a 0x24000802f0706 0x236a005c0050006)))) (q (q (q (w 0x211200ac4d101f2 0xc5c18a81a500ae 0x21f436380d910d6 0x5445382f904e2) (w 0x56482800f19e6 0x23cc00a800711d5 0x4094800b122a 0xbc00280030012)) (q (w 0x4a41058f208017 0x304456a401585be 0x23dc50a87a301ea 0x1e40da866901a6) (w 0x3c25d801505f2 0x4017800b060a 0x600180050012 0x19a004c0211101))) (q (q (w 0x237c07288f7117a 0x233c48d862b0252 0xe0c335866d0cd2 0x3e00c88508017) (w 0x218c007800710ad 0x1400180010016 0x1d9c3778494800f 0xe4c66a87b5020a)) (q (w 0x23dc4858b6f1996 0x237c159852b01ca 0x2e4678cf31156 0x16408082210aed) (w 0x126c58f8cd50376 0x237c07288f716de 0x233c480800b05ee 0x19b4013866b0cd2))))) (q (q (q (q (w 0x6c0a888ce8017 0x1c336800b0cd6 0x29ac00280030002 0x2b444040078006) (w 0x237c48d8431185e 0x19a416a86690cda 0x602005c003000a 0x1c40ce870706ca)) (q (w 0x117446f843111ee 0xbdc019853d001a 0x1448081371156 0x19ac3368669004e) (w 0x1dac2e386bf0d0a 0x4003800b0976 0xc33488610006 0x246c4858008800f))) (q (q (w 0x9c48088cf11be 0xe0c334866d19e6 0x23dc1db85fc8013 0x19a4005c1dd1102) (w 0x12fc00484170cd6 0x186c088400f8252 0xfb404c800d1292 0x2e4c09783e115aa)) (q (w 0x27b4444828b00f6 0x1fac02f81a50f1e 0x34c2e188410b36 0x5a454a8e1d0386) (w 0x33cc44e88a300a6 0x152401382370ab2 0x12fc00484170cd6 0x3c50389bd0252)))) (w 0x261a283830cda 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107888693),(1,16644759605),(2,14429167669),(3,14429650997),(4,75264524570038075445182517),(5,9298185890493194739753),(8,1135025313866244228),(15,7261984144513478249273217291558953),(19,2040039),(30,38386973828471077174960181),(33,14647012062339440762884),(39,1416241615949024700820823981246511362743648273),(71,110511187370024),(119,64987179291706597158600849),(140,968384434159108228),(226,534855084150508433008705609768),(254,1035932928863944745),(362,16913473632),(382,136901614051368),(387,1072094461326869549436589277206),(419,2040022),(430,707149264137011332),(523,9408961006404734492712),(557,2031830),(728,1945624864522723390),(777,1121514518205350023),(784,4685936917164583174191),(867,572010482547023901),(929,1783483730447679532),(977,138548934582325),(1018,3481959),(1034,1441221703438344221),(1174,3416421),(1181,3383607),(1238,1121514518004293785),(1253,3416373),(1289,9445854494551147217049),(1305,9408961006403728113817),(1332,1396185707164639270),(1341,3481897),(1399,1157562006184059030),(1537,1441221703438245905),(1559,139654888955999),(1657,67),(1805,70125630574459423940616337),(1939,52)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x3607680f50231 0x13a007c7a30079 0x5619883070b62 0x184c0b2801306b9) (w 0x1d0c00a81010086 0x212418b83150c42 0x69401e8c2f1102 0x242c007817f038a)) (q (w 0x237c1598cf31236 0x19b424880271202 0x19a425f808f05fa 0x34437400f8012) (w 0x26b40b288810d8e 0x12fc48d88ab0262 0x3c17e808f0cd2 0x7f4177400d8012))) (q (q (w 0xbe4509861315de 0x42007c0270262 0x386c1ec80ef06fa 0x2124437808b08d6) (w 0x7c601881511ee 0x24b453d87f50ede 0x1d7c3b1893b1396 0x240448d81dd14d2)) (q (w 0x171c33484bf004e 0x3c455800d0012 0xb540048669001a 0x2c455400d8cd2) (w 0x19ac20b82f91202 0x24334800d1466 0x9c0008007097e 0x116c000c0050006)))) (w 0x7938001068e 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569962 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R u101 Z1934 101),Z2811⟩,⟨⟨Z180,(R (R Z3979 u62 62) u79 79),Z180,Z180⟩,(R u85 Z1171 85),Z2135,(R u122 Z3093 122)⟩,⟨⟨Z512,(R Z4152 u62 62),Z512,Z512⟩,(R Z1443 u96 96),Z2369,Z3427⟩,⟨Z678,Z1762,(R (R Z2562 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R u37 Z1974 37),Z2850⟩,⟨⟨Z291,Z4056,Z291,Z291⟩,Z1205,Z2214,(R (R Z3232 u59 59) u64 64)⟩,⟨Z532,(R Z1547 u96 96),Z2392,Z3458⟩,⟨(R Z748 u16 16),Z1800,(R (R Z2642 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),Z2023,Z2888⟩,⟨⟨Z406,Z4103,Z406,Z406⟩,Z1294,Z2263,Z3296⟩,⟨(R (R Z587 u16 16) u44 44),Z1573,(R Z2430 u79 79),Z3519⟩,⟨Z897,Z1849,Z2687,Z3724⟩⟩,⟨⟨⟨Z155,(R Z3938 u62 62),Z155,Z155⟩,(R u21 Z1132 21),Z2051,(R u57 Z2926 57)⟩,⟨⟨Z473,Z4123,Z473,Z473⟩,Z1372,(R u101 Z2304 101),Z3326⟩,⟨Z613,(R u101 (R u65 Z1692 65) 101),Z2470,Z3575⟩,⟨Z953,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1939 101),Z2815⟩,⟨⟨Z184,(R Z4011 u60 60),Z184,Z184⟩,Z1189,(R Z2142 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z517,(R Z4157 u60 60),Z517,Z517⟩,(R u21 Z1452 21),Z2375,Z3434⟩,⟨Z700,Z1771,(R Z2590 u113 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3869,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 Z1987 101),Z2858⟩,⟨⟨Z333,(R Z4062 u60 60),Z333,Z333⟩,Z1221,(R (R Z2220 u105 105) u123 123),(R Z3237 u59 59)⟩,⟨Z541,(R u32 Z1556 32),Z2399,Z3491⟩,⟨Z818,Z1813,(R (R Z2646 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3916 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),Z2029,Z2894⟩,⟨⟨Z429,Z4108,Z429,Z429⟩,(R (R Z1310 u28 28) u58 58),Z2267,Z3304⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1603 u79 79) u96 96),Z2435,Z3525⟩,⟨Z901,Z1854,Z2691,Z3746⟩⟩,⟨⟨⟨Z160,Z3952,Z160,Z160⟩,(R u21 Z1144 21),Z2055,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z478,Z4135,Z478,Z478⟩,(R Z1388 u89 89),Z2330,Z3333⟩,⟨Z617,Z1726,Z2476,Z3591⟩,⟨Z957,(R u101 Z1898 101),(R Z2777 u62 62),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,(R u37 Z1959 37),Z2829⟩,⟨⟨Z190,(R Z4031 u60 60),Z190,Z190⟩,Z1194,Z2170,(R u122 Z3196 122)⟩,⟨⟨Z521,(R Z4162 u60 60),Z521,Z521⟩,(R u85 Z1481 85),Z2383,Z3445⟩,⟨Z720,Z1782,(R (R Z2616 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),Z2875⟩,⟨⟨(R Z377 u16 16),Z4081,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1232 u96 96),Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨Z548,(R u32 Z1560 32),Z2406,Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,Z2678,Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),Z2042,Z2907⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4113,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1314 u28 28) u58 58),Z2272,(R Z3315 u96 96)⟩,⟨Z597,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3563⟩,⟨Z925,Z1866,Z2695,Z3756⟩⟩,⟨⟨⟨Z164,Z3960,Z164,Z164⟩,(R u85 Z1157 85),Z2060,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z489,Z4140,Z489,Z489⟩,(R (R Z1393 u89 89) u123 123),Z2344,Z3341⟩,⟨Z622,Z1734,Z2484,Z3615⟩,⟨Z970,(R u37 Z1907 37),Z2793,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1033,(R u37 Z1969 37),Z2839⟩,⟨⟨Z284,(R Z4047 u60 60),Z284,Z284⟩,(R u32 Z1199 32),(R (R Z2194 u44 44) u59 59),(R Z3208 u125 125)⟩,⟨⟨Z528,(R Z4166 u60 60),Z528,Z528⟩,(R u32 Z1512 32),Z2388,Z3451⟩,⟨Z736,Z1791,Z2626,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2017,(R Z2883 u64 64)⟩,⟨⟨Z402,(R Z4097 u60 60),Z402,Z402⟩,(R u57 Z1248 57),Z2256,Z3291⟩,⟨(R Z560 u79 79),Z1566,Z2414,Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1842 u44 44) u52 52),Z2682,Z3718⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R u85 Z1112 85),Z2046,Z2911⟩,⟨⟨Z465,Z4118,Z465,Z465⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2285 37),Z3321⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),Z2463,Z3569⟩,⟨Z943,Z1870,(R u37 (R u21 Z2716 21) 37),Z3760⟩⟩,⟨⟨⟨Z176,(R Z3972 u79 79),Z176,Z176⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u122 Z3089 122)⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,Z1430,Z2358,Z3375⟩,⟨Z654,Z1751,(R u57 Z2490 57),Z3619⟩,⟨Z982,(R u37 Z1913 37),Z2802,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u101 Z1936 101),Z2812⟩,⟨⟨Z181,(R Z3980 u79 79),Z181,Z181⟩,Z1182,(R (R Z2138 u44 44) u58 58),Z3097⟩,⟨⟨Z513,Z4153,Z513,Z513⟩,(R Z1446 u96 96),Z2370,Z3428⟩,⟨(R Z694 u16 16),Z1763,(R (R Z2563 u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1040,Z1983,Z2853⟩,⟨⟨Z300,Z4057,Z300,Z300⟩,Z1214,(R (R Z2217 u105 105) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨Z533,(R Z1548 u96 96),Z2394,Z3460⟩,⟨(R Z749 u16 16),Z1801,(R Z2643 u113 113),Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),Z2025,Z2890⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1296,Z2264,Z3298⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1592,(R Z2431 u79 79),Z3521⟩,⟨Z898,Z1850,Z2688,Z3733⟩⟩,⟨⟨⟨Z156,Z3939,Z156,Z156⟩,(R u21 Z1133 21),Z2052,(R u57 Z2927 57)⟩,⟨⟨Z474,(R Z4130 u60 60),Z474,Z474⟩,Z1373,(R u101 Z2317 101),Z3327⟩,⟨Z614,(R u101 (R u65 Z1698 65) 101),Z2471,Z3577⟩,⟨Z954,(R u101 Z1889 101),Z2753,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1941 101),Z2823⟩,⟨⟨Z185,(R Z4012 u60 60),Z185,Z185⟩,(R u32 Z1190 32),(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z518,(R Z4158 u62 62),Z518,Z518⟩,(R u21 Z1456 21),Z2376,Z3436⟩,⟨Z711,Z1773,Z2594,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3870,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u101 Z1988 101),Z2859⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4063 u62 62),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1227,(R (R Z2222 u105 105) u123 123),Z3245⟩,⟨Z542,(R u32 Z1557 32),Z2400,Z3495⟩,⟨Z821,Z1814,Z2675,Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3917,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1086 21),Z2030,Z2897⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1311 u28 28) u58 58),Z2268,Z3307⟩,⟨Z593,(R u32 Z1608 32),Z2437,Z3543⟩,⟨Z903,Z1861,Z2692,Z3747⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,(R u21 Z1145 21),Z2056,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z479,Z4137,Z479,Z479⟩,(R (R Z1389 u89 89) u123 123),Z2336,Z3335⟩,⟨Z618,Z1727,Z2481,Z3602⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R Z2778 u62 62),Z3782⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,Z1024,(R u37 Z1960 37),Z2832⟩,⟨⟨Z258,(R Z4032 u62 62),Z258,Z258⟩,Z1195,Z2188,(R u122 Z3201 122)⟩,⟨⟨Z522,(R Z4163 u62 62),Z522,Z522⟩,Z1500,Z2385,Z3446⟩,⟨Z721,Z1785,(R (R Z2618 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4085,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u57 Z1239 57),Z2253,(R (R Z3259 u123 123) u125 125)⟩,⟨Z554,(R u32 Z1561 32),Z2409,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,Z2679,Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3929,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),Z2043,Z2908⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,Z1341,Z2276,Z3317⟩,⟨Z600,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3564⟩,⟨Z934,Z1867,Z2696,Z3757⟩⟩,⟨⟨⟨Z172,(R Z3965 u79 79),Z172,Z172⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z492,Z4144,Z492,Z492⟩,Z1424,Z2347,Z3351⟩,⟨(R Z643 u5 5),Z1735,Z2485,Z3616⟩,⟨Z971,(R u37 Z1908 37),Z2794,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R u37 Z1970 37),Z2840⟩,⟨⟨Z287,(R Z4048 u62 62),Z287,Z287⟩,(R u32 Z1200 32),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z529,(R Z4167 u62 62),Z529,Z529⟩,(R Z1525 u62 62),Z2389,Z3452⟩,⟨Z742,Z1796,Z2630,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z2019,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z403,(R Z4098 u60 60),Z403,Z403⟩,(R u57 Z1251 57),Z2257,Z3292⟩,⟨(R Z564 u79 79),Z1569,Z2416,Z3514⟩,⟨Z883,(R (R Z1843 u44 44) u52 52),Z2683,Z3719⟩⟩,⟨⟨⟨Z149,Z3934,Z149,Z149⟩,Z1129,Z2048,(R u57 Z2923 57)⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2287 37),Z3322⟩,⟨Z610,(R u37 (R u1 Z1672 1) 37),Z2464,Z3570⟩,⟨Z944,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3761⟩⟩,⟨⟨⟨Z177,(R Z3974 u79 79),Z177,Z177⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u122 Z3090 122)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1436,Z2359,Z3395⟩,⟨(R (R Z665 u69 69) u79 79),Z1753,Z2511,Z3620⟩,⟨Z983,(R u37 Z1915 37),Z2803,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R u101 Z1937 101),Z2813⟩,⟨⟨Z182,Z3986,Z182,Z182⟩,(R u32 Z1187 32),(R (R Z2140 u44 44) u58 58),(R Z3103 u123 123)⟩,⟨⟨Z515,Z4154,Z515,Z515⟩,Z1447,Z2371,Z3432⟩,⟨(R Z697 u16 16),Z1765,(R (R Z2565 u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,(R u101 Z1985 101),Z2855⟩,⟨⟨Z308,Z4058,Z308,Z308⟩,Z1215,(R Z2218 u105 105),(R (R Z3234 u59 59) u64 64)⟩,⟨Z534,Z1553,Z2395,Z3463⟩,⟨Z814,Z1808,(R (R Z2644 u113 113) u123 123),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),Z2026,Z2891⟩,⟨⟨(R u1 Z417 1),Z4105,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1305,Z2265,Z3301⟩,⟨(R (R Z589 u28 28) u44 44),Z1597,(R Z2432 u79 79),Z3522⟩,⟨Z899,Z1851,Z2689,Z3742⟩⟩,⟨⟨⟨Z158,(R Z3940 u79 79),Z158,Z158⟩,(R u21 Z1140 21),Z2053,(R u57 Z2928 57)⟩,⟨⟨Z475,(R Z4131 u62 62),Z475,Z475⟩,Z1375,(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨Z615,Z1712,Z2472,Z3578⟩,⟨Z955,(R u101 Z1891 101),Z2765,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1014 u28 28) u52 52),Z1957,Z2824⟩,⟨⟨Z186,(R Z4013 u62 62),Z186,Z186⟩,(R u32 Z1191 32),Z2161,(R Z3129 u62 62)⟩,⟨⟨Z519,(R Z4159 u62 62),Z519,Z519⟩,Z1470,Z2380,Z3437⟩,⟨Z718,Z1774,Z2613,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3872,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u101 Z1995 101),Z2862⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,(R Z1229 u96 96),Z2250,Z3246⟩,⟨Z546,(R u32 Z1558 32),Z2401,Z3500⟩,⟨(R (R Z824 u79 79) u96 96),Z1817,Z2676,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3919 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z2031,Z2905⟩,⟨⟨(R u65 Z437 65),(R Z4111 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1312 u28 28) u58 58),Z2269,(R Z3312 u96 96)⟩,⟨Z595,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨Z906,Z1863,Z2693,Z3749⟩⟩,⟨⟨⟨Z162,(R Z3958 u60 60),Z162,Z162⟩,Z1154,Z2057,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z486,(R Z4138 u60 60),Z486,Z486⟩,(R (R Z1390 u89 89) u123 123),Z2340,Z3337⟩,⟨Z619,Z1729,Z2482,Z3613⟩,⟨Z962,Z1905,Z2790,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1025,(R u37 Z1961 37),Z2837⟩,⟨⟨Z262,Z4041,Z262,Z262⟩,(R u32 Z1196 32),(R (R Z2191 u44 44) u59 59),(R u122 Z3202 122)⟩,⟨⟨Z524,Z4164,Z524,Z524⟩,(R u32 Z1501 32),Z2386,Z3447⟩,⟨Z722,Z1787,(R (R Z2619 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,(R u85 Z1066 85),Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,(R u57 Z1242 57),Z2254,(R (R Z3260 u123 123) u125 125)⟩,⟨Z558,(R u32 Z1562 32),Z2411,Z3509⟩,⟨(R u21 (R u1 Z849 1) 21),Z1825,Z2680,Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),Z2044,Z2909⟩,⟨⟨Z462,Z4116,Z462,Z462⟩,Z1358,(R u37 Z2278 37),Z3318⟩,⟨Z604,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3566⟩,⟨Z936,Z1868,Z2699,Z3758⟩⟩,⟨⟨⟨Z173,(R Z3969 u79 79),Z173,Z173⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z496,(R Z4145 u60 60),Z496,Z496⟩,Z1428,(R Z2353 u62 62),Z3352⟩,⟨Z650,Z1749,Z2486,Z3617⟩,⟨Z972,(R u37 Z1910 37),Z2796,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,(R u37 Z1971 37),Z2841⟩,⟨⟨Z288,Z4053,Z288,Z288⟩,Z1201,Z2201,Z3227⟩,⟨Z530,Z1536,Z2390,Z3454⟩,⟨Z743,Z1797,Z2639,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),Z2020,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z404,(R Z4099 u62 62),Z404,Z404⟩,Z1288,Z2258,Z3293⟩,⟨Z565,Z1571,Z2420,Z3515⟩,⟨Z894,(R (R Z1844 u44 44) u52 52),Z2685,Z3721⟩⟩,⟨⟨⟨Z150,Z3936,Z150,Z150⟩,(R u21 Z1130 21),Z2049,(R u57 Z2924 57)⟩,⟨⟨Z471,(R Z4121 u60 60),Z471,Z471⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2291 37),Z3323⟩,⟨Z611,(R u37 (R u1 Z1677 1) 37),Z2467,Z3572⟩,⟨Z945,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z3762⟩⟩,⟨⟨⟨Z178,(R Z3977 u79 79),Z178,Z178⟩,(R u85 Z1169 85),(R u57 Z2083 57),(R u122 Z3091 122)⟩,⟨⟨Z509,Z4150,Z509,Z509⟩,Z1440,Z2362,Z3401⟩,⟨(R (R Z670 u69 69) u79 79),Z1754,Z2541,Z3632⟩,⟨Z985,(R u101 Z1932 101),Z2804,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u101 Z1938 101),Z2814⟩,⟨⟨Z183,Z4002,Z183,Z183⟩,Z1188,(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z516,(R Z4156 u60 60),Z516,Z516⟩,(R u21 Z1449 21),Z2373,Z3433⟩,⟨Z698,Z1770,(R (R Z2567 u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1986 101),Z2856⟩,⟨⟨Z309,Z4061,Z309,Z309⟩,Z1220,(R (R Z2219 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨Z538,(R u32 Z1554 32),Z2398,Z3467⟩,⟨Z816,Z1811,(R Z2645 u123 123),Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3915 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),Z2028,Z2893⟩,⟨⟨(R u1 Z421 1),Z4107,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1309 u28 28),Z2266,Z3302⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z1600 u79 79) u96 96),(R Z2433 u79 79),Z3524⟩,⟨Z900,Z1853,Z2690,Z3745⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,(R u21 Z1142 21),Z2054,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,Z1384,Z2329,Z3331⟩,⟨Z616,Z1723,Z2475,Z3579⟩,⟨Z956,(R u101 Z1895 101),Z2766,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1015 u28 28) u52 52),Z1958,Z2826⟩,⟨⟨Z187,(R Z4014 u62 62),Z187,Z187⟩,(R u32 Z1193 32),(R Z2165 u105 105),(R u122 Z3195 122)⟩,⟨⟨Z520,Z4160,Z520,Z520⟩,(R u85 Z1475 85),Z2382,Z3439⟩,⟨Z719,Z1775,(R (R Z2615 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z2863⟩,⟨⟨Z359,Z4079,Z359,Z359⟩,(R Z1230 u96 96),Z2251,Z3247⟩,⟨Z547,(R u32 Z1559 32),Z2402,Z3501⟩,⟨(R (R Z827 u79 79) u96 96),Z1818,Z2677,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),Z2034,Z2906⟩,⟨⟨(R u65 Z443 65),(R Z4112 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1313 u58 58),Z2270,(R Z3314 u96 96)⟩,⟨Z596,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2457 u16 16) u44 44),Z3546⟩,⟨Z921,Z1865,Z2694,Z3752⟩⟩,⟨⟨⟨Z163,(R Z3959 u62 62),Z163,Z163⟩,(R u85 Z1156 85),Z2058,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z488,(R Z4139 u62 62),Z488,Z488⟩,(R (R Z1391 u89 89) u123 123),Z2342,Z3339⟩,⟨Z621,Z1732,Z2483,Z3614⟩,⟨Z967,(R u37 Z1906 37),Z2791,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,(R u37 Z1962 37),Z2838⟩,⟨⟨(R Z270 u5 5),Z4046,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1197 32),(R (R Z2193 u44 44) u59 59),(R u122 Z3203 122)⟩,⟨⟨Z525,(R (R Z4165 u60 60) u62 62),Z525,Z525⟩,(R u32 Z1511 32),Z2387,Z3449⟩,⟨Z723,Z1788,(R Z2620 u59 59),Z3660⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R u85 Z1069 85),Z2016,(R Z2882 u52 52)⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,(R u57 Z1245 57),Z2255,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z559 u79 79),(R u32 Z1563 32),Z2413,Z3510⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1839 u44 44) u52 52),Z2681,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),Z2045,Z2910⟩,⟨⟨Z463,Z4117,Z463,Z463⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2284 37),Z3319⟩,⟨Z605,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3568⟩,⟨Z941,Z1869,(R u37 (R u21 Z2710 21) 37),Z3759⟩⟩,⟨⟨⟨Z175,(R Z3970 u79 79),Z175,Z175⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z498,(R Z4146 u62 62),Z498,Z498⟩,Z1429,(R Z2354 u62 62),Z3357⟩,⟨Z651,Z1750,Z2487,Z3618⟩,⟨Z980,(R u37 Z1911 37),Z2799,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u37 Z1972 37),Z2849⟩,⟨⟨Z289,Z4054,Z289,Z289⟩,(R u32 Z1202 32),Z2205,Z3231⟩,⟨Z531,Z1546,Z2391,Z3456⟩,⟨(R Z747 u16 16),Z1799,(R (R Z2641 u113 113) u123 123),Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3897 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1078 21),Z2022,Z2886⟩,⟨⟨Z405,(R Z4100 u62 62),Z405,Z405⟩,Z1293,Z2259,Z3295⟩,⟨(R (R Z586 u16 16) u28 28),Z1572,Z2425,Z3517⟩,⟨Z896,Z1845,Z2686,Z3722⟩⟩,⟨⟨⟨Z151,(R Z3937 u60 60),Z151,Z151⟩,(R u21 Z1131 21),Z2050,(R u57 Z2925 57)⟩,⟨⟨Z472,(R Z4122 u62 62),Z472,Z472⟩,(R Z1367 u59 59),Z2299,Z3325⟩,⟨Z612,(R u37 (R u1 Z1678 1) 37),Z2469,Z3574⟩,⟨Z946,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3763⟩⟩,⟨⟨⟨Z179,(R (R Z3978 u60 60) u79 79),Z179,Z179⟩,(R u85 Z1170 85),Z2117,(R u122 Z3092 122)⟩,⟨⟨Z510,(R Z4151 u60 60),Z510,Z510⟩,(R Z1442 u96 96),Z2365,Z3424⟩,⟨Z671,Z1759,Z2560,Z3635⟩,⟨Z988,(R u101 Z1933 101),Z2806,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
