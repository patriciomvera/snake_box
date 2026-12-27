import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 846777897163571348) (lf 16846135515) (lf 17249018097)) (node (lf 114361021612168) (lf 8523341879) (lf 1603340847750594628) (lf 3359035)) (node (lf 55528894275589) (lf 44535120453641) (lf 139104127393965) (lf 3506533)) (node (lf 15906349229) (lf 14027432137) (lf 16577781943) (lf 131952670539816))) (node (node (lf 11074117765) (lf 9076653869361651925158) (lf 14832804045) (lf 3178761)) (node (lf 1243022085866012676) (lf 516157) (lf 1612349146650951718) (lf 3342661)) (node (lf 30239321546759) (lf 1794255) (lf 13503584176538181550126) (lf 3441009)) (node (lf 16040468655) (lf 14698602707) (lf 13946306041455445753914) (lf 126456051843126))) (node (node (lf 10134610055) (lf 94905178124558541550665754) (lf 8523604055) (lf 3227943)) (node (lf 47832446984199) (lf 117111478853765) (lf 16175112393) (lf 3359055)) (node (lf 1384489) (lf 13758931085) (lf 1657386792662171696) (lf 3342715)) (node (lf 11216124826914795126824) (lf 1761367) (lf 1711436585126035516) (lf 136353804124246))) (node (node (lf 900812293645844612) (lf 68723570810925) (lf 17248755921) (lf 3522863)) (node (lf 221207) (lf 12027664488512367419398) (lf 62129722662957) (lf 3359067)) (node (lf 1532079) (lf 16040730831) (lf 2023635) (lf 1490998)) (node (lf 12550856883) (lf 136903762043093) (lf 140204578824383) (lf 12550856883)))) (node (node (node (lf 1204357) (lf 1499191) (lf 9224371956933029675162) (lf 3195139)) (node (lf 1812111379) (lf 4228341815) (lf 15906676933) (lf 3277117)) (node (lf 99517413531813) (lf 1477220814650114056) (lf 1957999) (lf 3424615)) (node (lf 3288719399) (lf 16174948553) (lf 3080313) (lf 100067638165556))) (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 1810637) (lf 3178773)) (node (lf 117110136283283) (lf 1613893) (lf 9076870067985174806694) (lf 3342663)) (node (lf 56628540137479) (lf 6241787981) (lf 140203773452495) (lf 3359091)) (node (lf 12819226767) (lf 51132995624981) (lf 17114816731) (lf 125357748158536))) (node (node (lf 13355901063) (lf 12819325083) (lf 14967038159) (lf 3408169)) (node (lf 117657878806662) (lf 954875284611965060) (lf 15369576617) (lf 3375445)) (node (lf 1333091880732508196) (lf 1695823) (lf 132507192107217) (lf 3441021)) (node (lf 1080961229026328744) (lf 1540278906820018198) (lf 1153060609606779068) (lf 139653278580836))) (node (node (lf 13758472325) (lf 16980091067) (lf 140752388325584) (lf 3309875)) (node (lf 778263) (lf 127007486189767) (lf 68726792429613) (lf 3293533)) (node (lf 4094042157) (lf 16040845519) (lf 2056371) (lf 1867876)) (node (lf 33538661834773) (lf 16711885013) (lf 9445881521099733975230) (lf 33538661834773)))) (node (node (node (lf 2483101701) (lf 1396149973036711974) (lf 1567303803656110156) (lf 3293443)) (node (lf 10134659219) (lf 69823216672815) (lf 1062975421309026468) (lf 3408193)) (node (lf 125906229502117) (lf 14564270277) (lf 69826572574799) (lf 3309933)) (node (lf 3154436111) (lf 5839167571) (lf 1153058410315055288) (lf 131953475846196))) (node (node (lf 4764803079) (lf 136901614280873) (lf 16980353237) (lf 3326229)) (node (lf 117110136283269) (lf 46734143692805) (lf 15504023721) (lf 3457353)) (node (lf 100617059377319) (lf 5167947789) (lf 1080995317645164718) (lf 3408249)) (node (lf 1450033) (lf 1531270608053633044) (lf 2072701) (lf 138551887888456))) (node (node (lf 40134925950983) (lf 9224227824150620029082) (lf 140202699579599) (lf 3195179)) (node (lf 119859250946194) (lf 56630151028807) (lf 16711753897) (lf 3490133)) (node (lf 12416524453) (lf 6375989319) (lf 1007715) (lf 3383707)) (node (lf 3557187603) (lf 9076798002144061571270) (lf 1720444884832075870) (lf 139653412798566))) (node (node (lf 13892706439) (lf 16980091053) (lf 194620404039779) (lf 3473717)) (node (lf 1351717) (lf 127007486173319) (lf 139104396091621) (lf 3162467)) (node (lf 7315365933) (lf 1712209) (lf 1126035161941164210) (lf 2064508)) (node (lf 1387141674136125460) (lf 1794139) (lf 141304359002361) (lf 1387141674136125460)))) (node (node (node (lf 4630814725) (lf 105015777091735) (lf 1810651) (lf 3449251)) (node (lf 7748434236364146507923) (lf 140200551833775) (lf 61029808136231) (lf 3178821)) (node (lf 1368103) (lf 745551) (lf 61029808201775) (lf 3309935)) (node (lf 91277957943850287122137102) (lf 5839151123) (lf 8389615675) (lf 109963377180726))) (node (node (lf 9597689991) (lf 1531963) (lf 6376087639) (lf 3260709)) (node (lf 47832446984211) (lf 11953940561512800755716) (lf 16711999689) (lf 3244363)) (node (lf 127005875364007) (lf 14832771277) (lf 62129856946225) (lf 3506553)) (node (lf 3288703017) (lf 990910679573217428) (lf 1711436586065690716) (lf 131955623329876))) (node (node (lf 11342520455) (lf 68723570860085) (lf 17248805081) (lf 3326251)) (node (lf 120958896783508) (lf 56629748359175) (lf 1117024664285675688) (lf 3424599)) (node (lf 483375) (lf 7449731087) (lf 811059) (lf 3506559)) (node (lf 11289668611578937106450) (lf 9076798002144061472918) (lf 14093884496544365527102) (lf 138555109113976))) (node (node (lf 96766553849992) (lf 516155) (lf 59930162520133) (lf 3408183)) (node (lf 55528894308389) (lf 1035945575462789254) (lf 132507057627309) (lf 3375461)) (node (lf 12684992677) (lf 1513271052884099148) (lf 17114783975) (lf 109962437656616)) (node (lf 103916265447573) (lf 6376087635) (lf 17249067249) (lf 103916265447573))))) (node (node (node (node (lf 155655) (lf 828761849185206420) (lf 14832853147) (lf 1157564759124410608)) (node (lf 114361021595784) (lf 516143) (lf 1603340847750594596) (lf 3391803)) (node (lf 10773132750418941878276) (lf 44535120437257) (lf 1080994217999302828) (lf 3539301)) (node (lf 15906218125) (lf 132505178579145) (lf 16577650871) (lf 136350717116456))) (node (node (lf 13221601413) (lf 9076653869361651925142) (lf 16980353237) (lf 3211529)) (node (lf 1243039678052057092) (lf 516145) (lf 16040911047) (lf 3162439)) (node (lf 56628540153895) (lf 14631420108) (lf 140203907735783) (lf 3457393)) (node (lf 12819226791) (lf 14430134419) (lf 17114833147) (lf 131953610063926))) (node (node (lf 11208351879) (lf 12819341499) (lf 8523604047) (lf 3309863)) (node (lf 118209782145171) (lf 125908377247941) (lf 16175112361) (lf 3178833)) (node (lf 26940786663461) (lf 15906611405) (lf 1657386792661942320) (lf 3375485)) (node (lf 16174686383) (lf 52232641372183) (lf 139105067180253) (lf 131956697071716))) (node (node (lf 1155205) (lf 11658900734477227950124) (lf 1153043565163249872) (lf 3211569)) (node (lf 516123) (lf 12027736546106405347334) (lf 68727060930637) (lf 3178845)) (node (lf 12483674284) (lf 14966972615) (lf 2023603) (lf 1638472)) (node (lf 12282388627) (lf 14564384969) (lf 140203773386943) (lf 12282388627)))) (node (node (node (lf 1204359) (lf 34638307680295) (lf 1810525) (lf 3227907)) (node (lf 3422724115) (lf 69823216705591) (lf 15906676901) (lf 3309885)) (node (lf 125905692598437) (lf 1477224663142154248) (lf 69826572574823) (lf 3457383)) (node (lf 4228259887) (lf 1712329) (lf 3080313) (lf 109963242962996))) (node (node (lf 1105927) (lf 101717107974313) (lf 2072797) (lf 3227925)) (node (lf 12147925125) (lf 46734412161093) (lf 16175128805) (lf 3375433)) (node (lf 10846928735012546469894) (lf 7315529805) (lf 140203773452463) (lf 3391859)) (node (lf 16040583343) (lf 51132995510293) (lf 17114816699) (lf 126457259802696))) (node (node (lf 13356032135) (lf 16845889723) (lf 17114587351) (lf 3457321)) (node (lf 12550627475) (lf 1026932878649892996) (lf 16712081609) (lf 3391829)) (node (lf 1333088032240467976) (lf 5436465223) (lf 16175177937) (lf 3506557)) (node (lf 1466419) (lf 1540282755446259734) (lf 1139548160517701820) (lf 131956831289446))) (node (node (lf 13758734477) (lf 12685058221) (lf 140752388292816) (lf 3375413)) (node (lf 778255) (lf 127008023060679) (lf 13429734148748914294828) (lf 3342685)) (node (lf 7315267629) (lf 14966972559) (lf 1859795) (lf 1884262)) (node (lf 29140480991253) (lf 136903762026697) (lf 9445881521099197104318) (lf 29140480991253)))) (node (node (node (lf 4630585349) (lf 1396149973036711958) (lf 1567320846287716428) (lf 3326211)) (node (lf 10403111059) (lf 8523341879) (lf 1892455) (lf 3440961)) (node (lf 125906229436549) (lf 14564270217) (lf 69826572574767) (lf 3342701)) (node (lf 7449468967) (lf 6107603027) (lf 2056315) (lf 136351522422836))) (node (node (lf 2617434119) (lf 101717040857256) (lf 16980353229) (lf 3178789)) (node (lf 1237015) (lf 55530236715013) (lf 16712081639) (lf 3490121)) (node (lf 100616656707719) (lf 7315628109) (lf 1144046262788145326) (lf 3424633)) (node (lf 3288719401) (lf 12544200348022960848916) (lf 68727732019293) (lf 139651399532616))) (node (node (lf 40134925950981) (lf 1548349) (lf 1144036915530088654) (lf 3244331)) (node (lf 10403094669) (lf 43435608825863) (lf 1080990369708572840) (lf 3539285)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 1007699) (lf 3408255)) (node (lf 3959873587) (lf 8191327264458147414166) (lf 1720444884832075838) (lf 136355548954736))) (node (node (lf 13892968591) (lf 1135011022429913260) (lf 15504023779) (lf 3506485)) (node (lf 29140078370853) (lf 127008023044231) (lf 132507057823917) (lf 3228003)) (node (lf 90673421238059478307602444) (lf 62127843434569) (lf 17114800375) (lf 2080894)) (node (lf 1387137825643986964) (lf 6376104027) (lf 141304359002353) (lf 1387137825643986964)))) (node (node (node (lf 10000343173) (lf 101717107859607) (lf 139103053766869) (lf 3514795)) (node (lf 1220629) (lf 105015844192430) (lf 1612349146651181126) (lf 3227973)) (node (lf 30239724216359) (lf 181425459019852) (lf 13503584177088541540430) (lf 3342703)) (node (lf 11879702695) (lf 14430150867) (lf 8523833435) (lf 116560447045686))) (node (node (lf 10134560903) (lf 4228358203) (lf 8523604059) (lf 3309861)) (node (lf 3691175943) (lf 11953940565911115702276) (lf 16711999657) (lf 3260747)) (node (lf 127005875298439) (lf 15906513101) (lf 62129856716849) (lf 3539321)) (node (lf 62125695672361) (lf 972894631594852500) (lf 1711436586065690684) (lf 136353669906516))) (node (node (lf 13490004103) (lf 4094074925) (lf 14832836817) (lf 3391789)) (node (lf 120958896783500) (lf 56630687948871) (lf 1941613) (lf 3473751)) (node (lf 163831125229612) (lf 100949364644900102929432590) (lf 679987) (lf 3539327)) (node (lf 12282405043) (lf 9076798001593970114710) (lf 141304358985919) (lf 139654620758136))) (node (node (lf 114358739894408) (lf 8523341883) (lf 59930162520101) (lf 3473719)) (node (lf 55528088969221) (lf 1646665) (lf 139104127590605) (lf 3391845)) (node (lf 11611185293) (lf 14027448521) (lf 17114783959) (lf 116559507521576)) (node (lf 101716973625493) (lf 8255168603) (lf 141304224751857) (lf 101716973625493))))) (node (node (node (node (lf 141838207991812) (lf 846776247694688404) (lf 14967070875) (lf 3162371)) (node (lf 1204243) (lf 8523341871) (lf 1603336999258325028) (lf 3440955)) (node (lf 10773348923201055662084) (lf 1477224663142154308) (lf 1135039063399170220) (lf 3359079)) (node (lf 8707709976289488437388) (lf 16174948557) (lf 2039929) (lf 138549740404776))) (node (node (lf 11074183301) (lf 9076626847213796245654) (lf 1810645) (lf 3227913)) (node (lf 12147925139) (lf 499761) (lf 16040911015) (lf 3211591)) (node (lf 56627600613383) (lf 1679437) (lf 140203907735759) (lf 3482023)) (node (lf 11745419407) (lf 14698569875) (lf 16980599003) (lf 136351656640566))) (node (node (lf 13355835527) (lf 12685107355) (lf 14967070935) (lf 3326247)) (node (lf 118209782145159) (lf 125907840311429) (lf 16711983305) (lf 3211601)) (node (lf 22542605918217) (lf 15906480269) (lf 1657386792527724592) (lf 3391869)) (node (lf 11879686313) (lf 1540282755446358086) (lf 1153060609606910172) (lf 136354743648356))) (node (node (lf 1417357) (lf 12685107381) (lf 122060556402896) (lf 3244337)) (node (lf 778267) (lf 12027736550504854511622) (lf 68727060930605) (lf 3244381)) (node (lf 1417261) (lf 16040714439) (lf 2056419) (lf 1736788)) (node (lf 1482805) (lf 16711885015) (lf 9445881521099734106334) (lf 1482805)))) (node (node (node (lf 9798992004) (lf 34638307680279) (lf 68725718605909) (lf 3252619)) (node (lf 5570207763) (lf 8523341883) (lf 15369543845) (lf 3350935)) (node (lf 99517145063557) (lf 1477224663142137864) (lf 62129856897103) (lf 3539303)) (node (lf 7449485359) (lf 1974481) (lf 3080313) (lf 125356405981236))) (node (node (lf 1543577607) (lf 136901614297269) (lf 139103053717709) (lf 3277077)) (node (lf 14295408773) (lf 55530505183301) (lf 16711999717) (lf 3408201)) (node (lf 10847144907794660253702) (lf 6241755205) (lf 131407143362735) (lf 3252619)) (node (lf 16040452239) (lf 1531274456545771588) (lf 16846119099) (lf 131954818023496))) (node (node (lf 7305658333200028598407) (lf 12550824091) (lf 17114587343) (lf 3522857)) (node (lf 14698111123) (lf 1630279) (lf 16712081577) (lf 3424597)) (node (lf 1333091880732508168) (lf 6376005711) (lf 16175177905) (lf 3539325)) (node (lf 3691421747) (lf 12617996332616565440534) (lf 1153060608667254972) (lf 136354877866086))) (node (node (lf 5301985295) (lf 139100905971885) (lf 140752254075088) (lf 3391797)) (node (lf 778303) (lf 118210990497927) (lf 13429788193594314162220) (lf 3318163)) (node (lf 4094009381) (lf 16040714383) (lf 1859763) (lf 1966192)) (node (lf 33538661720085) (lf 16711885001) (lf 9445881518900173848766) (lf 33538661720085)))) (node (node (node (lf 2483200005) (lf 1396146124410372118) (lf 14832853205) (lf 3350935)) (node (lf 14161207443) (lf 8523341871) (lf 61029808365639) (lf 3522881)) (node (lf 810742502202318980) (lf 7969930299079227113608) (lf 69826438291535) (lf 3211631)) (node (lf 4228243471) (lf 5704933395) (lf 8523849851) (lf 138550545711156))) (node (node (lf 4764917767) (lf 136351858475176) (lf 1826911) (lf 3195173)) (node (lf 3691175955) (lf 55531042086981) (lf 16175128777) (lf 3162443)) (node (lf 127005875314855) (lf 6241755149) (lf 1974385) (lf 3449251)) (node (lf 62125695688745) (lf 1531274456545656852) (lf 68727731888189) (lf 125358553464916))) (node (node (lf 1188972292462395396) (lf 4094124085) (lf 14967087321) (lf 3260715)) (node (lf 103364428988556) (lf 56630687899719) (lf 1117019166727536808) (lf 3359063)) (node (lf 385069) (lf 5302181903) (lf 1007667) (lf 3441023)) (node (lf 3691405331) (lf 9076798002144061571222) (lf 1720444884831944766) (lf 138554572243056))) (node (node (lf 113261375774854) (lf 1564735) (lf 15436906723) (lf 3522869)) (node (lf 55528357437477) (lf 963883583378350214) (lf 139104396091597) (lf 3309923)) (node (lf 11879686309) (lf 62127843418185) (lf 16712130775) (lf 98967321215016)) (node (lf 1387141674136010772) (lf 8255152219) (lf 17249067261) (lf 1387141674136010772)))) (node (node (node (lf 11074084997) (lf 105015642742935) (lf 14832853205) (lf 3547567)) (node (lf 46732801122323) (lf 139650796044462) (lf 1612349146651181094) (lf 3260741)) (node (lf 25841275035655) (lf 1695949) (lf 13503521126143398363182) (lf 3375473)) (node (lf 12819243183) (lf 14698586323) (lf 8523833403) (lf 117659958689846))) (node (node (lf 11208302727) (lf 4094124083) (lf 69825364418639) (lf 3326245)) (node (lf 5838659591) (lf 117111747322053) (lf 15503794345) (lf 3293515)) (node (lf 819750800968704134) (lf 14832738501) (lf 62129722499121) (lf 3187075)) (node (lf 7583703085) (lf 990909030104334484) (lf 1711436586065559612) (lf 139652204838996))) (node (node (lf 11342520453) (lf 8389107765) (lf 17248788697) (lf 3440943)) (node (lf 990895282450497676) (lf 56630151012359) (lf 68727060930661) (lf 3490135)) (node (lf 1433773) (lf 14027448519) (lf 1666398938913718322) (lf 1376296)) (node (lf 12550840499) (lf 14564384981) (lf 141304358887615) (lf 139654889193596))) (node (node (lf 936845489046913160) (lf 4228309039) (lf 55531981545509) (lf 3506487)) (node (lf 29140078338053) (lf 44535120453701) (lf 139104127590573) (lf 3424613)) (node (lf 15906218149) (lf 16174948559) (lf 17114783927) (lf 117659019165736)) (node (lf 103915996881045) (lf 104576584825608357357961242) (lf 17249050873) (lf 103915996881045))))) (node (node (node (node (lf 1106053) (lf 846777897163456660) (lf 16846119067) (lf 3187075)) (node (lf 1543675923) (lf 1040447) (lf 1603340847750348836) (lf 3522875)) (node (lf 10773348927599370608644) (lf 12101424440460528091144) (lf 1135037413527748780) (lf 3408231)) (node (lf 1433647) (lf 1712333) (lf 3080313) (lf 139649252048936))) (node (node (lf 13221666949) (lf 9076653869361651826838) (lf 16980353229) (lf 3326217)) (node (lf 14295408787) (lf 175926021685296) (lf 15503777959) (lf 3227975)) (node (lf 56628540203047) (lf 5436448837) (lf 140203907735727) (lf 3539313)) (node (lf 16040452263) (lf 1744981) (lf 16980598971) (lf 138550679928886))) (node (node (lf 11208417415) (lf 16845873339) (lf 17114587355) (lf 3375401)) (node (lf 100065692762246) (lf 125908377182341) (lf 16711983273) (lf 3342673)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 16175194349) (lf 3416479)) (node (lf 16174686381) (lf 1540282755446358038) (lf 1153060609606910140) (lf 138553766936676))) (node (node (lf 1679501) (lf 139100906021045) (lf 140752388325592) (lf 3227955)) (node (lf 516119) (lf 118211393167559) (lf 68726792429645) (lf 3277149)) (node (lf 3288703013) (lf 13893165199) (lf 2056403) (lf 1753174)) (node (lf 33538661834789) (lf 14564368585) (lf 9445881521099734106302) (lf 33538661834789)))) (node (node (node (lf 1409359877) (lf 34638307581975) (lf 68725718556749) (lf 3260675)) (node (lf 3422740499) (lf 4228309039) (lf 130307497435301) (lf 3375425)) (node (lf 125906229469349) (lf 14564270279) (lf 62129856897071) (lf 3178861)) (node (lf 4228243495) (lf 1728595) (lf 3080313) (lf 126455917625396))) (node (node (lf 2617319431) (lf 136901614297257) (lf 14832804045) (lf 3293461)) (node (lf 14295670933) (lf 55531042054213) (lf 15504023753) (lf 3424585)) (node (lf 10847144912193109417990) (lf 7315497029) (lf 140203773255855) (lf 3375481)) (node (lf 8781505959783715618958) (lf 1531274456545771540) (lf 1144052860663316666) (lf 136352864600136))) (node (node (lf 1122313) (lf 16845856923) (lf 140202699612375) (lf 3162411)) (node (lf 14698373275) (lf 47834058006599) (lf 16174882985) (lf 3473749)) (node (lf 1333091880732491784) (lf 7449747535) (lf 9445818464107209818288) (lf 3359103)) (node (lf 3959857203) (lf 119311441649815) (lf 2089087) (lf 138553901154406))) (node (node (lf 11745222791) (lf 16980091061) (lf 6913040483) (lf 3424565)) (node (lf 4228079639) (lf 127008023109831) (lf 13429788191944442740780) (lf 3514795)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 1728691) (lf 2031736)) (node (lf 1387141674136125476) (lf 1117012018962530504) (lf 9408965512754617893054) (lf 1387141674136125476)))) (node (node (node (lf 4630683653) (lf 1396149973036613654) (lf 16980353243) (lf 3416479)) (node (lf 14161240211) (lf 140200551866551) (lf 56631493189671) (lf 3547567)) (node (lf 1026915284316102788) (lf 647245) (lf 69826438291503) (lf 3285391)) (node (lf 7449600047) (lf 6107619411) (lf 8389615707) (lf 139650057355316))) (node (node (lf 4765048839) (lf 136351858458792) (lf 69825364451415) (lf 3227941)) (node (lf 5838659603) (lf 55531042021381) (lf 16175128745) (lf 3195211)) (node (lf 100617059360903) (lf 14027432133) (lf 62129856946257) (lf 3473785)) (node (lf 7583703087) (lf 990910679573217476) (lf 68726792364093) (lf 126458065109076))) (node (node (lf 1188989884648439812) (lf 8389107771) (lf 14967054545) (lf 3309867)) (node (lf 120956615032972) (lf 47833655336967) (lf 1117024664419893416) (lf 3408215)) (node (lf 483373) (lf 7449862223) (lf 811091) (lf 3473791)) (node (lf 3959840787) (lf 9076770979996205891734) (lf 1720444884026638398) (lf 139654083887216))) (node (node (lf 14027202701) (lf 4228341815) (lf 1876069) (lf 3359031)) (node (lf 29139809902597) (lf 1035941177416278150) (lf 139104396091565) (lf 3342691)) (node (lf 12685025453) (lf 1513254010252525640) (lf 16712130743) (lf 100066832859176)) (node (lf 103916265447589) (lf 6241869851) (lf 17249067257) (lf 103916265447589)))) (node (node (node (lf 13221568645) (lf 7010591510958326464662) (lf 16980353243) (lf 3383707)) (node (lf 46732801122309) (lf 4228358193) (lf 1612345298024710182) (lf 3293509)) (node (lf 56628003282983) (lf 1794253) (lf 13503584177088541343790) (lf 3408241)) (node (lf 11879702671) (lf 14295916691) (lf 8255135803) (lf 125356540198966))) (node (node (lf 13355786375) (lf 4228341811) (lf 6376054863) (lf 3211559)) (node (lf 5838921751) (lf 125908377215173) (lf 16712081637) (lf 3342667)) (node (lf 1035923583082487942) (lf 15906480325) (lf 1657386792662171728) (lf 3219847)) (node (lf 7583703081) (lf 990910679573102740) (lf 14020088513050138345532) (lf 126458199326806))) (node (node (lf 13490004101) (lf 8389107757) (lf 17248788689) (lf 3457327)) (node (lf 120958896734348) (lf 56630687883271) (lf 62129722662989) (lf 3539287)) (node (lf 1532077) (lf 14966989007) (lf 2056439) (lf 1474612)) (node (lf 12148170899) (lf 119311441764553) (lf 140204578824415) (lf 12148170899))) (node (node (lf 114361021612172) (lf 516151) (lf 59930162274341) (lf 3522871)) (node (lf 55528894341157) (lf 40136939708425) (lf 130307497500845) (lf 3457381)) (node (lf 12684992653) (lf 1712335) (lf 16577781975) (lf 125355600674856)) (node (lf 846777897163571364) (lf 14967087323) (lf 17249050865) (lf 846777897163571364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a3efc2d50789 0x88a10fc21f0ac6 0x434103422783b6 0x16542ea47e18156) (w 0xf1a3f2c2930fc7 0x5ec06a47e78722 0x154c1d647e982f2 0x154c2ea47eb8b72)) (q (w 0x1fbe3a386fa8fdb 0x11441e847f18e3e 0x1d4436a47f38af6 0x19da355c6ab0feb) (w 0x1d1c3a247f78ea2 0xa4408d82108ff3 0x18cc329810502b6 0x181430586070c1a))) (q (q (w 0x142c2e947fb800a 0x15842b385e48ffb 0x13c401382ca8fff 0x16942e283b70772) (w 0x9140684801873a 0x84a401c0d701be 0x19f4402c5d50aaa 0x1b7430c861b0eaa)) (q (w 0x156c1e348078db2 0x202e22383229013 0x159c1dc480d889a 0x734109480f8b8a) (w 0x1712409c0bf1023 0xe441d748158b46 0x20662bd83d4902f 0x1d0c40dc7510e9d)))) (q (q (q (w 0x11042de85d5103b 0x2fc1e4481f8b2a 0x201c1e348218722 0x208e1c880bf0882) (w 0xf4e1e9856107b1 0x126a1ecc44905ce 0xfac3b2482588de 0x1d8a1f5c76f0ec6)) (q (w 0x1cba413c76f07da 0x20a62c5874f0ea2 0x20ae36a87510d91 0x1ada416c7470d21) (w 0x168c2e4482f8e7e 0x20ce41583b09063 0x187e30f87290ab9 0x1ca638587250db5))) (q (q (w 0x1b2a41ac5570909 0x13143b748378e8e 0x20ee3b187691073 0x1d72416c82d0cd9) (w 0x20fe3b1883d897a 0xf14420c5530ba1 0x211615e83b69087 0xf4a423c5a30b8d)) (q (w 0xa042ea484985da 0x212622588489097 0x20c2426c7510d1d 0x644108484f8bea) (w 0xaf41df4191832a 0x21460e681f2832b 0x1732429c7510e39 0x1bb435e485589e2))))) (q (q (q (q (w 0x215e0ad831b0cae 0x89242cc5750b21 0x15dc2c8485b8266 0x217e0ef820090bb) (w 0xd6442148618152 0x424103435586aa 0x56c30a865886b3 0x19b43a387308cb3)) (q (w 0x2144431c58b1087 0x219e1cd83b890cb 0x1212434c57d0445 0x9bc2e4486b8ab2) (w 0x21be21883b890db 0x19b2438c17502c5 0x13d42e648738e8e 0x1bbc33948758866))) (q (q (w 0xec40f988778da2 0x1bfc39286ce90f3 0x21f624283b110f7 0x58a43fc26f0401) (w 0x21343a74881852e 0x220e37786d0909b 0x1cca442c4db0b99 0x162434988878e6a)) (q (w 0x222641b87308d27 0x1752445c7510e09 0x1694204488d8b36 0x22462138462911f) (w 0x56a449c55b0761 0x15cc2c846578cae 0x225e215846c912b 0x119a3a7c8530e9d)))) (q (q (q (w 0x1d3c2e948538806 0x226e215886c9133 0x3361d280cd0811 0xf1a1d2c8890b0d) (w 0x160c112489d8fda 0x21fe0ed887e913f 0x652450c7350e91 0x102c2de48a3885e)) (q (w 0x1d7c1168760914b 0x22a61408210914f 0x52433687470c91 0x22ae07c81bf03de) (w 0x1c522d6c5ad0ae1 0x1474417c31b105e 0x22be0788148915b 0x1d5436cc7350db1))) (q (q (w 0x1aba459c3c51163 0x168c2f246af8e6a 0x22de396860a916b 0x58a45cc0050ca6) (w 0x1ae245dc26704da 0x22de18d8005116e 0x1ae245ec1cd03dd 0x154424148bf8e5a)) (q (w 0x230e0ed82029183 0x231636587470d59 0x842463c5590421 0x19c03d48c9839a) (w 0x9a413881629197 0x233607c848484d3 0x262309c6150c25 0x155c240461583be)))))) (q (q (q (q (q (w 0x1b2c37d83ad119f 0x29400646fb8c2e 0x76c10088d18156 0x94c12e875f114e) (w 0x1bbc36e48d38412 0x217a46ac67d0dbb 0x3e40a4485f814a 0x23660f0816291af)) (q (w 0x232246dc5950b71 0x229c11348dd8502 0x15c246fc7610ebe 0x9740f848e18b4a) (w 0x23961c883c491c7 0x852473c5ab02c5 0x13942dd48e991aa 0x1aca476c25d11d7))) (q (q (w 0xabc1d646b38dde 0x16f42a983ae91df 0x186430d87490da2 0x1230dc66f0ce6) (w 0xeba305c60d0c16 0x1d242ad86190d9a 0x183630d85bd03e2 0x16f230cc55b075d)) (q (w 0xe842d6466f84ba 0x1b3632c871a8b5b 0x88a478c32f0b71 0xed246cc13911b2) (w 0x76c0ff48f38136 0x784125857091eb 0x78609c816311b2 0x19fa326c61d0c99)))) (q (q (q (w 0x187433a467f8c3a 0x19d645c815a8c3b 0x23d245cc4db0b71 0x8b446148f78222) (w 0x155430d81f091f3 0x194e329815a8c37 0xc6a47dc5510901 0x9940b146b98d72)) (q (w 0x154c2de48fd84d6 0x185c3658745075a 0x1c8e392872291ff 0x812480c2af0609) (w 0x1fbc35649038ad2 0x241e0df88d6920b 0x19b4365889303e5 0x9410049098c2e))) (q (q (w 0x5e60bc82009217 0xec2358c7250d61 0x8b447a48c5918a 0x243e1168226921b) (w 0x1752488c2a90761 0x245645489138aaa 0x181630386050009 0xf22303c7250c95)) (q (w 0x2cc1e5464b91d2 0x246613f8216922f 0x1b3248dc5a30bcd 0x17540cb851d04f6) (w 0x73410a491d8ba2 0x26c20583b8923f 0x248e2ad83c89243 0x1fa492c25d0b75))))) (q (q (q (q (w 0x15542de492780ca 0x19b43a281f11253 0x78c2b846178c2e 0x1c04243466d873e) (w 0x1d4432346ef8dde 0x208a33bc6770e8b 0x9fc46448238526 0x24b614385d49257)) (q (w 0xf52497c4dd0b71 0x9342b849318736 0x1b641e2424d849e 0x91612282729267) (w 0x16ac09e82970bdd 0x1d2c497493582c2 0x24e62058468926f 0x24ee00f802300f5))) (q (q (w 0x52249ec2a9077d 0x1d4437c493f8c9a 0x24b6220892c9283 0x7cc4a1c5590905) (w 0x226644c8540928b 0x251e1e485570935 0x174242cc3e510b1 0x1d3c2a149498a16)) (q (w 0x253639a87549297 0xa724a7c3e90b21 0x3224a8c15d02be 0x58a4a9c009000e) (w 0x228437e49558a56 0x121c4acc5bb12af 0x257622483d092b7 0x242e0ed890b1219)))) (q (q (q (w 0x257e1d0844507a1 0x160c06183a307ad 0x128439483c892c3 0x25963a3870692c7) (w 0x12e024804b0449 0x215a4b3c0f1040d 0x127a4b4c5150a2e 0x1cd4390496b8aae)) (q (w 0x150a4b6c7090a82 0x25b424e496f8e3a 0x25c62ad83cc92db 0x126a3f8c7f10a81) (w 0xe0423649738aa2 0x1bf24bbc42712eb 0x21ec24046fd8e6a 0x25ee26d85c692f3))) (q (q (w 0x1c2a4a6c94d0e11 0x2594365470b8e4a 0x25961be846a8d97 0x25f61be844908d5) (w 0x119a4bfc42908d9 0x1c124c0c4450832 0x13742dd47058e8a 0xabc26e895a8e8b)) (q (w 0x137437786d092b7 0x1bbe39286fe8da3 0x26c2e485690401 0x1bfe1d683b10816) (w 0x3c42b4897b090d 0x8824bdc2070402 0x228439949838272 0x22862c385bd0e67))))))) (q (q (q (q (q (q (w 0x25ac1e449858b2a 0x26263fa872e930f 0x262e16a85870796 0xe442c38989078d) (w 0x263e41487e2931b 0x81a498c3dd1261 0x259a4c8c01b003a 0x22241d749938136)) (q (w 0x11c09e48898b0e 0x1b5210ec1a3043a 0xf2424286d59282 0x250623782d5055e) (w 0x179a438c19d10e1 0x26562bc84a90aca 0x11b24cbc56d03fd 0x184c00249998676))) (q (q (w 0x266e22283d28c27 0xa724cec2d50941 0xa1c40f499f8486 0x220614c88809343) (w 0x8824d1c1130405 0xa642f389a5834e 0x8924d3c57d0b46 0x68e0ed82270346)) (q (w 0x26a62af85a702c6 0x260a4d5c46f0939 0x68c4cf49838b02 0x5e4101499f844e) (w 0x2316462830882f3 0x259a4d6c50b0a81 0x1a5c34a496784a6 0x26be237849e8d2b)))) (q (q (q (w 0x164c2e549b185aa 0xf1a4dac4db1367 0x1654220892d1162 0x76c4cf82009163) (w 0x26e62ca85bc936f 0x26ee01e804300f1 0x175a4dec0470441 0x1b441d849bf929a)) (q (w 0x1c2639a87088da3 0x1cd63aa84411265 0x1712499c59512b5 0x16542e9495b8912) (w 0x270e2ca892c9383 0x17b42f4852711cd 0xc6c45f869a938b 0x159424848bf8572))) (q (q (w 0x157c2f649c78b8a 0xabc3e345eb8bd6 0x11043f145ed8f62 0x840bd81169393) (w 0xf661f183d882f7 0x2122487c577121d 0x8b4485484987c6 0x246605f89189217)) (q (w 0xd5246cc58111b1 0x16040f04355887a 0x1846308800483c3 0x12304c6090009) (w 0x193c0ad40058c1e 0x193e328815a8c1f 0x5ca0adc65502b5 0x197c0cc41738cb6))))) (q (q (q (q (w 0x195632e81988ca3 0x7620ccc6610331 0x19a40ec465b8cce 0x1976340824083b3) (w 0x90232fc6830481 0x1a1c12046618d0a 0x199e35a831a8483 0xc6a334c6b70635)) (q (w 0x1af418d46818d76 0xc6e35f831a8d07 0xff21adc6c106b5 0x1bcc23843fd8dc2) (w 0x1a1e37b84708d0b 0x11c235ac6f508e1 0x1cac2ae44718de2 0x16863a085a08abb))) (q (q (w 0xd6a32ec7510cb9 0x1d441fe435b8ea2 0x5ce3a3817287fb 0x157232fc7470cbd) (w 0x1c94328455d8e8e 0x66634b81988ca3 0x1a8a120c6970481 0x1cf430746978e7a)) (q (w 0x199e39e86668c1f 0x18d2238c73d08e1 0x1cfc30446358e7e 0x193e39f864e8c13) (w 0x1892334c73f0cd1 0x1cb431546258e5a 0x18de39686368c57 0x1a6a320c72d0c81)))) (q (q (q (w 0x1cb4353469b8e5a 0x196e396865a8d47 0x18e2342c72d0d09 0x1c5c34e46398e2e) (w 0x1638b80048d3b 0x1a020adc71702b5 0x1bb431746818e2e 0x1a7e376869e8c5f)) (q (w 0x1842353c6ed0dd1 0x1bb434146118dda 0x18f6346863c8d07 0x189a322c68d0c89) (w 0x1a3431846278d1a 0x87e46c821e8c63 0x2512346c31f1001 0x3e424346b781f2))) (q (q (w 0x3e443581ee8d77 0x7440e786748d7b 0x7d40f880f70d7f 0x5e400e81168d83) (w 0x1fbc35e46e18406 0x250c0f746bd90e6 0x1d343a4861d0dfa 0x1ba607c84dd0b76)) (q (w 0x1bb613f80bf0425 0x1bc63ad867f0425 0x140c379c1810b91 0xefc19f85670deb) (w 0x1bde211880f0772 0x7c237ec2931025 0x1c5e0e685891086 0xa6a392c88110d1)))))) (q (q (q (q (q (w 0x168c45a85e90356 0xe6416b860a8e57 0x1a0a396c3c70796 0x1bb239ec43f0872) (w 0x434101473f839a 0x1d06099800c821b 0x118a37ac6f50b89 0x1d46226874786fa)) (q (w 0x120a400c27f0f31 0x7bc2a886710dde 0x210e26e80f90dd2 0x210a434c2a90779) (w 0x892374c6e90aaa 0x940ff48439376 0x25160bd80de91b3 0x15442dc49cb840e))) (q (q (w 0x27363f787f90906 0x273e1ca8393116d 0x155c10380f10909 0x27461da83ad0136) (w 0x27424e9c17d0a05 0x7c24e8c8370fde 0x275643988371126 0x19d2306c61b0c19)) (q (w 0x17a230dc11f024a 0x5f408b49d78b46 0x15a40ff8201004a 0x5224ecc5cd0b92) (w 0x48c4d549db8232 0x1a0c38884ee93bb 0x27861c983ae93bf 0x1cda4f1c1d50425)))) (q (q (q (w 0x5224f2c58f0c0e 0x275a4f3c47d025e 0x102c44249e98af6 0x98c0ad868893d7) (w 0x1a260ba811682b7 0x127a4f6c4350ba9 0x27c623789ef8246 0x126a4f9c0af0771)) (q (w 0x20a4fac46f0a16 0x155410849f780c6 0x18c02f808293f3 0x201640d880493f7) (w 0xb2a4fec5950e89 0x37c1de83410046 0x16642de49ff815e 0x280e2bd85ee9403))) (q (q (w 0x28160c5818d0ba5 0x281e0c5818d0bad 0x81c10281db0469 0x199c38784ec9413) (w 0x283600b84869417 0x13b2507c6670d85 0x17cc45a4a1182d6 0x28562ac849e9427)) (q (w 0x285e0c58189042d 0x286627382b50df5 0x16e250dc2571401 0x2876273832711f6) (w 0x26aa50fc035093d 0x1cda510c18d0312 0x16342418a238dde 0xd5c24d4a2588de))))) (q (q (q (q (w 0x287e0198a1e944f 0x1202514c2750421 0x3ec5064a2b88de 0xcb41998486941b) (w 0x8142b485c8945b 0x28c632c8712945f 0x16742ea4a339422 0xccc2404a3584f6)) (q (w 0x28e629185ea946f 0x171251dc39b0779 0x13a42434a3d89b6 0x16cc23d861e947f) (w 0x290e47d85ba9483 0x121a522c0290019 0xea430f4a478b6e 0x27964f2814e9493))) (q (q (w 0x17524a2c9451411 0x10d41e94a4b84ea 0xc9c19586fa949b 0x29361668a4c949f) (w 0x22d2528c59d0ba5 0x1c2c39b4a538a4a 0x13dc4234a558b1a 0xcac3f5484784da)) (q (w 0x1c442754a57864e 0x1c6c28e4a598d06 0x297612f867494b7 0x297e0d981b90cad) (w 0x160c17680c507ad 0x211c44085e894c3 0xeb2423c5a30be6 0x1fdc4024a638726)))) (q (q (q (w 0x29964ab8480900b 0x299e27383270b72 0xee41dd833d0595 0x23d4485811694d3) (w 0x4740a6490b845a 0x267c4a8890a94d7 0x19fc386490b921e 0x245640d8914933f)) (q (w 0x23fe4e8825311fd 0x352173c2e70645 0x1fa4e8c20502f6 0x2a40064a6d8386) (w 0x2016140880494df 0x14c246cc8d90401 0x27a445a8a718356 0x29ce01d831493d3))) (q (q (w 0x3253ac4010b5d 0x16542e84a778746 0x13d4216881494f3 0x2bc47e820094f7) (w 0x5ec2b7820494fb 0x289e1688a2694ff 0x2a0615684e70901 0xb82541c33f0595)) (q (w 0x49c10842e1806e 0x4a410a4a8584fa 0xd3c1a5849a950f 0x2a2e09882209513) (w 0x161a546c5531141 0xd9417b4a8f910e 0x2a4e04980d09523 0x1d4a54ac37b08d5)))))))) (q (q (q (q (q (q (q (w 0x17f42c84a978aba 0x22562fb88948b23 0x226626e85951131 0x246a54cc3911111) (w 0x17fc2e2491b8afa 0x2a7621183be9537 0x161a54fc4f10b89 0x23fe47f8aa18e62)) (q (w 0xc22551c4dd1485 0x9745514aa5855e 0x2a9e2a983c69547 0x97426e8a650b81) (w 0x2aa626d848094cb 0x2aae28682d10935 0xae2556c50b0bad 0x45a557c6050d32))) (q (q (w 0x1f7a558c20302f2 0x1cbc2c3496b92d6 0x26960d589a49567 0x243a55ac39b07ad) (w 0x26f60ed8577137a 0x174255bc047027d 0xd541ad4ab98a22 0x1fd428882cf06ab)) (q (w 0x1ca424d435b9036 0x40c31b86b89577 0x2afe394849e957b 0x275a3a7c74f0a7d) (w 0x26944734ac18ae6 0x2b0e44085eb0bd2 0x2b1623782af10f9 0x251a563c3dd10cd)))) (q (q (q (w 0x4fa4a3c7f51116 0x108c2e64ac98336 0x2b364a685d29597 0x23da567c9790761) (w 0x31455a48f784d6 0x15dc062890a956b 0x2b4623784829217 0x2b4e2ca88290ba5)) (q (w 0x2b561f1838908d5 0x2b5e1f983f9075d 0x1cba56cca230b0d 0x84c2c58adb8fee) (w 0x2b7e0e681f095bb 0xee2570c25d0dd1 0xeb2571c3b7004e 0x77c5224ae5906e))) (q (q (w 0x29161de82070402 0x2b9e1c483e308c5 0xb0605682c1077d 0x288e2c48a230901) (w 0x17fc574c38d08d1 0x15e429185e495d7 0x1a6034880295db 0x2bbe292844d0bd5)) (q (w 0x2b962c58ae50e61 0x12a2578c57f07ad 0x123c1de4af38a52 0x2bde21885ca95eb) (w 0x1c0a57cc5a31135 0x17f444d493f927e 0x2bf61bf846a95f7 0x2bfe1ea836307ad))))) (q (q (q (q (w 0x2c0630f866b03e1 0xeea560c5f11581 0x126a581c3b9067a 0x9242f44b058a12) (w 0xa042e9424f849e 0xf4402483d4960f 0x2c2e14082129613 0x10d42314b0d839a)) (q (w 0x122454e4b0f86e2 0x29c42f44b11901e 0x2c562b98b138bca 0x1c3458bc67f1151) (w 0x2c6e2aa8adc9633 0x2c762af85671611 0x214a58fc1cd0ab9 0xe042324405880a))) (q (q (w 0x2c861cf83b890a7 0x223a591c19d0a9d 0xa04153488f888a 0x111c2d48408964b) (w 0xedc2b385c48813 0x23aa593c3370676 0x60428248eb84be 0x2cae0df85429653)) (q (w 0x2152596c25d0b81 0x50426a4b2f84de 0x2cce17b83d09663 0x151259ac3a107a9) (w 0x11a259bc5cb09b6 0x102c59cc43506e2 0x2cf62ff88549677 0x171259fc5830451)))) (q (q (q (w 0x2d062d184f10be6 0x2d0e240840b1479 0xeda5a2c1eb0ab9 0x17d440a4b478846) (w 0x4d41124b498846 0x2d3622083c49697 0x4ba529c44d14a5 0x8ac1004b4f8c82)) (q (w 0x8ac08788c296a3 0xf541798a7696a7 0x35a53bc57f07a6 0x19d25aac42900ce) (w 0x2a1410a8277010e 0x160411046758422 0xb540a2830896af 0xfcc18d4b599362))) (q (q (w 0x13745114b5b8666 0x27404f86129447 0xe7c054861496bb 0x105c1d0888e96bf) (w 0x2d861c08322911f 0x220448d437b86f6 0x2d8e40482129237 0x17140c0824302c5)) (q (w 0x1afc0f84b658b92 0x13fe27f84908d7f 0x1702422c4211089 0x21cc13081ef02de) (w 0x5841394b678ff2 0xdc1e4416182ba 0x1cbc33f87f5042a 0xb8a139c0c10e76)))))) (q (q (q (q (q (w 0x1b743f34b698696 0x2dae40980bf0cfa 0x25025b6c68f054d 0xfb444a49418722) (w 0x2dc6205898496df 0x216a5b9c0b10219 0xabc242485b818a 0x2dde26d848296eb)) (q (w 0x80a420c841078d 0x50411a4b798ade 0x2df6197830496f7 0x17aa4dfc9bf0939) (w 0x22525bfc509086a 0x13ac2dd4b8187ca 0x28e62fc8a389707 0x221247fc2af11fd))) (q (q (w 0x60c281488584a6 0x10ac2e44345868a 0x2e1e2b383bc970b 0x172249ec09b1279) (w 0x218c0f74b898862 0xd7e1af846c90c7 0x27aa5c5c44b08cd 0xf744374b8d84a6)) (q (w 0xe142364b8f8736 0x25364a689489723 0x26f25c9c40b15c5 0x17e43a849bd845a) (w 0xce619c8b268ea3 0x216a55ac5831569 0x106c346485b8b06 0x28662078a188d1b)))) (q (q (q (w 0x299a423c57d108d 0x15ec4f44a678652 0xd6e21e835a93d3 0x293a561c57d1585) (w 0xca450e4a4f8652 0x295e2078a56943b 0x242a1adc37306b5 0x3e4432490b845a)) (q (w 0xcf41a080da964f 0x233623788cc972b 0x2bd2597c42b165d 0x17242e68a2f0ace) (w 0x2bd6057826f0862 0x8040148151022d 0x159c2b4817d077a 0x9bc4368a2f0b9a))) (q (q (w 0xec20a8c431015e 0x2e3435d4b97968a 0x20dc3f786bd11de 0x37a5ccc58d0e62) (w 0x4040f94345868a 0x2e762fa88b49737 0x7d25cfc5f915d1 0x102c12983af10ee)) (q (w 0x34243bc5c50b8e 0x5ec08b80dd0012 0x169420f886c81bb 0x1b2e36589b09743) (w 0x1ac43778b590909 0x23bc36486cf1116 0x17325d1c46f0722 0x8b442e4ba5867e))))) (q (q (q (q (w 0x11a41c483ee974f 0x231c24e4ba988ce 0x62e0c6818b118f 0x2c0c014848d0595) (w 0x2eb616a849a9757 0x15f42b84baf88de 0x109c1914bb18b46 0x22225dac4171767)) (q (w 0xb541e448898aae 0xab426f8480976f 0x2c45374bb98aae 0x15ec1d083da94df) (w 0x2e40ea82149777 0x103c47883ac977b 0x29725dfc7f9106e 0xebc1d685bd002e))) (q (q (w 0x148252ec7f9106e 0x18a40504bc18326 0xd341854bc38c0a 0x41a5e2c2cf11ca) (w 0x23043a24bc782ce 0x15e44aa84a89183 0xd7e1af846692ab 0x2f0a2f8c5f11169)) (q (w 0x273a5e4c0b90182 0x138c1d783b50562 0x10ac2e54bcb8b6e 0x15ec22583da979b) (w 0xe142148468979f 0x6240c9854297a3 0x2ae62a98ab897a7 0x1ada5eac3dd168d)))) (q (q (q (w 0x76c5a84bd78fde 0x252e4a585d696a3 0x120c19784e110ad 0xbac4af4bd9890a) (w 0x10dc2e84bdb8afe 0x2c6c2e94bdd8b36 0x2f8635482e297bf 0x2f8e21b843d10ad)) (q (w 0x2f963a68695054d 0x1cc25f3c56b0779 0xf843b346fb8df6 0x190c09643e18ede) (w 0x190c0954be98c22 0x287e0438a1f0c22 0x18825f5c2d9093d 0x184431d4bed8c0a))) (q (q (w 0x4aa5f8c10517df 0x1642095c6530c82 0xcf45d24bf387ca 0x2e9607c81f2867b) (w 0x136c26e84910ed1 0x60406f4bf58ada 0x1b8c20841838306 0x545f84bf78cce)) (q (w 0x14fa5f8c1ef03e2 0x206c28885d1069a 0x2fe639b87230e5e 0x2fee21e82cf0789) (w 0xb5416b8b5d0d0d 0x2ffe11588f497fb 0x1472600c0871785 0x22042f74c03831a))))))) (q (q (q (q (q (q (w 0x301e15588b6980b 0x2dca5a5c5811695 0x1a8c1714b738456 0x48c4644c098d72) (w 0x30362ca87fc9817 0x174c3f1843b12d1 0x30462728856981f 0x88a609c1230299)) (q (w 0x120a55bc221156e 0xfcc42b493f927e 0x305e16a8304982b 0x2f8260cc5790bcd) (w 0xb3448b4be18c26 0x245e2c084a90452 0x245260dc3990ab9 0x245639d872f0cfe))) (q (q (w 0x2b8a5eac39b17a9 0x88260ec4230736 0xf0c10b4c1f83b6 0x5b40b884829843) (w 0x20b641682a69847 0x30960e781d10c35 0x19fc0918a151151 0x2856397888b0e76)) (q (w 0x25aa613c2af1199 0x2fb402b496b85aa 0xb7c060898697db 0x30a631b8652930f) (w 0x30ae2cb840d0b71 0x3082616c61b0291 0x1cec50a89150cfe 0x215a610c1230502)))) (q (q (q (w 0x1c144d54c2f8a1e 0x6fc5b6470591ae 0x16542dd4b6d8fee 0x84c0438bf09863) (w 0x4a40e68c0b03e2 0x97446e88eb0e8a 0x1d6c30e867f0b2a 0xa0460687530ff2)) (q (w 0x30ce07881f49817 0x1d142a0829f0ff9 0x1c2c3fc871d0eae 0x142c26e87071116) (w 0x24141824c358b2a 0x137c42b49058902 0x20243784c3789c2 0x22ce45989488de3))) (q (q (w 0x1d542ab87091759 0xb5428589491166 0x30e607c81ee9167 0xa9a61dcbe50e89) (w 0xbda426cc0d109a 0xabc1d84c3d808a 0x31060128114987f 0x298a621c1cf03dd)) (q (w 0x311e1578c45881a 0xb541cb84370789 0x283e50783789893 0x312e07d82b70909) (w 0x313609282df135d 0xf12627c27b14a1 0x1192628c34b1572 0x4843054c538716))))) (q (q (q (q (w 0x6fc2a24c558ca6 0x31660df82a698af 0x316e2cb83f30b71 0x31762cc82590b75) (w 0x89a62fc47f03dd 0x5a442b4c618456 0x3196007860a98c7 0x288a633c5951291)) (q (w 0xa9a634c46f055e 0x31b612f8c6b837a 0x18fa637c0310c15 0xca42a24c718c9e) (w 0x16e4194853e98e7 0x1c8c39887f909c6 0x142c5694c758e6e 0x31c6638812c98ef))) (q (q (w 0x195a63cc09b0771 0x1ff263dc28504f6 0xe445df497392e6 0x7d407986c098fb) (w 0x32061a9831a98ff 0x1272641c693054d 0x4845e14c858aa2 0x3226060860a990f)) (q (w 0x322e15381431191 0x12724c3c129130d 0x1512646c18f032e 0xabc41a4c8f82e2) (w 0x324604f860a906b 0x532649c3530a85 0x32561718031006e 0x150a64bc34b1925)))) (q (q (q (w 0x300264cc357069a 0xe444c683c5006a 0x326e2c6872f0fea 0x2f7430f851313cd) (w 0x19a4322808f0b36 0x325435286a90c12 0x324a4f3c0351036 0xf1440d89e718a2)) (q (w 0x2dc30449e78fea 0x325c01a8c950d4a 0xec415b898d078a 0x1fd439b87230722) (w 0x193439888370e5e 0x1512649c58d0e76 0x1b8c20984dd06ee 0x2b5c64c86670d86))) (q (q (w 0x1cdc39181bf1926 0xe441d883af065a 0x1b0e2c68731106e 0xa9a649c5f513ad) (w 0x325e0ec823f047a 0xeb244dc5ff1135 0x147a51bc2b5146e 0x50c4d589af06a6)) (q (w 0x1c4c38d8a11144a 0xd4c53c49af9442 0x289621e83c51423 0x1a0634086e70825) (w 0x228264ec3190825 0x32862068c9f8b2e 0x762651c4e90b75 0x62409741d9847e)))))) (q (q (q (q (q (w 0x52a11fc14b029e 0x1b8c2094ca5806e 0x2cbe2ff8b2e994f 0x2e0a654c7c90fae) (w 0x199c42b870f0b32 0x16642dd4b83881a 0x5340aa812e9957 0x32b611f8bc7020e)) (q (w 0x329e3338b83194d 0x532654cca90fb9 0x2aba5e3c14b178e 0x175a657c01305fe) (w 0xd4c42b4cb18932 0x3fc0fa4cb394f2 0xfd46404cb584b6 0x184463d85d50bae))) (q (q (w 0x263c0cb8cb29903 0x206c4964cb394f2 0x16343978cb787ea 0x1db42c9889a9973) (w 0xd4c16d89e70ba2 0x18143338a5f0172 0x206c20986e30d4e 0x1fd41e28035065a)) (q (w 0x1c8c39d864d0ee2 0xadc4c683af0e6e 0x1cc441b83b1055e 0x1cbc40d8a350722) (w 0x97c65149e78b1a 0x279c2ca8cb31947 0x206c3fc875f146a 0xcb439787f5078a)))) (q (q (q (w 0x1cc441b83af0762 0xebc65c83910b1a 0xe442c68731106e 0x2be62fa8af893cf) (w 0x32e63af87730ee2 0x184c64b81bf135d 0x11bc30f808f0c22 0x98c15349af9116)) (q (w 0x11f402b823e84c7 0x1aa430f86450c4e 0x26bc5f082e3011e 0xcb43fa83c5006a) (w 0x52407a826288fb 0x187c10681d314be 0x2f84345846f0246 0xd423e80b90c22))) (q (q (w 0xfd420687f5078a 0x1cbc4c683910632 0x163439d864d0d2a 0x184a106c2af056e) (w 0x98e01a831b016e 0x1d8c36184b50ed9 0x1cc441b83b1055e 0xb6c3b583910b1a)) (q (w 0xf14196898d04c6 0x83415b872f0fea 0x20dc1d783b113ce 0x8361c8858d0e62) (w 0x2f7417184950c3d 0x104c40d831907ea 0x1a6434d86970dca 0xcb455782b9011e))))) (q (q (q (q (w 0x98e3fa83c5006a 0x1ae431986411959 0xbfc16a8cb70cce 0xd41968263059e) (w 0x1ae2131c7f5078a 0x32bc55783f5178a 0x98c05c884b0c16 0x1acc40d873b0c9a)) (q (w 0xf1401a832d0e72 0xe442c6872f0fea 0x13043b64263931a 0x643b1814f037e) (w 0x98c23ec2b10026 0x1da42c6873b0c9a 0x52424c812e84c7 0x16ec18d816f0c8a))) (q (q (w 0x5540dc825f06a6 0x32cc53c87e50b2a 0x193451a8263081a 0x206c39887f90e76) (w 0x1fd41e28035065a 0x26341c8858d0e5e 0x2dc55742639972 0x2e46564627806a)) (q (w 0xc6c31e86450c26 0x189c16782ff05aa 0x98c206847d006a 0xf1439d864d131a) (w 0xec4196872f0fea 0x16343988837075e 0x2a7a131c7690722 0x2d043c8447d8b46)))) (q (q (q (w 0x189e3ca87970f1a 0x103442b8257194d 0x18f612b8caa8c67 0x1a2e15882cf116d) (w 0x3202106c20d04c5 0x47c42b42638c26 0x2d3c329469785b6 0x168c2f9886c8d87)) (q (w 0x1eb425787ca8dcb 0x292c11147958f86 0x53a4d7c55f0b26 0x300a4f3c00f002a) (w 0x279c0df81b90d9a 0x24541a981931936 0x193461082810bae 0xe443fa83c50e76))) (q (q (w 0x1634397881b146a 0x8fc1438cb0922b 0x6cc0dc86530c82 0x3c00a89e70296) (w 0x28d448a8c01006a 0x206c39d864d041a 0x1cbc3fa83c5006a 0x24564c683910b1a)) (q (w 0x178c44081830a9d 0xe345cf85f90452 0x1d843b681db0afa 0x283c1864a4b8ee6) (w 0x4645254b4f859e 0x279c0a581b1037e 0x26c64d800f002a 0x19344c680b30816))))))))) (q (q (q (q (q (q (q (q (w 0x14fa0a5c58d0e76 0x7d2525c34b06a6 0x244a5e2c0f304b6 0x7cc0fa814f053e) (w 0x194a610c0130032 0x7b412d81490326 0x297c14382a70bae 0x27c04e860b0c22)) (q (w 0xcb461082629903 0x2c92131c3b1178a 0x18443298a5f04b6 0x5a40fa4c218c16) (w 0x281c3294c9781e6 0x166c18d4a07992e 0x325e2eb85d506a6 0x53c2ac8c23195d))) (q (q (w 0x194c07981f303ea 0x28d45038c97052a 0xa7c32c8c96940f 0xd4c340429f8366) (w 0x329e2ea85d70b36 0xbfc16a812f0299 0x194c34f86410572 0xa7c653828518f6)) (q (w 0x1a2c145888c853f 0x3e40798aaf0ff6 0x19fc0e680b910a2 0xd440d873b0c3a) (w 0x263439787f5078a 0xe441d783b1065a 0x1fee2c68731106e 0x187a640ca351901)))) (q (q (q (w 0xaac3458bfd0b36 0x32be04e8391055e 0x28d446e811b1841 0xd439d867f0d2a) (w 0x26341c887f5078a 0x27c2c6872f1036 0x1fea46ec915013a 0x281a3fdc85101ee)) (q (w 0x1fbc39d861d0c9a 0xebc1d8832d1036 0x184c3058731106e 0x1cbc3fa83c5006a) (w 0x281e4c683910b1a 0xeb435d8b8d0d79 0x308628985d6971b 0x32c617f82d5047d))) (q (q (w 0xd43268a35053d 0xcb44c687f5078a 0x20dc1c883af0762 0x7c4397881b0e62) (w 0xa7e2c6873b0c3a 0xa7c20682591965 0x3cc50381d103e2 0x1cec30e80f701f2)) (q (w 0xec419687f5078a 0x1cc441b8391075e 0xa7e2c6872f1036 0xa7c0f981d104c5) (w 0x206c39d861d0c9a 0x1cbc3fa83c5006a 0x20dc1c883af131a 0x3202131c58d0e62))))) (q (q (q (q (w 0x193434a8263006a 0xe443fa83c50e76 0x1634397881b131a 0x1cec30e87fa84c7) (w 0x245413188dd0b1a 0x7641a9868284c7 0x7662aa89130ba2 0x194c52f8283054d)) (q (w 0xfd430f81cf03ce 0x2abc16a868b0d6a 0x3dc07c860b0c22 0xa7e01a832d0722) (w 0x32c43fdcbed029d 0x1824308863f14be 0xa940a748dd806a 0x7d40e788dd0026))) (q (q (w 0x1a545e2829f03e6 0xec439d861d0c9a 0xf143988837075e 0xe442c6872f0fea) (w 0xb3c15c429f931a 0x1b8c37386670d3a 0x1ad234ec32d0826 0xb3c16a89158d06)) (q (w 0x1a6416d8470940f 0x187c50382b9117e 0x11c6196869d0b6a 0x8344c680b7053d) (w 0x297c5f6814c841b 0x9e432e429f8c22 0x2ff435a8497053e 0xe441fa83f70c3e)))) (q (q (q (w 0x3e404f809d0c22 0xa7a34cc1ed03d6 0xfd42d0429f8c36 0x1a760f7861f04aa) (w 0x194a503c57d0451 0x13ba0ddc1bb036a 0x103435c4bed8666 0x5cc14f4c81881e)) (q (w 0x18440e781e914be 0x310e12c8c4282e7 0x32ce13c82830ca5 0xa9c19481470619) (w 0x7b434c8cb30826 0xeac5ae86eb01e6 0xa9c141812e996f 0x73c0f48a5f0292))) (q (q (w 0xe4465b869d1977 0x1a765fe82d516ba 0x32de28f8c850cb9 0x6cc52f80e117c2) (w 0x104c15383170286 0x7ac0f686991966 0x1844305888b01e6 0x1bac38d8087013e)) (q (w 0x327234cc03516ba 0x73c32e4c9d862e 0x6e452f8cb304aa 0x182c1fa83f70ff6) (w 0x297c6164cbd8c22 0x5cc0f7825b04aa 0x32f420983350666 0xcd664e8be10c22)))))) (q (q (q (q (q (w 0x7b434c8cb318b1 0x1cc434e833501e6 0x187432686950e5e 0x161c39c86b30e76) (w 0x2d7437586110c16 0xd404f86090c7e 0x32ac52f4699810e 0x1a7665984eb054e)) (q (w 0x1a740798cbb03dd 0xd2c1a982db1656 0x974650840f0636 0x187432686950d32) (w 0x1c8c39887f90e76 0x184430585870e6e 0x182431f8b5d0e26 0x1a660438035013e))) (q (q (w 0x194c1808bd3120d 0x96c12a833509da 0x1af4516823f04ba 0x1a6407c86bb119a) (w 0x1874326872f0756 0x1c8c39887ef0e76 0x1bac30585870e6e 0x182431f8b5d0e26)) (q (w 0xcd60438035013e 0x32cc2cf8a5f054d 0x7ac0f6861f0d16 0x2ff41558cb101e6) (w 0x18fc308860b0722 0x32da2cfc09f0c12 0x5640a181bf01c2 0x7b4659829f054e)))) (q (q (q (w 0x182c44580f303d6 0x95446e4143810e 0x50c0b981ef053f 0xc5c197833117c2) (w 0x21c04f859f155e 0x50e01a8b5d0e36 0x7bc0e78a5f0ff5 0x50c07c88ef053e)) (q (w 0x1cbc1c88335075a 0x1cec30e864d0d2a 0x18442c38731106e 0x50e0438035013e) (w 0x5ce07380e10cb9 0xf1410682630285 0xe442c3872f0fea 0x52c3af4143931a))) (q (q (w 0x98c64d8017075a 0x161c3988837041a 0x4ba0a1c1430722 0xb3c16a831b0c8a) (w 0xec41968aae8297 0x83c153420d875e 0xa7e05f898c84c7 0x1b943ca41438286)) (q (w 0xcd621f86808663 0x13f42be888113ad 0x168c54f85c50f46 0xcb456b83348b3f) (w 0x20dc1c883b1075e 0x271a19ac58d0e62 0x2cf42ff82531866 0x167c3b4464589e2))))) (q (q (q (q (w 0x9a42e646998bea 0x2e7423485270a92 0x1e7c3e1842b0afa 0xb5c34545498bea) (w 0x3a41e4869d8556 0x1b9604e83910872 0x17d42a4842b0b3d 0x15260a18771086a)) (q (w 0xdf42cfc5a50645 0x17fc5e884691536 0x1f243eb84f10856 0x50c21a85490fba) (w 0x1c443538c9c8a93 0x2f1451684ed1416 0xe441d786b715ae 0xc465246a781f2))) (q (q (w 0x2d743cac0bd0792 0xe4421f84390636 0x3e43fdc2b50fbb 0x1fbc41b8b8c91bb) (w 0x1cc41c885f511ba 0x1cbc3fa873b0c9a 0x1fbc35387710b1a 0x1cec30e8731106e)) (q (w 0x15243b981430b1a 0x1a9e22081428a93 0x3b415345498a92 0x2abe196868091bb) (w 0x32641d783b115ae 0xcbc2a24b8d837e 0x1b9445f8bfd864e 0x30b621c809f1932)))) (q (q (q (w 0x30ce340833318e5 0xe4421c8c2d075a 0xfcc6194c2d9932 0x30b45c64c339932) (w 0x20dc0a18391037e 0x1c8c39787f50e62 0x15262a4858d0e6e 0x12725c6c0bd0791)) (q (w 0x7443094c2d8c36 0x1adc0f982b716b6 0x10fc07c83af0762 0x1fbc3fd8b5b8722) (w 0x1e5430e8731106e 0x193439787f501f2 0x1fee1c8858d0e76 0xeb451683f30825))) (q (q (w 0x2d6c5ae86eb0ff6 0xe442a480f90f2a 0x1cec30e864d0286 0x1fd439887ef106e) (w 0x1bb22a4c58d0e5e 0x1cec0e687fb8cfe 0x15262a48a2d8b1a 0x13aa60cc5231831)) (q (w 0x1c3c639c31b1932 0x1b0430286130366 0x7440fa80f7178a 0x297c5354c9b83e2) (w 0x22fc341885700a2 0x1c3c0d9860e94d7 0xb401984eb029a 0xd341ab83c91656))))))) (q (q (q (q (q (q (w 0x326c535ca6b06a2 0x3dc2aa81cf0b76 0x9745e281f503e2 0x51c0a281989937) (w 0x2b5c2078c9a828f 0x187432683af0762 0x1cbc3fa87f90e76 0x1cc441b87370e46)) (q (w 0x1f720ccc3910b1a 0x15541d585bf065e 0x1f722dfc1eb03d2 0x16fc1d68c9b881e) (w 0x1fe439d864d03d6 0x1cc441b872f0fea 0x16fe0cc83910b1a 0x2d9c2e0832f18e5))) (q (q (w 0x97450d8a5f1942 0x1cdc39187310ff2 0x2d7430887130b1a 0xeac2df809d013e) (w 0xcbc53545bf8332 0xe4450d8ca10b82 0x1cc43fc873b0c9a 0x1cdc391872f0fea)) (q (w 0x1b9445f4a6b8b1a 0x7b453546e5813e 0x19343fa879501e6 0x1cbc1d585bf0e76) (w 0x66404f83910b1a 0xc6a2dfc1430a92 0xc22535cb5d087e 0x2e0a639c2d700a2)))) (q (q (q (w 0x237420781b3037e 0x1cec34a843f1707 0x7b42c687310ff2 0x16fc1d68c9b01e6) (w 0x1cec32681430332 0x20dc2a4872f0fea 0x6661c8858d0e62 0x28643ca87dd16b5)) (q (w 0x50c1c8819901f2 0x20dc39d861d0c9a 0x1cbc3fa87310fde 0x12820ccc5490b1a) (w 0x10fc64045498246 0x2edc17f8cac8b7f 0x184c04782ff8792 0x2ea43b647dd8572))) (q (q (w 0xcd619a814296b7 0x22fc5c6c2d71719 0x1a7c31d4ba98002 0xcc1858bc70572) (w 0xd441a683c9005a 0xcc1e44c9b8002 0x18ec16b8051178e 0x464d8683117e)) (q (w 0x32960df8c329937 0x32a2656c40b0c4e 0x329420584350d32 0x163439b8723195a) (w 0x109c52983228d33 0x17d43138791082e 0x5c44ef44278f2e 0x2cac1538541064e))))) (q (q (q (q (w 0x9d42848427037e 0x17d42be85e90bca 0x109e3cb87890b46 0x10e421f8c9b116d) (w 0x18ec32182fe8c4f 0x1cf464d88bf010e 0x10e421f80170c4e 0x1e5e423876c85ff)) (q (w 0x1e7c3cc84c10f45 0xbfc15587730f2e 0x1e5e3b884350722 0x1e5c0df8bfd05fd) (w 0x10d421f8439084e 0x1fd439d864d0d2a 0x1c8c39c86b30e5e 0x1dc434c83ad0e6e))) (q (q (w 0xe442c68731106e 0xcd40cc81430882 0x7543458c08866b 0x246437683c90246) (w 0x4841c880bf087e 0x1fd439d867f1232 0xec41968ad70e5e 0x1cc441b8391075e)) (q (w 0x14ac5ce44278b1a 0x2e44f1468b8af2 0x6fc4f38bc28d33 0x1e3c25587908f2f) (w 0x1a745f0478d8f1a 0x3c186478f802e 0xca46548bc30662 0x1e3c1d6840b0d02)))) (q (q (q (w 0x48409187970f1a 0x19fc13f89190d32 0x1cc441b873b0c9a 0x2fc1e487390d66) (w 0xe442c6872f0fea 0x10e421f8441084e 0x1f3c25587d48663 0x1a6409081230f2e)) (q (w 0xcc43e3827f1232 0x163439d864d0cfe 0x50c0cc8335084e 0xcd60e9861e8663) (w 0x2f1a3c6c16f020d 0xd441e48033005a 0x18a431686670c72 0x1fd400180010142))) (q (q (w 0xcd62cc83348c5b 0x220231cc0bd1801 0x8142f4878f8222 0x1db40ed857d0bf2) (w 0x10d43b987610ed2 0x94c62b875f0136 0xcbc63e85c10b26 0x6640a182ff064e)) (q (w 0x1cbc3fa873b0c9a 0x1cdc39187390d66 0x1cc441b83ad0ff2 0x237217fc3910b1a) (w 0x1ad23cbcb830372 0x41c30f8149092e 0x95c12f85b514be 0x320434186370f2e)))))) (q (q (q (q (q (w 0x300404583c906a2 0x1a540cc83911786 0x1cc43fc873b0c9a 0xfcc2c6872f0fea) (w 0x18ca083c40f0286 0x6cc0dc81bf087e 0x41c35ac9e70c67 0xbfc1f9840f0c5a)) (q (w 0x19340cc81430722 0x1cbc39887f90e76 0x1a6464342ff8b1a 0xeb400b827f1232) (w 0x1cec33f81990722 0xbfc2c68731106e 0x41c09089188c5b 0xbfc2c6873b0cfe))) (q (q (w 0x18b420786b50c5a 0x1fe439d864d0286 0x41e353858d0e62 0x1a6c3ee84710791) (w 0xc6c31d8643016e 0x10fc39e86270d72 0x1e5a17fc7f51936 0x1cbc0cc82ff087e)) (q (w 0x1fe439d864d0d2a 0x2b5c1d887390d66 0x41c1d7840f0286 0x163439888370722) (w 0x4c319814e85ff 0x103c1d887f90032 0x1cc441b8107075e 0x50c2c6873b0c9a)))) (q (q (q (w 0x195a17fc2ff0722 0x109c17f447184fa 0x41e1988143020e 0xbfe0a6802d0791) (w 0xcc64e689670b81 0x109e34b8a210291 0xf241a88c0910ae 0x11fc27487951802)) (q (w 0x32842de85c10b32 0x1cec32681990286 0x222c3fa8a190ff2 0xeb415b88ef0e5e) (w 0xe442c38731106e 0x22c5e14627820e 0x11fc23c87950c3e 0xfee3fa83fb18b6))) (q (q (w 0x11e60a683010a89 0x54625846f047d 0x18b60508001001e 0x187c0eb84270cad) (w 0x222c24185b309d2 0x15c0a6442788de 0x1ae4341862514be 0xd44312cc090d2e)) (q (w 0x18ce00180870792 0x297c1a8811d05fd 0x18a431786670c1e 0x18cc08ec0a11786) (w 0x189c15b825f07f6 0x2a6447783ad1436 0x19340cc81430722 0x28643fc88370e76))))) (q (q (q (q (w 0x1cbc3fa81070e62 0x18f431242ff8b1a 0x302421380f508fe 0x1fd434180b70792) (w 0x2d6a1fdc00307e6 0x18963b9876d0bf2 0x50c1c8843f07f5 0x1fe43f7873b0c9a)) (q (w 0x163439787311432 0x41c15782b705fe 0x325431e8a5e87f7 0x31343ca83c908fe) (w 0x1a0c351860b017a 0xabc1fd843f0d72 0x1cec3268391056e 0x41c3988a190ff2))) (q (q (w 0x1634397888b0fea 0xfee0a182ff07e6 0x11bc2138a410901 0xa9c0c7814a884f) (w 0x3b432e414b8292 0x16cc2db814b14be 0xd446048683090e 0x11e428d414b87e6)) (q (w 0x51e3268145028e 0x5345a78bc10a81 0x297c14180eb028e 0x2904521825710ae) (w 0x109c604814b01ea 0xf241a886830e32 0xc043808b0112 0xfcc3fa864d0d2a)))) (q (q (q (w 0x18ac320862c8113 0xfec1d880890b7e 0x1cec32681990722 0x28643fc87ef106e) (w 0x1acc39781070e62 0x163439b87230e72 0x50c220814305fe 0x3ae14488568113)) (q (w 0xabc07580f5147d 0x46c09183511812 0x2e45de86990792 0x1cec33f83910006) (w 0x1fd43988a190fde 0x41c04485890e5e 0x1bb20a3c14307e6 0x1cec33f84850ab2))) (q (q (w 0x162439883fb0fde 0x4720a5c1070112 0x52c00a8a4103a6 0x1cec326819909d2) (w 0xfcc39787f51432 0xec417f81470286 0x1cc441b839107f6 0x22608380890b12)) (q (w 0x283412b825f0239 0xfec1d880891486 0xe4417f83f3028e 0x1cec32681990286) (w 0x28643fc87ef106e 0x162439787f50e62 0x66465c4089820e 0x2260a184410112)))))))) (q (q (q (q (q (q (q (w 0x1fe419841078eba 0x47626e85870e62 0xc120a1c1cd04e5 0x2d720a3c351069a) (w 0x20ac5db414b8286 0x1cec33f88128333 0xb6016830a84e7 0xbfe2b181dd0e55)) (q (w 0x1e9a0a5c3910295 0x2c6a198c789165a 0x1fe463e85c10542 0xe4441b83ad065e) (w 0x109e2aa81ee87f7 0x41a1fdcbc907f5 0x19bc3af44798456 0x1a64050451b8ee2))) (q (q (w 0xc6c318876104fe 0xeb400b83fa8143 0x2821fdc391106e 0x5c39d867f087e) (w 0x161c3988837075a 0x79421c8a990722 0x1e6426487768143 0xad415583fb0f3e)) (q (w 0x2a640f280890142 0x161c3988837075a 0x1e82050c7710722 0xd441ab849b0962) (w 0x7bc23f86e50f3e 0x16f465085550aa2 0x1ddc3c4833104ba 0x1fe439d861d0112)))) (q (q (q (w 0xebc397888b0fea 0x161c3988837075a 0x2fc22b1c3910142 0x9745b381ef08fe) (w 0x2740a181cd165a 0xebc3fc873b0c3a 0xe443988837075a 0x161c04485630ebe)) (q (w 0x2cb41fd45638142 0x1fe42b1832f0662 0x1cc441b83ad075e 0x2861c880a10b0e) (w 0x7bc5f88167054d 0xfee24b812c8663 0x158e12a825b0cad 0x1db2050c0a10ee1))) (q (q (w 0x23bc08e8763099e 0x26c0838b530ed2 0x161c39888371532 0x28605084790722) (w 0x1554596825d18bd 0x187408ec51b0ebe 0x20dc1d687f90e76 0xe4405085870e62)) (q (w 0x189e258876a8b7f 0x1b941a883570936 0x146c3af87690aa2 0x222c3fa87f91532) (w 0x1cc441b83ad0e5e 0x41c05083910b0e 0x2cb43af451b8b7e 0xeb43fc851b065e))))) (q (q (q (q (w 0xe442c38731106e 0x2863b884390142 0x14ac2948bb316c9 0x168c2bc8b9d13ae) (w 0x16c465c451b8bea 0x18ae0f280a10b7f 0x121216bc2d70791 0x204c3af462d88de)) (q (w 0x1cec33f862f84fe 0x18ae315858d0ec2 0xb5a318c5090bd5 0x9a441842d78182) (w 0x18ee2fa842b0c67 0x15f42fa89d70532 0x18ac05084350cbb 0x16dc2a040a18ee6))) (q (q (w 0x215c50b8193054e 0x1bb448c8c6d03a6 0x1a5433f872304fe 0x18942c3873b0e6e) (w 0xf041d38761017e 0x10fc20584350b0a 0x1dc405083f3081e 0x1374243462b8b7e)) (q (w 0x19be4408a8a8ccf 0xd6234bc6371901 0xd6614c888111fa 0x32447e809301b1) (w 0x318411081330262 0x1a9e0ed857d06b2 0x220408481c502a5 0x4cc11282210076)))) (q (q (q (w 0x1a9c05280ab001a 0x15f423c81db0782 0x284205862b020e 0x18ce2fa86328c57) (w 0x1d7a353c2b10761 0xb7c313462b8c56 0x2a8c05e87690792 0xfcc1c883ab14d6)) (q (w 0x1cc43fc87ef020e 0x103c2c6872f0fea 0x1d145d4860a8c4f 0x7d42aa81d10032) (w 0x189431383b103e2 0xe9c2078c8104ba 0x10d42c283910782 0x10fc05083f30816))) (q (q (w 0x1fe441b873b0c3a 0x163439787f50e62 0xa6431946258c56 0x18943b885f513ae) (w 0x102c21a87610afa 0x290452146278142 0x18fc1fd861e8c67 0x2740a586090b42)) (q (w 0xa2419683b1013e 0x1a0410a83c9051e 0x189421f80bf1026 0x50c05083f30112) (w 0x1cec33f81cd0722 0x1cbc3fa8731106e 0x28631586270b12 0x1dca0a5c10f17fd)))))) (q (q (q (q (q (w 0x13dc40a40a18142 0x23441ac42898be6 0x76c11382250266 0x2cc08387610afa) (w 0xfee3af80a1131a 0xfec3af84790ec1 0x8321fdc0a1053e 0x6434e85bb08fe)) (q (w 0x7d41d8855503a2 0x836650839103e2 0x168612d80ff03dd 0x18965f882550cad) (w 0xae2313c03b02a5 0x474596869d065e 0x16c40f28391075a 0x1daa08ec25d1942))) (q (q (w 0xb3c16d8763097a 0x182c350811d1902 0x834043809f16ba 0x1cec30e810704ba) (w 0x163439888370ff2 0xddc29f411d806a 0x1da428488ef1496 0x13d427d891b0eda)) (q (w 0x111c19183250a02 0x17d41c8865d089a 0x60c40a420d89b6 0x195a0c1c42b0bea) (w 0x7b40f58cb30cbe 0x150424381bd036e 0x1db43b483f507ee 0xc9427a84fb0826)))) (q (q (q (w 0x142422684470646 0x60c440891b13ae 0x205426d820d0756 0x1bac2be842b0bea) (w 0x1dc4308860b0d8e 0x21c04f8b5d0ec2 0x1cdc39187ef0136 0x47401a8731106e)) (q (w 0x163439787f5078a 0xfec050898d0722 0x4d424e876a8307 0x246c11485090232) (w 0x15640e5857d1102 0x32cc0db82a6841b 0x184430581e70cae 0x1db43b482b70906))) (q (q (w 0x8340b2828909fa 0x205426d8559039e 0x7c4129884e83cf 0x79c3b883af0816) (w 0x1d843b885f5016e 0x187434a80b3020e 0xd444587ef0e76 0x1cbc3fa83c5023a)) (q (w 0xebc20580a1131a 0x20dc1c881830762 0xa7c1fd858d0e62 0x2d2a050c7730142) (w 0x22ec47a411d83b6 0x79e1588c068307 0x282106c3290d01 0x13243b442898882))))) (q (q (q (q (w 0x1d8c18d82b9856a 0x5e00b81e70c26 0x1ff2192c5130ba5 0x270a1fbcbad0aa2) (w 0xfee2c3872f1036 0x11e408e44138142 0xb54315c7610ed6 0xe441e280b3020e)) (q (w 0x26342c3872f0fea 0x11bc51b465d8512 0x329c35ac7ef106e 0x474143876b0ed2) (w 0x41c3b0847916a6 0x1fd41e280b31036 0xec404d83ad0e5e 0x161c39888370722))) (q (q (w 0xa2420980a1131a 0x21c1d58a5c88f3 0x157404781d88dcb 0x2a642068c09092a) (w 0x31f414283530dca 0x1cc42ca898f14f2 0xf1401a881b146a 0x161c39787f50722)) (q (w 0x5a047c0a1131a 0x24b4315859b05b6 0x2842c3872f1036 0xe441e280b3006a) (w 0x1cbc4c680870fea 0xa2423c81070b0e 0x17fc54f8768802f 0x2ab4309876d056e)))) (q (q (q (w 0x1dc43158593192e 0x41c40d892d050e 0xe441e280350166 0x26342c3872f0fea) (w 0x102c144865d011e 0x28400b8a99065a 0xa244c680b708f2 0x5e3af8289053e)) (q (w 0xa9a047c16f03dd 0x11a20ecc5d31806 0x11e62ff829f86fa 0x150224aca05054d) (w 0x182c640462b8a26 0xec41d6809d013e 0x96c28b86248cbb 0x28dc186833105c6))) (q (q (w 0x175c64b80550652 0x24b414385550aa2 0x188c35286e3193a 0x182430286110c26) (w 0xf1404e809f006a 0x1fd440d86b30762 0x1a5430e88370fde 0x1cec398872f0e72)) (q (w 0x2241c88587131a 0x104c14480170142 0xcb41438ca68113 0x1fd41e2881b0142) (w 0xa241c885870e5e 0xff2044c0890826 0x79c64b855501de 0xeb41558bfb195e))))))) (q (q (q (q (q (q (w 0xd45ae881b013a 0xe441d787f5078a 0xa1c15c8c9681df 0xd45ae80ef0ec6) (w 0x1fd440d83ad078a 0x2a64398872f106e 0xa240508587131a 0x41c1c880170112)) (q (w 0x7c40b68104802f 0xca4182403583e6 0x4c447e8b508113 0x1f6c2be83590442) (w 0x12ec3e840a183b6 0x1f243d9894101df 0x68c11080b30532 0x134407888fd0262))) (q (q (w 0x2842bb88f90402 0x28600b81db16a6 0x1d7a083c729176d 0xa2604d84410142) (w 0x543f7862d0f99 0x18e43a9811d056e 0xe44458892d0166 0x1f642ca8b530f8a)) (q (w 0xae600b809b10fe 0x154424284d10bd9 0x9d43f185d50f8e 0x21fc47e81310442) (w 0x76c100857716a6 0xff604d88f901e2 0xff2209c3911161 0x1b5c36e87ef0eb2)))) (q (q (q (w 0x15dc4db80b30fce 0x173c144809b0572 0x26c05042898ebe 0x1dba144c2890ebe) (w 0x104c3b842b9802e 0x189c06443fd90fe 0x23f40988221033a 0x7f60fe857703b6)) (q (w 0x2f622f6c0a50782 0x15442cd85130a22 0x1d644968a350bae 0x1f9c36b86dd0fde) (w 0x1da426684410eda 0x3c406489bd04ea 0x2942f6890d0296 0xae41e080b307fa))) (q (q (w 0x4cc46889b687fb 0x76c2e783fd044a 0x7f21fec2b90aee 0x13443d941fd814a) (w 0x22043e480ef158a 0x3c408480c9137a 0xf040fe890d0296 0x892077c0a50722)) (q (w 0x29405580ef0e82 0x76c14483fd0142 0x2863af82b90aee 0x270a077c5fd1709) (w 0x8ac3c941fd8e6a 0x28600b80a1045e 0x11b2144c1d317c5 0x17b62ff83fd871a))))) (q (q (q (q (w 0x6661c8819911dd 0x24ba312c5ff153d 0x1fd4410462791f6 0x114c23146398df2) (w 0x171418e831f0676 0x21ec37f44538dea 0x3c5e146e392f6 0x30438086b30612)) (q (w 0x2b144a084850172 0xabc1c8846f05aa 0x137431c84808dcb 0x1dac23782d50eda) (w 0x1d8c2668771055e 0x2843b484bb0ec2 0x281431546398572 0x1c6625d876a8dff))) (q (q (w 0xe4404d826f0dc5 0x13b2371c5fd055e 0xcac29b86110e22 0xc2418280b90022) (w 0x1ac416b8bb7175e 0x1b3c0b787f51116 0x1b8c1d88acf0d92 0xabc2d883910dca)) (q (w 0xae438c82d508de 0x28631c80a10ec2 0x1d8a16bc1670a81 0xae426387690142) (w 0x13b654b8a508143 0x206c10985550ba5 0x138c60846398cfe 0xae426880a08dc7)))) (q (q (q (w 0x10a419140a18ebe 0xeb2394c4190dcb 0x154449b473592f2 0x13741d687351106) (w 0x1d062a88bd88e6b 0x1e923accb430759 0x8c415c47899046 0xd3c2a040a18142)) (q (w 0x9ac10247978a8a 0x286050875e8fab 0x2e723ecc1ab04d1 0x2e5a3eec5290af2) (w 0x2edc4a086d7106e 0x20ae23782af0722 0x15741d881eb0909 0x1252242c8370fde))) (q (q (w 0x6dc3154495850a 0x20c616a89f48c57 0x14dc32e802f12c5 0xeac182830906e6) (w 0xb5412e89250b7a 0x1ac436b87f9106e 0x21ee1c88bb70db6 0x3245fc01913a9)) (q (w 0xf0c24f404b8096 0xc24017849e91f7 0x21ec358870b0aa2 0xe445c680bd0db6) (w 0x1aac182487b85aa 0xc6c21f8373078a 0x10341d5887b0c26 0x27416a8391081e)))))) (q (q (q (q (q (w 0x9fc5b5487b813e 0x103c2068856926f 0x1cd615787349283 0x2aea4b1ca3109d5) (w 0x22cc16a87df0aa2 0xb3c34e865c92cf 0x103441b86d9078a 0x2dc05e87530eaa)) (q (w 0x22c44e184411342 0x1a763058cb28cbb 0x1c62458c4cd0571 0x1db43b1873510f6) (w 0x1da405082b90722 0x21ee15c84c709a2 0x1564377874b0c65 0x2b3c36486cf1106))) (q (q (w 0x137415783b10da2 0x1db43b187690e6a 0x131c268839110f6 0x22c415c80a104ba) (w 0x1b4626387688c67 0x21ee41088d50dd9 0x215a319c6330ee1 0xb6c45b48b181fe)) (q (w 0x19e437648d585be 0x25ee1ba831a92f3 0xeba311c6350c45 0x11c231ac3b1155e) (w 0xa1c556447184ee 0xae42fe8632931b 0x278e266876c9343 0xae2506c3750d01)))) (q (q (q (w 0x142c4b34a1793c6 0xae41c8871912cf 0x1d8a50bca170882 0xae450b8a2189a2) (w 0x1d84117885c942f 0x268415c8017104e 0x20dc3f7875890bb 0x2edc41586d70b26)) (q (w 0x20ae23782af0722 0x1fbc24285930eb1 0x143c50f4485906e 0x121438389b1104a) (w 0xe44157846f1056 0x504368809f05aa 0x20923acc9e30e32 0x1ab438389010a6e))) (q (q (w 0xabc2378acf090a 0xb544f187590da2 0xae405083910e32 0x1b4642e89a10c66) (w 0x17c62f8852f1629 0x18ec3458435126d 0x1a2c20b8b648e33 0x146e2d189d70a36)) (q (w 0x1d663b987190ed5 0x1d6451082d510f5 0x18cc15c8a17039a 0x121215cc0a10da2) (w 0xf1a242c46f055e 0xabc43c463391d2 0x136c35d46d181f2 0x1d6620583ab0b9a))))) (w 0x275a415c5590935 0x21762d185e706d2 0x1b46368855910f9 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(11,8120885333),(22,12101424440460527722503),(26,762659319474213650280250245124),(37,74356280539203979342659716),(52,8117549289860844634245),(68,12101482989454908506180),(71,11363685274753373192237),(80,92914571714612),(102,1126021967399051411),(110,4624934149143260406514033687306388),(117,27203708975712865108738092),(119,139105000169660),(131,13245226163519336554518),(134,6789217068525546537093),(142,8523224525002711048342),(149,17531416839961858464342022),(161,13909236889828251312135),(163,1477232909882040388),(165,1031427681043259561),(168,1153060608130326709),(173,4575067281746565644332),(176,138551150149807),(185,15237560077027937501207),(188,828761849185280148),(189,125355601207437),(193,9334881264245931360420),(197,108210298300736012535848998),(200,1396146124410445839),(202,8117540287063462060180),(204,31133566511758590756855830),(209,9076626847213997645974),(221,1783487578738401321),(236,63478060952964682481458105457817665596),(240,571996610207115187458072174742),(243,27203967239142594794635270),(254,572025877991931974),(262,558497487125094478),(270,105014636109975),(271,8523251547150365327510),(275,9076653869361651949718),(287,732949363068065805943653335046),(288,130870721258093759498174490),(290,1135011022027194523),(294,1108009767241474203),(295,9445881518899099820187),(305,11806186453391546572823),(308,16980091054),(313,1697904892435685429),(324,314465485176778209904411656236),(335,1153054010657964239),(348,11342110805),(352,990910679573143685),(363,13577312605488510509093),(368,12027664488512367419431),(371,981902929958609095),(383,77380661434346622783234227),(397,224306412503116),(402,14093884496544566591535),(408,53175367061161308051770947012514693126),(410,15237573608719084118071),(412,9445872495206566863053),(414,1153060606586691772),(418,8855504633851362640020),(426,68629144009654251201440942259461283910),(428,77076068485431715834437780),(429,15237582624165011775561),(431,140752254075087),(445,14631444681),(466,2793593),(489,999917878962077846),(492,118211393167510),(496,119311306784854),(501,119305065365576),(507,7748766872050630666602402118443070),(509,69827377963095),(510,140753663394008),(514,140752186966171),(516,1148538865957093530),(521,572025877991956502),(531,1387176309222187044),(553,5192925808548567145361564820504790),(568,222105577119788),(572,1139543211775852751),(574,9445881522748665929948),(578,8458398706491219256301528717795381),(586,14094753694022032130095),(630,314473646274709930077927727154),(639,8449626711987856973988),(653,9445881522749001490654),(676,13208364209364596613161),(686,1878068121400131634),(689,222105442885678),(712,1139547611432943800),(719,139105066926284),(720,1387164214124494893),(726,9076816018191838306482),(735,16979574836),(757,1153061708313116862),(758,139104395952344),(760,42540468506039466038594832072946991279),(770,213856219611140),(771,3481897),(772,216055242866692),(773,218254266122244),(774,4612100396326377136148),(775,213858904293420),(776,222652312633348),(777,224851335888900),(778,7748447747163028619411),(779,15385147558008749203476),(780,1531274456545517588),(781,31131979875570177766735876),(782,3547445),(783,1860053722890649650),(785,2400521),(786,1139548160853319900),(787,940942028867029695485570678852),(789,1657394489444892719),(790,1603338098971279396),(791,170436382613559),(792,1153061707239112815),(793,28412966863738020437475350),(794,102763269865144461029916692),(795,3252517),(796,130881457555906122228359190),(797,17114833070),(798,208915598770235),(800,3252519),(802,762647537650246963435265237012),(805,26297162157928486757777430),(806,3547433),(807,216057927548972),(808,128452426897000134244352014),(809,217707194990636),(810,126941269622481847775969294),(811,222105241501740),(812,224854020571180),(813,14646976032994075500562),(814,314474552120465866864751771701),(815,126035017979635242799349786),(816,126941712344346214680379418),(819,13134644792563807584292),(820,216060075294796),(822,9224480046622218576019),(823,631423775762676315618001911977),(826,6287802009404685512048074960191492),(827,2548009),(831,3547447),(832,558497487125069900),(833,222657145061452),(834,218259904036963),(835,224307217989731),(836,1026918033095172228),(837,1148557008704356527),(838,77380587593325485431103688),(841,2629753),(842,3547457),(843,1319623416538112078),(844,1396163717401862163),(845,3252549),(846,283750966988161028),(847,3318085),(849,3252551),(851,12544168821175697440773),(853,2810185),(855,3449161),(856,3481929),(857,3514697),(858,15385048483766427336781),(859,107605761626495690282967060),(860,217709342736460),(861,13134568224770857803817),(862,15385039458423552778281),(863,762589200042650530362150666244),(864,762589200042650530363560067078),(865,30829748465705265861550086),(869,12581143384562709635110),(870,201764276387884),(872,2048733844561170060473979378106388),(874,2924887),(876,3449175),(878,3514711),(880,68915560935102388437680265),(881,37783101318059662709833774),(882,14832845006),(884,4612194980714644938793),(886,170430141227058),(887,3481957),(888,115767265224433358701256726),(889,9445872513899875238061),(890,77380587633869427754893516),(891,77380587588826833606058132),(893,13909331475868269846596),(894,1396185709312139317),(895,115465993148859566883962927),(898,33249260523574189116170278),(900,3449191),(901,3481959),(907,544968543952085012),(908,77078356093313255303733301),(913,3481969),(914,9408668240540568223894),(916,1810638),(917,77380661434359819607163062),(918,119998505593084561550655492),(921,3121529),(922,37783101282031965672456265),(926,222657480679500),(927,170430141227061),(928,7220842386305539926255861466775588),(930,14020088513050473963580),(931,9445818455310043119823),(935,1724940787072729168),(936,1148550410896343247),(940,59155838735741774290433435736448770069),(964,9150404785519161172053),(966,10773389486384832880644),(967,9408870906922182025381),(970,103374078441400680801665031),(971,1657386792527716400),(1002,815249400700108948),(1004,139104261497021),(1006,1148557008704356559),(1007,12618036868861838114889),(1008,846777897163497605),(1009,1720444885033271358),(1010,1720444885033271351),(1011,1540282755446382614),(1012,95118830026900),(1013,114860497212369227316109380),(1014,1720444882952806462),(1015,3416421),(1016,1607847196761096240),(1017,9408812373322977894598),(1018,3383639),(1019,3383607),(1020,3416445),(1021,238050106335282),(1022,14093884496544566927422),(1023,1153061708313116883),(1024,109963377180735),(1025,990911774722244748),(1026,1860056471401062422),(1027,12655038443398636167190),(1028,1540282755446104086),(1029,140202699505868),(1030,17114587340),(1031,77380587570808037050065044),(1032,1396149973036736534),(1033,1396163717401862197),(1034,1153061709319864540),(1035,1531274456680013844),(1036,9408839395470833500310),(1037,3383679),(1038,3137917),(1039,4686035995259021279292),(1040,1540278907021344823),(1041,69824827531319),(1042,1612349146651205702),(1043,14563606600),(1044,3137657),(1045,1612349146650951731),(1046,169878707732528),(1047,201766424133708),(1048,108203546837467422882717769),(1049,1544781406935744532),(1050,13134536690778379984932),(1051,3416405),(1052,15369576568),(1053,8053882952),(1054,15503794216),(1055,15502737448),(1056,115465033918161135642271766),(1057,609122116668419436670864162951),(1058,972894631594926281),(1059,9408979020803646873781),(1060,1148536115969572999),(1061,1720444884831944759),(1062,38388006967746290587762736),(1063,140204712886460),(1064,1387138925356941332),(1065,999920078052499657),(1066,9445872508951536042172),(1067,3320765255823988736044),(1068,140754200223928),(1069,7932928714643804070023),(1070,9445881522749001294014),(1071,103366442524819),(1072,959370087072440467),(1073,544968543817842724),(1074,544965795038658580),(1075,990910679707459732),(1076,990909030103941189),(1077,1603336997244919844),(1078,1153060609606779061),(1079,1139529467276443796),(1080,105015844151461),(1081,3416373),(1082,1153060609002676412),(1083,5192923331761277002917761473871892),(1086,30528992889958886600376340),(1087,1139511873076895892),(1088,140200551833772),(1089,3514709),(1090,1153060607592603709),(1091,3449209),(1092,544989986912116756),(1093,3383655),(1094,1720444882952871998),(1095,139102919516314),(1096,9445872498505303064781),(1097,1531270607113969684),(1098,140204444418232),(1099,140754468667600),(1100,38388006967750141495722032),(1101,139105000104117),(1102,115465033918152339079282710),(1103,7932928714643804045462),(1104,563017031751532604),(1105,972894631259349140),(1106,1711489362825265212),(1107,136901613240372),(1108,1396185707164614694),(1109,34155880916661281571020838),(1110,33854018585810625662386222),(1111,1333156202632519718),(1112,250091091644622525645818544165),(1113,38387896287281850478157897),(1114,9445881522749001547998),(1115,3320765255821304053764),(1116,1711498158918287452),(1117,139100905971886),(1118,1387141674270367780),(1119,126033652911562739270451205),(1120,940942028867029695485570416676),(1121,828762948898160788),(1122,25692699261640218597556232),(1123,108210298332287599078989862),(1124,1396149973036736550),(1125,114362967769224),(1126,13134545706772720951337),(1127,1603340847750471748),(1128,12147925126),(1129,1121496921522806845),(1130,31133160660864922755940356),(1131,10920927384338698674214),(1132,846777897163571333),(1133,1711437685778645084),(1134,175928236277808),(1135,9187586538679361257524),(1136,9335160511064878760114),(1137,1387177408264028180),(1138,1540282755446382662),(1139,140204578291884),(1141,1711436586065731629),(1142,14020088513050473570349),(1143,12544240884268099321929),(1144,14020088513049064480837),(1145,1531305793096949828),(1146,846777897297813668),(1147,1031425482020004013),(1148,1121496924677243028),(1149,108202661326193491427246103),(1150,12685058222),(1151,455616642962588512646844817481),(1152,12101519022650443767878),(1153,1130506872711053460),(1154,32644723813294625893433412),(1155,10920981453922841731110),(1156,15384967400829044949012),(1157,628948804001927862463782781063),(1158,1121499673590669476),(1159,1121500773102297238),(1160,1531332180906229780),(1161,1720444882952634419),(1162,3763586205431351590988),(1163,56829324605287432133439569433671221335),(1164,170430141227046),(1165,9445881522748464226476),(1166,945824577910313307724025806892),(1167,1396146124611698710),(1168,972894631594008597),(1169,1540278906014556182),(1170,1711436586065690677),(1171,114361021866126),(1172,1711436584052031539),(1173,170427993727014),(1174,210015244730455),(1175,14020088513050473963612),(1176,1108007568553975958),(1177,314474553079768617940953825316),(1178,631423777755100320911433457798),(1180,140752388227165),(1181,114362430898309),(1182,990910679572062229),(1183,32644723813277031559643172),(1184,37782363340203724858834988),(1185,1603340847750209572),(1186,74961813522299904649920660),(1187,15237506057473788264470),(1188,14093884496544566927454),(1189,38387564232372776082063408),(1190,13245334269153927553118),(1191,1153058410315030712),(1192,17047216301),(1193,14362534021),(1194,77077544414117043620905126),(1195,3121509),(1196,1607853794636169276),(1197,9445872513899338367173),(1198,9076770979996205965510),(1199,1108005919353659590),(1200,972895730301067411),(1201,33853944789819433645621292),(1202,1153054010657931471),(1203,38387564200847579160395849),(1204,38387490413869084560539692),(1205,108211478892378172974243878),(1206,34156213174254881468710950),(1207,1855545176266244144),(1208,12617996332615759978518),(1209,945894393560868001294238400574),(1210,1153042465383096521),(1211,1153060607324954825),(1212,228704257499186),(1213,15053052120388346691657),(1214,1153054010255270095),(1215,140751985574093),(1216,140752186966231),(1217,8523251547150365376687),(1218,572025880273715260),(1219,13209409044479287418887),(1220,3088727),(1221,4464575988282216226838),(1222,1720444884228038750),(1223,572025880273731646),(1224,846777897163235461),(1225,846777897162416149),(1226,77380661366797577248817318),(1227,1022420481855627428),(1228,1153051811500458189),(1229,986407080079966358),(1230,13208364209365737611302),(1231,2941239),(1233,8449437547608159715461),(1234,9076874545743393079471),(1235,77380661434325732129390767),(1236,76473819184913246393303190),(1237,1612349146651205670),(1238,13577375657532561612848),(1239,945862056898437423727169757278),(1240,13208332683068834390054),(1241,1139540462862303355),(1242,1139531664621265005),(1243,76775866172376166591283348),(1244,1711437685778513980),(1245,96768231571591),(1246,1121500773102297223),(1247,38387453520385336395939878),(1248,1720444885033402430),(1249,210015244755031),(1250,77380661402831873436532908),(1251,77380587570812985120686244),(1252,1720444885033214014),(1253,68916889132204192324452500),(1254,15385147566807594008612),(1255,3136320334185749331972),(1256,68915708509054978114142356),(1257,1080994217999302821),(1258,15384967400829514850324),(1259,9445881522749001416894),(1260,633901773084911518939671339176),(1261,1333157302144147492),(1262,13208364209366676987945),(1263,37480722248671019093557292),(1264,1531274456948449300),(1266,544961945942654984),(1267,1333091880732368901),(1268,633902378470248625024578281678),(1269,1153060605445120093),(1270,1720497661725851710),(1271,13208332681418425950249),(1272,13208332683067693391913),(1273,990910679573217461),(1274,13208440776058035019846),(1275,114361021563013),(1276,1396183508611162150),(1277,114362699612293),(1278,14020097521898996146236),(1279,68916889244808477935108277),(1280,1711436584052031547),(1281,9408965508355497582782),(1282,1720444884831576111),(1283,9408695262138332397718),(1284,9150431836806961201300),(1285,37480832969667857997201452),(1286,37480869791098411579719753),(1287,504452641725202508),(1288,14093884498192559104071),(1289,9408979023553701462238),(1290,13909417045359224873001),(1292,1878069770868924493),(1293,208915598639163),(1294,14021128846212858519629),(1296,16711491656),(1297,4612231016111485501508),(1298,115465033918169381509677135),(1299,13208332681420103868489),(1300,1396220891536703526),(1301,1603340847884836932),(1302,66526292402229),(1303,77380587498732848476881044),(1305,307042983687456031321362907180),(1306,210015244501051),(1307,107606942186589563183054925),(1308,1148550411634589886),(1309,990910129817288852),(1310,1153060609606778989),(1312,1022576255403432186992226877477),(1313,114861087508179586625601596),(1314,544758000333941088814342766726),(1315,107599010086635118155767844),(1316,124826092322168343896670229),(1317,1657386792527716423),(1318,972895727079120967),(1319,1878056575655616589),(1320,1720444884026376251),(1321,9445881522749001572559),(1322,2941049),(1323,14021056788617746849869),(1324,33853944789827131569438764),(1325,15053047628335000698926),(1327,222105241526313),(1328,7969961829224622252167),(1329,1531274456948449348),(1330,37783101282035264676986933),(1331,4612235513113841639501),(1332,68916741670855888258367620),(1333,235235811505279897966051762182),(1334,1085481871150792844),(1335,117110136283270),(1336,1080995317645164735),(1337,65289669010057028514799751),(1338,1144052860663341242),(1339,8523395679932774531204),(1340,1720444885033402462),(1341,9445881522748665798861),(1342,959367887847833774),(1343,68916557090809215412502669),(1344,13134644785966536564809),(1345,1067478469435760772),(1346,1396172513025081391),(1347,11437445226701466550279),(1348,1612345298024800335),(1350,563016480049487932),(1351,3448953),(1352,1076486768202145926),(1353,119859250946199),(1354,1153043564894740681),(1357,1139548160853377244),(1358,1139529467276329108),(1359,9445872513900143747292),(1360,3407993),(1362,12101519022649973981192),(1363,1540298698834763798),(1364,1603411766250586180),(1365,13208377720165357969481),(1366,14093884491596093440062),(1368,68915560935102388437680260),(1369,3375225),(1370,7969961830873688367239),(1371,609136019573626447386241253544),(1372,14093884491595489370191),(1374,222852783928990245327164710916),(1375,1544791303614152742),(1376,1148557009912316094),(1377,77380661294714143680905388),(1378,31133566480230643780583444),(1379,120960709206164),(1380,1035925232349929606),(1381,1153060608667197628),(1382,1616862093402554430),(1384,1603340847884836900),(1385,572025880273862718),(1386,1153054010657923273),(1387,1531276106215890964),(1388,2924665),(1389,3088695),(1390,544969643463688214),(1391,1387141674270367764),(1392,563012082606710825),(1393,990910679573217413),(1394,544986138151632964),(1395,9445818455310043111625),(1396,140753663410396),(1397,139104395968732),(1398,9445881521099398504670),(1399,1153061708514320574),(1400,8523368657784919343254),(1401,77078097838972647616594086),(1402,1153060608197435573),(1403,1139548160517644476),(1404,17114833077),(1405,139105000169653),(1406,140752388292815),(1407,9076770979996205965462),(1408,36875853429412795251048468),(1409,972894631594926228),(1410,1612420065151172678),(1411,1720444884832075831),(1412,9076798002144061571207),(1413,1396185707164614678),(1414,1396185707164639254),(1415,1153042465382195281),(1416,77380587539282839658471572),(1417,633902378359595187678180262094),(1418,633902378359608698477062373582),(1419,1950128461331185702),(1420,1616862088905768998),(1421,554009278781251606),(1422,1130525566757953671),(1423,15385134050509878386741),(1424,990910679572709523),(1425,77380144857966262831538351),(1426,1441221703773904944),(1427,4464566959640202780692),(1428,1135039063399170237),(1429,1657386792661942313),(1430,1711436585126035509),(1431,139104396026037),(1432,1117019166727536681),(1433,4990042282019735149658621567631494),(1434,9076798003793396162710),(1435,911200342696493439755529879600),(1436,140752253083729),(1437,140743864459345),(1438,1139543212245614780),(1439,7932955736241568268438),(1440,1148557009375502556),(1442,126035018141776923609833493),(1443,1139529467276443844),(1444,140204713017557),(1446,1540300897388216390),(1448,846777347407683732),(1449,1031424932129874068),(1450,13758578836),(1451,8523251547150365376678),(1452,7261914757906635710466344683380773),(1454,1842018980395655174),(1455,959366236768223379),(1456,119860794867913),(1457,103374594981762692249214998),(1458,9445872513898734149806),(1459,15385147558008279416877),(1460,12027736547755672788998),(1461,3468379745758382317621),(1462,1400681610680434729),(1463,140204444295352),(1464,995365345026842684),(1465,7859137233649826865285),(1466,13134536697925339783204),(1467,1603411766250586148),(1468,950360688592978068),(1469,136351858475049),(1470,12101555048698482335814),(1471,1153061705090981983),(1472,140204444410040),(1475,1130524467044843668),(1476,1153060609606721724),(1477,1153061707105108183),(1478,1540278906820042759),(1479,139102651064468),(1480,1153054010523713741),(1481,972894631594336349),(1482,112713163833498),(1484,42540427614359049825862208332602187817),(1485,11363649242107861958661),(1486,1148557009711120606),(1487,140203907596508),(1488,140754468692149),(1489,255046176864326375480163336233),(1490,11363649242107862130708),(1491,1153058408301519029),(1493,65289853518031261835501716),(1494,13208364209366475923529),(1495,13208364209366677250121),(1496,9408979012556504359090),(1497,139103053758670),(1498,16980353230),(1499,12618036865013211799574),(1500,13134590742770001485897),(1501,9408839397120100843670),(1502,1396163716931960851),(1503,15385147574503101579341),(1504,13503584176538181550119),(1505,234198726703366148),(1506,1387137825308483604),(1509,56494725401866776300593047678365106182),(1510,139105000063164),(1511,1148536116573946006),(1512,140753663410381),(1513,1657386790648406055),(1514,139102651064516),(1515,126041880375618785197236244),(1516,7220817623877866079342033702862884),(1517,1040451924943102153),(1518,1720444884026613847),(1519,115457101791187840623108118),(1521,38386900045993434027507756),(1522,209461126332464),(1523,1022438075987951764),(1524,30829305680793252013326340),(1525,13208332681418627137543),(1526,13429788191944442880044),(1527,161079661477892),(1528,6247229764068414440926157362839558),(1529,1139547611432935608),(1530,7231929911395786563693),(1531,418884249006489676),(1532,13909417055807471452239),(1536,234199826416320516),(1538,77078245480485829779841196),(1541,4686036006804967055413),(1542,14093884498193834369086),(1543,7748194943148349920961368431214636),(1545,10920936392637465042952),(1546,28715419661567709145317420),(1547,12101528030949210136644),(1548,9445881521099398504638),(1549,15385134050510213890067),(1550,1139529467410686085),(1551,9076653869361651949734),(1552,14093884491595489198127),(1553,1603336999258267693),(1554,31131795439656287464644612),(1555,107598198429891477224464425),(1556,161082346160172),(1557,1711436585126027349),(1558,7261375016049396473581712483434500),(1559,279808000370424894123485380652),(1560,1711437685778645052),(1561,13577362146732807004208),(1562,13245334270803194994789),(1563,34156176249234388490338350),(1564,11363649245956354228265),(1565,37783433377473434231472176),(1566,1035941177416278159),(1567,12544240880419607224340),(1568,810742502202318997),(1569,1387177408666705956),(1570,1531292598890307652),(1571,12544348975607361216585),(1572,12618144960200965808201),(1573,13134536697925339521029),(1575,210015244632123),(1576,945889557857589533980372901967),(1577,122060556402889),(1578,143617668984422448746939432964),(1579,1657386792527724585),(1580,1441214007326769193),(1581,1711436585126060123),(1582,1711436585125765173),(1585,27203708975711765798461486),(1586,1787940598146211846),(1587,14093884498193834369118),(1588,37783396483986388941447241),(1589,1441214007326769197),(1590,1441220607819104301),(1591,1787968085936906244),(1592,30829748429675369062522886),(1593,12101455965657785245703),(1594,13909408048608216727629),(1595,4686036011203685048382),(1596,990910679573217301),(1597,222109872152620),(1599,93089501958331363368271878),(1600,1783494178157273166),(1601,66524614721584),(1602,1612356293946564646),(1604,14647106637931078631428),(1605,792375319181330021054232731685),(1606,1612345298024652847),(1607,13577312588992682000429),(1608,14647097629632178044934),(1609,1148557009710989502),(1611,123324527485173324740878398),(1612,1657386791655301168),(1614,191323345494095),(1615,563016480049553468),(1617,1711436586065633325),(1621,1711436585125773371),(1625,26575626284),(1626,1387164214124453908),(1628,8456732724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc0a786410375 0x3e415786d08377 0x7d444286b68da3 0x21ee0bd890290f3) (w 0x18ce06081210c65 0x175428985110e81 0x1ada3a0ca350bae 0x20dc3f783af13d6)) (q (w 0x132c3b148e990e6 0x9c4293891a9207 0xfb43d5493784d2 0x136c3778ad09343) (w 0x3e40fa88770ce2 0x278e481876e90ef 0x17542e8827b12d1 0x1dcc215884e93d7))) (q (q (w 0x121436b8b4c942f 0xe44259876b05aa 0x17ee50b87690bf6 0xc1464e832906f1) (w 0x12cc3b582d51746 0x31cc5ae86c70dd6 0x1b4415786bd0d5a 0x94c29a85b10722)) (q (w 0x1d7c4f185fb0ed2 0x285e10488a68bf7 0x17ee3ae84bf0bf5 0x58c1b181390951) (w 0x16942d384690646 0x13dc2a585470aca 0x17fc43a85cd0b92 0x14721b1c5810856)))) (q (q (q (w 0x10d42ec83c5059e 0x297c5758c7b0b3a 0x190c09788d70372 0x31cc5ae86110e36) (w 0x192435686d70ea6 0x24dc35e81870fb6 0xabc29a825304d2 0x10ac2ff809d013e)) (q (w 0xd8c10483910da2 0x1af44bc43638926 0x14760e682af04a6 0x136c35d87fb0e05) (w 0x1e940e6851d0b9a 0x10ac2ff82af06c6 0xf1459c830486c7 0x1be438087f50d66))) (q (q (w 0xd8c3e682d5184e 0xe4415785ff0856 0x1f14215885486c7 0x1a0228ec5ff06c6) (w 0xf1440b8ad7087a 0x19ac33987f51106 0xe4415482ab0c8a 0x187463f45478b62)) (q (w 0xec446286d300a2 0x200a2a3c3910a8e 0x271c08a80090042 0x10ac54f85a509e2) (w 0xb545a640218bfe 0x1bac64e8378822b 0xc145ae83290d8e 0x20dc35883ad18e6))))) (q (q (q (q (w 0xaa408a86d70db6 0xb542a3809b0042 0x61c3ed84ab0f9a 0x10ac138826908fa) (w 0x1f1429a85b10722 0x147412985ff06c6 0x278c2fd87930f06 0x246c29582688043)) (q (w 0x73407c879f0f92 0x94c13881f103ea 0xca638f8540822b 0xd8e2e485a30ee5) (w 0x204a23ec52b1235 0x19ac40087990fee 0x9c408a852b1236 0x12e43d9884f0c76))) (q (q (w 0x94c43b41158856 0x1f5c3e585a3109e 0xd8e21583628a3b 0x241c56884e10c35) (w 0x181c37781d1039e 0x19ac33885930c3e 0xd8c12981f510ee 0x1f44237887d056e)) (q (w 0x10ac08a851d01f2 0x26844bb43638722 0x1bd412988770f56 0xe441b185a3109e) (w 0x1bd208ac1150856 0x1f241f685a312ee 0x45621581150f52 0xca21b1c4b90ec5)))) (q (q (q (w 0xca62e688e909b6 0x7444fa8bdd11a9 0x19ac580888b1036 0x94c43b81f50b26) (w 0x21f415b82b50652 0x3e41c8846f0a16 0xd7c2cf4329837e 0x2684229c45312ee)) (q (w 0xf043b683290f56 0x1da408a85cf0856 0x1bd208ac02106c6 0x1dcc2d185c51332) (w 0xca641380210856 0x114e21584530f55 0x13b228ec7f115a1 0x186c63d8593039e))) (q (q (w 0x147426d84e10b8a 0x142c38281250c22 0x3e43b681bf08de 0x173c1b184530ed2) (w 0xe441e0842b0652 0x209c04e809f0042 0x72208ac75d022a 0x67e041807b033e)) (q (w 0x2322194c6110ac5 0x9f408d89070cee 0x1a4413187e688a7 0x22ac33588730fea) (w 0x18cc308856303de 0x73407c81bf0722 0x1b5c3ca426388a6 0x17f408a44538c92)))))) (q (q (q (q (q (w 0x13ec21985c4822b 0x454262876289db 0x151e19589de822b 0x2c5a2a5cb2b0a82) (w 0x167e4df875b0ab2 0x1bd208ac1150ebd 0x11f431d433b8676 0x176438c87608bb3)) (q (w 0x1dcc2d180ef04e2 0x17ee42e880a8bb3 0x1d82319c5731582 0x18cc13a888116d6) (w 0x1b5c242876909da 0x3bc13883910fbe 0x10d42f840ef8b46 0x168c31d876b01de))) (q (q (w 0x3be2ec87730ae6 0x152a138c33b0b89 0x1b3c30e8723178a 0x173219dc1bf0da6) (w 0x121613481630a02 0x12b41c886d10ed1 0x10dc19d86348a03 0x1dac2858967087a)) (q (w 0xe4436885b10eda 0x325a19dc0ef0a02 0x182c27084df1966 0x114c1e286bb16ba) (w 0x20dc3fa881b0dde 0x3e41c886c90d9e 0x10de04e809f055e 0x1fbc35e82530eb1)))) (q (q (q (w 0x190c5e9812e89bf 0x53c1e286110602 0x1b5c38f8453120e 0x10dc47784df0c92) (w 0x27404f839104c6 0x110415780f9037e 0x3bc256876d0ed2 0x259a131c4930676)) (q (w 0x1db419dc76b0882 0x1d7407782630722 0xd6c288896e81df 0x17f4077426386e6) (w 0x8608a80210ebe 0x7ba077c50d185d 0x1440a6411581e6 0x114e1f18bda886f))) (q (q (w 0x2dca26fc44f1775 0x15d45f9450183b6 0x17661ee8c1c8a97 0x294a08ec22b0239) (w 0x5ac51945f18bea 0x19162be8c048c67 0xd6217fc1db05fd 0x49c0c543598456)) (q (w 0x19ae2b489ae8317 0x314228dc5790a35 0x9bc42f4673869a 0xcfc18882ca8cef) (w 0x123c52280070772 0x15a42e5856f077a 0x2bc10384310402 0x132c281431184de))))) (q (q (q (q (w 0x2b8c16585c90302 0x15841db833f0912 0x157c21185c507d2 0x542244c5fd129e) (w 0xabc5d1415195ea 0x140e2fa851a891f 0x2bea28dc2af1731 0x843b986ad8b46)) (q (w 0x1b460f285be8d8f 0x1b2e1c886cb187d 0x1c06137842b13b1 0x8b42bb88270b21) (w 0x167c55647198042 0x208c3b0459f8a16 0x1b2a38cc6c70e32 0x1b2e1c88ac5028a))) (q (q (w 0xabc36582d51189 0x12fc25987690ed6 0x12b438046cb8722 0xcec0f288a70bfa) (w 0xcee1c886cb0eda 0x1b2e1ba8053116d 0xcee3ae88230675 0x1c62380cbef0205)) (q (w 0xcee01086c70676 0x1b1e2f88bb51681 0x263219dc2b90675 0xcec3b747198882) (w 0x157c2b482288677 0x1e564cf849e8eb3 0x1b2e18286cb0611 0x2a52366c6cd0a41)))) (q (q (q (w 0x208c3b947c9889a 0x169c0be80dc8f97 0x3765d085cd145e 0x9bc2b488a70401) (w 0x1f2c04d81e515f6 0x8435680210676 0x10ac06e886c8043 0x21ec5e640dd84de)) (q (w 0x9bc215834501be 0x120206ec0dd0bfe 0x843b7433b986e 0xd1664287fc8043) (w 0x1962010c2b90041 0xa9a15cc1bd036e 0x234443f46ad850e 0x1f462b285c88f97))) (q (q (w 0x168c2fa89a716c9 0x1fc60598b0c8fcf 0x21e2010c0170041 0x1fee07c88730fde) (w 0x1afa400c4b30edd 0x204e65a81f50202 0x4ba40bc87317ad 0x169437a4855805e)) (q (w 0xd7c19c832310bb 0xfa42fe842308da 0x2004010876f0eca 0x217e256876e9003) (w 0xe7c43748019002 0x941df486d814e 0x168c3798814804b 0x1e4435b87c28de7))))))) (q (q (q (q (q (q (w 0x1e4609c81628d6f 0x13f41b88c570d6d 0x10d40f0846909ee 0x159c2b4866b044a) (w 0x2b2c3e885c909b6 0x1cc43f7873b0c3a 0x1cdc391872f1036 0xc920f0c4230b02)) (q (w 0x3dc11f466b850a 0x18c05680de847f 0x158c07b86108d6f 0x13ec16184908f87) (w 0x1dcc0f085888fa3 0x8dc211875d109e 0x4e414e41e18b0a 0x88c11287e70486))) (q (q (w 0x78412981f10396 0x108c3b085810ebe 0x161411b80210eca 0x1f0a0f0c0b31002) (w 0x15542eb81f30a26 0x39c4968441054e 0x206c0df80bd016e 0x162439d872f0d2a)) (q (w 0x17d42ff87730eda 0x20043af875d03c2 0x20042c5873b0c3a 0x6fc46e880883c3) (w 0x3e43b484ab0eda 0x1fd434a81f103ea 0x162c39d861d0e5e 0x7843ae875f1002)))) (q (q (q (w 0x24b42208aa683e7 0x94c42787730447 0x1d9421181e103e6 0x1cbc40d87f50042) (w 0x120a0f0c8010b16 0x1bcc23e41f38c66 0x90e21185f50c76 0x4045cd82b310d5)) (q (w 0x206c3fa822288fb 0x1dca319c5870e5e 0x1f0e3b082438486 0x1f0a3f3c4bd0ec5) (w 0x18ce01087650c66 0x158c3b4847d0c21 0x244c28981f10962 0x2dc07380e90bae))) (q (q (w 0x18743f7881b017a 0x161c39d87310e5e 0x1d7c0f087e70eda 0x18cc12181e1096e) (w 0x90e01087650ec2 0xa9612982a5166d 0x2d5a23ec1cf03e1 0x142413a84a90ada)) (q (w 0xf2c42087ed059a 0x16043fa881b078e 0x90c25d876e878f 0x28b43b741e183c2) (w 0x8ca121c75f03c2 0x1d9410484890976 0x94c5c445638042 0x7842b182428adb))))) (q (q (q (q (w 0x90e161832283c3 0xf1a2b1c2a917cd 0x12b437b43c78882 0x18ce25985fd07d2) (w 0x2d5a066c0cd0645 0x18a405147e78232 0x12c43ae48018c0a 0x6ec420c7691013)) (q (w 0x200400a800f0e82 0x88c2cd8087017a 0x1934249892d050e 0x28d43fa87310fde) (w 0x1bf4220872f1036 0x1d7c2c3873b0cfe 0x182c05e872c8377 0x840dd81e08dfb))) (q (q (w 0x540f741bb8eda 0x21c05e856d1002 0x24b411189130b26 0x1cbc30e87f51036) (w 0x1d942c582870e76 0x17fc220875f0042 0x1dbc3b981e10376 0x843198764817b)) (q (w 0x2f60f080bd0136 0x1cec33f862f0f85 0x173c01087650b16 0x18ca05ec76f017a) (w 0x1d9405e81e10136 0xdc462b40bd8042 0x6ee2e2846d09b6 0x1320f0c3c70e5d)))) (q (q (q (w 0x13617884a906da 0x110405f88051565 0x18be4a18c38878f 0x26c43447c381f2) (w 0x7d2402c7fb0d7a 0x296a434c6bd127a 0xb2c5a3486b8cb2 0x20b64168c3890ef)) (q (w 0xeda43cc1cd1871 0x162243dc41b073a 0x26c3fd427384e6 0x19fc3fa8b6290fb) (w 0x22ae2c6873b0e5e 0x1e5245bc39d0ae1 0x192e32582150aae 0xef435dc2a90d75))) (q (q (w 0x2a6a3cac56709b6 0x30e42b3855916ee 0x3e43f78423100a 0x2b2c3ca85c8918b) (w 0x1fec04d88c504a6 0x18743cac7ef0846 0xef23fdc73b0e62 0x2bb2462c4911882)) (q (w 0x21cc3ca48d5888e 0x108c5a087728f2b 0x23a609189b091bb 0x23be3b58baf0ec5) (w 0x203c49bc4f50645 0x28b43af468d8d1a 0xc8c22389d6927b 0x29ec379857d1102)))))) (q (q (q (q (q (w 0x24f421187730ec2 0x1dcc2268478927b 0x2b8c43b44798846 0x2dfc4a348778846) (w 0x251e1f389769287 0x2d1a4b7c56710ed 0x2b2c2e48a830ace 0x8ca0fcc1f90162)) (q (w 0x7d24bbc4890412 0x1c0c2b3861d0ada 0x136c27a8ad110ee 0x1bbc466456d81f2) (w 0x204c1db86710552 0x2b2c54d82530ace 0x8c1b5807c8ce3 0x15345418463003e))) (q (q (w 0x1a344078a9d06fa 0x1a3203ec3e90846 0x7e21b5c42306be 0xce44b7454d8846) (w 0x2c42138c42304e2 0x21ea19cc3e90846 0xc8a346c5a512b6 0x90c5a3856709da)) (q (w 0x1c0e22687dc89db 0x2fc376855b176d 0x203e226846a8fbb 0x205412984db0c5d) (w 0x17262d180f90b92 0x2272317c0af0ebd 0xa4c05f88070de2 0x70e0e181628de3)))) (q (q (q (w 0x259a403c5931479 0x26b2409c8b30aa6 0x1cbc40d8949100e 0x2312403c7370e46) (w 0x15942b384d7057e 0x124c4d684db0b8a 0x159c51e42bf8b0a 0x17163f788050f86)) (q (w 0x11bc08f8bdd17b1 0x2dc37e47c38a16 0x29fc06f46fd8e5a 0xb6c412472d93fe) (w 0x9bc4a248058a1a 0x135a40ac431015e 0x200243bc49108e6 0x2e4644487b802a))) (q (q (w 0xc1400982ba913b 0x19bc45d42bb8616 0x15f40ed822b04da 0x22ce05e876a8cdf) (w 0x17fc3ae87fb0ed1 0x154c3ef47fb8ebe 0x206c3fa892d0882 0x1fee3fd858e918b)) (q (w 0x189446e85931259 0x163c397881b0ff6 0x18962ff81510846 0xa9c07380ed1315) (w 0xe5c21c87de8ff7 0x315c2a0837501de 0x95412d85cb09b6 0x1a540df87fb04a6))))) (q (q (q (q (w 0x1c8c39787f50e76 0x1dda3fdc58f0e6e 0x1424379891b0e7e 0x1dfc4188baf0f0e) (w 0x108c3bc87750f02 0x1cbc445873b0cfe 0x11b23bac6250b12 0x17243b9427184e2)) (q (w 0x1da43b6875f1062 0x1fbc39d861d0846 0x1624397888b0e62 0x9543e187b28eef) (w 0x3e42e285c9100a 0x1eb43c587a9120e 0x187432684230eee 0x222c39887ef0e76))) (q (q (w 0x1dd42c4872f1036 0x6ea2e2c1510c4a 0x5942a341bb8b46 0xafc4d68b2b17ba) (w 0x1fea15fc50b06b6 0x6fc15f87730b46 0x1c8c3ae876d0ebe 0x163c39787371036)) (q (w 0x1d8c23b84230b62 0xafe0a885c50c4a 0x163c39788c50ee5 0x1b141bb45478bea) (w 0x2cac19586730cd2 0x206c3918bdd135a 0x163c39787370fea 0x1ecc2e2c50b037e)))) (q (q (q (w 0x17d42a387790f5a 0xafe3b58625057e 0x142c4038b0f1655 0x1cdc39181bb0ee6) (w 0xf9c3b681bf0b12 0x189415f875d0846 0x151e1af83228377 0xbec3b685c50ee5)) (q (w 0x18943ae81bb0bea 0x23ba0ddc76b057e 0xf0c5ef42bf94aa 0x184444e8a868787) (w 0x9de13b84710ca6 0x142c4fa83c31559 0x17fc23c893c8787 0x17162ff815088f3))) (q (q (w 0x1c022e4c73f0ebe 0x28ac15381670032 0x213c26d825315a2 0x1dca312c4231692) (w 0x9fc34c86250786 0x1da42e4876d0e7e 0x1fd4445881b130e 0x1cbc34a867f0fde)) (q (w 0x5042c7873b0e62 0x171423c43c38376 0x2314267876288f3 0x6ec23c85870e5e) (w 0x14244a382be88f3 0x17d4379891b0dea 0x1da43b087730b46 0xafe23c83c30846)))))))) (q (q (q (q (q (q (q (w 0x161c397881b0e31 0xafe23c82bf0eda 0x1d842be85fb0bd1 0x168c5a485f509f6) (w 0x9d413f87730787 0x22043b04479857e 0x2d2427e82730786 0x9ce15f84790ee6)) (q (w 0x1db21e1c5511759 0x1cbc40d84c30e32 0x9cc15f81bb0b12 0x222c40d83f684e7) (w 0x1cbc2df82810a16 0x204a1fbc76d0b1e 0x19bc3b984798882 0x1d8c1fb87610296))) (q (q (w 0x130c3b6875f0992 0x1dac15f81bb04e6 0x9ce611815a8377 0x81215fc0bd0375) (w 0x17d40a843f793a6 0x161440a41518ee6 0x1b4415f45bf857e 0x7822e4c3c70b8b)) (q (w 0x4d408e85870166 0xafc0dd87610456 0x7862e485c50b7e 0x4d41158581183d) (w 0x171616384908b7f 0x161410482350621 0x9bc15f4235857e 0x171608985c48b93)))) (q (q (q (w 0x206c3fa80b70445 0x61c42a863f0c12 0x122c2e540b78926 0x14405b81630b4e) (w 0x6fc0a7814900a6 0x2cf40dd876d02a2 0x193439780f10846 0x4443ae858f0e76)) (q (w 0x172450482bf03c2 0x2bc15f8585046a 0x7842588763057e 0x6ec0f084af0376) (w 0x49408f8670816f 0x1c1c04d89b10ada 0x1da41f4879500fa 0x2dc2ff876f0eba))) (q (q (w 0x1d8c3b584d30846 0x12244bb88a680fb 0x1f605b807d0f26 0x1bda0a8c0b70edd) (w 0xfa4244854d06d6 0x26ca03ec07d02a2 0x31ec15385d304a6 0xdcc26d84e10d06)) (q (w 0x2cac2a08bdd06ea 0x1c2c34a871d0eae 0x142c418870d1116 0x1f343e987db037e) (w 0x17d43d787c50f06 0x108c03e85fd0bfe 0x22343a0407d816e 0x18cc2a680bc8377))))) (q (q (q (q (w 0x1f42fe83e90912 0x1bc203ec0b70ede 0x9540f740bd8882 0x2fa431f81010c9e) (w 0x84c06085a1025a 0x19fc30e88c90d32 0x6fc2a04101839a 0x7863998588825b)) (q (w 0x88e1cd83dd07a1 0x200211ac11b18a9 0x13aa15fc60b1902 0x155c1e2432f865e) (w 0x15021b5ca89069a 0x17d44f4454d89ba 0x105e20b84668adb 0x174a2e4c2af1455))) (q (q (w 0xd942a745fb990a 0x11cc3c884a88c4b 0xf442b584a88c67 0x2b6c464456b8afe) (w 0x19be2bd8b9c8c7f 0x2bf2338c35d0645 0x111420b46738892 0x1b4600380c6882f)) (q (w 0x3217cc3cf05f1 0x1bc606283cf8186 0x1bce27284dd17e1 0x1bd62bd844b1925) (w 0xe442e486d50fbd 0x45613081148dab 0x159c2c989ed07a9 0x2bc56347018abe)))) (q (q (q (w 0x78c06180988e33 0x165461d40998746 0x2b6452147338502 0x1e6a39fca8f0e92) (w 0x13ba3a0c79d0042 0x1b8a277c6590e26 0xa9a3a4c5990b2e 0x6fc426477584ba)) (q (w 0x1de612e88628eef 0x25aa3bfca270fbd 0x128428485eb086a 0xe5c1f983c48f03) (w 0x22619680888f07 0x19ba3c5c33317ed 0x102c2e0466f8896 0x11fe154847f077e))) (q (q (w 0x1e4654482d10609 0x214a3c9c4fb0921 0xd4442b47958852 0x199633281c08f53) (w 0x12823d6c09d1921 0xeba3d9c12905b2 0xd7417b47c3872a 0x1f3621089748f8b)) (q (w 0x29423e9ca8d075d 0x138c3f547fb8516 0x31c1ed48018556 0x1274170849a900f) (w 0x204e225893085c3 0x9c240ac38708d9 0x105423342718846 0x137439f484f888a)))))) (q (q (q (q (q (w 0x218e1d585c090a7 0x1cfe26e82af0e7d 0x2b7238cc4250e31 0x9c2149c1cd0526) (w 0x10342de488d87ba 0x20062078800918b 0x23b413080ff084d 0x23761f48894884f)) (q (w 0x854109811b01d5 0x10342078c81113a 0xb3c0a388e481d7 0x3ec07a855901d6) (w 0x1ac437786670902 0x1b24367867f0fea 0x290a075c2af0da6 0x1fe461f848703da))) (q (q (w 0x121e15788370fde 0x4d6254813509b1 0x1b3e1cb8c5b0789 0x2c22369c4491611) (w 0x154c1e4489d888a 0x15c4203832291cb 0x2ca2477c47305de 0x44c2e28a090956)) (q (w 0x932483c47316a6 0x22da48dcb5f073e 0x4cc0a948b78b52 0x144453c41538456) (w 0x195a496cc811932 0x215249ecc7b1842 0x5c40a78149135a 0x25160aa86ad02da)))) (q (q (q (w 0x5c42cd820d18ad 0x24f44a28b251096 0x190c6198c9d146a 0x206c39d864d0d2a) (w 0x162439b87230e5e 0x206c39b8723125a 0x2d82106c5890e5e 0x119c1af846d088e)) (q (w 0x30e2321c3ed0bee 0x24a643987f91252 0xce61f483390ded 0x20dc3f788350759) (w 0x48c237893e8def 0xeee5d583ba925b 0x9248fc123123d 0x6fc0a440258052))) (q (q (w 0x48c16a864a8053 0x24f60df87748c97 0x1d1249fc61d1179 0xda41e949458aaa) (w 0x1074191494786ca 0x25724b3c42f12b7 0x2e424aec57f05de 0x24c06a44218842)) (q (w 0x100c068496b8122 0x1de60e687788807 0x91606b824501bd 0x28324b7c4cd04e1) (w 0x111459a497586e6 0xdf4300846292ef 0x107620e83b892f3 0x1a618f842900d1))))) (q (q (q (q (w 0x1d24ccc32d17ed 0x2b344ee41ad835a 0x95c12f8940933f 0x6fc44c87330a22) (w 0x14444a049a18502 0x26be61a89f4934f 0x267a4d9c67f1231 0x1c3433f812313f2)) (q (w 0x48c2cf499f93ba 0x6fc4a5459f8502 0x19fc38488c69297 0x22362fe888c937f) (w 0x2b424e3cb7108d1 0x274e27089ad02ce 0x8d24ebc4dd1455 0x26fc3aa423583a6))) (q (q (w 0x236a4dfc5d30eb6 0xdb40d649d983c2 0xdb615583b4835b 0xd841ae87ff0fe5) (w 0x1a6e34d82ba93bb 0x142c445881b12e5 0xe961d287d292e7 0x284a2b6c44b0ad9)) (q (w 0x1f4e29284510af6 0xc14186803105c9 0x17602e89f693c7 0x8924f4c2f315e1) (w 0x78e2c181e30186 0x28ea4f6c5a91625 0x6ac45a42c7858e 0x22d62d185e916ca)))) (q (q (q (w 0x27de3f787f91485 0xb22299c1ab0a65 0x30fa011c0230682 0x20dc15784dd119e) (w 0xd2c1b543418fde 0x23ac2aa811486d7 0x1fe439d861d119f 0x9e430749f98e62)) (q (w 0x6ac11449ff8506 0x206c22085d0941b 0x284e089800c8ba3 0x1db250fc1fb0131) (w 0xe844704a2d8956 0xc8c162879291c3 0x1b9c10647938226 0x182c3088a63037e))) (q (q (w 0x1443658773000a 0xc141b9875d00a6 0x1acc39888370612 0x1dbc3b1858f0e72) (w 0x202002c0850552 0x58c0d4820d870e 0x14248811110e2 0x2ec427d80610496)) (q (w 0xe8c1918b3f0ae2 0x23843c9800d0186 0x12bc0ed84730b02 0x129c16684b1095a) (w 0x1651682ef05e6 0x220427dc1110fa9 0x2cfc2b880cb0b5e 0x30c1d180a50c2a))))))) (q (q (q (q (q (q (w 0x2960ed84730b02 0x2ac24883431005 0x2940068113058a 0xbcc253847300ce) (w 0x1242052c005063e 0x268c46c80271652 0x16040f1804b0226 0x129c25581db08e6)) (q (w 0x101c20080d68197 0xe8401180270ae2 0x160408983230922 0xbbc25781db08e6) (w 0x287c2484023814a 0x3416483a311de 0x76c23985810046 0x29406582f3095e))) (q (q (w 0x23441024023800a 0x8c2458b29004f 0xbcc25581db014a 0x1d9a002c765000a) (w 0x1d9442f8023802e 0x27243c34005800a 0x206c15381bf0f0a 0x163c39d872f0d2a)) (q (w 0x9d4440876f016e 0x3b448b40a582ba 0x1cbc34a87f5054e 0x11cc3b7858f0e76) (w 0x76c25384a3095a 0xbd41b381af0362 0x76c05282290092 0x128c25884ad095e)))) (q (q (q (w 0x28b42538581000a 0xef2052c8fd04a6 0x32e102848d084a 0x1241e48a6f071e) (w 0x1fd416681db0166 0x14052858f0e5e 0x8143c785ae835f 0x76c17a8a6f0642)) (q (w 0x116c04041e38496 0x7ec1dd8871077a 0x2bc10241fb891a 0x78c01f804503f6) (w 0x11cc1c785710496 0x89400280a5016e 0x129c0ed81af0452 0xf12022c4af0b02))) (q (q (w 0x1fd402283c901d2 0x1dbc166858f0e5e 0xc8a022c767095a 0xb1c2e284010686) (w 0xb0c21783bc814b 0x340618b5f11de 0xe6c5378571014a 0x1402282f305de)) (q (w 0x160ed84730b02 0x11600283dd12c1 0x8142e183431651 0x29616381130b8a) (w 0x2cfc1b485df0a65 0x31409d83db0952 0x2c405241af8b02 0x294022800c814b))))) (q (q (q (q (w 0x16041cd8571035e 0x1425581db08e6 0x4441368204808b 0x18cc09c8a0c814b) (w 0x140ed858102c6 0x76c48d84fb035f 0x78e23985810152 0x91c0b189a50c65)) (q (w 0x140ed886102f2 0x11cc2c0866d0152 0x6fc1438c8283f7 0x1dbc3ae876d0ee6) (w 0x1410d89550497 0x12ac25684b103c6 0x11cc2c0866d048e 0x5fc03c42c583f6))) (q (q (w 0x2403082c502ee 0x7ec10d84a9035a 0x2c00284730b02 0x32c25784b103c6) (w 0x5fe054839f03b6 0x76c0bf82530195 0x2552054c0a9073e 0x76c27d417f8b56)) (q (w 0x814129824a83c7 0x12c453a83bd091a 0x160423981db0ae2 0x32a0fdc4ad0956) (w 0x140bf81fb048e 0x160423981db0ae2 0x91c50982048197 0x32c252813b0c66)))) (q (q (q (w 0x15c4054800503c6 0x32e2c0847303b6 0x90c191842d0779 0x29431981630a5a) (w 0x1406585a50b4e 0x160423981db0ae2 0x2ca45498b54814b 0x32c3e883228197)) (q (w 0xe7412181f70922 0x78e21685ca8197 0x78c1438ad30ee1 0x122c3b9832310be) (w 0x269429680cb040a 0x6bc0b185090a56 0x76c23985810c66 0xe742b380050956))) (q (q (w 0x99410240cb814a 0xc041e441f781e2 0x14241148b2b0166 0x4643b984a91102) (w 0x1c8c4f281491386 0x1cdc32687f51036 0x6fc3b8873b0e5e 0x1d8c3b680b70b1a)) (q (w 0x7dc2c087670eba 0x12c425781db08e6 0xe3c02280050956 0x29642f80cb014a) (w 0x2940fbc11109fd 0x1db2052c4730586 0x2920fdc75d025a 0x220429940a5815e)))))) (q (q (q (q (q (w 0x14a445b8322848f 0x1cbc2ca85d08497 0x1dcc05b858d0ee2 0x114256876f0ece) (w 0x4ec254824b0a12 0x11cc0ed80a5000a 0x99c06540458b02 0x1714483820509fa)) (q (w 0x11400680b10226 0x12b40ed8473014a 0x2f3c2d740458152 0x2642b8824d080e) (w 0x76c2c087670746 0x30c3b34099802e 0x1423980170132 0x3406280228133))) (q (q (w 0x1d9a052c1db1346 0x6b449d40a9818a 0x2a400681130922 0x2cac2a0837109b6) (w 0x29410d84a90a12 0x5c00284730b02 0x161c39b8723037e 0x8a2052c099145a)) (q (w 0x46402684a9048e 0x53c0a4800d009e 0x160407881130222 0x1425581db08e6) (w 0x99413581ae809b 0x264052804d040a 0x76c2c3873b0c9a 0x1d8a026ca2d037e)))) (q (q (q (w 0x1c944db4099895e 0x24d2052c1db02f2 0x2cfc252813b0896 0x76c2c081af1102) (w 0x1343ae40a98962 0x1143b2404d8962 0xdcc5e5404d809a 0x9d45958541054e)) (q (w 0x4ec25482290a12 0x16043b888d10056 0x1a540df809b03b6 0x1c8c39888370e76) (w 0x1d943b1858f0e6e 0x7dc1c789108163 0x14a42f083230ae2 0x2b4c3c384df0152))) (q (q (w 0x12a4114850904ea 0x1cc441b88d10276 0x1e1400b85870efa 0x11cc2c080b10ef6) (w 0x11400284af03b6 0x13404d84b1145a 0x1d9c06288d08153 0x1340548765002e)) (q (w 0x60a026c85f008a 0x9a054c1390436 0x2a4254852d1176 0x31400681130f26) (w 0x76c239858111c2 0x1d9a054c04d000a 0x2a4058c7650042 0x2c2054c04d008a))))) (q (q (q (q (w 0x13402280a90186 0x9b419e81f68153 0x116422481af0646 0x25842b883db0b4e) (w 0x2a405888e10746 0x76c0268005008a 0x8a2065c58108e6 0x3409d84a90a66)) (q (w 0x2a405888e10f26 0x1342558005008a 0x32c2c0847303b6 0x6be09687d68307) (w 0x166c31a812d0f71 0x172a096c1af0ba6 0x1d720d7c5c708ba 0x122c102809b025a))) (q (q (w 0x22ec13a81af09b6 0x1424252852d0452 0x159c1a485b103b6 0x20dc2c083db071e) (w 0x1c8c397881b0e62 0x11241e9858f0e6e 0x13405480b10306 0x12c400284ab008a)) (q (w 0x44c013404590be 0x4e409d88bb001a 0x13400280450952 0x32c2c0847303b6) (w 0x2292002c04d15f2 0x11642f340278ff2 0xbc457940458bde 0x2e9a026c13b0b02)))) (q (q (q (w 0x1bec2c740a98bee 0xfcc45640cb855e 0x174c0c6853906ae 0x1cec34a82a70baa) (w 0x2494199872f1036 0x1fe412e89b90b2a 0xccc417412d8e62 0x16544c285bb03b2)) (q (w 0x1a542ca85bd07e6 0x206c39887f90e76 0x263c1ab85890e5e 0x77c006418395a6) (w 0x44e10381130402 0x17ba0d7c57b1025 0x7662c98551160a 0x97c153816b0b75))) (q (q (w 0x13ac159830483bf 0x7de341835b069e 0x22446d832b16f9 0x1ce435987310ff2) (w 0xb430542478b0e 0xe6442b81f7069e 0x29e41e583c5072e 0x19643298be30e26)) (q (w 0xb640d87f50cae 0x2baa0fbc04905f1 0xf9c422424b8856 0x99e1d0889c849b) (w 0x2772136c5fd0671 0x10cc24242c588a2 0xb2620d868c858f 0x5fa034c00900d1))))))))) (q (q (q (q (q (q (q (q (w 0xabc37b417f8aca 0x4d62c0813485e3 0x65217ac0af0e59 0x843b84195814e) (w 0x17e42d488d485f3 0x15f444089c48673 0xdf41c28322867b 0xd6e20c8b9e8687)) (q (w 0x16f21b4c9150ab9 0xff21d1c59707e6 0x13e41a343bb8c02 0x240058060877b) (w 0xf262ca892e878b 0x8f611e823b0425 0x2c221e5c281137d 0x2c821fec57b0896))) (q (q (w 0x26841e44401814e 0x10ce1c68a6c8793 0x116e01080b70f6d 0x2c741e8838105ed) (w 0x159c2af831d08c6 0xe061a88a10863b 0xd361a7834d14f1 0x128222ec26915ed)) (q (w 0x11aa242c18f032e 0x20cc5db448b858a 0xe4461f448d8722 0x1286285899e8923) (w 0x432251c4250581 0x322a086c1db0456 0x9da253c67f0d2a 0x20dc2484277950a)))) (q (q (q (w 0xe4c1ca81e68963 0x227a27dc3b5075e 0xfdc57b44fd83b6 0xee445185670ade) (w 0x2bc218826f07ce 0x10c662589ce87ef 0x13fe206840f141d 0x10c62ab8a810861)) (q (w 0x1fbc2748c231861 0xbdc4af452d8ff2 0x9ec5f28caa8a67 0x47c24e458184ae) (w 0x248c10945a58a1e 0x70a2d3c7f70fea 0x25042dc41c3838e 0x156c08389ee8b5f))) (q (q (w 0x30aa083c64b0ab2 0x170e389831b09d6 0xc6a2e2cc4f10ad 0x26245db45c786d6) (w 0x19c03f45d18b0e 0x170e32c85c28bbf 0x4e009801913c9 0x30f22f0c32113d9)) (q (w 0x11344b2436786ce 0xa7e226829e8c2b 0x23c2319c63f0b11 0x1b4c191463f865a) (w 0xf74427464b84ce 0x74c145865e8d1b 0x17fc448428b8b3a 0x215c1928a588b3b))))) (q (q (q (q (w 0x197e3f185d306ae 0x1b2e42b81b714b1 0x129e30e84a71179 0x8d2369c9e90019) (w 0x113c2f041d583aa 0x2b4053800c846b 0x9642cc88a08dcf 0x16dc35d83be8def)) (q (w 0x74460d46bb8816 0x1c96225833c8df7 0x1d920f0c1e11861 0xffc236472d8046) (w 0x25dc17343ff88d6 0x160c1f180c312c2 0x1df62228ae68ef7 0x1eda3c2c3e71145))) (q (q (w 0x215a3c3c7bf002e 0xa5442b478f98ba 0x116c3df4295851a 0x17f41f2841688b7) (w 0x1ee62aa89248f27 0x273440b809b0d75 0x3235dc0f90fde 0x25fa3e8c2c10802)) (q (w 0x79411947d5870e 0x204e570875e8faf 0x1d2c2c08ca31281 0x220c0df862b144a) (w 0x1cd436b871f0ea6 0x1d2e1a084910b2a 0x940cfc45f033d 0x5e43708ab102f6)))) (q (q (q (w 0x2e9c0ed822d11f2 0x1d8425d84ad015e 0x8b6570875c804b 0x9625d80250ebe) (w 0x1dca116c4bb0459 0x94c22fc7631266 0x1d9447c820101e2 0x1b863af80a903b6)) (q (w 0x205e3b3890b11a1 0x1dca417c25f0cb1 0x13743ae87630e96 0x1b8404d88170722) (w 0x1d7c45380a90972 0x1d9425d84ad045a 0x12b43b48761004a 0x3c447e890c804b))) (q (q (w 0x2f042908149030e 0x15141a786690e2a 0x6fc324871f03f6 0x3c447c40a98eba) (w 0x1fbc1a086670136 0x3d422f41fb855e 0x98c2c0885704be 0x1c7c054862b0b9e)) (q (w 0x1cd4207840d03f6 0xe4426e875d037e 0x1da43b3875d1026 0xfb441383e50eca) (w 0x124c2c2802507d2 0x963b084bb095a 0xc8a054c7b903e1 0x10ac339846d070e)))))) (q (q (q (q (q (w 0x2c41f2879303f7 0x943b8822d8bfa 0x1d9c25c888c84c7 0x1dc425c826300fa) (w 0x9625d84ad004a 0x98e07c887310d1 0x98e131840b1251 0x260a012c0250ed9)) (q (w 0x1bc4369445f8532 0x95413d882c8a43 0x1fe44604581839e 0x352369c4dd0fde) (w 0xabc18346e18806 0x1d72183c7690ec6 0x1b94236422f845e 0x12cc01243ff87fe))) (q (q (w 0x1b9647e80de804b 0x1bbc18680510861 0xb2218c2af0d62 0x2b8a016c91d059e) (w 0x6fc2a642cf92ce 0x1bbe52b88568a9b 0x189a38ac1cd11c5 0x189e26e87ef0ff2)) (q (w 0x256a080c1890201 0x54308474b9606 0x7c42d084710182 0x232410a8bbd03de) (w 0x3060e6867f0c3a 0x1b42238c8ed0f1d 0xea424340098012 0x121e26e86270682)))) (q (q (q (w 0x122425681f90465 0x17f425c842304da 0xfa425980250412 0x1da4570862e83f3) (w 0x12ec3ae84b30eda 0x11b419b83228467 0xee41df839d06be 0x8ce21283e90466)) (q (w 0x1ccc129842505e9 0x9411985f70ee6 0x1da4570875f037e 0x12ec3ae84b30eda) (w 0x7e43b884ad0972 0x9fc15341f98976 0x1d8c15789f70d22 0x13740df80250972))) (q (q (w 0x8ce25d875d0eda 0x9b6140827d0d99 0x11b419bc3e50ecd 0x1cd461f840b01d6) (w 0x14c0288c01139e 0x1b3408d814d042e 0x9424987730bee 0xdc425d875d09ba)) (q (w 0x215a075c375069e 0x3ac31587e50876 0x192433c8ae106ea 0x315c1a7826d0ea6) (w 0x95c38f854d09ba 0x12b43b4823304be 0x124c01281f90eca 0x12cc3b681bf0ee2))))) (q (q (q (q (w 0x3ae1b184bb0eba 0xa0444c85130791 0x514183426d837e 0x1c8433f86af0422) (w 0xdcc1a98c570e4e 0x208419b43078ec6 0x315c180837108da 0x181c39186dd029a)) (q (w 0x46c108867b0cfa 0x6fc24983070d9a 0x199c119825704be 0x12042ac86270816) (w 0x17dc25c8763055e 0x943fc826d0ee6 0x1db426e84bb0eba 0x1dc425687690966))) (q (q (w 0x3ac3f781f90eca 0xd02119c02504fe 0x84c10880331802 0x1534393867f04fe) (w 0x120407d85590466 0x12e43b182af0cce 0x2b8426e80eb0fde 0x12b43b484b30eda)) (q (w 0x12ec3ae80250ee2 0x85a012c1f90eca 0xc8a075c21303aa 0x7e411641d586fe) (w 0xabc4fb4025804a 0x20b427541f989ba 0x22b438881550366 0xfcc19983570d06)))) (q (q (q (w 0x26e42dd87e50ba6 0x1654253874d0eb6 0x10720aac25d039a 0x11fc369422d873a) (w 0x8ce3fc84dd13ee 0x119a0aac28102a9 0x19cc191426d8e52 0x264a180c8151302)) (q (w 0x7e41a0866704a6 0x11a2183c2af0fde 0xd7c4054337870e 0x16ea1b1c81508ce) (w 0x1ca2047c261011e 0xfb42fb86430f92 0x8c6118875e8793 0x7c21f6c81d13f9))) (q (q (w 0x21cc3fc89f710c6 0x11fe2378a64883b 0x1072240c4250801 0x107626e87f9128a) (w 0x1472256c39310ad 0x12ce0de84e101fe 0x257a25cc1230051 0x15ec2f044bb8aea)) (q (w 0x168612183b68a3b 0x1782303c31f10b9 0x190e0128573088e 0x22e220dc41b0c0d) (w 0x181e2f2854f0b26 0x65621783df0329 0x120a1efc8d90ebd 0x1f1216bc4e105ae))))))) (q (q (q (q (q (q (w 0x1944938079007e 0x18e4397403f86ce 0x1d7a1b3c2810e76 0x11244bc46398e32) (w 0x16761c2859c8cf7 0x19f62938b230bcd 0x1d7a306c25d0c19 0x2bc37246af921e)) (q (w 0x144c5028542815f 0x6460c886508da3 0x1d7a135c26b0ebd 0x7fc3af41098212) (w 0x80e101875e83ff 0x1d7a113c2270ebd 0x8143af42018402 0x81e103875e840b))) (q (q (w 0x1d7a328c7e10ebd 0x8ac3af40ab8156 0x76e0ed875e8457 0x1d7a0eec1dd0ebd) (w 0x43c3af426584ca 0x446088875e821f 0x1d7a11bc1e5046d 0x21fc3af426f84de)) (q (w 0x1b7647a875e8da7 0x1d7a372c90d0ebd 0x23e43af471991fa 0x1c9e4c8875e8e43) (w 0x1d7a0bcc1790ebd 0x68c3af4733936e 0x1e3e4d1875e8347 0x1d7a3c9c9970ebd)))) (q (q (q (w 0x28243af47b9908e 0x1f2653e875e8f8b 0x1d7a3f0c9bd0ebd 0x27443af480b9396) (w 0x205647b875e9027 0x1d7a0b0c1e502c1 0x2d443af48179186 0x20b6597875e903b)) (q (w 0x1d7a419c8ff0ebd 0x14043af484594de 0x211e4d4875e8a03 0x1d7a427c89b0ebd) (w 0x23443af42ff85fe 0x47608e875e90bb 0x1d7a0a5c14b0ebd 0xc443af435986b2))) (q (q (w 0x37606e875e8623 0x1d7a33bc6770ebd 0x16fc3af47cb8f96 0x217e0f288b28b7f) (w 0x1d7a17ac2f50ebd 0x7941224861974e 0x54e0a9875e83cb 0x1d7a052c0a50ebd)) (q (w 0x143af41138226 0x91627e875e800b 0x1d7a27ecb790ebd 0xfdc3af410d821a) (w 0xc1e183875e87ef 0x1d7a431c9f30ebd 0x224c5cd40af815e 0x943db42b7856e))))) (q (q (q (q (w 0x1e243ed475f8f76 0x6ec51b88b08f13 0x1fb439887ef106e 0x144c28885d50aa2) (w 0x1f6e397881b0bae 0xb86237850b05c1 0x2fe461586ff08e1 0x1cc43fc859509ba)) (q (w 0x1cdc391872f1036 0x110c21d829488e3 0x11c650c8470852b 0x1bfe04f80f710c9) (w 0x1cc404f88bf03e9 0x318a3f6c73b0c3a 0x150462d823b140a 0x1cc43fc81e117f2))) (q (q (w 0x29e456987370e46 0x162463a872f1036 0x20a453c423b8b2a 0x1da4429876c9053) (w 0x1d7c01087be90a7 0x19bc0d5863a8043 0x7742b841ab8dea 0xad431345718b56)) (q (w 0x1fe4615894110ae 0xd642df462789ba 0x77413282048c77 0x66c0d2808084cb) (w 0x114c28e47bf8e32 0x112c2358ad506f6 0xf741cd85a08a3b 0x244584800c8b43)))) (q (q (q (w 0x15ec1cd85d910de 0x21961ee81af0896 0x17ba417c257105d 0x14a425e856b043a) (w 0x15fc1e8856707a6 0x12942f7456b85d6 0xf442b383d3043a 0x1e3210ec2eb0afe)) (q (w 0x129626e84e51852 0x2a21adc44706b5 0x1dea054c8730ff2 0xf8c2514195832a) (w 0xf8c1cd8a61001a 0xe6c1264195832a 0x25dc17383d68ef7 0x31e1f1864b018e))) (q (q (w 0xf8c1ec899b0645 0xa4c3b942e785da 0xb9c059876f0ec2 0x18e42ba857b0ef6) (w 0xf8c160800d032a 0xe6c05380c7014e 0xf8c433877b032a 0xa4e2ca8c0e818f)) (q (w 0x109406342c183a6 0x8442ac89ee818f 0x1cec397867f1116 0x16a422785e48423) (w 0x5ac61842e78af6 0xbb607982610292 0x90a1ecc12d0b15 0xf745ea8aff12ee)))))) (q (q (q (q (q (w 0x112c24542438736 0x84609182108917 0x222c13a86310a91 0x249a318c72f0422) (w 0x37a325c37100ea 0x11641ed477b8dc2 0x38c10943d787ae 0x2ec10a40e181c2)) (q (w 0x291c17840bb8242 0x53c32480e38fde 0x856157805301f6 0x1282071c2af01c5) (w 0xccc27543db8502 0xfb61f68c0c88b3 0x12862aa8b191909 0x29a21e5c1230795))) (q (q (w 0x65c319439f873e 0x3e422c41978326 0x18740ab8c4318ba 0x55e39887f90e76) (w 0x3dc2ac85a50d7d 0x3ce0fa81f101e6 0x2bba1cec39d0645 0xc430944598bf2)) (q (w 0x11b61bd846c8b4b 0x6f40f7816f0a81 0xdc095463384b6 0x15040b882a68257) (w 0x250464f4171837a 0xf8c62941bd90ae 0x3082433c44b0f1b 0x2ac06f4869850a)))) (q (q (q (w 0xf8c10e486f80c6 0xdcc29f421d8896 0x12ec13382f690ff 0x321225dc57507ca) (w 0x222c28586d117a6 0x1cdc391872f1036 0x118c18e86708da3 0x319218ec56707a2)) (q (w 0x91c1ca830d05b2 0x13ac1da83ad14ae 0x1fe441b89d9065e 0x161c39c86b30e62) (w 0x258c1ab8c4e865f 0x110c18d44eb94b2 0x62464246718876 0xc8425d4189940a))) (q (q (w 0xcc40844bb804a 0x1eb427d40339192 0x220e479820489f7 0x13d443a867d04d1) (w 0x26c10243838706 0x18ac5fc862689eb 0x13742ca88eb0c7a 0x1cdc39187310ff2)) (q (w 0x1bd43ec85cc8cfb 0x1f6621585f50cde 0x172a15bc09f056d 0x172e2c985511552) (w 0xec412e83931415 0x282a446c83713aa 0x22461c983a9151a 0x290430f83f51415))))) (q (q (q (q (w 0x7b40f58891075a 0x1cc441b872f111a 0x2a920b7c16f0b1e 0xd2c55242e585ca) (w 0x7ac524434b861a 0x2eca0f5c47b0b66 0x1cac45a84750b5a 0x19bc3dc82ff0a46)) (q (w 0xbfe225857b0be2 0x1da20a3c1471571 0x2c21fac3b5055e 0x1d9a23ac2310912) (w 0x54623a80b102a2 0xbec2fe83e912dd 0x2a9223ac0b10ede 0x2eda23dc02f006e))) (q (q (w 0x83e13b820f0732 0x1cec33f86ed0ecd 0x5440e684750b1a 0x1d9c03e80b082a3) (w 0xcc203ec2fb02a2 0x25344fa4151839a 0xf3e42d83ce84ef 0x76c2be83590441)) (q (w 0x16b61fd877088eb 0x1a6a395c4eb13d5 0xd5234dc6b9141e 0x1fd41a68515087a) (w 0x16b43b9434d9036 0xd5405b80b086ab 0x14041e740b18782 0xd560ed822b023a)))) (q (q (q (w 0x154413980050ed1 0x28d455685d50ed6 0xf8c26c427390d2 0x217405580c514ee) (w 0x1ff206ec00501ba 0x3743b589ad136a 0xa1c62c8273086a 0x16c42c28141037e)) (q (w 0x376215826f0a6a 0x162439d864d0051 0x1b7407882450232 0x222c40d83448053) (w 0xabc4f142738a16 0x1b141bc84b50ec6 0x1ae433486b30d46 0x110c21d873909ce))) (q (q (w 0x5c4c7858913b2 0x9d41a2c4930eda 0x196c04583ae86f3 0x194c4b483f90c3e) (w 0x13a412e8257106e 0x1cc4397851709ce 0x162456989d9130a 0xde43b5846f131e)) (q (w 0x22e2ca820904ea 0x1194040831309a9 0x6a40e0838d0282 0x8e4153829d0362) (w 0xc6c4a08663105e 0x145c34a852d0cd2 0x10d439d87310a2a 0x11bc4c7858915a6)))))))) (q (q (q (q (q (q (q (w 0x173c2c282750ed6 0x103c20584770eda 0x13fc4f141a9881a 0x32043b186a3055e) (w 0x1ce41ab84b50d66 0x124c4c7858915a6 0x9d404580170352 0xf64002408b8eda)) (q (w 0x18f42d741a98926 0x194c389832e8383 0x8e612b85b7105e 0x26141d1840f14b1) (w 0x13043b181c10472 0x17542e985150a2e 0x1a543fc881b03be 0x162c39d87310e5e))) (q (q (w 0x1da40d4876b0b2a 0x9d404581a98eda 0x70631c87668117 0x16f411cc25d0162) (w 0x22c3b285950b9e 0x8e62e782388627 0xfcc11c878b03c1 0x1fe456985150626)) (q (w 0x9d44c785890e62 0x1d7211cc08b0eca 0x64c1aa87c5115e 0x21ac3b3862f140a) (w 0x97c326881b0162 0x1cbc096825304ae 0x16240c183570e76 0x173c2c2898f15a6)))) (q (q (q (w 0x1d9411c876b0b2a 0x1d92045c2750116 0x1d9c3b4867d0c72 0x4b43b580b1000a) (w 0x22c56985890a16 0x2ba045c2750b9e 0x20743e2817b084a 0x8e62c2862f0e32)) (q (w 0xcb432c86eb0821 0x18f4189c1b70b2e 0x1fe43ba8925165a 0x162439d87310d2a) (w 0x1d9411c825d10a6 0x14d444081650532 0x22c3b9876909ba 0x97420e432d84ea))) (q (q (w 0x474062885c865f 0xbec26c435586b2 0x287433486c506ee 0x1d740df8c570f2e) (w 0x1c8c615832f06aa 0x1cc439b87ef0ff2 0x1da426e85350b0a 0x5c3b3808b0ee6)) (q (w 0x2022196c58f065a 0x1bc4498432f927a 0x1413a832e86ab 0xde649085bc865f) (w 0xcb61968693065d 0x13c02c864b0615 0x178423083b6865f 0x2034191839d0552))))) (q (q (q (q (w 0x20c1b88387182e 0x10940328535065e 0x19b2197c76b05aa 0x176c18480a70ac6) (w 0x11a401c804f001a 0x1134493808300ba 0x1d8c16a832f06fe 0x1d7403284250992)) (q (w 0x9d43ba893d0362 0x1dcc44082990afa 0x1acc39d86950116 0xcb43b585890e72) (w 0x52a02ec0170eca 0x18bc3e240a784d6 0x29c3ae8c5904a6 0x161413a805d0222))) (q (q (w 0x1a5404587731102 0x5c3b285890e76 0x2cb42cb899880bb 0x275c4028239124a) (w 0x1d9402e876909ba 0x22c3b98299002e 0x222c39887f90fde 0xcb43b585890e5e)) (q (w 0x24941898b2c80bb 0x1a541d382390eea 0x1da426e863d0e76 0x8e62c487310ff2) (w 0x127424d81b70255 0xad4077854d0a82 0x18f411c87651856 0x1da423784dd13ae)))) (q (q (q (w 0x1cc43fc87ef0412 0x1cdc391872f1116 0x219c3b142398b12 0x215c1a483730e52) (w 0x3bc2a0853f036e 0x94c0a5875c8627 0xc9c2e08b2d18ae 0x18f46158313081e)) (q (w 0x156408281ee8297 0x9ac3b18aab0562 0x18dc0c284c904a6 0x1d74329810b00ca) (w 0x2cac0d881b70d96 0x3bc26d84770a86 0x212426b432782ca 0x814115821910ba))) (q (q (w 0x76c08888150e32 0x1a5429a85850eea 0x1743b385890e76 0x594196876b0472) (w 0x22c3b982991102 0xeac23e432f84ea 0x1cec30e82571436 0x6f21e7c7310ff2)) (q (w 0xf3c12983270632 0x42c032818504d6 0x6fc0db853d0eba 0x136c271832f0362) (w 0x1fe439d861d0296 0x1c8c397888b0e62 0x1743b385890e6e 0x594196876b0472)))))) (q (q (q (q (q (w 0x22c3b982991102 0x165c462410b84ea 0x1eb401b849a8297 0x185c3298551190a) (w 0x9743fc8a1b0b7a 0xb7441581ee830b 0x18dc04f87ad020a 0xb6416882be820b)) (q (w 0x2743c68763060a 0x61420587ed13aa 0x1dd40db85390896 0x1cec34a873104ba) (w 0x1ce4359872f1116 0xeca0c2c7650b12 0x95c2db80ef0726 0x26c3ae8c591656))) (q (q (w 0x205438c82050456 0x5940c281db0222 0x1cc441b873b0d2a 0x1d942c487370e46) (w 0x16dc44141bd89c6 0xa9c0ed81110e32 0x1a540de853d0eea 0x162439888370e76)) (q (w 0x1dac11c805d0ece 0xa644408165065a 0x42c13a808b0ee6 0x13d41d941bd8eca) (w 0x154c12981db0222 0x103c2dc85c1165a 0x6f431e8c2b0626 0x1fe441b87650216)))) (q (q (q (w 0x162439b87230e62 0x1dac11c805d0ece 0xa644408165065a 0x42e13a808b0ee6) (w 0x29c31787190f89 0x2ad400640a78222 0xfc3f98481059e 0x1dd40d8819507ba)) (q (w 0x8e4085839b014e 0x59414c858504ea 0x1a5404587731102 0xcb43b585890e76) (w 0x181a01fc05d0ece 0xa7c02ec44d0816 0x20c01c8075035a 0xe342fc8065124e))) (q (q (w 0x1cec34a82a70362 0x29e2c487310ff2 0x1d40d6805d01bd 0x249c041803910ba) (w 0x1fe4032838d0bf2 0x97412985890e62 0x220401f876d014e 0x22c3b9857d0532)) (q (w 0x1dcc14b81c304ea 0x17601f876d0116 0x6c2a7818101a9 0xf1403081ad01a2) (w 0x19449380830072 0x6e0e1835b071a 0x3dc079861b17d5 0x7d42ac81cf03a2))))) (q (q (q (q (w 0x1ffc40c408b83e2 0xf945c0844b0432 0x251c53840d18bee 0xf945c080d10432) (w 0x19cc1ff40d1804a 0x3ce300838d07ca 0x209c3ef83910ec9 0x102c36c83bb07d2)) (q (w 0x11044e4881f0eaa 0x943b580f30ece 0x3c2d2410b8ede 0x2f0a088c30d060a) (w 0xc34182800f0062 0xc6140812c801f 0x60641b87f90fd5 0x6563cd80170f39))) (q (q (w 0x19720dec27f1021 0x174a0e1c39104ba 0x2efc2e142398e9e 0x43e087875c85bb) (w 0x8020eec1dd04a1 0x131c3ae42518ad2 0x1fe41bc8ade861b 0x1ba43ae431990e6)) (q (w 0x13cc2a743279442 0xcbe30e8850865b 0x40633f81011191 0x244c583835710d5) (w 0x4c438c43578aaa 0xde611581db0442 0x1efa1d9c3e70945 0x13c3e2820d03aa)))) (q (q (q (w 0x6fc0a4814d01e2 0x17ac2d485f90eda 0x13e08c875d0c8a 0x113419183870bbd) (w 0x1cec326804f088e 0x5740d381a50b12 0x237c564813f0ede 0x15f40ed82090452)) (q (w 0x1dbc50b8224809f 0x13c14c805d027e 0x13e2be81db10ba 0x1b9450b81751085) (w 0x17413580650ede 0x4fe2be81db1102 0x203406d84070bdd 0xe1c39485310646))) (q (q (w 0x26ec03d81c706fe 0x36e021803d00ca 0x11641c688cb0645 0x8340ea808082eb) (w 0x77406781750392 0x1c6406d88e702c6 0x8a401e8043026e 0x15f40ed804f027e)) (q (w 0x8b423085e0809f 0x20341bf838d0646 0x1912067c20d0102 0x20340ae81a1080e) (w 0xe1c05780d71006 0x18bc212800b00ee 0x1de2d483228017 0x7240d0836f0c8a))))))) (q (q (q (w 0x194033880d173e 0x18bc067800b00f6 0x134a005c57d084a 0x220414b801b102a) (w 0x285c2fb87e116de 0x2c3b280170ede 0x104024803b0ece 0x173c65c804f018a)) (q (w 0x1944b5877a8017 0x191200dc15f04d6 0xe1c19185a9088e 0x1e403d81a106fe) (w 0x2b0c22b87be815f 0x17dc44a82210402 0x22042be81db142e 0x2bc1c681c8819f))) (q (q (w 0xdba03cc07900f6 0x7dc1bf844d0a5e 0x10241f387190646 0x1d94212848101b2) (w 0x254067876f002e 0x3406187670126 0x25603c806700c6 0x2252057c3e70901)) (w 0x1cb43b78827142e 0x18406182fb015e 0x61801a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,127008962437172),(4,12215050373),(5,9408875406122755874868),(7,99134869016251545537388562),(9,544973491284549637),(11,8120885333),(13,95117890453556),(16,9335088446873300566118),(17,14362288213),(18,2040039),(19,1878122549037973564),(20,4361183585857220330342412972359721),(22,20741886032354377351900497636527213846589895140055862638657580),(24,13909417057456000262197),(25,1396149973036736519),(26,762659319474213650280250245124),(31,860288142531305585),(34,9408965512754617852094),(37,74356280539203979342659716),(38,9408879933364500881543),(39,77077507326957617134149684),(46,105015642398841),(48,631404734590577437118978621492),(52,13758529669),(59,140204578554060),(60,77075773283475091998474376),(62,1139536064412196919),(68,1477231810236194886),(69,59489200073338491438781840408640299028),(71,114859316620756203868667949),(74,347126233276342908686213949565803846221876),(76,15504023624),(80,92914571714612),(82,9076626847211917049908),(83,5172623588274705243112321279574076),(84,15385147566804842225684),(85,10000310324),(87,14295834771),(88,17046642775),(91,139102516093015),(93,1396146124410396679),(94,8523538487),(96,130869946607432654112858150),(99,14430150857),(101,4464598510128979419209),(102,9224371956932157210771),(104,9408961005854911881399),(110,4259943287720593451416111549540113988842848297),(112,170427993702427),(113,126035128835753815359070244),(117,93694038664121072536961028),(119,34156250045217882449068076),(121,16712081623),(128,8782535928677774469136868375404584),(130,36267501628909720660345297262041172526120120418325),(131,31133049917346786107006998),(132,95119098552372),(133,8891902669408210239548),(134,824251650474549300),(135,125905154768936),(136,123624766480036293507194898),(137,8449455563653923258420),(138,11363757328498919055401),(142,1040432130579152948),(149,21460573363691889757585447),(150,13909417057456000319541),(154,5030631864864080937448332884230327),(161,13909236889828251312135),(163,945885326617220876730410541124),(165,1711436583985127484),(168,53175367061161308051779955861036875782),(169,55314850262481736611979316),(170,38388006963242140734758953),(171,933516806482952131245741875241),(173,4575067281746565644332),(176,138551150108725),(183,164715276992707945446280564695102097104933),(184,13578244852260778000429),(185,15237560077027937501207),(188,828760199582089268),(189,125355601207437),(191,9408970008105223291046),(192,15385147566806989971524),(193,38388007003780038093422652),(194,23295079963650326091700267876345450755016173723692),(196,115465624213971494951591983),(197,13209264929289064030255),(200,8620791637624064549340932060078118),(202,963886880704634934),(203,544996581498593327),(204,31133566511758590756855830),(207,77682339342785391983952008),(209,9076626847213594787892),(212,453124442385452960651038859326),(213,17114833111),(214,16040190086),(215,140202162692246),(221,945893789097958189031244677156),(222,170427993726998),(224,14294892596),(225,4686035992510108082229),(234,14631444684),(236,886442146226130697281895981126),(237,12282388532),(238,9224227824150619832372),(239,14020966716627682312237),(240,572025880273846332),(241,9335178530960543686844),(242,9298149899635568771125),(243,27203967239142594794635270),(245,8376944684264916475841972049059861),(249,59153161108548706944126578513578147876),(252,126035128889805807785943100),(253,1153060607459262679),(254,572025877991931974),(255,846777896962129972),(256,846777896961998900),(257,828760198978109492),(258,846774597487591476),(259,846777896022474804),(263,465557787621984096316149940770384197771268),(264,13909308940825689251881),(266,309515538334565626953190416389),(270,9408879927316784152743),(271,8523251547150365327510),(273,1108007568553976006),(275,9076653869361651695668),(277,101717107875892),(278,120411020501140),(279,136901614297128),(280,136901614182452),(281,1032507282617245916113484423228),(282,77380661402831324217827543),(283,136351858360373),(284,38387896287285699708321854),(285,4686036011203685105772),(286,1396149423549374486),(287,6004321182253595136336352428212229),(288,130870721258093759498174490),(289,9335160512713877790870),(290,7932928714642998607924),(291,4686036011201268883526),(293,16980517086),(294,117112082899145),(295,9445881518899099820187),(296,1130506872912248884),(305,1032507282617142320124358205481),(306,102815344263220),(307,1108005919353659527),(308,16980091054),(309,12684992564),(310,140752388292814),(311,16980090932),(312,77380587588826833606058184),(313,15237582624166085378086),(315,38387896287281850947977286),(324,314465485176778209904411656236),(325,15385156547615750807578),(329,945824578020953225473837973548),(330,572009384579162156),(335,1153061708514427087),(338,111230510583068041811722301),(347,12545173134338767101957),(348,224857711657009),(349,812186592452325406393152118854),(351,37782363308647188701167620),(352,7748194943147648823081680478036012),(354,9445881502405955821775),(355,1153060606586601646),(356,9445872502353795154133),(359,972894631594934405),(363,111234309995293603084910637),(366,4650222623863016916914412688895564434901418028),(368,7261909813400476280563777573339208),(370,54504960145282637797999971273717907462),(371,1153061708313092311),(374,940923895053576465297988460582),(376,15385039471619370197028),(378,68916889244802979571499060),(380,8322211925),(383,77380661434357071230984244),(384,140752254075095),(387,1032497607963904402924228911156),(390,16711983144),(392,139102516609076),(393,61149660352903434361611502968788959276),(396,8458299659202765941071749430304821),(397,224306412503116),(398,5192918378791973297922174514561239),(402,14093884496544566591535),(403,75260244465991381575761973),(404,2250741493062791380996),(406,77380144857962414540718253),(407,1950088878778253332),(408,53175367061161308051770947012514693126),(410,15237573608719084118071),(411,140752388325581),(412,140203907670235),(413,7220817623877866079342034374049838),(414,9445881516150320717996),(416,126035128889805807785943060),(417,16175022289),(418,4685551092996910834003328623091774),(421,99135643833551885590626312),(422,124826276911211768623784006),(426,9076798001594171318404),(427,63473212942078795389283487209023193132),(428,9408699765737355640884),(429,17114734811),(431,140752254075087),(433,140754602918104),(435,1697926885889466390),(436,8458066892923630353929916713107506),(437,13209409044479287631951),(438,12544200348022625345556),(444,9076653872110430920756),(445,14631444681),(448,1720444885033148487),(449,633902378470293669818219995337),(462,117112150016204),(463,68916741670850387210559620),(465,1711436584253612092),(466,4612231004565539356692),(473,14295834757),(478,72845898136035275568423052),(481,13208422760010257981513),(483,69827109249079),(484,17114800329),(485,4686022494356817502249),(487,13909408028264298405941),(489,999917878962077846),(491,9482734457606637142166),(493,4685981958111746252841),(495,846777896961876020),(496,119311306784854),(501,119305065365576),(502,38388006967746293205024828),(506,12544812841420775301140),(507,9335133490566223437876),(509,69827377963095),(510,1148536666665402503),(512,120960776315027),(513,121508518387858),(514,140752186966171),(516,1148538865957093530),(521,572025877991956502),(523,1153060607526371543),(525,9445872508401713111253),(526,126035128889805807785836597),(528,1153054010255253709),(531,114859316620751259287593005),(536,8620333597090294540850978634670121),(537,132502896361612),(539,10920801280799883444231),(553,127008291610825),(556,140203907473598),(557,1139537163924217958),(558,1139548160517644462),(559,9408879910273146044591),(566,1153042465517404361),(568,1032555938708541834870418743349),(570,77075810226503386685145140),(572,572019281995948105),(573,12101519022649973727239),(574,1387141674538803220),(575,37783101291044113199169589),(578,1612345296145604655),(579,1032479775865289177382445940789),(580,139104932765880),(581,1153061706836664527),(582,31133049971391631775154196),(583,31133566511758590756855849),(584,12544240881519320178708),(586,14094753694022032130095),(592,4686026997956444872742),(594,309519165997400627436425879556),(595,15975159623998408925225),(598,25692736177649662017519660),(600,15385039468870591127572),(601,4169459613248996679725),(604,10920981455022487576612),(605,136903896260808),(623,1148538315932745878),(629,63473212942080912411587014841348767788),(630,77380587539281740146843854),(631,37480722248663321169739820),(637,983027153281842940166491512838),(638,950360687451996212),(639,4612190472718649008206),(641,140204712976606),(653,5192923292768438699446070352977961),(654,1153061706836664521),(656,69823436044574058253271172),(665,609136020643681736443536408710),(675,1153042465517404364),(676,13208364209364596613161),(677,139104932782264),(678,13577366650333441073193),(686,1878068121400131634),(693,77077544396112542662516937),(694,9408979020254428192974),(696,9408947487359112798260),(704,4685927890723740713001),(712,1139547611432943800),(718,1139543211775819981),(719,4685981958111276490793),(720,8449599697538193727694),(723,15237402456538739040278),(735,1040435979809529908),(738,945824577467492357567846662188),(739,1010267283535762680291636420684),(740,13134568225872584286281),(741,107603732989098573951705156),(744,4464575984433589985302),(748,139102651064453),(757,1153061708313116862),(758,139104395952344),(760,1148557009711145167),(765,115465624213971494951698470),(770,213856219611140),(771,517271738188315170049328972197987919831132),(772,216055242866692),(773,218254266122244),(774,563000536660877332),(775,213858904293420),(776,222652312633348),(777,224851335888900),(778,1153061708514394319),(780,1531274456545517588),(782,3547445),(785,2400521),(786,77380144848943670346965168),(787,8458074323888448941119745254866988),(789,1657394489444892719),(790,1603338098971279396),(791,14295408692),(792,933484170282471396879815335977),(793,111232539107862523746336813),(794,102763269865144461029916692),(795,3252517),(796,14430150708),(797,9408879909722450460724),(798,208915598770235),(799,1711436586065436741),(800,3252519),(801,1153061709051461851),(802,9408965508355497320620),(806,3547433),(807,216057927548972),(808,846777896357896244),(809,217707194990636),(810,126941269622481847775969294),(811,222105241501740),(812,224854020571180),(815,519972560685230348484481522552444562128940),(816,126941712344346214680379418),(818,14610325736477352624168),(819,13134644792563807584292),(821,1720444884832100399),(823,140204713033943),(824,224308895670348),(826,6287802009404685512048074960191492),(827,139100570148916),(829,9187564037178329325775),(830,13909417057456738836565),(831,3547447),(832,558497487125069900),(833,222657145061452),(834,218259904036963),(835,224307217989731),(836,1026918033095172228),(837,1148557008704356527),(838,140752186958037),(841,2629753),(842,3547457),(843,1319623416538112078),(844,1396163717401862163),(845,6652907678793014106880527666061382),(846,283750966988161028),(847,3318085),(849,3252551),(851,12544168821175697440773),(853,2810185),(854,175930383761456),(855,1121500773102043188),(856,3481929),(857,3514697),(858,15385048483766427336781),(859,120960574783621),(861,8458299659199629918006480336232489),(862,15385039458423552778281),(863,762589200042650530362150666244),(864,762589200042650530363560067078),(865,30829748465705265861550086),(867,1148557009711145189),(869,269901155030468521481365495852),(870,38085258954455229361668140),(871,114860570999345522087223366),(872,13909417050858997809199),(873,1139511873076625460),(874,32644797613789417134792777),(880,8154307659574082158732),(881,37783101318059662709833774),(882,1121499673590530100),(883,14295408774),(886,170430141227058),(887,63145226128560959319472702295252516908),(888,118209782145156),(889,51177813418727111886528013115288862726),(890,140204712845502),(891,563016480049291317),(893,15385134050510213914643),(894,14648255077280830267396),(895,4464494902046164852741),(896,115461677011617815458734142),(897,140204712976591),(898,33249260523574189116170278),(900,3449191),(901,3481959),(906,1387177408398270484),(907,544968543952085012),(908,12685000756),(912,1121496923536261172),(913,3481969),(914,9445881516149850955948),(915,846777894210412596),(916,1810638),(917,519972560624358360872851529183240877621292),(918,14363033721),(921,76775866172376164510892084),(922,37783101282031965672456265),(926,222657480679500),(927,37783396483985288355979324),(928,1139528367697477686),(930,14020088513050473963580),(931,9445818455310043119823),(932,4612240023311276949550),(933,8154433775211216748692),(936,1148550410896343247),(940,1130507972356915350),(943,116556286443604),(954,1441220604396478512),(955,38388006967746290587762729),(956,563016477566214180),(958,9445818454210464374985),(959,886468435086380007404119646281),(960,59489890029361810329072155870628462630),(961,1540282205959020614),(962,117111747322004),(963,1035945576267456614),(964,9372062982215652008021),(965,490943492714561614),(966,122060556394697),(967,8449437545956878884916),(968,108210962383546307593183300),(969,1022420481855488052),(970,122060287877321),(971,1657386792527716400),(980,28715308972093318854197292),(982,1787975784867209222),(985,13208364209364797939719),(988,9408979020803646873652),(991,936852637550182452),(993,1531274456545263635),(996,959367887646474292),(997,1139511873076510772),(998,1153040266158514377),(1000,990910679573143686),(1001,1148557009375387855),(1002,17181638861),(1003,101717040758837),(1004,140204713017559),(1005,62642445447188801996570217087752421429),(1006,12618969118932506058807),(1007,12618036868861838114889),(1008,1121500773101920308),(1009,1720444885033271358),(1010,1720444885033271351),(1011,8523251547150365376551),(1012,95118830026900),(1014,1697903792789823493),(1015,3416421),(1016,1396198906136027189),(1018,3383639),(1019,3383607),(1020,3416445),(1021,1720444884026351671),(1022,14093884496544566927422),(1023,1153061708313116883),(1024,114860497212371975625351241),(1027,609133602644441523650286469254),(1028,15504023592),(1029,68916889132204191451873332),(1030,17114587340),(1031,1153061706836607183),(1032,1396149973036736534),(1033,68915708495538680734318644),(1035,828762947757178932),(1037,3383679),(1040,1540278907021344823),(1041,69824827531319),(1042,1612349146651205702),(1043,14563606600),(1044,572025880273862750),(1046,139104396025908),(1047,224858516987950),(1048,108203546837467422882717769),(1049,455599717853449878307902922804),(1050,13134536690778379984932),(1051,3416405),(1052,15369576568),(1053,8053882952),(1054,15503794216),(1055,15502737448),(1056,15502966824),(1058,117107988676660),(1059,76473819184913245789143092),(1061,1720444884831944759),(1062,38388006967746290587762736),(1063,139105000103988),(1065,8855464044823222714428),(1066,10847144912193109417993),(1067,3320765255823988736044),(1068,140754200223928),(1069,7932928714643804070023),(1070,10000318516),(1071,139095066730549),(1072,1153058408301518900),(1073,990910679573217332),(1074,140204712845525),(1076,1720444884227964975),(1078,139102718173331),(1079,120958896611380),(1080,105015844151461),(1081,3416373),(1082,1153060609002676412),(1083,614090803742620131170341683364),(1084,11363649245956488470569),(1085,378322711073669126),(1086,1032519373351505860668500123689),(1087,13577312605488510787657),(1088,140200551833772),(1090,1153060607592603709),(1091,3449209),(1092,544989986912116756),(1093,3383655),(1095,139102919516314),(1098,140204444418232),(1099,140754468667600),(1104,563017031751532604),(1107,136901613240372),(1108,1396185707164614694),(1109,4464535452035601326102),(1114,9445881522749001416924),(1118,1387141674270367780),(1123,108210298332287599078989862),(1126,13134545706772720951337),(1127,114859316620751256066301993),(1129,1121496921522806845),(1131,10920927384338698674214),(1133,1711437685778645084),(1134,140204444393656),(1138,1540298698364862486),(1139,140204578291884),(1140,108202661339699891323461673),(1142,14020088513050473570349),(1149,108202661326193491427246103),(1152,12101519022650443767878),(1153,16712081480),(1154,32644723813294625893433412),(1156,15384967400829044949012),(1164,170430141227046),(1167,11437445226701668032534),(1170,1711436586065690677),(1171,114361021866126),(1172,126035128835757662777286697),(1173,170427993727014),(1174,32644797613767974040444964),(1175,14020088513050473963612),(1179,1139543212782469326),(1180,140752388227165),(1182,11806479219254102499369),(1183,1950091627691679780),(1184,37782363340203724858834988),(1185,8377269068684285226894576910385174),(1188,14093884496544566927454),(1189,38387564232372776082063401),(1191,1153058410315030712),(1192,17047216301),(1193,14362534021),(1194,77077544414117043620905126),(1195,3121509),(1196,1607853794636169276),(1198,1040450275608510671),(1201,33853944789819433645621292),(1203,14832804046),(1204,38387490413869084560539692),(1205,103364227653772),(1206,34156213174254881468710950),(1208,12617996332615759978518),(1209,15237582624166085443646),(1210,4575301488171192819785),(1213,15053052120388346691657),(1214,1153054010255270095),(1218,572025880273715260),(1219,13209409044479287418887),(1221,4464575988282216226838),(1222,1720444884228038750),(1223,572025880273731646),(1226,77380661366797577248817318),(1230,13208364209365737611302),(1235,2576175538829833489089161882615852),(1237,1612349146651205670),(1238,13577375657532561612848),(1239,4686036006804967432262),(1240,13208332683068834390054),(1241,238050106335270),(1244,1711437685778513980),(1248,1720444885033402430),(1249,210015244755031),(1250,77380661402831873436532908),(1251,77379443746523544093139004),(1255,3136320334185749331972),(1257,111234310058345647269781549),(1258,15384967400829514850324),(1259,13134644792563942072388),(1260,572025880273846364),(1261,1333157302144147492),(1263,37480722248671019093557292),(1264,1531274456948449300),(1265,812187196989031197201966637124),(1267,1333091880732368901),(1269,945824577910272770929064509484),(1271,13208332681418425950249),(1272,13208332683067693391913),(1274,13208440776058035019846),(1276,13909408043656387338281),(1277,114362699612293),(1278,14020097521898996146236),(1279,26105864236),(1280,1711436584052031547),(1281,9408965508355497582782),(1283,9408695262138332397718),(1290,13909417045359224873001),(1291,136901614297140),(1292,1878069770868924493),(1293,208915598639163),(1296,16711491656),(1297,4612231016111485501508),(1299,13208332681420103868489),(1300,1396220891536703526),(1301,1603340847884836932),(1306,210015244501051),(1308,1148550411634589886),(1317,1657386792527716423),(1318,972895727079120967),(1319,1878056575655616589),(1324,33853944789827131569438764),(1327,222105241526313),(1331,4612235513113841639501),(1333,235235811505279897966051762182),(1337,65289669010057028514799751),(1340,1720444885033402462),(1344,13134644785966536564809),(1346,1396172513025081391),(1348,1612345298024800335),(1352,1076486768202145926),(1353,119859250946199),(1357,1139548160853377244),(1360,3407993),(1365,13208377720165357969481),(1366,14093884491596093440062),(1371,609136019573626447386241253544),(1374,222852783928990245327164710916),(1375,1544791303614152742),(1377,77380661294714143680905388),(1385,572025880273862718),(1391,1387141674270367764),(1393,990910679573217413),(1394,544986138151632964),(1396,140753663410396),(1398,9445881521099398504670),(1409,972894631594926228),(1411,1720444884832075831),(1412,9076798002144061571207),(1413,1396185707164614678),(1418,633902378359608698477062373582),(1421,554009278781251606),(1422,1130525566757953671),(1423,15385134050509878386741),(1427,4464566959640202780692),(1429,1657386792661942313),(1432,1117019166727536681),(1433,4990042282019735149658621567631494),(1437,140743864459345),(1442,126035018141776923609833493),(1443,1139529467276443844),(1450,13758578836),(1452,7261914757906635710466344683380773),(1454,1842018980395655174),(1459,15385147558008279416877),(1460,12027736547755672788998),(1462,1400681610680434729),(1463,140204444295352),(1466,13134536697925339783204),(1469,136351858475049),(1472,140204444410040),(1475,1130524467044843668),(1477,1153061707105108183),(1478,1540278906820042759),(1479,139102651064468),(1480,1153054010523713741),(1481,972894631594336349),(1482,112713163833498),(1486,1148557009711120606),(1487,140203907596508),(1490,11363649242107862130708),(1494,13208364209366475923529),(1495,13208364209366677250121),(1498,16980353230),(1499,12618036865013211799574),(1500,13134590742770001485897),(1502,1396163716931960851),(1505,234198726703366148),(1506,1387137825308483604),(1509,56494725401866776300593047678365106182),(1511,1148536116573946006),(1512,140753663410381),(1513,1657386790648406055),(1521,38386900045993434027507756),(1524,30829305680793252013326340),(1526,13429788191944442880044),(1530,7231929911395786563693),(1531,418884249006489676),(1541,4686036006804967055413),(1542,14093884498193834369086),(1545,10920936392637465042952),(1546,28715419661567709145317420),(1548,9445881521099398504638),(1554,31131795439656287464644612),(1555,107598198429891477224464425),(1557,1711436585126027349),(1558,7261375016049396473581712483434500),(1560,1711437685778645052),(1561,13577362146732807004208),(1562,13245334270803194994789),(1564,11363649245956354228265),(1567,12544240880419607224340),(1569,1387177408666705956),(1570,1531292598890307652),(1571,12544348975607361216585),(1572,12618144960200965808201),(1575,210015244632123),(1579,1657386792527724585),(1580,1441214007326769193),(1582,1711436585125765173),(1587,14093884498193834369118),(1588,37783396483986388941447241),(1589,1441214007326769197),(1590,1441220607819104301),(1591,1787968085936906244),(1592,30829748429675369062522886),(1593,12101455965657785245703),(1594,13909408048608216727629),(1595,4686036011203685048382),(1596,990910679573217301),(1597,222109872152620),(1600,1783494178157273166),(1601,66524614721584),(1606,1612345298024652847),(1607,13577312588992682000429),(1612,1657386791655301168),(1617,1711436586065633325),(1625,26575626284),(1628,8456732724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141463488770ed1 0x81438c84330eda 0x1d943b787630b62 0x7400f86390e42) (w 0x254c031806900be 0x1dac0ed809500c2 0x1cc191401d8036 0x191400fc5a911ce)) (q (w 0x1864a980690896 0x7c039c80d0c89 0x184006809316aa 0x217400d801d035a) (w 0x173c65c804f0016 0x3404981dc8017 0x6c328825102c6 0x11d411383790262))) (q (q (w 0x8ac2be885d06b2 0x7140848152803b 0x4cc02c82211102 0x76c005822b003a) (w 0x19c039400b8afa 0x11c00d817f00f2 0x142401d80490082 0x18bc39b87230a9a)) (q (w 0x32e400b87650b12 0x1dbc3b487670eda 0x1401285cf0192 0xef200ec75d0016) (w 0x2e54214806b070a 0x17941358a93101a 0x26542b28881052e 0x32402380490952)))) (q (q (q (w 0x7429183390bf2 0x9b200ec00b0afa 0xfbc02685e30bba 0x12c25e8793026a) (w 0x1f24055885d0212 0x12dc1ac88810e32 0x7411585bf08be 0x14012857d03b6)) (q (w 0x1fa4103401d8016 0x86414c88810e32 0x25ac0bd8206803f 0x140ed845f0e32) (w 0xc8a024c0910c76 0x136418782e90f2a 0x17ac2d4817f0bf2 0xc8a025c0250bde))) (q (q (w 0x12c223844d16aa 0x204c13587190a56 0x18ec00f80490436 0x76c00e80910126) (w 0x7600580050afa 0x17e44058727033d 0x76c22f8ac30e32 0x7e031863b000a)) (q (w 0x100c29485ab0bdd 0x18c43780d50e52 0x5fc17783228093 0x1c6429585ef0b52) (w 0x6c00f821b0092 0x32e442e806900ba 0x15f42e7876f001a 0x30c225800b004a))))) (q (q (q (q (w 0x1d8a00ec01d018a 0x6bc10e87650e7e 0x7e3b680250ede 0x18c43782970dc1) (w 0x21742be800d0092 0x1adc057800c8093 0x2f0a025c42505ea 0xd040428215086e)) (q (w 0x1db400f8049037e 0x1cc422581190ed2 0x1d8c2c6873b0c9a 0x1d9400b8767043a) (w 0x4ec09c87190096 0x76c2be805d0452 0x173c65c875d000a 0x28e408e80250ede))) (q (q (w 0x1d9400b87670896 0x4ec09c87190096 0x1dbc65c805d0452 0x942be85cf03b6) (w 0x2c00e811d000a 0x762bb87328017 0x1cfc0d284330ed9 0x17c12987190ec6)) (q (w 0x1efa00fc0630e4e 0x102c3b6886f071a 0x1d8c41985870cfa 0x722024c765003e) (w 0x66c3288ab7096a 0x1241c589fb0f7e 0x343c78769003e 0x88400d80c3018a)))) (q (q (q (w 0x1b4c3b8805d044e 0x1d942c1877303b6 0x2c05887670c72 0x213c014876c8037) (w 0x254438c8771108e 0x89c0d1875d00ba 0x6c42e80c510b6 0x76c05887670b06)) (q (w 0x2c43b3401b8016 0x1d9c20982f8803f 0x1d94100885d018a 0x76c3e480b30ee6) (w 0x1db2014c00b0e32 0x1dc412987770216 0x76c42e87cb0402 0x1d7414380250ed6))) (q (q (w 0x1db4285894a8093 0x1dac3b98371071a 0x674040404b8eba 0xa43b384410096) (w 0x314020803b0fc2 0xa1c3b780250092 0xa6005801b0ee6 0x12601284790ed5)) (q (w 0x314378885d0219 0x13343b680490ece 0x1dbc3b980291442 0x1a22014c01b0016) (w 0x1261c68081097e 0x6fc13986470291 0x1d7407880490eda 0xf402181330dca)))))) (q (q (q (q (q (w 0x2ac42e81190e32 0x1dac11281a304ea 0x942bb86af003a 0x2c0ed876f0ee6) (w 0x2b4a00dc0290036 0x102c15088db0a6e 0x761b88469138e 0x14d441681a90ee1)) (q (w 0x18e43b28773050e 0x6c50b876f003e 0x1dc2014c4770016 0x1db4606803d81ba) (w 0x1d74002876b0052 0x1cec34a82870456 0x1cbc40d87310fde 0x7c2c487370e46))) (q (q (w 0x285c3b7800b0ee6 0x19f401e40058036 0x1cec34a822b0eba 0x1cbc40d87310fde) (w 0x1d942c487370e46 0x2c3b9801f0c72 0x1da400d8a170ede 0x11241914029800a)) (q (w 0x92c2ff8875088a 0xa4c3b5403d84de 0x236c50d834509ce 0x10e2ca8ca3050e) (w 0xa4c00781d70ab9 0x10c44f18c3f08de 0x1e343518763055e 0x102c27f840f1902)))) (q (q (q (w 0x328c21a84430086 0xf43b88595131e 0x143b480290eda 0x20dc3fc881b0d66) (w 0x1cc439787390e6e 0xa1c31c87650b12 0x2c3b9801f0162 0x285c3b7822b0eba)) (q (w 0x17fc43a40058036 0x1e7405b87408017 0xf8c2fc851c801f 0x7e267875c8037) (w 0x82014c5f70c85 0x15ec11a402188b6 0x1262fc829e8087 0x15aa025c3e70f99))) (q (q (w 0x9458a404d88a2 0x1862fc8724809f 0x2a2039c18d0311 0x165424a407984ba) (w 0x2462fa82fe810b 0x1b2a04ac2db0699 0x157c18e40a982d6 0x2be35d82628157)) (q (w 0x6642e485b31689 0x2d643ae80a108de 0x123436d870b0d62 0x2edc36b87ef0c5a) (w 0x28615782f90722 0x1d72058c4cd0eb9 0x130c3ae40cf89a2 0x35e264875c81ab))))) (q (q (q (q (w 0x1d7206dc4b70eb9 0x8ac3ae405980b2 0x426099875c81bb 0x4f2085c2310eb9) (w 0x50408b410d8282 0x4760a084d2822f 0x1f5a098c141046d 0x24fc39d41338282)) (q (w 0x1cc412e8262826b 0x18044a741378b12 0x74c0c983568273 0x2c1c6518213042e) (w 0x18d209dc5950502 0x43406d413d8886 0x2bb429185650952 0x4fe1f2867a821b))) (q (q (w 0x1fa0a0c50d10fd 0x1eea01cc0830072 0x1d9203fc7c10f12 0xfec041c771016e) (w 0x14c11f4153802e 0x57e32086fd0002 0x5ae00789c30f4d 0x31aa057c4dd015d)) (q (w 0x2bc550417584b6 0x9fc5b6891882f7 0xb0c1df417f8246 0x28a45014189885e) (w 0x15244f785090ab2 0x63609187f71116 0x162404d82330e61 0x29344b941938e2e)))) (q (q (q (w 0xca20ccc81b155a 0x206c09d419b816a 0x1cc4397867f0ff2 0x2afc5c6413b8e76) (w 0x277a0cec2d5024a 0x43c40b419f86ea 0x2a1408083308343 0x129c01982a70d32)) (q (w 0x19fc34a827d039a 0x96423e41018c3a 0x6963668c748347 0x1f7a0d3c20b041d) (w 0x1cbc3fa85d101d2 0x145c4e041a98b16 0x32343d441ad850a 0x25a42e9882514f2))) (q (q (w 0x120a0e2c59508de 0x13a44ac84e901fe 0xd7431241c784c2 0x113c20f88b48393) (w 0x4d42c441d78af6 0x3e441a851a826b 0x19fc09188c683bb 0x7de397888b0e76)) (q (w 0xaa41918343068d 0x82e2248746840f 0x15ec22583fd1665 0x21143a583b8841b) (w 0x116403b85e8841f 0x8562bd844b00ef 0xdf4292832d1661 0x86e3ff8bce8433))))))) (q (q (q (q (q (q (w 0x85c16685090166 0x112c091863103ee 0x2f3a10bc73b0cfe 0x15e408684a9008e) (w 0x2bb42b285230ffe 0x13e42a7410d8896 0x99c299421d870a 0x8a62108322844f)) (q (w 0x8a2115c97d0645 0x8a61ee897d0d1a 0x11ac233841506f5 0x12e025880d07ce) (w 0x9342b085670bcd 0x11642f584470646 0x42406282448463 0x156401a410981ba))) (q (q (w 0x194c55581050c6e 0xc6a082c0ef10ae 0x5a464742358572 0x2c7454883d082d3) (w 0x15ec2f485eb0ace 0x8fe0028760846f 0x542122c0151579 0x4a6495827f0252)) (q (w 0x19bc215836108d1 0x54622585f50ada 0x93600b87670ee2 0x13942ac8c8d0209) (w 0x52c0d1807903e2 0xafa128c7f904ba 0x7642e0814105b2 0x412133c8ed09ca)))) (q (q (q (w 0x1bca135c25d04f2 0x1214189855905b2 0x99c1358159191a 0x9740a58251013a) (w 0x1fe441b88010af6 0xf3c29e818482b3 0x5d40db81050c7a 0x200401f81590eea)) (q (w 0x187434a876d0ec2 0x1c8c397888b0e76 0x52c3f688370e6e 0x163c39887f904ba) (w 0x11dc1578852820b 0x4a2082c25d020a 0x1c5404e876d18d2 0x187433f8695020a))) (q (q (w 0x112c2c7825d0e76 0x5c126876b0ece 0x5042db8888820b 0x4143b141299556) (w 0x4142e78cb8820b 0x37442e81a08283 0x34c01c40dd8212 0x10c1d0840908c2)) (q (w 0x19c038832281a7 0x752038c0390102 0x1c60388109870e 0x1c419080d3044d) (w 0x9fc15381b100b2 0x58a069c85d0af6 0xe4040806500de 0xc84021822708c2))))) (q (q (q (q (w 0x10e2bd805900e2 0xe8417b80cd100d 0x15ec190831f0b52 0x25c1eb846880b3) (w 0x2d541c3800d0126 0x1a619182f700d2 0x16640e981730425 0x16403483491282)) (q (w 0xa9c0d8818b0086 0x15ec225827f18da 0x1d843b5876d1116 0x102c1d240438816) (w 0x1cec34a809b01a6 0x154455540598b1e 0xa9c4508a1b046a 0x19fc34a827f0086))) (q (q (w 0x1dac397888b0e76 0x1d843b688371002 0x163c39887f90296 0x1d84087805904ca) (w 0x1dac634876901ba 0x30ac18940438eda 0x4a40158bca80b3 0x1cc441b809b10ba)) (q (w 0x1cdc391872f1116 0x1a0c2ab8aaa80d3 0xaa432b8c4515ca 0x8140e58bf5150a) (w 0x95c02c85b700d2 0x1d84021825304be 0x1da4087880101ba 0x19fc3b6876b18d2)))) (q (q (q (w 0x1cc43fc88370e76 0x1cdc391872f1116 0x8c0a081050b1e 0x1a618183b08087) (w 0x10e3b280430ec5 0xe5c4928aab0dc5 0x6a413c85530aae 0xb5424287310ff2)) (q (w 0x1be2c3872f1116 0x1dd449285391759 0x6a403785530aae 0x1cc43fc873b0d2a) (w 0x1be2c3872f1116 0x1843b884f70fb1 0x22d42f88bb480e3 0x1f640eb89368103))) (q (q (w 0x10c2fc87710be2 0x24e00b87670af6 0x1f4c27b8bb50b99 0x92444740978bf2) (w 0x25c293832302c6 0x1bd433787d30016 0x25e12987710017 0x1da431681eb13a9)) (q (w 0x35410388a1124a 0x13e4214806b0b26 0x116410a85e9063e 0x112c12e85f900ba) (w 0x1fe43f7872f0af6 0x1dac030858f0e62 0x1992035c0930086 0xa9c01981670f5a)))))) (q (q (q (q (q (w 0x2a145e8821504ea 0x73438b88bd0ed6 0x19fc30e806b0ec2 0x14d42c7873b0d2a) (w 0x112c12e80430bf2 0x1ae00b87670126 0x15ec3d386c70121 0x1dc406a80908127)) (q (w 0xa6a048c06b0086 0xb9c2048527049e 0x112c2fc83a10832 0x1ac11f40d38af6) (w 0x141c292854e81bb 0x2f4406a8323071a 0x9d415381b101a6 0x15ec22585f9138a))) (q (q (w 0x9fc05341058412 0x16c4082857b02ba 0x29e2c5873b0d2a 0x1e442db824507e9) (w 0x311c23785c901c6 0x20dc3b482af1432 0x29c12f80d50fde 0x1cc403580430ed6)) (q (w 0x1ce4359872f1116 0x10e04880dd0b16 0x1d8a035c5250c0d 0x140ca40438086) (w 0x5c02187668123 0x29e5da88b48087 0x15ec22585f90101 0x10e02187648103)))) (q (q (q (w 0xc8a06ec5091405 0x17cc3e981d70706 0x2c7a071c57b0b46 0x164c06e4105872a) (w 0x31b465182d704ea 0x1374237863d00b2 0x1dac06b87691432 0x1a543f787f90e46)) (q (w 0x161c39d87310e6e 0x6ac02187710896 0x1e5c377854480b3 0x6c3b640dd9856) (w 0x5c3b380590086 0xdcc17240438eca 0x1aa43108bd300aa 0x2d4309860517d2))) (q (q (w 0x24ac13f847b1022 0x2d6404804280b3 0x1d843b482b700b1 0x19fc00b84930ec6) (w 0x1cc441b873b0c3a 0x1cdc39187390d66 0x10c05a876d0b1e 0x32c4ba853e80b3)) (q (w 0x1f6419184db07e2 0x1a2c14b8509058e 0x17d437a866f0e06 0x1c8c22587690ee2) (w 0x1da2065c58f0e6e 0x1cc4065825d083a 0x2d43b1876d0b1e 0x5c3b380590086))))) (q (q (q (q (w 0x10c06d8043107a 0x32e157848680b3 0x1384081862300a9 0x444808a4b05a6) (w 0x156157834b06e6 0x29e22585f5014d 0x10c3b8844b0a05 0x1db41838768821f)) (q (w 0x5434b81028253 0x199c0c0825f00aa 0xabc0fc84dd0682 0x1ce435987ef0ed2) (w 0x161c39887370e46 0x2d441e87630eda 0x8c02c8043021e 0x1a72021c04301b6))) (q (q (w 0x10c3b24055971a 0x154c0a18c708087 0x109c3a280c118ba 0x1fe439d861d09ba) (w 0x16612e858b0e62 0xf4c2b382cd0319 0x1f0a05ac57b07aa 0x136c3ec40c1813a)) (q (w 0x15ec5ce85090a82 0x1c8c0df87710896 0x40e021858d0e6e 0x1ca41b9878d0ec5) (w 0x1b8c07783491656 0x9e414180dd09c6 0x27e449e814b037e 0x1cec34a844b04ba)))) (q (q (q (w 0x1c8c39887f9106e 0x10c2c681030e6e 0x247c05980b481df 0x1dac077876c816b) (w 0x1eb435f40ef8046 0x144169830a8207 0xbcc006405186e6 0x16a419180cd09be)) (q (w 0x1a1c19a40cd8646 0x40c5ae83a90ca6 0x414305410f95be 0x9642da86530d0a) (w 0xa3c0c84105821e 0x1cdc08d8197036a 0x7342c7873b0cfe 0x182c37b8652821f))) (q (q (w 0xeac33340c18182 0x3040828b2701f2 0x19fc39780bb021e 0x1bfc39888370fde) (w 0x163c39d861d022a 0x66c25340c1839a 0x24ac13f811b1022 0x2ee0e6867f0176)) (q (w 0x6fc62c88850a81 0x1cec39b86950e46 0x2ed428482750b1e 0x17d4381866f0dea) (w 0x3be3b8804301de 0x1ca43c680510ec5 0x37408186e30692 0x52c14182791966)))))))) (q (q (q (q (q (q (q (w 0x1fe435987230eea 0x1fb434a861d106e 0x1cc439c873713f2 0x9740df858f0e76) (w 0x1db407780430896 0x129406e40ef8046 0x12e4609850f0022 0x20dc32681bf03ee)) (q (w 0x1cdc39187310ff2 0x163c39d869518da 0x1cec34a8c5904ae 0x31b407540118b0e) (w 0x3bc11f40dd84fe 0x14a4177821a81d7 0x13419141058896 0x1361f1879508a6))) (q (q (w 0x9fc3b880110ed5 0x54402180eb01de 0x2cac034814e8023 0x80428480f10136) (w 0x15bc1c78a0303fe 0x20dc39d864d0ace 0x6fc39b87230e62 0x43e42e811280d3)) (q (w 0x177407889db0951 0x15ec2b7806903fe 0x1a60df873b0c9a 0x11844aa806500f5) (w 0xf4402080470076 0x15ec034857107ae 0x33201dc2f30896 0x112c0828729066e)))) (q (q (q (w 0x156c4f386a68083 0x104059821301ba 0x94c08780070076 0x19fc34a827f18b2) (w 0x1cc441b873b0c9a 0x10c0df80eb0b12 0x4a4077801108e6 0x3bc2e787631972)) (q (w 0x8245bd85890e62 0x1342c2804301d6 0x8c3b680110896 0x461a98b2a800f) (w 0x1502003c0070ec9 0xd4421c86cd0dc6 0x22ac0e9811b0246 0x1bb448c8c6d0b4e))) (q (q (w 0x1a54397827f017e 0x1cdc391873b0cfe 0x150201dc1bf0b12 0xb6c24c86fb0e92) (w 0xe6409783cd092e 0xdc4b840418006 0x11e051860b03e2 0x600089e70d81)) (q (w 0x1063208041008d 0x465b4801105c5 0xf3421f81a50e79 0x20bc32b86a90022) (w 0x156c08d81230242 0x2fc37689190aaa 0x1cbc3fa873b0cfe 0x4612b87370e46))))) (q (q (q (q (w 0x3dc04f80131211 0x32ca009c58b0e62 0x2152023c2830206 0x3e446b814f031e) (w 0x16ec2078962809b 0x1bd43b840698b7a 0x1ee00b876704ea 0x1cc43fc89390b79)) (q (w 0xc8c1c2858f0542 0x112c2f485930b52 0x1c22c85f90af6 0x30b2051c07b04ea) (w 0x179c00187870a12 0x154400981031832 0x14d403480050b26 0x15f400385f904ea))) (q (q (w 0x1cc43fc873b0c3a 0x10c2c7872f1116 0xa84659828304f2 0x13409280468007) (w 0xa8400282b711ae 0x20dc3ce8cb30c82 0x1cec398864d0c3a 0x1e7400180430b1e)) (q (w 0x9fc00b807b0146 0x15ec22589c48007 0xc0b287670bf2 0xe0038275002e) (w 0x94c00580710f4d 0xc0038693054e 0x320a009c0170ece 0x17e403b404d84ba)))) (q (q (q (w 0x7fa034c44b0af6 0x16ac3038b7b10e2 0x1242f2840b0ad2 0x34c191837d0a4a) (w 0x141298bd100d2 0x1cc434a87f9054e 0x1c2fc85850e76 0x163c225857b0086)) (q (w 0x2440018013009a 0x4e0018013009a 0x1cec34a8097054d 0x12600380030b12) (w 0x112c2fc8bd100d1 0x4340e4832280d3 0x45c0ae821d02fa 0x2dec1ef81ff10e2))) (q (q (w 0x12ac57685690b56 0x112c2fc85230672 0x12402680690ed6 0x1c2fc8585042e) (w 0x1a5415382530412 0x10c00985890e76 0xe00b87670006 0x1e62009c2591401)) (q (w 0x1e7c3d38c2701c6 0xad40f940498f42 0x30e435e8559039e 0x7d2034c0f90fde) (w 0x3e449486bd0756 0x1b1c3cf407184ba 0x112c5cf40778f4e 0x6c42c282190e52)))))) (q (q (q (q (q (w 0x18400180430bf2 0x1dc003801b000e 0x1f1a030c0070af6 0x184291866f0956) (w 0x18600b8767000e 0x1fbc23b80490125 0x309c3d840498e62 0x94c00587cf0036)) (q (w 0x18740d9853500d2 0x2e39887ef0e76 0x12400587b90ee1 0x1840018043000e) (w 0x1dc2005c58f0896 0x2c00dc5230cde 0x2e00b8767000e 0x85a024c081000d))) (q (q (w 0xc02487cf0546 0x2c2c480070bf2 0x1d9c003801b0086 0x1ac191400b802e) (w 0x2ba41ad84290816 0x112c2bd85f9071a 0x1c2c787310ff2 0x8c001800b0362)) (q (w 0x94c0f140038eca 0xedc04d833f15be 0xaea003c42d1606 0x6f43d3400b8d3e) (w 0x280c2c983188037 0x9743b0881104ea 0x6bc05983dd0736 0xc2bd822306ca)))) (q (q (q (w 0x2e740d780b30036 0x15ec001822306ca 0x7645c988a08047 0x1db43b8803f04ba) (w 0x222c01186f10ed6 0x1cec398872f0cfe 0xf740d7839b0b1e 0x88c1b28b9d059a)) (q (w 0xe6c106857b0006 0xa011c00307ba 0xa011c0230c72 0x2b8a011c023018e) (w 0x16242c98731004e 0x1dc402e825d1406 0x29a013c0030736 0x64c3b4403f8af6))) (q (q (w 0x1dc43b6825d1012 0xe6c1ee895d007e 0x10e3b080030046 0x214c15480ad077d) (w 0x20244b3877104ba 0x6bc378803f0006 0x8c02183dd12ba 0x83a01fc0030736)) (q (w 0xe6c1ee83fd12ba 0x8e0018023007e 0xc01185f90451 0x9d437a801a8047) (w 0x6bc05987611022 0x162439d867f0006 0x1c544b38c788037 0xf741cd876b12ba))))) (q (q (q (q (w 0x19fc30e80b50006 0x1d842c4873b0e5e 0x8c00183dd0036 0xb3a00dc0030c72) (w 0x30c006876b12ba 0xf741cd83fd035e 0x8341b280268047 0x88c06380230926)) (q (w 0x30c00688650af6 0xf741cd83fd035e 0x82411f80030036 0xd200dc44b0036) (w 0x175a011c60b010e 0x12ea013c291032e 0x13a01ac6010efa 0x112c23182c50156))) (q (q (w 0x2e2a01fc5f70052 0x2e4419140438bee 0x1fdc3f881988093 0x17f4180404f8502) (w 0x22a030c40b07ca 0xd40244069978a 0x102c01ac13f0c02 0xa1c3bb404987ca)) (q (w 0x1dac03bc76d00d7 0x1da03dc25d004a 0x9401f407784ba 0x17dc1b1403f87ca) (w 0x1ec1f280818ee6 0x1843b8840b0092 0x10e1f280428093 0xfb201ac3e50069)))) (q (q (q (w 0x1db41868769050e 0xd4012876b04ba 0x1ec01f877280f7 0x1843b88049006a) (w 0x17fc11440358816 0xd601a876e807f 0x167420b820b0645 0x142c11c40498bfe)) (q (w 0x111422485a080c3 0x21e28989a680f7 0x24612c82610ca5 0x21cc41b86191749) (w 0x108c03d80488127 0x7b4178404987ba 0x28e1f2876e812f 0x28c25d85fd03f5))) (q (q (w 0xa1c60640a78ede 0x9744dc87431036 0x1dc4012876b0ee6 0x17dc24540ab8eda) (w 0x2ac1cd8025041a 0x1dbc01a80a3014e 0x2b624587288157 0xc343b482af08fd)) (q (w 0x1db4012876b0eca 0xd405387710156 0x1dc2055c7630ede 0x1dac3b980a700ee) (w 0x29e3b780250156 0x8dc42c80d10265 0x29c012844b0bee 0x28e3b780a30156))))))) (q (q (q (q (q (q (w 0x29e19384c50ed1 0x2ae05180cf0edd 0x1c7c1708a891655 0x24c237850b0e0e) (w 0x193c32986a50f5a 0x12cc382811f024a 0x1d9426287690b02 0x6fc3b5850b018e)) (q (w 0x2ac17d8025006a 0x1db41e0876f0146 0x1dbc05183c90ee6 0x18043ea822a806b) (w 0xd43b783e50976 0xd63b780350996 0x165416d843d04ed 0x26e43c585ba8127))) (q (q (w 0x52c53540a38b2a 0x2e343ef808b1002 0x222c43988370ff2 0x59434786910fea) (w 0xe4413a888118b2 0x1d2045c2f904ba 0x5dc03289270072 0xe606f81e502c2)) (q (w 0x26c30e870b00d1 0x19c01c86df0db6 0x19e012876a8073 0x1a6164835f09d9) (w 0x1da203ac0670edd 0xc3444a8773135e 0x2ae16a822f07d2 0x12a05ac41b08d9)))) (q (q (q (w 0xc34138404b8bee 0x30e1f485fd019e 0xfa42fe842b00d1 0x1a405a811c80d3) (w 0xfa42fe80250856 0x1d943b787710186 0x2d601a876705f2 0x10941f48c0b0101)) (q (w 0x1d82061c0250ed6 0x1dac3b180c30156 0x1dbc01280350ece 0x1dc04040ab816a) (w 0x2ac03383e9084a 0x29a03bc76f016a 0x2d403b82fb04ba 0x1d9a03bc76d0ede))) (q (q (w 0x1dc3b24081806a 0xe4416a81fc814f 0x20405380670ec6 0x2412055c76f016a) (w 0xabc36a87351676 0xb541c884dd08de 0x1dcc2fb830d0ed2 0x2d404080a700ce)) (q (w 0x2063b180ab0ede 0x20417d83271075 0x20605a825d0ede 0x1dc3db81c30f55) (w 0x1d9c05a876f004a 0xa1c42640a7806a 0x6fc05a825d014e 0x9740bf40a78102))))) (q (q (q (q (w 0x20401a876700ea 0xe419140ab816a 0x11a421a844d0fbe 0x15449e40398212) (w 0x1d0c0b286950fea 0x14bc2de88e70e9a 0x17ac04e809f0b26 0x1ca422a860d0bd2)) (q (w 0x1d8404580390816 0x15cc12e83910b62 0x1ca201cc0290bee 0xe41b18109101e) (w 0x1d8c3b985f70052 0x29c03a87650156 0x1dc3b780350ece 0x1aa01cc0b50102))) (q (q (w 0x1dca02ac06704ba 0x20401c80550792 0xe63b680b50ede 0x7340f8887b1179) (w 0x1ae1cf800c80ab 0x1d63b184c10ed1 0x1de3b780b10071 0xfa401c84230bd9)) (q (w 0x270a040c7710ede 0x12fc3b482630ea6 0xfa401a87670ee6 0x2043b7803904ba) (w 0x1014204408180ee 0x1854191839d082a 0xe430080810842 0x2063b2876f07d2)))) (q (q (q (w 0x146452f806d0ca9 0x184436080470e12 0x30940ce849f03ce 0x68c158855903a2) (w 0x21cc4ea81f1178a 0x20417c825d0722 0x1dac01a876705aa 0x11e03b876f004a)) (q (w 0x1b5c3ef843515d1 0x1aac639406d8722 0x5140f7408b971a 0x1e441a78559133a) (w 0x1ac438583050612 0xafc21f87df0db6 0x27404f83ab0116 0x10340368873008e))) (q (q (w 0xe430083910816 0xb5404082f904ba 0x943b580350ece 0x1da2023c0770ede) (w 0x22e01c876f097e 0x1dac0458047091d 0x1d9c040876f004a 0xe44818077006a)) (q (w 0x12fc03e40358ede 0x278c08886a88073 0xd44a1898a808f 0x394120407785aa) (w 0x9640e78a35051a 0x1654397881b0e76 0x126c095849c8103 0x176443685208117)))))) (q (q (q (q (q (w 0x9a053c3dd0736 0x161c397881b01d2 0x3841454027806a 0xcc0138c7104aa) (w 0x22a41408b0b02ea 0x19fc34a8731039a 0x9e01a85870e76 0xce2a9859b0279)) (q (w 0x1a02055c8090ed5 0x2ee41c983b5028e 0x2ac3b48c3f055e 0x206c39887ef106e) (w 0x161c39c86b30e5e 0xd400d87730eda 0x1dac3b880a70eca 0xdd429d85c4816b))) (q (q (w 0x6dc21d8443008e 0x17542cd87da808f 0xa1c397881b146a 0xa9c61980968187) (w 0xa1c0ba80c3008e 0x2740558769055e 0x1d840538765016a 0x1cc43b58771004e)) (q (w 0x1cbc40d873b0d2a 0x1cdc39187390d66 0x6c3b9876d0b0e 0x4b2013c0350ece) (w 0x6c3b98027050e 0x9e01a85870ece 0x1fe43b589fd1081 0xd43b685870e62)))) (q (q (q (w 0x9c42f877104ba 0x40402c8840808f 0x9743b5876d006a 0x210202cc85f0ee2) (w 0x8d204bc07909ba 0x2d629f854106e6 0x165c05a85090089 0x8cc156863d0b26)) (q (w 0x1da442984dd0e8a 0x17404b809b1012 0x1dcc2bc80590ec2 0x1dc43b2825d008e) (w 0x1c8c013885f002e 0x1cec39887370ff2 0x1db401a876b0b0e 0x8c04f8634804f))) (q (q (w 0x166c31b84430eca 0x194c55683dd0aa6 0x13c3d98b070c66 0x73454282811616) (w 0x20dc39d861d0cfe 0x1cdc391888b0e62 0x161c397881b189e 0x1d9c00d87730a16)) (q (w 0x8e013876d006a 0x160c2ec86f10485 0x263401987fc808b 0x206c3988837050e) (w 0x6c3b985870e5e 0x1b42019c76d006a 0xdc095861312f6 0x9cc4b9843b0886))))) (q (q (q (q (w 0x27c143898d02ea 0x1143b28033013a 0x1a543b480230ec2 0x206c62787710e76) (w 0x6c3b9850b0e5e 0x1db401385870ece 0x1ad43b24023806a 0xf742a9859b0d06)) (q (w 0x2a140278b070cae 0x313c39d867f039a 0x274c285872f1036 0x6c3b987310fde) (w 0xd42c387370e46 0xeb422e87648067 0x30cc2c9855309b6 0x19ac315886905fa))) (q (q (w 0x22c0c386d100e6 0x11bc4fa8aab0066 0x1dc4627802313a6 0x222c39887ef106e) (w 0x1cdc391872f1036 0x6c3b9850b0b0e 0x9c3b680350ece 0x31d447682948047)) (q (w 0x8c6338595181a 0x1cbc40d87310ff2 0x6c3b9850b0b0e 0x9c3b680350ece) (w 0x5c03780828047 0x8c01a80270eda 0x1c0400382ca8047 0x2cc5a385d90486)))) (q (q (q (w 0xc41408b0b0ee2 0x1dac2bf839b039a 0x206c39d861d0cfe 0x6c3b985890e5e) (w 0x2ea003c3dd006a 0xbec00387650dfe 0x8c01a858d0e76 0x30cc1b68856804f)) (q (w 0x19ac2ea843b0886 0xa944ba83ae8063 0xc42c985530b36 0x1cbc40d8731106e) (w 0x10ac0ba87370e46 0x316412a8771037e 0x163439d8695050e 0xc601a876d0046))) (q (q (w 0x1b0c12481870539 0x19401786f1043e 0x3640a7814900c6 0xc404d81ed01be) (w 0x3164215825304aa 0x29c3b2828702ea 0x4c40df80270ec2 0x1a543b685850ee2)) (q (w 0x8c2c6873b0c9a 0xd400d87730ed6 0x1c0608764804f 0x8c3b3802705f6) (w 0xd52003c76d006a 0x1da44b3807b15c6 0xf741cd80af12ba 0x215a017c57f0eda))))))))) (q (q (q (q (q (q (q (q (w 0x20a4288808713c2 0xd40d186590ce2 0x110c0e783688063 0xd440d898f0cbe) (w 0x21c41440338b2a 0xea4019828d052a 0x23b44c281e10296 0xce01a87f90b2a)) (q (w 0x1a1402884ad0ab9 0x96404881e90f5a 0x187433580310066 0x1acc397881b0e76) (w 0x20042ca88ed0e72 0x1cc406588370ff2 0xbc3b280350b1a 0x1dcc01380070ec2))) (q (q (w 0x1cc43b687670036 0x1dac01180350b1a 0x54c01d8760800f 0x217c3b8876d0046) (w 0x32ca013c035000e 0x27e449e80ed02be 0x217c3b880270412 0x193434a876d000e)) (q (w 0x163439787f50e76 0x1962003c023006a 0x19c40ba8273023e 0x313c1ba898d050e) (w 0x6c3b9850b1656 0x1cec34a876d0ece 0x1cdc391872f1036 0xd400380230b1a)))) (q (q (q (w 0x9e00b80828047 0x8a017c0350046 0x1db4003802f00de 0x8e01f8007806a) (w 0x110c62e878b0025 0xbe12c8a350746 0xcba007c00f0f4d 0x162438b873b02da)) (q (w 0x36c3b54031806a 0x2f8c0164033800e 0x1dc2016c5951036 0x39433040378046) (w 0x18443298c7b146a 0x23418282d909f6 0x27540c3855b0aa6 0x9a435a8a4f0666))) (q (q (w 0x1e442e6816f04a6 0xadc1578b7509b6 0x10ac3b4846f0b92 0xdc3b285ff01aa) (w 0x1dcc00385350ee2 0x187444387670036 0x1cc43f788370e76 0x1acc397881b1116)) (q (w 0xd401985890e72 0xa1c0178292806f 0xccc397881b074e 0x1654492825d130a) (w 0x1cc43fc801b0ee6 0x5ba017c0350b12 0x11bc1578b75144e 0x1d940a589eb09d6))))) (q (q (q (q (w 0x26144928333005e 0xdc0d6859504ba 0x1fbc3fc888b1036 0x14d42c487310e5e) (w 0x6c3b98033000e 0x71a01bc0350ece 0x8c3b3404788de 0x3fc157862c8047)) (q (w 0x8c3b280d50ed2 0x1cc43f78037000e 0x8e01a80330b12 0x1dc42ca828703bd) (w 0x1cc434a87f90046 0x1dcc01b85890e76 0x8e01a87670036 0x15442a9877f057d))) (q (q (w 0x2e45b3808f01fa 0x7344c38031026a 0x1cc43fc873b0c3a 0x1634397888b0fea) (w 0x152018c261006a 0x5433a81a70d32 0x7344c387150ef2 0x1cec30e867f002e)) (q (w 0x1634397888b0fea 0x28a00ac25d006a 0x1fe400b80951892 0x163439787f50e62) (w 0x179a01bc25d006a 0x26c428481190eb2 0x2cc06a8769175e 0x1dcc2be85f900ee)))) (q (q (q (w 0x543b0805d006e 0x222c00b8083000e 0xcc011858d0e5e 0x23940474015806a) (w 0x187416a81cd0062 0x1fd439887f90e76 0xc601a858d0e5e 0x1f7c3b485531945)) (q (w 0x1d8419e843501aa 0xdc3b985f90062 0x1fe43fa801502ca 0x5c398872f0106) (w 0xd401980230b1a 0x21f45c74015800e 0x1da40ee87650846 0x1fbc00385ff0956))) (q (q (w 0xd400a85890e62 0xa1c0c140238ee2 0x8c003853504ba 0xd400d87730ed6) (w 0x175421a824a8047 0x10ac54d8593050e 0x1d94613876909e2 0x1cc43f78007007e)) (q (w 0x1624011872f1036 0x5401a801b0ee6 0x1caa018c7670ee2 0xbc3b28c270296) (w 0x6b449289850666 0x1fbc003853504ba 0x1cbc40d87310ff2 0x165401180150b12)))))) (q (q (q (q (q (w 0x1d9c00d87730062 0x96c3564023806a 0x162439d86950372 0xd43b3801b0ee6) (w 0xb2011c0150046 0x2614042827b0666 0xb640d81831862 0x26c02e8b871831)) (q (w 0x7d43b082a90816 0x3e443c86bd1252 0x1c2fc84ab0ed2 0x1cec30e87650e62) (w 0x20c12e876b0b1a 0x8c01a8015002e 0xbb40e587e6805f 0xb404782750ec2))) (q (q (w 0x1dcc2ca818302aa 0x1dac12e8131005e 0x1cbc00385350b0a 0x193434a80170106) (w 0x1cc43fc873b0c3a 0x8c2c687390d66 0x1a6a016c035002a 0x712017c035048e)) (q (w 0x91c01780f91886 0x187400b8c49012a 0x206c44587f50e76 0x163439c86b30e5e) (w 0x171a017c2d5006a 0x5c4b182bb0d9e 0x222c3fa87310ff2 0x163439c86b30e5e)))) (q (q (q (w 0x196435082d5006a 0x1c441b5800a8063 0x2243c1815714b2 0x1fe400b801318ba) (w 0x1cbc44587f50e62 0xd42c687390d66 0xb543c0400b85aa 0xbc023869a8027)) (q (w 0x16546248095048e 0x1acc39787f5002e 0xb5401a858d0e72 0x6cc24282a6805f) (w 0x16f428f83c28067 0x196418b80890e36 0x1cc43fc800b0062 0x1ce4359872f1116))) (q (q (w 0xbc16a80350b1a 0x30e41598c248017 0x187400588cd1362 0x222c39887ef0e76) (w 0x2e01a858d0e5e 0x2c08a855b0351 0xb416a825d0066 0x20c34a861d1116)) (q (w 0x163400b873b0e5e 0x1c29a80150046 0xa142fd4007806a 0x1ef2005c517023e) (w 0x11c439840158006 0x18fc2738a2a8047 0x23b414a8948805b 0x1cbc63a87f91036))))) (q (q (q (q (w 0x142c63b85890e62 0x1d8a017c595006a 0x1db400fc007003e 0xce003883e8063) (w 0x263401bc4350f19 0x1dc4397842b1036 0xcc3b5802f0b12 0x6c3b980070ec6)) (q (w 0xc601880350ece 0x1374119809b00f1 0x1cc406b876904ba 0x5c1f380830b12) (w 0xf0400387630e5a 0x7c3b680350062 0x1cc430e8070803f 0xc601a85890e76))) (q (q (w 0xccc20684430151 0x26144c7804d0102 0xc4143858903c2 0x31c3b2801f04ba) (w 0x6c3b980070ec6 0xf8c44b4031806a 0x1dc42ff80070ec6 0x1d8c3b683890062)) (q (w 0x8c2c44031800e 0xbc3b54023806a 0x1d8c0118769095e 0xd400d8773000e) (w 0xa1c01b81ba8047 0x1cc43f780f90856 0x7c2c4872f1036 0x1dc401a801b0ee6)))) (q (q (q (w 0x31c3b280310046 0x13ba017c0070ec6 0x313c195828702ea 0x142c00589ad1656) (w 0xbc3b484af0ed6 0x206c3918023037e 0x1cbc39b86951116 0x7c01885890e76)) (q (w 0x1c3b180c70eca 0x2e01a801b0ee6 0x9c00f813700e9 0x2c39683e70ece) (w 0x8e0038763006a 0x1db40bd84af0ed1 0x9c00f83e70046 0xd4005872d0ece))) (q (q (w 0x15a017c0070ec6 0x10940a687d10056 0x431086290082 0x3b414189ff1966) (w 0x6fc49e825d01ce 0x1fd43268695002e 0xf9c39b87230e5e 0x233c00387630e5a)) (q (w 0x1cec30e87310ff2 0x9c011876d0b12 0xd400f800b0ece 0x405f891e8003) (w 0x1cec33f802f0ed6 0x7c00587670b12 0x2cc0cc4001806a 0x142c140872f06ce))))))) (q (q (q (q (q (q (w 0x2c242bf876a800f 0xf74422807b000e 0x1dcc1cd8b8f0846 0x161c05b87670036) (w 0x163a005c0010eda 0x4002401f800e 0x12400587608047 0x1d9a005c771008a)) (q (w 0x1dbc0058771016e 0x2c03487708017 0xae00081c08017 0x142c1e5402f817a) (w 0xce13a82108063 0x9fc636801118b1 0x1d8a008c73b0d2a 0x19fc3ee403581ae))) (q (q (w 0x162c39787f50e76 0x2ac3b9801b0ece 0xde3b7802f006a 0x6c3b380110b11) (w 0x1d43b680118ee6 0x4a01fc00b08ee 0x1dac09182d50066 0x1fd43b384ab0bf2)) (q (w 0x1d9a009c72f1116 0x1dbc3b9801b0076 0xfc2c680130eda 0x1dbc3b9801b006e) (w 0x31da009c02f0016 0x4c3b0402f8502 0xce000823e8027 0x1db2009c0230025)))) (q (q (q (w 0xde3b0876b0062 0x218a01fc30d0025 0x4a020c001084a 0x9401b4045897e) (w 0x2c2ca803f0026 0xb54083400b808a 0x10942a34037817e 0xa42fb862f0312)) (q (w 0x1143b980010026 0xdc3b5400b8016 0x16141d3800b07d6 0xfc00980250056) (w 0x1600080050ec2 0x142c01881230941 0xa0409182728017 0xa617c87668027))) (q (q (w 0x3602d805f0019 0x80a015c0050ec9 0x4100403f8002 0x11e000862e808b) (w 0x9ba024c00103b5 0x4357404d8002 0x14600088a6809f 0x56a02ac00102f1)) (q (w 0x441640578002 0x16e000867680b3 0x218202fc0010c71 0x405240638002) (w 0x1a600084fc80cb 0xc42037c00107ed 0x450b40718002 0x1d6000810a80e7))))) (q (q (q (q (w 0x1dc2000c0010079 0xb7201ec76d00b2 0xe040ef855b03a6 0x285414088a9035a) (w 0x19fc34a85950246 0x206c39887f90e76 0xc3b985890e5e 0x1423b84bf0ede)) (q (w 0x1db406a802b007a 0xf4255876a807b 0xfcc2ea403d8eda 0x173c03f40598b36) (w 0xf601e876080ef 0x166c0b88c99033d 0x1a3c38e8b2b0a82 0x4c285859f0062))) (q (q (w 0x8f203cc1bf0502 0x1daa03dca3501d2 0x7e01e83e3003e 0x1c3c29f8bed0759) (w 0x215c30783750556 0x154c2cd82d1024e 0x5c43fe897304e6 0x20dc39d86950502)) (q (w 0x1fec39b87230e62 0x1624397881b0a16 0xf400f84770ec6 0x7e404876b0056) (w 0x1dbc015c0750a95 0x1daa00fc771003e 0x1dbc01e801f005e 0x1daa00fc809061a)))) (q (q (q (w 0xf42c4872f0026 0x20e43b14013803e 0x7c01e847700f2 0x25d2009c0130ed6) (w 0xc0c4e783ad00b2 0x144402b816906ea 0x3a42eb402f8a26 0x1cbc40d828106ce)) (q (w 0x14c017876480b3 0x5b40a4814f0242 0x1ec02c851300ae 0x20dc40d872318b2) (w 0x1cdc34a867f0c9a 0x163439d87310e5e 0xf40df8281000a 0x1dbc0098099003e))) (q (q (w 0x19c2009c013004a 0x20bc00e8c5709c6 0x1a543fc872318b2 0x1cc439b8513086a) (w 0x2b4c301898f0e76 0x173c29a85850b12 0x4c00f82810b62 0xc43b5401d807a)) (q (w 0x7c01e80130b2a 0x4c012876e8027 0x143964013803a 0x4c03b401d8026) (w 0x1d7a00fc01d000a 0x7a017c0050016 0xc62ca803100ce 0xf401a802f0052)))))) (q (q (q (q (q (w 0x7a00ec013003a 0x1e4010402f861a 0x7c01284770ee2 0xf4009801d005e) (w 0xc40174013800a 0x1eea009c013007a 0xc3b94015802a 0x1dbc0098005003b)) (q (w 0x1dba00fc30d000b 0x4c3b9401d803a 0x17dc05680428027 0x4e002801307ca) (w 0x13143b580370ec5 0x14012801f0ece 0x1601187610026 0x143b483db0ed5))) (q (q (w 0x7e01187a28027 0x1dba010c055022d 0x3c3d24027804e 0xbe0028768801f) (w 0x9d408c88fb0fc5 0x124059804f044a 0x206c445857700e6 0x1dc4000876c8063)) (q (w 0xb416040018ece 0x19fc074813b0426 0x1fe465187ef0e76 0x1f9414085950e62) (w 0xbc2c4872f1036 0x1dba000c0330002 0x43b3876d01e6 0x103c02f87648003)))) (q (q (q (w 0x5aa016c4e713b2 0x54c00040338782 0x2f400040358ede 0x14010803e806f) (w 0xf605880348043 0xa2201fc4cb0069 0x77c45487e5035a 0x1fe43ab85951502)) (q (w 0x1dc434a867f0fde 0xe438687070e16 0x11bc47481230502 0xfc3b1876b0ec2) (w 0x9400083c1005e 0x124201cc03d006a 0xc403286c90136 0x209c23780a10166))) (q (q (w 0x1614012802f0ed6 0x417c80730aee 0x4e43b2860100c6 0xe401a857700e6) (w 0x401b801e8003 0x7e41e876a8003 0x1d841f18589000e 0x1e00087670ede)) (q (w 0x2c000403196f6 0x212c15485ca8017 0x206c0068435062a 0x1cc439784650fde) (w 0xbac229858906f6 0x1d9c3b4876f07c6 0x1c3b0800b0ed6 0x134215803100b6))))) (q (q (q (q (w 0xcea003c0050ee2 0x3a4585855903a6 0x2c1c42585110876 0x206c15785cb064a) (w 0x1cbc3b2867f0fde 0x134215873b0e62 0x1d843b1858900be 0x43b387690ede)) (q (w 0x1400382870ee2 0x2e2c4876e800f 0x144412b825f1829 0x784016898f0a26) (w 0x1dbc26e89d90476 0x1d8414087670ed2 0x8c0028001000e 0xbf43f789d6800f))) (q (q (w 0x26bc60680610ea6 0x1d8c3b8859509ba 0xa0400980cf0056 0x43b487610ed6) (w 0x140038767004a 0x31446983ec801b 0x464110822504ea 0x1dac2858c351356)) (q (w 0x1cc2c887710ed2 0x15d41f2800d0092 0x400380250ece 0x361e38007800a) (w 0x1624397881b0065 0x360118007001a 0x1eba015c0750edd 0x1d43d2807d00de)))) (q (q (q (w 0x3400383c10a6a 0xb603880050002 0x120c36280190c11 0x1fbc1bb869913ae) (w 0x1d6c3a98a670cfe 0x16541408b0700c2 0x11bc285809309ba 0x26bc16f8c351062)) (q (w 0x1d8400cc0070002 0xb60168771005e 0x19a018c00d0edd 0x1a016c031005a) (w 0x3600687a5017a 0x94c333895713f9 0x1a4154804501e2 0x11c02083bf0ade))) (q (q (w 0xce1f48001084a 0x4012801300a1 0x122401987708003 0xbc01680310002) (w 0x1c17c87648003 0x1c41187b48027 0x643b54007800a 0x1d840128013000e)) (q (w 0x6011800d0002 0x1e3b3801b0ee5 0x9c03880010056 0x4003400d8ee2) (w 0x4006801c800f 0x4e003876e801b 0xaa43a88a230ed9 0x8b41df83230ee6)))))))) (q (q (q (q (w 0x11bc1f384250f0a 0x5c00a8047001a 0x1d8c0008013005e 0x1fd439d867f0fba) (w 0x1d8400985890e5e 0x1dca006c0230ede 0x3400f40138002 0x24bc5cf876c801b)) (q (w 0x10fc21c8a8117ee 0x22ac58d8559086a 0xe9c05f827f0dda 0x10943b480b70ee2) (w 0x1fbc3fc80050006 0xe39d87310cfe 0x4c00387630016 0x8c3b78761001a))) (q (q (w 0x1d446e87648017 0xa2006c0130016 0x5e00580751702 0x208200cc0cf0015) (w 0x2e043fa876705aa 0x643b185c90df2 0x1db4006801709ba 0x2c43b0876b0ed2)) (q (w 0x2c03a80250026 0x82005c023000a 0x1041d98b7b0ade 0x132c00583e7008e) (w 0xaf453980c8801b 0x4641668323140e 0x11bc4d5849b088e 0x1dac284840108c6)))) (q (q (q (w 0x116425a823112ce 0x222c006804900ba 0x1dbc01385890e5e 0xe242fc84cb0ece) (w 0x1da43b680c707ce 0x1d9400280130ec6 0x1b9c004806a801b 0xf841cd81af07fa)) (q (w 0x2600280070ece 0x243b080030b19 0x26cc386400385f6 0x1dac00bc12311d2) (w 0x1da43b0876f004a 0x4c3b280090006 0x14005800d05f6 0x9408e40038046))) (q (q (w 0x1d82004c00b000a 0x2dc003400d8022 0x4400687708023 0xc01180010016) (w 0x4c025876e801b 0x363b2800d0ec6 0x3e002807d001d 0x1dc400788650025)) (q (w 0x1c02f87c0801f 0x3a003c001002a 0x1d84000800b0076 0x3400180070ede) (w 0x1e0118001002a 0xbec00185350011 0xe9c001c007001a 0xf)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,84),(2,229),(3,213),(5,40),(9,254),(11,3800484190580187258921),(14,16644735102),(17,183),(18,2040039),(20,14362312789),(23,100),(40,16711622710),(50,1107986675685048468),(54,1030043492830213217059965935689),(80,3800484190580992712726),(121,16712081623),(142,1080990369708572713),(410,15237573608719084118071),(484,17114800329),(583,31133566511758590756855849),(600,15385039468870591127572),(787,8458074323888448941119745254866988),(798,208915598770235),(809,217707194990636),(1174,32644797613767974040444964),(1206,34156213174254881468710950),(1272,13208332683067693391913),(1463,140204444295352),(1502,1396163716931960851),(1591,1787968085936906244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x600380010039 0x2ef40a68c6f13e1 0x194c33c86490e0e 0x24b407a80fb0c4e) (w 0x48c4b6850f0a1a 0xc00584dd08de 0x18f419a8742800f 0x6fc1c8846f000e)) (q (w 0x1e001800b09ba 0x472004c0f30001 0x4c01280090792 0x26002800b0002) (w 0x1d9a003c0070ed9 0x132c000400d8012 0x4600b800a801f 0xbc008800f0ec5))) (q (q (w 0x1c0144011801a 0x440178009001a 0x4012876b0006 0x26c258806c800f) (w 0x15dc059840b00ca 0x1443b080a1091e 0x3c00086010ec6 0xc006802f000e)) (q (w 0x1445b740038016 0x47400380010026 0x2c00080250006 0x8c3d04003800a) (w 0x401280070006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h58 h59 h64 h76 h79 h116 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u72 := (R (R (R Z3895 u8 8) u12 12) u76 76)
  have u78 := (R (R (R Z3918 u12 12) u14 14) u76 76)
  have u112 := (R (R (R Z3931 u12 12) u48 48) u76 76)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1337 u122 122),(R u101 Z2310 101),(R u112 Z3307 112)⟩,⟨(R (R u72 Z404 72) u80 80),(R u32 Z1560 32),(R (R Z2562 u52 52) u58 58),Z3589⟩,⟨Z903,Z1825,Z2799,Z3782⟩,⟨(R u85 Z1111 85),(R u112 Z2048 112),(R u121 Z3040 121),Z4030⟩⟩,⟨⟨(R u65 Z67 65),Z1389,(R u112 Z2366 112),Z3351⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 (R u16 Z1609 16) 32),(R (R Z2619 u52 52) u59 59),Z3641⟩,⟨Z944,(R u101 Z1895 101),(R Z2832 u53 53),Z3828⟩,⟨(R u85 Z1159 85),(R u121 Z2102 121),(R Z3129 u53 53),Z4058⟩⟩,⟨⟨(R u65 Z125 65),Z1470,(R u15 Z2401 15),Z3501⟩,⟨Z532,Z1753,(R u116 Z2685 116),Z3680⟩,⟨Z989,(R u101 Z1938 101),(R (R Z2881 u52 52) u64 64),Z3872⟩,⟨(R Z1205 u8 8),Z2170,(R (R Z3184 u58 58) u64 64),Z4130⟩⟩,⟨⟨(R Z191 u76 76),Z1518,(R u112 Z2478 112),Z3543⟩,⟨(R u16 (R u15 Z725 15) 16),(R Z1787 u33 33),Z2766,Z3733⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),(R u121 Z2937 121),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u121 Z1274 121),Z2252,Z3252,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1341,Z2325,Z3319⟩,⟨(R u1 Z411 1),(R u15 Z1565 15),(R u116 Z2579 116),Z3602⟩,⟨Z920,(R (R Z1842 u44 44) u52 52),Z2806,Z3787⟩,⟨(R u21 Z1130 21),(R u112 Z2054 112),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4034⟩⟩,⟨⟨(R u65 Z71 65),Z1393,(R u112 (R u78 Z2370 78) 112),Z3412⟩,⟨Z495,Z1712,Z2646,Z3651⟩,⟨Z956,(R u37 Z1907 37),Z2849,Z3833⟩,⟨(R u85 Z1169 85),Z2124,(R u121 Z3143 121),Z4106⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),(R u112 Z2413 112),Z3509⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1760 u97 97),(R u116 Z2689 116),Z3707⟩,⟨(R (R Z1011 u28 28) u52 52),Z1958,Z2888,Z3876⟩,⟨(R Z1230 u96 96),(R (R Z2194 u44 44) u59 59),(R Z3207 u122 122),Z4147⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1536 78),(R u112 (R Z2485 u80 80) 112),Z3560⟩,⟨(R u16 (R u15 Z731 15) 16),Z1797,Z2771,Z3747⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z2941 121),(R (R Z3932 u12 12) u76 76)⟩,⟨Z1294,(R u112 Z2261 112),Z3260,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1363 u28 28) u59 59),(R (R Z2351 u14 14) u48 48),Z3325⟩,⟨(R u65 Z434 65),Z1571,(R Z2592 u122 122),Z3615⟩,⟨Z927,(R u116 Z1858 116),Z2814,Z3816⟩,⟨(R u21 Z1141 21),(R u57 Z2067 57),(R Z3101 u122 122),Z4046⟩⟩,⟨⟨(R u1 Z92 1),Z1435,(R u78 Z2374 78),Z3420⟩,⟨Z505,Z1727,(R u116 Z2677 116),Z3656⟩,⟨Z967,(R u37 Z1912 37),(R Z2855 u117 117),Z3859⟩,⟨Z1182,(R (R Z2141 u44 44) u58 58),Z3158,Z4112⟩⟩,⟨⟨Z151,Z1496,Z2425,Z3519⟩,⟨(R (R Z670 u69 69) u79 79),Z1771,(R u116 Z2693 116),Z3713⟩,⟨(R u116 Z1030 116),(R u37 Z1969 37),(R u57 Z2923 57),Z3881⟩,⟨(R u57 Z1245 57),Z2217,(R (R Z3232 u59 59) u64 64),Z4153⟩⟩,⟨⟨(R u72 Z333 72),(R u78 Z1546 78),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3568⟩,⟨Z883,Z1810,Z2790,Z3765⟩,⟨(R u21 Z1085 21),Z2011,(R (R u121 Z2945 121) u122 122),(R (R Z3938 u12 12) u76 76)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2276,Z3291,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1373,(R u112 (R u78 Z2359 78) 112),Z3333⟩,⟨Z455,Z1597,Z2613,Z3632⟩,⟨Z936,(R u37 Z1879 37),Z2825,Z3824⟩,⟨Z1154,(R u57 Z2080 57),(R u57 Z3112 57),Z4053⟩⟩,⟨⟨(R u65 Z115 65),Z1447,(R u15 Z2395 15),Z3493⟩,⟨Z528,(R Z1735 u33 33),(R u116 Z2681 116),Z3665⟩,⟨Z980,(R u101 Z1933 101),Z2863,Z3863⟩,⟨(R u32 Z1193 32),(R Z2166 u122 122),(R (R Z3179 u58 58) u64 64),Z4120⟩⟩,⟨⟨(R u72 Z173 72),Z1507,(R u112 Z2467 112),Z3525⟩,⟨(R (R u78 Z720 78) u80 80),Z1775,(R u116 Z2699 116),Z3719⟩,⟨(R u21 Z1050 21),(R u37 Z1974 37),(R u57 Z2927 57),Z3885⟩,⟨(R Z1256 u17 17),Z2221,(R Z3237 u59 59),Z4165⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u32 (R u15 Z1556 15) 32),Z2547,Z3574⟩,⟨Z898,(R Z1815 u97 97),Z2795,Z3775⟩,⟨(R u85 Z1107 85),(R (R Z2035 u8 8) u48 48),(R u121 Z3036 121),Z4022⟩,⟨Z1326,(R u37 Z2287 37),(R u112 Z3298 112),Z1326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1338 u122 122),(R u101 Z2311 101),(R Z3312 u96 96)⟩,⟨(R (R u72 Z405 72) u80 80),(R u32 (R u15 Z1561 15) 32),(R (R Z2563 u52 52) u58 58),Z3591⟩,⟨(R Z904 u17 17),Z1831,(R Z2802 u117 117),Z3783⟩,⟨(R u85 Z1112 85),Z2049,(R u121 Z3041 121),Z4031⟩⟩,⟨⟨(R u65 Z68 65),Z1390,(R u112 Z2367 112),Z3352⟩,⟨(R (R Z481 u12 12) u14 14),(R u32 (R u16 Z1614 16) 32),(R u116 Z2626 116),Z3642⟩,⟨Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2837,Z3829⟩,⟨(R u85 Z1166 85),(R u121 Z2106 121),(R u121 Z3132 121),Z4061⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),(R u15 Z2402 15),Z3505⟩,⟨Z554,Z1755,(R u116 Z2686 116),Z3689⟩,⟨Z990,(R u101 Z1939 101),(R (R Z2884 u52 52) u64 64),Z3873⟩,⟨(R u72 Z1218 72),Z2188,Z3192,Z4144⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z1525 u14 14),(R u112 Z2482 112),Z3546⟩,⟨(R u16 (R u15 Z727 15) 16),(R Z1788 u33 33),Z2767,Z3742⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R u121 Z2938 121),(R (R Z3928 u12 12) u76 76)⟩,⟨(R u121 Z1277 121),(R u112 Z2254 112),Z3257,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1352,Z2329,Z3321⟩,⟨(R u1 Z414 1),Z1566,(R u116 Z2580 116),Z3603⟩,⟨Z922,(R (R Z1843 u44 44) u52 52),Z2811,Z3789⟩,⟨(R u21 Z1131 21),(R u112 (R u72 Z2055 72) 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4038⟩⟩,⟨⟨Z88,Z1422,(R u112 (R u78 Z2371 78) 112),Z3415⟩,⟨(R u78 Z502 78),Z1723,(R u116 Z2674 116),Z3652⟩,⟨(R Z957 u17 17),(R u37 Z1908 37),Z2850,Z3835⟩,⟨(R u85 Z1170 85),Z2135,(R u121 Z3144 121),Z4107⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),(R u112 Z2414 112),Z3512⟩,⟨(R u78 Z650 78),(R Z1761 u97 97),(R u116 Z2690 116),Z3708⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1959 37),(R u116 Z2897 116),Z3878⟩,⟨Z1235,(R (R Z2195 u44 44) u59 59),(R Z3209 u122 122),Z4150⟩⟩,⟨⟨(R u78 Z293 78),(R u78 Z1543 78),(R u112 (R Z2486 u80 80) 112),Z3563⟩,⟨(R u16 (R u15 Z733 15) 16),Z1799,(R Z2776 u53 53),Z3749⟩,⟨(R u21 Z1080 21),(R u101 Z1999 101),(R u121 Z2942 121),(R (R Z3933 u12 12) u76 76)⟩,⟨Z1296,Z2263,Z3261,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1364 u28 28) u59 59),(R (R Z2353 u14 14) u48 48),Z3327⟩,⟨(R u65 Z443 65),(R u15 Z1572 15),Z2594,Z3616⟩,⟨Z929,(R u116 Z1864 116),Z2815,Z3817⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),Z3105,Z4047⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1441 u76 76) u96 96),(R u78 Z2375 78),Z3488⟩,⟨Z512,Z1728,(R u116 Z2678 116),Z3658⟩,⟨Z970,(R u37 Z1913 37),(R Z2856 u117 117),Z3860⟩,⟨(R u32 Z1187 32),(R Z2142 u58 58),Z3166,Z4113⟩⟩,⟨⟨Z157,Z1500,(R Z2434 u79 79),Z3521⟩,⟨(R u78 Z702 78),Z1772,(R u116 Z2696 116),Z3715⟩,⟨Z1036,(R u37 Z1970 37),(R u57 Z2924 57),Z3882⟩,⟨(R u57 Z1248 57),Z2218,(R (R Z3233 u59 59) u64 64),Z4162⟩⟩,⟨⟨(R u72 Z336 72),(R Z1548 u96 96),(R u121 Z2516 121),Z3569⟩,⟨Z894,Z1811,Z2792,Z3769⟩,⟨Z1102,Z2017,(R u121 Z3026 121),(R (R Z3939 u12 12) u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),Z3292,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1375,Z2361,Z3337⟩,⟨Z459,(R (R Z1600 u79 79) u96 96),(R (R Z2615 u52 52) u59 59),Z3635⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2827 u53 53),Z3825⟩,⟨(R u85 Z1156 85),(R u121 Z2093 121),(R u57 Z3117 57),Z4054⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),(R u15 Z2398 15),Z3495⟩,⟨(R u15 Z529 15),(R Z1737 u33 33),(R u116 Z2682 116),Z3666⟩,⟨Z982,(R u101 Z1934 101),Z2869,Z3864⟩,⟨Z1195,(R Z2167 u122 122),(R (R Z3180 u58 58) u64 64),Z4121⟩⟩,⟨⟨(R u72 Z174 72),(R u32 Z1511 32),(R u112 Z2472 112),Z3528⟩,⟨(R (R u78 Z721 78) u80 80),Z1782,Z2753,Z3721⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1983,(R u57 Z2928 57),Z3886⟩,⟨(R u121 Z1265 121),Z2222,Z3241,Z4166⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u32 Z1557 32),Z2548,Z3577⟩,⟨Z899,Z1818,Z2796,Z3776⟩,⟨(R u85 Z1108 85),(R u112 Z2042 112),(R u121 Z3037 121),Z4023⟩,⟨Z1328,(R u37 Z2290 37),Z3301,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1339 u122 122),(R u101 Z2317 101),Z3317⟩,⟨Z406,(R u32 Z1562 32),(R (R Z2565 u52 52) u58 58),Z3593⟩,⟨(R Z906 u17 17),(R (R Z1839 u44 44) u52 52),(R Z2803 u117 117),Z3784⟩,⟨Z1128,(R u112 Z2051 112),Z3052,Z4032⟩⟩,⟨⟨(R u65 Z69 65),Z1391,(R u112 (R u78 Z2368 78) 112),Z3353⟩,⟨(R u78 Z491 78),(R u32 (R u16 Z1620 16) 32),(R u116 Z2627 116),Z3644⟩,⟨Z946,Z1905,Z2840,Z3830⟩,⟨(R u85 Z1167 85),(R u121 Z2109 121),(R u121 Z3137 121),Z4062⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1481 85),(R u112 Z2409 112),Z3506⟩,⟨Z558,Z1757,(R u116 Z2687 116),Z3690⟩,⟨Z992,(R u101 Z1941 101),(R (R Z2885 u52 52) u64 64),Z3874⟩,⟨(R u72 Z1220 72),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122),Z4145⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u78 Z1532 78),(R u112 (R Z2483 u80 80) 112),Z3547⟩,⟨(R u16 (R u15 Z728 15) 16),(R Z1791 u33 33),Z2768,Z3745⟩,⟨Z1076,(R u101 Z1996 101),(R u121 Z2939 121),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1288,(R u112 Z2255 112),Z3258,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1353,Z2335,Z3322⟩,⟨(R u1 Z415 1),(R u15 Z1569 15),(R u116 Z2583 116),Z3613⟩,⟨Z923,(R (R Z1844 u44 44) u52 52),Z2812,Z3792⟩,⟨(R u21 Z1133 21),(R u112 (R u72 Z2057 72) 112),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4042⟩⟩,⟨⟨(R u1 Z90 1),Z1424,Z2372,Z3417⟩,⟨(R u78 Z503 78),Z1724,(R u116 Z2675 116),Z3653⟩,⟨(R Z959 u17 17),(R u37 Z1910 37),Z2851,Z3854⟩,⟨(R u85 Z1171 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),Z4110⟩⟩,⟨⟨Z139,(R u85 Z1490 85),(R u112 Z2416 112),Z3515⟩,⟨(R u78 Z651 78),Z1765,(R u116 Z2691 116),Z3710⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1960 37),(R u116 Z2898 116),Z3879⟩,⟨(R u57 Z1239 57),(R Z2196 u59 59),(R Z3210 u122 122),Z4151⟩⟩,⟨⟨(R u15 Z320 15),Z1544,(R u112 (R Z2487 u80 80) 112),Z3564⟩,⟨(R u16 (R u15 Z734 15) 16),Z1800,(R Z2777 u53 53),Z3756⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R u121 Z2943 121),(R (R Z3936 u12 12) u76 76)⟩,⟨Z1305,(R u112 Z2266 112),Z3262,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1365 u28 28) u59 59),(R u112 Z2356 112),Z3328⟩,⟨(R u65 Z447 65),(R u15 Z1573 15),Z2606,Z3619⟩,⟨(R Z930 u81 81),Z1866,Z2823,Z3820⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),(R u57 Z3106 57),Z4048⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1445 u76 76) u96 96),Z2382,Z3489⟩,⟨(R u15 Z524 15),Z1729,(R u116 Z2679 116),Z3661⟩,⟨Z971,(R u37 Z1914 37),Z2859,Z3861⟩,⟨Z1189,(R (R Z2143 u44 44) u58 58),Z3168,Z4116⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R u32 Z1501 32),(R u112 Z2462 112),Z3522⟩,⟨(R (R u78 Z718 78) u80 80),Z1773,(R u116 Z2697 116),Z3716⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u57 Z2925 57),Z3883⟩,⟨(R u57 Z1251 57),Z2219,(R (R Z3234 u59 59) u64 64),Z4163⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1553,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3570⟩,⟨Z896,(R Z1813 u97 97),Z2793,Z3773⟩,⟨(R u85 Z1103 85),Z2023,(R u121 Z3028 121),Z4017⟩,⟨(R (R Z1314 u28 28) u58 58),(R u37 Z2284 37),(R u112 Z3293 112),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1384,(R u78 Z2362 78),Z3339⟩,⟨Z469,(R (R Z1603 u79 79) u96 96),(R (R Z2616 u52 52) u59 59),Z3637⟩,⟨Z942,(R u101 Z1889 101),(R Z2829 u53 53),Z3826⟩,⟨(R u85 Z1157 85),(R u121 Z2096 121),(R u57 Z3118 57),Z4055⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1452 21),Z2399,Z3496⟩,⟨(R u15 Z530 15),Z1749,(R u116 Z2683 116),Z3668⟩,⟨(R Z983 u81 81),(R u101 Z1936 101),Z2875,Z3866⟩,⟨(R u32 Z1197 32),(R Z2168 u122 122),(R (R Z3181 u58 58) u64 64),Z4123⟩⟩,⟨⟨(R u72 Z179 72),(R u32 Z1513 32),(R u112 Z2473 112),Z3539⟩,⟨(R u78 Z722 78),Z1784,Z2764,Z3722⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u121 Z1268 121),(R u112 Z2250 112),Z3246,Z4167⟩⟩,⟨⟨(R u72 Z402 72),(R u32 Z1558 32),Z2551,Z3578⟩,⟨Z900,Z1819,Z2797,Z3778⟩,⟨(R u85 Z1109 85),(R u112 Z2045 112),(R u121 Z3038 121),Z4024⟩,⟨Z1331,Z2299,(R u112 Z3302 112),Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1340 u122 122),(R u101 Z2322 101),Z3318⟩,⟨(R u1 Z408 1),(R u32 (R u15 Z1563 15) 32),(R (R Z2567 u52 52) u58 58),Z3596⟩,⟨(R Z908 u17 17),(R Z1841 u52 52),(R Z2804 u117 117),Z3786⟩,⟨Z1129,(R u112 (R u72 Z2052 72) 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4033⟩⟩,⟨⟨(R u65 Z70 65),Z1392,(R u112 Z2369 112),Z3359⟩,⟨(R u78 Z492 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u116 Z2630 116),Z3645⟩,⟨Z954,(R u37 Z1906 37),Z2841,Z3832⟩,⟨(R u85 Z1168 85),Z2117,(R u121 Z3138 121),Z4063⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1482 85),(R u112 Z2411 112),Z3508⟩,⟨(R (R Z559 u76 76) u79 79),Z1758,(R u116 Z2688 116),Z3696⟩,⟨Z1001,Z1957,(R u116 Z2886 116),Z3875⟩,⟨(R u72 Z1224 72),(R (R Z2193 u44 44) u59 59),(R Z3206 u122 122),Z4146⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1533,(R u112 (R Z2484 u80 80) 112),Z3557⟩,⟨(R u16 (R u15 Z730 15) 16),Z1796,Z2770,Z3746⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z2940 121),(R (R Z3930 u12 12) u76 76)⟩,⟨Z1293,(R u112 Z2260 112),Z3259,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1358,Z2346,Z3323⟩,⟨(R u1 Z420 1),(R u15 Z1570 15),Z2586,Z3614⟩,⟨Z924,(R u116 Z1852 116),Z2813,Z3810⟩,⟨(R u21 Z1140 21),Z2064,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4043⟩⟩,⟨⟨(R u1 Z91 1),Z1429,(R u78 Z2373 78),Z3418⟩,⟨(R u78 Z504 78),Z1726,(R u116 Z2676 116),Z3654⟩,⟨(R Z962 u17 17),(R u37 Z1911 37),Z2852,Z3858⟩,⟨Z1180,(R (R Z2140 u44 44) u58 58),(R Z3155 u117 117),Z4111⟩⟩,⟨⟨Z141,(R u85 Z1493 85),Z2420,Z3517⟩,⟨(R u78 Z654 78),Z1770,(R u116 Z2692 116),Z3712⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1961 37),Z2909,Z3880⟩,⟨(R u57 Z1242 57),Z2205,Z3211,Z4152⟩⟩,⟨⟨(R u72 Z332 72),(R u78 Z1545 78),(R u57 Z2490 57),Z3566⟩,⟨(R u15 Z736 15),Z1808,(R Z2778 u53 53),Z3763⟩,⟨(R u21 Z1083 21),Z2009,(R u121 Z2944 121),(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2273 u76 76),Z3263,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u59 59),(R u112 Z2358 112),Z3331⟩,⟨(R u65 Z450 65),Z1592,Z2610,Z3620⟩,⟨(R Z932 u81 81),(R u37 Z1873 37),Z2824,Z3823⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R u57 Z3111 57),Z4049⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1446 u76 76) u96 96),Z2394,Z3491⟩,⟨(R u15 Z525 15),Z1732,(R u116 Z2680 116),Z3663⟩,⟨Z979,(R u101 Z1932 101),Z2862,Z3862⟩,⟨(R u32 Z1191 32),(R Z2164 u122 122),Z3178,Z4117⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u32 Z1504 32),(R u112 Z2466 112),Z3524⟩,⟨(R (R u78 Z719 78) u80 80),Z1774,(R u116 Z2698 116),Z3718⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),(R u57 Z2926 57),Z3884⟩,⟨(R u57 Z1254 57),Z2220,(R (R Z3236 u59 59) u64 64),Z4164⟩⟩,⟨⟨(R u72 Z395 72),(R u32 Z1554 32),Z2541,Z3572⟩,⟨Z897,(R Z1814 u97 97),Z2794,Z3774⟩,⟨(R u85 Z1104 85),(R (R Z2033 u8 8) u48 48),(R u121 Z3029 121),Z4018⟩,⟨Z1325,(R u37 Z2285 37),(R u112 Z3296 112),Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1388,(R u78 Z2365 78),Z3341⟩,⟨Z479,(R u32 Z1608 32),(R (R Z2618 u52 52) u59 59),Z3639⟩,⟨Z943,(R u101 Z1891 101),(R Z2830 u53 53),Z3827⟩,⟨(R u85 Z1158 85),(R u121 Z2100 121),(R u57 Z3124 57),Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1458 21),(R u15 Z2400 15),Z3500⟩,⟨(R u15 Z531 15),Z1752,(R u116 Z2684 116),Z3670⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),(R (R Z2880 u52 52) u64 64),Z3868⟩,⟨(R u32 Z1200 32),(R Z2169 u122 122),(R Z3183 u58 58),Z4126⟩⟩,⟨⟨(R u72 Z180 72),(R u32 Z1515 32),(R u112 Z2475 112),Z3540⟩,⟨(R (R u78 Z723 78) u80 80),Z1785,Z2765,Z3724⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u121 Z2935 121),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u121 Z1271 121),Z2251,Z3251,(R u121 Z1271 121)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u32 (R u15 Z1559 15) 32),Z2560,Z3579⟩,⟨Z901,Z1822,Z2798,Z3780⟩,⟨(R u85 Z1110 85),(R u112 (R u72 Z2046 72) 112),(R u121 Z3039 121),Z4026⟩,⟨(R Z1336 u122 122),(R u101 Z2304 101),(R u112 Z3304 112),(R Z1336 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
