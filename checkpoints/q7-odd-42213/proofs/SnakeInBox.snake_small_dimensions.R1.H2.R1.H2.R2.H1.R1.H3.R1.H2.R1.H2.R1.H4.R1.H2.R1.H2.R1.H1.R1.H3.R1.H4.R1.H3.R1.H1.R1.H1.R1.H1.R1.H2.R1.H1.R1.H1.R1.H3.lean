import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2751260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (lf 6789194545579406164104) (lf 6241755205) (lf 68727060930605)) (node (node (lf 110512261243017) (lf 13087506460) (lf 110512261243017) (lf 110512261243017)) (lf 7583703081) (lf 8855378520966094717072) (lf 1859763)) (node (node (lf 117108525670533) (lf 116559507521576) (lf 117108525670533) (lf 117108525670533)) (lf 8389107771) (lf 139103322218653) (lf 3547567)) (node (node (lf 10805829787) (lf 136353669906516) (lf 10805829787) (lf 10805829787)) (lf 125907840311429) (lf 61029808136231) (lf 3342661))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 1433763) (lf 5436465223) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 10603749406) (lf 927837191354310790) (lf 927837191354310790)) (lf 1466515) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 1761427) (lf 123157382692916) (lf 1761427) (lf 1761427)) (lf 139100905971885) (lf 69825364353055) (lf 3522841)) (node (node (lf 1351843) (lf 131956428636256) (lf 1351843) (lf 1351843)) (lf 127008023060679) (lf 66527500755017) (lf 3178833))) (node (node (node (lf 2617319431) (lf 9664552976) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 1712209) (lf 132507191861423)) (node (node (lf 1269907) (lf 12080021539) (lf 1269907) (lf 1269907)) (lf 846777897163571364) (lf 16846135515) (lf 139105067180221)) (node (node (lf 17044376608787) (lf 15033983072) (lf 17044376608787) (lf 17044376608787)) (lf 4228358193) (lf 193520556818512) (lf 3522857)) (node (node (lf 99517145063557) (lf 15436071014) (lf 99517145063557) (lf 99517145063557)) (lf 12101532530700077006856) (lf 128108608659657) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 11879702671) (lf 132505178595529) (lf 132507192107217)) (node (node (lf 46732801187861) (lf 15436374118) (lf 46732801187861) (lf 46732801187861)) (lf 16711622809) (lf 68725718556701) (lf 141304157634800)) (node (node (lf 51131384569869) (lf 123158724870216) (lf 51131384569869) (lf 51131384569869)) (lf 55531042054213) (lf 1876069) (lf 3309885)) (node (lf 15503532199) (lf 647245) (lf 132506789159081) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 7315496973) (lf 110016824881924623630434348)) (node (node (lf 7379454317793767399556) (lf 123155772080156) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 132503030849705) (lf 14295916691) (lf 991335)) (node (node (lf 7822122132367603810436) (lf 126455112319016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8389107765) (lf 139103053652125) (lf 3244303)) (node (node (lf 88521357598865) (lf 125358687682646) (lf 88521357598865) (lf 88521357598865)) (lf 8412670170696942895236) (lf 131407143297191) (lf 3342663))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 6375989319) (lf 69826572574823)) (node (node (lf 6493974569610265067656) (lf 117658348077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 169328817643556) (lf 990909030104334484) (lf 1135045110511911098)) (node (node (lf 1761415) (lf 15772057652) (lf 1761415) (lf 1761415)) (lf 1135011022429847708) (lf 123710025162911) (lf 3359007)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 127008023044231) (lf 62129454227497) (lf 3293521))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 53331750412305) (lf 1080995317913600174)) (node (node (lf 15944596496403) (lf 1597603) (lf 15944596496403) (lf 15944596496403)) (lf 846777897163456660) (lf 1810525) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 175926021685296) (lf 123710025113761) (lf 3260715)) (node (node (lf 125906229436549) (lf 16644923512) (lf 125906229436549) (lf 125906229436549)) (lf 128107132035271) (lf 132506789404841) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 10201423896) (lf 110510650499207) (lf 110510650499207)) (lf 12819226767) (lf 132505178595473) (lf 141303419347153)) (node (node (lf 99516071190675) (lf 16107044899) (lf 99516071190675) (lf 99516071190675)) (lf 136901614182553) (lf 105181121531399715324264476) (lf 3162371)) (node (node (lf 103914654638235) (lf 15772221512) (lf 103914654638235) (lf 103914654638235)) (lf 55531042021381) (lf 1603340847951945764) (lf 3350935)) (node (lf 1384489) (lf 12175328519692063703106) (lf 9150666052578913616040) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 483375) (lf 14027432077) (lf 132507057823917)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 1744981) (lf 843863)) (node (node (lf 10671562887) (lf 136350717116456) (lf 10671562887) (lf 10671562887)) (lf 33538661785629) (lf 69825498701915) (lf 3522833)) (node (node (lf 123705863938201) (lf 131955757547606) (lf 123705863938201) (lf 123705863938201)) (lf 56630151028807) (lf 1071984270166769830) (lf 3490121))) (node (node (node (lf 10000375941) (lf 92368640737296) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 14027448519) (lf 69826572574767)) (node (node (lf 7674638256168252850312) (lf 10604077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136010772) (lf 122609976631495) (lf 208915598770236)) (node (node (lf 18790686740) (lf 12080627764) (lf 18790686740) (lf 18790686740)) (lf 4228243487) (lf 1008928926708908190) (lf 3211559)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 1646665) (lf 66528037642313) (lf 3473749))) (node (node (node (lf 1630343) (lf 10200834072) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 62128917192777) (lf 62129856913489)) (node (node (lf 46732801122323) (lf 14228414548) (lf 46732801122323) (lf 46732801122323)) (lf 1515687) (lf 68725718605909) (lf 1139548160517701820)) (node (node (lf 837756402579759250) (lf 16643981379) (lf 837756402579759250) (lf 837756402579759250)) (lf 581699) (lf 1153045214564942032) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 1925246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128106595131529) (lf 136905372803301) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 117110136283283) (lf 16912449571) (lf 117110136283283) (lf 117110136283283)) (lf 12819341499) (lf 139103053766869) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 13422805064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111747322053) (lf 130307766132901) (lf 3473729)) (node (lf 10920940892388331929636) (lf 1695939) (lf 1958123) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 15906611405) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 1482931) (lf 186922681532436) (lf 17181909224)) (node (node (lf 14429659271) (lf 13087703092) (lf 14429659271) (lf 14429659271)) (lf 103916399665309) (lf 53332690001951) (lf 3408153)) (node (node (lf 1008894837821505688) (lf 125359358771296) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 98531217821735768159698950) (lf 57731273498697) (lf 3244363))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 16040714439) (lf 110620845065368920025317422)) (node (node (lf 1220755) (lf 138549069316126) (lf 1220755) (lf 1220755)) (lf 103916265447589) (lf 1794139) (lf 141304224768237)) (node (node (lf 12416458905) (lf 14228676692) (lf 12416458905) (lf 12416458905)) (lf 11732696719070832476190) (lf 53332690051153) (lf 3408169)) (node (node (lf 88255274378863047984037892) (lf 15772467302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 57729796874249) (lf 108807751488355205487820872) (lf 3178845))) (node (node (node (lf 40133852209159) (lf 10201096216) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 101553310987325458780586000) (lf 13577312605488510795824)) (node (node (lf 29138736029701) (lf 15033720928) (lf 29138736029701) (lf 29138736029701)) (lf 12416622745) (lf 68725987057741) (lf 141304224751857)) (node (node (lf 51129237069845) (lf 1032259) (lf 51129237069845) (lf 51129237069845)) (lf 1859779) (lf 1153045214564843680) (lf 3506485)) (node (node (lf 10847144907794593103878) (lf 138555109113976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8560226109437932765320) (lf 136904835899561) (lf 3424613))) (node (node (node (lf 110511187370117) (lf 10940022812) (lf 110511187370117) (lf 110511187370117)) (lf 3288703017) (lf 123709085524113) (lf 2056419)) (node (node (lf 99516071190661) (lf 98967321215016) (lf 99516071190661) (lf 99516071190661)) (lf 9224227824150620029082) (lf 139103322218709) (lf 3350935)) (node (node (lf 1288081172555055118) (lf 126458065109076) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 117111478853765) (lf 1044961022799544484) (lf 3178821)) (node (lf 92919941079177) (lf 1679437) (lf 68727060930661) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (lf 8560118009301034123428) (lf 7315497029) (lf 68726792429645)) (node (node (lf 6198790635083801870468) (lf 109961632350236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 8855446076609906966672) (lf 1728691)) (node (node (lf 117110136348821) (lf 117659019165736) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860085) (lf 139103053717709) (lf 3383707)) (node (node (lf 88521357631641) (lf 138552693194836) (lf 88521357631641) (lf 88521357631641)) (lf 125908377182341) (lf 128108608643271) (lf 3211591))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 6376005711) (lf 9298240007368015970476)) (node (node (lf 10035389090457605734408) (lf 13087522846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1482805) (lf 120960574963908) (lf 16980599003)) (node (node (lf 1302663) (lf 125356405981236) (lf 1302663) (lf 1302663)) (lf 139100905971869) (lf 105785658223678075989245982) (lf 3326235)) (node (node (lf 1368227) (lf 136354475212896) (lf 1368227) (lf 1368227)) (lf 118210990497927) (lf 57731273269289) (lf 3211601))) (node (node (node (lf 4764803079) (lf 15771762704) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 53331750412361) (lf 131407143362735)) (node (node (lf 1466515) (lf 12080930868) (lf 1466515) (lf 1466515)) (lf 846777897163571348) (lf 16846151899) (lf 141304224653533)) (node (node (lf 32437673631771) (lf 15301640259) (lf 32437673631771) (lf 32437673631771)) (lf 175926021685296) (lf 193520556802128) (lf 3162411)) (node (node (lf 125906229469349) (lf 16107044971) (lf 125906229469349) (lf 125906229469349)) (lf 114912455614661) (lf 128108608659625) (lf 3162463))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 114912858284177) (lf 132507192107185)) (node (node (lf 46732801122309) (lf 1925155) (lf 46732801122309) (lf 46732801122309)) (lf 101716973658265) (lf 105181121531399715726983196) (lf 141304157634784)) (node (node (lf 10478164998020038606868) (lf 125357748158536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 46734143692805) (lf 57731139018789) (lf 3326269)) (node (lf 15503581351) (lf 630851) (lf 136904835670185) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 14027432133) (lf 110016824868412175078228012)) (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849681) (lf 14698602707) (lf 991319)) (node (node (lf 10671562899) (lf 11275165736) (lf 10671562899) (lf 10671562899)) (lf 4094009373) (lf 9298167940976811278492) (lf 3293455)) (node (node (lf 123705863954585) (lf 126458199326806) (lf 123705863954585) (lf 123705863954585)) (lf 8412670172895966150788) (lf 1071984270166999238) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 7449731143) (lf 62129856897103)) (node (node (lf 7674566190327676371080) (lf 123155906297886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 169328817643540) (lf 120960574849172) (lf 2072701)) (node (node (lf 963857191877623942) (lf 131953475846196) (lf 963857191877623942) (lf 963857191877623942)) (lf 1564735) (lf 122610245099679) (lf 3522847)) (node (node (lf 29140078370853) (lf 15301697636) (lf 29140078370853) (lf 29140078370853)) (lf 7896134315035445444742) (lf 66527500738633) (lf 3342673))) (node (node (node (lf 13355786375) (lf 9664708624) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 53331750395977) (lf 1076488969238724782)) (node (node (lf 29138736029715) (lf 13422362659) (lf 29138736029715) (lf 29138736029715)) (lf 12416606375) (lf 53332555817045) (lf 1153060609606910172)) (node (node (lf 102815008792731) (lf 1597547) (lf 102815008792731) (lf 102815008792731)) (lf 21475344432) (lf 141302345490593) (lf 3309867)) (node (node (lf 6641602578041397330052) (lf 16912449643) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912455614601) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 15771828248) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 123709085556937) (lf 141303419347121)) (node (node (lf 117108257235091) (lf 16107462768) (lf 117108257235091) (lf 117108257235091)) (lf 4228358203) (lf 123709890978005) (lf 3187075)) (node (node (lf 103914654638229) (lf 131954818023496) (lf 103914654638229) (lf 103914654638229)) (lf 97926090784102505085681668) (lf 1603338648727093284) (lf 3375425)) (node (lf 26940786663433) (lf 1695949) (lf 893035) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 876591) (lf 14832738501) (lf 139104396091597)) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 797232803100295312) (lf 51132995510293) (lf 2039929)) (node (node (lf 1302681) (lf 138549740404776) (lf 1302681) (lf 1302681)) (lf 68723570810925) (lf 53332690034719) (lf 3178773)) (node (node (lf 123705863938193) (lf 136353804124246) (lf 123705863938193) (lf 123705863938193)) (lf 56630687899719) (lf 1071983720075411622) (lf 3539273))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 14966989007) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 15771877406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973740197) (lf 14430134471) (lf 208915598639164)) (node (node (lf 153933305774088) (lf 13422362691) (lf 153933305774088) (lf 153933305774088)) (lf 8523341871) (lf 1008928926440472734) (lf 3227943)) (node (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 44535120453701) (lf 66528037642281) (lf 3490133))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (lf 3288719375) (lf 53331750363153) (lf 62129722499121)) (node (node (lf 15944596496389) (lf 14362001443) (lf 15944596496389) (lf 15944596496389)) (lf 1564839) (lf 53332555767885) (lf 1153060608667254972)) (node (node (lf 981871590655615122) (lf 16644595832) (lf 981871590655615122) (lf 981871590655615122)) (lf 1614019) (lf 1013431976714698912) (lf 3391797)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 128107132035209) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 10201579544) (lf 92918464454789) (lf 92918464454789)) (lf 3288719401) (lf 123709085556881) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 16912769148) (lf 86321931657349) (lf 86321931657349)) (lf 12685107355) (lf 121510733455517) (lf 3260675)) (node (node (lf 8117414155484147122316) (lf 117661971955796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907840344261) (lf 128108474179749) (lf 3506497)) (node (lf 10920940888539839889416) (lf 1794255) (lf 1925347) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 1417379) (lf 15906480269) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 10940039198) (lf 96216999387271) (lf 96216999387271)) (lf 12550840499) (lf 1531274456545656852) (lf 140754200363192)) (node (node (lf 1761433) (lf 109963242962996) (lf 1761433) (lf 1761433)) (lf 139100906021045) (lf 69825498701903) (lf 3424537)) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (lf 118211393167559) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 10403094675) (lf 10604232734) (lf 10403094675) (lf 10403094675)) (lf 103916265447573) (lf 6376104027) (lf 141304224768221)) (node (node (lf 101715631349909) (lf 14362001475) (lf 101715631349909) (lf 101715631349909)) (lf 12819325087) (lf 1585320401457348688) (lf 3424553)) (node (node (lf 88255274414894044026257412) (lf 131956831289446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12101532530700077023300) (lf 108807751488355205487591464) (lf 3244381))) (node (node (node (lf 40134925950983) (lf 13087473688) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 101553901283135817486237712) (lf 13577312605488242360368)) (node (node (lf 46730922074117) (lf 15301640227) (lf 46730922074117) (lf 46730922074117)) (lf 16711622837) (lf 53332555702301) (lf 141304224751841)) (node (node (lf 33537050976269) (lf 1597566) (lf 33537050976269) (lf 33537050976269)) (lf 1613893) (lf 1153045214430625952) (lf 3522869)) (node (node (lf 11745435815) (lf 16644030584) (lf 11745435815) (lf 11745435815)) (lf 1044945627757707400) (lf 128108474212521) (lf 3457381))) (node (node (node (lf 110512261111941) (lf 92369446043676) (lf 110512261111941) (lf 110512261111941)) (lf 3288702993) (lf 132505178546321) (lf 2056403)) (node (node (lf 117108257235077) (lf 11274838056) (lf 117108257235077) (lf 117108257235077)) (lf 1548349) (lf 123709890928797) (lf 3416479)) (node (node (lf 1288081174635470874) (lf 14227955796) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 125907571875973) (lf 1062975421309026468) (lf 3195205)) (node (lf 101716168319113) (lf 5436448837) (lf 62129722662989) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 5167947789) (lf 68726792429613)) (node (node (lf 7379454317793297612932) (lf 116558702215196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7583703057) (lf 14430150867) (lf 137454121795762)) (node (node (lf 117110136283269) (lf 123156577386536) (lf 117110136283269) (lf 117110136283269)) (lf 4094074925) (lf 121510330736797) (lf 3178765)) (node (node (lf 88521357631633) (lf 14228111444) (lf 88521357631633) (lf 88521357631633)) (lf 7822338331541218279556) (lf 131407277777095) (lf 3227975))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 7449747535) (lf 9298226494919463764140)) (node (node (lf 88520417992841) (lf 109961766567966) (lf 88520417992841) (lf 88520417992841)) (lf 33538661720085) (lf 120960574963860) (lf 16980598971)) (node (node (lf 14429708423) (lf 126455917625396) (lf 14429708423) (lf 14429708423)) (lf 139100905906333) (lf 123710025195735) (lf 3490077)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 127007083520135) (lf 66528037642341) (lf 3244369))) (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 62127843434569) (lf 1080995317913796814)) (node (node (lf 1728659) (lf 1597475) (lf 1728659) (lf 1728659)) (lf 828761849185206420) (lf 16846119067) (lf 141304224653501)) (node (node (lf 50029859676187) (lf 15302418532) (lf 50029859676187) (lf 50029859676187)) (lf 175926021685296) (lf 141302345490653) (lf 3195179)) (node (node (lf 125905424130181) (lf 16108052592) (lf 125905424130181) (lf 125905424130181)) (lf 128106595147973) (lf 136905372803303) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 132506252353743) (lf 141303419363537)) (node (node (lf 83418980732527781374738436) (lf 1335403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614280873) (lf 105181121531399715726917660) (lf 141304157569248)) (node (node (lf 10478164998020038557708) (lf 126457259802696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 55530236715013) (lf 59930162274341) (lf 3211583)) (node (lf 15503515783) (lf 745549) (lf 8855486620552901755048) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 385069) (lf 14832771277) (lf 139104396091621)) (node (node (lf 9887797121271134789636) (lf 126454307012636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030833321) (lf 14430134419) (lf 1040487)) (node (node (lf 1253523) (lf 15771959336) (lf 1253523) (lf 1253523)) (lf 8389107757) (lf 1826911) (lf 3457297)) (node (node (lf 123705863954577) (lf 14362173526) (lf 123705863954577) (lf 123705863954577)) (lf 1630279) (lf 1071984270166999206) (lf 3424585))) (node (node (node (lf 11074084997) (lf 83572547584016) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 7449862223) (lf 62129856897071)) (node (node (lf 7674638247921714299016) (lf 125354929586206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 169328347742228) (lf 1761367) (lf 68726792364093)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 4228341791) (lf 122609976598687) (lf 3227941)) (node (node (lf 55528357437477) (lf 15772450916) (lf 55528357437477) (lf 55528357437477)) (lf 8486430125394151096454) (lf 66527500738601) (lf 3391829))) (node (node (node (lf 1171591) (lf 85772107743256) (lf 1171591) (lf 1171591)) (lf 1433647) (lf 62127843418185) (lf 1974385)) (node (node (lf 46730922074131) (lf 13423108168) (lf 46730922074131) (lf 46730922074131)) (lf 1515699) (lf 68725987057755) (lf 1153060609606910140)) (node (node (lf 120407194837147) (lf 16107044931) (lf 120407194837147) (lf 120407194837147)) (lf 21475328048) (lf 141302345474257) (lf 3326251)) (node (node (lf 8412490009117514285188) (lf 16913358972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128106595147913) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 131951596797976) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 132505178579145) (lf 9445818464107210014928)) (node (node (lf 99516339626131) (lf 16643981347) (lf 99516339626131) (lf 99516339626131)) (lf 4094124059) (lf 139103322218715) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 136352864600136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 97926681079912863791333380) (lf 13134568226422339960868) (lf 3408193)) (node (lf 26940786647049) (lf 1679555) (lf 909419) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 876603) (lf 15906480325) (lf 139104396091565)) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 1080961229026328744) (lf 186923151433796) (lf 25233924200)) (node (node (lf 14429708441) (lf 11275321384) (lf 14429708441) (lf 14429708441)) (lf 68723570810909) (lf 53332690001999) (lf 3277077)) (node (node (lf 123705863905425) (lf 138552827412566) (lf 123705863905425) (lf 123705863905425)) (lf 47833655336967) (lf 1908841) (lf 3162443))) (node (node (node (lf 13221601413) (lf 109960827043856) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 16040730831) (lf 69826438291503)) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (lf 103915996995749) (lf 14967038151) (lf 1711436585126035516)) (node (node (lf 18790686728) (lf 13423370312) (lf 18790686728) (lf 18790686728)) (lf 8523341855) (lf 1004422578034032798) (lf 3309863)) (node (node (lf 55528894341157) (lf 15301853284) (lf 55528894341157) (lf 55528894341157)) (lf 44535120437257) (lf 62129453998121) (lf 3539285))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 62127843385361) (lf 13577312605488510992464)) (node (node (lf 29139004497941) (lf 14362632278) (lf 29139004497941) (lf 29139004497941)) (lf 104465954128038) (lf 68725987057749) (lf 69826438225983)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 1630403) (lf 1153045214564941984) (lf 3424565)) (node (node (lf 56628003282983) (lf 138554572243056) (lf 56628003282983) (lf 56628003282983)) (lf 1044949476249747652) (lf 132506789388457) (lf 3539297))) (node (node (node (lf 110510650499205) (lf 86871887822876) (lf 110510650499205) (lf 110510650499205)) (lf 3288719377) (lf 132505178579089) (lf 9445818464106941382832)) (node (node (lf 99516339658901) (lf 1032227) (lf 99516339658901) (lf 99516339658901)) (lf 16845873339) (lf 139103053766813) (lf 3293443)) (node (node (lf 8117414157133615890572) (lf 123159530176596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 112713432342661) (lf 1062977070778040516) (lf 3522881)) (node (lf 10920940892388331929608) (lf 1794243) (lf 2056427) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 8707854109071898083468) (lf 130307497500845)) (node (node (lf 96217938927759) (lf 92369580261406) (lf 96217938927759) (lf 96217938927759)) (lf 12148170899) (lf 1531274456545656852) (lf 17181909176)) (node (node (lf 1302675) (lf 116560312827956) (lf 1302675) (lf 1302675)) (lf 139100906021021) (lf 53332689936415) (lf 3473689)) (node (node (lf 303139) (lf 15033262176) (lf 303139) (lf 303139)) (lf 127007486189767) (lf 62129454243913) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 125353990062096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 16040714383) (lf 132507192058063)) (node (node (lf 12013707411) (lf 11274616867) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 6241869851) (lf 141304224768189)) (node (node (lf 828750302635262088) (lf 14362894422) (lf 828750302635262088) (lf 828750302635262088)) (lf 12819226783) (lf 193520556818524) (lf 3457321)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 12101532526851584983048) (lf 132506789404901) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 101553901350691461298487312) (lf 13577312604388730732592)) (node (node (lf 46732801155093) (lf 15302156388) (lf 46732801155093) (lf 46732801155093)) (lf 12416524441) (lf 68725987057693) (lf 141304224686305)) (node (node (lf 51129237020685) (lf 116561655005256) (lf 51129237020685) (lf 51129237020685)) (lf 46734412161093) (lf 15504023779) (lf 3178813)) (node (node (lf 127005338443943) (lf 16912466044) (lf 127005338443943) (lf 127005338443943)) (lf 1044949476249747592) (lf 136905372803273) (lf 3506533))) (node (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 7583703085) (lf 132506252353681) (lf 2056371)) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (lf 4094124085) (lf 139103322218701) (lf 3449251)) (node (node (lf 10551960982613777399822) (lf 15772319828) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 125908377247941) (lf 1062977070777794724) (lf 3227973)) (node (lf 128105521160357) (lf 6241787981) (lf 62129722662957) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 7379454317793767399558) (lf 117658213859356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 91882494582086001678942224) (lf 14698586323) (lf 1040505)) (node (node (lf 6641530511650192507012) (lf 125355600674856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094074909) (lf 139103053717661) (lf 3293453)) (node (node (lf 123705863954589) (lf 123159664394326) (lf 123705863954589) (lf 123705863954589)) (lf 8412634141899923931268) (lf 128108608413863) (lf 3293511))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 5436465167) (lf 1957999)) (node (node (lf 97317584773257) (lf 116558836432926) (lf 97317584773257) (lf 97317584773257)) (lf 1387141674136010772) (lf 117112082825364) (lf 16846119099)) (node (node (lf 1761439) (lf 12080472116) (lf 1761439) (lf 1761439)) (lf 851282596235411612) (lf 123710025162959) (lf 3522845)) (node (node (lf 1859747) (lf 15033417824) (lf 1859747) (lf 1859747)) (lf 127008023109831) (lf 62129454227529) (lf 3260753))) (node (node (node (lf 1122439) (lf 136349106503696) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 62128917192783) (lf 1080995317913796782)) (node (node (lf 1220629) (lf 1335363) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 141304224522429)) (node (node (lf 10404369013426366930962) (lf 15435874371) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 21475344444) (lf 141302345490641) (lf 3244331)) (node (node (lf 125906229502117) (lf 16643981419) (lf 125906229502117) (lf 125906229502117)) (lf 110514274869385) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 123709085573265) (lf 132507057856721)) (node (node (lf 83418980840616371454885892) (lf 1925283) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614280857) (lf 105181121517887267174711324) (lf 141303889133792)) (node (node (lf 88521223397525) (lf 13422649416) (lf 88521223397525) (lf 88521223397525)) (lf 55531042086981) (lf 1603340847951945796) (lf 3277119)) (node (lf 8486285992611741450374) (lf 745551) (lf 9150666052579047833768) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 483373) (lf 15906513101) (lf 132507057823949)) (node (node (lf 86321394720901) (lf 10469859356) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 8043744303020015894674) (lf 1040471)) (node (node (lf 14429659283) (lf 131952670539816) (lf 14429659283) (lf 14429659283)) (lf 8389107741) (lf 53332690034775) (lf 3490065)) (node (node (lf 88521223381137) (lf 15772336214) (lf 88521223381137) (lf 88521223381137)) (lf 47834058006599) (lf 1044962122311188646) (lf 3457353))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 7449731087) (lf 69826572574799)) (node (node (lf 7674638256168252850316) (lf 126454441230366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136010772) (lf 188022797295686) (lf 208915598770268)) (node (node (lf 153933305774088) (lf 138550545711156) (lf 153933305774088) (lf 153933305774088)) (lf 8523341883) (lf 1008928926708973726) (lf 3326245)) (node (node (lf 29139809902597) (lf 131956697071716) (lf 29139809902597) (lf 29139809902597)) (lf 8486466157489704943750) (lf 57731139051561) (lf 3424597))) (node (node (node (lf 1368199) (lf 86871619387416) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 29139004465171) (lf 14227767331) (lf 29139004465171) (lf 29139004465171)) (lf 1564857) (lf 53332555816989) (lf 1153060609606779068)) (node (node (lf 102814874558611) (lf 16107724912) (lf 102814874558611) (lf 102814874558611)) (lf 565315) (lf 141302345474209) (lf 3178801)) (node (node (lf 8412526037914533249156) (lf 1032299) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 128107132035269) (lf 128108608430249) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 136349643374616) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 114912724066449) (lf 9445818464107210014896)) (node (node (lf 117108525670547) (lf 16644333688) (lf 117108525670547) (lf 117108525670547)) (lf 4228341787) (lf 123709890977949) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926681115943859833552900) (lf 130307766132933) (lf 3440961)) (node (lf 10920688686960707141640) (lf 1794253) (lf 1941739) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 13758931085) (lf 132507057627309)) (node (node (lf 9961593105863934074886) (lf 10470015004) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1080961229026328720) (lf 186923151433748) (lf 141303956185273)) (node (node (lf 1253511) (lf 12080144436) (lf 1253511) (lf 1253511)) (lf 95509714816837451367415836) (lf 69825498701911) (lf 3375385)) (node (node (lf 725166411895472272) (lf 14362329174) (lf 725166411895472272) (lf 725166411895472272)) (lf 98531217785703672605851654) (lf 62129454243941) (lf 3195211))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 14966972615) (lf 69826438094895)) (node (node (lf 1812111379) (lf 136350046027806) (lf 1812111379) (lf 1812111379)) (lf 99517816152213) (lf 122060220809414) (lf 1711436585126035516)) (node (node (lf 153933305774088) (lf 14227767363) (lf 153933305774088) (lf 153933305774088)) (lf 69823216607263) (lf 1843297) (lf 3326247)) (node (node (lf 55528894275589) (lf 15435915366) (lf 55528894275589) (lf 55528894275589)) (lf 57729259970569) (lf 66527500509225) (lf 3359063))) (node (node (node (lf 22541666164743) (lf 98966247473176) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 62128917192721) (lf 13577312605488510992432)) (node (node (lf 46731190542357) (lf 15033172003) (lf 46731190542357) (lf 46731190542357)) (lf 12416622761) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 9445746397716005126304) (lf 3473717)) (node (node (lf 56627600613383) (lf 16107159664) (lf 56627600613383) (lf 56627600613383)) (lf 936859236700815496) (lf 136904835899593) (lf 3391845))) (node (node (node (lf 92919001325701) (lf 10469269532) (lf 92919001325701) (lf 92919001325701)) (lf 7583703087) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 117108525703317) (lf 1335422) (lf 117108525703317) (lf 117108525703317)) (lf 16845889723) (lf 123709890928845) (lf 3326211)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 1062977070778040484) (lf 3547567)) (node (lf 10920940892388331913224) (lf 1053962173398220994) (lf 1941613) (lf 3342703)))) (node (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (lf 1925293) (lf 1695823) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 98966650126366) (lf 113810124972175) (lf 113810124972175)) (lf 1532083) (lf 117112149942421) (lf 16712007864)) (node (node (lf 14429708435) (lf 117659824472116) (lf 14429708435) (lf 14429708435)) (lf 103915996946589) (lf 69825498701855) (lf 3490073)) (node (node (lf 319523) (lf 15772418144) (lf 319523) (lf 319523)) (lf 113812943986823) (lf 62129454243881) (lf 3342667))) (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 8781650092566125265038) (lf 132507192058031)) (node (node (lf 14161191059) (lf 11275624488) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 14967087323) (lf 139105067180253)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 105015844126878) (lf 1585320401457348688) (lf 3506473)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077023240) (lf 136904835916005) (lf 3293533))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 123709085573321) (lf 141303419363565)) (node (node (lf 29139004465157) (lf 15435874339) (lf 29139004465157) (lf 29139004465157)) (lf 16711622825) (lf 68725718556749) (lf 141303956250849)) (node (node (lf 51131384569877) (lf 117661166649416) (lf 51131384569877) (lf 51131384569877)) (lf 55530505183301) (lf 8634112179769926238370) (lf 3277117)) (node (lf 11342766215) (lf 1044949476249731208) (lf 136905372803241) (lf 3539301))) (node (node (node (lf 110512261177481) (lf 10469531676) (lf 110512261177481) (lf 110512261177481)) (lf 3288670225) (lf 8855446076609906966728) (lf 1859795)) (node (node (lf 99516339626117) (lf 109962437656616) (lf 99516339626117) (lf 99516339626117)) (lf 4094124061) (lf 123709890863261) (lf 3514795)) (node (node (lf 1288081174635470862) (lf 131955623329876) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 117111747289221) (lf 1892455) (lf 3293509)) (node (lf 128104447385737) (lf 7315529805) (lf 68727060930637) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x277e38d880b0f99 0x206c35749e18a7a 0x15b43ec89e38dfa 0x27962fc83610b4e) (w 0x12ba3ebc8190fad 0x4d438b87030f6e 0xaaa4f3c5190e07 0x20943db49e981ba)) (q (w 0x27b640c881693d7 0x14f435789ef8f96 0x183401c838693e3 0x1a8c36584a3094a) (w 0x2ec0a849f3890e 0xbcc0aa416782ce 0x12924fac16d02ea 0x27e636589f78cf6))) (q (q (w 0xb0a4fdc8251045 0x4ba4fec2c703f6 0xde425349ff81ae 0x19ec501c1051403) (w 0x281e4f687f8940b 0x282618380d50555 0x24ac497860d1245 0x283607e84a49417)) (q (w 0x1e5a507c8190ed9 0x20943e44a11902a 0x28562a088231427 0x1a8250bc80b0ea9) (w 0x20643d64a198bc6 0x15d250ec7cb1437 0x176c2ba4a1f8c1a 0x1ede50987b69443)))) (q (q (q (w 0x163a509c1e10b1d 0x1f4c3e84a238742 0x1504512c7730fa3 0x1d4a514c349144f) (w 0xa9c1a18a2b941e 0x20a43e8853e854f 0x28be3a982ac945b 0x202c3d74a318df6)) (q (w 0x28d61b884a29467 0xbe251bc8250ed5 0x285c1584a398d4a 0x17743504a3b8ede) (w 0x6f60de822a947b 0x1a7a51fc3710955 0x18343694a418bc6 0x1c9637f87249487))) (q (q (w 0x291649880fd1309 0xfa43a587c70f39 0xa741614a47842e 0x1d32525c0f11493) (w 0x12923a6c2170df2 0xc8c3674a4d890a 0x294634789da949f 0x1292529c6a50455)) (q (w 0xa641614a558a0e 0x1504512834a94af 0x296e11c822a94b3 0x6252ec8190ea5) (w 0x1b4a4a9c8ef12a6 0x29862848a5f8c26 0x1ecc531c7d30eb1 0x1264533c2ad14cb))))) (q (q (q (q (w 0x1f6c3ff87b094d3 0x29b650e854294d7 0x1262537c3230585 0x208a538c6fb0f5a) (w 0x28ac1a64823946e 0x29ce536849c946f 0x81a53ac7d30f65 0x1b4a53bc1a10346)) (q (w 0x202c4044a798bee 0x1a8c2634a7b8ede 0x29fe27e855094fb 0x19b23a5c74b042d) (w 0x40c1614a81882a 0x226c45180189507 0x29be14c8a6e9147 0x256c08b810d0031))) (q (q (w 0x2a1e168869e950b 0xaac50bca171035 0xc54545c6b31513 0x206a546c0d509ba) (w 0x285c3594a8f9016 0xac2549c2b11523 0x2a560d88281146e 0x1aca543c587150d)) (q (w 0x141451f4a9789ba 0x2a6651582aa947f 0xd32548ca910551 0xb6c42b4a9b84e2) (w 0x1aec3424a9d85c2 0x283e50788168d77 0x206439c4a9f868e 0x285c1544aa18ea6)))) (q (q (q (w 0x2a96079813c9547 0x2a9e39d880b0edd 0x15e2554ca990699 0x1a9c3424aab86ee) (w 0xc5426e8a90955b 0x2abe16d869e9523 0x2a22558c68f10e5 0x2ace25286b3018e)) (q (w 0x129401c80b90031 0x2ad624284c10946 0xd3255bc4c90945 0xcd41a54ab9860e) (w 0x2af6405878c9577 0x15041df8abf8f9a 0x2b0e032882c9583 0x1d1c562c8050ddd))) (q (q (w 0x90c3114ac7800a 0x82a564c5750af2 0x2b2e311823d0486 0x1cea566c3210455) (w 0x2b3e3fd873b9016 0x2b32568c4c90951 0x2b4e1618acd8636 0x1e6256ac68f10c1)) (q (w 0x2b161f48005158a 0x2b5e37d88170d65 0x27bc3594ad9861e 0xb1256ec54315b7) (w 0xe0c56441bd837a 0x2b8618482a895bf 0x2b8e37d88170d61 0xb12572c8050f31)))))) (q (q (q (q (q (w 0x13d42634ae78532 0x18642ba4ae9829a 0x2bb636a854095d7 0xc941154aef8696) (w 0x6c42b54af1863a 0x1bde37c86f695e7 0xfa438288130f29 0x1bec3d684948df3)) (q (w 0x2bde14f868495eb 0x292257cc48b0d4e 0x3b45374a4981da 0x2bf60d881f095f7) (w 0x3fc5374aff8b52 0x2c0e35186849603 0x2c1626b80e1092d 0x1252583c9ef0a85))) (q (q (w 0x1acc40d86fd0f5e 0x6c42d7856a9613 0x2c3618489e89617 0x125c3d986ff0eb2) (w 0xaaa587c0dd09aa 0x1bfc3ac8b118612 0x1bfe06e84970f66 0xd1a54fca9f0d65)) (q (w 0x2c4e1558a2b9456 0x14f258ac4510a85 0x8f43364adb95b6 0x189633686250cea) (w 0xd3458bca0f0d61 0x1f4c3c84b198612 0x1c8258dc73f0f23 0x2c7609b87218e02)))) (q (q (q (w 0x21f258fc3610929 0x28cc40d4b2181ae 0x1abc592c49d1647 0x15e42fb835b164f) (w 0x29d424b4b298aee 0x2cb63598b2b903e 0x1bbe37886ef0009 0x4da378c3091515)) (q (w 0x16bc1de49e193c2 0x2cc62fb86ae965f 0x1aca599c68f123d 0x17e44b54b3585f6) (w 0x18409a4b3792c6 0x2ab62458aac9673 0x248a597c067165d 0x1aba59dc91b06c2))) (q (q (w 0x19c4414b3d8806 0x31c24e4b3f90f6 0x2d0e14c82c09683 0x1d025a2c2991251) (w 0x16d41df47418e02 0x2d260338b4788a2 0x1d6a5a5c0dd0559 0x2b1c10b47018e02)) (q (w 0x2d3616d8ae6958f 0x125a517c0dd145d 0x1f2c5a7c6fb0f5a 0xeea5a9c54316a3) (w 0x1d1c10b4b5588a2 0x2d4e2288b528e8f 0x1aba3d7c9e30f5d 0x2cae26a89e39656))))) (q (q (q (q (w 0x26ba5abc0670779 0x1e641f44b598b5e 0xc7c18c822a8f33 0x2d7650786b696b7) (w 0x17d433e82f50379 0x1ff63ff87fc837b 0x150c32e8b5f8f9e 0x150c55f83ba96c3)) (q (w 0xd842d383ba96c7 0x277436c89d696cb 0x293c33e82c696cf 0x15409b4b698646) (w 0x2db61b0849896d7 0x20663a988190e31 0x2bfa5b7c7d70f15 0x28c438c4aff8502))) (q (q (w 0x220a5b9c13716e3 0x1f5c39c4b7581ae 0x2de601b82c296ef 0x1a625bdc23f0585) (w 0x1ffc3c74b7d8db2 0x2c825bfc71d0f1f 0x2dfc09b4b2181ba 0x2d945bf81309703)) (q (w 0x2e1655f85409707 0x2d0a5c3c08f02e9 0x18c4184b8985b6 0x2e045a34b8b80ce) (w 0x277c2a14b8180ce 0x15da5c7c137171b 0x28c439c4b918c36 0xd6c24c4a318362)))) (q (q (q (w 0x2e5650d87189727 0x1ba40024b978932 0x6c45b946e98dd6 0x1c625b9c0dd0dd7) (w 0x2e6e09b8b99969e 0x1a125cec68f13b9 0x2e744ca4b9f818a 0x1cf63ff873c9743)) (q (w 0x1c640984ba38e3a 0x125c3d686fb174b 0x2e9e56b876c8f5b 0x35c3d64ba9869a) (w 0x2eb60ce8b4a9757 0x1dbc5d7c80b0e35 0xd2c5d9c1311763 0x1bf438d8130976b))) (q (q (w 0x150438dc7cd0dfb 0x2ee63478930976f 0x1a3c4eb4bbb923e 0x28ba5dfc991177b) (w 0x225a517c1b10df6 0x2e145a34bc1960a 0x1a3c45d4b8588a2 0x2f1634789149787)) (q (w 0x25ca5e3c68f1309 0x13242524bc98d1e 0xaaa5e6c0c71797 0x2b4a3a9c6fb0ea6) (w 0x240a569c1a30532 0xe0c2bc4bcf978a 0x2f4e372869897a3 0xca25eacbb10269))))))) (q (q (q (q (q (q (w 0x1ac25ebc24705ea 0xa0458c4bd98612 0x2f6e06c81369633 0x2f760d885af03e5) (w 0x1bec5efc7190269 0x1a3c4ca46fb902e 0x298e53182aa902f 0x2f8e0988be18e3e)) (q (w 0x1ede25787b70a81 0x12aa5f2cb7f0269 0x19c44e4be78706 0x19c09a4be9914a) (w 0x2fb6347890297d7 0x24525eec06717b9 0x1a125f7c9030a2e 0x25c2150c4890542))) (q (q (w 0x2c743ea4bf18d1e 0x14f45fac0c717e7 0x2ea61408ba897ef 0xaaa5fcc5171261) (w 0x1a3c4e84bfb8eb2 0x2ffe0968a9c97fb 0x2622600c4510f6d 0x30164da8c038d1e)) (q (w 0x28a2603c2e10d3d 0x29b45824a29866a 0x28ac1544c0989ae 0x302e2fc86ae9457) (w 0x1eca606c2e90d3d 0x28443e247b394c6 0xd323e2c52307d2 0xb9c34f4a1184fe)))) (q (q (q (w 0x303e5ff869e94c7 0x1ac2608c23f0651 0x3741848c139512 0xb6c34d4c158bf2) (w 0x15e420a8576982f 0x306e60388729833 0x129a5d9cbb30699 0xc3c1a64c1d890a)) (q (w 0xd843d78494983f 0xd8459347af8bf2 0x2c9e06b84e10bf2 0x159a610c5f90d61) (w 0x206c611c80b0fb2 0x1d5454786b6984b 0x1ddc3ad82ac8eab 0x2cb2613c8210eb7))) (q (q (w 0x2e8c09b4b2d89c2 0x30a603385b503ea 0x16d4615c06703e9 0x54008812a985b) (w 0x30c62708496985f 0x50e0a18145148d 0x1714619c6df0d35 0x86410e833e986b)) (q (w 0x30e62ae858e986f 0x1c0954c3b8b7e 0x8fc52b4c3d8012 0x30f461781cf039a) (w 0x2a3e54787d894af 0xca2617c56d0d62 0x3fc5a18c3d85e2 0x149c25b4c3f806e))))) (q (q (q (q (w 0xa645bc8b889883 0x122c29284b696f3 0x19c03088349887 0x1dee40a877a988b) (w 0x175c34f4c478f46 0x2cb606b8b2c9893 0x87414d81cd0581 0x3b407f89529897)) (q (w 0x313e21c8648989b 0x291a628cb6f0779 0x1632629c6330c6a 0x172c34f4c558aba) (w 0x316640587fa98af 0x3e409e802d0589 0xabe18a82ae98b7 0x2c8c35a4c5d81c2))) (q (q (w 0x1f6640587d898bf 0x202e4b485dd1389 0x1262535ca6b0acd 0x14a42ac4c619676) (w 0x1194293855898c7 0x319e27f855a98cb 0x31a629284ef0aa9 0x164a635c0791549)) (q (w 0x31b60e98627071a 0x30be1b085f9185d 0x1f6a62ec75718b9 0x16fc34f4c6f8ffe) (w 0xb0c1788c1098e3 0x31643c64c11858a 0x11541e0865d0f1b 0x1f6c5854c7380ca)))) (q (q (q (w 0x6c41b08c5d0ffe 0x31760f182d48fb7 0x15aa0a5c14b05f1 0xb416442f986b6) (w 0x20c1ee4c758056 0x31e630686cc98ef 0x25e263dc6cd1399 0x296a63ec97f0c52)) (q (w 0x12c2c74a5b84be 0x320607e84a698ff 0x320e3578a070cb9 0xb02642c02f0af1) (w 0x11541e04c878d02 0x322e2428c809913 0x12646c40f0ab5 0x16f42c746f78dee))) (q (q (w 0x1941e04c8f8aba 0x16cc2d689ae9923 0x325604c80b09927 0xca264bc4e10d65) (w 0x7241624c998446 0x327613382d49937 0xf721a4c76d0691 0x2dec1624c9f874a)) (q (w 0x202662c880896f7 0x3166140827f1089 0x4f2650c5f9162d 0x1ddc3ba4ca38a9e) (w 0x329619582d48eeb 0x2ca653c4550cb9 0xcc0ba4ca988fa 0x32b611c82949957)))))) (q (q (q (q (q (w 0xb1425383770399 0x32c602782d4995f 0x1292659c4551059 0xdcc2ba4cb589f2) (w 0x3846184cb78c1e 0x32ee2ae858a9973 0x1b2a395c7770e55 0x1a2c5284cbd8ade)) (q (w 0x26fc187888c997f 0x25bc18788829983 0xfa4572877c9987 0x1dd41a54ae586da) (w 0x331e33c857a998b 0x33264b783611365 0x68401982410399 0x1aa62fa86a89997))) (q (q (w 0x1912325c5f10c95 0xd541d746458be2 0x191e2f88646875f 0x157a1d6c3550759) (w 0xd541d5455f86b2 0x123e1ab848e8757 0xe121c5c3530715 0xd4c1c3438586a6)) (q (w 0xe261a98388870f 0x19220f3c1a303cd 0x17bc31046498be2 0x188e2f786228c43) (w 0x72a0e6c1a10399 0x6840e741cb8342 0x7460d081d0839f 0x296a5ebc6c117ad)))) (q (q (q (w 0x17c46274a5b8342 0x333636f8a3c989f 0x1822305c5eb0c15 0x17ac30346098bd6) (w 0x7660cf81d88c0f 0xdb21b7c34f06dd 0xd441cc436d869e 0xe5e1a883968733)) (q (w 0x18ea1b5c34f06d5 0x17b431c463b8bda 0x6e60ce81b88c73 0x2a120ddc19d0375) (w 0xb6c5bc4a8591ee 0x333e16f8a4096f3 0x312a565c5ef1595 0x169c6174c4b844e))) (q (q (w 0x27ce1fa89f2985f 0x31ca55ac3f51569 0x17b46294c738506 0x1bd637a800498a7) (w 0x12376c6ed0009 0x1d0c10b40058de6 0x1d0e3a282168de7 0xfa210bc749042d)) (q (w 0x1e5c1f447458f2a 0x1e563cd83e88e93 0xfa23cbc79d07d1 0x209439443e98f3e) (w 0x1c363ff870c8e53 0x1c7a387c7d30e1d 0x1ddc393471f8fa6 0x1c463bb87108e4f))))) (q (q (q (q (w 0x1fb23bbc8130f85 0x204c379479b9026 0x1d1640987448de7 0x1bb23cec8150fcd) (w 0x20543a146ed902a 0x1d2640a87488e87 0x1cca396c8050e59 0x20143be4733900a)) (q (w 0x1e1640287848efb 0x1e9a3cfc8050fc1 0x1fcc00247a78fe6 0x85e3f98216800b) (w 0x1c1a3cac7f30f29 0x1f1c38547078f8e 0x1dfe3e3877e8e17 0x1ea23c3c7c70f0d))) (q (q (w 0x1f1c3df47a98f8e 0x1bd63e386f48f7f 0x1cba3cbc7c70f2d 0x1da4391472f8ed2) (w 0x1cde3b487368e47 0x623b1c7690ec5 0xd5c00c43f187e2 0xd4e1a9801886af)) (q (w 0x623b4c8c50031 0xd5400c47c39296 0xd661ac801886ab 0x621f6c3ed0031) (w 0x23f400c43f587ea 0x1f4e4a280188f8f 0x623f0c9350031 0x255c00c47e79272)))) (q (q (q (w 0x1fce4ad80188fdb 0x623ffc94f0031 0x252400c4805927a 0x205642d80189027) (w 0x62412c9410031 0x220400c485b9232 0x5e00b83f68033 0xfda440c8c907ed)) (q (w 0x4c1fb400d801a 0xfde47388808027 0x1da22afc1a70abd 0x23943e147698336) (w 0xd660d383588f87 0x1f4a3e3c8bf0f8d 0x23343f047d391ba 0x1f9e46887e68fc3))) (q (q (w 0x1fca3f6c8f30fd9 0x23ac3ff47f391ee 0x201646a88048fff 0x2052409c8e11025) (w 0x2364412481590a6 0x216e461885a904b 0x27ca00cc8790031 0x16d4639488187de)) (q (w 0x23260d882ac918b 0xaa2473c1b10ad9 0xc2444a48fd8362 0xddc1ef4919860e) (w 0x73249ac4770ba6 0x24e61628b7b005a 0x254a49eca5d11f9 0x27240068013002e)))))))) (q (q (q (q (q (q (q (w 0x3841838aa89283 0x45c0868952928b 0x17e455186b09293 0x91c367494b8362) (w 0x105433d894f8c42 0x27e425284ab12af 0x29ec1a3495b89f2 0xa142fc8ca693e7)) (q (w 0x8c42018a4694f7 0x100e2b4856b0bd6 0x2a8e49586291249 0x31ce4da836112e1) (w 0xa64653c1c10589 0x26d42d289d699a3 0x25c42d589b48b4b 0xc24187887c99a7))) (q (q (w 0x253e4a786ca99ab 0x308266bc4650aa1 0x336e3fc8cd993da 0x337608b810d0f8d) (w 0x337e08b810d10b5 0x1972670c1e10b19 0x28dc1544acf959e 0x338e264853c946f)) (q (w 0x25b2672c35b0951 0x339e1c683a11692 0x2a2674c2fb0699 0xb02134c25f04d2) (w 0x312c14d8ceb806e 0xa04650834c9897 0x135c06b84969943 0x33be06b849c99db)))) (q (q (q (w 0x29ca678c4510781 0x1272679c4d701ae 0x33de09b8cf5972a 0x33ee26b8cf981ae) (w 0x2d862fd844f16c1 0x294a67ec2430c41 0x33fe36986cf047a 0x34060ea81d7158d)) (q (w 0x2612681c6270cad 0x90c0e64d058d0e 0x19f416082c3006e 0xb0a683c6d30d9e) (w 0x2ca625c29b1896 0x332c0fb8d0980aa 0x2602685c1e90352 0x113c1f44d0d9a0a))) (q (q (w 0x19f43684d0f888e 0x24404982c70c42 0x4da688c1751996 0x144c29e40d381a6) (w 0xc5c19c84cf1a27 0x1d0c687875d0eca 0x1d96175874d0de6 0x34562fe81ad0ad1)) (q (w 0xd32576caed0cb5 0x17b432b4d178502 0x6740f84d198bd6 0x122c5744d1b833e) (w 0x200a574c6a30a56 0x200c5764d1d8e42 0x1c8409a4aed8faa 0x1e5c3f4860a9a3f))))) (q (q (q (q (w 0x1a5439e880c8c17 0x1a52690c8ed1a36 0x20264e38d191012 0x348e2d985a91361) (w 0x132c692c5110a79 0x19742648a789a4f 0x132c6894d298a86 0x34ae06681309a27)) (q (w 0x13245a8cb510a79 0x15c69586ee9a5b 0x344c3cc8d1f00ba 0x34be22784470e42) (w 0x31c698c1a9058d 0x15ac69ac2991a67 0x34de1a789430932 0x22ec69cc127132d))) (q (q (w 0x34dc69786871a77 0x1f443fe86e71a52 0x203c4068a1b0fae 0x34844048811100e) (w 0x348c32685370d2a 0x1a9436748099a1a 0x34fe09388b69a7b 0x350e4c98d41866a)) (q (w 0x164c16381e51899 0x26f42b48ce70352 0x19e432b868d0c4e 0x338c36986cf0bee) (w 0xe844de4c4d8532 0x147c69f4ce38d1a 0x33b44498c4d1a8b 0x1f5c55e87fd0fa2)))) (q (q (q (w 0x1dbc3b887731436 0x276c6a1834b0eda 0x264c32685370dce 0xc5c10b875e989b) (w 0x2d862698b609a8f 0x2ebc09b8d3303ed 0x31344d84d338e76 0x20266918d0d1012)) (q (w 0x212c28381031a21 0x1438a4c4d912e 0x1c562678d24800b 0x343614e812506a5) (w 0xb1c68582390399 0x7a425383791a1a 0x342e4088741090a 0x159c2b481b306d5))) (q (q (w 0x7a43438c4c9a1b 0x34460648130989b 0x347c02e80570dee 0x20443a08d1b0e42) (w 0x203c3e887151a1e 0x1a5440687fd1a32 0x1f4440687fd1a52 0x22ea38ac695101e)) (q (w 0x1d941988d25824e 0x1c541a5834d0616 0x1aac32682a3189a 0x20443a08d1b0eea) (w 0x1ff469484571a32 0x1a5440787d1101a 0x1d9601d83868e2b 0x141c626c1030949)))))) (q (q (q (q (q (w 0x6626a4c4851a53 0x1b9c38a8d49024e 0x348c3268537025a 0x31c09847159012) (w 0x6a414c82c71a97 0xd3c4a18d4d8ad6 0x1f5c40887210e2a 0x1c566918695100e)) (q (w 0x1c546a7c687132d 0x35461cf83d68e2b 0xf026a9c5031469 0x35041a54d558f1a) (w 0x12926acc7751aaf 0xd642648d5b820a 0x12dc28681290a7a 0x27242af8ce70242))) (q (q (w 0x4a44a94ce7890a 0x1a145028d5d8242 0x1e4c3ea8a0599ce 0x1214228896d1ab2) (w 0x14ac4a04ce78532 0x1dd455d4d598a5a 0x357e28f85410faa 0x264c4ed8ce71a7e)) (q (w 0x26f238ac7151012 0x159432e48098d1a 0x11441e0856583ee 0x1dd41a64ce780ce) (w 0x358e34a88111ac3 0x359638a82fb1a46 0x260424282991409 0x348c673896d19da)))) (q (q (q (w 0x2af43fe87d11362 0x1dc43b98a1b0e76 0x224c1a6876d0ede 0xbec1918d651326) (w 0xd841e047158e2a 0x4c3f94a0580ce 0x2ca6b2c9d1001a 0x32526b3c08f00ea)) (q (w 0x113c2a14c9580d2 0x342668481369ad3 0x236a6b5c0570269 0x19526b6c19d0ad2) (w 0x31c5684d6f885a 0xf0409b854306b6 0x1fca568c06708a2 0xa0438a4d718252))) (q (q (w 0x35ce2fc85668e2b 0x35d61a7894312aa 0x272a6bbc4d50a85 0x15026bcc5eb0d62) (w 0x343c1f4865b085a 0x49c45c4d7b9a32 0x346c2a18d2f1afb 0x345418b4d7f8e82)) (q (w 0x35fc2658d7b0ec6 0x34646768b610546 0x26cc1a6834b05d6 0x203c3e88a1b0eea) (w 0x204440387d71aea 0x1d8e34a880d0ffa 0x345626a89ed1815 0x34bc6bfc1271159))))) (q (q (q (q (w 0x34542a187411a36 0x203c3e8876309aa 0x204440387d71aea 0x1a5440687fd1a32) (w 0x1abc2668d7a8ec7 0xc34227825b0e9a 0xd2c32e86570602 0x260c4bb85f9069a)) (q (w 0xa0468d8d190ec6 0x27b440887410eea 0x20343fe880f0fa2 0x1a5440387d71aea) (w 0x26fa3b1cd230e2a 0x36061d08d2f8d12 0x222a6c1c0c70949 0x132426e84a50206))) (q (q (w 0x36066c084b69b0b 0x14f42648d4b0949 0x339c4b78d810a1a 0x20443a087211366) (w 0x1ff440787d10f22 0x352e2428695101a 0x7dc2b6805d06d5 0x361e3bc8d0c9b03)) (q (w 0x113c35784cd0e8a 0x17e4673865d088e 0x1e4440389ed0fae 0x34644088741101e) (w 0x362634a880d0ffa 0x342e45681851a15 0xbec3a68d7b0a26 0x346c3ba834d0602)))) (q (q (q (w 0x20343fe8d190e82 0x1214568896311ba 0x14f440887210f22 0x115c41e844f0882) (w 0x1a5440787d10a86 0x342a289c88b0206 0x9345ad834b0662 0x1dd444581030a26)) (q (w 0x2b444b189ad11ba 0x20443908791090a 0x150c22b883d0882 0x144e34a880f0fa2) (w 0x144c34a8ad9100d 0x1ada289c4911b12 0x27b42898601061a 0x35d43b182811a96))) (q (q (w 0x1c5434a88070fae 0x352c6c48d851a46 0x1d8c24884850502 0x1a5440387d71aea) (w 0x3622289cd230e2a 0x26244ca82811a2a 0x201c3eb8d750a26 0x144e38a8d230d2a)) (q (w 0x1d8e6b38c9512a5 0x276a568cc0b13b1 0x195c29e834b0daa 0x207c3ba87fd0fa2) (w 0x17e45688821103a 0x4944a94ad193b2 0x348c5684ad9823e 0xa0438a85131362))))))) (q (q (q (q (q (q (w 0x31362428c4c95a3 0x135426e89811126 0x27645688c958992 0x144e38a85131326) (w 0x116a38ac34f0929 0x18243f487a91672 0x150c29e83ff0846 0x2044390823115a3)) (q (w 0xec434a880f0fa2 0x345606381369a17 0xa640d481ed058e 0x1d2410a82130806) (w 0x1f5c40887210f46 0x9fc22d4215900e 0x35d614c82c69a97 0x352a6bdc7211ad5))) (q (q (w 0x3346bd86f70f56 0x286c38a8811092e 0xd9c3eb8d6d0762 0x201c6858af506d2) (w 0x144c2a1853d0846 0xda634a880f0fa2 0x1eae3a287e50c11 0x342e2f5823107fe)) (q (w 0x2b461188b1f15a1 0xc8c10a8d2718e5 0x33b4441827f08b6 0x150c29e842306ce) (w 0xd8438a87d71ada 0x203c3e88ad115ea 0x201c40887211436 0xda457a8cc90d2a)))) (q (q (q (w 0x85634a88070a26 0x1eaa1b4c05d03e5 0x942b647ab8bd6 0x33263a287a095a3) (w 0x1dec6864ced88b6 0x12da6a5c45b0f46 0x8c43044d858742 0xdac37b87809b13)) (q (w 0x352a012c34f004a 0x116c3d1879d1b12 0xfec1ff85669a97 0x1a5440387d71a96) (w 0x144c211827f0762 0x1f4429e8543042a 0x2cba10ac695101e 0x2b326a5c351069e))) (q (q (w 0x68c4e889c103c6 0x1c845f589709b17 0x85434386951022 0x4a409087ec842b) (w 0x363e34389dc9b1b 0x7ca6c8c5eb0d5d 0x1ada6c9c19f033a 0x365e3028d95845e)) (q (w 0x116a1b3c36715e9 0x12543a583610f52 0x108c6c886b30602 0x366e18086b29b33) (w 0x9cc47a8d990a85 0x1f444f68d971436 0x1a544038367101e 0x180c357436784fe))))) (q (q (q (q (w 0x1ea45f5845a8c07 0x364440887210e96 0x1f442a186030846 0x201c4f68d9b101e) (w 0x311c22d4d998d2a 0x15ac033836b188f 0x3664001819d1b26 0x365c408874104e6)) (q (w 0x1f442a186030846 0x201c3eb89ed101e 0x1407340038d2a 0xd9c13f8002800b) (w 0xe10a85130d0e 0x14f2073c1a91ae9 0x1a5440787d10006 0x17406d81368007))) (q (q (w 0x7b60f68134842b 0xdaa1b3c7211021 0x19c0f94d7587f6 0x2b460d98ad09b2f) (w 0x1f9437481ed06d1 0xf9c1f2845a86d3 0x83c20387aa8fcb 0x15b2201c4030ad2)) (q (w 0x139a3d5c401080e 0x1ef46ccc0cd0192 0x36763cc87950dde 0x343668684930acd) (w 0x923f5c74d0fd5 0x94c0bf40258926 0x101c2b34d9f84a2 0xd9e1b386949b43)))) (q (q (q (w 0x3243be87bb09cd 0x96249802506d6 0x3432064c3a10b15 0x1e8c3bd879d1b12) (w 0x1214254436b88b6 0xd1c176817c8ef7 0x35ac3778747065a 0x204439081ec85db)) (q (w 0x12ec20141ed8d2a 0x100c1b585408807 0x1f5c3d5880f0fa2 0x4d40338131100e) (w 0xdae34a88110e42 0x1fa41b487bf1b31 0xf9c012856d1b12 0x19c02e81eb06d6))) (q (q (w 0x1d0439081350262 0x1f5c3d588111af6 0xf62012c695100e 0x212c2e383a108f6) (w 0xd6c4eb89711382 0xbec1a341eb8932 0x9fc139802486d3 0x2564001851303da)) (q (w 0xefa012c68711ea 0x17ac2b4436b80ce 0x1df619783468807 0x1e7649b8c4d10fd) (w 0x1e8e242810319c9 0x67446788770ad6 0x21fe22183be8f77 0x21d2672c03b06a5)))))) (q (q (q (q (q (w 0x4da686c8a7189a 0x49c6864d8980ce 0x343626484d509ba 0x3666180832d068d) (w 0x14742a0842702f1 0x2dc6868d99148e 0x4d4098805d000a 0x1dd426684d90546)) (q (w 0x1e743e8872b0e42 0x135426e87bb101e 0x201c3eb84030992 0x9e434a88111af6) (w 0xc01281ed04e6 0x9622983c08007 0xb1a05bc6871369 0xc05b4179818e))) (q (q (w 0x7b606684968007 0x3400b80130fa5 0x1eee1188d948807 0x201c3eb86f31b0d) (w 0x39c0f84d0d8d2a 0x19c0638d0d04ae 0x346c39081350262 0xd2c17582fb0e82)) (q (w 0x20443ba834d061a 0x1e8c2b340e78d2a 0x1ab4073897b111e 0x1f5c26484d909ba) (w 0x20443ba834d100e 0x1cdc3c040e78d2a 0x7da3d1cd8103b2 0xc5a686c1b300ba)))) (q (q (q (w 0x1d2c3ae86f51a22 0x19c3d14d118de6 0x7c40fb87ab0d12 0x35ac68881ad046a) (w 0x346c40387d70e42 0x1dd41a6834b05d6 0x1a5440887411a1a 0x12141ad84a28f47)) (q (w 0x1eae2f5897b0ace 0x1f9625d87e50a81 0xf841fe85230a81 0x1e9c3df87e509ce) (w 0x1d743af87610eee 0x57c0984523862e 0x7d403380610a46 0x834199833104ae))) (q (q (w 0x1f443a087210546 0xd341a582eb101e 0x148e34a88110eea 0x159c18587eb0c11) (w 0x1e8c1a783e30f3a 0xa8c07387ab0a46 0x346c40387d70992 0xd341a582eb0e82)) (q (w 0x39e34a88110eea 0x351c0d682350ad1 0xbac68d88070fae 0x135434a88110e82) (w 0x124c09843e389ae 0xa8c1f185eb0ace 0x204440387d70e42 0x3340f543e38d2a))))) (q (q (q (q (w 0x19c02b80610dd2 0x347c344875d00aa 0xf8c1068333062e 0x1f5c50d82a31a6e) (w 0xbac17d8d1b100e 0x34343ba834d0696 0x135434a88110e82 0x144c00180e709ae)) (q (w 0x4dc5d181f681cf 0xbae3c8880e83d7 0xf8e09b8d3503ed 0x358a291c1a119c9) (w 0x347c408460985f6 0x1c843a083e28ebf 0x33437787a487c7 0x15c030849708b6))) (q (q (w 0xfec57a47158e2a 0x1c5430483e28ec3 0x108c3b08721042a 0x286c3e885430a7a) (w 0x34844088807101e 0x201a304c5130d2a 0x1c561b0869515ea 0x311a3b0c3310695)) (q (w 0x1846a68d7507f6 0x1c846b182fb07c6 0x1d0468688070fae 0x150c29e84231022) (w 0x144c34a880f0fa2 0x1c845f580e70006 0x159a3bbc6951022 0x1c54304479d8bd6)))) (q (q (q (w 0x39e3bb80e70006 0x11a431e83a7087d 0xd52304c52d013e 0xcd46bf4715802e) (w 0x20443ba834b136a 0xe07380030d2a 0x2b12073c3ff0d5d 0x8546898d6b1a56)) (q (w 0x1e8e3fb86388eef 0x8546b58d2b158d 0x9cc3ba87211b32 0x108c52347a584f2) (w 0x14f46898d9b01ce 0x1e943ea88210a86 0x1e9626a827904e6 0x2b1a05bc5ad016d))) (q (q (w 0x35ac6958331061a 0xd2c1a68d99042a 0x14f43ea87750e42 0x2dc00147a789aa) (w 0x2de4ef81348007 0x1a244c547ab8a7a 0x1df6180877c8fcb 0x1fae13982790e95)) (q (w 0x2b1631f81e30b19 0x2012001c0031a9d 0x263c00b800d0026 0x150455f83c0958f) (w 0x1b5c3468638957f 0x33963b589fb188f 0x34360018c951325 0x1d8e08f81850ec5))))))))) (q (q (q (q (q (q (q (q (w 0x283c6cc4d11916e 0x1d9c19c4d219b36 0x1d9e00189da8673 0x34d66cd8a0f0ef9) (w 0x34de1a58aa703e9 0x25b26a3cd451325 0x1094215847b06d6 0x1a3431386390ce6)) (q (w 0x211c3a686d70fee 0x9c413f82730682 0xc344e989c711da 0xd046a1834a8683) (w 0x27ec55e86af0bee 0x1f243e6877513da 0x14f456d87d50f96 0x1d9c3718d351a8e))) (q (q (w 0x1aac28985371a1a 0x35144ed43418006 0x19dc23d88468857 0x17dc6ab827104fe) (w 0x27b44ed86e30d5e 0x14f43ea87cb0eea 0x165435585370856 0x26c42d7896d192a)) (q (w 0x144c4e989930682 0x2dec65743418006 0x1b8e501829d01e2 0x1d9e2428a031ab9) (w 0xf8a3fbc775068d 0x1d2a1f1c77519d2 0xd3419783330616 0x10ac4c94c958696)))) (q (q (q (w 0x33941a3442b8006 0x1ee419784e705fe 0x1d243a28a470fde 0x32be0e981f285ff) (w 0x33962678d491125 0xbfe1fe844305fe 0xd6c3908d150ef5 0x33a62a08abf0faa)) (q (w 0x271c476849105fe 0x26c42d789d912a2 0x276c13982790992 0x367217fc96d00ce) (w 0x1c846bd8137042a 0x34343ef85669a1b 0xd8455f84431a16 0xbfc4c084d30996))) (q (q (w 0x16bc4a889c711da 0xbfe4b680671362 0x3252685cbaf0269 0x1e5c3dc84e717aa) (w 0x124467280670e8a 0x27644a889c711da 0x6b411a856c992b 0xd2c1a6832f062e)) (q (w 0xc8c3ae8d330ede 0x132c1b088930e8a 0x110c64a898109ae 0x1f543ef854107fa) (w 0x271c15182ff07c6 0x26c42d789d912a2 0x276c14c896d00ce 0xc5e03387aa85ff))))) (q (q (q (q (w 0x291c3f7832f188d 0xbfc18b43e38e92 0xd0428989930856 0xd1a17fc00312da) (w 0x4c218bcbaf0ede 0x2ec409b442b8e42 0xbb421786d68ebb 0x1c843ba83351a56)) (q (w 0x1f244fd87d50e56 0x9c4688827904e6 0x224c4a889c711da 0x1fbe52986d0885f) (w 0x1f543ba842f1aad 0x11ec02e87671302 0xbb2529c061108e 0x1b5c41587750e56))) (q (q (w 0x9e4139805d1a56 0x27ec36b4c47866a 0xcd46238717192b 0x271c47682711a22) (w 0x311e030884712a2 0x208e1a588230dad 0x15042128427188e 0x184423847b14a6)) (q (w 0x260426b88931a82 0x9e41f14c478ece 0x1dd44fd834b04e6 0x33b42a087d50f92) (w 0x132c2698d41188e 0x274c4a889c711da 0x1843b389810762 0x142427a8940988f)))) (q (q (q (w 0x61417688b699cb 0x9cc13c80b3012e 0x1c2442389c704e2 0x355c47689510dde) (w 0xc8c1638a531996 0x31c06680d71126 0x1dd4390872b16a2 0x11ec623853d0faa)) (q (w 0x17402b8061108e 0x351c14c89d900aa 0xd040f489d313b6 0xbfc3b389810a26) (w 0x852384c0031326 0x211c3ea842f0e42 0x34ac176442f84fe 0x1dd4390872b042a))) (q (q (w 0x22dc19a86d71056 0x150421284270ec6 0x9e4423847b085e 0x23b4138827f04e6) (w 0xbb64498951138e 0x1fba217c6a50da1 0xa3c1458cff0cd6 0x211c19a88b70ec6)) (q (w 0x110421284491046 0xbb468f87d50a82 0x132426b88930646 0x26044ec89c911de) (w 0xf8a176c7ab0ece 0x9cc13c8ced142a 0x1dbc6ab466b84fe 0x132c269866b1a16)))))) (q (q (q (q (q (w 0x1eac4a889c711da 0x1d9c4c0870905da 0x274c1a089db1a8e 0xec400189930a26) (w 0x1e3c1e0400385fe 0x12146c242ed8e3a 0x171c1d083dc85ff 0x118423689408683)) (q (w 0x19ae3d287a68a27 0x171434f47098a3e 0x2de23b3c2db0ec7 0x2ad41aa86a905ea) (w 0x12dc34281290242 0xa6434e84850db2 0x1c244b847a585b6 0x19c49989671196))) (q (q (w 0x31c69686d28f4f 0x2de416181cd0486 0x1fbe16d82991686 0x2cfc3b780d70df9) (w 0x1fbc17d8323068e 0x1b644b8851f066a 0x7a45f487a712de 0x1e944ae812700ce)) (q (w 0x25a446687670abe 0xbd462546fd80ce 0x130c529c6a90f4f 0x1b642e2855f0d0a) (w 0x2cfe34e84850d3e 0x25bc623c6d90d39 0x259c4658be90cd6 0x2cfc4ae850d1266)))) (q (q (q (w 0x25a414c82db0dfa 0x19ae093806703d2 0x12942538413070d 0x33fe00480f10dfb) (w 0x1e92335c66b0005 0x1a7c59f85c50abe 0x27fa685c29905b6 0xd1c441876f175e)) (q (w 0x1b643f782fb0646 0x147c19a870912de 0x259c46588a512e2 0x25a4685895d1266) (w 0x343609381e9119a 0x884113833f05a9 0x17cc3d24d118346 0x147c4c247a59a16))) (q (q (w 0xa6468887a5114e 0x33da685c1e905b6 0x6a429c8b4d018e 0x1cf43c781f3140a) (w 0xb540e981350e3a 0xd842d782db0532 0xd1c57a876c9a2b 0x33dc06382c305f6)) (q (w 0x147c4ee4d2d89aa 0x7345a14d339172 0x225a69acb010646 0x34cc69a88750a3e) (w 0x34541958d2d186e 0x7a4685836119f6 0xda2685c2db0532 0x1f9c5d78b790ede))))) (q (q (q (q (w 0xda60948121026a 0x34564538985066a 0xb6c14c8d110f4a 0xf8c5b34d2d83d2) (w 0x9cc13c84cb09aa 0x364c0fa8d4b0a7a 0x1cf43c787cd0f3a 0x1c745d787d713f6)) (q (w 0x74c09a87190e2e 0x110c16d829905aa 0x16bc1b08abf0896 0x2d0c5bc81cc8f3b) (w 0x2f541a34d4385b6 0x30dc6a18d4785f6 0x19340f4879d0656 0x353616d869c9a93))) (q (q (w 0x342e6858d2d1a92 0x1b644d987091369 0x34b64a188db1356 0x26d26abc75d0695) (w 0x17144d48d758d1a 0x1e944bb8d2d182e 0x7a468588dd115a 0x6a417d8b888f4b)) (q (w 0x342e5d181f291bb 0x1bba3d2c1270f49 0x8566b58d2b042a 0x129c6bdc35b0779) (w 0xd5438e81050f1e 0x12dc092838d026a 0x12526c0c48519fe 0x13546c2cd1f0f6a)))) (q (q (q (w 0x19ac3d28d0c9b0f 0x147c56d47a58006 0x17d42f986849b2b 0xb6c14c8485167e) (w 0x2cfe0f481271a2a 0xb6c2868d490d39 0x34b434e4d15967e 0x2cfc16d8d15115a)) (q (w 0x2fda59fcd0d024e 0x2fde25184a70992 0x104c686c00d070d 0x1e9268ac4a5094e) (w 0x19ae3358003167e 0x1e9626e830f153d 0x1e5a59fcb17068d 0x1e62696c51b0a22))) (q (q (w 0x2d426a4c51b0a22 0xd0a6cec4d701ae 0x5c6b24da3954e 0x32543e44d6593a2) (w 0x2fde2428bf69b4b 0x14f26d3c1051a29 0xc8c5304a25944a 0x2ad46d34da98db2)) (q (w 0x4a41d386850fc2 0x33fc25b85e50b06 0x25a446684850d3e 0x1dda2c1c2db0532) (w 0x1dbc3b98baf0fa2 0xcd4411834b0c5e 0x49c5f4851f0eef 0x160c4ae8b6112e2))))))) (q (q (q (q (q (q (w 0x259c49985a90502 0x19c4b1896b1196 0x160c4ae4ab583d2 0x23ac6c088b48b07) (w 0x4d438e878f1692 0x360624284b7071a 0x275a5acc5b516b1 0x4d438e878f1692)) (q (w 0x369e24284b7071a 0x7d45d1cba30269 0xa6416a81d31b57 0x36b419583689b5b) (w 0xda64bf828105b6 0x1c745fb878f1af5 0xe346d381350a3e 0xda42428d81096e))) (q (q (w 0x160e0f4858316b2 0xcac6c0cbd50695 0xa042d482db1b5a 0x28126d3c96312d6) (w 0x11444da8dad97ca 0x22d26d7cb5913ae 0x36b46bf4db1824e 0x36b65ac8db108a2)) (q (w 0xc8c61b879d0fdd 0x33ec4ea88911a6a 0x23a41b0870905b6 0x7a44d7894d1386) (w 0x2962384c51f02ee 0xcd4384828108a2 0x36b46d7851f0e13 0x19ac55a85831b4e)))) (q (q (q (w 0x148c25345838006 0x4a43f08105169a 0x2fa23cec48519fe 0x49c5b089710eee) (w 0xa042d4879d12ba 0x25ac46589671266 0x1dde0f4806712c6 0x11445fb835b157d)) (q (w 0x1fbe0828b4c8f3b 0x2fdc09487ff0a46 0xda42428cff0f3a 0xda63bb8da716b2) (w 0xc6d687091b5d 0x14343bb8da706d2 0xda633580030b06 0x1cec55e87fd19cd))) (q (q (w 0x14f22c1c76f0ee2 0x684160466b89aa 0x277c2a04709834a 0x135457a4777826e) (w 0x40c08280188f3b 0x2d863eb8566956b 0x1c561cd83a30e29 0x1ffa5f4c531096d)) (q (w 0x2fde4e280170026 0x14fa673c0f106a9 0x1214501453f96be 0x2d765ae834c99f7) (w 0x30c2300c30d0c02 0x283c1a64d35972a 0xe6c29684b69b4f 0x36be03483dc9b5b))))) (q (q (q (q (w 0x2ad26d9c7d50a85 0x2c0c1fb4ab581e2 0x36d61ac8355034a 0xf522afc5f30abd) (w 0xf526dbc3dd005e 0xb6c0014db98716 0xd541f88be89b77 0x4a468886e307ea)) (q (w 0x14dc67d84850532 0x49c1b48dbb03d2 0x2fa607884a68dc7 0xfc26dec2fb1941) (w 0x130c35e853116f2 0xa6409484b70d0a 0x147c6ce4dbf8242 0x25fc45a89d71122))) (q (q (w 0x370e34689849b83 0x1a344464dc592f2 0x35c6e4c8971b8f 0x37041408dc51766) (w 0xd5c5808b7905f6 0x172c2af81211b7e 0x1a7c2ee85370dca 0x36fe09482991a22)) (q (w 0xd5434286bd16f1 0x4a46df81210966 0xa642e5855f1a22 0x1a7c2ee85370dca) (w 0xda40018dbb024e 0x33ac16143698dc6 0xdd423783d68dc7 0xda46a64ceb80ea)))) (q (q (q (w 0x1a344d443698006 0x36ee26086a89a23 0x276145809d015d 0x221c0818a571699) (w 0x265c45483350f4a 0xcf462e47a585b6 0x40c5ad82c294af 0x137437d86b29b7f)) (q (w 0x74c68546fb861e 0xcf40d482d5026a 0xd846c34d0b969a 0x40c6854d8780ce) (w 0x361c4b987a51b7e 0x7a409686fb110e 0x16bc03388d5131e 0xb6c14c898912be))) (q (q (w 0x32ba37dc00306d2 0x26523d2c2d50e7a 0xc16d86fb188e 0x347c57646fb86d2) (w 0x114414085830696 0x16bc4cb86fb1322 0xda44c4895f00ce 0x1bee55780028b07)) (q (w 0x172c657c68d1315 0xc2c189970df6 0x1b9434e400386d2 0x147c19a882286d3) (w 0x1bee17d8a828b07 0x2792541c4350c91 0x1e241cc49e589aa 0x9603180248f13)))))) (q (q (q (q (q (w 0x110c1dd84290a81 0x5e617d81789a17 0xe3425b4d878262 0x372e20a83869b83) (w 0xd32301c9ed0c05 0x14742a04dcd84f6 0x2a1e543858c9b9f 0x37462c284390759)) (q (w 0x13ac05c800d06a9 0x14425184a709ee 0x10dc25a83aa9ba7 0xbdc3544dd580a2) (w 0x37663e8880e9baf 0x15626edc3770399 0x1b6c34e4ddd88be 0x378636e86ca9bbf))) (q (q (w 0x1b2a6f1c4f90955 0x15bc4a74de58c1a 0x2c261b08b089bcf 0x196a6f4c9390279) (w 0x2c9435b4deb8ffa 0x11546aa8a7a964b 0x37b62fb857c9aab 0x19da024c04918fd)) (q (w 0xe4c5604c7f8c1e 0x37be1848c209583 0x17e46f8cc250d6d 0x37642a04df38612) (w 0x99c2c481e69beb 0x1c409e458980a6 0x37e60388cdc9bef 0x1b5a6fdc06d06ad)))) (q (q (q (w 0x2d7c2a14dfd8c52 0x15cc0e64dff8cb6 0x11c09e4e018076 0x376e1bc8dda9c07) (w 0xdb6374877906d9 0x732583cb070d6d 0x162a702c2c516f6 0x14642a04a87950e)) (q (w 0x38262ae85769c0f 0x15d2705c5d10d35 0x3272706c5bf0aba 0x376c2554c9d84d6) (w 0x41407887c69bb7 0x38460f28c3a9c1f 0x382a658c2991961 0xd846774e138db2))) (q (q (w 0x79e02781e699df 0x38562df855d150d 0x128a70bc3a107a9 0xddc2514e19890a) (w 0x38760318c889c37 0x19da70fc4f90da5 0x3fc64d4e2188ee 0x38961b0849c9c47)) (q (w 0x1ada713c5970ad1 0x13642ff8b1513de 0xc343dd834c8bff 0x27be2ae86848f77) (w 0x12924a5c3091295 0x4c2714c4a30072 0x35c26b8e2b99ea 0x2a9603b8aa49c5b))))) (q (q (q (q (w 0xb24161829d0a45 0x38c606a81309c5f 0x38ce06b84d70939 0x154271ac68f12b1) (w 0xde42554e3788ee 0x16c45aa4e398202 0x155a71dc34f06a2 0x162a71ec6dd08fa)) (q (w 0x2544fa4e3f873a 0x390e17583bc9c83 0xef2722c0e10555 0x391e1a783510b6e) (w 0x1a52724c2430395 0x16dc7238e4b85d6 0xddc2534e4780ce 0x393e1d083da9c9b))) (q (q (w 0x36e2728c5070da1 0x11dc3098db99b6e 0x1c041554e539c42 0x29061748a409cab) (w 0x156272bc34f15e5 0x1c043ef455988ce 0x396e17382c29cb3 0x1a6272ec5031499)) (q (w 0x132424d4e5f8b96 0x129420984a68937 0x398e72c82a89cc3 0x1a62732c8210d65) (w 0x16fc34c4e678b8a 0x39ae27b84aa9cd3 0x2d52736c051096d 0x39b25aac34f06a2)))) (q (q (q (w 0x1c045864e6f890a 0x39c636f8698961b 0x15e2739c60d0aed 0x61c2aa4e75870a) (w 0xd3c06e84989cef 0x378c2b786989cf3 0x184c1c3456f93f2 0x18c09a4e7b8c1a)) (q (w 0x39fe06382aa9cfb 0x38ee71d85b11c95 0x12ac34186c70585 0x12146a94e819902) (w 0x3a1607b8a549d07 0x11841ef4e87890a 0x3a2e1d283da9d13 0x39b2746c5f71ca1))) (q (q (w 0x32343694e8f8cf6 0x2e5e5cb8130991b 0xddc2554e91869e 0x129274ac0fd1d27) (w 0x9243114e978912 0x3a6e2448e4c9d33 0x29f274ec55d0af1 0x19ec3654a7d8a4a)) (q (w 0x102c20784a31d3f 0x3a8e1d085909d43 0x14d2752c2e70d39 0x115432d418b8316) (w 0x91c3114535850a 0x3aa62e6869e9d4f 0x196a755cabd0edd 0xc2435b4ead8502)))))))) (q (q (q (q (q (q (q (w 0x285650a86d69d5f 0x1b64758c5dd0d31 0x3ad607b8a4c9d67 0x11d475bc0930165) (w 0x3aee5ca81329d73 0x11842e9837707a9 0xeb425b4ebd8736 0x3b0607e8a4c9d7f)) (q (w 0x15d2761c3771c31 0x39242ba4ec58cfe 0x3b1e33f8e498af2 0x3a6a764c47707bd) (w 0x1a344ac4ecb81d6 0x1b6434d4ecd928e 0x38d408d893a9d9f 0x3b4634689469c6b))) (q (q (w 0x128a769c27f03ed 0x3f41624ed589f2 0x3b661f785309daf 0x1a7a76dc5df0d3d) (w 0xc2473f4edd8ba2 0x3b862e28ece9dbf 0x762771c5d7180d 0x9040e547338e66)) (q (w 0xb5c0e18ae69dcb 0x3b9e19182c695cf 0x391e71a8e4710b1 0xf5a774c309068d) (w 0x5c3f34eeb80ea 0x25f64be8013001a 0x3bb627f809302d9 0xb02777c5d1180d)))) (q (q (q (w 0x27c214dc1c30536 0xec0e54ef189aa 0x15dc2ba823f1de7 0x183452186cb0cf2) (w 0xb7c50c4ef58db2 0x3bde2ae8a129433 0xa6416d81030589 0x8ac578842e9df3)) (q (w 0x34407186f6885f 0x3bf62d886949df7 0x3400980171029 0x122c53e4eff90d6) (w 0x11ac0094a7d89da 0x141c4bf4f0188be 0x3c0e06a80dd1122 0x2fde4e2800d17ed))) (q (q (w 0x3c1601b802b0401 0x3bda54bc315152d 0x13dc51a4ef78b86 0x2b860ce8ae0946b) (w 0x232783c68f11a5 0x31c446f408d8812 0x3c2e08d8f069e13 0x1a3c47a4f0d91ea)) (q (w 0x23d2788c8d31e1f 0x2e43b44f138d1a 0x76c5668b790586 0x238c0cd8cb105aa) (w 0x334278ac2db0532 0x1a4446f4f059e0a 0x4a410488d30b9a 0x4847834f17808e))))) (q (q (q (q (w 0xb6c7828f170ed2 0x1da407c8c9a9e0b 0x3c5e14c8117021a 0x16542cf8c5511bd) (w 0xd2c3b7873b1a36 0xb6c70988e90502 0x3c6e34780029e33 0x235c78d8f0b10a1)) (q (w 0x22f478c8ddf1e17 0x99412f88f51e0a 0xcac16d8299193a 0x1da40948f0684cb) (w 0xb6c14c82c30172 0x238c1328acd16f2 0x1a3446f42658336 0x99613288f49e0b))) (q (q (w 0xbec783c2811765 0x31c05c876916f2 0x23a478a88bd1962 0x99478b88511c26) (w 0x3c4c46f4f1785b6 0x3c5c56981e31e33 0x99414c82d511c6 0x1b6c7854f1785b6)) (q (w 0x3c5478b88f5117a 0x99616d869d04ca 0x3fc3b481291e21 0xc5c0984f0b8172) (w 0x21dc18780c7062f 0xcac13288f11e16 0x4c2788c2db1962 0x1da408288cf1a6a)))) (q (q (q (w 0x2e478588771e22 0x34d613288f1018e 0x3c2616d8f131e11 0x17e46108a8f1ad9) (w 0x232c78488db0b4e 0x23a478988df18ae 0xbec13288f10dbe 0x1a7416d82990586)) (q (w 0x32844744a8f85b6 0x1774784c8db117a 0x3c22785c5d70bc6 0x237c2e285cd0b7e) (w 0xb0c17d8c171e26 0xb6c13288f10532 0x177c3724f099a6a 0x19c5d18d929e23))) (q (q (w 0x364e2ca8f11117a 0x8ac06282f515ed 0x7242ae81e30ed2 0x236c46f8cb105aa) (w 0xd1c2d785a30656 0x1c7c39e877303e6 0x67c03381350e3a 0x2dec0ce88e30336)) (q (w 0x2d3414c82c305f6 0x4d2788cd3505b6 0x1dbc1048baf00aa 0xcac178834714b6) (w 0xb6c14c88e305aa 0x157c5cf48e385f6 0x76c0f08769037a 0x2b9c0e088e3009e)))))) (q (q (q (q (q (w 0x364c0cd8f11117a 0x2d341618a8f1e12 0xa6416d82651a6a 0x232c785869e8337) (w 0x34d416182fb0336 0x99447882db0532 0x19c1c989e68337 0x18413f8d56837b)) (q (w 0x238e28f853c8abf 0x17e468d8b771ad9 0x16fc45e88db0502 0x23a478285950b9a) (w 0xb6c531869d0dbe 0x23c447a819b10a2 0x17141b4419b84ca 0x9940cd8f19155e))) (q (q (w 0x67c6cb419b85b6 0x4146534265833a 0x66c34388ec93cf 0xd842b5419b91ea) (w 0x1a1c47a4a5b833a 0x78c62a48ed91da 0x2dde1b38130951f 0x4da5cfc28111d1)) (q (w 0x1a0c1624c5580c2 0x34d60e38b90994f 0x1b426abc4851c99 0x3226b6c5f705f6) (w 0x10541c24d938aba 0x3c1622985429b2f 0x3c262c684390755 0x3c2e0cd8ae11181)))) (q (q (q (w 0x29e2788c2df0d3d 0x9243104f1385f6 0x134c6b442498836 0x232c52d88da9ad3) (w 0x2eb4786885094b7 0x377a786c19b1182 0x14043674f1585c2 0x2e7e5cf8d1a9e2f)) (q (w 0x139a78dc4330ab5 0xa7c0a54f1d87fa 0x3c7e1ad8e0c8297 0x296a54dca9b1c41) (w 0x1a642ca85d10bba 0x1a72710c75718de 0x2eb44288f2185c2 0x2eb60cd88c11c42))) (q (q (w 0x1c0418484d51cc9 0x1b7c78688f111ae 0x66c4608bad0db2 0x3bc0948768975b) (w 0x1acc2648a4d1c52 0x1c04548882110ee 0x23c446b830915c2 0x12140ce86d90dbe)) (q (w 0x3c3c4698bad119e 0x214246bc19b1182 0x1d5c39e826505c2 0x31c52a887684cb) (w 0xaa415688f1060e 0x1774465826515c2 0x235c34e86990b2a 0x12140cd88c1033a))))) (q (q (q (q (w 0x3c3c4698bad119e 0x21462ef8f1084cb 0xd2a132c265117a 0x49c44c487795da) (w 0x1dc447a834b066a 0x3c3c4698d1b0e7a 0x226613288e90502 0xddc76186c31c19)) (q (w 0x1a6446d88cb11be 0x16542d485b50b3e 0x23a478588f11132 0x226678788d304ca) (w 0x1d5c39e8265173d 0xb4461d48999132 0x236c46588df0742 0x16a42da859f0d3e))) (q (q (w 0x3c3c46988990b2a 0x22f244cc26511d2 0x23c644c88d79e22 0x22f447885cd1e31) (w 0x1d5c15448999132 0xdec3b448f18e7a 0xe84708812107b6 0x167c02a88cb11be)) (q (w 0x7bc46d85950b6a 0x67c1408aff1a36 0x234c0cd88c1033a 0x1cf413288e91e1e) (w 0x1354545419b8eae 0x67e0cd88d6833b 0x16542ec85e314b5 0x22f40cf8899119e)))) (q (q (q (w 0x66e3ab8c6f0336 0x66c44c8f0d119d 0x11f4631419b91da 0x7be01d8384833f) (w 0x99630984710ced 0x32d23b4c4fd1919 0x38d442c4899890a 0x106e20d8e9890b3)) (q (w 0x216245ec2db1961 0xb5c66848c19cf2 0x233e6a588589197 0x3b6a469c40d1d41) (w 0x64c77642dd85ba 0x2206278888091af 0x180a46dc5a714f5 0x16bc502460389be))) (q (q (w 0x182e2f5860a91bf 0x1802474ce9110b1 0x169c6aa460184fa 0x23d636e8e5291db) (w 0x21e04380070111 0x22629783f30a65 0x3bd2297c48919fd 0x137c07345338ba2)) (q (w 0x244403f8846940b 0x2444037895294b7 0x132c26983e894f7 0x40c4fb8a4e9517) (w 0x2b0c42e49f78a0e 0x9240ba4a91988a 0x6dc15642498da6 0x75c02b81f2836f))))))) (q (q (q (q (q (q (w 0xdb60cd836c9587 0x293a570c2df0d35 0x3b3a527c6a309ea 0x1ea43f44b9f8bbe) (w 0x2eb620a86d28fd3 0x7ba631c4790ab5 0x3bec5454c8d8826 0x32c60cd8b1f0932)) (q (w 0x15aa570c5df15c1 0xe1a668c2ad1cb2 0x2c1a67fc03b0ae6 0x26f268dc4510bf2) (w 0x100a6a5c68b0d22 0xc843694403935a 0x43c3f94d558c2a 0x4146734e218232))) (q (q (w 0x38d6268849499cf 0x286c26f8b3d0929 0x96431d4b3d93da 0x37de07c8df69ca7) (w 0x39e628f8519132d 0x39e445485171175 0x3a4678d85549cf3 0x3a6623884ff0aad)) (q (w 0x3a8612782590cb5 0x3baa76dc3a11885 0x1dd41a24eeb86f2 0x3277ac8211ddb) (w 0x14f2785c47308ce 0x50a786c54107fa 0x66c62941438336 0x34060cd8d0098a7)))) (q (q (q (w 0x1bb2374c19b0dd1 0x66c37b46ed8336 0x1bbe0cd86ee8def 0x1d2a37ac19b0de9) (w 0x66c3a6474b8336 0x1d1e0cd87468e9b 0x1d0a379c19b0de5 0x66c10b47438336)) (q (w 0xf8e0cd83e2842f 0x1faa523c19b148d 0x66c10a47eb8336 0x160cd8004842b) (w 0x291a0cdc19b1df5 0xcd41a34efb8886 0x3c662ec8f109e1f 0x3c6e31786331375))) (q (q (w 0x1ef2791c6d915c1 0x5640bd4f258f2a 0x3440a3817a82b3 0x1c8c3dc81591e3a) (w 0x3c3421283e90e8a 0x1ca42f6853d0a82 0x51e3b987d10ed6 0x364a0acc4bf0a61)) (q (w 0x9ec52347238b82 0x25c0be427b99da 0x5f616f8ea8812f 0x38544bb81b11202) (w 0x240a3dcca4d12f2 0x38544c481b102fa 0x14f426487b91316 0x31c1a387730fa2))))) (q (q (q (q (w 0xcd436b86271456 0x1ee6346868f0a3e 0x1dcc3e88bcb0a79 0x264c4c08485068e) (w 0x147c19a80c70f72 0xcd458986870d1e 0x2f2e06e8b128f73 0x21946c9c2e118ad)) (q (w 0x26a278ece1512c6 0x3c7443389651dc6 0x1944228864f0ace 0x51c107821107c6) (w 0x3c3426a8493084a 0x1f44689853d0a82 0x2c4c3b687730fae 0x1b5c2f68627068e))) (q (q (w 0x1ee45e588590d1a 0x16320a3c3350a3e 0x83e2ae81e10b86 0x264c108c11b10dd) (w 0xcd43dc8bcb028e 0x16420a3c6870d1e 0x193e1d083e385a2 0x19464c481b11205)) (q (w 0x193e2e5864f18ad 0x20aa0cdc19b07d1 0x51e19a81470fee 0xdc019815502e5) (w 0x8e433847b98012 0x114432d46718486 0x143c2658b508fef 0x3400988249e3b)))) (q (q (q (w 0xfa2793c99f002e 0xe3c1dd4f298dee 0x104c5d64f2b8886 0xac20683d6975b) (w 0x3cb61b88e611c52 0x32ce4368cb310b9 0x3cbe34386891381 0x374798c0d51109)) (q (w 0x314662885669e67 0x3cd610c8223064d 0x1e6279bc2d71685 0x18e279cc5150a1e) (w 0xb6464d463984aa 0xc1c7224f3b81f2 0x3cf61ae8f289c8b 0x12a279fc2d713cd))) (q (q (w 0x6c44f24f41820a 0x1d6e3ad881093cb 0x1b362f785f50d99 0x7da7a1c1d30b25) (w 0x1a0c6404f458362 0x3f470182c31c5e 0x1e643c283969e8f 0x3d2605c813c872f)) (q (w 0x20427a5c0dd0265 0x121475f4f4d963a 0x79c16a4f4f9cde 0x6c45a282d483cf) (w 0x2d160fa81f703a6 0x6c4478c8f103ed 0x15dc77985749ea3 0x17cc2f88a869de7)))))) (q (q (q (q (q (w 0x272434389d09ea7 0x27227a9cf531eab 0x17147aa49c98d0e 0x89410f82951ea6) (w 0x27262e689c8844b 0x33862f985f119c1 0x38a27a9c4851da9 0x3d6627c8f57890a)) (q (w 0x274411289c919c1 0x272634689d0844b 0x338617e83050e99 0x28da7adc68d1371) (w 0x19c69b4a378362 0x2b0628b8ac09a6f 0x1aba7aec3090561 0x27244dc4f5f89a2))) (q (q (w 0x7da112c2251393 0xc2463d4f6180ce 0x31ee2f785f505f6 0x3d6a152c2a50699) (w 0x17cc2f889d1150e 0x1cd637a87349ec7 0xeea7b2c0dd0ea5 0x27227b3c56716de)) (q (w 0x3d8c4868f698b9a 0xc246a189289ed7 0x3dac0f4821f05f6 0x27142e289c89edb) (w 0x28941a64f6f9ec6 0x3d8c2e589c8944b 0x2bb43a08b449ee3 0xa0428b8a590656)))) (q (q (q (w 0x21da576c06708a2 0x1cf43a088778ee2 0x24a457680029ee7 0x3dcc0fb85610362) (w 0x25a4033859508a2 0x1e343fb4aed8502 0x26e41ad86290782 0x2bb44d685bf0af6)) (q (w 0x27447b981f70352 0x16542f985ef00ce 0x11447b582811ec6 0x17ce7b78f7112d2) (w 0x21ac19a81131165 0x22ca576c9d10be6 0x145c28f898f022a 0x17cc4358aed14b2))) (q (q (w 0x3dc44b4845113a2 0x17ce7b78f6b0502 0xd324e4c5bf1391 0xcac5a24a598eba) (w 0x20843ba8741068a 0x3d8c2ca8f6d1842 0x26b47b58f6f0502 0x26e42e5896900ce)) (q (w 0x27347b58f630d1a 0x17cc4cf89d11bbe 0x206c1b08c228be7 0x2d162e58f5a95db) (w 0x17bc2fa85010d95 0x3d8c4e485f29847 0x17cc08d886a8be7 0x3d8a2f9cbfd131e))))) (q (q (q (q (w 0x49c45949c99ed2 0xc4948c7b028e 0x11042ca8ac1131e 0x17cc34b85f10ce6) (w 0x21ac03382250bde 0x24342e289b90ba2 0x3d8c40589c50bbe 0x2a9c0fb48b393a2)) (q (w 0x3d424dcc34d131f 0x9fc16d892918f6 0x22cc4cf847d1086 0x19cc48689ad00ce) (w 0x271440585df0ba2 0x165411285ef0be2 0x21ac7b185f30d2e 0x17c65f98b14844b))) (q (q (w 0x1f4458a8b4512d1 0xbec4e8834d0ee6 0x17bc36584c90d9a 0x3d8c2f986970bea) (w 0x8944e4890d0502 0x308c16d83268bdf 0x8a410f85ef133e 0x3d8c2f986970d9a)) (q (w 0x8a65af87f6843f 0x24a2193cef51841 0x16fc4d6894b05b6 0x87c4e68f630be6) (w 0x3d6c11289c9121a 0x87e2f982e113a2 0xe62112c2fb0555 0xd8471a45ef8f0a)))) (q (q (q (w 0x17d637a87ea8be7 0x1b360d6827903ed 0x3d5222eccc908b9 0x10042a1421f843e) (w 0x150a3c2c44b0782 0x202e225835f1b42 0x17c02c86ed0ea1 0x18bc32d4843850e)) (q (w 0x22ce03383c090d7 0x1972486c4790aa5 0xa041a249298502 0x15042668d0e92d3) (w 0xc0c358499f8a7a 0x271613e8344935b 0x150a4e4c3950ddd 0xff432e49cd89a6))) (q (q (w 0xccc197874a93a3 0x4f25a2cd2d1583 0x4045f34bf3805e 0x27ce4f9869497cf) (w 0x2bd25fec449148d 0x31ee26a8c2386c2 0x196a664c0e30ddd 0x325a216c42d0846)) (q (w 0x14045b44c97861e 0x1ef42724b698dba 0x181435847958f2a 0x7dc12781d88f7b) (w 0x1840fb4da183e6 0x3d4632a89c29c6b 0x3d560d883070561 0x6d618281b50561)))))))))) (q (q (q (q (q (w 0xf523dec30d0f79 0x19da7adc5c708ee 0x29ba7b1c60d0ba6 0x3ca27b4c0f505b2) (w 0x1d1a7b5c363071e 0x3da444b4f6d8e66 0x3dc60f2858e9edf 0x36827b7cf6f10e5)) (q (w 0xc141584da18e62 0xc244e54f738356 0x13443cc4d799af2 0x14044414f7589be) (w 0xc0c1544f7792c2 0xcb419887468607 0x1cde39b81d89ef3 0x3dee4ce8501111d))) (q (q (w 0xd761ae83951ed5 0x27463ca840713a1 0x2742019c0331dc9 0xb52216c42d0976) (w 0xac24e8c1a50346 0xef2188c1ab0622 0x15d2772c39500b6 0x186c0e54f6b8b7a)) (q (w 0x3dae2ae8f6a9efb 0x248c4928a0b1256 0x8ae10f822a9eff 0x2bc256fc21f15bd) (w 0x87c5ad4af1843e 0x2b2610f8ac896b7 0x2b4a312c21f0c49 0x87c5664ad3843e)))) (q (q (q (w 0x3610f800c959b 0x5a009c21f0025 0x87c68a4017843e 0x343610f8d0c9a2b) (w 0x374a6dfc21f1b7d 0x87c38a4dd3843e 0x3c0610f8f008e2b 0x3c2a217c21f085d)) (q (w 0x3442d421f843e 0x3db612b8f6c9e17 0x3c0400680170fd9 0x35927c0c46b08be) (w 0x204a7c1c46b08be 0x3e1600680170026 0x3c2e00b80131e15 0x3e1e0d281a10589))) (q (q (w 0x3e2600680170f8d 0x3a727c5c40f0d95 0xc143a54e9d8b86 0x3744954f8d85fa) (w 0x38442b4f8f90da 0x21927c8cb21109a 0xc145234f9381ba 0x3e5e18089f29f2b)) (q (w 0x291a7ccc5f90ad9 0x70c79b4f9b8662 0xcf419d822a9f3b 0x5c00980188677) (w 0x8fc369433d801a 0x3b407f88149f3f 0x4c7c44fa1909a 0x3e8e26b88969f13))))) (q (q (q (q (w 0x31c06b8a6f112d 0x204c2e78a129f4b 0x3ea605c885a9f4f 0x3cf27d5cacd1685) (w 0x48c412436386c6 0x36c37b4f3d823a 0x3e9c3f04fad819a 0x313c1074fa786b2)) (q (w 0x11942ab4faf9dee 0x18c432b45578dba 0x3ece11981b89f63 0x317a7dac3fd0775) (w 0x317e65c84e1062a 0x173465ccf090b1d 0x3ede627858c9e13 0x3ee644980d710dd))) (q (q (w 0x24927ddc6911025 0x3efe2e68fbd8d1a 0x196a7e0c5d90d3d 0x35c4394fc396be) (w 0x3f1e5428fc5912e 0x3f2644480d710c5 0x23b2591cb231815 0x1fca7e5c36100c6)) (q (w 0x48c3f94fcd8d1e 0x1a4475489c09f9f 0x2b8636f8ae09fa3 0x30427e9c6911381) (w 0x3c5a7eac2c3159a 0x3f044da4f178db6 0x3f6631f858c9faf 0x12627edc4ef1281)))) (q (q (q (w 0x11cc4a04fdd9d76 0x53c1154fdf88ce 0x1b7423e855a829f 0x190632086729fc3) (w 0x29b658f845114d9 0x8aa7f1c61b0455 0x2b3414d8c871722 0x976103820b04ba)) (q (w 0x15da14dc5df1865 0x3ce2619c5791b2e 0x135c5364c878dde 0x156c0c5855094db) (w 0x1b2c1f583ef081e 0x1dd4401418b929e 0x287650e8b1e9fcb 0x9760e18a7704b9))) (q (q (w 0x365a53bc6911375 0x365e2bc85770072 0x3f9e2fc8a6b0929 0x216a7f4cfe50695) (w 0x3fae0c88c6b1e92 0x3fb632e84250cad 0x360200ec01d0931 0x4d27f7c063050a)) (q (w 0xe1456442ed85da 0x3fce3c783be9fe3 0x2c7a73bc5011ced 0x13fc7ed4ff594ea) (w 0x183c1b9857c9fb7 0x3fe608587fe9fef 0xeba7d8c2771f61 0x3fee1ed83df0862)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1531270603892400133),(18,99135754568056224505602065),(25,98967322140813),(36,1044962122310688903),(67,900812294652559497),(68,123160269340830),(70,9887945740058838016004),(75,47525377332660032134062992879830302726),(78,72845455265533977341075596),(91,23689633800),(100,8781695141208057897161),(105,1261023840260128773),(115,1711436584052203597),(161,2150128559605231334346751075393563),(163,572010483016966175),(165,9224227824150619873437),(167,6420241645857810899091),(172,1008928926910234782),(179,837758051981418645),(188,815249400095285269),(190,16711999657),(197,5192923331761425220963724154290329),(205,2150158272886700134584118252052486),(206,4612122914324513988628),(207,77380144799407919582142609),(218,1387164214124453908),(219,1387164214124249093),(220,10773348923201055662084),(221,10773348927599370608644),(222,31133418915280303409061913),(229,810742502202318980),(230,1026915284316102788),(231,1026919682362613892),(232,1026919682631049348),(236,1324114368627269638),(243,8486358059002610696360),(245,31433842382078812268691464),(246,1531274456545304595),(247,954875284611965093),(263,130857387729065),(264,136353871233048),(266,14647975849154721423385),(267,1806001728584532012),(271,1013429776952729733),(274,169337474686996),(276,106691873040604823152042032),(277,102266259734690),(292,5192923328738667914020240177209492),(302,76473118411300978417803400),(306,77380587593332632860598448),(308,7047444454062500708488),(317,152464114477142015958780081212700852887598),(333,1121528813467402409),(336,137454121820307),(338,1441181021038223381),(339,2287666510257906286612),(343,11363757328497979400212),(366,136905372278937),(373,3088713),(374,3837283095438514397192),(380,1603389776219381796),(383,1040453574143418569),(385,1387177408666705956),(392,11363433064927097757716),(395,34088887197716),(403,4612194980714779213872),(412,14757962747159198941214),(413,105014904504479),(414,981897982155915292),(416,8892371093253386739848),(420,228702579818544),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(430,2150158273491421285300415744196626),(433,2150158272886700121074969509773318),(435,18858582120),(436,1135044011402985656),(437,99135754491495030974652441),(438,247610980104290664207699984388),(439,11953940565911115702276),(450,954875284611965060),(451,1026932878649892996),(452,1026937276696404100),(453,1026937276964839556),(459,2150187984958800258232302042628102),(460,12027736550504854511622),(469,963883583378350214),(470,1035941177416278150),(471,1035945575865442438),(497,1071984270166769849),(500,15053020595190753755202),(502,923326993851793540),(504,932334193106534532),(506,986377388634980484),(507,119860593524899),(513,1026940575633997924),(525,138554573168781),(533,29058342932),(534,500916249433730844350698202408922258997276),(535,76473265944715673285705885),(558,2271892347914856037619194541916176),(583,981902380739747986),(589,1531345375045648404),(649,9150670547930928717944),(657,108312969494662),(663,1026937826452086931),(665,76473745654667421699965096),(666,13577312605488242302993),(671,1661881595122647120),(683,76473450434700800018735264),(684,9445746397715132317841),(687,279245718563225617),(690,61150491679154695724429164440912732168),(695,633901773859715322775500136596),(705,572017632325533727),(708,131404995559591),(722,1080989263351193705),(759,14647174208971610841094),(760,34155733486834873408847880),(761,12544348975607361216585),(762,262463237744567271133242507268),(767,4612194978516762697788),(768,68727060791341),(769,1878069770868924493),(771,13429734148748914294828),(772,8892371093253319286929),(773,307042076661112988414421516332),(784,1080994217999302828),(785,1135039063399170220),(786,633901471333153050184327495884),(796,13503521126143398363185),(797,13503584176538181550126),(800,77380144848943670346776751),(802,131957436235982),(803,131957436235950),(804,131957436039342),(805,131407076245678),(807,1121527164602867913),(808,8412679160296561352741),(821,1585335794821480533),(824,8892402627796626940069),(852,138555311210682),(861,9482765988852080984242),(870,10920940921525658525704),(881,846777897163571333),(884,1751936540138848260),(885,3726481016211246317576),(886,1769950938648330244),(887,1787965337157812228),(888,68725651185684),(889,1751958533056086060),(890,1823994134176776196),(891,1842008532686258180),(892,9924825742699498405954),(893,7859141737249454137405),(894,8412674679794329354372),(895,563000536660877337),(896,3547445),(897,423386198426460168),(899,3318029),(900,103366442524835),(901,3318031),(902,3481873),(903,3514641),(904,3547409),(906,65894390187793823386845316),(909,23689633812),(911,3514649),(912,3547417),(913,1071983720276877513),(914,3514653),(915,3547421),(916,3383583),(917,3547423),(918,3252517),(919,3350821),(921,1787985130246430726),(922,1328598175166021636),(923,1842028325774876678),(925,3449129),(926,3481897),(928,3547433),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(937,229252201357332),(938,1391681011582730300),(941,207261498900500),(942,176473294143496),(943,25300246536),(944,175925082054687),(945,136905372786872),(946,1026932878649893029),(947,136905372786869),(948,9445872500153832145056),(954,3547457),(955,3579091732646768836616),(957,990910129817288852),(958,175930384293947),(959,3318085),(962,106397573658627413568462856),(963,3318087),(964,15053002578593220976646),(966,3023177),(967,3481929),(968,3514697),(970,2515281263158786803703400460992540),(971,14942340130748496445506),(972,14610298737421724516418),(973,3187055),(974,1878069770600489028),(975,3252585),(977,15053047628335000698926),(978,1052306464158208445586197479432),(979,9261292448533922095272),(980,3318097),(981,436900847075663880),(982,50583239335956),(983,4612194980716792684617),(985,187470759501844),(987,436900846740570182),(988,544759510679549850211432243333),(989,1711543788650594349),(990,208915598712877),(991,3318109),(993,80273342496875),(994,2555846082063747991168796903096350),(995,756685010740740136),(1000,3514721),(1001,1026900988382969956),(1003,3416421),(1004,3449189),(1005,37782658488106155097006109),(1008,900800198816596040),(1010,126458199482454),(1011,954843394345042004),(1012,2990417),(1013,1819512527466668073),(1014,1134987379439861884),(1015,1121513417351659653),(1017,80273342496894),(1019,111225344864159682557190192),(1022,3481969),(1023,1080944183911415920),(1026,963850593599782998),(1028,136354877923448),(1029,107607384921959781167112265),(1033,1035908187637710950),(1034,684627416702812184),(1035,138552827437180),(1036,2531609),(1041,572017632124321840),(1042,1008886589873487968),(1057,152458630924802334858062705820768063848457),(1064,16712081577),(1068,548888),(1069,810728206269186100),(1077,111225861386504544165945392),(1083,1069708344765429666866596020272),(1087,99135754568059523376398344),(1088,9445872508950864896200),(1100,1139534415213011092),(1105,711649014467035166),(1113,99135754491495030840434713),(1118,136901949825159),(1120,186922681524277),(1122,4169450589554852831249),(1124,1387164214124421140),(1125,99517144924293),(1127,1477236208014221353),(1129,1153060607123661005),(1131,8301958157414907936913),(1133,13577366650332836864017),(1134,136901344862245),(1135,99135643833552435346219033),(1137,1585336894333091871),(1139,107598382910851808959569961),(1140,5704802324),(1142,37783101282021519170609160),(1144,31434285157986374970015752),(1146,5132046386948918436923737523142832),(1150,1387164214594281513),(1158,8302034753246343725201),(1164,138548934582325),(1172,13577312604388730732585),(1178,8892362091552025682056),(1180,68915560935102388437680265),(1182,1878056573977665577),(1184,1117012568181407864),(1186,46732801343517),(1188,136349710581880),(1189,563012082606710825),(1191,77380587633869427754893516),(1193,1116972980930379896),(1195,633901773527709959895014596805),(1197,77380587588826834210037908),(1204,1441214007326769193),(1214,981901280825409620),(1223,11843278096073809494024),(1231,1010265462141191375150966882370),(1238,1711436585125765173),(1244,3837193009700259790856),(1250,1441214007326769197),(1252,119989097659022580941733892),(1254,1585320400853270605),(1256,12752191651),(1263,2892057),(1264,3579091739243838603272),(1265,563009333223923732),(1266,309519165702428380786294431785),(1267,7859141737249454235781),(1268,1387155418501259289),(1269,3383639),(1270,3416445),(1271,1126026915805282482),(1272,563009333559541852),(1273,66527433310268),(1274,544759509646406076895413289100),(1275,1153060607123431581),(1276,9445872506202152935572),(1277,3383679),(1278,6936791021115222950025),(1279,1261054626854281224),(1280,959382182840926341),(1281,959382182841196677),(1282,1711436583582441549),(1283,3121521),(1284,169328347684889),(1285,8744567407048492089396),(1286,990909030104211609),(1287,3121473),(1288,175925887311889),(1289,1044962122311188649),(1290,4685968444013859700798),(1291,3121461),(1292,140754200109225),(1293,3416405),(1294,1589826199973699657),(1295,9335137996365948010692),(1296,8707894651363880632489),(1297,8560329705974398525606),(1298,436900847075950640),(1299,176478126587984),(1300,38386973864497125414797343),(1301,34088887427108),(1302,1724931989905834064),(1303,15385039467768931754009),(1304,1337624618223345684),(1305,3449173),(1306,1013427028241260745),(1307,454896551270416425),(1308,9334908288592877338778),(1309,1445688469291827220),(1310,1153058409979388088),(1311,959379434061930644),(1312,136902687924377),(1313,9445872508951536042172),(1314,689132665060360244),(1315,262470492037476332793191841836),(1316,846777897163399315),(1317,959370087072440467),(1318,120960709206164),(1319,1153060607526084765),(1320,16643981399),(1321,76171587928187214358814888),(1322,1139527817807241364),(1323,1040432680939151519),(1324,270242367599181832),(1325,9150490359409638965264),(1326,3416373),(1327,9445872508950931939516),(1328,9445872508949925167261),(1329,136904768397465),(1330,2793781),(1331,187470289600532),(1332,382843355278901268),(1333,1535786853541388356),(1334,4169419077552741883933),(1335,1139511872942481556),(1336,229253879201812),(1337,3579082728199984545812),(1338,3514709),(1339,131956831289431),(1340,1153060607593250925),(1341,74960817064825511073480744),(1342,1139534415481462938),(1343,9445872500154973159629),(1344,77380144857964063808397509),(1345,131957436063918),(1346,10268737662),(1347,1121527164670107874),(1348,209460992057364),(1349,123314344747336099095494722),(1350,563003283292266521),(1351,1071984270167023791),(1352,900803498021822473),(1353,4612100382582011887636),(1354,4169419057209629024276),(1355,1711436584387518493),(1356,176475643224084),(1357,792359005287492332801133977660),(1358,136901613223960),(1359,68725651259452),(1360,2531625),(1361,8855473082259450224692),(1362,6789163015433608175749),(1363,2629929),(1364,32988905996308),(1365,8560320698775009566884),(1366,1017933926738911410),(1367,16712007861),(1368,10201260056),(1369,66498779337604652276875317),(1370,959366236432547868),(1371,117112082825309),(1372,175925417607197),(1373,175930383663135),(1374,3449161),(1375,31435650401713008532815880),(1376,1819524075560099884),(1377,89464348038143194538647559),(1378,1085495069049110703),(1379,981902380337037398),(1380,76171182117838041390874820),(1381,623994324093810174514053849224),(1382,1139514621721690274),(1383,10957874945921974403120),(1384,107598382910851807147368453),(1385,9334881263145949913236),(1386,117657945759768),(1387,229256563753020),(1388,1117010915759259768),(1389,563003286044246076),(1390,563003285909930044),(1391,623994323909329235074650570885),(1392,136905372737705),(1393,229256563884092),(1394,2150183033198643116711202311913476),(1395,125906229469332),(1396,1139531116677685405),(1397,9335097462319832735940),(1398,14056905430107817680969),(1399,106397278614312723568787504),(1400,1139514621251829917),(1401,13134550210372348321833),(1402,229254349103172),(1403,137454121795771),(1404,124259512541371),(1405,1139511872942481555),(1406,89464348029142593159110694),(1407,10920981453922841731110),(1408,1139511872942481541),(1409,1139534965237235890),(1410,1531277205324603421),(1411,4612172460519632535612),(1412,4612140932572992053308),(1413,13134536684180303421481),(1414,1950127363832848409),(1415,563003285439946777),(1416,169333179719700),(1417,34088887427092),(1418,1585329197751697481),(1419,176480005750844),(1420,563012083076472873),(1421,2695465),(1422,238045945298952),(1423,1531279404817883209),(1424,810733700538114069),(1425,1535796199994204252),(1426,37782916774054982498877460),(1427,37783101282028116576018457),(1428,574473397570256365454703108116),(1429,563009333559468052),(1430,562996686692261913),(1431,99135643779503741924089881),(1432,208923115102300),(1433,117659824807988),(1434,208919893876828),(1435,8855464086055177527368),(1436,153934379556881),(1437,8412616116498780954676),(1438,229256563695693),(1439,68726725001276),(1440,1531305793096949828),(1441,103366442524836),(1442,314468810091802611547632033836),(1443,99136086609449551411879944),(1444,99136086609449551411879961),(1445,1387155418031357977),(1446,136901345706132),(1447,229254349103124),(1448,436900847076155412),(1449,4169401060405453332500),(1450,12101573076292473528387),(1451,99135754459968184181399577),(1452,1080989261941514281),(1453,851279847053607069),(1454,563009333223718960),(1455,3023201),(1456,1878060425221546052),(1457,31435650392705809278091332),(1458,99136086627470547662479430),(1459,1157562001888608368),(1460,76473450434678256271859860),(1461,153940822007828),(1462,1531279404348022804),(1463,2924873),(1464,154484940767252),(1465,3726625137997465722888),(1466,7379400237759766667285),(1467,66527433007124),(1468,136901815607429),(1469,828761849185280148),(1470,139104932995304),(1471,2695449),(1472,34155733401264832295149588),(1473,279804977391748032151549059092),(1474,34155733495842075683659784),(1475,66497856775238581375606917),(1476,136901815607460),(1477,756683907134595081),(1478,154487894016080),(1479,3579082725447514095624),(1480,9335097462319832473764),(1481,186930197864468),(1482,2793753),(1483,46733807788052),(1484,154487558414356),(1485,414377896640151560),(1486,16912449623),(1487,1139547611097137321),(1488,16913186940),(1489,19931537416),(1490,27917492244),(1491,176480005619772),(1492,563012082002788393),(1493,50583239368729),(1494,1153060606586691772),(1495,3449113),(1496,2629913),(1497,32988570263572),(1498,34088081891348),(1499,436900846270357524),(1500,12080308276),(1501,14362771508),(1502,16107044951),(1503,16107880560),(1504,12544488600940107702325),(1505,10603913246),(1506,11275001896),(1507,14227791956),(1508,117661972291668),(1509,382840057213919257),(1510,117112081981461),(1511,14362673192),(1512,8560320698775009263749),(1513,1135044011403051232),(1514,21542150152),(1515,138004615635100),(1516,208915598770229),(1517,1261037034399662085),(1518,89464237222577360865640473),(1519,27917492232),(1520,154485410668564),(1521,32988905807892),(1522,22079021064),(1523,1031445275242373253),(1524,959382182505652371),(1525,153936527171609),(1526,117659019501608),(1527,963862685744357416),(1528,13422485576),(1529,7268845915344198598789),(1530,194073801728008),(1531,1080983771162443888),(1532,810701265616691252),(1533,235299515310100),(1534,17614238560735380151424580822902341649),(1535,136901614051380),(1536,4169401061505099178054),(1537,125358687903844),(1538,15302574180),(1539,16712007833),(1540,436895898468261917),(1541,1711436585461653596),(1542,136904768299161),(1543,136904768167988),(1544,76169374120719644240347284),(1545,563009331076177940),(1546,4612194980716322660377),(1547,140754200363189),(1548,1044961022799618212),(1549,136904767946776),(1550,118211795779732),(1551,175930249445405),(1552,1711436585461653564),(1553,1878056576125411401),(1554,1715930838636208196),(1555,209460522156052),(1556,34154847844943360432480276),(1557,89464347903039054343880729),(1558,89464679944432381115809817),(1559,37783101282028116576272420),(1560,1531292598487195668),(1561,70126147164364328548991108),(1562,1121528813870391480),(1563,12819210398),(1564,1044962122512515238),(1565,1121523316177813670),(1566,1135012122142802076),(1567,76169374120719643837636741),(1568,1013428127752904902),(1569,123709756727494),(1570,900799093062967305),(1571,139104932995256),(1572,136904567234744),(1573,8412562077158187901096),(1574,990910129817165981),(1575,131957435981998),(1576,32644834507266018540814344),(1577,314470321470415540720478142508),(1578,1261030437329993745),(1579,136904701452472),(1580,131951059410985),(1581,6789217068524942598277),(1582,1040435979876712623),(1583,563009332753899549),(1584,102767107283359978630840340),(1585,9445746396615218036881),(1586,9445818456958974943392),(1587,9445746390018416705693),(1588,9445746396066401747101),(1589,7416419867934143488133),(1590,1040455766186188839),(1591,3481957),(1592,136904701681848),(1593,1026930674659663941),(1594,846777897163235461),(1595,4706034071859358359526735292186756),(1596,9445872513900143747260),(1597,15385147562959034818633),(1598,8855473099851636269140),(1599,77380144830940816776732848),(1600,959382182505652377),(1601,37783101313563760603562032),(1602,8560320698771720708229),(1603,2150175607069896720337864199553028),(1604,99136086640974748669059080),(1605,968391031027835033),(1606,995412079304810661),(1607,1085494519158849702),(1608,99135754491495030840434705),(1609,1080989263015518249),(1610,1860056472475123774),(1611,208915598581789),(1612,1135011021691650204),(1613,8449437547608159715461),(1614,131403989008559),(1615,8560329696077853819015),(1616,563012082606768169),(1617,77681785940469776760602760),(1618,101167016493119),(1619,950360688592978068),(1620,72846082459336082153635976),(1621,66497856797758229383905413),(1622,1080961229026295973),(1623,126458199531606),(1624,462801633332184016474497205829285567700998),(1625,8855337958878606925848),(1626,1139534415078768788),(1627,8892375604550803497161),(1628,70126220951341722898841734),(1629,1071984270167023814),(1630,77380587633865579531305157),(1631,2031703),(1632,1135033560404377661),(1633,1135017067729715261),(1634,29058646064),(1635,1130533264211607716),(1636,119989023840511190087385094),(1637,125355601207437),(1638,1121528813467541688),(1639,16711753897),(1640,3837377668280903565332),(1641,1026930674659958889),(1642,98966516506685),(1643,9445818456959444811983),(1644,1878069771674361916),(1645,1661896989560578108),(1646,92369245470760),(1647,98966315237428),(1648,1842030525804879918),(1649,9150553444994096554104),(1650,9335169515514481582200),(1651,7859209291242790887558),(1652,36558131129543863999969552932295352328),(1653,923348437818286213),(1654,2271892346101135253292025345753104),(1655,102762421323924269040902169),(1656,99136086640987943144554504),(1657,3579051200253008257049),(1658,1265562078530797588),(1659,3394583752915957219336),(1660,3394583752916225695752),(1661,968391031363379333),(1662,1080994217999302821),(1663,1049450876786745509),(1664,2150190453584585897409895756611588),(1665,13577880060690827116592),(1666,14228070484),(1667,633901773084911518939671339176),(1668,693309292636407484270724194324),(1669,106397573658627413702680644),(1670,8412697195593711812805),(1671,123314603042287727034376258),(1672,126459139055716),(1673,1585320401255964703),(1674,68916815457832183499653268),(1675,175929444237353),(1676,1657386792460812336),(1677,37783101282034714921214012),(1678,3023129),(1679,29058342920),(1680,68725651234847),(1681,1117018059497611305),(1682,14429437982),(1683,1585336894333083733),(1684,1139527817807437981),(1685,153937332346899),(1686,122408425186410819356295234),(1687,138553901154425),(1688,846776247694557221),(1689,1134993975838253151),(1690,9335097462319832539309),(1691,31434764813864688064708633),(1692,10671341654),(1693,8456421406),(1694,1153060607593251003),(1695,136353871233054),(1696,1117010913611677759),(1697,9187505472788638302376),(1698,9150553404306864480351),(1699,103908009779208),(1700,119688342092277903713206338),(1701,16644882519),(1702,17181909173),(1703,14362288214),(1704,7674777890300112208007),(1705,1139527817807634633),(1706,9445872508950931742893),(1707,1031442526463664276),(1708,9150589481488032718968),(1709,990909030104211589),(1710,136353871331448),(1711,572010484359102495),(1712,29058629680),(1713,66527433293872),(1714,119860593524862),(1715,62871559003799854209179781),(1716,1585329197751640141),(1717,153934379556871),(1718,1139548159443050557),(1719,111225344855152483168288847),(1720,118207298961534),(1721,13134644792564009181252),(1722,15301664868),(1723,1585335794821406800),(1724,208924121587765),(1725,12101951378659562012680),(1726,138552894521374),(1727,125358754791454),(1728,34088081891336),(1729,120960574963733),(1730,414377899525873672),(1731,10330991930677444190233),(1732,1261048030589820948),(1733,9334903781143616667750),(1734,138552894587004),(1735,16912449657),(1736,208915598762076),(1737,136904701452441),(1738,4686035998008135876639),(1739,70126147164364328548991125),(1740,175930249535519),(1741,208915598639163),(1742,436900846605934617),(1743,1288081173763186719),(1744,970634455147771775115824529414),(1745,163281637965872),(1746,1589840494832894014),(1747,25568968752),(1748,9335174030109158318237),(1749,3837138962656239230984),(1750,968389382498754719),(1751,8560226109437932347527),(1752,131955824656414),(1753,237501021913168),(1754,626461136084909589234153734276),(1755,1044949476249747589),(1756,70126110207823587592184006),(1757,138555311235258),(1758,851249056633888809),(1759,64382089111547529435299997),(1760,122060220809287),(1761,14227923028),(1762,15436775508),(1763,126454307217436),(1764,15436316700),(1765,1067478469435760772),(1766,175925887344657),(1767,1585320400517718047),(1768,1076488417469587590),(1769,68009936612167476147945634),(1770,14966915271),(1771,138555311210687),(1772,3088737),(1773,66498779297098099254927508),(1774,9445746397715132653728),(1775,139104932864184),(1776,9335178533710866424028),(1777,1139534415078654100),(1778,9445872513900143747292),(1779,5192923331761425261500518847054021),(1780,564556275180358766082282168468),(1781,15680241429891131244592),(1782,1044961020786016365),(1783,1711436585461653557),(1784,37782916828106975731023932),(1785,37783101295547712826540085),(1786,207264452165712),(1787,6789217058628868120709),(1788,756688859769675816),(1789,63778253305456582278062212),(1790,14093884491596093440062),(1791,34156213156237184021954608),(1792,1049447026616762533),(1793,828750302635262087),(1794,68915560935102388437680260),(1795,1585320400987488287),(1796,1062977070912282788),(1797,1153058409979617464),(1798,1121526065091354820),(1799,7859128219301800099880),(1800,1121523316177813639),(1801,1139547611097505976),(1802,136905171460325),(1803,8560329699926614810820),(1804,120960709206212),(1805,1031445275242807497),(1806,99136086640974748669124625),(1807,9445872506202488479932),(1808,118207768723582),(1809,8449437547608159789189),(1810,12544240884268099248148),(1811,13134590746619634556964),(1812,120960574963845),(1813,414377899525873684),(1814,436895897662758937),(1815,7268863942938726662278),(1816,153935184896025),(1817,12544222866020157857817),(1818,89464347790445215033270289),(1819,9445818456959444811977),(1820,990909029500035205),(1821,544997683828957251),(1822,76473450434700800018350225),(1823,8781695141208057831625),(1824,4462669916623847844076646281920645),(1825,13909313446075121041416),(1826,169330495365149),(1827,66525352976425),(1828,70126147164355531113824388),(1829,22079807592),(1830,1031441426750709908),(1831,8560329699926145007752),(1832,9335178530960543547549),(1833,13503584176538181550119),(1834,238048294379540),(1835,13134550210372281212969),(1836,2924853),(1837,9187325324955051303060),(1838,1139528917520588948),(1839,140754200355017),(1840,117112082899092),(1841,196266852524068),(1842,237502900961340),(1843,140754200436967),(1844,140754200355045),(1845,1013427027905642644),(1846,122060220809351),(1847,122060220833927),(1848,136905372795105),(1849,9335137996365948010660),(1850,574473397570472581674774593668),(1851,9445872500154972758173),(1852,117658348167263),(1853,9335137999112780685444),(1854,153936527040529),(1855,169334790389813),(1856,636377652609971868687901335700),(1857,1139528917520589001),(1858,1139527817807241369),(1859,1139528917520195737),(1860,8892375592454497796232),(1861,8560329692229227577479),(1862,9335178518314481852525),(1863,138003609215111),(1864,1153045214430617760),(1865,1031445275242733716),(1866,8449599694788474871961),(1867,120960574455955),(1868,77380144799411770892746909),(1869,1031441426146295955),(1870,1040457421158686884),(1871,1153060608667254995),(1872,13577312602188096593959),(1873,8781695141207319584934),(1874,140754199945369),(1875,1135039063399170237),(1876,136904701313193),(1877,2695489),(1878,13577312605488242360361),(1879,1711436585126035509),(1880,140754200436937),(1881,139104932995273),(1882,990910129816969369),(1883,62871706577752443885592712),(1884,72845344589573134576918664),(1885,187468410421256),(1886,8892362086054467592393),(1887,69521425950599287018160262),(1888,990910129817165977),(1889,1031445275377049801),(1890,1062977070777917636),(1891,70126147096801536703266948),(1892,8892375602350102446216),(1893,1031441426146336915),(1894,1884227),(1895,1139547611097530552),(1896,15436079171),(1897,10920940888539705516040),(1898,1139534415078768836),(1899,7859141737249454194841),(1900,1008928925903593630),(1901,1040455223679312073),(1902,136905372770488),(1903,169334790922293),(1904,1139547611097522360),(1905,136904567234713),(1906,99135754523020228232028167),(1907,9334867750697129189524),(1908,175930249560117),(1909,7859249834636969386117),(1910,238048428654640),(1911,136905372770457),(1912,563009333559541845),(1913,71335183677961894102401192),(1914,209461126332464),(1915,127008962560169),(1916,1121513417351659677),(1917,17614238560735380151456110419145769004),(1918,206716307120201),(1919,981897982155882520),(1920,1013429776953188487),(1921,76473413523137769741950997),(1922,1585320401322975249),(1923,508939745993367572),(1924,616563963369094323334083297414),(1925,981897982156111924),(1926,193520556818509),(1927,175930383761439),(1928,16712007849),(1929,1153060607592603709),(1930,139104932864153),(1931,9335178538108174434461),(1932,16711983273),(1933,1080990362929848399),(1934,436899197473169428),(1935,1121526065091354693),(1936,17181909145),(1937,139104932995241),(1938,12876304794493026664514),(1939,1008926177124515936),(1940,262470492037476332790507159556),(1941,99135754568063921825587268),(1942,7859258844035449143429),(1943,1884281),(1944,7822122094977765023765),(1945,954848886466486293),(1946,103915929854108),(1947,103366241099940),(1948,119687567288493311217205314),(1949,1031423832416788613),(1950,123155973701728),(1951,959366238378991749),(1952,8117526774614708363397),(1953,1071983720075411495),(1954,89464348029142593159110664),(1955,7859159753297432412313),(1956,828750302635253896),(1957,1261054628464893960),(1958,207259619721224),(1959,8486502191235465855176),(1960,111230030337156604477898832),(1961,1139534415213011140),(1962,11363649242107258052628),(1963,120960709206149),(1964,1139534415213011077),(1965,8892371098750475092164),(1966,1387177408263913492),(1967,1711436585126027349),(1968,89464347903039054343864345),(1969,77380587593330982452273328),(1970,1878047777884643353),(1971,32644834507269867032854596),(1972,139100368904345),(1973,1085497268072390852),(1974,32040297639337375192899590),(1975,1139510219982995480),(1976,1044962122311188615),(1977,1387137825308483604),(1978,119688268305299409180672066),(1979,9335047906772287815708),(1980,1783483730783207455),(1981,1139532208941039644),(1982,76473302878739515617616004),(1983,59244006547491298290204724),(1984,9298172442926567202940),(1985,1013429776953188478),(1986,1035947774888738918),(1987,101167217795220),(1988,981897982156013608),(1989,9445872513898734297293),(1990,1819512527668027438),(1991,8855247886883912065045),(1992,810733705034899477),(1993,8412399899736201928725),(1994,2150158270771006118243477641142318),(1995,563016480854622267),(1996,107599010140684363212816420),(1997,2150158270771006118244577152696351),(1998,125906699329705),(1999,9445872506202152607909),(2000,6678405983748827086872),(2001,702630817612669013),(2002,76471347307665227906228245),(2003,59848063728020279710761032),(2004,810729855536627764),(2005,9334881263145949888674),(2006,15089819494548301324294),(2007,1080990919531282601),(2008,13577375657532561621039),(2009,10773348932546904498180),(2010,99135754550044025355288644),(2011,72544109506583723806933158),(2012,9150287705672744869909),(2013,1035908187637710935),(2014,126455917830196),(2015,9187527986387922968628),(2016,136904567095465),(2017,13023910283276955811888),(2018,702645113209921557),(2019,702634118093643797),(2020,8264843990133075779605),(2021,37783101282028116575985681),(2022,80273342496855),(2023,87420973383806),(2024,1121497473627439191),(2025,15436070999),(2026,472948712273240629038416101524),(2027,1121497473627439204),(2028,8892375605650314879142),(2029,9150598491985956544632),(2030,382843353399721992),(2031,9150598490336890331256),(2032,9335137992517052792977),(2033,9335119980315284979874),(2034,3023169),(2035,37783101295547712826679364),(2036,24763678768),(2037,4564039868334647805547381726953524),(2038,13577312604388730724400),(2039,508946894228234257),(2040,5111761501465225093730987721425028),(2041,15680200880999730036744),(2042,1932099771653857353),(2043,8892375604549394178212),(2044,8855153311842969878640),(2045,70126184003803232857030790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751260,get4 s2751260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37b27fec68f1369 0x25026f6cbd906b6 0xe547944fff88d6 0xb7c3478fd09e53) (w 0x1fca800ccbf1fa3 0x269a085c1110216 0x146429e50038d1e 0x401e0288354a00b)) (q (w 0x2c14722ca651c89 0x47409187ec960b 0x402e3178a46a013 0x403626f84d1148d) (w 0x150a7f3c3611fcd 0xa1452c500f88ae 0x404e7b28718a023 0x19da80ac4710ab5))) (q (q (w 0x1d741a3501788da 0xa6e174829a8ebb 0x3f4a80cc14d02d9 0x68c101501b8d1e) (w 0x145c4ed501d8342 0x13b427e8940a03f 0x408e19a8dfca043 0x200a812c2fb02e9)) (q (w 0x29741124d619ac2 0x15042238396844b 0x1c844f587d5095e 0xe5e09886910e2e) (w 0x1a72257cf151335 0xd8453449eb85be 0x299c24b50278362 0x239a814c1b114cf)))) (q (q (q (w 0x287429d502b8bee 0x32260328c88943b 0x26a2816c4531921 0x1fda817c5c50ba2) (w 0x74c61d50318ffa 0x1c044645033871a 0x175c34c50358f6a 0x1b0c78f8494a06f)) (q (w 0x18f42c84f1f8992 0x40ee35186cea073 0x15e281ec631148d 0x274a7bec5751efa) (w 0x15e281fc9b10b4e 0x3a72820c37b0392 0x2322821c37b038a 0x98c547504594ba))) (q (q (w 0x41267db858ea08f 0x3d8a825c09f0155 0x4c3f04f6388ee 0xac2826c017001a) (w 0xe7481c48199032 0x2bae1b98aeaa073 0x8aa827c63d1ac9 0x1a644b650518c2a)) (q (w 0x38fe31e8e3ea0a7 0x2d420a5c14b0455 0x166c2b4505581ba 0x41662e88698a0af) (w 0x8e677982390aed 0x13d635184f50da1 0x1b6434c85c51fa5 0xe347b3505b8d1e))))) (q (q (q (q (w 0x417622085f71ecf 0x7ba82fd0271369 0x19e42ba8577175a 0x174430686d918f2) (w 0x3cac7728cb098f3 0xd842d7879114ea 0x416e82d8cbe9963 0x25c2704c5bd1c11)) (q (w 0x1fe432b50619cbe 0x299c0d889b4a0c7 0x1a4483089c094cf 0xa0455c50618d1e) (w 0x1dd481a89af1116 0x27c6b24ab98f6a 0x8f40b880a9029a 0x40d60c286210122))) (q (q (w 0x2cc05582610529 0x11bc049861f04c3 0x412a30fc185206a 0x2a0c11586490122) (w 0x11bc6b25035830a 0x9b413186430162 0x19e43528a87206a 0x61430f84f50da2)) (q (w 0xe5a131c5cb11ee 0x273c4ac84ad1cf2 0x187c1318fd28c3f 0x212c53384c909a6) (w 0xbec02a805700c2 0x25c478e8a9503d6 0x98e0d885a90502 0x187e4398d931fa5)))) (q (q (q (w 0x26d44d3897104c6 0x98e36d86ab16ce 0x98a533c06103d5 0x2f044d342638d1e) (w 0x416c131868f1572 0x25c2131d0610db6 0x402a30fc0dd0c3e 0x24f41a44ab98c62)) (q (w 0x98c347861e8693 0x1a947f14263978a 0x98c81b89708c3f 0x19642108ae49783) (w 0x15c3fe87031fba 0x4c41cb871d0002 0x25642b08e150c4e 0x3f4c4d38f1d139e))) (q (q (w 0x132414086d10bee 0x64d3905509a6 0x1ae42ba835b172d 0x25c42eb80010cf2) (w 0xa0436d8aa905f6 0x52a000c6ab16ce 0x52e368861b0676 0x1ff41a5825b0cb1)) (q (w 0x12643da87b10eea 0x19e435c857506b6 0x1d34305824d0296 0x2a2c26484d30a72) (w 0x145473c87ad112e 0xc1417e8001060e 0x12b478e8aa905f6 0x23dc36d89a70ac2)))))) (q (q (q (q (q (w 0x2d9c14089cf12b2 0x64b885d70d56 0x21ca12dc5f70cb1 0x25c400083979dc6) (w 0x1b2a000c2631782 0x25c2210c6190a12 0x98c00080dd072e 0x189c2c14001922a)) (q (w 0x24c4347800084c7 0x19c3bb40018d1e 0x1426734905e872f 0x1cd40ec4aa99fa6) (w 0x2bfc0fb8ea100b6 0x6c4658873f1002 0x34407189b5139e 0x11442da80dd10b2))) (q (q (w 0x39a42bf87358502 0x245455489d71fa6 0x2b96207894e9553 0x11cc3c58c891095) (w 0x1a8c17d8d65127a 0x156c12489b518e6 0x6447488e690316 0x38443988970a02)) (q (w 0x269c28480c701ba 0x16d455483b1095a 0x6442ad450993ae 0x1b3c30f86d29553) (w 0x14247e9461f95e2 0x2b9657286ca8a13 0x24a2284c5091229 0xe147be4b978bee)))) (q (q (q (w 0x29660338a589783 0x2e4630d8f9f1721 0x2702284c68f0a11 0xe341c981d31876) (w 0x32261408b811852 0x60c36280f31955 0x22ec7068f7d0af2 0x126478f8e0706b6)) (q (w 0x1fe44008a1b0fa2 0x157470a86271d5a 0x269c3558b670b7e 0x32244398fd30db6) (w 0x225c2da9027136a 0x1aac5b384511812 0x66a0c1c6db134e 0x134c2658ee51e56))) (q (q (w 0x16c5a3419b8926 0x1454287836306ba 0x1f440cd84950a76 0x1fec4008a1b157a) (w 0x34422885b50ff2 0x15fc70a87348337 0x66c3fb86271fa6 0x273c2da82810306)) (q (w 0x1aac5b389a712b2 0x60e284868f0db6 0x2f120cdc2771f19 0x482d89310306) (w 0x60e58d8cf08003 0x21aec5010c3d 0x1ccc7bc40018d1e 0x89438c43638662))))) (q (q (q (q (w 0x1b16513834c8a13 0xd12399c0f3170d 0xa6479f47359532 0x2c6e14c8f3a944f) (w 0x40e25a3c5d31fed 0x166c5794b878b8e 0x99636e826495e7 0x38fa604c6dd1ec5)) (q (w 0xd3c1b64c898b8e 0xdb63558f7e869f 0x3f5247acc0911e9 0x34642164c099f0e) (w 0x52e578814a885b 0x86445e8123067d 0x2c046258d430fe6 0x312e16d832315f6))) (q (q (w 0x312c3f980511c21 0x312e16d8b0115f6 0x32c616d8c5712e1 0x269a68cc06703d5) (w 0x34644398f1514da 0x26d44eb88970502 0x2d6416d8b430352 0xcac77687b49a33)) (q (w 0x362c63982d50932 0xa0417d82990afe 0xb6c7708d1913ae 0x150a68cc3b11896) (w 0x135c22886270452 0x269c2da82811c2a 0x305c36d8b67112e 0x312c3558d190b7e)))) (q (q (q (w 0x8a60008cb1122a 0x315a625c6db1cbd 0x17747674cb185ce 0x8a61148fd29a33) (w 0x26ea6c5c2fb14b1 0x8a2703c5b50b46 0x158c5a542298d1e 0x1c6450d849914ba)) (q (w 0x8a67e882288ac7 0x2d2e4b88a4110e5 0x1b3c36986a520a1 0x18c09b4e3f95e2) (w 0x25c42eb89b49d43 0x8a61148cbe9dc7 0x195a772cac10695 0x117c0064eed846a))) (q (q (w 0x2e4c2ba4f1d88d6 0x2ac43478fa49727 0x1846c04f1f85b6 0x8a478f80009e57) (w 0x3cee34789c09e3f 0x3cfe78f8d932035 0x406a7b1c93d0e71 0x2c6c4da4ee19dc2)) (q (w 0x275c7b78fc714da 0x1a3c7b4812d12e2 0x480182e11dc2 0x32fc78f8f3f0452) (w 0x3b8602a83d88453 0x21e642980d710f1 0x377a0c1c18303ed 0x2dd442e4f3f85ce))))))) (q (q (q (q (q (q (w 0x8a479f8f1e96eb 0x18c441140018002 0x60008cbe8453 0x278fc6d91ccd) (w 0x9dc3a64001a002 0x29ba7b4c27d1e7f 0x8aa537c84d1f42 0xd6269ecacd1a7a)) (q (w 0x3dbe0098017001a 0x3eba7bfc6790d9d 0x16bc491426b84d6 0x45e34f8791f2) (w 0x2dc65b881309f3f 0x1d2a7d2c9b50362 0xc14114cac10452 0x1a3c7d24faf85fa))) (q (q (w 0x3ebe0cd8fae9f4b 0x3e965dc8fa51789 0x19c7e3c1b103d5 0x1db27e8c5a90502) (w 0x28c40fb4fd5a08a 0x16a482290629fc7 0x260462589749fef 0x40d636d8698a017)) (q (w 0x414a81cc9d31342 0x762825c9610db6 0x95c3a187310082 0x253a020c2fd060a) (w 0x3e9455841d98d46 0x1b0c01b8dda8e63 0x1a642ba8f7d0486 0x2f1c4a7c3771556)))) (q (q (q (w 0x376e2df855d0002 0xa045c090331851 0x376c78f8bbd17e2 0x15744a7900a9bb7) (w 0xe346bd4fa58b7e 0x1e3c61d85791af7 0x7ac38e81d30352 0x16fc2ae81371852)) (q (w 0x40e414085b500ce 0x376c7d2904b1e3e 0x32fc39885bf0002 0x1502398cab1178a) (w 0x122452a4ddb9f86 0x132458a4fa581de 0x19c22887769f87 0x40ce01b84aaa017))) (q (q (w 0x4da81cc38317a2 0x19c2db836786ce 0x1cc63458730a097 0xd2a828c1e30455) (w 0x66e56083470336 0x414e27684fd12f9 0x41562ae85c11555 0x32fa10bc2170671)) (q (w 0x250219cc73102fa 0x8aa398c4f10a06 0xcd4589425f84be 0x11547f9871ca0bf) (w 0xcf27f9cea100c6 0x418628384f10a06 0x2212831c27d1581 0x284a832c4f90a02))))) (q (q (q (q (w 0x83a509c35906aa 0x418c1a6420f84d6 0x102c1c3426b868e 0x9ac1068f8ca0c7) (w 0x3bc42d419b8336 0x41a60778952a0cf 0xc14158822d0699 0x41ae3218592845b)) (q (w 0x2954255895713f1 0x64c71e49578a0e 0x4c00b83529c7b 0x41b61c1837d07ee) (w 0x343400b83570951 0x34361fb8013001a 0xf041df835f1e51 0x1641ca87029e53))) (q (q (w 0x1c0e3768da0872b 0x1c4605187110fa9 0x37d26d0c1d31855 0x256a6facefd08a2) (w 0x7da837c6db1cd2 0x1cf43b982a5854a 0xa0409a871d0e3e 0x25ac2d48962a0e3)) (q (w 0xfdc1aa507396b2 0xde41b88489090e 0xf7c252839d074a 0xd5a83ac5cb07ba) (w 0x12242c780490346 0x12ac01783c70cfe 0xf1e2e59075094a 0xd5a837cf1f20dd)))) (q (q (q (w 0x19fc24483c31ee2 0x12ac25283c706f2 0xcbc3f543c38b96 0x41c21e3c34d068e) (w 0xa92838c0670b6a 0x2452152c7750e82 0xf0c4b8817d20e2 0x23dc06a88970a0e)) (q (w 0x3c7c4eb43c3818e 0x1a3c19c8cbf0786 0x376458a43399f3e 0xce449843c39dfa) (w 0x1c4c07250758d1e 0x2ac2072c8590dd2 0xa0436246e9a0ea 0xa1441846c588a2))) (q (q (w 0x26405547138502 0x1e8e3a687a2a0eb 0x19ec83bc3871da9 0x16fc2ad818b11a6) (w 0x1b6c62580fb0276 0x41bc6ef903509f2 0x2a84158413b9e3e 0x3aa2550c1f70317)) (q (w 0x4ec801507985d2 0x400e37484ad197e 0xddc2e98ec51c99 0x121c2514ec58c1a) (w 0x3ac3ff507b89e2 0x41fe01081b8a0fb 0x25b259cc7211671 0x23f2840c84700c6)))))) (q (q (q (q (q (w 0x8ec33950838e02 0x41c25450858c2a 0x5c006801306ae 0x421e30c906d07ee) (w 0x22ec43981bd12e1 0x206640c8136837b 0x2e7a844c30701aa 0x2f941df508b85d2)) (q (w 0x423633d84a297cb 0x15aa72cce590561 0x6ce2d781b306ca 0x41da847c46107b9) (w 0x154283bc4f91c52 0x2e4083509188be 0x42560d89088a127 0x3b5284bc67b20ed))) (q (q (w 0x387c3678dcb0cf6 0x426e15d81052133 0x427662c8a9103ed 0x425a84dc4f92135) (w 0x427e27c8ae511a6 0x41ea2b7c4f90add 0x3b5265ec6a3197a 0x13e483690871d3e)) (q (w 0x421e1fb83569d3f 0x2f9c33d84210026 0x41b474f8ed51f4a 0x167c4b24e9f89f2) (w 0x34f2703ce0712d6 0x136c2a14d3d9aaa 0xd2a850c44b1aab 0x19476950a384e6)))) (q (q (q (w 0x428e19990a29da7 0xa52852c28b0455 0x423436742958476 0x1c2638488c2a11b) (w 0xf6a853c68d1335 0x113c6aa50a9873e 0x3c9679284e69aab 0x2f6a069c05d01a5)) (q (w 0x9e41a650ab80ba 0x3b1c251430b8616 0x42be07b84aaa15b 0x15ec2be855d0bcd) (w 0x7dc1ad85f70352 0xa0c0328c910cba 0x91411545e78762 0x324633f857a848b))) (q (q (w 0x343a858c68712e1 0x42ce2a0853d099e 0x41f219bc3370dad 0x17b47a8507d81f6) (w 0x376434a4f518bd6 0x19542038f249bb3 0x1ff440787d10a86 0xddc1ec50b5901a)) (q (w 0x176c12e50b78bb6 0x42e62ed8aaa84bb 0x25c27e7c11d1f9d 0x102c2ba50bb8b62) (w 0x275a23fc47f081e 0x341ab50bba176 0x27042d08970a17b 0x2ee05d81068b43))))) (q (q (q (q (w 0x3b1a5abc39316ad 0x12c1ea50bf81f6 0x1a3443950c187be 0x43160828814a187) (w 0x431e230846d0019 0x2432864c0d90de9 0x7ec1ef490d8326 0x38d61418e34a197)) (q (w 0x239e49e8d6d11cd 0x33f63688cfd058d 0x34f26b6c4150da1 0x269a69ec2270446) (w 0xe0c2bd50cd8d0e 0x1a3448a50cf8392 0xa1c379874ea1a3 0x435634689a6a1a7))) (q (q (w 0x1a344ed50d79336 0x436e3468970a1b3 0x1144140856519e1 0x2d644da89d70acb) (w 0x2d663fe878f0e7a 0x1ff43c7873d0ac9 0xbec2648d068acb 0x1dc43e7834d162a)) (q (w 0xb6c4eb828116b2 0x2454374887300ce 0x406c82d8cbf12e2 0xc1c51b4b59934e) (w 0x225c07b89569a0f 0x24544eb82811a0e 0x2d647528931136a 0x255e347905b197e)))) (q (q (q (w 0x1a0c6408e610ec9 0x1d9607e82c91cb6 0x12ac3418e011dad 0x1d9419086c7141a) (w 0x1a7c8018b5981fa 0xb8465f89572036 0x2b345bc4e5b997e 0xb544558f3d03c6)) (q (w 0xa646c0832b066a 0x1ba4431806705b6 0x269c4d082811cb6 0x406c46c8961120a) (w 0x3f3272dccbf20b6 0x2b345698b7901e2 0x22f44e882d503c6 0x274637482db0532))) (q (q (w 0x1a0c728841519f9 0xc8c69484ab0cf6 0x2742569c5070206 0x36024e8d01b0656) (w 0x2d9c439828100ce 0x27445f88bc50d1e 0x31b43fb49d18d56 0x1e2c3fc8afd0776)) (q (w 0x239a57ec4510e72 0x24c41408afd0fae 0xd6c3478b67136a 0x3a14255867b0cfe) (w 0x1aac28380f715a6 0xb9c5ac8a6291cf 0xa04683893095a7 0x2bf65b389b5112e)))))))) (q (q (q (q (q (q (q (w 0x41f409e80711ff1 0x2bf20c4c1890222 0x1aac83988e70d1e 0x2744569901b178a) (w 0x32fc4ab905b1cb6 0x4ec37448e797e2 0x1b6c6ef906f2136 0x4ee473901b095a)) (q (w 0x32fa473d09b12b5 0xb5c10149578276 0x270c2288f5093a3 0x2d661848b3e95fb) (w 0xa595c0dd1655 0x326a5e2c2db1892 0x5c3e14bf1820a 0x4da636c013001a))) (q (q (w 0x26aa67ec721054a 0x121425b4d29a04e 0x396e18489269b03 0x173479ec68d136d) (w 0x3fe634389c69ea3 0x2952694cd29124d 0x25ec4479003890a 0x416e06380dd01aa)) (q (w 0x13247bd8bab12f5 0x14dc1cd85511b02 0x273a5d5c4650dba 0x34a4485506f8d0e) (w 0x3c8c5be8d4d0ba2 0x41bc4e34d298dba 0x13e44bd80d71a52 0x263408d88691ef6)))) (q (q (q (w 0x2eac2a889670a6e 0x1b744c6811b10d2 0x416c7fb4bab88ca 0x242c4d589270502) (w 0x1b6c66790371a9a 0x17b42f58687138e 0x347c4014d2990d2 0x242c03382810cae)) (q (w 0x1b6c34c89eb0b2a 0x259c7fc85ed0bd6 0x21a45d589c31a52 0x2eae4c689cf0236) (w 0xe6c0908db70f85 0x18f465d4d1f8252 0x347c2e58f3c9977 0x1bfc4934d1f88be))) (q (q (w 0x34a62a88d4d0992 0x2d3458f81c91355 0x206c06389271466 0x17ac35789e30dfe) (w 0x64c7f7884093c7 0x34a436f89c30aa6 0x3f2c2df89aa9467 0x10d442089c30b16)) (q (w 0x223c519846708ca 0xcd44f184c909c2 0x49c09488b10f86 0x360425b897b0cfe) (w 0x48434689b7074e 0x271c4e58d1f12ce 0x46c4348bab0d0e 0x396a420c98d139e))))) (q (q (q (q (w 0x2cfa4f1c2fb16f2 0x272c2f589e3066a 0x1f0a519c1271162 0x4845198bab8252) (w 0x347e0908baa9467 0x3fe2694c1271161 0x28ce4c689cf1466 0x396e27684fd18d9)) (q (w 0x19ec2458f8b18d9 0x259c0338be498db 0x31b425b838d0792 0x1a6448584410b2a) (w 0x377c36d82df0aa2 0x28cc72d906f138e 0x263408d88691082 0x411429989aa8793))) (q (q (w 0x1b5c14088271386 0x249c19a882320b6 0x377c16f82db1216 0x396c34389c70bda) (w 0x28ce19a8b589083 0x272c2f58d4d124e 0x29245d54b599082 0xc3c4f18927111e)) (q (w 0xb7c7878bd905f6 0x209c485877513da 0x208c36b82811056 0x17ac36f89c3066a) (w 0x21044e58b590bda 0x149c4588ff910d2 0x46c1e4850d0a52 0x3c3a1e4c98d139e)))) (q (q (q (w 0x20ac3ba87211b0e 0x72428f83350dae 0x17b40938d1f1162 0x21064ce88690532) (w 0x25ec44783611c59 0xa6468f89e71602 0x26ac001890b05ae 0x21a44c6899d1082)) (q (w 0x147c778897a9083 0x49c68f88b113ce 0x17ac001890b05ae 0x3d024f1c299131a) (w 0x25ec26484850706 0x22c428f8ef113e2 0x278c2f581271a3e 0x26344ce88411396))) (q (q (w 0x333c485484190d2 0x21044b38ff9178a 0x1eaa420c99d10d2 0x1f0c2868e290992) (w 0x12140908129096e 0x1f0e19a86d68f57 0xecc50d849b0a65 0x1ddc4e587191386)) (q (w 0x17ac77881372016 0x37481389ab00ce 0xece4e389271216 0xecc24dc51f1a51) (w 0x242c03387ab12f6 0xb7c7a8869e8767 0xece4e383b31163 0x132426a85331395)))))) (q (q (q (q (q (w 0x1e3c5a489c3092e 0x4dc38c871d1436 0x25ec06e90271356 0x22c448580670f56) (w 0xece4e389270766 0x14cc0338b851385 0x3c7c4e147ab9216 0x1f344db8abd1692)) (q (w 0x1eac264853d0d1a 0x1eae1c68f191216 0x3bc1a983a91e79 0x12145268e290946) (w 0x1374264897b111e 0x272c447c9f11de2 0x1eae47285eb0f56 0x17ae47285eb111d))) (q (q (w 0x169c2a08b5f15f9 0x26dc78f89c308a2 0x26ac2f589cb0d1a 0xecc4b3849b0f56) (w 0x4c21d9c9c712ce 0x564714449b81ba 0x193c0938d1f0876 0x34a20acc48505fe)) (q (w 0x3c7c4e182810b06 0x5644bd8b0f1396 0x333c485868d136e 0x249c83789c70766) (w 0x21a41e4899d1082 0x17b44c689cf0236 0xf262e5858a82b3 0xeba2f5c5f91de1)))) (q (q (q (w 0xac1f983f50242 0xf541ef850b0096 0x19fc3348e4d0946 0x2aac5a3857d034e) (w 0x142a025c37720aa 0x19fc24385750c1e 0x1eae1bb8e4d0956 0xfac236864b0ce1)) (q (w 0xdc84946718432 0xd52025c7ab0096 0xb8402548418172 0xddc2be869f057a) (w 0x2752025c6df0f56 0x128a3d5c9a50dbe 0x341a434c4ab217e 0x27b435b488f8502))) (q (q (w 0x22e204808a9163 0x346a204c68d12f1 0x2b8c3e549e389ba 0x25e24f3c5f90a82) (w 0x16a432b49f18d22 0x1d541554b598bf2 0x2d7e2d4856c8eab 0x304179816902a1)) (q (w 0x12020a8c6cf0302 0x5a61f783f31102 0x5a423b8e1b15c9 0x29f20b4c4ed0d46) (w 0x121c0b4415182a2 0x29f2440c98102d3 0x220400089930302 0x13b42aa818d0aa2))))) (q (q (q (q (w 0x12043338b7c9103 0x2e167f286588903 0x2eae23b903715c9 0x1b2c1f783f30902) (w 0x2204240c6a309da 0x13b42aa818d0aa2 0x13b40c085549103 0x2f1453e8d4e978b)) (q (w 0x542440c8810d16 0x29f627685550d46 0x2f1653e80011a9d 0x1202636c2d10b19) (w 0x1dd4787448188fa 0x167431486551006 0x2644734898b132e 0x17dc12384810c42))) (q (q (w 0x257c36786cb05f6 0xfbc53e89931152 0x13b42a884410d46 0x12065e280011102) (w 0x12045d581511325 0x13b42a885550d46 0x25ca0a8cbc50002 0x5a60b484818d16)) (q (w 0x13b42a88555032a 0x59a310ca7d02a2 0x32d448f84c70636 0x13b4351868b090e) (w 0x220435186cf1a0a 0x54453e84ed0aaa 0x38a405d84c69757 0xa8c2408487196a)))) (q (q (q (w 0x18840b481931756 0x13b42aa85510d46 0x59a05dca7d02a2 0x121c65a84c705e6) (w 0x27c20b3c4ed0d46 0x1a643338ae51cd2 0x25cc4c086cb0aa2 0x29f405d86cf02ce)) (q (w 0x220427685550d46 0x1a2c6a740bb82a2 0x6940d3868482a3 0x2474000891e82cf) (w 0xbce1cd84b682d3 0x12147ac81071969 0x131e29390908903 0x18862bb82411de5))) (q (q (w 0xd5a179c52705e5 0xbcc09481211b6e 0x3182333c45f0736 0x4142440ca1b208a) (w 0x27c62ae85930346 0x3d6a53ec5271bb9 0x2fdc7c283530e2a 0x2b960098017001a)) (q (w 0x25f25d5c00111a1 0x12da5e2cac70002 0x4c1d64d1f8cfe 0xd4c7a94d298862) (w 0x25f4009801707ee 0x156210fc473043e 0x149405d45598a4e 0x25f603380b68177))))))) (q (q (q (q (q (q (w 0x4a46c3c12106a5 0x9e418689b89bbb 0x38b637386d29373 0x396e2ae85bf0b15) (w 0x1f6419807d1235 0x3cf683684f70945 0x33b27a0c6831cc1 0x12da676c27504ee)) (q (w 0x67a7a8c35506ae 0x11542f3419f831a 0x3dee18381468bcf 0x15e27c5c3071529) (w 0x252c4c14fef8b7e 0x261408d8bc89fef 0x414618481469ff3 0x368c0fb505b914e))) (q (q (w 0x26126d1c27f00ca 0xc241a2505ba0b6 0xe4e1c98c00a0df 0x246c47c8f871165) (w 0x163a600c91d1676 0xe847c3c1a3034e 0x1b7c733507d91aa 0x39262e88e48a123)) (q (w 0x164a84dc6291025 0x23da85fc1a70346 0x437608d88d50d1e 0x3ede2df8fb71875) (w 0x382286fd0dd10a5 0x1a1c47b50e18c1a 0x439634387f2a1c7 0x69c0d180111971)))) (q (q (q (w 0x3ed62008fb49973 0x439e0d381a10aed 0xfda874c6190af5 0x34466450eb8916) (w 0x6842e98aaa9993 0x285c54b50ed834e 0x2a5e2868dc0942f 0x1aa41f984c31e9d)) (q (w 0xbec18487089b83 0x69c0d08c18a1df 0x3fa67f487f69833 0x43c62bb8c190c45) (w 0x2d24755ceab0695 0x1b5447b4b498502 0x23944638b44a1e7 0x195413e840711ee))) (q (q (w 0x37d422890f30fee 0x1a5440687fd0786 0x5400589530b62 0x35bc52346558022) (w 0x231c7cb84d90d5a 0x1ff425d89f311ca 0xd2c13b827d101a 0x9f634a88110eea)) (q (w 0x1e5c7c68f371185 0xbec47288c70342 0x1fde28d88f68d5b 0x189c85f909b11ed) (w 0x134c7da90b5071a 0x9f43fb86ad09b6 0xd2c1408277117e 0x203c25d87750f22))))) (q (q (q (q (w 0x1a546fa83c31022 0x2c00a85b113e6 0x114447288c70022 0xe9c8758db484fb) (w 0x4400580150b26 0x23da356c1a70346 0x49c44d47f78a2e 0x201447b851f118f)) (q (w 0x4400a800b0fee 0xe345a487c68fef 0x542c685930b9a 0x69c0d180110016) (w 0x1b5c47b48e5a1be 0x23da472c8e50c4e 0x27ec47288131bfa 0x543fb85410f92))) (q (q (w 0x23bc22880110016 0xcd4463427d84fa 0x9f4472c8f70fef 0x159438e81349adf) (w 0x16fc3e387d300ce 0x35bc65c8f090b2a 0x44005801511c2 0x437c1d881a70346)) (q (w 0x1956348827d0caa 0x2c32a88e51009 0x9f613e8011002a 0x43c209dc13b1755) (w 0x19560d381a10436 0x23964618ab5058d 0x59c5d5c3f30d51 0x35be24282271e9e)))) (q (q (q (w 0x254a6dac0dd204d 0x540058f37a1c6 0x3b9c4614f4f8022 0x69406380dd10f2) (w 0x204a43cc12d0342 0x1a3447b4ee78d12 0x19562eb86549f2f 0x81c80e807f052d)) (q (w 0xa5e61386b080ff 0x6da7cbcf971025 0x2abc7a741b794ba 0x68410d807e9f6b) (w 0x7aa03fc2210346 0x1ba483e501d8502 0x2e24461509b8b96 0x42d60d082fb0612))) (q (q (w 0x22fc2f182df00fd 0x1f4c47990b51942 0x9f44668f4f0caa 0x4400580150c9a) (w 0x172c7da909a80ff 0x4b47a7827d119a 0x44005807f1f2e 0x1aa203fd0df002a)) (q (w 0x59c1138d6f0a4a 0x1934824427d890a 0x195611081a70346 0x2ad4468836118a1) (w 0x69417d830f058e 0x437c03380110342 0x230c47b87f7064e 0xc9e14085f91296)))))) (q (q (q (q (q (w 0x437c1b08eab165d 0x5ac2ad48bf8502 0x427c0838c51975a 0x1f9c72e8f5311ce) (w 0x13f447b87f7117e 0x23cc6ef86db0d5a 0x4b41c68dd1064e 0x172c3f0859521be)) (q (w 0x1f4c32a85cd0f8e 0x88403f88d91f6e 0x5432681a3034e 0x1eb2193c0110016) (w 0x154446884c910f2 0x192454185271b02 0x164c86f86db0442 0x230a356c1a3034e))) (q (q (w 0xd123d6c94b1a9a 0x1a5c47b90ef0fee 0x2d6440187750f5a 0x164c31386ad11e6) (w 0x17343e38281064e 0x19347db87d30caa 0x236411081a70346 0x44005801500fe)) (q (w 0x30845038b58864f 0x1a5c3e390ef0502 0x313c4798f870b9a 0x2364110864d0db6) (w 0x44005801500fe 0x1eb43e346558c4e 0x8847db87d30caa 0x5432681a3034e)))) (q (q (q (w 0x3c22356c0110016 0x195419386ad1432 0x69c1108fb70fa6 0x2c00a864d0346) (w 0x3c2409d46558022 0x3edc32a88f31896 0x69c0d180110c9a 0x235403f88d90442)) (q (w 0x1aa40b3407f864e 0x89c00a8491091e 0xb1408183288cab 0x6840d2821b0e12) (w 0x1f9c16d88c3044e 0x23cc4a588c30caa 0x1f4c09d87c707e6 0x16fc2e585cd0756))) (q (q (w 0x235403f858d0b26 0x540d381a3064e 0x195a03fc0110016 0x17e42cb862919b6) (w 0x69e34688128277 0xbec184830f11c9 0x86e0d08011034a 0x3e5a193c0d514b1)) (q (w 0x44005801500fe 0x156c0b5909880ff 0x13e44ad909f020e 0x149427585548cab) (w 0x1c2634589528d5b 0x31323d6c2850699 0x1fc79b47f789f6 0x1fe00a800b0022))))) (q (q (q (q (w 0x254a43cc68712a5 0x134435948bfa1ca 0x1f848398da091a3 0x1cec1e48e5b0b26) (w 0x208c3b788130c4e 0x1934140834b0d1a 0x235603f835506b2 0x69c472c5cd1425)) (q (w 0x12dc28688d50f8e 0xd5c1aa88a3066a 0x22fc09387f300fe 0x69c08d8efe834f) (w 0x1fc1fa83f107da 0x33406d86f4834f 0x162c133864891ab 0x19c7a548e78b1e))) (q (q (w 0x69c3458ac6940f 0x1fc1fa83ed07e2 0x28662eb8ac89427 0x1f4a626c4fb0945) (w 0x2f143f68a191296 0x69c1a983590c9a 0x1fc1fa83ed07e2 0x6c46138c0a9adf)) (q (w 0x19343558a190fa6 0x129c06383ed06b2 0xd4c1ab84a30992 0x3df2613cd6f00fe) (w 0x6444784030bae 0x128c61387ed0a0e 0xd5c1a983591ade 0xfb41f881e90546)))) (q (q (q (w 0x2b1c384807f07ea 0xfc41fa904d034e 0x254a00cc07f07da 0x1a44563488f9426) (w 0xfb41f883f5034e 0xd547d38c2780fe 0x643e38d6f80fe 0x137455a84a88033)) (q (w 0x294c3424da18992 0x286416d829914a7 0xd643268a131282 0xfd4826835706a6) (w 0x216c03f83ed07e2 0x284e3558d6f0032 0x204c50cc68d0fe5 0xa6435d8d4c9adf))) (q (q (w 0x1a2c5e289410946 0xd4c1ac8a130fda 0xfd40d38ac706ae 0x216c03f83ed07e2) (w 0x1fc47240198032 0xfc40d38ac71f76 0x1aee03f83f507da 0x375c354822303cd)) (q (w 0x15fc16d82990d0a 0x31c452941e786b2 0x79c40982db0532 0xd5c35d83591daa) (w 0x79e03f83f506a6 0x88c64e89f10399 0x2ad477c8dbf16f6 0xcf614c82db067a))))))))) (q (q (q (q (q (q (q (q (w 0x142c58a8bf50951 0x23960ab86ab1b42 0x27c64ab85bf11cd 0xcf44f888e50fd9) (w 0xec41aa83590c9a 0x205435d87c700ce 0x641a983571902 0x79c79381a7158e)) (q (w 0x1fc1fa83ed07e2 0xfc40d38ac71f76 0x79e03f83f507da 0x1e9a19ecc271025) (w 0xcf447386a90b7e 0x193416d82990d0a 0x1aec1ab835506b2 0xfd40d381e7178a))) (q (q (w 0x79e03f83f107da 0x1f1a19ecb9516d9 0x43f6894b2002 0xfb41f881a7158e) (w 0x79c42d807f07ea 0x100c2df8ac88f4f 0x193461388130f4e 0x2b1c000835306b2)) (q (w 0xfd41f683f1034e 0x252c3f6440380fe 0x239c2df87d312ae 0x19343f9868d1026) (w 0x216c1d8835506b2 0x1f1c20187e703ce 0xfc40d38ac70d76 0x6403f83f507da)))) (q (q (q (w 0x14947364019911e 0xae45eb857a8807 0x1e9e52889928d77 0xf62447c0dd17c5) (w 0x90c20781cb005a 0x35b2472cac90aea 0x129a4f8c6790826 0x45c4024a1381f6)) (q (w 0x3f41614a51821a 0x2ad6034907494a7 0x1774771894b13ad 0x1a444cb4b958762) (w 0xe6c5f1c9c117af 0x13ac27b8d65073a 0x1adc5078d1697eb 0xe746dc4c27861e))) (q (q (w 0x33fc2534d6d8b96 0x36861648cff9cc2 0x256a6e8c4d513b9 0x379c34c456f8ade) (w 0x12ac4fc867b082a 0x1af4161495b894a 0x38844cb467d8cfa 0xe4a35ec1c10002)) (q (w 0x27044b8810b1cf2 0x298c4d38ea90bc6 0x1a2c4ed8ddf16ce 0x1af44c28ec1132e) (w 0x70417186ab0d8e 0x27e62f18a628d7b 0x27e43b286bd1d49 0x10fa35ec2e70386))))) (q (q (q (q (w 0x3884085804d0112 0xf1427880130c8e 0x38bc7a08cb1079e 0x90c5bd8ad30da2) (w 0xec2b982190642 0x1b645318e811c02 0x377c35e8ea50cfa 0x153c372408985ce)) (q (w 0x28346d085dd0217 0x3d1c52986830d3e 0xc86752808905ce 0x265c1e2c7631fa5) (w 0xec2a78c8b0dca 0x2241738e0518b6 0xf3e19082b51d4a 0x1fcc2e8810b1c05))) (q (q (w 0x1a7a085c4890d3e 0x42c640843f9c02 0x22417383cf0392 0x42e190823f1d4a) (w 0x8fc085843f0955 0x212a085c2e70642 0x1b9446d8321832a 0x15a43eb87f90d3a)) (q (w 0x275c4b8813d0bf2 0x16542ef85e303fe 0x42c0e189b514c6 0x2914173808913ba) (w 0x22649889850352 0x1bf4085c48517ad 0xb9475489c10bc6 0x2f5a0ffc2e50d3e)))) (q (q (q (w 0x1fcc75489c10252 0x70417281ff01e2 0x276c49889850386 0x1c7419d87a483ff) (w 0x1c09a84ad0256 0x16bc0e680030012 0x8fc0d488f70ac2 0x245403382b50572)) (q (w 0xa843f943cf90e6 0x8ac60482f5117a 0x157470a8c9d1b7e 0x8fc1e789b50392) (w 0x23dc62b8971056a 0xad64ed82b9057e 0x16d468b8281131d 0xad44d38c3513ae))) (q (q (w 0x25c403382fb0352 0x21cc4ed82b918ae 0x42c25342b5922a 0x8fc15c82bf087e) (w 0xad64ed82b51382 0x150a15ccba303ed 0xe9c65d42bf89b2 0x10fe16d8930879f)) (q (w 0x402a323c7631381 0x275c0638e6f0a1a 0x17446d08ee30fe6 0x12142b081c91892) (w 0x292c4cb80030d3e 0x1af6033901c8cfb 0x175c6a18fcf186d 0x245435e86d192e2)))))) (q (q (q (q (q (w 0x1af62ca89db16f2 0x191c2ee8fcf0379 0x31c45e86bd13ae 0x2de434f82c30fe6) (w 0x21cc0d4867d0532 0xad421f8a4b122a 0x276c498808903fe 0x19c36841bd930a)) (q (w 0xd2c3b7873b03ee 0x2de43f988bd0656 0x275c1408595122a 0x2454525869d0dbe) (w 0x269c55781a905b6 0x21cc0ff82b5037a 0x26144ed89310112 0x16d418488f08113))) (q (q (w 0x1b6c4eb89dd0502 0xa0455041bd8dbe 0x17444ee89d70612 0x7fe34c8e1f0b2a) (w 0xa042da83091541 0x1b7c36d89d713ba 0x72c121823f03fe 0x6a40638037039e)) (q (w 0x6f20ffc9150546 0x15cc0e741bd80ce 0x422444b42b58076 0x1a6415a84ab09f6) (w 0x6a403381ff037a 0x73a0dec9150546 0x7fe2558e930076 0x175c1bb8ec71c35)))) (q (q (q (w 0x7fe0ff8037039e 0xf546db8377039d 0x3e0c48a8b9517ea 0x7fc27c89dd09d6) (w 0xa8c43981bd12e2 0x3b8c54a8b66837b 0xec434f869d172a 0x10fe68b8b66856b)) (q (w 0x3ac47718a9513ad 0x22a2b9c3b10d32 0x12c38281cf0036 0x9cc4eb82ef0de6) (w 0x345c1a386ab0bee 0x3abc508834d0616 0xad42b98697087e 0x1db448a82a3139e))) (q (q (w 0x58c380882114ba 0xac43ac872502ca 0x225c06a83070352 0x359c7e7404b90e6) (w 0xad680288bb030a 0xe6c75e8eeb039d 0x9c423d82b5132e 0x28441a689d71096)) (q (w 0x2b5c3b687cb1a2e 0x14144ee8d650612 0xa8c025850709e6 0x13240de89a7122a) (w 0x6f60338bde8097 0x141c4ee830915ad 0x6a40de9089112e 0x25c448a80670992))))) (q (q (q (q (w 0x12e4ed88730096 0x19c0d490712039 0xad643989150b6a 0x3b1a185c03b2065) (w 0x6040aa457386ee 0x422444b817302ea 0x21cc2448487093e 0x606184881882e7)) (q (w 0x42b40b984a5018e 0x275c29985d113ba 0x9044b88067056a 0x72c0ff821d047e) (w 0x6a4025830b039e 0x276c43989150546 0x44c80288ba8097 0xc1c21f87730fa2))) (q (q (w 0x1b943558507112e 0x5ce26485370c9a 0x265c0b983c513ad 0xc2c25384850d3a) (w 0x39320b9c0fb0076 0x5cc54241ff8ae6 0xc2a0b9c2e1122a 0x90607d802d1946)) (q (w 0x269c79082e1150a 0xa04837417382e6 0x276c0b9804a856b 0xba4120869c8097) (w 0xba41b44173950a 0xe4a16ec2dd0d56 0x46c4cb83938a32 0x277484589d71696)))) (q (q (q (w 0x3aa44e0812d05ba 0x22ec0b989a705d2 0x1fca0b9c04b13b6 0x44607580fb0222) (w 0x178c088810b19fd 0xba475489c1181a 0x42e02589db02e6 0x1eda088c1fd0d39)) (q (w 0x1a620b9c5150886 0x398c71341118222 0x3aa44e08fd70bf2 0x277416f81fd8612) (w 0x269c36f86db13ae 0x3f4a16ec1110352 0x10fe4cb83c58dd2 0x150a1e2c2a30789))) (q (q (w 0x15ac329835b156e 0x1d5c63785971c4e 0x270224fc7590fa2 0x265c242849f02fa) (w 0x1db40d4834d078a 0x14dc32686e514ba 0x12c085811105ba 0xf164c289db0112)) (q (w 0xc2c7d281250fe5 0xc1c44b843f0a0e 0xa8c32686e5078a 0x42c16e85370222) (w 0x26d44c289db0096 0xdc25342dd8112 0x275a1e2c4850076 0x12c16e843f90a2))))))) (q (q (q (q (q (q (w 0xb764c289db0112 0x31c4ee8a55112d 0xaa41568309060e 0x394444b449f8352) (w 0xaa4184830713ba 0x90c11f849f0cf6 0x8fe15181a903a2 0x277444b85070955)) (q (w 0xdc1548309060e 0x6a416e823f0076 0x3f3a11fc9850112 0x224025823f038a) (w 0x333c4b8423f930a 0xa8c37489c10726 0x1b6c4d386ab16ce 0x26d42cb8cd085bb))) (q (q (w 0xd6c52680c71d86 0x2eda1c9c4850946 0x31c1c9897108a2 0x8643244393949a) (w 0x30ec2c881d10876 0xe4c4e085cd0752 0x1fcc737804f0a1a 0xb744cb83c51f4a)) (q (w 0x1b6c36c8b67134e 0x141c35582a30352 0x12c4ed811110e6 0x442027c8bb0216) (w 0x10fc29b864d0dca 0x2b840fe89d68223 0x277408889a705be 0x12c4ed81a9009e)))) (q (q (q (w 0x1d6438f8e308097 0x3540d483070562 0x21cc11f804b112e 0x12e4c280890216) (w 0x1fca027cbcd0561 0x22601b81290172 0x42e2c5843b096d 0x44601d88f71bb9)) (q (w 0x35c20e8c0590269 0x13cc00641fd8242 0x46c439423f8a0a 0xe4e1d38c4085bb) (w 0xc2c27b84eb0019 0x127e01d8ddc887f 0x2262428089094d 0x222299c4f72029))) (q (q (w 0xaba044c9850222 0x12245f4411181aa 0x15ce2db8f60855f 0x150c29e842308b5) (w 0x194e34589968c8f 0xdba025c04b0112 0x6c4668408987f6 0x119436f855086df)) (q (w 0x1af62ae8fee8cfb 0x2044368c7011621 0x1d96295906c8e0b 0x284a3d2c3a11eb5) (w 0x3dc44b47b786f2 0x23de27984a491e3 0x263e24480f10949 0x15c0338405069d))))) (q (q (q (q (w 0x4dc0b2849d03da 0x1c7c3928a7501a6 0x2f41aa41ed81ae 0x377c4ee40bd806e) (w 0x153c5f9434f934e 0xd3a202ce29094e 0x14dc08d89950d1e 0x33fc76b434f9bbe)) (q (w 0x4f41a983d10186 0x1294640854f1c06 0x38042a784aa87a3 0xd5c5bd8ed71c06) (w 0xf461e886830912 0xf441208ca70809 0xf467c88cf68483 0x1e5c52387eb0ec1))) (q (q (w 0x150c689844b0886 0x1dcc3ea8d9b0f76 0x1c6438f872113da 0x3de41a5440589aa) (w 0x10162028bea8ec3 0x24b44fcc6871261 0x428c696874a941b 0xfac1f9850a9427)) (q (w 0xe84374891e948b 0x2a1634689309497 0x1c5638a839b0019 0x239c1f584351ad9) (w 0x103478543c98792 0x150255bc4bf0866 0x12145dd497d92fa 0xdf61be8e6a95a7)))) (q (q (q (w 0x39a4570ca851249 0x2d2e2758f0a9623 0x1fe25cac7af1245 0x2ffc34e48b19162) (w 0x231646288329747 0x2ede23984671e15 0x390209cc1391d21 0x31c25e6c3ef09fe)) (q (w 0x2f7e542892517fe 0x2e8a5f4cf15125d 0xc405946978d2e 0x654038847d027a) (w 0xa6c47c827f1066 0x2bb448e403184e2 0x4f466a80fb0d6e 0x20cc03b8195154a))) (q (q (w 0x17e4140828511f2 0x303c2ca80311256 0xc65ef892317d2 0x247466a8b3b1649) (w 0x3ee06380fb01e6 0x1c441984551905 0x246c5ff8031027a 0x132449185f901f6)) (q (w 0x2f7c607859517d2 0x335445888da8063 0xc40ca81911066 0x2fa45ef89230bf2) (w 0x2a7a018c91b0992 0x30d47de40fb866a 0x2ffc018892b1262 0x335409d89308063)))))) (q (q (q (q (q (w 0x3fac5ef89230502 0x178c47c8079000e 0x177449585cb124a 0x1a5c5f48c0f0062) (w 0x172c5704031981e 0x336c32e413b981e 0x5d4141845505f6 0x17e403880291066)) (q (w 0x2a7409e402981e6 0x2f7c491812d0052 0xc45f48c0f0b2a 0x3cc0c8813b1236) (w 0xc45698e288053 0x16546128c0a8063 0x17e409d8b3b181e 0x24742708bdf1246))) (q (q (w 0xa443e8be90062 0x24c47df8c0e8053 0x3ef2014c02911f2 0x303c014892b0b8a) (w 0xc618780fa8053 0xa666f80291261 0xf8a09dc62f2019 0x3ef214dc5830c4e)) (q (w 0x49c48f46979cbe 0x2482458c9310d1e 0x312c2e58a4b0536 0x3ef448d8931125e) (w 0x24ac14088b1113e 0x246c498892f1d66 0x3ef214dcbff11f2 0x24c414d891b18ae)))) (q (q (q (w 0x227a14dc91b199e 0x29ac67748b1824e 0x18345058b3b0b32 0x24ac1d8892f0bee) (w 0x292e79a864a9417 0x29ae2a08d691a91 0x2a96542817d1249 0x47e092811f1ea1)) (q (w 0x38cc677835b06d9 0x19c4978ebb09ae 0xdb655288f90536 0x2a9447c80671d75) (w 0x10d45254ad38536 0x7ac138866f0cee 0x31e42e8857d0352 0x2b4c719835b1676))) (q (q (w 0xdb42bf85a31416 0xec4497864d0db2 0x2a9447c829b00ce 0x135c0968f910922) (w 0x17c4495436d90fa 0x4b47c884d706da 0x2a9447c829b00ce 0xe345f2436d90fa)) (q (w 0x25f2505c485096e 0x16d42288a0b0a1a 0x23e414d80671256 0x292e5dc891f154a) (w 0x2b82569c007020d 0xdb448e8a4b1e3e 0x424c37e436d925e 0x2c9608d885695db))))) (q (q (q (q (w 0xdb65dc891f06da 0x215a5efcb1f1245 0x292e48e8a4b1d0e 0x189c50d8e1517be) (w 0x24bc2a18dff0f96 0x16d41b68bb9123e 0x24ac2288aa511f2 0x23e449582810536)) (q (w 0x16fc6034bdf954a 0x23e45f5885697d3 0x17ba5f9c8030e42 0x16c2288a6b1a16) (w 0x248c59d8b6519e2 0x2fcc7438be9123a 0x1fec4008abd0fa2 0x24bc49389171d5a))) (q (q (w 0xdb45dc891f0762 0x11442da89310afe 0x17be55288f90536 0x2d94678805b0731) (w 0x2bba535c4510b6a 0x1e4c3c787750f9e 0x1d243c18a6a8f9f 0x245c26584d31676)) (q (w 0x292c49183b1124e 0x189c3178e150f9e 0x24c44978bdf0bde 0x15fc1b68bb9123e) (w 0x24ac140829b08a2 0x24bc78f8aa511f2 0x14041e8436d95c2 0x3bc84943d18992)))) (q (q (q (w 0x1b6c7ac856f0caa 0x4dc44087188bdf 0x17dc0c988c48e93 0x92649586d30492) (w 0x110441981930ab5 0x1dbc55e8c011c3a 0x3e4412482fb069a 0x24ac1e88749018e)) (q (w 0xec448e8b3b1246 0xa0442b88f900ce 0x17bc2ca85cd11f2 0x3c7c73486991256) (w 0x2a1449286e9123e 0xdb449080290db6 0x926497829b0762 0x15542ad8525176d))) (q (q (w 0x156427f8f0a8537 0xa6e0c9829b09de 0x21f41b6c4e1184d 0x17e47e588330536) (w 0x335458b8c1e8537 0x38a46ee43d190fa 0x12141e884fb189a 0x230c140829b123a)) (q (w 0x248c2fc802910ae 0x27ac47c429b8492 0x3ef214dcb110536 0x24ac49884ef9cce) (w 0x1e34494429b8536 0x28d41798f0a8b9b 0x199c4734749890a 0x1e361d085cb0aba)))))))) (q (q (q (q (q (q (q (w 0x4842a38db710b5 0x19fc34c84b70252 0xe843a4878d0792 0x193446185cb1db6) (w 0x165c2b345479236 0x35dc48e47498bf2 0x1c8428687d51416 0x16d40338beb12fa)) (q (w 0x14ea3c6c4510492 0x3cf478547cf8892 0x23163078f6a9103 0x2adc1ea4929a0da) (w 0x150a4f5c2ff0742 0x38a47d44a0b8e36 0x22042758403094a 0x1bba440c4850726))) (q (q (w 0x150a51ac05f00b2 0x10ac4104a4b9bb2 0x29ae14d891a8857 0x1f0a542c6871259) (w 0x423c78547c38a3e 0xf5255bc8c30e2a 0x2bbe74183770e2a 0x163a588c51f0a81)) (q (w 0xe842ae85c104ce 0x37ea322c6450c92 0xfac76c407980f2 0xdd404a841c962f) (w 0x2f7e1248a0c812b 0xe621e7c5bd079d 0x10e1dd83c10086 0xf0628d84430a75)))) (q (q (q (w 0x14ee037839f216d 0x236c2fc8b610ff1 0x1b947904b618b32 0x92401486ab17d3) (w 0x3ef25f9c9f9125a 0x24c45f98bff0ec6 0x2fd64fc892d17e7 0xa6e14d86971235)) (q (w 0x246c3c68fbf11f1 0x215c34c892b0d2e 0xa6c49084ef17ea 0x236c01f80968537) (w 0x1ff40d3813f0e16 0x18c40b882290e52 0x1dac3b880ef0c5e 0x208c17d830d0602))) (q (q (w 0xa0459f8abb07a2 0x17e42a3892711f2 0xcd412488811246 0x38a4251841702fa) (w 0x152c7858d15113e 0x143429285290a8a 0x151c1d884850726 0x1aac14d86e51102)) (q (w 0xfb204bc2491256 0x38a452683870172 0x104c5a5413f890a 0x12dc7378dd3027e) (w 0x22041c983b1012e 0x24ac24288c30a8e 0x924355829b0dca 0x40483340979f7a))))) (q (q (q (q (w 0x36047378840827f 0x19c42888f88453 0x14f43ea8721026e 0x4a409f909287a3) (w 0x13be5fa84851c52 0x12841e889eb1235 0x215c28684ef0992 0xa6c36f892117ea)) (q (w 0x31c04b8fbd0b8a 0xc5c19a88b087a3 0xf44737813f19aa 0x2fd442b8249018e) (w 0x49c6ca889e827f 0xe9c78584f319aa 0xc5e26482491b02 0x3c2c21b863d07c5))) (q (q (w 0x39842528317097e 0x3ef42e2869f027e 0xa6c04b86df1242 0x2b4a04bca85090a) (w 0x149c785413f801e 0x13cc80c429b8a4a 0xf461c1877a862f 0x24c21f1c427148d)) (q (w 0x8a45264427812e 0x154a21bc4851c52 0x110c6e744a18326 0x152e1bc8ddc89df) (w 0x64400480f31799 0xd420b83848d2f 0x220c07a885c806b 0x286c63043859236)))) (q (q (q (w 0x1e3650d8b6c8e17 0x97e178823b04bd 0x11bc55a42f18402 0x21062db869488df) (w 0x3ab40fa86271e85 0x32fc6a748818502 0x218406a888693d7 0x179c4364a85923e)) (q (w 0x2ad643788550b6e 0x1bca569c75f1081 0x318a379c331065a 0x26525a5c19309f6) (w 0xf942714bcd8d16 0xe947b843e589d2 0x1ff468180c889c7 0x1a54345880d132a))) (q (q (w 0x244c4ec82810b66 0x18447ce8b8913aa 0x71c2bb85f7048e 0xb0a274c5c10aba) (w 0x30ca5fac29905a2 0x13a62ae81c709d2 0x48400b8cb70755 0x163c2c68439189e)) (q (w 0x31434286a7001e 0x88e111855d0532 0xbd411180b917e9 0xa642ae80c50d0a) (w 0x24441b689d2818b 0x27ac111c9811126 0x1a145d586490e46 0x3c405f8d9709d2)))))) (q (q (q (q (q (w 0x18441638b8901da 0x34d42bb85f7048e 0x7840f1822b038e 0x5400482990aba) (w 0x91c16340bf818a 0x261a123c1c70aee 0x1a9e4d384e98d1e 0x4844f5c9eb0f4d)) (q (w 0x91c1158c9d05b6 0x31405f858d0172 0x2fe14c855d002a 0x7248208d971935) (w 0x2eae7e68804818b 0x68403f90e111d5 0x30066a7899297eb 0x23ca604c7091009))) (q (q (w 0x138c1a94c0d97ea 0x91c2bc80391b2e 0x2fc14c855d038e 0x30ce16d89ea848f) (w 0x30d60f280510b1d 0x2eae05f8bab0aba 0x15745d58c330189 0x43b465c40c58532)) (q (w 0xeaa5d5c07f11d6 0x3022619c63d00a2 0xd4a604c1e50392 0x30225e8c57917a2) (w 0x7945e8865f182e 0x157405f8c330b1e 0x148c2ba80c51756 0x30cc2c781e517a2)))) (q (q (q (w 0x3145d580bf0aba 0xd540e48bd09813 0x15742c6858b03ca 0x30ce0628bab017e) (w 0x724620c0190ffd 0x157461a8c4d97a2 0x2eae0628bab017e 0x15d432f8c170e11)) (q (w 0x138c8208377100a 0x3146198bab1812 0x14c2062c0bf0aba 0xfd41f881271eb6) (w 0xddc83e82ff189a 0x157427190410742 0x2eae06284ad017e 0x413c32f8c1710f1))) (q (q (w 0xfd42ba858b1813 0x724291835507da 0x157405f8bd1189a 0x16dc721884097a3) (w 0x27443e34c3380ce 0x305c42988ef1866 0x198c1c6835b1d82 0x15e42c68dbb0cbe)) (q (w 0x439c7c38bf5119a 0x68c113807f11d6 0x2fc5e8800b0342 0xa6406284850d0a) (w 0x3dc2331cbab0aba 0x18f431148538752 0xb1c2bb800d0636 0xd4c01c85230702))))) (q (q (q (q (w 0x30243ff431b8aba 0x15d40e481a707da 0x8ac556831b0af2 0x162c7c381e3048e) (w 0x198c05f82990b1e 0xc6e2ae80c510a6 0x78c7ec86c10c45 0x2ab4245822b0d0a)) (q (w 0x365c1c082c7001a 0xd540e485790aee 0x198c05f8299048e 0xe9c1d0855d10a6) (w 0x39d205fc0c50636 0x2fc00581a11832 0x214c331831b0742 0x23aa05fc55d018a))) (q (q (w 0x1864354407f80fe 0x275a062c3ef05ee 0x16fc4e982478d0e 0x2c0a17bc0bf0b7a) (w 0xe04874431b8916 0x21ca331c1c9001a 0x1a1c48a46c18d0e 0x23ae09081a6919b)) (q (w 0xa642ae831b0cc6 0x274617b83a70752 0x6a462a81790f59 0x1c843a08e3502f3) (w 0x23fc34a88110eea 0xefa581c29910ba 0x11545488bab9c96 0x21545c58baa97a3)))) (q (q (q (w 0x2c0e581845517a2 0x1c843a0817903ed 0x11541df87930eea 0x24444b690810506) (w 0x5e614c8b0310de 0x23ac1dfc0ff0079 0x7dc0d4857b0836 0x30cc408835b0e82)) (q (w 0x20b454882810d2a 0x5e441a88471062 0x17042ca855d010e 0xea41c685c30b7e) (w 0x268a043c0bf0b7a 0x21bc488896d1692 0xcec0aa88d713e6 0x9ba0aac3ef0656))) (q (q (w 0x49c4fa80a5014e 0x2d6c18c841902aa 0xb1c2bd82fb063e 0x7241c080ff077e) (w 0x21c049812106aa 0x17042ca82990aba 0x16f403f85c30b7e 0x2fc2c38585071a)) (q (w 0x2762043c3ef0752 0x2b8c43840a58446 0x17dc34a8b77100e 0x21c41878fa0814f) (w 0x1c8406380a70262 0xb1c05286951022 0xe042bd86bb0bee 0x12cc1aa86850392))))))) (q (q (q (w 0xa642ae82d50242 0x1fc2e185bf0b2a 0xea405f85870b7a 0x29e17b89d1010e) (w 0x55642e8ab51059 0xd9c3438c451229 0x31c015826102aa 0x203c3c888110e82)) (q (w 0x5e634a880d0ffa 0x6640bc8c3d058d 0x12341ab84b10aa2 0x29419d86850dc2) (w 0x187420c840f018a 0x15742fb85710836 0x16fc2e085950532 0x2fc2de807f0b86))) (w 0xbdc4e880870752 0x87814e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,8412530502476195242009),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(14,1531270603892400133),(18,99135754568056224505602065),(20,1121520014354227252),(24,572025878327058461),(25,98967322140813),(26,116561655931021),(32,32040297639339025064321033),(33,6653437518339196800118881595760708),(36,1044962122310688903),(37,11073994836),(39,93095147369108899786825764),(60,7785431311701242953865),(62,6641516992599805034512),(63,1966243),(67,4807503073582531963927551609839768),(68,11953940565911451246596),(69,9887945740058032709636),(70,9887945740058838016004),(74,71334740861516989435453573),(75,968391029953650740),(78,72845455265533977341075596),(82,623996742056039776429024411756),(83,4685803659969113719218627606388888),(91,23689633800),(93,1153060607929049303),(94,7342610376390283010182),(95,127558852845749),(100,8781695141208057897161),(105,1261030437598470149),(114,25388475337673277540712452),(115,1711436584052203597),(125,572025878327296031),(133,70126220951342273326080198),(136,11363757328497979400217),(143,999917325649174660),(156,9445746396615620894873),(157,172884213875458018691234231915361341915180),(159,810733705035423879),(161,2150128559605231334346751075393563),(163,572010483016966175),(165,626473226191728006767756697757),(167,6420241645857810899091),(168,1753209),(170,500950148459655933253255158809574757236760),(172,876630),(179,16778936483),(180,1139528367697461300),(185,436896997912944710),(190,16711999657),(192,4611924729000525725704),(193,2292169806059954773563903186337800),(196,72543408318602903630782576),(197,1337602078234935316),(205,14906410433264648798261),(206,4612122914324513988628),(207,9445818456958974550161),(211,968354193227153521),(217,1603336997580382213),(218,1387164214124453908),(219,1878056573507633157),(220,10773348923201055662084),(221,10773348927599370608644),(222,228703317860377),(229,810742502202318980),(230,1026915284316102788),(231,1026919682362613892),(232,153936527040519),(236,77380587588826833874542796),(243,9187293780513253261425),(245,31433842382078812268691464),(246,1062182780246930390111800762393),(247,954875284611965093),(254,14429487230),(255,574473397090807682966138028164),(263,1080990919531421865),(264,136353871233048),(266,14647975849154721423385),(267,38085074311363110877102110),(269,117108928127037),(271,626465669999504546960073957460),(274,229260858400788),(276,8191322759755786788996),(277,102266259734690),(278,1441321209106374676),(284,71335183677961894102442152),(287,995412629462950021),(288,42706175723165473023776247256733393044),(290,851282595832676493),(291,16107118704),(292,136901278269492),(301,13577871053491706396720),(302,76473007604735746594119816),(303,105016045478050),(304,594274089346039146732810502280),(305,1076430136439865375),(306,9335137996365679403184),(308,7047444454062500708488),(309,14906410433264648798268),(317,152464114477142015958780081212700852887598),(318,76170813151423672354406563),(330,1080967826297438376),(331,4612172440176049815572),(333,8302039254097393516596),(336,137454121820307),(338,130870057134768111030018056),(339,2287666510257906286612),(343,117111143178387),(346,11806479219254102499369),(348,3837138962656105013256),(351,1585335794821365837),(366,14429437976),(373,3088713),(374,3837283095438514397192),(376,472950223541155074972583215240),(377,1013428127752904905),(379,127008962420848),(380,1603389776219381796),(383,1040453574143418569),(385,1387177408666705956),(389,120960574595205),(392,11363433064927097757716),(395,66196547657539709675143308),(397,1139534965237276850),(400,1013398437113085968),(403,22065110055972998865985561),(411,14093884489946221633567),(412,76473081297118850762317849),(414,1265567026333163540),(416,8892371093253386739848),(420,3726521559055132393513),(423,1121520014622662780),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(430,77380587539285585618550941),(433,32040297639329678275895302),(435,544992731194359816),(436,1135044011402985656),(437,99135754491495030974652441),(438,4612194984564613259293),(439,3837377668280903606292),(446,1031448024021835924),(450,7379368705414207340568),(451,1026932878649892996),(452,1026937276696404100),(453,1026937276964839556),(457,1040455223410835663),(458,423386198627786759),(459,29319919473868719998050324),(460,12027736550504854511622),(469,963883583378350214),(470,1035941177416278150),(471,1035945575865442438),(473,532374669825094139331352469529),(480,12987079838376689000521),(481,544997683829112905),(482,118211795525765),(483,14906410433264178659369),(484,5050914272654343878450337178788038),(487,1085494519158989007),(488,8449599695888791535749),(497,2150158271677700482952799449350159),(498,12839492374438441811996),(500,15053020595190753755202),(502,923326993851793540),(504,932334193106534532),(506,986377388634980484),(507,119860593524899),(513,1013430327111729287),(514,2535563673064374704558032568967193),(516,126458065313876),(525,138554573168781),(528,9445872513899338244253),(531,118211795648564),(533,25568682004),(534,61147003104702867452716371966354128924),(535,76473265944715673285705885),(539,999920077985456290),(543,1013427027972497541),(558,2271892347914856037619194541916176),(567,61964864567030737729060999),(575,594281345004146902877802709192),(576,626465669888815059372287918226),(583,981902380739747986),(589,153937332576281),(591,118210721783970),(592,8302034753246813462673),(599,9335174024058354057312),(611,9445746396616157946057),(625,1044962122311213191),(628,123159664648288),(631,1585320400450560031),(634,1139540462795194525),(644,154494067712020),(649,9150670547930928717944),(657,108312969494662),(663,1026937826452086931),(665,9445818456958840709280),(666,13577312605488242302993),(669,69218862422775455957721223),(671,1661881595122647120),(675,616563963332205327787416420404),(677,968391031363510434),(683,76473450434700800018735264),(684,9445746393866841620625),(687,279245718563225617),(689,84930913099093473694523412),(690,1052283189384355031163605426184),(695,77380587629365827926139028),(697,89464975092337560468619289),(705,572017632325533727),(708,131404995559591),(720,1035937873914699881),(722,1080989263351193705),(742,12138466566639385706537),(755,4103783616181501405210665080128691321323200529),(757,4612194980717128302677),(759,42041886280969409677222251162068484248),(760,34155733486834873408847880),(761,12544348975607361216585),(762,262463237744567271133242507268),(767,4612194978516762697788),(768,68727060791341),(769,1878069770868924493),(771,13429734148748914294828),(772,8892371093253319286929),(773,307042076661112988414421516332),(783,77380587539282836839481501),(784,71335183677961894102368397),(785,1135039063399170220),(786,633901471333153050184327495884),(796,13503521126143398363185),(797,13503584176538181550126),(800,77380144848943670346776751),(802,8855513641600037798089),(803,871611341558262914637089013776),(804,131957436039342),(805,131407076245678),(807,1121527164602867913),(808,8412679160296561352741),(809,14362329209),(810,348491185430750558095227783178289392271492),(817,76473007717344430653874309),(819,8560302678328783478946),(821,1585335794821480533),(824,72846340956972236735357093),(830,9187564039927511089359),(843,8301958157964865118341),(851,15034138720),(852,138555311210682),(854,9445746396066402181280),(862,1121523316177797284),(864,10201538584),(866,4169401061504159547433),(870,10920940921525658525704),(872,238052656455700),(881,846777897163571333),(884,1139537711398584407),(885,3726481016211246317576),(886,1769950938648330244),(887,1787965337157812228),(888,68725651185684),(889,1751958533391613983),(890,1823994134176776196),(891,1842008532686258180),(892,9924825742699498405954),(893,7859141737249454137405),(894,8412674679794329354372),(895,563000536660877337),(896,3547445),(897,49183545467200383874201322732220628996),(898,207266330877972),(899,3318029),(900,1116972980930379863),(901,126038929310941590243934228),(902,3481873),(903,3514641),(904,13023761630398553096200),(905,92368641335345),(906,8043748802220925706402),(909,23689633812),(911,3514649),(912,3547417),(913,1071983720276877513),(914,3514653),(915,3547421),(916,3383583),(917,3547423),(918,3252517),(919,3350821),(920,9335169515514951745656),(921,66497856775238581711151237),(922,279256165802967060),(923,1842028325774876678),(925,3449129),(926,3481897),(928,3547433),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(932,13134644792563942072388),(933,1819512527466643500),(934,1842030525603495980),(937,229252201357332),(938,4612172457768705761300),(941,207261498900500),(942,279256163923689480),(943,25300246536),(944,14611262516536061296671),(945,136905372786872),(946,69219231389185426411004063),(947,136905372786869),(948,9445872500153832145056),(954,3547457),(955,3579091732646768836616),(957,990910129817288852),(958,175930384293947),(959,3318085),(962,106397573658627413568462856),(963,3318087),(964,15053002578593220976646),(966,1878056575655550996),(967,3481929),(968,3514697),(970,2515281263158786803703400460992540),(971,14942340130748496445506),(972,14610298737421724516418),(973,3187055),(974,1878069770600489028),(975,3252585),(977,277332120402588641210264829996),(978,8892371098751414640836),(979,16644751480),(980,3318097),(981,9482761497890326970464),(982,175929444237329),(983,4612194980716792684617),(985,187470759501844),(987,959382182840967301),(988,544759510679549850211432243333),(989,1711543788650594349),(990,208915598712877),(991,3318109),(993,1720444884026662943),(994,2555846082063747991168796903096350),(995,756685010740740136),(999,12986944728738600443921),(1000,3514721),(1001,1026900988382969956),(1003,3416421),(1004,3449189),(1005,37782658488106155097006109),(1008,900800198816596040),(1010,126458199482454),(1011,954843394345042004),(1012,2990417),(1013,1819512527466668073),(1014,1134987379439861884),(1015,1121513417351659653),(1017,80273342496894),(1019,1013428127954018461),(1022,3481969),(1023,1080944183911415920),(1026,963850593599782998),(1028,136354877923448),(1029,107607384921959781167112265),(1033,1035908187637710950),(1034,684627416702812184),(1035,138552827437180),(1036,2213847999418284015624),(1041,572017632124321840),(1042,1008886589873487968),(1056,206716306792489),(1057,152458630924802334858062705820768063848457),(1064,16712081577),(1065,1044962122311327879),(1068,548888),(1069,810728206269186100),(1076,574473397349116151990498689177),(1077,111225861386504544165945392),(1083,1069708344765429666866596020272),(1084,1116972980930379903),(1087,99135754568059523376398344),(1088,61150491971345420812094143837891797000),(1095,46733271146521),(1100,1139534415213011092),(1105,711649014467035166),(1112,118209580007454),(1113,99135754491495030840434713),(1118,136901949825159),(1119,136349240836228),(1120,186922681524277),(1122,1085494519158907076),(1123,14429741086),(1124,1387164214124421140),(1125,99517144924293),(1126,11275280424),(1127,1477236208014221353),(1128,1711436583985127484),(1129,1153060607123661005),(1130,14942245541958624911366),(1133,13577366650332836864017),(1134,136901344862245),(1135,99135643833552435346219033),(1137,1585336894333091871),(1138,343044507402265591544174252189366915236005),(1139,8855482117502896029894),(1140,5704802324),(1141,118206493655153),(1142,37783101282021519170609160),(1144,959350843269693468),(1146,626470506219336877185846263984),(1147,986405430476644500),(1150,1387164214594281513),(1158,8302034753246343700625),(1164,138548934582325),(1172,72846304058987637320040653),(1178,8892362091552025682056),(1180,68915560935102388437680265),(1182,1878056573977665577),(1184,1117012568181407864),(1186,46732801343517),(1188,136349710581880),(1189,563012082606710825),(1191,5132066193989583901000432711270568),(1193,1116972980930379896),(1195,9335079439123485098071),(1197,77380587629365827590594708),(1204,1441214007326769193),(1214,3579091732649990234137),(1223,120960574726291),(1231,1010265462141191375150966882370),(1238,1711436585125765173),(1244,4612154417530397818888),(1250,1441214007326769197),(1252,119989097659022580941733892),(1254,1585320400853270605),(1256,9335092958719467118773),(1263,2892057),(1264,3579091739243838603272),(1265,37783101282034713646039069),(1266,309519165702428380786294431785),(1267,37783101282034715055489084),(1268,1387155418501259289),(1269,2031830),(1270,3416445),(1271,1126026915805282482),(1272,1139535514053419196),(1273,66527433310268),(1274,544759509646406076895413289100),(1275,1153060607123431581),(1276,12080586804),(1277,3383679),(1278,6936791021115222950025),(1279,1261054626854281224),(1280,959382182840926341),(1281,959382182841196677),(1282,1711436583582441549),(1283,10330559527381406916633),(1284,169328347684889),(1285,436899746758729748),(1286,16644472884),(1287,3121473),(1288,175925887311889),(1289,53171695959888906963146080612499423273),(1290,4685968444013859700798),(1291,1391681010844213277),(1292,80273342496871),(1293,3416405),(1294,30528956037008634526957641),(1295,9335137996365948010692),(1296,8707894651363880632489),(1297,8560329705974398525606),(1298,436900847075950640),(1299,117110136447109),(1300,38386973864497125414797343),(1301,34088887427108),(1302,1724931989905834064),(1303,15385039467768931754009),(1304,1337624618223345684),(1305,572025879400980511),(1306,14647043593583743614985),(1307,454896551270416425),(1308,9334908288592877338778),(1309,1445688469291827220),(1310,1153058409979388088),(1311,959379434061930644),(1312,136902687924377),(1313,9445872508951536042172),(1314,1135030266232430748),(1315,262470492037476332793191841836),(1316,846777897163399315),(1317,544992736026787920),(1318,120960709206164),(1319,1153060607526084765),(1320,117658012909654),(1321,7859159753297432559769),(1322,1139527817807241364),(1323,1040432680939151519),(1324,2693494877130267500564),(1325,9150490359409638965264),(1326,3416373),(1327,9445872508950931939516),(1328,9445872508949925167261),(1329,136904768397465),(1330,2793781),(1331,31433842382078812268691473),(1332,382843355278901268),(1333,77380439947313101619494964),(1334,4169419077552741883933),(1335,76471347307679524845748248),(1336,229253879201812),(1337,3579082728199984545812),(1338,3514709),(1339,131956831289431),(1340,1153060607593250925),(1341,74960817064825511073480744),(1342,9445746393866841956512),(1343,9445872500154973159629),(1344,77380144857964063808397509),(1345,131957436063918),(1346,7896017197252722999317),(1347,1121527164670107874),(1348,209460992057364),(1349,123314344747336099095494722),(1350,563003283292266521),(1351,1071984270167023791),(1352,900803498021822473),(1353,4612100382582011887636),(1354,4169419057209629024276),(1355,118211593625671),(1356,176475643224084),(1357,792359005287492332801133977660),(1358,136901613223960),(1359,68725651259452),(1360,257509664014224383754369138696),(1361,8855473082259450224692),(1362,136901278638132),(1363,2629929),(1364,9445746396615687774361),(1365,8560320698775009566884),(1366,1017933926738911410),(1367,16712007861),(1368,10201260056),(1369,66498779337604652276875317),(1371,4888635184552671176412662865133620),(1372,2576145827664243249198766473297964),(1373,175930383663135),(1374,3449161),(1375,31435650401713008532815880),(1376,1819524075560099884),(1377,89464348038143194538647559),(1378,1085495069049110703),(1379,981902380337037398),(1380,76171182117838041390874820),(1381,623994324093810174514053849224),(1382,1139514621721690274),(1383,10957874945921974403120),(1384,107598382910851807147368453),(1385,544975689837912072),(1386,117657945759768),(1387,229256563753020),(1388,1117010915759259768),(1389,563003286044246076),(1390,563003285909930044),(1391,623994323909329235074650570885),(1392,15436513332),(1394,4564081967666118052877509807964262),(1395,125906229469332),(1396,1139531116677685405),(1397,9335097462319832735945),(1398,564565040962561214207556255876),(1399,5132024103121147955450897218740386),(1400,1139514621251829917),(1401,13134545706772720951337),(1402,229254349103172),(1403,137454121795771),(1404,124259512541371),(1405,1139511872942481555),(1406,13577884560991651110985),(1407,10920981453922841731110),(1408,1139511872942481541),(1410,53332018634781),(1411,4612172460519632535612),(1412,4612140932572992053308),(1413,13134536684180303421481),(1414,1950127363832848409),(1415,563003285439946777),(1416,1585336894332993567),(1417,34088887427092),(1418,1585329197751697481),(1419,123160269267102),(1420,563012083076472873),(1421,125906229338245),(1422,238045945298952),(1423,1531279404817883209),(1424,810733700538114069),(1425,1535796199994204252),(1426,118209580007448),(1427,37783101282028116576018457),(1428,574473397570256365454703108116),(1429,4612172460519162552345),(1430,562996686692261913),(1431,99135643779503741924089881),(1432,208923115102300),(1433,117659824807988),(1434,208919893876828),(1435,8855464086055177527368),(1436,238047019081745),(1437,8412616116498780954676),(1438,229256563695693),(1439,68726725001276),(1440,1531305793096949828),(1441,103366442524836),(1442,314468810091802611547632033836),(1443,1085493418036633764),(1445,9445746392766927315089),(1446,136901345706132),(1447,229254349103124),(1448,436900847076155412),(1449,4169401060405453332500),(1450,12101573076292473528387),(1451,812120101642940573180854870041),(1452,111225787599531549271654441),(1453,851279847053607069),(1454,563009333223718960),(1455,107598567396306944564469796),(1456,37783101291044111924101137),(1457,31435650392705809278091332),(1458,99136086627470547662479430),(1459,1157562001888608368),(1460,76473450434678256271859860),(1461,153940822007828),(1462,1531279404348022804),(1463,2924873),(1464,29139474259988),(1465,3726625137997465722888),(1466,7379400274594278998037),(1467,66527433007124),(1468,136901815607429),(1469,828761849185280148),(1470,139104932995304),(1471,2695449),(1472,34155733401264832295149588),(1473,279804977391748032151549059092),(1474,11843318662559812943920),(1475,1085494517682479270),(1476,136901815607460),(1477,756683907134595081),(1478,154487894016080),(1479,3579082725447514095624),(1480,77380587552798587014054061),(1481,102767402575407293557022740),(1482,564555064188211039435382923316),(1483,13577871053491303743529),(1484,154487558414356),(1485,414377896640151560),(1486,16912449623),(1487,1139547611097137321),(1488,16913186940),(1489,140754199715892),(1490,27917492244),(1491,176480005619772),(1492,563012082002788393),(1494,1153060606586691772),(1495,3449113),(1496,2629913),(1497,32988570263572),(1498,34088081891348),(1499,8302016732799110881332),(1500,12080308276),(1501,14362771508),(1502,16107044951),(1503,16107880560),(1504,42041541452770861791971978035911262340),(1505,10603913246),(1506,9335034403677772824780),(1507,14227791956),(1508,117661972291668),(1509,382840057213919257),(1510,138552827412601),(1511,14362673192),(1513,1135044011403051232),(1514,21542150152),(1515,14362329191),(1516,208915598770229),(1517,1261037034399662085),(1518,89464237222577360865640473),(1519,12080611380),(1520,154485410668564),(1521,15436791934),(1522,3837283095438648614920),(1523,1031445275242373253),(1524,1135044011402985625),(1525,153936527171609),(1526,117659019501608),(1527,963862685744357416),(1528,8449568153646822473861),(1529,136901278507060),(1531,1080983771162443888),(1532,810701265616691252),(1533,235299515310100),(1534,17614238560735380151424580822902341649),(1535,136901614051380),(1536,16644751446),(1537,125358687903844),(1538,15302574180),(1539,16712007833),(1541,1711436585461653596),(1542,127008962273404),(1543,136904768167988),(1544,76169374120719644240347284),(1545,563009331076177940),(1546,4612194980716322660377),(1549,136904767946776),(1550,118211795779732),(1551,175930249445405),(1552,1711436585461653564),(1553,1878056576125411401),(1554,1715930838636208196),(1555,4612194984565083021341),(1556,34154847844943360432480276),(1557,89464347903039054343880729),(1558,89464679944432381115809817),(1559,37783101282028116576272420),(1560,1531292598487195668),(1561,4464440867097980248089),(1563,12819210398),(1564,1044962122512515238),(1565,1121523316177813670),(1566,1135012122142802076),(1567,76169374120719643837636741),(1568,131951194325124),(1569,123709756727494),(1571,139104932995256),(1572,136904567234744),(1573,1139547610426384585),(1575,131957435981998),(1576,5192923324204900888526354222653589),(1577,314470321470415540720478142508),(1578,1261030437329993745),(1579,136904701452472),(1580,131951059410985),(1581,6789217068524942598277),(1582,1040435979876712623),(1583,563009332753899549),(1586,9445818456958974943392),(1587,9445746390018416705693),(1588,9445746396066401747101),(1589,7416419867934143488133),(1590,1071984270166999225),(1591,3481957),(1592,136904701681848),(1593,1026930674659663941),(1594,846777897163235461),(1595,4706034071859358359526735292186756),(1596,76473745654667421163258044),(1597,15385147562959034818633),(1598,8855473099851636269140),(1599,77380144830940816776732848),(1600,959382182505652377),(1601,37783101313563760603562032),(1602,8560320698771720708229),(1603,2150175607069896720337864199553028),(1604,1085494518957596873),(1606,995412079304810661),(1607,1085494519158849702),(1608,1062975420302393508),(1609,1080989263015518249),(1610,1860056472475123774),(1611,208915598581789),(1612,1135011021691650204),(1613,8449437547608159715461),(1615,8560329696077853819015),(1616,563012082606768169),(1618,101167016493119),(1619,950360688592978068),(1620,72846082459336082153635976),(1621,66497856797758229383905413),(1622,1080961229026295973),(1623,126458199531606),(1625,8855337958878606925848),(1626,1139534415078768788),(1629,8892375605650516467910),(1630,77380587557302186238763221),(1632,1135033560404377661),(1633,1135017067729715261),(1634,29058646064),(1635,1130533264211607716),(1636,14647097636781151133702),(1637,125355601207437),(1638,1121528813467541688),(1639,16711753897),(1641,1026930674659958889),(1643,9445818456959444811983),(1644,1878069771674361916),(1646,92369245470760),(1648,1842030525804879918),(1649,9150553444994096554104),(1650,9335169515514481582200),(1651,7859209291242790887558),(1652,36558131129543863999969552932295352328),(1653,923348437818286213),(1654,2150158271677774314972788484874287),(1655,102762421323924269040902169),(1656,99136086640987943144554504),(1657,3579051200253008257049),(1658,1265562078530797588),(1660,3394583752916225695752),(1661,968391031363379333),(1662,130870057134768111030050824),(1663,8597142120531425009812),(1664,2150190453584585897409895756611588),(1666,14228070484),(1667,454892702644117533),(1668,693309292636407484270724194324),(1670,564567156877952006079993413780),(1671,123314603042287727034376258),(1672,126459139055716),(1673,1585320401255964703),(1675,175929444237353),(1676,1139547611097276600),(1677,37783101282034714921214012),(1678,3023129),(1679,124809469681862),(1680,68725651234847),(1681,1117018059497611305),(1682,14429437982),(1683,1585336894333083733),(1684,8486484173537817460935),(1685,153937332346899),(1686,122408425186410819356295234),(1687,138553901154425),(1688,846776247694557221),(1689,1134993975838253151),(1691,31434764813864688064708633),(1692,10671341654),(1693,8456421406),(1694,9445872508950931792053),(1695,136353871233054),(1696,1117010913611677759),(1697,9187505472788638302376),(1698,9150553404306864480351),(1699,103908009779208),(1700,119688342092277903713206338),(1701,16644882519),(1702,17181909173),(1704,7674777890300112208007),(1705,1139527817807634633),(1706,1585329197751574557),(1707,1031442526463664276),(1708,9150589481488032718968),(1709,990909030104211589),(1710,136353871331448),(1711,572010484359102495),(1712,24763662384),(1713,66527433293872),(1714,119860593524862),(1716,1585329197751640141),(1717,153934379556871),(1719,126453636186244),(1721,13134644792564009181252),(1722,15301664868),(1723,1585335794821406800),(1724,208924121587765),(1725,12101960436988187844616),(1726,138552894521374),(1727,125358754791454),(1728,122060220833990),(1729,120960574963733),(1730,414377899525873672),(1731,968382232652726404),(1732,1261048030589820948),(1733,6973198049026039291924),(1734,138552894587004),(1735,16912449657),(1736,208915598762076),(1737,136904701452441),(1740,175930249535519),(1741,208915598639163),(1742,436900846605934617),(1743,1288081173763186719),(1745,31434764813871285134458897),(1746,1589840494832894014),(1747,25568968752),(1748,9335174030109158318237),(1749,3837138962656239230984),(1750,968389382498754719),(1751,8560226109437932347527),(1752,131955824656414),(1753,237501021913168),(1754,3726625148993387438105),(1755,1044949476249747589),(1756,70126110207823587592184006),(1758,851249056633888809),(1760,76171587937192766292426938),(1761,14227923028),(1762,15436775508),(1763,126454307217436),(1764,15436316700),(1765,1067478469435760772),(1766,175925887344657),(1768,1134976381840236629),(1770,14966915271),(1771,138555311210687),(1773,34156213156237184156172336),(1774,118210721759364),(1775,139104932864184),(1776,9335178533710866424028),(1777,1139534415078654100),(1778,9445872513900143747292),(1780,564556275180358766082282168468),(1781,15680241429891131244592),(1782,114856513184054455839531061),(1783,1711436585461653557),(1784,37782916828106975731023932),(1785,37783101295547712826540085),(1786,544997683829129289),(1787,6789217058628868120709),(1788,756688859769675816),(1790,14093884491596093440062),(1791,34156213156237184021954608),(1793,828750302635262087),(1794,68915560935102388437680260),(1795,1080990367828746281),(1796,1085497268072390820),(1797,1153058409979617464),(1798,1121526065091354820),(1799,7859128219301800099880),(1800,1121523316177813639),(1801,1139547611097505976),(1802,136905171460325),(1803,8560329699926614810820),(1804,120960709206212),(1805,1031445275242807497),(1806,99136086640974748669124625),(1807,9445872506202488479932),(1809,8449437547608159789189),(1810,12544240884268099248148),(1811,13134590746619634556964),(1812,120960574963845),(1813,414377899525873684),(1814,76473708756679523212951740),(1818,89464680084040120937947153),(1819,9445818456959444811977),(1820,990909029500035205),(1821,544997683828957251),(1822,76473450434700800018325649),(1823,77380587593326032367927453),(1826,187472437223453),(1827,66525352976425),(1828,616566985794377865346520776836),(1830,1031441426750709908),(1831,8560329699926145007752),(1832,9335178530960543547549),(1833,13503584176538181550119),(1834,238048294379540),(1835,13134550210372281212969),(1836,1607818055877165076),(1839,140754200355017),(1840,117112082899092),(1842,237502900961340),(1843,140754200436967),(1844,140754200355045),(1846,122060220809351),(1848,136905372795105),(1849,9335137996365948010660),(1851,9445872500154972758173),(1852,117658348167263),(1853,9335137999112780685444),(1854,153936527040529),(1855,169334790389813),(1857,1139528917520589001),(1858,1139527817807241369),(1859,1139528917520195737),(1860,8892375592454497796232),(1861,8560329692229227577479),(1862,9335178518314481852525),(1863,138003609215111),(1864,1153045214430617760),(1865,1031445275242733716),(1866,8449599694788474871961),(1867,120960574455955),(1868,77380144799411770892746909),(1869,1031441426146295955),(1870,1040457421158686884),(1871,5192923325414011220622115417260184),(1872,1261048029516038161),(1873,8781695141207319584934),(1875,1135039063399170237),(1876,136904701313193),(1878,13577312605488242360361),(1879,1711436585126035509),(1881,139104932995273),(1882,990910129816969369),(1883,62871706577752443885592712),(1884,72845344589573134576918664),(1886,8892362086054467592393),(1887,69521425950599287018160262),(1889,1031445275377049801),(1890,9335137994715606622356),(1891,70126147096801536703266948),(1892,8892375602350102446216),(1893,1031441426146336915),(1894,1884227),(1895,1139547611097530552),(1896,15436079171),(1897,10920940906132227260433),(1898,1139534415078768836),(1899,7859141737249454194841),(1901,1040455223679312073),(1902,136905372770488),(1903,169334790922293),(1904,8560226109437932765193),(1905,1121524408776425544),(1906,14906410433264178561068),(1907,1035908187637710969),(1908,175930249560117),(1909,7859249834636969386117),(1910,111225344864159680141066285),(1911,136905372770457),(1912,563009333559541845),(1913,71335183677961894102401192),(1914,209461126332464),(1915,127008962560169),(1916,1121513417351659677),(1917,17614238560735380151456110419145769004),(1918,206716307120201),(1919,981897982155882520),(1920,1013429776953188487),(1921,76473413523137769741950997),(1922,1585320401322975249),(1923,508939745993367572),(1926,193520556818509),(1927,175930383761439),(1928,16712007849),(1929,1153060607592603709),(1930,139104932864153),(1931,9335178538108174434461),(1932,16711983273),(1933,1080990362929848399),(1934,1013429776953188485),(1935,139104932995303),(1936,17181909145),(1937,139104932995241),(1938,2515281262251981731506388558430236),(1939,1008926177124515936),(1940,29961965646353279914391515904291907012083186728964),(1941,279249567927705617),(1942,7859258844035449143429),(1943,1884281),(1944,7822122094977765023765),(1945,954848886466486293),(1946,103915929854108),(1947,1116982327584538756),(1948,119687567288493311217205314),(1949,15435874391),(1951,15089945617330315075628),(1954,89464348029142593159110664),(1956,828750302635253896),(1958,207259619721224),(1961,1139534415213011140),(1962,11363649242107258052628),(1963,120960709206149),(1964,1139534415213011077),(1965,8892371098750475092164),(1966,1387177408263913492),(1967,1711436585126027349),(1968,89464347903039054343864345),(1969,1337624618693206057),(1970,1878047777884643353),(1971,60148044490977614657822788),(1972,1842034377115516977),(1973,1085497268072390852),(1974,32040297639337375192899590),(1975,124809201172684),(1977,1387137825308483604),(1978,119688268305299409180672066),(1979,9335047906772287815708),(1980,1783483730783207455),(1981,572010482547023901),(1982,626467786025566774630070681732),(1983,1153060608063275196),(1984,9298172442926567202940),(1986,1035947774888738918),(1988,981897982156013608),(1989,4169419053360532922388),(1990,1819512527668027438),(1991,8855247886883912065045),(1992,810733705034899477),(1993,8412399899736201928725),(1994,2150158270771006118243477641142318),(1996,107599010140684363212816420),(1997,2150158270771006118244577152696351),(1999,16980279383),(2000,6678405983748827086872),(2001,702630817612669013),(2002,139102516387987),(2005,9334881263145949888674),(2006,15089819494548301324294),(2007,122106193763037307189305397),(2008,13577375657532561621039),(2009,10773348932546904498180),(2011,75264487748623469882228902),(2012,9150287705672744869909),(2013,1035908187637710935),(2014,126455917830196),(2016,136904567095465),(2017,1585388572453380169),(2018,702645113209921557),(2019,257522055503875433702671679496),(2020,8264843990133075779605),(2021,37783101282028116575985681),(2022,80273342496855),(2024,34155880975208076122726420),(2026,1445711009280237588),(2028,8892375605650314879142),(2029,9150598491985956544632),(2030,382843353399721992),(2031,9150598490336890331256),(2032,9335137992517052792977),(2033,257522055503875433703409877000),(2034,3023169),(2035,37783101295547712826679369),(2036,34156213156237182746738736),(2038,13577312604388730724400),(2040,5111761501465225093730987721425028),(2041,34155991655681863155089425),(2042,1932099771653857353),(2043,76170148564171179724021801),(2044,14228332628),(2045,70126184003803232857030790),(2046,15301640279),(2047,74961702832839809687953528),(2049,1139528917520195732),(2051,109412279795844),(2052,138549136490620),(2054,2535563671855448907461402672087084),(2055,1585329197751697425),(2056,4169234390381238558728),(2057,1265558228562255897),(2059,77380144848956864352297136),(2061,1884247),(2062,34155991511547983381561352),(2063,1116958684795887703),(2064,9335169517714511872120),(2065,14093884491596093440031),(2066,8117288054694178029629),(2067,3726625148993387438100),(2068,3726656680787848798228),(2069,107603142170822826023886889),(2070,99135754568056224505733137),(2071,1121528814003601508),(2072,128452537793668148296753200),(2074,139104932921569),(2075,140754200338633),(2076,8560320698775479427205),(2077,1153060607593504956),(2078,21103786620225480697445307646606786604),(2079,9150666049822886010953),(2080,8560320698774204096645),(2081,1040457421494231173),(2082,1878056573507805204),(2083,1044962122512343215),(2084,8855482117502895767718),(2085,544975689837912084),(2086,981897982156275784),(2088,572025878662783007),(2089,9335065932723455115348),(2090,1040457422299799716),(2091,13134568225872583925796),(2092,140754200436965),(2093,7822131124719961407541),(2094,71636566447463096423882820),(2095,571990141581910036),(2096,1139532216055480348),(2097,1026935627428962436),(2098,1139534415614607388),(2100,74961259836229473207877752),(2101,8523413689382341042342),(2102,1031444175731146949),(2105,1080989268317118505),(2107,76472970819349935096955080),(2108,136904701190297),(2109,139102919499972),(2110,1044962120633180246),(2111,10773348923201055662093),(2112,9150485859658302169097),(2113,1950114168015593513),(2114,77380587593335930254500013),(2115,65894242622850078675615876),(2116,238710573406298120),(2117,1139547611097014425),(2118,9445872497405590012092),(2120,136905372786913),(2121,810733705035423876),(2122,3726481016211514793992),(2123,76473819383094721889534152),(2126,732933046185504256289761730596),(2128,1585320400316342301),(2129,175930383654953),(2130,8892168410377017901201),(2131,126458870620256),(2132,8560221605838170685575),(2133,1261037035473543173),(2135,990909029164490905),(2136,13422764104),(2137,1010265461698437987236542169117),(2140,8449626716386238996644),(2141,1080973870188404841),(2142,65894242622850079749456006),(2144,1044949476249731207),(2145,10201391128),(2146,64381978300462753186365464),(2147,1085487370991116421),(2148,122406174444903459155230726),(2149,70125372288514444963946661),(2150,15033376864),(2151,8707894651364685815941),(2152,11275132968),(2153,277330607474187983474303238160),(2154,15033229408),(2155,15436873824),(2156,16643981415),(2157,13422616648),(2158,1335449),(2159,1335320),(2160,1139543212379906212),(2162,80273342496889),(2166,1085493418573504675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3160e483810af5 0x69c2468dd70d09 0xa642ae8087018a 0xbdc4e883ef0752) (w 0x2dd40984087814e 0x1c843c883bb10ba 0x29e34a8811101e 0x3ee4062c28114b1)) (q (w 0x5e6437891112da 0xeec0c984511209 0x23fa0cccb8b00ce 0x154443142239a2e) (w 0xef422084510332 0x1dd43c882230776 0x66634a8811101e 0x19c137cbd51a2d))) (q (q (w 0x21bc488896d063f 0x88a0ccc16d0332 0x2b40aa81351716 0x1c843a087910ffa) (w 0x203c40684410eea 0x5e434a80a71022 0xca410c823b0142 0xbec37081270332)) (q (w 0xb1c26284c10986 0xd401780390d0a 0x15ec556848b06b6 0xa642ae81c9001a) (w 0x16fc2de85c10b2a 0xea405f838d0b86 0x274404382f7074e 0x28617b83a911d6)))) (q (q (q (w 0x21ec053c4e10d5d 0x330c35841559226 0x29c7d0417992de 0x5e482580a790e2) (w 0x1a5440389ed02aa 0x2e41aa80ff014a 0x15c475382c7018e 0xa6404380a10bee)) (q (w 0x170c2df85c10b2a 0xea405f85bd00fe 0x2c6c475408793a2 0x8cc35889828143) (w 0x1cbc25c81bb0cc6 0x11143bc87810e8a 0x15cc1b58089089a 0x1d044f687910bee))) (q (q (w 0x2044403880f0af6 0xa04619869506b6 0x24dc151855d0ac2 0x4841aa81c90036) (w 0x24044ae885f1302 0x56417b80a1010e 0x165425683a9074e 0x1fc2e185bf0b82)) (q (w 0x6e05f838d0b7a 0x21e58d810d200d 0x21844c98c3312bd 0x16fc4f540a19206) (w 0x274a00dc0bf0036 0x2fc2de85bf0d16 0x29605f85bd1322 0x2fc2df868b0f4d))))) (q (q (q (q (w 0x18ec119826a82ab 0x1cbc32b81bb04b2 0x1e043bf85f70f36 0x1114044857b0ef2) (w 0x3d841b581a9004e 0x1d043c887fd185a 0x2044407880d0eea 0x284140835b0d2a)) (q (w 0x21844c6899312be 0x15fc2b081551206 0x17042ca82a30aba 0x12441c685c30b7e) (w 0x16f403f80870036 0x32013c0a5017e 0xf4486784c10832 0x21c0908354810f))) (q (q (w 0xe9c2428ce70d0a 0x157400d80270752 0x2fc2de807f0532 0x9e0d387fe8037) (w 0xb1c35f84191d4d 0x4141e881c9219e 0x9e0908026810f 0x12143428129010e)) (q (w 0x2fc2de82990aba 0x1aa41f98648810f 0x28613982168113 0x2fc2df808713d5) (w 0x2fc2de8246810f 0x5565f58860814b 0x2044390868b0242 0x5e6052810d1dfa)))) (q (q (q (w 0x16f458d81171881 0x4a40aa4199817e 0x69e17d8d1682ab 0x6ee62081c9058e) (w 0x1dd4345829902aa 0x16f477e88110e42 0x5e40cc80bf014a 0x1dd409481ba82ab)) (q (w 0x16f414c86951022 0x165434585c112be 0x5544af8121017e 0x2fc34580a50b82) (w 0x2fc2e188cc82ab 0x1d7c77e415582aa 0x6620ddc06702f3 0x2ddc42a422381d2))) (q (q (w 0x4a46188fa08467 0x286c5bb886110e2 0x31c3458695100e 0x19c7a68efc8477) (w 0x8cc11d895d10be 0x16540aa80c70446 0x21c05f85c30b82 0x3fc62040a5814a)) (q (w 0x2c6c4a4415581da 0x2aea111c0bf0b7e 0xbec137423397aa 0x16f44e98299058e) (w 0x2444111886f00ce 0x16fc052896d0b86 0xae211dc0bf0b82 0x165411d826b8352)))))) (q (q (q (q (q (w 0x19c2de89d30502 0x170c488822310de 0x17042df80a512da 0xd42bd423b817e) (w 0x13432b80ab0bee 0x5543138193008e 0x6a444985931346 0x211c0e9844108a2)) (q (w 0x30ac4408f61183e 0x1e3c3fe87730bce 0x4cc38e871f0e7a 0x19c4e982810aba) (w 0x8ec063896d1222 0x2944ec822310de 0x16fc2de85c10b2a 0x21c00d80bf0b86))) (q (q (w 0x22dc11989da806b 0x21bc4c98067024e 0x274c11180010502 0x17044c0891112da) (w 0x2fc2e185bf0b7a 0x3eaa026c035010e 0x8aa052c1e305a2 0x54c2bd861b1472)) (q (w 0xb040aa8039059e 0x164c3218acd058e 0x31040e48663014a 0x157418d8129024e) (w 0x2fc2de807f0532 0x218200dc0350036 0x34c2052c85f0002 0x221c14085730646)))) (q (q (q (w 0x406b899112be 0x2fac4ae40ab818e 0x1c8414c8b770156 0x29434a88110e82) (w 0x240400089028157 0x6c055c0ab0267 0x16f42e085950332 0xd404380bf0b86)) (q (w 0x434055401b809a 0x17042ca801b0242 0x21c05f85c30b7a 0x2b200dc04d006a) (w 0x15d201ac09f08ce 0x13cc09f404da0da 0x21e24384a70946 0xac543867f094d))) (q (q (w 0xf6c23d86650106 0x315a055c5c707aa 0x3c486240bf953a 0x66613f8c1e82a7) (w 0x1adc12883ff148d 0x1eec6cd834d068e 0x3dac64690e08447 0x133477d423b8c1a)) (q (w 0x946786853d0a82 0x2502167c6871175 0x1fa17bc4eb09ee 0x13e48294329a1da) (w 0x22e11b808a8677 0x2f211bc11b14a1 0x3f40a940bd8342 0xdae0c7873282a7))))) (q (q (q (q (w 0x32ea1ddc5011c79 0x122c20143bd8b7a 0x100e36d856e877f 0x87a246c4f11979) (w 0xe9c085421f88ce 0x12c62d18b568217 0x3eda259c5ed0f45 0xfdc57244c38aba)) (q (w 0x5ce1c7817287ef 0x299a1b7c59b06dd 0x9fc79544c584fe 0x15c60658b708adf) (w 0x84e13d821319d9 0x2b4a13dc5af0ac9 0x374538456580ce 0x88e6c882228ae7))) (q (q (w 0x15ee43880dd125d 0x138c1aa80c305a9 0x157477b81e1041e 0xdcc46240c380fe) (w 0x16161868dcc841f 0x18922c3c35b1dc1 0x3462045e79502 0x3b6c1b983f68bdb)) (q (w 0x19342bf87a5079e 0x189610c8c988c3b 0xf5231dc4bb0d65 0x2a1c1ce86431506) (w 0x112c4e646438b96 0x17041bd85788caf 0x15742e08a228cc7 0x11be049846e8ccb)))) (q (q (q (w 0x1aa623384732099 0x41e4357c68d12c9 0xb40f346b792e2 0x6441648e03027a) (w 0xc3c6618a49070a 0x246c173812d05f6 0x1b7c4b586db12de 0xcd408988a483cf)) (q (w 0x1ac44108775068a 0x1abc1738c71166e 0x1adc47f828103ce 0x1b6c36f896f12d6) (w 0xb9c34e891b12e2 0x1b7470f41e79236 0xd160778e9685cf 0x3e121c2c5d11ce1))) (q (q (w 0x15642ad86b788e6 0x3a7a35dc19318d2 0x3f8432a448d891a 0x2d2c7488699091a) (w 0x25e41a280f70202 0x1b6c35d898b0002 0x87a246c1930a02 0x64c280855b18d2)) (q (w 0x195679789bc843f 0x262c63486bb8db6 0x1ada35fc1930002 0x1aec2ad46b788ce) (w 0x64c28086bf0d6e 0x119c29385528d6f 0x1adc35d821e88cf 0x3f84246895a8d77))))))) (q (q (q (q (q (q (w 0x1a2c4de86db13ee 0x1adc4bc86bb1316 0x262a246c5010326 0x234c62846b79e76) (w 0x10dc52685271f0a 0x2ec28088e11ea6 0x249235dc6b70db6 0xb7c6a689090362)) (q (w 0x2aec3b687d70ad2 0x18644dd89a9050a 0x15a62fb86db0c26 0x131c2a88d29096d) (w 0x15a435fcf850a4e 0x3c5c369867b1382 0x14040c3816b115e 0x2ec6ef848d107e))) (q (q (w 0x1b6c35b86990b2a 0xa1419a87348e5f 0xbec19189bb124a 0x27043b48471115e) (w 0x3a442aa8f850a52 0x1404063872f0ab6 0x1b6c05d848d107e 0x3040b6472f8d6e)) (q (w 0x306294854913ea 0x19ec0608e8f1d7d 0x103c208846b0d96 0xfac36d80bb0a02) (w 0x22bc82f89c08183 0x156c433818701ba 0xbec36d85011552 0x1aec4bc8323124a)))) (q (q (q (w 0x18c14282328823 0x39dc4b289bb115e 0x131c33e89c110ce 0x3047c281390a4e) (w 0x123441f85010822 0x1adc6ef86db0176 0x15a445740c18e5e 0x270435f8769030e)) (q (w 0x30478b86d30cf6 0x377c05d86990b2a 0x123441f85010db6 0x11ac1d640c18d6e) (w 0xfac2a88e8f096e 0x30432a44118cf6 0x123617d8a608183 0x39c2263c68d137d))) (q (q (w 0x1a344ee45498bba 0x195606e8b6c8ad3 0x3aa435bc569137d 0x1aee48982df1226) (w 0x237a35fc5af1e89 0x46c40b45cd8b9a 0xb841a746cb93ba 0xf542098db8869f)) (q (w 0x1a4452b89be8827 0x240038b5b0256 0x35c70282c3112a 0x265443888f3018e) (w 0x1cbe124829905b6 0x16bc7b0878d0e71 0x6a46c58b428e67 0x36d412482db0e66))))) (q (q (q (q (w 0x1aec140834f10e2 0x1d7e11988b88e67 0xa04399872f024e 0x9246a687ab13ba) (w 0x19c0f485371b6a 0xd3c43886bb12de 0x9ac5a6472f9366 0x16bc1a7887100ce)) (q (w 0x9ae4b786bb1366 0x225427d8a4d1741 0xa04135892f01aa 0x260c35d834f10e2) (w 0x12c2399c0c70e5e 0x26541ad8b0b16de 0x225427d8a4d0956 0x35344df892f01aa))) (q (q (w 0x14dc4ea87ab2122 0x25bc1a788710d76 0x31c39789831366 0x3f1c49744b18e66) (w 0xd3c43880671a9a 0x25bc35d89b30b5e 0x28c435f47338962 0xa041a7887100ce)) (q (w 0x48c3af47798d76 0x14bc13581050fda 0xa044ee87790492 0x21c435d896f00ce) (w 0x1cbc4c189b3069e 0x13ec2ad426b8962 0x212444a819308fa 0x1ccc497827f212a)))) (q (q (q (w 0x9ac4ea87ab1a9a 0x21c435d896f00ce 0x1cbc4c189b3069e 0x6c35b426b8a6e) (w 0x2464193447d84d6 0x13ec5f34327912a 0x9ac1409009064e 0x25bc23e892f0d76)) (q (w 0x277223ec34f10e2 0x19c23e88b90466 0xa044b7834f10e2 0x23740f5447d8d76) (w 0xc9c06b8a590492 0x3632193c067112a 0x12c616d82991c46 0x1c7c3b98abb1af9))) (q (q (w 0xc9c258857b026e 0xa042da806713ba 0x11f44c186bb04d6 0xc9e1a7887112de) (w 0x2e821a7c3ab11cd 0x1eac82c4327864e 0x14dc135832713aa 0x36dc6ee83d484d7)) (q (w 0xe8476d8f81064f 0x1adc13588f30b96 0x13ac70d43ab9742 0x13241b5447d890e) (w 0x41541bb88e486d7 0x3ce485944b18aba 0x1600286ef0dee 0xcf6033833d026d)))))) (q (q (q (q (q (w 0x1ade4c5868d132d 0x117626884df08b9 0x1aee637881d1841 0x262a397cfad0f11) (w 0x19c4f047338036 0x207c0738d768ebf 0x39e50d8a750f96 0xfec6bb8b3d0f95)) (q (w 0x5a45ce80e7092a 0x24c2073c91d123e 0x35ac46a874b2146 0x249c3ba87210f76) (w 0x2e746cd8497122e 0x1de648f8169123a 0x1de43ea8bf90cd5 0x247448f8169173a))) (q (q (w 0x35ac643866a8ef3 0x208440f87210fa2 0x125c06680db0ef2 0x5a45ce8917124e) (w 0x1de6073891d123e 0x143c1f48fad0261 0x1f2c6b5866b0a2a 0x1de43da8a1b0e42)) (q (w 0x24740b48b9d01ce 0x39e48f8917124e 0x20843ba877d1261 0x18145ae41699b36) (w 0xafa302c279061a 0x145428783e91a1e 0x109c48e42bf933e 0xcbc77a86b08a1f)))) (q (q (q (w 0x109c5dd45158602 0xe946d74779923a 0x237c0148856874b 0x1fec63d8abd1242) (w 0x17e42d4865d0ff2 0x53c42d477f97be 0xfc0478091049a 0x1bbc0b781750e9a)) (q (w 0xfa417d8301061a 0x2b4406684c91eea 0x2bd42f986b1018e 0x286c3eb89ed0f1a) (w 0x16a448b89271186 0x125201fcbdf0bf2 0x1aec53a8301201a 0x2d6412c85670fba))) (q (q (w 0x1ce43fc8c2b0d9a 0x19c14085f90b52 0x2c840c9803e8123 0xa442b80910f1a) (w 0x111422a89211066 0x2cec3bf8451089a 0x158448b89271236 0x2f7a01fc28117be)) (q (w 0x3362d487d71ae6 0x2eec0a7c5cb1c2d 0x110401f80cd06b6 0x16147728930819b) (w 0x1e5c3a287a108b2 0x249c26a84d109be 0x10943b683b1122e 0xfc06687f916b2))))) (q (q (q (q (w 0x24944fc892d0ef2 0x2cca0b7c28117be 0xec40bac9310a8e 0x27e44968779007e) (w 0x143468f444d924a 0x39c3358a870742 0x189c0b7844d1242 0x3343e587f916b2)) (q (w 0x12441408bdf10ae 0x24b43bc803f0b96 0x1252066c92513f2 0x1f41ef835b1646) (w 0xa449084d508ae 0xec45ef8441019a 0x24b43bc803f0b96 0x1d8203ec92513f2))) (q (q (w 0x8547bc40cd842a 0x35dc0ba892081cf 0x1f432e88010fa2 0x24b43bc803f0762) (w 0x17e42d4828113f2 0xfe346892517be 0x24c203ec4d50a1d 0xe3c43f403f807e)) (q (w 0x175c01f892282df 0x35ec35e41759256 0x3d840e981a91876 0x19c55e873b03ea) (w 0xe3e46a849683eb 0x319a226c28f2149 0x1b7c5354459830e 0x12562a48bb9123e)))) (q (q (q (w 0x7d43b78abb1161 0x23e414085b515c2 0x24c448d84951256 0xa442b8bb9123e) (w 0x31c38544d19e32 0x23c5b2816d0f16 0x310c0a6811f071a 0x6342a98441176e)) (q (w 0x246c49188c30a52 0x2edc7b38c42829b 0x169c2fc8b3b0882 0x13444918fcb1066) (w 0x247401488571236 0x247c24a892b012e 0x5b649882491772 0x1c2c61080c72049))) (q (q (w 0x2a8a26fc92313da 0x137c41386d702fa 0x154c286829b0126 0x64c44f833502da) (w 0x1324270887d029a 0x3f2c47c8833172a 0x246c2688923007e 0x1254495802910ae)) (q (w 0x24c404b891d0492 0x2b82014cbb9123e 0x125449583b10a8e 0xa60148bb9123e) (w 0xa412486ab17a5 0x5b61d08ae0829b 0xa4490807d0491 0x428c10a874680fb)))))))) (q (q (q (q (q (q (q (w 0xc043ea87750e42 0x3bc456d853d046a 0x245c4938bf310ae 0x23e403e80291242) (w 0x25c48e850d154a 0x24aa04bc2491262 0xdd44918ab7007e 0x122c6ee837b005e)) (q (w 0x23e4461816d096e 0x3ef204bc097154a 0x8cc44f416d8d7a 0x20cc093827f00c2) (w 0x5b401683df08f6 0x24c4090812910b6 0x2a940a6809711f2 0x1f520b6c11b10ae))) (q (q (w 0x11ec6bb88331672 0x25c47c83df0882 0x2a94124814d0a1e 0x46c42b80291242) (w 0x19ac5098930812f 0x1c8430187730faa 0x249c09a87190e3e 0x143c03e8605122e)) (q (w 0x15401489210492 0x5a40b68923012e 0x2a9447c807d0492 0x5d204bc11b10ae) (w 0x2a9447c80970bba 0x37fc5518930812f 0xa4490845100fa 0x16fc2ca80971236)))) (q (q (q (w 0x24ac140803f1246 0x361201fcaa511f2 0x19c213891d1676 0x246c55288f900fa) (w 0x2c9401f85d1012e 0x22c201fc857181e 0xfc213891d080a 0x2a9447c80971236)) (q (w 0xa44908917124e 0x2aaa014cbbb0492 0xfe33f8ec7005a 0xc3413c8da70f79) (w 0x25e18789e280fb 0x1fea0a6c76306d1 0x38543138ead03ea 0x5a62da828108a2))) (q (q (w 0x5b630187cb0cad 0x5d6221839116c5 0x28d41ca853917c9 0xa450641f58dee) (w 0x15d420c8ac88053 0x1e6451a81348493 0x344c32b84ef1a56 0xc062e084b08537)) (q (w 0x1cca186cd1f0191 0x1cd21bac9930d12 0x14c1ed4391860e 0xc361d0830c80a7) (w 0x2321cac6dd14fd 0x7e11a815b003e 0x3b5a046c54b07b5 0x310211ac29905b2))))) (q (q (q (q (w 0x310216cce0501d2 0x2802213c10101de 0x3740ce44958202 0x12c628f8b50833b) (w 0xf52268ca170221 0x4a401344df873e 0xa45908f30804f 0x151e34587e48a1f)) (q (w 0x1d6a1cec39d1eb5 0x162463b456781ba 0xd541ea41e583ca 0x161609481211bba) (w 0x41f22c4c5251c6d 0x1a2c4c545f38b8e 0x116c3f486068c07 0xc2c1ab43ff87fe))) (q (q (w 0x4aa22dc4a5131e 0x1a2c4c346078912 0x1c2e3728e688d77 0x7b668b81ed0ee5) (w 0xe5a399cb850699 0x428c5098a470886 0x1d1617e89e88e6b 0x3dcc32b8d270e6a)) (q (w 0x1c8452e87730faa 0x37409b87190e3e 0x3e341e3473580ce 0x361c5d043c7a146) (w 0x30342df855d09c6 0x1a3c42989948eb7 0x13427983450a46 0x422439a88951306)))) (q (q (q (w 0x272c4aa863d00ce 0x1d6c4b781a913ba 0x197c2ba85770076 0x16fc2ae8a871cd2) (w 0x3c64489801b0052 0x1d6e2df8c0710e2 0x2b523b0cff910bd 0x213c08e852310a6)) (q (w 0x6c014887320a2 0x20623b1c55d0aee 0x221c27984a5018e 0x257c24380672112) (w 0x25cc4818377009a 0x1a3c6ee85770352 0xec3b18b0f0096 0x197c2ba85770342))) (q (q (w 0xc2478c8c071cd2 0x6c014863d0eb6 0x6862df855d150e 0x383232fc1691205) (w 0x40e456f83830832 0xa8462085bf0aba 0x14dc385475b8aba 0x301c43841a18342)) (q (w 0x1d8e3118ef28e17 0x21b44ea8b0f12fd 0xc1c0c288868ef3 0x160c39980a91152) (w 0x1104241904704da 0xf6c62789970c86 0x14dc00d802907be 0x6845758a870c4e)))))) (q (q (q (q (q (w 0x393c70685f70aba 0x393c09982810b7e 0xdec3318033005a 0x15740d085bf0dd2) (w 0x47445440a98036 0x4cc4cb82810b06 0x48400d86e90c4e 0x68454380a91882)) (q (w 0x2a62ae85bf09c6 0x2a416f90430185 0xb442c740a98b7e 0x16fc2ae80c398e2) (w 0x34166831a8c87 0x86477986191782 0x2a1c32183a7189e 0x3c640d085bf0aba))) (q (q (w 0x257a321cc710036 0x190c09980a502d2 0x68437480a91e32 0x1cd448740a98036) (w 0xa44a68f1912d6 0xb4433241698036 0x25fc4eb81691892 0x564054899110da)) (q (w 0x301c0d0801b0dd2 0x197c4af40a98b7e 0x3c644a741699e32 0xa8481c8c408c87) (w 0x86477986b90d86 0x214c242810b0c92 0x16fc00d8f190d32 0x5a44c8410b8aba)))) (q (q (q (w 0x6c0d086e910c2 0x2a460386430216 0x16fc2ae8a870036 0x2a60d08f1f0342) (w 0x72c1f58007069d 0x383435e8ac90486 0xa5a085c5bf0aba 0xa44bf8f8f0612)) (q (w 0xc2406e829682d3 0x9ac58c81688343 0x72c1e2802d1c9e 0x17dc35e81a90486) (w 0x16fc60380291c1a 0x68448041698036 0x1b94135816910aa 0x17dc0148c071cd2))) (q (q (w 0xb472783c50352 0x6c70682430396 0x2ea0b4c5bf0d7a 0x3fcc41d41a18db6) (w 0x11fc06e85b5015a 0x2684431897512c2 0x2a3c13681a1120a 0x122c57b822b208e)) (q (w 0x157430c800d0d46 0xcc0148c0700fe 0x72c0168e4f078a 0x1af400d8e0d0486) (w 0x5a41d3838d0b7e 0xce2df855d0186 0xc6c62782190ec5 0xb4461d83a7001a))))) (q (q (q (q (w 0x16fc2ae8c71059a 0x31c463680270036 0x16fc2ae80270702 0x221a019c0a90066) (w 0x2644481897306da 0x240462f887a8187 0x25fc62f889082d3 0x64c01481691632)) (q (w 0x247f881e5015e 0x10f43ad8685091e 0x22470882cb07e6 0x313c26186491506) (w 0x1d8c10c821d047a 0x157436d83ab0836 0x6c2df8c0718e2 0x1b920b4c5f71cd2))) (q (q (w 0x5a2135c9870dd2 0x143c0c04169882a 0x25120c0cab10052 0x240c4b988870502) (w 0x2bc0c981811322 0x3fc41ee81e500aa 0x38441f5843d0eb6 0x130c3248a830112)) (q (w 0xec10c821d189e 0x15dc77986210352 0x1b6c1d581690472 0x301c734855d04d6) (w 0x22600d80290b7e 0x2b2420783df0215 0x72c01685bf0aba 0x1af400d8e0d0486)))) (q (q (q (w 0x1ba436d89868217 0x42c0448e1482d3 0x16fc6038e6902d2 0xeac4d240898036) (w 0x2a401980888217 0x15d424f85768067 0x2262ae85bf0c22 0x183c14f8aad1e4d)) (q (w 0xf3c0448ef30456 0x15742df8ac50036 0x269c274909111b2 0x3c6405480332122) (w 0x2261848d1a8067 0x36406589c903e9 0x6dc3c58cf08153 0x169c02f836501b2))) (q (q (w 0x606696819a82d3 0x134c0c0878d0ed9 0x6de1b0845114e6 0x6dc2a0878d0f95) (w 0x13543d741b788a2 0xa0c5678e3483cb 0x38e41a2801883eb 0x8e6239855a843b)) (q (w 0xa2135c5a90b99 0x3dec014426d9296 0x90607e8240852f 0x153c64182611965) (w 0x332c18584c90a9a 0x2d345bd89391c0a 0x353414c82db0bf2 0x54c0948ad484c3))))))) (q (q (q (q (q (q (w 0x904439859504c2 0x1fc16d8d4d0d3e 0x1a7c12088550502 0x2fc03f82db1a9a) (w 0x2fe0be80330546 0x39fc1708df90279 0x1ff446d8831032a 0x3084410881d0e02)) (q (w 0xc2442a8d9311fe 0x5f405f80291296 0x9865448c20817f 0x2db453a881f0d61) (w 0x9861848260853f 0x23fc418836111d9 0x337402a8c6b00e2 0x38443d8191027a))) (q (q (w 0x21541708261018e 0x2fc3b0817d1296 0x79e61781e68543 0xbec0f38c2f10b9) (w 0x1d845a682c30352 0x8da0f3c0290532 0x309405342cb81f2 0x217443083610252)) (q (w 0x315c2fc86ab0596 0x3a408b8018814f 0x79c0538ab101f2 0x2a7462b869f0b2a) (w 0x2fc3b082a10052 0x2fe08d8c04814f 0x3a60c880f51bd1 0xcc05380bf10c9)))) (q (q (q (w 0x31c0d48b4c814f 0xd843eb878d1f32 0x79e2fc829e817f 0x9840638a4d179d) (w 0x252c60a890109f6 0x26d40948c0284c3 0x258a14fc4fb043a 0xc2414f82a1863e)) (q (w 0xe946db88ea853f 0xb362e584790742 0xb34062c0c512c5 0x3741848ffd1312) (w 0x4042166c29f12ee 0xb3441e431b80c2 0x25dc06e83090636 0xcc1308907053e))) (q (q (w 0x3812130c0a702fa 0x3be427d81030616 0x30ba14fc29905b6 0x2d3416181a905f6) (w 0x2fb2166c29905b6 0x245416681550252 0xb6c62b88ff120e 0x9a2166c29f1202)) (q (w 0x1dbc39d909d0326 0x2d6c62e832b12d2 0x24e40d48ccb05f6 0x1fc14c8b4d0586) (w 0x9a616d8c5720e6 0xcac06382811769 0xb341348155117a 0x5f401982610052))))) (q (q (q (q (w 0x350a130c0a7025a 0x22f40918c37187a 0xd4548826e84d3 0x332c1e2843f0c0e) (w 0x2d3467f8939195a 0x2de408282fb0c4a 0x14bc34f82690032 0x315c14c812d0d56)) (q (w 0xd847cc426f85b6 0x307c4458883110a 0x1ce439e87d70ee2 0x6a416a81d303e2) (w 0xb6c3558b4d1822 0x2f1a166c2810532 0x2cb4441431b83ce 0x17e4061831b12ba))) (q (q (w 0x25dc596888a8187 0xdb444140c38186 0x34da0f3c5f903ce 0x2574453831b866a) (w 0xc6c4da431f930a 0xc7c0f38963115a 0x30dc61f41e78502 0x49c0f381d305aa)) (q (w 0x31c14c86ab0186 0x315c839826f059a 0x5f4053826105b6 0x30e5bc82fb0066) (w 0xb3406180b90211 0x5f4019907304de 0x315c13080a7025a 0x237435a40c385b6)))) (q (q (q (w 0x29d4637881f0ada 0xd842708cef0f62 0x307a084c8ff1202 0x181c3ba80350e26) (w 0xf1421f8625052a 0x33fc49c88211996 0xc3c3588b4d0586 0x1a7c1348e0f0f8e)) (q (w 0x17e42d381090a5e 0x30c483887b11fe 0xcc16d829918ae 0x29c09686ab02fa) (w 0x35472a40c384c2 0x20846f74109862a 0x79e483887b0212 0xc541408a99183d))) (q (q (w 0xb3601480d504df 0xa4166894b1115 0x29c0be803303ce 0x29e061802904c2) (w 0x42740c986a90ab5 0x257c82281a10e72 0x1b6c29b8f771106 0x7a061cfd10362)) (q (w 0x28c1e381f50e0e 0x1c3c3b884550f5a 0x87c39f873d106e 0xa0403389850d7e) (w 0x374287895d12e6 0xa436d81b10186 0x312c8398f150dd2 0x30e2948e76803f)))))) (q (q (q (q (q (w 0x1c7c3b98abb115a 0xa0403389b5026e 0x222c4b1898901ba 0x1b6c625801f12ee) (w 0x7e78a86e90052 0x15642ad84731f11 0x1c6475088310326 0x3740d083610ae6)) (q (w 0x240409988ff0a02 0x312c00f890710f6 0x3bfa00fc0290db6 0x64c2ac855b08e6) (w 0x24f4789856c83cf 0x79c84e87390fae 0x41cc0d883610a02 0x21743b0884d0342))) (q (q (w 0x7c052885510ca 0xcc01486e902b2 0x1b6c6258f1502fa 0x377a00fc0a70756) (w 0xeac00f81e785b6 0x36d44af401f814e 0x4cc4c480a512e6 0x31654a80c483eb)) (q (w 0x3144808f651749 0x31601481570a1e 0x21943b08f911529 0xa40ab80c510aa) (w 0x7c0f38029060e 0x312c78a817d0066 0x17ba00fc0a70756 0x1b6c6a68c4b1e2a)))) (q (q (q (w 0xa0439c8f60818b 0x2184328895f208a 0xa406289031312 0x255c6a68595018e) (w 0x1b6c00f90350806 0x29c1d58f151896 0x25fa00fc17d0066 0x25ac4c88db5018a)) (q (w 0x3c5462586e910da 0x1afa053c029135e 0x211413f83091ec6 0x43402a8c4100e2) (w 0x31c0c88e03027a 0xb843ed8a691122 0x25ac6da836110da 0xeac4d780290362))) (q (q (w 0xc9a062c90f014e 0x3b6c33383f708d6 0x172c5de89910742 0x1fc2bf897f018a) (w 0x12142a284a2818b 0x79e72f82ff0a96 0x224441087010221 0xc2426484fb0d66)) (q (w 0xb36347899084c3 0x79e03f89d703ce 0xb3218dc485177d 0x212166c9d70236) (w 0x105c05780b30132 0x22d41c3818d0816 0x98478784a31c52 0x9c484e876d0612))))) (q (q (q (q (w 0x6c443687391ec2 0x243c839896b135e 0x79c166831b13ae 0x243c05383ab018a) (w 0xeac184893d0052 0x243c4d78029014e 0x74c62c8daa810b 0x10fc09582d5006a)) (q (w 0x304449c8ccb078a 0x19c3128295169a 0x31044368b79020a 0x1a7434f82690482) (w 0x1fc6ef829f0a5e 0x315c839896b0532 0xd6487808505b6 0x3c3a04cc4e119f1))) (q (q (w 0x4d445a871f0ee6 0xb0c17d8b5b14ae 0x29e4eb829900fe 0x55434781291321) (w 0x26444889d7014e 0x243c0338ddf0756 0x315c4b589af06c2 0xd44bf808505b6)) (q (w 0x29240918c408133 0x1fc52b8b5b16f2 0xb62053c29905b6 0x66442281951bee) (w 0x138435988210eea 0xeac1348891061e 0x2644368f1501d2 0xb6c14c803512fe)))) (q (q (q (w 0xcc00f890f010a 0xb34436401f82fa 0x243c00189a0806b 0x315c4ab4035806a) (w 0x266000897f010b 0xd64eb868f0069 0xd3413c827304a1 0x4c2057c5191b32)) (q (w 0x110c3cc83e90152 0x14f42a08f0d099a 0x35ac3c28bdb190e 0x21b403385710153) (w 0x211405788b50312 0x1c7c3e8876d1422 0x1d5c3ac8a5d0f1e 0x270c4a683090552))) (q (q (w 0x25ac83989d5121e 0x243c4d781b118ae 0x3fd43ac40af8132 0xc2462b88fd12d6) (w 0x2754057897f09aa 0x243c4d089af0132 0x5f400f80350052 0x7c1b440998066)) (q (w 0x36d408d886c815f 0x9a059cc5712d6 0x3a628380c59c52 0x21b403390951122) (w 0x2cc4bf84850236 0x26bc0578c5712d6 0x7c01a8029121e 0x2644c8803302fa))))))))) (q (q (q (q (q (q (q (q (w 0x189c19a8a148133 0x14342c888b50882 0x12dc16881271b6e 0xf244eb867f004e) (w 0x25ac4c885cb0742 0x25fc3bc8db50dd2 0xb844368029135e 0x12fc21d8bf6815f)) (q (w 0xe8417f864f1e5a 0x6f2059c4851c52 0x2754095c309127a 0x19c84a88910a0e) (w 0x26bc71480b312d6 0x2a2059c027090a 0x24f438c878b0f96 0x6c42b885af00ce))) (q (q (w 0x62633f84e28153 0x397a0cac3091279 0x2a44b581998dca 0x268448789c3129a) (w 0x264419c89d50612 0xb8443680af0166 0x243c01a80290132 0x5f401989af1342)) (q (w 0xc241504035803e 0x19c15c40999296 0xa044d9896f0362 0x19ec74640998132) (w 0x345c254865d05f6 0x1dc41ad88030a0e 0x60c15280c7150a 0x1144033901d04f6)))) (q (q (q (w 0x257c32881f51312 0xa414080990dd2 0xb8401a817d0133 0x2be019907305b6) (w 0x21844a586e910e1 0xcc05780b390ca 0xb6c01482e1006a 0x5be0b78f28815f)) (q (w 0x6f61848cd90f15 0x32c0f3cbe1025d 0x11442d381bd02de 0x22426681690612) (w 0x197479f82be82d3 0x27b43fe87d5135a 0x5be38c871d0e42 0x32c51a81730f31))) (q (q (w 0x5bc52e81b482e7 0x5a40b981310e32 0x17e404485ff099a 0xce448980898612) (w 0x23fc48185a708a2 0x242c47d890710aa 0xd40be8033015e 0x2be16d802905c2)) (q (w 0x215448183390331 0xa4170801f02fa 0x2e820b4c0af05b6 0xa44a5816f8672) (w 0x8740c484a482e7 0x265454289730a0e 0x172c170894b02e6 0xb6c01480dd018e))))) (q (q (q (q (w 0x35ac37b82be82e7 0x1dbc3b98baf0fa2 0xce44d983091a2e 0xb840b989ab1312) (w 0xb6c01480cb01b2 0x252c19c895482e7 0x62601489431276 0xb6c170816f0051)) (q (w 0x5bc1848f0682df 0x2bfa0b7c2db0052 0xab43ab873d1eda 0x5641408fd50696) (w 0x15c54a830505fa 0x19444c485a9203a 0x15fc0c4817302de 0xb8401a817d0066))) (q (q (w 0x5a405782db0052 0xd401981690166 0x15e16d802905c2 0xd2c57f804103ed) (w 0x6c43b687391a2e 0x1d82020c2810b52 0x344057c84d2006 0x2ba059c0c7019e)) (q (w 0x2be06380df01c6 0x28da067cd0701c9 0x18c46ff40d18502 0x21740a7844110e6) (w 0x208a06fc3610926 0x21cc56086311a92 0x37a071c8590bf6 0x3e340718b5f06b6)))) (q (q (q (w 0x1bbc06780d1060a 0x16a40d888590dea 0x21c405780b30502 0xa946d940af9296) (w 0x393c0a780550882 0xd84249885d0b96 0x31c1ad8c1d0ec2 0x172c1d083c88167)) (q (w 0x1f5c059856a819f 0x12b40ac857f0082 0xb6c01481b100ae 0xa0401988650b52) (w 0x5f41708855006a 0x346813885c8167 0x3a206fcf8b1099 0x98c42740e3890a))) (q (q (w 0xb4409388730b22 0x1d8406885cb0742 0x21c405980df01c6 0x2154432894b0502) (w 0xb8401a817d0066 0x2ce02b82db0052 0x15fc06fd0450081 0x12b40ac82db0052)) (q (w 0x22b2072c03500ae 0x26d40938bb5066a 0x15c019828101ca 0x2c42072c0b3006a) (w 0x227439084410faa 0x9c093849b1b6e 0x6dc47f85cb0742 0x241c480891511f6)))))) (q (q (q (q (q (w 0x5f401980e501d3 0x56416d8029006a 0x3960598057095a 0x1d42198b170905) (w 0x48425b8359024e 0xe840948e4f029e 0x21da0a7c67f0b96 0x114403382a504f6)) (q (w 0x53a0b4c5a90502 0x5a44ae80cf05f2 0x25dc2d481b1130a 0x25dc02087d701ba) (w 0x15fc07280dd1202 0xa400f817d0066 0x15c256815905b6 0x35fa067c0b3006a))) (q (q (w 0xc1c54a89b51ef6 0x37c44540e58052 0xd4019857f01ca 0x12b40ac82db0052) (w 0x5a444140e580ae 0x307444588970a96 0xcc07280c701aa 0xb6c014803500fe)) (q (w 0x39606780b300ae 0x3dec0b4c1271139 0x5f4072887b122a 0x33c07182db0052) (w 0x121406240cf80ae 0x258c4a5896e818b 0x25f454b8be481cb 0x3fdc4bb416f80ce)))) (q (q (q (w 0x6266da89b282e7 0x397c0728173161e 0x666228816e82e7 0x1a6472f859501ca) (w 0xd40198173090a 0x2cc02b82db0052 0x5ce067801f0dca 0x3143e88fc311fd)) (q (w 0x1ac4480881f1cbe 0x244c1848b0f0bf2 0x33c3728173120e 0xb6c01480570166) (w 0xd400f817d0066 0xa47bd889c80af 0x38a43638b43024e 0x21ec0138915078a))) (q (q (w 0x2ce24280e30d3a 0x1e0c1cc862f0f85 0x2af46958b650dda 0x17c02c872113f6) (w 0x2afc3ea87c90f9a 0x11442d3851f1622 0x12b42bf891506c2 0x374074405f91f6)) (q (w 0x33cc43d80a70052 0x24041b0805f113a 0x315c47f84510166 0x215202fc90706d2) (w 0x5f4019805f0236 0x56402b8035003e 0x1f5c057405f895a 0x79442e405b80b6))))) (q (q (q (q (w 0x2d32053c86518ae 0xf1413680af82a6 0x29e43280a70ec2 0x2bc426829710e5) (w 0x60a057c3c501c6 0xa0402080d100b6 0x16a425681590afe 0x2174057876106c2)) (q (w 0x9c053887118ae 0x6c402b80350252 0x17c019811b10ca 0x135c28f8a1c80b7) (w 0x16c0148a6f10e6 0x217422880af0ec2 0x2194053887118ae 0xcc08d8129004e))) (q (q (w 0x16e02f8057006a 0x46c053c127109d 0x46c02d80a6815f 0x2ce001802880b7) (w 0x37a062c4850331 0x564001802901ba 0x19c14082b8819f 0x37e2d481b101a3)) (q (w 0xa074c3c50fdd 0x3dec4414153895a 0x394071897102e7 0x5ba0ccc95d114a) (w 0x37c4bb81b5890a 0x54c014819908a2 0x41cc093805b006a 0x17c019805718ae)))) (q (q (q (w 0x6ac022836281bf 0x3445c08bb51b56 0x19c6da88ad0502 0x33c4b140d181ba) (w 0x33c06880b2819f 0x56401a857f01be 0x41cc093805b095a 0x17c019805718ae)) (q (w 0x5f4096809880b7 0x41cc151805b006a 0x255c3b0405f8066 0x2664af80e50002) (w 0x33e17e832f0691 0x3460a381131151 0x39443eb835b2055 0x141c33d80410956))) (q (q (w 0xc1c4438e8501ee 0x21844cb80d105f6 0x5343b0895702b2 0x15c02d90730afe) (w 0xd4019817d003e 0x1c400c40d180be 0x63c09e8e03021a 0x255c372407181ee)) (q (w 0x34443289891e42 0x7c02d805f0ec2 0x1b12068c03302fa 0x44c45640df8a32) (w 0x44d9830901be 0xdaa06fc8651312 0x10451b8c2305f6 0x20e40708887046e))))))) (q (q (q (q (q (q (w 0xa040c18065204e 0x2e8400080a502b2 0x37c0d889e506c2 0x41cc2bf80d10922) (w 0xd402d805f0132 0x15c62b803302fa 0x1962208db680bf 0x21648180850265)) (q (w 0x20c43898d6111b5 0x25c184887b00e2 0x11442d3808880e3 0x11445f789e68113) (w 0x1c404488548133 0x23ec4858c5711fe 0x16c04289131206 0x17c483803500ae))) (q (q (w 0x23fa038c17d0066 0x1c448081e518ae 0x17c48380851226 0x15c01a817d0066) (w 0x1bec43d405f80b6 0x23fc48980970132 0x240c4838c5712ae 0x24042f5891280e3)) (q (w 0x241c5f780710266 0x255c0a640718532 0x1b1c22d408598ae 0x8d45298f21029a) (w 0xc43082cb022e 0x1c403f80850532 0x22a473c8a28810b 0x257c17d811308a2)))) (q (q (q (w 0x21841658c570586 0xa644cb80030502 0x35347cf86e48113 0xa403880850112) (w 0xcc02b805b00be 0x15e01a801f02fa 0x2ed202dc0e9004d 0x46c19588631f92)) (q (w 0x2c045668c5d0502 0x25d414c807f16f2 0x1a9c482802700b6 0x2fc222809080bf) (w 0x17e41b085a904d6 0x1fe08d886280e3 0x25d402f810b00e2 0x1a9c62b896100b6))) (q (q (w 0x24144ce893f1332 0x24144cc826d00b7 0x25846da807e80bf 0x2694000898718ae) (w 0xa4482899900be 0x252c085407180b6 0x241408d898712ae 0x315c4cc805b0052)) (q (w 0x5f401a807112ea 0x1fe02b801f0066 0xcc0be805f0069 0x2a5202fc057003e) (w 0x2224042c30701aa 0x2694374898701c6 0x25d403f886300be 0xd402d802900e2))))) (q (q (q (q (w 0x15c48280331332 0xa202dc17d003e 0xbe202fc281146e 0xf24020814f0fae) (w 0x36d44b085cb0742 0xc1c44480e312ea 0x2694374898700be 0x218c01481b11296)) (q (w 0x16a402d82e105b6 0x15c4cc899d120a 0x15fc0be801f006a 0x49c455401f8066) (w 0x24f43b680359e1e 0x1a643d58309134e 0xcc4cc8b7d0c9a 0x284202bc01f0b8a))) (q (q (w 0x1a9a02dc0dd1476 0x5f4482405780ae 0x1d9c014405780ae 0x7a02bc01f00ae) (w 0xcd46d1405fa122 0x25c46da887280e3 0x15e02f805680ff 0x2a6a02fc68f1009)) (q (w 0x1db44108bd90bee 0x2261848a5d0e02 0x36dc71484bf218d 0x9443c28d2c8123) (w 0x19c4dc83c72146 0x266733801e812f 0x296184893d0e31 0x16bc05fc1d10e05)))) (q (q (q (w 0x8fc71440d180ce 0x18f41d3859081bf 0x19fc644823e81c3 0x301a071c4951c72) (w 0x3a600f80e58b8a 0x241c4328b0f0165 0x4ce09388a48227 0xb6c014814da0a2)) (q (w 0x7c2e2895f0d3e 0x233c068414f80ae 0x6c438c87390f16 0x1f443b8809682a7) (w 0x34439f873d0f22 0x1f5c1818e57014a 0x32c06c815314ba 0x19c2d781b11032))) (q (q (w 0x41446bf80978612 0xcc2bf80030052 0x5a2052c05702b2 0x1a7c16d802920a2) (w 0x15c00f85c5014a 0x2a7482880a6814b 0x15c2e280a50d3e 0x2ca052c14f003e)) (q (w 0x26244308903012e 0x15c019857f014a 0x5f4072814f02b2 0x3bc3f64097803e) (w 0x4a407080df0dfa 0x260c34f848505a2 0xa484a8db5112a 0x26cc2e2800300ce)))))) (q (q (q (q (q (w 0x265407488710066 0x7c04c86d912de 0x3c44489400380ae 0x1b642e280970006) (w 0xe347801f0132 0x25e00182db18ad 0x1a3c052cc0710c1 0x29e5d08bc9161e)) (q (w 0x1acc42a90831041 0xc2426a8b0f0226 0x3a425680570066 0xd0423d884881a3) (w 0x244c5b9805500c2 0xcc06889b30e16 0x7c04c86d90b8a 0x25c0148003199e))) (q (q (w 0x37e09388a681a3 0x29c068898320a2 0x26436c80570b8a 0x29e04b8029003e) (w 0x4a42f9854b0155 0x301c04c84ad0742 0x7c2e2869f05be 0x38c09188048157)) (q (w 0x22a42688887023a 0x2654052865120a2 0x26436c80570066 0x1a7c16f80970052) (w 0x29c055801f0b8a 0x7f4001c68f0006 0x24540ca8ba4812f 0xa43268b671e22)))) (q (q (q (w 0x26d42e2869f05b6 0xc00f80990066 0x35941688b86814b 0x1a7c2528e6109e6) (w 0x29e00f80030b8a 0x19fc24484e30fe5 0x31c06a8897014e 0xc240548971014a)) (q (w 0x1a7c48a82db0052 0x19345b385c51e22 0x273c4ac8033136a 0xc04b899700ae) (w 0x2e9204bc01f0132 0x29618480d5127a 0x225c071812b12e1 0x25c7888915014a))) (q (q (w 0x26d402b8b0f130a 0x171455780290066 0x264001864d16ce 0xc2e28c1b003e) (w 0x28145234003803e 0xa7407882c6803f 0x15e2fc87548067 0x400c7d281010031)) (q (w 0x25e1828ab88033 0x2660008957114d 0x327a052c48711ed 0x12ec79240498092) (w 0x3c746db40a78a82 0x117c78090bc8153 0x3484340ab88d6 0x4141858ca681a3))))) (q (q (q (q (w 0x4c2f640e39ab6 0x64c11c40e5802e 0x31a42ac80e481d3 0x1282089c19301d2) (w 0x18bc50a412388e6 0x34600980d08257 0x3fa20a7cda50a79 0x28520a9c24f04b2)) (q (w 0x5f622181698c6e 0x3920c1c2fd1625 0x2220cac4f10a06 0x11ac07240898dbe) (w 0x31544ef900e8333 0x37438c8ea0836f 0x79613886be837b 0x7d606a83151825))) (q (q (w 0x25c411bc0030d5d 0x90617280288473 0x275a127d0db12c9 0x98e4dd82618d1a) (w 0x14a44c442698006 0x430c433426b915a 0x9ee346886684db 0x165c6f942958006)) (q (w 0xa7e34689ba852f 0xc20442a18006 0xdcc8658b46857f 0x1c0ff42cb88da) (w 0x129c03c8a631ff6 0x3b2c1bb85d70006 0x3a627f80e8859b 0xb6600190d11211)))) (q (q (q (w 0x762170c48505e5 0x38620ecc4f107de 0x1b8c01442e5a0da 0xc2e2e38ea285f3) (w 0x3432054cedb0151 0x1dec1e8837f062e 0xc5e0c2823f011e 0x21a2111c63b0445)) (q (w 0x1fdc014431b86ee 0x40e0818028863f 0xe52193c5270cf9 0x3d4014434188e2) (w 0xa7614e802881eb 0x2bc21a4c0d50459 0x8221a7c093013a 0xa21b1c205057a))) (q (q (w 0xb1401442c18582 0xb0e1618028858b 0xa216dc2db0051 0xb1c01440fd81fa) (w 0xb261648028858f 0xa2083c2a3020d 0x3b401440ff81fe 0x3c6078802881db)) (q (w 0xa207cc0f90051 0x41401442bb8576 0xaf615e8028820b 0xa2171c2e30051) (w 0x27f401441c18382 0xb5e16b802886cb 0xa214cc2990051 0xadc01442b38566)))))))) (q (q (q (q (q (q (w 0xc6618c8028856f 0xa20e1c1c30051 0x72401441c7838e 0x72e15181ca8393) (w 0xa20e7c2a3039d 0x2e2401443238646 0xdae580802886d3 0xa21b6cb4d0051)) (q (w 0x3204014438198ea 0xe9656680288733 0xa21e4cc5b0051 0x232c01443dd9936) (w 0x100e6d4802887df 0xa2204ca030051 0x3a540144415917a 0x10fe1518ec6887b))) (q (q (w 0xa222dccfb0051 0x3be4014446b95ce 0x11e6527802888e7 0xa223fcdf70051) (w 0x289c014448399ce 0x123e58d80288917 0xa2249c2a31e69 0xa8c7c8449f96d2)) (q (w 0x130e1518f8e8943 0xa2266c2a31ef9 0x410401444e395f6 0xce6151833889d3) (w 0xa212ec25d0051 0x353401444f19a7a 0x143e1518e488a07 0x1ba21d9c2a30765)))) (q (q (q (w 0xa8c84945198546 0x120615184808a5f 0x2bb2157c2af0051 0xa8c2f745458546) (w 0x153e151857a8a9b 0xa2043c2a3010d 0xa8c09f415582aa 0x15665f88028827f)) (q (w 0xc0200dc01b0051 0xa8c01f43018546 0x8d611a8028807f 0xa21bac3750051) (w 0xcc014456d955e 0x7fe15181fe8067 0xc6a071c0e30051 0xd8c01442a38546))) (q (q (w 0x260400189788053 0x13342ae86628637 0xd8e74e855d0b82 0x254a2b8c7750301) (w 0x345a2bdc0691dd6 0x117c0cc45a79532 0x117e18485a68333 0x3f6c6348fff0ab5)) (q (w 0x106c64845a994fa 0x724082803d094e 0x25b201ec2af12a6 0x38e4834441b9b12) (w 0x171682f88b68b7f 0x43644de45cb93b6 0x1fcc2a488788b9b 0x4840948f571882))))) (q (q (q (q (w 0xfdc32680e48bd7 0x17b6714852e87ef 0x13ac24282f301c9 0xfda179c5eb09ee) (w 0x152417082f70d12 0x17ac27584f705e6 0x13b427e871485c3 0xfde0c38e9885e7)) (q (w 0xb9c7ac8e7b1ea5 0x45ce42e785c2 0x17ae00d80b289d7 0x156e63290210ab5) (w 0xdcc30785d30ae9 0x17be00186b686e7 0x3002128cd2d04a1 0x17ee346898b0006))) (q (q (w 0x17fe2ed81c30af9 0x181e2e990c707bd 0x3f9a307c5ef1325 0x15aa310c4d50b3a) (w 0xc657456b98de 0x17ec4cb46259326 0x183c34983748c77 0x18f607b8e4c86eb)) (q (w 0x175c2e085470b99 0x1e41bb83df0c87 0x192619484851d96 0x274a327c40d0a15) (w 0x24444ec889304de 0x31c15185d70ba6 0x1924055864f1d26 0x19461948ecb090e)))) (q (q (q (w 0x6fc289840f0c45 0xddc85c8a411442 0x197e32484870cfe 0x2444331cba71421) (w 0x276423188470612 0x28fc16684c901a2 0xddc32880f7215e 0x3b2c24383290c92)) (q (w 0x32328c65f090a 0xc042a3465f8862 0x103406884610862 0x3b2c2438649090a) (w 0x17042a343018ca2 0x194424283010546 0x103c21880d08547 0xddc2ed8a2107b6))) (q (q (w 0xca403c84870cfe 0x197a180c6491d96 0x19fc1ed843f15d6 0x145c29f865a881f) (w 0xa0c28bc9db0c52 0x268c4e989bd108e 0x103a29fc60f1222 0x12141bb82a30c86)) (q (w 0x121c194864900f2 0x145a151c3011d96 0x268c30784c90882 0x274c4238283137a) (w 0x16542e085471222 0x1184231843107b6 0x3f420682cd01a2 0x2ac18082a3087a)))))) (q (q (q (w 0x121c24280790c92 0x1e676583770652 0x13dc7808d5101c9 0x1b470d837708fa) (w 0x1e43db8ecb1882 0xa8e2318d508157 0x151a166c5c11d15 0x310403682cd0232)) (q (w 0xddc03c87b71d96 0xb3452085cc8603 0x1edc7658c4100da 0x103e180837700f2) (w 0x1edc76580511881 0x9bc4ec443180f2 0x244444989d3032a 0x9bc231853e84df))) (q (q (w 0x10c41ed85950bae 0x393406383990882 0xc0403682cd0992 0x3b2c62080ab0232) (w 0x1e431e8e1b0f6e 0x9ba055c40f06ee 0xf7c1eb85d7073e 0x1b4180840f0156)) (w 0xddc1cc8ecb1882 0x393406387b70c7a 0x55c0791c36 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,2040039),(2,32154296157679423409392996117591471140535823024132),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,9335020892325443321969),(13,15504023604),(14,1531270603892400133),(15,517249969057418876661654349337364661649452),(18,99135754568056224505602065),(19,16107888772),(20,70124191552762044386181172),(24,572025878327058461),(25,959370085729984564),(26,11806925131696667623484),(30,41875712499086993330086286491999207476),(31,4706086068968265568331063597539381),(32,125732454681519734900826153),(33,6653437518339196800118881595760708),(36,8560329705973928763527),(37,11073994836),(38,71335183677961896652873934),(39,93095147369108899786825764),(41,8560194581489681236103),(43,37783101282031963994497044),(45,25691887514813037763829777),(47,963850593599783039),(50,1044945627757191249),(56,314468204743291443464561221649),(60,1031441426817818777),(62,68726255099945),(63,60451899358438950529572905),(66,4169419053360532922393),(67,8080633278767754698805),(68,765122208803011622903886094389),(69,1207024624592855044),(70,70125630596977422077542536),(72,596757224861298180050812190853),(74,71334740861516989435453573),(75,21103786620225480697436294949458362421),(76,76472970706735201910448158),(78,72845455265533977341075596),(80,311992928758686605954488016926),(82,120410818715796),(83,479138177808791629217784604360470814015516),(84,70126220946838673094656133),(85,1080989818946134169),(87,14428651544),(89,8412152194057900466201),(91,23689633800),(93,1153060607929049303),(94,896314743211597958),(95,3300891422915516607769038626529334379084316676),(96,1139537164662710374),(97,9445872500154502996125),(98,532378596362040585560994947097),(100,8781695141208057897161),(102,53174799168554637821224831493932834841),(103,4685927890723740713001),(104,981900731069595794),(105,1261030437598470149),(111,118211727753246),(112,8892375605649576943782),(113,990909028358987828),(114,131956026753228),(115,5679337158002905140103077129609241),(116,1153045213423575185),(118,86321663205428),(120,117107988783156),(122,86321931657268),(124,84122639835188),(125,572025878327296031),(126,117108257234996),(127,86321663090740),(129,117108525670452),(130,117107988668468),(131,5756068780064155664437),(132,1950127361685168153),(133,138555176222816),(136,11363757328497979400217),(137,77380107905922524633079953),(143,999917325649174660),(145,8302034753246612136081),(149,38387564173825980926386238),(153,118210922348574),(156,9445746396615620894873),(157,172884213875458018691234231915361341915180),(159,702645114753835061),(161,2150128559605231334346751075393563),(163,572010483016966175),(165,626473226191728006767756697757),(166,64987142073941680624042037),(167,4685968444013859799102),(168,1753209),(169,34155991763769905962672167),(170,1080950232232017972),(172,876630),(179,16778936483),(180,38386973864497126689980463),(182,4612140935321771155529),(183,532377689335602946719101558809),(185,60452046936892939937685535),(186,31435871776159289402007620),(188,544997682217951240),(190,38386973864496576531513391),(192,6490685544094578573011241157541941),(193,34088820318228),(196,623990693146725068796143673369),(197,1337602078234935316),(202,1139542661952872654),(204,1080987620258488521),(205,14906410433264648798261),(206,4612122914324513988633),(207,9445818456958974550161),(208,1139547610023682263),(211,175934544945193),(217,1603336997580382213),(218,532378596029967657690982588441),(219,34155733486817281222803473),(220,10773348923201055662084),(221,544997682218082329),(222,15348073915430404825105),(224,92919806599220),(225,125905424130100),(227,125905692565556),(228,125905155432500),(229,774711505958502453),(230,1026915284316102788),(231,1026913085091250229),(232,153936527040519),(236,9445872508401713111253),(242,89467041253788350205468680),(243,270245116378251272),(245,31433842382078812268691464),(246,279804675418570056375554252825),(247,954875284611965093),(250,563009330606219289),(254,14429487230),(255,574473397090807676367725953077),(263,1085494519158907081),(264,136353871233048),(265,18611342099260499994968271632409772081),(266,14647975849154721423385),(267,38085074311363110877102110),(269,117108928127037),(270,8117526769664288407665),(271,77380587521265688409940052),(273,7708107968795214563182758626607164),(274,229260858400788),(276,8191322759755786788996),(277,102266259734690),(278,1441321209106374676),(281,571983543035699208),(282,117108995465268),(283,136902620471368),(284,16711745608),(285,76473450461726246140805320),(287,995412629462950021),(288,136901614182452),(290,851282595832676493),(291,16107118704),(292,76171182117838041391014084),(295,15436677192),(296,4516380041379105864276142906669658923491246124),(301,13577871053491706396720),(302,76473007604735745788543028),(303,105016045478050),(304,16107044967),(305,16108011632),(306,9335137996365679403184),(308,16712073328),(309,8412728730129971986462),(310,15436283928),(317,126454038781976),(318,76170813151423672354406563),(330,136899399245848),(331,37783101291044113199169589),(332,1466420),(333,7140101458947501073167453675315225),(334,12013690932),(335,131956831412336),(336,136905304825968),(337,7637857377802727260295),(338,130870057134768111030018056),(339,2287666510257906286612),(343,117111142899764),(345,101716839407668),(346,11806479219254102499369),(347,98417364869172),(348,3837138962656105013256),(349,103916265185332),(350,101715899752500),(351,136903425777748),(352,846777896962129972),(353,846777896961998900),(354,828760198978109492),(355,846774597487591476),(356,846777896022474804),(357,72846340952468637108084905),(358,8523427196882553733255),(359,10604191774),(363,12416524340),(364,16711483432),(365,16711622708),(366,14429437976),(368,123709488275657),(369,101716168220724),(370,8449599697538193727694),(371,9335137992516717682876),(373,3088713),(374,3837283095438514397192),(376,472950223541155074972583215240),(377,76472860120872193237770402),(379,9150598491986426708088),(380,846777896961876020),(383,1040453574143418569),(385,1387177408666705956),(389,8892402627247341117606),(390,8781695141207789461705),(392,11363433064927097757716),(395,4361245489508903837087314719416453),(396,103916399468596),(397,116556286443604),(399,1013428127953821748),(400,1013398437113085968),(401,139100905775156),(403,9187564039927376830671),(404,125908377215139),(411,14093884489946221633567),(412,9335092916379678318617),(413,1139534415615606868),(414,3726625148992582000660),(416,1139543211977195725),(418,120960574529683),(420,11807303344999421419545),(423,42041723942457465297727444645611544721),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(430,77380587539285585618550941),(433,76473081517822177854128181),(434,6936777505367129137204),(435,544992731194359816),(436,136901815468084),(437,1139511871331672116),(438,136900204724276),(439,3800484180133484503060),(441,1085493419445952713),(442,125908443381812),(446,1031448024021835924),(448,846777894210412596),(450,136905372770529),(451,1026932878649892996),(452,1026937276696404100),(453,1026937276964839556),(455,122416283436329225825755142),(456,279252317176569876),(457,1040455223410835663),(458,9335137992517187403981),(459,29319919473868719998050324),(460,959382182505422900),(462,8892371098750877769924),(466,1139514621251829812),(469,138555177050236),(470,1035941177416278150),(471,1035945575865442438),(473,532374667869707735173251375129),(477,9335137992517186986129),(478,1085494519158923462),(479,123709756727431),(480,12987079838376689000521),(481,544997683829112905),(482,118211795525765),(483,14906410433264178602025),(484,6789203547829985910836),(487,1085494519158989007),(488,8449599695888791535749),(494,8449437545956878884916),(497,2150158271677700482952799449350159),(498,12839492374438441811996),(500,15053020595190753755202),(502,923326993851793540),(503,92918665748532),(504,932334193106534532),(506,986377388634980484),(507,77380144799411770892738717),(511,277331515718223329419927584784),(513,9335174030109158121524),(514,2535563673064374704558032568967193),(516,959382182840803380),(520,633901168695811224612172914893),(521,70126110248358183530209478),(522,136901949448244),(525,84633957858870501090467860),(528,9445872513899338244253),(531,1080981019094589574),(533,25568682004),(534,61147003104702867452716371966354128924),(535,76473265944715673285705885),(539,999920077985456290),(543,70126147096801535897665589),(550,1085469776657268881),(556,9445746390018416697501),(557,968391031362986036),(558,20771459326487225480858085001590751248),(559,563012079385387028),(563,8302025743298712567953),(565,125905423990836),(567,61964864567030738534408327),(569,1121513416210751540),(572,1153060607525888052),(574,1031448024424554697),(575,6789122479187865673780),(576,626465669888815046177879900213),(577,7859209280796557885492),(581,117109330845748),(582,9445872508949924913213),(583,125904350126132),(585,103915594154037),(586,959382182841000069),(589,153937332576281),(591,76473450434668909953187892),(592,702645110458195989),(599,9335174024058354057312),(600,4685909894469320433684),(601,33854018585804027250196524),(609,8855121764102300934165),(610,3837107434709196111889),(611,138553901179004),(614,626467786025566774629265080373),(616,4612122896730717134873),(623,8560226112736668975239),(625,1139511871331786804),(628,8560320698774203703348),(629,8322211925),(631,1585320400450560031),(632,9445872508950931791924),(634,1139540462795194525),(641,17181909044),(644,154494067712020),(647,616566985794377865345715175477),(649,9150670547930928717944),(650,572025879401029680),(651,41208502038290715010740993955986014256),(652,1139537709519003701),(657,108312969494662),(663,702645114753810485),(665,9445818456958840709280),(666,13577312605488242302993),(669,69218862422775455957721223),(674,564565040962561201013148123189),(675,15436791929),(676,136905372737737),(677,968391031363510434),(678,42041886280969409677222251162068254773),(679,9297843628468399939605),(683,76473450434700800018735264),(684,8449568153646620778548),(685,5192923331156999191128259740041336),(687,279245718563225617),(689,84930913099093473694523412),(690,66525352763417),(691,1697903792319922201),(692,16912449639),(693,1914087023015657508),(694,16712007732),(695,34087612129297),(696,8782597829307217330917280552861749),(697,1878047778421514265),(701,5030565007033908940007373970415736),(705,572017632325533727),(706,8560257638483816104068),(707,8560226109437931724809),(708,77380144799410672321093833),(720,1035937873914699881),(722,1080989263351193705),(723,508939746798805012),(724,633900261816934025358023565432),(735,614084758264845706201608011896),(738,74959230559257428450779156),(741,9150296695275786772500),(755,633901471333153050184327495877),(757,8522832658500157775897),(758,66498779337621698734366773),(759,16711860310),(760,34155733486834873408847880),(761,1085494517279514710),(762,262463237744567271133242507268),(765,14362337366),(767,8707894637619649519668),(768,68727060791341),(769,126458199482470),(770,563005484932898857),(771,72846230222462399590498437),(772,8892371093253319286929),(773,307042076661112988414421516332),(775,14362280022),(782,8892371100951109099721),(783,77380587539282836839481501),(784,37783101291044113534853193),(785,1135039063399170220),(786,117656267980886),(796,13503521126143398363185),(797,1753174),(798,8449568167941815640217),(800,77380144848943670346776751),(802,8855513641600037798089),(803,871611341558262914637089013776),(805,131407076245678),(807,9298167940976811319452),(809,14362329209),(810,12544240880419003080729),(811,1585320400853246025),(817,563000534983057425),(818,1040457422434017446),(819,8560302678328783478946),(821,1585335794821480533),(824,72846340956972236735357093),(843,8301958157964865118341),(854,9445746396066402181280),(855,126457260007496),(861,123159664599136),(863,89464237222577361335427080),(864,10201538584),(869,16912687228),(870,10920940921525658525704),(872,238052656455700),(885,3726481016211246317576),(887,1787965337157812228),(888,68725651185684),(889,1751958533391613983),(890,1823994134176776196),(892,9924825742699498405954),(894,8412674679794329354372),(895,563000536660877337),(896,3547445),(898,207266330877972),(900,1116972980930379863),(902,3481873),(904,13023761630398553096200),(906,8043748802220925706402),(909,23689633812),(911,3514649),(912,3547417),(913,1071983720276877513),(914,3514653),(915,3547421),(916,3383583),(917,3547423),(918,3252517),(919,2069018730951779147328130038013958),(920,9335169515514951745656),(923,1842028325774876678),(925,3449129),(926,3481897),(928,3547433),(929,1769972931565568044),(930,1387155418434150425),(931,1783483730447679532),(932,13134644792563942072388),(933,1819512527466643500),(934,1842030525603495980),(937,229252201357332),(942,279256163923689480),(943,29319919527911915526496276),(944,14227767320),(946,69219231389185426411004063),(948,9445872500153832145056),(954,3547457),(955,3579091732646768836616),(956,76171182027723709994508341),(957,990910129817288852),(958,175930384293947),(963,3318087),(970,2515281263158786803703400460992540),(971,14942340130748496445506),(972,14610298737421724516418),(974,1878069770600489028),(975,3252585),(979,16644751480),(980,3318097),(982,175929444237329),(985,187470759501844),(987,959382182840967301),(988,544759510679549850211432243333),(991,3318109),(993,1720444884026662943),(994,2555846082063747991168796903096350),(999,12986944728738600443921),(1000,3514721),(1001,1026900988382969956),(1003,3416421),(1004,3449189),(1008,900800198816596040),(1011,954843394345042004),(1013,1819512527466668073),(1014,1134987379439861884),(1017,80273342496894),(1022,3481969),(1026,963850593599782998),(1028,136354877923448),(1029,107607384921959781167112265),(1033,1035908187637710950),(1034,684627416702812184),(1036,2213847999418284015624),(1041,572017632124321840),(1042,1008886589873487968),(1056,206716306792489),(1057,152458630924802334858062705820768063848457),(1064,16712081577),(1065,1044962122311327879),(1077,111225861386504544165945392),(1084,1116972980930379903),(1095,46733271146521),(1100,1139534415213011092),(1105,711649014467035166),(1113,99135754491495030840434713),(1119,136349240836228),(1120,186922681524277),(1123,14429741086),(1124,1387164214124421140),(1126,11275280424),(1128,1711436583985127484),(1137,1585336894333091871),(1139,8855482117502896029894),(1140,5704802324),(1144,959350843269693468),(1146,626470506219336877185846263984),(1158,8302034753246343700625),(1172,72846304058987637320040653),(1178,8892362091552025682056),(1182,1878056573977665577),(1184,1117012568181407864),(1189,563012082606710825),(1193,1116972980930379896),(1195,9335079439123485098071),(1250,1441214007326769197),(1270,3416445),(1271,1126026915805282482),(1272,1139535514053419196),(1273,66527433310268),(1277,3383679),(1279,1261054626854281224),(1282,1711436583582441549),(1283,10330559527381406916633),(1284,169328347684889),(1285,436899746758729748),(1287,3121473),(1288,175925887311889),(1290,4685968444013859700798),(1292,80273342496871),(1293,3416405),(1295,9335137996365948010692),(1298,436900847075950640),(1301,34088887427108),(1302,1724931989905834064),(1303,15385039467768931754009),(1304,1337624618223345684),(1305,572025879400980511),(1306,14647043593583743614985),(1307,454896551270416425),(1310,1153058409979388088),(1311,959379434061930644),(1313,9445872508951536042172),(1314,1135030266232430748),(1315,262470492037476332793191841836),(1317,544992736026787920),(1318,120960709206164),(1322,1139527817807241364),(1325,9150490359409638965264),(1326,3416373),(1327,9445872508950931939516),(1328,9445872508949925167261),(1330,2793781),(1332,382843355278901268),(1334,4169419077552741883933),(1338,3514709),(1339,131956831289431),(1340,1153060607593250925),(1341,74960817064825511073480744),(1349,123314344747336099095494722),(1350,563003283292266521),(1352,900803498021822473),(1353,4612100382582011887636),(1354,4169419057209629024276),(1359,68725651259452),(1360,257509664014224383754369138696),(1363,2629929),(1364,9445746396615687774361),(1365,8560320698775009566884),(1369,66498779337604652276875317),(1373,175930383663135),(1374,3449161),(1375,31435650401713008532815880),(1376,1819524075560099884),(1377,89464348038143194538647559),(1378,1085495069049110703),(1379,981902380337037398),(1380,76171182117838041390874820),(1381,623994324093810174514053849224),(1387,229256563753020),(1388,1117010915759259768),(1389,563003286044246076),(1390,563003285909930044),(1396,1139531116677685405),(1399,5132024103121147955450897218740386),(1400,1139514621251829917),(1401,13134545706772720951337),(1402,229254349103172),(1404,124259512541371),(1406,13577884560991651110985),(1407,10920981453922841731110),(1410,53332018634781),(1411,4612172460519632535612),(1412,4612140932572992053308),(1414,1950127363832848409),(1415,563003285439946777),(1416,1585336894332993567),(1417,34088887427092),(1418,1585329197751697481),(1419,123160269267102),(1422,238045945298952),(1423,1531279404817883209),(1427,37783101282028116576018457),(1428,574473397570256365454703108116),(1429,4612172460519162552345),(1431,99135643779503741924089881),(1432,208923115102300),(1434,208919893876828),(1439,68726725001276),(1440,1531305793096949828),(1442,314468810091802611547632033836),(1443,1085493418036633764),(1447,229254349103124),(1448,436900847076155412),(1449,4169401060405453332500),(1450,12101573076292473528387),(1452,111225787599531549271654441),(1456,37783101291044111924101137),(1459,1157562001888608368),(1461,153940822007828),(1462,1531279404348022804),(1467,66527433007124),(1470,139104932995304),(1471,2695449),(1472,34155733401264832295149588),(1473,279804977391748032151549059092),(1478,154487894016080),(1479,3579082725447514095624),(1480,77380587552798587014054061),(1481,102767402575407293557022740),(1483,13577871053491303743529),(1484,154487558414356),(1485,414377896640151560),(1487,1139547611097137321),(1489,140754199715892),(1492,563012082002788393),(1494,1153060606586691772),(1495,3449113),(1496,2629913),(1497,32988570263572),(1498,34088081891348),(1505,10603913246),(1506,9335034403677772824780),(1509,382840057213919257),(1510,138552827412601),(1515,14362329191),(1516,208915598770229),(1518,89464237222577360865640473),(1521,15436791934),(1523,1031445275242373253),(1524,1135044011402985625),(1525,153936527171609),(1533,235299515310100),(1534,17614238560735380151424580822902341649),(1535,136901614051380),(1536,16644751446),(1539,16712007833),(1541,1711436585461653596),(1546,4612194980716322660377),(1550,118211795779732),(1551,175930249445405),(1552,1711436585461653564),(1555,4612194984565083021341),(1556,34154847844943360432480276),(1557,89464347903039054343880729),(1558,89464679944432381115809817),(1561,4464440867097980248089),(1564,1044962122512515238),(1568,131951194325124),(1569,123709756727494),(1571,139104932995256),(1572,136904567234744),(1577,314470321470415540720478142508),(1578,1261030437329993745),(1580,131951059410985),(1586,9445818456958974943392),(1591,3481957),(1593,1026930674659663941),(1596,76473745654667421163258044),(1598,8855473099851636269140),(1599,77380144830940816776732848),(1602,8560320698771720708229),(1607,1085494519158849702),(1609,1080989263015518249),(1610,1860056472475123774),(1611,208915598581789),(1616,563012082606768169),(1618,101167016493119),(1620,72846082459336082153635976),(1621,66497856797758229383905413),(1626,1139534415078768788),(1632,1135033560404377661),(1634,29058646064),(1635,1130533264211607716),(1636,14647097636781151133702),(1638,1121528813467541688),(1641,1026930674659958889),(1643,9445818456959444811983),(1648,1842030525804879918),(1649,9150553444994096554104),(1650,9335169515514481582200),(1652,36558131129543863999969552932295352328),(1653,923348437818286213),(1655,102762421323924269040902169),(1658,1265562078530797588),(1662,130870057134768111030050824),(1663,8597142120531425009812),(1664,2150190453584585897409895756611588),(1666,14228070484),(1667,454892702644117533),(1668,693309292636407484270724194324),(1671,123314603042287727034376258),(1672,126459139055716),(1673,1585320401255964703),(1675,175929444237353),(1676,1139547611097276600),(1678,3023129),(1680,68725651234847),(1681,1117018059497611305),(1682,14429437982),(1683,1585336894333083733),(1684,8486484173537817460935),(1686,122408425186410819356295234),(1687,138553901154425),(1689,1134993975838253151),(1691,31434764813864688064708633),(1692,10671341654),(1693,8456421406),(1695,136353871233054),(1696,1117010913611677759),(1698,9150553404306864480351),(1699,103908009779208),(1700,119688342092277903713206338),(1701,16644882519),(1705,1139527817807634633),(1706,1585329197751574557),(1707,1031442526463664276),(1708,9150589481488032718968),(1710,136353871331448),(1711,572010484359102495),(1713,66527433293872),(1716,1585329197751640141),(1717,153934379556871),(1719,126453636186244),(1722,15301664868),(1723,1585335794821406800),(1724,208924121587765),(1727,125358754791454),(1728,122060220833990),(1729,120960574963733),(1730,414377899525873672),(1732,1261048030589820948),(1734,138552894587004),(1735,16912449657),(1740,175930249535519),(1742,436900846605934617),(1743,1288081173763186719),(1745,31434764813871285134458897),(1750,968389382498754719),(1752,131955824656414),(1754,3726625148993387438105),(1755,1044949476249747589),(1758,851249056633888809),(1760,76171587937192766292426938),(1761,14227923028),(1762,15436775508),(1763,126454307217436),(1764,15436316700),(1765,1067478469435760772),(1766,175925887344657),(1768,1134976381840236629),(1770,14966915271),(1773,34156213156237184156172336),(1775,139104932864184),(1776,9335178533710866424028),(1777,1139534415078654100),(1778,9445872513900143747292),(1781,15680241429891131244592),(1782,114856513184054455839531061),(1784,37782916828106975731023932),(1786,544997683829129289),(1790,14093884491596093440062),(1793,828750302635262087),(1795,1080990367828746281),(1796,1085497268072390820),(1797,1153058409979617464),(1801,1139547611097505976),(1804,120960709206212),(1805,1031445275242807497),(1806,99136086640974748669124625),(1810,12544240884268099248148),(1811,13134590746619634556964),(1812,120960574963845),(1813,414377899525873684),(1814,76473708756679523212951740),(1818,89464680084040120937947153),(1819,9445818456959444811977),(1820,990909029500035205),(1821,544997683828957251),(1823,77380587593326032367927453),(1826,187472437223453),(1827,66525352976425),(1830,1031441426750709908),(1833,13503584176538181550119),(1835,13134550210372281212969),(1836,1607818055877165076),(1842,237502900961340),(1846,122060220809351),(1848,136905372795105),(1849,9335137996365948010660),(1854,153936527040529),(1857,1139528917520589001),(1859,1139528917520195737),(1860,8892375592454497796232),(1869,1031441426146295955),(1872,1261048029516038161),(1875,1135039063399170237),(1878,13577312605488242360361),(1879,1711436585126035509),(1881,139104932995273),(1882,990910129816969369),(1883,62871706577752443885592712),(1884,72845344589573134576918664),(1886,8892362086054467592393),(1889,1031445275377049801),(1890,9335137994715606622356),(1892,8892375602350102446216),(1893,1031441426146336915),(1894,1884227),(1895,1139547611097530552),(1896,15436079171),(1897,10920940906132227260433),(1898,1139534415078768836),(1901,1040455223679312073),(1902,136905372770488),(1903,169334790922293),(1905,1121524408776425544),(1906,14906410433264178561068),(1907,1035908187637710969),(1908,175930249560117),(1910,111225344864159680141066285),(1911,136905372770457),(1912,563009333559541845),(1918,206716307120201),(1921,76473413523137769741950997),(1922,1585320401322975249),(1927,175930383761439),(1930,139104932864153),(1931,9335178538108174434461),(1933,1080990362929848399),(1936,17181909145),(1937,139104932995241),(1938,2515281262251981731506388558430236),(1943,1884281),(1945,954848886466486293),(1947,1116982327584538756),(1956,828750302635253896),(1961,1139534415213011140),(1962,11363649242107258052628),(1964,1139534415213011077),(1966,1387177408263913492),(1967,1711436585126027349),(1970,1878047777884643353),(1972,1842034377115516977),(1973,1085497268072390852),(1975,124809201172684),(1977,1387137825308483604),(1980,1783483730783207455),(1981,572010482547023901),(1983,1153060608063275196),(1986,1035947774888738918),(1990,1819512527668027438),(1993,8412399899736201928725),(1994,2150158270771006118243477641142318),(1997,2150158270771006118244577152696351),(2001,702630817612669013),(2002,139102516387987),(2007,122106193763037307189305397),(2008,13577375657532561621039),(2009,10773348932546904498180),(2012,9150287705672744869909),(2013,1035908187637710935),(2016,136904567095465),(2018,702645113209921557),(2022,80273342496855),(2026,1445711009280237588),(2028,8892375605650314879142),(2030,382843353399721992),(2031,9150598490336890331256),(2033,257522055503875433703409877000),(2034,3023169),(2038,13577312604388730724400),(2044,14228332628),(2045,70126184003803232857030790),(2049,1139528917520195732),(2051,109412279795844),(2055,1585329197751697425),(2057,1265558228562255897),(2059,77380144848956864352297136),(2061,1884247),(2063,1116958684795887703),(2064,9335169517714511872120),(2065,14093884491596093440031),(2067,3726625148993387438100),(2068,3726656680787848798228),(2070,99135754568056224505733137),(2071,1121528814003601508),(2072,128452537793668148296753200),(2074,139104932921569),(2075,140754200338633),(2076,8560320698775479427205),(2077,1153060607593504956),(2078,21103786620225480697445307646606786604),(2079,9150666049822886010953),(2082,1878056573507805204),(2083,1044962122512343215),(2084,8855482117502895767718),(2085,544975689837912084),(2086,981897982156275784),(2088,572025878662783007),(2090,1040457422299799716),(2091,13134568225872583925796),(2093,7822131124719961407541),(2094,71636566447463096423882820),(2095,571990141581910036),(2096,1139532216055480348),(2097,1026935627428962436),(2098,1139534415614607388),(2101,8523413689382341042342),(2102,1031444175731146949),(2107,76472970819349935096955080),(2109,139102919499972),(2111,10773348923201055662093),(2112,9150485859658302169097),(2114,77380587593335930254500013),(2117,1139547611097014425),(2118,9445872497405590012092),(2122,3726481016211514793992),(2123,76473819383094721889534152),(2128,1585320400316342301),(2129,175930383654953),(2131,126458870620256),(2132,8560221605838170685575),(2133,1261037035473543173),(2136,13422764104),(2140,8449626716386238996644),(2141,1080973870188404841),(2144,1044949476249731207),(2147,1085487370991116421),(2148,122406174444903459155230726),(2150,15033376864),(2153,277330607474187983474303238160),(2154,15033229408),(2155,15436873824),(2156,16643981415),(2158,1335449),(2159,1335320),(2160,1139543212379906212),(2162,80273342496889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c1ea806d06a9 0xf6c040850e84df 0xca41aa895306b2 0x1edc1bb83991d96) (w 0xc0605585d300f2 0xc04036805107b5 0x14605583770ba6 0xb341ed83a30a8d)) (q (w 0x14405585d300da 0x204266405186ee 0xfd41ac83db0a16 0x103423b805106aa) (w 0x1edc05585d304de 0x1e41cc863d1c36 0x1461bb83291d96 0x142c7b7860d0099))) (q (q (w 0x26545468860809b 0xac297406d910e 0x118402684871c9a 0xf6c1ea840d08ee) (w 0x1e62e9805106ee 0x130472680bd13dd 0x4154107850b090e 0x2232040ca45075e)) (q (w 0x1a2443340ab8d12 0x13205ec051151a 0x174c1bb8e8320f6 0x2f4697826f9d7a) (w 0x2ae29b83a10156 0x1b43068f6b0a8d 0x1441bb868b0156 0x13e435d406d80f2)))) (q (q (q (w 0x2ac04080788157 0xe742a3408180da 0x1a2c23e8377158e 0x3932040c08109ee) (w 0xddc03d802b007e 0xe84344899a807f 0x1e4036808105c2 0x27640fa889280db)) (q (w 0x17dc334869910de 0xac01b83df0afa 0x355c2e9805106ee 0xde6ab83290452) (w 0x142c5a381a909a1 0x206170826f097e 0x1a7c33882cb0395 0x268a055cb470ba6))) (q (q (w 0x21bc4ec88930102 0x2d1c1ef802d0156 0xdc25f850b0c9e 0xddc17083a104de) (w 0x1b403c85d300a2 0xdc03687a6806f 0x183436c866c80db 0xf2c21c8549148a)) (q (w 0x1b40018ffb075e 0x174c1bb8079006e 0xdcc49a850a806f 0x3b140ff867f00de) (w 0x1c09f80871c9a 0x174c0288377006e 0x122481c8106806f 0xdc25184ab0cfe))))) (q (q (q (q (w 0xde2e9805106ee 0xdcc0378e890025 0x19fc243843f06ae 0xca42518be7068a) (w 0x1b601b85d306ee 0x10fc1ab84610a75 0xddc194848901a2 0x118426f40798ba6)) (q (w 0x3b9c4a940818026 0x7ec0fc8a3d0b22 0x11ec33086690106 0xf6c1ea8aab0aea) (w 0x3934077835506b2 0x204028832900f2 0xdc036850509e6 0x181a03cc3770ba6))) (q (q (w 0x1b42798079007e 0xde2e98377006e 0x34404084e907e1 0x28fc72680a50cfe) (w 0xabc2e983290206 0x13201fc377006e 0xd5c1ea84a308ee 0xca41aa83ed07e2)) (q (w 0xddc01b82af0ba6 0x11b4860403f807e 0x19fc204404d8102 0x13401f406d89d2) (w 0x174c01b806d06ee 0x174c0369006807f 0xddc01b82af0652 0x19a415e857c809b)))) (q (q (q (w 0x315203cc6990d3e 0x21bc4d18847171a 0x1341ed854714f6 0x1442ae8e6d00f2) (w 0x132472680c708fa 0x110424384a3097e 0xfc1fa90c108f6 0xdc157832900da)) (q (w 0x1a12026c3770ba6 0x13040268aab056e 0xfc2438e4d0946 0xde2e98377006e) (w 0x254a01fc6911325 0x136235848b01e2 0x2762036c0ef1d35 0x31c53d850708be))) (q (q (w 0x1b472684950946 0xdc4e983770cfe 0x15ec331884680f3 0xf4c2ed83cd1222) (w 0x141c4ec8ac90612 0xdc1bb84c90a0a 0x87203cc06d00f2 0xdc4e98079008e)) (q (w 0x17fc753836480f3 0x145a040c03706ee 0x15ec140884708ae 0xf4c1e68911137a) (w 0x2b2404085950b82 0x141c341867f1346 0x393451f84c909f6 0x355c4c9806d0956)))))) (q (q (q (q (q (w 0x274c1bb80790206 0x182c32e406d806e 0x345c3d68a5a80f3 0x4dc38f8773060e) (w 0x1b4449805501aa 0xdc4e9805110de 0x2444037804c8103 0x28c0ae900e809b)) (q (w 0x2ebc38687d118aa 0xa043b787710ee6 0x1c44807406f88ae 0x20e22b815f02b6) (w 0x1c740b0870d0145 0x1eb40418137036e 0x1be140845700de 0xae2002cd550009))) (q (q (w 0x6a400d89bd0b3e 0x20e140886f0066 0x34c09b8d6b0009 0x1dbc3b98baf0fa2) (w 0x2d404182fb1a2e 0x211c03a806912a6 0x2544248804d00de 0x1b44498055138e)) (q (w 0xdc4e9805110de 0x2e46ab40058102 0x3102026c0051326 0x355c015804d0252) (w 0x1601b80051326 0xdc01580471881 0x1be2e08808809b 0x39344ed867f1592)))) (q (q (q (w 0xddc026837d1bc6 0x13600289a3006e 0x1d4c3b68285183d 0x21bc06a803713a6) (w 0x3b544ec831500a2 0xabc03688930912 0x144d18377009a 0x2042d38a5a8103)) (q (w 0x21bc06a803713a6 0x3b544ec831500a2 0xabc03688930912 0x144d18377009a) (w 0x116c0788c40800b 0x922026c0371aae 0x1b64de855d0b82 0x13e417b839f0079))) (q (q (w 0xdc23e819907ae 0x401a01ec00506ee 0xf415783d701c6 0xddc194847d0332) (w 0x401a01ec005006e 0x1e194800f000e 0xca400384830955 0x17046a5400786ee)) (q (w 0x264c00383db001f 0x1e00283771d86 0xb0c17d901f1449 0xa0400384c90532) (w 0xf44d1803713a6 0x27641878bb28103 0x254c42382a3032a 0x41407881b71126))))) (q (q (q (q (w 0xddc04080c70206 0x132401e89a3000a 0xa04028886f000e 0x13201ec03713a6) (w 0xf4026c9930252 0x97420c8aca807b 0xf448885db0bfe 0x1401b8377000e)) (q (w 0x4140298952807b 0x8f416380330052 0xa620c86231d4e 0x414029d0a912a5) (w 0x1b2439882c70066 0x42e434080290067 0xddc2ed81c30bfe 0x224a014c005006e))) (q (q (w 0x3a9c1638103184e 0x274c1bb803313b2 0x24442648005006e 0xa620c85f70052) (w 0x188c39882af00a5 0xddc01481c9038e 0xa620c8005006e 0xce34082b31555)) (q (w 0xaf44de8d57007d 0xa42ba857d0aba 0x3c01e83770066 0x1dcc0d3400f809a) (w 0x1e00780068053 0xddc4ed868d00d9 0x3b0c3d3400f806e 0xce46a5400f801e)))) (q (q (q (w 0x144437800f000e 0x196c68e812e800f 0x211c31480610506 0x110423189bd1222) (w 0xf5c2ca85c10bb6 0x1cc41cd89db07b6 0xddc6ab8ec3018e 0x144437803713a6)) (q (w 0x264a002c00f000a 0x12ca002c005000e 0x8c45ec400784b2 0x92007c309069a) (w 0x2442012c69505d6 0x408a019c8cd05b2 0x114450a403d945a 0x1a642e88956807f))) (q (q (w 0x3a82026c6d91d66 0x2c34408405381ba 0x20606e8b9280db 0x20e62183bf0759) (w 0x12dc2a884111a51 0x1b7471b40878cf6 0x29668e85348147 0x2ae00183f30105)) (q (w 0x2d621183090445 0x40d205ecb41058d 0xc8c36940d18bae 0x13f452f40d38dba) (w 0x25040018f8481c7 0x4fe29289408207 0x19ec2938393010d 0x1b3c5d6909682b7))))))) (q (q (q (q (q (q (w 0x1ec20aec4f9211a 0x38941b085990ad6 0x586080831682bf 0x30720dbc2f105a9) (w 0x1a1c43741c78056 0x261400089968393 0x7d658789848003 0x37b424c41f993ba)) (q (w 0x1d643808a751042 0x7ee18480dd0556 0x3ab46ed85711005 0x40c438e41ff8502) (w 0x2e0461481370b02 0x876140859f00ce 0xf5a111c51b0f9d 0x82c0194231a18e))) (q (q (w 0x8f634082c28417 0xca0e1c1c30065 0x1ac01942499f82 0x13e02786b280d7) (w 0x62e0d8818b0d7d 0x1d32103c2070065 0xd1c1a6832f04f2 0x274a12cd0a319c2)) (q (w 0x26f212ec9db007e 0x6da137c59d0b62 0xbe401583a503b6 0x70416b829907de) (w 0x22bc34688ba8057 0xa0e14a8872836f 0x92a151c0031b8d 0x34a125ce2d051e)))) (q (q (q (w 0x2702069c5010c2a 0x27744eb89b50e92 0xb6c34388b6851f 0xb3c45b42af9176) (w 0x22e41578ddf0567 0xcc0158026855f 0x226c0db84ad0bd6 0x22e415788ab0c9a)) (q (w 0xac5e188a88057 0x2cc6ef88aa8057 0x3c8c70980330132 0x22d415982db1a32) (w 0x24ca015c8b90056 0x1b7407140999c8e 0xabe2ea8a1e81c7 0xc1c2827d0711))) (q (q (w 0x31042f98ee684fb 0xade1a984ad0567 0x3acc2ee864b0bcd 0xfac15b88ef0dbe) (w 0x12b42f982210716 0x310423b82e106a6 0xae63448952856f 0x17cc40982b7070a)) (q (w 0xade25683531882 0xaf66208385117d 0x20443ba8f0f118d 0x254c2d5821b0d2a) (w 0x1f841a986ab04fa 0xaf41c487f30fa6 0xb5213ecc41056e 0x14a4240833f0576))))) (q (q (q (q (w 0xe54299816b21ba 0x23cc36e815d1132 0xe241c3906304fa 0x69462082b7057a) (w 0xd4c11382210346 0x35ba02fc7f300be 0xacc1a9415d8006 0x3f340ae89530712)) (q (w 0x9f64288c408347 0x1c0440e821b009d 0x2bcc0d887df18de 0xd6c13e80330166) (w 0x204c3e9805f104a 0x23bc0d184850006 0x13e1a9880521ca 0x19c339873903c9))) (q (q (w 0xaec019864b127a 0x2eb42ef83eb05f6 0xe1c8318dcb0dfa 0x1b646238b7d0fc2) (w 0x310402788f31d66 0xc24287d30442 0x68c1a990e511de 0x13e1a990df100a)) (q (w 0xc7dd41a38d16 0xd4c0d188ef03cb 0xb6c162404f809e 0x437c59480c701ba) (w 0x1f9c26a8353034a 0x39cc3f6805f104a 0x31041ac8523009e 0x12146e0816680bf)))) (q (q (q (w 0x20120b3c003044e 0xca40b381a383ca 0x17441ac85231ce6 0x17c6208353009e) (w 0x3cdc0278c410ba2 0xc43c404f86a6 0x17e50c87f311c2 0x1a2c4a0908b0099)) (q (w 0xfc4620811b100a 0x1fb402f83ed07ea 0x128c2838106809b 0x2cc0194107894e) (w 0x1a642e885df020e 0x418425441078db2 0x15020b3c0c701aa 0x41c45f41a5876a))) (q (q (w 0x20147a988251882 0xd5c02688151f9a 0x13602787ed00be 0x41e6208eb310f1) (w 0x1fb20f2c5e10065 0xfc482687f3020e 0x41e02f83f507da 0x2f1210dc3610ae5)) (q (w 0x1fb41fa804d0236 0x88602f83f107da 0x36d4113cf230065 0xfd487289411882) (w 0x17c1f883ed0fda 0x205402687e7020e 0xabc28741078442 0x88408387d28443)))))) (q (q (q (q (q (w 0xd6462090e51282 0xfb43f683f5009e 0x2e7a083c05f07e2 0x2cc41242218482) (w 0x20543f384eb1bbe 0x88401986d91746 0x31043f68107009a 0x662026c10705b6)) (q (w 0x5402f410788ee 0x17e00184ae802b 0x24a20ccc18508dd 0x13fc091422187d6) (w 0x90617088f48247 0x1cba13ec32915dd 0x135422e42af86a2 0x54e12b81528567))) (q (q (w 0x7212bc2e10a99 0xba4019401d81b6 0xade2ef803281b7 0xca146c28d0065) (w 0x178c01942bb8bb2 0xb2e2ea8032857b 0xca166c5c30065 0x172401942cf8bb6)) (q (w 0xba62e7803285b3 0xca16fc2df0065 0xa2401942918522 0x1de03b80328513) (w 0xca039c0730065 0xb5c01941c18382 0x76e0ed803285af 0xca0eec1dd0065)))) (q (q (q (w 0x6fc01941e183c2 0x7160e28032837f 0xca03dc07b0065 0xb8c01941df83be) (w 0x80e101803285c7 0xca100c2010065 0x81401942098412 0x7360f481cc8067)) (q (w 0x73a0e5c1e90395 0x7a414941cf83d2 0xa4e0f485e8840b 0x22fa0f4c1e90bc9) (w 0x174415c404d809a 0x18347b585751026 0x31040278359009a 0x41c1ea404d8fda))) (q (q (w 0x1a34343810285d7 0xfc41fa83ed0fe6 0x15e412181ca8207 0x7842c742438aea) (w 0xbde49e880685e3 0x40e09690df0205 0x177458780891049 0x40c40a8c41009a)) (q (w 0x36d47ae82b90fc2 0x205406e804d0362 0x174412140898206 0x310404487d30572) (w 0x22fa044c359009e 0x1a52121c8130006 0xae60d885ad0ace 0x132044c0890485))))) (q (q (q (q (w 0x40e0818815161e 0x90e36f82df0d41 0x22415b8103104a 0x22687289531882) (w 0x13407d81271145 0x132402683090fe6 0x2243f3804f1c32 0x201438481a3009b)) (q (w 0x1b7c34e404f809a 0x5760ae89528207 0x64c65441a3a1ca 0xca047c08f0522) (w 0xc0614881e105b2 0xb418ac1210345 0x150428d8a8a805b 0xa2411543178a86))) (q (q (w 0x11445cb428d851a 0xca64d189d31c5a 0xce627083611be1 0x16fa09fc527027d) (w 0x12142838a550252 0xcfc24d8980867f 0x41444ec882b0e42 0xf8a1a2cf7b1126)) (q (w 0x344c5da85411b3e 0x111c7cd435182fe 0x1c5c394854106a2 0x4c439087d51a26) (w 0xdfc08084a886a3 0x33944c08353890a 0x14a4453435587d6 0x45c0d1435792e6)))) (q (q (q (w 0x1ac0d143599e92 0x8c0dc435986b2 0x6e618289c48047 0x10d40248db70345) (w 0x1c8c2e0855d0c8a 0x32c15640498742 0x8fe11f8e38855b 0xd9608b810d0345)) (q (w 0x1a7434c81e901b5 0x1b443ef43738006 0x122408b815c86fb 0x50e0a1816286ff) (w 0x23617483a10119 0x30721c4c30f1941 0x70416443838706 0xdfc67f40f981f2))) (q (q (w 0x3f62b680fd046a 0xdb21bfc12902b9 0x1a7a1c5c105078a 0x57215ec2df057a) (w 0xe4e8018fa50202 0x3f20e3c02f038d 0xc86b40fd891e 0x45c086815c872b)) (q (w 0x7841668c38822f 0xe7615b8ece8733 0x80e16a825f0405 0x17602e81af1541) (w 0x2e00580110029 0x4616c81dd1fb1 0x68a00ac1e5202d 0x360068013002e)))))))) (q (q (q (q (q (q (q (w 0x7ba009c4fd09da 0xa342ba8e7304ca 0x290c6f282f50cf2 0x5e165860d0016) (w 0x19d20d7c52719ad 0xa242c8866f20ba 0x7be16c81dd0c7e 0x192c84282050ce5)) (q (w 0xbd601d81ca840b 0x51401086f90115 0x21c2010c16302ca 0x19ca045c9830312) (w 0x320a2c4710c2e 0x62663286ad0a66 0xe7e0df86111c11 0x6fe30d81bf0aed))) (q (q (w 0x13e0358077009d 0xa6417183c906b1 0xb8e57e896680d7 0x20ba1accf6907d1) (w 0x321d1c193030e 0x1c8414d409f813e 0xeb640787d11022 0x19721d7c2e30535)) (q (w 0x7e7af8fed003e 0x15dc1ad86810179 0x97c10040bd8afa 0x11c4006420185a6) (w 0xa240ee820884bf 0x3084011420985b2 0x3de439682a90556 0x16c4184800f13e6)))) (q (q (q (w 0x27b440887010eea 0xaaa011cefd100e 0x48404442899992 0x33aa034c07500d2) (w 0x32ac1634089896a 0x13bc3cb42a981fe 0x2302169cd130cae 0xb4c3a543b59436)) (q (w 0x18c42142d3865a 0x1f440538a4a877f 0x32053c695101e 0x4041e843c5883e) (w 0x19c152904a8203 0x1c846b586ee8793 0x9e47bc80d90196 0x358c4f98b771022))) (q (q (w 0x39f414343cb8d2a 0xd3400786f30e9e 0xcc43ba872113da 0x1a544f98811100e) (w 0xb2c63f43cd8612 0xf4e7d1898487a3 0x3921eac11b0d81 0x1f144ee841f15d2)) (q (w 0x35a46bb84cb1176 0x114458a8df5075e 0x12b44eb8959130a 0x203c3e888110e42) (w 0x1a5440687fd05c6 0x28d47d982ac875f 0x746a486550e5a 0xf5434383ae803b))))) (q (q (q (q (w 0x1c8424d895c875f 0x2c521edc6951022 0xebc34389d707a6 0x1a5440787d107b6) (w 0x126c4c243af87aa 0xf6e34a88110e42 0x38ec6fa818107aa 0x20443ba83af07f2)) (q (w 0x1a5440687fd05c6 0x2c2171d0b1048e 0x2ba44ee409f813e 0x107c221800d1aee) (w 0x12643e281a48163 0x3ae405884970996 0xeb414888bb030a 0x230425689cf1096))) (q (q (w 0x195c06e88071436 0x18c02a880f0fa2 0x1a5406e83670d0e 0x61475c809e8163) (w 0xf540588d04813f 0xa4404f40b185c6 0x2c605890b0834b 0x286c34383d3092d)) (q (w 0xf547998695100e 0x32058cd050162 0xa4475c809f08d2 0x6fe0df842e85c7) (w 0x1574562823b0c1a 0x168485d8cd313ba 0x2c3c343800b0b2a 0x225a058c3d50162)))) (q (q (q (w 0x34140588687160a 0x46c50388728163 0x25c434a88110e42 0x2a2a1b3c6870162) (w 0xfa21d6c51b04b2 0xebe288844b04b2 0xcde6298337148d 0x132c1ac851d06a1)) (q (w 0x1f4414d43d589a6 0x1dbc3b98baf0537 0xd2c0dc83d487c7 0x8b416941b987c6) (w 0x297419880dd07c6 0x23a439087d50e32 0x6e2169c0dd0936 0x256469280dd0306))) (q (q (w 0xb4c69241b993ae 0x12b40ac82dd0372 0x146c317803e8373 0x1f540c08540807f) (w 0x126c38f87210ee6 0x34fc22880031da2 0x4aa169c4ad02b2 0xb4c057412b8a36)) (q (w 0x2d52057c1b909a6 0xbf43e68359157a 0x51c6af85410256 0x1144057851f066a) (w 0x12b40ac84d30996 0xa844e940af8372 0x2be0dc80af0257 0x6e64b882bd13b5)))))) (q (q (q (q (q (w 0x15043ea87210935 0x60c1ac8bb485a7 0x33845d943d581ba 0x3742238d0f06b2) (w 0x6e605781b887d3 0x2854411844706b1 0xd646f5877087d7 0xfac28d85390302)) (q (w 0x24cc00189650c52 0x60c26984cb12da 0x25c1f543ed81ba 0x34fa04bc1831626) (w 0xfae0578133057a 0x25c1f682bd12a1 0x3741f5851f066a 0x12b40ac84d30996))) (q (q (w 0x8421f5c1b9015e 0x8dc4b643ed857a 0x2bc0dc83eb07da 0x25ac15e89d28373) (w 0x291a057c0af0372 0xbec1828a61078a 0x1dd4380822c8373 0x1540c282e2878b)) (q (w 0xbf481d81b885c7 0x2c71f824d05f6 0xfae16f8ece8373 0x211a0bec51b02f9) (w 0xb8e750813705c6 0x291c3a68443062d 0x29743b987d5045a 0xb8c38c871f0e42)))) (q (q (q (w 0xcbc19a88b715d2 0xb8e06e8951138e 0x331218bcf650ed9 0x150403187d5050e) (w 0x34b422187510eee 0xc147c68a470e86 0x193417181831796 0x18e06e8951138e)) (q (w 0x20ac41487210535 0xf8c1a586390dae 0x35143468127116e 0x276c03183330c9a) (w 0x271c4a887970fea 0x132c26980af044e 0x276c031833302fa 0x134c057822712da))) (q (q (w 0x1cac0bf417d8996 0xcdc411882b04a6 0x147c0bfc20d0c6a 0x110c3198a14841b) (w 0x5f410842538a36 0x211a0bec0af044e 0x9c404fca5b013e 0x1d4c3b6834d1b9a)) (q (w 0x132c5458a4719c2 0x3744a889c709a6 0x35044ed429b8a26 0x2c4a171c0af044e) (w 0x160a19bca8b19c2 0xb4c2128449050e 0x1d0c3a88127116e 0xcdc28d8b13060a))))) (q (q (q (q (w 0x276c4a889c70c9a 0xfb406e82e30306 0xa1e057822702fa 0x144c1388275013d) (w 0x3745748bb5013f 0x784313830a84eb 0x5fc10989bd0b06 0x9d445b851f05a6)) (q (w 0x271c32684d30996 0x60c1d889db12a2 0x27a0bfc3ed01ba 0x208c1a288b715d2) (w 0x5fc28d86370dae 0xfb41718287013f 0x2bc11389db02fa 0x132c0318210815f))) (q (q (w 0x2c72031c9db09a6 0x1f0c50a882b0772 0x147c1f18abb04aa 0x84406e8127116e) (w 0x276c1998951138e 0x434a031c0af00c6 0x2c4c4118449060a 0xcdc28d8633142a)) (q (w 0x694423417d8306 0xb4a0bfc51314b6 0xa6c28d817f0892 0xcbc19a88b715d2) (w 0x18c4b683ed13b6 0x2c4c67087e2834b 0x271c0d2817d0b76 0x276c057864d12a2)))) (q (q (q (w 0x18c4b683ed01ba 0x5f4199809e82fb 0x18c4b683ed13b6 0x35046a2825c80c7) (w 0x187c0ee858d0c4e 0x14dc26489db0dce 0x9bc81f855d0b2a 0x18c4e980af12da)) (q (w 0x1b9c30f409f8016 0x19620d2c00b02fb 0x18c43fe8af114f2 0xcdc1ac8771049a) (w 0x60c28d85390302 0x134c26584c9012e 0x3746a0825d8016 0x14dc4ed86e707da))) (q (q (w 0x18c4e98951138e 0x16541f54063813e 0x25c42ce89c0813f 0x19e435c81be84eb) (w 0x93410688b50296 0x60c5898a8b19c2 0x134c26584c904a6 0x52e005894d02b2)) (q (w 0x26bc0a583351b61 0x25ac4eb84c30b32 0x52e25685951376 0x286c5d7801d026d) (w 0x2c4c3b6876f14ba 0x134c26580970302 0x22ba00ec0dd02b2 0x7419a8183824e))))))) (q (q (q (q (q (q (w 0x12b42ce894710ce 0x1a6c0a582750d5e 0xc2ca82df180e 0xaf40578063013e) (w 0x4204176401d80c6 0x25b457489410c12 0x27e0a38d3e80c7 0xc146708ac102d1)) (q (w 0x110c3e087bf013e 0x271c79284e70a36 0x114c674409f92a2 0x2be4b688472102) (w 0x3844a083551ab9 0x26f416c814b83c2 0x5a64ed84b90d1a 0xbf40dfc2550965))) (q (q (w 0x51c6af8a15060a 0x83645b851f066a 0x112c86c89bd00c6 0x27c1f083f90802) (w 0x55c355896d02d2 0x276c3268e8710de 0x8320b4c01d1302 0x784070894115d2)) (q (w 0xfe422590d9137a 0x25b44ed864d07c2 0x260419f81690b2a 0x52c4de420d803a) (w 0x83404f84b921b2 0xcfc4b681690b2a 0x26040ab86ab13b6 0x2af4021409f803a)))) (q (q (q (w 0x2c447d787cd0f0e 0x34fc228851f028e 0x12b401f8f250802 0x25b44a889c702ae) (w 0x1aac4e988090afe 0x276c04f801d1a82 0x52e0948426807f 0x1e1c021835b0ef6)) (q (w 0x1f343ba8abd0336 0x14442a0868d0faa 0x25b4228803f07ce 0x26044e384c9095a) (w 0x276c04f89d3003a 0xea421384a4807f 0x15740d281dd0b1e 0xfc2ca903f04de))) (q (q (w 0x27c4e9833f12da 0x14dc2648981090a 0xadc34c403f803a 0x27e346831a8087) (w 0x7600e8169930a 0x69629b8125162d 0xaec106c2df0d3d 0x38640d2838704a7)) (q (w 0x2c24284371c52 0xfc00e8393057a 0x1c04504401d8992 0x22dc7148ad8807f) (w 0x121444989db1ef6 0x132444984d71302 0x1a341e941a5803a 0xc26b8dc684df))))) (q (q (q (q (w 0x741e9809f07a6 0x464026409f834a 0x2934714852f01d6 0x132400e809f090a) (w 0x21bc07b84a4803b 0x276c8288d3e813f 0x276a0d2c01d13b2 0xb7c34e4275828e)) (q (w 0xa6e29b82878dca 0x692169c4d51309 0x83200ec01d0536 0x740d282e3856e) (w 0xf3c1108940803b 0x8865d78bea834b 0xf1c851827904a1 0x1dbc3e6877d069a))) (q (q (w 0x271c18489db0442 0x121404f896d12a2 0x9d456c88b6813f 0x2604449809f1c72) (w 0x3964579409f8612 0x19c0f342518362 0x2934063824f03cf 0xb4c13ac0030612)) (q (w 0x9d418d868d0992 0x135426e84d9013e 0x68a13ac4c9003a 0x414444b80ef0252) (w 0x36b4295800c81df 0x38a41b880ef036e 0x121421b8e19149a 0x9d40b4800b0006)))) (q (q (q (w 0x135426e84d9013e 0x219a077c4c9003a 0x222a13ac88d01ee 0x21ca169c86501ee) (w 0x14b43b2430b91e2 0x213c07b8874865f 0xb4c1859051065e 0xd6c063827504a2)) (q (w 0xc2421b8e19149a 0x3bc3b0800b0006 0x135426e84d9013e 0x1f5204fc01d0992) (w 0x1fac6af40ef854a 0x3c9427384430f7e 0x357c2da81be81ef 0x10042258abf142a))) (q (q (w 0x162a152c33507c2 0xa4e37382931efe 0xcd42c180071a6d 0x5ee395817a800f) (w 0x1c0df87c31056 0x16bc149864d000f 0x25b44de85371362 0xbf418282fb066a)) (q (w 0x187a0dfc9db028e 0x1574373859303c6 0x26f429b81bf034a 0x14c421d83a70016) (w 0x3dc1f384b9097a 0x51c18282fd054a 0x25444e3853702ee 0x276c4de88930922)))))) (q (q (q (q (q (w 0x132404f89d90a1a 0x5de00e896d00ce 0x16d44d881a513a5 0xd5456c41a58b5e) (w 0x12440bb88b71ab2 0xcfc04f89d91126 0x5de449809f13b2 0x6fe14084511abd)) (q (w 0x12e425e81a5000e 0xbf415280f707ce 0x147c0a38335060a 0x25444e3809f13b6) (w 0xbfc4b680670922 0x1e00e89bd02ee 0xd6c4598cfd0f25 0x109c14084510ef6))) (q (q (w 0x47a07bc06713a6 0x3dc057860902c2 0x25b40928ae9034a 0x18a057c00b05fe) (w 0x146c79283f90802 0x3dc05785110a72 0x2ba409281a513b6 0xbfc4b68007116e)) (q (w 0x7426489bd02ee 0x27642488951138e 0x92a003c893013e 0x18e578842f039e) (w 0x2932003d0d9000d 0x121409680af8bda 0x1e264800702ae 0x15742de860d0101)))) (q (q (q (w 0x345c17d83288103 0x1dcc04089d30b6a 0x1c7c4d88a1b0ffa 0x106c6da87190e3a) (w 0x3de06e853712da 0x271c4ed8d41012d 0x37426984cb12a2 0x25e4e980071302)) (q (w 0xf541988f8d1765 0x47e06e851d0f2e 0x1b9c12e86d503fd 0x25444e3853713b6) (w 0x274c26b889309a6 0x260406e80970a72 0x7404f89d9000e 0x1994133817c812f))) (q (q (w 0x274c04b8d230e46 0x3dc26b88930a6e 0x27640038981137a 0x2c264801d013e) (w 0x29a42c386ea812f 0x26c2092c0dd0362 0x357409283d906f6 0x157c423847b00d2)) (q (w 0x171c1d080dd066a 0x274031406981ee 0x25043098093012a 0x131442381850c12) (w 0x2ba428985610362 0xef400640638016 0x2ba403189b1041e 0x1a445b40638742))))) (q (q (q (q (w 0x276c06e853700c6 0x5240ae406381ee 0x24c0cc809502e2 0x2ba40c289410c26) (w 0x13d4006406988f6 0x26c41de860d041e 0x157c423847b024a 0x3740a3833505f6)) (q (w 0x2564ed85c70742 0xc143bb833317f9 0x16c030855f019e 0x2760d880dd04fe) (w 0x1a40c2834f0019 0x2c57485130c12 0x11243cf879880d3 0x18404e87770b72))) (q (q (w 0x25445b8069108e 0xec406e8951138e 0x18c07b89db0c9a 0x31544234063937a) (w 0x22dc5d78069012b 0x18c1d6851f0ede 0x25444e3809713b6 0x224c06e84d30996)) (q (w 0x26044de80f709ae 0x7404f89d9000e 0xbf41a840078992 0x18e06e8a95060a) (w 0x182a003d0d9000d 0xc4432e8ead0c56 0x1db43b88a5d0ffa 0xc1c14084511a2e)))) (q (q (q (w 0x1c10840698b46 0x1ff47b98078800f 0xa043b6877114ba 0x12602489b080f3) (w 0x3ab204bc3250395 0x1dc403c87fd0c56 0xcbc45740798b3e 0x28dc4e089a91ef6)) (q (w 0x31c1cb8275060e 0x10dc70c8a4d0a1a 0x2c22882810006 0x26ec0df89c0813b) (w 0x45445740cf8006 0x37443380cf01ef 0x2a2a067c00312ca 0x10a40a980450e6e))) (q (q (w 0xa045c08c29072e 0x6fc07b404588a2 0x33c02288671382 0x2594703809d0636) (w 0x251c4db801d0992 0x11600380031376 0x223200cc1290031 0x3b0c4d480191a0e)) (q (w 0x6600189bb0502 0xc1417e8f1b2079 0x251c4db81470b06 0x454433409d9376) (w 0x270404e8182819f 0x6418d84cb09a6 0x13244dd8281008a 0xc04f89bf003a))))))))) (q (q (q (q (q (q (q (q (w 0x49c58b4045800e 0x38a434c85d1070e 0x1b6424284371c32 0x33a04ec00b1d66) (w 0x6e40a388af01ba 0x251c26584d7111a 0x27044db86d909a6 0x15d2067c0030992)) (q (w 0x379433c8e7305ea 0x26a481780f78c1a 0x38fc10c80cf204e 0x27418d84d7111a) (w 0x11436c8eb312ca 0x7429b84c9137e 0x2c0038003013e 0x31c5268dc2808b))) (q (q (w 0x26d204ec0450992 0x25c476180cf86de 0x275c1ad830b043a 0x55c4c28e19149a) (w 0x25c208ac4c90d1a 0x2a5403489b506ee 0x136c26783071c32 0x225c1e9895913ae)) (q (w 0x27408a868d0992 0x1a6022809f003a 0x27634680dd05b9 0x3494140811f00c5) (w 0x21cc256815912b2 0x18e26984cb0236 0xf54198832d07d1 0xcb47ca4115888e)))) (q (q (q (w 0xd2c68b862d0c56 0x47c08a80791bb6 0x564692859f0502 0x46c4ac8873095a) (w 0x132c269809d00c6 0x74034868d13ae 0x33a031c045013e 0x1a641ad80c70ba2)) (q (w 0x2d9c4c28e19149a 0x132434680698c9a 0x27c003804500c6 0x4a41c94079803a) (w 0x2be24280ae813b 0x19e43528b910455 0x31e42e88de50926 0x1b6475980af12ee))) (q (q (w 0x2bc4c140cf8016 0x174407b40cf819e 0x8646ba80f78db2 0x2c26486d91c7e) (w 0x1a3403f411f8ad2 0x154375407f9d66 0x11ec1b7835b07be 0x13144b788490bba)) (q (w 0x1fc2a788710116 0x47c2b081b10b36 0x1b64790407f8922 0x9bc08d807e8117) (w 0x11403180790922 0x1e00e809f000e 0x22640c4816b05cd 0x94200ec99912ee))))) (q (q (q (q (w 0xd6c1c380c7091a 0x121470c8a4d1c52 0x38fc10c80f71d66 0xd5a022c00b0db2) (w 0x3441b834100e2 0x3e340558327043e 0x1144bd897512ba 0x1aac25680690b36)) (q (w 0x740d8824d1d66 0x1b6471f821901ee 0x3044cd40458016 0x1a675a8ff880c7) (w 0x18c36c80450085 0x52c52640438006 0x3ab47f28258808b 0x25744c2845518fa))) (q (q (w 0x1b6c10f80d1106e 0x25fc4ba89770b3e 0xc031804512f6 0x1c612b90d4808b) (w 0x1e600180630ac2 0x38d44c28aa70335 0x217c36d821f106e 0x1e44bd897f12ea)) (q (w 0x18c02281b10b36 0x1c2022c0690006 0x1a6001806304a6 0x25d4038c2df1bbd) (w 0x377c4ba406980d2 0x11403480db1d6a 0xf943e087bf0086 0x55c00384c90d56)))) (q (q (q (w 0x417c19788aa8087 0x9aa022c3091332 0x1141c28069a0be 0x26d2022c309095a) (w 0x11602289a7070a 0x16540c98ed3107d 0x1b7c0c4873d12ca 0x266c3ab85491ce2)) (q (w 0x1140d882510562 0x3864526835b018e 0x2c1848003086e 0x1b7c2c480aa808b) (w 0x1cf43b88aba80f3 0x9fc03081f7130a 0x116407488a7106e 0x166c03c800d08e2))) (q (q (w 0xc9c36f89770362 0xc6c4ba885f070a 0x1e412f4045808a 0x25d419386df1552) (w 0x114171407f9d6a 0xc24034404580fe 0x1a3482f88ae80d3 0xdf4147407f8612)) (q (w 0x1494294906d00fe 0xd6c06383950a4e 0xc21b8e19149a 0x1140b4800b0216) (w 0x132402180458216 0x43540314043800e 0x404c097407f8006 0xcd4439409f81ba)))))) (q (q (q (q (q (w 0x213c41681b11b46 0x2a4404f885d10ca 0x116407482fb1552 0x342ca8a6108e2) (w 0xc9c0d09035044e 0x1b64759807f070a 0x2960528052813f 0x3203fc00700fd)) (q (w 0x3c5c369815b0c32 0x1d1c0eb828905f6 0x297439e87451856 0x131438c871d0356) (w 0xd744b5824d00a6 0x40d42ca81a101a2 0x44c422894d18b2 0x3f8a07bc00b0db6))) (q (q (w 0x18407b89af0362 0x165442284c310da 0x1b6c0898c59206a 0x69a030c4ad02b2) (w 0x21c40186cf0eea 0x154422081071d5a 0x14c28486d281ef 0x26d44258ee30c32)) (q (w 0x40d40d08527001a 0x1b3a08fc6db01ba 0x14c0438719044a 0x15444258ee3020e) (w 0xc43980dd023e 0x1b6c08990350342 0x3745188e34810f 0x21c0d888731096)))) (q (q (q (w 0x1b6c08980610d1a 0x331a030d0350b2a 0x10842058769012e 0x341b986970c32) (w 0x6445548139020e 0x30c0d08ddf00c2 0x377c16f80618db6 0x1324031809f00fe)) (q (w 0x1fe0218003000e 0x1a204bc0070729 0x16c41740699f26 0xcd4515405b909e) (w 0xc2403481b100b6 0x6c406e84c480b7 0x26d442588730b36 0x154422c805b1382))) (q (q (w 0x1e4006847101d2 0x12b41c283270dbe 0x417a02dc0030992 0x1a3443388af01ba) (w 0x1a609383090006 0x21cc06e85a713ad 0x42c02d80690612 0x25c021800700fe)) (q (w 0xadc121405b8236 0x92460a89b480f3 0x1a44eb887305be 0x3cc026406980f2) (w 0x43c027813d0232 0x16c034819101b6 0x10c03f810b012e 0x1a941224043800e))))) (q (q (q (q (w 0xd6c6f08493083a 0x944309847101c6 0x68419380cf001a 0x2c057885f1e66) (w 0xd5c4fd9022809b 0x345c07b876b0a1a 0x12b4026897f18fa 0x68436d89850006)) (q (w 0x16540578885060e 0x2bc0b4404da06a 0x192c2268144809f 0x124c10286a50456) (w 0x184c23880e31bc2 0x1b6c0018327001a 0xa8402dc00b0342 0xcd41c840698992))) (q (q (w 0xc34688af111a 0x49c25080690502 0x1fe18381e680d3 0x31bc07385fd20ad) (w 0x411415387570e32 0x1fc77181b11eaa 0x256445d83070502 0x225c43989d71382)) (q (w 0x56402d812700d2 0x1324256810b206a 0x1a61ca84a10006 0x138444b84e10545) (w 0x1c4085406980d2 0x1a60348395012f 0x13c03484e11b91 0x10c00180070992)))) (q (q (q (w 0x3ac08c81a2809f 0x5a42428a4d1c52 0x138402f810a80d3 0x17e001868d111a) (w 0x225c2708f150215 0x13c034839500be 0x10e00384c90086 0xb9c36e816b0311)) (q (w 0x3d64013804f9132 0x1c02189a31302 0xcd46c18b1280bf 0xc242648127116e) (w 0x27640218981090a 0x10c4ed804300be 0x9fc18b834280bf 0x298407482fb108e))) (q (q (w 0x6bc45b8941066a 0x1b7443780c30176 0xfdc2ab800c80d3 0x27e36e8529030e) (w 0x26c44b6821b0379 0x211c14683d1002a 0x184c23880e9063a 0x2ec0d7894114c2)) (q (w 0x3ae200ac00b0dba 0x64c148813f16d6 0x37402988470776 0x1a400a40af90de) (w 0x10b4811406990de 0x122067c2810b3e 0x33c4de81211192 0x29745d787fd0836))))))) (q (q (q (q (q (q (w 0x1db43b7877113f6 0x49c45b8abb0ed6 0x21bc06e815712a2 0x1a44e982810d56) (w 0x132400389a300be 0x2ec420d40498086 0x49c45b83350696 0x9c43908d08819f)) (q (w 0x14346fe88231056 0x3f7c4a085530126 0x211c0c984670106 0x15fc314859d014a) (w 0x239a041c96d01ba 0x24e166855d1baa 0x26c45b6817b0f69 0x1efc27284bd0126))) (q (q (w 0x4fc58983f91f5e 0x1c4d1850d0a4e 0x274c35580dd138e 0x24e021896d066a) (w 0x411c0e28c850065 0x1574429904902ba 0x2e0a019c1e1059a 0x342208c43071a)) (q (w 0x2960c981230aa6 0x36e0298b7f1c39 0x211c0c984670149 0x26c481f836101b6) (w 0x26f404981210066 0x3740ab896d0106 0x49c45b83350092 0x21bc02f806913a6)))) (q (q (q (w 0x10c26480071346 0x211c0c98eb68067 0x41c138828514b6 0x1434292813f1046) (w 0xff420386588107 0x12ec29087fd0f2a 0xa1455d88230ee2 0x1324041890d108e)) (q (w 0x55c4a889c71346 0x2bc44f84093866a 0xbac064813f03ba 0x3b6c174830d0b22) (w 0x189c31489bd0742 0x49c45b80330126 0x17c03489d30d56 0x10c26480071346))) (q (q (w 0x172a003c00b0092 0xc2443780dd024e 0x10c00389d900be 0x1e08d804313b6) (w 0xd0405d81af0019 0x49c2e240338dba 0x224c43780d5060e 0x276c02180070093)) (q (w 0x2612003c11b0086 0x1ff412d40439ba2 0x149429382e480bf 0x296318813a8127) (w 0xde41f9839b0461 0x282a06dc23f00f6 0x114450540e981aa 0x268c4b689d301d7))))) (q (q (q (q (w 0x66c4ed40f3800e 0x36406581d10dea 0x1f543ba872101e6 0x268c4b689d3162a) (w 0x3ce00389c712a2 0x49c45b8f7b13b5 0x14f40c089da81ef 0x207c22787750fa2)) (q (w 0x17e47578b071042 0x144ec89b10612 0x25444e38007067e 0x14f2002c9a313a6) (w 0x1f540cd8d691a5a 0x126c38f87210ee6 0x150c68981148233 0x4644ed41159ad2))) (q (q (w 0x3dc44980051302 0x271c00389d301e6 0x164d1886f12a2 0xd1c29e90a11689) (w 0x29743b987d50692 0xc1c38c871f0e42 0x14f405a854281e7 0x1c844f687730faa)) (q (w 0x238a05ac7190e3e 0x1c08fcd3f0e36 0x9541df81348247 0x1f543ba87211576) (w 0x147c4718305029e 0x32c69f8147066a 0x268c4a880070246 0x48e4ed896d0c9a)))) (q (q (q (w 0x260406e811f13b5 0x21bc0918004823f 0x224c06d8d5c8247 0x84c77240db81ee) (w 0x349c11183fb1a5a 0x1d1424e853d0a86 0x286c3b987d5045a 0x1c6438f872114ba)) (q (w 0x2ba40bf849b01ba 0x19344a889c7000e 0x49658789d90762 0x276c09284b1116d) (w 0x1c06d898101ba 0x1409180f71126 0x17c2002c9a310de 0x2140f640db80ce))) (q (q (w 0x2e6424d4123860e 0x268a092c00701ba 0x68a07bc89301ee 0x4740948dad047e) (w 0xebc4ed411d890a 0x1dcc3ea85430886 0x1d7c09b871f0e42 0x271c003896d00ce)) (q (w 0xcfc4ec413992a2 0x276c08e88b720a2 0x144d1886f0272 0x2dc471413981ee) (w 0x150c1e083ae816f 0x8843b787cd0a7a 0x25444e3800713b6 0x1dd41d7413b92da)))))) (q (q (q (q (q (w 0x2b7456d88210886 0x22da09ec3090d66 0x276c4ec811d20a2 0x4e4063813b14aa) (w 0x268c437848501ee 0x2e6420d4005800a 0x4e606e8b4e81ef 0x21bc0038005023d)) (q (w 0x2c11540059346 0x4ee00583a4823f 0x199a0a2c00b0e29 0x2c11441498016) (w 0x54e005854a8297 0xbca0adc00b0b09 0x2c100415d8016 0x236005808c82c3))) (q (q (w 0x80a0b4c00b0519 0x148c764400b8016 0x7940d1807b0416 0x22647ac852e82d7) (w 0xaac532838e82e3 0x276c5a7876d0336 0x2d3c38c813700b2 0x271c00381711302)) (q (w 0x274c4b6800512a2 0x224c183886f01aa 0x1cb483f8a9280b3 0xd1c13b82ef0e8e) (w 0x1db40b18165183e 0x2fec3a986010e4a 0x1c2b0805913b2 0x21bc06a89d3138e)))) (q (q (q (w 0x151202cc893060e 0x144c084851eb2 0x5943d98cee82cb 0x21bc06a896d000e) (w 0x5c64d88893060e 0x26c40b8805713b1 0x224c06a830700b2 0x15e4e9886f000e)) (q (w 0x22640498e6d084d 0x142808981090a 0x164092886e80b3 0x3d64013412580ae) (w 0x38aa0bbc00502e3 0x5dc4c080dd06c2 0x26c44b6886f000e 0x1bfc4c04125824a))) (q (q (w 0xc240038ab282f7 0x5ec00284fb090a 0x4940bec9d902f7 0x15e437800700ae) (w 0x49627c80930065 0x14c33b8291108d 0x3d94810871908ca 0x18340928981002e)) (q (w 0x25b443780050dba 0x34fa029c0570596 0xc1c003817f81f6 0x6064ec89db1126) (w 0x14e449830700a6 0x21bc4b68e4519dd 0x6140b28180830b 0x1c44980531362))))) (q (q (q (q (w 0x13c36e801680a7 0x14003817d0a02 0x596029805710de 0x3741b08cf5015d) (w 0x21bc003804f1302 0x5fc4ed40af800a 0x2bc4ec8309000e 0x15c02981651362)) (q (w 0x3dc4c0405392da 0x147ac8d5c80af 0x224c06a80570302 0x15e4378053000e) (w 0x1644ed80dd019d 0x274c140805710de 0x5dc4c0405980a6 0x21bc02c89b11b6a))) (q (q (w 0x276a029c05312da 0x14c027898100d2 0x14e02b80050a02 0x15c437800702f5) (w 0x276a029c05313b2 0x51412040498092 0x15e36e80bb04ca 0x17a02cc15d0825)) (q (w 0xf7c2be87710882 0x1ec1bd81c50696 0x48442381a3050a 0x18a4041890d0252) (w 0x5243228723137a 0x49c45b8335059e 0x12428089db13a6 0x202202fc053000a)))) (q (q (q (w 0x192057c05305d2 0x18a42cb865b19c6 0x2a61d080a880cb 0x1dc43fe8065137a) (w 0x211c0d182850696 0x19648681290242 0x26f41d081e10b21 0x19404186270c52)) (q (w 0xcd402f89b1015e 0x14044ed8127116e 0x274c024800500a6 0x64c37085a880bf) (w 0x1d4c3b687ad108e 0x274c02f89d90612 0x14c170898101ba 0x17e024886f000a))) (q (q (w 0x260443785010029 0x124002805305c2 0x1bc44ec401580be 0x374003801500bf) (w 0x1402982e11302 0x1c8c404401590de 0x276c03781490c8a 0x2aea032c00500a6)) (q (w 0x276c09388b71faa 0x274c14080651362 0x14c170898101ba 0x5600a886f000a) (w 0xb844c0850100d1 0x14c024801513b6 0x260406e805f000a 0x21bc002805305c2)))))))) (q (q (q (q (q (q (w 0xf2002c11b000e 0x31c37840158a3e 0x1acc50782b4807b 0x2ea2024c309066a) (w 0x3745a940538612 0x1965d883ae80bf 0x1a63af81370886 0x2c5410e828101dd)) (q (w 0x19c4bc897f00df 0x2be2f889ba8107 0x33e06e80671735 0x20e0018e070106) (w 0x1be033806f12f1 0x1bc06e821d015d 0x2c52037c77900ce 0x26a4605881f0fa2))) (q (q (w 0x2be00189bb137e 0x121452a80c71415 0x26ec22880e9111a 0xaec34c40e98006) (w 0x25e407486e5015e 0x14dc00189bb00be 0x3a600380ea815f 0x54075c12710e9)) (q (w 0x3546e29003112e 0x114400180e9018e 0x17c0038005015e 0x3c0c5264015800e) (w 0x54130405f818e 0xa6c0038005015e 0x14001826d000a 0x129c3808ede802b)))) (q (q (q (w 0xa5c757835b1042 0x3a615f8984815f 0x31407480dd01b5 0x5ba062c0031c0e) (w 0x270c4a6806700d2 0x381c02f89d7090a 0x17e06280830006 0x17c0018e0700dd)) (q (w 0xc7038451036a 0x1c00a826d04d2 0x229200ac0050006 0x8e4002405f82e6) (w 0x1c44cd4015802a 0x377c86a40698006 0x1400a806905be 0x49c51988ae80d3))) (q (q (w 0x1be4e089a90bf2 0x1a344da85f9015d 0x42c001825300de 0x3c3c45a406f890a) (w 0x1acc41081270eea 0x42c03789d70612 0x1a400a8005000e 0x20e37f897880df)) (q (w 0x20c34686ff1309 0x9b4041c10b0006 0x540348003000e 0x25d2034c06f000a) (w 0x8cc455406f8dfe 0x26844d38281024e 0x13e4049814a815f 0x12140578cb51eb2))))) (q (q (q (q (w 0x270402488ae8127 0x9c01e83828093 0x5400380930216 0xf60348067000a) (w 0x24e024894b1ae9 0x22d4057c30901f5 0x42c093809313ae 0xf40f48395206a)) (q (w 0xc0348015000e 0x14001826d000a 0x25e4091888c807b 0x1c34680030182) (w 0x14040434093800a 0x261406e807f112e 0x2e6a03fc0050126 0x1fc4bf808781ba))) (q (q (w 0xc81a81e90ac2 0x1a401e839500ce 0x20c0028007002a 0xf40028015000e) (w 0x93c002800304da 0x5608d80050006 0x22d201ec50100c1 0x3602030c8911ef6)) (q (w 0x65413e81450866 0x354c1bb8ec320f6 0xaf40024069890a 0x4644bc407f802a) (w 0x1a34001894710ce 0x40dc2eb86e500d2 0x20e29b84ad02b2 0x25e200cc5070031)))) (q (q (q (w 0x26fc4468019145e 0x26a402980850082 0x12b40ac800310ce 0x22d200cc0830d1a) (w 0x25fc26181270962 0x40dc2eb86e500d2 0x182020c0190a6e 0x14e09481270726)) (q (w 0x134445a811d1121 0x5402989d520a2 0x25fc261902880a7 0x1044d781b100a6) (w 0x1fc003801910da 0x33200cc005002a 0x1f543ba8721078a 0x37409388bb022a))) (q (q (w 0x175c3728069130a 0x14dc2568159206e 0x275c140887312b2 0x2bfc0ea82168083) (w 0x1c6439c834b019a 0x411418282fd0eda 0x2744c280dd152a 0x252c04289dd112e)) (q (w 0x275c1408041136a 0x6443989c112b2 0x1fc0ac8003000e 0x662568005002a) (w 0x40dc00186db214d 0xc09380488083 0x106020810b0d1a 0x26a406080851119)))))) (q (q (q (w 0x104001868d1336 0x1400a807f0032 0x252c6884049800e 0x1c02080490216) (w 0x1400a807f0006 0x14001827b0032 0x2772020c0050542 0x3744eb80d108be)) (q (w 0x12024c2e1130a 0x504680403d807a 0x2bfc82b81630bfa 0xcb439e8c6f0e4a) (w 0x17415387570eb2 0xf444b83071eaa 0x252c08581271176 0x37402489b50362))) (q (w 0x167c14082e1130a 0x27044ac89d7134e 0x56400c804110e6 0x140018007095a) (w 0x5608d807f002a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102583947390),(1,2040039),(2,136353871233077),(3,118205553811509),(5,70124671235668553455927336),(6,14631420108),(7,1711543788650274861),(8,1085494518957334568),(9,139103322218702),(10,131955824721973),(11,5192923329040936284947638702899240),(13,15504023604),(14,5192923329040899346388852876771412),(15,34714767393885434938667962935482419152891448508460),(16,25942869597531857995722190438660580716985209487376),(17,309521583996829993611907366943),(18,36573843402999164714557457),(19,16107888772),(20,235308172845097),(21,711636914335367193),(22,118208574070918),(24,572025878327058461),(25,9335137992517187502295),(26,11806925131696667623484),(27,132506520821961),(31,238047824420889),(33,1135023662786420829),(34,5111783780758637952099025441947701),(37,11073994836),(38,2821383226240577126038810783559051873733746729),(39,9335137992516717682845),(40,125908377215129),(43,76473450466227646342176944),(44,5132024102819174781986969403130057),(45,5132066196709519394160257404411945),(47,60452120854490118321930293),(49,1139537160098857056),(50,382498484063743525541990775110419872129065),(53,720660062817124392),(54,1697925784700100633),(55,67707667880909222787325977),(56,139104932864040),(57,79723788017704),(59,84121834528808),(60,136905372737576),(61,110510113595432),(62,68726255099945),(64,841875700164520313168417169433),(67,414377898519240712),(68,8228216243507776594053),(69,139104932995225),(70,8523364153085175857192),(71,72846082373759442292351016),(72,596757224861298180050812190853),(74,84633957606668921957720084),(75,1121520010595663912),(76,109959283499049),(78,1139528917520195704),(79,626470505961059945455249776797),(80,311992928758686605954488016926),(81,9335137992517187502281),(82,21104030014093996422269803700605632556),(83,168800160716414663565210438393528362483740),(84,8560329705424642711685),(85,1121520016971981000),(87,572025878327238687),(88,64987585124560023427915816),(89,8412152194057900466201),(90,10367633172710677823541),(91,4685909894465696505864),(93,1153060607929049303),(94,6896603643066257636832965005320244),(95,3300891422915516607769038626529334379084316676),(97,9445872500154502996125),(100,8781695141208057897161),(103,3394583755666615509017),(105,9335137992513898651700),(111,118211727753246),(112,8892375605649576943782),(113,1139543211977056444),(114,131956026753228),(115,5679337158002905140103077129609241),(117,118207969214492),(118,86321663205428),(120,117107988783156),(121,46691709480437441972046045952157655065),(122,86321931657268),(124,6936804518167793008680),(125,572025878327296031),(126,75264081839173107161432116),(127,86321663090740),(128,8449599695888791609477),(129,136905372737720),(130,117107988668468),(131,123709689569481),(132,1950127361685168153),(133,138555176222816),(136,11363757328497979400217),(137,77380107905922524633079953),(139,10268737656),(143,12483674284),(146,9335137994716412043477),(149,131949919142000),(153,118210922348574),(156,1878051627853062169),(157,139100905914420),(158,2576175536713696791419300799225897),(159,9150598493086072537208),(161,3166850113202627131669033295454389267786342420),(162,981902929958609095),(163,572010483016966175),(166,64987142073941680624042037),(167,4685968444013859799102),(168,1753209),(169,118211795820741),(170,1080950232232017972),(172,876630),(173,1044953325010231428),(175,31133566511757490439618580),(176,7047507517652698464296),(179,626462042926857258339456458773),(180,132503634845736),(181,596755108429326492121953255464),(182,4612140935321771155529),(183,532377689335602946719101558809),(184,1139542662221324501),(186,31435871776159289402007620),(188,544997682217951240),(193,126458266435614),(196,9445818456958974992544),(197,250085953045702788528489005064),(206,4612122914324513988633),(207,9445818456958974550161),(209,9798992004),(215,9445818456959310553295),(217,1603336997580382213),(219,15436333086),(221,544997682218082329),(224,90718635196456),(225,125905154768936),(227,118211795296389),(228,136349643431960),(230,1026915284114505769),(232,153936527040519),(236,9445872508401713111253),(237,11745419304),(239,11208286248),(240,15503515688),(242,132506789158952),(244,8855486620552901754921),(245,31433842382078812268691464),(247,5192893615455686093423522372681768),(250,7821987009531885297689),(252,9298113845546359103513),(253,70126146885093315177783321),(254,14429487230),(259,8560118003803140194344),(260,8892371076208741384232),(262,16712007720),(264,136353871233048),(266,14647975849154721423385),(269,15385039467770274029593),(271,77380587521265688409940052),(280,72845824317529935047622789),(282,117108995465268),(283,136902620471368),(284,16711745608),(285,76473450461726246140805320),(286,1022420481855356980),(291,16107118704),(296,31133566403657354145243156),(297,16711983144),(305,16108011632),(310,15436283928),(321,16711352344),(323,1135044011402985512),(330,136899399245848),(332,1466420),(334,12013690932),(335,131956831412336),(340,66497856856305024539598900),(342,1387137824704372755),(343,252565763055637102942576877574),(345,2535578531065224425210870703341584),(347,136905372803112),(348,4464566976132877197337),(349,136904835899432),(350,16711753768),(352,846777896962129972),(353,846777896961998900),(354,828760198978109492),(355,846774597487591476),(356,846777896022474804),(363,12415565864),(364,132506789404712),(365,16711622708),(366,14429437976),(367,16711622696),(368,123709488275657),(369,16712081448),(371,9335137992516717682876),(374,3837283095438514397192),(376,1044962122311188520),(379,1697912588882845737),(380,846777896961876020),(383,1040453574143418569),(384,8892371065211611840552),(385,1387177408666705956),(394,14429503620),(396,103916399468596),(399,1013428127953821748),(400,1013398437113085968),(401,139100905775156),(403,9187564039927376830671),(412,309517654655852341340592898077),(413,1139534415615606868),(414,3726625148992582000660),(425,8117535783463834329221),(433,76473081517822177854128181),(434,1253508),(435,532378297340395715772730220597),(436,136901815468084),(437,1139511871331672116),(438,136900204724276),(442,125908443381812),(447,118207298961528),(448,846777894210412596),(449,1031442526463230085),(450,136905372770529),(452,563012082606612509),(453,1121514519010517044),(460,127008962560040),(462,1139547611097137192),(463,1085494519158644776),(465,1013398437380734992),(469,138555177050236),(473,532374667869707735173251375129),(474,229253879193653),(481,544997683829112905),(484,1072092647864434219839840919577),(485,2454434036764687172359101675200537),(486,20771641883031961537639811428947058713),(487,1085494519158989007),(493,7821987007333331804185),(494,8449437545956878884916),(511,277331515718223329419927584784),(513,9335174030109158121524),(514,2535563673064374704558032568967193),(522,136901949448244),(525,84633957858870501090467860),(533,25568682004),(569,1121513416210751540),(572,1153060607525888052),(575,6789122479187865673780),(583,125904350126132),(586,959382182841000069),(589,153937332576281),(591,76473450434668909953187892),(611,138553901179004),(625,1139511871331786804),(629,8322211925),(632,9445872508950931791924),(641,17181909044),(650,572025879401029680),(652,1139537709519003701),(657,108312969494662),(676,136905372737737),(679,9297843628468399939605),(684,8449568153646620778548),(685,5192923331156999191128259740041336),(689,84930913099093473694523412),(690,66525352763417),(694,16712007732),(695,34087612129297),(722,1080989263351193705),(759,16711860310),(762,262463237744567271133242507268),(765,14362337366),(769,126458199482470),(770,563005484932898857),(775,14362280022),(782,8892371100951109099721),(784,37783101291044113534853193),(786,117656267980886),(797,1753174),(800,77380144848943670346776751),(803,871611341558262914637089013776),(809,14362329209),(821,1585335794821480533),(855,126457260007496),(864,10201538584),(869,16912687228),(870,10920940921525658525704),(890,1823994134176776196),(895,563000536660877337),(896,3547445),(898,207266330877972),(911,3514649),(912,3547417),(914,3514653),(915,3547421),(925,3449129),(926,3481897),(928,3547433),(931,1783483730447679532),(942,279256163923689480),(943,29319919527911915526496276),(954,3547457),(974,1878069770600489028),(979,16644751480),(980,3318097),(982,175929444237329),(988,544759510679549850211432243333),(994,2555846082063747991168796903096350),(1000,3514721),(1003,3416421),(1004,3449189),(1013,1819512527466668073),(1022,3481969),(1028,136354877923448),(1029,107607384921959781167112265),(1036,2213847999418284015624),(1056,206716306792489),(1077,111225861386504544165945392),(1095,46733271146521),(1100,1139534415213011092),(1128,1711436583985127484),(1137,1585336894333091871),(1182,1878056573977665577),(1270,3416445),(1273,66527433310268),(1279,1261054626854281224),(1282,1711436583582441549),(1284,169328347684889),(1288,175925887311889),(1293,3416405),(1328,9445872508949925167261),(1332,382843355278901268),(1334,4169419077552741883933),(1338,3514709),(1339,131956831289431),(1353,4612100382582011887636),(1359,68725651259452),(1373,175930383663135),(1374,3449161),(1376,1819524075560099884),(1377,89464348038143194538647559),(1387,229256563753020),(1389,563003286044246076),(1396,1139531116677685405),(1402,229254349103172),(1404,124259512541371),(1412,4612140932572992053308),(1415,563003285439946777),(1423,1531279404817883209),(1427,37783101282028116576018457),(1429,4612172460519162552345),(1431,99135643779503741924089881),(1432,208923115102300),(1434,208919893876828),(1439,68726725001276),(1448,436900847076155412),(1452,111225787599531549271654441),(1456,37783101291044111924101137),(1459,1157562001888608368),(1467,66527433007124),(1470,139104932995304),(1479,3579082725447514095624),(1495,3449113),(1497,32988570263572),(1510,138552827412601),(1515,14362329191),(1518,89464237222577360865640473),(1521,15436791934),(1524,1135044011402985625),(1525,153936527171609),(1535,136901614051380),(1536,16644751446),(1539,16712007833),(1541,1711436585461653596),(1558,89464679944432381115809817),(1561,4464440867097980248089),(1569,123709756727494),(1572,136904567234744),(1578,1261030437329993745),(1586,9445818456958974943392),(1593,1026930674659663941),(1596,76473745654667421163258044),(1607,1085494519158849702),(1609,1080989263015518249),(1610,1860056472475123774),(1611,208915598581789),(1618,101167016493119),(1632,1135033560404377661),(1638,1121528813467541688),(1641,1026930674659958889),(1649,9150553444994096554104),(1653,923348437818286213),(1655,102762421323924269040902169),(1664,2150190453584585897409895756611588),(1672,126459139055716),(1675,175929444237353),(1680,68725651234847),(1681,1117018059497611305),(1682,14429437982),(1689,1134993975838253151),(1692,10671341654),(1693,8456421406),(1695,136353871233054),(1696,1117010913611677759),(1698,9150553404306864480351),(1699,103908009779208),(1710,136353871331448),(1713,66527433293872),(1723,1585335794821406800),(1724,208924121587765),(1727,125358754791454),(1730,414377899525873672),(1732,1261048030589820948),(1734,138552894587004),(1735,16912449657),(1740,175930249535519),(1742,436900846605934617),(1745,31434764813871285134458897),(1754,3726625148993387438105),(1758,851249056633888809),(1762,15436775508),(1765,1067478469435760772),(1775,139104932864184),(1776,9335178533710866424028),(1793,828750302635262087),(1795,1080990367828746281),(1797,1153058409979617464),(1801,1139547611097505976),(1811,13134590746619634556964),(1818,89464680084040120937947153),(1819,9445818456959444811977),(1833,13503584176538181550119),(1835,13134550210372281212969),(1842,237502900961340),(1848,136905372795105),(1872,1261048029516038161),(1881,139104932995273),(1894,1884227),(1902,136905372770488),(1908,175930249560117),(1910,111225344864159680141066285),(1911,136905372770457),(1912,563009333559541845),(1918,206716307120201),(1922,1585320401322975249),(1927,175930383761439),(1930,139104932864153),(1943,1884281),(1961,1139534415213011140),(1962,11363649242107258052628),(1964,1139534415213011077),(1973,1085497268072390852),(1981,572010482547023901),(2008,13577375657532561621039),(2012,9150287705672744869909),(2018,702645113209921557),(2030,382843353399721992),(2038,13577312604388730724400),(2049,1139528917520195732),(2061,1884247),(2070,99135754568056224505733137),(2085,544975689837912084),(2088,572025878662783007),(2093,7822131124719961407541),(2097,1026935627428962436),(2098,1139534415614607388),(2101,8523413689382341042342),(2102,1031444175731146949),(2107,76472970819349935096955080),(2109,139102919499972),(2112,9150485859658302169097),(2122,3726481016211514793992),(2131,126458870620256),(2133,1261037035473543173),(2141,1080973870188404841),(2148,122406174444903459155230726),(2150,15033376864),(2155,15436873824),(2160,1139543212379906212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751260 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x664d48db512f1 0xf64cc8db512e9 0x1063ac871f025d 0x26fa024c5d10419) (w 0x14e4a389c1027a 0x19c3af8065026d 0xe0c6c6405d8886 0x25544ee805d018e)) (q (w 0x2faa030c4ad02b2 0x1a344ac8065816a 0x14c2d1816f00c2 0x17445be84850006) (w 0x25ba030c4ad02b2 0x2df40308971029a 0xd2030c0490ba2 0xc2435988210eea))) (q (q (w 0x2df403089a70216 0x2e3a01ac5d1070a 0x25e406e805d80ba 0x172030c067128e) (w 0x37406f405d80ce 0x1c641da893680d3 0x51c034813700ba 0x1a663c82fb00ce)) (q (w 0x19c03480871309 0x12b401a81590092 0x7e4346806080d3 0xc256815900d2) (w 0x4ca030c0350092 0x25bc63c82fb028e 0x1844b8895d161e 0x33c4b04061806a)))) (q (q (q (w 0xd4030838512ea 0xd6001826d0092 0x2dc43a88a101e5 0x49c02f806717d6) (w 0x5417183b3013a 0x14a024c005000e 0xc00383b30d1a 0x2b0c37a4053800a)) (q (w 0x3640658ac10e72 0xc245498a9f15ae 0x25bc0d8859b0c0a 0x24cc4b3896512c6) (w 0xd4001804900a6 0x1c002801505c6 0x27403289dc8093 0x26d40339095112e))) (q (q (w 0xd4024895912e2 0x1c002801505c6 0x37405b80de8093 0x250a029c06700ba) (w 0xecc02989371b6a 0x12400382e3006a 0xc3578015000a 0x36d44da4053800a)) (q (w 0x14c02ec971130a 0x5417180350092 0x2232024c007000a 0x14e4d48063212a) (w 0x74026c4f90099 0x1b6435584911332 0x17e04e8888803b 0x17c026c04f0099))))) (q (q (q (q (w 0xc029801d212a 0x1400a86ab0922 0x6cc72b8d00803b 0x2f743668303055a) (w 0x60c2d18d7f0362 0x1d0438087d91e1e 0x208440d81590eea 0x7408583090d66)) (q (w 0xc00384ad00ce 0x1aac026401d800a 0x2bc085404d8922 0x258409388a5009a) (w 0xd4001801d12ca 0x1c002801505c6 0x13ec022401d8092 0x442022c491000a))) (q (q (w 0x11444b80d50082 0x19c02681b10216 0x27044b889a7136a 0xb8c01a8003003a) (w 0x1240038005002a 0x1060438976803b 0xcd407182fb1b45 0x6bc41b88a7001a)) (q (w 0x2214832821f0186 0x6340a188a6808b 0x107c63288370e4a 0x9cc13c827f0eb2) (w 0x62c7aa833b06be 0xc1c06a805b04a2 0x36d449b804502ae 0x56400c80410362)))) (q (q (q (w 0xf40558e710b2a 0xd400184ad00ce 0x6611b86d905c6 0x1bfc41b819f114d) (w 0x67a01ec03d0dbe 0x258441a88a50dbe 0x1dd45088f0f007a 0x42c18486b31042)) (q (w 0x12400e805d0032 0x1400a82e3006a 0x14001826d000e 0x153c6998b508033) (w 0x2c3c82d401d9306 0x12546c6401d803a 0x277445c8f7b112a 0xab48644035890a))) (q (q (w 0x1d043808a931586 0x20840d8859b1582 0x22b445088af00fa 0xc248288a9f0d66) (w 0x366456185f4807b 0x1db439c80cb069a 0x6c42cd893d0262 0x26d445d80b52156)) (q (w 0xc2401e89c112b2 0xdc0ac8127006a 0xb8c7598003095a 0xd4093801c806b) (w 0x3ec455401d9d66 0xc241708127134e 0x1ba01aceb30216 0x7408580350a92)))))) (q (q (q (q (q (w 0x5400c8eb3000e 0x14001826d000a 0x1e3d380058236 0x142f780032035) (w 0xc53b4005800e 0x5623a800c800f 0x1200cc22f1dd9 0x107c053401d8d0e)) (q (w 0x26d40ec880b001a 0x1244013810106a6 0x277428c89970162 0x1f5c2288959139e) (w 0x1a5440787d1100e 0x225c26483b12176 0x34ea01ac9d7000a 0x282401a868b0046))) (q (q (w 0x204438086e70786 0x275c4e089cf0d2a 0xec4349801d2176 0x43340028689000a) (w 0xd600286c1000a 0x20441e48281048d 0x1401a85b71082 0xf63608004806b)) (q (w 0x1a2c0024035806a 0x3d6405c81a28083 0x2774022c1291132 0x12601a80050d0e) (w 0x142d8868707b5 0x12600281510092 0x1477e81091021 0x1554294882e809b)))) (q (q (q (w 0x3ac1d184fb0226 0xc243d68023009a 0x1477e88110eea 0x1aac00286930dc2) (w 0x2612011c00502a2 0x124011801d00da 0x8e0028efd006a 0x8c03381790009)) (q (w 0x27b402486ab1af2 0x8e0028efd100e 0x1201ac0c71131 0x143608023048e) (w 0x126574809e8047 0x26144d38367132d 0x154180404d800a 0x14e75081371096))) (q (q (w 0x212c180802f03f9 0x14c0b3835b004a 0x3844ee89a70096 0x1a544088721090a) (w 0x12440f082d9000a 0xec44e0804d132e 0x261410d89b4804b 0x1b740228013002e)) (q (w 0x7844cb89dd01c2 0x7401289c105b2 0x1a5440380230762 0x1a940b44025800a) (w 0x372c8318de10cee 0x3d4c27c8f59024a 0x16541d8863b0dba 0x1b7411d8016805f))))) (q (q (q (q (w 0x334c02590e0802f 0x405889a6808b 0xec44ee80450922 0x5c6694001800a) (w 0x270400089dd005e 0x9434383b1000a 0x1434580050046 0x74c1c68c8e8003)) (q (w 0x6a41ad81f31866 0x16dc30690e11ed6 0x2104408874100ce 0x16dc85580be802f) (w 0x1c8403383b10132 0x1c040d882ad0e82 0x26d400288411022 0x27744e08023002e))) (q (q (w 0x60028001003a 0x15e408f8af920d9 0xb644c2804b073e 0x462ae8011079e) (w 0x6a440c83b714d1 0x334c00880dd03f6 0x22ec4cb89cf079a 0x19341d882d91a72)) (q (w 0x159418480051382 0x7400080050046 0xca000c0050d16 0x1a24000401189f2) (w 0x600286c1000a 0x265c44b90031309 0x8e5bb8004802f 0x8c06380dd002d)))) (q (q (q (w 0x204400e89dd007e 0x7f200bc0050d2a 0x8e1d082ff0122 0x261424d80dd0ac5) (w 0x16944da867f0046 0x5c2ca839905e2 0x270400089710742 0x265a00bc005003a)) (q (w 0x1a2c00b8023803a 0x1ec0fe4017800a 0x14640114025811a 0x8c4649402f8c06) (w 0x41ec1b180c716ee 0x12c25381fd038e 0x14248848502a6 0x2044eb40338742))) (q (q (w 0x1a542d685b3136a 0x1c6438f8a1b101e 0x261406e8131000a 0x744e089710066) (w 0x146c780170002 0x2f34002802f002f 0x143448005002e 0x265c0128984802f)) (q (w 0x44e08971161e 0x14345801d002e 0x262a012c0050d12 0xb844cb402f8306) (w 0xcc44789848067 0x10400e8971134e 0x5c00080250612 0x16b417b8694804b))))))) (q (q (q (q (q (q (w 0xfe0028037136a 0x3cbc2d6861d1369 0x275c32987050d2a 0xfa020c971000a) (w 0x10406e89850612 0x25c4012801713ae 0x345a01fc001003a 0x1a5440887750612)) (q (w 0x5c01f80418b66 0x28201fc005004a 0xc247748d63001e 0xc0c40389ed0eea) (w 0x16b434a88110e02 0xdc4da81b1000a 0x12007c9d7139e 0x3c0fa40458572))) (q (q (w 0xc241e5400f92e2 0xdc4da85ad000a 0x275c4b88959139e 0xffa01bc00f000a) (w 0x2d4462a8d770a3a 0xc4c09c87190f96 0x3740ce8b2b008a 0x3c01b89850086)) (q (w 0x104002400f8d56 0x401f89a7001e 0xf400e8025002e 0x1434580230236) (w 0x1608d89968003 0x3e000805101f9 0x202200bc12106fd 0x41ba401d8036)))) (q (q (q (w 0xa7407882c48047 0x11c10340258002 0xde00081df05ae 0xf6000801b1e5d) (w 0x764ed8001003a 0x106624803f807a 0x70c01280370345 0xfc16d82990ab2)) (q (w 0xb6c76e40378002 0xda022c001007e 0x5a01bc03f0576 0xa642ac85ef0d26) (w 0x5e000803f05b6 0x30b41a581d31949 0x1c7438f873d0ee6 0x8e41418067026a))) (q (q (w 0xa6400b80070502 0x3c02282db0082 0x401b803f0d26 0x27b459880bc800f) (w 0x68a007c0011436 0x3d40c78e0308fe 0x13ac2f740178002 0x10600082c0806f)) (q (w 0xb0a022c0010589 0x4163404d8002 0x14e00082c880a3 0x41202dc00101e1) (w 0x414c405d8002 0x186000831880bf 0xda2031c0010645 0x41b540658002))))) (q (q (q (q (w 0x1b6000836c80d3 0x4ea037c0010701 0x41ee407b8002 0x206000840280ff) (w 0x1052041c0010165 0x417c40858002 0x2360008472810f 0x123a048c00108f1)) (q (w 0x424f40938002 0x27600084e28133 0xc7a04fc00109e1 0x428140a18002) (w 0x6e000801a814f 0x15b2057c0010469 0x407640b18002 0x2d600082da8167))) (q (q (w 0x55205bc00117fd 0x407f40b98002 0xae000802a817b 0x8f205fc00101a5) (w 0x40e040c18002 0x31600082d68187 0x1aa065c00101f1 0x41c5406b8002)) (q (w 0x600082a8819b 0x3e4f68b35001d 0x23a05ec0bd0345 0x42c4ec407380e6) (w 0x33e222886a811f 0x3712068c2811575 0x72003c01b000e 0x9a00ec03d04a6)))) (q (q (q (w 0x52013c05f00fe 0x191a00ac0ad08d2 0x27b43ea8d77140a 0x1ea410a87190e42) (w 0x9cc26a87eb0e8e 0x3484202827f04f2 0x24c08b403d89aa 0x1a4c709886d00ff)) (q (w 0x3bbc1364093816a 0x21b2056c03f0036 0xfc04980ad17d2 0x384c2638b668127) (w 0xfc05a801b1c16 0x435a056c01b04c6 0x24c2568159007a 0x1c0568ecd003a))) (q (q (w 0x135486b403d8036 0x19c2d181f681a7 0x3c4cd89610352 0x3124003801b11c6) (w 0x3e00e803f016a 0x3564b88405134d 0x1cec3e880d3001d 0x2aec3b6876f0ee6)) (q (w 0x1744766803d01aa 0x312425681590036 0x24c003803f016a 0x25aa007c0ad003a) (w 0x3c4a689a1080a 0x12b40ac801d015a 0xfc05a8c49000e 0x49c0db40078126)))))) (q (q (q (q (q (w 0xa7a003c01b000e 0x1c1c289d70036 0x36244b24007807e 0x2aec3b7868d175e) (w 0x193401380c71892 0x2d4349807f04da 0x1c00e8281007e 0xa4032400f8036)) (q (w 0x7ac09b81a90e3e 0x9b4007897100ce 0x312400d8e070502 0x1c3268027018e) (w 0x1a4c05a801d00fe 0x6c09381b7007e 0x1c3478022800f 0x761958084801f))) (q (q (w 0x2704007800717ad 0x68a003c00f0036 0x112007c05b00ba 0x357400dc05d0186) (w 0x46c4378083018a 0x1c02f86871302 0x6c18a40239802 0x9e02f80c50252)) (q (w 0x8e01186871345 0xa604e80690345 0x2c7c16c80c912d9 0x286c4de80c113a6) (w 0x189c06382fb0bf2 0x2b6c77887cb0d1a 0x19ac26a814f16a2 0x22dc4ec83350a3e)))) (q (q (q (w 0x3144d881270052 0x367201ec0070252 0x20c01e88931a8a 0x8c34389a30422) (w 0x14a011cc01000e 0xf605c81a30186 0xc5201fc0b30179 0x4a401f806d0186)) (q (w 0xa1c171802280b7 0x9c2f7405d8046 0xc68840698046 0x17ba049c00700ff) (w 0x25e204ec02300b6 0x25944dd888d14da 0xe7415e80030d1a 0x174034809305be))) (q (q (w 0xc853809d0046 0x3341bf405d8046 0x20c14a40698d26 0x1c08d805d0046) (w 0x24e2ee869e80bb 0x8c001805d214d 0x1a3408d886680bb 0x1a4c02e860e813b)) (q (w 0x3a011c68f0046 0x16471b405d810a 0x4436e847703ca 0x4c04f4059800e) (w 0x15c02c81690a4e 0x2643dc81cc80af 0x21605a810280b3 0x26bc01186871362))))) (q (q (q (q (w 0x14040244099800e 0x1b2423286408093 0x4e03d86dd0026 0x140404083270019) (w 0x4a006c5490156 0x21ba009c07b0516 0x183c08d886d010a 0xc52040c0230d0e)) (q (w 0x17c0628129010e 0xae093802a810f 0x14a02bc6dd00ad 0x68c0b480c300c2) (w 0x186090803f02d6 0x11dc2e380a902b5 0x4a406280608153 0x79402b40618046))) (q (q (w 0x298409f80a280af 0x2ae36e850100c6 0x11c04d828b0029 0x1ec20b800f032e) (w 0x3d4c44c818920ee 0x1b7405d848505ce 0x3ee419e4015800e 0x202204dc12d12da)) (q (w 0x1ec4c0836103de 0x15c4b68087004e 0x23c36e809900e2 0x14202bc0230a6e) (w 0x5141eb803b0072 0x1b7405d847701c6 0x28c044813e8077 0x357403a803b0026)))) (q (q (q (w 0x11dc2ad80ab032e 0x14dc04786dd0a92 0x162009c12700be 0xd840338fdd018e) (w 0x2444c0809f12da 0x140403180bf001a 0x3600386dd009e 0x29c04c809b1301)) (q (w 0x26400680150077 0x15c29b808f0dba 0x36011812d0026 0x14a402480110075) (w 0x4b402b8013001a 0x8c29b808f0dba 0x2a006c6870102 0x1ec10481e1005a))) (q (q (w 0x21c0628129137a 0x25b402f85af0b32 0x342ca8e710026 0x8c29b808f0c1e) (w 0x1a1c040812d0132 0x14c8408d46801b 0xfc6ae80c300e6 0x31409480611a82)) (q (w 0x2a440440118046 0x15bc04040138046 0x109464a4015866a 0x4d417687170566) (w 0xcd4033809906c2 0x148415982ec805b 0x19c4a88015005a 0x1a1c4b683610102)))))))) (q (q (q (q (q (q (w 0x2040338d850132 0x264343896d06c2 0x2844c080110026 0x56400680810046) (w 0x3a009c687116e 0x260424284a50252 0x5601884c909c2 0x1a1c45b80131126)) (q (w 0x49c0118085001a 0x25b405489bc8027 0x20400885af0b36 0x1a1c01180990026) (w 0x224c00a88b68023 0x343438011024e 0x8c00985951ce2 0x4aa006c6870c4a))) (q (q (w 0x36347800d0d0e 0x460e4811b0bf5 0x183a009c68d1981 0x440018693013a) (w 0xac17d8f0e8023 0x34469f402b810e 0x1a1c008800d0056 0x30c02a81608057)) (q (w 0x76c16a8d5d13fe 0xa44c0807b1126 0x3140948027010e 0x38d4423402980be) (w 0x402881930352 0x348c0118501007e 0x60318007001a 0x19fc03d82d120d5)))) (q (q (q (w 0xe425b8051008a 0xf5c09f80e50a46 0x34326807519d6 0x68c621810700be) (w 0x25401181210252 0x4a40d180011f72 0x17c096868d137a 0x48417089810e76)) (q (w 0x1dbc5d7802919c6 0x4429b808f0056 0x8a000c0230d0e 0xb6006864d02e2) (w 0xd840e882af165d 0x26c401689810836 0x33c346800712da 0x348c140800112da))) (q (q (w 0x2af45d787fd0052 0x23c015876f0ee2 0x3401185370d0e 0xf2000c0070022) (w 0xc3c4498d5d0012 0x4a46a08b3f05f6 0x26c42fc864d018a 0x7a004c007001a)) (q (w 0x27b43fe89811f62 0x224c3b687710142 0x2544011801501a2 0xa0428a807d1a46) (w 0x344d885f90012 0x43438d3f000e 0x1b6c053400182b2 0x5601180098756))))) (q (q (q (q (w 0x222c64b80d70855 0x2cfa00fc00712ee 0x342fc86ab0026 0x229459388a68027) (w 0x4c19a812710ea 0x9c02d82bd003e 0x4e00a8003001a 0x7e003807f0001)) (q (w 0x1ff460580a516b1 0x1dc44a3897913da 0x1454068868d0eda 0x3600682810bf2) (w 0x1f4006868d005d 0x4c0908069003e 0x4001801502b2 0x582000c5fb0022))) (q (q (w 0x1a3c000400d8186 0x434489da8003 0x4e00089c08023 0xd9403b800d0195) (w 0x4c0f082d50d82 0x1ba006c0c500be 0x17c06182070016 0x542005c1e1018a)) (q (w 0x416c800b03fa 0x31c17d80528017 0x7f45bb89f30186 0x1a2c00080c5132e) (w 0x2c16a832b0b4a 0x4c062805f03c2 0x1c0008011001a 0x68c02381608017)))) (q (q (q (w 0x31402f80250082 0x400589da801b 0x269c66689d68017 0xaf44b840118002) (w 0x172009c0010016 0x12c00d806d001a 0x2c02f82df130a 0x23443e2400d8002)) (q (w 0x29d4393881f0042 0x33bc0af83391cca 0x225c7e28873061e 0x1a444cb805b180e) (w 0x5d43e58f050a7a 0x2774021816d0f3a 0xb7c4eb82b7073a 0x31cc4ac89cf0922))) (q (q (w 0x27042cc800d0762 0x4c4da800b0006 0xda00ac0070002 0x29b4310889700b6) (w 0xc4e089b5002a 0x400680130016 0xaf40054013800e 0x6e03c800a802b)) (q (w 0x1b2c5b0832100d5 0xc4e08f15021a 0x31cc4b889b50016 0x6c4eb800d002a) (w 0x1c0008013134e 0x4c04b800a803f 0x225c02d8bd68043 0x7c4398021164e)))))) (q (q (q (q (q (w 0x544b8801b13ae 0xc4e089b5134e 0x400680130016 0x12c057400b800e) (w 0x360008873130a 0x2c009c68b0105 0x2d40494015800e 0x25c4006801513b6)) (q (w 0x194a00dc00113ae 0x7e000897105c2 0x7c4ed80b50021 0x44b8801b134e) (w 0x21ca008c001130a 0x2c00080af0026 0x743ae4013800e 0x1b417d80c7001e))) (q (q (w 0x19c00989db00ca 0x2c00080af10e6 0x4008804b134e 0x2a007c001130a) (w 0x2144ed40138aca 0x3400780110026 0x3e00089d70002 0x1b417d80c71765)) (q (w 0x269c00a89db00ca 0x3400782810096 0x269a008c00b0002 0x400580070106) (w 0x1a2c00080328027 0x44ed40158022 0x25c400ac0150037 0x2600080110012)))) (q (q (q (w 0x12c1c4808d112d 0x3c0048015136a 0x25c4003800b0002 0x2600089850002) (w 0x5600080071369 0x264c05083891125 0x265c01a904a803b 0x400589dd13b6)) (q (w 0x240dd800c803f 0x7c00e800b001e 0x44004800f002a 0x4005800d130a) (w 0x2c2006c01b0d16 0x1c005800303d2 0x193400483b1001a 0x362488009801e))) (q (q (w 0x1a2c4cb801305b9 0x3cba007c00113b6 0x1a2c00240118152 0x25c2002c00113b6) (w 0x394a008c0010022 0x640f88e271fda 0x39c3f881ad0bfa 0x2c0008281042a)) (q (w 0x345c1a58d250012 0x273c00889d70502 0x1d04390877512b2 0x1ff440387d71022) (w 0x26d42d68695101a 0x2fac003800b0002 0x21cc34a88110e42 0x1a2c4cb800f000a))))) (q (q (q (w 0x2c4da89db0b5a 0x22002c0070002 0x5c44b830f1612 0x2bd43c5902d1096) (w 0x24c4b88c73021e 0x22c05b89dd0086 0x166c256808310e6 0x44da80031382)) (q (w 0x3400380090016 0x2404289a68013 0x20c16e40098002 0x1c00584ad134e) (w 0x36f4026400d8002 0x3e00580b500be 0x225c0078129007d 0x2d46ef83ab0712))) (q (w 0x26d400489d7001a 0x4003800b000a 0x1c0018be2800f 0x1000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h75 h91 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1036,(R u37 Z1910 37),Z2768⟩,⟨⟨Z187,Z3948,Z187,Z187⟩,(R u32 Z1200 32),Z2060,(R u121 Z2943 121)⟩,⟨⟨Z503,Z4023,Z503,Z503⟩,(R u32 Z1504 32),Z2371,Z3339⟩,⟨⟨(R u75 Z751 75),Z4121,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1757,Z2613,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1065 85),(R u37 Z1959 37),Z2802⟩,⟨⟨(R Z352 u69 69),Z3967,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 (R u91 Z1277 91) 121),Z2161,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4041,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1544,Z2402,Z3439⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4137,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1799,Z2655,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3912,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),Z2011,Z2842⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3983,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R Z1336 u122 122),(R u101 Z2310 101),Z3193⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,(R u32 Z1608 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3515⟩,⟨⟨Z923,(R Z4153 u127 127),Z923,Z923⟩,(R Z1844 u44 44),Z2676,Z3749⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,(R u85 Z1158 85),Z2043,Z2888⟩,⟨⟨Z478,Z4004,Z478,Z478⟩,(R u91 Z1430 91),Z2348,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z691,Z4105,Z691,Z691⟩,Z1726,Z2541,Z3603⟩,⟨(R u91 Z971 91),(R u37 Z1873 37),Z2692,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,(R u37 Z1915 37),Z2777⟩,⟨⟨Z193,Z3952,Z193,Z193⟩,Z1215,(R u121 Z2100 121),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z507,Z4027,Z507,Z507⟩,(R u32 Z1513 32),Z2375,Z3385⟩,⟨⟨Z808,Z4125,Z808,Z808⟩,Z1762,Z2639,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u37 Z1969 37),Z2811⟩,⟨⟨Z400,Z3971,Z400,Z400⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2168 u122 122),(R Z3155 u127 127)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4045,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R Z1550 u96 96),Z2415,Z3460⟩,⟨⟨Z883,Z4141,Z883,Z883⟩,Z1811,Z2660,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),Z2020,(R Z2856 u127 127)⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,(R Z1340 u122 122),Z2329,Z3204⟩,⟨⟨Z645,Z4090,Z645,Z645⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2470,Z3522⟩,⟨⟨Z929,Z4157,Z929,Z929⟩,Z1850,Z2680,Z3758⟩⟩,⟨⟨⟨Z174,Z3934,Z174,Z174⟩,(R u85 Z1169 85),Z2047,Z2899⟩,⟨⟨Z488,Z4009,Z488,Z488⟩,Z1440,Z2355,Z3317⟩,⟨⟨Z700,Z4109,Z700,Z700⟩,Z1732,(R (R Z2563 u49 49) u58 58),Z3613⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),Z2699,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1050 21),(R u101 Z1935 101),Z2792⟩,⟨⟨Z287,Z3957,Z287,Z287⟩,Z1227,Z2117,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u75 Z543 75),Z4031,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1517,Z2385,Z3399⟩,⟨⟨Z816,Z4129,Z816,Z816⟩,Z1771,(R Z2645 u123 123),Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3900,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u101 Z1985 101),Z2815⟩,⟨⟨Z404,Z3975,Z404,Z404⟩,(R (R Z1314 u28 28) u58 58),Z2207,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R Z4049 u127 127),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,(R u32 Z1561 32),(R Z2432 u127 127),Z3500⟩,⟨⟨Z898,Z4145,Z898,Z898⟩,Z1818,Z2664,Z3712⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3920,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1131 21),Z2028,Z2865⟩,⟨⟨Z469,Z3996,Z469,Z469⟩,(R u91 (R u75 Z1375 75) 91),Z2335,(R Z3209 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4097,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2482 u108 108),Z3546⟩,⟨⟨Z934,(R Z4161 u127 127),Z934,Z934⟩,Z1860,Z2684,Z3762⟩⟩,⟨⟨⟨Z178,Z3938,Z178,Z178⟩,Z1182,Z2051,Z2908⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,(R u85 Z1475 85),Z2361,Z3322⟩,⟨⟨Z721,(R Z4113 u127 127),Z721,Z721⟩,Z1749,Z2580,Z3617⟩,⟨(R Z1011 u28 28),(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z2796⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u75 Z547 75),Z4037,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1532,Z2389,Z3433⟩,⟨⟨(R Z826 u96 96),Z4133,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1791,Z2650,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u101 Z1996 101),Z2829⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3979,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1325,Z2276,Z3186⟩,⟨⟨(R u75 Z597 75),Z4082,(R u75 Z597 75),(R u75 Z597 75)⟩,(R Z1579 u27 27),Z2437,Z3509⟩,⟨⟨Z906,Z4149,Z906,Z906⟩,Z1837,Z2668,Z3742⟩⟩,⟨⟨⟨Z150,Z3926,Z150,Z150⟩,(R u21 Z1142 21),Z2033,(R Z2883 u64 64)⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,(R u91 Z1423 91),Z2343,Z3301⟩,⟨⟨Z678,(R Z4101 u127 127),Z678,Z678⟩,(R u101 (R u65 Z1704 65) 101),(R Z2486 u108 108),Z3569⟩,⟨⟨(R Z962 u27 27),Z4165,(R Z962 u27 27),(R Z962 u27 27)⟩,Z1867,Z2688,Z3778⟩⟩,⟨⟨⟨Z182,Z3942,Z182,Z182⟩,(R u32 Z1193 32),Z2055,(R u121 Z2939 121)⟩,⟨⟨Z499,Z4017,Z499,Z499⟩,Z1496,Z2367,Z3328⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4117,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,Z1753,(R Z2591 u122 122),Z3632⟩,⟨Z1018,Z1905,Z2764,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1037,(R u37 Z1911 37),Z2770⟩,⟨⟨Z188,Z3949,Z188,Z188⟩,Z1201,Z2061,(R u121 Z2944 121)⟩,⟨⟨Z504,Z4024,Z504,Z504⟩,Z1507,Z2372,Z3341⟩,⟨⟨Z804,Z4122,Z804,Z804⟩,Z1758,Z2623,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z2803⟩,⟨⟨(R Z379 u16 16),Z3968,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1288,(R (R Z2164 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4042,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1545,Z2408,Z3449⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4138,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1800,Z2657,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3913,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),Z2016,Z2851⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3984,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R Z1337 u122 122),(R u101 Z2316 101),Z3198⟩,⟨⟨Z621,Z4087,Z621,Z621⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3517⟩,⟨⟨Z924,Z4154,Z924,Z924⟩,Z1845,Z2677,Z3750⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,(R u85 Z1159 85),Z2044,Z2889⟩,⟨⟨Z479,Z4006,Z479,Z479⟩,Z1434,Z2352,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R Z694 u16 16),Z4106,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1727,Z2557,Z3604⟩,⟨(R u91 Z980 91),(R u37 Z1874 37),Z2693,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u101 Z1932 101),Z2778⟩,⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1218,(R u121 Z2102 121),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u75 Z539 75),Z4028,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u32 Z1514 32),Z2379,Z3388⟩,⟨⟨Z810,Z4126,Z810,Z810⟩,Z1763,(R Z2641 u123 123),Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),Z2812⟩,⟨⟨Z401,Z3972,Z401,Z401⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2169 u108 108) u122 122),Z3158⟩,⟨⟨(R u75 Z560 75),Z4046,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1553,Z2421,Z3467⟩,⟨⟨Z894,Z4142,Z894,Z894⟩,Z1813,Z2661,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3917 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,Z2022,(R Z2858 u127 127)⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,(R u91 Z1369 91),Z2330,(R Z3205 u122 122)⟩,⟨⟨Z647,Z4093,Z647,Z647⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2471,Z3524⟩,⟨⟨Z930,Z4158,Z930,Z930⟩,Z1851,Z2681,Z3759⟩⟩,⟨⟨⟨Z175,Z3935,Z175,Z175⟩,(R u85 Z1170 85),Z2048,Z2900⟩,⟨⟨Z489,Z4010,Z489,Z489⟩,(R u21 Z1449 21),Z2356,Z3318⟩,⟨⟨Z709,Z4110,Z709,Z709⟩,Z1734,(R (R Z2565 u49 49) u58 58),Z3614⟩,⟨Z995,(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1052 21),(R u101 Z1936 101),Z2793⟩,⟨⟨Z288,Z3958,Z288,Z288⟩,(R Z1229 u96 96),Z2135,Z3052⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4032,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1518,Z2386,Z3412⟩,⟨⟨Z818,Z4130,Z818,Z818⟩,Z1773,(R Z2646 u123 123),Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),Z2823⟩,⟨⟨Z405,Z3976,Z405,Z405⟩,Z1316,(R u75 Z2211 75),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4079,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R u32 Z1562 32),(R Z2433 u127 127),Z3501⟩,⟨⟨Z899,Z4146,Z899,Z899⟩,Z1819,Z2665,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3921,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1132 21),Z2029,Z2875⟩,⟨⟨Z470,Z3997,Z470,Z470⟩,(R u91 (R u75 Z1384 75) 91),Z2340,(R Z3210 u122 122)⟩,⟨⟨(R Z666 u69 69),Z4098,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2483 u108 108),Z3564⟩,⟨⟨Z936,Z4162,Z936,Z936⟩,Z1863,Z2685,Z3763⟩⟩,⟨⟨⟨Z179,(R Z3939 u127 127),Z179,Z179⟩,(R u32 Z1187 32),Z2052,Z2909⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,(R u85 Z1481 85),Z2362,Z3323⟩,⟨⟨Z722,Z4114,Z722,Z722⟩,Z1750,Z2583,Z3618⟩,⟨(R Z1013 u28 28),(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,(R u85 Z1061 85),(R u101 Z1941 101),Z2797⟩,⟨⟨Z332,Z3962,Z332,Z332⟩,(R u121 Z1268 121),(R (R Z2142 u41 41) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4038,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1533,Z2390,Z3434⟩,⟨⟨Z830,Z4134,Z830,Z830⟩,Z1796,Z2651,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u101 Z1998 101),Z2832⟩,⟨⟨(R u65 Z437 65),(R Z3980 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1326,(R u37 Z2278 37),Z3187⟩,⟨⟨Z603,Z4083,Z603,Z603⟩,(R u91 Z1591 91),(R (R Z2456 u44 44) u64 64),Z3510⟩,⟨⟨Z908,Z4150,Z908,Z908⟩,(R Z1839 u44 44),Z2672,Z3745⟩⟩,⟨⟨⟨Z151,Z3927,Z151,Z151⟩,(R u21 Z1144 21),Z2034,(R Z2884 u64 64)⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,(R u91 Z1424 91),Z2344,Z3302⟩,⟨⟨Z688,(R Z4102 u127 127),Z688,Z688⟩,Z1712,(R Z2487 u108 108),Z3570⟩,⟨⟨(R u91 Z967 91),(R Z4166 u127 127),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z1868 u108 108),Z2689,Z3780⟩⟩,⟨⟨⟨Z183,Z3943,Z183,Z183⟩,(R u32 Z1196 32),Z2056,(R u121 Z2940 121)⟩,⟨⟨Z500,Z4020,Z500,Z500⟩,Z1500,Z2368,Z3331⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4118,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,Z1754,(R Z2592 u122 122),Z3633⟩,⟨Z1029,(R u37 Z1906 37),Z2765,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u37 Z1912 37),Z2771⟩,⟨⟨Z191,Z3950,Z191,Z191⟩,(R u32 Z1202 32),(R u121 Z2093 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z505,Z4025,Z505,Z505⟩,(R u32 Z1511 32),Z2373,Z3372⟩,⟨⟨Z805,(R Z4123 u127 127),Z805,Z805⟩,Z1760,Z2626,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u37 Z1961 37),Z2804⟩,⟨⟨Z384,Z3969,Z384,Z384⟩,Z1305,(R (R Z2166 u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u75 Z556 75),Z4043,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1546,Z2409,Z3456⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4139,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1801,Z2658,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),Z2017,(R Z2853 u127 127)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3990,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R Z1338 u122 122),(R u101 Z2322 101),Z3199⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2464,Z3519⟩,⟨⟨Z925,Z4155,Z925,Z925⟩,Z1847,Z2678,Z3752⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,(R u85 Z1166 85),Z2045,Z2893⟩,⟨⟨Z481,Z4007,Z481,Z481⟩,Z1435,Z2353,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R Z697 u16 16),Z4107,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1728,Z2560,Z3608⟩,⟨(R u91 Z982 91),(R u37 Z1875 37),Z2696,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u101 Z1933 101),Z2790⟩,⟨⟨(R Z272 u5 5),Z3954,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1221,(R u121 Z2106 121),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4029,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u32 Z1515 32),Z2382,Z3395⟩,⟨⟨Z812,Z4127,Z812,Z812⟩,Z1765,(R Z2642 u123 123),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u37 Z1972 37),Z2813⟩,⟨⟨Z402,Z3973,Z402,Z402⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2170,Z3178⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,(R u32 Z1556 32),Z2426,Z3491⟩,⟨⟨Z896,Z4143,Z896,Z896⟩,Z1814,Z2662,Z3708⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3918,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1129,Z2023,Z2859⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,(R u91 (R u75 Z1370 75) 91),Z2332,(R Z3206 u122 122)⟩,⟨⟨Z648,Z4095,Z648,Z648⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2475,Z3525⟩,⟨⟨Z932,Z4159,Z932,Z932⟩,Z1854,Z2682,Z3760⟩⟩,⟨⟨⟨Z176,Z3936,Z176,Z176⟩,(R u85 Z1171 85),Z2049,Z2906⟩,⟨⟨Z491,Z4011,Z491,Z491⟩,(R u21 Z1455 21),Z2358,Z3319⟩,⟨⟨Z719,Z4111,Z719,Z719⟩,Z1735,(R Z2567 u58 58),Z3615⟩,⟨Z1001,(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1057 21),(R u101 Z1937 101),Z2794⟩,⟨⟨Z291,Z3959,Z291,Z291⟩,(R Z1230 u96 96),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u75 Z545 75),(R Z4033 u127 127),(R u75 Z545 75),(R u75 Z545 75)⟩,Z1519,Z2387,Z3417⟩,⟨⟨Z821,Z4131,Z821,Z821⟩,Z1774,Z2647,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3906,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u101 Z1987 101),Z2824⟩,⟨⟨Z406,Z3977,Z406,Z406⟩,Z1319,(R u75 Z2214 75),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z4080,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,(R u32 Z1563 32),(R Z2434 u127 127),Z3505⟩,⟨⟨Z901,(R Z4147 u127 127),Z901,Z901⟩,Z1831,Z2666,Z3715⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,(R u21 Z1133 21),Z2030,(R Z2880 u64 64)⟩,⟨⟨Z471,Z3998,Z471,Z471⟩,(R (R u91 Z1389 91) u123 123),Z2341,Z3231⟩,⟨⟨(R Z670 u69 69),Z4099,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2484 u108 108),Z3566⟩,⟨⟨Z943,Z4163,Z943,Z943⟩,(R Z1865 u108 108),Z2686,Z3764⟩⟩,⟨⟨⟨Z180,Z3940,Z180,Z180⟩,(R u32 Z1190 32),Z2053,Z2910⟩,⟨⟨Z497,(R Z4015 u127 127),Z497,Z497⟩,(R u85 Z1482 85),Z2365,Z3325⟩,⟨⟨Z723,Z4115,Z723,Z723⟩,Z1751,(R Z2588 u122 122),Z3619⟩,⟨(R Z1014 u28 28),(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),Z1957,Z2798⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,(R u121 Z1271 121),(R (R Z2143 u44 44) u58 58),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4039,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1536,Z2391,Z3436⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4135,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1797,Z2653,Z3668⟩⟩,⟨⟨⟨Z87,Z3910,Z87,Z87⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z2838⟩,⟨⟨(R u65 Z440 65),Z3981,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1328,(R u37 Z2285 37),Z3188⟩,⟨⟨(R Z617 u108 108),Z4084,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u91 Z1596 91),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3512⟩,⟨⟨Z920,Z4151,Z920,Z920⟩,(R Z1842 u44 44),Z2674,Z3746⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,(R u85 Z1156 85),Z2035,(R Z2885 u64 64)⟩,⟨⟨Z475,Z4002,Z475,Z475⟩,(R u91 Z1428 91),Z2345,Z3304⟩,⟨⟨Z689,Z4103,Z689,Z689⟩,Z1723,(R u121 Z2516 121),Z3598⟩,⟨⟨Z969,(R Z4167 u127 127),Z969,Z969⟩,(R Z1869 u108 108),Z2690,Z3782⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,(R u32 Z1197 32),Z2057,(R u121 Z2941 121)⟩,⟨⟨Z501,Z4021,Z501,Z501⟩,(R u32 Z1501 32),Z2369,Z3333⟩,⟨⟨(R Z748 u16 16),Z4119,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1755,(R Z2593 u122 122),Z3635⟩,⟨Z1030,(R u37 Z1907 37),Z2766,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1039,(R u37 Z1913 37),Z2776⟩,⟨⟨Z192,Z3951,Z192,Z192⟩,Z1205,(R u121 Z2096 121),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z506,Z4026,Z506,Z506⟩,(R u32 Z1512 32),Z2374,Z3378⟩,⟨⟨Z807,Z4124,Z807,Z807⟩,Z1761,Z2630,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u37 Z1962 37),Z2806⟩,⟨⟨Z396,Z3970,Z396,Z396⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2167 u108 108) u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4044,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R Z1547 u96 96),Z2413,Z3458⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4140 u127 127),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1808,Z2659,Z3692⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3915,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1111 85),Z2019,(R Z2854 u127 127)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,(R Z1339 u122 122),Z2325,Z3200⟩,⟨⟨(R Z643 u5 5),Z4089,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2469,Z3521⟩,⟨⟨Z927,Z4156,Z927,Z927⟩,Z1848,Z2679,Z3756⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,(R u85 Z1168 85),Z2046,Z2897⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,Z1436,Z2354,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z698,Z4108,Z698,Z698⟩,Z1729,(R (R Z2562 u49 49) u58 58),Z3610⟩,⟨Z985,(R u37 Z1879 37),Z2698,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),Z2791⟩,⟨⟨Z284,Z3955,Z284,Z284⟩,Z1224,Z2112,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u75 Z542 75),Z4030,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u32 Z1516 32),Z2383,Z3397⟩,⟨⟨Z814,Z4128,Z814,Z814⟩,Z1770,(R Z2644 u123 123),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u37 Z1974 37),Z2814⟩,⟨⟨Z403,Z3974,Z403,Z403⟩,(R (R Z1313 u25 25) u58 58),(R (R (R Z2192 u11 11) u41 41) u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R (R Z586 u11 11) u16 16) u28 28),Z4048,(R (R (R Z586 u11 11) u16 16) u28 28),(R (R (R Z586 u11 11) u16 16) u28 28)⟩,(R u32 Z1557 32),(R Z2431 u127 127),Z3496⟩,⟨⟨Z897,Z4144,Z897,Z897⟩,Z1817,Z2663,Z3710⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3919,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1130 21),Z2025,Z2862⟩,⟨⟨Z465,Z3995,Z465,Z465⟩,(R u91 (R u75 Z1373 75) 91),Z2333,(R Z3207 u122 122)⟩,⟨⟨Z650,Z4096,Z650,Z650⟩,(R u37 (R u1 Z1666 1) 37),Z2477,Z3545⟩,⟨⟨Z933,(R Z4160 u127 127),Z933,Z933⟩,Z1856,Z2683,Z3761⟩⟩,⟨⟨⟨Z177,Z3937,Z177,Z177⟩,Z1180,Z2050,Z2907⟩,⟨⟨Z492,Z4012,Z492,Z492⟩,(R u21 Z1461 21),Z2359,Z3321⟩,⟨⟨Z720,Z4112,Z720,Z720⟩,Z1737,Z2579,Z3616⟩,⟨(R Z1010 u28 28),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2795⟩,⟨⟨(R Z323 u5 5),(R Z3960 u127 127),(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1232 u96 96),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3096⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4036,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,Z1525,Z2388,Z3432⟩,⟨⟨(R Z824 u96 96),(R Z4132 u127 127),(R Z824 u96 96),(R Z824 u96 96)⟩,Z1788,Z2648,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),(R u101 Z1995 101),Z2826⟩,⟨⟨(R u1 Z411 1),Z3978,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1322,(R (R Z2217 u108 108) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4081,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1573,Z2435,Z3506⟩,⟨⟨Z903,Z4148,Z903,Z903⟩,Z1834,Z2667,Z3716⟩⟩,⟨⟨⟨Z149,Z3923,Z149,Z149⟩,(R u21 Z1140 21),Z2031,(R Z2881 u64 64)⟩,⟨⟨Z472,Z3999,Z472,Z472⟩,(R u91 Z1422 91),Z2342,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),Z2485,Z3568⟩,⟨⟨Z946,(R Z4164 u127 127),Z946,Z946⟩,(R Z1866 u108 108),Z2687,Z3776⟩⟩,⟨⟨⟨Z181,Z3941,Z181,Z181⟩,(R u32 Z1191 32),Z2054,Z2911⟩,⟨⟨Z498,(R Z4016 u127 127),Z498,Z498⟩,(R u85 Z1488 85),Z2366,Z3327⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,Z1752,(R Z2589 u122 122),Z3620⟩,⟨(R Z1015 u28 28),(R u101 (R Z1904 u69 69) 101),Z2753,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1064 85),Z1958,Z2799⟩,⟨⟨Z335,Z3964,Z335,Z335⟩,(R u121 (R u91 Z1274 91) 121),Z2152,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u75 Z551 75),Z4040,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1543,Z2392,Z3437⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4136,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1798,Z2654,Z3670⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u85 Z1107 85),Z2009,Z2839⟩,⟨⟨(R u65 Z441 65),Z3982,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1331,(R u101 Z2304 101),Z3192⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,(R (R Z1603 u96 96) u127 127),(R (R Z2459 u16 16) u64 64),Z3514⟩,⟨⟨Z922,Z4152,Z922,Z922⟩,(R Z1843 u44 44),Z2675,Z3747⟩⟩,⟨⟨⟨Z156,Z3929,Z156,Z156⟩,(R u85 Z1157 85),Z2042,Z2887⟩,⟨⟨Z476,Z4003,Z476,Z476⟩,(R u91 Z1429 91),Z2346,Z3307⟩,⟨⟨Z690,Z4104,Z690,Z690⟩,Z1724,Z2537,Z3602⟩,⟨(R u91 Z970 91),(R Z1870 u108 108),Z2691,Z3783⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,(R u32 Z1199 32),Z2058,(R u121 Z2942 121)⟩,⟨⟨Z502,Z4022,Z502,Z502⟩,(R u32 Z1503 32),Z2370,Z3337⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4120,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,Z1756,Z2594,Z3639⟩,⟨Z1031,(R u37 Z1908 37),Z2767,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
