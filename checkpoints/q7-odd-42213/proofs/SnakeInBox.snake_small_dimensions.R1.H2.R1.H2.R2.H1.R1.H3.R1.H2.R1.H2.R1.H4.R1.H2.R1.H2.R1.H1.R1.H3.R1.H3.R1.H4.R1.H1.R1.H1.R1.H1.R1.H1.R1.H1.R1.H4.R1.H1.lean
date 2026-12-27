import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2502709 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 120960776175764) (lf 139648446742556)) (node (lf 110512261177481) (lf 101167352037526) (lf 123710025162959) (lf 110512261177481)) (node (lf 819738705199775878) (lf 106115288670369) (lf 140203907735783) (lf 819738705199775878)) (node (lf 864779649611399312) (lf 7315497029) (lf 3162411) (lf 864779649611399312))) (node (node (lf 10000375941) (lf 35737416622121) (lf 123709622509721) (lf 1572928)) (node (lf 7674638256168252833928) (lf 4094124061) (lf 9445746397716005191840) (lf 7674638256168252833928)) (node (lf 10404369013426366930962) (lf 13758931077) (lf 9445818464107210014896) (lf 10404369013426366930962)) (node (lf 56627600613383) (lf 7449747535) (lf 3342661) (lf 56627600613383))) (node (node (lf 11208302727) (lf 132504104607919) (lf 53332555816989) (lf 139654083887216)) (node (lf 86321931657363) (lf 69823350956087) (lf 56631426072614) (lf 86321931657363)) (node (lf 279240770828025870) (lf 127007083520135) (lf 69827176546366) (lf 279240770828025870)) (node (lf 26391030841352) (lf 1712209) (lf 3178861) (lf 26391030841352))) (node (node (lf 40134926016521) (lf 4094058517) (lf 6510338139) (lf 40134926016521)) (node (lf 47830433718279) (lf 140200551833775) (lf 1941613) (lf 47830433718279)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 3162371) (lf 53328528777233)) (node (lf 12483674284) (lf 123709085573265) (lf 131951059927056) (lf 12483674284)))) (node (node (node (lf 1204359) (lf 4228243495) (lf 47834259308566) (lf 105565330604086)) (node (lf 95117487743109) (lf 101717107875993) (lf 140202699579599) (lf 95117487743109)) (node (lf 13745439023113) (lf 9445602264933595545776) (lf 1080995317645164718) (lf 13745439023113)) (node (lf 2751766533) (lf 14027432133) (lf 3309867) (lf 2751766533))) (node (node (lf 7231862348606289805445) (lf 62125695672361) (lf 14564270233) (lf 1638472)) (node (lf 10134659219) (lf 4094009373) (lf 843875) (lf 10134659219)) (node (lf 119857237680274) (lf 56630151028807) (lf 1007715) (lf 119857237680274)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 3162443) (lf 10847144912193109417990))) (node (node (lf 13356032135) (lf 106114751766673) (lf 1567305453124812828) (lf 13356032135)) (node (lf 10537345173) (lf 4228341815) (lf 130857454854342) (lf 10537345173)) (node (lf 4362346525) (lf 1035941177416278150) (lf 140754603065534) (lf 4362346525)) (node (lf 6789194545579406164104) (lf 53331750412305) (lf 3244399) (lf 6789194545579406164104))) (node (node (lf 92918464454791) (lf 4026941460) (lf 69825498701903) (lf 92918464454791)) (node (lf 47832446984211) (lf 35738289143856) (lf 1639371844329504812) (lf 47832446984211)) (node (lf 53330676293657) (lf 647245) (lf 3252619) (lf 53330676293657)) (node (lf 3288702989) (lf 132506252353741) (lf 100065759117336) (lf 3288702989)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 999917878962077846) (lf 126456051843126)) (node (lf 95667176464518) (lf 4228358203) (lf 53332689952801) (lf 95667176464518)) (node (lf 17593863946248) (lf 9445602263833815416992) (lf 62129789829200) (lf 17593863946248)) (node (lf 303109) (lf 14832738501) (lf 3309873) (lf 303109))) (node (node (lf 2617319431) (lf 62126769446953) (lf 6241869907) (lf 1753174)) (node (lf 15944596496403) (lf 105565801365676) (lf 6577225764) (lf 15944596496403)) (node (lf 51131384569877) (lf 56630687948871) (lf 811059) (lf 51131384569877)) (node (lf 127004935774343) (lf 14966989007) (lf 3293515) (lf 127004935774343))) (node (node (lf 40133315338247) (lf 132504104607889) (lf 15101305037) (lf 40133315338247)) (node (lf 1237015) (lf 8523341879) (lf 1071984270166769830) (lf 1237015)) (node (lf 6509830169) (lf 44535120453641) (lf 141304358904033) (lf 6509830169)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 84122371432581) (lf 34088551858214) (lf 6376087639) (lf 84122371432581)) (node (lf 47832446984199) (lf 106115691421873) (lf 1957999) (lf 47832446984199)) (node (lf 123705863938201) (lf 1794253) (lf 3350935) (lf 123705863938201)) (node (lf 7315365933) (lf 123709085524113) (lf 131951596797976) (lf 7315365933)))) (node (node (node (lf 4630814725) (lf 16040452263) (lf 15101272279) (lf 109964048269376)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 53332488618016) (lf 7674566190327676371080)) (node (lf 7969822190145161576596) (lf 1459208065542299652) (lf 132507192107241) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 15906480269) (lf 3350935) (lf 30239724216359))) (node (node (lf 4764917767) (lf 91882494649641645491191824) (lf 14967087323) (lf 139653010145376)) (node (lf 1946361877) (lf 4362592315) (lf 56631493189671) (lf 1946361877)) (node (lf 4228128791) (lf 118211393167559) (lf 8523833403) (lf 4228128791)) (node (lf 1384489) (lf 16040714439) (lf 3244381) (lf 1384489))) (node (node (lf 40133852209157) (lf 483379) (lf 1008927827197264028) (lf 40133852209157)) (node (lf 1677910023) (lf 106115691372719) (lf 128108608430249) (lf 1677910023)) (node (lf 18143888220177) (lf 43985364615176) (lf 141304291786976) (lf 18143888220177)) (node (lf 163831125229612) (lf 101553901350691461298487312) (lf 100065222246416) (lf 163831125229612))) (node (node (lf 110511187370117) (lf 105015777091735) (lf 8523604055) (lf 110511187370117)) (node (lf 118207768879239) (lf 106115691323553) (lf 69826572574767) (lf 118207768879239)) (node (lf 106113677861009) (lf 5436448837) (lf 3211559) (lf 106113677861009)) (node (lf 12684992677) (lf 6107619411) (lf 123155772080156) (lf 12684992677))))) (node (node (node (node (lf 141838207991812) (lf 3288719399) (lf 1761367) (lf 100066832859176)) (node (lf 110512261243017) (lf 104465886920854) (lf 140202833862871) (lf 110512261243017)) (node (lf 963853893275631750) (lf 141300197695649) (lf 140203907735759) (lf 963853893275631750)) (node (lf 1008911880453062800) (lf 7315628109) (lf 3195179) (lf 1008911880453062800))) (node (node (lf 13221601413) (lf 62125695688745) (lf 119311441666201) (lf 139650862661696)) (node (lf 1204243) (lf 4362575917) (lf 9445746397716005126304) (lf 1204243)) (node (lf 102814874558611) (lf 112163609419908) (lf 9445818464107209818288) (lf 102814874558611)) (node (lf 56628540137479) (lf 6375989319) (lf 3211591) (lf 56628540137479))) (node (node (lf 13355786375) (lf 106114751766697) (lf 53332555702301) (lf 2080894)) (node (lf 10268876947) (lf 4362592303) (lf 60480052314150) (lf 10268876947)) (node (lf 423355958903881742) (lf 127008023109831) (lf 69827176415294) (lf 423355958903881742)) (node (lf 26391030824968) (lf 53331750412361) (lf 3244397) (lf 26391030824968))) (node (node (lf 40134926082057) (lf 3422855189) (lf 53332690001999) (lf 40134926082057)) (node (lf 47832447000599) (lf 1144019321196298414) (lf 7584194637) (lf 47832447000599)) (node (lf 53330676293661) (lf 8560262138234951729288) (lf 3187075) (lf 53330676293661)) (node (lf 1417261) (lf 123709085556937) (lf 1179664) (lf 1417261)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 51682885550102) (lf 109963377180726)) (node (lf 112709673787525) (lf 106115288604825) (lf 1144037465621479630) (lf 112709673787525)) (node (lf 18143619751945) (lf 9445602264933595545760) (lf 1144045712428351662) (lf 18143619751945)) (node (lf 335909) (lf 14832771277) (lf 3326251) (lf 335909))) (node (node (lf 1105927) (lf 35737416605713) (lf 123709622395033) (lf 139651399532616)) (node (lf 10403111059) (lf 11658630518499585654812) (lf 7315677221) (lf 10403111059)) (node (lf 119859250954395) (lf 56630687899719) (lf 1007699) (lf 119859250954395)) (node (lf 100617059377319) (lf 7449731087) (lf 3195211) (lf 100617059377319))) (node (node (lf 1122313) (lf 132504104607917) (lf 15101305051) (lf 1122313)) (node (lf 10268876933) (lf 8523341883) (lf 130857454854310) (lf 10268876933)) (node (lf 6509830173) (lf 1035945575462789254) (lf 140754602934462) (lf 6509830173)) (node (lf 8560118009301034123428) (lf 53331750395977) (lf 3285391) (lf 8560118009301034123428))) (node (node (lf 92919001325703) (lf 3355738132) (lf 6510338127) (lf 92919001325703)) (node (lf 3691175943) (lf 35738289143840) (lf 132507057627309) (lf 3691175943)) (node (lf 53330676293649) (lf 745549) (lf 3260675) (lf 53330676293649)) (node (lf 7315267629) (lf 123709085556881) (lf 105563317338136) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 11879702671) (lf 122060287959190) (lf 131953610063926)) (node (lf 113261375774854) (lf 4094124083) (lf 53332622934096) (lf 113261375774854)) (node (lf 17593863929864) (lf 1613893) (lf 62129789829168) (lf 17593863929864)) (node (lf 95119098552453) (lf 13758931085) (lf 3244349) (lf 95119098552453))) (node (node (lf 4764803079) (lf 62125695639569) (lf 8255152219) (lf 139652339056726)) (node (lf 1677893651) (lf 103916332482716) (lf 7248314404) (lf 1677893651)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 679987) (lf 8117288054694580748428)) (node (lf 127005875364007) (lf 16040730831) (lf 3342667) (lf 127005875364007))) (node (node (lf 22541666164743) (lf 8855234388183685070992) (lf 15101304989) (lf 22541666164743)) (node (lf 1677910035) (lf 8523341871) (lf 130857387475110) (lf 1677910035)) (node (lf 4362346513) (lf 43985364631620) (lf 141304358904001) (lf 4362346513)) (node (lf 8560118009301034107016) (lf 53331750363153) (lf 3219847) (lf 8560118009301034107016))) (node (node (lf 92918464454789) (lf 34088551858198) (lf 8523604059) (lf 92918464454789)) (node (lf 100615582834835) (lf 141300197744829) (lf 69826572574823) (lf 100615582834835)) (node (lf 106113677893777) (lf 1794255) (lf 3178761) (lf 106113677893777)) (node (lf 11879686309) (lf 132506252353681) (lf 1245208) (lf 11879686309)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 14564384969) (lf 117660629778496)) (node (lf 7674638247921714299016) (lf 104466222637210) (lf 123710025212065) (lf 7674638247921714299016)) (node (lf 7969822186296669536392) (lf 13758963909) (lf 141303419314385) (lf 7969822186296669536392)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 3178821) (lf 56628003282983))) (node (node (lf 4765048839) (lf 106114751783081) (lf 14967070875) (lf 1884262)) (node (lf 1677893637) (lf 69823350956091) (lf 61029808136231) (lf 1677893637)) (node (lf 6375612439) (lf 127007486189767) (lf 2089087) (lf 6375612439)) (node (lf 26940786663461) (lf 13893165199) (lf 3277149) (lf 26940786663461))) (node (node (lf 40134925950981) (lf 417811) (lf 1826911) (lf 40134925950981)) (node (lf 3691192343) (lf 140200686117047) (lf 132506789159081) (lf 3691192343)) (node (lf 35736342732825) (lf 128106595147973) (lf 141304291786944) (lf 35736342732825)) (node (lf 1433773) (lf 123709085573321) (lf 105562780467216) (lf 1433773))) (node (node (lf 110512261111941) (lf 855785096552431766) (lf 8523604047) (lf 110512261111941)) (node (lf 118209782161559) (lf 106115557171361) (lf 69826438291535) (lf 118209782161559)) (node (lf 123705863905425) (lf 6241787981) (lf 3227943) (lf 123705863905425)) (node (lf 15906218149) (lf 5839151123) (lf 126454307012636) (lf 15906218149))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 51682885648454) (lf 105564391079976)) (node (lf 7379454313395251101828) (lf 106115288719529) (lf 140202833862863) (lf 7379454313395251101828)) (node (lf 1253401) (lf 141300197630113) (lf 140203907735727) (lf 1253401)) (node (lf 1351717) (lf 6241755149) (lf 3244331) (lf 1351717))) (node (node (lf 11074183301) (lf 62126769446959) (lf 15101272265) (lf 117661166649416)) (node (lf 1543675923) (lf 4362575901) (lf 9445746397715736690848) (lf 1543675923)) (node (lf 120407060603027) (lf 1630279) (lf 9445818464106941382832) (lf 120407060603027)) (node (lf 10846928735012546469894) (lf 7449731143) (lf 3227975) (lf 10846928735012546469894))) (node (node (lf 11208417415) (lf 97318390276241) (lf 1567305453124927516) (lf 11208417415)) (node (lf 10537312403) (lf 69823350956079) (lf 131407277777095) (lf 10537312403)) (node (lf 1318945) (lf 127008023044231) (lf 69826371108926) (lf 1318945)) (node (lf 101716168319113) (lf 62127843434569) (lf 3342701) (lf 101716168319113))) (node (node (lf 79791760605864921497911300) (lf 4093943829) (lf 69825498701911) (lf 79791760605864921497911300)) (node (lf 3691175955) (lf 1581121) (lf 7584194605) (lf 3691175955)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 3195139) (lf 35736342700049)) (node (lf 3288703013) (lf 132505178579145) (lf 85772107743256) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 122609976533143) (lf 117659958689846)) (node (lf 95118293082253) (lf 105565532897448) (lf 1144036915530088654) (lf 95118293082253)) (node (lf 17593863946260) (lf 9445602264933595480224) (lf 1974385) (lf 17593863946260)) (node (lf 2751766533) (lf 15906513101) (lf 3178801) (lf 2751766533))) (node (node (lf 1006706695) (lf 62126769446957) (lf 1794139) (lf 123159664394326)) (node (lf 84672462880915) (lf 106115557187741) (lf 7248560196) (lf 84672462880915)) (node (lf 119859250946194) (lf 47833655336967) (lf 1007667) (lf 119859250946194)) (node (lf 100616656707719) (lf 4058707078566841466894) (lf 3244363) (lf 100616656707719))) (node (node (lf 13745036271623) (lf 106114751733905) (lf 123709890977949) (lf 13745036271623)) (node (lf 10537312389) (lf 4228309039) (lf 1071984270166769830) (lf 10537312389)) (node (lf 2214797329) (lf 1035945575865442438) (lf 1153061708313116862) (lf 2214797329)) (node (lf 8560081976655523119240) (lf 62127843418185) (lf 3342703) (lf 8560081976655523119240))) (node (node (lf 110511187370119) (lf 4026826772) (lf 8523620447) (lf 110511187370119)) (node (lf 5838659591) (lf 35738289045536) (lf 16108069036) (lf 5838659591)) (node (lf 88521223381137) (lf 181425459019852) (lf 3293443) (lf 88521223381137)) (node (lf 4094009381) (lf 132505178579089) (lf 109961363914776) (lf 4094009381)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 118761685827734) (lf 1490998)) (node (lf 2951623176328392572936) (lf 8254906427) (lf 53332622934048) (lf 2951623176328392572936)) (node (lf 101715631349911) (lf 5167980613) (lf 62129789599792) (lf 101715631349911)) (node (lf 11544076420) (lf 15906611405) (lf 3277117) (lf 11544076420))) (node (node (lf 1543626759) (lf 62126769446929) (lf 6241869851) (lf 126458870415456)) (node (lf 1946329107) (lf 1564735) (lf 1892455) (lf 1946329107)) (node (lf 8117414157133615939732) (lf 12027664488512367419398) (lf 67076786634802) (lf 8117414157133615939732)) (node (lf 127005875298439) (lf 14027448463) (lf 3178833) (lf 127005875298439))) (node (node (lf 40133852209159) (lf 8855301943827497320592) (lf 123709890863261) (lf 40133852209159)) (node (lf 30238247673875) (lf 106115691405495) (lf 132506789404873) (lf 30238247673875)) (node (lf 6509830161) (lf 40136872591368) (lf 141304358772929) (lf 6509830161)) (node (lf 385069) (lf 62127843385361) (lf 83572547584016) (lf 385069))) (node (node (lf 110510650499205) (lf 30239925518358) (lf 69825364418639) (lf 110510650499205)) (node (lf 118207768879251) (lf 106115691389105) (lf 62129856897103) (lf 118207768879251)) (node (lf 123705863938193) (lf 14631420108) (lf 3178773) (lf 123705863938193)) (node (lf 12685025453) (lf 8855446076609906966728) (lf 100066027552796) (lf 12685025453)))) (node (node (node (lf 11074084997) (lf 16040452239) (lf 14564384921) (lf 123158187999296)) (node (lf 7674638256168252850316) (lf 1548349) (lf 9445746397716005191888) (lf 7674638256168252850316)) (node (lf 7969822190145161576584) (lf 112713432342661) (lf 141303419314353) (lf 7969822190145161576584)) (node (lf 30239321546759) (lf 5436465223) (lf 3227973) (lf 30239321546759))) (node (node (lf 9597689991) (lf 132503030849705) (lf 122060556427418) (lf 139653412798566)) (node (lf 1946329093) (lf 35738356211759) (lf 60480052543558) (lf 1946329093)) (node (lf 6375858209) (lf 127008023060679) (lf 69826438225983) (lf 6375858209)) (node (lf 26391030841380) (lf 16040714383) (lf 3342685) (lf 26391030841380))) (node (node (lf 22541666230281) (lf 3691405331) (lf 53332690034775) (lf 22541666230281)) (node (lf 5838675991) (lf 140200686117039) (lf 131957033582760) (lf 5838675991)) (node (lf 53328528777241) (lf 128106595147913) (lf 141304291655872) (lf 53328528777241)) (node (lf 1532077) (lf 114912858284177) (lf 109960827043856) (lf 1532077))) (node (node (lf 92919001391241) (lf 104465954168998) (lf 123710025195735) (lf 92919001391241)) (node (lf 118209782145171) (lf 141300197728441) (lf 13503521126143398363182) (lf 118209782145171)) (node (lf 123708011454617) (lf 7315529805) (lf 3309863) (lf 123708011454617)) (node (lf 12684992653) (lf 1522266157846519826) (lf 131951865233436) (lf 12684992653))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 51682885648406) (lf 1376296)) (node (lf 86321394720901) (lf 106115288719513) (lf 140202699612375) (lf 86321394720901)) (node (lf 18143619768341) (lf 7121298999747529801888) (lf 140203773452495) (lf 18143619768341)) (node (lf 3020234789) (lf 3984911095072614285324) (lf 3260715) (lf 3020234789))) (node (node (lf 13221798021) (lf 35737416605737) (lf 15101272217) (lf 131954818023496)) (node (lf 5570207763) (lf 35738221912093) (lf 9445746396616225063072) (lf 5570207763)) (node (lf 102265051635858) (lf 47834058006599) (lf 9445818463007429755056) (lf 102265051635858)) (node (lf 10847144907794660253702) (lf 5302181903) (lf 3342663) (lf 10847144907794660253702))) (node (node (lf 13355901063) (lf 132503030833321) (lf 1567303803656044572) (lf 13355901063)) (node (lf 86321931657349) (lf 8523358271) (lf 131407143297191) (lf 86321931657349)) (node (lf 2214830105) (lf 963883583378350214) (lf 140754603065566) (lf 2214830105)) (node (lf 128105521225897) (lf 62128917192783) (lf 3211631) (lf 128105521225897))) (node (node (lf 84122371432583) (lf 4026941476) (lf 6510338135) (lf 84122371432583)) (node (lf 5838659603) (lf 35738356260913) (lf 62129722466349) (lf 5838659603)) (node (lf 53328528744465) (lf 8560262142083443753096) (lf 3227907) (lf 53328528744465)) (node (lf 4094042157) (lf 114912724066449) (lf 92369177608216) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 122060287959238) (lf 123157516910646)) (node (lf 112710479126669) (lf 101717040758936) (lf 1843297) (lf 112710479126669)) (node (lf 13745371906056) (lf 9445602264933327044768) (lf 62129722499121) (lf 13745371906056)) (node (lf 368677) (lf 14027432077) (lf 3211569) (lf 368677))) (node (node (lf 1543577607) (lf 35737416572945) (lf 6376104027) (lf 131955757547606)) (node (lf 1220629) (lf 106115557073053) (lf 7248560164) (lf 1220629)) (node (lf 1286173) (lf 56629748359175) (lf 811091) (lf 1286173)) (node (lf 127005875314855) (lf 14027448519) (lf 3260747) (lf 127005875314855))) (node (node (lf 22541129293831) (lf 132504104607913) (lf 14832853149) (lf 22541129293831)) (node (lf 702645114753925252) (lf 69823216672815) (lf 127558852591782) (lf 702645114753925252)) (node (lf 4362346521) (lf 1646665) (lf 140203706269886) (lf 4362346521)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 3252619) (lf 8560118005452542083208))) (node (node (lf 110512261111943) (lf 1499191) (lf 69825364451415) (lf 110512261111943)) (node (lf 5838921751) (lf 35738154827808) (lf 15906472108) (lf 5838921751)) (node (lf 106113677893785) (lf 1695949) (lf 3326211) (lf 106113677893785)) (node (lf 7315234853) (lf 132506252353737) (lf 123155503644696) (lf 7315234853)))) (node (node (node (lf 4630683653) (lf 12819226791) (lf 122060220711062) (lf 139650191573046)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 53332622835744) (lf 6493974569610265067656)) (node (lf 7969714099905612644488) (lf 4899512325) (lf 62129655382064) (lf 7969714099905612644488)) (node (lf 1368103) (lf 14832738445) (lf 3309885) (lf 1368103))) (node (node (lf 2617434119) (lf 91880723694654925561987088) (lf 6376087635) (lf 1835104)) (node (lf 15944596496389) (lf 35738356244535) (lf 61029808365639) (lf 15944596496389)) (node (lf 8117414157133615890572) (lf 12027736546106405347334) (lf 8523833435) (lf 8117414157133615890572)) (node (lf 1035923583082487942) (lf 14966972615) (lf 3277139) (lf 1035923583082487942))) (node (node (lf 22541666164741) (lf 450611) (lf 14832738461) (lf 22541666164741)) (node (lf 47830433718291) (lf 140200686117051) (lf 132506789404841) (lf 47830433718291)) (node (lf 6510092321) (lf 43985364631560) (lf 141303419248833) (lf 6510092321)) (node (lf 483375) (lf 62128917192721) (lf 85771570872336) (lf 483375))) (node (node (lf 92919001325701) (lf 34088551759894) (lf 6376054863) (lf 92919001325701)) (node (lf 100615582834823) (lf 106115691389089) (lf 69826572574799) (lf 100615582834823)) (node (lf 123708011454621) (lf 1679437) (lf 3293467) (lf 123708011454621)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 105563585773596) (lf 15906250925)))) (node (node (node (lf 13221568645) (lf 1450033) (lf 123709622509769) (lf 131954281152576)) (node (lf 7674638256168252850312) (lf 4362575931) (lf 8302034753247350751392) (lf 7674638256168252850312)) (node (lf 7969822190145161560200) (lf 13490495621) (lf 9445818464107210014928) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 6376005711) (lf 3293509) (lf 56628540153895))) (node (node (lf 10134560903) (lf 106114751783057) (lf 1810525) (lf 1966192)) (node (lf 10182728842672787832836) (lf 4362592311) (lf 60480052543526) (lf 10182728842672787832836)) (node (lf 6375858199) (lf 118210990497927) (lf 69827176546398) (lf 6375858199)) (node (lf 22542538801160) (lf 8781650092566125265038) (lf 3318163) (lf 22542538801160))) (node (node (lf 40133852274697) (lf 3959840787) (lf 69825498701915) (lf 40133852274697)) (node (lf 30238247673863) (lf 140200551866551) (lf 131957033337000) (lf 30238247673863)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 141303352131776) (lf 35736342732817)) (node (lf 1532079) (lf 132506252353743) (lf 123154966773776) (lf 1532079))) (node (node (lf 110511187435657) (lf 104465954168982) (lf 140202833862875) (lf 110511187435657)) (node (lf 118209782145159) (lf 106115557105825) (lf 13503584177088541343790) (lf 118209782145159)) (node (lf 123708011454609) (lf 6241755205) (lf 3326247) (lf 123708011454609)) (node (lf 15906349229) (lf 14832672917) (lf 1277980) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19160a482bf05d5 0x782323c32b0809 0x150a16bc2d705ba 0x155425346498a56) (w 0x1936233840a8c97 0x102a327c489081d 0xa6409646518656 0x442329c133026e)) (q (w 0x14b4139465580be 0x14cc20346578a86 0x196e12b82728cb3 0xce4208465d81de) (w 0x374326465f8902 0x198625484bc8c9b 0x1282331c5d30b55 0x14042a446658aaa))) (q (q (w 0x181414486088ccf 0xa1c14586028c0b 0xa142f546038c0a 0x179e30185e90bce) (w 0x14fa301c33d0829 0x19a620286058a56 0x1002335c24303c1 0xfbc253466d8636)) (q (w 0x19c612b826a8cdf 0xdb42c485bf0b61 0xeac334467383b2 0xcfc00543a7874e) (w 0x19a615a827e8757 0x162e0ec85710b15 0xbb233ac5310961 0xe241b24677856a)))) (q (q (q (w 0x314200467986c6 0x9ea33dc31b08ae 0xb7c0f0467d8356 0x1a060b881168cff) (w 0x762341c5370a85 0x13cc2a245898b12 0xa5c10b82e28d0b 0xb8e1dc850a852f)) (q (w 0xdd2343c1af0501 0x129c1db84390722 0x49421e4391894a 0x1a2e296826a8d13) (w 0x742346c649080d 0x19b2347c4db049e 0x1fc08b469188ae 0x1a56063811e8d27))) (q (q (w 0x13f41b686630b8d 0x1a5e16382ec8cc7 0xc2c285cf0acd 0x1a6e12b82668d33) (w 0x9c234ec4650809 0x62c258469f84ae 0x15be2b8856e8d43 0x1a7a2b8c18b0379)) (q (w 0x61413546a38582 0x1a9e16a830a8d4b 0x147a354c3d10931 0x147c277852503ee) (w 0x1aae071840a8a3f 0x125a356c0d10221 0x159c00146af87ae 0x83c18445678ad2))))) (q (q (q (q (w 0xe342774569842e 0x442358c5210a4a 0x18c1aa46b380ba 0x1ade2c585cc8d6b) (w 0x1ae603183d106ad 0xd4a34cc69903b1 0x16140ec46bb87a2 0x1af615a854e8b0b)) (q (w 0x15c22d6c5ad06d9 0xf5c2ee46bf8462 0x14b42a145dd87a2 0x158c2b080028d83) (w 0x158e16d85488ac3 0x442361c0d10815 0xaec35b46c581be 0x14fc2a1820d09fa))) (q (q (w 0x1b1e02c81128d6f 0x442364c25704e9 0x2ec08946cb80c6 0x1b3e0c581be8d9b) (w 0x1b3a368c08d0139 0x1c404c46d380c6 0x1b5e15f869e8dab 0x1b5236cc14b0929)) (q (w 0xa6415846d5810e 0x1b6e11782ee8533 0x127a36ec3130801 0xb1c2a146df875e) (w 0x14c425746e188f2 0x1482372c26b0dc7 0x7021c6c525071a 0x11e420546e780c6)))) (q (q (q (w 0x14bc25e46e98656 0xd5a376c4090dd7 0x13cc29f46ef87aa 0x1c00281028de3) (w 0x8540fa82528207 0x103a10ac30f0616 0x11f420742538902 0x1bd607e84148de7)) (q (w 0x1bde16d84830a95 0x1be615682af03c1 0xa0237dc4a9097d 0x130237ec0470092) (w 0xb6437c46ff8a5e 0x1a9a380c30f0622 0x92c12081e10df2 0x14a425e46a78e02))) (q (q (w 0x1c161f184a68e07 0x1292383c3df0949 0x1282384c3df0902 0x1a52226c47d089a) (w 0x11e4321470b80f2 0x6c08c470d8c62 0x10fc200470f823a 0x1c4e00f84008e23)) (q (w 0xb5416c824b03c1 0x133a38ac30b0622 0xb540f04717864a 0x1c6e16d827c8e33) (w 0x1bda38ec4190825 0xf541ac46f78aaa 0x15be2b780028e3f 0xa02390c06106b1)))))) (q (q (q (q (q (w 0xb8433f4723836a 0x19fe10c827c85c3 0x9ea392c4830825 0x144a393c197056a) (w 0xad413e472989e6 0x1cb625484c08e57 0x1cbe2f182330c7d 0x1cc61f784d506c9)) (q (w 0xace0ed81df0565 0x197a399c0ef0c29 0x5b436a465f883e 0x1ba606e86e88dab) (w 0xa1d3c475074d 0x1594001456d8ada 0xe2b580028acb 0x7622b5c58103b1))) (q (q (w 0x161c0ec45818b06 0x160e2d4836c83b3 0xdb22c3c5ab06d9 0x16c41b645a98b5e) (w 0xdb62d9836c8b57 0x15aa1fec5b707f9 0x17442c1456b8ba2 0x15962e985648b07)) (q (w 0x161a2c0c5d30b01 0x173c2bd45878ba6 0x16762e7859c8af7 0xa2d2c5cf0b49) (w 0x172c0ec40038b96 0x16a62e585a883b3 0x167a2bbc5bf0aed 0x16fc2b6459f8b7e)))) (q (q (q (w 0x16ae2df85aa8adb 0x1b922bfc5990afd 0x3cc00545998316 0x19722d8c0f70b5f) (w 0x62c25945b3857e 0x62c33a82668967 0x16fe15285fe8b6f 0x172e12d82590d31)) (q (w 0x173e15f80ef04e5 0x1972108c21104a9 0x95c134425585a2 0x174e170827e8ba3) (w 0xbba372c2c705d5 0xa943724735854a 0x7ac1c086728e6f 0x159a39cc4af0962))) (q (q (w 0x101c20583fb065a 0x1cf611a82ec8e77 0x99a39fc0f70015 0xb7418747418316) (w 0x8fc12487188e87 0xd6238cc3110616 0x68434c474587a2 0x8fc0f047478336)) (q (w 0x3542b347498492 0x1d3622f86828e97 0x1d3e1e383cf06d9 0x195a3a8c4e30a21) (w 0x9ca32bc2d101b6 0x125212ec0d504ba 0x14cc139475388be 0x1d4e22087528eab))))) (q (q (q (q (w 0x1d5e168846d0a89 0x15b23acc3390c9d 0x13cc25e40b18162 0x67413a475b8952) (w 0x1d7e16585428ebb 0x1d2a3b0c0d90221 0x36c13940df81be 0xc1c16d85588e97)) (q (w 0x8c19147638622 0x81c2a043938726 0x81c2a24765840a 0x17042744767840a) (w 0x15ac2c645c18b06 0x16d23b4c2390b1b 0xcf420745838b06 0x13a60f584e88b6b))) (q (q (w 0x168618c856f0b41 0x106c209476b802e 0x3fc07e800a8edb 0x81410182768edf) (w 0x9c6102827084ef 0x1bea01cc0390981 0x12ba37dc2070406 0xea425e47718952)) (q (w 0xdc01c47738746 0xdf61be84e88073 0x16b23bac5010a49 0x162c2e247778786) (w 0x154c321477989d2 0x12b23bdc63f0c42 0x12a401c477d8706 0x1e0603183568eff)))) (q (q (q (w 0x1b123c1c3c306ad 0x540df478580a6 0x153c280855e8f0f 0x15c0e147898a96) (w 0x106c301418d831a 0x134628084d08f17 0xbb23c6c5c909f9 0x14e42a0478f8586)) (q (w 0x1e4e06d82748f23 0x132a3cac2d70a91 0x16223cbc4d50a02 0x26a3ccc221044e) (w 0x3fc20a479b8126 0x152a3cfc33f0f3b 0x1e8e2a987a185ae 0x1e562a9824b0f29))) (q (q (w 0xe323d2c4a90961 0x14043ca84d50a02 0x106c2da47a78aa6 0x1eae19284108f53) (w 0x190a3d6c33d06c9 0x117c2d547af88da 0x117c2d647b188d2 0xee42a747b388d2)) (q (w 0x92c12081e08f6b 0x1ee61e984968f6f 0x1eee0688325082d 0xd9a3dec33906e9) (w 0x7c1af47bf863a 0x86c28447c186ca 0x1f1601f83608f87 0x4da3e3c5030a3d))))))) (q (q (q (q (q (q (w 0x14142a447c9811e 0x1f2e37d82ec8a0b 0x1f3606d82bf04e5 0xcd23b9c773092d) (w 0x68c13a43358076 0x16242c2856d01be 0xe841ce84bc8f9f 0xbba3b9c7730fa3)) (q (w 0x11ac24b47d38456 0x1f56243840e88d7 0x47a3ebc3b90691 0xedc1a647d98196) (w 0xffe1ff83608fb7 0xd223cac5010f29 0x105424087dd8086 0x3ec20947df8826))) (q (q (w 0x86426381b68fc3 0xf4424b44c78092 0x31c038811e8fc7 0x1f9e07d84148fcb) (w 0x104c3f4c3b70691 0xfc08f47eb882a 0x1bfc32347ed8232 0xad4068827b032e)) (q (w 0x119c24b46ff8ca2 0x19fa3f8c1570fdf 0x1140db421b8436 0x1fce27b853e8cff) (w 0x1fd606b80e10add 0x1fde2d6836d0e76 0x13dc19383a70759 0x83e10781b6874f)))) (q (q (q (w 0xfbc29343ad84f6 0x1bbe02f86ee8ff3 0xf6c24e8303093d 0xfbc25247fb8902) (w 0x10223ffc41f0ffb 0x2e4086480181c6 0x432402c15d1007 0x107c24e480782d2)) (q (w 0xc7c200480987de 0xafc32d480b819a 0x203e2808546901b 0x153236fc4810dbd) (w 0x119c24a4811890a 0x20560a884949027 0x105240bc3e10949 0x1d2a1dbc413076e))) (q (q (w 0xd0c327481984ae 0x207611782ec9037 0x206240fc4530941 0x5dc251482185a2) (w 0x103c02384129047 0x4b621d812c808f 0x10ee15f815705d9 0x152a412c0450829)) (q (w 0x1aba3e1c5470f86 0x114c25146af82ce 0x20a60a782ea904f 0x1292415c07906c1) (w 0xb04139482d82fa 0x23c050482f84ae 0x20ce0b187349063 0x103a41ac16305d5))))) (q (q (q (q (w 0xad414148378692 0x20ee065811a9073 0x47241ec3ef06cd 0x210607b883f80da) (w 0x1302421c20b09fd 0x10c3f34845832e 0x211e1b8848a8fcf 0x6a2424c1490e6d)) (q (w 0x494056484b8af6 0x1d603a8360824b 0x15441b783df0f8d 0x213632c82748f8f) (w 0x692335c23b0cd5 0x213e25e84c10416 0x38c428c65904e5 0x21560a3880290a7))) (q (q (w 0x125a2e5c5cb04d1 0x142242bc3d302aa 0xac242cc21d077a 0x1a32158c1db03be) (w 0xbaa42dc479058e 0x37442d485d8292 0x218607d878a90bf 0x472302c605080d)) (q (w 0x16a41fe48638fce 0x13c422d854c90cb 0x21a60be830e90cf 0x1ac2435c41d081d) (w 0x44a358c5530a02 0x64c0e9415982b2 0x19be215866e8327 0x45a436c0af0db9)))) (q (q (q (w 0xdec223486f8106 0xfbc21284a690e3 0x21d607a860290e7 0x100243bc4230c05) (w 0x21e609b83938726 0xa1c16d80fb04fd 0x21f614e887890f7 0x21d21bec50f06f9)) (q (w 0x107c3fd450f8846 0xf1423a83a68ff7 0x21d60548414874f 0x2c243fc4a90d41) (w 0xe434c40b1816e 0x99c1028291014a 0x1a7c13a81bd04d6 0x99a34cc19f04ae))) (q (q (w 0x95c34c81bd03ce 0x3c1354699833e 0xc6234cc2570d32 0x1a640df48818702) (w 0x1a660c584a9033e 0x6fa441c19104d5 0x10220d0c1a100a6 0x221619583fb01ae)) (q (w 0x1272443c0e3021d 0x101a444c3ef084a 0x5dc253488b81ae 0x155c1f7842508a6) (w 0x3e407a800a911b 0x22461958408911f 0x14bc18a84e30959 0x224e071884c895b)))))) (q (q (q (q (q (w 0x2256213817d023d 0x18ca44bc14b0fc5 0x18ce24a846d08ce 0x22660a581550bad) (w 0x189e1eb83d30c4d 0x226e101820b0a29 0xff23f9c52b0fe5 0x5943e943fd886e)) (q (w 0xe0427286728fa7 0x1bca258c4b1095e 0xc7c03a489d867a 0x14dc237853e80eb) (w 0x37423c8604913f 0x37423884069143 0x169e2d3833688e3 0x228e06e814f0221))) (q (q (w 0x229624b837b0929 0x9a2414c2c71051 0x15f40d348a78d82 0x16a42dd48a98ada) (w 0x122a2ddc8710b53 0x55c17544398872 0x18a41e985e28917 0x1942b0857290e3)) (q (w 0x16142bd81a480cb 0x15ce2b7836c834b 0x104a455c1730619 0x62c13548ad81fa) (w 0x1d240448096915f 0x7dc186474980e2 0xc9c20248b183fe 0x63c133447588ea)))) (q (q (q (w 0x1a4e21186929167 0x22d6231845d0b59 0x100245bc2e10a9d 0x22e618f80cb0852) (w 0xc7c200801b06c1 0x95c07182729177 0x11e406e8406917b 0x23060c581c2917f)) (q (w 0x230e26580490991 0xcde2d685a5066d 0x47a462c0fb0501 0x1a7a463c11d0152) (w 0x53408848c9833e 0x1eae3d584c29197 0x19fe13e867f04fd 0x1e4466c0cb1129))) (q (q (w 0x169e2b785a6919f 0x1b0e14183250d85 0x234613a85331001 0x101a469c0611181) (w 0x30c08d40e981d2 0x3bc20548d581ea 0x23660a7869691af 0x200607187551001)) (q (w 0x236e0f681f1095d 0x1d1a46ec6490c8d 0x20da46fc25904b6 0x18c0e148e1808e) (w 0x10543ee811691c7 0x209602488248fbb 0xbba472c0490691 0x15b42be48e784ca))))) (q (q (q (q (w 0x119424948e9909e 0x23b6064811891d7 0x23be27284e30ce5 0x1c42478c0670239) (w 0x2cc3e747118626 0x1aae23286aa91e7 0x15ca47ac2b50e99 0x13ec29f48f78166)) (q (w 0x11bc20244fb88d2 0xf6247cc32b07f2 0xdfc24c43d98b06 0x12622c1c3cb06b2) (w 0x1df61e583150efa 0x159a47dc3f1093d 0xba247ec585033a 0x13e42c248ff8462))) (q (q (w 0x240e11682e89203 0x241628a81eb0a21 0x38c019803111a1 0x69c2c08578920f) (w 0xb1415d85889213 0x242e1f985228577 0x12fa486c22f0e69 0x13cc378890f8a52)) (q (w 0xe861d086729223 0x2fa489c20d0a29 0x12fa05fc5610aea 0x99a2bac209041a) (w 0x6ee174869f0376 0x23b2174c1f10a2d 0x5ac40e48ed82de 0x245e20e8412922b)))) (q (q (q (w 0x432437c42310dd 0x246e0a7891981ba 0x6a248ec4330a69 0x247e0df81c30406) (w 0x9b2490c03b037d 0x1652491c18b054a 0x79c0ecc2ab03b2 0x13541f7835e8b2b)) (q (w 0x212e425858486bf 0x249614382db04fd 0x1c9e48887270d09 0x782488c1b5099d) (w 0x9fc493c2d505b2 0x1e1e00787869253 0x24ae00780150385 0x1d7a496c579123d))) (q (q (w 0x7ac0e1475f8a72 0x24c627c8544925f 0x24ce29c82910a85 0x161249ac2870231) (w 0x1612111c2290446 0x1e62114c2b90586 0x10ac3fe493784b2 0x248601989208ffb)) (q (w 0x102401b802f037d 0xb6c2a549219242 0x24ee15e85889273 0xc2c188824305ad) (w 0x1460288356927b 0x19ae16b866b061d 0x162201cc039109d 0x153249fc29f0546)))))))) (q (q (q (q (q (q (q (w 0xabc335494189e2 0x19ae2aa893d055a 0x19ca49ec04d0221 0x37442a49438572) (w 0x213e254884e928b 0x19824a3c3b90a8d 0x1544407494989e2 0x19de10f86769297)) (q (w 0x14924a6c5510c7d 0x18524a7c3ef09b6 0xa8c45949518e7e 0xf841f583749167) (w 0x255611a873492a7 0x21020d3c209034d 0x13e42a049578856 0x256e2ab86a692b3))) (q (q (w 0x16b24aec5570c41 0xdec1a9495f8af6 0xf8c18e836086a7 0x258e1f984a692c3) (w 0x12c2381c4f30e05 0x226c45449658a52 0x25a601888a892cf 0xd8c1b383af0699)) (q (w 0x25b627884cc92d7 0x2a4b7c32d0ae5 0xeec1b049718dfa 0x59c1eb84988777) (w 0x25d62b3822892e7 0x149a1f4c3e9094d 0x5dc335452787ca 0x5bc37c83108cd7)))) (q (q (q (w 0xccc198857292ef 0x15ce192896c8667 0x9b249dc2b71275 0x344393496d8022) (w 0x18438f4979880e 0xf4e1e987208e3f 0x19fa359c1670d65 0x25922b4c27d0ad2)) (q (w 0x15142a184f909ee 0xcec26647218ebe 0x15ce0cb857292cb 0x4424bdc56d127d) (w 0x89449f497d80a6 0x227620f889c92ff 0x23523f0c41d0fc1 0x7ac3bc48d5883a))) (q (q (w 0x11c61fc84708ef3 0x1d224adc17712b5 0x17c089474982f2 0x7c4289498182ca) (w 0x260e0c4826a83e3 0x45a1ffc3ff023d 0x78c2c2498580e2 0x8b4112858a930f)) (q (w 0x1a7638b869c9313 0xdd2170c2e104f9 0x96c135471788fe 0x6a601881a89317) (w 0x44a012c0250801 0xa7c3cc498d80c6 0x169e1d285a68f33 0x25fe175897f05d9))))) (q (q (q (q (w 0x62448f498f8576 0x21c0668136923f 0xaee11682ba9323 0xad427886c30999) (w 0x1a7429586490a7e 0xaec17744cd88ca 0xf341c342bb85d6 0x16221c3c4e3062a)) (q (w 0x19d234ec2a10552 0x19d60c88883062e 0x1cec1fc84ad0b59 0xe2419144ad880e) (w 0xaec0ea893e8713 0x96413442bb931e 0xc9427884d28d87 0x264e2058605131f))) (q (q (w 0x24224cac3fb1151 0x82448381ed0522 0x22f413a88870ba2 0x221e07182570ce2) (w 0x213420382cf1329 0xbba167c0e310a6 0x214e151826d03ca 0x9d44cac03b0815)) (q (w 0x8bc0e1499781e2 0x266e18985b69333 0xd641ab831512dd 0x1cec1d2878c86b3) (w 0x24b21d2c40b0c0a 0xde41aa478d8aca 0x25be070897c925b 0x1814203820d0c91)))) (q (q (q (w 0x265416743a5874a 0x70a167c0e3109a 0x59432a464991ce 0x1f3612b87cc91cf) (w 0x101a028c3d500a1 0x11be237840787f2 0x145c28a84e71201 0x88e2d68223079a)) (q (w 0x139e2b380ed0e75 0x240605f801504cd 0x1dda074c3fb01d1 0x1dde45284970ea6) (w 0x2a419c2311065 0x2656061897d8196 0x1d724cec23f061d 0x21b4136475d81e2))) (q (q (w 0x2f42b6486d8b6e 0x1d024cfc69d016a 0x2f444149a184ae 0x1daa4d1c333017b) (w 0x2a4d2c26d04b6 0xb3448449a78186 0x67c13a4997932e 0x10124d5c2571353)) (q (w 0x38c35949ad8a5e 0x182415285f4935f 0x26ce23f880e9363 0x1bb24dac0631145) (w 0x5f4325486790ce 0xad44a0464b884e 0x250607188010dda 0x12724dbc0a9019d)))))) (q (q (q (q (q (w 0x148a4dcc42507c6 0x116c20549bb8a16 0x24aa4a0c0e31282 0x1ada495c0bf0b2a) (w 0x110c24c447588ea 0x26621e5c3cb0d6f 0x55c409499980c2 0x5e4143830e9027)) (q (w 0x1bc42958978937b 0x14ae295864692f3 0x34413f49bf8de2 0x1ade1e786b69383) (w 0x139e39d80e709cd 0x16da2d4c5a9088d 0x1cee0c58741134a 0x1b324d2c0570fe9))) (q (q (w 0xfec204405780ae 0xbba204c7f50ade 0x13f2153c2a7044e 0x99a27ec53f041a) (w 0x110424a4937926e 0x11043a749c388ba 0x17424e2c497092a 0xc9c25649019202)) (q (w 0x25061958940895b 0x271e05d80b30add 0x14d2480c2571201 0x25b408944b7896e) (w 0x272619586b492db 0x14ae37084790a55 0x2172370c7551121 0x116c3284755854a)))) (q (q (q (w 0xfee1fd888a90bb 0x222e195888511d1 0x102a474c17511f5 0x38c40086ed0a7a) (w 0x1c5e24287168a7b 0x1b8607182bf0dc1 0x200606e81470221 0x13242658049068d)) (q (w 0xd1e256840a8093 0x2c605886c70ad9 0x1c82052c0a5017d 0x154c33344ad8d06) (w 0x120c38e468385b6 0x1c8603c883a8d8f 0x103a47dc3250829 0x116c2a249cb8832))) (q (q (w 0x273613d8413056a 0x26b247ec19911f9 0x172a1cfc7d1073e 0x11c1a4469d8d3a) (w 0x4443dd83568fa3 0x19f6142867c935b 0x24e20afc15f1219 0xce4207490d88fe)) (q (w 0x1b3c10181c29273 0x24e2367c18b00c6 0x175a49cc481083e 0x273e086814d10aa) (w 0x232a4acc2d312b1 0x120440b405d80ba 0x27460028100902f 0x274e23484f70a89))))) (q (q (q (q (w 0x275628383430991 0x275e088800f0219 0x186430e87e30c3d 0xc401984c093b3) (w 0x122a019c77f0222 0xf3c3a8448b857e 0x5dc37c830a8ea3 0x276e21084a48eff)) (q (w 0x27761fc842f0809 0x10521a9c37f06a5 0x107407d87e10fd2 0x464437828c86ff) (w 0x5860b087b88fd3 0x1ee6249813d0931 0x1c12437c349082d 0x120c4ed470588a2))) (q (q (w 0x54436549db8aaa 0x16362c6823693bf 0xcd625f83350979 0x27860c886e31105) (w 0x104a4f1c4530801 0xb4446449e58202 0x27a624089ca93cf 0x27ae23e844b0941)) (q (w 0x27941dc82db0a99 0x15362aa84830692 0x279612b82d104e5 0x27b623681510fc5) (w 0x11a4f1c42713c5 0x11f402349ef8902 0x19960be866493e3 0x1f2a2b2c0b30ac9)))) (q (q (q (w 0x1b6a2bac4a90aea 0x154445416b82d6 0x9c01246db80b2 0x2841da8096804b) (w 0x8fc37c402782e6 0x159c02a8760847f 0x1f2e03189ac8ec3 0x222e22b844f06e9)) (q (w 0xdd24f9c34304a5 0x9422889f58896 0x27e623e841293ef 0x9f21f4c45107d1) (w 0x15436249fb924e 0x27f615a865a8d8b 0x166c2b5825f0ac1 0xa6409b425f8632))) (q (q (w 0x21f448042998266 0x15ae14388628ac3 0x9b22cdc0c913c5 0x2072431c1e703ca) (w 0x13ac293481d82a6 0xdbc1b984588a4f 0x87610e809290fb 0x258a10ac2150a91)) (q (w 0xeec36a490182f6 0x1bc21ddc07907ba 0x16942c387b30a6e 0x1406743dd8b46) (w 0x1ca40f28770819f 0xd143ce45a389ca 0x5bc3a189768b4b 0x1c0411f87188dab))))))) (q (q (q (q (q (q (w 0x1c060a98696847f 0x1f523a1c15d1319 0xef410e47d18fa2 0x16402a8566843b) (w 0x9cc2bc81a6877b 0xebc32741a784ea 0x193e11a87008af3 0x15124b1c3230801)) (q (w 0x125a4bbc46d058e 0x12f24f1c46d02a2 0x1b41b049ff864a 0x280e23686569403) (w 0x1cb2423c36f108d 0x9444554a05832e 0x13f627e85429157 0x29e21b80a710c9))) (q (q (w 0xa0221bc3450829 0x155c485486581fa 0x27e43de490b84a2 0x1c4e0658712940f) (w 0x1a02021c0430829 0x11b444b46818192 0x205623688149413 0x33a502ca050505)) (q (w 0x79c17640cf8012 0x19560b386549417 0x127a506c7b30eed 0xf0c2354a0f82ea) (w 0x159605d85649423 0x19c21cec39d073d 0xe7e36680bb0022 0xe2009c0130631)))) (q (q (q (w 0xc6620584050a5e 0x1b3606980d912e9 0xbac1778111044e 0x3642b34975829e) (w 0xdac2224a1381a6 0xd04488436b8892 0x111607f87228683 0x1c82224c5bf0c41)) (q (w 0xf941b347218852 0x2e40ac43e58636 0x18744a5861e82b3 0x5bc22b88788e47) (w 0x1cb442186609223 0x19f616c867c8e5b 0x26e23a4c1dd0e91 0x5f44ed484388a2))) (q (q (w 0x1a0621386809297 0x262a07bc0f70ad5 0xdec2dd456b8166 0x16ee1db87dc86f7) (w 0x232a3eec4230fd1 0x18c36d47e980be 0xd2e2a6834a8db7 0x19b22a6c06312e9)) (q (w 0x84c04948cb818a 0x1ff204cc0a10132 0x26ca109c55702fa 0x155441147fd8aa2) (w 0x7960f284ae9047 0x7740ef8509116d 0x6f613881bc83bb 0x9c6149829104e5))))) (q (q (q (q (w 0x127a149c483008d 0x1fba1f0c3e10902 0x130a1ebc3d702aa 0x190a3f7c209041a) (w 0xe4441e48b79042 0x25d6229880a8723 0x17fa4c5c4bb0c09 0x1ec0c949b388a6)) (q (w 0x85616d82148327 0x25424dcc70b12a1 0x19c24edc61501e6 0x2a50ac69b133e) (w 0x1dd250bc07100ce 0x54408647758aa6 0x22d645a89c49433 0x2072428c73310a1))) (q (q (w 0x1bfc46e4a1b858e 0x20fa37fc32b08ca 0x1c9241fc0f90846 0x44a46ec42101ea) (w 0x47a4d2c10d134a 0xe642774a1d8192 0x24b41ab42018402 0x171c2e48587077a)) (q (w 0x1544444439989fe 0x161e193878289ff 0x19fa190c3210801 0x1ec3df421b8436) (w 0x1426284854e80f7 0x26122e4c3c3092d 0x81c26140c7818e 0x130e3f782ed0406)))) (q (q (q (w 0x3741fd89d70665 0xcce23381510c9a 0x8523c1c0dd0815 0x8562aa866b047e) (w 0x1f0a335c453141d 0x7ac2c647bf86e6 0xe82288c5110a2a 0x1d7c452849703ce)) (q (w 0x1b944bb87670e9a 0xe86163815705da 0x1c1a0dec1990379 0xb244794485890a) (w 0xf7e1ef83748b1b 0x27bc1ba47078896 0x160c506476793e2 0x13f629b84fc8fdf))) (q (q (w 0x27aa444c2550c61 0x37c36548f38832 0x5743f7898d016e 0xb344b440b780c6) (w 0x24b621b800a8fdf 0xc82378c7030de1 0x3e421b470388a2 0x25a624387be886f)) (q (w 0x334062c0c50015 0x2616189887e92ef 0x62c3388109037d 0xeaa4f5c19f1356) (w 0x28624f7c4870d12 0x5dc40f49f181b6 0xcf4500800a903f 0x19b2500c4230a1e)))))) (q (q (q (q (q (w 0x265449a466d88a2 0x283e2148841141b 0x255c50788cf0b5d 0x13ba2d7c17d050e) (w 0x136c3fc807b0326 0xfbc2ab8285049e 0x258400d870280f7 0x120423e840d06ea)) (q (w 0x13ba0c9c929083e 0x135410d48cf872a 0x155c17f87f90a46 0xcf43e0421b87de) (w 0x142c29242ff89aa 0x27a23e0c3ef1272 0xefa171c50b05c6 0x127219cc3390902))) (q (q (w 0xce41ba847d0896 0x244171852309d6 0xbe449382db05b2 0x1438a856902fe) (w 0x1ec1f782ff0aae 0xb8c29143bf883e 0xb6417881ff05c7 0xbc61f78557124e)) (q (w 0xc3a33fc2410cfd 0x202210dc5570436 0x155c0ff88cf0326 0xbc433f821a8327) (w 0xbfc37b85690326 0x155c20f807b07de 0x64c17883be8327 0xfbc20f82ff0dee)))) (q (q (q (w 0xdd41ca85228327 0x197c4fc84a70a16 0x9e416c82f505ee 0xfbc20f82ff0aae) (w 0x24419c89f48437 0x233c1ca88b102fe 0xa6c0f04091800a 0xbec1ba812909d6)) (q (w 0x1fec253847d02ee 0x1c28c80911012 0x107c0c9821b0aae 0x155c3e082e307de) (w 0x2461f7841f05fe 0x1c24253845506e9 0x4a62ab8177089a 0x155c24d884313e9))) (q (q (w 0xe6c270859884f3 0x17fc05c87030042 0xc7420f85f30c0e 0x202423e837507de) (w 0xc34143807b04f2 0xfbc20f81290566 0x64c10d85570122 0x11f422883748123)) (q (w 0x24418084a5094e 0xfbc20f89390326 0x210c1ba40918aae 0x24e40488483121a) (w 0x92c29340918aae 0x12343d3834c8253 0x109442184511176 0xfbc2ab836f06e2))))) (q (q (q (q (w 0x20f20c9c091000a 0x10041a6801b09aa 0xfbc1ba844b1176 0x86e18f8425000a) (w 0xeb213cc33b06bd 0x273a14dc2f90602 0x2bc31885f301ba 0x80427781fb0052)) (q (w 0xa6c292852306ba 0x84c252817f0206 0xfbc2ab87db0772 0x9e403d8975000a) (w 0x1ee212831f0436 0x2004088814d0bad 0x18c42f9804b01ba 0x1ec03a836100f2))) (q (q (w 0xfbc2128975063e 0x1ee31f80910326 0x2234048c9450bfd 0x10401f827a8207) (w 0x64e0be85f28083 0x276c14389571419 0x109413781930be6 0x1ec31f86310206)) (q (w 0x1dbc4fc83748207 0x1bd20c9c41f1272 0x80620f80fd140e 0x40e03d81930205) (w 0x26ea0c9c41f0f3d 0x249c16c87b709d6 0x181a109c36f05aa 0xe5420080af0b32)))) (q (q (q (w 0xe34291835b09c2 0xa0c37a820f098e 0xfbc20f87250426 0x64c00580fd0aae) (w 0x84c13f8285096a 0x64c00580fd0e4a 0x107c1f78557096a 0x107c301863a8327)) (q (w 0x19b20c9c1930ede 0x5f44db420f884a 0x10944468705041e 0x174c28542138aae) (w 0x1a1c33e894f0252 0x155c142824f09b6 0x8642b1412986de 0x4a43d38283036e))) (q (q (w 0x5f424682db019e 0x22344218705041e 0xdc40c98213084a 0x155c03d810306de) (w 0x14042b1407b8c7e 0x1ee03d8628819f 0x16a2081c34b081d 0xe040094129914a)) (q (w 0x23da009c7710f4a 0xecc1fa41938176 0x86623f854a8427 0x129a109c38f0425) (w 0x5dc10a421b87d6 0x9e60c5886c842b 0x18a214dc76f1259 0x2e42ff42b393be))))))))) (q (q (q (q (q (q (q (q (w 0xb661f7839085ab 0xc82171c45d080d 0x102a178c3751116 0x2a078c0f1065a) (w 0x141c40842f581f2 0x6ee12b81ba85ef 0x104a17ac2f50825 0x1b6217ac2f501ea)) (q (w 0x10bc2d442f988da 0x139437142fb892e 0x86e0ba821a85ff 0x86c226881706e9) (w 0x189c2f0421b82ea 0xc3606d82b28603 0xdd218ec29f1211 0xde428b432187c6))) (q (q (w 0x36c4ef43398966 0x103c4a388e08697 0xd6e18f896a869b 0x22e21aec00713a1) (w 0x324348435f8716 0x5cc128883086df 0x115c20d88ca86e3 0x1ee409d865a871f)) (q (w 0x244a1c8c4930932 0x2ec087427784ee 0x36c3f4439580b2 0xe8623683a0875b) (w 0x172218cc32b0631 0x121c3e843b388c6 0x32c381437386e6 0x1d9428a43bf884e)))) (q (q (q (w 0x3bc4d443f589f2 0x1136195853c880f 0x214a0f7c1ef0e51 0x252a22ac15b0172) (w 0x3e43c5445d8af2 0x124e2108372891b 0x19ba24dc2330385 0x5f41f7855707fe)) (q (w 0x12a4279833487ff 0xb241668588866b 0x17c0ac44a78ada 0x131e05d89828967) (w 0x1eb2190c3db0641 0x22743df43db883e 0x120c25287ff0642 0xcf44158a0089c3))) (q (q (w 0x13ae20d875889cb 0x312277c48309fd 0x1d6c03d40c59016 0xcf4192834f0c76) (w 0x190c107841f10ea 0x1bdc32144ff8dee 0x22ec37983208a17 0x1d6c31d4519883e)) (q (w 0x1ec28c8325067a 0x107c3cf834f0016 0x13fc100450b8a16 0xad450244ff8a16) (w 0x180431e814905d6 0x142c41485f28a17 0x18841c780c30b7e 0x120c192833d041e))))) (q (q (q (q (w 0x22b437a80fd0402 0x1e6a100c4ff083e 0x13b40c081db03ee 0x190c24184ef093e) (w 0x17fc1cd81490e6e 0x31445c801b0042 0x80449c879f0016 0x107c18d820f07c6)) (q (w 0x156a1cdc4ff0c42 0x60404d851d03ba 0x127624e849f06ce 0x7740c0855b0941) (w 0x24c24e83ef07e2 0x6c010812703be 0xdd4200847d087a 0x1e7c4ba88b9063e))) (q (q (w 0x80427f8939083e 0x107c3cf800b0736 0x22741ba401b8402 0x6e49c839b0036) (w 0x24e41ba889d0c75 0xd8401f800a8043 0xcf428c80a9024f 0xc6c107863b0f16)) (q (w 0x8620f802107c6 0x60619f87c50829 0x2a400588b90201 0xc6c0c0820f0036) (w 0x190a0eec41f07c6 0x116c192863f0de2 0x774363871d082a 0x17ca010c41f0042)))) (q (q (q (w 0x77630a86431042 0x772100c8b9134d 0x80401084ef0036 0x107c1f1831b0302) (w 0x1ef420a4021841e 0x1d9c080818193f2 0x6e010801b083e 0x8420f80a90301)) (q (w 0x1d9c005401b8036 0x30c45c8021083e 0xc7c005401b8036 0x8400d87670802) (w 0x2ac21e401b883e 0x6c1ba847d0826 0x6e20f80211272 0x107c1ba87bd04a5))) (q (q (w 0x6e00d84510896 0x151a010c1eb03c9 0x22942d64181890e 0x77605d81070ace) (w 0x9d203ac3c100e9 0x24ba0cec19d01d6 0xe2c33241e5830e 0xbaa0f5c4831296)) (q (w 0x67c3514201854a 0x154c120830884a7 0x16fc22986368483 0xe2e1c584588737) (w 0x18fc2f183d70c6d 0x19c430a43d78c62 0x1aac4c582ce87c7 0x2ec23280e31126)))))) (q (q (q (q (q (w 0xfc62a98504859f 0x10f64d2896f138d 0x1012199c4710665 0x118c27a83310dd6) (w 0x101623286048663 0x238222cc42511d1 0x11b43af449d88fa 0x115e22b87c889db)) (q (w 0x692100c2bf0401 0xa7c36141a58076 0x13d61a884c289df 0x243a162c2c51261) (w 0xfd627983f51136 0xdb227fca0b05d5 0x243a282c47308f6 0x105a285c7650406))) (q (q (w 0xdc32d451981fa 0xa2c303451d8d3e 0x8060a482008517 0xaaa291c2c90cb9) (w 0x120c39145258b26 0x74c303453d8c3a 0xc062ee830083a7 0x23c22adc7d70a9d)) (q (w 0x1ac303456382f2 0x2841da809280d7 0x5e40ed82490e92 0x215c305407180e2) (w 0x116c1d5860f0bb2 0x5f4023841512e2 0x2c07c811d0ac6 0x93c0e441db91aa)))) (q (q (q (w 0x18fc0c2818b0c0e 0xed631487e30ce2 0xed22b1c8570bad 0xeac0be8637028a) (w 0x11c412841508b6 0x2bc08e81db11aa 0x181a1dac0f90236 0x1a3c30341cf839e)) (q (w 0x15e606886c88ad3 0x108c46a83b50015 0x1726287800a8b27 0x21322e9c9d506e9) (w 0x65c46840ef81de 0x38c26484cb064a 0x152433b838c8993 0xa4614887908baf))) (q (q (w 0x172a22ec42108b9 0xbc1758455040a 0xa94089810d05de 0x5405242058172) (w 0x11562128974814b 0x17760ab814f0bdd 0x1786243848906e9 0x181a300c4f10dd9)) (q (w 0x5b406344db89b6 0xbc606682f0818f 0xdc2301c4250e09 0x114c22c437187da) (w 0x116624485b487db 0x7aa20fc41f09c1 0xb7412041eb8842 0xb7616e83f08483))))) (q (q (q (q (w 0x139211fc173047d 0x1403843f18846 0x81e103850a80e3 0xca19cc4e30671) (w 0x90c30340338952 0x91612286068487 0x181a123c2470c0d 0x934303423b8476)) (q (w 0x93e1278606849b 0x181a26bc4d70c0d 0xa1430344d989b2 0x8f611e8606850b) (w 0x181a0e3c1c70c0d 0x204303407d80fa 0x20e04186068103 0x181a03bc0770c0d))) (q (q (w 0x1a4303407380e6 0x1be037860680d3 0x181a144c2890c0d 0x6c430341ab8356) (w 0x6be0d786068363 0x181a0e2c1c50c0d 0x72c30341ad835a 0x7260e486068397)) (q (w 0x181a0e8c1d10c0d 0x6e40db41cd839a 0x137e0dc84de836f 0x21226ec1b909b9) (w 0x6e414740858372 0x6e60dc828c851f 0x133a146c24f03a1 0x20c1b144cf835e)))) (q (q (q (w 0xa2c36a43638846 0x6c241810289c3 0x230412741038832 0x14cc49044e5843e) (w 0x22a2285c2670e76 0x16d601d832b072a 0x2ec087801104d5 0x6bc26b81cc8c0b)) (q (w 0x189e432800a8c0f 0x189a00ec01d038a 0xa320e2c28900ee 0x20c0e7428d850a) (w 0xa2446246278512 0x1996490878c8cbf 0x2e4152896d0409 0x8f40f0415b82b6))) (q (q (w 0x10a41ad4205848e 0x136c1b2423d800a 0xa1438d42478106 0xf404e435b835e) (w 0x1554321403d8142 0x19b612a861486cb 0x1a021b2c63106ca 0x30c49a466f8096)) (q (w 0x19f603b88cc8cef 0x19fe463873f0239 0x2a33bc0f30ced 0x16c2020c67f0082) (w 0x324476811f003e 0x109c143817d0b36 0x784091800a803f 0x88a091c1b3036a))))))) (q (q (q (q (q (q (w 0x1d7c27383a50fe6 0x6ce2378479117e 0xa020dac70d1325 0x6d60da81e181a2) (w 0x1c3431889bf0c75 0x6d2340c63f0c52 0x6cc0dac285035e 0x188431486150d02)) (q (w 0x217c32c84f30c0a 0x9542f980dd1142 0x100c286853b08f2 0x6bc0f089928367) (w 0x19fc035800a83c3 0xa2423c81e08c0b 0x15b402d81c08d03 0x3b449f82a31096))) (q (q (w 0xb1411888ff01ce 0x188423c82c710b6 0x247a073c4790ebe 0x15ec273800100b6) (w 0x24a427c89868003 0x88c44f846f01a2 0x9bc23c875f0002 0x9bc34080e7050e)) (q (w 0x18a40d9866d074e 0x26fc314405b8c76 0x1faa02dc05b08f2 0x39e07d827b104a) (w 0x24a076c0771075 0x27fc20841b383be 0x1504068845b0a52 0x13cc168865b0d0a)))) (q (q (q (w 0xb1603583b483bf 0x3fe0d680ff04f5 0x183a1d3c2a31205 0x104606880fb13ca) (w 0x96c46f80370f19 0x62c4578675021e 0x168201bc6d300c6 0x202a0c6c8e3031a)) (q (w 0x113c4f744799116 0x113e27584790faa 0xd82273c2870d4d 0x62c13645a18716) (w 0x116c0cb87aa8ceb 0x1a062798727139a 0xa1c00287e70769 0x10043898322876b))) (q (q (w 0xb12342c8470872 0x652162c0050516 0x1a1e0e881cf0486 0x19fa347c0e512f5) (w 0xfc02146918fb2 0x10e0d781c4807f 0x219413f8217036d 0xde41ec41c581fa)) (q (w 0x6bc26b81d0842f 0x1c604480708d47 0x5e00c80170ce1 0xcac300885d0a9d) (w 0x22607989248033 0xbaa300c1af0501 0x2244323813f0276 0x1a9e0d68280827f))))) (q (q (q (q (w 0x15c40df804f0ed1 0xa8450a80b511fa 0x62c45781bd0552 0x13e12b80bd1342) (w 0x129c0c487870ce1 0x24a402281b6817b 0x904127824b05c2 0x3fa022c2db0612)) (q (w 0xa3207fc2db050a 0x1be03784db035a 0x6520c4c2b51155 0x140446141ad83f2) (w 0xb6c428861483f3 0x18c42338549056a 0x1b4c2f942418a02 0x134c0cb8825083a))) (q (q (w 0x18a42808241068a 0x18520fcc1f909aa 0x17cc20e83b50d32 0x6342e284e88483) (w 0xe0402b856b0ade 0x54443f818b0ee2 0xdd2015c02b0482 0x90628087a70302)) (q (w 0x236c45786fb04bd 0x1cec3b5818d00ae 0xe040d0856b02a2 0x12a40c5887f0ee2) (w 0x1a6443d86148497 0x90431d824b0be6 0x26aa120c62909d6 0x107430a87eb01a2)))) (q (q (q (w 0x18ec1a785f306fe 0xa0a12fc34b0497 0xacc06882dd036e 0x92c12f861505b6) (w 0x13c2ff41b7869e 0x1074447881b05e2 0x92e06889df0be6 0x17fc14e80af1221)) (q (w 0xdd402789a1115e 0x17cc12b841d076e 0x33c30a824b0696 0xd3c0db85010302) (w 0x270440241b78482 0x92e0d5827c8483 0xbd2120c2410bfd 0x15e4076425f883a))) (q (q (w 0x23540e4800b032e 0xa4c41b40ed883a 0x109c48042838906 0x17cc40c861485bb) (w 0xfdc03887a0894f 0x10844a581eb05ea 0xc42038c48308ba 0xdd2188c28b02fa)) (q (w 0x21a210cc2f70432 0x124c1ba42f78516 0x128a0f5c1eb08ba 0xf7a22ec44b08fe) (w 0x135c1278775071a 0x20b21efc5010ffa 0x279c30a4493884e 0xdd2251c6430c76)))))) (q (q (q (q (q (w 0x1c1c25044e987d2 0x109c0be849307d2 0xeb61d685e28927 0x19dc143867d0c09) (w 0x13a22a4c42702fa 0x13a620c870911e6 0x14cc1fc84c70fed 0xa5c17b456f8c8e)) (q (w 0xa2c18885490396 0xc8214bc4d7049e 0x109425284a10896 0x25a17bc6030e2e) (w 0x145410f809f0426 0x2a04bc4f110b2 0x74a035c06b00ee 0x25fa04fc1f703f6))) (q (q (w 0xd4a0fbc6cd0ada 0x26241b641fb864a 0xba60f382e88427 0x17fa250c4311239) (w 0xe62252c5f302b6 0x11c437684c308ee 0xcac06e814f0f06 0xa1410a44c3910a)) (q (w 0x440078670842b 0x1a52007c0170e8a 0x20fc005401782de 0x15e6211870b118e) (w 0x11aa2e2c4f11209 0x1c2c33f446b878e 0x10ac0b880830512 0x18163e982288c07)))) (q (q (q (w 0x270a33fc3251291 0x5bc2bc469582c6 0x17ca2bcc28b0106 0x2040e946c382a2) (w 0x16344f84081849a 0xcca0e9c2570e96 0x57435b4333914a 0x5f416c83fe8b1b)) (q (w 0x136c041828b0856 0x147427f831c85b3 0xafc21d848b0406 0xdd2101c6d702ae) (w 0x108c3ea84590cf2 0xc7619e84d90106 0xb7c03582050d45 0xa24140827d01e6))) (q (q (w 0x120c4074205835e 0x6bc26542df8aa2 0x259a1ffc4d70a02 0x174a215c00f07a2) (w 0x10ee28085530302 0x15541ef831d00e1 0x135c1c6843a87bf 0xe3612785530a02)) (q (w 0x10ee3a8898f06a5 0xb3407880e91151 0x3c632e846701de 0x1fba028c32d00a1) (w 0x1e4c4eb81110166 0x5444f8881901b6 0x116c3fb432d84ae 0xbb43cc82ea88b3))))) (q (q (q (q (w 0x5260a487348917 0x132e31087cd0be5 0x1f8a27fc16d0f91 0x1a3c0dd45d38bba) (w 0x1b5c15f81990cb6 0x1c20ddc257033a 0x1c62aa817d083e 0x6e42fa87e50bb1)) (q (w 0x145426f8572883f 0x8cc1ea86e70f02 0x15ce029856689bf 0x6f612b81bd1429) (w 0x26ac0cf80e50179 0x2f612b819d1192 0x10220cfc70f0081 0xf1c1e7874f066e))) (q (q (w 0xf3e16d89bc866f 0x102631b815705dd 0xa9431b816305dd 0x70c10481a88bb3) (w 0x18820d4c18b0ae2 0x142a33cc61505b6 0x11c2ad450b8316 0x17f22adc41d10d6)) (q (w 0x3444fe42018402 0x1f8c22d834c8bfb 0x182c0ab868f883a 0x157c309860f0c12) (w 0x152c2fe84128c17 0x55c347863e8bfb 0x194a347c6290c6e 0x324047811701ea)))) (q (q (q (w 0x176c2fb807d1116 0x186442b81450296 0x122434789d90c3a 0xdcc2fe845b0bc2) (w 0x23e305855f083a 0x26a1b9c4eb0f85 0x71c09581830366 0x103446a80ad0fba)) (q (w 0xd841b383ab067e 0x10041cb838b0052 0x174434d80af030a 0x10741b7831b0106) (w 0x18541b9836f0892 0x13ac2af896906ea 0x153a014c41d011e 0xad40e9808f8b8a))) (q (q (w 0x26e06d881904ee 0x284c20b81fb0b59 0x1ab420b40ad81a2 0x2a095c32506a2) (w 0x17ca034c06900e6 0x1f3430a40298052 0xa631080290307 0x17ca0d9c7cd0c1d)) (q (w 0x39a0c1c6210306 0x17b2073c41d0512 0x17ca0e3c5f10ba6 0x7ee01481d38fc2) (w 0x2400289710f39 0x161bf841d0512 0xa40fd845b038e 0x1601480050bde)))))))) (q (q (q (q (q (q (q (w 0x1642b6893f0b95 0x43408980d901a6 0x8a44bf400990a6 0x145c1de856d045a) (w 0x16a408683830166 0x10bc23580ad02b6 0x16402a86a90fc6 0x18a40b483d1135a)) (q (w 0x71e002863f015b 0x7ee08984f50011 0x5a422d87e30c51 0x1600281c70c7e) (w 0x214c08680d303ed 0xad40478228838f 0x2cc1de856d12fe 0x26b402a8059038e))) (q (q (w 0x160028636811f 0x44c06c8059038d 0x1431041c7821a 0x13ac2af87c2800b) (w 0x105446a83aa83ef 0xa2407d80830e42 0x314252422d8836 0x1e7c24a843f0802)) (q (w 0x1774116831b0836 0x7dc22d8621045a 0x13ac2af896906ea 0x1631b8029000a) (w 0x344014c80d0c29 0x17cc20e8413018b 0x196c15a855a83ef 0x17ac20e841301a2)))) (q (q (q (w 0x60a0fbc1f70c12 0x7de0fb8183820a 0x1b1a1c1c6bd0cb5 0x1822062c1d3018a) (w 0x3142f5837f0706 0xee436380d10526 0x144e584190506 0x21ac1628348818b)) (q (w 0x1b72149c5f3083a 0x1dc00b86bb10fa 0xb1412f8325132a 0x17cc20e886b0516) (w 0xa4c31b863f0c52 0x17f42f44293818a 0xa4c20c855503d6 0x25c2a740c5818a))) (q (q (w 0x3160e980c4812f 0x90c11d82d70a11 0x239c33585e283d7 0x8ee0828621094a) (w 0x31431480d10832 0xa0c4e583af0d8e 0x26a141c0050832 0x185431d800f07a2)) (q (w 0x18a431f80c50c6e 0x207c42a85f48137 0x10642aa80d10bfa 0x314141809b0d8e) (w 0x12c0b980968137 0x215408885e30bfe 0x18dc36183d10caa 0x21bc06882db020a))))) (q (q (q (q (w 0xa0c04d80ff018a 0x9340438026812f 0x4442f185ff0096 0x3443618655100a) (w 0x1ed428c84170016 0xb6c06281050c6e 0x25c141809b01fe 0x3f408186290c7e)) (q (w 0xb6c14280ff04fe 0xa0c06281050136 0x17fc0c28a14804f 0x25e041857901da) (w 0x12c0f181950391 0x28c1cf81110f9e 0x4041ae85f30d86 0x8240cb8257012e))) (q (q (w 0x196c16486c90346 0x4d204bc61501a2 0x17fc18182fd1116 0x2a4055880506e6) (w 0x25c14581010be6 0x7ac20d80470c76 0x34400d800509d6 0x6c31b80270eda)) (q (w 0x20142f94097804e 0x18dc068809b8bfe 0x1dbc23c801b0fc2 0x106c275876d012e) (w 0x198431d4027804e 0x196c15a8788812f 0x107420980d10c2a 0x147421540a3804e)))) (q (q (q (w 0xcb2054c25d0d3e 0x17cc30a8027096a 0x1872062c0a30157 0x28c2f980c50366) (w 0xad4182854a8147 0x10fc012865b01da 0x1ea418086150932 0x51420980d1086e)) (q (w 0xa2c03b811f02f2 0x107401382f50196 0x18dc05580a30c6e 0x14f414c8200804b) (w 0xf041fb8515048a 0x73c10f8115093e 0x153c27884c5039a 0x196c36482b5032e))) (q (q (w 0x112c20080230c2a 0xefc06589f706ea 0xf7c46e82f500d6 0x27cc4e5848f0f52) (w 0x1b1c06880270832 0x1882011c5f3004a 0x8e30a80230f9a 0xad401185550a95)) (q (w 0x1b1c06886150cb6 0x960e98023804a 0x1ea431b80ad0c41 0x9631f8025004e) (w 0x9203bc2fb0931 0x96011802706b6 0x8ec0a783c1011d 0x34420c863f0c52)))))) (q (q (q (q (q (w 0x18842f987a90d8e 0x8c3f0802506b6 0xa43104023804e 0xeac33d87bc804b) (w 0x13ac20d8479089e 0x17fc2df8644804f 0x9c047c6150c42 0x28e0fb841b081e)) (q (w 0x18a41d68189094d 0x138415786150be6 0x8c3d18553049e 0x17cc06d809a8157) (w 0x2ac30a85fd083a 0x25a055c0230aa6 0x1ef4192818109e2 0x136c20d8527081e))) (q (q (w 0x154c3d186370156 0x25e01180a3049e 0x12d430a82030c41 0x25c31b8023071a) (w 0x4ac2e3872c812f 0x1df400480770aca 0x56c25480330aea 0x17cc508850d0a76)) (q (w 0x152a051c7e10046 0x1b0c051877b0cf2 0x143429d863b0c52 0x25c3f0826f0046) (w 0x26c31b40a38c6e 0x1db420780d1004e 0x1f8405180ab8836 0x25c01183ff012e)))) (q (q (q (w 0xb7c2a8834c812f 0x8c04b84190036 0x18544d5863a8047 0x8c04bc41301a2) (w 0x1eec35c40a3883a 0x18ec31f86291356 0x28c31b85f30c2a 0x28e05180ab0046)) (q (w 0xf4435d87110721 0xc9431486150c7e 0x107417a80cb10d6 0x2b631b80a30f52) (w 0x2b430a830d0be5 0x18dc05180230f52 0xf4436187ca8147 0x28c3f086290be6))) (q (q (w 0x2aa056c63f0046 0x2632051c0a30fc2 0x18da062c0630c92 0x6da051c0a3015a) (w 0x340dd86210ef6 0x14ec20e825f008e 0x11e051850d0046 0x3542b6893b0915)) (q (w 0x3143658785044e 0x2b612b84c702d2 0x18a4023834b0be5 0x1842023c0230c2a) (w 0x13c415a865b0cc2 0x23c2a985470a96 0x103c0688325004e 0x11c20d87a90eda))))) (q (q (q (q (w 0xa7c2c240478146 0x884113854d1426 0x5a43658057018a 0x8c31485f30c42) (w 0xac31d40c58fc2 0x154c06781b70057 0x143401180c505ca 0x1f8405580470146)) (q (w 0x199a023c637008e 0x25c01280710aaa 0x185432d82b50be6 0x1b1c06884190046) (w 0x26cc2004025808e 0xc4c08780af0172 0x8c01286b500c6 0xc9436380d10832))) (q (q (w 0x6c31480471396 0x19ac2ff4025808e 0x1e042f181470782 0x17cc031805d0222) (w 0x1b1c06884190046 0x943f089cb064a 0x11c00d8629008e 0x9620e85f28047)) (q (w 0x17cc023c0c909fd 0xa742df85e3087e 0x55c1758857092a 0x185431b8621057e) (w 0x121c1ba848308b6 0x47a038c0230912 0x5e404bc8d512fa 0xa2c42b85e300fa)))) (q (q (q (w 0x1c431b85f3058a 0x8c241845b004a 0xdc2038c183004b 0x44431f85ff0096) (w 0x36c3f185e310aa 0x1c431b86c310ae 0x116c01281050c2a 0x122424383750906)) (q (w 0x6bc13d40258046 0x1c614480fb01ce 0x81420a88e50cbd 0x18fc244841d01f6) (w 0x18dc22d81570fc6 0x941a780230906 0x10241be84ae8147 0x159c13082630b86))) (q (q (w 0x10c425480330a6a 0xdec05d80b30866 0x125c508849503f6 0x18dc22d81570c76) (w 0xffc055c0230906 0x18fc05185f302b6 0x18dc22d81570fc6 0x28e0118483004a)) (q (w 0x92c02286f90481 0x1f8c31f877b071a 0xa1403885f30d86 0x18dc05186210cf2) (w 0x116c29d802504de 0x961a780230906 0x51444c807d012d 0x1dbc13f4045883a))))))) (q (q (q (q (q (q (w 0x2cc06c81dc80e3 0x25e0a881130222 0x116c051c7e30c7d 0xa744cd40c58046) (w 0x11e06480470802 0x52c2f185ff1116 0xdd422d841d10ae 0x3142f98489090e)) (q (w 0x28a062c0250046 0x116c06281050d86 0x11c1ba40c58046 0x8844a14047883a) (w 0x32e2ec8755054e 0x1dec0db81f90055 0xae29d850d0c42 0x11c2ff84410195))) (q (q (w 0x55c24a8a11087e 0x17cc42b85e30056 0x3141bb848308b6 0x8c244848706ea) (w 0x12d43c640cb804a 0x132c05580d90316 0x1b2c03181050056 0x263405980b900ae)) (q (w 0x2ae06280250196 0x31405582e50055 0x18dc0658151004a 0x18a2012c0230906) (w 0x120c00285f3063a 0x18a2002c0250046 0x20c1f240ab86de 0x18a420e80c589b6)))) (q (q (q (w 0x121c1ba80050be6 0x1601280230912 0x1c8445c840d0b41 0x18a418d80830b26) (w 0x17cc20e828b0156 0x122424383750906 0x1600280250046 0xae41188779095d)) (q (w 0x12a417582ef0586 0x62c04788610c76 0x2ac31486210b7e 0x1224243837506ee) (w 0x2ae20e80250046 0x143c1f8835f0015 0x32e18d841d086e 0x2ae00280ab0be5))) (q (q (w 0x3ec143872100e1 0x18ec34c86150cf2 0x18a417280050196 0x121c1ba80ab004a) (w 0x162f980230912 0x269a055c0250c51 0x103404c81170116 0x1fc1f38361067e)) (q (w 0x2ac18d836f1132 0x12242438375083a 0x1052065c1450046 0x9c1c782f1024e) (w 0xc6c2ea85e507ce 0x17b40aa814b0836 0x121c1ba80050196 0x1601280230912))))) (q (q (q (q (w 0x1882012c1af09a1 0x34420a8027094a 0x10fc20080af021a 0x14082845b092a) (w 0xdd4055831b0836 0x32e0118489090e 0x27c4427857f1389 0x1422d863b0bfe)) (q (w 0x9c26d863f0046 0x1e2c20a8367064a 0x44c068802f0096 0xf0420080af021a) (w 0x116c24a8497087e 0x2ac18d841b000a 0x8c244848706ea 0xd9c01584dc804f))) (q (q (w 0x44c068804b0f16 0xf0420080af021a 0x116c24a8497087e 0x9c06582e5000a) (w 0xdd4055831b0836 0x5440118489090e 0x120c31b4005800a 0x197a002c0050046)) (q (w 0xa440ec4023835e 0xae41c86c0804f 0xbe17782b90425 0x11ac04b85730b59) (w 0x2ae0b68692812f 0x32e194832f0325 0x2840d5851b0519 0x264404380730df2)))) (q (q (q (w 0xa141278173047e 0xab4096813280e7 0x1c0b98991010e 0x6bc3ef4007819a) (w 0xa144ad408790ca 0xa140d789fa8143 0xb1433e89a6819b 0x111400e40cf8842)) (q (w 0x1da40e0401d8396 0x1a407e808681ab 0x87448540698832 0x7f40ff803d013a) (w 0x5fc38c830f124e 0x1aa043c55707e6 0xa24300409d8186 0x36e33486c08187))) (q (q (w 0x47408c80c100d5 0x66c10381c08183 0x146028890881cf 0x2462076c1671279) (w 0x15940d340fd82a2 0x4060d7879681ff 0x40e0b784291439 0x1404358809f0a41)) (q (w 0xf3a04fc553049e 0xba40ec411584a2 0x18411988c0823f 0x4ae14481e0824f) (w 0x4b608d86a71329 0xb5a099c55505ed 0x141c4b241558486 0x60e079806a8303)))))) (q (q (q (q (q (w 0x192a0c4c55705b1 0x24a0c9c45107d6 0x7d404686d1007a 0xf609b82990562) (w 0x102049c17d0265 0x10604482db050e 0x226133899f04d5 0x35c3fa85671169)) (q (w 0x1a4206bc6b701c2 0x1252070c17b00fa 0x95c20341958252 0x68e10584c08337) (w 0x7c20d3c2cf110d 0x11a429f41ab83ce 0x27b431f41b389ee 0x1541ab41b78c86))) (q (q (w 0x2cc3b085848397 0xe9c14f82250176 0xb1c3728697038e 0x17cc0db8636838f) (w 0x10bc1d185a8836f 0x1f8c35485830172 0x73635c8063131a 0x125c22383c309f9)) (q (w 0x16f42e687b3092a 0x1b142c189c701be 0x2dc031898d0d96 0x1d0a05bc257098e) (w 0x284c11140df8172 0x1d7c27b8537098e 0x4ec2a285430d82 0x16d40e541398272)))) (q (q (q (w 0x2cc13a82770856 0x95c054888701c6 0xf4400286150c62 0x44c02c80d68153) (w 0x1da06bc0b9100a 0x1aa41d980d70876 0x18c436181af07a2 0x6dc00280a90c76)) (q (w 0x1b0c0e640a98c7e 0x1da054c63f0152 0xcac19880d706a6 0x1431886a907a2) (w 0x18fc0a880a9036e 0x2a6002863080ef 0x221c07186c501fd 0x4f420540d784ae))) (q (q (w 0x1b2410485b501ff 0x221c07188bd0166 0xc9c1e287808277 0xcac4338650827b) (w 0x17cc03b8636836f 0x1c0c3b7861480ef 0x3441ba810d015e 0x1bcc4e584150902)) (q (w 0x27dc0e441cb8832 0xa1412688650536 0x18542f189f3035e 0x1bbc1ab804b0c76) (w 0x106445b81cb064a 0x21e4179827c8393 0xa140bf8453047e 0x18542f185ff035e))))) (q (q (q (q (w 0x43440180af0c76 0x22c14d41cd8832 0x5fc034809910ca 0x178c1a281af050a) (w 0xedc1ba863b0c2a 0x72c0e680d113f2 0x7241e083d5116e 0x190a034c419069e)) (q (w 0x1a60348621038e 0x25dc43c82af0199 0x51c2d285ff08a6 0x10641a7863b0c2a) (w 0x53c31088b7028a 0x18c403b806900ee 0x1e0419286f280d3 0x1e32045c3c112a6))) (q (q (w 0x44405980d90316 0x2660318057131a 0xbcc00382fd00e1 0x86c4bb866b10f2) (w 0x2640a385ff08a6 0x22c45b86150b4a 0x137c2f1817f0832 0x18841a7863b0c62)) (q (w 0x2362003c07700d2 0x1a432180070462 0x1be4179824a800f 0xc4c47d86b480d3) (w 0x2c434e40718802 0x44c06980d900b2 0x238202cc0b910aa 0x72c340840d0dbe)))) (q (q (q (w 0x1884142817708a6 0xd3c02c86150bfe 0x106441081c7096a 0x218c0f7826c80b3) (w 0xd4406581128117 0xf342948537097a 0x16427983f512b2 0x1c03b86310b46)) (q (w 0x12f40d284be80b3 0x9c134853104b2 0x16ac2cb82aa8163 0xf34296853704d2) (w 0x75c1fa8959078a 0x2c641084f30162 0x114c43c80690435 0x17fc31085e3050a))) (q (q (w 0x22a034c4190c2a 0x22e27980b10356 0x18c404580af00d1 0x53c0a681471042) (w 0x1dc1a78059028a 0x1c202cc643000e 0x34431884191366 0x263408880af0172)) (q (w 0xbc43b7406980c6 0x114c1f08071093a 0x106430a85ff0bc6 0x4e4318810f015e) (w 0x1a40a2814d028e 0x18c1a784b513d6 0x16400380770c86 0x16c32140078152)))))))))) (q (q (q (q (q (w 0x190a02cc007069e 0x14bc36d4069889a 0xf3422c882680e3 0x35a045c3590782) (w 0x246c31040a98276 0x221c30a835b0163 0x32e003863b00b2 0x33603180dd021d)) (q (w 0x1852065c0070196 0x35e2aa8941042a 0x3344a285ff0162 0x1c02c80770196) (w 0x8a40f485168163 0xdac1e684e3070e 0x15b42dc836d12fe 0x1541de8477138e))) (q (q (w 0x3740a788a3068e 0x18541ad862108e2 0x2cc05d848f0152 0x1dfa02ac63b0172) (w 0x22f414782b5133a 0x1992054c17504de 0x155404580a907f2 0x62c46082310c42)) (q (w 0x4f426f85e302ea 0xd3c31d805500c6 0x17fc05980bb00ee 0x16400380b10172) (w 0x228c038889080ab 0x35c31086e101ba 0x188411888c080e3 0xf342b7845b1046)))) (q (q (q (w 0x18c09e87810782 0x114c02a832b00e2 0x1dc05880b90bfe 0x1e31f800700b2) (w 0x17ca004c2070011 0x208430a4007800e 0x166002864280ab 0x1430b40718c62)) (q (w 0x15403840778c1a 0xa1400e828c8117 0x760d784d7049e 0x344303802b0d49) (w 0x6bc089810d0096 0x2a61d086208057 0x1c31d801d0c6e 0x19aa058c6310116))) (q (q (w 0xac2f1845b07e6 0xd52015c4191302 0x5d418985e300be 0xac05788790802) (w 0xa7410f81cb064a 0x20a446c814f08a6 0xd3c20c8621094a 0x1c31d801d04de)) (q (w 0x1c4318808b0162 0x18540d784cc8057 0x178a02fc63b034e 0xa142ff80870966) (w 0x1882043c24f0142 0x18dc336808710be 0x1c31d84d700be 0x135c264405f8056))))) (q (q (q (q (w 0x1932045c63b0a02 0x22c30a8025064a 0x9631d84d70c86 0x18dc024c7c70091) (w 0x17c3218501004a 0xac201863b09ae 0x1652012c007069e 0x2b44d0810704e2)) (q (w 0x143430a83e3016e 0x1b3c0c580df000e 0xae01280631182 0xac13786c30131) (w 0x2632015c0250c6e 0x13a40a2817705aa 0x26202fc95d0c42 0x154137805f029e))) (q (q (w 0x9400386310056 0xe541d2402b80e2 0x14ec28680dd0e1a 0x15601580070806) (w 0xd3c30a80e30565 0x1dec33c866680bf 0x22e13786430a1a 0x9bc04581690131)) (q (w 0x18ec012800700be 0x199a02fc02b00aa 0x253430a88bd056a 0x26d404540998a1a) (w 0x190c02f86370132 0x94015863b00aa 0x1431c4025800e 0xef43bb402b8c5a)))) (q (w 0x17fc06980b90226 0x15623681510136 0xdec3b786690e99 0xa1402a812f00e6) (w 0x1c318861510e2 0x205421f81511422 0x18841a7882113c6 0x558c6e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119989651155929180966141993),(1,220453289377796),(2,2089175),(3,16107372617),(4,314467902511859062203182424084),(7,508960089106210821),(9,1459222908949004297),(11,65289115531151080688779397),(12,9408695218151759618070),(13,15101255881),(14,8892371093252379959336),(15,1013416031312650393),(16,6577070125),(17,1040449723704746024),(18,83569729413145),(19,38387453344724606742003740),(20,12214345750),(21,123153758814294),(23,279801652587471656092359426080),(25,56626996518919),(27,2693467853333480022036),(28,88859848212345678522023959),(30,4462645158126474192002722259148940),(31,118761685328007),(32,77076990863167796548935812),(33,69823399006939383589814312),(34,532369833236489066562816639009),(35,544759511675764097785913286697),(36,631422266597870862814320181448),(39,504438346328907805),(40,18777414461665141047043154486084558865),(42,554643081466856063490096168985),(43,22542136057861),(44,1761406),(45,109959686529111),(46,22541666271249),(50,21762140573662811898560516),(52,9371409908039726587929),(53,84122438541352),(55,8892235973168259457064),(56,1032278),(58,7969898772229010792529),(59,100064014549046),(61,1013416031312281672),(62,84122371432488),(64,70125113998062017532010536),(65,110511187370024),(66,7379346223155702169641),(67,72846082535909915369996313),(68,225205272552120326),(71,12886392988),(72,10469695513),(73,1148541613528064153),(75,18777313066953421937479982829738803204),(78,84122639867944),(79,631422266376505409436705161256),(81,1080917243191697440),(82,1365185175439756402694),(83,3505268729207736336405),(84,12885942369),(85,64987179102553213584441489),(94,56628540178473),(95,1033125766064871882756),(96,65288783381671362860073000),(97,1040432129505411112),(98,8892303533760947888168),(99,7969700589106730508421),(103,68010010322570479605555240),(106,2271788349465137299205109686861832),(109,6789226060328819474483),(112,68010047175525680622477352),(115,572013780679335944),(116,51682885427219),(118,436862909226819591),(119,51682885427238),(120,30831187460376647054983172),(123,65289927228437014676447367),(126,53332152623124),(127,391851654716334102),(128,9408924972109151002664),(129,7416460413524929355912),(138,77380661380287484403064977),(143,34155106171428982862757916),(145,69822218365786768201179268),(146,986374640124461203),(147,62127306252305),(148,29319919532424863485788188),(149,69822218280196380820168744),(150,65288783485251955064897576),(153,1148541613528064160),(159,3800421137436625084476),(164,4362469405),(170,1148524020670799912),(172,15944596463624),(173,4362313753),(175,35736879603729),(176,436900845800628241),(181,436884902009708561),(192,9408884439712907468966),(193,824242854582886440),(196,8892344063958034096168),(198,188187741712838252591656878086),(201,9408852900220924797073),(202,3579091738147883843612),(205,56630687752233),(206,30239925542919),(207,534847527736942039470343110802),(208,463893304023654407),(209,499956190064197679),(212,10847144917141448687657),(214,12684927108),(215,127005875298344),(216,127004801294376),(217,572024230469443663),(218,628943363319131683373202464808),(219,77380661150554418940813334),(220,105565532897321),(221,35737819226116),(222,247720521909903366),(226,69521167556555819269013545),(232,8560118009300832550952),(236,2361457992901016780828),(237,534855083855360523979652628534),(239,7969961783588983463991),(240,69822255308792517060386856),(242,59926403948552),(257,459420492668264488),(258,9408924972107942797352),(259,69825900978223),(263,123708817088660),(264,8855301951524280041616),(267,33853465129440271045009424),(268,9445881510652964077758),(276,217707664891948),(278,968384433085423656),(286,70126184003803229971349637),(287,9445602261634724896913),(291,72845750562080487002808360),(295,132504104607784),(297,572013781887410217),(298,8523538487),(312,33539064520726),(316,120960775061545),(322,106115288719400),(324,101717107744808),(325,106115288473640),(327,101717040627753),(331,5192925804921088642669636710768680),(339,292758717542432797),(349,1819524076029878304),(354,7969961819875551797288),(366,9445818456959310045329),(368,1148519072331563174),(369,53332421566486),(379,1153061707440529568),(380,69825498677277),(383,62125829890084),(392,77379554359467530467352616),(396,88859848194340627136561192),(400,123709689569481),(409,3800466180030907809817),(410,98532140280550388478361672),(411,18777414486429080837552919812327391236),(412,62127574745129),(416,1044962120633344135),(429,1148544911525994536),(433,70125630542932577147363368),(434,1157548813655220406),(438,224306412503116),(447,8486470657789723353222),(452,114912388489348),(457,990910678700294285),(460,20937612838337926415639070233078210578),(461,121502477852733),(462,56630687965263),(464,8523620417),(473,436896997912944672),(474,7969961819877565210759),(475,118761685901462),(477,534852666298923245296348700805),(485,436891499951816733),(489,436889300593090577),(491,131956429471888),(492,33853465129440271045066768),(493,70126220946838673564442760),(494,98834371735454046510235724),(500,9445818456959042035872),(502,1013431975439212689),(509,51682885181459),(510,1801492083522560018),(514,572017632325853206),(520,8265109703064537784416),(527,35893050559495166667089888725214396432),(539,1040450275608043655),(540,1144037465621504206),(541,69821590910737396858986569),(542,1842020079102066713),(554,123708548292741),(555,7564011834922329342097),(558,9445881507354026573984),(565,62128917176352),(567,69825095983126),(568,6107619353),(570,21103969164386584862844757377819353132),(572,972890782699856005),(578,77380661380305078804144288),(581,1819489987746668576),(582,1040449724912705671),(585,9445818456959444590745),(589,508929300297293832),(592,53882311630898),(593,139653413257257),(594,10470228033),(598,572019281391763492),(600,34155770371318572567085092),(603,4501505510174121058354),(609,38085295852451925217255449),(611,27490542362629),(614,70126220757660545743331415),(615,1044962120432017448),(619,132506789404712),(620,128108608430120),(621,132506789158952),(626,132504104607752),(627,77380144655275139320225945),(630,8523620411),(631,4362559508),(637,572024229798355023),(642,224308895670348),(645,391854953855418409),(647,1040449724912705683),(648,279807697290302658488111005712),(654,4161200135),(655,9445818464106941382860),(657,5838954551),(658,14610109570293113913372),(661,572013783363952705),(676,1013416031312617512),(688,299484376103190149575042367641388985761798),(689,5756032722676344234012),(690,216055712751622),(691,218254266122244),(692,72845197092194933309243432),(693,2416123923),(694,222652312633348),(695,255044061059634071797563203609),(696,3221561382),(698,56629211291680),(699,3318043),(701,3252519),(704,216057927548972),(706,217707194990636),(707,436896997912944648),(708,222105241501740),(709,224854020571180),(710,508960089374433305),(716,7248093204),(717,123708212748441),(718,3252549),(719,3318085),(723,33551454954395203388096516),(724,418884248603820060),(727,1013420430030463129),(728,100615582834820),(729,5839003703),(731,4563894313),(733,569517707998534876020811677844),(735,10469515325),(736,4132561614353581309996),(740,8523364146484884848772),(741,2213816478618603274244),(743,47833118335026),(744,4026982420),(747,633902378027517761154663850016),(755,833201119059836952),(769,8301940157310250983464),(770,14610114074992386973713),(787,70125113953016125653721128),(793,1144031959606591520),(803,463922444504809545),(806,53332152991769),(807,69826572197905),(808,463922444504735766),(811,69825297047577),(812,51682885394454),(813,4161200150),(814,5838979127),(817,33854018585810625662386222),(819,1153061708514517182),(821,8302034751047790207121),(822,12214853719),(823,1013396238090027017),(824,3691282452),(825,3320765255823988736044),(826,4026867732),(827,7969862735186661417107),(828,140200550858806),(830,8301904129062719234088),(831,16040648807),(833,1148550411634352311),(834,5152286703870708502852660320436361),(835,70124818809614544049045544),(836,999920078253432979),(837,8254685204),(838,572008835561537558),(840,7969822202790015082632),(842,436899197473005597),(845,4026982436),(847,4161200166),(848,6577225769),(853,4685909891719534927897),(855,508960090515251217),(857,436871705521209361),(858,328801260268757017),(859,508960089374457885),(863,62126769381414),(864,69825297104947),(865,10201341985),(868,3691298838),(873,40134926188569),(884,572013783363952665),(886,495452589698629654),(890,972895730301067411),(894,109413756493959),(895,55617339782617703767531593),(896,69823350833169),(897,1013428677172691077),(902,17047404639),(903,7969822190145161576581),(904,118757188673605),(905,990910675546087557),(906,77380144655277889710121120),(907,140202833862860),(911,508946894631018513),(912,905324690440110213),(917,101167352037439),(919,131951059410985),(920,72846304040972138493558920),(921,12214525975),(922,35737349390365),(924,29622003345804342560407588),(926,508942496181780497),(928,4026941481),(931,31131979875570177766735876),(934,69825498669118),(935,1837530776884428881),(936,62129789739085),(937,572010485097168925),(938,4362584093),(939,69826371133495),(942,391843407506776071),(943,8523595835),(945,594278925824170941534547869856),(949,2804229396311583113222),(951,118209782145156),(952,7248601124),(953,463924644199129120),(955,119688342051743856322674717),(956,4132561606655657517102),(957,141295700803648),(960,360328107062009881),(965,127008023060630),(967,35737349513248),(968,69826370846779),(970,1148550411634352305),(978,6912770084),(980,127008492937417),(983,17046446175),(984,1824027674583752780),(995,1148550411701723343),(1008,122060220588185),(1013,8486475169636828758150),(1014,7969822190145161560199),(1016,53332153073729),(1022,1148550411634614491),(1026,53328260309014),(1027,436884899660742676),(1029,990910678767476869),(1033,53332488675393),(1034,69825498677273),(1038,35738288988177),(1040,8523276313),(1043,9445746397715199426717),(1044,69823350931481),(1047,69823350890518),(1049,508960088569225245),(1050,436884902144081949),(1056,65289410679070554162667655),(1058,91816133935174),(1059,139653010940109),(1060,8523358237),(1061,30829748465705265861550086),(1069,69824827367446),(1071,69824827367449),(1073,3288702996),(1080,109960827248721),(1081,9445818456959310438560),(1083,1040449724912705686),(1084,66498889973067737440952468),(1087,6912770089),(1088,1459226207484157956),(1089,3355607045),(1090,463918595274121235),(1091,3763527634443584086036),(1092,14362337335),(1093,14832746653),(1094,1085491218744877213),(1096,463918595878494230),(1098,8301904129062719357064),(1099,508960090515644445),(1102,1040455223679312073),(1104,69826371051545),(1105,47833118089224),(1106,53332622811168),(1107,572008833883799572),(1108,30829305680793252013326340),(1111,3355779092),(1113,4362485805),(1116,120959769190533),(1118,47832917008409),(1119,69824827506713),(1129,40135395975185),(1131,51682885550135),(1132,69823350833177),(1137,328789163828871193),(1141,572010485164728400),(1143,4169455102501000265774),(1146,105011884073051),(1148,572013783632502857),(1150,17531453724441157293981700),(1155,391843405828792327),(1162,436884902143926289),(1163,122060220342422),(1165,47833118089236),(1168,391858250309730311),(1169,35736879603732),(1170,1148524020133732502),(1171,106115691372716),(1173,10635061336880098451915125417677307910),(1177,69825297096763),(1178,65289115526649130328965268),(1179,14905261978521734291492),(1183,222105711386670),(1184,77380660758732454326886425),(1185,27203708975713965157236780),(1186,5838708761),(1190,141304358772848),(1192,689133765914558518),(1194,508942494168490001),(1198,141303419248704),(1199,162184005533772),(1201,8117540282115323756676),(1207,391835709717291015),(1209,508960090381033489),(1212,55617339782623201728381015),(1218,13221290025),(1224,8117414157133615865989),(1226,10268876934),(1227,16949563708181030193928527322701692967),(1228,328798509677707281),(1232,4026982441),(1233,255042852133805447218811084818),(1239,3579060193706555678737),(1240,864791194482745398),(1244,4381498181901044901968909090046006),(1249,436899197472735261),(1250,15053052124237509427229),(1251,224851805773830),(1252,3800421132488487018521),(1257,572019281593229374),(1259,17593863946245),(1262,51133398310982),(1264,7247921157),(1265,69825498578969),(1266,8523276310),(1269,56628540153881),(1278,12818243606),(1281,69825498374169),(1284,572019281593180189),(1288,53331616145440),(1289,218254736023556),(1291,84122438606985),(1293,69823350775825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2502709,get4 s2502709 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2502709 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x208402fc0870c29 0x1c43108055000e 0x53c00488d880ab 0x15b2004c02500aa) (w 0xbb2039c5890066 0xa7c039820705a6 0x2cc05d814f1052 0x21c1518828810f)) (q (w 0x2601280550012 0x1c202ac4190725 0x17c31040098012 0xcac326405f8c6e) (w 0x17c4a08068810f 0x21c261850d0ef6 0xe6202fc6e90a1a 0x14bc1fc83a90346))) (q (q (w 0xcac32888910dda 0x17c0044069910a 0x238a004c025000e 0xda02fc18710c6) (w 0x24012805f13d6 0x39c2768072806f 0x1d1c06a405f80c6 0x14fc1fe8534810f)) (q (w 0x8e40e084bb0972 0xcbc2b280030b1e 0x39c043853904b2 0x22e03180bb0166) (w 0x1e0424889330e81 0x59c04382590116 0x39c05980bb00be 0xff425b405f80c6)))) (q (q (q (w 0xc165875f0f22 0xe29c8259065e 0x3643af89c70a09 0xc3c086b506f2) (w 0x2cc05d811100e6 0x1b4a001c06301ce 0x1ce05980bb0e8e 0x11ec3c082170d69)) (q (w 0x5343af808b08e6 0x1cc286805f0006 0x61c0f287708007 0x20a2001c0630006) (w 0x89c471405f853e 0xc02f8073030e 0x94003803700e2 0x209c2ff40038012))) (q (q (w 0x5640a2816512ba 0xdb41ec843d0c6e 0x18c28688f908ca 0xde42b7845b0782) (w 0xcac3c0839d1392 0xdc06e8068806f 0x9400480030a1a 0x19c2001c5f3000e)) (q (w 0x145a003c5d103da 0x9a2004c8ef0e9e 0x2712012c2590542 0x942c585890f62) (w 0x9605c815d0b1a 0x172c0a880d90219 0x940ec826d0322 0x25202fc4ed006f))))) (q (q (q (q (w 0x1340768385006a 0x2411b816712e6 0x163c2c586730e9e 0xb40a140098b02) (w 0x205406c8111086a 0x15b4004845f02a2 0x2cc27680098b12 0xd627b805f0176)) (q (w 0xde1348259006d 0x25cc11b84ab0a25 0x29c2d485910a6a 0x99c29f845f0f62) (w 0x1d4400482590a72 0x9c01b80b30176 0xa542884009804a 0xf1c4e981b30d5e))) (q (q (w 0x2601a800908d2 0x2784360847311dd 0xb408840259106 0x18da013ca130282) (w 0xb631886290036 0x18ea004c0030012 0x151422d86290f52 0x2427c82d30c62)) (q (w 0xf6a004c0710006 0x9450940358642 0x13dc277810d058e 0x443454025829e) (w 0x44c1638a130a82 0x1614012814f021a 0x11cc090401189de 0x9942c284ad004e)))) (q (q (q (w 0x15b441482c7053e 0x2cc0ad82bb0aee 0x1c40a780110176 0x8940a7878e8023) (w 0x1852004c0090022 0x1ea400e845b0cae 0x18fc31486310c42 0x1c4004863b0006)) (q (w 0xc1d0802c8013 0x1432040098012 0x2403840118c5e 0x9540da86148013) (w 0x100c31d853b0c42 0x3fc088401d90be 0x9645489070076 0x2ec05986c90412))) (q (q (w 0x2444380e3117a 0x9c1ad8614804f 0x18ec00e86430c42 0xfb431b40278012) (w 0x5940b4845b0bc6 0x241c01d81110816 0x2cc36482bd1152 0x221c07188bd0176)) (q (w 0x652016c15b0bfe 0x18fc238846708d6 0x2a01bc16902b6 0xdd423f86890682) (w 0x246c057820f0302 0xdc31b845308aa 0xb430a81af0202 0x190c013815b0bfe)))))) (q (q (q (q (q (w 0x18ec31484d9003a 0x1c2004c0030012 0x1852013c4031042 0x136419e8027099e) (w 0xb6001863b0c52 0x2ec05980250d91 0x75444380e3117a 0xbfc45940258c62)) (q (w 0x1884080863f031e 0x190c012861506b6 0x18ec3148631003a 0x260018009005a) (w 0x1acc4f180750bc5 0x106c068876f0c6e 0x1c419e878b0036 0x18ec01386150806))) (q (q (w 0x7600480030c52 0x1aac26385a70809 0xfec12b875d01c6 0x3f4318402588ca) (w 0x11c42358128804f 0xb631886c30c66 0x125445285bd088d 0x42408589c708de)) (q (w 0x65c0c581bf00a6 0xb431f84d5099a 0x9430a80270172 0x18ec314800908ca) (w 0x14ec00e86310006 0x13dc29784b0804b 0x1d7c0c5868d041a 0x11c406e88a1117e)))) (q (q (q (w 0x222430a807b0e1a 0x2431080250c6e 0x14ec00e86310006 0x9600e863110be) (w 0xc2a016c337023d 0xa74138802d0ef6 0x6642ff81731342 0xb8c40282b50bc6)) (q (w 0x26bc14784c70d92 0x95c3ae80e3117a 0x18c4001800904de 0xb63108025003a) (w 0x11c423388a5012d 0x9c05d80b30d86 0x9e00e86310012 0x185401386830c7d))) (q (q (w 0x94321863b005a 0x5dc04840278c42 0x18dc016c55505ee 0xc3148621004e) (w 0x94321801d0c62 0x2cc15188fc804f 0x201c4d086c9056e 0x5a402b80e3117a)) (q (w 0x6a41738936806f 0x15ac2b6857d0916 0x25bc02b80370316 0x74318800902d2) (w 0x1c5c1f64037804e 0x17405785e3041e 0xdc31b80dd1236 0x190c013815b0bfe))))) (q (q (q (q (w 0x743148631004a 0x12ba004c0030012 0x9942cf87a51102 0xa0200ec4a9127e) (w 0x34420a8325108a 0x1dbc06d4025900a 0x65421f84a11016 0x1b0c3b987af102a)) (q (w 0x185414280250bfe 0x14ec31084a91406 0xc314841b0012 0x1de41ee8334804b) (w 0x22bc296825909f6 0xe040c6876b040e 0x21fc0d0856b0ee2 0x100c1d080250316))) (q (q (w 0xcca012c0090006 0x18c423280278d86 0x18c2012c009004a 0x18dc314801b128a) (w 0x18fc27988a0806f 0x188401b85ff111a 0x18dc314801b0c62 0x18a400d863110be)) (q (w 0x9400180090c6e 0x1c42338026804b 0x1882013c009004a 0xbaa016c637005a) (w 0x742b380650c0a 0x275c05980330aea 0x374451814f1236 0xc3148027005a)))) (q (q (q (w 0x2401280710c86 0x2bc4c28400803b 0x109425284531236 0x740138637005a) (w 0x18a401280710c86 0x18aa001c0030012 0x125a004c625000a 0x197200ec463073a)) (q (w 0x9623380ef132e 0x2a001c0030be5 0x3d407c806b002e 0x140402440178182) (w 0xc440d68296804f 0xb612785570cfa 0x114c2b040338516 0x3ac072875502e2))) (q (q (w 0x1854014808f0582 0x10840828437132a 0xd2014c2e50006 0xa01ac08309b2) (w 0x227401a40378046 0xc31d80370052 0xa2c00b40298c62 0x3440678118802f)) (q (w 0x5f414582d10cb6 0xa421086150c42 0x18ec31880370006 0x1044001402980e2) (w 0xa60148636806b 0x216a00bc0170005 0xc30a80c301a2 0x152431040378052))))))) (q (q (q (q (q (q (w 0x12600186370077 0x18dc024802d0c11 0xc08285e70a76 0x184c2a4861e805b) (w 0xdc0018637005a 0xde12a8028805b 0xb2019c0330005 0x193c2f1402d806e)) (q (w 0x109c30a828901c2 0xa412a80030c6e 0x7cc108827c806f 0x1524070862703a2) (w 0x13640418427035e 0x26540d886868093 0x124304867d112a 0x179c02d808309b2))) (q (q (w 0x14340018637020a 0xb4014803704aa 0xc1028642805b 0xfa40a285d6806f) (w 0x154428087c706ea 0x135c01b86170ffa 0x16cc31f8003084e 0x1260148637005a)) (q (w 0x178c0a9872b0e79 0x109c14481af01c2 0x16fc2e8404d8006 0x14e00180af0192) (w 0x12402685b30c29 0xec024c0290c6e 0xee30a80030c6e 0x188c19d87fd06e9)))) (q (q (q (w 0x20c0c48731018a 0xcc311404d884e 0xc26b804d004e 0x24c31040278806) (w 0xc2a019c0030c6e 0xa2c0be831102aa 0xb34028404d8aaa 0x18a432d86c90a46)) (q (w 0x1f40c780d10bc6 0x1a6c05788950232 0xa2c026829d0ba2 0xcc31f862102fa) (w 0x12401d80270c86 0xc31b802d084e 0x27408e40278052 0x18ea014c0030232))) (q (q (w 0xc7c2e44027804e 0x136419e848d06c6 0xce001802d8c62 0xa2407d80430235) (w 0xa9401787548077 0x1264230843b0b52 0x6bc0ab8a11092e 0x2401b801107a2)) (q (w 0x9c01983a100ee 0x28c3144009896a 0x185401b815708ce 0x4600484b5004e) (w 0x44232812b0c29 0x2425a80270006 0xbbc44585be8013 0x190c10f88b90302))))) (q (q (q (q (w 0xa040e881450b62 0x185414481af0d22 0x136400180830852 0x12d401383a10012) (w 0x12d410180268013 0x29413440098012 0x46001810504ce 0x5bc318841d002d)) (q (w 0x5407840178006 0x9c12b826704d2 0x3c200ac629096a 0x27f2007c027001e) (w 0x1dec3ca83090e66 0x5414e800f0c7e 0x18a432184b504de 0x2400186210516))) (q (q (w 0x119c2b1400f80e2 0x56001816f02f2 0x9601382570049 0x92017c09f0c85) (w 0xf5a012c2a90542 0x9413381850102 0xa2c01781030bfe 0x3c04184d90c42)) (q (w 0xc12b80710806 0x2425a8027091e 0x18541ad8620801f 0x3e00780090c86) (w 0x78430a402584aa 0x41423280250bce 0x2425a80270006 0x243104025801e)))) (q (q (q (w 0x9400b85fe805f 0x943184017805e 0xde10586628067 0x1a7c3a684431422) (w 0xb443ab82f90296 0x10e28680270c4a 0xb443ab80370d3d 0x1d4c3148a110796)) (q (w 0x9c16280450a1a 0x4bc001828b083a 0x9401780170086 0x18fa017c4b5001e) (w 0x9c01786291412 0xb400b800f096a 0x1822007c0250006 0x185200bc61b0046))) (q (q (w 0x107416289950076 0x9400780170066 0x1882004c0030012 0x2431d400f8b66) (w 0x8e23388d6802f 0x9600b86290656 0x18a432d82b5036d 0xa406883650c86)) (q (w 0x9c31b817d084e 0xc007828b004a 0x190a012c63104de 0x9431b817d0266) (w 0x268a013c00f0006 0x52c07489c3114a 0x9c2ff84670046 0x3c1458103002e)))))) (q (q (q (q (q (w 0xc012808304ae 0x60c014400f8c62 0x257a00bc0030d22 0xc6445289dd0766) (w 0xcac233881302ae 0x15ec01c81b68047 0xad42978229129a 0x1d5409f822b046a)) (q (w 0x5c42ff85bf0292 0x109c07080170bc6 0xa2419580230c6e 0x185431086430c52) (w 0x3c00480030c76 0x964ca811a8047 0x10a411e85b10259 0xf5a013c2890106))) (q (q (w 0x250a014c00302da 0x1cd441a86b70042 0xa42ff85bf0d2a 0x15d4254848f003a) (w 0x18fc004863b028a 0x17fc4aa85e2803b 0x7431b860301c2 0x51401384db0c7e)) (q (w 0x188430a8289002e 0x2400180230852 0x24940014021801e 0x18a433c801901a2) (w 0x2431d86150c86 0x6601082e5001e 0x5e401384db07ad 0x10a430a8549002e)))) (q (q (q (w 0xc010828b0032 0x3e318800f0012 0x16c401240198cda 0x8626d806f047a) (w 0x2431d852b001d 0x91c33f851e8047 0x15741e084db018a 0x123c2328497003a)) (q (w 0x2431d800f0a76 0x18a42148017028a 0x6414486210046 0x21242ff40178006) (w 0x5c31b8603003b 0xc31080230c52 0x8200bc019001e 0x1bfc31484290106))) (q (q (w 0x18dc23289790c7e 0xa2431d80170a92 0x3c00480030032 0x5e02c800f8c62) (w 0x5c443c40198152 0x6c02985ff0736 0x1474008829d0c6e 0x95c1608849105e)) (q (w 0x18540078003083a 0x4600b80190c42 0x1a7c31f81970ad1 0x108c14582d103be) (w 0x18ec0018083001e 0x3443f540178012 0x95c00482d104e6 0xc007841d058a))))) (q (q (q (q (w 0x3c02c8011002e 0x8b400140118c2a 0x105200bc00f0022 0x2420e837f0dfa) (w 0xc00880fb0512 0x17e2004c017001e 0x17ea007c61d1092 0x242fa85f704a6)) (q (w 0xa9402789b08023 0x32400886750012 0x5e05780090006 0x5c00888330c41) (w 0x240dc811b0192 0x1c05e40118006 0x100c008863d00ee 0x6e408d80af000a))) (q (q (w 0x1e3c580030012 0x4600480050945 0x22e41b083b10871 0x4419e87a9063e) (w 0x1c07a80f90016 0x42003c0050006 0x1b400580030a1e 0x1e001800700f2)) (q (w 0x94c01a878b0c69 0x1c307802b0c3a 0xd52003c0090806 0x12c0a284950e22) (w 0x46c08c845b064a 0x10dc4ca8917082a 0x3444f240178006 0x182430c80170033)))) (q (q (q (w 0x4400481b90742 0x10740028643000e 0x2aa003c0030c6e 0x3c40e85df0192) (w 0xc00380fb058e 0x5e054861d0012 0x1bd4092834306e9 0x19c209800b108e)) (q (w 0x31c00281170b76 0x324001816d01f6 0xb1c007881d0bbe 0x187400480070006) (w 0x107402c80a9002e 0x286c20f40078006 0x3e0048003105e 0x3400781bb00ed))) (q (q (w 0x1fb406880f50016 0x100c00481b90232 0x1c0b8812f0842 0xf4042400d8006) (w 0xedc02a87130712 0x6c229859b007e 0x5c421081170012 0x3400180fb0006)) (q (w 0x7400180c9000e 0x360af8008800f 0x1e201800700e1 0x95c0ce818b0379) (w 0x143c0e2400f8012 0x2400180790016 0x1e0038620802f 0xc32d80d110ed)))))))) (q (q (q (q (q (q (w 0x1c430a801105a2 0x5c0ed401b8806 0x9bc21183b50e42 0xc07d8007050e) (w 0x1a1408b40178036 0x10dc4ca83b7122e 0x3c2ff401b883a 0x5c003801b02de)) (q (w 0x6e0018011000a 0x3c04280470bfd 0xdd408b870308a2 0x245c00d847d02fa) (w 0x26540048017076e 0xc20e8011086e 0x100c0388019000e 0x1c4c08d400f8c2a))) (q (q (w 0x211c21c899512c6 0x10743f083b5076e 0x5c00280fb050e 0x16003800f0006) (w 0x108408c80f71329 0x1c143800502fa 0x16001800f01f6 0x95c00285cf0c61)) (q (w 0x24aa003c6150c42 0x62c34d86710112 0x148c23382cd01d2 0x2400181050cba) (w 0x140ce863104ae 0x1c17282570012 0x14444400f8c2a 0x64c09385e28023)))) (q (q (q (w 0x18ec33382190c7e 0x2432e819b056a 0x4cc31485550c2a 0x44321800302fa) (w 0x1c00786370c62 0x2fa003c0050c2a 0x14cc12d83171242 0x62c3a085b704da)) (q (w 0x3e0048003020a 0x11e2008c0050c61 0x190a00bc31f0776 0x167400940198742) (w 0x82401885851096 0x15c40e182a3053e 0x8bc0b589151332 0x240c5800704de))) (q (q (w 0x3cc00b89508027 0x9bc214807f022e 0x18da00bc16d0192 0x48c26940198032) (w 0x191c19285030c76 0xfe44ee808d06ea 0x264409b8135085a 0x55c508843f032a)) (q (w 0x32422b881308ce 0x3c14e801902da 0x4c2f180170c52 0x442ff80030c6e) (w 0x1c043214013800e 0x5c431f8873129a 0x2411784530006 0x18a40c589988033))))) (q (q (q (q (w 0x6600485e30032 0xa8c294852f08e9 0x190c13c86a110fe 0x19ac314894d08b6) (w 0x641f9801705ba 0x166c22984270626 0x24003863f0026 0x4e00185ff0022)) (q (w 0x66002850d07ad 0x5c31483d10fe1 0x1c00186370032 0x19bc24d40198022) (w 0xc22a818b0b62 0x6e2ff80070012 0x2400d871f0c51 0x17fc001859b0626))) (q (q (w 0x115c4c883228037 0x178c00b8279053a 0x166c22984270036 0x324009801902e2) (w 0x2400380030bfe 0xfa422e83748027 0x26e200bc551090a 0x5bc21489350cee)) (q (w 0x9bc3108629050e 0x6600380030192 0x23ac2d488f5060d 0xc542c384e5053a) (w 0xf4c030800f0ef6 0x21c4143801509ce 0xc310863f0bc6 0xd3c0048011000e)))) (q (q (q (w 0x188200ac0130032 0x78c292401b8026 0x24cc18389270002 0x3c23286ff053a) (w 0x9bc31f877b04a2 0x640b680110012 0xa1c00a823f0026 0xb8200ac0070006)) (q (w 0x5400d401d832e 0x234c2f140158c6e 0x143400dc0090e5e 0x92400e85708043) (w 0x156414e8763043e 0x1884143823f001e 0x5b40088009000e 0x143400c80210006))) (q (q (w 0x2a007c013002a 0x19dc348884100f2 0x17fa005c429050e 0x7c310400f801e) (w 0x4c00780070006 0x96439c400f8bfe 0x142c3a083690a62 0x58c39a82210316)) (q (w 0x3c0048695054a 0x17042cc40138022 0xf2428582a90262 0x125424b88a50882) (w 0x5140bc85e308ce 0xc31086290016 0x440078009000e 0x5e41eb40158026)))))) (q (q (q (q (w 0x1c31086290016 0x18dc00a850d0026 0x1d02002c003000a 0xecc110867304b2) (w 0x58c39a83cb054e 0x3c0048695054a 0x2e00280110c6e 0x119c00840138c42)) (q (w 0x43bb40158c6e 0x24003826f0296 0x452000c6ff0022 0x431f86430ef6) (w 0x3c00a81610bc6 0x2c00280110c6e 0xc0038013050e 0x18dc44b800e8003))) (q (q (w 0x4423380050002 0x212432140018c6e 0x178c0bd8005802e 0x18a431f800d07de) (w 0xc213800f0c42 0x2e000800700f6 0x70c01880b50ed5 0x1afc49185b70672)) (q (w 0x240c582a50462 0x4c2d786208027 0x3c00380030c52 0x12005c00b0002) (w 0x342f1817b07e6 0xc0008427001e 0x2bc15a88a6800b 0x1c1438935033e)))) (q (q (q (w 0x104321400d8006 0x19dc143870f001a 0x4213800702fa 0x19643a0400d8006) (w 0x116c14e800d01a2 0xa1c0be84930e2a 0x18fc002862112ba 0xc0008009000e)) (q (w 0x8c40a440058022 0x26002800f0012 0x1a4433b8a170035 0x24310828702fa) (w 0xc0008427000e 0x2850d0016 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h62 h64 h79 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3979 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u50 := (R (R (R Z4146 u62 62) u114 114) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2502709 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R u106 (R Z2165 u105 105) 106),Z3960⟩,⟨Z186,(R (R Z1391 u89 89) u123 123),Z2413,Z186⟩,⟨(R Z559 u79 79),Z1649,Z2837,(R Z559 u79 79)⟩,⟨(R Z824 u79 79),(R u37 Z1911 37),Z3517,(R Z824 u79 79)⟩⟩,⟨⟨(R u65 Z66 65),Z1187,Z2256,(R (R Z4077 u62 62) u126 126)⟩,⟨Z405,(R u26 Z1506 26),Z2484,Z405⟩,⟨(R Z643 u5 5),(R u106 Z1756 106),Z2907,(R Z643 u5 5)⟩,⟨Z946,(R u37 Z1961 37),Z3641,Z946⟩⟩,⟨⟨(R u65 Z117 65),Z1217,Z2333,Z4164⟩,⟨Z486,Z1560,(R (R (R Z2618 u52 52) u59 59) u179 179),Z486⟩,⟨(R (R u15 Z745 15) u143 143),Z1801,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R u15 Z745 15) u143 143)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2011,Z3810,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z160,(R u26 Z1294 26),(R u15 Z2386 15),Z160⟩,⟨Z521,Z1597,Z2753,Z521⟩,⟨Z792,Z1866,Z3317,Z792⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,Z3914,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1140 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4050⟩,⟨Z285,Z1428,Z2425,Z285⟩,⟨Z567,Z1654,(R Z2855 u117 117),Z567⟩,⟨(R u26 Z897 26),(R u101 Z1932 101),Z3524,(R u26 Z897 26)⟩⟩,⟨⟨Z87,Z1195,(R u106 Z2264 106),(R (R Z4112 u62 62) u126 126)⟩,⟨(R u65 Z434 65),(R u26 Z1517 26),(R u57 (R u50 Z2490 50) 57),(R u65 Z434 65)⟩,⟨(R (R Z666 u69 69) u79 79),Z1771,(R u57 Z2923 57),(R (R Z666 u69 69) u79 79)⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),Z3661,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),Z1222,(R (R Z2355 u42 42) u62 62),(R u65 Z130 65)⟩,⟨(R u106 Z498 106),(R u15 Z1565 15),(R (R Z2641 u113 113) u123 123),(R u106 Z498 106)⟩,⟨(R u15 Z780 15),(R Z1814 u97 97),(R (R Z3259 u123 123) u125 125),(R u15 Z780 15)⟩,⟨Z1036,Z2020,Z3821,Z1036⟩⟩,⟨⟨Z173,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2390,Z173⟩,⟨Z528,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2777 u53 53) u62 62),Z528⟩,⟨Z796,(R u37 Z1873 37),Z3322,Z796⟩,⟨(R u21 Z1079 21),Z2051,Z3924,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),(R Z2218 u105 105),Z4058⟩,⟨(R (R Z347 u69 69) u79 79),(R u21 Z1449 21),Z2444,(R (R Z347 u69 69) u79 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1658,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u50 (R u26 Z903 26) 50),(R u101 Z1936 101),Z3550,(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨(R u1 Z91 1),Z1200,(R u37 Z2281 37),(R (R Z4131 u62 62) u126 126)⟩,⟨Z460,(R (R Z1548 u90 90) u126 126),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z460⟩,⟨Z690,Z1782,(R u57 Z2927 57),Z690⟩,⟨Z972,(R u101 Z1986 101),Z3668,Z972⟩⟩,⟨⟨Z148,Z1228,(R u106 Z2366 106),Z148⟩,⟨Z512,(R u15 Z1572 15),(R Z2645 u123 123),Z512⟩,⟨(R u15 Z784 15),Z1825,Z3298,(R u15 Z784 15)⟩,⟨Z1040,Z2028,Z3866,Z1040⟩⟩,⟨⟨Z178,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u15 Z2395 15),Z178⟩,⟨Z532,Z1634,Z2806,Z532⟩,⟨Z816,(R u101 Z1891 101),Z3328,Z816⟩,⟨(R u21 Z1085 21),Z2055,Z3936,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1168 85),(R u106 Z2250 106),Z4067⟩,⟨Z401,(R u85 Z1481 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z401⟩,⟨Z614,(R (R Z1734 u33 33) u42 42),Z2886,Z614⟩,⟨Z941,(R u101 Z1941 101),Z3613,Z941⟩⟩,⟨⟨(R u1 Z103 1),Z1206,(R u101 Z2304 101),Z4140⟩,⟨(R u26 Z471 26),(R u15 Z1556 15),Z2610,(R u26 Z471 26)⟩,⟨(R u15 Z730 15),Z1796,(R u57 Z3118 57),(R u15 Z730 15)⟩,⟨Z989,(R u101 Z1996 101),Z3745,Z989⟩⟩,⟨⟨Z156,(R u57 (R u26 Z1242 26) 57),(R Z2379 u126 126),Z156⟩,⟨(R u15 Z517 15),Z1584,Z2683,(R u15 Z517 15)⟩,⟨Z788,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z3311 u124 124) u126 126),Z788⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2035,Z3902,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z182,Z1373,(R u15 Z2401 15),Z182⟩,⟨Z547,Z1640,Z2815,Z547⟩,⟨Z820,(R u37 Z1906 37),Z3500,Z820⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3952,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1130 21),Z2170,Z4018⟩,⟨Z187,(R (R Z1393 u89 89) u123 123),Z2414,Z187⟩,⟨(R Z560 u79 79),Z1651,Z2840,(R Z560 u79 79)⟩,⟨(R Z827 u79 79),(R u37 Z1913 37),Z3519,(R Z827 u79 79)⟩⟩,⟨⟨(R u65 Z68 65),Z1189,Z2258,Z4078⟩,⟨Z406,(R u26 Z1511 26),Z2485,Z406⟩,⟨Z650,(R (R Z1761 u97 97) u114 114),Z2909,Z650⟩,⟨Z956,(R u37 Z1969 37),Z3644,Z956⟩⟩,⟨⟨(R u65 Z118 65),Z1219,Z2344,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u106 Z489 106),(R u15 Z1561 15),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u106 Z489 106)⟩,⟨(R (R u15 Z746 15) u143 143),Z1808,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u15 Z746 15) u143 143)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2016,Z3813,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z161,(R u26 Z1296 26),Z2387,Z161⟩,⟨Z522,(R Z1605 u79 79),(R u50 Z2765 50),Z522⟩,⟨Z793,Z1868,Z3318,Z793⟩,⟨Z1076,Z2048,(R (R Z3916 u62 62) u126 126),Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4053⟩,⟨Z286,Z1437,(R Z2432 u79 79),Z286⟩,⟨Z576,Z1655,(R Z2858 u117 117),Z576⟩,⟨(R u50 (R u26 Z898 26) 50),(R u101 Z1933 101),Z3525,(R u50 (R u26 Z898 26) 50)⟩⟩,⟨⟨Z88,Z1196,Z2267,Z4113⟩,⟨(R u65 Z443 65),(R Z1524 u62 62),(R u50 Z2548 50),(R u65 Z443 65)⟩,⟨(R (R Z668 u69 69) u79 79),Z1773,(R u57 Z2924 57),(R (R Z668 u69 69) u79 79)⟩,⟨Z967,(R u37 Z1974 37),Z3663,Z967⟩⟩,⟨⟨Z141,Z1223,(R u106 Z2356 106),Z141⟩,⟨(R u106 Z500 106),(R u15 Z1569 15),(R (R Z2642 u113 113) u123 123),(R u106 Z500 106)⟩,⟨(R u15 Z781 15),(R Z1815 u97 97),(R (R Z3260 u123 123) u125 125),(R u15 Z781 15)⟩,⟨Z1037,Z2022,Z3823,Z1037⟩⟩,⟨⟨Z175,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u15 Z2391 15),Z175⟩,⟨(R u15 Z529 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2795,(R u15 Z529 15)⟩,⟨Z797,(R u37 Z1875 37),Z3323,Z797⟩,⟨(R u21 Z1080 21),Z2052,Z3925,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1158 85),(R (R Z2219 u105 105) u123 123),Z4061⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1712,(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z921,(R u101 Z1938 101),Z3601,Z921⟩⟩,⟨⟨(R u1 Z92 1),Z1201,(R u37 Z2284 37),Z4132⟩,⟨(R u26 Z462 26),(R (R Z1551 u90 90) u126 126),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u26 Z462 26)⟩,⟨Z719,Z1785,(R u57 Z2928 57),Z719⟩,⟨Z980,(R u101 Z1987 101),Z3670,Z980⟩⟩,⟨⟨Z149,Z1231,(R u106 Z2368 106),Z149⟩,⟨(R u15 Z513 15),(R u15 Z1573 15),(R (R Z2646 u113 113) u123 123),(R u15 Z513 15)⟩,⟨(R u15 Z785 15),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3299,(R u15 Z785 15)⟩,⟨Z1041,Z2029,Z3868,Z1041⟩⟩,⟨⟨Z179,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u15 Z2398 15),Z179⟩,⟨Z541,Z1636,Z2811,Z541⟩,⟨Z817,(R u101 Z1895 101),Z3351,Z817⟩,⟨(R u85 Z1103 85),Z2057,(R (R Z3938 u62 62) u126 126),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R u106 Z2251 106),Z4069⟩,⟨Z402,(R (R Z1496 u89 89) u125 125),Z2465,Z402⟩,⟨Z615,(R u106 Z1749 106),Z2902,Z615⟩,⟨Z943,Z1957,Z3632,Z943⟩⟩,⟨⟨(R u1 Z104 1),Z1213,(R u101 Z2317 101),(R (R Z4152 u62 62) u126 126)⟩,⟨(R u26 Z473 26),Z1557,Z2613,(R u26 Z473 26)⟩,⟨(R u15 Z731 15),Z1797,Z3211,(R u15 Z731 15)⟩,⟨Z990,(R u101 Z1997 101),Z3746,Z990⟩⟩,⟨⟨Z157,(R u57 (R u26 Z1245 26) 57),Z2382,Z157⟩,⟨(R u15 Z518 15),Z1586,Z2692,(R u15 Z518 15)⟩,⟨Z789,Z1847,(R (R Z3312 u124 124) u126 126),Z789⟩,⟨(R u85 Z1060 85),Z2042,Z3903,(R u85 Z1060 85)⟩⟩,⟨⟨Z183,(R Z1388 u89 89),(R u15 Z2402 15),Z183⟩,⟨Z548,Z1644,Z2823,Z548⟩,⟨Z821,(R u37 Z1907 37),Z3501,Z821⟩,⟨(R u85 Z1109 85),(R u57 Z2080 57),Z3954,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4019⟩,⟨Z190,Z1425,Z2416,Z190⟩,⟨Z565,Z1652,Z2841,Z565⟩,⟨Z883,(R u37 Z1914 37),Z3521,Z883⟩⟩,⟨⟨(R u65 Z69 65),Z1191,(R u106 Z2260 106),Z4104⟩,⟨(R u1 Z408 1),(R u26 Z1512 26),Z2486,(R u1 Z408 1)⟩,⟨Z651,Z1765,Z2910,Z651⟩,⟨(R Z957 u17 17),(R u37 Z1970 37),Z3645,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),Z1220,(R (R Z2352 u42 42) u62 62),(R u65 Z128 65)⟩,⟨(R u106 Z492 106),Z1562,Z2626,(R u106 Z492 106)⟩,⟨Z777,Z1811,(R (R (R Z3236 u59 59) u64 64) u191 191),Z777⟩,⟨Z1029,Z2017,Z3817,Z1029⟩⟩,⟨⟨Z164,(R u26 Z1305 26),Z2388,Z164⟩,⟨(R u15 Z524 15),Z1606,(R u50 Z2766 50),(R u15 Z524 15)⟩,⟨Z794,Z1869,Z3319,Z794⟩,⟨(R u21 Z1077 21),Z2049,Z3918,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1144 21),Z2214,Z4055⟩,⟨Z287,(R (R Z1442 u90 90) u124 124),(R Z2434 u79 79),Z287⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1656,Z2859,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u50 Z899 50),(R u101 Z1934 101),Z3545,(R u50 Z899 50)⟩⟩,⟨⟨(R u1 Z89 1),Z1197,Z2276,Z4124⟩,⟨(R (R Z455 u89 89) u105 105),Z1529,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R (R Z455 u89 89) u105 105)⟩,⟨(R (R Z670 u69 69) u79 79),Z1774,(R u57 Z2925 57),(R (R Z670 u69 69) u79 79)⟩,⟨Z970,(R Z1983 u167 167),Z3665,Z970⟩⟩,⟨⟨Z146,Z1225,Z2359,Z146⟩,⟨(R u106 Z503 106),(R u15 Z1570 15),(R Z2643 u113 113),(R u106 Z503 106)⟩,⟨(R u15 Z782 15),(R Z1817 u97 97),(R Z3261 u125 125),(R u15 Z782 15)⟩,⟨Z1038,Z2023,Z3825,Z1038⟩⟩,⟨⟨Z176,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u15 Z2392 15),Z176⟩,⟨(R u15 Z530 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2801 u114 114) u117 117) u126 126),(R u15 Z530 15)⟩,⟨Z814,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3325,Z814⟩,⟨(R u21 Z1081 21),Z2053,Z3928,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1159 85),(R (R Z2220 u105 105) u123 123),(R (R Z4063 u62 62) u126 126)⟩,⟨(R Z375 u136 136),(R u21 Z1462 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z375 u136 136)⟩,⟨Z597,(R u50 Z1724 50),(R (R (R Z2884 u52 52) u64 64) u184 184),Z597⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u101 Z1939 101),Z3602,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z99 1),Z1202,(R u37 Z2285 37),Z4134⟩,⟨(R u26 Z465 26),Z1553,Z2594,(R u26 Z465 26)⟩,⟨Z720,(R Z1787 u33 33),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z720⟩,⟨Z982,(R u101 Z1988 101),Z3689,Z982⟩⟩,⟨⟨Z150,Z1232,Z2370,Z150⟩,⟨Z515,Z1580,Z2679,Z515⟩,⟨(R u15 Z786 15),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3300,(R u15 Z786 15)⟩,⟨(R u21 Z1044 21),Z2030,Z3895,(R u21 Z1044 21)⟩⟩,⟨⟨Z180,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2399,Z180⟩,⟨Z542,Z1637,Z2812,Z542⟩,⟨Z818,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3412,Z818⟩,⟨(R u85 Z1104 85),Z2058,Z3945,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R u106 Z2253 106),Z4070⟩,⟨Z403,Z1500,Z2482,Z403⟩,⟨Z616,Z1751,Z2903,Z616⟩,⟨Z944,(R u37 Z1959 37),Z3635,Z944⟩⟩,⟨⟨(R u65 Z115 65),Z1215,(R (R Z2325 u105 105) u125 125),Z4153⟩,⟨(R u26 Z476 26),Z1558,(R (R (R Z2615 u52 52) u59 59) u179 179),(R u26 Z476 26)⟩,⟨(R u15 Z734 15),Z1799,Z3231,(R u15 Z734 15)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z3749,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,(R u57 Z1251 57),Z2383,Z158⟩,⟨(R u15 Z519 15),Z1588,(R (R Z2695 u114 114) u124 124),(R u15 Z519 15)⟩,⟨Z790,Z1854,(R (R Z3313 u124 124) u126 126),Z790⟩,⟨(R u85 Z1062 85),Z2044,Z3906,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,(R (R Z1389 u89 89) u123 123),Z2409,Z184⟩,⟨Z554,Z1645,(R Z2829 u53 53),Z554⟩,⟨Z822,(R u37 Z1908 37),Z3505,Z822⟩,⟨(R u85 Z1110 85),(R (R Z2086 u33 33) u42 42),Z3957,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z4032 u62 62) u126 126)⟩,⟨Z284,Z1426,Z2420,Z284⟩,⟨Z566,Z1653,Z2849,Z566⟩,⟨(R u26 Z894 26),(R Z1931 u166 166),Z3522,(R u26 Z894 26)⟩⟩,⟨⟨(R u65 Z71 65),Z1193,(R u106 Z2262 106),Z4110⟩,⟨(R u1 Z415 1),Z1514,Z2487,(R u1 Z415 1)⟩,⟨(R (R Z665 u69 69) u79 79),Z1770,Z2911,(R (R Z665 u69 69) u79 79)⟩,⟨(R Z959 u17 17),(R u37 Z1971 37),Z3651,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1221,(R (R Z2354 u42 42) u62 62),(R u65 Z129 65)⟩,⟨Z496,(R u15 Z1563 15),Z2639,Z496⟩,⟨(R u15 Z778 15),(R Z1813 u97 97),(R (R Z3258 u123 123) u125 125),(R u15 Z778 15)⟩,⟨Z1033,Z2019,Z3820,Z1033⟩⟩,⟨⟨Z172,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u15 Z2389 15),Z172⟩,⟨(R u15 Z525 15),Z1608,Z2769,(R u15 Z525 15)⟩,⟨Z795,Z1870,Z3321,Z795⟩,⟨(R u21 Z1078 21),Z2050,Z3922,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),(R (R Z2217 u105 105) u123 123),Z4056⟩,⟨Z288,(R (R Z1444 u90 90) u124 124),Z2435,Z288⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1657,Z2875,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u50 (R u26 Z901 26) 50),(R u101 Z1935 101),Z3546,(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨(R u1 Z90 1),Z1199,(R u37 Z2278 37),Z4129⟩,⟨Z459,Z1540,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z459⟩,⟨Z671,Z1775,(R u57 Z2926 57),Z671⟩,⟨Z971,(R u101 Z1985 101),Z3666,Z971⟩⟩,⟨⟨Z147,Z1226,(R u106 Z2362 106),Z147⟩,⟨(R Z506 u90 90),Z1571,(R (R Z2644 u113 113) u123 123),(R Z506 u90 90)⟩,⟨(R u15 Z783 15),Z1818,(R (R Z3263 u123 123) u125 125),(R u15 Z783 15)⟩,⟨Z1039,Z2025,Z3854,Z1039⟩⟩,⟨⟨Z177,Z1341,Z2394,Z177⟩,⟨(R u15 Z531 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u15 Z531 15)⟩,⟨Z815,(R u101 Z1889 101),Z3327,Z815⟩,⟨(R u21 Z1083 21),Z2054,Z3931,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1166 85),(R (R Z2222 u105 105) u123 123),Z4064⟩,⟨Z400,(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z400⟩,⟨Z613,(R u50 Z1728 50),(R (R (R Z2885 u52 52) u64 64) u184 184),Z613⟩,⟨Z936,(R u101 Z1940 101),Z3603,Z936⟩⟩,⟨⟨(R u1 Z102 1),Z1203,(R u37 Z2287 37),(R (R Z4139 u62 62) u126 126)⟩,⟨Z470,Z1554,Z2606,Z470⟩,⟨Z723,(R Z1788 u33 33),(R u57 Z3117 57),Z723⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),Z3703,(R Z985 u81 81)⟩⟩,⟨⟨Z155,(R u57 (R u26 Z1239 26) 57),(R u106 Z2373 106),Z155⟩,⟨Z516,Z1583,Z2680,Z516⟩,⟨(R u15 Z787 15),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3310,(R u15 Z787 15)⟩,⟨(R u21 Z1050 21),Z2031,Z3896,(R u21 Z1050 21)⟩⟩,⟨⟨Z181,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u15 Z2400 15),Z181⟩,⟨Z546,Z1638,Z2814,Z546⟩,⟨Z819,Z1905,Z3447,Z819⟩,⟨(R u85 Z1106 85),Z2060,Z3946,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1182,Z2254,Z4075⟩,⟨Z404,(R u26 Z1501 26),Z2483,Z404⟩,⟨Z617,(R u106 Z1753 106),Z2906,Z617⟩,⟨Z945,(R u37 Z1960 37),Z3639,Z945⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2329,(R (R Z4163 u62 62) u126 126)⟩,⟨(R Z481 u42 42),(R u15 Z1559 15),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z481 u42 42)⟩,⟨(R u15 Z743 15),Z1800,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u15 Z743 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2009,Z3756,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z159,(R u57 Z1254 57),Z2385,Z159⟩,⟨Z520,Z1592,(R (R Z2699 u114 114) u124 124),Z520⟩,⟨Z791,Z1865,(R (R Z3316 u124 124) u126 126),Z791⟩,⟨(R u85 Z1066 85),Z2045,Z3909,(R u85 Z1066 85)⟩⟩,⟨⟨Z185,(R (R Z1390 u89 89) u123 123),Z2411,Z185⟩,⟨Z558,Z1646,(R Z2830 u53 53),Z558⟩,⟨Z823,(R u37 Z1910 37),Z3506,Z823⟩,⟨(R u85 Z1111 85),(R u106 Z2161 106),(R (R Z3959 u62 62) u126 126),(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
