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
private def s2501782 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228259887) (lf 132505178595529) (lf 3162411)) (node (lf 110511187435657) (lf 34088551858214) (lf 6510321741) (lf 109961363914776)) (node (lf 819738705199775878) (lf 35738289143840) (lf 60480052314150) (lf 819738705199775878)) (node (lf 2751766533) (lf 8560262138234951729288) (lf 1007667) (lf 2751766533))) (node (node (lf 13221601413) (lf 16040452239) (lf 6107619411) (lf 3350935)) (node (lf 2951695233922430500872) (lf 4228358203) (lf 53332690001999) (lf 1490998)) (node (lf 7969822190145161576584) (lf 9445602264933595480224) (lf 925805) (lf 7969822190145161576584)) (node (lf 10846928735012546469894) (lf 7315497029) (lf 7248511036) (lf 10846928735012546469894))) (node (node (lf 13355835527) (lf 62125695639569) (lf 122609976533143) (lf 3227987)) (node (lf 1677893651) (lf 4362575901) (lf 1144036915530088654) (lf 126456051843126)) (node (lf 8117288054694580748428) (lf 43435608825863) (lf 61029808201775) (lf 8117288054694580748428)) (node (lf 26391030824968) (lf 7449731143) (lf 141304291786976) (lf 26391030824968))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 1008925627905540248) (lf 3219847)) (node (lf 47830433718291) (lf 69823216672815) (lf 9445746396616225063072) (lf 139652339056726)) (node (lf 10625756967207516209168) (lf 127008023044231) (lf 62129789829200) (lf 10625756967207516209168)) (node (lf 12483674284) (lf 53331750412361) (lf 3227925) (lf 12483674284)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 123709085556937) (lf 3309867)) (node (lf 7379454313395251101828) (lf 105015777091735) (lf 12839366271999406604316) (lf 139648178307096)) (node (lf 18143619768341) (lf 141300197744829) (lf 130857454854342) (lf 18143619768341)) (node (lf 368677) (lf 745549) (lf 67076786634802) (lf 368677))) (node (node (lf 1543577607) (lf 26941189333009) (lf 1810629) (lf 3227975)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 69825364418639) (lf 1835104)) (node (lf 1270064576834273307) (lf 5167980613) (lf 893005) (lf 1270064576834273307)) (node (lf 127005338443943) (lf 15906513101) (lf 69827176546366) (lf 127005338443943))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 118761685827734) (lf 3277149)) (node (lf 1946329093) (lf 4094009373) (lf 53332555735073) (lf 117660629778496)) (node (lf 1318945) (lf 56630687948871) (lf 140203907735783) (lf 1318945)) (node (lf 128105521160329) (lf 4058707078566841466894) (lf 3187075) (lf 128105521160329))) (node (node (lf 79791760533807327459983364) (lf 483379) (lf 8255152219) (lf 100065222246416)) (node (lf 47832446984211) (lf 106115691405495) (lf 7315431461) (lf 131956831289446)) (node (lf 106113677893777) (lf 1035945575865442438) (lf 132507192107241) (lf 106113677893777)) (node (lf 7315267629) (lf 53331750395977) (lf 3195163) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 123709085556881) (lf 3244337)) (node (lf 95117487743109) (lf 101167352037526) (lf 15101305037) (lf 105563585773596)) (node (lf 17593863946260) (lf 141300197744801) (lf 130857387475110) (lf 17593863946260)) (node (lf 1368103) (lf 1794253) (lf 8523833435) (lf 1368103))) (node (node (lf 2617434119) (lf 62125695688721) (lf 1761367) (lf 3195211)) (node (lf 1543675923) (lf 4362575931) (lf 123710025195735) (lf 100066832859176)) (node (lf 119857237680274) (lf 13758963909) (lf 1957999) (lf 119857237680274)) (node (lf 1035923583082487942) (lf 13758931085) (lf 140754603065534) (lf 1035923583082487942))) (node (node (lf 22541666164743) (lf 106114751783057) (lf 14564384921) (lf 3293535)) (node (lf 10537312403) (lf 103916332482716) (lf 53332622835744) (lf 139650862661696)) (node (lf 35736342732817) (lf 12027736550504854511622) (lf 140203907735727) (lf 35736342732817)) (node (lf 8560118005452542083208) (lf 14027448463) (lf 3260675) (lf 8560118005452542083208))) (node (node (lf 110511187370119) (lf 4093943829) (lf 4501428942933745877018) (lf 126453501706256)) (node (lf 10256777044238822162438) (lf 140200686117039) (lf 7248314404) (lf 10256777044238822162438)) (node (lf 123705863905425) (lf 360328107062231048) (lf 9445818464107210014928) (lf 123705863905425)) (node (lf 12685025453) (lf 53331750395921) (lf 3244321) (lf 12685025453)))) (node (node (node (lf 10000343173) (lf 12819226791) (lf 132505178546321) (lf 3244351)) (node (lf 95667176464518) (lf 101717107875993) (lf 1008927827197264028) (lf 126454307012636)) (node (lf 101715631349911) (lf 141300197695649) (lf 132506789159081) (lf 101715631349911)) (node (lf 56628540153895) (lf 5436448837) (lf 7315628093) (lf 56628540153895))) (node (node (lf 10134560903) (lf 35737416605713) (lf 51682885648454) (lf 3342667)) (node (lf 10134659219) (lf 4362575917) (lf 140202833862863) (lf 105565330604086)) (node (lf 33537319477269) (lf 112163609419908) (lf 69826572574799) (lf 33537319477269)) (node (lf 22542605918217) (lf 5436465223) (lf 141304358904033) (lf 22542605918217))) (node (node (lf 40133315338245) (lf 106114751766673) (lf 15101272265) (lf 3285391)) (node (lf 10537312389) (lf 35738356211759) (lf 8302034753247350751392) (lf 131954818023496)) (node (lf 53328528744465) (lf 127008023060679) (lf 1974385) (lf 53328528744465)) (node (lf 163831125229612) (lf 16040845519) (lf 3178761) (lf 163831125229612))) (node (node (lf 92919001325701) (lf 4026826772) (lf 1810525) (lf 1245208)) (node (lf 118207768879239) (lf 1581121) (lf 61029808136231) (lf 118207768879239)) (node (lf 1008894837687255184) (lf 128106595147913) (lf 9445818464106941382832) (lf 1008894837687255184)) (node (lf 12684992653) (lf 62128917192721) (lf 3211559) (lf 12684992653))))) (node (node (node (node (lf 141838207991812) (lf 7449485359) (lf 114912858284177) (lf 3195179)) (node (lf 110512261177481) (lf 34088551858198) (lf 53332555702301) (lf 123155503644696)) (node (lf 963853893275631750) (lf 35738289045536) (lf 131407277777095) (lf 963853893275631750)) (node (lf 335909) (lf 8560262142083443769480) (lf 811091) (lf 335909))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 5839151123) (lf 3227973)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 69825498701911) (lf 1572928)) (node (lf 7969822190145161560200) (lf 9445602264933327044768) (lf 7584194637) (lf 7969822190145161560200)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 2089087) (lf 10847144907794660253702))) (node (node (lf 11208417415) (lf 62126769446929) (lf 122060287959238) (lf 3277139)) (node (lf 1946329107) (lf 4094009373) (lf 1843297) (lf 131953610063926)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 13503521126143398363182) (lf 8117414157133615939732)) (node (lf 97318121824393) (lf 5302181903) (lf 141304291786944) (lf 97318121824393))) (node (node (lf 40133852274697) (lf 132504104607889) (lf 1794139) (lf 83572547584016)) (node (lf 30238247673863) (lf 11732417495893935570990) (lf 843875) (lf 126458870415456)) (node (lf 88521223381137) (lf 963883583378350214) (lf 62129789829168) (lf 88521223381137)) (node (lf 1417261) (lf 62127843434569) (lf 3211543) (lf 1417261)))) (node (node (node (lf 9798992004) (lf 4228243471) (lf 132505178579145) (lf 3326251)) (node (lf 7379454317793297612932) (lf 855785096552431766) (lf 15101305051) (lf 1277980)) (node (lf 13745439023113) (lf 106115691389105) (lf 130857454854310) (lf 13745439023113)) (node (lf 303109) (lf 745551) (lf 1040507) (lf 303109))) (node (node (lf 2617319431) (lf 62125695688745) (lf 14832672917) (lf 3293511)) (node (lf 7674638256168252850312) (lf 104466222637210) (lf 12913153249393756520526) (lf 1884262)) (node (lf 120407060603027) (lf 42336097181701) (lf 892973) (lf 120407060603027)) (node (lf 100616656707719) (lf 14027432077) (lf 69827176415294) (lf 100616656707719))) (node (node (lf 13745036271623) (lf 91882494649641645491191824) (lf 122060220711062) (lf 3293533)) (node (lf 10182728842672787832836) (lf 106115557187741) (lf 53332622934096) (lf 123158187999296)) (node (lf 18143888220177) (lf 56630687883271) (lf 132507192058063) (lf 18143888220177)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 3195139) (lf 6789194545579406164104))) (node (node (lf 79791760605864921497911300) (lf 417811) (lf 6241869851) (lf 105562780467216)) (node (lf 47832446984199) (lf 140200686117051) (lf 7248560196) (lf 139653412798566)) (node (lf 123705863938193) (lf 1646665) (lf 132507191877809) (lf 123705863938193)) (node (lf 4094009381) (lf 62127843418185) (lf 3244315) (lf 4094009381)))) (node (node (node (lf 2483200005) (lf 12819243183) (lf 132505178579089) (lf 3260721)) (node (lf 112709673787525) (lf 104465886920854) (lf 15101304989) (lf 109961632350236)) (node (lf 13745371906056) (lf 106115557171361) (lf 132506789404873) (lf 13745371906056)) (node (lf 30239724216359) (lf 1794255) (lf 8523833403) (lf 30239724216359))) (node (node (lf 4764917767) (lf 35737416605737) (lf 52232641470535) (lf 3244363)) (node (lf 5570207763) (lf 4094124061) (lf 140202833862875) (lf 105564391079976)) (node (lf 119859250946194) (lf 112713432342661) (lf 69826572574823) (lf 119859250946194)) (node (lf 1035927981531652230) (lf 15906611405) (lf 140754602934462) (lf 1035927981531652230))) (node (node (lf 40133852209159) (lf 132504104607919) (lf 123709622509769) (lf 3318163)) (node (lf 86321931657349) (lf 1564735) (lf 53332488618016) (lf 117661166649416)) (node (lf 53328528777233) (lf 118211393167559) (lf 140203773452495) (lf 53328528777233)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 3293443) (lf 8560118009301034123400))) (node (node (lf 110512261111943) (lf 4026941476) (lf 14967087323) (lf 131951059927056)) (node (lf 100615582834835) (lf 140200551866551) (lf 1892455) (lf 100615582834835)) (node (lf 123708011454617) (lf 40136872591368) (lf 9445818464107210014896) (lf 123708011454617)) (node (lf 15906250925) (lf 62128917192777) (lf 3277089) (lf 15906250925)))) (node (node (node (lf 11074084997) (lf 11745419407) (lf 132506252353681) (lf 3277119)) (node (lf 113261375774854) (lf 106115288604825) (lf 1826911) (lf 131951865233436)) (node (lf 7969714099905612644488) (lf 7121298999747529801888) (lf 131957033582760) (lf 7969714099905612644488)) (node (lf 56627600613383) (lf 6241787981) (lf 8188166236) (lf 56627600613383))) (node (node (lf 11208302727) (lf 62126769446957) (lf 51682885648406) (lf 3178833)) (node (lf 10403111059) (lf 4362575901) (lf 140202699612375) (lf 109963377180726)) (node (lf 51129505521685) (lf 1630279) (lf 69826572574767) (lf 51129505521685)) (node (lf 26391030841380) (lf 6376005711) (lf 141304358904001) (lf 26391030841380))) (node (node (lf 22541666164741) (lf 132504104607917) (lf 15101272217) (lf 3342703)) (node (lf 702645114753925252) (lf 69823350956087) (lf 9445746397716005191840) (lf 139651399532616)) (node (lf 53330676293657) (lf 118210990497927) (lf 62129856946257) (lf 53330676293657)) (node (lf 1433773) (lf 16040714383) (lf 3211529) (lf 1433773))) (node (node (lf 110511187370117) (lf 1499191) (lf 6510321755) (lf 92369177608216)) (node (lf 118209782161559) (lf 35738356260913) (lf 60480052543558) (lf 118209782161559)) (node (lf 1351717) (lf 114912455598217) (lf 9445818463007429755056) (lf 1351717)) (node (lf 15906349229) (lf 101553901283135817486237712) (lf 3227943) (lf 15906349229))))) (node (node (node (node (lf 1106053) (lf 4228243495) (lf 132506252353743) (lf 3244331)) (node (lf 110512261243017) (lf 30239925518358) (lf 6510321693) (lf 126454038577176)) (node (lf 963870385950048390) (lf 35738154827808) (lf 128108608413863) (lf 963870385950048390)) (node (lf 2751766533) (lf 8560262142083443753096) (lf 811059) (lf 2751766533))) (node (node (lf 13221798021) (lf 1450033) (lf 6107586579) (lf 3342661)) (node (lf 7674566190327676371080) (lf 4501284810151336230938) (lf 69825498701903) (lf 1638472)) (node (lf 1270046982634954770) (lf 9445602263833815416992) (lf 7584194637) (lf 1270046982634954770)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 69826438225983) (lf 10847144912193109417990))) (node (node (lf 13355901063) (lf 91880723694654925561987088) (lf 999917878962077846) (lf 3178845)) (node (lf 1946361877) (lf 499757) (lf 53332690051153) (lf 139650191573046)) (node (lf 8117414155484147122316) (lf 47833655336967) (lf 13503584177088541343790) (lf 8117414155484147122316)) (node (lf 101716168319113) (lf 7449862223) (lf 141303352131776) (lf 101716168319113))) (node (node (lf 40134926016521) (lf 8855234388183685070992) (lf 6376104027) (lf 85771570872336)) (node (lf 47830433718279) (lf 11732696719620923932718) (lf 7315677221) (lf 131956428636256)) (node (lf 106113677893785) (lf 1035941177416278150) (lf 62129789599792) (lf 106113677893785)) (node (lf 3288703013) (lf 62128917192783) (lf 3227927) (lf 3288703013)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 114912724066449) (lf 3178801)) (node (lf 9887797121271134789636) (lf 104465954168998) (lf 123709890977949) (lf 92369446043676)) (node (lf 18143619768329) (lf 106115691389089) (lf 1071984270166769830) (lf 18143619768329)) (node (lf 95119098552453) (lf 181425459019852) (lf 1007707) (lf 95119098552453))) (node (node (lf 4764803079) (lf 35737416622097) (lf 1613973) (lf 3342663)) (node (lf 7674638256168252833928) (lf 1548349) (lf 12913288357932669026382) (lf 1966192)) (node (lf 120409073885339) (lf 4899512325) (lf 132507057627309) (lf 120409073885339)) (node (lf 127005875314855) (lf 14832738501) (lf 69826371108926) (lf 127005875314855))) (node (node (lf 22541129293831) (lf 106114751783081) (lf 15101272279) (lf 3342685)) (node (lf 86321931657363) (lf 106115557073053) (lf 53332622934048) (lf 126456722931776)) (node (lf 35736342732825) (lf 12027664488512367419398) (lf 132507192058031) (lf 35736342732825)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 3227907) (lf 8560118009301034123428))) (node (node (lf 92918464454791) (lf 3959873587) (lf 6376087635) (lf 109960827043856)) (node (lf 10256632912558071889926) (lf 106115691372719) (lf 7248560164) (lf 139654083887216)) (node (lf 123708011454621) (lf 44535120453641) (lf 141303419314353) (lf 123708011454621)) (node (lf 7315234853) (lf 44535388905489) (lf 3293467) (lf 7315234853)))) (node (node (node (lf 4630683653) (lf 11879702671) (lf 132506252353737) (lf 3326257)) (node (lf 95118293082253) (lf 106115288719529) (lf 123709890863261) (lf 117658213859356)) (node (lf 17593863946248) (lf 106115557105825) (lf 132506789404841) (lf 17593863946248)) (node (lf 56628003282983) (lf 14631420108) (lf 8255283293) (lf 56628003282983))) (node (node (lf 4765048839) (lf 26941055115281) (lf 52232641470487) (lf 3260747)) (node (lf 1812127763) (lf 499771) (lf 123710025162959) (lf 126455112319016)) (node (lf 1286173) (lf 13490495621) (lf 62129856897103) (lf 1286173)) (node (lf 1384489) (lf 8707854109071898083468) (lf 1153061708313116862) (lf 1384489))) (node (node (lf 40134925950983) (lf 106114751766697) (lf 123709622509721) (lf 3211631)) (node (lf 10537345173) (lf 35738356244535) (lf 123710025212065) (lf 123158724870216)) (node (lf 53330676293661) (lf 127007486189767) (lf 1080995317645164718) (lf 53330676293661)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 3326211) (lf 8560118009301034107016))) (node (node (lf 84122371432581) (lf 4026941460) (lf 14967070875) (lf 139647641436176)) (node (lf 118207768879251) (lf 140200551833775) (lf 61029808365607) (lf 118207768879251)) (node (lf 123708011454609) (lf 43985364631560) (lf 8892402629997261095088) (lf 123708011454609)) (node (lf 12684992677) (lf 53331750363153) (lf 3293473) (lf 12684992677)))) (node (node (node (lf 13221568645) (lf 16040452263) (lf 8855446076609906966728) (lf 3309887)) (node (lf 1187857) (lf 105565532897448) (lf 53332690034775) (lf 139648446742556)) (node (lf 7969822190145161576596) (lf 9445602264933595545776) (lf 128108541313192) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 7315529805) (lf 8188166204) (lf 56628540203047))) (node (node (lf 13355786375) (lf 35737416572945) (lf 47834259308566) (lf 3211601)) (node (lf 84672462880915) (lf 532541) (lf 140202699579599) (lf 117659958689846)) (node (lf 51131384602653) (lf 47834058006599) (lf 69826438291535) (lf 51131384602653)) (node (lf 22542538801160) (lf 7449747535) (lf 141304358772929) (lf 22542538801160))) (node (node (lf 40133852209157) (lf 132503030833297) (lf 14564270233) (lf 3252619)) (node (lf 1237015) (lf 69823350956079) (lf 9445746397716005126304) (lf 123159664394326)) (node (lf 53330676293649) (lf 127007083520135) (lf 62129856946225) (lf 53330676293649)) (node (lf 1532077) (lf 8781650092566125265038) (lf 3260685) (lf 1532077))) (node (node (lf 110512261111941) (lf 34638307680295) (lf 53332555816989) (lf 100065759117336)) (node (lf 118209782145171) (lf 35738356162593) (lf 60480052543526) (lf 118209782145171)) (node (lf 3020234789) (lf 8560262142083443769540) (lf 1007715) (lf 3020234789)) (node (lf 1433647) (lf 101553901350691461298487312) (lf 3309863) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 3154436111) (lf 123709085573265) (lf 3260715)) (node (lf 6198790635083801870468) (lf 34088551759894) (lf 6241755165) (lf 131951596797976)) (node (lf 1253401) (lf 106115691421873) (lf 131407143297191) (lf 1253401)) (node (lf 3020201989) (lf 647245) (lf 679987) (lf 3020201989))) (node (node (lf 1105927) (lf 35737416622121) (lf 1522266157846519826) (lf 3211591)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 69825364451415) (lf 1753174)) (node (lf 1270064574820999186) (lf 1613893) (lf 7584194605) (lf 1270064574820999186)) (node (lf 100617059377319) (lf 14832771277) (lf 69827176546398) (lf 100617059377319))) (node (node (lf 13356032135) (lf 91882494649641645491191848) (lf 122060287959190) (lf 3244381)) (node (lf 1677893637) (lf 499741) (lf 53332690051105) (lf 109964048269376)) (node (lf 8117414157133615890572) (lf 56629748359175) (lf 13503584176538181550126) (lf 8117414157133615890572)) (node (lf 101716705222793) (lf 7449731087) (lf 3162371) (lf 101716705222793))) (node (node (lf 40134926082057) (lf 450611) (lf 6241869907) (lf 1179664)) (node (lf 47832447000599) (lf 11732696719070832541742) (lf 6644342821) (lf 139653010145376)) (node (lf 123705863938201) (lf 1035945575462789254) (lf 62129655382064) (lf 123705863938201)) (node (lf 4094042157) (lf 53331750412305) (lf 3277079) (lf 4094042157)))) (node (node (node (lf 2483101701) (lf 4058562945784431820814) (lf 132506252353741) (lf 3211569)) (node (lf 86321394720901) (lf 104465954168982) (lf 14832853149) (lf 100066027552796)) (node (lf 18143619751945) (lf 106115691323553) (lf 127558852591782) (lf 18143619751945)) (node (lf 11544076420) (lf 1695949) (lf 1007675) (lf 11544076420))) (node (node (lf 2617368583) (lf 62126769446959) (lf 120960776175764) (lf 3162443)) (node (lf 1204243) (lf 4362575931) (lf 12913288357382577635406) (lf 2080894)) (node (lf 102265051635858) (lf 1459208065542299652) (lf 15906472108) (lf 102265051635858)) (node (lf 127005875298439) (lf 15906480325) (lf 140754603065566) (lf 127005875298439))) (node (node (lf 40133315338247) (lf 132503030849705) (lf 14564384969) (lf 3211615)) (node (lf 10268876947) (lf 105565801365676) (lf 436900847076114464) (lf 131954281152576)) (node (lf 53328528777241) (lf 12027736546106405347334) (lf 140203907735759) (lf 53328528777241)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 3252619) (lf 8560081976655523119240))) (node (node (lf 92919001325703) (lf 3691405331) (lf 6376087579) (lf 123154966773776)) (node (lf 10256777027746147745798) (lf 140200686117047) (lf 6577225764) (lf 10256777027746147745798)) (node (lf 106113677861009) (lf 43985364631620) (lf 141303419117745) (lf 106113677861009)) (node (lf 7315365933) (lf 62128917192781) (lf 3211553) (lf 7315365933)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 123709085524113) (lf 3211583)) (node (lf 112710479126669) (lf 106115288719513) (lf 14832738461) (lf 123155772080156)) (node (lf 17593863929864) (lf 106115288670369) (lf 128108608430249) (lf 17593863929864)) (node (lf 30239321546759) (lf 1679437) (lf 8255152189) (lf 30239321546759))) (node (node (lf 9597689991) (lf 62125695672361) (lf 52232641372183) (lf 3293515)) (node (lf 3025491222364862709779) (lf 4094124061) (lf 140202833862871) (lf 139649252048936)) (node (lf 51129237069845) (lf 13758931077) (lf 62129856897071) (lf 51129237069845)) (node (lf 26940786663461) (lf 1695823) (lf 140203706269886) (lf 26940786663461))) (node (node (lf 13745036271621) (lf 132503030833321) (lf 119311441666201) (lf 3244399)) (node (lf 10268876933) (lf 69823350956091) (lf 9445746397716005191888) (lf 126457259802696)) (node (lf 35736342700049) (lf 113812943986823) (lf 1144045712428351662) (lf 35736342700049)) (node (lf 385069) (lf 13893165199) (lf 3350935) (lf 385069))) (node (node (lf 92918464454789) (lf 3355738132) (lf 122060556427418) (lf 85772107743256)) (node (lf 100615582834823) (lf 1144019321196298414) (lf 56631493189671) (lf 100615582834823)) (node (lf 864779649611399312) (lf 43985364615176) (lf 9445818464107209818288) (lf 864779649611399312)) (node (lf 15906218149) (lf 62127843385361) (lf 3326241) (lf 15906218149)))) (node (node (node (lf 10000375941) (lf 16040583343) (lf 8855378520966094717072) (lf 3326271)) (node (lf 26940249612297) (lf 1531963) (lf 69825498701915) (lf 1376296)) (node (lf 7969822186296669536392) (lf 9445602264933595545760) (lf 1941613) (lf 7969822186296669536392)) (node (lf 56628540137479) (lf 6241755205) (lf 8188035132) (lf 56628540137479))) (node (node (lf 11208351879) (lf 62126769446953) (lf 51682885550102) (lf 3293521)) (node (lf 1220629) (lf 4362575917) (lf 1144037465621479630) (lf 123157516910646)) (node (lf 51131384569877) (lf 56630151028807) (lf 69826438291503) (lf 51131384569877)) (node (lf 26391030841352) (lf 6375989319) (lf 141303419248833) (lf 26391030841352))) (node (node (lf 40134925950981) (lf 106114751733905) (lf 123709622395033) (lf 3187075)) (node (lf 30238247673875) (lf 69823216705591) (lf 9445746397715736690848) (lf 131955757547606)) (node (lf 10625612834976674545680) (lf 127008023109831) (lf 62129722499121) (lf 10625612834976674545680)) (node (lf 1532079) (lf 1712209) (lf 3178773) (lf 1532079))) (node (node (lf 92919001391241) (lf 34638307581975) (lf 6241869853) (lf 105563317338136)) (node (lf 118209782145159) (lf 35738289143856) (lf 56631426072614) (lf 118209782145159)) (node (lf 24741763391493) (lf 7969930299079227113608) (lf 1007699) (lf 24741763391493)) (node (lf 3288719399) (lf 123709085573321) (lf 3326247) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e2377c3430871 0x16aa378c3490942 0xbc40f046f38b16 0x15fc2d542eb85d6) (w 0x1bde25e84428deb 0x133237cc343087d 0x14cc2d446fb8902 0x51c15481328dfb)) (q (w 0x18c08a46ff8282 0x1c0e2c3843a8e03 0x167a382c2670505 0xd4c22247078b16) (w 0x31413a4709896a 0x13ea386c2bb0e17 0x1984318470f89c6 0x1c4e0b986a88e23))) (q (q (w 0x16c238ac5bd09b5 0x117436347178a92 0x1acc14c86b88e33 0xa5c14d86b08e37) (w 0xa5433f46b18e36 0x19ee358867d0cf6 0x169a358c3590891 0x1c7621c871b8afe)) (q (w 0x1c7e36d845f0dcd 0x17a2390c2db0b55 0x59434545e98cc2 0x484392c6a30e47) (w 0x3b62f180ec8e4f 0x1a7a2f1c25503c1 0x1ca6351829b8536 0x81e10582070501)))) (q (q (q (w 0x1382105c331085d 0x99c13b472b882a 0x182432986368e5b 0x1c72397c1d9071a) (w 0x2a1e1c3c3078e 0x175c30543c786b6 0x1614277460b83b2 0x179632e85e48e3b)) (q (w 0x1cc61c083a50705 0xcc424b80d1085d 0x1cd60d3828a8e67 0x1b2a39bc2f303c1) (w 0x16aa39cc16702ca 0x18240ec473b8b22 0x1cf629985ac8c13 0x1cfe153821905ed))) (q (q (w 0xa423a0c3d50aad 0xeb41ca4743835a 0x137c27083d308e6 0x4ae0958476875b) (w 0x3e43a2c0f50015 0x3dc079800a8e8f 0x167a3a5c6c50e93 0x1d3e242874d858e)) (q (w 0xa023a8c4970415 0x34c091475385b6 0xe3438886548eab 0x17323acc5430eaf) (w 0x1d6e00186050cba 0x13b23aec26704e5 0x128c21c475f8afa 0x1d8e16d83028ec3))))) (q (q (q (q (w 0x13ba3b2c2670501 0x175c2ea47678306 0x175e0c181ba8bab 0xc7a3b4c2db0ec9) (w 0xab4190476b85d2 0x1dbe29086c28edb 0x15c23b8c3f309a5 0x15c4297857903e6)) (q (w 0x1dd615e83048ee7 0x16723bbc0e7087d 0x173400147798a4e 0x84418e45cd8b9e) (w 0x148436c45cf8432 0x1df6305865a8ef7 0xdd23bfc3a10b35 0x1e0e033878187e6))) (q (q (w 0x7623adc75b03b1 0x161414046058c0a 0x1e1e16985b68f0b 0xe323c4c57d09d5) (w 0xfe433646338c66 0x16042d5478b87e6 0x17242e380028f1b 0x172617785b08b8f)) (q (w 0x4523c7c0dd087d 0x2fc088479181c6 0x150c16b877c8f27 0x1e562d385ab041a) (w 0xa123cbc2670509 0x4523ccc43d0b0e 0x31c08b479b80ce 0x1e7e0c181bc8f3b)))) (q (q (q (w 0x167a3d0c0950151 0x1e9613a87a38b02 0x1e7a3d3c21b0135 0x6b435947a980ce) (w 0x160413a46b38d72 0x1eb603a80a48f57 0x16723d7c5210b35 0x193a3d8c527058a)) (q (w 0x12bc388c38d0e22 0x1eb604787ac895f 0xc12154c2a9059d 0xb1c34847b3847a) (w 0x1ede2bf84388f6b 0x13b23dcc327085d 0x1ef613b87bb8b0a 0xea62bc83a90ae5))) (q (q (w 0x13ea2b9c067037d 0x1f0621e87bf8b06 0x169a3e1c3f706e9 0x1408147c58a66) (w 0x7c41324103800e 0x85e191831f042e 0x110a132c4b50885 0x3f422447c78962)) (q (w 0xbbc25b85b28f93 0xb2c16681e08f97 0x1f3e27184fc8f9b 0x1f4602280470521) (w 0x1f4e29e853f0e5d 0x4823eac58309fd 0xbb43e6403b8076 0x1daa3ebc323064a)))))) (q (q (q (q (q (w 0x96c12981e10f9a 0x1024270476b8fae 0x1f6e2c585a68fb3 0x137a3eec40509bd) (w 0x136a3efc405096a 0x1d52246c4b1091a 0x14842ce47e180f6 0x1f9616986f28fc7)) (q (w 0x141622485050521 0x10ba3f3c479085d 0x96c0f047e9803a 0xc7c19282e905da) (w 0x1fb619d850e8fd7 0x7823f7c7d50879 0xbbc14647f185d2 0x1fd622684468fe7))) (q (q (w 0xe0a3e5c5bd0f95 0xfdc1bb47f7810e 0x17562ea80028ff3 0xc7a3fdc06506ed) (w 0xa423fec2ad05a6 0xbd439b47ff835e 0x1cde10e828c85eb 0xa2a400c4b7088d)) (q (w 0x159a401c19105a6 0x138c27f480587ee 0xe0a404c343100f 0x19b2405c4150a26) (w 0xb42406c6d90482 0x16a2407c1db03be 0xd7440548118b16 0x205616985b29027)))) (q (q (q (w 0x1c2201fc03f0f4d 0x58c3d6470988a6 0xf0e25483c28f4f 0xa2e9c5d30005) (w 0x174400145cb8b96 0x174630081d88007 0x762300c60303b1 0x18bc1c641d98c0e)) (q (w 0x181e318838c8c07 0xe32317c6350719 0x18e41c646318c6e 0x18d63208426871b) (w 0x1742213c643084d 0x197c30145d18cbe 0x172e33085ca8c07 0x181a300c6610c01))) (q (q (w 0x19742f046078cc2 0x17ee32e85fa8bc3 0x18a2311c65d0c45 0x197431a46298cba) (w 0x177632c85dc8c6b 0xa309c6590c25 0x19640ec40038cb2 0x18be32c862e83b3)) (q (w 0x17d22f6c6530bd9 0x194c31545f58ca6 0x18de329863e8c57 0x194231cc6530c95) (w 0x194c2e9463f8ca6 0x18c632986308ba7 0x17fa30fc6210c3d 0x18842fb45ff8c42))))) (q (q (q (q (w 0x185631086148bef 0x13c2310c1830f79 0x1c7413946418306 0x1c440946438306) (w 0x9ac134875a8c97 0x9e413a81810ca3 0x12cc25c83948ca7 0x197613382748cb3)) (q (w 0xc1232fc2f5051d 0x35c00546618576 0x20123dec0cf0f5b 0xe0a402c2430a42) (w 0x173240bc4150a32 0x10ec21f8423068a 0x206e07b800a9033 0x207625c840509ad))) (q (q (w 0x90612080610381 0xc8a40fc18304e5 0x9643f8482185e2 0x1fc6192831f04a2) (w 0x208e3f18581103d 0x166a412c15b0ee1 0xdda413c4ed0afa 0x66c3ad482987e6)) (q (w 0x9440f04195832a 0x37c2e6482b84b2 0x20be169831a905b 0xe3239dc49f0e75) (w 0x15821f2c3e507de 0x8fc18248318a46 0x20d600185e69067 0x9bc141483781e2)))) (q (q (q (w 0x133241dc0df1073 0xbbc357483d893e 0x161c141483f8d42 0x11f623e883c9083) (w 0xa0241ec3530ded 0x65c14248438b02 0x20b6071882c908b 0x211e34983590d31)) (q (w 0x1f8a424c1690ccd 0xbbc2e0484b8b16 0x186a426c3250636 0xa84427c2e503b2) (w 0xec4010833890a3 0x214e13685888763 0xadc42ac58f0b3d 0x80410185a890af))) (q (q (w 0x8040ff884310b3 0x92c2e8860c9087 0x216e00a84f08497 0x21761fd86030c75) (w 0x189242fc3590885 0x189600a832f0baa 0xe32430c44f088d 0x7fc14346158c2a)) (q (w 0x80414042878402 0x21960f385a090c7 0x166a433c2b110a9 0x21a629483990f12) (w 0x13fa272c4e50b11 0x7fc3e7486b8066 0x138c27647cf8406 0x21be1e284fa90db))))))) (q (q (q (q (q (q (w 0xc44354871877e 0x144c1ac850e90d7 0x21d62a4857890e7 0x216a43bc4e309d5) (w 0xe8c2784185830a 0x164c2d5485b873e 0x15242da487985ae 0x21f6271886a90f7)) (q (w 0x169a43fc06706e9 0x220625284d1077a 0x220e29581e70b39 0x1392442c2d70601) (w 0x1e242ce44e58b2a 0x1e261f083748b2b 0x220e295875f1105 0x2192443c0130379))) (q (q (w 0x15242e2486583d2 0x1ac2444c5b30b6e 0x6bc149488b889e 0xcec24d8444911b) (w 0x195c2a1444581ba 0x224625285aa911f 0x1a72449c5930b51 0x196c2a148958b76)) (q (w 0x226617585b0912f 0x226e28985490a15 0x1822442c2b11109 0xb9a119c2270466) (w 0x3fc22442e78c36 0x1cba44fc35b113b 0xbac2d948a190f2 0x2262452c5bb1147)))) (q (q (q (w 0xdca44cc5bb04b6 0x138c27748a7865a 0x144c2a483a889df 0x22662dd85491132) (w 0x18c2454c44f10bd 0x18ca455c4a5093e 0x159a456c4a5093e 0xf542db48af8a42)) (q (w 0xfc61f884d29163 0x782459c4850999 0x134245ac25b04a6 0xcec22548b787ea) (w 0xd4c1ca48b981ba 0x22f619983849177 0xdf245fc58d0b35 0x1552460c383003a))) (q (q (w 0xe41bf48c3843e 0x231e29986aa918b 0x51a464c54f0ee5 0x15442d848cb812e) (w 0x233e30a8248919b 0xf841b783bf09a1 0x21be19f886e91a3 0x234e194852909d5)) (q (w 0x134246ac4e310dd 0x674140487190e2 0x67c14248d785b2 0x18142e9882d11b3) (w 0xee427d48db8c12 0x21c643888dd877a 0x110a46fc6550a89 0x15fc2cf48e18976))))) (q (q (q (q (w 0x239615e859c91c7 0x22da473c3d506c9 0x35c09148b782b2 0x23ae299856091d3) (w 0xda2476c5330fb5 0x10ac1bf48ef87a6 0x23c623c87068857 0xd92479c5210b29)) (q (w 0xaf447948f5807a 0x23e607d844691ef 0x11c10e85070361 0x23ee1f984d08a0f) (w 0x159a47ec0fb0891 0xf4c1b248ff87f2 0x240e22484471203 0x241629a833f09f5))) (q (q (w 0x241e08e80390245 0xa2c0c887d50ddd 0x1bcc37c82d301ba 0x87c39b47d58686) (w 0x1cde02181b0843f 0x242607080e50ba9 0x242e319838d1032 0xcf41e1c3c30791)) (q (w 0xbd42d943c98a72 0x84610881b0921b 0x10542bd490f8516 0x1f0e03187c29223) (w 0x244e23d849d0999 0x219615f88650609 0xffc26b831909b1 0x105426f4319896a)))) (q (q (q (w 0x245e073843c922b 0x53c48cc0c50221 0x24760ad81109237 0x247e20a845309ad) (w 0x248606c8335085d 0x16ba491c3550a11 0x1241b949258a92 0x153c25c85b4924f)) (q (w 0x24ae16382749253 0x99c385492d818a 0x101e20384de8e17 0xf4e22383d30891) (w 0x13ea497c23d0605 0x124c26d49318a62 0x1c862c587209267 0x1162218045088d))) (q (q (w 0x1122099c4750265 0x230c2d949358086 0x128c39048c38b5e 0x24de15d82748e43) (w 0x15da495c2671255 0xb6c17f42138426 0x24ee03d837e9273 0xa0a3bcc2bf0ef1)) (q (w 0x24fe133893d85b6 0x2b24a0c2bd04e5 0x6d428e4943812e 0x25160aa83008a3b) (w 0x47a4a3c3650885 0x10541c2494981ae 0x253603881209297 0x8242a2494f81ee)))))) (q (q (q (q (q (w 0x254e177828a92a3 0x12fa47ec03d11f9 0x17ec0d249558722 0x256615e830092af) (w 0x16e41c784051191 0x256e38182849193 0xa1416a80b10eb5 0x178a4aec28111ae)) (q (w 0xf41b445e3849a 0x257e1be838507aa 0x258616f82e10e5d 0x13ec27f82090341) (w 0x166c1cf836e92c7 0x13424b2c52507d6 0x199a4b3c375021a 0x56c33c496982ba))) (q (q (w 0x39c381828292d7 0x125c24783948e07 0x1946328827492db 0x167a4b7c58b0e9d) (w 0x7b42d04971858a 0x8841ed855492e7 0xb144b9827292eb 0x76c0ef82ce92e7)) (q (w 0xa1401a843c859f 0x1484413497781d6 0x1c6e38d843a92f3 0x6f24bdc061022d) (w 0x23f4090497d80c2 0x26061d0836e92ff 0x16d2213c62f084d 0xc8a4c1c5310936)))) (q (q (q (w 0x128c2d3498582e6 0x114422149878b16 0x52e0a581169313 0x7524c5c109087d) (w 0x117c395498d831a 0x1ee605f87b88e57 0x263e20a845909c1 0x22041dc857f0ec1)) (q (w 0x264e07a86b09323 0x51c4cac3b1085d 0xbbc07d828e932f 0xab44cb4999852e) (w 0x264e22b89929337 0x2072325c45f0c95 0x114c18c481d8b72 0x220e0f288828633))) (q (q (w 0x21a21e4c4a90791 0xf8c1e448698736 0x267605c84488793 0x1d9a4cfc1830e59) (w 0x21ac3ad476789c6 0x9cc10082a10162 0x1d9414281bb04ee 0x9ca4d0c19904ce)) (q (w 0x99c4d081bb03ce 0x3413b49a18332 0x6640de82671342 0xcba4d0c18309c6) (w 0x62c13b432f8c46 0x66c02881bc8c47 0x108c070843c9347 0x13f24d3c343134b))))) (q (q (q (q (w 0x1e1610182010f0a 0x138c4d4c34309f5 0x26b607381129357 0x26be20a845909ad) (w 0x13824d8c0e10875 0x105422c849302da 0x193c25649b38b7e 0xd0c21e44ad8c0e)) (q (w 0xca429184ea8c9f 0x9bc14244eb8b06 0x39c4ad452381d2 0x116c0b98122936b) (w 0xfd40a984d2936f 0x128c35749b9890a 0x12142d049bb8d4e 0x26fe3af87e2937b))) (q (q (w 0x270633381530d15 0x270e1fc83f50db1 0x11b6233846d0995 0x27160ff82090ac9) (w 0xa0c140803101dd 0x1f1e1ac87c6938f 0x27262c884a70b4d 0x272e25384a90e5d)) (q (w 0x68a4e6c3e10e5d 0x12fa4e7c5d30bfa 0x171c2ec49d188e6 0x6824eac06b13a7) (w 0x15920d0c6050bf6 0x17541c649d787e6 0x276e0aa88b293b3 0x13f24eec1690641)))) (q (q (q (w 0xb843b249df8b0a 0x3f422349e1833a 0x27960c1827693c7 0x279e0b9845509c1) (w 0x27a630186450911 0x244051446b88d6 0xc82415c0751056 0x15820f9c1fb03e6)) (q (w 0x27ae29c85a70776 0x27b6254833d0871 0x9ca076c5cb01d9 0x127431949ef8312) (w 0x80c2a149f18942 0x27d617a85b693e7 0xcd406b845d085d 0x10bc00c837e93ef))) (q (q (w 0x39c14149f9866a 0xf41b149fb84ce 0x27fe0c181c093fb 0x280609080b90245) (w 0x1bf2501c1990ec9 0x149c3974a058b16 0x28260cc81be940f 0x1cde1468737051d)) (q (w 0xdba505c0d7136d 0x5d42704a0d8686 0x28460c8850a941f 0x1e3a509c58b0b35) (w 0x158a3c7c2930676 0x161c48b4a158a42 0x108c2c44a17850a 0x286e074843a9433)))))))) (q (q (q (q (q (q (q (w 0x47a01dc0430075 0xbfa50ec0f5019e 0xb643974a1f857a 0x9a413581949443) (w 0x289602289469447 0x289e16980dd0525 0x1fba034c9d300d1 0x7023f7c34b01d6)) (q (w 0x11c49a49d380ce 0x1512514c1b3126b 0x14dc3974a2b8efa 0x14840c1886c945b) (w 0x28c62c5859c945f 0xfcc1a18967087d 0x258c2e985fc92cf 0x28ce23d87d28bfb))) (q (q (w 0x28d637785831351 0xfcc51bc4a30995 0x28ee06a811c9473 0x1f9a51ec3eb0acd) (w 0x1041b247e7864e 0x28fe06088da8083 0x20b43024a41818e 0x1dde25187769487)) (q (w 0x1f52522c47b0995 0x3044ec47d58946 0x29261348272948f 0x292e252853d0b4d) (w 0x2762526c8830eb5 0x129c21c4a4f894e 0x20da528c3430842 0xd2c4034a5384d6)))) (q (q (q (w 0xe7c269419b8336 0x183a52ac3e906ee 0x92402e80530b96 0x296616b889294af) (w 0x173252dc45909b1 0x166a0cbc605032e 0xf9252ec58d08ca 0x297e26684d108f6)) (q (w 0x1672530c05b0b99 0x1cbc531c58f056a 0x299e0f3872e94cb 0x1582534c23b05fd) (w 0x2562535c56503d2 0xac50b4a6d82b6 0x17e2537c0e7005a 0xe6c2b04a718c02))) (q (q (w 0x68a539c5250b36 0xf944184a7194e2 0xb7416b860894eb 0x29e61fb89c494ef) (w 0x198253dc41b0aed 0x15f427e4661847a 0x29fe29987c514fb 0x15921f8c48107e1)) (q (w 0x12741c64a81841a 0x2a1607585cc9507 0x171e2e385df0195 0x13f23f7c19f0fdd) (w 0x9ca543c205041a 0x2a2617f8765036e 0xdfa41ac835138d 0x7bc2b349c787be))))) (q (q (q (q (w 0x2a361f984ca9517 0x24ba51dc1651475 0x1144223492f82ba 0x1440728112951f) (w 0x2a4e01a81be9523 0x159254ac34f005a 0x10f254bc3c50776 0x2a6648485d50696)) (q (w 0x1f6a234c4690b11 0x12a421c8a9b8782 0x2a7e295859c953b 0x6f40e081ff0349) (w 0x2a8e01a81bc9543 0x2a82552c58f0b39 0x5b43544aa78bfe 0x60c15d82789553))) (q (q (w 0x2ab60c482789557 0xafc54f4aaf8572 0x144c20a837c953f 0xac61588aa49563) (w 0x18124a9c29712a5 0xbbc147495792ae 0x200c39e4aa5852e 0xbb40f0473d94fe)) (q (w 0x2ad61478ab385d2 0x702443c00d110d 0x2a8255bc00d0026 0xf042b04ab98bf2) (w 0x8a43024abb8772 0x5f415c8278957b 0x2b062c8838c957f 0x16aa561c1e90381)))) (q (q (q (w 0x472562c5930542 0x1c7c0b98ac7852e 0x1a2436886e70d8a 0x8dc11586048e3f) (w 0x8d611a8abc9593 0x692524c2b51491 0xcf41a1838d0bfe 0x245622f8914834b)) (q (w 0x6f2551c02d1545 0x2a8c21e80310052 0xe341d085669547 0xb0c13c4abd87ca) (w 0xbbc2d94acb82fa 0x2b3e0cc8500959b 0xc0241cc0e91071 0x3b209fc13f0276))) (q (q (w 0x163c42940ed8162 0x214e38986788b1f 0x159a568c0dd0c9d 0xb643044ad3847e) (w 0x824102881095ab 0x2b664b084ac95af 0x2b6e2de85bb0dc9 0x2b7604285191295)) (q (w 0xbaa554caa90d15 0x2b7e18f832504aa 0x57a027c04f06e9 0xa41ba42318462) (w 0x17c4118860495c3 0xbac2f183228463 0x2b96435896295c7 0x9ca573c2bd0b41)))))) (q (q (q (q (q (w 0xae43044ae98b02 0x2ba42cf4aeb855e 0x117c042881695db 0x2b7622f8adc902f) (w 0x2bbe34581630ccd 0x158a578c5191221 0x14842784af38b32 0xb2c1668ae289e3)) (q (w 0x45256fc5bd15be 0x34c005404b8096 0x59c34840cd819a 0x138c4b14ae382e6) (w 0xf542d74af58bf2 0x105428c857895ef 0x27be15c89ee95f3 0x374351883f051d))) (q (q (w 0xb64117830295f7 0x68e10281a295fb 0x9ca57fc5231072 0x27cc17f4b0183da) (w 0x16fc3b549f38b52 0x2c1642c82fe9607 0xdba583c53b0ac5 0xccc1bf439b8736)) (q (w 0x39c0884b098812 0x2c361ce836e9617 0x27c2587c1690635 0x21645834b118b9a) (w 0x281e2928a06960f 0x273a589c2090b51 0xb745824b15938a 0x2c5e0298112960b)))) (q (q (q (w 0xe041c283cb06d1 0x2c6e298850c9633 0x288258ec7d10015 0xac27f4a2185aa) (w 0x2c861eb837e963f 0x2142417c2ad105d 0x27ec591c285040a 0x205c1d68adc964b)) (q (w 0x103c2704817882a 0x2c9e205857a95bb 0xc9256fc16d15bd 0x2762594c1650f9a) (w 0x1d6a4ecc34b0692 0xcec58d475b833e 0x2b5616a8ad49637 0x9e2595c0571211))) (q (q (w 0x37439e4b2d801e 0xfd43fd473d8876 0x25ee0ac897a8ff7 0x173e14685cf0e6d) (w 0x15e2565cacb0ca5 0x178c0e94b2f8a96 0x2cc607386a08bc7 0x11da597c401165d)) (q (w 0x152c491412d825a 0x248e0c88b1a8a97 0x16ac2d382d70fa5 0x2cce02881149637) (w 0x1e0259ac2690e5d 0x8bc575478180aa 0x28b629a8a2c966f 0x1f1a59cc17d04e5))))) (q (q (q (q (w 0x114447c47c788a6 0x1c9609a872491f3 0x287259dc39f0c49 0x144c2a54a1d88a2) (w 0x2c0e0b68b028a97 0x1e1240bc45f102d 0x9ec57d4785833a 0x2bfe0008afe95f7)) (q (w 0x20aa0d2c3450349 0x168c57d482b82de 0x2cf603389ac95f7 0x44259fc063022d) (w 0x1df42a34b41829a 0x2d0e0c082768a8f 0x46a215c42b0245 0x1fb43b04b4580ea))) (q (q (w 0xbd617a828c8fdb 0x9da5a3c4b30729 0x62c3284b4984d6 0x10ea557caaf04f2) (w 0x8c2174b4b81ca 0x2d3603381168047 0xc0a4c8c99109a1 0x29dc59bc301166e)) (q (w 0x2a860c08aa0969f 0x2d4604780d9028d 0x2d4e0f681e50acd 0x2d5634f80610ccd) (w 0xb9a5abc96b0d45 0x289c18042e783b2 0x29da513c14d1682 0xaec5134b418476)))) (q (q (q (w 0x14c43c7850c944f 0x15fc37a85a705a6 0xc123c7c4a30fda 0x11c23f6c3011682) (w 0x164625384210b22 0x2d0615982c30c11 0x62c311832d0e39 0x108427586328e3b)) (q (w 0xce2275c43b1032 0x75c5754b59874a 0x4a20ebcb4f0fda 0x9a413a47ed8bd2) (w 0xcec2988510969f 0x273a288c43f0e36 0xa845384b5b8846 0x19741028a6f03d6))) (q (q (w 0x1cb44fd8285135a 0x1c6a5aec0e704ce 0xb845ad49239246 0x39c381895b0876) (w 0x9e40f2830496b7 0xd421f4b5f8572 0x2d8e075828516c3 0xc025b2c3270c85)) (q (w 0xf044474b6782b6 0x223e21f871b1032 0x2ae25b4c0530229 0x43c1bb4ab98b96) (w 0xe661cc837296d7 0x2da2599c0e51665 0x83437a4b6981ca 0x1bd6447871b0876))))))) (q (q (q (q (q (q (w 0x39c4ad8b6116b5 0xc0416b8232911f 0xfdc0274b5b860a 0xfde210843a809f) (w 0x4c1394b61894e 0x108c50d4b6d8b8e 0x3b4211843a9437 0x64c3b240ed8b8e)) (q (w 0x3ac4224b6f85c2 0x190c3dc8278908b 0x225e30588968f73 0x2d0406180c90ba5) (w 0x2dc6133881e9683 0x18925b9c0c90c45 0x2a312c27904d6 0x6641424b75819e))) (q (q (w 0x160c21c4b7784ce 0x76c0ee82f696f3 0x2dee0ff824a85ef 0x24925bec3270c81) (w 0x260c3e04b7f8966 0x2e0605c80da9307 0x2e0e22c840909ad 0x205a5c2c5570aed)) (q (w 0xb7c304481782e6 0xfa424184d2970f 0xc0e11383028907 0x21c25c4c1550d15) (w 0x2e3642e8b8b89c6 0xc0a597c513165d 0x286c2e3430385ba 0x5bc14b8322971f)))) (q (q (q (w 0x1f142bf873c9723 0x29fe0cc8a7e8e7b 0x60c40f86250c85 0x2e4e02d89088c4b) (w 0x1c3a02dc05b0f39 0x150a5cac5350692 0x19725cbc5a7041a 0x197209ec13d0276)) (q (w 0x1d2408f4b6d96da 0x13ae19e84ea9733 0x2a12082c0bb0209 0x82446f4a8581d2) (w 0x237e4d588090c0e 0x17525cdc2d50c01 0x2db25cec0c70182 0x3145134b6d84ce))) (q (q (w 0x2cb65968116944f 0x178e2f182e90519 0x1be2420c8410c9d 0x2a1446c4b9f8936) (w 0xb5456a86050ba6 0x100420583949743 0x229e02e88a68803 0x2e8e072834b087d)) (q (w 0x17f24d8c4231361 0x1f022fec343134e 0xaaa5d2c0e50696 0x11c1b14ba785d2) (w 0x10fa023c5090a16 0x2c42e3436389d6 0x164c16f85aa89d7 0x2eae25b87f49753))))) (q (q (q (q (w 0x110a5d6c07b1291 0x64c0cb4baf889a 0x18cc23f85c6832f 0xeec5bc4bb18b9a) (w 0x5742684b7991ba 0x65c41682849767 0x2ed613380c1018e 0x22e608a88b906e9)) (q (w 0x294a39ac2950e69 0x9d4014805d04ce 0x44a529c111022e 0x5443304bb781ba) (w 0x2ee60ab86668cc3 0x110a5ddc4b31599 0x7fc0e04bbd86a6 0x2efe0c180670f3e))) (q (q (w 0x2ef625a84531779 0x402203c4b5080d 0x14e42d64bc1800a 0xd7c2844bc3894a) (w 0x3f400545538aa6 0xb1c3854bc581fe 0x2f1e0ba80aa8e17 0x22ca59cc2c51671)) (q (w 0x2e3c076415382a6 0x2f2623d838c81db 0x454015802d09fd 0x3f405e4bcb90fa) (w 0xfbe1f78830979b 0x215c2cf858d140d 0x28b42b04831890a 0x5b43e6831e979f)))) (q (q (q (w 0x2f4e22a84de97a3 0x2f5621084650871 0x27a21cdc39f0735 0x1c442554bd78746) (w 0x10bc23c85a08e23 0x23e4480844897b3 0x2f62480c45101f6 0x1cba5ecc32709d2)) (q (w 0x18441244bdb877e 0x2f761fa83748c23 0xd925efc3650895 0x12443ec4be18796) (w 0x2f8e25487da8fb3 0x2f4e2de84b717a5 0x22fa5f2c2df1125 0x165c13a48bf88f6))) (q (q (w 0x1eec3114be78b02 0x124c21747bb8316 0x2fae080844697d3 0x136a5f6c4b5175d) (w 0xc125f7c4b10916 0x2d2a121c24302ae 0x12242e98421094e 0x18e406380c50182)) (q (w 0xf5417785b48c73 0x16f425b836517d6 0x1460288a609697 0x2ba2530c5210c41) (w 0x2fae3d882c50312 0x2fc616380c50f49 0xadc1648b070e5d 0x10e215bc48708fe)))))) (q (q (q (q (q (w 0x132a5f9c42114ba 0x2fa25fac3f3093a 0x12d40224be988b6 0x2fe6258804497ef) (w 0x10f238ac1730e29 0xb242ce4bfb8afe 0x283a164c60b140e 0x1f8a507c5bf0836)) (q (w 0x162c50989eb056e 0x3042e542b78a42 0x2ffe3d1881e97fb 0x1a20aec15d0f65) (w 0x13fc0df834b0686 0x1ece37586b7032a 0x17f602e80530bf9 0xfa4600c48109a5))) (q (q (w 0x8e01280229807 0x9605683d10145 0x9443e64c0582d2 0x301e11f8a1e84a3) (w 0x10fa604c2671281 0x16043f14c0b8942 0x14c0188114981b 0x304603388b8981f)) (q (w 0xe521afc35f04c9 0x30562488c138916 0x12c42234c178046 0x306e27886ec9833) (w 0x13fc38782091455 0x124456e4a2b89c6 0x2b745f7839495bb 0x2acc1464c1d8fbe)))) (q (q (q (w 0x7bc0f48304983f 0x1e46029879083df 0x9e2610c2d30e09 0x1332611c0c5058e) (w 0xad40cb4a839506 0x2ce406080c7184b 0x99c142872d0eba 0x3940258248984f)) (q (w 0x182430085d30c1e 0x30a618283010402 0x51a615c17b15d9 0xa0a154c1410552) (w 0xec1484b239646 0x1974362874b052e 0x2c34e82c702e6 0x116c05f80cf01aa))) (q (q (w 0x41c3a5871e8077 0x1adc261836b16e2 0x1adc1638b708e3f 0x1b143a58ac6985b) (w 0x286c4cd8b6c985f 0x116c08384d90936 0x124c2178b590926 0xdac4228c2d0d3a)) (q (w 0xec61782670d6e 0x306a616c45b02e6 0x26cc21783270306 0x1c7a60dc6b70926) (w 0x1b6c60d869d058e 0xec17c845b185a 0x198633086b68077 0x1c7e5ff87e70c85))))) (q (q (q (q (w 0x1b4435b845b057a 0xb4c44647e78076 0x1d2c11382ff0f66 0x1614134826b0d8a) (w 0x9c3308acb0302 0x1a7413c82750cba 0x35455f82bd0016 0x1b443f380bf019e)) (q (w 0xee35b81070076 0x2fc06a8aab0d39 0x1c7c35b42278d6e 0x89e15e822708b6) (w 0x3072330c29712fd 0x208c35b471f8b7e 0xc6419883948e97 0x28ec60c842f132e))) (q (q (w 0xb1c34e80d50926 0x1c7c376874b055a 0x1d1c11386d102e6 0xee22d803b0dc2) (w 0x2fa2113c0d50d39 0x124c52d46e181aa 0x79c0f282788e3f 0xb0416d83008e97)) (q (w 0x1f9e2968b268f67 0x22361c783930931 0x16c2110c2210135 0x2c843d34217842e) (w 0x36a201c07b0806 0x94c2ab40db800a 0xd8444e45718ae2 0x5944108b2892ff)))) (q (q (q (w 0x15c62b8857a9043 0x159a2bdc3f30ac1 0x9443f84a5b846e 0xf6c11042518fae) (w 0x17402985cc8443 0xa0c2fc81a287b7 0x16ec4924aab850a 0x24c649885b69643)) (q (w 0x10ba37bc3cb0ded 0x21ac46c43398672 0x2ca6038837e91b3 0x201a4aac38f12a9) (w 0x98c4ee4be98322 0x2e5e5cb85aa93bb 0xf842d383c106dd 0xb41a843c1894a))) (q (q (w 0x11221a8c36f06ee 0x3f4148436186c2 0x98c2df8a7a9837 0x30b660c88ba94f7) (w 0x11223f4c0d70fd1 0x2a1c2d44c2f807a 0x1cbc15f82e29863 0x16ac3ed820d158a)) (q (w 0xafe318861d0b16 0x36a619c5bf15b9 0x37422340db8012 0x1c060ac8700986b) (w 0x21ea61bc3db0229 0x1c37f487b8b76 0x30ee1ed86329873 0x222a497c2db125d))))))))) (q (q (q (q (q (q (q (q (w 0x2ff261ec335178a 0xee45bc4bfd818e 0x2646251899096f3 0xf4c224837911e9) (w 0x1de42c08b3886f3 0x31c007872c91eb 0x8343be4c3f8f3a 0x27243798b97158a)) (q (w 0x2b923bec58b094e 0x2b1621f84390b06 0x1ed23ffc0ff0ffd 0x11943ac47b5857a) (w 0x16a4101855d078a 0x23941d182ff0b56 0x80e15e87070b16 0x1652572c4910729))) (q (q (w 0x11745d64c41857a 0xcc42058384975b 0x8041ce872e9887 0x219c18283010b42) (w 0xac3cc486590ca 0x3140a54799805a 0x27cc1d187568297 0x11942c587070b3a)) (q (w 0x1bcc1e2858b0b3e 0x254438747579022 0x11ec4e64951900e 0x273637d84cd09a2) (w 0x27ce14181a30509 0x2c32498c57d1261 0xe6c2e98a130656 0xcae29f87d30c12)))) (q (q (q (w 0x9b42c784f50501 0x2104253832b086a 0x1fbc1a186f31072 0x1bbc210832a8503) (w 0xa0416f85a51436 0xdba140c3430fde 0xcae31883bd065a 0xe6c509839d1301)) (q (w 0xef457085cc886b 0x1084211872f0656 0x272c3ed843f0872 0x1f6a195c6090c0a) (w 0x1cd227ac6f3041a 0x774415458f85da 0x20ae2488b828e6b 0x2f4a40bc5bf102d))) (q (q (w 0x3dc330484182e6 0x260619e8c0a8cc3 0x17f2570c0c11691 0x2d2c1b345fd80ce) (w 0x2c36068820a86cf 0x2b405282150135 0x98414a81cc814b 0x16fc0b98914842b)) (q (w 0x2d262dc8b7e922b 0x5cc48a84730e55 0x164609285909697 0x196c1c684a7172d) (w 0x7b43ae4ac19582 0x284a5bfc2c51462 0x162c50382c90912 0xb263018645071a))))) (q (q (q (q (w 0x19162c684650b3d 0x7740ef855513e9 0x2407e8bde83bb 0x27d62c587ae8aab) (w 0x2a431c8630375 0xa841414b8381f2 0x12dc02242a38546 0x2a6e1df8a9a97a7)) (q (w 0x4e609c813b0e0d 0xef61de83bb0fb5 0x140201dc03b0d11 0x9d2605c205041a) (w 0x1ff613382830ffa 0x1f4414885050361 0xeb44a545058882 0x2ad40ed8504875b))) (q (q (w 0x124c49045058892 0x13e627c871a988b 0x2e8238dc07d1319 0xbbc10b498d91ae) (w 0x2e860c085d4842f 0x1cb23ccc0290f31 0x21d25a0c75d1682 0x52418248758b76)) (q (w 0x3e422b894c988f 0x115407a8800929b 0x178e0d685e29893 0x2e4e0888b93022d) (w 0x12741c683e51801 0x48a52fca5f0942 0x128c27a4c0181aa 0xf6c1cc83749897)))) (q (q (q (w 0x151432a86570c0e 0x15162dc89ae8733 0xf92626cabb0871 0xdda45fc521117e) (w 0x1e22627c32910d2 0xcdc2174789867a 0x87e10f8736866f 0x251245ec07d1179)) (q (w 0x2da42ea494585b6 0x31461f084d096d3 0x134a069c0d31689 0xe742cd486590ca) (w 0x85a5a2c4810996 0x85e2de8adf04a2 0x296a56fc2d90ba1 0x27c1224a5b8a4e))) (q (q (w 0x315625084ca98a7 0x2c5a62bc33b175d 0xe942174b1781c6 0x31661c988c2874b) (w 0x218a020c3d70081 0x12e43ee48638326 0x1f7625987148973 0xe523bfc39f0efd)) (q (w 0x37c46d4405880a 0x2fe45fb839498b7 0x2fbe2268bee97ef 0x164c13682df0549) (w 0x47403f829c84db 0x56c1824bf98236 0x317e3bf872e98bb 0x2a61ecc3d0701)))))) (q (q (q (q (q (w 0x14843204c6186c2 0x3196248833698c7 0x3162633c0f906c1 0x3440054c598976) (w 0x6f2635c0d918d3 0x2ddc0c1872d0216 0x2d144b04c6d8332 0x31be2c58b7f0de6)) (q (w 0x14fc0ce8785041d 0x20b2638c2e1040e 0x210c1074c73987e 0x12ec09583c698eb) (w 0xb9415a865c8257 0x18c44ec861d018e 0x15fc2108349168a 0x27ec21d89b1087e))) (q (q (w 0x99c0738285033a 0x215615a88548c3b 0x309a63bc2e50902 0x5b44994c278306) (w 0x31e623c8bfe9267 0x11e42cc8b7d085d 0xd64594800a96fb 0x1d6a594c4571326)) (q (w 0x99c3828285040a 0x82e248820a8eb7 0x1e8a63dc4850d35 0x1e8e49682c7090a) (w 0x1bca50cc26b1431 0x145c2f14c7d9396 0x1c6c29745e3852a 0x98428c8911117a)))) (q (q (q (w 0x1c6e20a85bf052a 0x319245ec4b71219 0x11041ca8b090032 0x2ad422984b50962) (w 0x2c261d9852e921b 0x24442bb8513043d 0x87e20a85bf062a 0x230628983591181)) (q (w 0x10545de85570af1 0x155c3a08bec98ff 0xd4c25a83dc8e83 0x12c424584d686a7) (w 0x15dc2968353072a 0xbbc17680990e82 0x173c0ba830f1566 0x23042df80050fd6))) (q (q (w 0xf76229871b082a 0x7ec25ac7410aed 0x16fc55982ed060e 0x94c39b4307882a) (w 0x16fc10f83228e6f 0x2c24486891e843f 0x87a3a0c5bf03f6 0x173c3a083070e6e)) (q (w 0x1c6c20a88c10f96 0xf7210fc5bf08a6 0x23043e5821f060e 0x15da10fc41508a6) (w 0x13842ab83950766 0xc2c18687091832 0x23042df828905da 0x304a144c41508a6))))) (q (q (q (q (w 0x7cc0ba809906a6 0x2660028b090766 0x28c20f9c2c70ced 0xaac0f04307858e) (w 0xc4c1ca81310a5a 0xc6427084b102da 0x1c2b48099123e 0x114c10f82890b7e)) (q (w 0x16fc63f84b5082a 0x26620a84531182 0x1f7c27084950729 0x4c62df816d091a) (w 0x16fc26a882b1825 0xc2e31086b68557 0xc4e18386210d19 0x2fc632430b8616))) (q (q (w 0xed400f8c648633 0xccc18c830b0a3e 0x188218cc41508a6 0x1a2434e86b7018a) (w 0x12c418c83948667 0xc8438d82ab123e 0x10542298131101e 0x87c14485bf0132)) (q (w 0x13842588ae48133 0x87c04c831709be 0x16fc20a8453177a 0x2eec41583948133) (w 0x16fc5de8099096e 0x4c612d87e68133 0x27e4260889906d1 0xe4422c882b0922)))) (q (q (q (w 0x1420a85bf071e 0x24a41ca421f8132 0xa262df82ef1776 0xda400c85131295) (w 0xe5424589f9085e 0xcd422c8005082a 0xc661aa8ab08557 0xc3e1878317121d)) (q (w 0x15dc28f8a130665 0x26bc23c8103061e 0x23bc1ea891509be 0xa2400284150b7e) (w 0xaac18c871b188a 0x1c1a081c459066a 0xaae34586af058e 0x311408189f908f2))) (q (q (w 0x40e144841508b2 0xc5e26f847309c1 0x1ab404c821f0205 0x11e44d982aa8133) (w 0x45a081c5bf131e 0x314554421f96aa 0x146410fc21f0557 0x52410f43198292)) (q (w 0x26ba10fc4c302ea 0x2cbc1ec895f0852 0xc6410f826115f2 0x116420a85bf0986) (w 0xa240818175072a 0x87e26188528207 0xab418f829703e5 0x162c37982d30b3e))))))) (q (q (q (q (q (q (w 0x263c26f84790936 0x10542df803b043e 0x21da01dc9b308b2 0x257c28f8685064e) (w 0x205c57c8af1165e 0x40c01d82610a32 0xa2420a85bf072a 0x6b410a403b88b2)) (q (w 0x14bc0ed81f70aae 0x98428c8af915e2 0x141c3fb41038b7e 0xc1c33b41af835e) (w 0xaac08841f38d12 0x10b405e80dd03e6 0xd7400580871296 0x26cc261851f0a1e))) (q (q (w 0x26bc23a83170292 0xe4c0818773035e 0x16fc5a5848b141e 0x22d205ec41508b2) (w 0x2f44888315174e 0x105422c83170512 0x16fc24589af08ea 0x15c40ed852e817b)) (q (w 0x16fc3b980bd0aae 0x2f61c98289082a 0x283c05e83190cf1 0xec5a5848b062e) (w 0x116420a85bf0986 0x2f623c874c8077 0xee04c803b0d59 0x2ef45e28c190729)))) (q (q (q (w 0x30b43e4410388a6 0xea0d7c45301fa 0xc2a01dc0990206 0xa4c28385770a3e) (w 0x252c282830f061a 0x21c05f80b90f92 0x12dc507842f0016 0x12443ec8331113e)) (q (w 0x10542df89b31056 0x227a043c4f308a6 0x14b45c2410388a6 0xba455982ed116a) (w 0xa5c04341f3871e 0x114c40081f3051e 0x2c07e85bf082a 0xa3c14a84f30206))) (q (q (w 0x2c07e880103e6 0x10542df84f30206 0x2f1455a408788a6 0x16fc14a85190262) (w 0x15dc3e5855683ef 0x96c3f3852d0a26 0x10542df8ab503b6 0x25f43384215871e)) (q (w 0x6c4108821b178e 0xde40f982930322 0x1ad434281831002 0x10542df85130206) (w 0x7dc10a829708a6 0x13840b6884683e7 0x147c1d987c9060e 0x40c37585710016))))) (q (q (q (q (w 0x22f4229838f082a 0x1ac42df81f30262 0x21e0438bc508a6 0x2e02081c4590415) (w 0x26cc3ec810302e6 0x155a0f9c5bf08b2 0x163c57c81310cbe 0xa5413085190e86)) (q (w 0x17220fbc38f0b7e 0x226414981b1043a 0x130417780db03ee 0x20ac3ec810302e6) (w 0x21c0f984591366 0x26401d838f0722 0xee35286ad0b7e 0x110a043c44d1839))) (q (q (w 0x7b413c409986ce 0x28ca06dc2c51462 0x185c17141f38902 0x31c52341f78c02) (w 0xc0c5758b5a8417 0x8561e7841c8423 0x2da210dc58111c9 0x75a10ec0c70182)) (q (w 0x2fc5be421f9156 0xa260c188270c42 0x138210ac3ab0429 0x86c13a42ab8822) (w 0x85e0b682168437 0x31e4174c1830f71 0xe3410e8b9285db 0x134437d847b07c2)))) (q (q (q (w 0x2f14630421d899a 0xc3629089be8617 0x2ae2187c4150759 0xcf41954315981e) (w 0xfda199c7950633 0xb1c4de4353893a 0xe544b6833686bb 0xd9e15e865c866f)) (q (w 0xde60758345087d 0x29921c7caff0195 0x99c54443918f62 0x2e0c2234393857a) (w 0x9cc1628c248757 0xeac07a8446875b 0x16545ec830c8757 0xb6c1c943b38a42))) (q (q (w 0xf763af88e4879f 0x1a9a1fbc4850b8d 0x5ac155441181ce 0x123420383948557) (w 0x19ca155c16b0556 0x14e450344079386 0x10a602e879c883b 0xa12216c4090729)) (q (w 0x1c121d6c267075a 0x2ed459e4473905a 0x39c14281930c0a 0x2c042ce44b584ce) (w 0x2ce425a44d5858a 0x2ed430244b584ce 0x99c59c865d09c3 0x110c57b8a248a0b)))))) (q (q (q (q (q (w 0x1c1c09d82748a0f 0x4ee16082670f66 0x2c62289c2d515bd 0x1c5e0452d866a) (w 0x37461085b28a5f 0x18ca2b4c4470aaf 0x3244bb85cd0a52 0x16842bf858d0186)) (q (w 0x99c163859f0cba 0x167c1dc87b68ae3 0x1d421dcc2c70ae2 0x98c4a1458f81aa) (w 0x113c586459582d2 0xa1c54045c9892e 0x1740638112850f 0xe5460a87dc8b9f))) (q (q (w 0x1bcc4b082be8cbf 0xadc4f489f4857f 0x12a417082c88d1b 0x1f6c4088be514e6) (w 0x2f82358c58b1392 0x2543d080a3007a 0x84c2d8403d8082 0x269c61d42138aa2)) (q (w 0x2d7c59a82748aa3 0x16c618083050402 0x135235ac47b0999 0x35c63247098b0e) (w 0x2694527471b88b6 0x159239bc435087e 0x212a3a0c53b10b2 0x24b40944743856a)))) (q (q (q (w 0x10cc13580c1016e 0x20642e685ed094e 0x1d043a186050c12 0x162c3d8873706da) (w 0x176a094c3c900a6 0x3145af45db8fda 0x7945744737829a 0xae40f7830511ca)) (q (w 0xb241f98a5a8e9b 0xfac1bb475f8e5e 0x216450a47958efe 0x19023d9c58b0a76) (w 0x1ecc503875f0efe 0x2b4a320c3c90b16 0x2a1430d82e30a42 0xdb452d860503b2))) (q (q (w 0x10e437984f50876 0x17c3208421094e 0xdb637b884080bf 0x1caa320c0f91115) (w 0x5cc20a85bf0856 0x1bcc1e287108857 0x44a3afc58b0b52 0x179c07747b7905a)) (q (w 0x5f413c40038006 0x52e031814a81df 0x290a2f3ca6311b5 0x1ee6133828516de) (w 0x1ee23eec0c71685 0x6040be876505be 0xa8442c8a668f73 0x28c44f5856314ba))))) (q (q (q (q (w 0x162c53987db1022 0x15c624285708fcf 0x15c425083b90995 0x23cc34343b9890a) (w 0xffe1ff842c8ae3 0x10b61ac893b1651 0x1c5a3f6c44f1079 0x70c14847f78b72)) (q (w 0xdf42ba8441038e 0xcc428c8531070a 0xbb41ca869f0b4e 0x126c15e8a310a3e) (w 0x248463441c38b16 0xdac15b803a838f 0xa545f482908aeb 0xec16388230d6e))) (q (q (w 0x1f2c1b585750dd6 0x26741ac833b0172 0x1f9a35bc10308a6 0xec400c5330a42) (w 0xd6435b86990d3a 0x40c1b585c9133a 0x1a622e4c7cb08a6 0xc4c3f385e30a66)) (q (w 0x10bc29080bf0032 0xec0058c45066a 0x1f2c34e431386d6 0x227c0058c450626) (w 0x3034496431388a6 0xb1c3e586890bc7 0xdac01d800b13ee 0x1ade1898453113e)))) (q (q (q (w 0xc4e35b85750625 0xc4e18985c9035d 0x1aac47681c30d59 0x12c424d8bbd08a6) (w 0xd6420486a30d5e 0x278c3e481af096e 0x86a0d7c31308a6 0x2c00f83b50a3e)) (q (w 0x1a8c19882bd017e 0x6bc20481030626 0x170a0e1c453113e 0x5dc053856d03ba) (w 0x29e26b84d9070a 0x7740bb85c309b5 0x26c0538415082e 0x6400f812f03be))) (q (q (w 0xe5421784b108ee 0x227c62289f7066a 0x6bc1898bbd08a6 0x114c44f800b0386) (w 0x1f1c1ca401f835e 0x7e5de81c3003e 0xd6c053c8c50891 0x1974163868a825f)) (q (w 0x71c08141778d42 0x114c2048331025e 0x2fc00f8176825f 0x1122097c12f0206) (w 0x4040bbcc191176 0x4bc00f845317ee 0x114c05c8176803f 0x2a00fc01f025e)))))))) (q (q (q (q (q (q (q (w 0x27dc097845317ee 0x2a00fc01f019e 0x2fdc21780b9866a 0x7e229812f003e) (w 0x12c422380bb08ed 0x4bc5de801f072a 0x22ec132401f88a6 0x12442458453072a)) (q (w 0x248c21f401f803e 0x261c35840bb92b6 0x16bc18885b6825f 0x6be4b0881082ef) (w 0x28c20e1c4bb0b5d 0x5f416281bb03d2 0x173437d863283bb 0x2b0a0efc0c70212))) (q (q (w 0xe9c38a426582fa 0x1d22188c4b71082 0x6643b443138fc2 0x1026440872e876b) (w 0x94e2dd82530639 0x836104820d0ec9 0x292220bc22b0aca 0x16042ce44538306)) (q (w 0xb1c347447784ea 0xe9e1d384988963 0x126616384850f49 0x104659884110d79) (w 0x26d43bb84f9111d 0x135e06384a301ce 0x2e7227cc5bb1199 0x15b652f8b931666)))) (q (q (q (w 0x14d41a487bf0871 0x105438f45758942 0x10bc19388f68b93 0x4a602e81288d63) (w 0x187c21d80e705c5 0x187e3ac8ac10842 0x102235bc3f51765 0x120423d81e9110a)) (q (w 0x23940ad8b05060a 0x7a62c582bd0e0e 0x158a204c4971195 0xae411d827303da) (w 0x158e01a81a083db 0x1d7237dc2af169d 0xf8c2b0471583ca 0x1d044e28a7c8f7f))) (q (q (w 0x3f422547c98a66 0x1d9401887048fcf 0x20ae2c08972902f 0x13a1e0c3c10c65) (w 0x205c538483d806a 0x17e416c8b9a90a7 0x405889f30e0a 0x108c327487784ce)) (q (w 0x22d64c6827f0847 0x22f61708b130ec9 0x231602d85d30421 0x1a1c372815b0ee9) (w 0xb744e548cd8d9e 0x28144768a7314b2 0x1de62c587790a66 0xef429e84a90785))))) (q (q (q (q (w 0x23b654f8a768787 0x1c32477c2db0405 0x2dfc5c3470d84ce 0x298c30448f385c2) (w 0x15dc29885a8921b 0x7560ea869e8aef 0x1b6c33a89b90d39 0x101e3c58406921f)) (q (w 0x1bca3c5c8e70b6d 0x270435448e78946 0x1be037869e9223 0x1cd405683d10135) (w 0x1d40b781db04b2 0x125420789e680eb 0x112458e86a087a3 0x125650e800b01f2))) (q (q (w 0x125432e82c70e45 0x3e408f80bf0242 0x7460e8869e8e6b 0xe5248ac9930015) (w 0x64450b45538aa6 0x39c284850b0676 0xf760c183dc8a13 0xdb2150c2a11125)) (q (w 0xf1444b436d88aa 0x1cdc10086509127 0x44418280290602 0x1cde06282bb022e) (w 0x205c275c01309d5 0x3112491c705123f 0x53433c492988b2 0x25ac354493b8d16)))) (q (q (q (w 0x257e29887c09287 0x1ad24b5c5f502c1 0x146434f497d8c8a 0x34e0b180d28a33) (w 0x1f6219bc0d9066d 0x104c2ca47d988b2 0x217e25e885e8b2b 0x94a188c4550621)) (q (w 0xbc427c425385e2 0x9460b4825089f3 0x1d2216c4570859 0x14ec20e4075800a) (w 0x86e15e821a883b 0xf0a4c7c58b1609 0x138c5e543c38692 0x1df61c5877c933b))) (q (q (w 0x1a7a144c28905d9 0x95c34f425584aa 0x6360c6869e84af 0x1a7a126c24d0d3d) (w 0x98434f425f84be 0x145628a869e84c3 0x1a7a28bc5170d3d 0x93c34f4295852a)) (q (w 0x1fe03f869e849f 0x1a7a041c0830d3d 0x1e434f4085810a 0x1de03b869e80f3) (w 0x1a7a036c06d0d3d 0xa6434f407380e6 0x7260e4869e8533 0x1a7a0d3c1a70d3d)))))) (q (q (q (q (q (w 0x6b434f41a98352 0x1f603e869e835b 0x1a7a0e2c1c50d3d 0x73434f41ab8356) (w 0x72e0e5869e839b 0x1a7a0e9c1d30d3d 0x6d40d841cf839e 0x146e0da851a8363)) (q (w 0x22a044c1b50111 0x6d414e408b836a 0xb141328a30836b 0x1a7e13081d2853b) (w 0xe02287c1ad0a1d 0x30c21c0c457010a 0xa6c41049a58a7e 0x26be2dd82611043))) (q (q (w 0x2ce05983f711c5 0xbb21fbc8ab172d 0xc452648e3857a 0x1ea45df89ff1492) (w 0x3044dac0670306 0x1e6e02d8b4d0f36 0x9e42c2859909d9 0x42461349bd84ee)) (q (w 0x220c5bd49bf933e 0x2624e1c1c1037a 0x266226801f096e 0xc8a4e4c2bd0f49) (w 0x27e613089e7852a 0x9cc31285871545 0x283e06d81f68c4b 0x2192462cb331189)))) (q (q (q (w 0x191626983bb0c8a 0x25442108a990cb5 0x25464d3834311be 0x5fc4e98237172d) (w 0x15fc1a189610346 0x256c21f87031032 0x18cc2fd843b06f2 0x39c5b086070caa)) (q (w 0xd0c2e789ce82ff 0x3c13b41a3806a 0x2a319c0c70226 0x6c0e287039836) (w 0xa6403c87028037 0x1a7e14a869e838b 0x744146818d1565 0x2a8c55c4703852a))) (q (q (w 0xaec59687369033 0x25860a68737818a 0x129426287410e5d 0x1c3a262c58b0902) (w 0x93c0f04a178a7a 0x6d404241e184ae 0x14b212bc11d0236 0x1fca296c00508ba)) (q (w 0x2923f9c1ad052a 0x14d43df4a258116 0x2b401b80a88a6b 0x245c27b8796806f) (w 0x22a056c58301ce 0x149451e40198032 0x19343068489048a 0x1aba045c60b0ba2))))) (q (q (q (q (w 0xadc34544f78b7a 0x1e52519c6ad0f7f 0x14e42c589e90252 0x107251ecb61025e) (w 0x28f43838a130546 0x4bc5b08a33026a 0x13dc35086ad0d4a 0x104435385bf0986)) (q (w 0x13de15b86ac8547 0x28f62de85bf0d5e 0x16f42df83b30dd9 0x3544cd80d508b6) (w 0x5cc34e845b0926 0x28f42de82a30cf2 0x3544cd884a9487 0x1ab4345845b0926))) (q (q (w 0x5cc51e8a431337 0xa8e15185bf0cf2 0x1c1c23f84870591 0x28f60678ac68593) (w 0x482505c0791415 0x28f240dca011036 0x743a44a3d81e6 0x1b8406a8a3b0246)) (q (w 0x7622d829702e6 0x1ab2521c0dd0521 0x7da463c811118e 0x1ec427a86f30e86) (w 0x10dc0944a478b16 0x4a62c584350f2a 0x168c21889bb0d19 0x1a941e486790252)))) (q (q (q (w 0x6b41464129894e 0x1ec43a1872e8d1b 0x18c0454a4d8b16 0xc1c53188e500ce) (w 0x14945a287950b36 0x162c3d883c9149a 0x5c1bb408b89ea 0x239406382790ab6)) (q (w 0x7dc1ed85cd057a 0x291a2adc7b10c0a 0x5fc072855b10f2 0x26c4045838916c2) (w 0x4a43ed84f50de6 0x19e4352858b0792 0x6b452185108117 0x206c037800a8253))) (q (q (w 0x1c4c5058a3d02ff 0x2f5a1c4c45b0532 0x23944c782d70592 0x1a8c15e87070406) (w 0x26ec354858b0712 0x168c14c8129094e 0x255a164c3c90862 0xcac02f81bf068a)) (q (w 0x23d416b823f0a4a 0xaf410188e5131e 0x31f2195c6a30b16 0x162c02f81f70f2a) (w 0x7462586a880bf 0xb1c15a868b00be 0xbe42c587b11096 0x17e13d82c90656))))))) (q (q (q (q (q (q (w 0x128c51c847b18dd 0x1a2c392899b0d52 0x156435084f711de 0x22c02f83c90116) (w 0x200a02fc6ab0d4a 0x140446380dd052e 0xd0c3bc87c10d46 0x13cc04585590d4a)) (q (w 0x1a82045c05f0a66 0x22c02f8533025e 0xa2c49a890280bf 0x1e44a4408b81f6) (w 0xcae29082888593 0xa2a1c4c06f0e69 0x29a21e4c1ab01fe 0xcac37244f78572))) (q (q (w 0xc455c4501889e 0x1c74089826b1446 0x1ea4033818313ca 0x157c01a887e8a23) (w 0x161451184ed1572 0x31c06087a900ce 0x60c4e982370a22 0xb4c52e86f28ab7)) (q (w 0x1e5419089eb0722 0xab42e0858b0a42 0x1a5c0b4855b103e 0x8dc3658511018a) (w 0x2efc4e98225047e 0x90433785a300ce 0x182211bc1830dca 0x2984583885b0c72)))) (q (q (q (w 0x2fac4fa884b056a 0x140436e858b0a42 0x1b940c182370daa 0x227c634842e846f) (w 0xcc089423f889e 0xbbc4f3402d805a 0xc864b689208483 0xc84470848f0255)) (q (w 0x1ce40a1412b8fda 0x1daa0a1c2ad057a 0x15ac0e1448f852e 0x2fc3d545018ade) (w 0x72a2adc3b30fc6 0x254a2afc17b044a 0xeca07bc0f70356 0x30f22b5c65d017e))) (q (q (w 0xdfa2b7c51706b2 0x24c43d743a7874e 0x1447e87348b37 0xa6c1c4466f852e) (w 0x1c0c0c74389800a 0x6b40e981d104aa 0x1ef408f46d58a2e 0x1c76474881a8e07)) (q (w 0x71201cc039185d 0x8640d841c5835a 0x86607e8c1b051e 0x474090806f0199) (w 0x6b428a81d2819b 0x285410485d68e6b 0x24403a476b8456 0x5c00a872c80eb))))) (q (q (q (q (w 0x2fac531884e802b 0xad45a740178a42 0x10f41df843a8123 0x29245d0838c877f) (w 0x15823bcca070a4a 0x16da3d5ca5b0a8e 0x1ebe1a1895f173e 0x2a92401c96515b1)) (q (w 0x6b414848c781e6 0x9f613e88b491d3 0x204245ac1ab0521 0x194216ec2dd0a7e) (w 0xf6a000c0010182 0x2a1c5ed48f5934e 0x1f4c2d4870f0fb6 0x13b22d4c58b09c6))) (q (q (w 0x2e8a47ec52b0312 0x13412549358946 0x30c0cb85d7037a 0x218c16182b31682) (w 0x2dcc5b8818313ca 0x10c0d8404d84ce 0x98412d82f5156a 0xa54177831d04a6)) (q (w 0x9840c681ce8087 0x63603e8519114a 0x6c617782950791 0x1cc28c81ab0d3d) (w 0x63e0fa818e837b 0x7d62a786f70af1 0x94a159c1a70519 0x14645934253901e)))) (q (q (q (w 0x8f611e8a088587 0xf2625b8bd3128d 0x229c1ba8b7912a1 0x138c1a185fd11a6) (w 0x107c03a88a28a9f 0x115442083110756 0xc9203ac4b706da 0x2612188c29b02e6)) (q (w 0x1c2c34c436d8536 0x2b7432f441f8d0a 0x13722fec45b02e6 0x1012259c48b0966) (w 0x145413088750752 0x5fa26ec5491692 0x5cc51e82971416 0xf441ca417f88b6))) (q (q (w 0xf460b987df091a 0x5fc0e6873f06d9 0x1454130829b0622 0x136c24583fe891b) (w 0x1f6432c845909be 0x1dcc1ec84c089b7 0xc5e61984df062e 0x89405582150145)) (q (w 0x28e29889750aca 0x1be03780790015 0x2a2a055c5d3166d 0x20ec05541e783ce) (w 0x75603f81d48157 0x11a210acb5f18b5 0x235439743d988ce 0x300c4be82d5139a)))))) (q (q (q (q (q (w 0x235c15e89590e9a 0x2e2c303446984ce 0x25f410082490c1e 0xaf453687750e9a) (w 0x5ac333465f82b6 0x1bde15987cc82d7 0x19f433b82ef0086 0x10e2dd82f90cf6)) (q (w 0x1fe210bc295042d 0x34396473f80b2 0x1dce00a8829001e 0x11ec2408599179d) (w 0x1d560b287548b33 0x28341ba877f0aa1 0x15461a183f30aea 0x1f84500894d0015))) (q (q (w 0x3743ad47d988ae 0x1fe663981108fbf 0x197416a823b147d 0x2bf41338b6718ba) (w 0x206a11dc15b187e 0x59c04282990fc2 0x14a457347e188be 0x13be00884ee901f)) (q (w 0xa6c04281650fb1 0x206e12f8b0e8fb3 0x21060888b2b022d 0x5b4191824d17a1) (w 0x21d6290835c849b 0x117c0b9830f0855 0xc3e28c80850536 0x238442f87310729)))) (q (q (q (w 0xd6428b808508ae 0x1bc0f087348857 0xa4414680f305e6 0x2492146c1ad0532) (w 0x142a148c5b9096e 0x14542a482f3835a 0x1dcc1f98b1488bf 0x16ec0e185528a17)) (q (w 0x10ac03a41c38a92 0x2a03ac5bd09ba 0x74a215c07300fa 0x93e28a824f0352) (w 0x152428a83a90385 0x177a0e1c2610b76 0x4c06589230a26 0x182c29082b08197))) (q (q (w 0x317452f874d045e 0x32a117c2bd02b6 0xac60c480cb90ee 0x17321d4c345009d) (w 0x23ea26ec5fb15fe 0x22ba289cc0313e2 0x197404881eb0462 0x3b61dc80ed0e5a)) (q (w 0x2a143828287002d 0x177e40a8a028aa7 0xa3c0c3470f01 0xe5bb87810ee6) (w 0x232a42fcc3516ed 0xd041ba487782c6 0x1cb202ac3e300aa 0x79c42843418372))))) (q (q (q (q (w 0x229e4a188fa9147 0xe4240ac815180d 0xe463b585211576 0x267a465c49d1489) (w 0x235613388450b8e 0x2e42034c18100d1 0x2c414248e185de 0x99c59c40b184de)) (q (w 0x1ede3db860484df 0xb6416a82bd0a09 0x18960c18624928f 0x11444c480450f15) (w 0x252615e856a8f17 0x30224a6c4510d5a 0x253435149239246 0xaf42ad494d8d42))) (q (q (w 0x235c10a891c92a3 0x295a10ac15b04ce 0x248c1b3491d80c6 0x1b403b800a9247) (w 0x2b5400085d280db 0x14c44eb81ed05f6 0x2ac57e82d30b6a 0x56c47d849b04ce)) (q (w 0x1aac15e823a80ef 0x19e435486a10d5a 0x22a055c94d0d46 0x1a02045c4510532) (w 0x19e20f6c687114e 0xbee055823b91f2 0x240028b1d1139 0x16d648084510532)))) (q (q (q (w 0x2ac17d849b03da 0x7b605585b50d06 0x300c25785210a69 0x23ec3b884650d56) (w 0x1a940ad84310b46 0x1a920f6c1ed0d5a 0xbee0ad849b11f6 0x7b635181ed0d51)) (q (w 0x14d63f685c51185 0x2eb42248a1d078d 0x113c14c80fb010a 0x11e4490823e8b6b) (w 0x250c45984cd0cee 0x2276227867f0d06 0x71c453c7a30d15 0x227c2668479085e))) (q (q (w 0x16d44a18331089e 0x126c2da889d0d46 0x31641ca83310a6a 0x2ac0f687ed0b8a) (w 0xb5435040ab8d52 0x1a941008c030e5e 0x1dd43a6830112fa 0x1e9c4b441ed857a)) (q (w 0x2c1db81ed1712 0x1045f080f506ca 0x11444c48447008a 0x1a144a184688083) (w 0xede020867d0d02 0xb044ed84850c89 0x1c14169878a8583 0x14d6228844701ba)))))))))) (q (q (q (q (q (q (w 0x1aa2322c6b90cfe 0x24721dbc645076e 0x234445c80110002 0x11a4355400187c2) (w 0x460ad86a50d42 0x30fc32e82af0429 0x44354421582b6 0x156c3614011876e)) (q (w 0x1e1c38243b7889a 0x37415e83b70c8b 0x8ec5d783d51756 0x240432286b8876f) (w 0x3745e983b70cfe 0x11341e483d51756 0xd921dbc0ab175e 0x1e1e22889890712))) (q (q (w 0x1e2e32e80910b31 0x1e1e1db87870cf1 0x3d403781770245 0xe2422383d50f7a) (w 0x19f433d84511312 0x14d433c417785f2 0x5de1db878702ee 0x5da051c0a30b6d)) (q (w 0x191435041778476 0x2ebc1ea8bab01ba 0xede055844d0792 0x1a2a1d9c0d90765) (w 0xecc083893b1232 0x37422686a3057a 0x5dc1db8bc50d5a 0x1a3a1dbc0ab1756)))) (q (q (q (w 0x2f721e4c6bf0f46 0x81400b43d580c6 0x191638285358f2e 0x42c3a5878b0ee1) (w 0x14841ba8567021a 0xfcc06e844b0676 0x168c35586450217 0x1aa41db817705f2)) (q (w 0x191635286ad0d42 0x16f42d98569107d 0xedc2d18645089a 0x199c03680a28c8b) (w 0x1e8c380868b1092 0x2f7c06e86a907e6 0x6c417781770aaa 0x3012051c3b70c8a))) (q (q (w 0x199c12f806d011e 0x112c00580dd0e02 0x1e8c458868b0fce 0xedc0d882ef02ee) (w 0x1ab435480a30c8a 0xa3c07e80990d4a 0x191417782950362 0x1b61db8177020e)) (q (w 0x1f643b7835d0d1d 0x1ccc1ca40998cfa 0x113c3ec812b0202 0x21d433b40a38fda) (w 0xbe42d1801681fb 0x1c143cb82050d5a 0x7c055809901ba 0x26448d868a8133))))) (q (q (q (q (w 0x113c02280a301ba 0x1b4430801f0156 0x1a5c163856a8133 0x28c04c86bf0203) (w 0x1ab4227804510c2 0x266036801f0156 0x1a1433b84850b35 0xbbc221833b114e)) (q (w 0x2ac35688f90d52 0x2645e28321003e 0x1b422787ed10c2 0x266169888880db) (w 0x111c06e86a10e0a 0xb02051c06d08a2 0x264536415582aa 0x1b433c86b90133))) (q (q (w 0x1e4403b41778146 0x142a03bc77302b6 0xa3e41d8765102e 0xb062e280770d45) (w 0x300c16a80010e5d 0xaf410081e512fa 0x23340ad8c0914da 0x1b1a160c2c10d9e)) (q (w 0x19e40bb82c10132 0x1aa4051806d1152 0x205c0f18a708147 0x16dc16982eb0eca) (w 0x298c2b08531041a 0x5de1f984f30a42 0x183c47d8c5306e9 0x151c30083c51576)))) (q (q (q (w 0x22bc5318561041a 0x1b2160c3f30a42 0x1b445486a502ee 0x28e05186a10d5a) (w 0x5de4f489730e5d 0x3102051c0a30d51 0x1ab21dbc6b90ede 0x46426c83df0aca)) (q (w 0x140c0e781d1044a 0xb4c0c885b70a62 0xc9c1db87050f2e 0x305c1ca848b085e) (w 0xeac037871b01ae 0xd7c5d780751892 0x2eac06e806d089a 0x148423b40758146))) (q (q (w 0x1a1c4a4867e81af 0x1d435080a3089a 0x13642978b588233 0x2eac4548493085e) (w 0x1d403680a3089a 0x5ac12186ac80eb 0xaf405f868b00ea 0x464351870d06ce)) (q (w 0x16ca03ac6a10146 0xb4c03a81198b7a 0x2eac06e86a10e0a 0x28e11d80758146) (w 0x1b20b5c3db06e5 0x1aa435180a30132 0x26603a806d0fe6 0xc9c21780bf0435)))))) (q (q (q (q (q (w 0x305415e85210ae2 0xecc34540a38d0e 0x6b451386ad057a 0x2f143f986a30146) (w 0x264226835f1756 0x1b6036807511f2 0x22ea008c0110d45 0xc8409583c70e66)) (q (w 0x1aaa03ac7ed089e 0xc04169859f1262 0x26624282c71712 0x30c4b988570eb5) (w 0x1b34133865d0192 0xb1c24280990d72 0x1d404cc6a90d16 0x218422180dd0676))) (q (q (w 0xf2008c011089e 0x19e41ea86671092 0xcec2dd82611042 0xf42ab844a807b) (w 0x22942dd86a10d4a 0x229c33c403d80da 0xf4350856908a2 0x19f201ec06d0b76)) (q (w 0xb4c38280a38792 0x6341e385b301ea 0x110c51480dd00ea 0x76c01e844f10c2) (w 0x442dd88a50d52 0x28443cb401180da 0xf6228844701ba 0x7b43a682d90001)))) (q (q (q (w 0x56c15e8a6d060a 0xf433c86a30d4a 0x14542a485590d42 0x1aa4454806d0386) (w 0x32c1b340118022 0xf633f8c0902aa 0xf2065c82d0f2d 0x19f4604877503ca)) (q (w 0x12bc35b865e807b 0x168c21880010d56 0xc04100806d0ab2 0xaf44be874d060a) (w 0x1a9447c86791806 0x600888f91286 0x19fc095c5bb1599 0xa54166831c831b))) (q (q (w 0x9842dd88a505de 0x6343d186a30d16 0x4447c806d0002 0x1e4c33b40018d52) (w 0x134c23c8485085e 0x9020c6c3df11f2 0x1cdc34b41db8b76 0x76c0c686cb0d06)) (q (w 0x100428081791222 0xcd403e83850832 0x278c06e800b00ea 0x113c43080450886) (w 0x23e403680010a32 0x44036845f0022 0xa442dc85068003 0x1b4000844d003e))))) (q (q (q (w 0x4619586ac8003 0x636000806d88a2 0xa4634388150cfd 0x1ae415e815b1065) (w 0x1dc36643ab8d86 0xeac2ef86e90dae 0x1b8a03bc0010522 0x171403b86bf0bbe)) (q (w 0x1b0203bc001031a 0x194a148c6c3145e 0xfcc05884171146 0xc0cc8a030f02) (w 0x9bc34386850d02 0x2ddc08586a48007 0x26fc60840b18002 0x2c436b83f30217))) (q (q (w 0x114c46d40b18002 0x19c0df80df0f0a 0x1ba436c819916ee 0x9bc00187dd0162) (w 0x168c218829104ce 0x1dc35482f90002 0x217c20f4003831a 0x113c22180750146)) (w 0xe000818d0006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,140202632470568),(1,77077876473539064969748662),(8,16107896873),(10,4630962181),(11,567515679751135278),(12,7379382258549992243241),(13,64986515060305552884154408),(14,1013416031312650393),(15,15101255881),(17,120960775921797),(18,7637744768020833730696),(22,39034340671495),(27,7674638256168252833927),(28,118761685328007),(29,1013416031312281672),(30,3894673300018365317849781582954520),(31,13825794191),(32,569519521387264310059201208385),(33,5172611205550467267029512747188248),(34,122060287959175),(35,8781695141207252517064),(37,144128933447737351),(38,504438346328907805),(39,508946894765039623),(40,1787951593732325385),(42,508950193501446151),(45,22542136057861),(47,109959686529111),(52,178275758511912967276756803590),(54,131955824992297),(55,84122438541352),(57,110510113611816),(58,1148536115969974429),(60,84121834528808),(62,110510113595432),(63,84122371432488),(65,110510650499112),(66,110511187370024),(67,1153054010859249824),(68,7379346223155702169641),(69,69521167628617264013713448),(72,483348),(76,5172583969057284350612157982359574),(81,1008906382559346742),(82,62871743399174749788635270),(83,65289927296000907242143879),(85,77077876473539064499798056),(86,463925193283657753),(89,29319513555400166463291396),(92,110514140233862),(93,70126220505419381507285014),(94,14832058397),(101,1787959291186192388),(102,65288783381671362860073000),(105,7969700589106730508421),(107,7583793172),(109,8523194388),(118,4415701373057707857030153592764864358758006788),(119,32988369068052),(123,9408708772935536533544),(126,702645112337604632),(128,8265114208310882205751),(129,123708817088660),(130,963870386218524806),(133,67103315448891720358764569),(140,1148541614937350334),(148,69822255308792517060386856),(149,1148550411030372535),(150,999920078253678749),(151,572019282465710135),(152,77380144830927622167339181),(153,122608030015634),(156,69821203193877),(157,69823350890525),(158,51130981949469),(159,418870503634346005),(161,66496713050082214595526717),(165,40134120775697),(169,53332622417937),(170,6510092317),(174,436884902009708561),(181,14647043595785652609042),(187,237711691251768722896625975324),(191,1013416031312617512),(194,59376379535365),(198,1148549861274738841),(199,12684927108),(202,31131979875570177766735876),(203,17531453724441157293981700),(205,56630687637511),(208,17531416839961858464342022),(209,1764750396223561571183422513266706),(210,222855504012178968679329153063),(211,100617059360808),(212,127005338427432),(213,100616522227752),(214,127005875298344),(215,38387453461827544915828780),(216,9408807857626910089256),(218,105565532897321),(222,8892235973168259457064),(225,9408924972110090608680),(226,69823399006939383589814312),(227,8117540280463170642054),(228,128105520898088),(229,6789194543930004275240),(230,8560118009300832780328),(231,8560081975006121230376),(232,8560118003803140194344),(233,8560118009300832550952),(234,70124486732191321887481896),(235,1819524076029878304),(236,220455974060076),(237,77077913200371483100315688),(238,69822008598566),(239,1967626491485306428621856008454150),(240,132503634845736),(243,62127776178221),(244,69825498456089),(246,7379517337947551047712),(247,59927746158624),(249,38387490413872933992087596),(250,633902378027490730761478856880),(251,2361467000100808409132),(257,69825834000446),(259,30239925592079),(261,3320765255821773938694),(262,7449534511),(264,1819524072808456224),(265,9445881516151260446895),(266,3800466164085841666068),(267,77077876451004021784944680),(268,69521167556555819269013545),(269,7248289812),(270,29319919505393917389701145),(271,38387564173826530413649952),(272,16040190086),(275,1143998427991883804),(279,508960090045816857),(280,8032113996839893140672429026410520),(281,1819489987478298665),(282,1783457341564592145),(283,72543813890232705219895321),(285,122060220588056),(286,3800322043399268081672),(287,66498853084087589239234692),(288,77380661164109204261437480),(289,508942496047505425),(293,33852284393686771224117264),(294,77379554359468630515884072),(295,8892371076208741384232),(296,9445602261634724896913),(297,9408924951217289158812),(298,106114751766568),(299,534850852578089381280299008148),(303,106114751537192),(304,132504104607784),(306,59926403948552),(310,571990141984759834),(311,3691356201),(318,2089303612808252278287980057387012),(320,38387490413867435091746860),(323,4169324483266855952406),(324,14496399401),(326,9408924972107942797352),(327,279805280065893262332159918105),(330,106115288719400),(332,101717107744808),(333,106115288473640),(334,69822008598536),(336,69826370838587),(337,9482639881464035418294),(340,66498004403236016451911820),(341,77379554481080116186423441),(344,252559415088108326239500173333),(345,855785096552505384),(347,8523751453),(351,38386863166017186210226220),(352,2555863415340176366680785333616680),(353,77380144848942020676681768),(356,7969822186296669413416),(359,12886450351),(366,69825901109295),(371,4648863265240792809516),(372,120960775061545),(373,140200686117036),(374,14496006185),(377,1071984270166646824),(378,1148519072331563174),(379,139650796011693),(381,8228148638928851181593),(385,571992889958408224),(387,8523710493),(389,8523368657783106977924),(390,7583793188),(391,77380144799400225215291432),(392,77379554359467530467352616),(393,534850852282945979700842012823),(394,138847336004556071919163742092154506379268),(395,42540448193913860392308177874823159968),(396,314463067029991085362783830060),(400,972890782699856005),(405,14496440361),(407,1787970838340345860),(409,1416263396513012966985107254620146702328643628),(411,981903479848280197),(412,8117540282115323756676),(416,247720522111156233),(424,98531217821736868141146180),(425,53332421566486),(430,7248551965),(431,1040455223477985487),(432,1040450275608019079),(433,4169387546856986427396),(435,4362526740),(438,77379554359468629978980392),(444,423386198628032519),(448,70125630542932577147363368),(452,7969961819875551797288),(454,224306412503116),(455,48854727042712330370368120658547875844),(456,4501514510226147565609),(457,35738289102889),(460,20937612838337926415639070233078210578),(461,51132458672198),(466,990910679304741012),(467,4543806986609765380815212155994248),(468,508954591547760647),(470,2029326515485458710532),(472,13423386765),(474,572013781887410217),(476,53332152868893),(478,8523489359),(479,47834259382294),(480,980486899010236394828512960580),(481,69825901289551),(483,968384434159108228),(487,69823350890537),(488,633898146196754211055391187097),(489,118761685901462),(492,53882311630898),(493,1787969185918369801),(494,7248289833),(498,1837530776884428881),(503,62129789739085),(504,53331481591825),(507,8215282099975579702837564225994828),(511,123709689569481),(513,534852666298923245296348700805),(514,1085491219885859020),(515,1080973871396167761),(516,7564011834922329342097),(520,117659958190103),(523,508950742049349673),(526,4685981962510329921594),(529,463918595274096659),(531,3320801288470640820242),(532,40134322102277),(533,110510717607976),(534,8523364150336397279385),(538,69824156344390),(546,972895723387936791),(553,483369),(564,3800466168484559511584),(565,3542193739803633352731),(566,53332421533776),(569,1787963140617740292),(571,7248248852),(574,572010485097168925),(577,436891499951816733),(582,5192925804921088642669636710768680),(583,77380144655275139320225945),(586,65289927187888123744911414),(588,6509797396),(598,4649011904371877331020),(600,100066027610166),(601,9445881507354026573984),(602,3210062263487788556313),(604,77380661380305078804144288),(610,314470925711986946496147177516),(618,8187691053),(619,38386973832958182785490965),(621,1153061707440529568),(622,119989651124386389173518340),(624,17531453733450005950439445),(626,490943492177412133),(629,1365185175439756402694),(631,56627264823301),(632,7583858724),(634,8523595823),(635,62126769553453),(636,140203907358895),(642,2213870527863190790169),(644,8781695141198728454169),(645,2292164854299797573491610253148166),(647,1044962120432017448),(648,2693467853333480022036),(649,14610330266468010762272),(650,132506789404712),(651,128108608430120),(652,132506789158952),(653,131957033582633),(654,128108541313065),(657,47832447107091),(662,70126184003803229971349637),(666,4649088448521300271126),(674,9408924968812025708745),(677,132506654990537),(679,38085295852451925217165337),(680,302091525540503078181456650265),(681,982962476525265816899608305668),(685,14496440380),(687,6789149491433337847845),(689,21460573363691889757585447),(693,118754839593015),(694,4169401057653721137177),(695,69823436044569110450864168),(697,328789163828887577),(698,508963389251969103),(699,633898146602546530435076145214),(701,508967238280945737),(711,972890232944042137),(712,698236568946338024480699547666),(714,8892253987565024190600),(716,279805582297438247878008455212),(724,4685936914966969270316),(728,27203708975713964955795476),(730,968384433085423656),(739,1033125766064871882756),(740,8892344075503443116189),(741,216055242866692),(742,218254266122244),(743,40133852315653),(744,213858904293420),(745,222652312633348),(746,224851335888900),(747,3221561382),(749,1193503383168974875),(750,3285261),(751,9445881505696973250601),(752,3252501),(753,62126433738777),(754,3252503),(755,2190755269467048095421228258574340),(756,3219739),(758,3318043),(762,3318049),(763,3350817),(765,3252519),(766,77380661380305078132940953),(767,3350823),(768,216057927548972),(769,213861052039244),(770,217707194990636),(771,216060075294796),(772,222105241501740),(773,224854020571180),(776,119687788433222472697184272),(777,3285297),(778,167681563672652),(782,311992023318862642473505054745),(783,11601918239147480104742537701976965884848447537177),(784,7248093204),(785,3355607045),(786,391854953855418409),(788,3252551),(789,3318087),(791,220458121805900),(792,222657145061452),(793,27489468596229),(794,1787978535861379090),(795,3318097),(796,1002769818758124531896023195669),(799,3318111),(800,1040449724912705671),(801,4563894313),(805,8892371098750474723463),(807,463918595878494230),(808,2213816478618603274244),(809,2213816478620012675078),(812,140202833862860),(814,4026982420),(816,65289927228437014676447367),(823,7969961819877565210759),(829,833201119059836952),(838,1040435979876753448),(847,72846340790326953545629736),(856,990910675210346561),(857,8523260544995784310824),(858,53332622925856),(859,436900845800923153),(874,69822882543158361513328680),(880,123708212748441),(887,463922444504809545),(888,463924093772251215),(889,8523595838),(890,314470623664994976676645617668),(891,58337681410435364234174504),(892,463922444504735766),(893,4362559508),(894,572024230469492798),(895,66498963579883003948712076),(896,436889297707253777),(897,7969822186296669438086),(898,4161200150),(899,8523579452),(900,8187961389),(901,3691225113),(903,7382818886),(904,3542202753600629358668),(905,106113677860960),(906,32989040222253),(907,1153061708514517182),(908,977386682523910208),(909,123708816695429),(910,7969822202790015082632),(911,8302034746649273958557),(912,572010484829003831),(913,106113677860892),(914,88521223381056),(915,65288783350142316036227100),(916,101715093749800),(917,77380144799410671112683673),(918,3691282452),(919,3320765255823988736044),(920,8560262140434176327816),(922,72846303856306410151280680),(924,725165861937872960),(925,69825498669118),(926,55617339782623201728381015),(927,508946894630821893),(928,572024230469304367),(929,8523751483),(930,968358042658717828),(931,118207768879236),(932,100615582834820),(933,3288702996),(934,4362444832),(935,8188076061),(936,972890232944042132),(937,571992890495352870),(938,65289115531151080688779397),(939,4685977453959947206716),(940,33854018585810625662386222),(941,31131979925111421794402308),(942,4026982436),(943,4685905389770248912958),(944,572010484829143110),(945,571992890495336480),(946,4161200166),(947,6912770089),(948,69823350890534),(949,7583686697),(950,9445602264932790042685),(951,131953610039350),(952,508960090381426720),(953,508960089106210821),(954,4362469408),(955,4685909891719534927897),(956,279807395427845680102386057222),(957,131954817998920),(958,38387527302854182846308396),(959,8187912261),(961,4169401049959085973529),(962,56628540219439),(964,436896997912944648),(965,279805582297438247877605687316),(966,69825297104947),(967,70126220757660545743331415),(968,328793011515498503),(970,549501282114150408),(971,3691298838),(972,47832446869511),(973,40134926139417),(974,17593863831557),(975,2751774728),(976,62870636653085369849487502),(977,6509797401),(978,6174507028),(980,40134926188569),(981,2555863417153749595076360365522985),(982,84122639941766),(983,9408695218151759618070),(984,8188207149),(985,8523751471),(986,12886179901),(987,143617668984422439949571260420),(988,4685720715244270297113),(989,7247921157),(990,10268876934),(991,10470023281),(992,495452589698629654),(993,508946894765105169),(994,572024230469492830),(995,1040455223679312073),(996,572019281995890735),(997,1148541614467588279),(998,106115557081245),(999,6912614447),(1000,109413756493959),(1001,38387490413869084560539692),(1002,55617339782617703767531593),(1003,77378373727311667630702749),(1005,8523726942),(1006,27490542362629),(1007,45640749980970453422981124),(1008,8301940157310250983464),(1009,8188207164),(1010,12818833502),(1012,990910675546087557),(1013,77380144655277889710121120),(1015,56630687752199),(1016,77378373745326616365760657),(1017,1148544911525994536),(1018,123709958054038),(1019,1148550411634614462),(1020,1787959290783539220),(1021,436889300593090577),(1022,77378373727299015125680148),(1023,1040449723772100743),(1024,8523751527),(1025,166076572350204989868565119858511358386220),(1026,62127306448913),(1027,6912786470),(1028,56630687899686),(1029,72846304040972138493558920),(1030,8855337954475728314409),(1031,6174646337),(1032,8523726910),(1033,72846304040972138493051015),(1035,4161200135),(1036,2069021205924277774537687931355140),(1037,58337681405931762861875240),(1038,9408924968811891458255),(1039,4026941481),(1040,77380661164105354695614504),(1041,7583793193),(1042,4169401060404647960601),(1043,7248511012),(1044,508960089106317320),(1045,8255143981),(1046,1787959290313760772),(1047,7121271971551084273725),(1048,34156176231213391703031837),(1050,212944427136656475319624056836),(1051,3173083187703512612868),(1052,47832917008403),(1053,34088551653395),(1054,508946892684664839),(1055,106115690905654),(1056,15089828483055858384913),(1057,69822679752751),(1058,391843407506776071),(1059,7932996253789706584092),(1060,106113677893648),(1061,8523751484),(1062,594278925824170941534547869856),(1063,4648867771589467684908),(1064,4648867771589669011500),(1065,252558508504491638653163208743),(1066,753723),(1067,6174498845),(1068,69827176046639),(1069,6241755172),(1070,33853243727977340482420752),(1071,8191327264450965594153),(1072,122060220735638),(1073,247725470450524196),(1074,29319845731931171823517728),(1075,6174548027),(1076,663629),(1077,56631425687559),(1078,7248601124),(1079,463924644064911433),(1080,463924644199129120),(1081,1085494518219350182),(1083,66498484090637877402304657),(1084,69825297129531),(1085,9408924972110560370878),(1086,6912401415),(1087,360328107062009881),(1088,572024229395554336),(1089,401453),(1090,69823350923296),(1091,22542538678277),(1092,9408879932265995960510),(1093,127008023060630),(1094,123160135065756),(1095,314467601055266492132563820548),(1096,572024229395554366),(1097,33854018585813373099032620),(1098,9482711927510247915548),(1099,33854018585804027250196524),(1100,9408924972109419585729),(1101,1148550411634417830),(1103,972895730502393991),(1104,314465183056012789434441646124),(1105,38085332642344636151996462),(1106,1148550411030372524),(1107,10469777433),(1108,127008492937417),(1109,1824027674583752780),(1110,1783495277937418316),(1111,7583957040),(1113,53332622442525),(1114,828762946817548328),(1115,436900845800595473),(1118,69827176095791),(1119,224307956162641),(1120,72846304000439192561197189),(1122,38386604798989819674042386),(1123,1148524020133732499),(1124,1148550411701723343),(1125,53332421566544),(1127,2271852728392916064217720206721040),(1129,6577299529),(1130,26296165903129272096276484),(1131,463906499438460975),(1132,463924641380319239),(1133,2089231806845254059076751080964100),(1134,56631426162767),(1135,311994743623299689876092977225),(1136,77380661164109204261380241),(1137,14496047145),(1138,8188166209),(1139,69825498636350),(1140,1040432681274490920),(1141,572019282331623504),(1142,1819524076633858111),(1143,69825834000439),(1144,14832099388),(1145,222109872152631),(1146,14647178713120658104329),(1147,7583858753),(1148,122060220588185),(1149,508960090515644448),(1150,802861),(1151,508966138030718993),(1152,8486470657789723353222),(1153,8486475169636828758150),(1154,508963389319012425),(1155,7969822190145161560199),(1156,1842020078028251140),(1157,232759931426677612220204130308),(1158,222108596944940),(1159,9371846795141497995361),(1161,53332421566496),(1162,8523364146484884848772),(1163,391858252256043033),(1167,18740379512523441244921877),(1169,292768064330760216),(1170,1153061708514517214),(1171,75321446023236),(1172,123708548292741),(1173,3691225108),(1174,3355680793),(1175,4685909879623900274705),(1177,9445746397715736567965),(1178,4685936918815997894663),(1179,35737483583508),(1180,571992890830938160),(1181,85772108046369),(1182,571992890495352854),(1183,69823350890518),(1184,4362485796),(1185,123155503390753),(1186,4685909879624235933725),(1187,292768614086680601),(1188,118754839633975),(1189,72846340934460285912645768),(1191,65289410679070554162667655),(1192,14496440385),(1194,139653010940109),(1196,4362584096),(1197,423386197419933718),(1198,2089249138005804045390101610545156),(1200,4362313753),(1201,88859848212345678522023942),(1203,34155954870293305093595161),(1205,14942295080455551287312),(1206,14832746653),(1207,8523620381),(1208,8188035117),(1209,6174425133),(1211,391858251249369095),(1212,7584055332),(1213,436871705521192977),(1215,1040450275608289415),(1216,436896997912944662),(1217,633902376145341804362129260566),(1219,69826371133527),(1220,122060220711065),(1221,3468379737510098706453),(1222,2089303610390326816050881071562756),(1223,69823350931503),(1224,572010484829118496),(1225,1040449724912705683),(1226,990910678700294285),(1227,66498889973067737440952468),(1228,1148536115432972441),(1230,56626996518919),(1231,3691323412),(1232,6912663593),(1233,463893304023654407),(1234,572024229798363183),(1235,463918595274121235),(1236,495452590436966473),(1237,60480052453449),(1238,391843405828882440),(1239,9408924951215477039144),(1240,51682885181459),(1241,1085491218744877213),(1242,2693409296091755724804),(1243,8301904129062719357064),(1244,53331213131793),(1245,139652338819167),(1246,6241419284),(1247,30239321497625),(1248,85771571437601),(1249,33852284393682372506288136),(1250,62127776063527),(1251,7969898772232433369169),(1252,6174547988),(1253,38386900045993434027507756),(1254,29319919442335276604948512),(1255,30829305680793252013326340),(1256,1144037465621504206),(1257,328789163828871193),(1258,21762140573662811898560516),(1259,508967237542551600),(1260,31133160660864922755940356),(1262,77380144655278989489971345),(1263,60480052158502),(1264,69825901027375),(1268,3542193746400837730332),(1269,572024230469533775),(1270,572004986935435337),(1271,4362485805),(1272,1783478785128718412),(1273,88859811125191751070040070),(1274,8523751516),(1275,120959769190533),(1276,77380144655278989154451496),(1277,47832917008409),(1278,963883583378350217),(1279,3221561352),(1282,69826572509246),(1283,4169455102501000265774),(1285,8301904129062719234088),(1287,38385756239764577105330196),(1289,8523710556),(1291,69825901224006),(1292,67076786675731),(1293,51682885427219),(1294,968375085223272584),(1295,4362584112),(1296,27203708975713965157310508),(1298,34564106562010543295006309156171841577),(1301,38085295852446977213546540),(1302,34156250045217882449068076),(1303,7584145449),(1304,8523710524),(1305,16107405439),(1306,495452590168531017),(1307,572010485164728400),(1308,4685981954812607651913),(1309,7969862735736215904406),(1310,7969862735186661417107),(1312,255033179546539802133392465941),(1314,53332622925904),(1316,483364),(1317,572024229798355023),(1320,572013783632502857),(1321,3173168776438337445908),(1322,436891499951816712),(1325,62127776047145),(1326,7248535643),(1327,1837530776884404256),(1328,7583637524),(1329,884795),(1333,62129789599789),(1334,53330676531225),(1335,391843405828792327),(1336,30829748429675369062522886),(1338,15053052131384536809549),(1339,1819524072808636460),(1340,508946893221715985),(1341,8892402629996791210129),(1343,4685981958111276490793),(1345,123314012683421475182051360),(1346,1787976884513071108),(1347,56631426015279),(1350,508960090515800137),(1351,122060220342422),(1352,391835709247488007),(1353,319781964573900807),(1354,98531217785703672605704233),(1355,62128782958640),(1356,123616465476733266517180420),(1357,8523472967),(1358,69824827506767),(1359,8187813933),(1360,88859811120683201492729861),(1361,391858250309730311),(1362,1148524020133732502),(1363,123616428434603792144596998),(1364,106113677393948),(1365,118478493705750165850341382),(1366,4026900500),(1367,292766964215087110),(1369,106115691372716),(1371,26391030702085),(1372,252556090025577527100190015492),(1374,123314603001751481291939888),(1375,35737148137492),(1378,88859848194340626935234600),(1379,65289115526649130328965268),(1380,1783487578738401321),(1381,2213816476969939927046),(1383,495452588557656105),(1384,680100174420918345),(1386,1819489987813892140),(1387,8523210791),(1388,237713202851774116047855476780),(1389,1157565304919687264),(1390,9445818456959042035872),(1392,2416123923),(1393,1013398437112578076),(1395,7248511041),(1398,6174507044),(1399,88520953921552),(1401,508967237274017840),(1402,14462711263036438806534),(1405,1148519072330678295),(1406,508942495712141344),(1409,8892344059559383851165),(1411,572024230469533743),(1412,15906611372),(1413,391843406298685460),(1416,29319956398883712532529156),(1419,328793011045695495),(1421,314473646016437503046470606892),(1423,463924642386616327),(1424,1148550411634589889),(1425,38083524775852071021019158),(1426,2555799030972009993921715719315478),(1433,391835709717291015),(1437,3431418694817707868166),(1438,3210062261837581459476),(1439,328780366661976081),(1442,67076719624269),(1443,1148541615004565708),(1444,1148550411634614491),(1446,328785314934104084),(1448,8117414157133615865989),(1449,62127776047141),(1451,105563317608481),(1452,114912388489348),(1454,3763527634443584086036),(1456,69825095983126),(1457,423386197420032007),(1458,13220937769),(1459,436884902144081945),(1461,2951807851951936446485),(1462,2213857002219425120262),(1463,69822679736361),(1464,4026982441),(1466,84122639843460),(1467,56628540153878),(1468,56630687965263),(1471,8523276333),(1476,85768417058849),(1478,2271884920576851780240102660505616),(1479,232759023551496071958751133700),(1480,77378373754333265394868369),(1482,62129319895119),(1483,110621398517234025747955790),(1484,65288783485251954930679940),(1486,224851805773830),(1489,463922444504342535),(1490,495452589698260999),(1492,69825297080375),(1493,140202833797270),(1494,905324690440110213),(1495,123709958054086),(1496,230280424164576413541132713988),(1498,119988027666786667410432021),(1499,83014805782536),(1500,79169199546393),(1503,40135328866329),(1505,572019281593229374),(1506,118209782145156),(1508,1837521980522872908),(1510,968374535534575763),(1514,51133398310982),(1515,4021822604766240948252),(1516,972858888003485733),(1518,436889300727111688),(1521,69826371051599),(1522,69826370822199),(1523,8255152148),(1525,925741),(1527,1153045214363574432),(1528,6174253081),(1529,59379735519302),(1530,4169401060405856100425),(1532,534848132125961283850170695825),(1533,67625804152854),(1534,216055712751622),(1535,6174507049),(1536,7969822190145430036616),(1537,53331481927712),(1540,4362526756),(1541,56629546967087),(1543,328784215422476295),(1546,15101305038),(1548,1013430327178879126),(1549,968375087236694163),(1551,869295895434592422),(1553,2416156697),(1555,30239321432086),(1556,152460957053539787164830354272960368492548),(1557,11073716284),(1561,8892344072205176938656),(1563,14647043574892045975570),(1564,66498963579883003948662917),(1567,30238717452293),(1569,8892375597402568597640),(1571,88515048603696),(1573,69825498636335),(1574,4169450601101000327247),(1575,5167980552),(1576,436900846203641888),(1578,436899747228942415),(1579,123709958053959),(1582,436884902009765913),(1583,36875558263498165526577196),(1585,7583858729),(1587,1040450275608043655),(1589,10537312390),(1590,56628540153881),(1591,4685909895569167990839),(1592,572013781216280623),(1594,38387453335714109019439118),(1595,96114251675761093544239150),(1597,1080949679992873053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501782,get4 s2501782 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501782 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c30480550ba5 0x12641ae88571062 0x19e202ac2c7090a 0x1a9400083f30216) (w 0xc454818d0d42 0x1de4a383928007 0xe35480030d59 0x2ae2058ca2f0d55)) (q (w 0x3040c187a9006a 0x112c06e85cf0226 0x9ec03387830676 0x8ec05886a509e6) (w 0x2c635680010006 0x1d4453832b0d0d 0x4058844f0886 0xe354800311f2))) (q (q (w 0xb4c44480410d99 0x4350885f0e0a 0x106228844701ba 0x24941b2851d03e9) (w 0x1042dd88a504b6 0x42288989008a 0xaf45b840418006 0x177c5908684808b)) (q (w 0x19f4022867f0b76 0x10600180010082 0x1a8c000815b0f35 0x1aec03b86c6808b) (w 0x1aaa03bc001008a 0x16ec00086a10bbe 0x26fc21489b48163 0xb4c35087051076)))) (q (q (q (w 0x1a9400080b110f6 0x106001804100ee 0xb4c382870f0d81 0x16ec2d785b30a62) (w 0x37419d80750132 0x113c45488610886 0x19e2020c0030082 0x1a9402088f9008a)) (q (w 0x11602080030256 0x19fa03bc8e30d21 0x4ac03b87a311c6 0x114227844300ea) (w 0xc000804111f2 0xa1c42740038d52 0x16e449986b88083 0xbb436184b1057a))) (q (q (w 0x1a8a022c44d0656 0xc226809991c6 0x1c1416981190002 0xc5d580dd008a) (w 0x2c611d80458002 0x124c49d80c50d21 0xf7c26f84d90b7a 0x454089887f0292)) (q (w 0x113400080b100ce 0x2ebc19d8bab01ba 0x2c6001804511f2 0xc22688e30001) (w 0x11405887cb0d8e 0x21da000c003003e 0x1eb4091400381aa 0x23ec3564045943a))))) (q (q (q (q (w 0x22c0d6828a8163 0x1d1a045c29901f6 0x199c3458bf9066e 0xd9c35b80bf15de) (w 0x12ec25e849b02aa 0x1a8435484510002 0x42e3518001096e 0x1a0c4a184690079)) (q (w 0x12dc350810b0cfe 0x31440f6403d8002 0x41c1b589430d52 0x12dc24d803d0d46) (w 0xcdc3a2403d8002 0x112085c4511476 0x11440a489c100fe 0x133447d8c7a808b))) (q (q (w 0x466000849b008a 0x42c08c81010dc9 0x12dc22883890536 0x19e400084bd0976) (w 0xb02080c03d0d42 0x197404882c50b32 0x168c00486ff017e 0x179a004c3f305f2)) (q (w 0x14845f582c103fa 0x102437f87cd015e 0x25b413382f90b46 0x25c35687730292) (w 0x22dc01e80b10cce 0xe54080849b0d42 0x46600084bd0976 0x132c08c800918d5)))) (q (q (q (w 0x1ab433383f3012e 0xe544b680b10292 0x22dc01e84bd0976 0x404000849b0d42) (w 0x1a84133892d0d16 0x425b86a90202 0xbc40e483228013 0x2a4110809b0af2)) (q (w 0x208433c40b1806e 0x1332080c5bb04c2 0xe2414d8485008a 0x40433c868b08a2) (w 0xf400480010936 0x425b86a8808b 0x25c05885948203 0x104c2dd82611092))) (q (q (w 0x1e8c45b868b0cce 0xf40048101008a 0x12f425d83950936 0x306c18540098002) (w 0xa6407d81ad0592 0x19e4055803d88a2 0x306a022c001096e 0x206c37f87cd034e)) (q (w 0x22c33c40ab812e 0x241b5804505de 0x1a8c17d86ac808b 0x22e000804506d6) (w 0x2a437f803f1835 0xf7c12f809702d2 0x31ac45b84d10ce6 0x126c47d869b12da)))))) (q (q (q (q (q (w 0x425e84bb072a 0x2aa01fc1b1052a 0x1a2c333896d18d6 0xbbc01f814902b2) (w 0x1e8c04582950362 0x425e84bb072a 0x12dc35480450012 0x3fc45a403f8002)) (q (w 0x22e1468900808b 0xdac33c8299008a 0x233a022c03f0012 0x134435a820107c2) (w 0x250c5b383050e9a 0xe5c25b86a3057a 0x156425e84bb072a 0x126c45b8107007e))) (q (q (w 0x12dc35480450002 0x22cc02140458002 0xacc0a487cd114e 0x22c0ed831d0202) (w 0xbbc13081c30b76 0xfc02282950362 0x424d800904f6 0xab45b2400986d6)) (q (w 0x114406a8003085e 0x1a1c20384790d36 0x23ec26884cd1166 0x12f425d83950936) (w 0xe004836b0002 0x3544cb82ad05d1 0xdac00084bd12da 0x114400181490012)))) (q (q (q (w 0xfe195869a8007 0x10e2428a8d0d59 0x10c2288003007d 0x19e4000849b0012) (w 0x208c2cb83908007 0xfcc3c184cb08f6 0xe5c24d80030d5a 0x425e84bb072a)) (q (w 0x8cc18240038012 0x18c422986a3057a 0x12f425d8395072e 0x133423d84d107c2) (w 0xfe000849b0012 0x265c1d782130f99 0x16ec06a8165085e 0xe54228868b0087))) (q (q (w 0x22cc1b584bd0976 0x133423c84d107be 0x11600180010936 0x2a401b84f90135) (w 0x198c1318169012e 0xfd401f80450cee 0x126c26888b307be 0x425e84bb072a)) (q (w 0x114404c403f8006 0x1144a1867e808b 0x3541d28042808b 0x1343504043892e) (w 0x270413188e10d16 0x12ec1ca84510086 0x15641b58001097a 0xc2dd82f90012))))) (q (q (q (q (w 0x12dc01f80450cf2 0x1e6c01fc0010012 0x6461c40458012 0x25c24b8037144a) (w 0x1a2c20982630b2a 0x5240a78b570cce 0x22dc0228107072a 0x12f424d8003007e)) (q (w 0x241b580010976 0xe00084b70d52 0x1a82004c65d0cf9 0x1ab422785b51292) (w 0xc35186a50cf2 0x14640428c428033 0x11600186a4807f 0x12ec1ca8451007e))) (q (q (w 0x6433c8001097a 0x27dc22083a68033 0x126c4594097975a 0xe2414d810b0d26) (w 0x425e84bb08a2 0x25c00540998006 0x2641988085143a 0x11441c4829b0216)) (q (w 0x12f425d8395096e 0x1e2c26740978002 0xb1428b83df0d0a 0x1cc32e873106fe) (w 0x8fc05f8c6b0cfa 0x125c19b875100ea 0xcc422786ad0936 0xc00c80970d02)))) (q (q (q (w 0x425e84bb072a 0x6404b86ad01fa 0x1bc61581ca80e7 0x6cc163848501ea) (w 0x94c04586931206 0xe2414d8821007e 0x12f425d839508a2 0x9842dd80030002)) (q (w 0xb1c004408b8386 0x5e433b80bf03b6 0x2c240418075085e 0x4c41618c4306fa) (w 0x146422783310816 0x16ec130808b0d02 0xe5425b801900e6 0xc00084bd0976))) (q (q (w 0x6645986928013 0xc363845111c5 0x126c459807680e7 0xe5422880730b1e) (w 0x1ce00084bd0976 0xc340844f11c5 0x1ce00480730cfe 0xe5424d80430031)) (q (w 0xc00084bd0976 0x1a6200cc06d08a2 0xbb416384b11342 0x642c788991332) (w 0x1cc228800900da 0x425e84bb072a 0x113c19580088033 0x1ab400180190d02))))))) (q (q (q (q (q (q (w 0x125c19b823e8087 0xbb433e82c70cee 0x10c44c86851342 0xcc422780730012) (w 0xe5400180190d02 0x2600084bd0976 0x29408d809316e9 0x10341bf835b0882)) (q (w 0xcc42c789c10102 0x12ec1ca8451008a 0x19e40a48001097a 0x28b438740098012) (w 0x2f9c04888470f62 0x146435687a308f6 0x11241c2833b00ea 0x44408b80dd0092))) (q (q (w 0x11e41ef842f017e 0xe5c24d84cd09a2 0xcc422780090006 0x12f425d8395008a) (w 0x2e3442340198002 0x146c2ac87a308f6 0x222c224838500ea 0x45c4bd80dd0092)) (q (w 0xf7c21780bf0222 0x126c26684d108f2 0x640048003072e 0xe540228331089e) (w 0x6600084bd0976 0x1d440e3840d014d 0x113c198849700ea 0x564352868b0cce)))) (q (q (q (w 0x12f425d8395029e 0xc00080090032 0x600084b70d52 0x29c2004c96f0d15) (w 0x2d4285401989ee 0x164c157826d0dfa 0x24f43b4803105b6 0x14cc147403184ce)) (q (w 0x1a22021cbe505be 0xb140774045844e 0xcfc1a3820a80db 0xb2c099814080e7) (w 0x1c0b48b51011e 0xa54581407581b2 0xa540d68c1e80ef 0x1f5c12a8ab28107))) (q (q (w 0x47407a806e8117 0x16fc1e8408f8246 0x271463a409388aa 0x6a04bc2e1040e) (w 0x181200dc1cd0ffe 0x20b404cc2b5058a 0x29e01a8374814b 0xdc054822114f5)) (q (w 0xc8c55981f903f6 0x16fc20d81750fe2 0x2ae067806e8153 0x20d2058c29911d1) (w 0x2d613380c30192 0x1cba064c2bb1289 0x268c2e940cf8742 0x314033811281b3))))) (q (q (q (q (w 0x24240c08c2281df 0x11fc243838d01de 0x3f629c8be281df 0x31c32e809105c5) (w 0x186c27a86f31216 0x13d40fb40ff8c5e 0x27c2080c4a70de6 0xe32085c4c7186e)) (q (w 0x19741bc8b9d1302 0x99c592411981ce 0x4ae162812381ce 0xc5a098ca1911b5) (w 0x16fc20a845909b6 0x12e0ac804a8267 0x16720a0cbfd1555 0x53e2c5870717ae))) (q (q (w 0x174a0b4c4930a89 0x6b444d405780ae 0x286c5d4819682f3 0x1174600418d92b6) (w 0xc6a0ccc165032f 0x22c18f41a78fca 0xa64094408b8b82 0x6ce2de84da8363)) (q (w 0xb420e1c25505d5 0xc441b682a705ee 0x1ba0e3c5bf04c2 0x16fc18740f381e6) (w 0x1e8401b809a8393 0xaa416781f1012a 0x5cc0d94037828e 0x5c403f871c8137)))) (q (q (q (w 0x56c25184d082e3 0x148447541db87e6 0x11ec42a41ed87e6 0x18cc1a989d883e3) (w 0x26c413380e70eee 0x26c44ec41f58946 0x16820fcc481098e 0x194a0fdc82704e2)) (q (w 0x82427f41fd931e 0xa0c1a98a208427 0x127425088de8443 0x17340538284844f) (w 0xb84302882d07b6 0x99c02183f3051e 0x4c35686af0087 0x99c13a80c10eba))) (q (q (w 0x13a431a83c0814f 0x162c240847b09ca 0x1d7413387071462 0x1d740c480a68467) (w 0x1b9442586e6814f 0x212c34440a7814e 0x10a053c0a70d0e 0x30406383f303ce)) (q (w 0x8ee26b8b5c8087 0x32a11fc5a5025d 0x22f404c80cb94e2 0x188c0f5858b056a) (w 0x94e1338b1704ee 0x10e12980430d59 0x228c106820113ad 0x10c37683f3051e)))))) (q (q (q (q (q (w 0x32e06586048087 0x1e44142883d02c1 0x764065882d0be6 0x162c15a88bd0132) (w 0x94c06380c516fe 0x99c02186e50dce 0x99c10680968087 0x11ec4f58630812f)) (q (w 0x27d429086090902 0x25c0ecc58b056a 0x1a0c34483f303ce 0x10e05380430d0e) (w 0x80416a87910195 0xc143ae830103ca 0x210c42940a7987e 0x56c16d87690ec6))) (q (q (w 0x1e4457e80ca84b7 0xae4157825b0dda 0x29e0ad8c3f014e 0x29e05388ef0dcd) (w 0x1da404b88170031 0x1a241f982db0062 0x10c05386870d06 0x49c41685ea8033)) (q (w 0xb7c152849f0e0a 0x1d7400985931752 0x99c13a80c1018a 0x10e21a88aa8063) (w 0x25e35781ed0d59 0x25c37288010dcd 0xb407840198032 0xf6c251811306ea)))) (q (q (q (w 0xfcc13a826b0f1a 0x91455e40978bca 0xf6c52a882902b2 0x2f0c31880970182) (w 0x17440fb860d0e76 0x25e30286090c16 0x13a438082450acd 0x183c1f98351106e)) (q (w 0x9cc00985cb0c4e 0x1852053c2750182 0x159c2c4824508da 0x1c0419484e909ce) (w 0x14c41483750066 0x164c1348273014e 0x169a019c3f3012e 0x3fa053c539094a))) (q (q (w 0x128c51c8a450902 0x25c2c980a70066 0xfbc1c6403387e6 0x30413980130baa) (w 0x162c3a040f184ea 0x1ec2019c3f30066 0xcc5a982730b02 0x317c1a8403387e6)) (q (w 0x7dc314873b11ce 0x14e42c582b50132 0xfcc01981e70a76 0x20443a081f681ff) (w 0x79c07f82a10b16 0x6435683f30066 0x18ac1cf83508067 0x23ec0eb821f094a))))) (q (q (q (q (w 0x56c1f9882503b6 0xce35780330d5a 0x3fe1a3805306e9 0x1f14525849f01e1) (w 0x1f2404b859304d2 0xfcc07f853314d6 0xa840fb8a04812f 0x14cc3e48a6b012e)) (q (w 0x87a04bc6ad07e6 0x209447d857b0746 0x25c356815b0a66 0x1aa400c80330d5e) (w 0xc428240198cf2 0x2a3423d83908067 0x1e0c2c580670f2a 0x25c24f8390812f))) (q (q (w 0x19c3c1858b0f2a 0x1aa435686af0032 0x42c35340198cf2 0x1dc420881110182) (w 0x640008c0311f6 0x39c4b98040812f 0x56c1f98267051e 0x4ac08c404190aa)) (q (w 0x131c546847b0902 0x56c35386a10082 0x6400085a3012e 0x25e00086a68083) (w 0x8bc35587f30d45 0x1ab40208019012e 0x4230832a8083 0x106020836b0032)))) (q (q (q (w 0x2ccc10e80c11621 0x3c602d8b4d1806 0xe341a28181154d 0x120423d83751216) (w 0x19c3c484c70992 0x104356410b81e2 0x181442784728083 0x466133885512e6)) (q (w 0x1544289810d17f5 0x259c1ba849d11ea 0x1a9c356834307e6 0x6602080190002) (w 0x2d7407387910281 0x1084256404184ce 0x245c21f83e307d6 0x1e5c10281a306ea))) (q (q (w 0x39c4fd80c1021e 0x64354410d96ba 0xcf41f1887e8033 0x3be0778bf08257) (w 0x241421087b11005 0x2b448b86f917f6 0x5061a180e713f6 0x75e2c38afb0c9d)) (q (w 0x76e1a189830df1 0x159a00cc0190cf1 0x21544b985250462 0xea407684c713e2) (w 0xee42a985f102be 0x3b61f982670ee6 0x23540748b2316e1 0x99c3b9841700aa)))))))) (q (q (q (q (q (q (q (w 0x2fd202ac3f314b6 0x220c48641e788f6 0x18c445787cf0a42 0x3141638a5283db) (w 0x22f43a180ca843b 0x162c3d88791187e 0x199c2488074843f 0x2bc1ca800b0d16)) (q (w 0x20dc3fa8c1906c2 0x444029805d01ba 0x11341af8b3f022e 0x28c4041876e80bb) (w 0x124c4cb82ad059a 0x1aac02e80bf0d16 0x2aa4226836b043e 0x17635784c3043a))) (q (q (w 0x1a2c24982ab0ccd 0xaf4121844d043a 0x17602e86a30b86 0x17d400a873f02c1) (w 0x24458b86090196 0x162c45e8b7f0e16 0xd4027896a80eb 0x1e5c14189cf11e6)) (q (w 0x1d406380c10212 0x1c2c133858b117a 0x1c42027c4c30d5e 0x7dc3ed8859152e) (w 0x149423f875f083a 0x3141838bf10122 0x315c3e140758b16 0x17d437981610936)))) (q (q (q (w 0x1d0c261860903ee 0x162c3d880750f66 0x1abc261805d009e 0x11e41558bb8809f) (w 0x170c35787070d16 0x13c17c82bd029a 0x2392027c05d089a 0x1a9a02ec58b0a42)) (q (w 0x1eda027c019009e 0x60c1d640758122 0x1f7403a80c10212 0x1134195408384ce) (w 0x13e3538019009e 0x53627d856309f9 0x25c02788010d5d 0x17ec55085cc809f))) (q (q (w 0xdac02f86ae812f 0x87e290821a843b 0x2b240b08a790ae5 0x17c409580ef0c0a) (w 0x15cc1028a1e81df 0x25c3028ac901de 0x2cf4548811301c2 0x13a036cb4d00da)) (q (w 0x1d0c0804097843a 0x102077c58b0f62 0xf8c1ba4041821a 0x43662789e9067a) (w 0x209c397846506c5 0x2fac4da8c4f056a 0x208c0c18521177e 0x4341ed8646843b))))) (q (q (q (q (w 0xca4573858d0912 0xaf447b85210fc6 0x7ec5f989e8821b 0x138c2908b9511a6) (w 0x52c33442318686 0x52c33842438d1e 0x90c3f9814b8d32 0x97c12086a08487)) (q (w 0x13c5ae824302ea 0x96e00c80970b7a 0x96c138c2170d41 0x13c5ae80970032) (w 0xa163da80d684b7 0x96c290821b0d45 0x130c020824284b7 0x10413842438b46))) (q (q (w 0x90e2d184c30486 0x97c12080410d41 0x130c2de824302ea 0x43435140418b46) (w 0x96c06280c10082 0x13c04b80190986 0x19c048806c8083 0x31c060821c80db)) (q (w 0x104033812b00da 0x10602780190986 0x85c0eb892d0cc9 0x1b617c8669052a) (w 0x13c02081410d41 0x97c12080190986 0x25c2de806d02ea 0x1f0c00c84c30282)))) (q (q (q (w 0x1b602780410686 0x2f542c2890513d1 0x86c4e482750a4a 0x1a4204bc2bd0686) (w 0x269c3da85e3021a 0x130c04b86a2821b 0x4d42618231026a 0x64261806d021a)) (q (w 0x1045178041009e 0x2dbc04140198d5a 0x1bcc44988108083 0xfb41b8404f83ee) (w 0x12d2036c77f02c2 0x2afc288408388a6 0x302c40840978106 0x10d406d87d30e5e))) (q (q (w 0x2441a183c314a2 0x21544b985a8821b 0x31454c89e90b0e 0x10d4086838d018e) (w 0x269c1a183c314a2 0x6600c86788257 0x18e0318159022d 0x50635e80010d89)) (q (w 0x98414a801b0d3d 0x1a8c00dc1ad0a2a 0x11e464804682eb 0x1ea4033805b0629) (w 0x1bd202dc18315c2 0x161c40c41d78b9e 0x150c24f81ae8437 0x162c6018881172e)))))) (q (q (q (q (q (w 0x195c5fe87f8843b 0x2dfc10e87910caa 0x8ca118c58b117a 0x37e06f810904a6) (w 0xdd445583bd172d 0x14c01a865b086a 0xb7c4798a710c16 0x8c406f87050f2e)) (q (w 0x1aa42c588bd16fe 0x139206fc0190ab2 0x14ac5184233884e 0x22b45cb4241858a) (w 0x37c35042438cae 0x1aac0ba86a681bf 0x6406f86a903d2 0xa74020823081bf))) (q (q (w 0x2924027404180ce 0x19c14e8183177e 0x156402086a082eb 0x10635480df0032) (w 0x162c42c8ad7037d 0x7a4229804e8463 0x8c60338231053a 0x1aa20bac55902e9)) (q (w 0x642ac827b0462 0x21a020c0df0082 0x1a8c2df80879552 0x1c2c47786a70986) (w 0x37e35080410032 0xa5400d80a90295 0x1a9c351826100ee 0x6e06f80410032)))) (q (q (q (w 0x9ac14983db176d 0x8c606d82750c0a 0xcec54f816b0c09 0x30421783270a1e) (w 0xb4c16b8231017e 0x113428a81ad0406 0x11e44c7858b0d56 0xdca0b5c2bd0e0e)) (q (w 0x13a41ed8aaf005a 0x9d413c860504d6 0x162c472898f01b6 0x5ac3534231857a) (w 0x10400c80df0036 0x6c0ba80188037 0x16a020c0df04f6 0x10410189ff05fa))) (q (q (w 0x6c03380df04f6 0x17d4029806c8037 0x303c0d184a915b2 0x1e5c0eb88f30ba6) (w 0x22f406380c116c2 0x2d745bf80e713f6 0x1a842c5823b0e16 0x10600d80190ab2)) (q (w 0x1aa435584a30251 0x1acc28a878e80a7 0x16e13d86cd0d96 0x6c02d829500a5) (w 0x1a2a029c0410032 0x6b40e6817b1846 0xa54054814b0a2a 0x215202dc26100ee))))) (q (q (q (q (w 0x1a8a036ca6317ae 0x64020805300b6 0x10404181748083 0x1aa2020c0190036) (w 0x27b40a7405383d2 0x1354084858716c2 0x8c431c8a770e9a 0xe8c101896105ae)) (q (w 0x162c47282bd0e0e 0x6c02080530986 0x10600086ae8037 0x4364405b8d4e) (w 0x6c02d40778da2 0x1b7400086e68153 0x52e00d86ae81bf 0x1a820b5c5490a11))) (q (q (w 0x52c2a4816b05e6 0x2a400c86ab0a2a 0x21540c189c28297 0x19c078810b02b2) (w 0x156405480830d52 0x1c5a078c0190296 0x1abc2dc86a3107e 0x6404180f10d56)) (q (w 0x6e054814b0036 0x3040c1821b103d 0xaf40418097018e 0x2a40a580670036) (w 0xc615a80308037 0x16a2041c2671481 0x138c4698589084a 0x2dfc2c585cf0eb6)))) (q (q (q (w 0x188c416409784ce 0x18140418097812e 0xc45bf826718e2 0x24404b86048153) (w 0x25e5bf826718e2 0x9b41d1853d08d5 0xad4531885517ca 0x1c2c05480970106)) (q (w 0x25e1338c7116fe 0x284a054c8490011 0x1bcc0f988ab0a52 0x24430481f71022) (w 0xa5435040f181b6 0xb4c13a82ad0636 0x14fc4d288110b0a 0x9842c580a901e2))) (q (q (w 0x6c0318019012e 0x1bcc1a3804280c7 0x10e30481f70ba6 0xfa4601877f16d5) (w 0x302c24f80728153 0x2a429f88110fb6 0x11ec11940738b16 0x9a45248a6310aa)) (q (w 0x3c4120804281e3 0x3040638a4b00e6 0x25c031858b0152 0x21a021c6a90036) (w 0x18e2df84c30e16 0x147c2bb840f0809 0x14f4255846314ba 0x182440886f30c7e))))))) (q (q (q (q (q (q (w 0x1ce261858b03ee 0x24b413a8aa90ed9 0x20441698a870b0a 0x16fc26180730a7e) (w 0x18c13080db0122 0x18c062808680c7 0x10c26186a70b7e 0x16c351801b0032)) (q (w 0x18e4ce85d28087 0x164c152846f024d 0x17a4300826910f2 0x1ce17f82490c1e) (w 0xdcc1948a1707f9 0x18dc2e9834701fe 0x18e0318608810f 0x18a04bc0910461))) (q (q (w 0x29da031c2dd110a 0x55c0878073010e 0x31c15e82dd00c6 0x7a404b80c1018a) (w 0x1ce226899480c7 0xdac4a1868b0552 0x1a9c0a480bf05f2 0x11e403181e30e9a)) (q (w 0x25c06282bd0e0e 0x642ac801b0086 0x14f40ef404380b6 0x128c49a8a350df2) (w 0x4340958a51134e 0x173c0f5875a80c7 0x269c073872d0cba 0xb1455640878122)))) (q (q (q (w 0x1564043854e812f 0x21bc1cc408780c6 0x1be43e08c0b0842 0x39c4fd80ad122e) (w 0xe62054c9a70686 0x160c21083c50426 0xd0c37c864f0f82 0x2ff457a40ff934e)) (q (w 0x21c05480ff01ca 0x10c1a1855900c6 0x274a00cc01b0032 0x1442021c17d0e96) (w 0x6400d804318da 0x31c0ca87a88087 0x21b2031c4530182 0x19c031817d04ca))) (q (q (w 0x6600c801b0086 0x11f44558c510c61 0xca41fb401b8906 0x162c5ee83771536) (w 0x6433c404387ea 0x19740f5872c8033 0xae438a893880c7 0x12a42518ad880cf)) (q (w 0x1e641bc8817189e 0x62c302877d09ba 0x22f439680910cba 0x341b840878b16) (w 0x2a1454d83bd002a 0x2ea405d8b970c0a 0xcca006c58b117a 0xa0a054c58b1396))))) (q (q (q (q (w 0x99c16f8a49123e 0xd9c48f875c8177 0xaf416d893f0276 0x1cbc263888481ff) (w 0x162c525847b1142 0x49e27188fc8217 0x10d41e18281035d 0x1bba095ca510686)) (q (w 0x15fc5d889a9078a 0x13540c3839b0afa 0x18c3ae80e912e6 0xb141a182670fde) (w 0x17340a8861080c7 0x20e44ac82ff16da 0x3024009895d04fa 0x99c3f788d706ce))) (q (q (w 0x4fc0a740e9857a 0x434318810b14ee 0x10d4528870705ba 0x42e15e83430786) (w 0x12041b783a10b41 0x1c243b0413b87d2 0x4e40a7413f8b16 0xaf41e18a51021a)) (q (w 0x18c5fd84d4821b 0x10a031c34304ce 0x195410e815f00ca 0x2dbc30086090bde) (w 0x10e0c18a4912de 0x162c42c8ad70bad 0x17bc032815e8273 0x273444b86010f12)))) (q (q (q (w 0x25bc251898708a6 0xe8c054414b9896 0x28c4383898f05ae 0x29242d440a98eae) (w 0xd0c52884350306 0xf942b34127824e 0x444014811682a3 0xb6c42987688053)) (q (w 0x1b7c00086ec82af 0x1242b786a082d7 0x222c06e844f0226 0x1e5c1a089ac82eb) (w 0x26c4462417d81ce 0x20a0c3c4a302b6 0x99c46b82b9055e 0x79416a8082832b))) (q (q (w 0x65418283010eba 0x99c46b815b042a 0x258c29e834c832b 0x17e4304862b029a) (w 0xac40341a38c02 0x68c43e802d0226 0xa40708056805b 0x1e5a02bc111022e)) (q (w 0x32c03a882d0056 0x188c32e80990122 0x162c45e826701b6 0x1aac0ba86a68347) (w 0x5d600c86a50346 0x1cec20e84c51425 0x22ba0d1c8110de6 0x12c122860b117e)))))) (q (q (q (q (q (w 0x2dfc300860f01c6 0x6be2c588bd0062 0x1ab435588730d4d 0x38c3cb8191035e) (w 0x22f40188b7f0196 0x5d406386a50b16 0x1f45e240e38032 0x1a84227888b0ade)) (q (w 0x6435286ab0d4e 0x244507407d81c6 0x3bc15f884a81c7 0x162c5a287b1014e) (w 0x262c4c840a78946 0x187a077c4a31536 0x29c077875903e2 0x261c3798b4501c6))) (q (q (w 0x1f411d84a31896 0x1b6a03ec1e90b16 0x1a52053c6d30002 0x32a0bac69d0002) (w 0x16a065c84f102e 0x131c08c41af80fa 0x273c5378b63022a 0x31c0608797040a)) (q (w 0x99c5ae89fb01ce 0x1a8c3f986a0839b 0x1aac0e681d78d5e 0x30a20e6c07d035e) (w 0x30fc16a80c1045e 0x1d3453682bd16ba 0x5e435641df82b6 0x1abc350822f02f3)))) (q (q (q (w 0x7340ef86a50d56 0x1f600c807d035e 0x188c46c806b00e9 0x2dfc1338c7109c6) (w 0x18142ec87f902b2 0x99c63880830ba2 0x20e02d803116fe 0x24427189a50059)) (q (w 0x1f42c5808301b6 0x14a40fd402d8032 0x182c0f9873b071a 0x138c4d2814d03ee) (w 0x3c206dc58b1496 0x90406d88550902 0x292c041802d0182 0x16c00c807d0b16))) (q (q (w 0x138c43880f0805b 0x24442a80c10902 0x65410081e905ce 0x56c5368c5d0e9a) (w 0xb603e802d057a 0xe3404c847b0e0d 0x38c0638b9d0b9a 0x26c43798b4503ea)) (q (w 0x292c62584a303d2 0x2c2a041c58b126a 0x128426384810416 0x18cc1a9861d0232) (w 0x1e5c0ce819f04ce 0x2bca06dc08301ce 0x10dc27e84cd03fe 0x161430589630a6e))))) (q (q (q (q (w 0x3c13c8277058a 0x45c01485ff1212 0xa60488a5f0222 0x492078c4811791) (w 0x10842c684711362 0x281c0a84125893a 0x183412280f1024a 0x182c30485d10bda)) (q (w 0x27144ef8274829b 0x14dc04884c90b32 0xa5412f884c82a3 0x28e05186910cca) (w 0x1a8414a881b0ccd 0x20c0ac86a3107e 0x5340a887a5055a 0x1e8c2ba809102b2))) (q (q (w 0xab405180db0052 0x130c0a681510f4a 0x2442ba85590f46 0x36c01481590292) (w 0x11da014c07d005a 0xa601482c50a4e 0x4541a58583163d 0x297c4848b9d1532)) (q (w 0x10fa051c0c1018e 0x5461a984c703f2 0x1f045ce8a7513b1 0xd4c06080c7174a) (w 0x16820d7c0a30212 0x14dc0a68a07058a 0xd4c0a88855035e 0x31c05181590212)))) (q (q (q (w 0xb42ba87a30052 0x2de4268402980fa 0x16144b140a38942 0x3c2688277086e) (w 0x2104484863b07f6 0x11ec07886030bfe 0x44407281170902 0x10dc515400f8146)) (q (w 0x20c051800f099a 0x3e06d81110122 0x3c42ea818b1379 0x13ec2a086008223) (w 0x1bc456285830bf2 0x2e8c4d881110692 0x3c04880db098e 0x62c27740db812e))) (q (q (w 0x9ac2ed80b68223 0x44c08889d500d6 0xd2c24e84370866 0x4942f4863c80d7) (w 0x132c434885d07f6 0x20c3d18a2b00d6 0x3152035c0970122 0x138c03580b791ba)) (q (w 0x25c007815901b6 0x2e74484804a801f 0x3c4541404b818e 0x452025c3f10096) (w 0x2a644848583163e 0x11ec07889d9173a 0x28c06080c70902 0x1274434885c80d7))))))))) (q (q (q (q (q (q (q (q (w 0x12c03584cd09a6 0x2762025c00f0146 0x31c51581fb0a52 0x25c2051c8550182) (w 0x2dc05140db9056 0xd4c0a880db09c6 0x3c063804b0212 0xb400c80290106)) (q (w 0x56c035400f80fa 0x804173809110aa 0x29b462e874d032a 0x20c00782bd02b6) (w 0x1a9a007c07d005a 0x1a943548029803e 0x1732016c00f0032 0x27c08980e501c2))) (q (q (w 0x18342b3824500ae 0x182430285d110d2 0x1eec4f58b0713d2 0x24404b852113ea) (w 0x2445ae81010b16 0x1afa025c2b7012e 0x1b8c36586e70fe6 0x1b6c3f986ba80af)) (q (w 0x35a035c6d70d8e 0x6cc357407d858e 0x1a8c03e809f9552 0x2d74025805700d6) (w 0x1a8c01d86a08097 0x2d74035c6a900af 0x8fc447404b8096 0xdec38f40a393f6)))) (q (q (q (w 0x4a436a842f0936 0x1a8434582950926 0x1a8c22c8aa90d56 0x2fc35480a300be) (w 0xb402580c5018e 0x14d2051c019001e 0x1aaa05bc9fb01ce 0xb405180b703ae)) (q (w 0x172409986908147 0x52435486a50a32 0x29c424d802b022a 0xb7c170888f0f2e) (w 0x10c44fd80e716fe 0x2de02580c5018e 0x23412380a102c1 0x19342ee86130bee))) (q (q (w 0xe8c1dd84890c92 0x48c065859d00da 0x119c2bf843f09aa 0x4644bb8035022a) (w 0x8144e7802b005e 0x27ec07380b70f2e 0x28c356806b04ce 0x12c06380c50182)) (q (w 0xae016800f0032 0x2dfc16f86330261 0x27ec07380ad13c2 0x1aa017c58b04ce) (w 0x1972017c02f1002 0x1b201ac0970246 0x19341728489070e 0xd45fe8b9d0c2e))))) (q (q (q (q (w 0x67c0ce811907b2 0x2b438586330f2e 0xd613389fb01ce 0x2bec1df84ad0875) (w 0x2fc42c3847f090e 0x1a4a025c295125a 0x1b1c36d86bb042e 0x1b404f86a280db)) (q (w 0x1564354807d00db 0x1afa03ec02f006a 0x15c36586e70096 0x2aa456d89f88097) (w 0x1b2c37386bf107e 0x1f4356804b00ae 0x1aa2025c02f006a 0x314035855900da))) (q (q (w 0xac01780350096 0xae0078019005a 0x1b14347816d0365 0x3941a7402d8076) (w 0x129c2108b610872 0xd6244802f8716 0x116434584930d61 0xec05f821e8077)) (q (w 0x314142403b8d4a 0x1aa417c803b026a 0x80c31c88ec8077 0x1c1c51883a30b16) (w 0x193401a404b857a 0x1bec04b860b0c5a 0x28c41d1898f0096 0xd64b082bd0e0e)))) (q (q (q (w 0x1a8435581790d5d 0x27ec16987f68097 0x12c35586af0d5a 0xec01a86a90d4a) (w 0xd600c800f0056 0x1bcc084874d14ed 0x53c31c84a716c2 0x28c41d183c3018a)) (q (w 0x1942025c2bd0e0e 0x62c39784a71746 0xb7437d809704f2 0x1c1c51883a30786) (w 0x2d1a025c04b057a 0x124c3578169103a 0x1ab4345810308b2 0x2fc06286a500af))) (q (q (w 0x78424d812c80d7 0xd5c0e78439072a 0x310c1c181ab0676 0x146420a842b0016) (w 0x116449486ad01a2 0x1a9402b86a10d16 0x11e42c3817b12c2 0xd9c4e4827504f2)) (q (w 0x12c35482bd00d6 0xac007803b006a 0xa4352402b8032 0x1aa401580298032) (w 0x232460a400f801e 0x262015c5190a8a 0x6e43dc4035976a 0x14404c403b80ea)))))) (q (q (q (q (q (w 0x4e41768ae11386 0x113c354897b0306 0x298404880530d4e 0x182406c804e8097) (w 0x60c09c82411492 0x1cec448863080a3 0x29240fb86090a52 0x162c0c181390512)) (q (w 0x14c028406b889e 0x12e02580c1018e 0x1ec4411876b03b1 0x7dc0d140518b16) (w 0x1d602886dc80db 0x1ec403a806b0d51 0x12e029858b0096 0x1f7461380a516e1))) (q (q (w 0xc401a405384ce 0x2dbc02940318066 0x2dbc01d872c8067 0xd613387dd16fe) (w 0x33a01dc0330095 0x292c3b3886d0e76 0x904524804f03ee 0x12e2c581830272)) (q (w 0xa6014803b001d 0x2dbc5bf80310069 0x6401486a48063 0x40429485a88053) (w 0x9041448a49009e 0xd60c188e30272 0xd201dc2bd03f9 0xd622c832b08b2)))) (q (q (q (w 0x2dbc5bf82df09c1 0xd601a89fb02fa 0xee54880970075 0x161c5b08a9d029d) (w 0x18e4108881f0212 0xaf438388e50746 0x1a92029c0c50b16 0x640078029006a)) (q (w 0x14a42d4804e806b 0x24404b81390c42 0x25c048803b0202 0x66c2e6403b82fa) (w 0x904524804f0c0a 0x31c02981830272 0x18a4017404f8182 0x3bc5a282430eb2))) (q (q (w 0x312c4c384a30106 0xcc027402f8b16 0x8da017c03b005e 0x16940c640338ab2) (w 0xcc4fd80e7025e 0xbc3d88a61018e 0x157454940338b16 0x298c1a9843f0ef2)) (q (w 0x1b44d88109021e 0x61c01888e701c6 0x15b462589870946 0x3f42c587b10066) (w 0x640148035005e 0xbe02d8029801e 0x7ec063839f065d 0x148453084f10132))))) (q (q (q (q (w 0xc641181830ed6 0xb14091802d0d45 0x60c47182ed1846 0xe8c312402d88b2) (w 0xce15e83dd17fe 0xa4017802d0d49 0x640188019001e 0x64019402d801e)) (q (w 0x189201ac02f001e 0xee0c18bff10b6 0x8d2027c0350d45 0x1e740e08b330b9a) (w 0x1aa4333806102b2 0x13c2dd883f13ba 0xab416281230d16 0x2b8452486af0076))) (q (q (w 0xa400781831846 0xd4356802d005e 0x6401840298032 0x3e33c800f0052) (w 0x10ac4a588130171 0x2b3a00cc4590a32 0xa653f8b77088a 0x3e403787550015)) (q (w 0x11a016c0cd01ea 0x63c246402f8a92 0x9842df8a0b0622 0x1a8201ac29b0063) (w 0x11e007803d11de 0x3c08380b5126d 0x13e16d881704ce 0x102029c225188d)))) (q (q (q (w 0x24c0e34047808e 0x1a8c007803d0002 0x1aac35386ad008e 0x11e02e803d8d52) (w 0x1a8c016c29b0059 0x3c22a87bf02ce 0x10401e86a7008e 0x3a01ec6a90d4e)) (q (w 0x1d24058402d805a 0x6400386a1001e 0x3c14c868c800f 0x1aec12080a88033) (w 0x1c10182d30032 0x1ab401e86a9057a 0x8c3da88f0800f 0x1e438e81d10e72))) (q (q (w 0x6b4058817f0e92 0x1aa422d81070cf6 0x1ae200cc515001e 0x168c35480190062) (w 0x6600781070cf6 0x64361817f0d9d 0x1e003800f0d52 0x6600781c90d45)) (q (w 0x10d43cc843713e5 0x195400689cb189e 0x22f413386010bf2 0x365bf80870b16) (w 0x9b405d813710a9 0x1b1c043800d056a 0xf45bf800f020e 0xd4007400d800e))))))) (q (q (q (q (q (q (w 0x8c00c800c8047 0x168c354851511de 0x1a8a003c6ad000e 0x1a84006c00f02fe) (w 0x2140cb868a8033 0x1ca402f8173056e 0xf400786a90d46 0x1aba003c00700ba)) (q (w 0x1aba018c00f051a 0xfc1aa83951692 0x3c22d80851016 0xd401786ae806b) (w 0x1aa400384310a2a 0x14a01ac6ad007a 0x11e38e81d3057a 0x14e33388050d49))) (q (q (w 0xd2030c0bf06cd 0x3c354845b12a2 0x1ae3548019006b 0x1b441aa8b490729) (w 0x2140e4880b007e 0x8c368406d88b6 0x3c28a806d005e 0x4140a140238862)) (q (w 0x1142498a3b120e 0x5cc14d82c70d3a 0x41c37686d10ad6 0x1aa413d845b0862) (w 0x26c351402f801e 0x51a022c00f0d52 0x1b8406a806d8762 0xb1c3da8ae30926)))) (q (q (q (w 0x3c22d856b055a 0xc440e1831e80eb 0x1e62de829b02e6 0x1d403c82ad0ad5) (w 0x8c01780450d5a 0x1c22d803500d6 0x1e01e800f0d52 0x482011c05f0d85)) (q (w 0xd6007811d0156 0x2fc06a892b0d21 0x1964015403d801e 0x1aaa015c45b007e) (w 0xcd448a4007800e 0x145c1ac86410702 0x3ec0e2811e807f 0x319c3de86a10532))) (q (q (w 0x11600786a708a2 0xc3403f855f115d 0x1ab402982bd07e6 0xc40d6800f0d4a) (w 0x1c00786a10532 0x174054403189e6 0x6c435d82bd0482 0x1c00780310946)) (q (w 0x11a018c04509e6 0x11743508299035a 0xc428b800f010a 0xee415883668063) (w 0x1c00781071812 0x16c01884f3008b 0x9cc2758274808f 0x26ea029c00f020e))))) (q (q (q (q (w 0x8242d6849b151e 0x205c02982af02ae 0x37406480670ea6 0x13cc003800f0e0a) (w 0xc416d85a304ce 0x7544874031808e 0x5ac001851504c2 0x2bb40bd85210d4e)) (q (w 0x4d424282c706ba 0x3c01880770536 0xe05384f3000e 0x11e35384510059) (w 0x1a9a02ec00f02ca 0x1740ba8003007e 0xe018800f00ee 0xfcc07685530a25))) (q (q (w 0xfe003800f020e 0x1762f085fb071d 0x19e13380eb00a5 0x3c0838b63171d) (w 0x99c13a82730026 0x1ac63b89f080d7 0x19c3828797040a 0x9d4009805d0c32)) (q (w 0x99c007810704e6 0xfa02ec0070772 0x1a8a01fc0070ee6 0x1641bb40758062) (w 0x16ec357407987ea 0x1fe130832500fb 0x1a92041c723001d 0x1c8c03f86ad007e)))) (q (q (q (w 0x17415680070772 0xa6c27980310006 0x95a03fc00f00ea 0xf4591872501ba) (w 0x1174133827b0d22 0xb1400383b9001e 0x374393408780ba 0xa6c133800f1646)) (q (w 0xee402e82c5010e 0x3c042845d000e 0xc4279800300fe 0x17604586c48007) (w 0x1d435087f30d5d 0x2a6c07840038006 0xfd402c8a3706e2 0x3c08389cd02be))) (q (q (w 0x312c30485f50c16 0x542518ba916fe 0x1c6412b86c680b3 0x13744ad80dd00b2) (w 0x1ac04c8a710e4a 0xee46258b7f0d22 0x2d8c13d800f007a 0x1c2518ba904ce)) (q (w 0xc7c13085c0807b 0x1c8c16982ad0636 0x130c1dc86f300d6 0x3c14d84a30b46) (w 0xc018803d00b3 0x1ae201ec4f3000e 0x1c00184a30252 0xc401e867b09e6)))))) (q (q (q (q (q (w 0x69a03fc00f020e 0x13cc00380030946 0x98408380310cf6 0x1fc0078165007a) (w 0x88c1848578810f 0x14344fe83d70796 0x1f34127854d0352 0x19ec218868f010e)) (q (w 0x3c0838031007a 0x21e03f82610a2a 0x21c05880f30e69 0xc401e867b04c2) (w 0x21e03f800f020e 0x128c04381290045 0x19ec27980070006 0x3c0838031007a))) (q (q (w 0x13cc003800312de 0x21436a86a08047 0xc401e867b0046 0x8e03f800f020e) (w 0x3a016c1650059 0x8c391868b008e 0x1c3a7800f00ea 0xe001858b09e6)) (q (w 0x8e00180450d99 0x182c31880f1101d 0xb5456a84a1093a 0x27bc15e892300d6) (w 0x99c007810711ae 0xc601186a30772 0x1e141068c0b041d 0xf6133819d040e)))) (q (q (q (w 0x41c031856b01d1 0x116c35282bd001e 0x1aa400386a3001e 0x26bc37440458062) (w 0x1b5c1dc803f0d32 0xbe4001800f0dd6 0x19c2118b6c807f 0x11e3f7800f020e)) (q (w 0x1dcc34589af0d59 0x99c0078b23150a 0x1abc04c83b905f2 0xd0c01e8063008e) (w 0xee401f800f020e 0x1d6a01ec0450d4a 0xa7c05780130312 0xab4168806f0eba))) (q (q (w 0xdb418f89b704aa 0x1ff416980bf049a 0x116c01a80dd0e0a 0xa8c007829b02e6) (w 0x11401e80070d52 0x15a01ec6a704f6 0xfe007845d0ab6 0x95c06d88670fbd)) (q (w 0x9ec0078149027a 0x11615e865d0186 0xc144ac81e51319 0x4c01f80c3008a) (w 0x99c030865d0eba 0x1a8c15e800f08ba 0xf401886a90046 0xc61dc868a8027))))) (q (q (q (q (w 0x5cc0e481b3005d 0xbe4007803d0d52 0xa6c0cc80310026 0x3c01e80850026) (w 0x3cc01a40138d4e 0x72a017c00f0e3a 0x2fc0bd8bd9124e 0x1aaa018c27504e6)) (q (w 0x1f8c11340358006 0xf61a186f917f6 0x21ac02982690341 0x20244698209007a) (w 0x1a9427188fd1356 0x1a8c01a8155057a 0x161c568403d8026 0x89416980310516))) (q (q (w 0xbc0a487750602 0x20240c886a10532 0xd0c007845b057a 0xd401e86a90d4a) (w 0x1a82018c0130d46 0x2fc5cc403d8026 0x11e424089f70b62 0xaf4007845d10ca)) (q (w 0x13441f38aee807f 0x554489803f0942 0x11740178149010a 0x1aba01fc00f0532) (w 0x2544356402b8056 0xfc354845d0056 0x3c01e80310d46 0x1a644dc86708057)))) (q (q (q (w 0x2a9400740318dae 0x3740ed86a4808b 0x16ec5c88031008a 0x3c00182ef135e) (w 0x5fc35486af04c2 0xc6007802b007a 0xbbc06e87af0d49 0x1160078aa5006a)) (q (w 0xd74156805d0d39 0x300c292813b0292 0x79c1f9857503da 0x1bac36d86ed0686) (w 0x4c0018031008a 0xf40bf86a90536 0x271a018c00f0056 0x11e444684d306d2))) (q (q (w 0x231c005833513ee 0x2140cc800301ee 0xbc0a4817f0d52 0xf6007829b08ba) (w 0x26ec34e81530ce9 0x1174017816f007a 0x664350817f0d52 0x4c01880850536)) (q (w 0x4e353800f0056 0x1ae43638b7f0501 0x1cba015c9870d9a 0x1aec1e1852b14a2) (w 0x1c8401a88e510f2 0x128c6258b450056 0xae009858b0006 0x1b1c018c0630255)))))))) (q (q (q (q (q (w 0xf600781070d72 0x12a4253813d13d1 0x1c1c37983010746 0x11616d82bd1462) (w 0x7ba023c007007a 0x1aec518810b021a 0x1c01e82bd008e 0x181a015c0130056)) (q (w 0x10d456285f914a2 0x1aec3ed83430a7a 0xc25180590d82 0x41c01886a4807b) (w 0x1c3548019001e 0xac17c8013007a 0xafc2f685908033 0x2ea44798a4b03e6))) (q (q (w 0x8c5bf8a1b00d6 0x128c2c585ab130e 0x9040f987068047 0x1b0435c82bd10f2) (w 0x1d3c4c38b450046 0x8e2c580030946 0x4c01180450d45 0x16435040238d42)) (q (w 0x1aa40e48a328057 0x8c14d81990056 0x3c00c80850026 0x8e3ea86a48033) (w 0x42a015c00f0532 0xc1435286670472 0x1ed40a48171001a 0xa6422d802f02ce)))) (q (q (q (w 0xd401586a9001e 0x1a42015c0190026 0xfc25188b30e4a 0xa6422e802f0292) (w 0x343544031801e 0x6401580130062 0x11fc4e58b1a801b 0x8b411c82d70a52)) (q (w 0xc141808a310e0e 0x3434586670b16 0x1aa43f081710f6a 0xbc0a48031000e) (w 0xa64009802b08ba 0xc6a003c00f0032 0x17c37482610dee 0xb4c4b780830d32))) (q (q (w 0xc007829911ce 0x3600782990046 0x6f429687490e05 0x1a6439e86ad0a32) (w 0x66401781491166 0x128c006845d010a 0xc003817f0d52 0x3c00c82990026)) (q (w 0x23bc36640078d4e 0x104003400d8d82 0x41c07f86a08027 0x4e00986a3001e) (w 0x1a2c003802d001d 0x1c4b784510033 0x43578013001e 0x2fc0474023800e))))) (q (q (q (w 0xa6c00380191256 0x3c228800f0e26 0x1a840098023000e 0x4c2da800e8027) (w 0x1f442244019800e 0xa6400184511202 0x1c007801301f6 0xed434c40038032)) (q (w 0x1264001868f0d22 0x6d408f80bf01aa 0x10c402d800f0006 0x24fc35040079116) (w 0x1b345bb86b88027 0x37400940198006 0x1bac5bb81408047 0x421880190046))) (q (q (w 0x274200cc0dd0006 0xcd44fb837f079a 0x64015c3591152 0x1c07a80f90016) (w 0x1a82003c001001e 0xc00686a3076a 0x2c0078993001b 0x3c003807b00e2)) (q (w 0x1dc11e86748033 0x264c00c86eb0282 0x20403d80710016 0x10c400780070092) (w 0x1e35480030002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089175),(1,40),(3,8265114240752381591734),(4,10470023265),(6,126456723587199),(7,152),(8,16107896873),(9,100064081485846),(10,4630962181),(11,567515679751135278),(13,14942434710188626018333),(14,1013416031312650393),(15,15101255881),(17,100065692606529),(18,7637744768020833730696),(20,534855081420070527034733289513),(21,5152304035333489993613112603902085),(25,47833588178985),(27,4462645158126474192002722259148940),(28,118761685328007),(29,47833588138025),(32,1761406),(33,21103766315530235628291545388271607832),(37,4685977451211100962857),(38,504438346328907805),(39,572004436038574109),(40,69826572460073),(42,2555863413828650157281024674177048),(45,1032278),(52,178275758511912967276756803590),(53,423386197755617308),(54,66498299663746579853189268),(57,8302025743298242707597),(60,436889300592893957),(62,141303418986622),(65,12953329692),(68,7379346223155702169641),(72,483348),(73,8892344071654615523481),(76,26575609902),(89,29319513555400166463291396),(93,4685738737338689978389),(94,14832058397),(105,7969700589106730508421),(111,123153758814294),(120,224306882388046),(147,572013783363952681),(149,4685936913317500477484),(159,572010484829044781),(161,66496713050082214595526717),(165,21103766315530236144840916796587712536),(170,6510092317),(174,436884902009708561),(186,85770363387932),(187,237711691251768722896625975324),(194,59376379535365),(210,222855504012178968679329153063),(218,105565532897321),(238,69822008598566),(264,1819524072808456224),(268,69521167556555819269013545),(272,1967609156697905367639404285624342),(293,33852284393686771224117264),(296,9445602261634724896913),(311,3691356201),(324,14496399401),(372,120960775061545),(374,14496006185),(378,1148519072331563174),(385,571992889958408224),(393,534850852282945979700842012823),(396,314463067029991085362783830060),(400,972890782699856005),(405,14496440361),(407,1787970838340345860),(412,8117540282115323756676),(425,53332421566486),(431,1040455223477985487),(435,4362526740),(457,35738289102889),(483,968384434159108228),(487,69823350890537),(489,118761685901462),(511,123709689569481),(513,534852666298923245296348700805),(523,508950742049349673),(534,8523364150336397279385),(583,77380144655275139320225945),(586,65289927187888123744911414),(601,9445881507354026573984),(604,77380661380305078804144288),(629,1365185175439756402694),(632,7583858724),(657,47832447107091),(677,132506654990537),(739,1033125766064871882756),(740,8892344075503443116189),(742,218254266122244),(766,77380661380305078132940953),(770,217707194990636),(773,224854020571180),(784,7248093204),(789,3318087),(800,1040449724912705671),(801,4563894313),(805,8892371098750474723463),(816,65289927228437014676447367),(823,7969961819877565210759),(859,436900845800923153),(880,123708212748441),(899,8523579452),(905,106113677860960),(908,977386682523910208),(909,123708816695429),(910,7969822202790015082632),(912,572010484829003831),(913,106113677860892),(914,88521223381056),(917,77380144799410671112683673),(932,100615582834820),(946,4161200166),(947,6912770089),(949,7583686697),(957,131954817998920),(958,38387527302854182846308396),(971,3691298838),(975,2751774728),(981,2555863417153749595076360365522985),(990,10268876934),(995,1040455223679312073),(1012,990910675546087557),(1013,77380144655277889710121120),(1021,436889300593090577),(1030,8855337954475728314409),(1039,4026941481),(1041,7583793193),(1047,7121271971551084273725),(1052,47832917008403),(1058,391843407506776071),(1062,594278925824170941534547869856),(1064,4648867771589669011500),(1073,247725470450524196),(1091,22542538678277),(1098,9482711927510247915548),(1101,1148550411634417830),(1103,972895730502393991),(1120,72846304000439192561197189),(1125,53332421566544),(1137,14496047145),(1139,69825498636350),(1148,122060220588185),(1151,508966138030718993),(1153,8486475169636828758150),(1162,8523364146484884848772),(1175,4685909879623900274705),(1184,4362485796),(1191,65289410679070554162667655),(1194,139653010940109),(1206,14832746653),(1207,8523620381),(1208,8188035117),(1212,7584055332),(1215,1040450275608289415),(1225,1040449724912705683),(1231,3691323412),(1232,6912663593),(1241,1085491218744877213),(1249,33852284393682372506288136),(1256,1144037465621504206),(1275,120959769190533),(1279,3221561352),(1293,51682885427219),(1303,7584145449),(1310,7969862735186661417107),(1316,483364),(1346,1787976884513071108),(1351,122060220342422),(1354,98531217785703672605704233),(1357,8523472967),(1361,391858250309730311),(1369,106115691372716),(1371,26391030702085),(1379,65289115526649130328965268),(1381,2213816476969939927046),(1386,1819489987813892140),(1390,9445818456959042035872),(1393,1013398437112578076),(1395,7248511041),(1399,88520953921552),(1425,38083524775852071021019158),(1437,3431418694817707868166),(1442,67076719624269),(1452,114912388489348),(1463,69822679736361),(1464,4026982441),(1467,56628540153878),(1476,85768417058849),(1494,905324690440110213),(1510,968374535534575763),(1518,436889300727111688),(1527,1153045214363574432),(1535,6174507049),(1548,1013430327178879126),(1561,8892344072205176938656),(1573,69825498636335),(1574,4169450601101000327247),(1585,7583858729),(1587,1040450275608043655),(1591,4685909895569167990839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501782 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xc18182bb1595 0x24bc0278aee8033 0xb62188003001e 0x1aec35b801b15dd) (w 0x126c0a48211005a 0x319c3de8a8f023a 0x1a8c0118003001e 0x1c0068003036a)) (q (w 0x1b2a003c43100b6 0x10c435f80df079e 0x1144003400d8006 0xf1a003c00f001a) (w 0x274423a89f7179a 0x227c3de88f9097e 0x3ec1e984490002 0x35419c400d801e))) (q (q (w 0x2fc00c868a8037 0x274400d8b890672 0x14000800f12aa 0x3ec1e98903004e) (w 0x16006800f11f2 0x514156815d0ccd 0x24001800f01a6 0x11d419c842f0042)) (q (w 0x1ef44aa84bf13a2 0x4006800512fe 0x3c07d83d311f2 0x10435486a3000e) (w 0x16a002c00f08a2 0x6d408e80dd0026 0x59c22a84310006 0x222003c00f000a)))) (q (q (q (w 0x1cc3f48b59006e 0x124c370803907a6 0x115408d8003003e 0x3c07d800f02ce) (w 0x3c06a8005000e 0x1c1c23c82e8800f 0x3c0028455057a 0xbb400140098006)) (q (w 0x5d415d800f08aa 0x1c00280090862 0x264c10c40058d46 0xc007807b0016) (w 0x2603d8914800f 0x3635089a10005 0x4e29980290005 0x2a006c00d0d55))) (q (q (w 0x264c32080090056 0x40078457001a 0x1cac05e868a8013 0x240b980930b7e) (w 0x1aaa00cc00f000a 0x6435684570026 0x16c350800f0b16 0x230400540138862)) (q (w 0x3c4c984570c96 0x318a00cc7c707fe 0x64356842d064e 0x1f1c1ff800f0006) (w 0x1252004c0090026 0x115c3378bad000e 0x3ec002829704f6 0x1a2a003c009001e))))) (q (q (q (q (w 0xcac0214009809a 0xbe400181070d4a 0x11442798007000a 0x34218805b001e) (w 0x42009c00304de 0x1aa460c83951866 0x1400183d30e26 0x46009800f08a2)) (q (w 0xcac5f785bf0d59 0x5cc1af871b072a 0x4407a86a90016 0x346338003000a) (w 0x1a84009800f08a2 0x461958002801b 0x1ef419c87e9023d 0x19bc1e9895513a2))) (q (q (w 0x3ec14b845111f2 0x3400780070002 0x19843de4001800a 0x40b98455023a) (w 0x3407d8005052e 0x1c843514001801e 0xdda002c0010d4e 0x2b9c1ce8a950742)) (q (w 0x8840db81b9087a 0x2ddc3cb80b301e2 0x604305862b0942 0xb5456a806b09d6) (w 0xd9c4a0815505b2 0x3c0838393057a 0xc133884504de 0x16002805b0d46)))) (q (q (q (w 0x9ac1968aa30b8d 0x207c32182790b0e 0xc00781070306 0x1600286a0800f) (w 0x1aa422d88e30005 0x1600286a3001e 0x3c08380bb0121 0x4e00086a6801b)) (q (w 0xd4c21f8a9b18dd 0x267c2e6888704fe 0x128c0068a1b0c0a 0x9bc5b7896f11ce) (w 0x360018267108a 0x1abc352889b0d55 0x218c42887650322 0x99c0c189a116e2))) (q (q (w 0x4c006800304de 0x92a00cc6ad05f2 0x267c00a8ab700f2 0xad404c8b23150a) (w 0x218c001826f04ce 0x99c001818316e2 0xbe4009800d0032 0xfe42918068802b)) (q (w 0x105c0c98863037e 0x211400781070456 0x2cea00cc00304ce 0x13c44bc80171072) (w 0x15400c8183133e 0xbe40078107002a 0x340018267108a 0x26cc004400d8026)))))) (q (q (q (q (q (w 0xbe400186ad0d4a 0x14a418c81768013 0x1341448a490efa 0x24095818316e2) (w 0x116c137826705f2 0x2dbc007800d0d52 0x42004c0130006 0x2400786a908b6)) (q (w 0x12e42fe4009801a 0x116c0b985bf0d5e 0x3435486ad001e 0xc19580050012) (w 0x1400686a908b6 0x11ec0d24005801e 0x52c09f81dd12e2 0xc0078107024e))) (q (q (w 0x1a82004cc4b0b16 0x100c1904005800a 0x20408d8749066a 0x11741898ac6801b) (w 0x4606a8165052e 0x4c00180070065 0x12cc1ca4015857a 0x5e2dc84b915ba)) (q (w 0x162c2518b450011 0x26009800504f6 0x442dd804b0db5 0x1ab439286a3091e) (w 0xc002827b001e 0x2f7411481a48033 0xca446589ff0f3e 0x19ac3fd83f500ca)))) (q (q (q (w 0xc009800504f6 0x1403e848e8037 0x1c9400d86ad001e 0x5400780190012) (w 0x1b1c38c800c8033 0x239a006c16301aa 0x16ec36d803b105e 0xa5c12882630022)) (q (w 0x1400186ad001a 0x6e00781630026 0x9740a3802512d9 0x54351401f812a) (w 0x12400f8ab28043 0x292415689c30636 0x541318183000e 0x274001801301aa))) (q (q (w 0x14007829702c6 0x6ec0c882f4803f 0xab4426822504b2 0x7c3768183000e) (w 0x6c01082970012 0x54002801902c6 0xc009800f0d52 0x20343bd88fe8033)) (q (w 0xc35180110cda 0x6e00780050ab2 0x61404c8481065d 0x1dac27889790c42) (w 0x443bd81831046 0x14007801b001a 0x3132006c5590006 0x13b43d585830942))))) (q (q (q (w 0x14843b58a2f1492 0x4c001818300a2 0x64006801187e6 0x2a006c6a9002a) (w 0x28f438e894f00f6 0x1a4c391845d052e 0x34348800f000a 0x22543f5400b802a)) (q (w 0x44156869b0012 0xa5c0058083000e 0x3c354800d0d22 0x2600a8013000a) (w 0x152c00b84750981 0x1ab436684150b92 0xbb419587670286 0x130c00180010d8e))) (q (q (w 0x124c06a8ae308b6 0x3c00e86e1064e 0x600a8009000a 0xdac00382ad00d9) (w 0x1b8424980010026 0x3c0048ae301aa 0x2ffa000c68b002a 0xc3548485058e)) (q (w 0xb1c17640058002 0x1422d80010006 0x1e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h44 h52 h58 h59 h62 h64 h79 h106 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2501782 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1131 21),Z2043,Z3517⟩,⟨Z185,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3928⟩,⟨(R Z559 u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z559 u79 79)⟩,⟨(R u26 Z897 26),Z1868,(R u57 Z2925 57),(R u26 Z897 26)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),(R u57 Z2076 57),Z3613⟩,⟨(R Z376 u136 136),(R u21 Z1449 21),Z2387,(R (R Z3965 u15 15) u79 79)⟩,⟨Z616,Z1656,(R u62 (R u50 Z2764 50) 62),Z616⟩,⟨(R Z957 u17 17),(R u37 Z1911 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),Z1201,Z2214,Z3701⟩,⟨(R u26 Z462 26),(R u62 Z1516 62),(R Z2434 u79 79),Z4058⟩,⟨Z719,Z1772,Z2825,Z719⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R (R Z3311 u124 124) u126 126),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,Z1226,(R Z2274 u124 124),Z3868⟩,⟨Z516,Z1571,Z2487,Z4132⟩,⟨(R Z801 u15 15),Z1811,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z801 u15 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2016,Z3415,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),Z2048,Z3524⟩,⟨Z190,Z1373,(R Z2351 u42 42),Z3939⟩,⟨Z566,Z1636,(R (R Z2641 u113 113) u123 123),Z566⟩,⟨(R u50 (R u26 Z901 26) 50),(R u37 Z1875 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨(R u1 Z90 1),Z1188,(R u122 (R u106 Z2160 106) 122),Z3645⟩,⟨Z403,(R u85 Z1481 85),Z2399,(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R Z642 u5 5) u15 15),(R u50 Z1724 50),(R u62 (R u50 Z2770 50) 62),(R (R Z642 u5 5) u15 15)⟩,⟨Z969,(R u101 Z1934 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z969⟩⟩,⟨⟨Z141,Z1205,(R (R Z2220 u105 105) u123 123),Z3746⟩,⟨(R u26 Z476 26),(R u62 Z1520 62),Z2450,Z4069⟩,⟨Z777,Z1782,Z2837,Z777⟩,⟨Z1035,(R Z1983 u167 167),Z3318,Z1035⟩⟩,⟨⟨Z163,(R u57 (R u26 Z1242 26) 57),(R u37 Z2284 37),Z3902⟩,⟨Z528,Z1580,(R u50 Z2560 50),Z4150⟩,⟨Z817,(R Z1817 u97 97),Z2886,Z817⟩,⟨(R u21 Z1080 21),Z2022,Z3443,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),Z2052,Z3547⟩,⟨Z285,(R (R Z1391 u89 89) u123 123),(R u106 Z2366 106),Z3946⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1642,(R (R Z2646 u113 113) u123 123),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z936,(R u101 Z1891 101),(R u57 Z3117 57),Z936⟩⟩,⟨⟨(R u1 Z102 1),Z1192,Z2170,Z3663⟩,⟨(R u1 Z408 1),(R u62 Z1504 62),Z2409,Z4018⟩,⟨(R (R Z666 u69 69) u79 79),(R u106 Z1749 106),Z2806,(R (R Z666 u69 69) u79 79)⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),(R (R Z3259 u123 123) u125 125),(R Z985 u81 81)⟩⟩,⟨⟨Z149,Z1216,(R u106 Z2253 106),Z3755⟩,⟨(R u106 Z492 106),(R (R Z1551 u90 90) u126 126),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4078⟩,⟨Z791,(R Z1791 u33 33),Z2841,Z791⟩,⟨Z1039,(R u101 Z1988 101),Z3323,Z1039⟩⟩,⟨⟨Z176,(R u26 Z1305 26),(R Z2299 u173 173),Z3911⟩,⟨(R Z538 u15 15),Z1588,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z538 u15 15)⟩,⟨Z821,(R (R Z1840 u44 44) u164 164),Z2906,Z821⟩,⟨(R u85 Z1104 85),Z2026,Z3471,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1166 85),Z2056,Z3609⟩,⟨(R (R Z347 u69 69) u79 79),Z1428,(R Z2379 u126 126),Z3954⟩,⟨Z597,Z1651,Z2692,Z597⟩,⟨Z945,(R u37 Z1906 37),(R u62 Z3178 62),Z945⟩⟩,⟨⟨(R u65 Z116 65),Z1196,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3670⟩,⟨(R u65 Z434 65),(R u26 Z1511 26),Z2416,Z4050⟩,⟨Z683,(R (R Z1761 u97 97) u114 114),Z2814,Z683⟩,⟨Z992,(R u37 Z1959 37),Z3298,Z992⟩⟩,⟨⟨Z154,Z1222,(R u106 Z2260 106),Z3823⟩,⟨(R u106 Z503 106),Z1558,Z2483,Z4110⟩,⟨Z795,Z1799,Z2859,Z795⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),Z3351,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z181,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2329,(R (R Z3919 u15 15) u79 79)⟩,⟨Z547,Z1606,Z2613,Z547⟩,⟨(R Z825 u79 79),Z1854,Z2910,(R Z825 u79 79)⟩,⟨(R u85 Z1110 85),Z2031,Z3500,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1133 21),Z2044,Z3519⟩,⟨Z186,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2344,Z3931⟩,⟨(R Z560 u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2626,(R Z560 u79 79)⟩,⟨(R u50 (R u26 Z898 26) 50),Z1869,(R u57 Z2926 57),(R u50 (R u26 Z898 26) 50)⟩⟩,⟨⟨(R u65 Z69 65),Z1180,(R u57 Z2080 57),Z3635⟩,⟨Z400,(R u21 Z1452 21),Z2388,(R (R Z3966 u15 15) u79 79)⟩,⟨Z617,Z1657,(R u50 Z2765 50),Z617⟩,⟨(R Z959 u17 17),(R u37 Z1913 37),Z3211,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),Z1202,(R (R Z2217 u105 105) u123 123),Z3703⟩,⟨(R u26 Z465 26),(R u26 Z1517 26),Z2435,Z4061⟩,⟨Z720,Z1773,(R Z2829 u53 53),Z720⟩,⟨Z1021,(R u37 Z1971 37),(R (R Z3312 u124 124) u126 126),Z1021⟩⟩,⟨⟨Z159,Z1228,Z2276,Z3895⟩,⟨Z520,(R Z1574 u15 15),(R u57 (R u50 Z2490 50) 57),Z4134⟩,⟨Z814,(R Z1813 u97 97),(R (R (R Z2881 u52 52) u64 64) u184 184),Z814⟩,⟨Z1076,Z2017,Z3424,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1143 21),Z2049,Z3525⟩,⟨Z191,(R Z1388 u89 89),(R u106 Z2356 106),(R (R Z3940 u15 15) u79 79)⟩,⟨Z567,Z1637,(R (R Z2642 u113 113) u123 123),Z567⟩,⟨(R u50 (R u26 Z903 26) 50),(R u37 Z1879 37),(R u62 (R u57 Z3106 57) 62),(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨(R u1 Z91 1),Z1189,(R u106 Z2161 106),Z3649⟩,⟨Z404,(R (R Z1496 u89 89) u125 125),(R Z2404 u15 15),(R (R Z3974 u15 15) u79 79)⟩,⟨Z651,Z1725,(R u62 (R u50 Z2771 50) 62),Z651⟩,⟨Z970,(R u101 Z1935 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z970⟩⟩,⟨⟨Z146,Z1206,(R (R Z2222 u105 105) u123 123),Z3747⟩,⟨(R Z481 u42 42),Z1529,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4070⟩,⟨Z788,Z1785,Z2838,Z788⟩,⟨Z1036,(R u101 Z1985 101),Z3319,Z1036⟩⟩,⟨⟨Z164,(R u57 (R u26 Z1245 26) 57),(R u37 Z2285 37),Z3903⟩,⟨Z532,Z1583,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4153⟩,⟨Z818,Z1818,Z2895,Z818⟩,⟨(R u21 Z1081 21),Z2023,Z3445,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1157 85),Z2053,Z3548⟩,⟨Z286,(R (R Z1393 u89 89) u123 123),(R u106 Z2368 106),Z3949⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1644,Z2679,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z941,(R u101 Z1895 101),(R u57 Z3118 57),Z941⟩⟩,⟨⟨(R u1 Z103 1),Z1193,Z2181,Z3665⟩,⟨(R u1 Z415 1),(R u26 Z1506 26),Z2411,Z4019⟩,⟨(R (R Z670 u69 69) u79 79),Z1751,Z2811,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z988 u81 81),(R u101 Z1939 101),(R (R Z3260 u123 123) u125 125),(R Z988 u81 81)⟩⟩,⟨⟨Z150,Z1217,Z2254,Z3756⟩,⟨Z496,Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4104⟩,⟨Z792,Z1796,Z2849,Z792⟩,⟨Z1040,(R u101 Z1995 101),Z3325,Z1040⟩⟩,⟨⟨Z177,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3914⟩,⟨Z541,Z1592,Z2594,Z541⟩,⟨Z822,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2907,Z822⟩,⟨(R u85 Z1106 85),Z2028,Z3472,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1167 85),Z2057,Z3610⟩,⟨(R (R Z352 u69 69) u79 79),Z1437,Z2382,Z3957⟩,⟨Z613,Z1653,(R (R Z2695 u114 114) u124 124),Z613⟩,⟨Z946,(R u37 Z1907 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z946⟩⟩,⟨⟨(R u65 Z117 65),Z1197,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3689⟩,⟨(R u65 Z443 65),(R u26 Z1512 26),Z2420,Z4053⟩,⟨Z684,Z1765,Z2815,Z684⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z3299,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,Z1223,(R u106 Z2262 106),Z3825⟩,⟨(R Z506 u90 90),Z1560,Z2484,Z4113⟩,⟨Z796,Z1800,Z2862,Z796⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),Z3352,(R u85 Z1060 85)⟩⟩,⟨⟨Z182,Z1341,(R u62 Z2332 62),Z3922⟩,⟨Z548,Z1608,(R (R (R Z2615 u52 52) u59 59) u179 179),Z548⟩,⟨Z883,Z1857,Z2911,Z883⟩,⟨(R u85 Z1111 85),Z2034,Z3501,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),Z2045,Z3521⟩,⟨Z187,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3933⟩,⟨(R Z564 u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2630,(R Z564 u79 79)⟩,⟨(R u50 Z899 50),Z1870,(R u57 Z2927 57),(R u50 Z899 50)⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R u57 Z2083 57),Z3641⟩,⟨Z401,(R Z1470 u157 157),Z2390,(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R Z639 u5 5) u15 15),Z1658,(R u62 Z2767 62),(R (R Z639 u5 5) u15 15)⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),Z3231,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1203,(R Z2218 u105 105),Z3742⟩,⟨(R u26 Z471 26),(R u62 (R u26 Z1518 26) 62),Z2437,Z4064⟩,⟨Z722,Z1774,(R Z2830 u53 53),Z722⟩,⟨Z1029,(R u37 Z1972 37),(R (R Z3316 u124 124) u126 126),Z1029⟩⟩,⟨⟨Z160,Z1231,(R u37 Z2278 37),Z3896⟩,⟨Z521,(R Z1577 u15 15),(R u50 Z2548 50),Z4137⟩,⟨Z815,(R Z1814 u97 97),(R (R (R Z2884 u52 52) u64 64) u184 184),Z815⟩,⟨(R u21 Z1077 21),Z2019,Z3425,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),Z2050,Z3545⟩,⟨(R Z272 u5 5),(R (R Z1389 u89 89) u123 123),Z2359,Z3943⟩,⟨Z570,Z1638,(R Z2643 u113 113),Z570⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u62 (R u57 Z3111 57) 62),Z921⟩⟩,⟨⟨(R u1 Z92 1),Z1190,(R u122 (R u106 Z2163 106) 122),Z3651⟩,⟨Z405,Z1500,(R Z2406 u15 15),(R (R Z3977 u15 15) u79 79)⟩,⟨Z654,(R u50 Z1728 50),Z2795,Z654⟩,⟨Z971,(R u101 Z1936 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z971⟩⟩,⟨⟨Z147,Z1213,(R u106 Z2250 106),Z3749⟩,⟨Z486,Z1540,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4072⟩,⟨Z789,(R Z1787 u33 33),Z2839,Z789⟩,⟨Z1037,(R u101 Z1986 101),Z3321,Z1037⟩⟩,⟨⟨Z173,(R u57 Z1248 57),(R u37 Z2287 37),Z3906⟩,⟨(R Z533 u15 15),Z1584,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4164⟩,⟨Z819,Z1825,Z2903,Z819⟩,⟨(R u21 Z1083 21),Z2024,Z3447,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1158 85),Z2054,Z3551⟩,⟨Z287,Z1425,Z2370,Z3951⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1646,Z2680,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u62 Z3166 62),Z943⟩⟩,⟨⟨(R u1 Z104 1),Z1194,Z2183,Z3666⟩,⟨(R u1 Z417 1),(R u62 (R u26 Z1507 26) 62),Z2413,Z4027⟩,⟨Z671,(R u106 Z1753 106),Z2812,Z671⟩,⟨Z989,Z1957,(R Z3261 u125 125),Z989⟩⟩,⟨⟨Z151,Z1219,Z2256,Z3820⟩,⟨(R u106 Z498 106),Z1554,Z2465,Z4105⟩,⟨Z793,Z1797,(R Z2855 u117 117),Z793⟩,⟨Z1041,(R u101 Z1996 101),Z3327,Z1041⟩⟩,⟨⟨Z178,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3917⟩,⟨Z542,Z1597,Z2607,Z542⟩,⟨Z823,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2908,Z823⟩,⟨(R u85 Z1107 85),Z2029,Z3473,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1168 85),Z2058,Z3611⟩,⟨Z353,(R (R Z1442 u90 90) u124 124),Z2383,Z3960⟩,⟨Z614,Z1654,(R (R Z2697 u114 114) u124 124),Z614⟩,⟨Z954,(R u37 Z1908 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z954⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3690⟩,⟨(R (R Z455 u89 89) u105 105),(R u62 (R u26 Z1513 26) 62),Z2425,Z4055⟩,⟨Z687,Z1770,Z2823,Z687⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z3300,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z156,Z1224,(R u106 Z2264 106),Z3854⟩,⟨Z512,Z1562,Z2485,Z4124⟩,⟨Z797,Z1801,Z2863,Z797⟩,⟨(R u85 Z1062 85),Z2009,Z3376,(R u85 Z1062 85)⟩⟩,⟨⟨Z183,Z1352,Z2333,Z3924⟩,⟨Z554,Z1614,(R (R (R Z2616 u52 52) u59 59) u179 179),Z554⟩,⟨(R u26 Z894 26),Z1865,(R u57 Z2923 57),(R u26 Z894 26)⟩,⟨Z1129,Z2035,Z3505,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1141 21),Z2046,Z3522⟩,⟨Z188,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2349 62),Z3936⟩,⟨Z565,Z1634,Z2639,Z565⟩,⟨(R u26 Z900 26),(R u37 Z1873 37),(R u57 Z2928 57),(R u26 Z900 26)⟩⟩,⟨⟨Z88,Z1187,(R (R Z2086 u33 33) u42 42),Z3644⟩,⟨Z402,(R u85 Z1475 85),Z2394,(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R Z640 u5 5) u15 15),Z1712,(R u62 Z2768 62),(R (R Z640 u5 5) u15 15)⟩,⟨Z967,(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z967⟩⟩,⟨⟨(R u65 Z130 65),Z1204,(R (R Z2219 u105 105) u123 123),Z3745⟩,⟨(R u26 Z473 26),(R u62 (R u26 Z1519 26) 62),Z2439,Z4067⟩,⟨Z723,Z1775,(R Z2832 u53 53),Z723⟩,⟨Z1032,(R u37 Z1974 37),Z3317,Z1032⟩⟩,⟨⟨Z161,(R u57 (R u26 Z1239 26) 57),(R u37 Z2281 37),(R (R Z3897 u15 15) u79 79)⟩,⟨Z522,(R Z1579 u15 15),(R u50 Z2551 50),Z4140⟩,⟨Z816,(R Z1815 u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),Z816⟩,⟨(R u21 Z1078 21),Z2020,Z3427,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1154 u151 151),Z2051,Z3546⟩,⟨Z284,(R (R Z1390 u89 89) u123 123),(R u106 Z2362 106),Z3945⟩,⟨Z576,Z1640,(R (R Z2644 u113 113) u123 123),Z576⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u101 Z1889 101),(R u62 (R u57 Z3112 57) 62),(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z100 1),Z1191,(R u106 (R Z2165 u105 105) 106),Z3661⟩,⟨Z406,(R u26 Z1501 26),(R Z2408 u15 15),(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1734 u33 33) u42 42),(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z665 u69 69) u79 79)⟩,⟨Z982,(R u101 Z1937 101),(R (R Z3258 u123 123) u125 125),Z982⟩⟩,⟨⟨Z148,Z1215,(R u106 Z2251 106),Z3752⟩,⟨(R u106 Z489 106),(R (R Z1548 u90 90) u126 126),(R (R Z2459 u64 64) u176 176),Z4075⟩,⟨Z790,(R Z1788 u33 33),Z2840,Z790⟩,⟨Z1038,(R u101 Z1987 101),Z3322,Z1038⟩⟩,⟨⟨Z175,(R u57 Z1251 57),(R u37 Z2291 37),Z3909⟩,⟨(R Z534 u15 15),Z1586,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z534 u15 15)⟩,⟨Z820,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2905,Z820⟩,⟨(R u21 Z1085 21),Z2025,Z3470,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1159 85),Z2055,Z3608⟩,⟨Z288,Z1426,(R u106 Z2373 106),Z3952⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1649,Z2683,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z944,Z1905,(R u62 Z3168 62),Z944⟩⟩,⟨⟨(R u65 Z115 65),Z1195,Z2188,Z3668⟩,⟨(R Z429 u137 137),(R u62 Z1510 62),Z2414,Z4033⟩,⟨Z678,(R u106 Z1756 106),Z2813,Z678⟩,⟨Z990,Z1958,(R (R Z3263 u123 123) u125 125),Z990⟩⟩,⟨⟨Z152,Z1221,Z2258,Z3821⟩,⟨(R u106 Z500 106),Z1557,Z2482,Z4107⟩,⟨Z794,Z1798,(R Z2858 u117 117),Z794⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),Z3328,(R u21 Z1044 21)⟩⟩,⟨⟨Z179,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3918⟩,⟨Z546,(R Z1605 u79 79),Z2610,Z546⟩,⟨(R Z824 u79 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2909,(R Z824 u79 79)⟩,⟨(R u85 Z1109 85),Z2030,Z3475,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1170 85),Z2060,Z3612⟩,⟨Z370,Z1447,Z2385,(R (R Z3963 u15 15) u79 79)⟩,⟨Z615,Z1655,Z2753,Z615⟩,⟨Z956,(R u37 Z1910 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z956⟩⟩,⟨⟨(R u65 Z126 65),Z1200,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3694⟩,⟨Z459,(R u62 Z1515 62),(R Z2432 u79 79),Z4056⟩,⟨Z690,Z1771,Z2824,Z690⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z3310,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,Z1225,Z2267,Z3866⟩,⟨Z515,Z1566,Z2486,Z4129⟩,⟨(R Z798 u15 15),Z1808,Z2875,(R Z798 u15 15)⟩,⟨(R u85 Z1066 85),Z2011,Z3412,(R u85 Z1066 85)⟩⟩,⟨⟨Z184,Z1358,(R u62 Z2339 62),Z3925⟩,⟨Z558,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z558⟩,⟨Z895,Z1866,(R u57 Z2924 57),Z895⟩,⟨(R u21 Z1130 21),Z2042,Z3506,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
