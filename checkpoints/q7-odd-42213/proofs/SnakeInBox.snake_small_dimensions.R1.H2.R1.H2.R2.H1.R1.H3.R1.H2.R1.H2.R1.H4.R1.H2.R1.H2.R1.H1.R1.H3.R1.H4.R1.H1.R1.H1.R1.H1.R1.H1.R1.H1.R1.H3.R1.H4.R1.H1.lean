import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2713900 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644636744) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 16040714439) (lf 16712114389)) (node (lf 7379454313395251101828) (lf 33538661720085) (lf 119311441764553) (lf 3449251)) (node (lf 5838675991) (lf 4362592315) (lf 1585320401457348640) (lf 3162443)) (node (lf 53330676293661) (lf 127007486173319) (lf 136904835670185) (lf 16644177936))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 14027448465) (lf 16712016089)) (node (lf 7674638256168252833928) (lf 9002857884217955877012) (lf 6241869851) (lf 3522847)) (node (lf 1261021641035644936) (lf 1441187619047702576) (lf 130307497435301) (lf 3539287)) (node (lf 1859747) (lf 110514274869385) (lf 130307497500845) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 17046683755) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 14698569875) (lf 2089087)) (node (lf 29139004497941) (lf 864792845361676440) (lf 12839352759550854397980) (lf 3211569)) (node (lf 7969822190145161560200) (lf 1613893) (lf 9076870068535266394310) (lf 3359079)) (node (lf 8412526037914533249156) (lf 1794255) (lf 1958065) (lf 98967321215016))) (node (node (lf 40133852274697) (lf 106114751783081) (lf 9003002018649834291348) (lf 2072801)) (node (lf 99516339658901) (lf 35738221977629) (lf 53332690001999) (lf 3375425)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 128108608659625) (lf 3252619)) (node (lf 1035923583082487970) (lf 13758931085) (lf 2007267) (lf 125357211287616)))) (node (node (node (node (lf 1597573) (lf 126458065109076) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 16040714383) (lf 16980549813)) (node (lf 918828892453707908) (lf 1387141674136010772) (lf 136903762043081) (lf 3293455)) (node (lf 188435) (lf 8523358271) (lf 15101305041) (lf 3342667)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 876643) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 1728595) (lf 2056315)) (node (lf 10134659219) (lf 170428463464470) (lf 14832853147) (lf 3375401)) (node (lf 101715094462613) (lf 1441187618913386528) (lf 9003056068993060733092) (lf 3342685)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 69826438291503) (lf 12886237248))) (node (node (lf 13355835527) (lf 7449600047) (lf 1531274456545771540) (lf 14093884496544365527102)) (node (lf 46732801155093) (lf 4094124059) (lf 139103053766813) (lf 3506485)) (node (lf 102265051635858) (lf 55531042086981) (lf 9076870068535266164902) (lf 3309929)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 1908913) (lf 123156577386536))) (node (node (lf 110510650499207) (lf 12953460905) (lf 1540278906820018198) (lf 1843393)) (node (lf 117110136316053) (lf 103916399665309) (lf 6510338127) (lf 3522881)) (node (lf 10551960982613844475918) (lf 56630151028807) (lf 136904835915977) (lf 3416479)) (node (lf 26940786663433) (lf 6376005711) (lf 2023651) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 139652204838996) (lf 1335443) (lf 1335443)) (lf 483373) (lf 53331750412305) (lf 17114800375)) (node (lf 113811198713999) (lf 103915996995749) (lf 136903762026697) (lf 3424537)) (node (lf 118207768879239) (lf 8523341883) (lf 15504023779) (lf 3391829)) (node (lf 864779649611399312) (lf 57729796874309) (lf 2056427) (lf 117657945423896))) (node (node (node (lf 1543577607) (lf 139653278580836) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 6107619411) (lf 16980599003)) (node (lf 12013723795) (lf 106115288703129) (lf 14698569883) (lf 3522857)) (node (lf 88520954912905) (lf 565315) (lf 61029808136231) (lf 3440993)) (node (lf 125905692598437) (lf 8560262142083443753096) (lf 16040911055) (lf 15033720928))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 117112149942421) (lf 17114833145)) (node (lf 83418980840616371454885892) (lf 16845873339) (lf 121510330736797) (lf 3424567)) (node (lf 51131384569883) (lf 125907840344261) (lf 57731273498665) (lf 3309933)) (node (lf 3154436103) (lf 6241755205) (lf 1007699) (lf 139649252048936))) (node (node (lf 84122371432581) (lf 3959857203) (lf 135804653068487) (lf 3195139)) (node (lf 117110136283269) (lf 106115557138589) (lf 123710025162959) (lf 3227975)) (node (lf 2214797329) (lf 118211393167559) (lf 15638241481) (lf 3441023)) (node (lf 10920940888539839889416) (lf 7449731143) (lf 2056403) (lf 15301640259)))) (node (node (node (node (lf 1409359877) (lf 16644751446) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 12396576851988690042896) (lf 17114783959)) (node (lf 6493974569610265067656) (lf 6936804533563976614036) (lf 8265118743802991411352) (lf 3244315)) (node (lf 117657878806662) (lf 8523341871) (lf 13134568226422340206628) (lf 3359063)) (node (lf 811043) (lf 12101532526851584983048) (lf 16980484325) (lf 92369446043676))) (node (node (node (lf 2617434119) (lf 2031723) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 14698586323) (lf 16980598973)) (node (lf 46730922074131) (lf 136901614280857) (lf 53332555816989) (lf 3260715)) (node (lf 7969714099905612644488) (lf 1614019) (lf 13208364209366475784230) (lf 3375461)) (node (lf 125906229502117) (lf 1695949) (lf 9372022478413690945710) (lf 2031779))) (node (node (lf 40134925950983) (lf 35737416605737) (lf 8117540287063797563540) (lf 17114800321)) (node (lf 99516339626131) (lf 1548349) (lf 1826911) (lf 3178813)) (node (lf 88521223397525) (lf 125908377247941) (lf 1621353597059530792) (lf 3309935)) (node (lf 127005338443943) (lf 14832771277) (lf 679987) (lf 109964048269376))) (node (node (lf 92919001391241) (lf 12148170899) (lf 9076798002144061571222) (lf 3293443)) (node (lf 1677910035) (lf 139100905971869) (lf 1843297) (lf 3408201)) (node (lf 6509830161) (lf 118210990497927) (lf 128108474212521) (lf 105562780467216)) (node (lf 101716705222823) (lf 14966989007) (lf 1728691) (lf 2064579))))) (node (node (node (node (node (lf 1106053) (lf 16913072200) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 13893165199) (lf 16712114357)) (node (lf 86321394720901) (lf 1387141674136125476) (lf 136903762043093) (lf 3514795)) (node (lf 1677910023) (lf 69823350956091) (lf 12986944728738600452128) (lf 3244363)) (node (lf 35736342700049) (lf 127008023044231) (lf 9150634525732254580904) (lf 16912613392))) (node (node (node (lf 11074084997) (lf 15772418144) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 14027432137) (lf 16712016057)) (node (lf 1543675923) (lf 9002857885867424645268) (lf 14967087323) (lf 3178789)) (node (lf 1261025489527685128) (lf 1441187619047702560) (lf 9003074085041039229124) (lf 3178845)) (node (lf 1351717) (lf 128107668906181) (lf 9298226494919463764140) (lf 16644276252))) (node (node (node (lf 13355786375) (lf 2064632) (lf 13355786375) (lf 13355786375)) (lf 3288719375) (lf 1744981) (lf 1720444884832075870)) (node (lf 46731190542357) (lf 1116998273120665752) (lf 123709890978005) (lf 3375413)) (node (lf 10404369013426366930962) (lf 46734412161093) (lf 9076870068535266394278) (lf 3424615)) (node (lf 8412526040113556504708) (lf 1925327) (lf 16040730801) (lf 105564391079976))) (node (node (lf 40134926016521) (lf 11879702697) (lf 1761367) (lf 2072769)) (node (lf 117108525703317) (lf 35738221912093) (lf 69825498701911) (lf 3408193)) (node (lf 8117414157133615890572) (lf 8412670172895966150788) (lf 16712016103) (lf 3449251)) (node (lf 1035923583015338118) (lf 15906611405) (lf 2007251) (lf 15772155968)))) (node (node (node (node (lf 1204359) (lf 15772319828) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 16443547861)) (node (lf 9961593105863934074886) (lf 103916265447603) (lf 119311441666201) (lf 3277077)) (node (lf 188423) (lf 4362592303) (lf 8302034753247350751392) (lf 3391821)) (node (lf 88521223381137) (lf 1646665) (lf 1007723) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 15301697636) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 5839167571) (lf 8523833435)) (node (lf 10403094675) (lf 170427658059798) (lf 14967070931) (lf 3408169)) (node (lf 88520954929289) (lf 106115557105825) (lf 9003074083391570215076) (lf 3318163)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 69826438094895) (lf 1597603))) (node (node (lf 11208417415) (lf 11879702695) (lf 1531270608053633044) (lf 1720444884026638398)) (node (lf 29139004465157) (lf 8254890043) (lf 123709890928845) (lf 3522869)) (node (lf 119859250954395) (lf 55531042021381) (lf 9076870067985174806694) (lf 3342697)) (node (lf 2751782919) (lf 5436448837) (lf 1712305) (lf 11275165736))) (node (node (lf 92919001325703) (lf 11879653521) (lf 1540282755446259734) (lf 1144052860462039232)) (node (lf 99516339626117) (lf 139100906021045) (lf 8523620447) (lf 3547567)) (node (lf 1318945) (lf 56630687899719) (lf 136904835915945) (lf 3359103)) (node (lf 57727649128487) (lf 7449747535) (lf 2023635) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 123159664394326) (lf 1597587) (lf 1597587)) (lf 483375) (lf 53331750395977) (lf 16712130791)) (node (lf 113261375774854) (lf 103916265447589) (lf 119311307448473) (lf 3473689)) (node (lf 83573018345606) (lf 8523341883) (lf 8634112179769926238370) (lf 3473749)) (node (lf 1008911880453062800) (lf 57729796874249) (lf 1941613) (lf 16644243480))) (node (node (node (lf 4764803079) (lf 16644882534) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 5839151123) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 136902151184565) (lf 9224371956933029675162) (lf 3162411)) (node (lf 101715094446217) (lf 581699) (lf 13208364209916567371846) (lf 3490145)) (node (lf 99517145063557) (lf 647245) (lf 16040911023) (lf 15301640227))) (node (node (lf 1122313) (lf 1450033) (lf 119311307415701) (lf 2089213)) (node (lf 86321931657363) (lf 12550824091) (lf 139103053717661) (lf 3473719)) (node (lf 51131384602653) (lf 125908377215173) (lf 57731273269289) (lf 3342701)) (node (lf 6912598055) (lf 7315497029) (lf 1007667) (lf 16644472884))) (node (node (lf 92919001325701) (lf 483379) (lf 135804653068439) (lf 3227907)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 140202699612375) (lf 3293511)) (node (lf 4362346521) (lf 127007486189767) (lf 15638241449) (lf 3506559)) (node (lf 10920940892388331929608) (lf 7449862223) (lf 2056371) (lf 2031683)))) (node (node (node (node (lf 4630585349) (lf 16913186902) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14027448521) (lf 16577781975)) (node (lf 7674566190327676371080) (lf 9002857885867424759972) (lf 9150593986187843141784) (lf 3326235)) (node (lf 1253401) (lf 139650863194298) (lf 13134550210374361710628) (lf 3424599)) (node (lf 1351843) (lf 12101532530700077023240) (lf 15906676941) (lf 105563585773596))) (node (node (node (lf 4764917767) (lf 2031851) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 14295916691) (lf 16980484317)) (node (lf 29139004465171) (lf 106115288604825) (lf 53332555767885) (lf 3309867)) (node (lf 7969822190145161576596) (lf 1630403) (lf 128108608413863) (lf 3391845)) (node (lf 125906229436549) (lf 1679555) (lf 1958125) (lf 2064419))) (node (node (lf 22541666164741) (lf 35737416572945) (lf 9003002018649834406036) (lf 2089153)) (node (lf 117108525670547) (lf 35738222026805) (lf 53332690034775) (lf 3277117)) (node (lf 121508719730843) (lf 125907840311429) (lf 15638257893) (lf 3342703)) (node (lf 127004935774343) (lf 15906513101) (lf 1666398938913718322) (lf 116561118134336))) (node (node (lf 110511187435657) (lf 12550824083) (lf 9076770979996205891734) (lf 3326211)) (node (lf 47830433718291) (lf 139100905906333) (lf 53332690051153) (lf 3424585)) (node (lf 6510092321) (lf 127007083520135) (lf 16712016073) (lf 109960827043856)) (node (lf 101716168335497) (lf 16040730831) (lf 9224480056518695862450) (lf 116561655005256))))) (node (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 16040845519) (lf 16980549861)) (node (lf 95118293082253) (lf 1387141674136125460) (lf 119311441764505) (lf 3547567)) (node (lf 47830433718279) (lf 4362592303) (lf 1585320401457250336) (lf 3260747)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 893035) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 16644833376) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 15101206729) (lf 16711884985)) (node (lf 1812111379) (lf 4228177943) (lf 14832853203) (lf 3227941)) (node (lf 1261025489527668744) (lf 11806208975238779502624) (lf 9003074085041039229092) (lf 3277149)) (node (lf 55528357437477) (lf 119310502109321) (lf 1957999) (lf 16912711708))) (node (node (node (lf 10134610055) (lf 17047683198) (lf 10134610055) (lf 10134610055)) (lf 7449485359) (lf 51132995510293) (lf 1720444884832075838)) (node (lf 29138736029701) (lf 4228358203) (lf 139103053766869) (lf 3391797)) (node (lf 102814874558611) (lf 55531042054213) (lf 8781695141208057757862) (lf 3457383)) (node (lf 1368103) (lf 1794243) (lf 1941713) (lf 13087604776))) (node (node (lf 40134926082057) (lf 11879702673) (lf 1540282755446358086) (lf 2040033)) (node (lf 99516071190661) (lf 11658617006051033448476) (lf 6510338135) (lf 3440961)) (node (lf 10551960982613844508694) (lf 1630279) (lf 15638257865) (lf 3187075)) (node (lf 1384489) (lf 1695823) (lf 2007219) (lf 16644571200)))) (node (node (node (node (lf 1335431) (lf 16644735060) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 1712209) (lf 16443547829)) (node (lf 96216999387271) (lf 101716973740197) (lf 136903762043033) (lf 3375385)) (node (lf 712727) (lf 69823350956079) (lf 1859683) (lf 3178833)) (node (lf 106113677893785) (lf 40136939708425) (lf 1941739) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 16644866148) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 6107603027) (lf 8523833403)) (node (lf 12013707411) (lf 170428463366166) (lf 16846151899) (lf 3424553)) (node (lf 101715631349911) (lf 12953559201) (lf 9003074085041038983332) (lf 3375457)) (node (lf 88255274414894044026257412) (lf 8560262138234951729288) (lf 13503516619794991923246) (lf 14228414548))) (node (node (lf 13355901063) (lf 12819226791) (lf 1531274456545656852) (lf 14093884496544365527102)) (node (lf 46732801187861) (lf 12685107379) (lf 139103322218709) (lf 3359031)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 1908841) (lf 3178861)) (node (lf 6912548903) (lf 6241787981) (lf 1071986469257216176) (lf 16644374568))) (node (node (lf 110511187370119) (lf 1466419) (lf 119311441748167) (lf 3162371)) (node (lf 117108525670533) (lf 139100906021021) (lf 8523604055) (lf 3178821)) (node (lf 4362346525) (lf 47833655336967) (lf 128108608430249) (lf 3383707)) (node (lf 57727649128457) (lf 5436465167) (lf 2023603) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 126458199326806) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 53331750395921) (lf 16712130775)) (node (lf 1187857) (lf 101716973625493) (lf 136903762026649) (lf 3490073)) (node (lf 117657945956498) (lf 8523341871) (lf 1876069) (lf 3490133)) (node (lf 303139) (lf 12101532530700077023300) (lf 1639370194860933164) (lf 16912678936))) (node (node (node (lf 1543626759) (lf 16913317990) (lf 1543626759) (lf 1543626759)) (lf 11611185293) (lf 6107586579) (lf 16846119099)) (node (lf 1220629) (lf 101716973658265) (lf 1810525) (lf 3195179)) (node (lf 119309428007049) (lf 680003) (lf 13208364209916567371814) (lf 3514795)) (node (lf 125906229469349) (lf 745551) (lf 16040714415) (lf 1925283))) (node (node (lf 22541666164743) (lf 35737416622121) (lf 121510330671253) (lf 17114833089)) (node (lf 99516071190675) (lf 16845856923) (lf 139103053652125) (lf 3506487)) (node (lf 33537050976269) (lf 117111478853765) (lf 57731139051561) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 100344827939109294114897932) (lf 811091) (lf 16912908340))) (node (node (lf 110511187370117) (lf 417811) (lf 9076798002144061571270) (lf 3252619)) (node (lf 1237015) (lf 103915996946589) (lf 140202699579599) (lf 3342663)) (node (lf 6509830169) (lf 113812943986823) (lf 136904835899593) (lf 3539327)) (node (lf 10920940892388331913224) (lf 7449731087) (lf 1859795) (lf 2031811)))) (node (node (node (node (lf 2483200005) (lf 139652339056726) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 114912858284177) (lf 16712114393)) (node (lf 7674638247921714299016) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3359007)) (node (lf 13745439023113) (lf 139650863194286) (lf 13134568226422339960868) (lf 3473751)) (node (lf 1368227) (lf 12101532530700077006856) (lf 15906676909) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 2064491) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 14698602707) (lf 16980353213)) (node (lf 46732801122323) (lf 136902151184537) (lf 53332555767837) (lf 3326251)) (node (lf 7969822186296669536392) (lf 1728707) (lf 127008828350631) (lf 3457381)) (node (lf 6641602578041397330052) (lf 1794253) (lf 1958121) (lf 2064547))) (node (node (lf 40133852209157) (lf 11215841098488869093392) (lf 9002984002601856041108) (lf 2072825)) (node (lf 117110136283283) (lf 35738222026781) (lf 69825498701915) (lf 3309885)) (node (lf 88521223348365) (lf 125908377182341) (lf 136904835916005) (lf 3482023)) (node (lf 127005338427527) (lf 14832738501) (lf 2023669) (lf 117660629778496))) (node (node (lf 110512261243017) (lf 837768498751226002) (lf 9076798002144061472918) (lf 3350935)) (node (lf 1677910023) (lf 9298023808194401632412) (lf 53332690051105) (lf 3457353)) (node (lf 35736342732825) (lf 127008023109831) (lf 16712016041) (lf 117657408552976)) (node (lf 97318121808009) (lf 14027448463) (lf 16980582645) (lf 117661166649416))))) (node (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 14966972559) (lf 16980549845)) (node (lf 112710479126669) (lf 1387137825643986964) (lf 123709622509769) (lf 3383707)) (node (lf 5838675991) (lf 532543) (lf 1585320401323032608) (lf 3293515)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 909419) (lf 10939990040))) (node (node (node (lf 11074117765) (lf 16913268832) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 14027399313) (lf 9187586568371679461560)) (node (lf 1812127763) (lf 170428463464486) (lf 16846135515) (lf 3211559)) (node (lf 84122774184073) (lf 1441187619047604256) (lf 8707908163813707907236) (lf 3293533)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 69826438291535) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 17047715966) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 1531274456545771588) (lf 1720444884831944766)) (node (lf 46730922074117) (lf 4094124083) (lf 121510733455517) (lf 3473717)) (node (lf 120407060603027) (lf 46734143692805) (lf 9076843046387410583718) (lf 3539303)) (node (lf 3154452519) (lf 1925339) (lf 1941681) (lf 117659019165736))) (node (node (lf 84122371432583) (lf 106114751766697) (lf 1540282755446358038) (lf 2040001)) (node (lf 117108257235077) (lf 106115557187765) (lf 69825498701903) (lf 3506497)) (node (lf 10551960982613844508686) (lf 47834058006599) (lf 15638257833) (lf 3219847)) (node (lf 26940786663461) (lf 5436465223) (lf 2056439) (lf 16913006656)))) (node (node (node (node (lf 1597575) (lf 16913170516) (lf 1597575) (lf 1597575)) (lf 385069) (lf 53331750412361) (lf 16443416757)) (node (lf 113809185431687) (lf 101716973740181) (lf 123709622493385) (lf 3408153)) (node (lf 118207768879251) (lf 8523358271) (lf 6913040483) (lf 3375445)) (node (lf 106113677861009) (lf 44535120453641) (lf 1958123) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 16913301604) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 5704933395) (lf 8255135803)) (node (lf 10403111059) (lf 106115288703145) (lf 14967070875) (lf 3457321)) (node (lf 101715094462601) (lf 7121298999747529801888) (lf 1892455) (lf 3408225)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 17114718439) (lf 14362632278))) (node (node (lf 13356032135) (lf 11745419407) (lf 121510330785989) (lf 17114718431)) (node (lf 46732801122309) (lf 12685107355) (lf 139103053717709) (lf 3408183)) (node (lf 51129237069845) (lf 117111747322053) (lf 57731273498697) (lf 3244397)) (node (lf 56627600613383) (lf 7315529805) (lf 1007715) (lf 16912810024))) (node (node (lf 110512261111943) (lf 434227) (lf 119311441649815) (lf 3187075)) (node (lf 117110136348821) (lf 106115557138605) (lf 123710025195735) (lf 3211591)) (node (lf 6509830173) (lf 98531217821735768159698950) (lf 16712016101) (lf 3408255)) (node (lf 10920940892388331929636) (lf 6375989319) (lf 2056419) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 15772336214) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 53331750363153) (lf 17114783975)) (node (lf 44533509398537) (lf 103915996881045) (lf 136903761928345) (lf 3522841)) (node (lf 117657945956486) (lf 1040447) (lf 13134568226422340206660) (lf 3539285)) (node (lf 319523) (lf 12101424440460528091144) (lf 1639370194860736556) (lf 10940022812))) (node (node (node (lf 2617368583) (lf 139653412798566) (lf 2617368583) (lf 2617368583)) (lf 15906218149) (lf 14430150867) (lf 9372081034554964132026)) (node (lf 15944596496403) (lf 136901614280873) (lf 53332555817045) (lf 3244331)) (node (lf 6789122479188201341064) (lf 811075) (lf 13208337187768711561254) (lf 3539297)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 140203773452495) (lf 2031651))) (node (node (lf 40133852209159) (lf 35737416622097) (lf 9003002018649834406084) (lf 2089209)) (node (lf 117108257235091) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3522871)) (node (lf 51131384569877) (lf 125907571875973) (lf 1621353597059760168) (lf 3285391)) (node (lf 96218610196615) (lf 14027432133) (lf 811059) (lf 13087801408))) (node (node (lf 110512261111941) (lf 12550840499) (lf 8191327264458147414166) (lf 3260675)) (node (lf 1677910035) (lf 139100905971885) (lf 1144037465621479630) (lf 3375433)) (node (lf 4362346513) (lf 127008023060679) (lf 136904835899561) (lf 92368640737296)) (node (lf 92919941079177) (lf 14027448519) (lf 1859763) (lf 2064451)))) (node (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 15101206735) (lf 16712114361)) (node (lf 7674638256168252850312) (lf 9002839869819446395028) (lf 1794139) (lf 3490079)) (node (lf 1261025489527685140) (lf 1581121) (lf 128108474179749) (lf 3490135)) (node (lf 1466531) (lf 114912455614661) (lf 139104127590573) (lf 116558702215196))) (node (node (node (lf 10134560903) (lf 2064619) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 14430134419) (lf 9335178535360133824700)) (node (lf 15944596496389) (lf 136901614182553) (lf 53332555702301) (lf 3178801)) (node (lf 7969822190145161576584) (lf 1859779) (lf 131407143297191) (lf 3539301)) (node (lf 8412490009117514285188) (lf 1695939) (lf 1958097) (lf 17046986878))) (node (node (lf 22541666230281) (lf 11215908654132681342992) (lf 9003002017000365523092) (lf 16980582593)) (node (lf 86321931657349) (lf 35738221977645) (lf 6510338139) (lf 3350935)) (node (lf 121508719763613) (lf 7822338331541218279556) (lf 128108608659657) (lf 3539315)) (node (lf 783718705347707014) (lf 15906480325) (lf 2056437) (lf 123158187999296))) (node (node (lf 6198790635083801870468) (lf 1482805) (lf 9076798001593970114710) (lf 3416479)) (node (lf 204823) (lf 4362592315) (lf 1585320401457348688) (lf 3539273)) (node (lf 53328528777241) (lf 118211393151111) (lf 15638012073) (lf 123154966773776)) (node (lf 101716168319113) (lf 14966972615) (lf 16712114405) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5b60b683070645 0xb8431f84d30f45 0x1d8c398484985b2 0xa8a426c6911097) (w 0x6cc14cc2990bca 0x1744323484f81d6 0x1cee3b4873a90a3 0x1a34343871908d5)) (q (w 0x139442ac12310a7 0x2166272846a90af 0x13d630c84f508e9 0x1bdc42dc76d0e31) (w 0x154c1cc846b10bb 0x1db4366485f86d6 0xaa4431c68d10c3 0x324432c26f023e))) (q (q (w 0x149c2f0852c90cf 0x14b6083811e8a4f 0xf24044808f0139 0x21ae42d868c90d3) (w 0x174c154486d88ce 0x1dc436a886f8c8e 0x1c6c38f86810d06 0x21ce2ec846690e3)) (q (w 0x116c01680db0029 0x178c22c487588ae 0x17c422d445988c2 0x11e430d838688c3) (w 0x1db43b5487788ee 0x13b4438846690f3 0x11f243dc42b021a 0xdc423bc4770bd6)))) (q (q (q (w 0xd5422e447d89e2 0x216243fc0f110fb 0x182442148598202 0x125c3fd48818c06) (w 0x124c4064883892a 0x1e3a441c8831002 0x220c3c9878d0922 0x220e074845a8f1b)) (q (w 0x1f9a442c7690dc5 0x1fa232cc6590ca2 0x196632c88470cbe 0x1dac443c76d0e59) (w 0x1f32445c5051113 0x142446c2b50572 0x19543f2405186f2 0x195632c8843108a))) (q (q (w 0x19663a2875d0e39 0x1c4238ec5d50a35 0x2246397888f8ed2 0x148a449c5990a45) (w 0x221c38c48958af2 0x1cce39a8732910f 0x226628288978dce 0x22143624325864a)) (q (w 0x226e1bb847a910b 0x115a44ec5d10c85 0xafc3e9489f869e 0x220a3e0c88d0f82) (w 0xc2432348838c1e 0x22863b686e0911b 0x882451c8610dc1 0x17b414e48a5835e))))) (q (q (q (q (w 0x99e1338220914f 0xa9a454c34f08b1 0x9bc14348ab8d9a 0x12d42c9863e915b) (w 0x180c2fe87d4915f 0x17f4303880c9163 0x1aec39587069167 0xa7245ac215076e)) (q (w 0x22e606e88b784f2 0x189a45dc0dd0029 0xde400a48bd8b02 0x85433e86bc917f) (w 0x189c2f1847a8d7b 0x116a460c61506f2 0x214423248c3886e 0x231e2eb851a918b))) (q (q (w 0x232626384d10791 0x232e1d683d7075d 0x52466c7690d89 0x1b223fac7b90fea) (w 0x112c14387150e6a 0x122c24b8818919f 0x200424687fc91a3 0x1d7438948d191a2)) (q (w 0x234e28d844b0e7a 0xa7246ac8910a0d 0x235e077860705f2 0x1132450c8a10ed5) (w 0x1cd438a48d591aa 0x22fe19d88be8e2b 0x191a46cc76d0e81 0x176422548db8c56)))) (q (q (q (w 0x1aee35d821491bb 0x237e25183dd0791 0x82a470c85108cd 0xc8a471c57f04d2) (w 0x232443a48e59146 0x22ee07888ba90eb 0xa8240ec6571039 0xf6417e83b10046)) (q (w 0x541a78459099e 0x17e421c843b0792 0x239e25385fa9193 0xd3c00a83c904f2) (w 0x232422e845b06aa 0x134445448c99176 0x23a621c83c91153 0x4e2475c5a30b99))) (q (q (w 0x14c0a048ed80f6 0x237c22d48ef82d6 0xc2415348df88ba 0x934125832e91e3) (w 0x37c0698014849b 0xc2447282a6865f 0x23ce06f814091cb 0x23d635687630dc9)) (q (w 0x17ea47bc3530a51 0x108c1d848f98c6a 0x21d407788e891f7 0x77c10b821b1192) (w 0xb840c088e49193 0xacc15b88c891d3 0x18042488627033a 0x23f632e87949193)))))) (q (q (q (q (q (w 0x197e3c4865f0f29 0x11e401680a90029 0x129c256845708b6 0x199c1604789886e) (w 0x1dc438f88c491ff 0x1b4436a86810d06 0x231618484e3054e 0x11943b887630e35)) (q (w 0x23142e985d9111a 0xc3c193471b89c6 0x1bea480c17b118b 0x240e39886fb8ec6) (w 0x1b42482c5050736 0xa9c483c7710ec6 0x1d8433949098c8e 0x243600086b71217))) (q (q (w 0x1ab217bc2f70441 0xbac17b490f8ec6 0x4485870285ef 0x229414f490b876e) (w 0x24461378282914b 0x882232c4e308c9 0x9bc153491384ee 0xbb417d8220922b)) (q (w 0xbee0d3851a85db 0x141448bc8890c8d 0x19ea48cc30f09d6 0x9e4059467b8cfa) (w 0x14942e3820c8cfb 0x77a2e3c2b7036a 0x2476027891b833a 0x1b5448fc7350e3d)))) (q (q (q (w 0x22de06c88b69243 0x7ba491c84f002a 0xc2448a4925834e 0x12f40668448924f) (w 0x24a60d18286819b 0x24ae0d385550a35 0x1404496c8970645 0x1f841a287d8925f)) (q (w 0x24ce2cd85229263 0xa14442c8850645 0x24de4438500926b 0x7e612581f903bd) (w 0x11ac490c9210555 0x24e6271810704de 0x4060ba810110ad 0x49434bc6850d2d))) (q (q (w 0x24ee1a2844690af 0x19ce33a86730001 0x148a33ac6871155 0x15541cc48ab8bfe) (w 0x24fe2758500927b 0x23e24a0c05f0245 0x19449e4943887a 0x1ab642586ac927b)) (q (w 0x1b5a358c6850d61 0x9e400a46d78d0a 0x213e14e884f1097 0x22b24a2c1d90441) (w 0x1a1436548ad8192 0x1b2e38b88ad0d0b 0xd7a456c90d0429 0x1494294802507be))))) (q (q (q (q (w 0x171e30181b50b8e 0x1fa2486c9030a0d 0x1adc10a47e98cae 0x1c0e38183b68d6f) (w 0x8824a3c2f11245 0xba4110494985ce 0xadc42782e985ea 0xa740d9884a85eb)) (q (w 0xb4445242a38546 0x20c2168c5910be6 0x211a425c82f0ca2 0x1f3a427c6570cba) (w 0x32403287d5056e 0xa8a452c11f0246 0x12f446a494b856e 0x253e2cc8524929b))) (q (q (w 0x254636287690d1d 0x1b1438888dd050d 0x254e39d86aa8d8b 0xa72362c7690d89) (w 0x32414342338466 0x3fc18b886692ab 0x1bf63ae86fc92af 0x174c44649598d26)) (q (w 0x1b343b588f112b7 0x1cb44aec6870ed7 0x255a4afc1870a0a 0x20c0b1495782ea) (w 0x19fc388844c8107 0x1c4637283268cff 0x1dde03280610eed 0x4924b0c0ff0559)))) (q (q (q (w 0x258e064891510c6 0x25960c3817f0f35 0x242a4b3c5d30c8d 0x2e40638103096e) (w 0x1cb409281230a02 0x103c3b586870d1a 0x1dae0c3895f0826 0x1a3a4afc8630245)) (q (w 0x4942258969911e 0x111a4b5c0c700ba 0x1b344b0496d8976 0x24b7c309038a) (w 0x40c336c66f0cda 0xa7417288a50db2 0x1fdc3dd80b50186 0x9d4139826d05b2))) (q (q (w 0x19be13788b10faa 0xd143e785c7105d 0x19bc092844b00ca 0x110c2ec826f0faa) (w 0x1114283466f9006 0x1940f881250722 0x25543ea85c70f9e 0x20bc2ff85290346)) (q (w 0x200c2218341068a 0x194275876a8723 0x110c0e285c70f9e 0x1fdc3dd883d1006) (w 0x24f44a587ce8b8f 0xcec05a85c7105e 0x200c027819d06ca 0xadc49145c78c06))))))) (q (q (q (q (q (q (w 0x19425e87cf0f4a 0x180c2e38125089a 0x200c027819d0676 0x189443b45c7830e) (w 0x21443e784d9041a 0x19407a81a30852 0x219c4aa844b00a6 0x171c3ea80c912c6)) (q (w 0x1b4434087710722 0x13c0e2833b11e2 0xe4618481871006 0x1764337834712d5) (w 0x94c11282d90722 0x1c3c39683270646 0x1aa436186e10dee 0xcec4b786870d1a))) (q (q (w 0x200c1be853d0a76 0x213c184818706ee 0x171e33387e68723 0xc5c4b043918722) (w 0x23f432e83908cdf 0x251c12681de8723 0x5fc3f387a505e2 0x9360ce816b030e)) (q (w 0x1f9c340c309109d 0x30c14e87a505e2 0x936126811f016a 0x93415983070fcd) (w 0x1b5415682ab04da 0x1c7c34386830d1a 0xcec08384690e32 0x10ac02781c506ca)))) (q (q (q (w 0x9361c8881b11fa 0x11a2341c75d0d5d 0x10ac083852d10d6 0xd9442c46af830e) (w 0x32435785c68db3 0x23f41b2824d0faa 0x11a2126c3911036 0x5d429646af9242)) (q (w 0x32438c86870d1a 0x206c12688b10db2 0x77a126c39111fa 0x48a17ac19d05ea) (w 0x1d8c34843918206 0x932348c6e50d0f 0x6740fc424d8cba 0x1b66215846483f3))) (q (q (w 0x1dae0928951050d 0x232242cc05d0249 0x13c309833b06e6 0x189a43bc53d0a76) (w 0x9400a48a58922 0x8342fc827908be 0xa8c0d78231053e 0x10ec00a42319176)) (q (w 0x22ec14f85fb0366 0xbd426b82311226 0xe141dc83c10786 0x189c16884830922) (w 0x184c0ec82b70546 0x22ec301853d0a76 0x8c619d819d009e 0x18da151c72d0a01))))) (q (q (q (q (w 0xf0432e82d18cae 0xbd6027833b070a 0x23ac1e1c35d0a51 0x17ec21d88c9802a) (w 0x184c145829305ea 0x180c29e853f0a76 0x86c10b865d033a 0xe141fb83b90496)) (q (w 0x13c10e88770676 0xbd613c88c88517 0xfdc1dc88bb053e 0x2326301833b070a) (w 0x54475c1bb11d5 0xee42fd843b1227 0x180c19d838507ee 0x21dc14588c90522))) (q (q (w 0x197410b821d0496 0x13c29d853f0a7a 0x19741688613033a 0xcec1c283c10436) (w 0xa2e027821d10ee 0x21d431382b305f9 0xa2c1be8483086e 0x13c0ce86130676)) (q (w 0x85c301865d0a76 0x44a145c21d0436 0xf2425385fb04f2 0x116c22e847907ba) (w 0xdf4241843711be 0x22ec301853d0c26 0x87419d819d009e 0xa6413c891285a3)))) (q (q (q (w 0xbd2464c603053a 0x14842e642f5851a 0x540df843b08ba 0x189417a82a111d6) (w 0x14f429f853b1192 0x8c40ce88bb0c06 0x92c10b84f90cba 0xe141fb83b90516)) (q (w 0x87443b833b05a2 0x194091421d809e 0x8c410e81de8517 0x1974027819d09f2) (w 0x87632e824d101e 0x492118c0ff0245 0x15540f842d1818a 0x197440742f5834e))) (q (q (w 0x1e92126c24d0a7b 0x239441f82e110ea 0xcec2e3818704de 0x180402781c5033a) (w 0x23f41be84370906 0x206a126c24d0cba 0x23f432e824d1272 0x9364278365038a)) (q (w 0x21d623588870a09 0x1cda43bc35d08b1 0x215e28080b510ae 0x87432e824d0fa9) (w 0x93644b8506843b 0xae444bc65d0fa9 0x1f9a464c21d1177 0x71442786670e36)))))) (q (q (q (q (q (w 0x123432e881b06ca 0x14ec30988c90c4e 0x1e92464c8b1043a 0x180431348df897a) (w 0x1db435448eb892a 0x2486269845a9227 0x16b243dc31710f5 0x13ac325850507d6)) (q (w 0x85435a87670eaa 0xc9c472825905b6 0x9bc41e87bb02f6 0x1db439686e10612) (w 0x1b443b187710d9a 0x23a2368c1c5124e 0x8f4368475584de 0xafc0ef87cf0da3))) (q (q (w 0x1c6c40d848d0c4e 0x6740e286670fce 0x14bc427804f06ca 0x232410e853b0c26) (w 0x6343f3471b8cba 0x1b5406689270f4a 0x1c7c3b687350e1e 0x23a621586d90e32)) (q (w 0x13c0ce86d103bd 0x17f40f285c70f9e 0x1e940c580a083bf 0x1d5411b81c3004e) (w 0x173403c87e7041a 0x105c3c1866704d6 0x9fc0ce81c5081a 0xe5c4778504804f)))) (q (q (q (w 0x1db419786f70e5a 0x249c3aa86cd0f4a 0xcec1b2819d038a 0x1f3c01385c7009e) (w 0xd1430e861f03be 0x20bc300880f1006 0x213c27585fd0bfe 0x14fc29d852f06ee)) (q (w 0x9e38d88c9043a 0xcbc09d80f50555 0x1c3c36a80cd0f4a 0x1c6438f876d0e6a) (w 0x195c42386d911d2 0x1874013881b0856 0x1804407826f0c3e 0x714464871b0bfa))) (q (q (w 0x13c19d8365033a 0x22141414027843a 0x77e15f88ea819b 0x87616a82d30bf5) (w 0x125c15f807d0281 0xb5612d832885a7 0xcbe15c86030c4d 0xab21cbc2ef1291)) (q (w 0x1492215c3271146 0x20a229dc52907be 0x117230ec0270cca 0x1db439c461f886e) (w 0x195c30e46cd8d9a 0x1b4630088a48c3b 0x1b6630084830c4d 0x3fc38cc95f12c1))))) (q (q (q (q (w 0x24a38fc3090e37 0x15ec3134093849e 0x121c21283a8849f 0x157428885468eab) (w 0x13c423a48298c26 0x19402f877a910b 0x169c2d488b48ef7 0x22962b486269147)) (q (w 0x3940a08023053d 0x1d163ae87449193 0x23ca3a0c9130e81 0x1d7439e48e980ea) (w 0x1d762ff86268e7b 0xa62477c6130aba 0x8c14c48f381c2 0x10c2a349138042))) (q (q (w 0x24e6074845c9247 0x251e2f085f70535 0x25262f085f7053d 0x252e30784371271) (w 0x20ca33dc67b0001 0x185c2a1495f839a 0x258e27784768c2f 0x14442ad861b0a8d)) (q (w 0x25be031839c92d7 0xa7a4b8c21b05f9 0x14d24b9c60d0376 0xdec1d749758a1e) (w 0x8ce119829e92ef 0x25e600280030231 0x6fa374c6eb0dd1 0x25ee14f845d06a6)))) (q (q (q (w 0x45608b800b0229 0x150208bc7630e85 0x9422e47438a22 0x1a8637586a08ec7) (w 0x1bae4018345105d 0x24a08cc2790231 0x6740f04093808e 0x9f60cf827c83c3)) (q (w 0x16e22c8c5910c6d 0xcec1c445b98b1e 0xe1e19d83868713 0xe12289c33f0a25) (w 0xce41b143858676 0xd7e19c835e86c7 0x11f21b0c33906c1 0x6740f1447d890e))) (q (q (w 0x16362c685a283c7 0x6f20dfc19b037d 0x66c0e041bd8336 0x70e0cd81c28383) (w 0x252a2d1c6150db1 0x16142cb4637890a 0x16562c285948b2f 0xdba0eac19703a9)) (q (w 0xcc41a6436f8666 0x16b62c385ac869b 0x23da0d6c1950359 0x182c1e146d98c16) (w 0x23de30789388787 0x1c7a460c4891181 0x181c424471f82e6 0x1e261e287889093)))))))) (q (q (q (q (q (q (q (w 0x21a2451c5871145 0x19e40004869801e 0x19c633880008cf3 0x852000c6770001) (w 0x1ad410a46778d66 0x85635c82148d67 0xeda35ac701076d 0x1c1c1db46b98e0a)) (q (w 0xede38483b68e03 0x176a1eac70b07a9 0x1db434e45db8ebe 0xf563b483d48d3b) (w 0x1a7a34ac7350d29 0x1d9433b469f8e6a 0x1ad63b286b48cef 0x1aca338c7670ce1))) (q (q (w 0x1d8435246b38ece 0x1bc63b086f08d4b 0x852000c7570001 0x1d5c35c42158eae) (w 0x1a2639586888d73 0x1c9a379c72b0de5 0x1cac33c47058e56 0x1c0639587008cf3)) (q (w 0x5234dc6df0d35 0xcf400a43bf877e 0xce619c8014867b 0x5219dc33b0029) (w 0xeec00a433f867e 0xf161e280148777 0x5236fc7c50029 0x1f5c00a47078fd6)))) (q (q (q (w 0x1c2e3fc80148e13 0x52393c7ed0029 0x1fbc00a472b8f16 0x563ce80148e6b) (w 0xf22009c0130791 0x241e447578f56 0x3e00783c88013 0x144a1e4c7b50ead)) (q (w 0x68419f45138342 0x1b7e3d386de867f 0x1c22383c7ad0e0d 0x1ef438547098f52) (w 0x1c9e3d787268e17 0x1cd2395c7870e55 0x1e5c00a47358f62 0x1d5e2f38788802b))) (q (q (w 0x21a23afc17b1231 0x69c28e47618006 0x69c46382828ecb 0x1da617087a48ecf) (w 0x1db62b883530761 0x8c0df4787884a 0x1d9a3c4c29f0466 0x1fd23b3c8cd0e76)) (q (w 0x20ec004800f0026 0xc1c08682a88f17 0x1dd436b82a88f2f 0x9dc2ce82fc8f3b) (w 0x252414c829f0a4a 0xbf62b981b50c1a 0x1e9e0da8279053d 0x1eae212857f075d))))) (q (q (q (q (w 0xce23d6c1b3053d 0x1ed622c88830876 0x7ba3e2c0ff0551 0x9b415447d791ea) (w 0x1fb616c83288fd7 0x242a1a6c6ed0699 0x1132217c42f085a 0x1fbe09286ed92d2)) (q (w 0xe723fcc4bd0186 0x68c28d4869921a 0x111c05a85d50532 0x231e447873b089a) (w 0x233444788dd0509 0x7240e788ac850b 0x73e07f87ea8393 0x236a3f5c0f90ce5))) (q (q (w 0x7a415648db89ba 0x242e05f812491bb 0x1402486c1cd12e9 0x40c33d44df89be) (w 0x49409180c70172 0x3e405c811e9233 0x16c02a867a9273 0x246649c89191297)) (q (w 0x137446d88890a01 0x3e41544889896e 0x71c35e867b04e6 0x7cc0d481a50396) (w 0x9d4154496983ea 0x252c4b4497d81f2 0x12dc223494b92fa 0x25fe26e850092d3)))) (q (q (q (w 0x12dc26f4981896e 0x260e07b811e89bf 0x223c43c88510891 0x2616280872f0e5a) (w 0x85617282150db5 0x25fa000c0010d15 0xf84044468b8972 0x143c0e685368db7)) (q (w 0xc5c275864a92ff 0x26264a583b6930f 0x252e36b86b11295 0x11ec26c80f510dd) (w 0x3bc22d498b88ea 0x13d24c6c60909a6 0x133c44f44f586e2 0x263e078845a913f))) (q (q (w 0x1c224c8c0b70cf1 0x264e004800f0026 0x22d24cac5d3054d 0xd141ce49978976) (w 0xc4c323499980ca 0x266e02a83908627 0x48a3f5c1030fd5 0x1a840b248dd91ba)) (q (w 0x21e4437499d8eea 0x267e39b872d0dae 0x21fa4d0c48108b5 0x914322487f8c1e) (w 0xcc422349a38482 0x91432549a5866a 0x2d409249a78482 0x26ae16182989353)))))) (q (q (q (q (q (w 0x26b635a874d0b2d 0x26be2c28227079e 0x268a4d6c5851359 0x2656120823f132a) (w 0x97e12f86770d7d 0x106620c86b50e19 0x1c3630d837708e9 0x24f24d1c2270b2d)) (q (w 0x1462199c3330662 0x94417b49b18b12 0xa9a2c7c19d0b1e 0x6540f849b38482) (w 0x406849b5832e 0x3460d189aa8003 0x25d24d5c03b0a6d 0x4924bac245047e))) (q (q (w 0x10ba4dbc05b018e 0x2694224844d0692 0xfbc1f98532934b 0xe601c89aa87e7) (w 0x145a1e7c3cf1345 0x50c0b349ab8a1e 0x26ee20787029373 0x1c9405c80b70981)) (q (w 0x26f638186b90ce6 0x191a4d0c4371341 0x203a4dfc3030c5a 0xddc2a049c18c1e) (w 0x271621b845e9387 0xc0419182c902cd 0xc064cd86730d6e 0x139c28283eb0c85)))) (q (q (q (w 0x26c62c289b08c87 0xce24e3c3ed0a09 0x19409249c9805e 0x26e612189b89397) (w 0x226a00ec01d03e1 0xc9a4e6c4370902 0x18244e0430b8616 0x273e078870a9383)) (q (w 0x3424e8c5cf0c85 0x34609281f5016a 0x3424e4c19b1391 0x79408d86970d62) (w 0x1f8e3f1899281a3 0x16262c285890a2d 0x135a4c9c62d0c89 0xcea4e9c45d07ba))) (q (q (w 0x1d6c2d649d58026 0x275e399893e8eb7 0x276612a82590d75 0x4c004800f0e4d) (w 0x240c1ce4817902e 0x21e432349038a0a 0x23d40f949db8dc2 0x1a1c11848f5864e)) (q (w 0x25ea118c3230dca 0x183c13c80dd0466 0x1ba4191497b90fe 0x1ba43f680d093bb) (w 0x1fb64ed832281a3 0xc0c31684c105ba 0x276e35a88b50e46 0xd0434b89a91389))))) (q (q (q (q (w 0x26a628289030e6e 0x111a4dfc9bf1169 0x194c42149c5885a 0x1a1c372832293bf) (w 0x26a41a2880c93c3 0x1a5c48c49a99206 0x26fc1db89db0eea 0x73a4edc25904aa)) (q (w 0x1e8c3ba88d70dae 0x12dc25c88db101a 0x1fcc41c87b713b6 0x277c42283091086) (w 0x21844878988839f 0x1b8437288db11af 0x73c06883270eea 0x12d44d483cd081e))) (q (q (w 0x22043f988390f6e 0xc24032882d0aaa 0x277c42284eb0fca 0x26260f2811b0586) (w 0x8544ec80bf0cf1 0x95412c888d0c5a 0xc8c4be899b024a 0x1b5c34b80d110f2)) (q (w 0x140439b872d0dd2 0x211418484eb1312 0x20042aa806513be 0x1fcc41c87b704fe) (w 0x3463f28819105a 0x19224c4c6910249 0xc8c1fa82150c5a 0x1ba418789390602)))) (q (q (q (w 0x21e439b86a10d2e 0x9fc12c82550e5a 0xfd63f988390f6e 0x192a324c8790c95) (w 0x1e2a4d4c3271142 0x26da4f1c4d50992 0xfd639b83f50d2e 0x1a844db89390601)) (q (w 0x192c3ba86e90d2e 0x14141f583ed061e 0x1edc12a825907ea 0x18fa180c7f31072) (w 0xc3c4d443f58c66 0x5940a883228c67 0x1a34343869d0dca 0x116c05a80ff023e))) (q (q (w 0x27962408437096a 0x174c30d895f11e1 0x1b5c43c888d1316 0x279428087370e5a) (w 0x26343fa87a306f2 0x10dc240897b10fe 0x257e18487b903ca 0x12f425d8301039d)) (q (w 0x210c440895f101a 0x14141f583b6839f 0x1b9c34387331232 0x73c19389a90dca) (w 0x1fcc41c87b70976 0x22044af880d1112 0x8520e7c3091086 0x223412a82590c5a))))))) (q (q (q (q (q (q (w 0x1ba443c83270646 0x261439b872d0186 0x257c40681cf0a02 0x34418482c309d6) (w 0x210c41c87b704fe 0x20644ef88451102 0x3463f2811b03ca 0x218443c895b0551)) (q (w 0xc063a081f2839f 0x193434487590b59 0x7340e385d30116 0x5a433782a9006e) (w 0x1a3434e886110f2 0xde18b80ff0246 0x210a045c417081e 0x346068864d8cc6))) (q (q (w 0x154448683f10a6d 0x1c32344c1cd0a1e 0x19ba386c481086e 0x1d0607f812310c6) (w 0xddc1d7495b839a 0x108c3c5495f8aca 0x5d4068498b8836 0x11741ee836081a3)) (q (w 0x1406e898d88b6 0x11d4026811313cb 0x180c21b848308f2 0x7a433749e78c2a) (w 0x7a637486d7064e 0x1402337c65d1005 0x218c4be43e987d2 0x1c0c1db86731232)))) (q (q (q (w 0x344032866e9233 0x27ae275884693d3 0x20ba4f6c5b30a91 0x262419349ef8cba) (w 0x24e44db867293e3 0x12d442b49399336 0xd8242bc45708ba 0x116c22e83dd0012)) (q (w 0x26de08d89e69337 0x195c40884eb10dd 0x48c346886110f2 0x1d1a437c30701fe) (w 0x137438049f38dae 0x218c15649f589ce 0x139c26e870293ef 0x21e44c989d893f3))) (q (q (w 0x24f437f86f71296 0x1d6437885ad06de 0x15544fa89f9076e 0x1bde26e84e70612) (w 0x21be06889b710dd 0x46c43789e70fb5 0x2422437c9e901a2 0x5a24a5c62d04e6)) (q (w 0x1a1c34e8731138e 0x26de07f81230d1a 0x271e25e80c31309 0xdc343825b0e21) (w 0xde07f89b70246 0x2014388c30909d6 0x10b44b448058cae 0xc2432b884092d3))))) (q (q (q (q (w 0x19d633a86a893cf 0x146a38dc3070e35 0x6540cc89b512a6 0x27640d281f4832b) (w 0xdbc37786f30d66 0x1bf44cc8399081e 0xa9409186930d06 0x15541a2819505fe)) (q (w 0x6660e581c7039a 0x1bdc481840f13b5 0x15541a281950976 0x104c0638918834b) (w 0x222443487ef081e 0x1b9420788d6854b 0x1bdc19389030dc2 0x222415284bb034a))) (q (q (w 0x213c2aa8345032a 0x6640e581c7039a 0x79c28d41958e36 0x1be4374873b064e) (w 0x65419b83330dfe 0x15541a2871b0332 0x21e43228840832b 0x16244f387390cae)) (q (w 0xd140ca858b0b0e 0x1cb20cac8050aaa 0x27bc06841998c92 0x1f9a0cac0d1032a) (w 0x21bc0ca81a58cba 0x215a0cac9e901a2 0x116a152c4370906 0x192a199c4370906)))) (q (q (q (w 0x169432543378eea 0x136401b884e8d27 0x240a377c0d1060e 0xa941a0808b8116) (w 0x1f643f0855509b2 0x1bbc3f486030fb6 0xa960ca89e901a2 0xb2425e89b10429)) (q (w 0x140412c81eb03ce 0x1cc40b283270646 0x1a1c39d869d0dca 0x3fc091868f0d1a) (w 0x1c6c0cb81c7060e 0x265a0cbc4d904fe 0x140426f82590592 0x1cc40b283270646))) (q (q (w 0x1a1c0e3869d0dca 0x26dc09187190d1a 0x1ecc3f8830701fe 0x65e26c81971056) (w 0x15543f484d90115 0x65c3f087d91262 0x27a40688195054a 0x73418085368117)) (q (w 0x14020cac5510a1e 0x10542834197896a 0x66c14d41eb8976 0x199c04542a5833e) (w 0x2134282408b81a2 0x17d42a342c9824a 0x3c400a430188fe 0x5d4045401581de)))))) (q (q (q (q (q (w 0xdc41bc89d48117 0x1bce42780d08ddf 0x20d41b2855112fd 0x7a44af83af0e8e) (w 0x13ac3f3803700a6 0x109c3c14037862e 0x197437989ef006e 0x34404586230912)) (q (w 0x4c0078338806f 0x1174199834f098e 0x1ef43d2883f01de 0x10dc244887f0c06) (w 0x1bce06e833a83d3 0xeba37bc43710fd 0xd8c1d646ff80d2 0x37400a47319196))) (q (q (w 0x73e18481ce802b 0x151c2a082511235 0x3d44cf850484a3 0x1a421383ae8f67) (w 0x1f86448844c8fb3 0xebc251841b09ed 0xdc40f447e988ea 0x5403f83330fd2)) (q (w 0x180c0f284f90236 0x1bdc21b80950c2a 0x3bc3d240158912 0x11ec01f87e90666) (w 0x180c27c801506f2 0x5621b84890c2a 0x1d5c0f4c5130bf5 0x1fa426b8377078e)))) (q (q (q (w 0x37422e8333069e 0x1fc385801104f2 0x10dc30a860309f2 0x144e0a684890dee) (w 0xa3c1e384ad03d1 0x16fc19984f70a92 0x12c1d787e90836 0xde423a847b007e)) (q (w 0x46c32e80150a26 0x185430181e509f2 0x195c21b80950912 0x1fc39840158c46) (w 0xebc01283a683d3 0x10f427b841b0a27 0x14089847b08ee 0x1c4441b41e983d2))) (q (q (w 0x1f9c02f825b032a 0xe9a0cac36506ee 0xee420d871186c6 0x11ec23b843d09ee) (w 0x7a40018731007e 0x197432b89ef032a 0x18540f284f90236 0x22c00a80950912)) (q (w 0x5601b80d10c46 0x10aa01bc6ad03e5 0x37422e4095839a 0x180c00a824e832b) (w 0x34404584890c2a 0x22e2538590802b 0x520f4c43f0679 0x560ba80d10cce))))) (q (q (q (q (w 0xa72043c08702c5 0x206a127c0ef05d2 0x13ac31945918cba 0x197400a881a8c47) (w 0xfbc282401581a2 0xc2a068c40f072a 0xc1c154425784ae 0x13a4282430b81fe)) (q (w 0xfcc28243ef881e 0xfa61f4850687e7 0x18ce07f830702d1 0x1ab618281d3054d) (w 0xfcc1f583e70a65 0x13ce279847487e7 0x14ce1a580c70899 0x150430ec61d0a85))) (q (q (w 0x6fa3abc6110c82 0x105428147e986a6 0xc6c10d831c8fe3 0xc76300845c8637) (w 0x201603a80e50281 0x248a415c043070d 0x174423348418082 0x1404443846690af)) (q (w 0x164e2c9851690d3 0x189a437c0710281 0x1b419e48878ac6 0x235e2ba875c9123) (w 0xe1a48cc36b10e9 0x11ec491c47907fe 0x502498c615087e 0xa624a9c13b007e)))) (q (q (q (w 0xbc0a0897f865a 0xd543f44997804a 0x266611981be8fd3 0x167c31f49b1853e) (w 0x16740dc8524936b 0x15040138542936f 0x276e288852493ab 0x279e2ae85111155)) (q (w 0x11624f4c43708f5 0x14024fdc4910fd2 0x14444ea4917922e 0x14da4fec6130aba) (w 0x122431346598cb2 0x122445249ff8aea 0x123c1a98456914b 0x5460a881649403))) (q (q (w 0x11324b9c0eb12e5 0x10c44344a03868a 0x11a608384688863 0x17fc502c5110bf5) (w 0x115c016845a940f 0x1fe2505c6011413 0x1bb408f47f982fe 0x30c0bf84bd0ddb)) (q (w 0x283e32e87f6941b 0xa6414e82791391 0x284e0c3811e9423 0x113250aca1108bd) (w 0x21c250bc0c3097a 0x116250cc4e30612 0x150250dc0ed06aa 0x186c4e14a1d86e6))))))))) (q (q (q (q (q (q (q (q (w 0x1e9e30687a6943f 0x6f2510c61b08f5 0x1f409e4a23846e 0x226e30d889a944b) (w 0xeb2513c35308b9 0x134c31f4a2986ee 0x144c3884a2b8c0e 0x22f615f88bc8e23)) (q (w 0x11ea516c6850e7d 0x11e2517c47907fe 0x1402518c6150906 0xc1c07f8a33933e) (w 0x9bc3e24a35830e 0x1b8c4478a168f8b 0x116c1ee845c942f 0x274e4e9845a946f))) (q (q (w 0x232a51cc25b064d 0xe6251dc3770ad2 0xc5c3e24a3d8dfa 0x48a51fc6d70f8b) (w 0x13423c4a4182e6 0xdfc23b404d88ea 0xc1c0bd832686ff 0x10dc241804c9487)) (q (w 0x1a7c36a4a458c2a 0x3fc185830702ca 0xfe421e800e8617 0xebc465847b08ee) (w 0x10402586150912 0x291e025847a8d3f 0x1d5a2d0c5a10379 0x1b5c47847578b5e)))) (q (q (q (w 0x22f624b88bc9493 0xaee03582bb0415 0x972513c60b144d 0x181c44f4a4b8d7e) (w 0x248244fc4370902 0x1214490c60701c6 0x106c1d84a4d886e 0x12c4254845a949f)) (q (w 0x179c2f8804c8963 0xe0c0ed896a94a3 0xc1c0b9832294a7 0x3a41a9845894ab) (w 0x9e421f80b294af 0x116a52cc10f01aa 0x4441bf4a5b8876 0x297621d8a2686ff))) (q (q (w 0xaa252fc5110a51 0x15ac3134a618612 0xcde36b833694c7 0x151a532c43f1135) (w 0xddc30a82510d3e 0x222c325469f8ad2 0x299e288869e9117 0x29a630080e30665)) (q (w 0x1fca535c453053d 0xd4c1d34a0f941e 0xdc420d857114db 0x160e0f2858294df) (w 0xea2538c1810645 0x44423b806d07f2 0xe1e1c3847494e7 0x28dc26b83c10946))))) (q (q (q (q (w 0x295e2498a5694eb 0x230e07484851185 0x148a53bc43d08f1 0x288c2914a798bea) (w 0x29ee2f185f50a52 0x4fa52ec0d714b9 0x16742934a7d80da 0x3a4307829e94ff)) (q (w 0x2a0e1de84f69503 0x2ca542c5bb0a49 0x16742924147828e 0x114e22985288b3b) (w 0x1c1a543c8730555 0x202c00780090026 0x11e41c181e88e0f 0x99a0f4c61b08ee))) (q (q (w 0x98c105426184c2 0x10c1c4426783b2 0x202e1d383b10802 0xfd24e6c61b1399) (w 0x19ea544c22105da 0x19f2545c0bd019e 0x9f2546c43b01ba 0x13ca13ec0ad051e)) (q (w 0x502147c619087a 0x2382279c07d0926 0x1eea30cc30909c6 0x278408f47bb8cba) (w 0x1941b5810093c3 0x17c12d89f0951f 0x27c0ae809c93e3 0x2a4624a88f682bb)))) (q (q (q (w 0x1eb630780f10f59 0x146a37bc4810ded 0x124c43f4a93868a 0x25ae1bb896a952b) (w 0x230a44ec89d08cd 0xa7a54bc609099a 0x12045134a998bf2 0x17d436c4a9b886e)) (q (w 0x270e28889c2953b 0xd7a54fc9070c89 0x17b45404aa187be 0x105c2834aa391d6) (w 0x27b60ec89ec954b 0xe124bdc43b12f5 0x2aa62a18aa78802 0x2aae305835308bd))) (q (q (w 0x2ab6309856311d5 0x1412557c3cd0981 0x17442324ab182ea 0x1412232c64307ce) (w 0x158c3ab4ab3881a 0x29960878a648eaf 0x226a55ac02f06bd 0x1eec3db4ab78916)) (q (w 0xcce30083328f6f 0x29723ddc4371461 0x183c4614a318926 0x29762458a649187) (w 0x27523c3c48f0f0d 0x184c45249d58c26 0x28063058a00914b 0x281a51dc4891475)))))) (q (q (q (q (q (w 0x183c4c74a078c26 0x99e2b38266931f 0x2a8a532c48114dd 0x159c4f64a6f8572) (w 0x279630789e493db 0x18ca4bdc01112f5 0x2c498463382e6 0x95e0bb82569263)) (q (w 0x93a3dac0e90f69 0x5ec311424f8c1e 0x265e01689968c47 0xc2a50ac60f1429) (w 0x60c4f8430b82e6 0x271e0bf89c693e3 0x15162a285e90a91 0x27922a4c5511219))) (q (q (w 0xac44cb490d8876 0xeb40168730932f 0x1f3403787f493cb 0x12dc25d83b69547) (w 0xbee28782fa9573 0x26463db80bf1321 0xb1405180391159 0x7bc14382830482)) (q (w 0x1ac434289150556 0x1edc0e6826f0dae 0x7bc11282828483 0x9bc35886850482) (w 0x19d40f74241839a 0x7342a889750492 0x28c33c42498a92 0x146c155801f0072)))) (q (q (q (w 0x233439d8861050e 0x283c13786ab0d52 0x7342a881a70a1e 0x6414340398f6e) (w 0x283c13786850482 0x14641e989a28147 0x7bc051873f0a36 0x19dc3a6803903e2)) (q (w 0x143c0e685510d76 0x161c0d3826f0492 0x176a01cc7b70a92 0x26b2120c62f086a) (w 0x10b41a6424987a6 0x18bc12085db0cda 0xf4c11380390492 0x1cfc28d8519071a))) (q (q (w 0x161c3448a0f0146 0x7c401981ef0a92 0x143c0e685510a6e 0x6ac14340a38f6e) (w 0x218442d8a868483 0xd3643584688493 0x146a1c6c3dd1569 0xa9a1e9c287145a)) (q (w 0xd821eec2c5058e 0x28dc216c02f0a3e 0x1e24035833c886b 0x176e0cd85f90046) (w 0x119a317c1070241 0x15941d6446781f6 0x1a2642e84688ceb 0x6b2379c0f10de5))))) (q (q (q (q (w 0x39443741ad8446 0x43c06a813a8447 0x183c4cc8a808f13 0x76453a485d81d2) (w 0xf1c4bc8203072e 0x282409e89d30656 0xc003860f0282 0xbc417985ed00e6)) (q (w 0x2a5407481b30532 0xe5e15887ad0bf2 0xac407481b312fd 0x1eb44bc81368f5b) (w 0x3a40398397090a 0x135c22f43978562 0x1eb61dd83c50672 0x66c074860f0bb6))) (q (q (w 0x21ae24a88428bb7 0x75c101486f8cc6 0x82c15d85da915b 0xbc417983970562) (w 0x7f40a042bb836a 0x1f448641fd8656 0x7f40da820b0576 0x7f607482b110de)) (q (w 0x1ac13088ad0441 0x9e44e987ad078e 0xb9c178819f0bf2 0xa6414f82ef05e6) (w 0xe5c15880e90c1e 0xcb40a0426190de 0x3a413081f70577 0x462173c86f0562)))) (q (q (q (w 0xb9c14e8a110c6e 0x183c0fb813d0096 0x98443782b101d2 0xd8403588e28233) (w 0x9e451b845d0672 0x3a4307829d0bf2 0x66c43783970562 0x7de08c8261036a)) (q (w 0x7dc0fe82010575 0xac407482610232 0x8ac2cb411990de 0x7de2ea851b0a2e) (w 0x7f606e87a71219 0x80601f804308ed 0x8ae28283cd0a01 0x722130c7b71145))) (q (q (w 0x1edc33641c98f6e 0xaee3db86708563 0x19ea173c7b7085d 0x1edc33942ef8f6e) (w 0xcae3db867885e7 0x1af2196c7b70d75 0x1edc35b43978f6e 0x10be3db8676878f)) (q (w 0x26922edc7b70d65 0x1edc4df466d8f6e 0x19ce3db88b48ce3 0x97a33bc7b713b1) (w 0x1edc10a425f8f6e 0x19e63db8938842b 0x233dc7b71379 0x1edc3f540018f6e))))))) (q (q (q (q (q (q (w 0x1ade3db8a8a8d67 0x1aee3c984851031 0x1aec24184950f21 0x1af61aa83ac8d77) (w 0x13ac4b3817b1269 0x1ae439247a7861e 0xbba392caaf0d73 0x2ec0b28167006a)) (q (w 0x59a05dc0cb029e 0x1adc0a18165006a 0x1c8c05d8aaf017a 0xfac1db86b50d36) (w 0x161c28085050456 0x1b9c39986e10d3a 0x2ee2af89c2806b 0xd2065c5710db1))) (q (q (w 0x18b43d38323141e 0x192c0bd88db0c8e 0x1e0a01ac4eb061e 0x1dd20a7c803082e) (w 0x5ec187803513ba 0x8dc11785cc806b 0xcb434c89b882cb 0x20da34cc32b05e6)) (q (w 0x1cd2308c6110c26 0x208c0098009001e 0x1ad617783b68d3b 0xc8c19482ff0ced) (w 0xc5454f89148e47 0xa1a3d3c1d30b52 0x8c10247ad834e 0x6744a247b78416)))) (q (q (q (w 0x151a411c5450fd7 0x20de30d81db0706 0x16b2437c48b11d9 0xd0c35a48a3848a) (w 0x39c24984588d6b 0x17dc16b48ad86aa 0x158c4ea48b58bde 0x23b62eb892a91c7)) (q (w 0x7d249cc0430709 0x13c2a041f5834e 0x2a40a049458a86 0x73448a4975827e) (w 0x25824ccc6d712ff 0x7340f94961839a 0x18542ff89fe934b 0x291421b83869373))) (q (q (w 0x8b401c43878c2a 0x9bc4bf82830622 0x1aa446c8861119a 0x69c355873b0a32) (w 0x7bc01cc5510a1e 0x11aa354c1a7039a 0xe5c3ad49bd820e 0x26fe4ea869c8eb7)) (q (w 0x2ae01680ab0675 0x270e2718a1908d5 0x4e406f80d30675 0xc1433949d98316) (w 0x8a4116851893bb 0xb6c16f83968453 0x1aa62a886a8845b 0x23d24ffc07b075d))))) (q (q (q (q (w 0x149253ac18700ca 0x122c4ff4a818c16 0x2a1e1a282fa93ff 0x4e2545c187064d) (w 0x291a415c47b1056 0x1e743254a47809e 0x41c1848a1910e6 0x197441f4a9589c6)) (q (w 0x21cc2988908907f 0x2a542718a191386 0x135a298c1070612 0x242622b831d01c6) (w 0xa0a3cec8730f39 0xd142254a9f834e 0x26f627189bc955f 0xa12153c273054d))) (q (q (w 0x19da55ac0c9068a 0xd2c28d4abb8656 0x181c4d041a98352 0x15c15d86c08a37) (w 0xbca15dc25d00ba 0x141a4d0c3c70396 0x176c3534abd8976 0xc0c19641d583aa)) (q (w 0x3b443b46a7861a 0x21de0e282ac81db 0x1e5a29ac5cf0a69 0x216c272810d10e6) (w 0x95c20886728f2f 0x21ce2b981c284af 0x28e238ec3450e39 0x18142924abf8312)))) (q (q (q (w 0x2b0e06782f29583 0x2ca41dc83f1075 0xc2432240b381b2 0x26940d681f0907f) (w 0x6b40f949a5839a 0x1b438541ad83e2 0x1a4e349854483e7 0xc4a00ec0190039)) (q (w 0xb1432343138c5a 0x15c42934ac58c5a 0xb7c1904ac78b32 0x2b262ad85228643) (w 0x2b22565c59f0379 0x20ec1104ac98a22 0x1d8641d87608443 0xba2176c83b05d9))) (q (q (w 0x20ec17b42e99076 0x2641d800885ef 0x4a007c83b001d 0x20ec4cd40139076) (w 0x93e41d824e9337 0x1a7a377c83b0ddd 0x20ec533469f9076 0x2a2641d8a8894cf)) (q (w 0x1faa411c83b1045 0xc1419647eb9076 0x2b36009870a9077 0x24ea567c56d074d) (w 0x6c42ce4ad1911e 0x6c453f459d8ae6 0x143c28c4a7f8ae6 0x229e2ee88a695a7)))))) (q (q (q (q (q (w 0x2b3252fc56114bd 0xcb2566c009001e 0x149a56ac2db05be 0x66c14f4ad78b32) (w 0x6d452f419f833e 0x3ac3954ad98c1a 0x82a395c78501b2 0x1ad2101c20310e6)) (q (w 0x31c17746b5868e 0x2aa42a340b98172 0x1e8c06187928f0b 0x2aa62e5820a90e7) (w 0x2b6e2be82630f6d 0x2a9256ec5b30a85 0x19642344aa58312 0x98c0eb820a8cb3))) (q (q (w 0x2b8633187e495bf 0x19844214ae39086 0x23ce17c88f295cb 0x1c2a573c6531089) (w 0x211a035c07300d6 0x184c5314ae98cae 0x14940168aa094c7 0x6bc1104aa18a52)) (q (w 0xba414e829904ee 0x2bb62a2883295d7 0x2112577c6611049 0x1c5449d4af193be) (w 0x166c1a885268e2b 0x2bd6288875695e7 0x1fae11087eb15b9 0xeb41d883f70711)))) (q (q (q (w 0x2be62d2854495ef 0x2bee2ee85e90a51 0x1d720f1c24b03c5 0x262419145778aee) (w 0x5cc18388668ebb 0x2be61b28af89313 0x20ea530c26f14c1 0xb640b142ff85fe)) (q (w 0x5460a981509077 0x25ba0a9c8d90145 0x1ac40a94afd882e 0x69c28c873f0e72) (w 0x9420a9c26f0a1e 0x6144a04519954e 0x25062eb88d28e73 0x1512198c3310d69))) (q (q (w 0x12f43d146b58b62 0x148c5658528954f 0x1b43fa4acb8c0a 0xd5c0dd852895ff) (w 0x12e02585469603 0x297a4a7c605129d 0x70252fc357036e 0x18144164b038056)) (q (w 0x2c1e4a88288960b 0x200235ac3730d69 0x2bfa584c5630aca 0x16c450e4aff80ea) (w 0x54e2a88152943b 0x259a569c55115a5 0xc2447283231142 0x18c4264863e9143))))) (q (q (q (q (w 0x2be60e28af88993 0x2b524edc55b13b5 0x1540914b0b8656 0x2c3e1af8aca961b) (w 0x1b6a041c0df0105 0x186c05d46db8052 0x2bce2b88af28177 0xbea35ac5650d69)) (q (w 0x183458042fb8aa2 0x28762b28a1c9603 0xe1a173c33505cd 0x155454343358906) (w 0xc0630d8300870f 0x26220cfc19f15d5 0x69c051498981fe 0x182417c88b68147))) (q (q (w 0xe941d18ade950f 0x88422d83df06c2 0x8dc0df82a504ee 0x117c2908a150006) (w 0xa742f9863f0bf2 0x3bc14c860909a6 0x19431742a585f2 0x236434180a28747)) (q (w 0xf7e2f7863e874b 0xeba22fc5711125 0x21ec422452180da 0x27cc29b462f8cba) (w 0x18be329862e8a6f 0x1aba449c17d023d 0x175e08386590bae 0xeaa32ccac50429)))) (q (q (q (w 0x1c409c48d980a6 0x16a419b86ac942b 0xc2432543378612 0xe7c1eb835e95d7) (w 0x2c2e0678b0a9623 0x6843df85af0c2d 0x24e44114617833a 0x1efe10d85b304ce)) (q (w 0x3c0098009067d 0x24e617080349047 0x1daa3dcc65d0f71 0x2c4e032876b834e) (w 0x10cc07d886d023d 0x214e429811e81f7 0x8dc31d802b13f5 0xd4c36c88ab1596))) (q (q (w 0x27ee12a867290db 0x1162565c34f0fc5 0xd741e18b158056 0x14442af86d8962f) (w 0x14440db83c28abf 0xb74171832c836f 0x92457c889c9633 0x41c42d8879137a)) (q (w 0x15a4368424989c6 0x3c0098338913b 0xd661ae83590792 0xdb602b836d10a9) (w 0xdb242ac1051619 0x41c30c4105820a 0x247c3ba8aef06db 0x1f9453086d50dae)))))))) (q (q (q (q (q (q (q (w 0x186633187d3020e 0xcea151c4e30545 0xd3c21d84390792 0x116c1b9837b06aa) (w 0x15a424883af0762 0x21040ce833c923f 0xe842fa843b0a8e 0x247c22d8459004a)) (q (w 0x247e30985690922 0x298450c890711c1 0x18624dec4e30612 0xc0c33b46198cba) (w 0x2b9a57cc3290646 0x26ea30cc65d0c32 0x26ee11585050d16 0x2452586c5d90505))) (q (q (w 0x3a58dc315038e 0x298a1fdc3d707f6 0x18144ed4b1d857e 0x2a7e1378a9e963f) (w 0xd4c2b88a79144d 0x115a53cc6070b32 0x181c2628b218872 0x1ce608387389647)) (q (w 0xc2a3cbc8610f2d 0x1eb2052c275014a 0x743d64b258d86 0x2b4c39f86b10d0a) (w 0x9bc2a881a702a6 0x2c1c0924153839a 0x2c1e17080c115a7 0x1abc15585d50a6d)))) (q (q (q (w 0x152229bc5d70bb2 0x28b4144454993e6 0xdac08385368baf 0x2a4079436b839a) (w 0x5f40d38b068a6f 0x27ce1e4833c8d5f 0x1c8a1b5c55306d5 0x12fc28347239632)) (q (w 0x9541934a2d8826 0xc163918305160f 0x434438879d11c1 0x1c8e271810d862e) (w 0x2c1a290c4930a41 0x5bc3cd430d861a 0x14b60bf852c8f3b 0x21c61a9849308ad))) (q (q (w 0x1302470c493144d 0x16c48546b98d72 0x2c1e02d82d09217 0x21e442d84650a09) (w 0xb8c12c832888cb 0xc6618c864a964f 0x124c03e85790761 0x124c5124b2986a6)) (q (w 0x15e41a983aa944b 0xf6c1eb85228757 0x2cb60738a7a9657 0xe9a597c9911631) (w 0x432598c3b10086 0x108c004410d89da 0x10cc23344ed8836 0x119e0ff83b08867))))) (q (q (q (q (w 0x21664c888590655 0x3324c8c65d15c1 0x1afa570c2e10302 0x270a35fc25d085e) (w 0x286442b4b33820e 0x14c627181070a62 0x200242bc3030ce5 0x1c8c4224a198cba)) (q (w 0x1c8e32e88250ca6 0x211259ac3090fa1 0x19843914b37821a 0xddc2b685468e47) (w 0xf4c2ec88d29673 0x234e0d38555068a 0x1d0a2c4c3450b11 0x178c23a47438b62))) (q (q (w 0x2cf62b485409677 0xee421185b902c9 0x1da401a4b3f842e 0x2d0e3f3884f1683) (w 0x26823eac2b90fa9 0x199441349a1838e 0x11645968456968b 0x1f5415e8b42965b)) (q (w 0x24742a042bd968a 0x87c0a447d58a86 0x5cc0b887788293 0x526008814882e3) (w 0x26aa0b9c37108e9 0x121c0b9421f868a 0x18bc383417389e2 0x177459d4707902e)))) (q (q (q (w 0x11ec25584f6923b 0x6c22644ab88ee 0x1cdc34b80c7024a 0x149a4d5c72f111e) (w 0x47a59dc3530af2 0x19b25a1c1230032 0x14cc08f81250062 0x14442ae85408a67)) (q (w 0x25241e1466d8c26 0x6c17343c38376 0x49422684490062 0x15742944449823e) (w 0x60e0c182d4968f 0x1f1a5a4c58d0b99 0x17545574b4b802a 0x6842a34b4d91a6))) (q (q (w 0x186c1bb8b4f833a 0x288c4554b518f5e 0x288e2b785ff0a52 0x2c7a5a9c7b90f79) (w 0x343c24b1f8b32 0x2d420cec1a1033a 0x66c54047858aca 0x28dc1b04a818342)) (q (w 0x2b0e05e8ac296a3 0x32e0d0819b0195 0x14ee0d0819b0a75 0x264a3f0c7e109fd) (w 0x3245a643118622 0x1b0c1d286c69327 0x1b2c4c943a584de 0x186c59c46cb834e)))))) (q (q (q (q (q (w 0x2ce6241831c9327 0x9425a6c60f08ad 0x115a5aac6130ad2 0x12544844b578922) (w 0x13c402649098c02 0x2d6e277804c96b3 0xc725aec0e708b9 0x180c14c8a37085a)) (q (w 0xb560c482d4885b 0x2d7e12d81770651 0x18242f986390539 0x1cec38e84468c73) (w 0x15ec216471d911e 0x2a425b0c5f90c4e 0x2a4624a860116a2 0x22725a8c84f1089))) (q (q (w 0xdf43a1489d8c26 0x229c5b0829c96c7 0x10d422e48a78c02 0xbc28f81c0886b) (w 0x2d861a981c08a3f 0x2d82498c55d1261 0x11625b0c4571412 0x147e28f85751606)) (q (w 0x29ea581c02f1629 0x2d8428f8b1586a6 0x70658181c10c02 0x26605083fd0131) (w 0x289a1fec56f1265 0x93416a451f962a 0x13b41d8424d882e 0x1384207887485ab)))) (q (q (q (w 0x13b621b8b3889c3 0xd6243ac5991511 0x7a423d84a307fe 0x11d21ffc61b086e) (w 0x24ce30d8541080a 0x2c0e200840508ed 0x1c0c17980570721 0x12e02582508723)) (q (w 0x2c5626884c70011 0x221630d837d1109 0x65621d860f0329 0x29da11ac2350db5) (w 0x14445a346db89de 0x12341974b398bfe 0x2d761aa8b5c968f 0x116a5b0c5c50761))) (q (q (w 0x17d42944b65898e 0x12441a98575144e 0x10ec06e845a96cf 0x17f45824b698c1e) (w 0x184430e866c960b 0x30449a46118a22 0x2d120bec26f02fa 0x5dc51c461d89f2)) (q (w 0xc344fa832c82ef 0x28e6087847a865b 0xf061dc83c109ad 0x22536c57514d9) (w 0x2c82377c6ef06e2 0x267c2814b218c02 0x2ace4cf8ab296d7 0x3ca58ec48d1639))))) (q (q (q (q (w 0x7dc5574b6d8006 0x25820fbc88f0e76 0x9cc4d045498a92 0x11e425685fa84e7) (w 0x17ea056c0a9015a 0x117425383ff0162 0x182c21b80ad08b6 0x2d8a058c5110c36)) (q (w 0x166c56443ff8c36 0xbca256c359094f 0x11d22fdc05d00ae 0x11d24d0c437090a) (w 0x2d8e30a8483086e 0x287c2f885bb0c7d 0x2baa5b7c5e30bea 0x13ac5584aeb89d6))) (q (q (w 0x2dc64e483ac9563 0x2a0a448c0751121 0xd0c4b64a838772 0xffe2ad83fe92db) (w 0xe541ce803306dd 0x139c20784fe96e7 0x22611c808889ff 0xeaa11cc3831441)) (q (w 0x1d8a1d5c06f06ea 0x2a419d40e781ce 0x1d8e5b18a450f76 0x12ca3ddc00b16d9) (w 0x2d5a055c4570156 0x1d8c1994a218c02 0x291621b84831416 0x3f417983ef0e05)))) (q (q (q (w 0xc2455f4b5781ee 0xa41f0835e96db 0x1f3c15f879496eb 0x151c1d08b3896ef) (w 0x14442ba81fb03fe 0xddc5b843a18c26 0x11925b8c48b14ba 0xfdc5a4446589c6)) (q (w 0x98c4f687bf0772 0x168c4ea85f7049e 0x184c15b889d0afa 0x10bc3a68594849f) (w 0x1d362ea83d28b2b 0x23e23dfc44111cd 0x18344db48e78882 0x182c1ac852291f3))) (q (q (w 0x115c26387ba936f 0x2ce25a4c43908ba 0x14441ac89b70b42 0xce433a45a18aba) (w 0x215417946758676 0xe3458f48559216 0x18421c6c5991592 0x15c456046118aba)) (q (w 0x182c502490b8b32 0x130c265878a940b 0x6de2b081b69583 0x18422b0c615168d) (w 0x183c45c46118a5e 0x20e0c580829173 0xf0a438c60b10e1 0x184c59e43c381e2))))))) (q (q (q (q (q (q (w 0x1d0e2ad8742967b 0xff25a3c43d16b5 0x124453643fd8bfe 0x28e621f8a3894db) (w 0x247a5adc60116cd 0x12440e0491f8c02 0x24ce1be89328383 0x1d6a2cac5850b29)) (q (w 0x9bc051475b8b0e 0x2a460748a908147 0x1c721b3c36709c1 0xf3439244e1868a) (w 0x1c763058b2c879b 0x932392ca2f1055 0xd4425341898312 0x150c12587d4849b))) (q (q (w 0xd0446c482b8b9a 0x102e20f840a91b3 0x25c220fc87b108d 0xc5c445487b842e) (w 0x40c05c497189d6 0x17ec596c1250246 0x2d9e27389f9076e 0x260a55ec4131579)) (q (w 0x17402b82ef0172 0x26cc0f740b9965a 0x26e424689309307 0xaa2498c2b90ac2) (w 0x1ffa162c2c7058a 0x2d6c409882106d6 0xd7407884ed1672 0xe043a142c78376)))) (q (q (q (w 0x184c28883fd001e 0x6c00c83d286d7 0xe448881f1074a 0x69c287826f039a) (w 0xe9606d8a5a8037 0x6ec0da8b111055 0x276c288861b0a82 0xff6306855b1592)) (q (w 0x482276c2b714c5 0x203a02dc05b018e 0x46c08a40c79312 0x4862aa81f4822b) (w 0x23343d680c50145 0x1b4c3a286830d9e 0x233a155c2ab03eb 0x130c50048219282))) (q (q (w 0x1cdc232482b8872 0x211a232c68d0d2e 0x3543854911821a 0x196c488494181ca) (w 0x190442788428cb7 0xe14128441f883e 0x1d603a81f29313 0x64c213826b0b99)) (q (w 0x13cc2c683c10b72 0x6cc5488a371106 0x29bc43d85eb035e 0x195c17e88a703be) (w 0x298c30e81190afa 0x270440782b5092a 0x21ec1104119883e 0x19f445c8233059e))))) (q (q (q (q (w 0x210a0f9c43b04f2 0x199c42142338232 0x39c2fc88c885fb 0x20144a9870a81cf) (w 0x1c2a2dcc49312f6 0x27fa43dc07100ce 0x43c385488386ee 0x229c42148c98222)) (q (w 0x2184370816d05b2 0x107c4078307055a 0x2a442fc885c9367 0x210c42ec89d11de) (w 0x26cc0e6889d906a 0x1f3c20f880f01ea 0x534464881b0466 0x26ce15c88428467))) (q (q (w 0x187442142338466 0x7f403549c1904e 0x3a415a84f30282 0xd0442f889c89e7) (w 0x1c2c40d819509ca 0x14c07388031192 0x254c0a085b901ea 0x270430780e90276)) (q (w 0x39e4d984f30f9e 0x4f4512897b00e9 0x21ea279c9b301d2 0xc8c3c182d91172) (w 0x7ca2dcc9c1157e 0x183c5b488b902be 0x10dc0af842c83e7 0x1e5c40d88c30b46)))) (q (q (q (w 0x1b840f9887b0326 0xc7c18388430b72 0x5ac4e084f90f7a 0x4f43e784f301ce) (w 0x8020f9c0e91366 0x944e980810946 0x206c4618637086e 0x183c0c7818d0cb6)) (q (w 0x4f407389c109f2 0x7cc3f3408181d2 0x20627989b30102 0xad40fe806b0279) (w 0x1ae279808101d2 0x274c2518aad0669 0xd54508815f0782 0x18dc21b81111192))) (q (q (w 0x13e430780e91186 0x39c035812d1382 0x1e0c12d842a8103 0x1e9441a818b039a) (w 0x2044bc823310ba 0x3a43f383071086 0x1ac09680f502d6 0x23220c6c7cf01ce)) (q (w 0x196c40d8637132e 0x1ed20c6c06b031a 0x16044538adf02be 0x57e30780e9033e) (w 0x57c401814f1231 0x25e427281190316 0x298c04088351036 0x4b4095818d1086)))))) (q (q (q (q (q (w 0x3a43de806b01ea 0x39c0b589c10c1e 0x170c50f406b90d6 0x39e2f18a988103) (w 0x206c421857d0ac1 0x466035880f083e 0x57e088848b14f9 0xd141a389a506dd)) (q (w 0x1a94378896f0736 0x8c385418d8e06 0x7f62b786ea83e7 0x53c25e84d90fc2) (w 0x19c03a87a50402 0x4fc05a80e11282 0x1e2430e88270276 0x210c2b0848d0572))) (q (q (w 0x1ac407841f1036 0x4ee2e3884280eb 0x1bec48784e90319 0xc9425b84bb0396) (w 0xc1c0c488f50dca 0xb6409d825b16be 0x53c029891302f2 0x88c0a088030f06)) (q (w 0x4444648941100a 0x1234413854d00ea 0x210c30e82b90ac2 0x206c13f87f7107a) (w 0x1f3c035880f083e 0x7cc07340758232 0x39e23c8201087e 0x5ac0a781fd1205)))) (q (q (q (w 0x15842a6861d104e 0x39c26c80531006 0x123403a812b0262 0x107c40d82b90c2a) (w 0x26c2073c06b101e 0x21ec03882791262 0x206c095813101ce 0x464035880f083e)) (q (w 0x210c15c888100ea 0x195c4f5850080e3 0x20bc501888f0e5e 0x15bc401861d104e) (w 0x187441384bd02d6 0x4f405a80e10f4a 0x158424682b900ea 0x1ac407841f1036))) (q (q (w 0x23bc3758afc81cf 0x73437288350df6 0x96c183842b064e 0x187441387830276) (w 0x28ca095c8031086 0x209c32b884f13d6 0x1e9418384bd0c3a 0x4ac0c7818b0fce)) (q (w 0x1f3c03880e701ea 0xae403a816b0232 0x153430e8827091a 0x107c40d88430ac2) (w 0x15842bd806b101e 0x203c20f881b1086 0x158c128406b80d6 0x1d61bd86fe80e3))))) (q (q (q (q (w 0x245a073c6891279 0x466187817b09d6 0x4ae21b87631319 0x4c61bc807b13b1) (w 0x4ee51081c11539 0x17d453d80230db1 0x5061848a70827f 0x1f4a0a7c0b9076d)) (q (w 0x18144da4179912e 0x63620785048313 0x137c55e83ef029d 0x70606f8a14831f) (w 0x63a0e5c5e50c7d 0xf24377418f82ea 0x7f631a82d683e7 0x2b541f7822b0e01))) (q (q (w 0x205a111c17b006a 0xad61ed823387ee 0x71c36b86b11305 0xae606e89ce838f) (w 0xc965a38b59001d 0xcd6288855b11f1 0xa621a3c10d1035 0xe6e307894708a6)) (q (w 0x1d6a216c4bd101d 0x44411c4247848e 0x9ce13a827288a7 0x22a422d84390fc5) (w 0x2b2a13ac60f01de 0x139622d84590872 0x13a640d841f101d 0xaaa02fc05f04bd)))) (q (q (q (w 0x434403425f839a 0x2c6c1ee805e8557 0x6c0f88585044e 0x54c354803903ea) (w 0x73413781a70aa2 0x9bc0fa897e8073 0x54e2d7861080bf 0x1a7a0fac6b313f1)) (q (w 0x174448b42278bc2 0x97a1eec4e310d2 0xdd41d3425f84de 0xfa61f4853289e7) (w 0x14ce3078a110c3d 0x1e522c2c2170b19 0x841df458d80d6 0x11fe27b847e8b5f))) (q (q (w 0x16e61c1804b0471 0x170e1868ad515f1 0x28a2308c8e70025 0xd6c004461d8912) (w 0x18d42528a068cb7 0x11ae49b846a894b 0x2292219c43310a9 0x1c543644227844e)) (q (w 0x13ac44c89008c6b 0x1a9600a81788d13 0x175646985d51041 0x93a354c5f51135) (w 0x16142e6424f8b66 0x17520fcc1f91236 0x16161a28555034e 0x107a2eacb151411)))))))))) (q (q (q (q (q (w 0x184c443441f8c5e 0x16fc1d7462f8c06 0x20a45aa80410d67 0x76456e46c98a22) (w 0x13b630184ec8dd7 0x2b3a378c3a10d65 0xa8237dc34f07b2 0xf4a37fc27901ba)) (q (w 0xb021e9c26f034e 0x1c56456845901e2 0x4e40e080670679 0x10dc24184568383) (w 0x41c44947978c02 0x1f4e2ea898c8f6b 0xe6a3f0c3fb075d 0x6d4542439b836a))) (q (q (w 0x23f2402c51113fa 0x14f42b5861303be 0x205e32e84e883bf 0x77e0ef88218886) (w 0x77c2b5856111f9 0x192c4838a6090bb 0x11d423d84d901ea 0x42c585485f8612)) (q (w 0x1a145308283050e 0x21a61378a0f0dae 0x2c742f0875716a1 0x21ae4ea8b448eaf) (w 0x15ac58e85fd0bc2 0x2d40a384f690f7 0x1a1414182870ed2 0x7a426c864b0eea)))) (q (q (q (w 0x1edc0d1833b021e 0x170442f853f040a 0xc24332887b0b4a 0x20dc49987570c82) (w 0x17842f185e50bfa 0x23f415f848d163a 0x184c42e817904de 0xa1e5a981df0ad6)) (q (w 0x17f42e3453f8cbe 0xa1c0ef853f163a 0xaa413982ac83bf 0x19745a24273941e) (w 0xab62998178850f 0x14ce0bc865d0b19 0x28ec2fa812f08f5 0x1234309869f06ee))) (q (q (w 0x195c0868b508a7f 0x1ad429081f88bcb 0x7e62d8841b06e6 0x2c3a290c6670349) (w 0x2b419c45fd8012 0x2c5c2dc893306b2 0x1aec21b87970666 0x14442ff81df0c26)) (q (w 0x10e45b240ad8aba 0x1d5e42089768cbf 0x21da340c6810a41 0x1ede23d854501ea) (w 0x1aa624486a90d3d 0x212e3208af51095 0x10e450282910c7d 0x27ba148c631098a))))) (q (q (q (q (w 0x217614385b113fa 0x2422344c17b0d11 0x26dc21b863b07c6 0xa1c27c80ad06b2) (w 0x118c2ae851116a6 0x27bc42e88fd0a7a 0x212c1558b50815b 0x125419785a08557)) (q (w 0x2624001800f0556 0x23f40ef8613015a 0x27bc2ae851110ba 0x7a2155c821015b) (w 0x129c1ad88c91506 0x212c5a984f90cba 0x23f424682870bfe 0xd6c2fe8acc86b7))) (q (q (w 0x2b422182ab0ac2 0x21744f785110aba 0x1c1a056c8fd03be 0x10041268acd10da) (w 0x14444fe8a670d92 0x15a414381df0bfe 0x15a424b832f13de 0x2b647e8613015a)) (q (w 0x212c5a8865d068d 0x2724058835e8557 0x16ec29289e7005e 0x1234533843d0b72) (w 0x14442ae89fd0556 0x2b41de89ef0bfe 0xa1c0ef861311fa 0x1ccc11140ad96a6)))) (q (q (q (w 0x188c4c382550ee6 0x16c4566849f13d6 0x200c41e8a0f0b4a 0x5e4290865716a2) (w 0xa1c0ef87cf00d6 0x2b3406981468447 0x232411c8a2f0e16 0x71e0e38868828f)) (q (w 0x2a4c2c2873f017a 0x200c2aa883d101e 0x1eda155c1a704de 0xd041be892b0d9a) (w 0x37c155861f0fa6 0x17dc2fa850d028e 0x184c11189d50bc2 0x1e942b188030a2a))) (q (q (w 0x148432b8b5115c2 0x5e40d3826f0d02 0x77c3e780ad00d6 0x266c15540df850e) (w 0x14542f085f50a1a 0x19140e38774828f 0xaac2c285cf017a 0x200c2aa883d101e)) (q (w 0x1f4a0e3c1a704de 0x16940e38601086e 0x158c28a814713aa 0x195c5a88ae10f4a) (w 0x69c13786810a42 0xa1c0ef87cf015a 0x38c2c2880e828f 0xe3c803016a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,8412530502476195242009),(13,38387232159458098866987049),(14,10920940888539839766533),(19,1121523314164293729),(26,572010483352567861),(27,13023869716791220813832),(28,38387195256942410758168601),(37,74357498236005667501834391),(38,9076798002144061571207),(40,64987179143083960426365063),(45,10330559509787341668357),(47,3800484176834949619737),(53,16912916633),(56,75264709109550703250309254),(58,70126220906302428157190279),(64,70126220951342273258922161),(65,8117414155484079988869),(67,66498484090639526938181777),(68,918838238302544004),(69,1144052860663341242),(73,13825794191),(74,31132238211055851418157078),(76,7637744768020833730696),(81,108209781791927237704228868),(82,423374100778622995),(85,2787925302296982284059550938786404027631575174),(86,136904700624920),(88,4685803661178187157829537433280644),(89,63475284052849770200481939),(92,123622995615123215392964633),(93,1071983720276877513),(99,1135023658692419609),(101,125908377215139),(102,19647332235247982129479712),(104,871608923411475773052359835680),(111,5111783784083221110782367947235352),(115,250090185097818263062808174617),(118,8449599696438547423365),(125,3468379716618840866835),(128,436896997308571656),(130,3468379739159299039239),(134,1040471),(138,14362533913),(139,3449191),(140,572024229395660865),(144,89464237222577361335427080),(149,41377170841316558818798286027558764676),(152,4381532849361518494536726897410193),(157,5050894464706615051717605921816744),(159,4706086068968265568331064403099785),(160,11806488217657465602077),(163,343046002763451202268217316010799523078168),(164,10940022939),(167,46525130010744942251767835077227315225),(168,86441664509200697686990870),(169,1148554809681158270),(174,62870636581021727692275848),(175,7933005276386017091719),(178,1071984268623061157),(182,175926223011869),(184,105562780213273),(185,9076811512392852299977),(187,1441187619047546897),(188,1474612),(190,2398355985748044521497),(193,11806208974137992618001),(196,9335178527112722612397),(198,12986944728737727979552),(199,871594416375427377095636434969),(202,972894630655205523),(203,1585388571379613728),(204,1589840494832894014),(206,9076843046386605293731),(207,73751264213558706180432020),(210,16711680064),(212,107598235323386772274356229),(214,6004316231099598000573751083728900),(219,1040457422299537541),(222,810742502202318980),(223,1026915284316102788),(224,35893435875760034625076810092987433105),(225,1026919682631049348),(227,623982231883779161816075509801),(228,2150190453584585897409895756611588),(229,9335178530961013309619),(231,1860056471401144342),(234,262474118076930293647676858374),(239,136904701190168),(240,126455515512999),(241,126455716831366),(244,69823657410009289765077124),(245,12986944723789791100945),(249,8043748803320638677191),(250,2576128492272046993798199070875652),(251,8458666056507144258757132888342548),(252,343043178153984917215783581403496161018009),(254,8080529691580627828890),(256,999917878961578119),(257,455616342612931225477283119236),(266,32038784983802034472189980),(270,9076897086833086128283),(271,107598382910852910686052425),(272,102266259734690),(275,9187518998432269664424),(276,13134550210374361653293),(277,1585320401457225760),(278,15089914069593136472110),(280,2398355985746635202568),(281,8043744301370278731862),(282,108312969576589),(284,8523368657784918950023),(288,11363649242107861958661),(291,4095636594410358407207),(292,124830151204862002941583385),(294,1099005318041018569),(295,2810232854638395065639355520461481360818937953),(296,74357498236005667501834374),(299,435579043897361968613270922097335309008913),(303,3800484171886341857302),(304,314470321470415540720478142508),(307,1040432680737775752),(313,93695662009124756369096708),(314,4462664967283239635913613958684736),(318,102266997989525),(322,15384967400829514850324),(323,2039904),(325,10330505466592283009046),(327,1148538315999994054),(328,42041825443646537109557233356562145445),(332,846777897163456660),(337,15200689127221835259936),(338,1139527816062607517),(339,170428463538214),(342,534855084593248318369779728436),(344,1751936540138848260),(346,8744738593318865789014),(348,1135024216233648262),(349,12130544221903226470881691335905116169),(350,1135044007711441049),(354,170428396429334),(355,5050887035554963666348059941740569),(356,29319919473846178935898120),(360,10330415389651463372805),(361,9187383865151929393300),(362,70125741290952663082532997),(371,32039670540121858879045636),(372,851279847053607069),(374,1139514621251829917),(375,1842008532686258180),(377,1787965337157812228),(378,89464237222577360865640456),(379,1139514621721690274),(381,13134545706772720951337),(382,2064577),(383,1819512527936544812),(384,70126220933327874010955926),(386,122113314174702018139258909),(389,423374102456385561),(390,11806488200064071442464),(392,210015244632123),(393,210015244501051),(396,1720444884026638383),(397,17047224511),(398,9187451443338951557268),(400,11806208975238309740589),(402,74357239914028594649202823),(405,1823994134176776196),(406,3568292112821534112498423335988793390680842272),(407,9187586561773535666329),(408,262470492295739760873408970758),(409,1121517267924459668),(410,127008962420909),(411,4685936917165254262831),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(419,16913186943),(422,1265559329550417945),(428,1031444175731146949),(431,954875284611965060),(432,1026932878649892996),(433,1026937276964839556),(435,3579060206902842753046),(437,9187519006129992007815),(438,115465033918153988346748953),(439,12027736550504854511622),(447,8191327264457945718919),(450,963883583378350214),(451,107598198429891477224464425),(452,1035945575865442438),(454,76473561142190688398115016),(456,381133865048005235161358487813151174836228),(459,1842030525603495980),(461,574473397238435683150463410345),(464,75264155698207547941265545),(465,10330568534579856220180),(466,9003002018649833971859),(469,69218862422775455957721223),(475,15053020595190753755202),(477,923326993851793540),(479,932334193106534532),(480,1135030266232430748),(481,8560320691626237665413),(482,986377388634980484),(483,1783483730447679532),(484,119860593524899),(486,262471399174598938578800623644),(487,200118431785009),(489,31435797993673398306545684),(490,126034501605920164077404172),(494,38386973855493774584840214),(495,9335151509363719110844),(500,479174070493839378320782106385083955093524),(503,1585320400450560032),(505,886471457437845056170932953120),(506,9335151509363249086651),(509,1076480171736342663),(510,71939794170730649237487797),(511,127008962699471),(517,8781663611061588770958),(524,262470492148165809933201719312),(527,712789),(533,2398355979149968146454),(534,1135023660840230941),(535,1751958533056086060),(536,29319919527921814218211350),(537,65969876568185734030741041998471602201),(538,604185167070210948325499510932),(548,56497869158019043824780075127055523860),(553,8523368657784918974599),(556,990910679573102740),(559,9335151505515361149124),(560,9261364524272049627284),(562,10367642179909597126688),(563,574469467897426503481458761893),(564,1540278906820018201),(565,29319919527919614054105110),(571,999917878962077846),(574,1013428127551529110),(575,5152341173534742342002605775437974),(594,75264155698218545339392178),(595,1099005318041018564),(597,628947897159993720095716720790),(598,73752998423698609201070285),(600,9002997515050206584980),(612,9335151509363181977757),(623,1585320401255964704),(624,126034354072506568654004260),(626,4949452702198146650781497674596416),(628,16913187028),(630,1121523315305259177),(633,70125667467950870096281735),(634,9408812373322977894601),(639,12987079838376689000521),(649,8560262142083443769477),(652,4990064567963310287404148496597126),(653,9335043411426850447508),(655,4706086069875033720009534223843460),(656,2039872),(659,1062977070777794724),(662,10330613578271906013204),(664,4685936918815998222361),(665,16710533144),(666,13208422760010325221414),(667,6641530511650326749316),(669,1099005867796832419),(670,16711843924),(671,616563962963225421866656399513),(674,1071984270166769830),(676,4058747622507218804761),(687,1040457422299799716),(699,9187586560124268249257),(705,9150634525732254580777),(706,3726625148993387438100),(708,13134563722822712729673),(710,16912916504),(711,1139542110049312935),(712,16711860310),(713,13135149190774271000644),(714,490947338857463852),(715,200118431744044),(718,1099004218327802025),(721,1121523864994226360),(726,1648378493358686254),(727,7637681711578803675270),(737,1000352270494106844472881258528),(739,16913473600),(746,73752444949314405359919237),(747,1607818055877165076),(749,1769972931565568044),(754,2039895),(765,14647043593583743614985),(776,609140252142259762632718696595),(779,127558852305022),(780,139100301221913),(782,75264192600710592270467208),(785,572017632325673008),(791,1121523315305283765),(793,1288081174836748302),(794,11400542751698107121737),(795,968391031027835033),(796,1139548706783535252),(801,115465402853049207104331808),(804,1860056472475123774),(806,2031809),(810,1032256),(812,7748194937404919070959372553519132),(813,1031444175261311109),(815,9002997515050206601364),(822,1121527164602982598),(823,16711745608),(824,519972560299795235629690440237428496515116),(825,262470492037476332793191841836),(826,571993587560425658023180025988),(827,14905446628855839596585),(828,119996218156275477900427289),(829,17614157431096058850378155918396276740),(830,7748447747163028619411),(831,1878051627853185044),(832,2039871),(833,3481897),(834,3547445),(835,3449113),(836,572010484359241776),(837,12987079838376621506589),(840,2629913),(841,945856316234855744563084771390),(842,3514649),(843,3547417),(844,214020291254243630300654520572190951057104303491694596),(845,3350811),(846,1008926177124515936),(847,9187519004480523280552),(848,3547423),(850,8412152194057900466201),(851,14905541226988472623148),(852,9187518998432269533334),(854,1396172513696170031),(855,30527775260712291088408584),(856,3547433),(857,8818588621107461931144),(858,127007486189734),(859,15089819494550180372486),(860,262471399174598936929398964252),(861,119311306506264),(862,70125667490465569496432773),(863,32038674262801896899411984),(866,15384967400829044949012),(868,5050911796774265312187888711549096),(869,3726625148993387438105),(872,9187586561773334503608),(875,3547447),(876,8560320698775009566884),(877,9076811514592278274198),(879,756685010740740136),(884,3547457),(885,9076843046387410395305),(886,27808430103891370167156756),(887,8043748802220925706402),(888,41377069439174781437443184325010333865),(889,7859209291242790887558),(891,968391031363379333),(893,571995099271332214541886472361),(894,3481929),(895,9002970478057132163219),(896,14942340130748496445506),(897,14610298737421724516418),(898,3318109),(900,864771401797632064),(901,138548264091780),(902,1040453574143418569),(904,574473094970082798742581878982),(906,4462664967283055145954878994841733),(908,2287567419519688425480),(909,292754868647698440),(910,4706086071084070274140598082797721),(911,571992889354297352),(913,2072663),(914,40878426359450087458611458900663386260),(915,963850593599782998),(917,6678405983748827086872),(920,574473094970082794893887996036),(921,3514721),(922,1008886589873487968),(924,10330613578272711319569),(925,3416421),(926,3481957),(928,571978045544669192),(929,1108012517295775942),(930,3481959),(934,257522056610770156716539805716),(938,8302003217603390636168),(939,609136625549358438073316745351),(941,4095636594410358423596),(942,19647332235236435579535368),(943,572024229395562561),(944,4422080338314117699579800034803847),(945,75263823593770421912248452),(946,107598382910851808959569961),(947,126034354072493372836585513),(948,1134992872366907445),(949,250079908047615781915729231880),(950,8449581680390435315848),(955,756683907134595081),(957,900799093062967305),(962,127007083225174),(963,1031448024021803144),(964,65289927187903518518485139),(965,136354073264332),(966,119302649348120),(971,1121517267924459716),(974,864776896872185889),(979,572024229797994543),(981,8302007721203017785480),(982,11363649242107862130708),(985,45641635600347819841929248),(986,10330568530181004402708),(987,51512574898757573306694131738715144254),(988,2072739),(989,810733705035423879),(991,74357940935342691024519315),(992,101715093651496),(994,170432825565209),(1002,74357719601440902301991080),(1003,11843278096073809510436),(1004,8560262138234951311495),(1008,4848070365345404715540468772962439),(1009,981897982156210240),(1012,7859218307238809895077),(1013,609136625549358421578226147490),(1014,38387896201692564689485856),(1015,27808430103891370167140360),(1016,106389051217826614702506001),(1018,136349240836228),(1020,3579051193653321211912),(1026,616567892599445576900804943969),(1029,591805464962424588981524570308),(1035,16711860436),(1038,136903559987286),(1041,124809201172684),(1044,1121523316177813670),(1045,1031448024424554697),(1051,8560329705974398263431),(1053,8117288054694178029629),(1055,1720444884832075841),(1056,9076843046387410083975),(1060,626473226892776360596723966005),(1062,2892057),(1063,2039934),(1064,1720444882952806462),(1065,28412966809682178847457300),(1066,8052809885368284702762095335383058),(1067,21103644591356310488466182758950354988),(1068,8215069157966257656968425051930630),(1069,3383639),(1072,3383607),(1073,2547993),(1074,2287634973514098982932),(1075,3136225744846726570006),(1076,8782597827190822239202303862407186),(1077,9298280540314284122338),(1079,64987179116064012466552977),(1080,8449599694789079015577),(1081,1116978479696093205),(1082,626471412802998584824665751709),(1084,3383679),(1086,73752444949314405024301189),(1087,7969952822025367494789),(1088,2007221),(1089,70126220901798828529885329),(1090,8523409190731657134287),(1092,4685909893919564873760),(1093,38387453493361538668937248),(1094,1720444884831944769),(1095,3416405),(1096,7785431311701242953865),(1098,73753182891143743537709225),(1101,8523368657784919367830),(1103,1139528917520589001),(1104,4685896368825353682976),(1105,1648378493358686257),(1108,7969952819276588228756),(1109,9187541525778134745284),(1110,990909029500002437),(1111,9335178535356911689821),(1112,16712114228),(1113,16980549716),(1114,1022421581635739802),(1115,9002857885867424587923),(1117,136901614051380),(1118,9187586568369598701721),(1119,7933005284632488460420),(1120,75264192528645300509917319),(1121,990910129817165977),(1122,1441221704109391904),(1123,8458230325794783761826883509592132),(1124,1135025313866244228),(1125,8560262140434176327816),(1126,3416373),(1127,25692699239112873404039188),(1128,119307279974472),(1130,29319845709414273399390228),(1131,9187586560124268388536),(1132,8560226109437931724809),(1133,1720444883154198590),(1134,767607451451925758543548063766),(1135,1134992874514653269),(1136,8449568167941815607444),(1137,1121527164602957921),(1138,4685765761686709780512),(1140,65289410679057909577621637),(1141,9187586561773334364313),(1142,107598124516805045628854313),(1143,1121523316177961144),(1144,1396185707835703334),(1145,9334881263145278742681),(1147,7969952822025031950489),(1149,8560262140434176311432),(1150,16711352344),(1151,1121498024121794712),(1152,1441221706257014832),(1153,257520848090832965900827885576),(1154,257520848090832965900962103304),(1157,1139536614974365860),(1158,8412688192242479177875),(1159,3449129),(1160,17047715927),(1161,846777897163235461),(1162,170428463489062),(1163,38387896215219308503482400),(1165,95668787273862),(1166,1103503968993730758),(1167,75264155657681749908463764),(1168,9335025395928627650713),(1169,4990042280206309504225034221305990),(1170,89464348029142593159110694),(1171,1396185707835727910),(1172,1387199398496583700),(1173,107598124629397786098835497),(1174,1589806406750928928),(1175,29319919527907518889558048),(1178,19647332235247982129446932),(1180,572010483352510493),(1181,12544240884268099321929),(1182,99135643779503741924089881),(1183,1585336894333091872),(1185,74357940935341591244529842),(1186,9076870068535266394247),(1187,1022420481855627428),(1188,1022418282630906004),(1189,572008833883791398),(1190,29319587432472643843104788),(1191,1139538264443338916),(1192,2531609),(1194,11363577184513824161817),(1195,572010484694687769),(1196,2695449),(1197,4685936888025981329416),(1198,1860056471401144358),(1199,8523368657784785150088),(1200,1396172513494769689),(1201,8302021240249378193558),(1202,864776896871931929),(1203,1720444882952634419),(1204,1531277205727518788),(1205,1040457422434017446),(1206,12544222866021097775177),(1208,572017632325795872),(1209,8449437547608159789189),(1210,7969822190145161552008),(1214,170428463259667),(1215,1396172513494868009),(1216,12987079838376621940768),(1218,314466089898014508338383159316),(1219,210015244632161),(1221,136354073288905),(1222,604183655912936430039030988932),(1223,8117540287063797440645),(1224,2072640),(1225,8523413693780588830886),(1226,1720545490481061935),(1228,1950115267661439017),(1230,14130629332913497522198),(1231,1589840493758890006),(1232,9076798001594171441305),(1233,200118431744049),(1235,1720444882952527919),(1236,38387453479834795660148768),(1237,13023815693936053395461),(1238,4021795574921199894572),(1239,4021795576570601553969),(1240,604183654732200676539210301572),(1243,71335183677961896652873934),(1244,1121522215726686392),(1245,65803925514002631188525785215066701853),(1246,4685909891719199367190),(1247,5050909320894186727920939218616524),(1249,4685909891719535009814),(1250,1531274456948449348),(1251,38386973864499874327928857),(1253,10330505466592283009044),(1254,1040449725718405270),(1256,115465402853036562720612384),(1257,5111771402567281864138860839272596),(1258,9187550532977523703905),(1259,1932114065640620064),(1261,1099008066954502308),(1262,2150158270771006118245676999983148),(1263,2089208),(1264,19647332235236435579551764),(1265,1139547059999326365),(1266,574473094970082794893888102536),(1267,1121526065091354820),(1268,9076770979996407218326),(1269,139654888955999),(1270,1108012515215138985),(1272,2398355975300804935697),(1273,65894242622850078675615876),(1274,122408425186410819356295234),(1275,154485544763414),(1276,119688342092277903713206338),(1277,17614096554156082120668583234478899241),(1278,1121527164602982497),(1279,70125630574459423940616337),(1281,12544240884268099248148),(1283,9224493560170953719986),(1284,9003002018649834406021),(1285,9187469459386929922181),(1286,3579051193653321211926),(1287,67),(1289,10330613566177009647636),(1291,11843246591219194896409),(1292,16980181064),(1293,8117540287063193264261),(1294,1108012517094449353),(1295,8781695141208057897161),(1296,9187469457737461080260),(1297,75264081897717705106325636),(1299,8449581680390569533588),(1301,9335178530960543547549),(1302,12986944719391476154397),(1303,9076770979996205965462),(1304,1031441426146336915),(1306,4685909895569302102041),(1307,9002984002601856114836),(1308,9076770979995400216723),(1309,9187518998432538239112),(1310,15680200877151237996552),(1311,238052790673433),(1312,1261043631469543432),(1313,175928370536496),(1314,9187478468785342161058),(1315,9076770979996205637767),(1316,1950128462002274342),(1317,14314894102872073764880),(1318,1139528917520195737),(1319,8560262141533687939208),(1320,1130525566757953671),(1321,1040457422433755271),(1322,175926223011865),(1323,8449599694788474871961),(1324,968373436022988947),(1326,1040449724912705683),(1327,9003051565391755419781),(1328,1396185707835727894),(1330,1031442526463713481),(1331,9187519006129790722216),(1332,9187469458837173674137),(1333,604180331256179953477579325604),(1334,9187509990133973196998),(1336,11806353092076257116189),(1337,534855084371945943980223701127),(1338,2109610781212689651809977171755033),(1339,9076798003793396162710),(1340,9335083944373252595860),(1341,70126147096801536703266948),(1343,125907236135081),(1344,1062977070777933987),(1345,139653010940109),(1346,9003087595839921340580),(1347,1139511872942481555),(1348,626471413061253001856599474333),(1349,11806353092076257017881),(1350,959366236768223379),(1351,3800466176181677662233),(1354,4685968444013389815833),(1355,9335065929424987136153),(1357,1031442526463664276),(1359,1387164214594281513),(1360,604184865318429938479321612437),(1361,9150490364358582894632),(1362,12986944727637813633041),(1363,1116978476005171285),(1364,8560230603689764896904),(1365,8449599694789079015572),(1367,12544240880419607224340),(1368,1585336894332993561),(1369,63171059984759941666963478),(1370,126034243319974085320417305),(1371,8523364151435908554902),(1372,123314344747336099095494722),(1373,2150098845719447346883892655210500),(1374,12986944723789791436832),(1376,1117016417478811854),(1377,14647097636781151133702),(1378,1720444882952626235),(1379,1139536613296603300),(1380,1099008066954502340),(1382,138553096519884),(1384,15385039471619370270793),(1385,18135842811238431282331656),(1386,14905446628856040955950),(1387,1139538264443093156),(1388,1040457421158785193),(1389,9187307307257403064453),(1390,9076843046387410395302),(1392,29318849481636657039179805),(1393,2031680),(1394,2031841),(1395,16980574334),(1396,16913473662),(1397,1720444884026662977),(1398,9150657044827889516646),(1399,16980574304),(1400,2031742),(1401,125907840344228),(1403,574473699433001609407595872390),(1405,1112516666678870180),(1406,99135754568056224505733137),(1407,1117003218775326857),(1408,8560320698774204096645),(1409,1076479072627450006),(1410,16980549732),(1411,10330415394599735599109),(1412,15638257736),(1414,1387154318989631524),(1417,250085952787434856848778534932),(1419,70126147164368727669645445),(1420,14905446628856040898589),(1423,139103724937380),(1424,9187469461036398715076),(1425,1139531116745236676),(1426,15200572009439448866836),(1427,11806208965891655467037),(1428,8449568166842304110745),(1429,9003056068993060839629),(1431,2150098845719558013830939430526982),(1432,8560262142083443753095),(1433,4685909891719535009817),(1434,1144006668691431464),(1435,17047683159),(1436,1121523316177797284),(1437,8707894644217054830756),(1438,9187550532427432140998),(1439,76775349870719781553152165),(1440,9297861644516982267957),(1441,1261025489527685125),(1442,16913473632),(1444,604180935829842289425464361095),(1445,68916667739741308687400985),(1446,8117540287063797563573),(1447,1108013067185733795),(1448,2080894),(1449,163),(1450,75264155684696749931561094),(1451,479135186863242090425314916847728757760004),(1453,9187509990133503131796),(1454,73752444949314405024342149),(1456,8744801644812623708296),(1457,1121518367436087494),(1459,25577694894906750154112539950533017660213428428818),(1460,990910679572979859),(1461,314466089898014505589604089878),(1462,11806488217657465446417),(1463,626467786099326739774585774268),(1464,574474001627504458328219648134),(1465,6653437518339196800118881595760708),(1466,116561655931021),(1467,1135044007710490648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713900,get4 s2713900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c1dc83bd028d 0x1a0457087a5038e 0x1ac0bc81a704de 0x77c29080ad0f9e) (w 0x195c5a88347050e 0x51e0c0894c81bf 0x37a0e3c4d30f41 0x125440b40df8cba)) (q (w 0x37e47e80df091a 0x197c45481f91599 0x1a0457087a501c6 0x180428a8521050e) (w 0x184c2b486d10922 0x5e40d3826f01be 0x1f3c056879500d6 0x20ea0fcc1df0cba))) (q (q (w 0xa456680cd0946 0x18741fc830702f6 0x14fc23a8513057a 0x23240968129025e) (w 0x89c13781a70bea 0x5e434f83770d52 0x1f3c03584e9092e 0x148414386130f2a)) (q (w 0x37c2b480ad03be 0x19b2056c65d03f2 0x1f3a066c5690d92 0x197405680df802a) (w 0x2d142768a6708c6 0x4a60bc865d102e 0x4065a281011035 0x4b61bd88410759)))) (q (q (q (w 0x15a421185bf137d 0x77e00489f2825f 0xec405680530201 0xd941b9865d025e) (w 0x10dc227812d16aa 0x15a427685f50872 0x2ccc30b41018c26 0x4b638487350e4e)) (q (w 0xd9422e81950de6 0xd94096833a825f 0x3d44e1884e825b 0x7e605684ed1696) (w 0x1f7423584e3109d 0xacc056896503f2 0x184c30185690c4e 0x12a45468b4501ea))) (q (q (w 0x4b400984c5098e 0xdec097834f06a6 0x2b41b2837306ee 0x180c2b486270566) (w 0x40443f84b50c26 0x7e62628b44825f 0x4c111c65d0781 0xaae0ca834f03f2)) (q (w 0xaae15584d31689 0x2bac18982250eb5 0x1dd421588a1047a 0x151436b81c51236) (w 0x13d420287b716a2 0x128c009830707ca 0x1aa438680f509b2 0x543e187c7030e))))) (q (q (q (q (w 0xacc27680ad0a5e 0x184c30185690c4e 0x6541a9834f0016 0xd6e18483dc868f) (w 0x45623181150159 0x1fa2151c2490545 0x56c48d86ff042e 0x19442db89d30a8a)) (q (w 0x4c0ba82a316a2 0xd1c08a867d0962 0x65406e834f0556 0x15a427680ad0016) (w 0x4bc08084b50c06 0x2b4151884e81bb 0x187208ac569096a 0xfc25185450fc2))) (q (q (w 0x1b7c354870d148e 0x2b406680150f8e 0x15a4309887f09da 0x1f8c20e8074819b) (w 0x3bc32f84d10ef2 0x61c4b281850e12 0xacc05680cd022a 0x184c30185690c4e)) (q (w 0x374097810110fe 0x3360bc81290cca 0xf6408ac41b001d 0xaae35a800e82b7) (w 0xe9c1d7834f0082 0x1cd40fc856902b6 0x21fc09780dd019a 0x199409481790202)))) (q (q (q (w 0x2d4418489f0819b 0x1f64056877f0cae 0x2d41bd87c90ad2 0x2c8443f845b0672) (w 0x1f7c3d88b690872 0x180c2b486270566 0xaaa06ec4ed0c26 0x151c2fa8b4d069e)) (q (w 0x4062b480dd0c26 0x1041d788cb0229 0x37606e85690202 0x2d5439a85f510fd) (w 0x3765b484ed01ba 0x372080c3550e29 0x4045b4873506f6 0x180c2b486270566))) (q (q (w 0x247a06ec4ed0c26 0x3bc13a8779083a 0x2b40c38965030a 0x180c2b486270566) (w 0x92432a41158c26 0x157c00a852d0d1a 0x13943cd80b5052a 0x2b43e1841b04ea)) (q (w 0x15a431382b309da 0x213a097c6130c06 0x616346815b8492 0x2b408380b51426) (w 0x10e41fd854083f3 0x9d622d84590bea 0x7e605681f90029 0x9245a886510f9d)))))) (q (q (q (q (q (w 0xaae056852d0d1a 0x5b43ba86a102a1 0x267c370864b0a06 0x2d4459a81cf0b4a) (w 0x195c07a84d90a8a 0x10dc354870d148e 0x7e43cc82ab0f8e 0x2d414a80ef0abe)) (q (w 0x13b4206812f04ea 0x184c08a86030c4e 0x2a5442741158ad2 0x54605687c7025f) (w 0x2b40a8812f0029 0x1ce20a8c5a509da 0x1f0c3bc87dd030a 0x104354854502a2))) (q (q (w 0x29b403a83af007e 0xacc27680ad022a 0x184c30185690c4e 0xcfc5aa407581ba) (w 0xacc0808b6900ea 0x184c30185690c4e 0xdec096407589da 0x2da4080807506ee)) (q (w 0xacc0948665019a 0x2b430985690c4e 0x1d60bc84ed0c06 0x118c2dd8a810029) (w 0x9c2b1819d0a86 0x1cd436f833f0676 0x9e27680ad0c26 0x1ffc40980e7103d)))) (q (q (q (w 0x100447180cd8f92 0x11641c2834106ba 0x3c421485f5086e 0x2b41b28027131e) (w 0x1c2013cb6909da 0x13b4309898f0bea 0xcfc03840dd804e 0x13b4309802701ba)) (q (w 0x193c541402796d2 0x204a06ec36100e3 0xa2c40140e78bca 0x213c08382490d1a) (w 0x13b45a5872301e3 0x180c31382b312ca 0x1c8c3e780ad0c26 0x40627680ad1696))) (q (q (w 0x58c0b580f10f9d 0xf842a381dd05d2 0x263422c85f506c2 0x2d2c391810101de) (w 0x3427680ad01ce 0x158c30980270006 0x3742a240e78c06 0x10dc5b18a470f2e)) (q (w 0x9c001861301ce 0xa5454240dd8ac6 0x184c301862708b6 0xd641b540e78a22) (w 0xa5459c40f18b62 0x10e4078411588b2 0x158c06e866d01ce 0xd6408a40dd804e))))) (q (q (q (q (w 0x1dec3e7411591de 0x8bc0b5809d0246 0x41c1508163037e 0x4a456e82e88253) (w 0x12400686130202 0xf5c2fa804f0086 0x17e4228800f07c2 0x1a5c39186030006)) (q (w 0x3345a584690e42 0xe0421c81150682 0x3741b280270706 0x158c05684ed0852) (w 0x204c1a683a28093 0x158c08087c90ffe 0x12422c80b501de 0x2b42148439022a))) (q (q (w 0xe0c1c0836509da 0x24f2024c02701ba 0x204c40f83a312b2 0x402066c7c90ffe) (w 0x13b405680cd0ac6 0x9c06e838306ca 0x3bc05a8b4d0682 0x336301804908b6)) (q (w 0x14442ae80e70a85 0x3740278049019a 0x1512013c613004e 0x199401340498706) (w 0x5e2013c07502f2 0xa3425240758c5e 0x2a044ed89b70442 0x158c30185b30b76)))) (q (q (q (w 0x2d12066c3350a22 0x3761e080cd13fa 0x2594073c2a301bd 0x195c5a880dd168a) (w 0x12d403a85630cba 0x2b401386670cca 0x39a03ac17909da 0x5206ec0ad030e)) (q (w 0x2b406e87c3021a 0x195c5a8856309da 0x37633384b5168a 0x9e421d808b140d) (w 0x25143ea87350436 0x1f24163869d0b62 0x14442b180ad0c26 0x27f42d880cc8117))) (q (q (w 0x195c31380dd0116 0x13b430186130ac6 0x61c1ad408b8cca 0x134404540cd820e) (w 0x9c03a84d3098e 0x196c59c402782f2 0x103c44540758376 0x283c05c8b67076e)) (q (w 0x964196408b9112 0x1b9c188864b1516 0x283c346869510f2 0x22a06ec1870612) (w 0xc2406e828b01f2 0x37c5a2408b830e 0x197401384e908c6 0x3760bc84ed015a))))))) (q (q (q (q (q (q (w 0x2d1432b84eb16a1 0x3fc52040e78cba 0x7a407a88dc8203 0x1dd436b869709ee) (w 0xc240c3864b1352 0x8844a187cf0fce 0x276c0cd81bb051a 0x27f42d285b30b76)) (q (w 0x19941ff80e7050e 0x158c33386270cba 0x2d4427680ad0c26 0xcd428886030cae) (w 0x9c32e80dd09d2 0xb34535402782f2 0xe6c56c81b50fd6 0x1f3a06ec511066a))) (q (q (w 0x56a073c68d0516 0xa1c01380ad0c42 0x5e431282a501ce 0x46c2318499020e) (w 0xa1c27c8027015a 0x189415240e78716 0xa1c0ba80e6822b 0x37412740e7815a)) (q (w 0xadc0cf819d042e 0x3bc30186130ad6 0x46c2318499022a 0xe2c14384f9015a) (w 0x3760738179004e 0x10e413b821d03f9 0x16cc07882e90442 0x144419a89fd0a32)))) (q (q (q (w 0x184c24187af1696 0x9c0bc8603015a 0x11fa073c563050e 0x9dc4a183ff0c82) (w 0x5e419a82210c06 0xe0c02589fd0b66 0x9c056811b0932 0x184c1c5828709f2)) (q (w 0x1d02025c5110ac6 0x56404d877702e2 0xa7204dc667015a 0x17c416b809b0c4a) (w 0xf5c0e280470096 0x2104007882916ea 0xffc2b1838306d6 0x180c13b894305d2))) (q (q (w 0x46c06e80e70932 0xe2c27c8027015a 0x16cc0bc83350442 0x184c288828713fa) (w 0xcec10e80b2808f 0x11c128846d08de 0x88413b894300ea 0x14442b186030c26)) (q (w 0x12641ff8179066a 0x2b408d80dd01ce 0x16cc1c584f9004e 0x2ce2023c28713fa) (w 0x1c0cd853b06be 0x158c0bc8603008e 0x37c1c580dd01ce 0x374056828702f2))))) (q (q (q (q (w 0x8c2003c84f0cba 0x10c19f88b705b2 0x1bac1338adb00a6 0x184c30181d913da) (w 0x2b40c38179056e 0x195c5a885210612 0x11e14380070ad6 0x275419f81db0091)) (q (w 0x136432440498ad6 0xfc09283010d1a 0x76c1c1820b00a6 0x1242d285c10e16) (w 0x3bc07580d90932 0x46c023819f016a 0xe2c27c80270c06 0x61c0bc82b70cba))) (q (q (w 0x2d442908309015a 0xa1c003856b0cae 0xa1c3018804800f 0x77a023c56b02f2) (w 0x195c18d404b801e 0x56a003c667000e 0x2594145868d0ac6 0x41c1438667000e)) (q (w 0xdb44274075815a 0x2b4143885b10f2 0x17ea04dc6670f86 0x1a343da8123016e) (w 0x259450787030136 0x1f0c0568107050e 0x1c3cc87cb0cce 0x136c25c84308137)))) (q (q (q (w 0x12fc066884e8167 0x1e641b380b30136 0x259408380750f86 0xa1c0568667000e) (w 0xd0c04540758b22 0x1e9441e880f0ff2 0x54c5a8408b80ca 0x169405680070116)) (q (w 0x120c32e828713fa 0x1d42318015004e 0x22e1438179015a 0x1f8c11082771285) (w 0x6e42d885b3094e 0x1f6c3fc83411672 0x27f404587a90f36 0x184c03280150a22))) (q (q (w 0x199c00381790c06 0x120c2318287015a 0x1f3a00ac02700ea 0x5600a80758cba) (w 0x17ec2c489f90a01 0x104c1c9873d0e5e 0x2354389888f01f2 0x283c50186ed0fde)) (q (w 0x30c3d2408b868a 0x20bc46f89650116 0xe3c4e187e68117 0x1a3439681230a0a) (w 0x206c083824909c6 0x2d44045853d0906 0x9c02386570cba 0x2b4333800712ca)))))) (q (q (q (q (q (w 0x1e00a856b050e 0x9c00ac4911005 0x11e32e880f000e 0x22e27484891005) (w 0x9c00384430cba 0x120c3fe4007808e 0x1ba454540278922 0x1fec2448806808f)) (q (w 0x6642804027804e 0x5600a808a8137 0x22e0bf84bd07d1 0x902059c2e102f9) (w 0x33602e82d112a2 0x3660d5874d119d 0x24d2062c0c50199 0x267c55840cd85b6))) (q (q (w 0x37607f84eb062e 0x249a06fca3f0ee9 0x1bc405d40e783aa 0x23bc2b4837714ce) (w 0x15a45b089e681d7 0x9fc33382c10742 0x23bc056811b000e 0xe7c2df866c81e3)) (q (w 0x4a613d8610822b 0xebc09680110fd6 0x167407881150eae 0x287416083a114be) (w 0x23bc0758667049a 0x46c30985ff0a22 0x15a4056800704fe 0x206c4b282a281d7)))) (q (q (q (w 0x197c22d84b5168a 0x2d44333865d015a 0x138c42940f18cae 0x45640d8965020e) (w 0x3c405a80db168a 0x1974056836506ee 0x2d4433384410ad2 0x7ec35940f18cae)) (q (w 0xb040788b3d0a8e 0x9fc056811b0cce 0x15a43098627000e 0x4c00280eb06c6) (w 0x117413e87be81e3 0x15a430986271442 0x7ec30e41518882 0xb0440b85691326))) (q (q (w 0x1c13f80ad0236 0x4a407881510cce 0x15a430986270026 0x2cf42df871081e3) (w 0xddc40b41298ad2 0x21aa0a8c0eb0252 0x1dc1aa83b10b7e 0x19741bb837b025a)) (q (w 0x9fc33382c101e2 0x15a43098627000e 0x4b60a880ad0236 0x76c0fd86bd0ce9) (w 0x5440968b4f0a8e 0x46c07886670582 0x189c003827f015a 0x184c50e85690c26))))) (q (q (q (q (w 0x3c4300812881e3 0xddc274412981d6 0x197407886010252 0x4a64ab8b5081e3) (w 0xa1c29e8acd051e 0xddc23a871107f2 0x2b40038613102e 0x17d407585690cba)) (q (w 0x1dd434940eb81e2 0x2a419c86d7148e 0x1e5c50487c5062e 0xa3c2518b510666) (w 0x11d426c8007015a 0x7ec47f412d8c26 0x10141fc8545075e 0x9fc08d812d159a))) (q (q (w 0x189c32e80ad000e 0xddc23a889b0ad2 0x17842fa81a10c26 0x1f9c4de884e825b) (w 0x206c08381518cce 0x3c4075812d168a 0x3ae32e8007015a 0xd941bb8115109d)) (q (w 0x288405a86fb09a2 0x19745a280ad146e 0x4ba078c0eb069e 0x10dc4ea881b0b4a) (w 0x15a405680f10bea 0x3c632e87e7168a 0x15142fa807108e9 0xddc51d81fb1326)))) (q (q (q (w 0x184c31380f109d2 0x1c632e80eb0ad2 0xc24078c64f16a1 0x71407a80530e32) (w 0x226c1bb891d1476 0x18044ea88171326 0x15a403885e10bc6 0x2d143f3818701d6)) (q (w 0x13a2029c0ad0cba 0x14c16082270da2 0x9fc056811b0c26 0x199c2b4865d000e) (w 0xe2c32e80150cca 0x1f9c18480b280a7 0x1c32b866716a2 0x26da038c65d015a))) (q (q (w 0x294c38585bb0162 0x14440db89fd07fe 0x199c160865d0f7a 0x158c313800704fe) (w 0x46c30086130906 0x36c02440b1815a 0x120c3008053131a 0x44c5174049886e)) (q (w 0x184c00280030baa 0x120c30080ad0236 0x1f140784005886e 0x1a343e788610092) (w 0x3d40ba811f1626 0x2d406d870b0472 0x9bc417898d0256 0x14c40187bd000e)))))))) (q (q (q (q (q (q (q (w 0x120c30080ad0cba 0x160588005086e 0x197440786570251 0x1e940028007015a) (w 0x164414380710cba 0x1c0a88b44800b 0x2b400281070cba 0x1e15b8178800b)) (q (w 0x12613783091269 0x108c1a8846715e5 0x2bdc001851e80a7 0xc742f58891065e) (w 0xd4c2ba8497000a 0x134c50d40719462 0x2c61788178815b 0x2ce30a843702e5))) (q (q (w 0x261a075c6d71229 0xdc453940f181be 0x124c1a9871c820f 0x3be0778178822b) (w 0x182c2cc83591591 0x38607081788253 0x25b2095c27902f1 0x182c256412d911e)) (q (w 0x54608889cc825f 0x5e20a9c1af02f1 0xa7c0bc415b8536 0x5b614e817882c7) (w 0x5e2074c0e902f1 0xa640bc41718542 0x3ce13f80f282fb 0x5e206ac0d502f1)))) (q (q (q (w 0xa540bc40e581ca 0x6663048178830b 0x5e20cdc60f02f1 0xabc0bc419d8c1a) (w 0x6860d98178833f 0x5e20d5c27702f1 0x6d40bc41af85d6 0x6d60dc81788367)) (q (w 0x6f20dbc1bb02f1 0x9fc0e141b984fe 0x6f614981788377 0x5e20e1c29702f1) (w 0x22040bc41d585f2 0x77e489817883bb 0x5e20fcc8f702f1 0xbdc0bc41fb8c6e))) (q (q (w 0x86e4a3817883fb 0x5e210ec94902f1 0x24340bc4227918e 0x8c643f8178845f) (w 0x5e211cc58f02f1 0x29640bc424194ae 0x93e4b981788493 0x5e2128ca9702f1)) (q (w 0x9fc53d42678cfa 0x9de37b817884eb 0x5e213cc8c302f1 0x1cac0bc427b8f12) (w 0x80e13f820284fb 0x5e2145c8f302f1 0x2a1c0bc428d916e 0xa4e5808178851f))))) (q (q (q (q (w 0x5e214ac27f0c31 0x9fc51142978786 0xa6e13f85368533 0x5e214ecb6902f1) (w 0x26c40bc429f969a 0xa8e31c81788543 0x2d220cac19502f1 0x9fc3dd42a584fe)) (q (w 0xabe1fe81788557 0x4ea035c06b02f1 0x9fc09f413b84fe 0xace2c68178827f) (w 0x5e215bc6ff02f1 0x9fc28f42b98572 0xb1e19a81788583 0x4520bcc29102f1))) (q (q (w 0x17644aa411584fe 0x14404427f8896 0x12a40a54291901a 0xb364e588008297) (w 0xb4621b848109e9 0x1b9442d86870865 0x8ac33842d78dc2 0x119443c87370d16)) (q (w 0xc34593868d0d2e 0x3ee05b80fa8457 0xb5c42a822b15e1 0x8ae07d87f31072) (w 0x121c05988851065 0x2d4c19d42d7886e 0x210a174c8ad01ae 0xd3c21b8a21113e)))) (q (q (q (w 0x44055801285d7 0xa6c079847d08ee 0x121c2ee85e71412 0x56a008c2eb086e) (w 0x172404e8089046a 0x1eac3ec80450586 0xde410085ed08ee 0x19a42128487064a)) (q (w 0x1b6c0f9847a8113 0x121c0b983250226 0xf2427784b2813b 0x44c19c847d0292) (w 0x3a055c09d0bce 0xde4243847d12c6 0x19a404481908293 0x282417584250a16))) (q (q (w 0x11cc243843708ae 0x115c07980ab0292 0x2742ee86151412 0x2261758437090e) (w 0x4c277801114ed 0x2c14e80a908fa 0x2e04482eb090e 0xce44f481270ea9)) (q (w 0x10dc243832505d2 0x2d4c06b88ad05d6 0xce408881488023 0x2d4c00885dd08ae) (w 0x10dc24388ad01ae 0x102c007401185d6 0xebc0ac85bd0966 0xfc02284250a16)))))) (q (q (q (q (q (w 0x121c1bc814908e6 0x4400582eb086e 0x286c30a87f50bce 0x4400580db090e) (w 0x4400580db013a 0x1fd2005c2eb086e 0xc9422c83550666 0x10dc005845b0bba)) (q (w 0x12ca008c48705d6 0x4c2778a77015e 0x17742ef81730022 0x121c175800b08b6) (w 0x1334421400b886e 0x132c26180130166 0x19a416140118016 0xea410085ae8113))) (q (q (w 0x224150409d88aa 0x22641887d104be 0x20b43e683170a91 0x2743d587930112) (w 0x44c0068003007e 0x199421280110016 0x11f407a8a6505a2 0x121c1b884f1123a)) (q (w 0xb5c21b81730bda 0x27443e83be801b 0x2261b8891d086e 0x169420580450225) (w 0x13c423e8011001a 0x2d4c044400d86e2 0x121c278800d06fe 0x2b0421280110016)))) (q (q (q (w 0x58a005c00b0cca 0x24fa006c5dd0bda 0x1554270401182de 0x34426f89fa808b) (w 0x1b8c37c872f064e 0x15c4291408982f6 0x4e204ec3510b36 0x2a6036848b0222)) (q (w 0xc8c53082c50429 0x2ae18486e90dae 0x1e8407182d300e1 0x2be3d7816b0302) (w 0x2ca415f807d1551 0x23940e281cd0f8e 0x2bc2ba8005102a 0x2be403826f103a))) (q (q (w 0xc7401582370371 0x17a42f58afb1156 0xb840e3881a8167 0x109c405816481a3) (w 0x233437181830efa 0x1f1c0d181b90512 0x44e31d881a81af 0x201c1a985750a4e)) (q (w 0x49c01580d6824f 0xe2c0138005016a 0x15d41a9813b01a2 0x8c57b40d7900e) (w 0x35c1608b5b0006 0x15d41c58027000a 0x29b206bc80706a6 0xf8c007841b06ea))))) (q (q (q (q (w 0x10e40db88ab0e4e 0x289c5ad84590bea 0x201c1a981950aea 0xa7a093c38b004e) (w 0x17ac45581498226 0xe2c01386d10bd2 0x56640383530aea 0x1b6429385f50291)) (q (w 0x9c0938159030a 0x201c1a985750716 0x17d40898456824f 0xe2c01386d90a4e) (w 0x201c1a985750c02 0xa941ec8232804f 0x7fc57b83b1075a 0x44e3138005117a))) (q (q (w 0xec405785091025 0x44c06b87910266 0x189c33387dd01a2 0x2be013880706a6) (w 0xec41d682b51155 0x2c8451081ff0bea 0x189c01380af0276 0x1e42013c80706a6)) (q (w 0x116408980d700e2 0x1f743d7802716b6 0x49c40383530cce 0x15e40d98526804f) (w 0x2be2b882d480e3 0x2062068c7450a69 0x28a06bc81b0cba 0x9bc3d682fb003e)))) (q (q (q (w 0xc345938856803f 0x5b2051c18114e2 0x1b4a089c1d501c2 0x4ac0b640d181a2) (w 0x38e07188e0824f 0x32c44884930ed9 0xf6426b41339462 0x4562b881148277)) (q (w 0x5261ec841b0095 0x45451884390266 0xf6c1fb804a822b 0x182c2bc8895075a) (w 0x10e42fa849306a6 0x4cc51880cb1122 0x5241204115822a 0x28c421c8133022a))) (q (q (w 0xe9c036833a822b 0x1f414c41338762 0xcec3fa833f075a 0xd4c0fc8a310196) (w 0x182c249811516ba 0x172c10141498ae2 0x189a0acca7f057e 0x7e40ac80b3057a)) (q (w 0xf6400784c501c6 0x182c5ae81330836 0x45443880cb1462 0x124c03683ad009e) (w 0x131442183530ae2 0x21c41ec8149001e 0x2d742b881330836 0x28c4249860b022a))))))) (q (q (q (q (q (q (w 0x26da027c0cb06a6 0x2ce26b88230b32 0xd4c30585c51129 0x7fc46b884281c7) (w 0x206208ac5c51676 0x9e3058443004e 0x1fc07185e90229 0x10e42628a270042)) (q (w 0x1094213841b0166 0xd4c1d683a707b2 0x2ca03fc571009e 0x15c41a9889f1646) (w 0x4fc51340e394ca 0x1de1a980770042 0xac1d885c50a4d 0x2a6c2b883530042))) (q (q (w 0x843b188428043 0x6e2010ca9b0196 0x195c3138b3f00a6 0x8c4218af30ae2) (w 0x135c09d8af30762 0x38c01084a308e2 0xd4c305800b06ee 0x210a005c07f0ae2)) (q (w 0x13c3c98021852a 0x88a011c00b1032 0x8c00283890cca 0x135a005c07f0016) (w 0x17d4037809d0f0e 0xa945138a790582 0x182c00580030556 0x2e2b8804f06a6)))) (q (q (q (w 0x17d421d8b1701e5 0x182c005845708b2 0x2e2b8804f06a6 0x2740378a4f001d) (w 0x17d421c8275067a 0x32c22b80ed074a 0x2c2b883530c16 0xcf420d83aa8047)) (q (w 0x32c21d804b04ea 0x13ca015c57106a6 0x148a029c00f0836 0xcfc1d3807f8b8a) (w 0xac51380db0676 0x131c029860b0196 0x15c4005802309a2 0x1dc057402b86a6))) (q (q (w 0x2c01184c70056 0xefa005c57106a6 0x17d402580530526 0x3bc4548a270cbe) (w 0x6542b8860b0196 0x2ca011c3530016 0xcf41d3829f084a 0x32c19d83bb077e)) (q (w 0xd4c00581950ae2 0x108c598402b8046 0x17d4118404b80a6 0x12c01540538526) (w 0x15c4005805306a6 0x141c426852c8057 0x1e8c3c9882502fe 0x20ac011804f004e))))) (q (q (q (q (w 0x103425a8a27016a 0xf142f4804d1662 0x654065857100a6 0xd4c005829f0946) (w 0x149a011c02b0872 0x8c31385c5030a 0x14c1e28b310bd2 0x10e451381950196)) (q (w 0xd4c2b8800b0056 0xf14598807f0c16 0x2c0ca80530056 0x15c41a9860b0196) (w 0x7140e68aec8017 0x2aac0e1863e8047 0x2b1453840278c16 0x8ac18683c70606))) (q (q (w 0x1ba443c8991164e 0x138c28087370e5a 0x1e8c329817f108a 0x1f3401384b509a6) (w 0x148c03885ef0bea 0x182c4218599158e 0xe2c3c6857106a6 0x123c41288390886)) (q (w 0x2c24084911032 0xe2c010878c804f 0x120424888190886 0xbba005c0270016) (w 0x13ac18940218066 0xae3458b56804f 0x9fa019c0750f99 0x148c29283410346)))) (q (q (q (w 0x44409b404b8192 0x104c1ca404d80ce 0xb8402440538686 0xc540e8891480cf) (w 0x1d650b814080e3 0x1de22683cb0891 0x18a42e785930c7d 0x27659b881880ff)) (q (w 0x15342aa88370065 0x3fc18b8864815f 0xcac2e140b382ea 0x153c10f40cb960e) (w 0xe5400c802081c7 0x40c1584019873a 0x10b43d2402181f2 0x14553829081db))) (q (q (w 0x17401540f38a5e 0x1ccc092811f145a 0xd2c0fa402b8d2a 0xe6202ec9e10692) (w 0x45602c803d807a 0x191a099c6a10ee9 0x8340194137933a 0x4fe457851c8277)) (q (w 0x5b20a4c66300d5 0xca0acc5e10bee 0x6cc019416f84d2 0x178c2fc816c82e7) (w 0x5fe095816282eb 0x26420c1c7850ce9 0x9ec3fa4191863e 0x49a0cac48b02be)))))) (q (q (q (q (q (w 0x4443fa412781aa 0x5d423d41b3821e 0x5d6088813d0086 0x5b62ef85f302d9) (w 0xca0e1c5770065 0x82401941c78afa 0x118c52e818283e7 0x9641cb41838916)) (q (w 0x8b419183290606 0x181422f41f5861a 0x7fe3dc870a83f3 0x1e2a100c0b50165) (w 0x15fc01942038cba 0x1c2c1e282028413 0x7fe0ff83bf0776 0x4ba101c19b056d))) (q (q (w 0x122c083412f8772 0x44e0cc8112820f 0x4c2106c6050719 0x154400d41318916) (w 0x7060c581c08037 0xca0bcc19902f1 0x54c019421f857e 0x88e2c0803282a7)) (q (w 0xca118c5730065 0x15b401942338ace 0x67e0cf8032846b 0xca11bc26b0065) (w 0x1e4019424184c6 0x1f603e803280f3 0xca039c0730065 0x684019406f80de)))) (q (q (q (w 0x75e0eb80328343 0xca0ecc1d90065 0x6c401941db83b6 0x1e00380328363) (w 0xca102c2050065 0x81c019420b8416 0x7860f281e08067 0x6e20dfc1e5037d)) (q (w 0x79416141b983ca 0x81e0c3822a83cb 0x14a2045c0c30115 0xeb2061c19d02e6) (w 0xeb2115c48b00fa 0x2aea12fc07d0412 0x8c4061426380b2 0x9a63ba88da8187))) (q (q (w 0x1732135c19b02e1 0x13ac51a42758462 0x14142738ab884f7 0x1d7c422427f8a0e) (w 0x210c4d68653081e 0x1d9425d82df0b9e 0x1143b389691256 0x2094507888f0e76)) (q (w 0x1162aa81a7068a 0xd1404483ef13b9 0x20e40bd872f0aaa 0xbd413189248113) (w 0x12dc04442638aaa 0x222148c2db05be 0x1d92044c2db05be 0x2714389873d0b2e))))) (q (q (q (q (w 0x15541a282910112 0x1614561874f05be 0xecc2098b728113 0xd1435b86f50112) (w 0x98c0e486f90aaa 0x2f416d82df0d56 0x4542c280cf1072 0xd1441c82db04c6)) (q (w 0x161406780bd0aaa 0x7c2044c6f90d56 0x1be43558059007a 0x2ae431a8282807b) (w 0x104c1f3827105ce 0x4841ce83990cee 0x1adc2aa81a7068a 0x161405e80cf0656))) (q (q (w 0xdbc1d9859680b3 0x1b1c39e83870eca 0xd1410882710506 0x151a08ac555034e) (w 0x24ac286854b0b7a 0x2a7c1a286c70e7a 0x35c1b488330c36 0x45413181c506ca)) (q (w 0x2b0c3a786b70dea 0xd140d38555007a 0x2f406786ab0112 0x45650788390b0a) (w 0x1c4c3638b0d1275 0x2ae45b982fb0e7a 0x1adc37a838f022a 0x155401e80590b0a)))) (q (q (q (w 0x1be40448345034e 0x16650788390d56 0x1a1439e88ed0505 0x2ae422387170e26) (w 0xe54029840f05ce 0x22401e86b700b2 0xd1441c8a0f0df2 0x16140678555034e)) (q (w 0x8241d7403d808a 0x34c0ff404580fa 0xe4184805e80a7 0x16649189e88073) (w 0x23ea02fca090535 0x7ea044c3510ae2 0xbc1d640d386ba 0x71429c83650e62))) (q (q (w 0x5f208ac20b0276 0x162090c0e50342 0x10c4f44059886e 0x5cc0b1403f807e) (w 0x66c3e0822f0256 0x4ec0f181f28087 0x58e32e88268257 0x96433b82ff054d)) (q (w 0x72611186d0838b 0x4ea0f1c51103f1 0x75c020822102a6 0x8cc0ec8adc83af) (w 0x7c62cc82ae83b3 0x7ce11881730a4d 0x7fa0ebc1d70409 0x26009800f0012))))))))) (q (q (q (q (q (q (q (q (w 0x18142cf81b10a49 0x2f42228018801f 0x6604980328027 0x1f411583570305) (w 0x25ac0ed8377046a 0x21e0c580868127 0x6b20c1c1ab1285 0x74010811d0d46)) (q (w 0x8634b8678803b 0xab208ec4271105 0x9e4074863d02ea 0x18415d4175890a) (w 0x6c62628008835b 0x10dc24280e9146d 0x5ec3ce41db8336 0x59c053814283f3))) (q (q (w 0x161c41f40a782d2 0x3c54441438b16 0x59e1ef894e801f 0x139c27e81f51571) (w 0x98418c867282d3 0x33613880cc83eb 0xcdc4d484110d7d 0x82e18484e71116)) (q (w 0x3aa06cc34b01b1 0x192c4d48775047e 0x3ae18484e70b56 0x241436b803101cd) (w 0x9841f88737133e 0x27d4207888b04fe 0x3341168ad50ce6 0x39e02482df0612)))) (q (q (q (w 0x1ab40e980d10f4d 0x3a068c26f04c2 0x2d4c11985990a22 0x42608482f2801f) (w 0x28f436941d38fe6 0xc603880310076 0x9bc06c834503a6 0xaa40fb86ce8077)) (q (w 0xc2413783450076 0x20b4582800e8077 0x1d4406888330076 0x8f407587010e06) (w 0x12406682df01ce 0x12ec32e87f31072 0x3e18484b5096e 0x21a4207873704fd))) (q (q (w 0xb6c16f822d0ce6 0x4c27d89a68077 0x1b5c21586fd0eea 0x1c40e880310da6) (w 0xec0758ab90d6e 0x2f422280350502 0x19743f98839001e 0x3e18484b70976)) (q (w 0x12aa009c2610415 0x1eca018c3770c36 0x20cc4af8031081a 0x19cc4fa83e50026) (w 0x1fcc41c84f915aa 0x1f4184864104de 0x12bc23a403185be 0x262c014843d02c2))))) (q (q (q (q (w 0x257c12f873113ca 0x82430d83770126 0x344419407180fa 0xb7c16d80710062) (w 0x2344400803505b2 0x255c3c9817b001e 0x19743f9844308c6 0x2b9c25a84b70976)) (q (w 0x8c456b400f8cba 0xa2441683410346 0x23340648ab5050a 0x11a018c3230dc6) (w 0x1414030873704ba 0x27d420786c10592 0xb7c56a86730bb6 0x20e418780cd0062))) (q (q (w 0x29a018c0c90fe6 0x26a43ba82430d42 0x11e10785a903ea 0x222a030c69b09d6) (w 0x1c6273840f0b4e 0xfca049c5f30395 0x1cdc3a3877513a2 0x21e44288aae814f)) (q (w 0x155c397872d111e 0x27d420780130a0a 0x8b456a86730e96 0x20e402480cd05be) (w 0x336184826f0fe6 0x2f401a82810075 0xee3f98839019a 0x3364b888a30d11)))) (q (q (q (w 0x15040ff81451169 0x15342048403011e 0x21411081bb0032 0x62c04180a1013e) (w 0x105c3c0823700f2 0x145430d80cd081a 0x13ac02385571066 0x15340a6831f0636)) (q (w 0x1d24109823d0612 0x211407587010eb2 0x665a988390fe6 0x20b4582818910e9) (w 0xbb43d3854f0c52 0x62023cb53047a 0x3ac1768ab90d36 0x12dc3c9803b047a))) (q (q (w 0x5ec3f988390976 0x12d40078653108a 0x3142ab401996a6 0x2ae438082ef0e92) (w 0x3e408180eb008e 0xc2400c88670062 0x12dc1378653108a 0x5ec3f988390976)) (q (w 0x156200cc4b5001e 0x8b4339874b0026 0x1fcc41c84bb096e 0xd416d82df04de) (w 0x156427583368027 0x4c07587010e92 0x12dc329826f108a 0x5ec3f988390976)))))) (q (q (q (q (q (w 0x284a007c019001e 0x1974007401393ee 0x1374250830a801f 0x2940d6401984de) (w 0x2cc344890305be 0xc60c384eb006a 0x1ca4282822d1259 0x1304273840f01d6)) (q (w 0xc201dc3090d72 0x104c0788689048a 0x53400c803b07a2 0x21140c387f31072) (w 0x29343c988010ca6 0xea018c00f101a 0x1d6a01dc7f31072 0xb7c16d8047848a))) (q (q (w 0xc3c01a86891116 0x1714264407989d6 0x1241d782d91316 0xe9405a8aa3117e) (w 0x120428d80ad0412 0x1265a98653108a 0xd43af86291091 0x21142a7882d0b32)) (q (w 0xecc20980790ca6 0x1240188801108a 0x29343c981870ca6 0x12d400788b3101a) (w 0xc400c803a8063 0x194c42280491002 0x61c459814d096a 0x3c4068a4d0f26)))) (q (q (q (w 0xac373400f8cba 0x9d200cc1810282 0x24e4422402b8b32 0x3c018c7a30ca6) (w 0xee421800f8cba 0x12625a82010665 0x1c455c80610ce5 0xd418782df05b6)) (q (w 0x534030c4bb096e 0x61c02480ed101e 0x1441a883d0fee 0x182024c84f1006) (w 0x3b4407814d02f6 0x213c0248b770b46 0x20f43fb81c71006 0xca024c005106a))) (q (q (w 0x73c2e586c31252 0xfc52380f5075e 0x36c45f81ff13d2 0x213c13780670f4a) (w 0xccc50584d9016a 0x71c30a8437148a 0x31c5a981870912 0x188a019c4b50092)) (q (w 0x1dc408b811504a6 0xb7c16d826115d6 0x12dc25d850f006a 0x1f4407882f109e) (w 0x2ddc3ca81c91372 0x20d402484890066 0x1430a81c70fee 0x1e2a007c00f0076))))) (q (q (q (q (w 0xbea019c3ff025e 0x1a2201dc1a70bae 0x130420787050cee 0x11c344403f8d72) (w 0xc3c1d984131116 0x188c1238a748093 0x11c0784061861e 0x20b42aa804780c2)) (q (w 0xd416d82df1002 0x194c4198033108a 0x12401f83b5093e 0x20e401a82df05b6) (w 0x211422181870fe6 0x200442184d90ca6 0xcc4164061801e 0x73c59240338aaa))) (q (q (w 0x2d4033c0f504de 0x2c28d89cd105a 0x1364329884500c2 0x20cc421800f096a) (w 0x127c019804680c3 0xb6c024803f076a 0x2114275803505be 0x61c3f9883913be)) (q (w 0x18438688010886 0x240a019c00f1066 0xfe01f83cd07a2 0x3dc37486970195) (w 0x236c09b877501fa 0x1c401f862b0942 0x61c01a830f05b6 0xfe275855300ca)))) (q (q (q (w 0x3c40089df108a 0xcc22187f31072 0x143c1a083d2808f 0x20b405a84570aa2) (w 0x11c005851b0902 0x10dc00784b50066 0x20b2019c8430c0e 0x2b4c35781a3163e)) (q (w 0xb840c3880100ca 0x17c4e640478182 0x46c023851b0902 0x11e0a68607086e) (w 0x1b9c42280a70145 0x49434a86970ca6 0x20e440080650aa6 0xea024c1870fe6))) (q (q (w 0x120441684570682 0x11c41980490016 0x12fc25c82e10182 0x12d421b86070066) (w 0x12a019c843001e 0x223c288855b0b32 0x1a3c4168b05119a 0x61c40082cd0d96)) (q (w 0x23643b540478192 0x37c4288967119e 0xc3c0648187034e 0x93426480088093) (w 0x20b43a18b050b32 0x27c43c084270092 0x32401a830f05b2 0x21142b283770c36))))))) (q (q (q (q (q (q (w 0x13ac41980470ca6 0x12f43d18653108a 0x3c4218033101a 0x1dd401083c6808f) (w 0x9843118aeb04aa 0x61c01a82df05b6 0x20e40078653108a 0x12ec25b88430fe6)) (q (w 0x860238033101a 0x20344218a4d0061 0xf2019c0210f26 0xf640084f908c6) (w 0x1e042d2825b0c45 0xb640438b2b02ca 0xbc01a835f0372 0x194c2cc8ac9108a))) (q (q (w 0x2c142888b1f0ab6 0x110c421803d105a 0x2acc289403d816a 0x114c23d81ff01ea) (w 0x122c1bb8a5d0c36 0x13ac18782d916de 0x21142b2817b006a 0x3c25a803d0ca6)) (q (w 0x1e8c01087931086 0x2baa01ec033097a 0x1dbc59581650b4a 0xbc362835f0372) (w 0x2b240d188450682 0x2c7c2ad86530b32 0x16144168b050a22 0x110c421800f1002)))) (q (q (q (w 0x2ada023c03d0066 0x15945b7404980ce 0x20b41ab81e28097 0x12c55b80490366) (w 0x211401a84eb05b2 0x12d401e80470ca6 0x843c98843001e 0x62c43740219066)) (q (w 0x2bac4cc8774807b 0xc3c16f82db04c2 0x194c42287f3006a 0x12ec25b8843001e) (w 0x20d2010c0210066 0xce01080050cba 0x192c13082590641 0x1b843ba81690626))) (q (q (w 0xc2449388610dae 0x92c0f04047839a 0x197401c87948093 0x3c0108033109e) (w 0x12e534853c8073 0xe601084b50072 0x1e54005803f1005 0x1fdc41e880f105e)) (q (w 0xcc427814d0cba 0x12c01c800f0042 0x16201cc021096a 0x282c00582ab0536) (w 0x20bc21b84830666 0x1854002865d101e 0x15bc15e85a2807f 0xfc32e880f105e))))) (q (q (q (q (w 0xd0405a83d2807f 0x143c2a887970666 0x1e7c170801a8097 0x6e328804b1022) (w 0xccc1a080b50075 0x6c40787690f2e 0x3c25a8039007e 0x211a00dc0330042)) (q (w 0x12ec25b8657008e 0x6c32e883d141e 0x3e00780210066 0x25d40ff401b850e) (w 0x8603e88e902be 0x3c019cae51049 0x1a44166400f8036 0x2934421401b864e))) (q (q (w 0x197400785c68073 0x210c00789908077 0x12bc3c5400f8076 0x9ea01dca2f08f2) (w 0x20943f28af1001e 0x88201fc7930c9a 0x2d4c0fe404796a6 0x17e5a983be8097)) (q (w 0x7a2030cb530ddd 0x2d4c544406796a6 0x20e5a9813080f3 0x22fa042cb530381) (w 0x2d4c0eb408f96a6 0x210c330803e8143 0x18c4254863e807f 0x25fc4eb86d48147)))) (q (q (q (w 0xc442140ad862e 0x212018c03315c6 0x19ca019c725087e 0x174439785a9025a) (w 0x26c16f82db00e2 0xc3c08c88890a02 0x2160bd84eb006a 0xe60188039007d)) (q (w 0x11201fc5990991 0x116245841b06e2 0x95a059c10b0211 0x73c28186e1082a) (w 0x13ac184817b133e 0x20b4582803e8183 0x236c3f881f4807f 0x1b9c2d388790e66))) (q (q (w 0x96c0bb86230dc2 0x31618784eb02f6 0x290a063c4eb16d5 0x42c37486a10d32) (w 0xb6c39b80cf017a 0x14044c2899f05be 0x211427580351112 0xc1c0bd88390fe6)) (q (w 0x5340078039101a 0x20944ef8ae30062 0x106c388403195ca 0xe62b283b90e86) (w 0x28ba05ec317018d 0x50202fc05f0222 0x148401840c785c2 0x2d1413d88468193)))))) (q (q (q (q (q (w 0x20f404240cb8cba 0x23f2042c80f108e 0x3c01880c90196 0x200a064c0310cae) (w 0x19744758835010a 0x1854002821f038e 0x2b2042c521141e 0x1974423883502f6)) (q (w 0xa1c0428521000a 0x9a406040858cae 0x14a056c3090156 0x2cc460813d002e) (w 0xcdc1e380ad01ea 0x27ac3c182df05b6 0x5ec010818b006a 0x211c41e8b41029a))) (q (q (w 0x1441a826f141e 0x1974246807d043e 0x5e29080850af6 0xec404183571191) (w 0x1e9403d842713fe 0x2db4063882f0f06 0x1a0c3a286e1003e 0x1b4c43088cd0e76)) (q (w 0x211c0e689270d9e 0x19742468005106a 0x5c29080850af6 0x32432b865d168a) (w 0x1182007c00f0062 0x3c04e40178bbe 0x105c12d8688803f 0x7e4ef801e8043)))) (q (q (q (w 0x3c06b89110cba 0x1c02007c01f0cae 0x28b434589f5031a 0xffc094401f8302) (w 0xd626781b08063 0x140405a84b50a35 0x2ec1b14053823e 0x12ac5418405020e)) (q (w 0xc088815100ce 0x19e1bb861b0916 0x1f04021800d00bd 0x121402780e902e6) (w 0x3600780d3086e 0x114c1be8a3903fd 0x1f5c52140438c36 0x1e0421085cd04a6))) (q (q (w 0x9ac06281a3086a 0x228416c82e305ba 0x154c0e6883909d6 0x283c00781811002) (w 0x17b43f28833086e 0x21140d98a2f1606 0x1664329865d0f46 0x13c0a480e9033a)) (q (w 0x10c00684b5149a 0x10dc0698279006a 0x5d2006c00f090a 0x10e00788bb0c2a) (w 0x10c128800d1049 0x36007806b001e 0x10e00781d51455 0x1cdc3ad86e90619))))) (q (q (q (q (w 0x14041f282e305ba 0x12d401a892f0136 0x1c8c06b404f8302 0x36007806b001a) (w 0xd64023800f0305 0xb1c1ff81d90186 0x3c0ce861b0a22 0xae40bf81fe80bf)) (q (w 0xa5c102813b0082 0x5cc0ce823102de 0x1063f3800f033e 0x3c31f845504d5) (w 0xc40bc8b1e80d7 0xc600785990c36 0x5e26980170085 0x20e00780070385))) (q (q (w 0x73440180650e3d 0x20d424186150106 0x210c0068795000a 0x210c57487e70016) (w 0x1854041408585fa 0x343c986bb0137 0x28b41c8409d88c6 0x21e4343873311b6)) (q (w 0x1b9437380b7017e 0xb6453880190dc2 0x1c4021806b0f46 0x253c41985ef0bee) (w 0x1664118805f03e6 0x20e43f281870612 0x28645078173033a 0x26a00cc00f0016)))) (q (q (q (w 0x6442240438906 0x21404e80430ca6 0x10c57780850cc6 0x19743c94019810a) (w 0x256a021c085001a 0x10c3f2818700ca 0xc44198653108a 0x640058801010a)) (q (w 0x21432e808515de 0x640c880848033 0x14c458f88328033 0x1e4c577800f02e6) (w 0x210c00c8819001a 0x5a018c7e515e2 0x1fb200bc00f01de 0xf1c59786a70c5a))) (q (q (w 0x2c9c186812510b2 0x26ec39b86e90d2e 0x138c082820701f6 0x61c03287f31072) (w 0x166400b87a315ce 0x13e424d800b1002 0x206400687930016 0xc43f288430032)) (q (w 0x210c0c8884315de 0x20d42988ae8802f 0x16440208b45000a 0x5c00687950032) (w 0x2c54788028063 0x20d400c85910062 0x343ca8b45000a 0x197400b400b802e)))))))) (q (q (q (q (q (w 0x1f043c9400b8016 0x10340a3400d801e 0x354015878f04fa 0x28410281ff0472) (w 0x6bc05a802d0482 0x86c10e83410096 0x2c2cc894f03e6 0x5e007823102e6)) (q (w 0x660ff80730255 0x3c00680170565 0xa4c03381fe801b 0x3c2b8851114ba) (w 0xae00782b2802f 0xb60c0801f0609 0x6f4018c3f5008d 0x7c458f82c70b66))) (q (q (w 0x1664005819d041a 0x9240474041801e 0xd5c0d9803b08f6 0x2bcc56385e90bea) (w 0xee007848b1216 0x21e447884eb12cd 0x1e045b686e110c2 0x6cc184803d0087)) (q (w 0x17e007803b036e 0x18421f80a304cd 0x109c04483af011e 0x122c2cc819d00f6) (w 0x6cc021800f0ae2 0xec0db8185037a 0x13e400b8833039a 0x10e00788450612)))) (q (q (q (w 0x943c0818b0131 0x2dd41af86fd15fa 0x13544f186d30682 0x23c44a7852b0b92) (w 0x5c413685f70126 0x16640ce80e103aa 0x96007800b1002 0x1862e98a490e6d)) (q (w 0x19fa035c1190022 0xb4380872f0686 0x60444484bd060a 0x12f403540738612) (w 0x2c40680250f46 0x964008553039a 0x10840198135013d 0x2413280910bce))) (q (q (w 0x62c04380790c7e 0x46403085008013 0x843c08009096a 0x734400817b09d6) (w 0x67428a803f1066 0x6f40c281b50b32 0x20cc01281b70366 0x2600788450082)) (q (w 0x5541a1841307a9 0xb7438085950e5e 0x2c9c016830d00e6 0x222425e8141060a) (w 0x712010c3090302 0x243c39981ef003e 0x1b8437286e710c2 0x1e8c0c080710042))))) (q (q (q (q (w 0x154c01281a30012 0x1044008833039a 0x20e442283090086 0x2c28a802b101a) (w 0x2a92004c00d141e 0x7e031825b006e 0x3c00486530565 0x16cc02580308013)) (q (w 0x2114070805e8043 0x194c00b8833039a 0x23a012c00f09f2 0x109c16c83af024e) (w 0x13ac0c988a100f6 0x5ac245831f09f2 0x6540e68025001e 0x211400b81b71066))) (q (q (w 0x67415986530076 0x5e007857109f2 0x7c3c0818b0099 0x83441981cd0aa6) (w 0x6dc04981ff096a 0xa2c0ea8113051e 0x1664005880101c2 0x734035401f801e)) (q (w 0x203425e8653108a 0x7e00f87a30016 0x8340f882c70041 0xac2cc801f1066) (w 0x2c0ce8009002e 0x1e4c40c800f001a 0x1e4c0a487e48013 0x2032004c00f0012)))) (q (q (q (w 0x26004800b083e 0x228a006c06902b9 0xb2c18881cd0c86 0x23141918677038a) (w 0x1d640c383090286 0xa340ef81fe802f 0x53a00fc00f0162 0x7540b340219302)) (q (w 0x67425a88430b32 0x96007823102e6 0x4ec00f806f1541 0x5bc0cf817d0436) (w 0x5cc005819d0162 0x211200fc00f0462 0xb6421865304f6 0x7e012801f0fca))) (q (q (w 0x1962006c98b0019 0x9643ae84d910f2 0x6c0328a510d1a 0x34400849d059a) (w 0x1e0411e8265011a 0x6d40ff89f100f2 0xa8c0ad824f016a 0x132431f80930612)) (q (w 0x16640ea828f108a 0x107c42188190ca6 0x46c27c819d096a 0x53441c800b101a) (w 0x6c00f030e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,2040039),(3,136901613223976),(4,136354810568728),(5,1876181),(6,5030604613859987386117204461559833),(7,53),(8,1585336894333091869),(9,29318849481628409024135188),(10,138555176984648),(11,67133762539213359679774424440383021081),(12,574473698252184782317181517864),(14,49183545462248624122910700248628387861),(15,9150616471192778113049),(16,3925312292295985732678952128024284103402848281),(17,9150657044827888492583),(19,210015244525627),(21,2064408),(22,1116946040076378137),(26,139103053717710),(28,74357461274955829695029446),(30,64987179102553213584441489),(34,968387732828266536),(35,12483674284),(36,126455716831273),(39,344402479567840996504895849179025445822493),(40,64987179143083960426365063),(41,479164100736515836935464333785378494554134),(44,609136020532996767301737037958),(45,10330559509787341668357),(46,95042366040471626455577920363799373042387781631025172),(51,76775312950215533927800967),(56,38387195238936259928244256),(58,314466089565865017625303818265),(59,56497869158019043824793587025449263124),(62,110511187370024),(63,7221164290312465483973489165377604),(64,70126220951342273258922161),(65,1121531562515169320),(69,7140250064340820585500926894383129),(71,968384434159108228),(74,31132238211055851418157078),(82,423374100778622995),(83,130568674459805665699946528),(84,7933005263191407755399),(85,8782597827190084283866013818388502),(87,69823804979414295523401801),(89,218257487486980),(92,123622995615123215392964633),(94,4685909894468984897558),(106,84122639949876),(107,1753174),(110,69825498578969),(112,86321931657268),(113,13134568225872584286281),(114,84122639835188),(116,117108257234996),(121,1040448072624906333),(128,153935990169608),(134,1040471),(137,9334881261495541506100),(140,572024229395660865),(142,8560329699926144655505),(144,6936804518167793008680),(153,3137823),(157,8560118009300698333224),(159,59155777881102251270967504273886707748),(165,121508518396059),(169,95118829191208),(172,1022420481855356980),(177,16711942240),(182,1130506872912248884),(184,9002857882567748780084),(186,76473634857100590621859892),(199,871594416375427377095636434969),(203,1585388571379613728),(204,16980549684),(205,16443416628),(208,90718635196456),(210,16711680064),(212,107598235323386772274356229),(213,12550823988),(217,1117010915356762244),(223,1026915284114505769),(226,122112945239820544485171238),(227,16712015912),(231,1860056471401144342),(234,139100905775156),(236,1108012517094187048),(237,968391031631585332),(238,2007092),(240,126455515504681),(242,1116998273120534569),(245,12986944723789791100945),(252,105563586043937),(253,968391031027605556),(255,9798992004),(257,959370085729984564),(260,15638011944),(266,32038784983802034472189980),(270,1022418281489924148),(275,8458230325791942949723785084305460),(276,13134550210374361653293),(292,968358592548855860),(313,93695662009124756369096708),(315,968391031362986036),(316,990910129816936500),(317,572010485164548121),(325,9334881253798960111668),(327,1139511871331786804),(342,534855084593248318369779728436),(390,11806488200064071442464),(392,210015244632123),(405,1823994134176776196),(408,262470492295739760873408970758),(447,8191327264457945718919),(459,1842030525603495980),(483,1783483730447679532),(487,200118431785009),(524,262470492148165809933201719312),(527,712789),(533,2398355979149968146454),(535,1751958533056086060),(597,628947897159993720095716720790),(639,12987079838376689000521),(656,2039872),(665,16710533144),(670,16711843924),(705,9150634525732254580777),(712,16711860310),(721,1121523864994226360),(726,1648378493358686254),(793,1288081174836748302),(823,16711745608),(825,262470492037476332793191841836),(829,17614157431096058850378155918396276740),(835,3449113),(842,3514649),(850,8412152194057900466201),(854,1396172513696170031),(856,3547433),(875,3547447),(884,3547457),(896,14942340130748496445506),(908,2287567419519688425480),(909,292754868647698440),(921,3514721),(925,3416421),(943,572024229395562561),(944,4422080338314117699579800034803847),(992,101715093651496),(1015,27808430103891370167140360),(1063,2039934),(1072,3383607),(1073,2547993),(1081,1116978479696093205),(1084,3383679),(1092,4685909893919564873760),(1094,1720444884831944769),(1095,3416405),(1104,4685896368825353682976),(1112,16712114228),(1133,1720444883154198590),(1144,1396185707835703334),(1152,1441221706257014832),(1163,38387896215219308503482400),(1168,9335025395928627650713),(1175,29319919527907518889558048),(1189,572008833883791398),(1198,1860056471401144358),(1199,8523368657784785150088),(1200,1396172513494769689),(1203,1720444882952634419),(1214,170428463259667),(1222,604183655912936430039030988932),(1226,1720545490481061935),(1231,1589840493758890006),(1232,9076798001594171441305),(1233,200118431744049),(1237,13023815693936053395461),(1239,4021795576570601553969),(1244,1121522215726686392),(1251,38386973864499874327928857),(1266,574473094970082794893888102536),(1269,139654888955999),(1274,122408425186410819356295234),(1286,3579051193653321211926),(1287,67),(1295,8781695141208057897161),(1317,14314894102872073764880),(1322,175926223011865),(1326,1040449724912705683),(1338,2109610781212689651809977171755033),(1372,123314344747336099095494722),(1374,12986944723789791436832),(1384,15385039471619370270793),(1393,2031680),(1394,2031841),(1397,1720444884026662977),(1400,2031742),(1407,1117003218775326857),(1412,15638257736),(1420,14905446628856040898589),(1427,11806208965891655467037),(1441,1261025489527685125),(1442,16913473632),(1448,2080894),(1462,11806488217657465446417),(1464,574474001627504458328219648134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x218443c86e7002d 0x844fa868d0d2a 0x61c28084ff157a 0x794006802c802f) (w 0x2408d801f063e 0x12f413d400d95c6 0x2b8c578800b101a 0x26004800d0f46)) (q (w 0x36004800f0a65 0x19ea005c00b0a79 0x1540f686d7014e 0x254009805b0976) (w 0x9ec38d89610d1a 0x20f44f5895d01fe 0xc240c38889039a 0x195c0038835108e))) (q (q (w 0x164429089b90cba 0x3c002800b083e 0x4e0068009141e 0x267c0e7868d031d) (w 0x20f44f5801b81fe 0x213c00a801f8612 0x185432b80830cba 0x96005841f0b22)) (q (w 0x1c0405c88630389 0xb60c384bb1572 0x1fbc39b86b10039 0x40c198802d002e) (w 0x1c438c8a7501f2 0x20d441e81cd0aa6 0xc240c3888900ca 0x1428a865d001e)))) (q (q (q (w 0x94005884f0cde 0x283c0098667034a 0x82002c009001a 0x1b9c3438733157a) (w 0x5c2004c1870dca 0x3c06a400b801e 0x4e00780e4801b 0x22c200bc00f05c9)) (q (w 0x3c0cc401d801e 0x96007819a8043 0x752016c00f0355 0x3c0ee4031801e) (w 0xde00781fa8067 0x89a01dc00f0439 0x3c10a403f801e 0x600780008083))) (q (q (w 0x922021c00f0d49 0x3c13b404b801e 0x1560078278809b 0xa3a02dc00f0515) (w 0x3c156405f801e 0x18e007820280c3 0x3a2032c00f01c1 0x3c0894069801e)) (q (w 0x1e007800680d7 0x562037c00f0f81 0x3c0b64071801e 0x1e600781a080e7) (w 0x48203dc00f02a5 0x3c0ba4083801e 0x3e00781da810b 0x58a043c0b304e5))))) (q (q (q (q (w 0x160028825000a 0x14044c66515c9 0x2361298094800b 0x1c3c39680770a0d) (w 0x85c3b040778d1a 0x1440c981e10092 0x18a024c0a900da 0x52c10c82cf037e)) (q (w 0x12e00280550096 0x4441bf84070091 0x13420d804b03fe 0x2a007c00f00d2) (w 0xc02c85ed0c7a 0x3c4c68037005e 0x10dc02a84c5006a 0xe002802500d2))) (q (q (w 0x11a024c40d0179 0x18ec2e6823b0b6a 0x2c016808d0c7a 0x12d418380490c7a) (w 0x3d4002852f0b06 0x263401780290006 0x1bc2628035001e 0x940348055006e)) (q (w 0x14297843703f2 0x263431e8082801f 0x1a421b8025008a 0x960028055006a) (w 0xc088863d00c1 0xe0348055004a 0x15432084d30cd5 0x121400787e4804b)))) (q (q (q (w 0xc1c02787a2801f 0x186c4d084d900de 0x20cc02a803506fa 0x94015800f0fca) (w 0x186c042400f8f26 0x121401589210006 0x35c0078793086e 0x159408e4003904a)) (q (w 0xe001880c801f 0x29440080570001 0x2d0c08f805302ae 0x1a3452a827b0202) (w 0x13ac4cf81cf0dc2 0x61c421830901fe 0x1f9440c880d141e 0x2792000c8250006))) (q (q (w 0x4f40068013011e 0x14245820900fa 0x1cc0d1813e8007 0x194018805b007e) (w 0x257a006c0210e76 0x6409d803b0102 0x43c0d9801300f2 0x1f400182090222)) (q (w 0x8a2001c48b00de 0x23c402086cf0e76 0x4e0e685a91142 0x2bfc5b885f70015) (w 0x2c2452e8067143e 0x16942e780131066 0x2bac013888d12ce 0xc2441688390c82)))))) (q (q (q (q (q (w 0x53441284eb0716 0x2e002803300ca 0x1e0405580f50079 0x24045b6830d04b2) (w 0xc400587750dd2 0x53441288390056 0x1e4c001879300ca 0xf3c28b400b8886)) (q (w 0xd243a985031202 0xe5c39d87330dc2 0x1b3c36a88610e02 0x22844788b1905c6) (w 0x13ac0e685a90b4e 0x3d42154013897a 0x8c4f2825b0272 0xddc3c0819315fe))) (q (q (w 0x20cc584800f14ba 0x259c2d285cf0026 0x236c5758027111a 0xc244168839141e) (w 0x110c001848b0716 0x143d1882509d6 0x20cc28781a88027 0x1e041e3800f010e)) (q (w 0x2db41868b2705ba 0x1ba436b873b0646 0x1e8c00987750ede 0x20b441c8a0f0016) (w 0x1e4c00188250612 0x73a005c0050886 0x2db425586e101ea 0xddc3c084eb0072)))) (q (q (q (w 0x1544419861b001e 0x20b422180030016 0x1e4c0bd848b0c82 0x102001c005104a) (w 0x24041918027044a 0x1b8c367876f0d5a 0xac035800d04da 0x5340bd83450612)) (q (w 0xb40ec80468017 0x16c035807100f6 0x20cc30d802b0062 0x20b441c80650016) (w 0x2e002879300de 0x24bc39782d9007d 0x2c3d184bd0a02 0xd14184817b09d6))) (q (q (w 0x143c9806f105a 0x26bc39d851c8017 0x1d7c3b781e7081e 0x10431680271296) (w 0x2404191830d04b2 0x1fa006c4eb0612 0x1cec399888d032e 0x1b8437186e710f2)) (q (w 0xac0108031001a 0x20b441c8a0f029a 0x2b42006c00509d6 0x464007c72f0ba2) (w 0x343d184bd0022 0xc24444882d068a 0x3c280400d800a 0x34005400f922e))))) (q (q (q (q (w 0x2bc0ff400b82f6 0xc402f808300e2 0xac032855500de 0x20b42a788330f26) (w 0x13ac007400d800a 0x343d180f30302 0x110c005854f1066 0x2004002882d0612)) (q (w 0xe41280010006 0x48a005c1330c65 0x1a342828327012e 0xc240e7899f0dc2) (w 0x2c325400d830e 0x3420c83eb07da 0x20e418480ff01ba 0x222450784bb09d6))) (q (q (w 0x209413d8309030e 0x20e4184801a8017 0xc4407185ac801b 0x5c39d88790426) (w 0x268c112868f0d1a 0x1d6419383230172 0x2455c86dd0ea2 0x12ec00684e713ea)) (q (w 0x61c184882d1072 0x283c13d8005029a 0x7aa004c8250016 0x2c64339832b1356) (w 0x2e25e818705ba 0x271c0c3805d00e9 0xd24506400d8612 0xb7400586730206)))) (q (q (q (w 0x1ccc045400b85c6 0x1b94373888f0d0e 0x2c525400f8dc6 0x3c1938995085e) (w 0x25f400682dd05c6 0x139c03b886110f2 0x1e8c43984bd138e 0x10c0c388890012)) (q (w 0x209418480030236 0x283c0008839105a 0x198c40c87e5000a 0x7c3f340019086) (w 0x4320880f002a 0x185431385a3141e 0xac00e81c7000e 0x164400040038002))) (q (w 0x19740008b450006 0x199c00040038002 0x10c01540038006 0x432e8003000a) (w 0xc0b180008007 0x2bc4000c089021a 0x195c0008b508007 0x6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h62 h64 h91 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713900 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4111 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1031,(R u101 Z1996 101),(R u121 Z2975 121)⟩,⟨Z190,Z1305,Z2251,Z3333⟩,⟨(R u15 Z519 15),(R u15 Z1556 15),(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨Z793,Z1810,Z2693,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4134,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2047 120),(R u128 Z3095 128)⟩,⟨Z405,Z1339,(R u37 Z2285 37),Z3467⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),Z2586,Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),Z1848,Z2798,Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u121 Z2109 121),Z3211⟩,⟨Z471,(R Z1441 u91 91),(R Z2354 u62 62),Z3546⟩,⟨Z617,Z1712,Z2641,Z3784⟩,⟨Z933,(R u101 Z1895 101),(R u128 (R u120 Z2894 120) 128),Z4017⟩⟩,⟨⟨Z159,Z1213,Z2169,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z497,Z1512,Z2387,Z3614⟩,⟨Z722,Z1761,Z2677,Z3854⟩,⟨(R Z984 u91 91),(R u101 Z1938 101),(R u121 Z2932 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4117,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u101 Z2000 101),(R u121 Z2979 121)⟩,⟨(R Z298 u69 69),(R (R Z1314 u28 28) u58 58),Z2257,Z3388⟩,⟨(R u27 (R u15 Z524 15) 27),(R u27 Z1560 27),(R u128 Z2475 128),Z3670⟩,⟨Z797,Z1817,(R u37 (R u21 Z2719 21) 37),Z3925⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),Z2064,Z3105⟩,⟨(R u65 Z434 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2311 101),Z3508⟩,⟨Z594,(R (R Z1632 u28 28) u64 64),Z2591,Z3749⟩,⟨Z899,Z1866,Z2824,Z3988⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R Z3235 u64 64)⟩,⟨Z475,(R u21 Z1455 21),Z2365,Z3569⟩,⟨(R (R Z665 u69 69) u79 79),Z1729,Z2645,Z3799⟩,⟨Z943,(R u101 (R Z1904 u69 69) 101),(R u128 (R u120 Z2903 120) 128),Z4025⟩⟩,⟨⟨Z174,(R u120 Z1226 120),(R (R Z2194 u44 44) u59 59),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z501,Z1532,(R u15 Z2391 15),Z3619⟩,⟨(R u15 Z749 15),Z1771,Z2681,Z3875⟩,⟨Z995,(R u37 Z1960 37),(R u121 Z2936 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1046 21),Z2020,(R u121 Z3026 121)⟩,⟨Z336,Z1319,Z2263,Z3434⟩,⟨Z547,(R u27 Z1566 27),(R u121 Z2516 121),Z3708⟩,⟨(R Z824 u79 79),Z1830,(R u101 (R u85 Z2746 85) 101),Z3930⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4147,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨(R u65 Z446 65),Z1432,(R u101 Z2320 101),Z3515⟩,⟨Z602,(R u37 (R u1 Z1666 1) 37),Z2613,Z3760⟩,⟨Z922,Z1870,(R u120 Z2838 120),Z4000⟩⟩,⟨⟨Z139,(R u85 Z1168 85),Z2152,(R u128 Z3291 128)⟩,⟨Z484,(R u85 Z1482 85),Z2373,Z3575⟩,⟨Z681,Z1750,Z2651,Z3816⟩,⟨(R u27 Z953 27),(R u37 Z1910 37),(R u57 Z2924 57),Z4033⟩⟩,⟨⟨Z178,(R u57 Z1242 57),Z2213,Z3319⟩,⟨Z505,Z1538,Z2413,Z3645⟩,⟨(R u15 Z782 15),Z1796,(R u120 Z2685 120),Z3883⟩,⟨(R Z1013 u28 28),(R u37 Z1970 37),(R u121 Z2940 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4130 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R Z2034 u56 56),(R u121 Z3037 121)⟩,⟨Z400,Z1335,Z2271,Z3445⟩,⟨(R (R Z564 u79 79) u91 91),(R u15 Z1573 15),(R Z2563 u58 58),Z3716⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1842 u44 44),(R u120 Z2790 120),Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4156 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),(R u121 Z2096 121),(R u128 Z3188 128)⟩,⟨Z463,Z1436,Z2333,Z3522⟩,⟨Z613,(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59),Z3775⟩,⟨Z927,(R u101 Z1889 101),Z2858,(R Z4012 u60 60)⟩⟩,⟨⟨Z151,Z1193,Z2165,(R u128 Z3297 128)⟩,⟨Z491,Z1500,Z2382,Z3598⟩,⟨Z698,Z1755,(R (R Z2672 u56 56) u60 60),Z3824⟩,⟨Z969,(R u101 Z1933 101),(R u57 Z2928 57),Z4067⟩⟩,⟨⟨Z184,(R u121 Z1271 121),Z2219,Z3325⟩,⟨(R u27 Z515 27),Z1545,Z2435,Z3653⟩,⟨(R u15 Z786 15),Z1800,Z2689,Z3903⟩,⟨Z1020,(R u101 Z1986 101),(R u121 Z2944 121),(R Z4100 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R u101 Z1997 101),(R u121 Z2976 121)⟩,⟨Z284,(R (R Z1310 u28 28) u58 58),Z2252,Z3337⟩,⟨(R u27 Z520 27),Z1557,(R Z2459 u64 64),Z3665⟩,⟨Z794,Z1811,Z2697,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u120 Z2049 120),(R u128 Z3096 128)⟩,⟨(R u1 Z408 1),Z1340,(R u101 Z2304 101),Z3488⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),Z2588,Z3742⟩,⟨Z883,Z1858,Z2804,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4165 u60 60) u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1132 21),Z2117,(R (R Z3232 u59 59) u64 64)⟩,⟨Z472,(R Z1445 u91 91),Z2356,Z3563⟩,⟨(R Z643 u5 5),Z1723,Z2642,Z3787⟩,⟨Z934,(R u101 Z1896 101),(R u120 Z2895 120),Z4019⟩⟩,⟨⟨Z160,(R u120 Z1215 120),Z2170,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z498,Z1514,Z2388,Z3615⟩,⟨Z723,Z1763,(R u120 Z2678 120),Z3861⟩,⟨(R Z988 u91 91),(R u101 Z1939 101),(R u121 Z2933 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,Z2009,(R u121 Z2980 121)⟩,⟨(R Z323 u5 5),Z1315,Z2258,Z3417⟩,⟨(R u27 (R u15 Z529 15) 27),(R u15 Z1561 15),Z2483,Z3672⟩,⟨Z814,Z1818,(R u37 (R u21 Z2720 21) 37),Z3927⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R u65 Z437 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2313 101),Z3509⟩,⟨Z596,Z1646,Z2592,Z3756⟩,⟨Z903,Z1867,Z2826,Z3992⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨Z476,(R u21 Z1456 21),Z2366,Z3570⟩,⟨(R (R Z668 u69 69) u79 79),Z1732,Z2646,Z3800⟩,⟨(R u27 Z944 27),(R u37 Z1906 37),(R u128 (R u120 Z2905 120) 128),Z4028⟩⟩,⟨⟨Z175,(R u120 Z1227 120),(R (R Z2195 u44 44) u59 59),(R u128 Z3313 128)⟩,⟨Z502,Z1533,(R u15 Z2392 15),Z3620⟩,⟨Z777,Z1773,Z2682,Z3880⟩,⟨Z996,(R u37 Z1961 37),(R u121 Z2937 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),Z2022,(R u121 Z3027 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1325,Z2264,Z3436⟩,⟨(R (R Z559 u79 79) u91 91),(R u15 Z1569 15),Z2537,Z3712⟩,⟨(R Z827 u79 79),Z1837,Z2753,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4151 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨Z455,Z1433,Z2325,Z3517⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R Z2615 u59 59),Z3762⟩,⟨Z923,(R u37 Z1873 37),(R u120 Z2839 120),Z4001⟩⟩,⟨⟨Z141,Z1182,Z2158,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z486,(R u85 Z1490 85),Z2374,Z3577⟩,⟨Z687,Z1752,Z2657,Z3817⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),(R u57 Z2925 57),(R Z4047 u60 60)⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1248 27) 57),Z2215,Z3321⟩,⟨Z506,Z1539,Z2420,Z3649⟩,⟨(R u15 Z783 15),Z1797,(R u120 Z2686 120),Z3885⟩,⟨(R Z1014 u28 28),(R u37 Z1972 37),(R u121 Z2941 121),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4131 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u120 Z2043 120),(R u121 Z3039 121)⟩,⟨Z401,Z1336,Z2274,Z3449⟩,⟨Z565,(R (R Z1602 u79 79) u91 91),(R Z2565 u58 58),Z3719⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1843 u44 44),(R u120 Z2791 120),Z3946⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4157 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,(R u121 Z2100 121),(R u128 Z3198 128)⟩,⟨Z465,Z1437,Z2340,Z3524⟩,⟨Z614,(R u101 (R u65 Z1698 65) 101),Z2630,Z3776⟩,⟨Z929,(R u101 Z1890 101),(R u128 (R u120 Z2887 120) 128),(R Z4013 u62 62)⟩⟩,⟨⟨Z155,Z1199,Z2166,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z492,Z1501,Z2383,Z3602⟩,⟨Z707,Z1757,(R u120 Z2674 120),Z3825⟩,⟨Z972,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4068⟩⟩,⟨⟨Z185,(R u121 Z1280 121),Z2220,Z3327⟩,⟨Z516,Z1546,Z2437,Z3654⟩,⟨(R u15 Z787 15),Z1801,(R u120 Z2690 120),Z3906⟩,⟨Z1023,(R u101 Z1987 101),(R u121 Z2945 121),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4113,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨Z287,(R (R Z1311 u28 28) u58 58),Z2253,Z3339⟩,⟨Z521,(R u27 Z1558 27),(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨Z795,Z1813,(R u37 (R u21 Z2710 21) 37),Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4138 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u120 Z2054 120),(R u128 Z3097 128)⟩,⟨(R u1 Z411 1),(R u27 Z1358 27),(R u101 Z2307 101),Z3491⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1630 u64 64),Z2589,Z3746⟩,⟨Z896,Z1859,Z2806,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4166 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1133 21),Z2135,(R (R Z3233 u59 59) u64 64)⟩,⟨Z473,(R u21 Z1449 21),Z2361,Z3564⟩,⟨Z650,Z1726,Z2643,Z3789⟩,⟨Z936,(R u101 Z1898 101),(R u128 (R u120 Z2899 120) 128),Z4021⟩⟩,⟨⟨Z161,(R u120 Z1218 120),(R (R Z2191 u44 44) u59 59),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z499,(R Z1525 u62 62),(R u15 Z2389 15),Z3616⟩,⟨(R u15 Z747 15),Z1765,(R u120 Z2679 120),Z3866⟩,⟨Z989,Z1958,(R u121 Z2934 121),(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4121 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z2011,(R u121 Z2981 121)⟩,⟨Z332,Z1316,Z2259,Z3432⟩,⟨(R u27 (R u15 Z531 15) 27),Z1562,Z2488,Z3689⟩,⟨Z815,Z1822,(R u101 (R u85 Z2736 85) 101),Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4145 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R u65 Z440 65),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2316 101),Z3510⟩,⟨Z597,(R u128 Z1648 128),Z2593,Z3758⟩,⟨Z908,Z1868,(R Z2829 u56 56),Z3996⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R (R Z2143 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨Z478,(R u85 Z1478 85),Z2367,Z3572⟩,⟨Z671,Z1734,Z2647,Z3810⟩,⟨(R u27 Z945 27),(R u37 Z1907 37),(R u120 Z2908 120),(R Z4031 u60 60)⟩⟩,⟨⟨Z176,Z1235,Z2198,Z3317⟩,⟨Z503,Z1536,(R u15 Z2401 15),Z3632⟩,⟨(R u15 Z780 15),Z1774,Z2683,Z3881⟩,⟨Z1008,(R u37 Z1962 37),(R u121 Z2938 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4126,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z2026,(R u121 Z3028 121)⟩,⟨Z353,Z1328,Z2265,Z3437⟩,⟨(R (R Z561 u79 79) u91 91),(R u27 Z1571 27),Z2541,Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1839 u44 44),(R (R Z2775 u56 56) u62 62),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4152 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1108 85),(R u57 Z2083 57),(R u121 Z3150 121)⟩,⟨Z459,Z1434,Z2329,Z3519⟩,⟨Z611,(R u37 (R u1 Z1677 1) 37),(R Z2616 u59 59),Z3763⟩,⟨Z924,(R u37 Z1879 37),(R u120 Z2842 120),Z4008⟩⟩,⟨⟨Z149,Z1187,Z2161,(R u128 Z3294 128)⟩,⟨Z488,(R u85 Z1493 85),Z2375,Z3578⟩,⟨Z688,Z1753,Z2663,Z3820⟩,⟨Z959,Z1931,(R u57 Z2926 57),(R Z4048 u62 62)⟩⟩,⟨⟨Z182,(R u57 (R u27 Z1251 27) 57),Z2217,Z3322⟩,⟨Z512,Z1543,Z2425,Z3651⟩,⟨(R u15 Z784 15),Z1798,Z2687,Z3886⟩,⟨(R Z1015 u28 28),(R u37 Z1974 37),(R u121 Z2942 121),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),Z2044,(R u128 Z3090 128)⟩,⟨Z402,Z1337,Z2275,Z3460⟩,⟨Z567,(R (R Z1604 u79 79) u91 91),(R Z2567 u58 58),Z3721⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1844 u44 44),(R u120 Z2792 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4158 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u121 Z2102 121),(R u128 Z3200 128)⟩,⟨Z469,Z1439,Z2342,Z3525⟩,⟨Z615,(R u101 (R u65 Z1703 65) 101),Z2636,Z3780⟩,⟨Z930,(R u101 Z1891 101),(R u128 (R u120 Z2890 120) 128),(R Z4014 u62 62)⟩⟩,⟨⟨Z156,(R Z1205 u56 56),Z2167,(R u128 (R u120 Z3301 120) 128)⟩,⟨Z495,Z1503,Z2385,Z3603⟩,⟨Z708,Z1758,Z2675,Z3830⟩,⟨Z981,(R u101 Z1936 101),(R u121 Z2930 121),Z4069⟩⟩,⟨⟨Z187,(R Z1282 u91 91),Z2221,Z3328⟩,⟨(R u15 Z517 15),Z1550,Z2439,Z3656⟩,⟨Z789,Z1808,(R u120 Z2691 120),Z3908⟩,⟨Z1027,(R u101 Z1988 101),(R u121 Z2973 121),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R u101 Z1999 101),(R u121 Z2978 121)⟩,⟨Z288,(R (R Z1312 u28 28) u58 58),Z2254,Z3341⟩,⟨(R u27 Z522 27),(R u27 (R u15 Z1559 15) 27),(R (R Z2461 u44 44) u64 64),Z3668⟩,⟨Z796,Z1814,(R u37 (R u21 Z2716 21) 37),Z3921⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4139 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u120 Z2056 120),Z3102⟩,⟨(R u1 Z417 1),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2310 101),Z3500⟩,⟨Z593,(R (R Z1631 u28 28) u64 64),Z2590,Z3747⟩,⟨Z898,Z1865,Z2823,Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4167 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨Z474,(R u21 Z1452 21),Z2362,Z3568⟩,⟨Z651,Z1727,Z2644,Z3792⟩,⟨(R u27 Z941 27),(R u101 Z1901 101),(R u128 (R u120 Z2900 120) 128),Z4024⟩⟩,⟨⟨Z172,Z1219,(R (R Z2193 u44 44) u59 59),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z500,Z1527,Z2390,Z3618⟩,⟨(R u15 Z748 15),Z1770,(R u120 Z2680 120),Z3868⟩,⟨Z990,(R u37 Z1959 37),(R u121 Z2935 121),(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),Z2016,(R u121 Z2982 121)⟩,⟨Z333,Z1317,Z2260,Z3433⟩,⟨Z542,(R u15 Z1563 15),(R u57 Z2490 57),Z3707⟩,⟨Z820,Z1825,(R u101 (R u85 Z2742 85) 101),Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4146 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨(R u65 Z443 65),Z1431,(R u101 Z2317 101),Z3512⟩,⟨Z599,Z1653,Z2594,Z3759⟩,⟨Z920,Z1869,(R u120 Z2837 120),Z3998⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),Z2148,(R u128 Z3245 128)⟩,⟨Z479,(R u85 Z1481 85),Z2372,Z3574⟩,⟨Z678,Z1749,Z2650,Z3813⟩,⟨Z946,(R u37 Z1908 37),(R u57 Z2923 57),(R Z4032 u62 62)⟩⟩,⟨⟨Z177,(R u57 (R u27 Z1239 27) 57),Z2205,Z3318⟩,⟨Z504,Z1537,Z2409,Z3644⟩,⟨(R u15 Z781 15),Z1791,(R u120 Z2684 120),Z3882⟩,⟨(R Z1011 u28 28),(R u37 Z1969 37),(R u121 Z2939 121),Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R u85 Z1060 85),Z2029,(R u121 Z3036 121)⟩,⟨Z372,Z1331,Z2269,Z3439⟩,⟨(R (R Z563 u79 79) u91 91),(R u27 (R u15 Z1572 15) 27),(R Z2562 u58 58),Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1840 u44 44),(R (R Z2777 u56 56) u62 62),Z3942⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4153,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z3155⟩,⟨Z460,Z1435,Z2330,Z3521⟩,⟨Z612,(R u37 (R u1 Z1678 1) 37),(R Z2618 u59 59),Z3764⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z2849,(R Z4011 u60 60)⟩⟩,⟨⟨Z150,Z1190,Z2164,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z489,Z1496,Z2379,Z3579⟩,⟨Z690,Z1754,(R (R Z2669 u56 56) u60 60),Z3823⟩,⟨Z968,(R u101 Z1932 101),(R u57 Z2927 57),Z4066⟩⟩,⟨⟨Z183,(R u121 Z1268 121),Z2218,Z3323⟩,⟨(R u15 Z513 15),Z1544,(R Z2432 u79 79),Z3652⟩,⟨(R u15 Z785 15),Z1799,Z2688,Z3900⟩,⟨Z1018,(R u101 Z1985 101),(R u121 Z2943 121),(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),(R u120 Z2045 120),(R u128 Z3091 128)⟩,⟨Z404,Z1338,Z2276,Z3465⟩,⟨(R (R Z588 u28 28) u44 44),Z1606,Z2583,Z3722⟩,⟨(R u85 (R u65 Z873 65) 85),Z1845,Z2797,Z3950⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4159 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u121 Z2106 121),Z3209⟩,⟨Z470,Z1440,Z2344,Z3545⟩,⟨Z616,(R u101 (R u65 Z1704 65) 101),Z2639,Z3783⟩,⟨Z932,(R u101 Z1894 101),(R u128 (R u120 Z2893 120) 128),Z4016⟩⟩,⟨⟨Z158,(R Z1206 u56 56),Z2168,(R u128 Z3303 128)⟩,⟨Z496,Z1511,(R u15 Z2386 15),Z3613⟩,⟨Z713,Z1760,Z2676,Z3841⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),(R u121 Z2931 121),Z4070⟩⟩,⟨⟨Z188,Z1288,Z2222,Z3331⟩,⟨(R u27 (R u15 Z518 15) 27),(R u27 Z1554 27),(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨Z790,Z1809,(R u120 Z2692 120),Z3909⟩,⟨Z1029,(R u101 Z1995 101),(R u121 Z2974 121),Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
