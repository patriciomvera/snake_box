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
private def s2753600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 16913301604) (lf 106113677861009) (lf 106113677861009)) (lf 106115557105825) (lf 51132995575837)) (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277356552) (lf 1646665) (lf 486445941139456036)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 14027448519) (lf 876643)) (node (node (lf 119309428007061) (lf 15772155968) (lf 119309428007061) (lf 119309428007061)) (lf 1116998273120764072) (lf 9003002017000365523092) (lf 9224480056518695862450))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 1613893) (lf 139103053652125)) (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 86321931657349) (lf 14228414548) (lf 86321931657349) (lf 86321931657349)) (lf 11879702673) (lf 53331750395921) (lf 130307497500845)) (node (node (lf 981886983818403986) (lf 876611) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 8191327264458147414166) (lf 16577781975))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 1187857) (lf 125353990062096) (lf 1187857) (lf 1187857)) (lf 1532067) (lf 1794253) (lf 57731273498697)) (node (node (lf 47830433718291) (lf 105564391079976) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 14027399313) (lf 1958121)) (node (node (lf 6375858203) (lf 15772221512) (lf 6375858203) (lf 6375858203)) (lf 139100905971869) (lf 136903762026697) (lf 9372081034554964132026))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (lf 88859811084653856798556166) (lf 98530627489893313900199942) (lf 53332555735073)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 14027432133) (lf 136904835915977)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (lf 9002857885867424645268) (lf 51132995624981) (lf 67076786634802)) (node (node (lf 6510092321) (lf 14362173526) (lf 6510092321) (lf 6510092321)) (lf 516143) (lf 14832853203) (lf 2089213)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 864779649611399312) (lf 136354877866086) (lf 864779649611399312) (lf 864779649611399312)) (lf 12953526433) (lf 123709890977949)) (node (node (lf 84122371432583) (lf 3309923) (lf 84122371432583) (lf 84122371432583)) (lf 101716705222823) (lf 57729796874249) (lf 125909316706469)) (node (node (lf 46731190509573) (lf 15771861020) (lf 46731190509573) (lf 46731190509573)) (lf 8781505959783715618958) (lf 14966972615) (lf 1925347)) (node (node (lf 7969822190145161576596) (lf 13422362691) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094124083) (lf 51682885648406) (lf 16712114357))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (lf 55528088969221) (lf 46734143692805) (lf 53332690034775)) (node (node (lf 9887797121270329483268) (lf 3277179) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 385059) (lf 8560262142083443769480) (lf 495453140528185382)) (node (node (lf 117108257235077) (lf 15301640227) (lf 117108257235077) (lf 117108257235077)) (lf 12953460905) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 51131384602653) (lf 16643981379) (lf 51131384602653) (lf 51131384602653)) (lf 11658630518499585654812) (lf 9076798001593970114710) (lf 16711884985))) (node (node (node (lf 1543626759) (lf 3195197) (lf 1543626759) (lf 1543626759)) (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 140202833862875)) (node (node (lf 114910844690577) (lf 139647641436176) (lf 114910844690577) (lf 114910844690577)) (lf 3288703013) (lf 1925327) (lf 57731273269289)) (node (node (lf 1677910023) (lf 123156577386536) (lf 1677910023) (lf 1677910023)) (lf 29140413874196) (lf 5839167571) (lf 1941713)) (node (node (lf 423372451980984342) (lf 117661971955796) (lf 423372451980984342) (lf 423372451980984342)) (lf 4362592315) (lf 136903761928345) (lf 9335178535360133824700))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 13745036271623) (lf 13745036271623)) (lf 783718705347707014) (lf 127007486189767) (lf 53332488618016)) (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (lf 3288719375) (lf 15906480325) (lf 15638241481)) (node (node (lf 17593863946260) (lf 136351522422836) (lf 17593863946260) (lf 17593863946260)) (lf 4161159190) (lf 46734747664404) (lf 2007251)) (node (node (lf 35736342732817) (lf 139652339056726) (lf 35736342732817) (lf 35736342732817)) (lf 105565935583406) (lf 16846151899) (lf 2089185)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 16644923512) (lf 417827) (lf 417827)) (lf 565315) (lf 123709890928845)) (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (lf 128104984289445) (lf 468418346611163144) (lf 9003074085041039229092)) (node (node (lf 83418980732527781374738436) (lf 11275624488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605737) (lf 14966972559) (lf 1639370194860933196)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 119311441748167) (lf 16443547861))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (lf 88253503491431971867082756) (lf 97926090784102505085681668) (lf 69825498701911)) (node (node (lf 918828892453707908) (lf 92368640737296) (lf 918828892453707908) (lf 918828892453707908)) (lf 876603) (lf 876621) (lf 9076870068535266394310)) (node (node (lf 117110136348821) (lf 1925283) (lf 117110136348821) (lf 117110136348821)) (lf 434227) (lf 14027448465) (lf 17114718439)) (node (node (lf 88521223397517) (lf 17046683715) (lf 88521223397517) (lf 88521223397517)) (lf 139100906021045) (lf 119311441764505) (lf 8523833403))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (lf 3154452519) (lf 1630279) (lf 140202699612375)) (node (node (lf 7674638256168252850316) (lf 98966247473176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009381) (lf 1679437) (lf 66527500509225)) (node (node (lf 5838659603) (lf 139649252048936) (lf 5838659603) (lf 5838659603)) (lf 99517816152213) (lf 5839151123) (lf 1908913)) (node (node (lf 2214830105) (lf 14227955796) (lf 2214830105) (lf 2214830105)) (lf 532543) (lf 1794139) (lf 69827176546366))) (node (node (node (lf 40134925950983) (lf 3293515) (lf 40134925950983) (lf 40134925950983)) (lf 26940786663461) (lf 127007083520135) (lf 6913040483)) (node (node (lf 29138736029715) (lf 92369446043676) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 1695823) (lf 128108474212521)) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (lf 106115288703129) (lf 121510599237829) (lf 2023635)) (node (node (lf 53328528744465) (lf 15772418144) (lf 53328528744465) (lf 53328528744465)) (lf 35738356260897) (lf 9224371956933029675162) (lf 2072801)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 17047576702) (lf 1466531) (lf 1466531)) (lf 1614019) (lf 139103322218653)) (node (node (lf 110511187370117) (lf 3211631) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 114912455614601) (lf 9003074085041038983332)) (node (node (lf 117108257235091) (lf 548899) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681342992) (lf 53331750412361) (lf 15906676909)) (node (node (lf 120407060603027) (lf 15301640259) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 135804250415255) (lf 16712130791))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 125907840344261) (lf 8523620447)) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (lf 1532077) (lf 745539) (lf 9076870068535266164902)) (node (node (lf 7822230220957683957892) (lf 2064547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417811) (lf 123709085556881) (lf 140203773452463)) (node (node (lf 8117414155484147122316) (lf 123158724870216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472885) (lf 119311441666201) (lf 16980598971))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (lf 56627600613383) (lf 47833655336967) (lf 1843297)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 6241755205) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 109963242962996) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759972) (lf 14698602707) (lf 1007667)) (node (node (lf 4362346521) (lf 139652204838996) (lf 4362346521) (lf 4362346521)) (lf 8523358271) (lf 6376087635) (lf 17114718431))) (node (node (node (lf 40134925950981) (lf 3244369) (lf 40134925950981) (lf 40134925950981)) (lf 57727649128457) (lf 127008023044231) (lf 1876069)) (node (node (lf 46732801122323) (lf 13087506460) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 5436465167) (lf 9150634525732254580904)) (node (node (lf 101715094462601) (lf 123158187999296) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 9003002018649834406084) (lf 2056371)) (node (node (lf 106113677893785) (lf 126459138850916) (lf 106113677893785) (lf 106113677893785)) (lf 35738289045536) (lf 51133398294557) (lf 2040001))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 139653278580836) (lf 123705863905425) (lf 123705863905425)) (lf 12953559217) (lf 12839366271999406604316)) (node (node (lf 79790579942186610048679940) (lf 3293533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824421) (lf 44535120453701) (lf 468429893160960036)) (node (node (lf 46730922074117) (lf 125354795368476) (lf 46730922074117) (lf 46730922074117)) (lf 12819226767) (lf 14966989007) (lf 1007723)) (node (node (lf 119309428007049) (lf 136352327729216) (lf 119309428007049) (lf 119309428007049)) (lf 1116998273120764056) (lf 9003002018649834291348) (lf 16980582645))) (node (node (node (lf 1409359877) (lf 3277083) (lf 1409359877) (lf 1409359877)) (lf 55528357437477) (lf 46734412161093) (lf 8265136760400524181660)) (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 385069) (lf 7969930299079227113608) (lf 495453140528414790)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 53331750363153) (lf 9298226494919463764140)) (node (node (lf 119859250946194) (lf 1925187) (lf 119859250946194) (lf 119859250946194)) (lf 35738221977629) (lf 9076798002144061571222) (lf 1144050661371723990))) (node (node (node (lf 1543577607) (lf 3211569) (lf 1543577607) (lf 1543577607)) (lf 125906229436549) (lf 117111747289221) (lf 8523604055)) (node (node (lf 44533509398543) (lf 15771762704) (lf 44533509398543) (lf 44533509398543)) (lf 1925307) (lf 1925325) (lf 57731273498665)) (node (node (lf 1677910023) (lf 11274838056) (lf 1677910023) (lf 1677910023)) (lf 33538661720085) (lf 15101206673) (lf 1958097)) (node (node (lf 6375858199) (lf 136352864600136) (lf 6375858199) (lf 6375858199)) (lf 139100905906333) (lf 119311307448473) (lf 16980598973))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 53332622934096)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 14832771277) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (lf 4228276247) (lf 51132995510293) (lf 2023669)) (node (node (lf 18143888220177) (lf 15772336214) (lf 18143888220177) (lf 18143888220177)) (lf 8523341871) (lf 16846135515) (lf 17114833121)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1008911880453062800) (lf 16913317990) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12953460897) (lf 139103053766869)) (node (node (lf 110510650499207) (lf 3342691) (lf 110510650499207) (lf 110510650499207)) (lf 128104984289447) (lf 468418346611163204) (lf 128108474179749)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 16040714439) (lf 2056427)) (node (node (lf 7969822186296669536392) (lf 13423370312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8254890043) (lf 47834259308566) (lf 16980549861))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 55530236715013) (lf 69825498701915)) (node (node (lf 86321394720901) (lf 83572547584016) (lf 86321394720901) (lf 86321394720901)) (lf 483375) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 117110136316053) (lf 15302156388) (lf 117110136316053) (lf 117110136316053)) (lf 11879653521) (lf 14027448521) (lf 69826438094895)) (node (node (lf 51131384569877) (lf 16644595832) (lf 51131384569877) (lf 51131384569877)) (lf 11658617006051033448476) (lf 123709622509781) (lf 9187586568371679461560))) (node (node (node (lf 2617368583) (lf 3244349) (lf 2617368583) (lf 2617368583)) (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 123710025162959)) (node (node (lf 6493974569610265067656) (lf 85772107743256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 1794243) (lf 66527500738633)) (node (node (lf 47830433718279) (lf 11275165736) (lf 47830433718279) (lf 47830433718279)) (lf 32988905898004) (lf 6107603027) (lf 1941681)) (node (node (lf 423372451980984334) (lf 123159530176596) (lf 423372451980984334) (lf 423372451980984334)) (lf 4362592315) (lf 9150593986187843240136) (lf 2089087))) (node (node (node (lf 22541129293831) (lf 3195211) (lf 22541129293831) (lf 22541129293831)) (lf 1035923583082487970) (lf 113812943986823) (lf 15101304993)) (node (node (lf 7748434236364146507923) (lf 16912678936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 13758931085) (lf 15638241449)) (node (node (lf 13745371906056) (lf 16912908340) (lf 13745371906056) (lf 13745371906056)) (lf 3355754518) (lf 414377900465750036) (lf 2007219)) (node (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 139650863194298) (lf 14967070875) (lf 2089153)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 811043) (lf 2064491) (lf 811043) (lf 811043)) (lf 581699) (lf 139103322218709)) (node (node (lf 84122371432581) (lf 3309933) (lf 84122371432581) (lf 84122371432581)) (lf 101716168319113) (lf 468418346611146760) (lf 8707908163813707907236)) (node (node (lf 83418980840616371454885892) (lf 12080930868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416605713) (lf 16040714383) (lf 1639370194860736556)) (node (node (lf 3959660571) (lf 14362894422) (lf 3959660571) (lf 3959660571)) (lf 12550824091) (lf 122610110881991) (lf 16443547829))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 6510338135)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (lf 10994736881380318609442) (lf 647235) (lf 9076870068535266394278)) (node (node (lf 117110136283269) (lf 16643981347) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 123709085556937) (lf 16040911055)) (node (node (lf 103914654638235) (lf 17047249022) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021021) (lf 123709622509769) (lf 13946306040904549089338))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (lf 56628003282983) (lf 47834058006599) (lf 140202699579599)) (node (node (lf 7674638256168252850312) (lf 105563317338136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234853) (lf 5436448837) (lf 15638257893)) (node (node (lf 188423) (lf 105565196386356) (lf 188423) (lf 188423)) (lf 103916265447589) (lf 14430150867) (lf 1071986469257216176)) (node (node (lf 4362346525) (lf 15772319828) (lf 4362346525) (lf 4362346525)) (lf 8523358271) (lf 6376104027) (lf 69827176415294))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 127008023109831) (lf 106993846205060452603936802)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 4228243471) (lf 5436465223) (lf 16712016073)) (node (node (lf 101715094462613) (lf 109964048269376) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184565) (lf 119311307415701) (lf 2023603)) (node (node (lf 53330676293657) (lf 136354475212896) (lf 53330676293657) (lf 53330676293657)) (lf 35738289143856) (lf 1810525) (lf 2072769)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 1859747) (lf 16913465464) (lf 1859747) (lf 1859747)) (lf 1630403) (lf 139103053717709)) (node (node (lf 110512261111941) (lf 3244399) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 119310502125705) (lf 1892455)) (node (node (lf 99516339626131) (lf 1335363) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 44535523123217) (lf 16980484301)) (node (node (lf 120409073885339) (lf 15302418532) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 122609976533143) (lf 16712130775))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 125908377215173) (lf 69825364451415)) (node (node (lf 113811198713999) (lf 109960827043856) (lf 113811198713999) (lf 113811198713999)) (lf 1925293) (lf 12175328519692063703106) (lf 9076870067985174806694)) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 14027432081) (lf 9372022478413690945710)) (node (node (lf 8117414157133615890572) (lf 125357748158536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472861) (lf 136903762043033) (lf 17114816731))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (lf 3154436103) (lf 56629748359175) (lf 53332690051153)) (node (node (lf 1812127763) (lf 116558433779736) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 7315497029) (lf 16712016103)) (node (node (lf 118207768879239) (lf 116560312827956) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424759956) (lf 14430134419) (lf 811091)) (node (node (lf 6509830169) (lf 123159664394326) (lf 6509830169) (lf 6509830169)) (lf 516155) (lf 8255168603) (lf 17114587327))) (node (node (node (lf 22541666230281) (lf 3293521) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277372964) (lf 7896134315035445444742) (lf 55531981545509)) (node (node (lf 15944596496389) (lf 109961632350236) (lf 15944596496389) (lf 15944596496389)) (lf 11879702671) (lf 6375989319) (lf 1925227)) (node (node (lf 119307280507017) (lf 125357211287616) (lf 119307280507017) (lf 119307280507017)) (lf 106115288604825) (lf 8117540287063797563540) (lf 1859795)) (node (node (lf 123705863938201) (lf 15301697636) (lf 123705863938201) (lf 123705863938201)) (lf 35738154827808) (lf 53332555767885) (lf 16711950529))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 123708011454617) (lf 15435915366) (lf 123708011454617) (lf 123708011454617)) (lf 12953559201) (lf 12839352759550854397980)) (node (node (lf 79791760533807327459983364) (lf 3342685) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716168335525) (lf 44535120453641) (lf 486444291670442020)) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 16040730831) (lf 1941739)) (node (node (lf 6789122479188201341064) (lf 16913006656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120665752) (lf 1761367) (lf 16712114405))) (node (node (node (lf 2483101701) (lf 3326235) (lf 2483101701) (lf 2483101701)) (lf 29139809902597) (lf 55530505183301) (lf 9298167940976811278492)) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 483373) (lf 8560226109437932765320) (lf 495453140528414758)) (node (node (lf 117108525703317) (lf 14362632278) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 1286173) (lf 1597547) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 9076770979996205891734) (lf 2039929))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (lf 6641602578041397330052) (lf 125907840311429) (lf 8523604047)) (node (node (lf 2951695242168969052168) (lf 136349106503696) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1053944579064430754) (lf 1695939) (lf 66527500755017)) (node (node (lf 204823) (lf 13087604776) (lf 204823) (lf 204823)) (lf 32988906012708) (lf 8265082710607389065360) (lf 1958065)) (node (node (lf 279240770828025870) (lf 16913072200) (lf 279240770828025870) (lf 279240770828025870)) (lf 9298023808194401632412) (lf 136903762026649) (lf 16980484317))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338443943) (lf 98531217821735768159698950) (lf 53332622934048)) (node (node (lf 10403111059) (lf 10201423896) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 15906513101) (lf 128108608430249)) (node (node (lf 13745439023113) (lf 12080472116) (lf 13745439023113) (lf 13745439023113)) (lf 4228177943) (lf 50583239802948) (lf 2056437)) (node (node (lf 35736342732825) (lf 136353804124246) (lf 35736342732825) (lf 35736342732825)) (lf 1040447) (lf 14832853147) (lf 17114833089)))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 139653412798566) (lf 303139) (lf 303139)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 92919001325703) (lf 3178861) (lf 92919001325703) (lf 92919001325703)) (lf 101716705222821) (lf 360328107062231048) (lf 130307497435301)) (node (node (lf 46732801122309) (lf 16912711708) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 13893165199) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 14227767363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228341787) (lf 51682885550102) (lf 16980549845))) (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 55531042086981) (lf 6510338139)) (node (node (lf 95118293082253) (lf 85771570872336) (lf 95118293082253) (lf 95118293082253)) (lf 876591) (lf 647245) (lf 128108608413863)) (node (node (lf 99516339626117) (lf 15436374118) (lf 99516339626117) (lf 99516339626117)) (lf 12953460881) (lf 15101206735) (lf 13503516619794991923246)) (node (node (lf 3394471143134332141580) (lf 2064451) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 106115557187765) (lf 119311441764553) (lf 2056315))) (node (node (node (lf 2617434119) (lf 3277117) (lf 2617434119) (lf 2617434119)) (lf 8412526040113556504708) (lf 8412670170696942895236) (lf 140202833862871)) (node (node (lf 7674566190327676371080) (lf 10939990040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702989) (lf 1925339) (lf 66527500738601)) (node (node (lf 5838675991) (lf 15771959336) (lf 5838675991) (lf 5838675991)) (lf 101716973740197) (lf 5704933395) (lf 15906513073)) (node (node (lf 423372451980951566) (lf 125358553464916) (lf 423372451980951566) (lf 423372451980951566)) (lf 69823350956091) (lf 8265118743802991411352) (lf 69826438225983))) (node (node (node (lf 22541666164743) (lf 3244363) (lf 22541666164743) (lf 22541666164743)) (lf 1035923583015338118) (lf 127008023060679) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 15906611405) (lf 136904835899593)) (node (node (lf 17593863946248) (lf 139650057355316) (lf 17593863946248) (lf 17593863946248)) (lf 4161060886) (lf 50583239688212) (lf 2056439)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 139650863194286) (lf 14698569883) (lf 17114603713)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 2064619) (lf 1351843) (lf 1351843)) (lf 680003) (lf 123709890928797)) (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (lf 128104447385737) (lf 114912455614661) (lf 9003056068993060733092)) (node (node (lf 86321931657363) (lf 12885426211) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 8781650092566125265038) (lf 16980484325)) (node (node (lf 10404369013426366930962) (lf 15033172035) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845856923) (lf 135804653084887) (lf 16443416757))) (node (node (node (lf 13221568645) (lf 3162411) (lf 13221568645) (lf 13221568645)) (lf 88255274414894044026257412) (lf 97926681115943859833552900) (lf 69825498701903)) (node (node (lf 9961593105863934074886) (lf 105562780467216) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433773) (lf 745551) (lf 8781695141208057757862)) (node (node (lf 6641530511650192507012) (lf 16644333688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 14027432137) (lf 16040911023)) (node (node (lf 88521223348365) (lf 116561655005256) (lf 88521223348365) (lf 88521223348365)) (lf 106115557138605) (lf 123709622509721) (lf 17114833147))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (lf 2751782919) (lf 56630151028807) (lf 1008928926708973774)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 6241787981) (lf 136904835916005)) (node (node (lf 712727) (lf 12080144436) (lf 712727) (lf 712727)) (lf 101716973625493) (lf 14698586323) (lf 1007715)) (node (node (lf 6509830173) (lf 136353669906516) (lf 6509830173) (lf 6509830173)) (lf 4362592303) (lf 6241869907) (lf 69826371108926))) (node (node (node (lf 22541666164741) (lf 3178833) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663433) (lf 118211393151111) (lf 15504023779)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 6376005711) (lf 16712016041)) (node (node (lf 88520954929289) (lf 116561118134336) (lf 88520954929289) (lf 88520954929289)) (lf 101716973658265) (lf 134705007206597) (lf 2056419)) (node (node (lf 53330676293649) (lf 16913268832) (lf 53330676293649) (lf 53330676293649)) (lf 35738289143840) (lf 53332555817045) (lf 16980385985)))) (node (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 121510330736797)) (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 128107668906181) (lf 61029942616103)) (node (node (lf 117108525670547) (lf 1597603) (lf 117108525670547) (lf 117108525670547)) (lf 97318524493969) (lf 53331750412305) (lf 16980484269)) (node (node (lf 102265051635858) (lf 15435874371) (lf 102265051635858) (lf 102265051635858)) (lf 35738222026781) (lf 135804653068439) (lf 17114783975))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (lf 125906229469349) (lf 117111478853765) (lf 6376087639)) (node (node (lf 113261375783055) (lf 116557896908816) (lf 113261375783055) (lf 113261375783055)) (lf 1532079) (lf 1695949) (lf 1908841)) (node (node (lf 1677910035) (lf 17046986878) (lf 1677910035) (lf 1677910035)) (lf 12148170899) (lf 15101206729) (lf 1958125)) (node (node (lf 6375612439) (lf 126457259802696) (lf 6375612439) (lf 6375612439)) (lf 103915996946589) (lf 123709622493385) (lf 17114816699))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (lf 6912598055) (lf 56630687948871) (lf 53332690051105)) (node (node (lf 3422740499) (lf 117657945423896) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 7315628109) (lf 15638257865)) (node (node (lf 83573018345606) (lf 117659824472116) (lf 83573018345606) (lf 83573018345606)) (lf 9002839869819446395028) (lf 14698569875) (lf 811059)) (node (node (lf 4362346513) (lf 125358687682646) (lf 4362346513) (lf 4362346513)) (lf 8523341883) (lf 6376087579) (lf 9408965512754617893054))) (node (node (node (lf 40133852274697) (lf 3342673) (lf 40133852274697) (lf 40133852274697)) (lf 468396903785332744) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 7449731143) (lf 893035)) (node (node (lf 119309428007063) (lf 126456722931776) (lf 119309428007063) (lf 119309428007063)) (lf 136901614182553) (lf 9003002018649834406036) (lf 1859763)) (node (node (lf 106113677893777) (lf 15772450916) (lf 106113677893777) (lf 106113677893777)) (lf 12953575613) (lf 53332555767837) (lf 1843393))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 15772467302) (lf 123708011454609) (lf 123708011454609)) (lf 12953526449) (lf 123709890978005)) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 92919941079177) (lf 44535120437257) (lf 486445941139210276)) (node (node (lf 29139004465157) (lf 10469859356) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 14027448463) (lf 1958123)) (node (node (lf 7969714099905612644488) (lf 139650862661696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228358203) (lf 51682885648454) (lf 16712114389))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (lf 55528894308389) (lf 55531042054213) (lf 1826911)) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 876589) (lf 8560262138234951729288) (lf 468430992672604198)) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 12396644407632502292496) (lf 69826438291535)) (node (node (lf 51129505521685) (lf 1925315) (lf 51129505521685) (lf 51129505521685)) (lf 33538661785629) (lf 9076798002144061472918) (lf 16712016089))) (node (node (node (lf 4764803079) (lf 3326257) (lf 4764803079) (lf 4764803079)) (lf 8412526040113757855906) (lf 125908377182341) (lf 123710025195735)) (node (node (lf 2951695242168969035784) (lf 16912613392) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1417261) (lf 1794255) (lf 66527500754985)) (node (node (lf 5838675991) (lf 117659019165736) (lf 5838675991) (lf 5838675991)) (lf 32988906012692) (lf 1728595) (lf 16040730801)) (node (node (lf 423355958903881742) (lf 139651399532616) (lf 423355958903881742) (lf 423355958903881742)) (lf 1564735) (lf 123709622395033) (lf 16980353213))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (lf 127004935774343) (lf 118211393167559) (lf 53332622835744)) (node (node (lf 12013723795) (lf 15771828248) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 14832738501) (lf 16712016101)) (node (node (lf 18143619768329) (lf 15772057652) (lf 18143619768329) (lf 18143619768329)) (lf 4161159206) (lf 50583239802900) (lf 2007267)) (node (node (lf 53328528777241) (lf 16913186902) (lf 53328528777241) (lf 53328528777241)) (lf 8523341871) (lf 14967070931) (lf 2089209)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 16643981419) (lf 319523) (lf 319523)) (lf 1597507) (lf 139103053766813)) (node (node (lf 110511187370119) (lf 3195245) (lf 110511187370119) (lf 110511187370119)) (lf 97318121808009) (lf 468414498119122952) (lf 9003074085041039229124)) (node (node (lf 83417800140907063963435012) (lf 139648446742556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622097) (lf 16040845519) (lf 59930162339885)) (node (node (lf 7969822190145161560200) (lf 14228676692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4501284810151336230938) (lf 423386199232135190) (lf 16980549813))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 55531042021381) (lf 53332690001999)) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (lf 483363) (lf 630851) (lf 131407143297191)) (node (node (lf 117108525670533) (lf 1335403) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 123709085573265) (lf 13503584176538449985582)) (node (node (lf 88521223397525) (lf 2064579) (lf 88521223397525) (lf 88521223397525)) (lf 103916399665309) (lf 136903762043093) (lf 8523833435))) (node (node (node (lf 4764917767) (lf 3326269) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 8412670172895966150788) (lf 140202833862863)) (node (node (lf 7674638247921714299016) (lf 92369177608216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315267629) (lf 1053962173398220994) (lf 57731139051561)) (node (node (lf 188435) (lf 16912810024) (lf 188435) (lf 188435)) (lf 103915996995749) (lf 6107619411) (lf 1908945)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 9150593986187843141784) (lf 69827176546398))) (node (node (node (lf 40133852209159) (lf 3260747) (lf 40133852209159) (lf 40133852209159)) (lf 1384489) (lf 118210990497927) (lf 1859683)) (node (node (lf 15944596496403) (lf 10940022812) (lf 15944596496403) (lf 15944596496403)) (lf 3154436111) (lf 15906480269) (lf 136904835899561)) (node (node (lf 17593863929864) (lf 12885450816) (lf 17593863929864) (lf 17593863929864)) (lf 106115288703145) (lf 121510330785989) (lf 2023651)) (node (node (lf 35736342700049) (lf 15033262176) (lf 35736342700049) (lf 35736342700049)) (lf 1581121) (lf 16846119067) (lf 2072825)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 17046683755) (lf 1368227) (lf 1368227)) (lf 811075) (lf 123709890863261)) (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 119310502125765) (lf 9003074083391570215076)) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 1712209) (lf 15906676941)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 119311441649815) (lf 17114800375))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 117111747322053) (lf 6510338127)) (node (node (lf 96216999387271) (lf 9664225296) (lf 96216999387271) (lf 96216999387271)) (lf 1417379) (lf 876623) (lf 9076843046387410583718)) (node (node (lf 7822230218758660702340) (lf 2064419) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 483379) (lf 15101206733) (lf 17114718415)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 136903762043081) (lf 16980599003))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (lf 6912548903) (lf 56630687899719) (lf 1144037465621479630)) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 7315529805) (lf 128108608659657)) (node (node (lf 5838659591) (lf 13087703092) (lf 5838659591) (lf 5838659591)) (lf 6936804533563976614036) (lf 14295916691) (lf 1007699)) (node (node (lf 2214797329) (lf 16913170516) (lf 2214797329) (lf 2214797329)) (lf 69823350956079) (lf 8255152219) (lf 572024230268092478))) (node (node (node (lf 40133852209157) (lf 3211601) (lf 40133852209157) (lf 40133852209157)) (lf 26940786647049) (lf 127007486173319) (lf 8634112179769926238370)) (node (node (lf 46731190509587) (lf 10469531676) (lf 46731190509587) (lf 46731190509587)) (lf 4058562945784431820814) (lf 7449747535) (lf 15638012073)) (node (node (lf 101715631349911) (lf 117660629778496) (lf 101715631349911) (lf 101715631349911)) (lf 136901614280873) (lf 121510330671253) (lf 2056403)) (node (node (lf 88521223381137) (lf 139653010145376) (lf 88521223381137) (lf 88521223381137)) (lf 292768064666468384) (lf 53332555816989) (lf 2040033)))) (node (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 17047715966) (lf 29140078370853) (lf 29140078370853)) (lf 1859779) (lf 139103053717661)) (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 119310502109321) (lf 56631493189671)) (node (node (lf 117110136283283) (lf 13423108168) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 119859250954395) (lf 15436636262) (lf 119859250954395) (lf 119859250954395)) (lf 33539064504349) (lf 9076798002144061571270) (lf 17114783959))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 125907571875973) (lf 8523604059)) (node (node (lf 113261375774854) (lf 123154966773776) (lf 113261375774854) (lf 113261375774854)) (lf 1925295) (lf 1679555) (lf 66527500755045)) (node (node (lf 1677910035) (lf 98967321215016) (lf 1677910035) (lf 1677910035)) (lf 12550824083) (lf 123709085524113) (lf 16040960177)) (node (node (lf 6375858209) (lf 13422649416) (lf 6375858209) (lf 6375858209)) (lf 139100905971885) (lf 123709622493337) (lf 16846119099))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (lf 6912532487) (lf 56630687883271) (lf 53332689952801)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 12684992653) (lf 6241755149) (lf 15638257833)) (node (node (lf 117657878806662) (lf 123157382692916) (lf 117657878806662) (lf 117657878806662)) (lf 9002857884217955877012) (lf 1744981) (lf 679987)) (node (node (lf 6509830161) (lf 126458199326806) (lf 6509830161) (lf 6509830161)) (lf 8523341883) (lf 14967087323) (lf 17114833145))) (node (node (node (lf 40134926016521) (lf 3244381) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277372936) (lf 8486466157489704943750) (lf 486445941139456068)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 11745419407) (lf 7449862223) (lf 909419)) (node (node (lf 119307817394325) (lf 12885778496) (lf 119307817394325) (lf 119307817394325)) (lf 864792845361676440) (lf 9002984002601856041108) (lf 1728691)) (node (node (lf 123705863938193) (lf 136354743648356) (lf 123705863938193) (lf 123705863938193)) (lf 12953575601) (lf 53332555702301) (lf 1144052860462039232))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd23d9c7030f65 0x288e0e98a2187a2 0x5a2512c4570b0d 0x1dac1b04a27820a) (w 0x4b411d835786ae 0x28a62a4858886c3 0x28ae09081230489 0x1632516c7570fa5)) (q (w 0x4141a34a2f8c66 0x167a519c3311463 0x163251ac79f0ca6 0x1d40054a3788ae) (w 0x1d9c34c4a3980da 0x9441b346938d26 0x20e411982b307c6 0x201c4018809104e))) (q (q (w 0x1aca34cc00b1002 0x5a251dc7730efa 0x2e40674a3d829a 0x67251fc4cf0162) (w 0xda2520c1af01c2 0x29163e98a438eb2 0x15ea523c75f0b11 0xda22bdc5830ed2)) (q (w 0x29260aa85838662 0x168a525c5490acd 0xa4c1ad4a4d8f3e 0x5542c5429386be) (w 0x5543218588949f 0x1dc42d34a518a92 0x192c23385a18b42 0x294e21e857e8b4f)))) (q (q (q (w 0x3f41a34a558266 0x51c5174a578746 0x25ac38a8960945f 0x275c38a89cc94b3) (w 0x1e243c78a1a94b7 0xdd41b8894094bb 0x17142e489b494bf 0x270c2e189d494c3)) (q (w 0x4ac2be4a6194c2 0x2996453886a94c7 0x299e4dc85b913b5 0x299c2da85c7136d) (w 0x29a6237806494cf 0x1a3a535c75b0d05 0x1bc43474a6d8e2a 0x29c623685a494df))) (q (q (w 0x234a539c7570f9d 0x233e52f88cf06de 0x27da52fc4370af1 0x298a53ac9c70b8e) (w 0x27f41624a638f2a 0x29de10a8237047a 0x1f4a53cc46f0b41 0x1afc4f54a7b87a6)) (q (w 0x23cc09588fc94fb 0x2a063b9835a94ff 0xd9a191c3230589 0x15ea177c2f305de) (w 0xcc41a442f3886e 0x17cc38687c89507 0x1e243c1896a950b 0x2a263c6895a950f))))) (q (q (q (q (w 0x2a2e4b6812b13b1 0x21c2544c78f1511 0xacc25d883d110e 0x2a3e19e835a951b) (w 0x11bc00f4a91823e 0xacc408883e9527 0x2a562a9857c907f 0x256a54bc75d0d05)) (q (w 0x29fe53f8123024a 0x2a6630f878d0af9 0x2a6e25384e10951 0x26ae49a89ab003d) (w 0x2a762dc85c913c9 0x2a744e185bb136d 0x187408e857a953b 0x18c43334a9f886e))) (q (q (w 0x2a4e20d8a929543 0x2a8e11e83290541 0x2a960fd81f912f1 0x2a9e10a82170539) (w 0x29e2554c5490ad1 0x7ec0c34a798c8e 0x2ab63d787d29557 0xaca557c75f0ad1)) (q (w 0x99c14f483d907a 0x142c39d4ab18dca 0x15740cc85f09567 0x2ade5168588956b) (w 0xa7a55cc123031d 0x26da55dc6f70652 0xdb255ec47308d2 0xf441b34abf87a6)))) (q (q (q (w 0x2b0e30e82f29583 0x12aa562c09f030d 0x15fa563c51700ce 0xf4c1fc4ac9888e) (w 0x2b361e883f29597 0x1032567c3d306cd 0x63a568c2fd05f2 0x10ec34a4ad38242)) (q (w 0x2b5e3df878095ab 0x23aa56cc5350955 0x7843324adb8fde 0x12ec532889895bb) (w 0x1d6453d4a658e5a 0x18c4570cacf15bf 0x2b960f08aca95c7 0x20e4573c8a3100d))) (q (q (w 0xefc1624ae98016 0x2b9c43643bf8762 0xd12573c4bb0016 0x228c4364aeb8662) (w 0x2bbe318858695db 0xd9a578c4270ac9 0x2bc0664af38662 0xecc1e182c495eb)) (q (w 0xf0e31c86668767 0x3aa407c811101d 0x3b42b64811867a 0x2be63ad867e95ef) (w 0x85c1344afb8aca 0x2a3a57fc06315fb 0x89c13d4a8f8236 0x2c0e1e98af29603)))))) (q (q (q (q (q (w 0x159a582c7b70f01 0xd9a583c5fd0216 0xf943e94b0987ca 0x89c36786829617) (w 0x25ec2138972961b 0x2c4638b868e961f 0xa2617c828904d1 0x2c4e318814d0b19)) (q (w 0x76c58ac14702d9 0x2c6607f88f2962f 0x2a58dc5170cd1 0x1a3a58ec809100e) (w 0x1d7c2b34b1f8f0a 0x1b3c2474b218692 0x2c9631c86649647 0xdb2593c07b02d9))) (q (q (w 0x156456b4b298276 0x2c8e0408b229657 0x2cb64ac842712c1 0xb12597c83f1141) (w 0x4145414b3184ca 0x2cd619380d49667 0x19a2574cae90565 0x2ce64648b378a46)) (q (w 0x1a5259dc7f9130d 0x1e0259ec21d0842 0x261a3dec7bd067e 0x20e41594b3f8fce) (w 0x2d063ae83669073 0x15b25a1c7550cfd 0x2042474b45884e 0x21b643684ba968f)))) (q (q (q (w 0xb125a4c3ad0589 0x280a5a5c3bd075e 0x287a3efca010fbe 0x2d3e3f38b4d8fde) (w 0x15b2192c3250589 0x1c543484b518bfa 0x2d56557834896a7 0xd225abc2d906b5)) (q (w 0x5145134b59820a 0x2c660828b1896b7 0x6ea5adc1db16b5 0x1f44584b5d8156) (w 0x201c51c48b18102 0x1c7c34848079012 0x28e60a2836c9013 0x2d7e0f981e711e9))) (q (q (w 0x15925b0c7590fa5 0x93c51c4b638bf6 0x20040054b6587a6 0x2d945a748019006) (w 0x2d963fc89849007 0xf9451c48039006 0x2b6c3f7880296cf 0x2da62fe85669007)) (q (w 0x5342c54b6b921a 0x2dbe2fe866496db 0x5b25b8c6270cc9 0x85c1444b738292) (w 0x1cb41e68b2e8513 0x2cbe3e787d305ea 0xdaa5bac07702dd 0x17043d54b778662))))) (q (q (q (q (w 0x162c3af836a96f3 0x2df6223869496f7 0x5b25bfc08102d9 0x4040b74b81828a) (w 0x89c367827c9707 0x93c5818b64970b 0x2dee0a68b7a970f 0x15ea5c4c6271499)) (q (w 0x2045c24b8b888e 0x2e3e3f7896a971b 0x2e4e4018b9186f2 0x2d3c3fc8ae31309) (w 0x16ec3f789e7049e 0x1ab43cc8b930f56 0x2432356ca871006 0x24c06648038bfa))) (q (q (w 0x2b8e3f789d6950f 0x2e4e2e287870f55 0x15f25cac09d01a5 0x2e1c5a74b978c3e) (w 0xd1a356c7ef0d5a 0xf445794b878216 0x280c57889c69733 0x2e760ea86649737)) (q (w 0x1e025cfc37d1725 0x2a1a1cac3950726 0x28c0c74a878156 0xde43c487aa9743) (w 0x2e9631c8adc9747 0x2e525a4c3b51691 0x18cc3324b958656 0x1a542748690974f)))) (q (q (q (w 0x1ab43fb89f69753 0x2eb62a9857e9757 0x2de25d5c7e71755 0x16bc3d54b798f0e) (w 0xf4c51c4baf8f0e 0x2ece17f80be9763 0x2ed635187550fad 0x2ede2c5875b0d45)) (q (w 0x2ee62d9853d0945 0x1e6436a86750d6d 0x2ef6325859e9777 0x2efe2ac86470b3d) (w 0x2f062138a6b0ad1 0x2f0e1dc8a151691 0x21dc42ac8a710a9 0xcec1248358978b))) (q (q (w 0x1ca45464bc78572 0x1d6c3534bc98e4e 0x2f3633a86b29797 0x6325e7c6e10f55) (w 0xcc1ae4bd180aa 0x6225e9c127031e 0x15ea5eac18d0062 0x1e143d54bd78be6)) (q (w 0x2f6e3cc86d517b3 0xd5a5eec12306ad 0x26f25efc0310066 0x9a25f0c6d10d8e) (w 0x1ada134c2fd00be 0x4ac2bf42fd80ae 0x1d9c3be835897c7 0x1d9c3be835c97cb))))))) (q (q (q (q (q (q (w 0x2fa63d086ba97cf 0x2fae3ca855317c5 0x2a277c4ef0161 0x1e74359480f901e) (w 0x2fbe32385a097db 0x19d436987a10d6d 0x2fce03f849297e3 0x2fd63c9824306b9)) (q (w 0xd725fbc6710d49 0x19345264b5796ae 0x3c006815e97f3 0x2ff63f8898497f7) (w 0x1f225ffc6710d4d 0x10ec1244c018f5a 0x15f2601c35d0afe 0x19d43584c058c26))) (q (q (w 0x302601a857e980f 0x10cc25d8aed10ad 0x27142138a008867 0x302e19e815e95db) (w 0xde01b82db0491 0x9a25d9c05b1765 0x85401b4269842e 0x9ae10b826a806f)) (q (w 0x1cea3e0c70b0f81 0x106c23f473b8e0e 0x11f620d847c88ff 0x11ea33bc41f0ced) (w 0x1064227447b8836 0x112620c8448889f 0x1132225c4190895 0x16cc2d3444d8832)))) (q (q (q (w 0x9b610b826c8b4f 0x922391c7050e45 0x8541224249842a 0x92e10a824a848b) (w 0x91a126c2150499 0x1c1c5594247842a 0x2ebe3cd8bae9567 0x1c425f5c5b117d5)) (q (w 0x1bf438947118dfa 0x98610782608e27 0x10d2515c2151455 0x104c23044358822) (w 0x1196209846488c3 0x8c2231c41308c5 0x1bfc3974231841a 0x10c620884308e5f))) (q (q (w 0x19ca396c6ff0e59 0x83411946738e02 0x8d610682348467 0x2b52558c0911561) (w 0x1e2c4044ad58f22 0x2a1e0fb8a869013 0x2f8a5bec79116f9 0xb045e34be38f2a)) (q (w 0x2f2637f8bc8978f 0x1a6251fc019147d 0x20340054699841a 0x2016402800a901b) (w 0xaca005c80b0015 0x20dc159480b906a 0xace41d82b2906b 0x12ea41bc8690975))))) (q (q (q (q (w 0x21bc25d483b90d6 0x21ae43884ba90d3 0x19ca25dc8730975 0x2224339486f9116) (w 0x1ece45487b28ce7 0x225a42fc8a510bd 0x22944054871914a 0x20de45288369017)) (q (w 0x212240ec8a71039 0x229c4474849914e 0x2016453880490e7 0x20ea41ac8a71069) (w 0x228c40f483b914e 0x20a64518828903f 0x218a42bc8a310ad 0x227442c48639146))) (q (q (w 0x2e44e800a90b3 0x21a2159c89d0565 0x221c42d4869913a 0x2196443886490b7) (w 0x220a43dc88710f5 0x221c4064883910e 0x21ae443886a901b 0x2092416c8511059)) (q (w 0x2144419482590a2 0x205642888149067 0x211a427c851109d 0x269c00f484790a2) (w 0x1316262801e90a3 0x7a20ec41d003d 0x269400f44198832 0x103e207801e910f)))) (q (q (q (w 0x7a20dc41b003d 0x12fc00f441f883e 0x132e265801e897f 0x7a444c945003d) (w 0x262c00f488b9336 0x225e4c7801e911f 0x7a44ec971003d 0x26cc00f48a3935e)) (q (w 0x229e4c9801e914b 0x7a454c99f003d 0x265c00f48d791ae 0x255e4ab801e928b) (w 0x7a45cc8b9003d 0x74267401f91f2 0x23e648e84ce803b 0x133a009c013099d))) (q (q (w 0x24c447c40198032 0x21464988850899f 0x221a33bc21b0ced 0x246c2074887925e) (w 0x107e10d841e881f 0x19ca437c21310dd 0x244444446738426 0x222e495888a9113)) (q (w 0x225a447c91f111d 0x245c44e48979242 0x228e49c88a2913b 0x229a452c93d1149) (w 0x24b445448a7924a 0x235e46688d69153 0x255a47cc9271289 0x22bc45c491d9226)))))) (q (q (q (q (q (w 0x7e477801e915f 0x28fa45cc1e10785 0x1d741a44945801a 0x25c6113868692af) (w 0x262e1138a970689 0x26ea4c7c3a31219 0x2ba24c9c6d10d9a 0x12aa19ac3350666)) (q (w 0x14f44cbc6e90876 0x2d5c01982489337 0x744d5499f86ba 0x269650880130032) (w 0x1ba429e843f0955 0xf440aa8368934f 0xcec38c83c4935f 0x2f9c1ab835d0d22))) (q (q (w 0x26ce375823d0f26 0xd1a51fc3e51491 0xcf41ae4a978662 0xf641fa4c0d847a) (w 0x30461d183fa981f 0x304e29e86f70951 0x2a3260ac3a3181d 0x1a0c37e82cf09b6)) (q (w 0x116458e4c178d02 0x11662c4858d0aa2 0x30665018427138d 0x280a60dc23b06b9) (w 0x26d260ec9c70d96 0x106260fc9cd0d96 0x15ec5318c218aae 0x256436589609847)))) (q (q (q (w 0x280436589c4984b 0x30a61e88a48984f 0xda2615c3a31445 0xe641fd4c2d828a) (w 0xcec01d8358985f 0x152c5734bc7978e 0x3fc0b74c318a9a 0xd5c10e86829867)) (q (w 0x15b42b280ed0eb6 0x30de5578346986b 0x30e6129825915d1 0x2f1e19d8bc706b5) (w 0xdc140806701a9 0x2c7261dc26f043a 0x88c41e4c3d827e 0xf8c1b283dd04f6))) (q (q (w 0x2ab63158aac987f 0x31060b5827506d9 0x1992621c25717ed 0xd9413f4c458c5a) (w 0x4fc5734c4782da 0xf940a28a449893 0x313619b8ae89897 0x313e107820d04f5)) (q (w 0x30fa628c5f50975 0x1d4036813f101a 0x1aea61fcc4702d2 0x58c1b44c5388da) (w 0x3cc0a4880e98ab 0x315e0b7816d0206 0x316609f80f302d1 0x315c03a806d101d))))) (q (q (q (q (w 0xce41b44c5798b2 0x17d42b24c5b827e 0x317e315866498bb 0x17d46224c618bea) (w 0x318e09e8168988b 0x5a2632c75f06d1 0xacc4264c67828a 0x2c4104c698756)) (q (w 0x317e2fb8c5e98d7 0x10c2636c4eb0161 0x31be33f86810452 0x31c609f80ef02d1) (w 0xf3c62388071071 0xfec1d283f90792 0x31a2403cc71189e 0x95c3534c4785aa))) (q (q (w 0x1f5263ac67118e7 0x31e61f28c778c72 0x31ee08f8133081d 0x1694313813b1489) (w 0x4c42be4c7d8b3e 0x28d263fc78f0c3e 0x186c52f4c8188ce 0x3216099857c9907)) (q (w 0x2272643c0ef1019 0x32260098019003a 0x9f2645c75906cd 0x844106836b02ce) (w 0x109c2494c8d841e 0x9541b54c8f8102 0x40c12a8c4c9923 0x316c620836d06d2)))) (q (q (q (w 0x4c00c88a49883 0x25406a4c4d9432 0x17cc2b34c938156 0xf7c3e94c958f92) (w 0x325e0368b7287bf 0x83410986811251 0x30f60a48c3c9933 0x44c0b54c9b86d6)) (q (w 0x8a464d83630672 0x112a1b1c81f04fa 0x160440fc4eb0072 0x326e3ca81310376) (w 0x4c464ec5ad0af9 0x1e5447a8973193f 0xcdc3b04ca18aa6 0x32963cf87dc9947))) (q (q (w 0x20d252ac79514a9 0xc64620884307ba 0x1f42653c2cf0dfa 0x1592654c2e705d6) (w 0x1f52655c4150822 0x2002656c2e705d6 0x5b413e820f009a 0x1ec08180f30cfa)) (q (w 0x152c29285670aca 0x2234449883710f6 0x199426b84f50e26 0x19f637e8cab0cd2) (w 0x32be24082cf03b6 0x32c615382ad0631 0x211c6588c45106d 0xfbc292887510fa)))))))) (q (q (q (q (q (q (q (w 0x32d603d8b809967 0x32ce27a842d1966 0x12ea65bcc5710f9 0x149418a897f18ae) (w 0xe141ab4cb9996e 0x5b4026827c9977 0x311465c4cbd80da 0x32642408cab1966)) (q (w 0x13d46578afb085a 0x32be0ed86690cca 0xc6438988731085 0x32fe16784d71973) (w 0x330641b888d0e25 0x330e37e82cf09ae 0x32ac57d84271965 0x2e6a659c6650cd2))) (q (q (w 0x330c3f2854b18c2 0x19a433284f51956 0x152c5784b9b9966 0x32ac1678cc30cfa) (w 0x19f6334866509ea 0x2c3c18a8cb70a49 0x199427a842d1736 0x109c6558c990cd2)) (q (w 0x2bec576867d15f6 0x19f665781db0cfa 0x33025cdc07504f9 0x32ce1678caf8dfa) (w 0xb9c1728c8b1951 0x19c439687ce9917 0x202c4204cb78eaa 0x1a1a660c3191083)))) (q (q (q (w 0x20dc43a4cc3805a 0x31ba662c52510eb 0x21dc42a883b082e 0x211c6584cc78a4a) (w 0x211e2928cc710fa 0x32c63d0846d0b3d 0x211a664c2cf0e25 0x21dc4398cc90c5a)) (q (w 0xfbc24084f50a4a 0x332e13b8b80908f 0x333626984d70d0e 0x203c42e4847908e) (w 0x333e208802d0862 0x19a43328cb5108d 0x331c3808c6e908f 0x21dc42a88731992))) (q (q (w 0x16b42d14cc78a4a 0x9d41b54cd18aa6 0xb40b74cd382da 0x8a403a868719ab) (w 0x334c09f8149100a 0x332464c8c6f0eba 0x21dc25c885510e6 0x334a663c525198e)) (q (w 0x33346634cd7828a 0x3342666c48109ea 0x25d44c3813b0f3e 0x333403d831502da) (w 0x19a433e88470c72 0x211e0ed86650c4e 0x333620984111645 0x1a0266cc0811701))))) (q (q (q (q (w 0x1f844e34cdb8e02 0x337e3f0898699bb 0x211c31c8cd919b9 0x1f42423c1db0cca) (w 0x1d743534cdd8e5a 0x334c505827519c3 0x4ec228846d02da 0x154c2d68cd10b3e)) (q (w 0x338c66c89c499c7 0x275c31c8a1f0f3e 0x76c3328627108e 0xb941b6467d8cfa) (w 0x8a413e484785ce 0x3396173836699c7 0x339e107820d04f9 0x1492674c7eb1361))) (q (q (w 0x31ac0894bc5978a 0x33ae10e8cba98d7 0x2fda676c04f0d4d 0x5ba677c2eb05ca) (w 0x1a02678c0750206 0x10b46184cf38ce2 0x33d665585670ada 0x13ec67bc4ff0d45)) (q (w 0x5bc040843099f3 0x33ee4078c6b10ba 0x203a66ac07519a9 0x8a40b7816d01b2) (w 0xedc4864cfd84ee 0x1346764cff8772 0x340658e884499db 0x9dc3ae8cbf0d01)))) (q (q (q (w 0x340e0b68cd3108e 0x3322682c4d30861 0x32fc64c4d0789ae 0x19c433f42a98552) (w 0x330e1148cc29a13 0x22544008cfd1735 0x14644364b9b911a 0x343609e88049a17)) (q (w 0x2d2687cc9702da 0x137465744f989f2 0xa9660b8681054a 0x305e26c84dd0d0d) (w 0x344607980ef0c09 0x21b44348b1d1102 0x26b43f9896e9a27 0x32e61678cb89a2b))) (q (q (w 0x343268bc5531939 0x5b44218d0d8292 0xb2413b82290632 0x31246694d19841a) (w 0x1a1c3ae870119aa 0x305c6598c990d02 0x329c33f4c49997a 0xdac1b1875d0ac6)) (q (w 0x9c413b816b06da 0x34341648319108a 0xb2411483191086 0x10c423284908633) (w 0x226444f885510ca 0x216421843638e5a 0x13f430284911102 0x330c2b18363096a)))))) (q (q (q (q (q (w 0xdac13a825502d6 0x59c1b2827c86c7 0x1d543e987cf06c6 0x33cc34086870eba) (w 0x323418c8c171972 0x322c0f381f10cc2 0x226c27b872c82cf 0x1d5466a8b1d0f9e)) (q (w 0x1a043438cbd027e 0xaa468c8d0319e6 0x19fa154cc8b197e 0x32dc18ccc6f0ac6) (w 0x2e6c42e88a11a0e 0xd8e26a827119fa 0x9f462483651559 0x339c0a4813f06c6))) (q (q (w 0x148c28e816d02de 0x59c33382a900f6 0xd0468a8c8b0c72 0x137465941678cfa) (w 0xf3444c8cdc8553 0x1d543808a8d1076 0xd8e60b868119e6 0x1bf4664883f1129)) (q (w 0x1c0c37f87ce90b3 0x17d42fb81129893 0xc643aa87ce8227 0x44c546851909ee) (w 0xacc41f882110ba 0xe641fa83cd10b2 0x5bc07680d91976 0x83413b822902da)))) (q (q (q (w 0x9bc1a08161043a 0x1354188830d07de 0x208662481f30cce 0x216415483cd1559) (w 0x33cc3aa8b2e98df 0x31be6248c6f0d02 0xf343aa88590d01 0x31bc27b87d50f9e)) (q (w 0xeac6074c6f89aa 0x213c42d84310bfa 0x20466488951126 0xabc6738c990d06) (w 0x208463780030426 0xd0431c866709aa 0xc4418681f30cfa 0x19c418c400382ce))) (q (q (w 0x13c3e884910e5a 0x226442b83cd0f62 0x20ec4368a8d1a26 0xf343d887d28427) (w 0x199c4108c6e855f 0x216431c82ae9043 0x104420b84af0cfe 0xc3418880031232)) (q (w 0x1fcc4c3400382ce 0x158c66741678fc2 0x344c631880e98df 0x287a646c5d30976) (w 0x59e0b389850fd6 0x19fa64ccca112e9 0x1e544eb4ca189ba 0x215c43f8604994f))))) (q (q (q (q (w 0x158c637843101de 0x275c3ca8d1690af 0x31bc341487f938a 0x5a43ae83390102) (w 0x305c65e8cd302da 0x19f40ed8ccb028a 0x24ec3f2891498df 0x31be0018c6f126e)) (q (w 0x1b7465bc46d0d61 0x19c46764cb98e62 0x20ec3808318997f 0x215443981131992) (w 0x44e2928877103a 0xa9240ec5530b01 0x305c2e98c8d0e02 0x10c46648686854b))) (q (q (w 0x3cc43b885510e6 0xa9433381130a4a 0x2040b48c17197a 0x3442089c16d00ea) (w 0x33244498b9b1106 0x44c25a88570d0e 0x5a4040807504ea 0x44e60b8cbd02da)) (q (w 0x9d467d856302dd 0xf241fa8367073a 0x1a043ae8701107a 0x203444a8cc90d0e) (w 0x305c188830d101e 0x199c5918cc6854b 0x181425a85d308ca 0x2234449885f1106)))) (q (q (q (w 0x1a1c12b80fb1992 0x33c466a827d02de 0x44c09f82a500ea 0xd046658cbd182e) (w 0xc3418a81f30cfa 0x1f8449d411398de 0x1f844d842a5926e 0x44c42ac9ad0cfb)) (q (w 0x1242001c003054a 0x13dc3e741138102 0x336a152c6350cce 0x154c64f48578dfa) (w 0x263447b89890f2a 0x3646354873999a 0x31be01f84189737 0x124a646c08102dd))) (q (q (w 0x95c13e4c9f8a46 0x11bc08f888a998f 0x16b42d28a550afa 0x32744dd4ccb8aa6) (w 0x5b40b4808101da 0x17cc0a28c9d8aa6 0x15843b04cdb8f1e 0x9d412b816f0ce6)) (q (w 0xcdc1fa83670716 0xc44186883d0792 0x33c462c8c97101a 0x15843f9897a8ac3) (w 0x24a44fd8cdb139a 0xc0ed8a011332 0x123c66a84348ac3 0x26ec22880810a3e))))))) (q (q (q (q (q (q (w 0x27342a98cd10b52 0x3346015827c8ce7 0x1d44fc816f04ae 0x4fc339880d0f42) (w 0x325c4cc89290276 0xce403a880c8ce7 0x21743398cd302da 0x24a44fd883f107a)) (q (w 0x335a339cc971332 0xc340f98673066e 0x8d465e46738622 0x20f441c880d1052) (w 0xf240a28c40997b 0x19cc6788c59197a 0xc4433286690c4e 0x27ec1a081f3061a))) (q (q (w 0x6b2339c9991252 0xdb416682cb0382 0x1ec13a8c6b1982 0x5a419b833900ea) (w 0x5144238cd302da 0x27ec1a08c970cca 0x70633989991252 0x4c00e80191115)) (q (w 0x15840ed81c0859b 0x134c2b241c18006 0x311466984bb0ebe 0x19a427a8c57028a) (w 0x266449489fb0cca 0xc2b081c103b6 0x706210881c8007 0x158611480750501)))) (q (q (q (w 0x19ce2a985ad14e1 0xdaa620c3d507f1 0xf441fc4cbd84e6 0x2e6a66ac00319a7) (w 0x9fc0b6816f009a 0x1e3c6534cd7989e 0x336e09988a2994f 0x2f0a66ec0ed02d1)) (q (w 0x326a5e1c3b91272 0x15f42d688bb03fa 0x1ae245dc3b70aa6 0x113a673c79f0e62) (w 0x6ec64984a509d6 0x150419686dd08da 0x26d445e89cf03fa 0xce41b582571176))) (q (q (w 0xd040b480ed18d6 0x22ee0a283b7192e 0x15f467dc0ed18cd 0x340e2d6855319fb) (w 0x243245dcca71175 0x326445d8d078fe6 0x335c033808100f6 0x1584627834110e6)) (q (w 0x124c07681c090e7 0x25cc040851902de 0x25d458e886d1a06 0x329c64b896f12fe) (w 0x21fe3f9887e8383 0x21fa45dc7f31389 0x1fcc4eb4c9999f6 0x7040408c989a07))))) (q (q (q (q (w 0x123c28c84649933 0x207443f84210926 0x5bc13f80ed04ae 0x20144308d031932) (w 0x17fc63881c11a2a 0x158465388730bee 0x17cc0018c97189e 0x3b467541c199aa)) (q (w 0x30fa439c16f0502 0x13dc38687d50632 0x1d5433387c90a32 0x214c15286350f5a) (w 0x20041e0816710da 0x25fc47a878f163a 0x325c2f9898512de 0x2dc4514319989e))) (q (q (w 0x24e419d833d058a 0x33ec1af487f942a 0x34c06a80ad10fe 0x15041968c931876) (w 0x33fc48688c703fa 0x22ec3f9807b00ce 0xe340ca487f8102 0x51431b81c7039a)) (q (w 0x150419680d30166 0x2714463886d03fa 0x21fc3c78a13121a 0x2c74033808100f6) (w 0x313c62c800b1046 0x34545c08c9719e2 0x17d46788c590632 0x33540e085fb0bfa)))) (q (q (q (w 0x31ba005c1db0006 0x189c2d041c1842a 0x19920e6c13b038f 0x2041fc816d0386) (w 0x9bc0b088728633 0x177405481ac871b 0x2c7440784bb102e 0x88c28f85190a46)) (q (w 0x19a4332804d01b2 0x5bc2b0828104fe 0x3222054c08102da 0x18b443641ad9302) (w 0x3cc58e88788bbb 0x1b403d8cf50a4a 0x135c57d48179956 0x21241d5482389a6))) (q (q (w 0xa9c4bf887707f6 0x1ec40b85250562 0x23d41e08984854f 0xa9c1c6839907f6) (w 0x1492153ccf10682 0x1b403d8b1d10f2 0x3fc2b3816f0a9a 0x199427a8823054e)) (q (w 0x313c6788cab0cd2 0x71e22881c6854f 0x159437e804d1861 0x2bec0b6827f1956) (w 0x40c24988230a32 0x109c140820d02de 0xcb4464420d8102 0x34142698bc48563)))))) (q (q (q (q (q (w 0x1a1c1768c46902f 0xe1c627827b10ae 0x1a0c20b88069093 0x32ec10e884910ae) (w 0x5a403d80ed102e 0xfe41cc81c3071a 0x9bc1a0816107f6 0x26120e1c4f50ac2)) (q (w 0xc31c81c319be 0x70e00586650cd2 0xe6418c897f0151 0x204666838d19ae) (w 0x313c00583410386 0x20ea054c0030ac2 0x1ec292887719d2 0x1bf4380867e8387))) (q (q (w 0x201e3d887d08633 0x9cc424c14506d5 0x135c33f86870eba 0x1ec40b83190386) (w 0x158431c862d1702 0x3364334866509ea 0x2a600580030152 0x70e2bf84e70c49)) (q (w 0x1492153c20d054d 0x13d462b887d196a 0x32ac33486651046 0x2c001820d189e) (w 0x332a005c1db0152 0x2a63ca8c9d0276 0x2802106c01d0835 0x205e00583198fc2)))) (q (q (q (w 0xfe440b83d91405 0x2c001897b03e6 0x325c62c8ae68007 0x1cb240bccf1188a) (w 0x17cc59248579142 0x21de3f98a0090e7 0x21e6232886310d9 0xe00588770005)) (q (w 0x72c333881909f1 0x18e41ec8c971a1e 0x32ec01b81b90322 0x3fc4818a010782) (w 0x280c678816f01da 0x9e418a830d0632 0x2664494826f02c2 0x1e844bd80a9139a))) (q (q (w 0x1b344c986c713f2 0xc645658a028017 0xc366897b0016 0xc645928a028017) (w 0xc00585f30d9a 0x76c00186cd10ee 0x93c67188048007 0x1cc423286bb10c2)) (q (w 0xfea005c4510d36 0x203c1cc88951992 0x1a0c10e82291976 0x2c4ef86710cfe) (w 0x124c02784f30a3e 0x10843b8877b091e 0x9bc3ca857b0afa 0x1b344bb89911246))))) (q (q (q (q (w 0x205a005c0d901da 0x1b3464785190a3e 0x203c62f84ba8153 0x2cba13cc0d91736) (w 0xc443aa86710c72 0x9e411485610d06 0x124c02784f30a3e 0x2c21089e9091e)) (q (w 0x3b405489c90af6 0x173c040816d02de 0xd0432c8161136e 0x25dc4f089911246) (w 0x2e00189dd0d9a 0x20f2054c7e113cd 0x208213cc30d0622 0x13e6188830d0d9a))) (q (q (w 0x8a40b6821302dd 0x1b34659836304ee 0x32ea109c311061a 0x23fc10e81310782) (w 0x84a13bc5ff182e 0x13e432d85d30c6a 0x279c13b82139596 0x2644491826f02c2)) (q (w 0x9de366897713c2 0x2c921b1c3d707f1 0x277405489e904ee 0xc05442778006) (w 0x248c2fd821289f3 0x3312109c9e11322 0x19a4411831509ea 0x318410982a70cca)))) (q (q (q (w 0x9dc4e484f913d2 0x27844c8800b0902 0xc4ee86cd12ee 0x13e443989e88017) (w 0x229a005c0030016 0x278c00e80130032 0x9de3f989e68427 0xe0ed80030016)) (q (w 0x1cc42d4877b0d61 0x124a005c6dd08da 0x1dd43ee42a78102 0x2c358826909f3) (w 0x11b43d0873119ce 0x9a61e88a388017 0xcf408f8b571805 0xe322b0ca550f2a))) (q (q (w 0xabc546438d985e 0x205e3f08a1a8b9f 0x2ab4188830d0b9d 0xf4c4d48a0f1266) (w 0xe34410c817143a 0x1b3c33384d50a32 0x18e44c1808113fe 0x18e43328817143a)) (q (w 0xc4e18817143a 0x21861ec87d4871b 0x1f2243bc66709ee 0x17cc67e487d8f72) (w 0x21fe33285ad0aa6 0x27542fd88771041 0xf4c1fc8a5d10fe 0x28741c686390cca))))))))) (q (q (q (q (q (q (q (q (w 0xc4c189e5102e 0x208656f8368871b 0x286a43bc6710d05 0xe1c680030fe6) (w 0x1a9a005c6dd0015 0x19c43618c4309fa 0x154c658438d84ae 0x219c230487f8b5a)) (q (w 0x248e23684a89143 0x14d44d249298dba 0x76c00149338a56 0x15fc273844a8007) (w 0x3c08f89cd8afa 0xfe413a8b6694bb 0x2b9e31c8a1e95bf 0x19925cdc7350d71))) (q (q (w 0x640e04bc58be6 0x139c009844a9807 0x21aa60bc57d0afe 0x3102617c6350c56) (w 0x18ac4364c3b861a 0x2af435c4c3f8c6a 0x152c62e4abd8e66 0x286400e8c4c988f)) (q (w 0x313e28c8666989b 0x261262bc7ef1401 0x16bc2be4c598fde 0x1c943ea4c5d8aa6) (w 0x86410a835898df 0x32263bc835c98e3 0x323e2d4877b0d6d 0x230a649c4790b49)))) (q (q (q (w 0x11bc1064c99865a 0x2d3c001420d88ce 0x261456f8b80993b 0xc3f78c9d07ca) (w 0x327631c882095bf 0x261465dc3e5028a 0x33363f78b4f1997 0x327266ac11f0835)) (q (w 0x154c52a4c9d87a2 0x337e23685a099af 0x129a671c08b0951 0x133a673ca9b089e) (w 0x107c20d8219160a 0x20861e98820960b 0x1adc358830115f9 0x22c2a084a899d3))) (q (q (w 0x19de384867699d7 0x33ee25480350941 0x128267ec25716cd 0x47c2bf4d05889e) (w 0x343e12b827a9a1b 0x1682688c0530945 0x178c3e04b299652 0x346e2ad841c9a33)) (q (w 0x76c00187f915bd 0x2b7e05781ba8007 0x327a68ec7ef13cd 0x13ec3334d1f80fa) (w 0x3102690c5190916 0x211c1fc4c41861e 0xfe2692c3d11a47 0x33da677c3cf19de))))) (q (q (q (q (w 0x32ac4c64cf788aa 0x5141e883689957 0x34a610e829a9a4f 0x34ae28c86370ccd) (w 0x199a696c4550915 0x1442304cf999f2 0x20fc02888a09a5f 0x19c467786a317ee)) (q (w 0x210642083169143 0x34c61e7825d06cd 0x30f4699c25f06d5 0x34d641e8839101a) (w 0x34de27b84f30d45 0x122c4c44cf999f2 0xfea69cc4130822 0x19442cf4d3b8626))) (q (q (w 0x34fe11d82a09a7b 0x15b265cc79f1971 0x1aca6a0c42f0206 0x1e5c3e586b11756) (w 0x1aac285847c8f2f 0x2eae07281a28d57 0x2dba6a1c43b0491 0x2cc0694d4583da)) (q (w 0xfac15e83ec9a8f 0x144402c80be87d7 0x35263c3857e87db 0x352e04c8127031d) (w 0x123a6a6c6270fa5 0x15c23e4d4f884e 0xbf602a82fc9aa3 0x63a6a9c70d0cfd)))) (q (q (q (w 0x1b6c3d54d558126 0x3566047841c9aaf 0x356e2d1850908f9 0x2502514c1551451) (w 0x1a2c1244d5d8fe6 0x14c0c74d5f807e 0x10141ab4d618312 0xd401f818f1ac7)) (q (w 0x350e21e8d429acb 0xd6a6b3c5550b01 0x9043484d698f2a 0x1ab43594d6b8e32) (w 0x19d43484d6d8d62 0x1b5433a8b1e9adf 0x35ce2a985a49ae3 0x35d62e08d430af5))) (q (q (w 0x1e6436a86751ad9 0x1a0c1698cae9aef 0x52c4074d798cfe 0x21b425d84590282) (w 0x35ee2a9857888b3 0x35f637685b70f55 0x1a0a5e7c5b7179d 0x10ec2bc4d7f884e)) (q (w 0x16ac54a4d818b7a 0x36160968bf49b07 0x159a57ccaf90ad1 0x2db22ecc5d30bb2) (w 0x15a26c3c4150826 0x36262088415020a 0x1e026c5c7f31359 0x363e3c28d8d8cea)))))) (q (q (q (q (q (w 0x26c26c8c3d10b05 0x4ec6c84d9387a6 0x15f26cbc5a31b2b 0x1e1c6ccc579007a) (w 0x36760ed816c9b37 0x5a2619c1e71865 0xfe26cfc0ff03ce 0x1fbc4d64da1862a)) (q (w 0x369607f8b509b47 0x7026d3cd871321 0x36a61ab835b067a 0x5a26d5c0fd02d1) (w 0x36a42c04dad83e6 0x10542098a4e9b5f 0x36c60f68664949f 0x19c4a18aa31331))) (q (q (w 0x123435e86d10d96 0x123620884130916 0x15ea531c5bf14c5 0x1a12551c12f087a) (w 0xb2c1cd834310b2 0x2e641fc83f505ca 0x25542b483d103c2 0x1e2c3c7898d1332)) (q (w 0x104448c84150f1a 0x36ce4d684af082e 0x170c4c88b6d11a9 0xe8c47b4db58b5a) (w 0x25540978331068e 0x3b40708c7b081e 0xb2415987b29b6f 0xfec1e783d30792)))) (q (q (q (w 0xe8c0f683f5068a 0xcc425c89a11232 0x1f846c983f48973 0x36d23d9c7c90732) (w 0x19fa6c9c4150826 0x1c3438a89990d96 0x26226dac4170822 0x36dc6da857d1b26)) (q (w 0xc7c14d4db78f66 0x103c162809b04ca 0x26744a181990336 0x1afc366821d11ee) (w 0x1a142fe89890d7a 0x26646558db50cfe 0x1ecc38687150e3a 0x36cc0f08db7131a))) (q (q (w 0x105c20889a31236 0x26b42f285ed0bde 0x17b63f889ac8337 0x26a40cd85ef932a) (w 0x66e6c5896f1b46 0x36da38ec099134d 0x11a435849a78f1a 0x36de36686829b67)) (q (w 0x36e61ba823d06ad 0x36ee20a841315dd 0x20d40d8839d11ed 0x27440c80cf01a6) (w 0x145c06188b7016a 0x268448c84b30cce 0xfd4165830b0012 0x6440e582e90166))))) (q (q (q (q (w 0x30e0f083d107f2 0x20d40d8c38b1945 0x250c18a80b51032 0x72c16582e90186) (w 0x105425983f507f2 0x105c00489a11232 0x2d60f083d10322 0x2152061c7e11359)) (q (w 0x25bc4ca80b50c72 0x105c20a81b09033 0x105419887608363 0xb2c42c4855882e) (w 0x36f63d08cb69947 0x36fe18a81dd1595 0x370620a84130b15 0x370e24786d11285))) (q (q (w 0x1aca40cc5ed1031 0x4c20742838506 0x1e4c6064dc5803a 0x19c04e8dc2981b) (w 0x148c45b8201030a 0xdc42088413091a 0x370e1138876891b 0x104c6e3c6d1091d)) (q (w 0x1e842d24dc98822 0x10441138db69b97 0xb741224db7882e 0x373e051818a9b9b) (w 0x23dc655c5fd1955 0x29c63d08a709ba3 0x31ce20b841318e5 0xd5a40ccd8b1031)))) (q (q (q (w 0x37226e9c23d06de 0x10ec2bf4dc98102 0x11b429e8cfa9bab 0x68e19d81a29baf) (w 0x1f226ecc46d094d 0x34126edc78d0c3e 0x7f40694d0599f6 0x1a140d88ca29bbb)) (q (w 0x104448c83f907ea 0xb8c342c4af082e 0x76411e82c51332 0xe1410e823707a2) (w 0xf040cb835b06be 0x23543d289a31236 0x1e3c07480e112de 0xfe417481c4832f))) (q (q (w 0x87411e89990d0a 0xe441ad835f070a 0x6440cf83d1028a 0x79407480e10f4a) (w 0x3a646a896f11ee 0x3a20e2c67515a9 0x20640cd878f032e 0x349a074c9ad1b16)) (q (w 0x1e3460241978662 0x328e0cb895485d3 0x25bc40c88d501d2 0x2db44c840e99b16) (w 0x10542098d990b56 0x37862a98da69bbf 0x103c3c686131bbe 0xd7c11d83849bbf))))))) (q (q (q (q (q (q (w 0xf040d18de386b6 0x15a407680ff11ee 0x10546c489550f1e 0x23544c687a50822) (w 0x206446a819b1bbe 0x3a420789ad1b16 0x377e1658c688347 0xfd464581b18362)) (q (w 0x26c41e98de587f2 0x24646c48da50fc2 0x25bc0f984111342 0xcc46ef4de791aa) (w 0x1d841fa8c8b066e 0x187c4d387ad07f2 0x268448c841511ee 0x36ec4c88553082e))) (q (q (w 0x31ec6f14dbb87a6 0x295e1988a569bbf 0xe4c1c88ddf12aa 0x1e940cd81a50342) (w 0x26343c688d512de 0x103c0d189951bce 0x26b440c8d8b01d2 0x1ed46f089a681d3)) (q (w 0x23dc6dd861f1362 0x7cc6f3898d01d2 0x25bc4d681a3132a 0x3a640c88d51b16) (w 0x105c20a87ad0ec1 0x3a43f789a88337 0x168c28485a481d3 0x68e10281888343)))) (q (q (q (w 0xe4e3cd85af0b45 0x30b240cc5090cad 0x139c2bf49a78662 0x70c2be4d8b8afa) (w 0x267463989428387 0x3a607489ac9b77 0x2e626f0c6c918e5 0x1b8454d4de384ae)) (q (w 0xf944d34de788da 0x37ae308857a9bd3 0x168a6f6c1d902d9 0x16826f7c59f00c2) (w 0x7841fc4df188ea 0x37ba6fac3d11be7 0x37de3cd85530b5e 0x168428185590031))) (q (q (w 0x16dc2548a9b0b4a 0x37e602a805f0f36 0x9126fdc05f0b49 0x1cc43cb47218e42) (w 0x1c5438d844a8f2f 0x37f621d868e8e37 0xa7a6ffc0ed068d 0xd1a700c08d06f6)) (q (w 0x38161988e038746 0x26c26eac7911ba9 0x199400c8c810c72 0x362c2be85f30bca) (w 0x381e2d685531346 0x7cc70387951945 0xfd442381b09c0f 0x6c64d0891907f2))))) (q (q (q (q (w 0x26b40d883d30cf9 0x381c4c68d9f1b12 0x7cc527899101d2 0x3a646a8dad01da) (w 0x211c16583371081 0xf441fc83f506d2 0x3a44c48dc900fa 0x26a44d0891902da)) (q (w 0x3a646a81f31b46 0x154c2d6878d1905 0x5140748d148363 0x18e405a40e991aa) (w 0x1e340928b96816b 0x320e2a985b1172f 0x62a05ac0b51361 0x34526cfc1870812))) (q (q (w 0x2d607480c3016a 0xa074c52b0955 0x16b42bc4e079b0e 0x17cc6c389910aa6) (w 0x1fc44ca4d878cca 0x24646f240b5816a 0x37ba6f2c3d31342 0xfd2704c76d0eee)) (q (w 0x99c5f84e0b83ca 0x1b144ce8e0d88f2 0x56c6e089909c1f 0x14dc3364dc18276) (w 0x2d605a89ac8a6f 0x384629984390945 0x384e1e881d907e9 0x3682554c0ed1551)))) (q (q (q (w 0xe641fa4e1587a2 0x386621d857a9c2f 0x37844a14e1b8256 0x1ba4375899d1312) (w 0x156c0754de18da6 0x38760ac8117067a 0xa8414e831f04d9 0x169c53c80189c3f)) (q (w 0x38862ab857c94f3 0x388e41688950e25 0x37164d180191b89 0x29e2712c15b1be1) (w 0x23c0ad846f1c22 0x38462ab8dd494f3 0x61a713c6750d29 0x104c2474e2980ce))) (q (q (w 0xf4c1f94e2b8822 0x38be23484a09c5b 0xda2718c3e506d1 0x1b8c3d54e3387a6) (w 0x38de2ad8a709c6b 0x1e6c6748df90d6d 0x19d46fcc6e108da 0x2be05780d49c73)) (q (w 0x369471dcde50cf9 0x26544d6841103e6 0x362668a8d890bda 0x21064d089191081) (w 0x349c1978e171bbd 0x368c1f7816107a2 0x17b44ca8d1503e6 0x377e6c4898d0f2a)))))) (q (q (q (q (q (w 0x98439786bf1141 0x20bc44c807d1332 0x20d44a18841047a 0xe64165827506be) (w 0xfe44238e1302da 0x32746938269066e 0xcf4075813b07a2 0x12cc63d8ddf081e)) (q (w 0x2d400489a11232 0x34540f98da31352 0x16143ca85ed132a 0x9a66c4898d0aa6) (w 0x362c55e85df0031 0x1e8443f82670afa 0x1afc4c4899d1b26 0x266434186bd0d96))) (q (q (w 0x105c20889a3047a 0x16143ca8da31352 0x3752259c21d0aa6 0x381c6e489891b26) (w 0x368c4d484b31286 0x26342a985ed132a 0x129a259c2691b12 0x26246a18d9308de)) (q (w 0x381c6e48de10482 0x26a46c4898d1286 0x9a42f689951b46 0x26746c98a70908f) (w 0x1a0c36586bf1312 0x19c423823d1332 0x3b46d6816f0276 0x105c208821d0966)))) (q (q (q (w 0x34540f98da31352 0x26342a985ed132a 0x38242f844b39b12 0x199c6e285f30c4e) (w 0x12a428b852b0cd2 0x11bc37b80911536 0x17b44ca80b51b26 0x388c11848478aa6)) (q (w 0x1b2c33f868305a6 0x105c20880051332 0xd046d189a9095e 0x2672118c98904de) (w 0xa6c12782670d4e 0x347c03388b70656 0x8c46f08e0f1c56 0x104420988471312))) (q (q (w 0x26a46c4898d082e 0x265468a81f31b46 0x8c625982690bda 0x361c3b786271bdd) (w 0x26246c9843b15aa 0x250c7038dc91bc2 0x368c4d484b30462 0x17b44ca8d1503e6)) (q (w 0x36244c685530f2a 0x34546518da704d2 0x9a61f28c7c8463 0x1ba4259c43b0941) (w 0x1a4a423c4670a56 0x2a0c6f088a1843a 0x2fac2bf895501da 0x154c11888d50b62))))) (q (q (q (q (w 0x215425c8d14916f 0x25ba25cc5ed132a 0x168424686271b62 0x255470e84c51b82) (w 0x265405a891b0972 0x23546d189a90bda 0x7b4608448d8462 0x38741858d1512aa)) (q (w 0x142c280840f0ea6 0x15dc6f0848d08ea 0x211c4c488b7088e 0x17b44ca80b50e2a) (w 0x187c47b878d0be6 0x371411888d50b62 0x2b2a23ac61b0c16 0x1f8468a89b103da))) (q (q (w 0x26246da87530616 0x2654233850b0a02 0x12366d189a90bda 0x31cc4ce87a104d1) (w 0x1c4c44a88150106 0x1a0c69c82d30a46 0x1204365867f1c56 0x105c2088009000a)) (q (w 0x8c42f68995095e 0x28d44d88da31352 0x33ec70e840e84d3 0x28c4a18db712aa) (w 0x262429584a9011e 0x235405a848d04d2 0x12366d189a90462 0x1af437b86dd1b75)))) (q (q (q (w 0x20c13786f88973 0x9a4715852308e6 0x205425c89891a72 0x1a0c1698713112a) (w 0x266424686bd0cfe 0x142d8855308ea 0x12bc20b84110012 0x23546d185ed132a)) (q (w 0x186c3058dc50462 0x19f2002c61f11ee 0x265420a841315de 0x7b41fa40098bda) (w 0x1400489908107 0x23c28184a2800b 0x2b22004c15b0b42 0x144d642698252))) (q (q (w 0x177c23e859e800b 0x11d66c58625098e 0x17cc00285651319 0x6da002c411082a) (w 0x386a246c1f90246 0x1afc33f44af8b86 0x24a225cc4170822 0x262405185b90e92)) (q (w 0x19fc4a1899d0d96 0x105c2088db70972 0x293c4c8823111aa 0x12e63868da31352) (w 0x1f2233ec1e107e9 0x26b4002878d0336 0xd0c34248b78662 0x303c581856905e2)))))))) (q (q (q (q (q (q (q (w 0x263431c81e10faa 0x26542088415116e 0x30c4d883d30bda 0xb2442044b98972) (w 0xd146db81f50d0b 0xecc17183f507e6 0x2e1c42a88f70f62 0x17b44ca89a31236)) (q (w 0x26c41e98331135a 0xe646d189a90186 0x37fc2be48b78972 0x26343c685b10aa6) (w 0x235425c8399116e 0x26444d680050462 0x12e668a8331149e 0x38ea45bcde51361))) (q (q (w 0xf0409181b7039e 0x8c446a80b5034a 0x12e44aa89ad000a 0x26542af8caa9233) (w 0x16c454a499d8bda 0x12344b749a18256 0x235405a83c11232 0x25544d680050462)) (q (w 0x26844c68dd10972 0x266425c89550f1e 0x8c446a85ed132a 0x293c4c889ad000a) (w 0x34540e788b6891b 0x3b41e081b70fc2 0x26344ce856911ee 0x104420a83411342)))) (q (q (q (w 0x1411888d5016a 0x12343c58a4f1322 0x9c434240b5935a 0x2c0c0fa83f305ca) (w 0x34541a287b307a6 0x26c43e487b10732 0xcc406188550336 0x17b44ca80b512aa)) (q (w 0x123438a878b000a 0x10ec6bd4005935a 0x30e2ac85a2816b 0x1a3a0cdc77b0d1d) (w 0x1da43bd86951b9a 0x123608c8e108463 0x12aa25cc08f0319 0x1e342bc45ed8146))) (q (q (w 0x1e541ae46858c26 0xf40c547b38256 0x130432b4855806a 0x23560e98c14916f) (w 0x1f2247bc73d0d21 0x45c1ae49198be6 0x6324b7c793047a 0x664075498d8146)) (q (w 0x267636286a29333 0xd7a51ac7190d21 0x291c1b54a958782 0x4c00e8896957b) (w 0x225a564c9d30032 0x346a608c117024e 0x1e842d085a308f2 0x8f419d8358982b))))) (q (q (q (q (w 0xc8e18d832298e7 0x31ee132831f053d 0x11ea63ec79d0d61 0x327635986b50f42) (w 0x328e26e85d30975 0x1ae2339c7a10ce5 0x2a32655c7310f3a 0x91268ac3dd07c6)) (q (w 0xf0447a4d1b807e 0xb141d9887c9a73 0x3e4086880e9af7 0x6400e88d69b0f) (w 0x20426c4c8e70026 0x626c9c557023e 0xda26d1c5290a66 0x7446d54da7948e))) (q (q (w 0xcd619a83469b63 0x34f205ac7910169 0x63a69ec79f0ab2 0x199a6dac0a30b86) (w 0x36ee2918db783be 0x8ca52fc61114bd 0x203441481571922 0x2ada6e0c83d1072)) (q (w 0x33a6e2c64307b2 0x306a0dac0d3036a 0xfd260dc7950266 0x16b466b4dc983a6) (w 0x373631c8a2c99af 0x29526e2c1471b89 0x7646074dd18b86 0x37862368bf09bbf)))) (q (q (q (w 0x37962a1820301a5 0x32e2539ca730b11 0x184c4d04dff8cea 0x1dfc1ae4e078f1e) (w 0x154c2d68dd49c1f 0x32de33a8cb69c37 0x24ec108820f159d 0x83e3f989150fc2)) (q (w 0x1eca108c4e90891 0x2e6a48acb930ee6 0x155c2b0493b84ca 0x1e4c1d68c728ac3) (w 0x78c0b74b9b86de 0x120e241866283c7 0x1acc711c50b08f5 0x1e4421d85809c57))) (q (q (w 0x2e9e0ed8ba69c77 0x61a5d0c5c71741 0x145c3334e3d8146 0x1e5e36d87969c7f) (w 0x9f271bc1591c6d 0xfc2244e4180ce 0x39162dc8a709c87 0x154c3c685ab1809)) (q (w 0x15ec3c8881e980b 0xe6440fc57d0376 0x83e10789369c8f 0x21ba42fc85f10a5) (w 0x1e1c62e4417882e 0xe4e2a9839290df 0x2d249bc12b1821 0x170c24640b58b5a)))))) (q (q (q (q (q (w 0x26863ca89a0891b 0x266a608c5b91c6d 0x1afc5ff499b8b7a 0x2fde35f8bf697ff) (w 0x35b262ec6bf197d 0x1e645e74d6d8f32 0x36063c88d80979f 0x363a6f3c5b71bcd)) (q (w 0x171c38e4d8f8f32 0x32163ca8c848e3b 0x211a63dc6df18f5 0x1bf465148478b5a) (w 0x31ce3c98c729947 0x24524b7c37512dd 0x1b7c49d491586f2 0x38de35f8cf29277))) (q (q (w 0x158252ec79514b9 0x77462045618036 0x29e62dc8a789883 0x3592611c12b1845) (w 0x1e546d74d65807a 0x39260f78da09b5f 0x1ae2725c6c310ed 0x25ba35ac6b50ede)) (q (w 0x1b0c62146b9867a 0x29762ab8a5c92df 0x3592411c4d51045 0xf46734c4386e2) (w 0x89c5414d65894e 0x361c62885649c9b 0x147c28c80711862 0x83c086848b091e)))) (q (q (q (w 0x17d42fd84ba98a3 0x83c07d8c869c9f 0x300e00e8c02990f 0x2ba2728c6bf1b85) (w 0xb9c1c380d919da 0xdac13d8349068a 0x83c12b833115e6 0x9ec165834495d3)) (q (w 0x2ba612b833115d2 0xcc457480230691 0x1b0c13e8ae9800a 0x1bfc113867104ae) (w 0x1bfc5744e5392de 0x95c361827d12de 0x8bc1a44ae98ce2 0x964036827c9cab))) (q (q (w 0x396612b836a9caf 0x5aa33bc6770f01 0x139c7214e5b828a 0x15440a0858a9cbb) (w 0xc9272fc4570b17 0x31cc14e82a105f2 0x21046804325847a 0xd9a420c20f062e)) (q (w 0x1a92680c3870712 0xbac1738b419682 0xfc345844a9cc3 0x23420e4e639b16) (w 0x8543bf8033133e 0x39960a6816a933f 0x159a166c9fd0599 0x5042c44e678eb6))))) (q (q (q (q (w 0x39ae36e84a69cd3 0x39b60ad81591149 0x2762737c6cd12a1 0x29d46da86331452) (w 0x1ff44fb4a75938e 0x283453a8a370c66 0x56c03089e90d76 0x98c18281850276)) (q (w 0x22941628d61011a 0x286411d823706a2 0x1df43b98371127a 0x1a9a030c33b067a) (w 0x16a473386270906 0x15b43d284810b96 0x271c2dc89e8860b 0x27dc2fe83051496))) (q (q (w 0x1af4506818d0ffa 0x93c133805f00c6 0x229404682970542 0x49c0958a8b121e) (w 0x1841ab80ed0246 0xd043b9877f067a 0x4e2030c371081a 0x3352182c015001a)) (q (w 0x15642d443518266 0xce41b544838f3e 0x200440d810e8b97 0xb2411a4a4b841e) (w 0x33560938d5494eb 0x35560ac81170311 0x63a733c14d1579 0x11d2738c5bf040a)))) (q (q (q (w 0x2fec14b8b4904ca 0x62c0e18401099a 0x443ca818f1b32 0xee43b98097001a) (w 0x4ac11d8357076e 0xdc460d877f1ba2 0x4ac11d8d6288eb 0x18c451b4b4986e2)) (q (w 0x306e4e289e71416 0x612180c301052d 0x11d42d88b4917f6 0x11d61b8812b012e) (w 0x132c20c86250b01 0xca414b4b49897e 0xcf45a4805f1ac7 0x1e541ae82190efe))) (q (q (w 0x16026e8c3b70772 0x13042f18e738896 0xee43ca87eb0f82 0x18cc4f447c1875a) (w 0xee44e24e758c72 0x39e63f58e749cef 0x1fac63d87a30ced 0x2c9450e46779786)) (q (w 0x1e543e086768f47 0x5ec6e8834f0b62 0xdc423a85c30b8a 0x39e451b46778256) (w 0x39dc36f89e71416 0x107402f83291c02 0x374410a86770aae 0x170c23a83710256))))))) (q (q (q (q (q (q (w 0x5ec09d83b90b62 0x17c20182968cef 0xd7410c877f1692 0x5ec33b86b9047a) (w 0x11d41b8812b0f2a 0x6120bdc3b70772 0x2d240468677880a 0xd7410c877f0f83)) (q (w 0x4ac3ca86b9047a 0xedc1dc847506e2 0xcf43e04dd182f6 0x1e541ae82190efe) (w 0xee423a83710256 0xdc433b47c1876e 0x39ca33bc12b02f6 0x364c0cf84c10bca))) (q (q (w 0x2d22739c7950aae 0x8540958795133e 0x19dc0468e73133f 0xedc0bd8dd10f82) (w 0xdc409583b9075a 0x28520bdc5c308ea 0x1d3c14f46778fe6 0x1823e0c09d172a)) (q (w 0x77c33240619836 0x112c2c085f3118e 0xd6c3bf8dd30b86 0x39d43f987950256) (w 0x2e561b885b10fd6 0x29844f28a371411 0x31ec0c2813b00c2 0x1f045ca84bf011a)))) (q (q (q (w 0x157c2068ad10606 0xd6c19e8c710b86 0x17143ca812b06e2 0x1fac73a87f30652) (w 0x148c4e240618b62 0x804181c8c70cce 0x1fac73a8061039e 0x16c42e184750fe6)) (q (w 0x19dc1ad833b058a 0x31c40958357046e 0x1861b8817b0f2a 0x2ada0bdce750cc9) (w 0x1f060aa864307ca 0x276c3e087eb13ed 0xa5a030c0610b62 0x38044cf4a6184c6))) (q (q (w 0xee423a8371053e 0x63a4cfc23d076e 0x2972568c401051e 0x8f414f899f0146) (w 0x4ac1b8806115a2 0xc8c53082c4933f 0x70c5a484cd011a 0xedc10c877f067a)) (q (w 0xd741da83b9075a 0xdc4095879506ae 0x63a191c06108ea 0xc8c14383ad880a) (w 0xed603083710256 0xd6c6d48beb1815 0xa1c0c5805f076a 0x1841b8812b0f2a))))) (q (q (q (q (w 0x23455d43b58646 0x362c2bf84190896 0x1e541ad877f067a 0x18423a83710256) (w 0xed4191823d042a 0x267c14a83ac88eb 0x4ac19183b508ea 0x22b2030c06106e2)) (q (w 0x1c4a14ac1d503be 0x1d6c341867f05a6 0x4c00e88ae8647 0x1f221d6c8c30032) (w 0x16ac34243b58c32 0x18660f78d3a88eb 0x1a1608f8c0d14b9 0x267e02f80630b41))) (q (q (w 0x298602980570b41 0x2b463d0846d177d 0x2d261f2815506d9 0x18f60a3863d0b11) (w 0x118a521ca430fa1 0x1b2c245446390ce 0x28c61998a30972b 0x30363b3877b0b01)) (q (w 0x199260dc1471bd9 0x2cba69dc66709aa 0x83c5e44b2f841e 0x30e61078c389793) (w 0x2012400c20f1001 0x83c6184805841e 0x203e107880e9863 0x203258ec20f1639)))) (q (q (q (w 0x83c41e480d841e 0x20fe107883e907b 0x202a41cc20f1071 0x83c41a480b841e) (w 0xace10782b2906b 0x173a67ac20f19e9 0x83c54645cf841e 0x9e61078278951b)) (q (w 0x31a2660c20f1981 0x83c6894c69841e 0x31ae1078c6a9a27 0x2162667c20f199d) (w 0x83c61e4859841e 0x34d61078d34987b 0x345222cc20f08b1 0x83c19a4d15841e))) (q (q (w 0x361e1078d86866b 0x2792107c20f1b81 0x23726e0c8e90b62 0x37066e085af0b8a) (w 0x20c6406883104c1 0x72a6e8c8691101 0x195a024c1c90092 0x7144ef41c98bbe)) (q (w 0x32da0e2c9b713ba 0x1ba456a4cb78dae 0x3806406883c9ba7 0x39ce3968b1d1135) (w 0x39de66283131519 0xa5a73cc3d90cf9 0x148c4634e7b813a 0x361c25d4e7d938a)))))) (q (q (q (q (q (w 0xb7416b87529cff 0x21c40088129d03 0x8cc406882a810f 0x4c00c88f89027) (w 0x12ea741c9f1003a 0xf2413c4e85901e 0xd22743c3f507f6 0xcc14c4e89844e)) (q (w 0x85c5984e8b853e 0x305423e85a09663 0xd1c01588129d1b 0xdc46a54813868a) (w 0x3a4611683449d1f 0x1e8413384790d6d 0x2b162dc8ac49d27 0x1cb274ac0d91495))) (q (q (w 0xe8c5c34e9785d6 0x3a662118e84970f 0x10f409485c30af5 0x15ec01884a29d37) (w 0x5341b44e9d887a 0x1b6c6b64e9f8662 0xd243ae8b0c9d43 0x3a9603f8c989d47)) (q (w 0x1aea753c3291299 0x1b347534ea995fa 0x1a3c72186909d57 0x390e38487050986) (w 0x3a9a756c24f0d65 0x1b5c6fe4eaf8da2 0x37f638487050f22 0x2a0a758c5231931)))) (q (q (q (w 0x1b4c3594eb381da 0x3ade11382809d6b 0x1ec4e085c311cd 0x1dfc5f14eb980fe) (w 0x4ac6b0835b1b52 0xa441414ebb8f2a 0x1ac2141c7090e0e 0x357c148c6b300c6)) (q (w 0xcf42bf81c10506 0xd5c1ad87730efe 0x1e5438487070576 0x1c2438382909abf) (w 0x3afe09188e69d7b 0x63c14185971d51 0x1c1c0938357030a 0xa0e5ef8709057e))) (q (q (w 0x9fa754c2f10e59 0x89c1664ec184ae 0x63406f818e9d87 0x3b1e12b8af29d8b) (w 0x28e2753c6c71d4d 0x1ec64c4a3984ae 0x10ec3c8868e9933 0x19a2764c7090e0a)) (q (w 0x75c0b64ecb8bfa 0x1a4410e8d0e9d9b 0x1c24382830b0ea2 0x1fe45088ea7129a) (w 0x3b3e082816a9d4f 0x2852768c6390cc5 0x2142753cea70f16 0x3b16762818d02b6))))) (q (q (q (q (w 0x35f63cd87851af9 0x2142753cea713f9 0x95c7334ed38232 0x95c1f2836c9dab) (w 0x19c7604ed78276 0x102c0c64ed9929a 0x1b0c76b830b1db2 0x25343f58a191d4e)) (q (w 0x27047528ec09daf 0x1b0c1858ed70b72 0xa02752cea7129a 0xc4b382271932) (w 0x19e41858ea51b12 0x1334109894d0d86 0x3a9675384c30992 0x253276bc6c31d81))) (q (q (w 0x39344b34c999932 0x63c76280ed024e 0x326447385b5040a 0x3b16753894d00ce) (w 0x3b5a76cc2270695 0xc2c75289f11d8a 0x13242668213129a 0x3b02752cea70986)) (q (w 0x2534361830b1932 0x95c5804c999d4e 0x3264473837112ce 0x3a9c361830b1d4a) (w 0x95c5a44c99929a 0x253464c87eb1432 0x32663f28a149693 0x2d22752c6f11d91)))) (q (q (q (w 0x1b6c5034b498652 0x1fec4f84ea79692 0x1c243838ea71ada 0x1ad2753cb49140e) (w 0x18c47334ec588a2 0x1ac412787a113c6 0x3b5e38487070d6a 0x2702231c80f08c5)) (q (w 0x20fc42b4eb19d62 0x28546ed890890af 0x3b7601e84489db7 0xd643488ec312cd) (w 0x8743598a3b0ec6 0x20413f8281049e 0xc2c7578329129a 0x100c38487050e0e))) (q (q (w 0x36247538a11080e 0x281c26184c9099a 0x27c251dc7511692 0x5342c686310ffa) (w 0x1ad43ce84511432 0x27046de89e30d66 0x1c1c38487511476 0x13346c48b49140e)) (q (w 0x259a6c4c4c30992 0x3aac1ac827b044e 0xaec18582cd0492 0x13242668ea71422) (w 0x93c20384030986 0x2bf400687730ec6 0x3b0e4a68d89057e 0x9142108aa906b5)))))))))) (q (q (q (w 0x37f4348868f13a6 0x1dcc57e800d1d86 0x1c1415f82bb0ec6 0x36f44f184070806) (w 0x1c243a88a3b1382 0x36245a48a070e0e 0x28ee75e8afc880f 0x1d4415f8d89080e)) (q (w 0x2db2203cb49140e 0x2dea554c36b0ebe 0x1acc358824f08a2 0x101e19484069b13) (w 0x1fee3fd8d6d1d05 0x3ada761cdbd1381 0x1b4c4e082cd00fe 0x132426186bd0dba))) (q (w 0x1d8c34842cd899a 0x87411386b313fa 0x1fc13f8281049e 0xeb4382830b1d5e) (w 0x2844194894d065a 0x1c245a48a070ff6 0x1c1c26184c9099a 0x1d6f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,67),(4,534855084371945943980223701127),(5,9408879931166014644392),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(27,125355601207437),(36,423372451980984327),(48,8265100717857529208985),(65,436884902144081949),(67,178283314408939000453610389508),(84,17114513494),(87,62871706577752443885592712),(90,1031445275377049801),(97,9076798003793396162710),(116,8560262141533687939208),(137,3837283095438648746009),(179,1032256),(189,1144031959606591520),(203,4362510361),(205,9003074085041039106244),(208,9076770979996205965462),(209,68010047216058627024666772),(214,981897982156210240),(216,1139528917520589001),(218,62870636581021727692275848),(224,108312969494662),(225,5111771402567281864138860839272596),(226,574468863618817452035002777672),(227,972895727079120967),(228,1144037465621504206),(230,972895730300346391),(241,130618134431408136),(262,579421832775745762476176982148),(263,144296340689158281091032394228289358675972),(264,1067469673342738564),(265,981902380337037398),(280,70126147096801536703266948),(281,10773348923201055662084),(282,10773348927599370608644),(290,810742502202318980),(291,1026919682631073957),(292,1026915284316102788),(293,1026919682362613892),(294,1026919682631049348),(304,10847144907794660253702),(308,73752924578172770226217093),(309,126455515512999),(310,126455515504774),(315,14362878038),(316,14905446628855839596585),(321,2743311563229991890439851896429147944184234117),(324,101716705206406),(328,9076870068535266394247),(329,73751411787513494880026761),(330,85771571437601),(338,572024229395554336),(339,3837283095438514528281),(340,4021809092317285990449),(343,69825297129531),(344,1144020420103487504),(345,1806001728584532012),(358,71032989125458466867322897),(372,9335065929974743187604),(375,3355828239),(377,8117540287063462060180),(382,9076843046387410083975),(384,72240106916522971331068040),(385,9298059812246435643424),(386,954862087519248519),(396,17114628196),(401,13429698115552707969092),(402,38884624962770200765417829327782944904),(410,2150098844208105591415719610859524),(424,7859209291242790887558),(427,846777897163456660),(432,6936804533563372576901),(433,571992890025566240),(454,56631627472937),(457,1121518367436087446),(458,9076897086833086128283),(470,981897982155816976),(473,9335106447525364908189),(474,76473782561670216627486877),(479,9335106447525834768546),(481,69825498578976),(495,69827176415291),(501,17047224511),(502,122607224676495),(515,129205569724568),(519,80273342496835),(523,224307217989731),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(536,11953868503918762827780),(537,2150183033198643116711202311913476),(538,11953940565911115702276),(548,954875284611965060),(549,1026932878649892996),(550,1026937276696404100),(551,1026937276964839556),(556,17614177713508382658974751463701684228),(560,12027664488512367419398),(561,252563344724350999821138575364),(562,12027736550504854511622),(570,9335065929424987373764),(573,963883583378350214),(574,1035941177416278150),(575,1035945575865442438),(577,9408839397120100843670),(582,1031441426146336915),(599,8449599694788474871961),(601,70126147119328882568274118),(604,65289410679057909309161607),(605,15053020595190753755202),(607,923326993851793540),(610,932334193106534532),(613,986377388634980484),(615,119860593524899),(631,1067447680156934276),(636,9408947493957323702462),(667,8302034753247350726816),(688,65289853477490068022427795),(701,990910679573102740),(705,4161183766),(709,47833453633555),(720,999917878962077846),(723,1013428127551529110),(741,2550317075),(743,21103644601263457654040081686669410348),(748,52232909922324),(750,119687567288493310613225538),(758,70125667467947571225632921),(759,786499),(780,292766964148019217),(798,50033618206745),(825,1040449725718405270),(827,1925313),(830,53330676531260),(834,65289853472986468395065491),(841,1062977070777794724),(844,172881056695185275556332245608118544809988),(853,1076488417469587590),(854,1121523314164293729),(858,1071984270166769830),(860,1031423831812808851),(904,200118431940684),(905,200118431744044),(909,1139541011276013700),(910,1031448023216103557),(912,71637304344289428509073540),(913,1135037413527748780),(918,1648378493358686254),(919,1648386740299874350),(925,1144045712428351662),(971,140204444541154),(977,9372062948129248084000),(985,7859141737249454194841),(990,77078097897519442973646995),(992,1040471),(1007,136904499511396),(1021,5050909320894186727917639878410433),(1024,1751936540138848260),(1025,1134992874514653269),(1026,1769950938648330244),(1027,69826370846779),(1028,9335097462319832473764),(1029,1751958533056086060),(1030,1823994134176776196),(1031,1842008532686258180),(1032,7748447747163028619411),(1033,2028404386586195586886435954900998),(1034,3350793),(1035,17114792056),(1036,1144037465621479623),(1038,9003002018100078477460),(1039,4462664967283387205360403575185556),(1040,69825297129494),(1041,468429892288651341),(1042,3350811),(1044,3252517),(1046,3350821),(1048,252559716987521837668862312452),(1049,3350823),(1050,1769972931565568044),(1051,14352044320389790793794),(1052,1783483730447679532),(1053,14499618272979467206722),(1054,1819512527466643500),(1055,1842030525603495980),(1056,1176501089039917271056484411686916),(1059,1031442526463713481),(1060,3355754521),(1063,3350845),(1064,129202415255684),(1066,7969880750134456926341),(1067,33551602663459632861003820),(1068,4021732513529488326700),(1069,3318085),(1071,2679109),(1072,69826371108929),(1073,3252551),(1074,3318087),(1076,14794766178158820032578),(1077,14942340130748496445506),(1078,14610298737421724516418),(1079,1121517267924459668),(1080,3187055),(1081,121504558489632),(1082,12433582936723997425730),(1083,468430992873914404),(1084,2150187984959095415146879673450502),(1085,3318097),(1086,9335151509363249086651),(1087,1040453574143418569),(1089,3318109),(1091,80273342496875),(1092,756685010740740136),(1093,1026900988382969956),(1095,900800198816596040),(1099,954843394345042004),(1102,864771401797632064),(1104,1062977070777794597),(1105,138548264091780),(1106,1143994578694602878),(1107,963850593599782998),(1108,1035908187637710950),(1111,657604719426961424),(1112,756683907134595081),(1115,1144037465621381325),(1116,69825498579009),(1117,13423353928),(1127,833265441161150488),(1130,69823350874141),(1131,684627416702812184),(1147,9003087595839921340580),(1148,1008886589873487968),(1162,9187523500931043066009),(1164,9335178535360133562461),(1166,810728206269186100),(1169,70126220906306276918108296),(1172,8523368657784785150088),(1177,1117012568382709880),(1179,815235655193903188),(1181,1108012515215138985),(1186,38884340957047103400135936313234882695),(1195,54429382639636),(1207,60480052568105),(1208,3984965149812410720297),(1221,3837377668281373466665),(1222,65289410679062857581273238),(1223,1134992872366907445),(1225,1026930674324283433),(1227,8449581680390435315848),(1228,66196437058138960729112723),(1229,1031448024021803144),(1230,4464607518428148342854),(1231,999917878961823879),(1232,990910129817165977),(1234,1117012568181407864),(1235,4161183769),(1237,1116972980930379896),(1239,5839003698),(1241,623990997887383082222459519124),(1254,604183655912936430039030988932),(1296,4362567712),(1297,4362567709),(1298,463922444504809545),(1299,382835107532316694),(1300,6308946005),(1301,6346436656813730635925),(1302,69825297276990),(1303,53332152991769),(1304,382838957635182617),(1305,46733271146521),(1306,9003056068993060544676),(1307,463922444504735766),(1308,56629009915929),(1309,74357608920976456554971303),(1310,47830903496724),(1311,8523538485),(1312,102265387180181),(1313,69826370846742),(1314,69825297104918),(1315,51682885394454),(1316,5838979125),(1317,163423802254450952530827460612),(1318,9408839395470833500310),(1319,712771),(1320,8523538517),(1321,73752444949314405024301189),(1322,7969952822025367494789),(1323,35737684910105),(1324,130304208306228),(1325,130306355789908),(1326,8412688192242479177875),(1327,73752777004220180550230217),(1328,999917878961578119),(1329,8302025742199402438809),(1330,274854729019115366590001463342),(1331,977365238222078024),(1332,64987179143083960426365063),(1333,468429892154327076),(1334,9335151507164830122180),(1335,73753182891143743537709225),(1336,8523368657784919367830),(1337,572017632124526614),(1338,10773348927599706152964),(1339,6863004042621361627236),(1340,70730610069669692843434119),(1341,69827176415297),(1342,8412724170455587283040),(1343,689132662241525788),(1344,9113790554088039424148),(1345,3557064724),(1346,9335178535356911689821),(1347,7674552683927042113669),(1348,139104663273524),(1349,9371635122109512581172),(1350,262470492037476332793191841836),(1351,9002857885867424587923),(1352,9002970478057333629075),(1353,7933005284632488460420),(1354,76473560916982665657426068),(1355,4026966036),(1356,9335025395928627650708),(1357,8560262140434176327816),(1358,977365239832690760),(1359,7969952819276588228755),(1360,572010484829126688),(1361,8117540287063193264261),(1362,725165861937872960),(1363,1044936279962443912),(1364,391851653038546966),(1365,68010047053911997807755400),(1366,69825498669118),(1367,46733808001044),(1368,8523301086745796616327),(1369,1144045712428294318),(1370,9224371956933029240979),(1371,572008835561537558),(1372,65288783476248604570755208),(1373,7416460413525734768776),(1374,51682885287958),(1375,69823350751254),(1376,4362485798),(1377,7969952819276588228756),(1378,64987179116064012466552977),(1379,8560262138234816569353),(1380,981901280825409620),(1381,69823350833184),(1382,4362567728),(1383,69823350849574),(1384,8523409192380991725769),(1385,65288783381671362859958405),(1386,8560320698775009566884),(1387,74357940935341590908985522),(1388,8560262140434176311432),(1389,16711352344),(1390,53332622934081),(1391,66498484090639526938181777),(1392,69825297129510),(1393,16711843924),(1394,69825498456112),(1395,139654888955999),(1396,463926290513469476),(1397,4026966052),(1398,1135032463845400645),(1399,572010484829143110),(1400,454914145604223049),(1401,4161183782),(1402,62871706505693199774892168),(1403,81919790981188),(1404,3984965149813551693844),(1405,3984965149814021595204),(1406,95668787273862),(1407,109413085282471),(1408,3837377660034230853670),(1409,69823350874150),(1410,42041825443638678169279933591151755396),(1411,436895898602479645),(1412,8523235366),(1413,8523825246),(1414,3726683695789549985833),(1415,8412616123095850721344),(1416,9003056068993060806852),(1417,572010484829044761),(1418,47830903496712),(1419,53332152623112),(1420,810733700538114069),(1421,114905475416096),(1422,1787965337157812228),(1423,9187541525778134745284),(1424,414377898519330836),(1425,3726571104149598183449),(1426,69825498677280),(1427,184665178586136593),(1428,8191327264457340993574),(1429,74357940935341591244529842),(1430,8412616116498780954676),(1431,314473646127153998484904353836),(1432,8634116660276118233255),(1433,46732801245209),(1434,62871263824369476659413128),(1435,436899746289025041),(1436,76772102775329066481950752),(1437,139654687866944),(1438,9003056068993059692581),(1439,136902083592256),(1440,495453140528119846),(1441,554002134774620228),(1442,454914145604149268),(1443,3837251568591855493145),(1444,129205569724519),(1445,8633927506343123763357),(1446,17047691390),(1447,2039934),(1448,436895897662758932),(1449,9335151507164830122148),(1450,382843355278901268),(1451,9002839869819446468756),(1452,382835108740366361),(1453,53332018634777),(1454,66497856775238581375606917),(1455,864776896871931929),(1456,69825297104947),(1457,436895898602676292),(1458,16913473600),(1459,8523137049),(1460,436895898602283028),(1461,9297861628023502684180),(1462,47834259308569),(1463,436900846605959197),(1464,122602056810528),(1465,17593863831559),(1466,328780366661976069),(1467,3557081110),(1468,9187586561773334503608),(1469,47833453740057),(1470,8560320698775009263749),(1471,328785314934104086),(1472,2147688456),(1473,238708374114467845),(1474,3726571094801937383432),(1475,382841706011574301),(1476,9408812373322977427551),(1477,8449599696438547349637),(1478,3726571094801937383449),(1479,16711581748),(1480,136901614051380),(1481,9187586561773334364313),(1482,4464566973385440542788),(1483,9335025395928627650713),(1484,4362510374),(1485,1031430430090764457),(1486,53332622934045),(1487,9187586561773334241433),(1488,68009493773195773224362132),(1489,9187586561773535666329),(1490,69825498677313),(1491,53332488675353),(1492,9003056068993060806820),(1493,119859250946199),(1494,9002984003701568995476),(1495,1121523864994226360),(1496,69823350751257),(1497,13825794191),(1498,38387453524891684802445374),(1499,4058752127208035762198),(1500,8302003217603390636168),(1501,1121523316177813670),(1502,74357239914028594649227462),(1503,9076811514592278274246),(1504,3837377677628094578708),(1505,106115557138606),(1506,121502545199136),(1507,73752887558569537844977832),(1508,314470321470415540720478142508),(1509,468430991665971238),(1510,9076870068535266418854),(1511,9187577554024458166456),(1512,65288783413198209519108231),(1513,604180027954741832651149353093),(1514,7969822190145161576581),(1515,972894630654935133),(1516,9187586561774408368312),(1517,1121523316177961144),(1518,6936804533563037032601),(1519,846777897163235461),(1520,1035937873579024425),(1521,7969952822025031950489),(1522,1022420481855627428),(1523,1022418282630906004),(1524,8781690634858913120422),(1525,968391031027835033),(1526,9408911461862038323366),(1527,8302021240249378193558),(1528,1040457422433992870),(1529,3837283095438514528273),(1530,8449437547608159715461),(1531,544996034964398118),(1532,9408852906269715611798),(1533,14362534021),(1534,15101067328),(1535,544992186539229222),(1536,9335151509363249086587),(1537,8634058124478226407589),(1538,1139534415213011092),(1539,9076870068535266418886),(1540,73752444949314401467441285),(1541,963869838073323654),(1542,1022438075987951764),(1543,69823350931488),(1544,1040449724912705683),(1545,8302007721203017785480),(1546,69823657410009289765077124),(1547,40546200519853740955700543665076764820),(1548,9371972920119111884869),(1549,47833118089224),(1550,9371972920119112179817),(1551,8412670170691841892436),(1552,7859263343234412232836),(1553,544758907138954726934582444164),(1554,8412616116501197168692),(1555,1135032463845695593),(1556,5839003701),(1557,4362510365),(1558,4161159193),(1559,122408425186410819356295234),(1560,262468981064678267941168398340),(1561,436895895045480456),(1562,465521072037195040879723323460),(1563,382843355748802580),(1564,2150190453584585897409895756611588),(1565,35737282355232),(1566,1787965337627713540),(1567,119688342092277903713206338),(1568,4362461201),(1569,7969880755084138324101),(1570,53332421550112),(1571,53332421550148),(1572,8523702366),(1573,8523595801),(1574,1144034165945630846),(1575,436900846203641888),(1576,144297005506027315841188187230833469628437),(1577,74357719596934553157574822),(1578,279250666902462485),(1579,16711975012),(1580,16711680064),(1581,4160954387),(1582,544992186538844167),(1583,572010485097168925),(1584,572010485097603104),(1585,17593863929875),(1586,5570543638),(1587,2147688468),(1588,32038784983802034472189980),(1589,207993875794555023565875363844),(1590,887303695062114436),(1591,131400163115070),(1592,1098981675520925859),(1593,8449455565305607004329),(1594,468430992873930793),(1595,69826371133502),(1596,8523726945),(1597,1040432680737775752),(1598,9408911461862038323398),(1599,9335025395928627847325),(1600,9408812373322977894601),(1601,1139528917520195737),(1602,8117540287063797440645),(1603,14942159953224739758086),(1604,9261364504478491115668),(1605,8523227183),(1606,328785314934104084),(1607,609136625549340423124380074134),(1608,27490542338055),(1609,74357461274957479163379847),(1610,626473226745202394264494555156),(1611,22542136057863),(1612,17114685633),(1613,4624934147632914851794182187778205),(1614,589329584920792348176835461254),(1615,3837359656632179630088),(1616,3837377684776262672452),(1617,15053034108739421585474),(1618,9408965508355497582782),(1619,16443154516),(1620,69827176046639),(1621,1148545463832068262),(1622,69825296998447),(1623,4021795574921199894572),(1624,8523395679932775022793),(1625,4021795574921199894577),(1626,22542136057873),(1627,9076870067985376272585),(1628,1148544913740849353),(1629,69825498456089),(1630,225202523840102409),(1631,468430992873545735),(1632,32038895664264827462058000),(1633,3984965149810598518789),(1634,262470492148165809933201719312),(1635,468430988847120392),(1636,200118431744049),(1637,1135012667737251865),(1638,136902083354649),(1639,25390246441303524251942918),(1640,3837107435808439205893),(1641,4362469408),(1642,65288783476248604302254213),(1643,968391031363379333),(1644,40134926139417),(1645,9298118379386046660742),(1646,81915763957782),(1647,8523395679932774949014),(1648,468430990793400358),(1649,70125667467947571359654023),(1650,27491079413798),(1651,574473094970082794893887996036),(1652,74357498236005667501834374),(1653,8560262138234951311495),(1654,468430992672219143),(1655,3837386693622905561120),(1656,382828510462550021),(1657,486445941273698340),(1658,262473817100029646078455365636),(1659,3837386691975651647561),(1660,3837386691975785865248),(1661,8560262142083443769477),(1662,69825900912665),(1663,106115557138460),(1664,4094124070),(1665,14228660308),(1666,574473094970082798742581878982),(1667,12953288732),(1668,486445941273698372),(1669,980480551227314684194674253890),(1670,73752444949314404689027219),(1671,468430989316923428),(1672,65289669010057028514799751),(1673,17614157431096058850378155918396276740),(1674,314468809833471633322033012780),(1675,9003002018100078518420),(1676,1144052860663341242),(1677,887308094182588581),(1678,16711860310),(1679,3837359656632179695633),(1680,3837359659931050475552),(1681,292768063793922070),(1682,35737282281494),(1683,4362485785),(1684,8560081976655522889765),(1685,53331616145440),(1686,3837386682078973206596),(1687,12027664488512367419431),(1688,56629211316271),(1689,56628204453895),(1690,17614360195764927892965315670062546948),(1691,468430992672694351),(1692,9334917296341484306460),(1693,53332622811168),(1694,1148538315999994054),(1695,70124486754715918167769221),(1696,454914145603756037),(1697,7859218307238809895077),(1698,436900846606229533),(1699,7674638256168252801039),(1700,9187451443338951557268),(1701,65289410679069454651039877),(1702,122604070322238),(1703,3837377677628094857224),(1704,1035941177416278153),(1705,1067410293070250052),(1706,65289927187903518518485139),(1707,9187586568371612352696),(1708,63778253305456582278062212),(1709,4990042280206309504225034221305990),(1710,139099495727144),(1711,4766938250446145814257880314290324),(1712,7969822190145161560199),(1713,7121271967703197057160),(1714,574473094970082794893888102536),(1715,9003002020299101733012),(1716,7859159753297432559764),(1717,9003056068993060610221),(1718,9187550532977523703905),(1719,9003074085041173471396),(1720,1121526065091354820),(1721,9076770979996407218326),(1722,616560638343416474999018791060),(1723,1121527164602982497),(1724,257522057164271571865268944962),(1725,5132053815798301307210009802981533),(1726,1121522215726686392),(1727,3837377684775725768740),(1728,8449622216635707965641),(1729,9003024538847128756372),(1730,8449437547608159789189),(1731,15089819494550180372486),(1732,74357719601440902301278233),(1733,9002984002601856114836),(1734,75566940623003906559590578),(1735,9224493560170953719986),(1736,4362510358),(1737,959366236768223379),(1738,10133970997),(1739,74357129233564152390754357),(1740,9003002018649834406021),(1741,9187469459386929922181),(1742,53327991848968),(1743,7969862718693315870856),(1744,292768063391268881),(1745,8634089656273023344775),(1746,436895897662758937),(1747,51682885484566),(1748,73751743860435318383739014),(1749,238708374383042582),(1750,436884899660742676),(1751,544758000333941088814342766726),(1752,29139004497942),(1753,74357719601440902302261449),(1754,64382716314351885700243604),(1755,53332622835729),(1756,8449455562006065258644),(1757,53332622778385),(1758,8781695141208057897161),(1759,69823350775825),(1760,977398225181523992),(1761,3837386693623106936873),(1762,69824827367449),(1763,4464440867097980248072),(1764,35738289143837),(1765,8523368657784919343254),(1766,69825498603582),(1767,65289410679062857111486612),(1768,12876304794493026664514),(1769,1031448573777617060),(1770,8449581680390569533588),(1771,70126220946839223790018693),(1772,70126220906306276448305288),(1773,9335178530960543547549),(1774,62871263855893024783581320),(1775,69823350931481),(1776,1040457422434017446),(1777,56629211340841),(1778,8301827550826086908040),(1779,9187518998432538239112),(1780,8523259929),(1781,8302007727800557535380),(1782,35735805804552),(1783,9076798002144061571207),(1784,8191327264457945694343),(1785,53330676531248),(1786,6510092336),(1787,1121518367436087431),(1788,75264266387692935362191528),(1789,74356907868128918665224327),(1790,1058472921394749641),(1791,1148544913942175945),(1792,262463237744553761983627837444),(1793,292763116192899092),(1794,35737684910100),(1795,9335065929424987136153),(1796,1130525566757953671),(1797,292768064666312729),(1798,1040457422433755271),(1799,9002961468658854166676),(1800,8449581680389965119635),(1801,4362567705),(1802,35736879628305),(1803,103908211408928),(1804,8449599696438547783828),(1805,1031442526463664276),(1806,968373436022988947),(1807,70126183868677649702387846),(1808,9003002018649833898131),(1809,1076477972109123718),(1810,8191327264457945718919),(1811,9003056070092773687460),(1812,7969714099905612644361),(1813,4990047236500344315685013342699654),(1814,69823350931504),(1815,70126220906302428560302276),(1816,8523235350),(1817,69823350849558),(1818,75264709168100248393285801),(1819,544994935452770340),(1820,75264266387694584629633192),(1821,8449599694789079015572),(1822,65289410611503914898604180),(1823,114905475432480),(1824,617050326306177060),(1825,9003069581441411743944),(1826,8523364151435908554902),(1827,4462664967283387205345010210996285),(1828,292768063391211537),(1829,463926291520102436),(1830,55528894308372),(1831,123314344747336099095494722),(1832,4464575992129231691817),(1833,56631627259945),(1834,454892702778163205),(1835,3837386660635610390535),(1836,56628204609558),(1837,1677885448),(1838,995412079304810661),(1839,463918595274121235),(1840,468430989384081446),(1841,4949484888639168088682494141178004),(1842,47830433693704),(1843,51682885287961),(1844,423386199231766547),(1845,8523368650087532626056),(1846,9371914347487110922366),(1847,9371702663459204046949),(1848,68009936535594184767340680),(1849,274853519207743932435632537604),(1850,139652338819167),(1851,144294679032498808326202026140991415001134),(1852,69825498456124),(1853,55617081717386495296479377),(1854,1135017066924613713),(1855,2150158272886700134584118252052486),(1856,1071984268623061157),(1857,1008926177124515936),(1858,262470492037476332790507159556),(1859,14905446628855973748768),(1860,454892702778335252),(1861,8560118009301034123397),(1862,4503229787095005882048728666259588),(1863,65289410719601851297374341),(1864,454896551270432813),(1865,8560329705974398263431),(1866,163423802254450953630540414980),(1867,1648378493358686257),(1868,17614096571487847391846150224063021060),(1869,990909029500002437),(1870,66498890031625530464845957),(1871,47832916992025),(1872,1121527164602957921),(1873,30528070476178062726955028),(1874,1058471820809281705),(1875,136904969822385),(1876,1648378493358686247),(1877,8670839006686471856229),(1878,9076870068535266394151),(1879,8670839006686471856201),(1880,8670870540683714502737),(1881,9999654948),(1882,9076870067985376362662),(1883,8671014655871790161973),(1884,8670947112863368617993),(1885,65289853418943272866545817),(1886,1108014716520554631),(1887,1058445428771692568),(1888,468430989316923400),(1889,71939757281747201695604808),(1890,1071984270166507591),(1891,56629010014249),(1892,1058473471150563529),(1893,436895898468089885),(1894,13745371881480),(1895,382835107062530056),(1896,69825498677328),(1897,8670929065486759018628),(1898,463922444504473625),(1899,71032952232050039343292441),(1900,454896551270359060),(1901,9224435015573747236892),(1902,954875284611965077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753600,get4 s2753600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b7e3488d1b0d1d 0x3b8638487050576 0x1e74771c7c11431 0x27046de89e30d66) (w 0x281c38387091d6e 0x1d8c51d4eb79692 0x87411389fd0d22 0xc2c75b824f04f6)) (q (w 0xca44a68705057e 0x3ade3848b49140e 0x3b843b18a3b0d65 0xca475b8eab13fa) (w 0x1fec5088341057e 0x13343848b49140e 0x1fee38384c30992 0xc2c19682cd0759))) (q (q (w 0x281c26684c90986 0xb363fd894d1692 0xb321d6c1510b11 0x1fb432a42cd8652) (w 0x1f0450c879d0fba 0x133426487070e16 0xffe1ff89e30b0a 0xa0a32acb49140e)) (q (w 0x8146aa841b0806 0x19543d089310b6a 0x259c1b88b49140e 0x390a141c407059a) (w 0x109c4fe87930da6 0xa0c4f88eb10916 0xb344b384510abe 0x27047538a111d5e)))) (q (q (q (w 0x2d24503865508da 0x16c42018d5e8507 0xdc414189d3126e 0x195420382cd12ce) (w 0xffa141cb49140e 0x2d24503828308f2 0xffe02f8afc8507 0x9fc1008eb91185)) (q (w 0x17c02a81850316 0xa2c57e86bd129a 0x1c1c35d86b1049e 0x281c1858709057e) (w 0x4ac1b882831692 0x195620382cd12ce 0x19543b98bc306b5 0x259c1b887950256))) (q (q (w 0x195620382bf059a 0x159c2f987c91429 0x15245e1835b01da 0x1d8c3b987a113c6) (w 0xdc438282bf0e16 0x1e3c31187c88ff7 0x130c3858a150fea 0x27f2266c705099a)) (q (w 0x19542664623884e 0x101c16689670246 0x10041ab44038806 0x9ec10e8403030a) (w 0x17c02a86bd129a 0x1ac4127828b15fa 0x259c1b887fb0d76 0x1c2415f8707059a))))) (q (q (q (q (w 0x2d2450384070616 0xa0e32a89d30506 0x2b2a145c05f17a1 0x4640c542cd83a6) (w 0x38420d440382b2 0x5344104407807a 0x18c42c644cd8c62 0x48408a841a8cab)) (q (w 0x2b2a3fdc1f7030e 0x13d4742493183b2 0x27f453b86909477 0x1c2438282c3057e) (w 0x2d265b0836694ef 0x2db25e8cebf1211 0x11d2632c14d18ca 0x154c6cc44758aa6))) (q (q (w 0x3b4a6afc6130f1a 0xe8c76d4ea78252 0x3aae382870b0732 0x3abe0ad815910a1) (w 0x2852758c9a3195d 0x1e4c53b4eb78fe2 0xb543404a7793fa 0x3b244e04eb985a2)) (q (w 0x3afe35f86c513fa 0x20fa769c1f307f1 0xa7276dc39b0742 0x12a2772c0970476) (w 0x2c7461f4ee7813e 0x3bae3f78a149dd3 0x2b3a776c7910d21 0x27c2777c25719c2)))) (q (q (q (w 0xc2c5724eb79d6e 0x3bc675b82831302 0x370a773c5b91dcd 0xc2c6fa4ef3884e) (w 0x28643f489f11deb 0xa0e14189811de2 0x21425e8c1ed17a1 0x95c1b34ef1822a)) (q (w 0x95c67083669def 0x3be63138b4899c3 0x61a77dc0810501 0x37ea6a8c5a51aa2) (w 0x1e3c3e44dfb80c6 0x7cc5e84efd942a 0x3bfe1a183fa97a3 0x1d4a780c63110c1))) (q (q (w 0x26844e94b1b9636 0x3c160828c369e07 0x15e46a481250c49 0x3c265d581b89e0f) (w 0x2ae2785c1250311 0x2240c64ab983ee 0x2f5e2108bd69e1b 0x15a2787c2270689)) (q (w 0x3c469a4f11884e 0x253278ac1011e27 0x19dc4c04f1794ee 0x3c6e19b83669e33) (w 0x3c76407885d0869 0x115c2a7863b0b0d 0x3c7e405888c8c77 0xa02790c80d04f1)))))) (q (q (q (q (q (w 0x149a791c2230622 0x37458e452790ea 0x4145ac886d02d2 0x268c37d8cf118c2) (w 0x21d67558c0e81bb 0x395c26d80dd13a6 0x259c1138e511c6e 0x19c467c8dc50006)) (q (w 0x1ba436e89fd140e 0xa0c38287070ea6 0x7cc3f08a19129a 0x1fc44f88f191382) (w 0x239c7758a11142a 0xa426f8d1281bb 0x31c13f816f0096 0x18d418a807b018a))) (q (q (w 0x19a433388c30ba6 0x1bec06e85170a82 0x1f8450c894d1346 0x1fc44f88f1903e6) (w 0xa64e088e7142a 0x145c6de8aa113c5 0x1af43638753140e 0x1c1438389c10052)) (q (w 0x28644a682830e12 0x27c478c81f30fc2 0x3bac5088a150fe2 0x1364334402991ce) (w 0x377a025c51f0926 0x19942f987c90732 0x1a6c37c878b0c72 0x1f8450c87050e16)))) (q (q (q (w 0x7cc77580290902 0x1fc44f888e71e32 0x1345c240c5942a 0xc6618967163a) (w 0x18d43188c3f195e 0x2044d186fb0c56 0x28444fe80d90da2 0x9e41b140c79dd6)) (q (w 0x2cbc3d7886b0b9e 0x31c15786670a32 0x281c36989fd1e46 0x28644d186fb018a) (w 0x12c0b7816d0fc2 0xa44a680810da2 0x3c640f98eeb1422 0x28543f889f111ce))) (q (q (w 0x13c0168ee8818b 0x145c08984930cce 0x36402580c50ea6 0x204368816d02de) (w 0x28644f881f30052 0x1bec38387e10fe2 0x3c6414189a30e0a 0x28547758a1111ce)) (q (w 0x317453b4029929a 0x41408189671a26 0x3bac50889a30df6 0x31e3c68d16818b) (w 0x31c4e985fb0189 0x28540b6816f01da 0x1c246de8a070be6 0x318c58e40c58e0e))))) (q (q (q (q (w 0x1bec61f80dd9a26 0x137e31a85d31346 0x274c7648d0913f9 0x137c2fd84d909ba) (w 0x281c062807300d2 0x18d431889e31b7a 0x19a433388c30ba6 0x1bdc3a985170a82)) (q (w 0x1c2438287071382 0xac34144df8506 0x317406c8b1d0856 0x28444d1816d02de) (w 0x15a2550c6711dd6 0x1bec618842701e6 0x268c61e4b2f9346 0x24241e08dda970b))) (q (q (w 0x5a407880ef12ce 0x2c7459789d3170a 0x30fc550807700de 0x268c38286fb0e16) (w 0x10946508668965f 0x175c53d44258a3e 0x1bc06e4b858cca 0x2e144368aa100ee)) (q (w 0x33e42128b2f0cca 0x28544d186fb0ce2 0x21d44b340dd83e6 0x1bac3c58a771c86) (w 0x2014421442593fa 0x124418b807700de 0x316c2288c8b0596 0x3b5c06083f907ea)))) (q (q (q (w 0x1d4c28b854507a6 0x109406e8a070dbe 0x130c38384df0902 0xa0c4d187050992) (w 0x7cc3f08a1904de 0x37650a87f113e2 0x30c46c384330ad1 0x274c4b385fb1c9e)) (q (w 0x281c35f8ebf14ee 0x36f4461807300d2 0x1bec4e08541018a 0x3bac50889a30e12) (w 0x1c1c14186bd0ea6 0x1b2c21240698e0a 0x18c44f180690902 0x19a433385d30c6a))) (q (q (w 0x37435e87530a2e 0x1fc450c89f103e6 0xa0c38287070fc2 0xa450a8eeb1422) (w 0x201a014c8e71e32 0x37f44fe4069879a 0x31629f866c80e7 0x37641c82551639)) (q (w 0x5060a0814b101d 0x1a5a212c5fb0cd1 0x137e38487050f16 0x53402380451551) (w 0x239e41a882e90eb 0x9824f8c7a1140d 0xf3441e48e791ce 0x1cc4e04a7787ae))))))) (q (q (q (q (q (q (w 0x1b4c311848e80e7 0xe8c76c89fc8c47 0xec01e890909be 0x2a8601480ed0242) (w 0x2e2a554c0350af5 0x4ec7184b2f825e 0x2e2e1f28ec6970b 0x304a68bc24f06d9)) (q (w 0x1b2c78b4dc58146 0x1af47758a110da2 0x199c0fa88c29bfb 0x390e75b85170a82) (w 0x2a32728c7550d49 0x1e2c7704ec989ee 0x1ac475e847a9daf 0x55452389ae9d7b))) (q (q (w 0x9c45794a478c66 0x1e7475e4ed987e6 0x1c2426487070dbe 0x3b865238eb69d7b) (w 0x3b8c77087eb1301 0xfd40f08eb69dc3 0x3ba6094818a9dc7 0x3b8e4c083d11dc5)) (q (w 0x1aea78bc1d516dd 0x1e7c3ee8a070b36 0x2e141b58a1904ae 0x1c1c385813b07fe) (w 0xffe4a68709057e 0x274a2cdc6771dc5 0x2e1633289090bfa 0x188a771c5b91b9d)))) (q (q (q (w 0x1e8435d86b308a2 0x1c1c1278257140e 0x188e77089e30e12 0x160a64ccc991431) (w 0x2f445c24f258276 0x3adc014812b0246 0x281c3d08c52970b 0x1c24383824f04ae)) (q (w 0xb2c1868c6897a3 0x3adc37d83f916de 0x2b144614c53929a 0x3adc01481cf03ea) (w 0x314c2f98f029e4f 0x2f446808f270cca 0xf444a68eb70052 0x37ca5e8c967170a))) (q (q (w 0x253475b862304ea 0x784629462387a2 0x166c75b86231a02 0x17cc56e462387a2) (w 0x270431189d31342 0x3b844f1802917a2 0x188e4b38eb70b36 0x2c741fc82cb1071)) (q (w 0x94412a81e10042 0xdb442883370672 0x4ec0ad815906d2 0x268c37d83d10c46) (w 0x166c77089e30052 0x3bf2311c94d1d6e 0x274c2138c350be6 0x1c2c4e0844b17d6))))) (q (q (q (q (w 0x278c01487050986 0x3b8a56ec9fd1dc2 0xd5c11d8add1d5e 0x3b844f18b851b72) (w 0x188c1ba859b0732 0x3252311c02912ce 0x1c1438587690a8e 0x39146f18a0695bb)) (q (w 0x109c7514b858052 0x137c4fe8bd1844e 0x2b745c289c10892 0xaec0768aa11456) (w 0x25344e980290986 0x38dc67c8eb09457 0x27f450382270ce2 0x1f243b4878b1c8a))) (q (q (w 0x199469d85f30bea 0xa4382870b1e4e 0xe841cc8ee113c6 0x166c75589d3142a) (w 0x3bac50886231d6e 0x9ec18688589543 0x17ec22886bb049e 0x1d6c4ab856518a2)) (q (w 0x3bcc5868687140e 0x1bec3838227084e 0x2b7675b89a30e12 0x281c3ea8aad1791) (w 0x147c3f086d31432 0x17cc332866307e2 0x1c2c76b878b0f92 0x3adc1cc89a30e0a)))) (q (q (q (w 0x3bcc4f88adc970b 0x3b844f18b8513fa 0x28541cd83a10682 0x188c2cd8eab13a6) (w 0x28ac55049f1929a 0x28541cc8ee113c6 0x166c75583a31212 0x27c44e0894d0c46)) (q (w 0xfa419883fe93e3 0x278c16182bf13e2 0xffe4c086231dc2 0x93c10e86f70535) (w 0xa0c1e88af31506 0x27c6014808d1302 0x224658e88910e25 0x17ec3ad854d0cfe))) (q (q (w 0x109c5a28e550ad2 0x2a0c10e84df13fa 0x27c44e084490662 0x48408a88510082) (w 0xa44d184c301da 0xe8c4848a150742 0x260475b8eab13a6 0x310428e8a8c89bf)) (q (w 0x34ec0fb85f51186 0x3c9c0c386650cce 0x268c37d85b90146 0x2a3228eceb70052) (w 0xfe42fa851905ca 0x1bec33286671a76 0x2bcc0f08eb71346 0x137c28e89c107a2)))))) (q (q (q (q (q (w 0xe6c1d08ee113c6 0x3aac4e983a31212 0x26043118eb70b36 0x26043118d9507fe) (w 0x145c25143ff8cee 0x1476753802889bf 0x3c2a2cdc5b91319 0x109c535462383f2)) (q (w 0xa40908ef08cef 0x26360fa8da09187 0x27c65c3875f160d 0x278c383870b1949) (w 0xfa41ff86271dc2 0xb0c15f86391432 0x38f2161ceb707fe 0x1e2c34843e98b72))) (q (q (w 0xffc31c8c988e17 0x390a161c2c31d6e 0x1d4c6de89e30c66 0x1b1c3688a071382) (w 0x1c243828707129a 0x284416186bd0506 0x278a1ffceb71dd6 0x2c6a50aceb7148e)) (q (w 0x1c1438381ed0bfa 0x3adc16186bd0506 0x48c77189c09457 0xb0c0148dfd06ea) (w 0x2a0c0468d2894d7 0xa414180ed1186 0x2c72461c2c30d7a 0x20e40a78aa1821a)))) (q (q (q (w 0x34c4165839b1506 0x281c1fc83f5043a 0x28c6de8f270536 0x268c38486fb0e0e) (w 0xb0c35e80290506 0x230c2c1804d0662 0x259c1e88af3049e 0x28ac4848a1514d6)) (q (w 0x3a4c64e46fb87fe 0x1bec4e086c5140e 0x29ac4b38af3049e 0x28ac4848a1507a2) (w 0x1c24264870707fe 0x3bac50882c30d7a 0x1bee10e8a8287ff 0x281a1ffc3ff1e31))) (q (q (w 0x1c1c36386d11d86 0x1af47758a110e12 0x18cc2c448c38586 0x3adc2a483ff0276) (w 0xa0c1ba8d3e8a93 0x214404b82c30d7a 0x25341ff815b02b2 0xa42a489e31186)) (q (w 0x259c6ca83fe9213 0x1b2c4e049099212 0x9b411f8dbd13fa 0x26041bd8e8b0542) (w 0x253442880971212 0x278c461815b02b2 0xafc38383ff0a92 0x3bac50882830e12))))) (q (q (q (q (w 0xafe16186bd0052 0x281c36686d100e5 0x284415f89d31d7e 0x1ce16186bd1dd6) (w 0x1474007815f0315 0x3a9455882a1049a 0xa0c15d85c30146 0x3bac5088ebf140e)) (q (w 0x1841bd82c30d7a 0x3adc32c8a151302 0xafc4e98073129a 0x4ec55e415f8052) (w 0xa7c076824f030a 0x80404e8a830c62 0x1a442a28a19043a 0x27f43c887531d7a))) (q (q (w 0x259c0af89c10d96 0x28544c0837b00c2 0x1324261870713c6 0xa414187090e0a) (w 0x1cc4a68eb70cb2 0xafc4e98ebf140e 0xb0c35e8eeb1422 0xa14143840282bf)) (q (w 0x1e4434786910382 0x32744e086cb13fa 0x57c74985b11b7a 0x3afc5038073129a) (w 0xb0c35e82bf13a6 0x1c247758a110052 0xa638384c90e0a 0x19fa039c1d91479)))) (q (q (q (w 0x15920afc5651946 0x1cba141c42d1942 0x1d82142cbff09fa 0x220430142bb8bae) (w 0x46c07542bf90d2 0xffe25a86028587 0x34e2261c8230cd1 0x1fc44fb44c98772)) (q (w 0x15161e987d08a3b 0x15264c287e3130d 0x95c7608a7504f9 0x9f453a827e8baf) (w 0xea4159884c8c07 0x1282382c2cb0567 0x1282383c6dd0a7a 0x23c45147098dba))) (q (q (w 0x214663786b4909b 0xa02434c02319a1 0x1d82440c0230056 0x32aa461c7030e02) (w 0x1ec41ef49098dba 0x13f43d784ba87bf 0x1a624a6c7d50fa6 0x1a661138331043e)) (q (w 0x259e3d883870fa5 0x31f24c0c2cb04f5 0x268e36987310cea 0x270638a86e90d25) (w 0x274e1e583d51071 0x2a0a1ffc4ad07fd 0x282a4f1c10d044a 0x1fcc4bc49099212)))))))) (q (q (q (q (q (q (q (w 0x27da503c7f113fb 0x1cc475a4a118fea 0x147250ac79d0cea 0x1fc44af4a198fc2) (w 0x29ae369868e9457 0x25844b68a1512c5 0x95c50a8a0a94eb 0x1fb44c24ab1849e)) (q (w 0x2c6e38f824495bb 0xfd25c2c6d30d69 0x29aa5ffc1ab034e 0x29643c58a6b8cea) (w 0xb12628c96112c6 0xa44a242c58052 0xece01483b2928b 0xefa5a5c0291695))) (q (q (w 0xa400943bf8052 0x6601480188027 0x305a00ec0290039 0xa41064c178052) (w 0x29e60148a78841b 0x38e2629c0291bf1 0xa46d14c6f8052 0x32560148d7a98fb)) (q (w 0x300a192c0290649 0xa45984c038052 0x2cc6009891c8053 0x287a64cc3cf1079) (w 0x744514c9d8fda 0x14cc2948c4c9943 0x7400c88a89947 0x13d42454ca58026)))) (q (q (q (w 0x6459844fb89f6 0x8e451a4b31803a 0x4c00e8888946b 0x2a063b18a8099a3) (w 0x3282694c6d91c4d 0x20f2650c0130032 0x2e8269cc39b0742 0x171c6e24ba183f6)) (q (w 0x86410a835c8b8f 0x35ee1cc8a229a7f 0x27d26cac09d031d 0x7440b44da38fd2) (w 0x18cc3f08da29b8b 0x37e63f089f49be7 0x34a63c9823d1a51 0x2a326fec7e11219))) (q (q (w 0x209c11943cb8796 0x38e63fe89869c4f 0x37cc50f86330a39 0x199c03384de8a3b) (w 0x147451444df82de 0x37ce30781ac8a3b 0x4c00e8019003d 0x390e04e81869c7b)) (q (w 0x232c08d812d11ad 0x3a461d08e909d47 0x3a960fd82031159 0x243a668c01919a1) (w 0xbb41304ea78bfa 0x98c04682969d57 0x3a662148e989d5f 0x3ac60798103101d))))) (q (q (q (q (w 0xb4475ac2c907f5 0x3af617a872c9d6f 0x2ff228ec7c10a39 0x2f243ea4ebf8ffa) (w 0x3b5e3f8894e9d87 0x2e8226ac4d50915 0x38ac35b4ba18246 0x3b8626c82be9c57)) (q (w 0x3bae37a831f1d15 0x1aca778c2391011 0x7d459b4ef38e6a 0x3bf63f58982966f) (w 0x3c0e18f8263053d 0x286c785c7f31305 0x1c5437586909e33 0x2f761e08bdc9e4f))) (q (q (w 0xb12794c7e11439 0xefc6398be51012 0x1bc414e82a105f2 0x1032404c23d0146) (w 0x1f9c4fb440d83fa 0x25c04688a298e7 0x3cb63f38a1e9e57 0xd5a797c2110d21)) (q (w 0x1aca798c1231696 0x38d2799c7d10e4a 0xf41084e358f32 0xd74108c6950d22) (w 0x1f4279ac76f0ee6 0x1fe44694f378eb2 0xcec11b82c49e73 0x3cee5a5835b06ae)))) (q (q (q (w 0x3cf630486170039 0xeee47983bb12a5 0x287279fc7f113e5 0x1144184f41902e) (w 0x3d162a188b29e87 0x1a4a7a3c23f0891 0x1e5a7a4c7170872 0xa477947978cea)) (q (w 0xcc47194f4b858a 0x3d3639286b49c67 0x1a5261bc02f186d 0x1a9a7a7c7630ede) (w 0x9b27a8c48f008a 0x1ff44c1426d85f2 0x2f663778bd89ea7 0x274a33dc67b0ad1))) (q (q (w 0x85c14c4f55963a 0x11747424f57842a 0x97c700445d88be 0x3a162288f4c88bf) (w 0x8ca7a6c7751de1 0x3d661a383490742 0x3d6e2b48ee10acd 0x6ea64cc3c91931)) (q (w 0x941a54f5d8732 0x3d8616882b29ebf 0x2f245da4f63870e 0x18863108df2976b) (w 0x1a626f9c2151e4d 0x148c5f94699844a 0x3d96113868097e7 0x2c9a711ce2319d1)))))) (q (q (q (q (q (w 0x104474c4b2783e2 0x3d9e2ef8b309d33 0x258a7b4c7330d69 0x17f44854f6b99fa) (w 0x1a3c58d86949edb 0x90c34a4b1b8f16 0x17c35b4f6f887e 0x2d4e3c58b5280bf)) (q (w 0x86c48886cd1256 0x280a7b8c6bd042a 0x1ce43594e6f9cde 0x2584366893e8e73) (w 0x161473a8a289ee7 0x3dd63c589fe9453 0x1ce27b4c4691ed1 0x1ce63ce82c50052))) (q (q (w 0x245c46988cf1011 0x1ccc62648099282 0x1ccc6d94f778e62 0x3de61e98ec69b67) (w 0x212679c6c319e5 0x794480408583ea 0x3b7c16b86909ef7 0x1edc30787c89efb)) (q (w 0x3a161278e848c1f 0x2ba61138ae91419 0x34e26b7c6d31add 0x1b40b64f7f901a) (w 0x3e0e1998a8c9f03 0x2c6a7c2c4291019 0xcc45c34f878892 0x3e2e0fb81849f13)))) (q (q (q (w 0x31b25aec12116b9 0x16cc5684c6d8072 0x120e328848295a3 0x357a65bc7a1196d) (w 0x1ba47a44d5f8b56 0x3da636e8f689e93 0x100a6e1c6c31b85 0xdd477244038b62)) (q (w 0x2e861ba8ba09dcb 0x37ca793c78b1e4d 0x1e4c7b74df38436 0x36ce36e8db29edf) (w 0x216220ac4151861 0x153c31e4859859e 0x292e0028a4a8c7b 0x323a618c6c71d81))) (q (q (w 0x1474a4c8f8f42 0x118e20984629d2b 0xc9269fcd3f1e75 0x10442194325954e) (w 0x10462088ee08867 0x1172760c7631e69 0x974730445d8826 0x104e209894c9cc3)) (q (w 0x25363c783c1151d 0x112c24f849d1e05 0xcec162857d09d2 0x3416e824918e2) (w 0x1dfc2c0868d1b5e 0x187c1ad87790f92 0xf0409883570f1e 0x127e3c58df2893b))))) (q (q (q (q (w 0x3992209cc490825 0x147c65745818102 0x37ce3ba87c89b5f 0x12a2536c6e914d9) (w 0x8941a44ee1811e 0x3cd615e8c949e07 0x3cee0f681f31195 0xc34188896718d1)) (q (w 0x3e360f98ed307ea 0x23ba7c7c0670949 0x61a7c8c8cd01fe 0x3a143ea4f938126) (w 0x2bbe3188aef1692 0x125624a84e10891 0x19d46b782d91dbd 0x280c35f8a0c9f2b))) (q (q (w 0x258435f89629f2f 0x29f653e89ec9f33 0x1f844fb87e11451 0x3dfa514c7f114a2) (w 0x1afc4964f9b821a 0x1afc4de4f9d9256 0x1b144fc4f9f8d96 0x2fb24ddcf9f1376)) (q (w 0x85c10d893d0e62 0x74009841e97db 0xe8c73c4f9f8032 0x24d63f789349f43) (w 0x35d2242c4850ccd 0x2c6c16e87c50076 0x2c7e21d8ad5163e 0x2a626bac4370359)))) (q (q (q (w 0x15ea54cc11d0aae 0x111c5be8fa38076 0x3e9e1cd82789f4b 0x1b5e33a86d715a9) (w 0x187c305861b1c79 0x3ea62f98ba69c7b 0x3eae33a823f16f9 0x3eb61ce83a51079)) (q (w 0x3ebe1cf83a71079 0x31927d8c333068d 0x53452187251d8a 0x20d2762c14d1a2e) (w 0x20c441785511186 0x21d4168838704c2 0x399454b82ed004a 0xcc45418e9f06d6))) (q (q (w 0x29ca461c14d000a 0x2c4c55e8e859d0a 0x3ed608e891c9f67 0x230a7dbc7e512d9) (w 0x5341988a83197a 0x254c3e08fb6997b 0x1a6c7328cbd00e6 0xe8475a834a997b)) (q (w 0x18c40a68fb29d6b 0x234461488d29f67 0x28b45774cbd997a 0x1fcc65e4aef8c62) (w 0x1dd43d68f32997b 0x16f470c4f338eda 0x6400e84189c33 0x3ede2238441099e))))))) (q (q (q (q (q (q (w 0xfd27dcc4211315 0x134c2474fbb83e6 0x52e0a58f809f7b 0x3e061e986df1d89) (w 0x20444c8f231069 0x9444ac89610e5a 0x1af436e86d3066e 0xda41b68a430c82)) (q (w 0x3e0449f88211d8a 0x28fc4b2895307a6 0x83a320c14d0d36 0x1902107c227043e) (w 0x3bfc14046418fe6 0x14198820e9dff 0x3c8e3208a18841f 0x34ec02384f31a25))) (q (q (w 0x18f45d3816d0cce 0x39d40a381db145e 0x1f842c28a171362 0x3c8c65e81010c82) (w 0x32f630d8b30974f 0x2e9c791c7e112d9 0x182c65e46418c82 0x32f62a78588974f)) (q (w 0x14400881b0221 0xeb62a883ac8223 0x34ec3338c5f1a15 0x234451f88ec9a17) (w 0x9445794f818c82 0x17fc5464fbf87c6 0x1f944d788d29f83 0x3e0432088d10662)))) (q (q (q (w 0x1f9607a880c8c83 0x3e0632181551041 0x141627085050031 0x20320abc1571921) (w 0x27da648c0f5020e 0x38d27e1c7f1147e 0x32447d74fc586fa 0x3ebe3c58d6e9923)) (q (w 0x3752787c3311e1d 0x1c5421d86e90336 0x41c72a419b8f1a 0x15e27e3c45d020f) (w 0x1e343058fc98aaa 0x3dc424f8f9c9f97 0x39661988e589f9b 0x3e5638a86d31f29))) (q (q (w 0x16322c3c75b0b0d 0x5345934fcf82aa 0x8a421586829fa3 0x12a27e9c6cf0857) (w 0x186c7414fd58a56 0x115c5bd4fd78c16 0x37c09a4b7b84ae 0x3f6e267841c9fb3)) (q (w 0x22027eec4db0861 0x3a1a382c1110e0a 0x17fc33448819f5a 0xc341fc4e878a3e) (w 0x220661d88809fbf 0x76c4764fe190d6 0xf940aa8ab69fc7 0x170c7704ab78c62))))) (q (q (q (q (w 0x33cc1388bf69dc3 0x3f7e1eb8fde9fcb 0x23d27f3c1d5121d 0xc841624fe983aa) (w 0x28f60f38a3c9fd7 0x22ae46581eb1155 0x12aa1ddc4c90775 0x15e2264c5c3013e)) (q (w 0x244a7f6c43b0b86 0x170c6ea4c7198e2 0x2ade55b81669fdf 0x5026e8cdd10c09) (w 0x1d45c1414180ea 0x2ade5238ab69fe3 0xfea624cc49142d 0x1f3a7f9c3a50622))) (q (q (w 0x10ec2644ebd9d7a 0x3fd6092857a8993 0x69e0d481a7152d 0x4420d4c3e70fa9) (w 0x1bc425543e78056 0x3fde21d85c30146 0x85410b8e7b115d 0xca400d8011002e)) (q (w 0x373e2e18dce9cf7 0x35e62bc84211af1 0x203a7fcc14d1b55 0x12927fdc10101e2) (w 0x2b527fec6f10876 0x1fcc4694fff8de2 0x400e3f98972a003 0x25ca802c7f312f9)))) (q (q (q (w 0x240a803c97b0d96 0x1b144b950098d96 0x4c20e500b92fa 0x283436289c6a01b) (w 0x258c3628958a01f 0x238c36288d8a023 0x3d7e7af816ea027 0x249a80acab7140d)) (q (w 0x115c5a350178fe2 0x3fd62e18ff4a033 0x128280dc1290461 0x23b280ec4ab00ae) (w 0x3e0450c501f9516 0xe8c6e44ab7956e 0x2ade55b90149b93 0x4a7c0c13311ad))) (q (q (w 0x39a280ac52b0a6a 0x7fc06245518aa2 0x2edc1b286a8818b 0x2edc3e6858c83ff) (w 0x27b23e6c14d18ca 0xe741fa4e698fe2 0xf4c7625021879a 0x321c5ba880ca047)) (q (w 0x409627487c896eb 0x24ae49586cb123d 0x3c2a088c0d90221 0xe8c1a24f0b8fde) (w 0xf361e68a8ca04f 0x27ea814c7c11439 0x1b9435b4f659eca 0x76c646502b88da)))))) (q (q (q (q (q (w 0x1bfc36386a4a05b 0x1ccc603502f8e02 0x40c63b4859e980f 0x267638086ff1339) (w 0x25aa819c1011639 0x94406e503586f2 0x64e0c9838e81bb 0x15e21c7c7f713e9)) (q (w 0x243a80dc57b2036 0x263c3f38c2b1cf2 0x271281ac38f206a 0x27d44eb8a011336) (w 0x34dc27a8586a06f 0x40e61d1834a8b0f 0x2bfe3598aff0d61 0x3941c881b30339))) (q (q (w 0x676160819ca077 0x25da81ec7630b45 0x2be44b0503f956e 0x1ec0f14af9965a) (w 0x86410d8780a083 0x28865108986a087 0x41160ec81d71169 0x24920cec01b0339)) (q (w 0x119c2cf5047956e 0x357c09a82e8a093 0xc22825c5530b56 0x109c68443098a16) (w 0x1a4416d8edea09b 0x192c2d99048a09f 0x41465d581b6a093 0x5ac04081d111f5)))) (q (q (q (w 0x1ec766505382d2 0x106410687069d9b 0x6400e8013194a 0x28a45644ca58b66) (w 0x1dec35d42138426 0x41563d0859f1593 0x415e280801908f9 0x113a818c7632061)) (q (w 0x416625184a90dd2 0x16842d285e70cad 0x5b401181688bcf 0x2f628880bca0b7) (w 0x5a40b7804319e9 0x1b543584cf59a82 0x25626a0c7990cea 0x285282ec8b3013e))) (q (q (w 0x15e250ac9a300c6 0x168a82fcfb70c22 0x1db43bb87ad1a9a 0x90c5f38b7c9a9b) (w 0x11402386a6a0c3 0x3312831cc5d02da 0x4c46c15065861e 0x1147004d838f2a)) (q (w 0xdb482d816d066e 0x11662d8d2306d2 0x348e3b9877f0b3d 0x1c9439887d11149) (w 0x419e511889c9c03 0xe64834c3d10cf9 0x1a52836c89d20d7 0x1fc140506f8daa))))) (q (q (q (q (w 0xc4a35071862a 0x85c10d86b6a0e7 0x41d649287a108da 0x41de32986511661) (w 0x133a83ccab712b9 0xca47ab507b8c12 0x33cc167827aa0fb 0x85c5f442238446)) (q (w 0x24d449c4be98436 0x33ce12b8ace926b 0x10aa7d7c7151f5d 0x201c06c80dd0eaa) (w 0x38cc5418e911c02 0x89c19883d31606 0x246c00b80110036 0x1e843598725125e))) (q (q (w 0x353a215c2170436 0x2b3c4908d7f04e6 0x410c3ac87550aa6 0x6c1e98f331c02) (w 0x114435980170022 0x86c10b87a10d6e 0x3dc421589130f1e 0x3ebc445893d1112)) (q (w 0x6c10a8ab7114e 0x23ba215c0170022 0xfe444b81e91906 0x2741858d4f115e) (w 0x229c5538f5700ce 0x6c00b8011156e 0x154c3c6904291df 0x13ec32d82be954f)))) (q (q (q (w 0x109c5788283172a 0x24745538921170e 0x1d543ab88ef06ea 0x3ccc70085db0eb2) (w 0x10ac49583d30faa 0x85449e8faf1116 0x1144447892f1236 0x1e8435987250d6e)) (q (w 0x4449c8ab7114e 0x85c10d80170036 0x229c3d086b30e62 0x86c10b8939156e) (w 0xa0e00d80170022 0x24b2215c61720f5 0x5c71542838506 0x227227dc21b042e))) (q (q (w 0x6c00b80110506 0x176e0de83f48507 0x24e226ac4d909a9 0x248649288ef956e) (w 0x26840768e051239 0x2c1400f861b1b16 0x154c49c8c830f1a 0x6c00888970b62)) (q (w 0x1ed45534b05802e 0x2272702c9391c03 0x5c00d8011160a 0x441e8889c960b) (w 0x173a715c01b002e 0xfd41fc8fdf0596 0xc8c57886610cb6 0x21ac36f88931112))))))))) (q (q (q (q (q (q (q (q (w 0x109c24585191046 0x6c55686d31116 0x24bc48d80170022 0x227449c90170d7a) (w 0x2fa42398b0508a2 0xa0c490892d0f42 0x6c00b8011111e 0x1f8449c4b059c56)) (q (w 0x5c0088b05114a 0x189c4304b058036 0x38ae1e98a4297d3 0x16d45f485a10276) (w 0x2fa463b892697d3 0x1c9414186ab127a 0x4400d889d160a 0x227449e83d3002e))) (q (q (w 0x1cc400d80170022 0xa0e490892d160a 0x2adc355c6dd20e9 0xa0e141892d1272) (w 0x248610d82151dd9 0x3802582cd371a59 0x30ac00f4be98f3e 0x4444b89391906)) (q (w 0x227445380170036 0x31de00b80110036 0x249c30986150789 0x1e544d0835f20da) (w 0x225c63b8913126e 0xb0410a8219056e 0x5c008801b114e 0xb063638eee856f)))) (q (q (q (w 0x4444e8a23003d 0xf161cc801b002e 0xd7c1e283c11271 0x24de48982150432) (w 0x24e43f18b69124d 0x1ed48218547056e 0x7c49c88a70f3e 0x1ed600b80110036)) (q (w 0xf4c16081c71691 0x1ed445242c184ae 0x31c40c081730582 0x22744538283078a) (w 0x3b400d80170022 0x419a160c9130246 0xe6400b80110036 0xb04488837518e2))) (q (q (w 0x5c4898123003e 0x24e2160c0110036 0x244c16083c58f1e 0xb041e289368583) (w 0x233449a891311de 0x194432984ce8583 0xa0c6f18888878b 0x6c00b8011113a)) (q (w 0x3e747a4891e8f6b 0x24de34d82150d8a 0x30bc2098aad1769 0x1fc449e892707a6) (w 0x1344497891b0fc2 0xe8449c8d39107e 0x24bc54b84138736 0x2ed619889371a62))))) (q (q (q (q (w 0xdaa209c92f0825 0x2c74119825f18ba 0x24bc48d88391052 0x774422831698bb) (w 0x2bcc1fa825f163a 0x246c1648c5d0792 0x104c57587b504de 0x34c45da80f9021a)) (q (w 0x227414189370662 0x24d447782c1056e 0x6c00b8011119a 0x24dc6988413159a) (w 0x24d4198889d0506 0x6c00b8011119a 0x16e423e44138582 0x5c26780c30906))) (q (q (w 0xe0223ec3c50f3e 0x390a1f4c18907d2 0x3b1c1b489110276 0x22bc2da8a9701da) (w 0x73c0f081dd124e 0x229c14183d107ea 0x24d44778331113a 0x6c00b8011119a)) (q (w 0x208c45c44838582 0x244424f888b1f3a 0xf4c5568ec7151a 0xe6c1d0869b1236) (w 0x24e43f889271a62 0x24bc1988283056e 0x233449a88ef0906 0x5c008801b113a)))) (q (q (q (w 0x3e4550449f8582 0x29342a385670f6b 0x160c579813b04be 0x127c45283c507a2) (w 0x20e448d84f11c9e 0x1fc44938d31107e 0xcc414182b71272 0x120c1cd892f0742)) (q (w 0x24d447788a70826 0x6c44e82c1119a 0x31e21e2c0170022 0x11f449e849f0e4e) (w 0x1a6c1e885830276 0xb0449c87f1124e 0x23bc45384130506 0x5c008801b113a))) (q (q (w 0x2a32209c935119a 0x78462286690a3e 0x24bc41f891b1c9e 0x13c41e285b9111e) (w 0x1fc44938d310826 0x120c1cd83a11272 0x229c15b82c10662 0x227449a828311de)) (q (w 0x233400b80110036 0xade2a685668507 0x8546e942c181f2 0x1fe414143c58436) (w 0x249c6dd8e7a8827 0xa0c1bd89390fea 0x102c14b447d919a 0x4ec1bd80a30b36)))))) (q (q (q (q (q (w 0x85476383691222 0xcc414188cd042e 0x22943cf8e048817 0x225c48f840b07ca) (w 0x120e00b801b0022 0x249a24fc7eb0505 0x244423e86390ffa 0x127c49e83e51d8e)) (q (w 0x229223ec2830906 0x24943e084838fd6 0x6c008828308fa 0x6fc334447d802e) (w 0xf94241449f8cc6 0x229c141840b0907 0x6c008847d0a3a 0x120c141440b802e))) (q (q (w 0x120e00b801b0022 0x135c116822f1121 0x109c8268d7f0926 0xa5c44580670ce2) (w 0xdec83e83290dd6 0xda4488814f02a6 0x85c10a84831d8e 0xcc414188cd1236)) (q (w 0x102c44786c508fa 0x6c00884131356 0x1e3c638440b802e 0xdc449c89130772) (w 0xa0c466840b1226 0x104e31b86628817 0x11f610d82151751 0x2f42241c3dd100d)))) (q (q (q (w 0x2a54489459b820a 0x86407681051f22 0x1a8a10cc161042a 0x244a403c6a51a5e) (w 0x86608282190f1e 0x360a422c6150af5 0xcc471848918c2a 0x2032466c13b115f)) (q (w 0x3522079c0f30206 0x1e542bc48ef8b5e 0x247e3708ce89237 0x247a497c06702dd) (w 0x1714783491f8f32 0x16fc42249378f0e 0x2a563258dee908b 0x359a550c6471bdd))) (q (q (w 0x32641fc4acd8f2a 0x1dd427390249753 0x4a42bf4bb58ece 0x564134841e98bb) (w 0x1dbc2d885a31bde 0x8ca134c77b0ece 0xccc1a28347021a 0x4ac6b443338736)) (q (w 0x2016078880498e3 0x31de18a81dd07f5 0x1e3c3bc87c306b5 0x19de33b85649a5b) (w 0x15fa697c473180d 0xfc7d14d379cc6 0x359e21d82309a93 0x7f406a85070195))))) (q (q (q (q (w 0x1b9e3738b108a0f 0x12aa588cd671ba9 0x2d3c50e4d67a02a 0x18be317858c9ad3) (w 0x2a0a477c55311dd 0x14c0ae4dd381fa 0x328c2d384a301be 0x297c303820d189a)) (q (w 0x328e2d68553127a 0x1b4433a8e9312a1 0x38064e386bd201e 0x38044a8823f1149) (w 0x5a2700c9c70da2 0x7360f384df039a 0x3b410e8a83203d 0x73226fc9d91c36))) (q (q (w 0x47c48788a508de 0x27dc759896d0262 0x87426f81611946 0x2d421d85ad0f22) (w 0x276470d803b01da 0x271c0e88c8c839b 0x4c44a8890f039a 0x137e07689d9047a)) (q (w 0x23b426f8a8312d9 0x2a2a26fc0ed043a 0x87407684df1506 0x2a2e1748a1e89bf) (w 0x27642a984df0b62 0x11445f88a0c9947 0x9f4247824f04ae 0xdec03389510da2)))) (q (q (q (w 0x271a702c189030e 0x38140e782011672 0x15f42f98421043a 0x16c42bf803f1cda) (w 0x2ce64e387910aa6 0x18b41fc8e611519 0x243c1e8839d074a 0x7dc5108a0d201e)) (q (w 0x147c31388c9182a 0x19a433284f50a46 0x285c49e8187039e 0x39b42be85f31362) (w 0x154c2d8857f007e 0x2ce44c389c70f22 0x35a44ec81cd09be 0x300a510cca313ee))) (q (q (w 0x1d4c2d0850f0bbe 0x123c185851708a2 0x8744a882810926 0x108469b8d8b0afa) (w 0x15fc01f8e6d0d1a 0x271c3c885530b62 0x19c4ec81cd09be 0x327c4644b399442)) (q (w 0x15fc2108b39013a 0x271c3c885530b62 0x27dc4ec81cd09be 0x288651080671946) (w 0x16942ef85091f6d 0x403c3d08b39982a 0x15f401f8e6d1442 0x35a449e85b10afe))))))) (q (q (q (q (q (q (w 0x7344ec87910aa6 0x154c59c4a2189be 0x34bc7db4b398f42 0x2ce407387810bc6) (w 0x24f48078e010f42 0x1a2401f87910aa6 0x1ac4287859e993f 0x3c44b64ca38f42)) (q (w 0x2544436823d163a 0x204037851f0c5a 0x5b482d86690cca 0x271c4d88a1702d2) (w 0x4ec0e6857d0be6 0x1e4426f855303b6 0x381651088ed13b2 0x5b411e808112a1))) (q (q (w 0x243c6e981d112da 0x1e442be821d0c2a 0x381428c86689c63 0x38c44fb81db0be6) (w 0x7344e3857d0276 0x27643c884df0aa6 0x2542702ca2111da 0x123c3a980810656)) (q (w 0x189c2d084510a16 0x79c33486650a2e 0x182c30f8fb7121e 0x108468f88c90be6) (w 0x1d4c15887fe9c63 0x142c28785a08563 0x122c0e386629c87 0x2c453080ce838f)))) (q (q (q (w 0xad419083071d1a 0x300c39d860d0bbe 0x71c28b82b11c86 0x196468f88c91c62) (w 0x288447689c70f4a 0x17cc34684211b16 0x35a40e68d37193e 0x15f401f8e051672)) (q (w 0x1e4426f85530afe 0x27da0e3c93d13b2 0x27642a981c71516 0x20466341c789be) (w 0x8f4575896c8563 0x5b41b2827d12a2 0x59c1cc81f31f76 0x11442d4876d0f92))) (q (q (w 0x10843c8821d091e 0x16ac4fb85710d1a 0x271c51088ed038e 0x287c4ec8553039a) (w 0xc7418485a886cb 0x32543b68fb70176 0x376c1e3824f0c1e 0xe642c1836b121e)) (q (w 0x2a0c575816501fa 0x1e442a9893d0662 0x254411e823912da 0x87450f83650102) (w 0x347c46485710d1a 0x71c2d589f70842 0x7344e38a2111da 0xd144b6430993b2))))) (q (q (q (q (w 0x1f0c3c0832f069e 0x3faa18ec21d0732 0x143c28187531d02 0x1f243dc87b71f6e) (w 0x1e442a9893d063a 0x27642b8868d0d12 0xc2450f81c70b2a 0x7344e38d1f1192)) (q (w 0x16ac4fb8a2111da 0xc260e389d90842 0xa47bb833f1655 0xc763d08bf10d62) (w 0x2ad40cc877901d5 0xc742c984731806 0x25b454180fd121e 0x1b444a8823d0472))) (q (q (w 0x15c4184900f1c02 0x154c10e86890882 0x137c0e689c70f22 0x71c6b48a2111da) (w 0x1834487430993b2 0x11cc5418c4d01fa 0x1c5c11e831d12da 0x19d4535895105ba)) (q (w 0x8748078e010da2 0x2dca18ec9c70f22 0x1c5450f434f80de 0x1bc026816c86cb) (w 0x2a0c07890328ae3 0xbc4397889b0ae2 0x16a422886a70d46 0x76c332862719ee)))) (q (q (q (w 0x8744d8823d12da 0x331a2c9c5f30aa6 0x164c4a88081043a 0x1dbc3378a6b141a) (w 0x207418e83650d1e 0x16ac4fb87910612 0x27646b484df038e 0x288447681cd138e)) (q (w 0x27dc5108fe28613 0xc764ec81c70b56 0x1af415886eb12a1 0x271c10e87a1141a) (w 0xc2451088ed039a 0xb406c8f1c86cb 0x323472b848f02da 0x16a44a884510102))) (q (q (w 0x199428f86270dd6 0x154c10e89b10cd2 0x23b40e689c70cf2 0x71c2d589f71442) (w 0x1a2c40e85f30d7a 0x137c4ec87910612 0x1b4c5068365063a 0x4ec5bf43098612)) (q (w 0x7344e3830903b6 0x27640e385ab13ee 0x59a0e3ca2111da 0x8f44b689a707a2) (w 0x288447681c712a2 0x17e02f8ce8838f 0x17a0e6c0811b39 0x141c00943098f42)))))) (q (q (q (q (q (w 0x23244c3861d0c1a 0x79c0f881f3121e 0x16b44e3808102da 0xec16b8c0d0afe) (w 0x92c1238033007e 0x25442a985850006 0x15fa18ec767006e 0x16c4736803f0076)) (q (w 0x154c3b3831d11da 0x1e3450f431d8276 0xec26fc57f06cb 0x154c283ce6d007e) (w 0x187430680128b27 0x5b40f3890f0b2b 0xc040824b1a92 0x11cc4e3859311da))) (q (q (w 0xc74184859708da 0xc2609d89510b0a 0x165c23683651a6d 0x92c01d83090aa6) (w 0xc262c289510006 0x199446481cf0195 0x189c1f685f3164e 0x4ec2a9859f1a92)) (q (w 0x7344e3431d8066 0xb5c184831d0b5a 0xc1258247056a 0x4ec01b89510b0a) (w 0x16c428340378f42 0xde2a9803711da 0xb5e3d084731779 0x352430886070025)))) (q (q (q (w 0x360c07690528613 0x154c3088a5f1b16 0xc763ca85ab0276 0x2b44303844b1235) (w 0x92c476831d189a 0x16ac16b83091cda 0x25442a9803713ee 0xc762108e4a806f)) (q (w 0x16ac50185531236 0x337418e857e87db 0xfb430a890f03a2 0x39b412588ed0f2a) (w 0x4ec5018553043a 0x16ac01b8a0d12a2 0x142c37c8e80863b 0x40c482482470a02))) (q (q (w 0x15fc32587630f2a 0xc7401f803b0612 0xdc2a987a50b56 0xc760f38daa848f) (w 0x25445018ae912d9 0xc4764037806e 0x141e2c28beb07db 0x27dc4a8803f006e)) (q (w 0xfb41254037848e 0x91c4fb80371cda 0x283201bc9510b0a 0x27342108a7110ee) (w 0x407c47685b117d6 0x92c1a087950006 0x280c2a98585043a 0x71c01b8e6f12a2))))) (q (q (q (q (w 0x2062123c9d91ad2 0x1d8c2d285a30bbe 0x154c2d88d490afe 0x137a1f6c03b007e) (w 0x137e01d803f0aa6 0x243c07e81e702dd 0xd9440e8a1f0c3e 0x137c2d689c70102)) (q (w 0x141c4b683ed11da 0x1964123803f0076 0x35a40e3803712a2 0x192c81e424793b2) (w 0x154c01d83090afe 0x192c6f843098b56 0x181c08f8c4d114a 0x1e5448d857f0c22))) (q (q (w 0x16ac2a983090496 0x30547258a0c8613 0x32344e343ed927a 0x191c60181d114be) (w 0x4c448783ed0c96 0x154c10e80ed203e 0x10842d589511406 0xfc12587950682)) (q (w 0xdc12389f70612 0xfb64ec81c71ad2 0x273430385a71805 0x1e541f6857d1b16) (w 0x16ac184803f0496 0x35a401b824713ee 0xde0e389d90aa6 0x3b8a123c5531515)))) (q (q (q (w 0x3ac452424b86ea 0x16842d1846f0ee6 0x21da184c5df0bca 0x29c41f6ca0d1f2e) (w 0x10845018553043a 0x130432b85a289bf 0x27342258763097a 0xfc2a9824709be)) (q (w 0xb64784890e848f 0x25b41268dd30572 0x1e542ba84c109d6 0xfc10e89cd0896) (w 0x141e6e9890e89bf 0x8745d585938372 0x1a2601f8e6d11da 0x3942f58def1149))) (q (q (w 0xb6416d86890b26 0x15d44b6824d0572 0x23b410e87630f2a 0x15d62a9803f1cda) (w 0x280c2ef887f07d9 0x280c10e83ec8b27 0x12a414386b48d13 0x21fc37285030a1e)) (q (w 0x164c1068c030d12 0x137c21b85750afa 0x24f41238e6d11da 0xfc2108553043a) (w 0x93c36f86b6848f 0x19bc3388849141a 0x16642cb86830eba 0x35c45244df8842)))))))) (q (q (q (q (q (q (q (w 0x15c417684791062 0x212461685a920b6 0x26c432b81db028a 0x19c450687a113ee) (w 0x154c10e86830eba 0x23b401f842104de 0x112c25e84c109be 0x16ac47689c7183a)) (q (w 0x87412385b10b5a 0x23b2123c03f1406 0x46408e896d0a0e 0x169423c88a506a2) (w 0x154c10e893d0f42 0xfb41238573007e 0xdc2108a03043a 0xfb64ec8d69038e))) (q (q (w 0x243c0e88cdd048d 0x23b437d896d0262 0x3b41f6813b1cda 0x35a44ec803f048e) (w 0x3032123c037038e 0x229481585df01be 0xcc0298287189a 0x1284253852b0a6a)) (q (w 0x1e84339846d10fe 0x1af460e8f970b5a 0x3b4184857a850f 0x7c40b6816f0276) (w 0x14f429a8c4d13ee 0xc262a984a10a56 0xfb615a8ab31d01 0x93426fc7951a19)))) (q (q (q (w 0xc24236849907da 0x24447688c9114a 0x19c01980a30142 0x287a184c6f70aa6) (w 0x119c29a8c4d1f96 0x1bdc18484a70956 0x27640e38037048e 0x229409d8df08613)) (q (w 0x199452e81690c4e 0x40e40f6896d203e 0x243c62687f3130e 0xec2f9861f0c36) (w 0x15fc2bc89f701da 0x287c3c684751f96 0x91c1848553043a 0x112184c9d9038e))) (q (q (w 0x384c1e8875d1d72 0x26c450b8d27028a 0xb5416783fa87db 0x23b40f983ec859f) (w 0xc242d589f70b62 0xdc12382871406 0xb564ec8d69038e 0x19a42f983651039)) (q (w 0x20d21b2c683090e 0xbb4755882f07b6 0xd943ae867106d6 0x285c0b4816d01da) (w 0x271c0a2834f04de 0x27dc10e8a03050e 0x16c447685ad0b56 0x276401b82470612))))) (q (q (q (q (w 0x23b21f6cd69038e 0x276418485b1028a 0x1d7407683648933 0x12641b4816902da) (w 0x16c4476821d07da 0x16ac4fb85ad138e 0x91c1438a030612 0x27646b481c7006e)) (q (w 0xdbc1db840c87db 0x3c4077896d121e 0xda41b583c71062 0x23243ae8671064e) (w 0x5b4076807d06ca 0x9bc4d8905b02d2 0xfb41518145069e 0x271c2d888ed043a))) (q (q (w 0xc242d589f70b5a 0xdc12382871406 0x261c4ec8d69038e 0x16c447681db05aa) (w 0x276418485ab13ee 0x3be2ab84de806f 0x12920dfc1bf0b19 0x71e2a084710116)) (q (w 0x19a433284f50a49 0xa1e16d8c6c848f 0x287a16aca4713d1 0xc264f482db956e) (w 0x134c21a4037806e 0xd96511890e864f 0x1e2c7d78f4714d5 0x103632380c287db)))) (q (q (q (w 0x10d63c2867520dd 0xa6224cc5bb1745 0x1c1a26fc36f0652 0x10f462e450788da) (w 0x15c6306857c8a4b 0xe8c4878b97143d 0x37543bd86948ae7 0x15d62e0843b0dda)) (q (w 0x15f22c9c1251089 0x16663ca8557023e 0x163a344c7831ee9 0x253c12b86c91796) (w 0x163e22b81550c86 0x3082321c659071d 0x35840c7857d006a 0x1a8e0fd86150b26))) (q (q (w 0x1692353c1dd1b41 0x131c31246f982b2 0x1bb42594707897a 0x83423380128967) (w 0x140c2718b30841b 0x11046f546ed8bbe 0x1f0e3038b308e77 0x14e629c852f1661)) (q (w 0x2fa40cc121030d 0x1e1c7e44307860e 0x56c0ac891c908b 0x28865e2857c927b) (w 0x3f12545c3d312d9 0x3409a4ab38b76 0x2c9e31c896c95d3 0x2e025b9c3231e21)))))) (q (q (q (q (q (w 0x3b46464bab83a2 0x2f2e19b80dc977b 0x1ac435980630511 0x68438b8f669807) (w 0x24747a786931bde 0x4a408c893d048a 0x1e442d8857f2036 0x10dc5984c218aa6)) (q (w 0x154c16b850715a2 0x211c52f87c2989b 0x31347cc8791016a 0x2cc23e1c5ab0aa6) (w 0x15f2626c79120be 0x3134303840d01be 0x24fc7498fab123a 0x1e8433a82d70f22))) (q (q (w 0x25648088c250da2 0x1af42a985ab0f86 0x168c2f487808f87 0x1e02071c0df01c6) (w 0x15fc2f18b3901ce 0x1e442a980e30afa 0x34ba073c6750f42 0x1c5c53547818f42)) (q (w 0x1e045988fb71673 0x3a4c7d5891d01ce 0x40443688675127e 0x1e4435e891312b2) (w 0x11b437684a098bb 0x17cc33446ed90fe 0x183447981eb016a 0x150429a88b31662)))) (q (q (q (w 0x7ae05a88470a2e 0x234445981f102dd 0x12ac7fb80670142 0x10ec70d80ed03d6) (w 0x1bb44b186c7127e 0x1af462e843b016a 0x22cc0f8816c83d7 0x19c05180a111a2)) (q (w 0x154c538813b1252 0x15046db88b28ddb 0x21fc31386ed0a2e 0x7ac6128f991ee6) (w 0x16c45c088d083d7 0x1bb424486668ddb 0x12260f585ad12b2 0x1222376cc5112d5))) (q (q (w 0x16c4468863903b6 0x1ef439c448983d6 0x1ce4244896c8e73 0x3a4c7d5891d146a) (w 0x1e8433a8791127e 0x25648088c250da2 0x154c48981eb0b5a 0x1f0c4af41eb8d7a)) (q (w 0x3c07341eb83d6 0x11e449e85a4801f 0x12263d0891d026a 0x5141f286391489) (w 0x25b42d5895f0f7b 0x24742a987a10e72 0x1b4c51a8e931f56 0x1ce648986750f22))))) (q (q (q (q (w 0x1ce40738fb70dd9 0x24743c0869b0cf2 0x19d43698e931f56 0x3edc2bf47399226) (w 0x154c2d8811901ce 0x1ce446847c38f22 0x3a4c7d5891d0f86 0x1b4c3c086751226)) (q (w 0x19e452c8ede8e73 0x1ce436986750f22 0xf7c6568a8c946b 0x18e4690804b0502) (w 0x2042d5895f03b6 0x8744ac85d1001e 0x35bc210843b1f6e 0x28d416387190d1e))) (q (q (w 0x7ac489896512aa 0x1b4c3c086750f22 0x123a007c739127e 0x1144040827d167a) (w 0x32e44d1824f12b2 0x1a6c33c896d14ea 0x1bb251ac6d30cea 0x20e2376c69b0cf2)) (q (w 0x120c43182c91916 0x1c94232827f04fa 0x2fc435884f3049e 0x11e4040848f054e) (w 0x10ec48e89590082 0x25943768421088e 0x19d43d0869b0b0a 0x24fc51a800f0da6)))) (q (q (q (w 0x3e0f587910e72 0x24f43e18c930995 0x154c48984471f6e 0x1c6461046ed8f42) (w 0x1f0e369879114d6 0x23443e185b10dd9 0x1b4c3c08739001e 0x1bb633c8a58801f)) (q (w 0x254a39cd0771499 0x22cc06582011dde 0x95c10e827d00fe 0x17482786911efa) (w 0x16841348a6108a2 0x1e440f589131d1a 0x1bb449f800f12c6 0x111c49e873912da))) (q (q (w 0x25642a984410b62 0x303c4a9405d8876 0x25ac3e487f30732 0x157c2be8a7f03aa) (w 0x191c2f485df12be 0x1ce44b686ed00ba 0x1e442a985b1127a 0x1767db8441088e)) (q (w 0x257c2be81db1779 0x32e2a986470bbe 0x5ac12b88690c05 0x21b42d088290276) (w 0x123c279851f08a2 0x7ac4b28955054e 0x108400789630cf2 0x17a621d89590102))))))) (q (q (w 0x73c0f78f450cd9 0x15f44a980ed191a 0x17a44af86070ffa 0x24fc3c885530196) (w 0x1744688fb70ba2 0x21a2065c43b12b2 0x40b406c8b1d04ae 0x76c0b681eb12aa)) (q (w 0x13cc28f845b10da 0x16ac4af82a7091e 0x7ac4b289550196 0x1744210800f12c6) (w 0x17446880811f6e 0x17621d8959127e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(2,67),(4,534855084371945943980223701127),(5,9408879931166014644392),(7,69823915659921623767523380),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,1040433780048076967),(27,139649050722388),(34,262463238002880236610539167766),(36,423372451980984327),(37,3837359658831538552840),(46,38552257081940396340291352341100044340),(47,74357498236005667501834391),(48,8265100717857529208985),(52,69826370871355),(57,47833118089236),(65,436884902144081949),(66,5354796317494725334120294602817540),(67,178283314408939000453610389508),(84,17114513494),(87,62871706577752443885592712),(90,1031445275377049801),(94,122607224619151),(97,9076798003793396162710),(98,68010268698602296885616785),(99,9335043411426850447508),(110,262463237744544753136515039236),(113,4990076945549871644891738849583251),(115,4685803661178187157829537433280644),(116,8560262141533687939208),(119,972894630655205523),(121,14942245541958624911366),(131,454892702778236933),(136,25388475337674377253666820),(137,3837283095438648746009),(160,123615875086324775648419849),(165,391835709717291015),(171,47832111587335),(175,67792737405722999415309849591187800130),(179,1032256),(189,1144031959606591520),(201,4501284810151336230941),(203,4362510361),(205,9335083944373252595860),(206,10940022939),(208,9076770979996205965462),(209,68010047216058627024666772),(211,51130847731741),(212,69826371108911),(214,981897982156210240),(216,1139528917520589001),(218,62870636581021727692275848),(223,391851654716334102),(224,108312969494662),(225,5111771402567281864138860839272596),(226,574468863618817452035002777672),(227,8560329692229227651207),(228,1144037465621504206),(230,436889298781020182),(241,130618134431408136),(245,7933059317379904643124),(255,4058752127208035762239),(262,8043748802220925706402),(263,2150150837085292667578302660231172),(264,604184865318429938479321612437),(265,9335034403677772824780),(268,1139500321626857493),(273,3837386693621563334694),(280,70126147096801536703266948),(281,10773348923201055662084),(282,10773348927599370608644),(290,810742502202318980),(291,101553347930352102320373776),(292,1026915284316102788),(293,64987179210648400935698580),(294,1026919682631049348),(304,10847144907794660253702),(308,8449631224934608576665),(309,126455515512999),(310,126455716831366),(315,14362878038),(316,14905446628855839596585),(321,12886237208),(322,906210194384828244073138995238),(323,108312969576589),(324,101716705206406),(325,7969822193993922060423),(328,9076870068535266394247),(329,73751411787513494880026761),(330,85771571437601),(338,572024229395554336),(339,3837283095438514528281),(340,4021809092317285990449),(343,69825297129531),(344,3837386678228132069401),(345,32038895677780574146494492),(347,50583239294995),(349,441403896880578610),(351,262472305979671133941301526556),(352,50583239565331),(353,63475284052849770200481939),(354,102266259734690),(358,69823350833181),(359,59927746158624),(362,1144031961552789569),(363,8523409190731657134287),(365,17046683735),(372,9335065929974743187604),(375,3355828239),(377,8117540287063462060180),(382,9076843046387410083975),(384,72240106916522971331068040),(385,9298059812246435643424),(386,954862087519248519),(387,131405465116806),(388,17047404670),(396,17114628196),(398,436878302859436054),(401,13429698115552707969092),(402,574473396168393918636818047112),(403,11953940565911451246596),(409,722987209224391705216009207848),(410,2150098844208105591415719610859524),(423,40134322102279),(424,7859209291242790887558),(427,846777897163456660),(432,6936804533563372576901),(433,571992890025566240),(434,1144000075715321916),(454,56631627472937),(455,16913473632),(457,1121518367436087446),(458,9076897086833086128283),(470,6308945939),(473,1139514621251829917),(474,76473782561670216627486877),(477,1139514613868953628),(479,1139514621721690274),(481,69825498578976),(482,125908377215139),(485,2150158270771006118245676999884844),(486,21103644591356310488466182758950354988),(495,8523595835),(499,25388807397082652290990086),(500,41210449402181753320339205006214480020),(501,17047224511),(502,626468995025186885150669602985),(511,1567305453124837404),(513,7933059319581075726472),(515,7342691439533838475398),(517,10939588632),(518,9076811514592278274198),(519,80273342496835),(520,32040076413534073967386652),(521,53332488618063),(522,32039670540121858879045636),(523,224307217989731),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(530,436895898468458528),(533,1013431426018992285),(536,11953868503918762827780),(537,262473514794756239832910438404),(538,1121523316177797284),(548,954875284611965060),(549,1026932878649892996),(550,1026937276696404100),(551,1026937276964839556),(556,17614177713508382658974751463701684228),(558,262474421489161483201370275844),(559,2150190453584585906418744278794244),(560,12027664488512367419398),(561,30830486416546749686530052),(562,12027736550504854511622),(570,1139534415213011140),(573,963883583378350214),(574,1099005867796832419),(575,1035945575865442438),(577,8523726907),(578,3579091728801565245449),(580,38385839911141526730682797710891843636),(582,1031441426146336915),(586,954878033323925636),(588,9187586561773468557465),(590,1139527816062607517),(591,53332488618047),(599,8449599694788474871961),(601,75264081852691056560775366),(604,65289410679057909309161607),(605,15053020595190753755202),(607,923326993851793540),(609,31435797989182994966487072),(610,932334193106534532),(612,70126147105815334436937873),(613,986377388634980484),(614,572010484829003801),(615,119860593524899),(618,468425493705203782),(623,8560158544446459527332),(631,1067447680156934276),(636,9408947493957323702462),(637,9076843046386605293731),(642,1076480171736342663),(643,8523409190731657060548),(654,712789),(658,73752444949314405024342149),(659,262472305868950137102397882384),(667,8302034753247350726816),(668,8302016732799110881332),(674,69827176546369),(676,123707944058944),(680,51682885181459),(688,65289853477490068022427795),(696,73752555643291296035217556),(697,5152266893807543788071336395907125),(698,75264635313560062533075092),(701,990910679573102740),(704,391853302507315220),(705,4161183766),(707,3837386685927398170694),(709,47833453633555),(711,9297915687712913547337),(713,1013427027301343385),(714,995412629462950021),(716,990910679572979859),(717,3726625148993387438105),(720,999917878962077846),(723,1013428127551529110),(739,1013420430365892761),(741,2550317075),(743,21103644601263457654040081686669410348),(747,722988418814451728636589441028),(748,52232909922324),(749,427877702889340951),(750,119687567288493310613225538),(755,628947897159993720095716720790),(758,70125667467947571225632921),(759,786499),(769,722988418703555085364703068164),(775,9335151509363181977757),(780,292766964148019217),(784,9335047910077265846336),(785,65289853441461269392728214),(791,436896997912920086),(797,572013783632502857),(798,6107619353),(800,1139537711398584407),(801,16913473761),(810,572010484829044758),(825,1040449725718405270),(827,31435797966661147733557284),(829,3726688205987186515988),(830,53330676531260),(834,65289853472986468395065491),(836,139104663568484),(841,1062977070777794724),(844,2576128482901506729126833940480006),(849,4949465081598539405483612038176916),(851,35738288988177),(853,127007083225174),(854,1121523314164293729),(858,1071984270166769830),(860,1031423831812808851),(875,1040457422299799716),(883,9187577552925684768964),(886,130307497295924),(892,74356907868128918665109651),(893,11073396756),(898,9683608100413065772274975696241335942510660435974),(899,1135030266232430748),(900,8523368653936024666308),(901,9335115478367811158180),(904,200118431940684),(905,200118431744044),(909,1139541011276013700),(910,1031448023216103557),(912,71637304344289428509073540),(913,1135037413527748780),(918,1648378493358686254),(919,1648386740299874350),(924,631414709962848949953109344308),(925,8449622214436684669076),(960,1044962122512654543),(971,140204444541157),(977,9372062948129248084000),(985,7859141737249454194841),(986,14647097636781151133702),(990,8523620377),(992,1040471),(998,4685941425714160517145),(1007,136904499511396),(1010,122406174444905658178387972),(1021,4381493223491685054086858595696774),(1024,1751936540138848260),(1025,1134992874514653269),(1026,118779396986059571631013892),(1027,807170154911494033511581073480),(1028,626466878298031264889001279512),(1029,1751958533056086060),(1030,1823994134176776196),(1031,1842008532686258180),(1032,7748447747163028619411),(1033,2028404386586195586886435954900998),(1034,3350793),(1035,17114792056),(1036,65287897924442826694787205),(1038,9003002018100078477460),(1039,4462664967283387205360403575185556),(1040,69825297129494),(1041,468429892288651341),(1042,3350811),(1044,3252517),(1046,3350821),(1048,252559716987521837668862312452),(1049,3350823),(1050,1769972931565568044),(1051,14352044320389790793794),(1052,1783483730447679532),(1053,14499618272979467206722),(1054,1819512527466643500),(1055,1842030525603495980),(1056,1176501089039917271056484411686916),(1058,9187469461036398715076),(1059,1031442526463713481),(1060,3355754521),(1062,9298064320797154025604),(1063,3350845),(1064,70126220825214540153864254),(1066,7969880750134456926341),(1067,33551602663459632861003820),(1068,490934144717955118),(1069,3318085),(1071,2679109),(1072,69826371108929),(1073,3252551),(1074,3318087),(1076,468396903785209861),(1077,14942340130748496445506),(1078,14610298737421724516418),(1079,1121517267924459668),(1080,3187055),(1081,121504558489632),(1082,47830433603591),(1083,468430992873914404),(1084,2150187984959095415146879673450502),(1085,3318097),(1086,9335151509363249086651),(1087,1040453574143418569),(1088,14905446628854698606621),(1089,3318109),(1091,80273342496875),(1092,756685010740740136),(1093,1026900988382969956),(1095,900800198816596040),(1096,1013428127954018461),(1099,954843394345042004),(1102,864771401797632064),(1104,1062977070777794597),(1105,138548264091780),(1106,1143994578694602878),(1107,963850593599782998),(1108,1035908187637710950),(1109,5756068777312087449624),(1111,8523259926),(1112,756683907134595081),(1115,1144037465621381325),(1116,69825498579009),(1117,13423353928),(1121,3763527633344072458260),(1126,10134478901),(1127,833265441161150488),(1130,69823350874141),(1131,684627416702812184),(1139,262474118076930293647676858374),(1143,1121514519011033236),(1147,9003087595839921340580),(1148,1008886589873487968),(1156,9408974495212176195686),(1162,9187523500931043066009),(1164,9335178535360133562461),(1165,8117540287063797563573),(1166,810728206269186100),(1167,75264155684696749931561094),(1168,1062977070777933987),(1169,70126220906306276918108296),(1172,8523368657784785150088),(1173,1026930677142986857),(1175,75318694191124),(1176,69823350833177),(1177,1117012568382709880),(1178,1335416),(1179,5111783781967674704429161278636185),(1181,1108012515215138985),(1182,7932910683750807928884),(1186,4422080338314117699579800034803847),(1190,1139511872942481555),(1195,54429382639636),(1203,69825297096763),(1207,60480052568105),(1208,3984965149812410720297),(1216,3837197511650619736100),(1221,3837377668281373466665),(1222,436884902143926289),(1223,1134992872366907445),(1225,1026930674324283433),(1227,8449581680390435315848),(1228,66196437058138960729112723),(1229,1031448024021803144),(1230,544994385696727110),(1231,999917878961823879),(1232,990910129817165977),(1233,140203236565190),(1234,1117012568181407864),(1235,4161183769),(1237,1116972980930379896),(1239,5839003698),(1241,623990997887383082222459519124),(1245,1035953272043544681),(1248,1139536613296603300),(1254,604183655912936430039030988932),(1257,1783483730917580844),(1265,46732801286149),(1272,436895897461628957),(1278,139103254085696),(1283,16979329088),(1288,1144053406526062688),(1290,140203236565127),(1292,16979574880),(1296,604180029024783576818594332704),(1297,4362567709),(1298,463922444504809545),(1299,382835107532316694),(1300,16979255381),(1301,139100301295668),(1302,69825297276990),(1303,53332152991769),(1304,382838957635182617),(1305,46733271146521),(1307,463922444504735766),(1308,56629009915929),(1309,2150170653798360943369593620054020),(1310,436896994557108244),(1311,8523538485),(1312,102265387180181),(1313,69826370846742),(1314,69825297104918),(1315,6510272577),(1316,5838979125),(1317,15717068780756244143063044),(1318,9408839395470833500310),(1319,712771),(1320,8523538517),(1321,73752444949314405024301189),(1322,7969952822025367494789),(1323,35737684910105),(1324,130304208306228),(1325,130306355789908),(1326,8412688192242479177875),(1327,73752777004220180550230217),(1328,999917878961578119),(1329,8302025742199402438809),(1330,274854729019115366590001463342),(1331,977365238222078024),(1332,64987179143083960426365063),(1333,1099008066954502340),(1334,9335151505515361149124),(1335,73753182891143743537709225),(1336,8523368657784919367830),(1337,572017632124526614),(1339,14905541226988472623148),(1340,8449622213886123122823),(1341,69827176415297),(1342,8486529217774857560160),(1343,689132662241525788),(1344,1112492474403037332),(1345,3557064724),(1346,9335178535356911689821),(1347,7674552683927042113669),(1348,139104663273524),(1349,1144013265761198132),(1350,262470492037476332793191841836),(1351,9002857885867424587923),(1352,9002970478057333629075),(1353,7933005284632488460420),(1354,74357239914028594649227399),(1355,4026966036),(1356,1139529467276009619),(1357,8560262140434176327816),(1358,977365239832690760),(1359,7969952819276588228755),(1360,74357239927539943622721671),(1361,8117540287063193264261),(1362,725165861937872960),(1363,9335178536458236108963),(1364,8117540287059636330629),(1365,68010047053911997807755400),(1366,69825498669118),(1367,46733808001044),(1368,1148556458812842023),(1369,9187577554024457904281),(1370,9224371956933029240979),(1371,2072663),(1372,65288783476246955034812552),(1373,7416460413525734768776),(1374,51682885287958),(1375,69823350751254),(1376,4362485798),(1377,7969952819276588228756),(1378,64987179116064012466552977),(1379,8560262138234816569353),(1380,9076870067984168173734),(1381,69823350833184),(1382,8117553797861740028052),(1383,69823350849574),(1384,1040455223679312073),(1385,65288783381671362859958405),(1386,8560320698775009566884),(1387,74357940935341590908985522),(1388,8560262140434176311432),(1389,16711352344),(1390,140204645818432),(1391,66498484090639526938181777),(1392,69825297129510),(1393,16711843924),(1394,69825498456112),(1395,139654888955999),(1396,6641530511650192507015),(1397,4026966052),(1398,1135032463845400645),(1399,8560329651540653170750),(1400,454914145604223049),(1401,4161183782),(1402,62871706505693199774892168),(1403,81919790981188),(1404,564561110846428449288239874068),(1405,3984965149814021595204),(1406,95668787273862),(1407,74357719601440902301991080),(1408,3837377660034230853670),(1409,69823350874150),(1410,3837386691974577856580),(1411,436895898602479645),(1412,8523235366),(1413,8523825246),(1414,3726683695789549985833),(1415,8412616123095850721344),(1416,4706086069875033720009534223843460),(1417,572010484829044761),(1418,47830903496712),(1419,53332152623112),(1420,810733700538114069),(1421,626467786025566774630070681732),(1422,1787965337157812228),(1423,5132066193989583901000432711270568),(1424,414377898519330836),(1425,3726571104149598183449),(1426,69825498677280),(1427,1144013267908943924),(1428,8191327264457340993574),(1429,74357940935341591244529842),(1430,8412616116498780954676),(1431,8449599696438547423365),(1432,981897982156111924),(1433,46732801245209),(1434,62871263824369476659413128),(1435,436899746289295377),(1436,1099005318041018564),(1437,139654687866944),(1439,136902083592256),(1440,495453140528119846),(1441,554002134774620228),(1442,454914145604149268),(1443,3837251568591855493145),(1444,69825297104934),(1445,851279847053607069),(1446,17047691390),(1447,2039934),(1448,436895897662758932),(1449,1139538264443338916),(1450,382843355278901268),(1451,9002839869819446468756),(1452,382835108740366361),(1453,53332018634777),(1454,66497856775238581711151237),(1455,864776896871931929),(1456,69825297104947),(1457,436895898602676292),(1458,16913473600),(1459,8523137049),(1460,436895898602283028),(1461,9297861628023502684180),(1462,47834259308569),(1463,436900846605959197),(1464,122602056810528),(1465,901251784397691971129102073876),(1466,1002753497152480338513062150150),(1467,3557081110),(1468,9187586561773334503608),(1469,463918595274252313),(1470,8560320698775009263749),(1471,328785314934104086),(1472,2147688456),(1473,238708374114467845),(1474,1071983720276738214),(1475,382841706011574301),(1476,9408812373322977427551),(1477,69825901010985),(1478,3726571094801937383449),(1479,16711581748),(1480,136901614051380),(1481,9187586561773334364313),(1482,4464566973385440542788),(1483,9335025395928627650713),(1484,4362510374),(1485,1031430430090764457),(1486,53332622934045),(1487,9187586561773334241433),(1488,8301940156211544694937),(1489,9187586561773535666329),(1490,69825498677313),(1491,9335047913926496256052),(1492,14905446628855168466976),(1493,1946361864),(1494,9002984003701568995476),(1495,1121523864994226360),(1496,69823350751257),(1497,13825794191),(1498,1139535514053419196),(1499,4058752127208035762198),(1500,8302003217603390636168),(1501,1121523316177813670),(1503,9076811514592278274246),(1504,3837377677628094578708),(1505,106115557138606),(1506,121502545199136),(1507,73752887558569537844977832),(1508,314470321470415540720478142508),(1509,262463237486290336104581316612),(1510,9076870068535266418854),(1511,9187577554024458166456),(1512,3726625148993387438100),(1513,604180027954741832651149353093),(1514,7969822190145161576581),(1515,972894627433259077),(1516,9187586560124268249257),(1517,1121523316177961144),(1518,9334881263145278742681),(1519,846777897163235461),(1520,1035937873579024425),(1521,7969952822025031950489),(1522,1022420481855627428),(1523,1022418282630906004),(1524,1148557007630540963),(1525,968391031027835033),(1526,127558852305022),(1527,8302021240249378193558),(1528,1040457422433992870),(1529,3837359656632179826705),(1530,8449437547608159715461),(1531,544996034964398118),(1532,9408852906269715611798),(1533,14362534021),(1534,15101067328),(1535,418870503634346005),(1536,9335151509363249086587),(1537,74357719601440902302081201),(1538,1139534415213011092),(1539,9076843046387611984070),(1540,73752444949314401467441285),(1541,963869838073323654),(1542,1022438075987951764),(1543,69823350931488),(1544,1040449724912705683),(1545,8302007721203017785480),(1546,69823657410009289765077124),(1547,4949472509843348838667799039115412),(1548,9371972920119111884869),(1549,47833118089224),(1550,9371972920119112179817),(1551,8412670170691841892436),(1553,544758907138954726934582444164),(1554,8412616116501197168692),(1555,1135032463845695593),(1556,5839003701),(1557,4362510365),(1558,4161159193),(1559,122408425186410819356295234),(1560,544992182982221832),(1561,436895895045480456),(1562,465521072037195040879723323460),(1563,3136216737647807332357),(1564,2150190453584585897409895756611588),(1565,35737282355232),(1566,1787965337627713540),(1567,119688342092277903713206338),(1568,4362461201),(1569,7969880755084138324101),(1570,53332421550112),(1571,53332421550148),(1572,17046528094),(1573,8523595801),(1574,4645228938148338070026940874915892),(1575,436900846203641888),(1576,9334935305786890158132),(1577,9187519004480523280552),(1578,279250666902462485),(1579,16711975012),(1580,16711680064),(1581,4160954387),(1583,572010485097168925),(1584,572010485097603104),(1585,17593863929875),(1586,47833453936665),(1587,2147688468),(1588,32038784983802034472189980),(1589,207993875794555023565875363844),(1591,9187519006129790722216),(1592,7859159753297432559769),(1593,136904231075936),(1594,468430992873930793),(1595,35738154770449),(1596,8523726945),(1597,1040432680737775752),(1598,1013429776953188487),(1599,9335025395928627847325),(1600,9408812373322977894601),(1601,1139528917520195737),(1602,8117540287063797440645),(1603,14942159953224739758086),(1604,9261364504478491115668),(1605,8523227183),(1606,328785314934104084),(1607,70126220933327874010955926),(1608,262463237855265752723526688774),(1610,626471413061253001856599474333),(1611,22542136057863),(1612,1819512527936544812),(1613,4624934147632914851794182187778205),(1614,138553566175358),(1616,138553096519884),(1617,574474002033400409435856822470),(1618,557138912068617926376649146470),(1619,16443154516),(1620,69827176046639),(1621,1148545463832068262),(1622,69825296998447),(1623,4021795574921199894572),(1624,8523395679932775022793),(1625,4021795574921199894577),(1626,22542136057873),(1627,1071983720276877513),(1628,1148544913740849353),(1629,69825498456089),(1630,51683154124822),(1631,468430992873545735),(1632,32038895664264827462058000),(1633,3984965149810598518789),(1634,262470492148165809933201719312),(1636,200118431744049),(1637,1135012667737251865),(1638,136902083354649),(1639,25390246441303524251942918),(1640,981897982156013608),(1641,4362469408),(1642,65288783476248604302254213),(1643,968391031363379333),(1644,40134926139417),(1645,9298118379386046660742),(1647,8523395679932774949014),(1648,468430990793490473),(1649,70125667467947571359654023),(1650,27491079413798),(1651,574473094970082794893887996036),(1652,74357498236005667501834374),(1653,8560262138234951311495),(1654,468430992672219143),(1655,3837386693622905561120),(1656,382828510462550021),(1657,572013781887369257),(1658,262473817100029646079260827668),(1659,3837386691975651647561),(1660,3837386691975785865248),(1661,8560262142083443769477),(1662,69825900912665),(1663,106115557138460),(1664,4094124070),(1665,14228660308),(1666,574473094970082798742581878982),(1667,12953288732),(1668,486445941273698372),(1669,8032148671856153285989410246230045),(1671,468430989316923428),(1672,65289669010057028514799751),(1673,17614157431096058850378155918396276740),(1674,314468809833471633322033012780),(1675,11207688214),(1676,1144052860663341242),(1677,887308094182588581),(1678,16711860310),(1680,3837359659931050475552),(1681,999917878962077875),(1682,35737282281494),(1684,1040457421158785193),(1685,53331616145440),(1686,1139548706783535252),(1688,56629211316271),(1689,56628204453895),(1690,17614360195764927892965315670062546948),(1691,604185167070210948325499510932),(1692,14905446628856040955950),(1693,53332622811168),(1694,1148538315999994054),(1695,73751264213558706180432020),(1696,1121527164602982598),(1697,7859218307238809895077),(1698,436900846606229533),(1699,7674638256168252801039),(1701,65289410679069454651039877),(1702,9261238420729274294334),(1703,3837377677628094857224),(1704,334876068736615116461166612390952561721492),(1705,1067410293070250052),(1706,65289927187903518518485139),(1707,9187586568371612352696),(1708,63778253305456582278062212),(1709,4990042280206309504225034221305990),(1710,139099495727144),(1711,1139534415213011077),(1712,7969822190145161560199),(1713,7121271967703197057160),(1714,574473094970082794893888102536),(1715,70125741290952663082532997),(1717,9003056068993060610221),(1718,9187550532977523703905),(1719,1099008066954502308),(1720,1121526065091354820),(1721,9076770979996407218326),(1722,65894316409824727669407808),(1723,1121527164602982497),(1724,2720990398597103008519764070974132404093550658),(1725,12684107805),(1726,1121522215726686392),(1727,3837377684775725768740),(1728,8449622216635707965641),(1730,8449437547608159789189),(1731,15089819494550180372486),(1732,74357719601440902301278233),(1733,9002984002601856114836),(1734,75566940623003906559590578),(1735,9224493560170953719986),(1736,4362510358),(1737,959366236768223379),(1738,65288783422205408773832849),(1739,74357129233564152390754357),(1740,9003002018649834406021),(1741,9187469459386929922181),(1742,53327991848968),(1743,7969862718693315870856),(1744,292768063391268881),(1745,17114824800),(1746,436895897662758937),(1747,51682885484566),(1748,73751743860435318383739014),(1750,436884899660742676),(1751,269900248336117322408884977708),(1752,29139004497942),(1753,1108012517094449353),(1754,64382716314351885700243604),(1755,53332622835729),(1756,8449455562006065258644),(1757,53332622778385),(1758,8781695141208057897161),(1759,69823350775825),(1760,977398225181523992),(1761,463926291520200745),(1762,15944596504596),(1763,4464440867097980248072),(1764,35738289086493),(1765,8523368657784919343254),(1766,69825498603582),(1767,64382716314351885230456980),(1768,262471399174598936929398964252),(1770,8449581680390569533588),(1771,70126220946839223790018693),(1772,70126220906306276448305288),(1773,9335178530960543547549),(1774,62871263855893024783581320),(1775,69823350931481),(1776,1040457422434017446),(1777,56629211340841),(1778,8301827550826086908040),(1779,9187518998432538239112),(1780,8523259929),(1782,35735805804552),(1783,9076798002144061571207),(1785,9335151509363719110844),(1786,6510092336),(1787,1121518367436087431),(1788,17114595424),(1789,9076770979996205637767),(1790,17114038300),(1791,1148544913942175945),(1793,292763116192899092),(1795,9335065929424987136153),(1796,1130525566757953671),(1797,292768064666312729),(1798,1040457422433755271),(1799,9002961468658854166676),(1800,8449581680389965119635),(1802,35736879628305),(1803,103908211408928),(1804,8449622216635707891860),(1805,1031442526463664276),(1806,968373436022988947),(1807,70126183868677649702387846),(1808,9003002018649833898131),(1809,4990064567963310287404148496597126),(1810,8191327264457945718919),(1811,14315123785353289572356),(1812,7969714099905612644361),(1813,69826370871318),(1814,69823350931504),(1815,70126220906302428560302276),(1817,69823350874134),(1818,9187577554024525136041),(1819,544994935452770340),(1820,139653077254208),(1821,8449599694789079015572),(1822,1139532216055480348),(1823,114905475432480),(1824,617050326306177060),(1825,1076479072627450006),(1826,8523364151435908554902),(1827,4462664967283387205345010210996285),(1828,292768063391211537),(1830,55528894308372),(1831,123314344747336099095494722),(1832,554003234286264358),(1833,56631627259945),(1834,454892702778163205),(1836,56628405936150),(1837,1677885448),(1838,995412079304810661),(1839,463918595274121235),(1840,57181517258799),(1842,47830433693704),(1843,51682885287961),(1844,139103656788064),(1845,8523368650087532626056),(1846,9371914347487110922366),(1848,68009936535594184767340680),(1849,274853519207743932435632537604),(1850,139652338819167),(1851,144294679032498808326202026140991415001134),(1852,69825498456124),(1854,1135017066924613713),(1855,2150158272886700134584118252052486),(1856,1071984268623061157),(1857,1008926177124515936),(1858,574473998380395573308752715798),(1859,436891499951816733),(1860,454892702778335252),(1861,8560118009301034123397),(1862,4503229787095005882048728666259588),(1863,65289410719601851297374341),(1864,454899300049502253),(1865,8560329705974398263431),(1866,15717068780757343856017412),(1867,1648378493358686257),(1868,262470492295739760873408970758),(1869,990909029500002437),(1870,66498890031625530464845957),(1871,47832916992025),(1872,1121527164602957921),(1873,6678405983748827086872),(1874,1013398437112283152),(1875,9371648620262064889941),(1876,1648378493358686247),(1877,10847144917140509089798),(1878,9076870068535266394151),(1879,55617081744409742328144007),(1880,15089819494548301324294),(1881,9999654948),(1882,292763115857379348),(1883,35737148104736),(1885,65289853418943272866545817),(1886,110621398517228527652814911),(1887,1843264),(1888,611612505554079163135789801636),(1889,2576121063724932449364843182899244),(1890,8560329651539981877273),(1891,56629010014249),(1892,2251609936497483573855380341899308),(1893,436895898468089885),(1894,22541666271249),(1895,382835107062530056),(1896,69825498677328),(1897,436884902143983641),(1898,463922444504473625),(1899,15100870696),(1900,2398355985748044619813),(1901,15089914069593136472110),(1902,954875284611965077),(1903,604186074354943536044875022504),(1904,70125556787483129102409863),(1906,8560104494653659881605),(1907,70125630574459423940616337),(1908,65289853400911829846261893),(1909,9187307307257403064453),(1911,4685941425713019625513),(1912,9335097462319832473769),(1913,9076843046387410395302),(1914,11879063617),(1915,56629009989673),(1916,122604069830694),(1917,3837251556495415607321),(1918,140204376522816),(1919,257511175171498902040569094152),(1920,572017632325853249),(1921,238718270792957957),(1922,382843355748802585),(1925,16979525696),(1926,65288783381669163635449991),(1927,55529364168745),(1928,454910297112125460),(1929,144296838723706290206013813650359027146756),(1930,17614360195764928003663795611616092181),(1931,53332622876701),(1932,16643981376),(1933,4161232934),(1935,1643872141999194156),(1936,2150098845719447346883892655210500),(1937,139100301541428),(1938,10133946421),(1939,1139536614974103716),(1940,139104864944248),(1941,1135000025098764425),(1942,16913473662),(1943,4949482416688578056022604863799428),(1944,55617266207344130883035289),(1946,626471413061253009003425054877),(1947,69826370846771),(1948,136899398729752),(1949,702645111263600673),(1950,1013431426018943123),(1951,139104864895072),(1952,16644030584),(1953,252559716987521837668862337028),(1954,1013424827203485712),(1956,125907840344228),(1957,609136625549358421578226147490),(1958,9335183032362221281449),(1959,1112516666678870180),(1960,31435871780652443064893447),(1961,136354542321728),(1962,262463238002884740209226858500),(1963,1044936280432255139),(1964,722987208486467894123423760388),(1965,2150173129678587115110931150110740),(1966,8117288054694178029629),(1967,2213847997219260760069),(1968,32038895677780574146437148),(1969,32038895686789422668619804),(1970,68912756696696125531791401),(1972,127007486189734),(1973,8486312991661798793241),(1974,9150287688079015387221),(1975,8560320698774204096645),(1977,8412526037911579992116),(1980,572013781887393833),(1981,8264843959344669401113),(1982,604186074354943536044875063464),(1983,2150098845719558045365482201071620),(1984,64381978300462753186365464),(1985,2150158270771006118239079124811820),(1986,122406875511274444941312006),(1987,42041541452770861791971978035911262340),(1988,46733606690845),(1989,55616380669045303128760456),(1990,21103644608692306335893573955815178265),(1991,8560226109437932765193),(1993,65287897906426778783719557),(1994,76473561142190686250369192),(1995,9371981942711529709673),(1996,8486529193585601749044),(1997,17613995112394178188941906138840055814),(1998,1035953269560516713),(1999,124809201172684),(2000,572010483352510493),(2002,70126147164368727669645445),(2003,122105418783588687511167017),(2004,121502545141785),(2006,14905446628856040898589),(2007,139103724937380),(2008,32989308690452),(2009,8560329651540653170713),(2010,64381941429492603098791988),(2011,1031444175731146949),(2012,7268485594932174037033),(2013,436884902144081945),(2014,3837287601237500936200),(2015,69822545518633),(2016,17614238568165740544017971682778382365),(2017,1144053400016183349),(2019,144296839433669864773165352837227412168722),(2021,1139531116745236676),(2022,1139537160501665897),(2023,6308945990),(2024,436896995362414609),(2025,454917443333464069),(2026,8560262141533687955592),(2027,9335061429123894853728),(2028,6641530511650326749316),(2029,65894242622850078675615876),(2030,11953981098307493601284),(2031,571992889958408224),(2032,2150158270771006118245675523375133),(2034,36574064813484140019458089),(2035,1144000075715584033),(2036,864776896872185889),(2038,73752924596187168736092313),(2039,8449568167941815607444),(2040,238713322386694149),(2041,292758717542432797),(2042,8117526769666905841817),(2044,391842306787090457),(2045,15089733919008555704326),(2046,69218862422772157221511304),(2047,8449626716386238996644),(2048,139098421985304),(2049,139101643276352),(2050,139103656788032),(2051,8412616123098266935360),(2052,8412417925680925843484),(2053,8486403099393105141824),(2054,65894242622850079749456006),(2055,9371981927318366920809),(2056,8486403092796035375156),(2057,8486403077402872586264),(2058,119860794826885),(2060,31435871731112847029379097),(2061,40546159957511018193840255936633307289),(2062,8560262142083443753095),(2063,9371617095063800545304),(2064,571992890763640861),(2065,8560329651539981901849),(2067,292763116192956445),(2068,139654620708951),(2070,436889298781020180),(2071,544994385696464934),(2072,1103503968993730758),(2074,9298280511172125073473),(2075,9297771557680960929864),(2077,103914654621847),(2079,139102583783488),(2080,184663529318678545),(2082,105562780213273),(2083,16980295843),(2084,9076811512392852299977),(2085,626465669888815059372287918226),(2086,3984965150914137202761),(2088,544759510679549847462586015892),(2090,71939609662750368669941926),(2091,8486484173537817460935),(2092,534854177714488233604045406340),(2093,17593863946245),(2094,6641516992599805034512),(2096,70126147105802138955186309),(2097,299612925378856203508879925255),(2098,17614096561584327188257083269163917359),(2100,6510092348),(2101,12684369985),(2104,3837251565841264443409),(2105,68916667739741308687400985),(2106,1044962120633180246),(2108,139102583685172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f42288b4711a1 0x7ac2a987390b3e 0x3672065c79f0842 0x123c22885a90276) (w 0x16ac468895f0102 0x1e7c32980cb0b62 0x10840f5855312da 0x10ec4ac8441088e)) (q (w 0xce463540cb927e 0x79c12b836b10d2 0x255409d816b02da 0x23440078f6a8ba3) (w 0x174065893f0b62 0x32340768a208bd3 0x189c325895f03b6 0x17442d047c38aa6))) (q (q (w 0x157c247845108b6 0x1746040842103d6 0x168409d8257157d 0x1ff44a9848f08a2) (w 0x2043e185d112be 0x3c4b1879103d6 0x24fc21d89590842 0x32e2f4805d0196)) (q (w 0x3a0428190570b41 0x390c3b786911dbe 0x234449e86ed0342 0x17426385e90196) (w 0x111c00787910aa6 0x100a02ec43b0882 0x1a443a9828f051a 0x140448e8a590f22)))) (q (q (q (w 0x17433c8e431c4a 0x24f42d885a104d2 0x7b470b405d888e 0x23cc4af87c90197) (w 0x320c3f88ba70f6e 0x25b41e9896b0f22 0x154c22085b10e72 0x9a6223893d1f6e)) (q (w 0x254c146c7f312d5 0x9a633c8a5904d2 0x254c18581ed07f1 0x320c3f9875311e6) (w 0x257c1f2896b14b2 0x390c02e864b0a06 0x24f439c896d04d2 0x111c33c85530b62))) (q (q (w 0x144c183405d8882 0x1dc0378b1c84d3 0xc1e3c8844a851f 0x167a220c7e1164d) (w 0x3ffa263c5530b62 0xfb449f4513847e 0x404461286d10e2a 0x76c46843ed92b2)) (q (w 0x268c50a847a8ba3 0xda44178eaa8bd3 0x1e8426346ed86d6 0x16bc2a9859e898f) (w 0x1c6453547c38f36 0x247612b8b48905f 0x34ec27b85f31af1 0x23cc0ea86670cca))))) (q (q (q (q (w 0x1e34641855303d6 0x41e44b089550b62 0x1cac78f4a2192d6 0x1a0c1698caf0e26) (w 0x11d44af4a358cfe 0x134c216866312b6 0x10844b5907909b2 0x136637b85ec885b)) (q (w 0x24fc48e8ea91691 0x13dc41d889909b2 0x13664b289550a2e 0x128c49e846f0ff5) (w 0x22cc82e8b5d0a82 0x7840ef88f30776 0x199c2f985fd039e 0x23442dc84d90cc6))) (q (q (w 0x1ebc3ea89131896 0x25ac83c83e50fa6 0x136659684271456 0x257c6258a2111a1) (w 0x1ebc3aa87d508ea 0x25a483c83e50fa6 0x24fa2f6c96b171e 0x13644ad47fb923a)) (q (w 0x19e44b584210bda 0xf7c4b28955146a 0x1f4c3d787550faa 0x198c51544d987ca) (w 0x10b433f84d709ba 0x1f4c3aa896b09b2 0x33b4699442d87ca 0x1f841e1896c89b3)))) (q (q (q (w 0x2dbc31a8cf48bdb 0x25943f8895f0bfa 0x7ac4ad8b1912c2 0x24ec1d988f303ca) (w 0x3e642368f730f42 0x244c5c7896920f2 0x145c2fe8ed0946b 0x171c05184a912be)) (q (w 0x23cc51a88d10b72 0x256c35e89130766 0x3dcc3d0893b03d6 0x1f844b6907908da) (w 0x28d65c789691f32 0x22cc53ac1df0785 0x12a44af85170a82 0x1af42dc85c70146))) (q (q (w 0x25b483c846d1ee6 0x2e3c4b48f990fc2 0x2afe39e87c88b8f 0x1da43bd8dbd0eee) (w 0x23440f983c29633 0xf0e3f0896d0b8e 0x2b82593c1f31649 0x2cf635b8ae1849e)) (q (w 0x2b843ba8abf0d69 0x17cc32d8b3d0ece 0x1e8435e83c3164e 0x171c4688a3508da) (w 0x3e643f0896d20f2 0xf0e5158b8f12d2 0xf0c2e3c7f312a5 0x22cc0fa85ec8787)))))) (q (q (q (q (q (w 0x1fcc4a985170a82 0x21822f6c7f112be 0x1fc44af8a358c72 0x1f844b687f312a6) (w 0x1c542f687530e4a 0x258a2f6c6bd0786 0x24fc7be86c70cea 0x7d41fc4ae18d7a)) (q (w 0x7d41e98f2283eb 0x2b8419588b31456 0x1fcc4a985ed0616 0x25a41e1878b0e2a) (w 0x211c5d341f5971e 0xfe21e1d079016a 0x257a2f6c7e11516 0x2dba545c7f103c2))) (q (q (w 0x13dc51a4ae18c72 0x34ec3338cad1cee 0x12044b28955055e 0x1f844b68c610bda) (w 0x256c3f8895f1516 0x1f844b686390786 0xf0e2e387f112be 0x35622e3c6391739)) (q (w 0x12f445b45ed8132 0x10b631c842c916f 0x2a2e2fd88231da1 0xf0c4b081f50859) (w 0x2d0c3e941f59456 0x7d60fa8f228787 0x8d4214802b0ad1 0x10b61578ec2846b)))) (q (q (q (w 0x1e0259ec42316c5 0xf5c41f47818da6 0x1f3c3f987b112a6 0x225424584fd0faa) (w 0x32bc38986350a32 0x7d44ac896512aa 0x19fc1698a8b07af 0x25643658c471afe)) (q (w 0x20fe5c7896903ea 0x196c44acebd0fa5 0x43c00384650916 0x20ec40d88631132) (w 0x122a003c83710da 0x14643e78a8b89fa 0x11942474b438c6a 0x1c43180010046))) (q (q (w 0x3c442fe8b4310da 0x1d6c3388b3d15e2 0x2cb4623883f0eaa 0x41e42c2896512aa) (w 0x7d44ac89610d96 0x317a000cb8f12d2 0x1a0c1698caf03aa 0x258c3388d09160a)) (q (w 0x1084225848909a2 0x3664641811914fe 0x16c45d3857d0af2 0x44ad8a890aa6) (w 0x7d44ac86cb12aa 0x25a40b0907912c2 0x1e7918a2b171e 0x124c027866102d9))))) (q (q (q (q (w 0x2d0c689806f091e 0x2be433f81030eaa 0x311c4b2895507ae 0x256446889610d96) (w 0x7d45968b8f12d2 0x196c3e7404f8bf6 0x2264037872d0926 0x1d545a1883b1a26)) (q (w 0x2be4826867f0206 0x1b2c623896512aa 0x2e3c4b4895912c2 0x12262fd81f5165a) (w 0x198a33fc1f307f5 0x1a1a396c6350a32 0x254c0f982cf1d6e 0xb7e16f80b0859f))) (q (q (w 0x3ff241fc4791b95 0x2342544c09108d6 0x7d44b54af98f7a 0x25aa5a3c959160b) (w 0x4a460442e985d2 0x2aa60948aa896c7 0x1ce40ea8b2512d9 0x25ac641861b11e6)) (q (w 0x1ce62f985b10aa6 0x25a25d3c451091d 0xcb406a4bbd971e 0x11043324c098402) (w 0x36644af85f303aa 0x320c3c68d5f11e6 0x24f42d8855312d6 0x684003896a8883)))) (q (q (q (w 0x154c22085b10f3e 0x17cc5ce40078cf2 0x3edc2bf857914fe 0x157c00389610f22) (w 0x2fe44af879f0342 0x16c452686510c4e 0x1fea003c4410aa6 0x3c02e89630dd6)) (q (w 0x154c39c8a210af2 0x1d543ea84410b62 0x25ac3c687d30f5e 0x28ac003896d07ca) (w 0x494555400f92d6 0x18e4515896a80bb 0x1e003896d001e 0x2ef2007c7a10b45))) (q (q (w 0x4bc7da4007800e 0xe4c06f841a825f 0x2be21c9c7c31bee 0x1ce64af8441800e) (w 0x2cd2174c55305d2 0x33241e14207840e 0x25844a9893107b2 0x81c45943c39126)) (q (w 0x24fc40683c300fa 0x19c040806f00ee 0x3a3431381d102de 0x13ac09a801501ae) (w 0x2554210803d09c2 0x134425e80ed1226 0x81e4688481034a 0x1c103847512d5))))))) (q (q (q (q (q (q (w 0xba45c7896903d6 0x154c25e8739189a 0x81e58289590982 0x303c1cc8d4d0769) (w 0x1fd44a983d903b2 0x23443c6847509d2 0x81c4798739000e 0x189c29b420792d6)) (q (w 0x22cc29c8af4876b 0x1640b481cf03ae 0x1c468812f00a6 0xf0e09d84c101da) (w 0x1c1e1904b12d5 0xf0e174820701be 0x257c0b480070ba1 0x2344103813b0786))) (q (q (w 0x81e17480ed000e 0x17c21e1c01515d1 0x2cc2203c579080e 0x2342274c6470c96) (w 0x14de0b48007028a 0x1c07688d103a2 0x73c29b453985d2 0x185400388d10cda)) (q (w 0x124c03e8f448a6f 0x15e421085370a2e 0x4bc5a38def0ec6 0x13a429c88f30c2a) (w 0x3b4103844112be 0x2e3c4b481eb05d2 0x1e00388d10aa6 0x1ce203ec2cb07f1)))) (q (q (q (w 0x342a003c0070b56 0xb2c022412f987e 0x7ae7dd8ed3008b 0x16bc6cd839310dd) (w 0xf4c4c642078aa6 0x34c0fb80b085d3 0x1b6477840b1819e 0x13ac22443938cea)) (q (w 0x1b9467344418072 0x23aa274c0a308da 0x201229bc94f06fa 0x13cc2c345398202) (w 0xe9418983f689e7 0x9454143f7885a 0x23fa216cb830202 0x272a2c3c8dd01fa))) (q (q (w 0x1ce64eb85d18fe2 0x19b43138b61135d 0xf644e285bd0a7a 0x18543f48a1f156e) (w 0x27d448688eb03f6 0x1ce628e8739156e 0x1fee09e81431ea9 0xfd41fd816d0622)) (q (w 0x157456b480583b2 0x24e410a8fae8abb 0x23463c98d6a9167 0x1a5a49ec0811b8d) (w 0x1a5e3c98243088a 0x1a3a510c1dd117d 0x14744ae4a2b9f6e 0x1e44515495d92b6))))) (q (q (q (q (w 0x275451489e49457 0x15e430683c294ff 0x10d2555c5550afe 0x19d47db8a2b0e42) (w 0x109c57d47218daa 0x2ba608f8f8095af 0x20be3c8843b105d 0x2bd620d84191cd5)) (q (w 0x3eba0f1c0fd03c5 0x2be638a8a6b1cba 0x2bee8108e871519 0x2d2a598c759159d) (w 0x36e44d986b304ca 0x1e4c11e82111d82 0x26ce36f83750cea 0x1c2e38a86e90e15))) (q (q (w 0x363210dc21b042a 0x58c1fa4b358f22 0x16c17f8afc968f 0x3f5a17fc6b50a2a) (w 0x1e6c24c4b838c26 0x2a463ca8a908933 0x2d72574c12b15d1 0x1e447f64b5d83ee)) (q (w 0x2ef60999060973b 0x301a52fc5bd14bd 0x15645504c078da6 0x1b9e3c286e69543) (w 0x12ca0e3c6dd038d 0x156c37c44b38b82 0x141e2d985068df3 0x1722bac7870ae9)))) (q (q (q (w 0x1e2c7ca405d8b7e 0x31363658d4e9843 0x406262ec4731945 0x1bfc42b4c6d8d92) (w 0x324e2678ca490af 0x18ba111c6c30445 0x1b24158445388a6 0x18be21386768563)) (q (w 0x419233bc7912035 0x6846a846c3855a 0xfa62dc83e88d93 0x2012361c6c31ced) (w 0x1afc83148058102 0x33417d80be993f 0x1b1450540bf81aa 0x1afc50042fb938a))) (q (q (w 0x4144b54ca39416 0x408c50f4ca591d6 0x33263f48a1e998f 0x8f45cd802909bd) (w 0x2ce2014c67511a2 0xbe457f4b9b8872 0x332266ec7530d66 0x1ff44be4a5194a2)) (q (w 0x342e2108f8e99eb 0x343650086cd129d 0x2412296c52d0a29 0x3cba68fc8fb0d8a) (w 0x19d43c98d29047a 0x2714368894e9a4f 0xd439f82a09a5f 0x8f469389b30d22)))))) (q (q (q (q (q (w 0xa433a87931a52 0x10e4649402986ea 0x1a6c283878115a2 0x1ce639c89848e7f) (w 0x5bc0b681491d61 0x30fc25d828f1367 0x147c2124c3f8c6a 0x30f46898dac884b)) (q (w 0x12ec4d9807700de 0x17ec2fa81f310da 0x203c7588c629a27 0x26ce4d9807700de) (w 0x23e213dcce504f5 0xda2631c15902b6 0x26e21c3c389070e 0x15d44ed89ed16f6))) (q (q (w 0x111c09988ef086a 0x11dc60343898486 0x1e6433a86e70032 0x1e7c3268dee8aeb) (w 0x23be08e8e208dcf 0x90c11e849519b9 0x35bc33a87a10d62 0x12563c986d314d6)) (q (w 0x38d20f4c1e91b41 0x40c0b54cdd86ee 0x564075410380ea 0x834237841b0332) (w 0x2160f980848333 0x1aa617682f50d51 0xc9e2488327091d 0x33964eb851d13cd)))) (q (q (q (w 0x3652693c5bf0b6a 0x2bb42494d298406 0x163e2c78a0a9a67 0x20626a4ce99091d) (w 0x51447548198132 0x2ec612b8bb09a9b 0x353e2aa86071b01 0x26141e881f303d5)) (q (w 0x7ae0a689ad1426 0x3cac3428d5519c9 0x354669380a302ea 0x8ec7728751052d) (w 0x35664c283d11a2e 0x253c18a82cd1991 0x80c463813b1ab2 0x7ec4868205130a))) (q (q (w 0x35666938127031e 0x287a66fc5b919bd 0x45c4514d5f8f82 0x291c4fa4d69824e) (w 0x10ca528c98514a2 0x1fac528443389a6 0x1fac6af4a519abe 0x35ae23d8ce89abf)) (q (w 0x2dae076812316d5 0x31c2426c0991099 0x288c4d78399065e 0xdd46bcca5113ae) (w 0x39c26c1c90d130a 0x360c1ba80611aa2 0x68a6c6ca5113ae 0x360c03081a39a4e))))) (q (q (q (q (w 0x29444eb83751b1a 0x349e3fc8a1a80c3 0x2d8e5b1877f17a5 0x29444eb8d7b1d75) (w 0x32445414bd3921a 0x2244514d7b95d6 0x3ecc50f4d838126 0x126c4f389f51346)) (q (w 0x47c7088e1b0b7a 0x1af404a88a3048a 0x10ec0e3882f0dae 0x1b1c5058d2f1a1a) (w 0x2c4c50f4095929e 0x178c19e8b350f3a 0x3dbc1a88acd1146 0x114421d86751272))) (q (q (w 0x79c7fc449b8aaa 0xec71d860d121a 0x155424d896b048a 0x16b423489e71942) (w 0x2542559037094a 0x10ec4178b9b038e 0x1af42af87910dae 0x282c36686d11a1a)) (q (w 0x253c69785410d8e 0x26141968ddc812b 0x36944868bb3146a 0x11b42a084a50842) (w 0x32e450f87811bc2 0x27d465b87250cea 0x22c67441c78e7e 0x279c23687a1038e)))) (q (q (q (w 0x23ac04a89d714a2 0x282c33a8d2f0d7a 0x256686894f0d8e 0x275a0e3c46d1dcd) (w 0x71c4f38a510992 0x343435e8541012a 0x253c3638a0b1a5e 0x155401d8dd4812b)) (q (w 0x14ac2388ca11146 0x123442684ab094e 0x2e6c21d86d70b86 0x1d2453544a58f22) (w 0x29444eb843b0f22 0x34bc4a786c71416 0x3f4446344c99a1a 0x275c25288eb012a))) (q (q (w 0x253c3638a0b14a2 0x25635e8d0d1a5e 0x353c2de8e2f1941 0x2e6c264809513ea) (w 0x29444eb87910876 0x282c6978d0d0d7a 0x31e204ac94f0d8e 0x178e65b84c98e4a)) (q (w 0x27d433a8cb9143e 0x343404a89e70e7e 0x34bc4a786c71416 0x1c9463c89f4812b) (w 0x268c50f8cb70e7e 0x93c3138abc959b 0x3da4295873305fe 0x353c7d989f485ff)))))))) (q (q (q (q (q (q (q (w 0x23ac0a682ff1942 0x275c3c884a51736 0x287c56689e714a2 0x183471d42ff9346) (w 0x91418e803b121a 0x15544fa849b12d6 0x23ac650814d1a9e 0x1b5c41784a51736)) (q (w 0x279c52889d70f22 0xbfc236846908e2 0x56c0ac88a28077 0xbfc6bc89e685ff) (w 0x3bc143835e863b 0x35402c88a31816 0x231c18585431bca 0x288c0f483f90732))) (q (q (w 0x5dc0bc8a4713ea 0x275c653894f063a 0xbfc4f38a5100c2 0xc760d283d103a6) (w 0x1a2c50f87370ea5 0xd7c34687c11942 0xcf4077873b0c0e 0x2246c18a5d1846)) (q (w 0x80c2a18187013e 0xfe41cc88c70616 0xf440e98a2303d2 0x329c4a789d71272) (w 0x7a61b8898514a2 0x126e2aa860714c5 0x279c252c7c11991 0x231a2a1c6111342)))) (q (q (q (w 0x2f4c4e2820320e2 0x8746a1894f012a 0x1ecc5ab8061130a 0x1e5449c86a31abe) (w 0x4ac2bd86431436 0x279c531877f0b7e 0xc740f440619342 0x26844f385bf0256)) (q (w 0x1841ba8371130a 0x1ce42c78a1e83d3 0x1fa428787511806 0x14bc05c866d1bca) (w 0x7ec35388c71b06 0x24e461181e9121a 0x166424d85431942 0x298c3bd87710b7e))) (q (q (w 0xdd44a789a113ce 0xdc44c2816107a2 0x332205cc9f500c2 0xd7c0e78399181e) (w 0x2aa45fd803f030e 0x1841b889850172 0x298c4d0857b0efe 0x27d42df87950256)) (q (w 0x2e625289f480c3 0x7a677784511651 0x282c3f48257143e 0x279c2a982d70c96) (w 0x253c04a83d10172 0x16fc1b88375130a 0x150c65086431436 0x261205cc9f50936))))) (q (q (q (q (w 0xbfc4f38d5f17a6 0x4ac0c4818f16c6 0x18430a85bf0f2a 0x231a18ec0b913ea) (w 0x81410189851b7e 0x253c6d18a1f063a 0x35440c7431d93ea 0x2e418e866b0312)) (q (w 0x4ac4fa85bf00c2 0x63c3428f2a80c3 0x2e609583751b6a 0x41a418ecd5f1309) (w 0x2d8c1cc82ff13ce 0x4ac0c4818f1d76 0xe1a24dc0610f2a 0x2a3452684a58276))) (q (q (w 0x147c313862d15ce 0x108433486651a42 0x26845f585530be6 0xfe44f38311061a) (w 0xf440f09069148e 0x253c04a89ad1426 0x1841b889850172 0x271424d83791436)) (q (w 0x263456288c68a5f 0x291c4f38cd705fe 0xdc44c2852f07a2 0x4ac05c894f0936) (w 0x8a440640b980c2 0x21dc440814f02a6 0x231c0fb890d06da 0x253c1e88257131a)))) (q (q (q (w 0x92c2108a011416 0x284c5f58e1b0ce6 0x73c030812b135a 0x373c2b0884c8937) (w 0x126a297c12b0316 0x18452389e7012a 0xde450d8371130a 0x126e05c852f06ea)) (q (w 0x19943138a4d15cd 0x279c4d085530be6 0x1841b88985148e 0x360a297c0b9039e) (w 0xfd446383991522 0x73c1e88061131a 0x14bc0c5894f0172 0x177c53045438256))) (q (q (w 0x154c01a81c3014e 0x357c4f389a117d6 0x19643ca820103f2 0x4ac0c580b900c2) (w 0xd42a18984806b 0x62a01ac49b0a5e 0x4ac1ba86851e56 0x36a201ac49b006a)) (q (w 0xfd45f5815b0732 0x1e540958a4713ce 0x73c4c283d100c2 0x2e605c803502ee) (w 0x279c5f58c4305fd 0xd601a80b91abe 0x16c44f38a4700c1 0x357c4f34061806a)))))) (q (q (q (q (q (w 0xd403089850b62 0x2b5c6d78668806b 0x282c3af8ef680c3 0x3314269800b0aca) (w 0x19a433286270c6e 0x26b450981e1188a 0x26344e28a5113ce 0x2ae4486400b929e)) (q (w 0x2c46385fd013e 0x16e44a783d10d4e 0x275c52889e7138a 0xbfc12540b9806a) (w 0x29444f3812306c2 0x28021b0c03513ae 0x208c37b88c7064a 0x19a431b86c30a42))) (q (q (w 0x24342fe839d1a8a 0x31141fc839906c2 0x284c0f083d120d2 0x28c01a89d7135a) (w 0x328a05cc0b9138a 0xa8411d823d09d2 0x7841e883f90616 0x2e435e80950146)) (q (w 0x29444f389c50b72 0xbea05cc03513ae 0x24e435e8c270052 0x21dc1304029806a) (w 0xe1c680821d02a6 0x48c1d583570556 0x393c4868833109e 0x2bb461a8d210bfa)))) (q (q (q (w 0xd044d68a131402 0xa4137803513ae 0x3a62130c3990902 0x3514020856d0c6e) (w 0x2434451854d0bfa 0x3b4091812716d6 0xe6413086b91b72 0x31141fc83f50596)) (q (w 0x275c50981e107a2 0x34841544261806a 0x2804576862f0d0e 0x282a154c481135a) (w 0xd9c4518257142a 0x90c1ad832f067a 0xd5c10e82a90f26 0x311483483f90732))) (q (q (w 0x2544a781e107a2 0xd44eb80b904c2 0x18dc43542a9930a 0x7844408d451d0e) (w 0x48c5b5890d0a96 0x2e4130894f0552 0xd44eb89ad1426 0x351463440b9930a)) (q (w 0xc441869069055e 0x284c1308acb129e 0x78401a89d70682 0x2e450f8639130a) (w 0x48c0fb81b684c3 0x199c48685f31cfa 0xd44eb8d450cca 0xaa61658c68836f))))) (q (q (q (q (w 0xfe469283f5070e 0x4152155c3d103c2 0x282c325846704d2 0x93c12b80bf150e) (w 0x231c1b6853f0156 0x2e840fd894f0d4e 0x284c0d282ab13ea 0x56c09d85b90682)) (q (w 0x279c1e882ff0132 0x2fe01a89d714a2 0xdb41b4833901b9 0x253c5118ff3073a) (w 0x74c1e889ad1426 0xd865738d44864b 0xdd46ac89f50172 0x26405f890d064a))) (q (q (w 0x279c09d82ff0042 0xfbc01a89d714a2 0xeae3a38dbc817f 0x1bdc70f8cfb0542) (w 0x126c2368e1e8937 0xbfc11d8be70dee 0x16e41ba824b02b6 0xd44eb8a5113ce)) (q (w 0x145c331424b8146 0x1bdc4fa84a90bfa 0x48c48680a31826 0x228c23785a10c4e) (w 0x49c17f85b9022e 0xd44eb8a5113ce 0x326064820a8937 0x982125c49b0495)))) (q (q (q (w 0x126e12589c506ea 0x59a274c7651911 0x27d4290c49b07de 0x1e7c3e587dd0c9a) (w 0xd44eb8a5113ce 0x27d404b8d588a5f 0xff452680b905fe 0x275c52889e70fb6)) (q (w 0xff62978375006a 0xc02297c7691c1d 0x27d424d8bc30802 0x228c0c5818f1ab2) (w 0xd5c27483fd1e56 0x67a180c3750a5e 0xe440d983fd8bd6 0x5644088d55149a))) (q (q (w 0x275c52889e70602 0xdd42978357006a 0x1d8c1fe85a28603 0x20441ae83910366) (w 0x279c0c58f2b067a 0xd5c01a89d714a2 0x33fa0d9c3750a5e 0x27d424d8ae716de)) (q (w 0x6cc17f81751ab2 0x275c52889e7039e 0x5d61ba8357006a 0x5d40c78d551e55) (w 0x275c52889e70602 0x34ca0bac375006a 0x2747958e7d0d72 0x92c4e2802900ce))))))) (q (q (q (q (q (q (w 0x33fa0d9c03513ae 0x1f2c573849b1e2e 0xc0601a89d70a42 0x27d21fec37506ae) (w 0xd5c0ba85b50602 0x275c1ba8a5113ce 0x3b2c4864175806a 0x73c10081f91cfa)) (q (w 0x92c4e2837504c2 0x612180c03513ae 0xbfc1ba83010366 0xd44eb8a5113ce) (w 0x21620d9c1750476 0x31041ce86870c02 0x2434511862f1596 0x231c50f81cf03f6))) (q (q (w 0x34a45fc8189130a 0x6cc4fa85b50346 0x228c5008aed0ab6 0x87411d823d05fe) (w 0xdd452889e702ea 0x275c12589c50052 0x7e44014175806a 0x8f4500849b0c5e)) (q (w 0x271401483fd043a 0x16d44fa81850496 0x5d40ad808d0316 0x275c52889e706ea) (w 0x1bd424c4029806a 0x279c0148a1b02eb 0xa601a89d714a2 0x275c528817513cd)))) (q (q (q (w 0x8041304175806a 0x27141ba86691cfa 0x92c0e781751436 0x243401a89d70bfa) (w 0x159a0bac0290246 0x29444f386e70a8e 0x49c08b88a301da 0xd44eb802902fe)) (q (w 0x10520d9c17513ea 0x108c2148a2d0c8a 0x287c1ec856d0ace 0x1040768a130366) (w 0xd44eb824b138a 0xa409381171146 0x5d44fa8205130a 0x1ca47d68a228367))) (q (q (w 0x20fc3228a0b10d6 0x1d5c2a38a2d0fa2 0x9861ec89ad1426 0x189c4cf86eb0539) (w 0x8f47068a0b07ee 0xf641308f111402 0x279c17f80ed135a 0x27140e78f2b14a2)) (q (w 0x49c08b88a30496 0x8144c2837502fe 0x5d44fa8203118e 0x24340d985f90c02) (w 0xd44eb80290246 0x5d60ba89f51992 0x27d40bfc7eb0171 0x6342dd8a1b0b6a))))) (q (q (q (q (w 0xdd409382ff02ea 0x279c01481171e56 0x6ce01a89d714a2 0xc062a5854d1d31) (w 0x287c5b5856d0e5a 0x16d44fa85fd0366 0x228c0208175031a 0x45c48682ff1e56)) (q (w 0xa40768123024e 0x284c1ba824b138a 0xd44eb8a5113ce 0x15b418085668053) (w 0x39f4573866282eb 0x5d407681851b06 0x5450f8a130e5a 0x29444f3815b0082))) (q (q (w 0x6ce01a89d7138a 0x146c3eb84fd0921 0x159c0ba83e50eae 0x360c0768627118e) (w 0x6340c4806714c2 0x27140d989f50b6a 0x287c01480951426 0x279c0ad8041002a)) (q (w 0x6ce01a89d714a2 0x92e0ad85b90971 0x16d448685fd13e9 0x279c0c2818d0246) (w 0xc0601a89d714a2 0xfde22a8bf11415 0x20b443185d708c9 0x10a41fb8e4f10da)))) (q (q (q (w 0x2fcc2488aed084e 0x284c2fa85fb1cfa 0x271452889e7135a 0x1a9c75f43f7918e) (w 0x231c1fb89f507ca 0x19c6c1805700aa 0xd0412581b30602 0x287c0148095129e)) (q (w 0x279c0ad8041002a 0x6ce01a89d714a2 0x3e12180ceef1415 0x20842b48881029e) (w 0x2434322826103a6 0x16d40c380ed0246 0x56c02089ad1426 0xf4c35388c71b06))) (q (q (w 0x29444f38029129e 0x12b400a803513ae 0x2fc45764261896a 0x13f4505848b08f2) (w 0x2d243ea824f04ae 0x9844fa86350a32 0xf4c4a78a5113ce 0x275c4e28029012a)) (q (w 0xc445724261806a 0x28b41288b3d151a 0x26b450982af1692 0x27d431c83d3155a) (w 0x275c014894f138a 0xdc44c28261006a 0x3f821fbca1f0366 0x243430085f903a6)))))) (q (q (q (q (q (w 0x61c076812302ea 0x360c13083f70b6a 0x284c4e286a7118e 0x10400a894f135a) (w 0xf4c52889e702b6 0x287c0148371130a 0x98601a89d70366 0x282c53887a11591)) (q (w 0x1f5412782570e4a 0x11bc2d086271692 0x26141e982610b72 0x279c0ad81b306e2) (w 0xd44eb894f14a2 0x2b220d9ca1f0052 0x282c53887a108da 0x1f5412782570e4a))) (q (q (w 0x11b418042619692 0x98431385a108a2 0x29444f385b9017e 0x275c014894f012a) (w 0x1a5a130c3d3006a 0x19c6268a010e2e 0x49c3bd8ca1030e 0x305423985a30186)) (q (w 0x11447778a0b0f42 0x29444f389390b42 0x275c0148095129e 0x1b4c5004301806a) (w 0x28021fbc067189a 0xfdc62686b30cea 0x29444f387a10e4a 0x1dec2d243f780ce)))) (q (q (q (w 0x61c1fb84510d76 0x95c3928a0b0f42 0x189c5a487d5049e 0x35a452889e70602) (w 0x275c014894f0366 0x9844e283d3006a 0x3fcc57d4301943e 0x35140f686351fbe)) (q (w 0x41a41548ae487fb 0xabc5a482510553 0x27d455683fd15ce 0x26b450983010b6a) (w 0x253c52889e70682 0xf4c01a89d70052 0x98650f8261138a 0x18fc1928a4b1eb5))) (q (q (w 0x2b9c3af833904aa 0xda41b6802109fe 0x4ec17f8e2b1042 0x26b450983d304c2) (w 0x29444f381610682 0x275c014894f143e 0x57c5004261806a 0x9545fa8e99101e)) (q (w 0xcbc3ae875f0672 0x191431f836906da 0x213401089c507ca 0x63c6aa813b05fe) (w 0x2b9c4fa85b50346 0x29444f389ad1426 0x287c04a81b31ad2 0xd44eb8029129e))))) (q (q (q (q (w 0x57e130898506e2 0x4ec180c3e51489 0xfdc27e8878864b 0x95c12a8b3d1416) (w 0x2ab45a48a2d049e 0x26b450983e518f2 0x27d42dc89c514a2 0xc940d18189030a)) (q (w 0x9844c2837102be 0xd44eb8a5113ce 0x253c0d98d69143e 0x5fe0bf815f8052) (w 0x24342a38b891a89 0x279c091818116d6 0x261401a89d714a2 0x37413e418186e2))) (q (q (w 0x8d407b8109090e 0x20a42a585d9188e 0x216441c886b15ae 0x22041ce8519061a) (w 0x19a421283f91fe6 0x35142fe81ed0106 0x3a5207bc9ad1426 0x31a41c38d01009a)) (q (w 0x159c18683110852 0x196c1fa83f90aca 0x1e424941a38cbe 0x54c4368e99163a) (w 0xaac3168637029e 0x5844d68a130346 0x5fc1b8898501ee 0x25459e8341129e)))) (q (q (q (w 0x68e01a89d70052 0x64428b8d470395 0xfe40db86670616 0x231c83481e10732) (w 0x6ce014894f131a 0x3a6403c8ba70b51 0x68c31b84150a8e 0x10940a781530c4e)) (q (w 0x7841558c450366 0x29444f3879f1426 0xdc44c280f70902 0x253c04a815f02fe) (w 0xd0401a89d70052 0x14640248e988347 0x124424781e1188a 0x29340c884510c4e))) (q (q (w 0x35c2ad88110df2 0x68c03381831b06 0x26144c688c70302 0x1e7c509817f06e2) (w 0x57c4a78a5113ce 0xd44eb8029012a 0x35e3f589848093 0x36ec46380930366)) (q (w 0x29444f382ff0902 0xd44eb815f0092 0x18b431b886c8127 0xce458e8b3d0126) (w 0xda401082550ebe 0x12409d82ff06da 0x29444f389ad1426 0xd44eb8029129e))))))))) (q (q (q (q (q (q (q (q (w 0x57c1e880d68093 0x228a024c9f50092 0xdc4747824b1aaa 0x275c52889e70b72) (w 0x30c45054093806a 0x19c42683151822 0x6045628187118e 0x24c4c280b9017e)) (q (w 0x27d402489c50b72 0x275c4a78a5113ce 0x1fa40af8029006a 0x189c331404982be) (w 0x24345308e7d0bfa 0x48c6b48089109a 0x190c4fa8189031a 0x286c2dd83791aaa))) (q (q (w 0x275c52889e70092 0x2d9450d4093806a 0x2f7c1cc8c770173 0x35a466a818f118e) (w 0x16ec049815b05fe 0x279c0248a1b06f2 0x253c01a89d714a2 0x385405c40498052)) (q (w 0x2b9c3324093918e 0x190c4fa87e70173 0x24c0fb890d0bfa 0x1240e78029129e) (w 0x275c50d864313ea 0xd844864093806a 0x231c10181f713ea 0x73c50f8acb062a)))) (q (q (q (w 0x17f407b800a817f 0x263446381f7121a 0x253c1a080bf07a2 0x25401a89d70092) (w 0x2e0498029130a 0x2fa06bc3d10d4d 0x261400589f50fd2 0x275c014894f0092)) (q (w 0x2e43f5800b806a 0x7e44fa890d0bfa 0x1240e7800b040a 0x3422005c03513ae) (w 0xf9461640298d7e 0x1263f58976806b 0x25da05cc7f113b5 0x1fc44f340bf8fea))) (q (q (w 0x57e36d8ce881ef 0x5060b4814102dd 0x12420bfc125031d 0x226c41d828f1f7a) (w 0x338a0c0c72f1132 0x110c2bd419188e2 0x8c40198ad48347 0xf4c04141b38ef6)) (q (w 0x80e4d984ba836f 0x44a11ac7911add 0x1a454641138da2 0x98661087c880d3) (w 0xaae1fe81ed18bd 0x34841638a6500d1 0x31447d784211a36 0x25947ef842518c2))))) (q (q (q (q (w 0x256c137869b12aa 0x1a633c81f512b2 0x31142128d2b0405 0xc960908f928407) (w 0x25aa1b0c76b0f91 0x17cc5d24371a0f2 0x154482d845c86f3 0x18cc0ed8a2f028e)) (q (w 0x80e0ed820287ef 0x2472153c423054d 0x147c15343fd8c72 0x10061e7880a854f) (w 0x258c3d086d31799 0x151412782570e4a 0x108e3af8757159e 0x43c12b8339159d))) (q (q (w 0x1084214881b18a2 0x2cf42b38565106e 0xaac00086790846 0x2ab44b2895512b6) (w 0x7d44ac872d07a6 0xa9c62d8c3e821f 0x25544b281f31f1a 0x25ac0fa89590da2)) (q (w 0x2e3c4b483d3155a 0x31a412b8d00854f 0xfd4034831112c6 0xaac1e98fdf07f2) (w 0x25ac0fa89590da2 0x25545c7896912b6 0x9844b1406992ca 0x197453d891d0f5a)))) (q (q (q (w 0x1e2c38a85f300d2 0xaac1538001021e 0x256c4aa896507a6 0x25ac0fa895912ba) (w 0x254c4b58f23127e 0x88a034c95f051a 0x43e68a8a6504ae 0x25ac83c80071e45)) (q (w 0x3154030406980d2 0x18bc57882d30ebe 0x25846128001168a 0x25645c7896912aa) (w 0x37344af406192d6 0x20dc446871083eb 0x18433c81f5167a 0x1cb44ad895512ca))) (q (q (w 0x1c5568b0512b2 0x33b474c406192be 0xce474c41f581b2 0x7d41b6836904be) (w 0x314434786c50cde 0x296421086eb0f16 0x2bc42b3856512c2 0x25a44ad806912ca)) (q (w 0x10520fac96b171e 0x122c247851f0046 0x1a845f8896284bf 0x2992130c24f08a2) (w 0x25941f686c509a2 0x25645c7896912aa 0x97c1308960851b 0x3a640ba828d15ae)))))) (q (q (q (q (q (w 0xda43e882f1009a 0x1d7c3ab854d06ce 0x1cb44ad896503ea 0x1c5568b0512b2) (w 0xf94030896b12be 0xe4c79a8f4a80c3 0x29643c587a10cea 0x1af43658c252022)) (q (w 0x25645c789691226 0xf7c15441f592d6 0x254c17189650c72 0x257c4b585fd0fe6) (w 0x97e030800712b6 0xecc64a8f4d0f91 0x1a4489878b04be 0x17f4479896b0be6))) (q (q (w 0x257c003895b00c2 0x7cc6908d1284bf 0x254c12f8001165a 0x25644aa89650fe6) (w 0x17f447981f512d6 0x2c1403085f312b6 0x97e003895f00d2 0x58424482a3009d)) (q (w 0x25ac38687150002 0x413416783d6809f 0x258c4b08001165a 0x1fcc12f86df0dd6) (w 0x17d42fd8959009e 0x17f447981f512d6 0x2c1403085f312b6 0xdc4003895f00d2)))) (q (q (q (w 0x25b43f0896a8003 0xb8427740018002 0x25ac3f88000800f 0x95c36381e88003) (w 0x10542b4404f87a6 0x1a6267820c80c3 0x1f3c1d384f71a29 0x152c2698a97145a)) (q (w 0x42c583856d0eae 0xe5a0f4c5fd0cc6 0xb2c76441f58f7e 0x2ab41ef8d3b0cce) (w 0xfe46078a35195a 0x9ea12fc3d903c2 0xf6c789426184a2 0xa361dc800084f7))) (q (q (w 0xf4c12b8b310fa1 0xaa608f8cda854f 0x62155c13f1a69 0x4ba167caa1152a) (w 0x2c6a6404b8096 0x7f465a88c6825f 0x4bc0b642e1839e 0x2c47581f100f6)) (q (w 0x10c203dc8c713ea 0x118c341885d095a 0x1634139875b101e 0x399c76a8589075a) (w 0x1d40368081029a 0x215c3878cc280db 0x399427e810f18d6 0xf7c12a82510a9e))))) (q (q (q (q (w 0x16241d6806d14e6 0x18c47338ed51b4e 0x2804001814d1626 0x23ac4d68a130682) (w 0x2e14505406d8016 0x114412782570e4a 0x5345898e6714e6 0x1543a180d2821f)) (q (w 0x2fc467486b100b6 0x4be36986750f42 0x1144247802d2059 0x253c03a8095025e) (w 0x3302139c00b11d6 0x30c41108371995a 0x1d41398a0b0562 0x279c1ef80c11426))) (q (q (w 0x2c4758167021e 0xb241b84075929e 0xf7c50982b11862 0x1ebc44a42218102) (w 0x147c28c8871106e 0x1144193811310a6 0x2041108a0b025e 0x279c70d89c500ea)) (q (w 0x26b4509855f021e 0x2540b380c10262 0x19e400588eb129e 0x1fac0b3806d15ce) (w 0xfbc2af807b065a 0x25448689f505c2 0x1b64a7800b11d6 0x1d633a86d311a1)))) (q (q (q (w 0x224403dc7c113cd 0x1b464e890d00da 0x161470d800280db 0x279c3e08166812b) (w 0x3b45bf89c5012a 0x23ac0e8814502d2 0x1ff44fa40958016 0x253c1f780950183)) (q (w 0x30f45bf406d80da 0x79c0258c8d01f6 0x1b4693404b8102 0x25676c8aea80db) (w 0x68a07dc3e11e85 0x56c41f410f8c22 0x68e19c8bca825f 0x2b0c2be85550359))) (q (q (w 0x35d2110c7950262 0x9ce2be857b0aaa 0x2722158c4211b85 0x1d9c62942e18f82) (w 0x2a0c0b2827c86e3 0xf7409f81490d32 0xe4e12b8af31cb2 0x1ca412e8e6105ed)) (q (w 0x30f21d9c3e305de 0x322c17b43b9885a 0xf8c177872904ba 0x194455a8a9285df) (w 0xbb47b042f78f76 0xf5e1b58369070e 0x117a1f6c7b51505 0xcc42c1836b05da))))))) (q (q (q (q (q (q (w 0xbce30882f2882b 0x28ea211c46b0941 0x152c01384d30292 0x5a4334816f0a9a) (w 0x3fc5b48da516de 0x2eb2013c1e70bfa 0x33ea221c7951b52 0x145222ec6dd08da)) (q (w 0x276222fc4670c96 0x2282231c9e90a3a 0xad4391446b8842 0xbce2de82f28913) (w 0x23aa248c7911039 0xc4262449b8016 0x13a669d8dd08973 0x276a277cab713bd))) (q (q (w 0x195c2d444f7956e 0x13fe55b89dc89fb 0x20fa26dc4db199d 0x28c228ac47900be) (w 0x157400e451b8736 0x14be2db8dd88a43 0x363a29fc4450025 0x2f3a2a1c7bf0bc2)) (q (w 0xc000437186e2 0x7360e689c48a97 0x4a2a8c77b14e1 0x1d4a2aec6170c12) (w 0xa261448afd0912 0x12264e28641136d 0x355a2b3c5951b31 0x12a22c4c7890f32)))) (q (q (q (w 0x2eec48f80550e86 0x994779458f8cea 0x17663c48cdc8baf 0xd7a2f0c92f053d) (w 0xdfa08fc33d023e 0xdfe74d857b0266 0x17e604081f31629 0x61c19280890839)) (q (w 0x18263148cbc864b 0x1e1c2a985af0af1 0x159e2b389cc8c2f 0x23da321c5050951) (w 0x195e33a8d77047a 0x1b8c3cc8b9f15b5 0x1fbc672465f95c6 0x197c342c55f0d07))) (q (q (w 0x1b8c24c8ada8cbf 0x189c3ea468b8cbe 0x1a5e1e9859f0d1b 0xd141a481531f35) (w 0x1ae619880051c66 0x2c0c09d824f191d 0x93c56746bb9c66 0x1d9c19887990d66)) (q (w 0x1b0e5a786e31566 0x106c0ac868d1829 0x1d1434b86af1d16 0x2d3c1e986c30e4a) (w 0x2acc3b387691d26 0x456d837d0b76 0x197c37187990d16 0x3ce41bec3ef0506))))) (q (q (q (q (w 0x2acc3c18b648d17 0xdf61be865f0d16 0x141b481a306d9 0x197e0a780dc8347) (w 0x2345c7ef071d 0x5e42d244438886 0x314c2368de70ef6 0x2d3a346c5bb0f32)) (q (w 0x3b8414446978f82 0x1ccc29584691ed2 0x1abe3fc8c588513 0x1062361c0131f0d) (w 0x145462e8fb701c6 0x154c30b886f1f4a 0xdf43cc87a51b82 0x38e36a86750f0a))) (q (q (w 0x2d3a2b8c5550ae1 0x345a373c6af07a6 0x1c362d286b50276 0x15462db855118a5) (w 0x1c3e3e587970fbd 0x1a2c3998d7718ad 0x1f1427689368e23 0x38c7db8a2b0aa6)) (q (w 0xfbc141868b0cb2 0x161436a86750d5e 0x315c3888adb15c6 0xb861708b4e81c7) (w 0xb842e28ba30e41 0x38c6b5800d0032 0x1c4456d837d0f32 0x38e62b86d50cea)))) (q (q (q (w 0x22dc60a42e18d0a 0x1fbc59c844505fe 0x1c3c1f782830cb2 0x16ec34587850d5e) (w 0x1b0c650444595b6 0x157c1708499088a 0x315c33a86d501c6 0x38e56d837d0e22)) (q (w 0x2e6c6508b1f0425 0x35dc637858f0a16 0x1a2c1be87850cea 0x17245d18c570dc2) (w 0x2b6c3cc80e30dc2 0x2d3c3f7807a81c7 0x70407384488427 0x1cf43488d71007e))) (q (q (w 0x16ec63785590a2a 0x19d436a8d770426 0x38c2608c570f0a 0x1a2c1be879915b6) (w 0x38e35783ef0506 0x39e34584c9169d 0x228c65081151331 0x84e17f883f0342)) (q (w 0x27143678d7f13ad 0x108458642e1844e 0x84c09082e1175a 0x1d9c3be877b0cde) (w 0x27143cc80e71ada 0x1abc813890d0db6 0x24c00082270662 0xdf44a780e30f4a)))))) (q (q (q (q (q (w 0x305c17040e78d16 0x19e43b3877b0cde 0xb843aa87d08427 0x1e1c2a9856685c3) (w 0x84c6b6872505c2 0x409c48686db0cf2 0xcc437386af169e 0xdf44a780e3044e)) (q (w 0x2f444eb42138d16 0xb864e280ed024a 0x39c25e84c10425 0xcc4813890d05c2) (w 0x1e940498001044e 0xdf435780e3129e 0x1ee3f78b4f00f6 0x1ec2dd85c50d05))) (q (q (w 0xa24650407b95b6 0x243409285711586 0x1e1c33c86af204e 0x1e643708b790b82) (w 0x4113833100f6 0x38c47587a50126 0x39e1be87ef129e 0x32841a285df1eb9)) (q (w 0x40d429785030072 0x5e4346859f19f6 0x1dec17f817702e6 0x15441b88331044e) (w 0x17240008c5308da 0x23ac4a7809319ca 0xdf435787990f4a 0x39c03d86e101c6)))) (q (q (q (w 0x3ecc5a7407b8fde 0x38e370807b0127 0x39e370858f1a81 0x5ce2ae8f3d0835) (w 0x1ec0bbc003129d 0x176463785850fde 0x43f78683071e 0x14a463e900c82f3)) (q (w 0xbf425342138a66 0x4c7ed428988e2 0x1ec5af817a85c3 0x1f9c170861d071e) (w 0xa2448f84690fde 0x15542a985570ade 0x1eac1b985d90ef6 0x17cc3cc87890dc2))) (q (q (w 0x229c5898bec82f7 0x3bc1a8828991f2 0x106a1a8c4510afe 0x2d3a144c4510512) (w 0x1764839813b0caa 0x17946c9838f00f6 0x10ec144801d0c16 0x11b42388351086e)) (q (w 0x1b8403d845108d2 0xd460bd8a550f12 0x1c1a1b8c60b071d 0x10dc1b8801d0fde) (w 0x187c1c7437d81de 0x143c386437d86fa 0x21fc2ef801d07a2 0x1ec0018941128e))))) (q (q (q (q (w 0x1b843d583730bb2 0x10ec21b87990f12 0x1ec1be809301de 0xdf61a8817b0dc2) (w 0x177c35a86430a5d 0x154443f8dfb00a6 0x39c00189471112 0x1e6452a85d900f6)) (q (w 0xd440bd80e30dc2 0x40bc87f706fa 0x39e295801881c7 0x3da400c444589c6) (w 0x12a421b805508d3 0xdc437084450942 0xd441be80e311f2 0x5e4000817b14aa))) (q (q (w 0xf4c72440e38fee 0x33ac03d88bf169e 0x106423889490dc2 0x16642aa884514aa) (w 0x1eac1b98979124e 0x17643cc87890dc2 0x246c21b846882f7 0x5ec3cc86b70ef6)) (q (w 0x2a6c07343518dc2 0x1b841a880550952 0x1dec52a40e782f6 0x1764073891f11f2) (w 0x10f41bf40e78b32 0x23e423880e682f7 0x1eac1b9817b0b32 0x17643cc87890dc2)))) (q (q (q (w 0x1b5c51e800281cf 0x9cc47a80ed06aa 0x1ec4a0852b0442 0x1b843d583730bb2) (w 0x36b2110c7990f12 0x9ce03d814d01da 0x1dec2aa85050d61 0xa1a8c57d0af6)) (q (w 0x1ea139c07b04e6 0x20845a74371947a 0x154443f813b0c4e 0x9cc4788371128e) (w 0x3b41aa81310dae 0x1eac2ec822106a2 0x88637087990f12 0x251c139cf01169d))) (q (q (w 0xd44139800286a3 0x9ce39285d900f6 0x250445a8fd112ed 0x1542a886b504e6) (w 0x12cc0c884a900a6 0xdcc2ec807b0442 0x1e643c486e10f56 0x107c48f40e781ce)) (q (w 0xdcc0bd859901ce 0x1e643c486e10f56 0x11c414440e78bb2 0x16640bd80e708da) (w 0xdcc0bc87f701c6 0x1ec3cc86e10f56 0x38e00085d90f12 0x161439e89210005)))))))) (q (q (q (q (q (w 0x1ab436d84fb0d66 0x23e4444841f0836 0x39e2ec807b0f32 0x25244dc8b2313d5) (w 0x111c2858ea102f3 0x154c2bd847b0842 0x39c64281330ef6 0x16642ec807b08a2)) (q (w 0x32143bd815e81cf 0x4ce07385d90f32 0x39c099841f02bd 0x39e2cc85d90f32) (w 0x4ce22587d9116d 0x41ca0afc69713b5 0x5ee03d85d90126 0x1ad20afc6db02be))) (q (q (w 0x1f0c6fd86170266 0x343cc815f0aa6 0x23da099c6db01ce 0x1e243d5857d06aa) (w 0x15d20afc6750f32 0x10d20c8c7331f6e 0x642110c57b06aa 0x4cc6a0815f0aaa)) (q (w 0x882099c0e70db6 0x41ca110cbdb1f6e 0x884210817916da 0x39c23c84770aaa) (w 0x17642a3813308a2 0x16044ed417980f6 0x1b6c0bd89491372 0x5e42bd80ed02f7)))) (q (q (q (w 0x176403d85550442 0x39c099847908ee 0x17640bd807a82f3 0x3b4073813308f2) (w 0x5ee3c481790afa 0x19d436a815f0d65 0x4cc031817902f6 0x1ad2073c79901ce)) (q (w 0x1fdc073413388f2 0x276a073c0e30002 0x1624000415fa0e6 0xb141a6854282f3) (w 0x1cf44908d6f1456 0x19d436d87890e6a 0x35dc1c7417b80ea 0x5da110c70702f6))) (q (q (w 0x2d3c110838f1f66 0x1fdc0bc86db0fde 0x42ec807b01ce 0x199431387c282f3) (w 0x57c0018cd108e6 0x57e03d81f31f66 0x57c4a087c10005 0x2d3c36d85d900f6)) (q (w 0x1fe43fb85f3071e 0x155c68c8d8e8007 0x2bfc47c82bd067a 0xe2474187330522) (w 0x1b6c03d87991292 0x1ccc0bd415f8cea 0x1eac001815f1aee 0x1e243cc86db0fce))))) (q (q (q (q (w 0x183430e87f70bb2 0x407381790c3e 0x90c29f84348007 0x16140bb838e81cf) (w 0x1ec3f7800319ca 0x2d3a001c0010bb2 0x5146f6415f8c72 0x26e44a489790102)) (q (w 0x1ec3fc87f702be 0x21844c2415f8bb2 0x57c3458d770e4a 0xc5a787f90fde) (w 0x25da001c00101c6 0x32aa071c9751452 0x1e9c049415f849e 0x5e6345800300f6))) (q (q (w 0x155419d839503e9 0x1cd40c88b4b058a 0x19d403a8d771c46 0x1e642d7892520e6) (w 0xc000878900f6 0x13f20bdc6db0d16 0xcec59587810f96 0x403a82c50f12)) (q (w 0x11e402f8d770e6a 0xc03d81610b9a 0x1e64240868b0cb2 0x2e0202fc6750db6) (w 0x6bc06688b1208a 0xd6a066c7f900f6 0x1ddc1cb80cd0f52 0x1104270805b00be)))) (q (w 0x15d417e80191776 0x2d2c3c086db08f2 0x17343c4833b1656 0x1ec0b0817902f6) (w 0xb1424086590006 0x35dc39a800100ea 0x17e3cc86750d16 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,136904701575220),(2,67),(3,130302598029444),(4,534855084371945943980223701127),(5,16912916633),(7,8523395679932775022742),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,3911146639523953483801),(20,544994935452770372),(26,8523235353),(27,139649050722388),(29,9298203975272126554280),(34,2150098845719594974884076846260246),(36,140202094542912),(37,2576128494387740951589297156497433),(39,549710667369640007405794762793),(46,8301994186211859808392),(47,338959623556775266287374054052963233112116),(48,262468980880201815603684622340),(52,8043748803320638677191),(54,1135024217039216808),(57,47833118089236),(58,127008962420909),(61,16711999512),(62,292768064733552672),(65,436884902144081949),(66,653661659850430338636724617220),(67,178283314408939000453610389508),(73,9187523510821009940505),(74,292768064666509353),(84,17114513494),(87,62871706577752443885592712),(88,4219246330294658315468693994274948),(90,1031445275377049801),(92,139102582997078),(94,122607224619151),(95,1139534415144861760),(96,16913014880),(97,9076798003793396162710),(98,68010268698602296885616785),(99,9335043411426850447508),(100,8265082702908995412124),(101,851233660249554973),(107,4362412049),(110,262463237744544753136515039236),(113,1139528367697559616),(115,75264155698216895199486085),(116,8560262141533687939208),(119,972894630655205523),(121,14942245541958624911366),(123,15101247574),(125,252559717614711136174987091972),(129,382828509992763397),(131,454892702778236933),(135,8302007727800557142149),(136,25388475337674377253666820),(137,4464472393944773500953),(143,9002970478057132163219),(151,8523368657784918974599),(153,8781695141207319298183),(160,123615875086324776118198292),(165,391835709717291015),(171,47832111587335),(175,1148545463832068135),(179,1032256),(185,68010231742054406217244806),(186,32039928803546089866297350),(187,76170739166263147603083289),(188,136904700518452),(189,5050891983990095229134655053283380),(191,65289853400915678606860424),(192,1405098050492722692196226897592938316041494546),(201,4501284810151336230941),(203,4362510361),(204,292677731925005703811526673069905338859652),(205,9335083944373252595860),(206,10940022939),(208,9076770979996205965462),(209,3910988990995329368068),(211,51130847731741),(212,69826371108911),(214,981897982156210240),(216,1139528917520589001),(217,4706086068968265568331064403099785),(218,62870636581021727692275848),(219,572010483352567837),(223,391851654716334102),(224,108312969494662),(225,5111771402567281864138860839272596),(226,574468863618817452035002777672),(227,70126220901798828529885329),(228,1144037465621504206),(230,9298059786404153729046),(241,238706724847099912),(244,314468810091798112895806906397),(245,1135012665723904025),(255,4058752127208035762239),(257,3911146639524423548953),(259,9187478468785342161058),(262,8043748802220925706402),(263,2150150837085292667578302660231172),(264,604184865318429938479321612437),(265,68010121084113462272213138),(268,1139500321626857493),(269,139103590490275),(273,463926289976598566),(280,70126147096801536703266948),(281,10773348923201055662084),(282,1062976521022120100),(290,810742502202318980),(291,101553347930352102320373776),(292,1026915284316102788),(293,7933005276386017091719),(294,1026919682631049348),(303,4685950429615350104129),(304,468401852191678500),(308,16040190086),(309,126455515512999),(310,126455716831366),(315,14362878038),(316,14905446628855839596585),(317,144296838723718669606406667453108018388996),(321,12886237208),(322,906210194384828244073138995238),(323,108312969576589),(325,7969822193993922060423),(326,139101174472756),(327,14647043593583743614985),(329,73751411787513494880026761),(330,85771571437601),(338,572024229395554336),(339,572017632728326185),(340,1135024216233648262),(341,17614360195764927892965315670062587908),(343,69825297129531),(344,887265758219247657),(345,32038895677780574146494492),(347,50583239294995),(349,441403896880578610),(351,262472305979671133941301526556),(352,50583239565331),(353,63475284052849770200481939),(354,102266259734690),(358,69823350833181),(359,74357239914028594649202823),(362,1144031961552789569),(363,8523409190731657134287),(365,17046683735),(367,918838238302544004),(368,8043730788922128744582),(372,572010483352412177),(375,69825900986415),(377,1013427027905683604),(379,5172559208745083154613084496306308),(381,1135033563357323369),(383,1135025313866244228),(384,8523595798),(385,9298059812246435643424),(386,954862087519248519),(387,9039863975001919627396),(388,17047404670),(396,17114628196),(398,16912146496),(401,13429698115552707969092),(402,35893435875760034625076810092987433105),(403,802216581217963555740656402436),(409,722987209224391705216009207848),(410,2150098844208105591415719610859524),(423,40134322102279),(427,846777897163456660),(432,9335178530961013309619),(433,571992890025566240),(434,1144000075715321916),(444,121504558489665),(451,4094124054),(454,56631627472937),(455,16913473632),(457,314468810350093051878153986073),(458,9076897086833086128283),(469,70126220951342273258922161),(470,6308945939),(473,572014334193319983),(474,8302025743848334164063),(476,14647012061239996260375),(477,1139514613868953628),(479,1139514621721690274),(481,810733705035423879),(482,125908377215139),(485,2150158270771006118245676999884844),(486,21103644591356310488466182758950354988),(491,32038895677776175495872534),(495,8523595835),(499,25388807397082652290990086),(500,5030569956678113774752449564950676),(501,17047224511),(502,14647097636781151256582),(507,32040334685965505014628377),(510,572013784034951209),(511,1567305453124837404),(512,14352044306644888666156),(513,7933059319581075726472),(515,2787925302296982284059550938786404027631575174),(517,10939588632),(518,9076811514592278274198),(519,80273342496835),(520,32040076413534073967386652),(521,53332488618063),(522,2150190453584585937943940529537028),(523,224307217989731),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(529,70125667467950870096281735),(530,436895898267099168),(533,1013431426018992285),(534,29139205824517),(536,11953868503918762827780),(537,262473514794769751731304177668),(538,1121523316177797284),(545,534855084593248318369779728436),(548,954875284611965060),(549,1026932878649892996),(550,1026937276696404100),(551,1026937276964839556),(553,436896997912944662),(556,17614177713508382658974751463701684228),(558,8523368657784785150085),(559,71939388270291888180371598),(560,12027664488512367419398),(561,139652339761278),(562,12027736550504854511622),(565,1062977070776754213),(570,1139534415213011140),(574,1099005867796832419),(575,1035945575865442438),(577,8523726907),(578,3579091728801565245449),(580,8523359642337313751112),(582,1031441426146336915),(584,8449599695888791928980),(586,71939794170730649237487797),(588,1121523864993964185),(589,16912916504),(590,1139527816062607517),(591,53332488618047),(594,10133938235),(599,8449599694788474871961),(604,7637681711578803675270),(605,15053020595190753755202),(607,923326993851793540),(609,31435797989182994966487072),(610,932334193106534532),(611,8523395679382884892825),(613,986377388634980484),(614,572010484829003801),(615,119860593524899),(618,468425493705203782),(620,468430992672440327),(621,32946327961800135946682374),(623,8560158544446459527332),(628,17614238570642527759756376763237924892),(631,139103657705574),(633,468430991934496847),(635,139103255052384),(636,9408947493957323702462),(639,139103523487844),(643,1040455223410761924),(649,8449626716386238996613),(653,382841706414252057),(654,712789),(656,609140252142259762632718696595),(658,73752444949314405024342149),(659,262472305868950137102397882384),(662,8781663611061588770958),(667,1135044007710490648),(668,14499438108649850052614),(674,69827176546369),(676,123707944058944),(677,8412152194057900466201),(688,65289853477490068022427795),(696,9002997515050206601364),(697,5152266893807543788071336395907125),(701,990910679573102740),(705,4161183766),(707,7895909108658213396501),(709,47833453633555),(713,1013427027301343385),(714,995412629462950021),(716,990910679572979859),(717,3726625148993387438105),(720,999917878962077846),(723,1013428127551529110),(739,69825498677277),(741,2550317075),(743,21103644601263457654040081686669410348),(744,139102448779348),(747,9076843046387410395305),(749,427877702889340951),(750,119687567288493310613225538),(752,574459795310133834039630700564),(753,8523427204579470598241),(755,628947897159993720095716720790),(756,9408879935014238273736),(758,7785431311701242953865),(759,786499),(764,3579060203603771072537),(769,722988418703555085364703068164),(772,53332421566486),(775,9335151509363181977757),(780,292766964148019217),(784,9335047910077265846336),(785,65289853441461269392728214),(791,3837377681477190885412),(797,572013783632502857),(798,6107619353),(800,1139537711398584407),(811,616567892599445576900804943969),(815,262463237744544753136515080196),(825,1040449725718405270),(827,4706086071084070274140598082797721),(829,3726688205987186515988),(830,53330676531260),(831,436884902009765913),(834,16711860309),(836,139104663568484),(837,2039904),(841,1062977070777794724),(844,2576128482901506729126833940480006),(849,4949465081598539405483612038176916),(851,35738288988177),(852,468430990793498671),(853,127007083225174),(855,2039872),(860,314468809648945633144055562258),(861,574474001885821943895133003829),(868,40878426359450087458611458900663386260),(875,1040457422299799716),(886,14462706748440755486726),(892,9076770979995400216723),(893,11073396756),(898,9683608100413065772274975696241335942510660435974),(899,1135030266232430748),(900,8523368653936024666308),(901,1139536614974365860),(905,200118431744044),(909,1139541011276013700),(910,1031448023216103557),(918,572010485164662857),(925,8449622214436684669076),(927,1040457423105220809),(960,127008962699471),(977,9372062948129248084000),(986,14647097636781151133702),(990,8523620377),(992,1040471),(998,4685941425714160517145),(1010,122406174444905658178387972),(1021,262463238002884740209696759812),(1024,1751936540138848260),(1025,1134992874514653269),(1026,262465353659971569954593120260),(1027,807170154911494033511581073480),(1028,626466878298031264889001279512),(1029,1751958533056086060),(1030,1823994134176776196),(1031,1842008532686258180),(1032,7748447747163028619411),(1033,2028404386586195586886435954900998),(1034,3350793),(1035,17114792056),(1036,65289410570969868984828037),(1039,4462664967283387205360403575185556),(1041,468429892288651341),(1042,3350811),(1044,3252517),(1046,3350821),(1048,252559716987521837668862312452),(1050,1769972931565568044),(1052,1783483730447679532),(1054,1819512527466643500),(1055,8523368657784918950023),(1056,1176501089039917271056484411686916),(1059,1031442526463713481),(1060,3355754521),(1063,3350845),(1064,70126220825214540153864254),(1066,7969880750134456926341),(1067,4095636594410358423596),(1069,3318085),(1071,2679109),(1073,3252551),(1074,3318087),(1076,468396903785209861),(1077,14942340130748496445506),(1078,14610298737421724516418),(1079,1121517267924459668),(1081,121504558489632),(1082,47830433603591),(1083,468430992873914404),(1085,3318097),(1086,9335151509363249086651),(1087,1040453574143418569),(1088,14905446628854698606621),(1089,3318109),(1091,80273342496875),(1093,1026900988382969956),(1095,900800198816596040),(1096,1013428127954018461),(1098,13503588686185123004494),(1099,954843394345042004),(1102,864771401797632064),(1105,138548264091780),(1106,1143994578694602878),(1107,963850593599782998),(1108,1035908187637710950),(1109,5756068777312087449624),(1111,8523259926),(1113,15504023715),(1115,139653010940109),(1116,69825498579009),(1117,13423353928),(1121,3763527633344072458260),(1126,10134478901),(1127,833265441161150488),(1130,69823350874141),(1131,684627416702812184),(1139,262474118076930293647676858374),(1143,9003002018649833971859),(1148,1008886589873487968),(1156,9408974495212176195686),(1162,9187523500931043066009),(1164,9335178535360133562461),(1165,8117540287063797563573),(1166,572013783833624617),(1169,70126220906306276918108296),(1172,8523368657784785150088),(1173,1026930677142986857),(1176,69823350833177),(1177,1117012568382709880),(1178,1335416),(1181,1108012515215138985),(1182,4464440867097980248089),(1186,4422080338314117699579800034803847),(1190,1139511872942481555),(1195,54429382639636),(1203,69825297096763),(1207,60480052568105),(1208,3984965149812410720297),(1216,3837197511650619736100),(1221,3837377668281373466665),(1223,1134992872366907445),(1225,1026930674324283433),(1227,8449581680390435315848),(1229,1031448024021803144),(1230,544994385696727110),(1232,990910129817165977),(1233,140203236565190),(1234,1117012568181407864),(1235,4161183769),(1237,1116972980930379896),(1239,5839003698),(1245,1035953272043544681),(1248,1139536613296603300),(1254,604183655912936430039030988932),(1257,1783483730917580844),(1265,46732801286149),(1272,436895897461628957),(1278,139103254085696),(1283,16979329088),(1288,1144053406526062688),(1292,16979574880),(1296,1008885487811174433),(1297,4362567709),(1298,463922444504809545),(1299,382835107532316694),(1300,16979255381),(1301,71335183677961896652873934),(1302,69825297276990),(1303,53332152991769),(1305,46733271146521),(1306,69826371133505),(1307,463922444504735766),(1308,56629009915929),(1311,8523538485),(1312,102265387180181),(1313,69826370846742),(1315,6510272577),(1316,5838979125),(1317,15717068780756244143063044),(1318,9408839395470833500310),(1319,712771),(1321,73752444949314405024301189),(1322,7969952822025367494789),(1323,35737684910105),(1325,130306355789908),(1326,8412688192242479177875),(1327,9003024534998502449353),(1328,999917878961578119),(1330,274854729019115366590001463342),(1331,977365238222078024),(1332,64987179143083960426365063),(1333,1099008066954502340),(1334,9335151505515361149124),(1335,73753182891143743537709225),(1336,8523368657784919367830),(1338,69825498578961),(1339,14905541226988472623148),(1340,8449622213886123122823),(1341,69827176415297),(1342,8486529217774857560160),(1343,1139547059529613432),(1344,1112492474403037332),(1345,3557064724),(1346,9335178535356911689821),(1348,69218862422775455957721223),(1349,4095645602710534299716),(1350,262470492037476332793191841836),(1351,9002857885867424587923),(1352,959370087072440467),(1353,7933005284632488460420),(1355,4026966036),(1356,1139529467276009619),(1357,8560262140434176327816),(1358,977365239832690760),(1359,7969952819276588228755),(1361,8117540287063193264261),(1362,725165861937872960),(1363,9335178536458236108963),(1364,8117540287059971874949),(1365,604180935829842289425464361095),(1366,69825498669118),(1367,46733808001044),(1368,1148556458812842023),(1371,2072663),(1373,7416460413525734768776),(1374,51682885287958),(1375,9335178535360335151292),(1376,4362485798),(1377,7969952819276588228756),(1378,64987179116064012466552977),(1379,8560262138234816569353),(1380,9076870067984168173734),(1381,69823350833184),(1383,69823350849574),(1384,1040455223679312073),(1385,65288783381671362859958405),(1386,8560320698775009566884),(1387,3984965149814021595209),(1388,8560262140434176311432),(1390,140204645818432),(1391,66498484090639526938181777),(1392,572010484694515741),(1393,16711843924),(1394,69825498456112),(1395,139654888955999),(1396,959366236432547864),(1397,4026966052),(1399,8560329651540653170750),(1400,454914145604223049),(1401,4161183782),(1402,571993587560425658023180025988),(1403,81919790981188),(1404,76473561142190688398115016),(1408,3837377660034230853670),(1409,69823350874150),(1412,8523235366),(1413,8523825246),(1415,8412616123095850721344),(1416,4706086069875033720009534223843460),(1419,53332152623112),(1420,626467786099326739774585774268),(1421,626467786025566774630070681732),(1422,1787965337157812228),(1424,414377898519330836),(1426,69825498677280),(1427,572010485164548121),(1428,8191327264457340993574),(1429,74357940935341591244529842),(1431,8449599696438547423365),(1433,46732801245209),(1435,436899746289295377),(1437,139654687866944),(1439,136902083592256),(1440,495453140528119846),(1441,38387896246746154290192452),(1442,454914145604149268),(1443,2398355985746165424149),(1444,69825297104934),(1446,17047691390),(1447,2039934),(1448,436895897662758932),(1449,1139538264443338916),(1450,382843355278901268),(1452,382835108740366361),(1453,53332018634777),(1454,8117414155484079988869),(1455,864776896871931929),(1456,69825297104947),(1459,8523137049),(1462,47834259308569),(1463,436900846605959197),(1464,122602056810528),(1465,901251784397691971129102073876),(1466,1002753497152480338513062150150),(1467,3557081110),(1469,463918595274252313),(1470,8560320698775009263749),(1471,328785314934104086),(1473,1139532216055480416),(1475,382841706011574301),(1477,69825901010985),(1478,3726571094801937383449),(1480,136901614051380),(1481,9187586561773334364313),(1482,4464566973385440542788),(1483,9335025395928627650713),(1484,4362510374),(1485,1099005318041018569),(1486,8449599694789079015577),(1490,69825498677313),(1492,14905446628855168466976),(1493,1946361864),(1494,9002984003701568995476),(1495,1121523864994226360),(1496,572013781887295513),(1498,1139535514053419196),(1499,4058752127208035762198),(1500,8302003217603390636168),(1502,8560320691626237665413),(1503,9076811514592278274246),(1504,3837377677628094578708),(1506,121502545199136),(1507,73752887558569537844977832),(1508,314470321470415540720478142508),(1512,3726625148993387438100),(1514,7969822190145161576581),(1515,972894627433259077),(1516,9187586560124268249257),(1518,9334881263145278742681),(1519,846777897163235461),(1520,1035937873579024425),(1521,7969952822025031950489),(1522,1022420481855627428),(1523,1022418282630906004),(1524,1148557007630540963),(1525,968391031027835033),(1527,8302021240249378193558),(1528,1040457422433992870),(1531,544996034964398118),(1534,15101067328),(1535,418870503634346005),(1536,9335151509363249086587),(1538,1139534415213011092),(1539,1108012517295775942),(1540,7674714813513627435144),(1542,1022438075987951764),(1543,69823350931488),(1544,1040449724912705683),(1545,8302007721203017785480),(1546,69823657410009289765077124),(1548,9371972920119111884869),(1549,47833118089224),(1550,9371972920119112179817),(1551,8412670170691841892436),(1555,1135032463845695593),(1556,5839003701),(1557,4362510365),(1558,4161159193),(1559,122408425186410819356295234),(1560,544992182982221832),(1561,436895895045480456),(1562,465521072037195040879723323460),(1563,3136216737647807332357),(1564,2150190453584585897409895756611588),(1565,35737282355232),(1566,1787965337627713540),(1570,53332421550112),(1571,53332421550148),(1572,17046528094),(1573,8523595801),(1574,4464566976134219612168),(1575,436900846203641888),(1581,4160954387),(1583,572010485097168925),(1584,572010485097603104),(1585,8265109703064537825376),(1586,47833453936665),(1587,2147688468),(1588,32038784983802034472189980),(1589,207993875794555023565875363844),(1590,3800421132488487018521),(1592,7859159753297432559769),(1593,136904231075936),(1594,468430992873930793),(1596,8523726945),(1597,1040432680737775752),(1599,9335025395928627847325),(1600,9408812373322977894601),(1601,1139528917520195737),(1603,14942159953224739758086),(1605,8523227183),(1606,328785314934104084),(1608,262463237855265752723526688774),(1609,68010121102126211715899494),(1610,626471413061253001856599474333),(1611,22542136057863),(1612,1819512527936544812),(1613,4624934147632914851794182187778205),(1615,36573806527539157284364295),(1616,138553096519884),(1617,1135033565236371561),(1618,1135006072345108501),(1620,69827176046639),(1622,69825296998447),(1623,4021795574921199894572),(1624,8523395679932775022793),(1625,4021795574921199894577),(1627,1071983720276877513),(1629,69825498456089),(1631,468430992873545735),(1632,32038895664264827462058000),(1635,76776087749504215189823513),(1637,1135012667737251865),(1638,136902083354649),(1641,4362469408),(1643,968391031363379333),(1644,40134926139417),(1647,8523395679382079217814),(1648,468430990793490473),(1650,16913187028),(1651,574473094970082794893887996036),(1652,74357498236005667501834374),(1653,8560262138234951311495),(1655,3837386693622905561120),(1656,382828510462550021),(1657,572013781887369257),(1658,126458937524288),(1659,3837386691975651647561),(1660,3837386691975785865248),(1661,8560262142083443769477),(1662,69825900912665),(1664,4094124070),(1665,14228660308),(1666,574473094970082798742581878982),(1667,12953288732),(1668,486445941273698372),(1669,8560226109437931724809),(1671,468430989316923428),(1672,65289669010057028514799751),(1674,314468809833471633322033012780),(1678,16711860310),(1679,8486403079601895841820),(1680,3837359659931050475552),(1681,999917878962077875),(1683,16913014904),(1685,53331616145440),(1686,1139548706783535252),(1688,56629211316271),(1691,604185167070210948325499510932),(1692,14905446628856040955950),(1693,53332622811168),(1694,1148538315999994054),(1695,73751264213558706180432020),(1698,436900846606229533),(1700,17614380537603814712755671170256273414),(1701,65289410679069454651039877),(1703,1031448024424554697),(1705,1067410293070250052),(1706,65289927187903518518485139),(1709,4990042280206309504225034221305990),(1710,139099495727144),(1712,7969822190145161560199),(1713,7121271967703197057160),(1714,574473094970082794893888102536),(1715,70125741290952663082532997),(1718,9187550532977523703905),(1719,1099008066954502308),(1721,9076770979996407218326),(1723,1121527164602982497),(1725,32038969428721474224758790),(1726,1121522215726686392),(1728,8449622216635707965641),(1730,8449437547608159789189),(1731,15089819494550180372486),(1732,74357719601440902301278233),(1733,9002984002601856114836),(1736,4362510358),(1739,74357129233564152390754357),(1740,9003002018649834406021),(1743,7969862718693315870856),(1744,292768063391268881),(1745,17114824800),(1746,436895897662758937),(1750,436884899660742676),(1752,29139004497942),(1753,1108012517094449353),(1755,53332622835729),(1757,53332622778385),(1759,69823350775825),(1761,463926291520200745),(1762,15944596504596),(1764,35738289086493),(1770,8449581680390569533588),(1771,70126220946839223790018693),(1773,9335178530960543547549),(1775,69823350931481),(1776,1040457422434017446),(1777,56629211340841),(1780,8523259929),(1785,9335151509363719110844),(1786,6510092336),(1788,17114595424),(1789,9076770979996205637767),(1790,17114038300),(1791,1148544913942175945),(1793,292763116192899092),(1795,9335065929424987136153),(1796,1130525566757953671),(1797,292768064666312729),(1800,8449581680389965119635),(1803,103908211408928),(1804,8449622216635707891860),(1805,1031442526463664276),(1806,968373436022988947),(1810,8191327264457945718919),(1811,14315123785353289572356),(1812,7969714099905612644361),(1813,69826370871318),(1814,69823350931504),(1817,69823350874134),(1819,544994935452770340),(1820,139653077254208),(1821,8449599694789079015572),(1822,1139532216055480348),(1823,114905475432480),(1824,617050326306177060),(1825,1076479072627450006),(1826,8523364151435908554902),(1827,4462664967283387205345010210996285),(1828,292768063391211537),(1830,55528894308372),(1831,123314344747336099095494722),(1832,554003234286264358),(1833,56631627259945),(1834,454892702778163205),(1836,56628405936150),(1837,1677885448),(1839,463918595274121235),(1840,57181517258799),(1843,51682885287961),(1844,139103656788064),(1846,9371914347487110922366),(1849,274853519207743932435632537604),(1850,139652338819167),(1852,69825498456124),(1855,2150158272886700134584118252052486),(1857,1008926177124515936),(1858,574473998380395573308752715798),(1859,436891499951816733),(1860,454892702778335252),(1864,454899300049502253),(1865,8560329705974398263431),(1866,15717068780757343856017412),(1867,1648378493358686257),(1869,990909029500002437),(1870,66498890031625530464845957),(1871,47832916992025),(1873,6678405983748827086872),(1874,1013398437112283152),(1875,9371648620262064889941),(1878,9076870068535266394151),(1879,55617081744409742328144007),(1881,9999654948),(1882,292763115857379348),(1887,1843264),(1888,611612505554079163135789801636),(1890,8560329651539981877273),(1891,56629010014249),(1894,22541666271249),(1895,382835107062530056),(1897,436884902143983641),(1899,15100870696),(1901,15089914069593136472110),(1902,954875284611965077),(1907,70125630574459423940616337),(1908,65289853400911829846261893),(1909,9187307307257403064453),(1913,9076843046387410395302),(1914,11879063617),(1916,122604069830694),(1917,3837251556495415607321),(1918,140204376522816),(1919,257511175171498902040569094152),(1921,238718270792957957),(1922,382843355748802585),(1925,16979525696),(1926,65288783381669163635449991),(1927,55529364168745),(1930,17614360195764928003663795611616092181),(1932,16643981376),(1933,4161232934),(1936,2150098845719447346883892655210500),(1938,10133946421),(1939,1139536614974103716),(1940,139104864944248),(1942,16913473662),(1944,55617266207344130883035289),(1947,69826370846771),(1949,702645111263600673),(1951,139104864895072),(1952,16644030584),(1953,252559716987521837668862337028),(1956,125907840344228),(1959,1112516666678870180),(1960,31435871780652443064893447),(1961,136354542321728),(1963,1044936280432255139),(1964,722987208486467894123423760388),(1965,2150173129678587115110931150110740),(1967,2213847997219260760069),(1968,32038895677780574146437148),(1969,32038895686789422668619804),(1970,68912756696696125531791401),(1974,9150287688079015387221),(1975,8560320698774204096645),(1980,572013781887393833),(1981,8264843959344669401113),(1983,2150098845719558045365482201071620),(1985,2150158270771006118239079124811820),(1988,46733606690845),(1989,55616380669045303128760456),(1995,9371981942711529709673),(1998,1035953269560516713),(1999,124809201172684),(2000,572010483352510493),(2002,70126147164368727669645445),(2003,122105418783588687511167017),(2004,121502545141785),(2006,14905446628856040898589),(2007,139103724937380),(2008,32989308690452),(2009,8560329651540653170713),(2011,1031444175731146949),(2012,7268485594932174037033),(2013,436884902144081945),(2015,69822545518633),(2016,17614238568165740544017971682778382365),(2017,1144053400016183349),(2019,144296839433669864773165352837227412168722),(2021,1139531116745236676),(2022,1139537160501665897),(2023,6308945990),(2025,454917443333464069),(2026,8560262141533687955592),(2028,6641530511650326749316),(2030,11953981098307493601284),(2031,571992889958408224),(2034,36574064813484140019458089),(2035,1144000075715584033),(2036,864776896872185889),(2039,8449568167941815607444),(2040,238713322386694149),(2041,292758717542432797),(2042,8117526769666905841817),(2045,15089733919008555704326),(2048,139098421985304),(2049,139101643276352),(2050,139103656788032),(2051,8412616123098266935360),(2052,8412417925680925843484),(2053,8486403099393105141824),(2055,9371981927318366920809),(2057,8486403077402872586264),(2058,119860794826885),(2062,8560262142083443753095),(2063,9371617095063800545304),(2068,139654620708951),(2071,544994385696464934),(2072,1103503968993730758),(2075,9297771557680960929864),(2077,103914654621847),(2079,139102583783488),(2080,184663529318678545),(2082,105562780213273),(2083,16980295843),(2084,9076811512392852299977),(2088,544759510679549847462586015892),(2092,534854177714488233604045406340),(2093,17593863946245),(2100,6510092348),(2101,12684369985),(2106,1044962120633180246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c20d83950585 0x39c02f8ce90b22 0x1e64162833b1656 0x1d433a86db0f12) (w 0x5ec2e687810002 0xc03d816102f2 0x35dc39a84810cb2 0x112421a405f8d16)) (q (w 0x17c008821508fa 0x5ec36d80010f12 0x40bb848102f2 0x1fbc0bc807b0d16) (w 0x385c547405f969e 0x31ec7758057083e 0x1e24132893b0bae 0x7cc00083770f32))) (q (q (w 0x2d3c35783d300f6 0x336345805f0dc6 0x35b420f82670265 0x99c2f040e78dc6) (w 0x173407387451146 0x3b4098812d0236 0x1e240b080cd1a7e 0x1fbc24086590006)) (q (w 0x1ec0f9800106ee 0x1a2c02f86e30d5e 0x1a2c3c4865680bf 0xb82066c6e30002) (w 0x1f9c1f540e78032 0x2dfa02fc7f900be 0x1a2c3fc805f16be 0x2d3a08dc07b029a)))) (q (q (q (w 0x250403d868b099a 0x17dc332412d8ff2 0x46c09641338c52 0x30cc4eb411b9a3a) (w 0x1ec02f8081121a 0xc2d787ef0d16 0x1fbc4a7411b8236 0x3fc486411b8236)) (q (w 0x4b65008803168a 0x2b8c2d78fb313cd 0x3343f78b4f025a 0x1a2c03d805f0006) (w 0x26da02fc11b0dc6 0x2b8c2e085af0126 0x17c36d807b0d16 0x16dc4e240938006))) (q (q (w 0x17c2af87ef19ca 0x239a001c0930006 0xe6c473405f85ca 0x33619f85208127) (w 0x106208dcde9169d 0x15e46cc85f101c2 0x5de3fc8972825b 0xe03d811b0005)) (q (w 0x203dc0f102d1 0x155c109411b86ee 0x10ec6a78d810956 0x5ee1e4840082f3) (w 0x182c3c684070af9 0xedc00041918f6e 0x1e6c2a9904883eb 0x8560928ac28427))))) (q (q (q (q (w 0x2be0fe832d015d 0x7f624f81bd0b05 0x8861f78d5d129d 0x22139c8cf0001) (w 0x19ec5ac400988ce 0xa26082875d0eb6 0x19da12fc63904bd 0x2148c5c30876)) (q (w 0x4c400042bd9122 0x1c547db8a6a8263 0x48c00042c38f22 0xb8619e80008247) (w 0xb9c75a8f83068d 0x284a17ec3f507f6 0x75447e432d956e 0x115c36287cc867b))) (q (q (w 0x79407e8eb4867f 0xd460ad8672869b 0xdc614d8355053d 0x21b9c3bd0001) (w 0xd640004237846e 0xd761ae800086b3 0x21adc35b0001 0xd7c000412b8256)) (q (w 0xd5e1ab800086bf 0x4da09ac3410269 0xd0409c41378682 0x45e08b80008273) (w 0x2093c1270001 0x1e3c000435586aa 0xdf63ca800086ef 0x21bfc7930001)))) (q (q (q (w 0xdd4000436f86de 0x8ee11d800086eb 0x2149c2930001 0xebc000433b8676) (w 0xe561d880008713 0x211ec23d0001 0x90c00042418482 0xe0e1a083828487)) (q (w 0x9121c0c3410701 0xd0412642458682 0xd4e1a98000849b 0x21cbc3c10001) (w 0x2f8c00043af97be 0xede5f580008763 0x21dec3bf0001 0x2f9c00043bf97ca))) (q (q (w 0xfae63f80008783 0x2200cbc70001 0x326c0004435986a 0x111652e80008883) (w 0x2234c5610001 0x352c000447194aa 0x11ee257800088ef 0x223ece1d0001)) (q (w 0x381c000449f9b0a 0x12ce4088000895f 0x2118c3410461 0x268400044c199ae) (w 0x138648a80008993 0xc12276cd550001 0x3a8c00043058682 0x13f6540800089f7)))))) (q (q (q (q (q (w 0x2282cf310001 0x2f74000450b9d82 0x148654780008a2b 0x224ec49d0001) (w 0xd0458d452f9012 0x150e4a680008a7f 0x22a8cf6f0001 0xd04320455d977a)) (q (w 0x159e1a08fd88ac3 0x21f4c34107d1 0x31c400044998932 0x15d62cc80008adf) (w 0x22bfc91b0001 0x137c00045819a5a 0x3be077800089bf 0x32922c4ca910001))) (q (q (w 0xd04555458f8682 0x165e57480008b23 0x21e1c3410785 0x2c0004495892a) (w 0x6ce1a081b28017 0x224dc49b0001 0xaa4000411f823e 0x16661a08b108553)) (q (w 0x2244c3410911 0x1d4000406d80da 0xa461a0829080eb 0x382a000c3710001) (w 0xf4c5658c8b1f5a 0x2abc72a434183ca 0xc4e74371885e 0xf8441e442f93aa)))) (q (q (q (w 0xd2a2dbc80d07b6 0x37121a5c10d186e 0xf7434c40ff81fe 0x16ee0808f0287bb) (w 0xd7a2e2c5b31245 0x67a1c4c33b0712 0x16fc351419f8bca 0x173664689c28b93)) (q (w 0x175e2a985ad1901 0xb3c5df81911415 0x191c49685530b66 0x4d4200419195a2) (w 0x6bc520903b070a 0x14f4609866d0ffa 0x298423785a102b6 0x15f42f8812d01c2))) (q (q (w 0x6443b1876d1b32 0x2b44323892d040e 0x38605a85530b66 0x117c3928e2b19e9) (w 0x15f406f88a900b2 0x283409d8e9d0ec6 0x14a416b904908ce 0x154c2d985d70b4e)) (q (w 0x6460d88a0a825b 0x38609680e11925 0x38421b85070322 0x4b66888d7281c3) (w 0x37a4475419188de 0x102c20d4207943e 0x10060b08e9b0232 0x3a6c08c840b097d))))) (q (q (q (q (w 0x6c4103445f82c2 0x64422f87e90afe 0x10dc2a98a5f0ec6 0x38417985b30a66) (w 0x6c203801c8323 0x159c09a85a70b42 0x16cc3b1876d1b32 0xd62203c1910aa6)) (q (w 0x1d4406782df050e 0x304c6758059070a 0x11bc53087730b42 0x1ff429e85b3059e) (w 0x103403485a4819f 0x16cc82482cf02ba 0x133c32385f080d3 0x57420c85a7033a))) (q (q (w 0x620cec0690eda 0x11bc2d985a717de 0x1ff40678208850f 0x36640c8853d0cda) (w 0x16742d985530af2 0x15e409a819d050e 0x1a43b1879b1b32 0x33e0c885530b66)) (q (w 0x7432384070185 0x542ba80df0b4e 0x5606781910b66 0x10646b981711771) (w 0x154c2d982cf0802 0x102c08c8e9b0322 0xa1a067c0e102c2 0x1d8c2bc841902b6)))) (q (q (q (w 0x3a6c08c840b019e 0x3842a985b302c2 0x14b400c40cf8322 0x12a40d787410be2) (w 0x14c02c853d0cda 0x16cc23782870b3a 0x33c00a81910aa6 0x1bdc7ab40e18eda)) (q (w 0x3a2449889110616 0x1ff41988383113a 0x235c4458419114a 0x1e6c3cf857901c2) (w 0x3b405a85530ec6 0x47415e85b31546 0x47403480cf002a 0x6442a980cf002a))) (q (q (w 0x10f406388a2802b 0x15f43b182cf0af6 0x16cc0c88553002a 0x30c07285f080d3) (w 0x4124034801d0c8e 0x542be87630eca 0x562a985b30322 0x126c8228c0f1d7d)) (q (w 0x243c511898680d3 0xa4c1cc87fd00d2 0x81c6918c130142 0x8342eb864b2062) (w 0x56406f85b30c2a 0x6c303801d0b4e 0x1a600a86130c22 0x1a423487fd0709))))))) (q (q (q (q (q (q (w 0x84c2eb8159040e 0x181c00e85a70b66 0x1a600a86130c22 0x15dc2518a610971) (w 0x543098a0a816b 0x30e2a985b305ae 0x304c500896f129d 0x54309815d00a6)) (q (w 0x119c2d3884700d2 0x1312029c0c30b66 0x40c42a980b514a6 0x1640ae40b588ce) (w 0x1a402987250a5a 0x14e233864b0b4e 0x584712840b0169 0x16cc32580c300a6))) (q (q (w 0x328429e8069002a 0x5430986070c22 0x2af4742858c802b 0x16639f897a80a7) (w 0x1a622886a11651 0x2d63b1877306b9 0x245c1068fd50359 0x33e367862e8187)) (q (w 0x37e12a815306d5 0x10e438b86e90d1d 0x16e40ad818681c3 0x45425f40e5811e) (w 0x1fac4f4415d8242 0x1bc411e869282e3 0x67613b89768323 0x199428f862d10d5)))) (q (q (q (w 0x1ba46b341ad8cd2 0x5ee0bd8e26835f 0x81e086867d15d6 0x8264f387ef13c9) (w 0x20c7ef8ff30799 0x48c1ad421383da 0xbd45794287872e 0x1f844f4429385e2)) (q (w 0xb5e12f89da859f 0x27843f087f113d2 0xd6a16fc9e71322 0xb7c0ce42f585c2) (w 0x2a605489e8833b 0x2a0c43b80f109b5 0x19c435f8b590d02 0x1b4402542df8662))) (q (q (w 0xf360928fee8097 0x10064c7861513e9 0xf142f685c3132d 0x138c3124407891a) (w 0xa46374829088bf 0x11a6271852b01cd 0x12e62468555080e 0xa42267c5f71f81)) (q (w 0x140407342918972 0x1bc453784a709ca 0x1dec2e1843b0f22 0x12341e285ed0aaa) (w 0x11ea148c291080e 0x1554203829108d2 0x23c20d4291891a 0x19a2203c4ab0942))))) (q (q (q (q (w 0x182c81b8469852a 0x120433c808f0032 0x145c2f983cd0abe 0x14ac2a08b9d09c6) (w 0x1e4429286e9080e 0x170c14883c5091a 0x28c29f447b8876 0x132c20f84a70c4a)) (q (w 0x138c29e847b0836 0x2e7429286e9080e 0x170c14883b1079a 0x10ec3c883c5091a) (w 0x3e7c38a8a2a8523 0x7c433443b18c4a 0x23aa0f8c8cb115a 0x237a1e6c8c703c6))) (q (q (w 0x78e48088bf03c6 0xf32203c8ab0cd1 0x78c0f880670522 0x150429583b10c16) (w 0x19c28b84e30a7a 0xa4421d84a70942 0x37520f1c5f30dd2 0x87431285551d66)) (q (w 0x1c1c23f86d71736 0x78c3c88585156e 0x2b1c0b741f18cb2 0x38f448643cd8cd2) (w 0x3f2c1d8447b908e 0x211c374843b0362 0x79e0f383cc891b 0x3b423d848d11d6)))) (q (q (q (w 0x1ba4148843b1c36 0x23721e6c6590be6 0xf342c388ff03ce 0x1ba4148843b03e2) (w 0x184c27b41e78be6 0xf360f389f503e3 0x1ff423dd04502dd 0xb7407682450142)) (q (w 0x3d3c3478dd50066 0x10ec3c8876f0ee2 0xb764cd80670dd2 0x36cc019801d0835) (w 0xce1e286750dae 0x28603380a108f5 0x2943a5866b01a1 0x1bec34980070142))) (q (q (w 0xf1420d8e1101da 0x10ec374853d0522 0xcc23f850d0ffa 0x266c6a7861105ba) (w 0x3752003c1e3079a 0x10ec04d80310366 0xc400388ea8063 0xa440f883cd1336)) (q (w 0x27d2003c1e70dd2 0x79c0038015091a 0x3844cd8624800f 0x66c2cc877b0122) (w 0x341e185911baa 0xa4421d8791000e 0x3e9409a40078dd2 0x15e42bd877b0aae)))))) (q (q (q (q (q (w 0xa4421d8791000e 0x3a400c40078dd2 0x8c420e80e10122 0x2cbc477877b0aaa) (w 0x10ec3c883c50af2 0x2a22019c0070dd2 0x39c118841d0a56 0x1ba421d83c50aae)) (q (w 0x6429584228143 0x12843a4868e814b 0x375408e841b083e 0x2943c883c50142) (w 0x1c019861d0c1a 0x6ba068c43b0dd2 0xcc30680d10062 0x1e374843b000e))) (q (q (w 0x39c05285510989 0x2b0c6ea85710ef6 0x1ba43c883c50262 0xc621d800701de) (w 0x12842bf853d0761 0x106c25f84c5083a 0x1c07786e9078a 0x4072019c0310876)) (q (w 0x11c2052c0a50a6a 0xca068c5510ef6 0x1c068843b014a 0x101c46f40338dd2) (w 0x22fc8208948814b 0x145c05284691202 0x3b46a780310522 0x40742a085f31baa)))) (q (q (q (w 0xf1437480d10996 0x10ec003857f01de 0x2073c0330aaa 0x18c07381910e9a) (w 0x344265901d00ae 0x15546ea80ef078a 0x10ec37480070066 0x75c14a88be8003)) (q (w 0x19c28b80a502de 0xc41488001094e 0x17cc6ea80ed1a9e 0x40742a085550afe) (w 0xf1406880330996 0x10ec374800701de 0x1e27b89f48003 0x1a018c7eb12f1))) (q (q (w 0xce00085bd0b5a 0xa44052c7bd11b9 0x1f0401980010b5a 0x282c72c806c81a3) (w 0x23ac0a6894f03d6 0xec55b80330522 0x13e201dcab70dd2 0xec054406d8ede)) (q (w 0xee06880010b5a 0x34400085ad0151 0x3b42f98c0c8003 0x2adc14888ea81cf) (w 0x39c0b440e98002 0x55407481db0cca 0xcc00086330876 0x2862aa80a081cf))))) (q (q (q (q (w 0x2a0c0768fa91c75 0x8f4050821d0066 0xec28986e915aa 0x43c880e701c2) (w 0xa440008ab711d6 0x27943f590288003 0x5040a58ffa8067 0x28631e83f68077)) (q (w 0x203a062c5bd0189 0x9041af40e7808e 0x47631c83de81d3 0x97a09ac7e1129d) (w 0x3b5c4a489431296 0x4d44a882211282 0x5061cd8fb0826b 0x6120aac2c915d5))) (q (q (w 0xd020c8c08902b6 0xfd20cdc1e516ea 0x191425d407d80fa 0xb9472841af8c7e) (w 0x96c57941b39952 0x1342c141d787c6 0x1ed40ba404d95e6 0x79e57b835e83c7)) (q (w 0xdc20f5c30f1da5 0x354c3e441f1821a 0x4d2110c7ad0eaa 0x37a44ec423186f6) (w 0xd3c62d819a84b7 0xb761ed8a488337 0x5f62cf817d0b51 0x1af43678e930269)))) (q (q (q (w 0xd060ed8c66861f 0x39a0d6cd2b0359 0x8e249848b0046 0x39e09f81491001) (w 0x10ba1b8c0031435 0xdee34d80031eda 0xec64ec8a2913d1 0x4d21e1c04913d1)) (q (w 0x2a1434342a18542 0xddc146835a879b 0xfde3f9800a87b7 0xd6a203c6c519c1) (w 0x4d220dc7670efa 0x8f409a43298652 0x264c5f88be0847b 0x1da43bf835a883b))) (q (q (w 0x102e205892c8847 0x45c217c2e106b9 0x11a63558af48877 0x171a23dc7eb138d) (w 0x402447d447f8bfa 0x26d42fe88fa8917 0x124e23f890a891b 0x26aa250c3ef1e15)) (q (w 0x92e2dc824b09da 0x26aa17ac11705e9 0x3c32255c15902b6 0x108c2d244b98402) (w 0x108e0ad818b00ae 0x225a18dc31b1d5d 0x1de41ad44bf8a3a 0x2f6409a435b8eca)))))))) (q (q (q (q (q (q (q (w 0x272c06889b88997 0x23409a40d193ee 0x136e37a8134811b 0xc6a271c1250b91) (w 0x9361fb82b5049a 0x8741138d630269 0x37ec1fb8a011506 0x3b43b1878d0f22)) (q (w 0x1f2218dc15b0316 0xa7409a4405880a 0x101638d8404853b 0x2b9a272c1cf0606) (w 0x27d2272c4e5080a 0x382410284e5080a 0x56c0c684b9149a 0xc0a18dc31b0af2))) (q (q (w 0x73c25c86270fe6 0x101618d815b031a 0x56c0c6820513e9 0x2f1420244e58fe6) (w 0x6340e7862709ca 0x2b9c181440582b6 0x186c30580188607 0x139418189f489cb)) (q (w 0x10145268e250636 0x63410281cf0972 0x93405e430382b6 0x93c34c8065026a) (w 0xf941808b49029e 0x189c02083f7000a 0x93c55d813480cb 0xf945a4891d017b)))) (q (q (q (w 0x2a0a126c90f120a 0xe7c5098a1f00ca 0x188c12687f3152e 0xfdc14880ed0972) (w 0x35cc3cf85a10c4e 0x62c00b84031526 0x196097830302b6 0x11a2126c74f0945)) (q (w 0xc0e2dc85851822 0xdb40afc45102bd 0x362403683c718ca 0x1b63ce8731029a) (w 0xc6e4f586cb1371 0xfd41a682e70669 0x5bc0b483fb0086 0x442173c0fd0746))) (q (q (w 0x76446f41118056 0x3dec46f434d83c2 0x78451043c79e76 0x2a344168332880b) (w 0xcce2fa85fb1c9e 0x23e2234c78b14d9 0x370c2a544b98fe2 0x10643f8893889cb)) (q (w 0x13e63f788a289db 0x7cc280ccf9195d 0x19c410b84df122e 0x140210bc13505a6) (w 0x4dc1cc81bb039e 0x4d437b82171e0a 0x342400f82d309ca 0x19c46d28c4710ee))))) (q (q (q (q (w 0x102c4548f9d02c2 0x704210840f0d56 0x1344445844d0832 0x26ac22784eb09ce) (w 0x225c27688f909f2 0xabc405401f897e 0x1c4c657888d0c56 0x135c26e8668826f)) (q (w 0x7cc6778cf9026e 0x103c44387f3122e 0xa443b82d30ce2 0x106449c84211152) (w 0x13b447c88a51116 0x24e4453801f17d2 0x32a453241378832 0xf6476987d1155a))) (q (q (w 0x2d0c26887f3122e 0x2a9c447844b0f5a 0x4dc34d87a10d56 0x2294210840f110e) (w 0x23e4453801f17d2 0x7e20c893909da 0x1af47e690751255 0x24d420c8939003e)) (q (w 0x1fcc451401f8832 0x7e20c801f0506 0x7e00f8ab71145 0x7cc09bc7f31139) (w 0x223c09a8219191a 0x22cc10d8f270816 0x23e40e0841f1272 0x225c20c801f09da)))) (q (q (q (w 0x1fcc12f8916803f 0x24e48238be9114a 0x106400f840f110e 0xd0200fc4ed11f2) (w 0x1bdc09a41c181da 0x221c12f8136842f 0x1f8445288a3081e 0xd0c2b441379146)) (q (w 0x3264343832307ea 0x34844358caf1126 0x3a442138c47084a 0x4dc25c42198662) (w 0xdf408f41379146 0x262dc8008823f 0x2ba0b9c42b02e5 0x185406240af8a76))) (q (q (w 0x86e1bb8286818b 0x2b5a141c78b15f1 0x1bfc53242878d96 0x5e61e28178855f) (w 0xc920d9c2eb0365 0x894107432383ee 0xc9600285b6841f 0x4d21e2c671193d)) (q (w 0x1bbc09a4237846e 0x103e37581348817 0x4d220cc6d90269 0x1b7c09a441f8de2) (w 0x112e37281348857 0x4d21b7c36f0269 0xc7c09a432b8656 0x27604e8134863f)))))) (q (q (q (q (q (w 0x4d2051c0a30269 0x24409a4097812e 0x8ee11d81348123 0x4d2131c2630269) (w 0x99c09a426584ca 0x8e611c813484cf 0x4d211fc23f0269 0xdd409a409b8136)) (q (w 0x46e08d813486eb 0x4d214cc2990269 0xa7c09a4297852e 0x4d614d8134853f) (w 0x922135c26f04d5 0x9bc122424984de 0xa6e1378384848b 0xe02053c26f014d))) (q (q (w 0x4fc03d426f84de 0x60637f818080f7 0x76449880451bbd 0xfd21c0c3d3028a) (w 0x3c82022c3f9008a 0xdb41b3814f066e 0x8f434a438587a2 0x28c253444d86fe)) (q (w 0xa444ba44b98b72 0x129a25fc97b12e6 0x1a9226bc0a3042e 0x113212ec29304ba) (w 0x941a4444d881e 0x171226ec10102d6 0xdf41af44df8a7a 0xe8c7af82e689cb)))) (q (q (q (w 0x284c173c1e501fa 0x125c2d144e7935a 0x18d472744978b52 0x2872275c6690cce) (w 0x32bc3f085191172 0x25c42fd83a11436 0x14067898b188e 0x1b3c113842713e6)) (q (w 0x61c13780a289db 0x85c25444f98312 0x1a7c5bb45018146 0x141e3ad814d16da) (w 0x192286cab711d5 0x23402e4065811a 0x1e942c1826f0276 0x144e086883080bb))) (q (q (w 0xbda292c5951545 0x175c2928d3d0c1a 0x14a604b8ee885ef 0x2df2296cd5b1ae5) (w 0x8fe20c8675047e 0x30b2299cd990acd 0xc1a29ac3e51e6e 0x7242be857b1552)) (q (w 0x8c40324307916e 0xa82032c00d0aa6 0x1ba456c453b8652 0x8347ea44398872) (w 0xeda29fc9271d06 0x53c7bf4447888e 0x13e77c804e8aab 0x155e093823b06ad))))) (q (q (q (q (w 0xd72296c5530a59 0xdd422282e1047a 0x9b414e42e186fa 0x1fbc4fa426d8542) (w 0x159e04e8184888b 0xb6017802d1505 0x3c6a017c40519a5 0x101618882791932)) (q (w 0x11a22b8c585000d 0x1ac66044698cea 0x3d406e8b0104fa 0x9841d3839f1af6) (w 0x41c78782271d12 0x17f4590406b8662 0x126a113c2270216 0x8dc15043a78a96))) (q (q (w 0x8de1318055058a 0x115c131c6331f9d 0x328c00082fa8aeb 0xa5e37d82968b0f) (w 0x99621582651de5 0x30c22c8c2571681 0x1fd44ba4595862a 0x338403485908b33)) (q (w 0x1c5424a406987ca 0x103c11e86928b23 0x1c7453c81368b3b 0x16ce5bd8a0a8b4f) (w 0x4c00e8019026d 0x6611b82988027 0x7650f8b8b1415 0x1d7c2a785bb08b1)))) (q (q (q (w 0x1c6411a4237944a 0x192400942358472 0x8e434844598c9e 0x4da11cc78b0e3e) (w 0x171604685b7812e 0x159a2e4c75d1eb1 0x158c011456781da 0x7f4334402381f2)) (q (w 0x17660a7881283fb 0x141e881450089 0xfec1648206808b 0x255a103caeb152e) (w 0x33e421485630466 0x20a40d683331a42 0xe841cd8d391072 0x282c10c8d31040e))) (q (q (w 0x141988a13138a 0x6b60f087e10016 0x6b60d687e105f5 0x2714002820311d5) (w 0x86675a82aa840f 0x146c513842d1a62 0x144758a0b0b1e 0x7cc47542338662)) (q (w 0x284c10342338466 0xaea0d6c7e1035a 0x16dc15042078baa 0x14141c4831f0032) (w 0xdfc21d840f0246 0x275a15dc23d06ea 0x6b60d683338fc2 0x198a1c4c5190825))))))) (q (q (q (q (q (q (w 0x1f844c241fd83fa 0x6b66fc81ad0827 0x139e47584e71219 0x6b2282c1d90089) (w 0x141424d41ad8fd2 0x2814282451b9426 0x6b63f581ac8b1f 0x13e22dbc1f915a5)) (q (w 0x4d409d821d1d66 0x2e641858583049e 0x28c3d28df507a2 0xfb441c44f98b72) (w 0x93c09a839b043a 0xc2c189804d07ea 0x231c6fa83d11732 0x34c427c81cf03ee))) (q (q (w 0xcc400280a31416 0x85c3f089851426 0x59c7c48dfc8627 0x37e40d687cb0626) (w 0x23943f082328627 0x1bfc4038a048467 0xa241fc8c99096e 0x20347ac830b10ce)) (q (w 0x4fc41382a1101e 0x39c10e80670086 0x2ccc0b781691d6a 0x8cc0f98105085a) (w 0xcc42c28481042e 0x8ce3d28383000a 0x3262144c7e111d5 0xc2c35f83f9140a)))) (q (q (q (w 0x209c40682a11eb2 0x8740a4813f00ce 0x289c75a816f01ce 0x7cc082842d1666) (w 0xcc411986bd0512 0x104c3d28383000a 0xee40b44149835a 0x5246fc41ad800a)) (q (w 0x52619987e90626 0x282a119c7e119c9 0x524119431389de 0x41c3f28c988293) (w 0x41e1d180831c06 0xee61fa861913a5 0x104c0a487e10a35 0x10843be81e68293))) (q (q (w 0x79e1bf86930d22 0x4da1f6c7e10935 0x4600d8011002e 0xa8200bc9ef0a09) (w 0x18c136401b863e 0x76c4754063853a 0x30b413d834089df 0x34ec050427b8662)) (q (w 0x5263f581488143 0xb94026807d0125 0x7841e88df520d2 0x10fc18140939732) (w 0x11b422580a30972 0x20e2133cde104ce 0x284c04941ad835a 0x52434d87e113ea))))) (q (q (q (q (w 0x146e3e5816689f3 0xea227cc7e909f2 0x1756425824f1a02 0x844162833b06b9) (w 0x1d411e837f04ca 0xd7621580110cea 0x26142efca130a09 0x13e43f085e18936)) (q (w 0x3c407d44f98fd6 0x514424905b02da 0xcc40ed8341134e 0xfe47d383f481f7) (w 0xd24235856c8683 0x17b628288ea88d7 0x7dc56f45f1930a 0x160c2aa80948c0f))) (q (q (w 0x37c5cc83d104a2 0x3a542e545558662 0xdcc07445cb9496 0xefc10840e986fe) (w 0xcee19d8b2a86e7 0x9d40a784651a91 0xcdc680838701be 0x10944368a8d10c6)) (q (w 0x41a4695830d0622 0x9d66fa81e1188a 0xe1e19c854d0ec1 0x98619882611af5) (w 0xc9411288691505 0x3b1c72c8257029e 0x180a192c33101be 0x21a40738165104e)))) (q (q (q (w 0x1094695886a81cf 0x1f844e24165988a 0x180e27c86d108cb 0xc6627c86cd0631) (w 0xe8c6fc81ed07f5 0xce406c836a8c1b 0xce66fa8df881b3 0x25f41fb814511c5)) (q (w 0xce619c851a86d7 0xce2309c7e1074d 0x37fc18c43398fd2 0x37fc23243198c06) (w 0x1b1c3f98a0a8c07 0x18666f184f88c2f 0x278c30c8a050aa9 0x36b230cc4f9000a))) (q (q (w 0x1440680f3027e 0x2ac4509840481e7 0x7cc64b8cf101e6 0xce430c87e10936) (w 0x142aa461989f2 0x189627c861d93c6 0x1bfc4fd8fe51409 0x13e419c86250dfa)) (q (w 0x147427c86190c26 0x9d219cc51b1bf2 0x13e430187e11426 0x1428e83390d36) (w 0x180e4f1855484eb 0x1f84509861d074d 0x8cc27c851d04ea 0x9d66fc87cb02ce)))))) (q (q (q (q (q (w 0x9d419c83190465 0x71e2a081c68467 0x8ce19987e90465 0x110a13ac4051751) (w 0x132409587c70846 0x8646d643198b62 0x8660f983311a62 0xcd219cce611f59)) (q (w 0x4f403b880d1a72 0x3ad40b4816f0286 0xcd630580128287 0x154c3cf85b11b2d) (w 0xfb43f088eb0466 0xe6c10c43a78826 0x8660f9842d152e 0x177a209c2c91931))) (q (q (w 0x1f844c283a70fc2 0x2a4c54f820c874f 0x175c2d6852505ee 0x263c51142f78022) (w 0xe9a211c985121a 0x3bfc64643a78fd6 0x32641a044438102 0x325c188813f101a)) (q (w 0x1b440f9844316fe 0xa221a0c3310b76 0x181a144c2330b62 0x17cc4758443824a) (w 0x19941cc898f118e 0xf440f083f51b76 0x8cc3f089f5130a 0x1944009864d0c4e)))) (q (q (q (w 0x4da27cc3a70ca6 0x100c0c781298252 0x231c04e8201031f 0x23ac03282311b76) (w 0xa2427c87e113ea 0xe9c32686270466 0x1f8450985f08403 0x2ba144c20102c2)) (q (w 0x36c40b6890d00ce 0x13bc6dd8145118e 0x58414487e113ea 0x4c32686270402) (w 0x2be1d386530ca2 0x1782100cfb70921 0x2be05787e10fd6 0x73c14a809d031d))) (q (q (w 0x4ac6c5418f8b62 0xa261be85530b62 0x15ec1cc8fb91401 0x4c09284430402) (w 0xc341e542018b62 0x17dc3068dc91fe6 0x34ac2f98201121a 0x231c28d81e10cca)) (q (w 0x189c4758a131b76 0x4c3f084d10c9a 0x8cc1d386530ca2 0x126c05786d1000a) (w 0x2bc66c82958fc2 0x2402057c29503b6 0xa561d189f51906 0xe9c32680af1bf1))))) (q (q (q (q (w 0x23ac0d888d8815f 0x320c10a89c48797 0x11940d88422842b 0x194c3288013042a) (w 0x8cc2d880af074e 0x100e2368708842b 0x194400980af0795 0x85411983a70ca6)) (q (w 0x7847f442158fd6 0x2a4c22f812c8797 0x3bc2bf81310b2e 0x13040d884371b16) (w 0xdf414488d90b5a 0x8cc2a9879f042a 0x194c32880130c9a 0x85600880af074e))) (q (q (w 0x2612221c0af08c9 0x4ec2d282f709ce 0x17cc2bd80ed02d2 0x189c2a9879f0cca) (w 0x6c42d6821502c2 0x19440098443086e 0x1fac11983a70ca6 0x2a4c096813685ef)) (q (w 0x15fc077813108be 0x13040d884371b16 0xbdc1be84430b5a 0x154c3cf821503b6) (w 0x1944009864d0466 0x3be00883a70ca6 0x2bc4dc81b113e9 0x194c32880130466)))) (q (q (q (w 0x2be1d3864d01de 0x36e0e580db0329 0x261c4ec89f1121d 0x4b675389d881df) (w 0x65608a81211149 0x199c28c848700c1 0xfe41728af280c3 0x21ac17e8d3907aa)) (q (w 0x59c0d8c0af142e 0x19a42fd8e4f0046 0x174c31b80af142e 0xf4402641cb8cd2) (w 0x6141188987042b 0x21b40f18041032a 0x2ac7368a170c5a 0x2740fb832b01aa))) (q (q (w 0x148c28c865b1192 0x109405781cb0a2e 0x6c410a8d8681ab 0x14642fa8e4f02ce) (w 0x109406a86670cca 0x2bc50b89d911da 0x1fcc4bf40d5800a 0x6c631c80d4832b)) (q (w 0x173c53b8cad07f1 0x116c7a841cb90d6 0xd143ac875d112a 0xfec6c385630592) (w 0x19940e583a11d6a 0x1464435889f0976 0x72e2128c610cce 0x78e5418f61152d))))))))) (q (q (q (q (q (q (q (q (w 0x2cc1f280db0601 0x2740fb832b01a6 0x2ce08e81a5116a 0x45409b805b052d) (w 0x2ac17f818501da 0x231c04e8c0901a6 0x8c419481f90fe6 0x199c28b8c610166)) (q (w 0x234c3f988ea80b7 0x20940e5805b013b 0x199c29185190976 0x318421281b11892) (w 0x16e06a8005015e 0x25d2055c9d104bd 0x35402d80ab1a06 0x285c101405b800a))) (q (q (w 0x182059c005015e 0x1bc05986391892 0x414212816f00ee 0x2bc02d825b015e) (w 0x1fcc12f897280b7 0x271c4df8989138a 0x3ba02dc05b015e 0x1860578a1f0fe6)) (q (w 0x23d2059c05b0c72 0x31245b781cb1a0e 0x2bc00280610166 0x3e8447e40b380b6) (w 0x25d206ac0af13b2 0x2cc4eb80d50fe6 0x2b8447d40b380b6 0x16c05989b5138e)))) (q (q (q (w 0x7840b3405b815e 0x1c0c37f85448167 0x36e0f0805a81ab 0x2a5c54182d10751) (w 0x1f52011c84f0046 0x78a077c3e30526 0x2d24026814f0a26 0xf9418082930e4e)) (q (w 0x8c72783df18f2 0x1974624802387be 0x140d280af0cc2 0x61606d805b0166) (w 0x78c556804d1cfd 0x72e28f81b187ca 0x18e433183df01de 0x2cc3968005034a))) (q (q (w 0x6560ca8a128167 0x36c02d81850166 0x78445d89728167 0x159a059c05b0166) (w 0xc040f188bd0276 0xf7c4e881cf03be 0x18e44ba823101de 0x69402d88db03c2)) (q (w 0x76c05780b313b2 0x2bc7f340b380b6 0x16c0598639030b 0x1974483802283bf) (w 0x1424681a70cc2 0x16c059818501b6 0x23ec28c81ca8047 0x7a41ef80ef0cc6))))) (q (q (q (q (w 0x1405781df1892 0x2cc06d81850046 0x16c059833d00b6 0x8e41328c948047) (w 0x16e141878b0e2a 0x1c54059c2391929 0x16c50f40db8f16 0x403c60e87a10cea)) (q (w 0x4401186bd015e 0x6166f98b5280b7 0x16c0d3c0d504bd 0x188406d405b800a) (w 0x9943c089850022 0x401c80586750f42 0x36e011805b0d7a 0xf943928ead1691))) (q (q (w 0xbea0efc63918f2 0x19d40ef42038fe6 0x1af43f98c2703bf 0x59c06d82030f42) (w 0x287a02dc05b0046 0x16c03040db8fe6 0x11ac38a82fa80c3 0x26ec68f85fd0216)) (q (w 0x11fc245410b8d7a 0xcc408586bd03be 0x16c08587a100c2 0x77a02dc0230662) (w 0x307c36289cf0f42 0x1af402d89d9136a 0x2a32011c0af0046 0x9f202dcbc90352)))) (q (q (q (w 0x97a030c07104b2 0x27c40b34071800a 0x285c2aa410b921e 0x140efc0af0353) (w 0x140d3802313c6 0x158c28c8a8a8407 0x31e408e81e30362 0x6540d8cfbf0bf6)) (q (w 0x8c002820302ce 0x278c0ef4203834a 0x7f20efc005034e 0x72e396811d0396) (w 0x7f60d281671f7e 0x59c0fe86ff18f1 0x8c002820303be 0x2714301900283bf))) (q (q (w 0x3dfa0fec9bf000a 0x3efc1e98095009a 0x8c0ef81fc8407 0x17f4483861c83bf) (w 0x4b42fe89070362 0x77c0118005015e 0x7f606a82028363 0x7f47df85c70395)) (q (w 0x7f40ca89e30582 0x2bc0d882c10216 0x77c01189e3000a 0x27147c490028217) (w 0x42e0ef810b11f6 0x6561a38f630691 0x6c61e986350fa9 0xf4c31a872b0fa9)))))) (q (q (q (q (q (w 0x2a3428c84ea8397 0x2a5c1d081411db6 0x8561988d3083bf 0x10ac38a86750165) (w 0x53c58e40b38022 0x39540eb89a904b3 0xf4c19883690662 0x27fc34480b284b7)) (q (w 0x21b410a8a0904b6 0x283c0ef82e30396 0x17d42fd87ef1352 0x75c6c341df8be6) (w 0xd0c35c81cb1c9e 0x283c0ef80f91cf2 0x6c207cc7ef1352 0x38fc49441b19792))) (q (q (w 0x2a3461781b11412 0x28c4d48a0f1a72 0x17ac2cf41b18742 0x24cc01c85590372) (w 0x24a426b8ce71aca 0x85c3d0846d04ce 0x85450440398146 0xe641cd80390362)) (q (w 0x3e454e89c31cf2 0x16145ad88e903c2 0x17d42fd87ef0abe 0xe63f78f290be6) (w 0x16e31c82a300b5 0x3e631a87270fa9 0x23a20d8c77906c1 0xe44ea8c83032e)))) (q (q (q (w 0x6e617588568073 0x287201cc7ef0071 0x72e48587e11f42 0x286c01cc7ef0072) (w 0x17cc0e0886e83af 0x3e402d8a8c8383 0x39e41ec83a10736 0x16e4eb85fb0bea)) (q (w 0x282c50989ad0382 0x16a0e0cb4f0006 0x2d3c0e08537175e 0x282c50989ad09b6) (w 0x2f2451a405b8006 0x70673c83a10736 0xe601c805b03ad 0x1814441827915c9))) (q (q (w 0x1f540dc8ae480b7 0x31e20ebc3d9095a 0x16c25a8ae50372 0x39e41d0839b03ae) (w 0x283c40b8a1d0c72 0x13a202dc0390abe 0x7cc1ec80f9155a 0x283c40b8a1d0c72)) (q (w 0x16e02d855f1352 0x3f407cc1f30b99 0x16b429986728373 0x154c0b081b9018e) (w 0x15e20dcc1a50f1a 0x42d689ff0562 0x3f40dc8a0901f2 0x17cc2a9878d00b6))))) (q (q (q (q (w 0x3e202dca1b0072 0x342c0b740f9820a 0x4140f98a2d0ad2 0x3924462854107b2) (w 0x287436e846d07b2 0x18e450480f90fc2 0x16c4ea87e1143a 0x287207cc0391436)) (q (w 0x286c4d487e10382 0x27540dcc5fb0bea 0x72a02dc0f900b6 0x23a44ea8a1b1906) (w 0x196427640f980b6 0xba446241c19386 0x11241cc86070397 0x29ac50e803f1cf2))) (q (q (w 0x1a247d787e10e2a 0x157c50d81c113fe 0x38fc67d41c181da 0x11b4608812f026e) (w 0x18e41cc8b190b72 0x287436e81e11cf2 0x17cc0e081d78fc2 0x16c4748a1b0072)) (q (w 0x70607c85fd1216 0x29ac10e842116a9 0x27fc3448faf0e2a 0x286c01c89c317a2) (w 0x17cc0eb81c101f2 0x282402d88e91436 0x7060fb8ac480b7 0x16e02d81b901f1)))) (q (q (q (w 0x16c00187ef1415 0x6e617c826a81f3 0x1fbc3f38f79143d 0xe601c805b01f2) (w 0x1fc450d405b8d16 0x16c01c89f301f3 0x168c2f589a48073 0xe478c405b8342)) (q (w 0xb1201cc0390d5e 0x441de41d78022 0x85600884c483bf 0x3052106c0110419) (w 0x4464a425b8022 0x66600881988527 0x57214bc0110645 0x44271415d8022))) (q (q (w 0xb160088a928583 0x6215dc0110575 0x17943e440118022 0x4542e240198f6e) (w 0xa5a171c18d0312 0x2e9214bc6c90ab6 0x205c78c8a1d0072 0x1c5430742f793e6)) (q (w 0x14ac233850085f3 0x54c12c42fb8b72 0x27fc34482f884b3 0x3e607c82f685f3) (w 0x341217bc1e10f45 0x1b7425e8c070a56 0x8540ad81a085fb 0xbfe5d28a1e842b))))))) (q (q (q (q (q (q (w 0x271c4ec859b1405 0x1abc3f782fe8647 0xe407c87e70d16 0x3e62e1817e8073) (w 0xce4c180390065 0x5441ef820f0689 0x147c68a41518662 0x46608c812882ff)) (q (w 0xcc01c8c2913c9 0xd1464883488067 0x23ac1488a008253 0x238c14889f885ff) (w 0x26c0488136867b 0x271c0008a028137 0xd1c1f38aea8693 0x28fc59d43618662))) (q (q (w 0x30a401980390412 0xcc3f380390412 0x236400088e08067 0x82602688e68073) (w 0x27621d3cb47068d 0x3b1a1d4c0330216 0x23fa0cac331032a 0x1bb21dec90d156e)) (q (w 0x230c0a6834f0a72 0x1fd44bf43d58662 0x1bfc50b8a130a8a 0x11446b943e38e06) (w 0x10840b5893d0276 0x16ac602847501da 0x80a1f3c7a10102 0x275a09fce33027e)))) (q (q (q (w 0x2fc4f342038b32 0x10de0d98142817f 0xcc4e580231391 0x2bc07d89f68887) (w 0x3ec4ed44498066 0x42c4f444498892 0xcc11989d913ee 0x1126002844888bf)) (q (w 0x287c3fa8505130d 0x119601980f7015e 0x277a224cde90892 0x285a233ca0d015e) (w 0x1bfc4f080af0a6a 0x279a224c0330892 0x1122235ca1f015e 0x7cc0b344758f82))) (q (q (w 0x287c6d18a4f07aa 0xf562248ab708ea 0x1126019810b139d 0x24f4127845117e1) (w 0x29ac10e842104fa 0x1b443c587151f5e 0x1c047b244758102 0xd040b3447f8dfa)) (q (w 0x27dc50b8033000a 0xcc1ea8de9015e 0x27a41a08048890f 0x1424384f713c2) (w 0xcc6f4846b07aa 0x11d41f383228683 0x3dc0198481015e 0x37a4233846b0682))))) (q (q (q (q (w 0x732191c3d50066 0xf5424081cd829a 0x287c6d18323156e 0xc8e1918ab71bd2) (w 0xd064c380af12ed 0xf564ed80af13ed 0x18cc0ed848502d9 0x59a1f3c147145e)) (q (w 0xcc478a44859bd2 0x122e00281a6890f 0x1b140ec84371261 0xc8c24280d50066) (w 0xf141934437800a 0x216c406828f08b6 0x116c193428f9072 0x20f2193c85b101a))) (q (q (w 0xd8a147c6c5051e 0xcc362828f0366 0x3540ec8ddf0736 0x6ce0788101020a) (w 0x10dc0d983a11bbd 0x122c2f78323090a 0x172435241b3890a 0x203417282eb1056)) (q (w 0xcc469882aa851f 0x33bc14783f88557 0x1dc0a187fb027a 0x1b140b4816f00de) (w 0x37e44fb406f8066 0x1be0ec806e80ef 0xc8c03781d91d69 0x2bc50b406f890a)))) (q (q (q (w 0x6cc037813d93c2 0x2bc4d8406f8066 0x104c7dd41439322 0x203469c8aeb0cfe) (w 0x34c403b81f3069e 0x50c09e833108ca 0x1bc07881010066 0xc8c24281b30286)) (q (w 0xcfc019406f8066 0x50e81f898480ef 0x1aa42a78cf70301 0x141c5b68a37176e) (w 0x115c362814d1d3e 0x1dc0d9c0331cbe 0x1be191806f149e 0xcc12b902f0725))) (q (q (w 0x1de01986c5000a 0xa3e03780811cb5 0x30e441e8b8d064d 0x20401980050d8a) (w 0xb960788101020a 0x9fa175c07702cd 0x1b141728c39061a 0x4040408033000a)) (q (w 0xe6c402427f81e2 0x40400282eb04fe 0x9fe0198077027a 0x87c77d831102cd) (w 0x1b14147807704fe 0x1de03780330646 0xec2b881ef1d7d 0x18ec31884bb0a4e)))))) (q (q (q (q (q (w 0x1463684d3046e 0x2674362811309e6 0x140d9803308ae 0xee191806f00ee) (w 0x317c6178c4f10d5 0xec04e406f9d0e 0x2a5c1688a8280ef 0x1be0f6806e813b)) (q (w 0x2bc47688e500e1 0x38cc2ed8a7a8227 0x55471641b387a6 0x1fc447541558742) (w 0xcc08988dc846f 0x1fc446f803b00ee 0x1fc446f40778076 0xec03b88ea84ff))) (q (q (w 0xb0a01dc03b0a1a 0x186c19a40778f02 0xb0e7348a0a851f 0x10e0b4804302dd) (w 0x272a05fc0bf13b5 0x187c06342038406 0x243c4e389d905a3 0x2bc50842e593d2)) (q (w 0x273a175c46b017e 0x26f418989f91c36 0xf4c1048b02861b 0x6b60a081ac8647) (w 0x6b41f8820915e5 0x27720a0c141152e 0xbaa0d6ca03015e 0xcc6f4834101f6)))) (q (q (q (w 0x3b42f980c681f7 0x189c063c1690cca 0x826339887f0276 0xcac46387f1117d) (w 0x58c541821d0532 0xc8c64583f903de 0xe0c1d3824f0736 0xcc41e98b031c66)) (q (w 0x10ac1f780330f4a 0x58e07d825f0586 0x1ec1e781eb010d 0x4140b781410086) (w 0x7cc216820913b2 0x119c01980af138e 0x11ac50c82cf0066 0xec01980fb02c6))) (q (q (w 0x3b3c26e8f428087 0x274409d838716ee 0x1f3c313887f0b52 0x11b43d087610a8e) (w 0x26fc4f0813d0662 0xab437f8701140a 0xcc01d80430e06 0x189c0ed80c68087)) (q (w 0x1ee339887f0276 0x1aec127862710a1 0x2762063c3d31606 0x1402140fb96b6) (w 0x1440df816c8087 0xbb4028c83110ea 0x3a7c08080f116ee 0x10c52788c3029a))))) (q (q (q (q (w 0x273c16889048087 0x506076810501fa 0x41407e8de905c9 0x161401d809d01da) (w 0x58e0218033015e 0xcc2c28de908d5 0x7120b1c16302db 0xe847488aeb043a)) (q (w 0x27246f489e90092 0x112c021809d020a 0xc4c2b0803b0912 0x2dda0b7c33102c6) (w 0x3a7c08080f100a2 0x26b415188c3029a 0x10c0b1816f13ce 0x89409f90048087))) (q (q (w 0x26f423381411506 0x140198585140a 0x1fd43de89b880a3 0xcc05789c712e6) (w 0x16ec09f41418076 0x271c0a080050662 0x10c01980af137e 0x17546f0413f8076)) (q (w 0x39341eb81ad187a 0x4145198b33004e 0x261c175807b13b2 0x2bc2dd813d000a) (w 0x141419880330b0a 0x14409f8de9027a 0xcc2c280430076 0x41407e82e4804f)))) (q (q (q (w 0x87c6f48a8301da 0x1614021803b004e 0x9e0b68033015e 0x2a0c4ee821d0dad) (w 0x278412f40519c9a 0x144080855480f7 0x12411989e11322 0x37a4019856113d2)) (q (w 0x9c18984890086 0x1b5c50040498076 0x1465758f0f043a 0xf2407883a101b9) (w 0x3a7c6d6805116ee 0x3fc450989ad029a 0xc4c244804303e6 0x1244f38ce50076))) (q (q (w 0x312028c485004e 0x3b446382f308b2 0x15c40a380731d9a 0x121417383bd00a2) (w 0x279c6728de9143e 0x122402489ad1426 0xec02180270626 0x2bc6f489c6804f)) (q (w 0x9ea021c033136e 0x19c416f822d04ba 0x76c1a4842d078a 0xcc34d8de91f2e) (w 0x217c4034049800a 0xa435f822f0862 0x1bfc38089fb1c6e 0x12437e84b70962)))))))) (q (q (q (q (q (q (q (w 0xcc05780430002 0x10e01d80270abe 0x3ea024c69d15e5 0xcc02180af1bd2) (w 0x10c3de83c28087 0xe6c1554043956e 0xf4c719815507ea 0xb92028c00501aa)) (q (w 0x4f410c80ed020a 0x295c216800500a2 0xcc057858503e6 0x14602180270076) (w 0x3164db851d1369 0x141d0839b090d 0x121a06ec3311a62 0xfd457582c90792))) (q (q (w 0x7cc10c80dd07f6 0x3761988d31000a 0x37407dc32d13c1 0x3f611983b081bb) (w 0x10c013805101b9 0x1461f189ee8087 0xd0206ecab7017d 0x16146f4810185d6)) (q (w 0x1a0206ec03301ba 0xd0c42d88771fba 0x372082c6711a72 0x5e2021c043032e) (w 0x26da06ec5bd083e 0x544ec413f956e 0x50605789c713ee 0x13dc55b87e313d1)))) (q (q (q (w 0x2820a0c0330282 0x1f3a050ca1309de 0x58e39482531ca2 0x37a423586330141) (w 0x28601980270086 0x21a0b6cadd13e9 0x33bc0828b1d0772 0x3c406e8a01078a)) (q (w 0x764039905b00ce 0x243430a81471836 0x2844fa816d05ce 0x284c4d6803b138a) (w 0x287c11985870a3a 0x10c6f4846b0d36 0x2802043c033004e 0x3b470c857b0562))) (q (q (w 0x16f4273861500e6 0x21c05089f502da 0x37a42358a1f0466 0xec0138043138a) (w 0x2bc4e340278066 0x2bc47f403b936e 0x8cc4ec4043921e 0x1b3402c897c80e7)) (q (w 0x9c11b40598d8e 0x237c0898032810f 0x23ac8008027010e 0x1432043c02711ba) (w 0x1a013c087004e 0x2334538408781ee 0x2a6c1ea853f0ab2 0x1af4043846d09be))))) (q (q (q (q (w 0x9c2408a670146 0x1fc461340a18066 0x28418d80330142 0x21a050c2c30066) (w 0x33206ec02704ce 0x4bc08c81370e76 0x8fc11a855303ae 0x9943c085b50f22)) (q (w 0x1f52066c7a10cea 0x5cc3928013076a 0x2434359840d03f6 0x38cc5c3824f0276) (w 0xcc406384791606 0x261423589d707a6 0x1e0406687fd0fe2 0x16d43d080330cea))) (q (q (w 0xa0c3e440cd804e 0x1ee45758399052a 0x3ebc0eb8979043a 0x1e2c38a87f30472) (w 0x1e8406689f504ca 0x9c33a80dd010e 0x28616180a10d7a 0x56c2e285b7026d)) (q (w 0x137a06ec2e302b2 0xd82078c42b0146 0x37240fd86151c8e 0x108c1e98153029e) (w 0x4bc08c8c051b22 0x16d40b0855f0aa6 0x38a2082c3ef004e 0x243462681fb02ba)))) (q (q (q (w 0x1fc44e28a0113ae 0x11e4206801311aa 0x31c09d845108e6 0x1e842da81051c66) (w 0xcc01380f10856 0x44e50c846a820b 0x21c75f8033020a 0x6bc07741058586)) (q (w 0x208c0a78831101e 0x110c2138b9503e2 0x11442368c831372 0x31c02689f51202) (w 0xf4c58188d51c66 0xf5421589ef000a 0xcc01389ed0142 0x3be50389f48143))) (q (q (w 0x21c08289eb0142 0x37611880dc8143 0x3dc16184190199 0x37401340cd8142) (w 0x3bcc14180b281bb 0x2404127878b1906 0x106446a8b0313ea 0x1e841ea82670cea)) (q (w 0x284013800713da 0x3340778033019a 0x2a5a059c7c10143 0x9c0768125131e) (w 0x3be3fe8548819b 0x2cc0778c290141 0xc0a059c0a10ae2 0x11b41a884b9087a)))))) (q (q (q (q (q (w 0x2ca077c44b0146 0x2ca07bc69b148e 0x3dc09e80938126 0xd1a07bc0330d36) (w 0x9c0b083450222 0x16c42a9800e820b 0x1f543138e75001f 0x4141cd832305e2)) (q (w 0x554567804d01aa 0x9c2c1813b1f42 0xcc42af869b0166 0x3de07b83d30f96) (w 0x59a06ec5b101b9 0x7e407c411181ee 0x51e3e0811081f3 0x4642be85f30b8d))) (q (q (w 0x16c42a988f5025e 0x26144bb878d1906 0x3dc34d80b3004e 0x279a07bc1470222) (w 0x9c3f981f901ba 0x37607b81471a0e 0x34ac0a9c2f1055d 0x7545798aad0bfe)) (q (w 0x26dc1f28c790b8e 0x3da0aec0b3000a 0x54c57941678fe6 0x34ac74383e518f2) (w 0x1462f8167138a 0x16c40598065031e 0x5740d280270462 0x4440a380f701ba)))) (q (q (q (w 0x3bc13b40dd8d36 0x51c01380f701ba 0x38c12f83b081bb 0x8cc0028ce501f6) (w 0xcc06e869b0166 0x285c049898681df 0xcc34d80dd0466 0x4ec31383008127)) (q (w 0x40542ac8a711962 0x28c6738a9b1a0a 0x9c23682670b72 0x37407780230896) (w 0x24c019869b0166 0x24c3f98ce48127 0xfc29d40ef81ba 0x112c23684b919ce))) (q (q (w 0x8c2dc82670146 0x9c049823101de 0xcc06e869b0166 0x2adc61489848127) (w 0x24c3f58a0c8167 0x376059847b0aea 0x374077c7fd000d 0x282a054c0a90166)) (q (w 0x2ca06ecab70126 0x34ec7e340ef81de 0x98c0ea83ad0266 0x3ec17f890d0c66) (w 0x8c407c80dd01de 0xcc40b08ab70166 0x2ce01380a90146 0xcc47488005020d))))) (q (q (q (q (w 0xfd41cc822081bb 0x10840f083d10ec2 0x187c5cb8ff50a8e 0x5043c680dd077a) (w 0x12042af897713ce 0x19c426c89e10b86 0x2a414881ad0d7e 0x2cc2338331004e)) (q (w 0x2cc0b880330126 0x1c2059c7c10153 0x17400f40dd93c2 0x16fc16085931532) (w 0x964010807113b6 0xef4082839b1072 0x23540aa8e33009a 0x9c002897707a6))) (q (q (w 0x279c3c689e10abe 0x277c054833105de 0x1fcc01980930166 0x118a00fc0b313ce) (w 0xcc049801f0292 0x3744f4405d8f82 0x24c00f814900ba 0x17602e80870066)) (q (w 0x3394054c7f301c5 0x203200fc01f00ba 0x20f420a817b197e 0x3d41fd83c90592) (w 0x320c02181ed0106 0x34c450b800508d6 0x2a5c0158a0d0662 0x16c41a0857315d6)))) (q (q (q (w 0x24c0578553004e 0xae019801f0b0a 0xac1ea8c0508d5 0xd042b98a9701da) (w 0x16142a980270b62 0xae019801f015e 0x35ec436822b1639 0x1343938bc9029e)) (q (w 0x4741808c5f1a76 0xf2c1f2863918f2 0xbbc4c28c8311ea 0x144be897f0662) (w 0xac049801f004e 0x1760158005034e 0x207a041cbfd12f1 0x334486840103f6))) (q (q (w 0xe6414a80150fe2 0x2354719804d020a 0x16c42af833107a6 0x20c00f8553004e) (w 0x2d52015c02b00ba 0x4d4016810d043a 0x53c69c8217101a 0x1341fa830b049e)) (q (w 0x37d40f08b9906d2 0x9c051800507a2 0x28341988d31142e 0xcc049801f015e) (w 0x8c057848b13b2 0x176019802b003e 0xfa425d81cf1a75 0x78c09d80ed1b0e))))))) (q (q (q (w 0x13455681e90e4e 0x18e463c811d06d2 0x9c00287a507ca 0xac4ba897f0046) (w 0x25f44c383310766 0x24c00f80af00ba 0x454162405d8066 0x14f41f488190a02)) (q (w 0x1e94013890d03f6 0x27d4059c01f0066 0x33600f80270b72 0x4d4185832b005d) (w 0x8743f8802f842e 0x28c06685d10d72 0x235406a802b004e 0x17405083310766))) (q (w 0x2c0c127813b0b0a 0x33600f8e33029e 0x123c3ab86a10a89 0x203401680250ad2) (w 0x3760028d390686 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15369674953),(1,2040039),(2,67),(3,15034138720),(4,7933032307332046069895),(5,16912687156),(7,8523395679382884524182),(8,574460400068223070638363279400),(9,14631420108),(10,123709488275657),(11,123151745294361),(12,9335151509363181977755),(13,8560118008750942519336),(14,1144052859252678697),(15,14361731112),(17,64987585124560023427915816),(19,1245237),(20,544994935452770372),(21,959372280725938216),(22,4630945797),(23,67707262237224572247613480),(24,140202765713472),(25,983093),(26,8523235353),(27,139649050722388),(28,959350290225102872),(29,900789202827526216),(33,702630819223224348),(34,58278478610457),(36,499957289911304245),(37,2576165633193382422804858717577241),(38,4161183751),(39,4381532826993512873827626817757222),(40,17046528096),(41,8560329651540451844118),(44,557138004857681285309941678121),(45,5030646713494869977243921566318712),(46,864748309569773608),(47,262474118076943804446558969862),(48,3837386678228132069383),(49,70126183936239890450153512),(50,65289927318514504312086568),(52,67103352950395507575676969),(53,262474724126350174289821769757),(54,9408884439713913167897),(55,1002769819127077420071471554589),(56,69826102698049),(57,116556689252436),(58,127008962355252),(59,9335092958719668576469),(61,7895778474032449994817),(62,35738289020960),(65,12885688384),(66,653661659850430338636724617220),(67,14362083414),(70,84121834545192),(72,110510113611816),(73,15502581800),(74,292768064666509353),(75,84121834528808),(77,110510717607976),(78,3557138452),(80,459419944321720360),(81,110511187370024),(82,963853891664617558),(83,7379346223155702169641),(84,139102583947328),(85,7821991497737477570625),(87,17114521721),(88,4219246330294658315468693994274948),(89,5111724358427310083039613988175900),(90,1112490274037334068),(92,139102582997078),(94,7416460413523519143975),(95,117654187327552),(96,16913014880),(97,4706058835194243242142126646034496),(98,117661972889672),(99,70126220901793326004969525),(100,8265082702908995412124),(101,851233660249554973),(102,60755606557373752140013608),(103,3726656680789190975524),(104,9371977436910865514568),(106,8523702337),(107,4362412049),(108,2550308883),(109,17047232638),(110,95042366073930909368401564047805495915605100696059910),(111,3355779079),(112,1099004218328064201),(114,7933005263191407755399),(115,2109618206736825469839018255638549),(116,8449410521610939695156),(120,8523409190180961329192),(121,122407318287173207724179460),(125,1753195),(126,1139528367697019001),(127,46731190542358),(128,567520079945318464),(129,382828509992763397),(130,25389656059914327735590918),(133,532378297340395715772730220597),(135,8302007727800557142149),(137,69277353508950),(139,84122639949876),(140,117108257235078),(141,136901613223976),(142,8523620411),(143,959370085729984564),(145,86321931657268),(147,84122639835188),(148,262463237560104336745761579014),(149,117108257234996),(150,9371900838335818244189),(151,8523368657784918974599),(152,117108525670452),(155,9798992004),(156,7822122130718134927413),(158,69277353599062),(159,139102583849032),(161,14362869824),(165,391835709717291015),(168,2576128491365057409117308382945303),(170,69823350874157),(171,47832111587335),(175,1148545463831027751),(177,4685941425714630090793),(178,122407650382620728362549280),(186,32039928803546089866297350),(187,136902620020800),(190,74357129229057803179991193),(191,21103644608691098000441838825934151724),(192,171520758076187952856869457416859932631058),(194,626471413061307075291919122596),(200,64986551926765506207555719),(201,4501284810151336230941),(202,262474420529777652486455394324),(204,35727262197876672828555499334681133188),(205,2576128485017422115412354414125081),(206,1753174),(207,121508518396059),(208,9076770979996205965462),(209,3910988990995329368068),(211,69825498464321),(212,76771438422308840492310532),(214,1026889992394014806),(216,1139540462862303411),(217,572024227247915061),(218,62870636581021727692275848),(219,572010483352567837),(220,126455716831273),(224,64987179102553213584441489),(225,5111771402567281864138860839272596),(227,8560329699926144655505),(228,1144037465621504206),(229,74958714050423367066460201),(230,9298059786407240867865),(235,12483674284),(239,139100905914420),(241,32038895664267026485182484),(243,584377824689692690899568074804),(250,106115556941876),(254,38385830035745321546563588),(255,4058752127208035762239),(256,2810193379723573072309813126027044676329447465),(257,116554675683392),(259,53882311630898),(262,981902929958609095),(263,262469584605138265085242023954),(264,604184865318429938479321612437),(265,172881056634397473912851360449038502928413),(266,609131789255712106652380577924),(267,15638011944),(269,9334881261495541506100),(272,626471412470813048267707555908),(273,463926289976598566),(275,3726679198785985650717),(280,106115288473640),(281,17114497145),(285,90718635196456),(286,125905154768936),(288,125905692565556),(289,125905155432500),(290,774709854475821097),(291,101553347930352102320373776),(292,1026915284114505769),(293,5030569956677818536771427964485684),(294,8597155626382370832520),(300,218257487486980),(301,8523395679932774531204),(303,572015433302425665),(304,262474722835019529689472671750),(306,1108012517094187048),(307,8523427204579470811176),(308,16040190086),(309,126455515504681),(310,70126183868674899044253736),(311,1116998273119723561),(313,833201118925619224),(314,122105418783579340856934432),(316,14905446628855839596585),(319,139098422247448),(321,9335092958719869878472),(322,906210194384828244073138995238),(323,4464598510128979419209),(324,968391031631585332),(325,7969822193993922060423),(326,139101174472756),(327,139103053717710),(328,125908377215129),(329,76473561164703735578198173),(330,554662125221656728397125492789),(331,334876068736615113437154769240965877235857),(332,8560118009300832780328),(333,1116998273120534569),(334,8560118003803140194344),(335,8560118009300832550952),(336,8560118009300698333224),(338,572024229395554336),(339,572017632728326185),(340,1135024214086041652),(343,33551455035463848864268334),(345,32038895677780574146494492),(347,50583239294995),(349,1031410636598706216),(350,1013428127953821748),(351,262472305979671133941301526556),(352,9003024534996757225625),(354,968384434159108228),(358,69823350833181),(359,139102583242838),(362,1144031961552789569),(363,67707741676898214035865665),(365,17046683735),(366,5838954549),(368,534854479650565519360508985384),(372,572010483352412177),(378,9002857885865545457716),(379,9372062948129248084033),(380,76473708662077538261991524),(381,968387732828266536),(382,74357461274955829695029446),(384,8523595798),(385,69823399088004176815374468),(386,954848892909838389),(387,345764107699067652617572151408804045684873),(388,17047404670),(390,8486168862733049167944),(391,69823804979414295523401801),(393,15436791910),(396,76473634857100590621859892),(398,16912146496),(399,11879702568),(402,3911178174616077434921),(404,12953460776),(406,876631),(409,17114497108),(412,1000287592114193723623049928733),(413,74357940935341591244529716),(414,8486461651134788173848),(415,4686017986907825840153),(416,864760405808562240),(420,1144031411797000264),(421,46733271146501),(422,123155503390753),(424,8523364153085175996551),(425,103916265316404),(426,101715899752500),(427,846777896022474804),(428,9002857885867223318580),(429,1130506872912248884),(430,609136323244053498928696819752),(431,9002857882567748780084),(434,1144000075715321916),(437,1035883993683623959),(439,106115287646248),(440,16913326200),(441,40546159957508599751792619730750316596),(442,101715093651496),(443,16980549684),(444,121504558489665),(445,8523350610944776216669),(446,16443416628),(447,16443547700),(448,572015431222042649),(450,262463238002821688166518407172),(452,53332488609865),(454,56631627472937),(455,16913473632),(458,139100906020916),(459,139100905775156),(468,628938527542097742421432213557),(469,70126220951342273258922161),(470,6308945939),(471,846777894210412596),(472,1144053407936053374),(473,572014334193319983),(475,968391031027605556),(477,1139514613868953628),(478,14362574876),(479,1022420481855488052),(480,1022418281489924148),(481,117656200593472),(483,1008892088639037473),(485,105563586043937),(486,5132068673494926748090091411374116),(490,1008875593884500054),(493,9334921797192131969076),(494,2576128482901691196567571035996166),(495,8523595835),(497,17047494763),(499,53332153016345),(501,9335025395928627650612),(502,17113186328),(507,12953264180),(510,572013784034951209),(511,1567305453124837404),(513,8523368657784785150148),(514,14905446628855235551270),(515,4464575976736203194409),(517,136904835899432),(519,15638241320),(520,32040076413534073967386652),(523,224307217989731),(525,1022420481855356980),(526,64987142393719795766599721),(530,436895898267099168),(533,15638257704),(535,9002839860471584153652),(537,262473514794769751731304177668),(538,465521069196382937781298036788),(540,1031443075682607240),(541,9002839860471919697972),(544,4624934147632914851794180778467380),(546,16711942240),(547,8449577176787116400692),(548,569517405656399477131512127541),(549,128108608430120),(550,1031448572635545640),(551,1026937276964839556),(553,436896997912944662),(558,8523368657784785150085),(559,67707668218695688320106549),(560,12027664488512367419398),(563,1035897191648772182),(564,1139537714687320260),(565,138546921807958),(568,7969952822025367101492),(570,626467483794062290138008199193),(571,65289410679057909309022260),(574,968358592548855860),(575,1026879545892315177),(577,8523726907),(581,8523620417),(585,9150287691928849621077),(586,71939794170730649237487668),(587,74357129229057803381416086),(588,1121523864993734708),(589,16911859736),(590,1139527816062410804),(591,8449437545957482864692),(592,16980123768),(594,10133938235),(597,9150553418602596302968),(599,9335065929424986906676),(601,7748326147773932134452),(607,7084238830028674629696),(608,968391031362986036),(609,31435797989182994966487072),(611,8523395679382884892825),(612,990910129816936500),(613,9187586560124268249128),(614,572010484829003801),(615,2150175606465101724096830399414301),(618,468425493705203782),(621,16712015912),(624,9187523500929902125108),(626,7859159749997756579892),(635,139103255052384),(637,5608481308422950846488),(638,1112492474402766900),(639,139103523487844),(642,7114072089),(645,611612505554079163135789662260),(650,9334881253798960111668),(654,712789),(656,9002857885865813893172),(660,65289853400911829846237224),(662,609136020532996767301737037958),(663,626466878298031200566765748248),(671,4706073691079214519542133214478432),(673,1139511871331786804),(677,8412152194057900466201),(680,8560320698774203703348),(682,3911007016939516403716),(683,6936804518167793008680),(686,8560320691626237272116),(695,7859159753297231028276),(696,15033172055),(697,5152266893807543788071336395907125),(704,1139548706783264820),(705,4161183766),(708,959370087072161844),(709,47833453633555),(711,126450682830873),(712,76473339781261803480842292),(714,4464575972336210157576),(715,959348643239198744),(718,1062975419294580776),(720,999917878962077846),(723,8449622213886123122834),(729,9298194888897564319769),(739,69825498677277),(741,15717437733653766312345604),(742,74960780054190990072946708),(744,139102448779348),(748,2028404386586195586886435954941958),(750,119687567288493310613225538),(753,8523427204579470598241),(755,628947897159993720095716720790),(756,9408879935014238273736),(758,138548666515521),(760,138551351246954),(764,3579060203603771072537),(771,66498484090637877402304657),(772,53332421566486),(775,9335151509363181977757),(779,1035934025288327209),(785,65289853441461269392728214),(791,3837377681477190885412),(815,262463237744544753136515080196),(825,1040449725718405270),(834,16711860309),(844,2576128482901506729126833940480006),(851,35738288988177),(860,314468809648945633144055562258),(892,9076770979995400216723),(898,9683608100413065772274975696241335942510660435974),(901,1139536614974365860),(918,572010485164662857),(960,127008962699471),(986,14647097636781151133702),(990,8523620377),(992,1040471),(1029,1751958533056086060),(1030,1823994134176776196),(1034,3350793),(1035,17114792056),(1036,65289410570969868984828037),(1050,1769972931565568044),(1052,1783483730447679532),(1055,8523368657784918950023),(1056,1176501089039917271056484411686916),(1066,7969880750134456926341),(1074,3318087),(1077,14942340130748496445506),(1081,121504558489632),(1085,3318097),(1086,9335151509363249086651),(1087,1040453574143418569),(1088,14905446628854698606621),(1111,8523259926),(1115,139653010940109),(1117,13423353928),(1126,10134478901),(1130,69823350874141),(1156,9408974495212176195686),(1164,9335178535360133562461),(1172,8523368657784785150088),(1177,1117012568382709880),(1186,4422080338314117699579800034803847),(1203,69825297096763),(1216,3837197511650619736100),(1225,1026930674324283433),(1233,140203236565190),(1239,5839003698),(1248,1139536613296603300),(1254,604183655912936430039030988932),(1265,46732801286149),(1272,436895897461628957),(1278,139103254085696),(1283,16979329088),(1292,16979574880),(1297,4362567709),(1302,69825297276990),(1308,56629009915929),(1311,8523538485),(1313,69826370846742),(1315,6510272577),(1316,5838979125),(1317,15717068780756244143063044),(1325,130306355789908),(1331,977365238222078024),(1332,64987179143083960426365063),(1338,69825498578961),(1341,69827176415297),(1342,8486529217774857560160),(1343,1139547059529613432),(1345,3557064724),(1350,262470492037476332793191841836),(1355,4026966036),(1362,725165861937872960),(1366,69825498669118),(1371,2072663),(1375,9335178535360335151292),(1376,4362485798),(1380,9076870067984168173734),(1381,69823350833184),(1383,69823350849574),(1392,572010484694515741),(1394,69825498456112),(1397,4026966052),(1399,8560329651540653170750),(1400,454914145604223049),(1401,4161183782),(1409,69823350874150),(1412,8523235366),(1413,8523825246),(1415,8412616123095850721344),(1419,53332152623112),(1426,69825498677280),(1427,572010485164548121),(1435,436899746289295377),(1439,136902083592256),(1444,69825297104934),(1446,17047691390),(1448,436895897662758932),(1449,1139538264443338916),(1454,8117414155484079988869),(1456,69825297104947),(1459,8523137049),(1463,436900846605959197),(1464,122602056810528),(1465,901251784397691971129102073876),(1471,328785314934104086),(1473,1139532216055480416),(1475,382841706011574301),(1477,69825901010985),(1480,136901614051380),(1481,9187586561773334364313),(1483,9335025395928627650713),(1490,69825498677313),(1493,1946361864),(1494,9002984003701568995476),(1496,572013781887295513),(1498,1139535514053419196),(1504,3837377677628094578708),(1514,7969822190145161576581),(1515,972894627433259077),(1520,1035937873579024425),(1531,544996034964398118),(1535,418870503634346005),(1536,9335151509363249086587),(1543,69823350931488),(1544,1040449724912705683),(1548,9371972920119111884869),(1550,9371972920119112179817),(1557,4362510365),(1558,4161159193),(1560,544992182982221832),(1565,35737282355232),(1570,53332421550112),(1571,53332421550148),(1572,17046528094),(1573,8523595801),(1581,4160954387),(1583,572010485097168925),(1584,572010485097603104),(1585,8265109703064537825376),(1586,47833453936665),(1588,32038784983802034472189980),(1589,207993875794555023565875363844),(1593,136904231075936),(1594,468430992873930793),(1596,8523726945),(1601,1139528917520195737),(1603,14942159953224739758086),(1605,8523227183),(1606,328785314934104084),(1611,22542136057863),(1617,1135033565236371561),(1623,4021795574921199894572),(1624,8523395679932775022793),(1625,4021795574921199894577),(1627,1071983720276877513),(1629,69825498456089),(1635,76776087749504215189823513),(1637,1135012667737251865),(1638,136902083354649),(1644,40134926139417),(1647,8523395679382079217814),(1650,16913187028),(1651,574473094970082794893887996036),(1653,8560262138234951311495),(1655,3837386693622905561120),(1656,382828510462550021),(1657,572013781887369257),(1660,3837386691975785865248),(1662,69825900912665),(1671,468430989316923428),(1678,16711860310),(1683,16913014904),(1685,53331616145440),(1691,604185167070210948325499510932),(1693,53332622811168),(1698,436900846606229533),(1712,7969822190145161560199),(1714,574473094970082794893888102536),(1719,1099008066954502308),(1721,9076770979996407218326),(1725,32038969428721474224758790),(1726,1121522215726686392),(1743,7969862718693315870856),(1744,292768063391268881),(1745,17114824800),(1750,436884899660742676),(1755,53332622835729),(1759,69823350775825),(1761,463926291520200745),(1764,35738289086493),(1771,70126220946839223790018693),(1773,9335178530960543547549),(1776,1040457422434017446),(1786,6510092336),(1803,103908211408928),(1810,8191327264457945718919),(1817,69823350874134),(1820,139653077254208),(1823,114905475432480),(1824,617050326306177060),(1825,1076479072627450006),(1826,8523364151435908554902),(1828,292768063391211537),(1830,55528894308372),(1833,56631627259945),(1839,463918595274121235),(1843,51682885287961),(1844,139103656788064),(1846,9371914347487110922366),(1849,274853519207743932435632537604),(1867,1648378493358686257),(1869,990909029500002437),(1874,1013398437112283152),(1881,9999654948),(1887,1843264),(1890,8560329651539981877273),(1891,56629010014249),(1901,15089914069593136472110),(1902,954875284611965077),(1907,70125630574459423940616337),(1914,11879063617),(1916,122604069830694),(1918,140204376522816),(1932,16643981376),(1938,10133946421),(1940,139104864944248),(1942,16913473662),(1949,702645111263600673),(1951,139104864895072),(1952,16644030584),(1956,125907840344228),(1961,136354542321728),(1965,2150173129678587115110931150110740),(1968,32038895677780574146437148),(1980,572013781887393833),(1989,55616380669045303128760456),(1995,9371981942711529709673),(2000,572010483352510493),(2006,14905446628856040898589),(2007,139103724937380),(2011,1031444175731146949),(2015,69822545518633),(2017,1144053400016183349),(2025,454917443333464069),(2031,571992889958408224),(2035,1144000075715584033),(2048,139098421985304),(2051,8412616123098266935360),(2055,9371981927318366920809),(2057,8486403077402872586264),(2058,119860794826885),(2063,9371617095063800545304),(2071,544994385696464934),(2079,139102583783488),(2088,544759510679549847462586015892),(2092,534854177714488233604045406340),(2093,17593863946245),(2100,6510092348),(2101,12684369985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc3d881dd1081 0x38e0d9834b181e 0x275c4e286b901ba 0xecc581815501aa) (w 0x1342c280a10662 0x7c719814f07a6 0x1340aa80e281df 0x38e719814f07a6)) (q (w 0x37407ac7f11371 0xf4c0268b0301c6 0x354719814f0d72 0x161405083310766) (w 0x33407785d1003e 0x174041805d0056 0x161402e80330226 0x5642d3402b803e))) (q (q (w 0x24c4fa8ca30166 0xac05086c514ce 0x9c00f85850066 0x1341cc85d880bb) (w 0x14fc30781551c66 0x24043c587150872 0x1af4049800514fa 0x299c35f83d30662)) (q (w 0x161401980a10d8a 0x1fc401380a3003e 0x176245802b00ba 0x1b1402e80f51389) (w 0x7c2c2848b0142 0x17646a80330056 0x25f41f2804918f1 0x1744c28a070126)))) (q (q (q (w 0x41ac30740498056 0x1e2c38a8b870086 0xcc00f858508d6 0xbec00981130662) (w 0x16e405189d90872 0xd047cb900f0522 0x24c013802b0092 0xcc00f80af0b0a)) (q (w 0xf9405e8af28057 0x12601380a30462 0x3ac2f287f30385 0x4dc3b187730afa) (w 0x4ec29486230a5a 0xcc404983e506d2 0x46411885530cb2 0x7c01185b100ca))) (q (q (w 0xac02480270066 0x16143f9846a8047 0x8c019802b003e 0x24043fa890c803f) (w 0x7c3f980c08047 0x3de4482401f8056 0x12fa015c01f11ea 0x9c00283a300d6)) (q (w 0x11fc0158a97003e 0x9c2af8291024a 0x1260768481003e 0x22dc333851720b1) (w 0x48416285a10c4e 0x73c0c580af022a 0x1e941378027031a 0x25d202ec01f0066))))) (q (q (q (q (w 0xb421940659f42 0x19a42b6863512fe 0x17f45b789f118c2 0x1740158065044e) (w 0x6340e784810092 0x1e94137818b01da 0xae013801f0066 0x283450b809d0649)) (q (w 0x62c07680af0056 0x7c01987a504de 0x19cc02e402b804e 0x215471f84a2805b) (w 0x73c0c5802d0272 0xcc3d2826f031a 0x11b46088673003e 0xac0138cdf0c4e))) (q (q (w 0x128c28181c88057 0x11b443f843d1d36 0x285c2aa8340805b 0x56c09b8021115e) (w 0x14015813b02b2 0x7c0578585004e 0x2e2c4be402b8066 0x3044024c01f0916)) (q (w 0x2640478137004e 0x232202ec0270056 0x17450683410b2a 0x26404781371822) (w 0x9c0158067013e 0xcc00f80af0b0a 0x20e43da8e4c8057 0x19cc1cd89eb1396)))) (q (q (q (w 0x9544f680951bc2 0x3de41e988cd049e 0x27bc0aa8b031f7e 0x1401583d512f2) (w 0xae019801f0b0a 0x73c3328bd7091d 0x624313845100ce 0x1e840078d730316)) (q (w 0x9c2a9812f0232 0x9bc2458973119a 0x124019801f0f4a 0x2ac4ba40498056) (w 0x14024810b00bb 0x41a2024c02b0066 0xd0422f85530ae6 0x2bc2c280270092))) (q (q (w 0x1042015c02b0066 0x105c2b483ff040e 0x7f4726854d056e 0x272c44289e30f6a) (w 0xe6c14a8edb1072 0xf4c46a8255012a 0x5545818fbf1ef2 0xf544bc89ef0662)) (q (w 0x7c2c28027000a 0x1741d440498066 0xac2d885b90216 0x2bc01380050092) (w 0x38cc0d4402b8066 0x4ec0ac81370042 0x1e9413781891ac2 0xcc057801f000a)))))) (q (q (q (q (q (w 0x9c01581fb0b6a 0x7c06b88c68093 0x9bc0c680890fe2 0x56c0fd85b50f4a) (w 0x484019801f026e 0xac0248027022a 0x89475981888093 0xf6435385551d4a)) (q (w 0x7c013800511aa 0x1e9413783d91e4a 0x16d4019801f01aa 0x10a02ec02b004e) (w 0xcc2c2805d1856 0x259c34c40498092 0x96c54b8a830c4e 0x25f40c48bd501da))) (q (q (w 0xda4763813b029e 0x9bc19883e501be 0xac2da80050f4a 0x1244c3897f004e) (w 0x2a94019801f015e 0x9c01580490cb2 0x1ec41cf81928057 0xda4130814f0d32)) (q (w 0x1419883e501be 0x261c4bf805d803e 0xac47a8033015e 0x15420e402b8092) (w 0x9c0198057011e 0x11e40634049803e 0x9c2dc8be10076 0x7c36886bd0b0a)))) (q (q (q (w 0x281412f40578066 0x1e84032c9ed141a 0x168425485030bce 0x1af4057800508de) (w 0x56c00f80330d8e 0x179a035c049004e 0x264c3d084790f02 0x2bc00f806b17c2)) (q (w 0x1ae013815b0066 0x154c41f833d17c1 0xcc36386cd02c2 0x20e013815b003e) (w 0x20c18281fb00d5 0x12402b818d0316 0x282a024c02702b6 0x15e00f80330d8e))) (q (q (w 0x27aa032c00500c9 0x10fc0d689fb04be 0x14032846d094e 0x1b3435e80af0b0a) (w 0xac00f80330d8e 0xec4df825e80d7 0x1ac044c9b90107 0xac3688585000a)) (q (w 0x192035c033003e 0x9c04c81371822 0x7c01986c7015e 0x1b442c280050112) (w 0x2712049c01f0066 0x304409b40958fe2 0xc0c04440998132 0x14049806500d6))))) (q (q (q (q (w 0x1b1c36880af0b0a 0xcc3d2826f0092 0x196013802b003e 0x15a035cdd70605) (w 0x7c01986c71cd2 0x25404c806a80af 0x9c032865900ae 0x9bc02486d10d7a)) (q (w 0xac00f80330f4a 0x16e40418a668093 0x161401380050092 0xcc00f802b0da2) (w 0x2bc2f189868093 0x1b1c4be86cd12f6 0x1b444b9805912f2 0x124019801f0056))) (q (q (w 0x1261828d9e8057 0x36dc4644057804e 0x3d845414059815e 0x16408e8a971f7e) (w 0x6940fc80e501da 0x312401583ef00ae 0x33ac148801f0c4e 0x23c37484a90a2e)) (q (w 0x56c2d08033015e 0x15e01385b908de 0xcc1ea8b8b13d9 0x161402b8065803e) (w 0x339c227824c80af 0xac0fc80e5024a 0x168445b808f001a 0x9c2dc846f02b6)))) (q (q (q (w 0x1ae02b8033015e 0x10846e1805d1205 0x9c2dc801f175a 0x7c02e81948107) (w 0x35cc3b1808301da 0x15c624802b07de 0x189c057801f02c6 0x16e4237815b0b42)) (q (w 0x1ac0248033004e 0x16e40ad808f0056 0x394c0d64049804e 0xcc00f85850092) (w 0x1ac482404980ae 0x31240248a0d00ba 0x11bc0ad85a10c4e 0xcc05780270b72))) (q (q (w 0x15e02e89048093 0x2baa035cb8b003d 0xc9412b821f1302 0x7c057806b142e) (w 0x19c14040838066 0x45415981870596 0x206434c813715d6 0x13409d814f03f2)) (q (w 0xf947df8301120a 0x281431c811d00ba 0x1940248083141a 0xac1f78585000a) (w 0x7c05780270b72 0x32dc22740498066 0x179c45b850f0012 0x340ad835104b6))))))) (q (q (q (q (q (q (w 0x2623687a10b72 0x1e8417e88cd0bcd 0x304409b802d08da 0x2bc2dc80090132) (w 0x3912016c0270066 0xb4024404d9592 0x15643138cb0805b 0x145c2a0901500b2)) (q (w 0x4dc01689f71252 0x12460880090132 0xcc05780270b72 0x185c016c02b0ffa) (w 0x1260158033003e 0x23040d68a7513d5 0x129c28b8541087e 0x2409b809908ba))) (q (q (w 0x16140248c1108da 0x1af401385b9015e 0xcc00f802d0d9a 0x15a016c02b0ffa) (w 0x154c5cb806b140a 0x2e2c2244049804e 0x12202bc02d003e 0x1fd403280570b62)) (q (w 0xac2c28027003a 0x76019801f015e 0xc941f0821f1af5 0x3b1c641804301be) (w 0x404506846b0752 0x9c002801d142e 0xb401583ef0b0a 0xcc4019801f015e)))) (q (q (q (w 0x3c1838186803b 0x4bc08c87a10342 0x2432024c5b10aa6 0x31242be878d00ba) (w 0x12431381c903f2 0xb401581a1001e 0x4643d08033015e 0x16c400e8553025e)) (q (w 0x19644668049804e 0x131c7f38b7080af 0x15f42f9828f08e6 0x15c2358c830f1a) (w 0x46401980af0b0a 0x16c400e8553025e 0x8040114057804e 0x43c308805d014e))) (q (q (w 0x1fd41f18013030e 0x3c0248647040a 0x7c057802d0342 0x154c09781190f42) (w 0x40401385b1003a 0x161401583ef0066 0x161408088cd00ae 0x15c019802b07de)) (q (w 0x53c3828104801f 0x37c08e81e30b06 0x9c0b0805d07ca 0x7600f8fbf0662) (w 0xfbc05783a913a2 0xcc016810b0056 0x304015400f801e 0x8c3f9802a8047))))) (q (q (q (q (w 0x22ec015400f801e 0x7c00786d1005a 0x97c00e400f8066 0x3c0a1401d800a) (w 0x1f8403889e88047 0xb0427b402b801e 0x279c1de878d0056 0x9c1e889af1b92)) (q (w 0x8c198800f01f6 0xcc00f87a504de 0x3ec2af801c8047 0x4a4382401d801e) (w 0xeb41078aeb1506 0x292416e863307c2 0x7c0138161000a 0xf0c198800f01f6))) (q (q (w 0x7c00780df003a 0x8c1f783310abe 0xfbc51f80be803b 0x1fb416d402b801e) (w 0x7400380bf0056 0x76007802307de 0x8e4e382911405 0x1c002825f0151)) (q (w 0x3c67283b101f6 0xae019801d0466 0x33947e1800f010d 0x74119802b0cb2) (w 0x277200ec00f0066 0x3c01389b70522 0xcc00e86cd0da2 0xb63e0802b803e)))) (q (q (q (w 0x157c4d787eb097d 0x1b3401680230056 0x7c00e80270da2 0x197a011c3310066) (w 0x9145798583058e 0x278c1f2811d087e 0x144e484691f5e 0x74363831301f6)) (q (w 0x3c0118ce501fa 0xaca013c033003e 0x9140a88129058e 0x14c1e983dd087e) (w 0x11a47d783ad07be 0x9c3188aef02ae 0x3ec35e80051f7e 0x7c00e86c70626))) (q (q (w 0x3c0118ce501fa 0x1a013c3310066 0x3c67280270fe2 0x1b4406240278046) (w 0xcc011801f003a 0x13fc672402b801e 0x7c00e86cd004e 0xac00780330046)) (q (w 0xdd41e08b52801f 0x76007823d081e 0x7e1e98257009d 0xf4c1fe4023920a) (w 0x4ac2af830d004f 0x3eb4109402b801e 0x3f7c06a8c5f00de 0x7b401586690a3e)))))) (q (q (q (q (q (w 0x320c2d880050046 0x132414784f10be6 0x1392011c00f0016 0x39b40d087730f8e) (w 0x4ac2af8023006e 0x132414785530b62 0x8e00780af0016 0x8c4c385c711e9)) (q (w 0x4ac33c8077003a 0x17cc641844707ee 0x2bc00584c90c16 0x2d410a401d801e) (w 0x4ac11e837505c2 0x111c2a985b10522 0x7c4f64023801e 0x1dc00e897913ee))) (q (q (w 0x2bc30584af0b62 0x2c264828f0046 0x4da00ec00f07ee 0x1e8409784730df2) (w 0x14c477a87528057 0x13946df8d37118a 0x3c0f68c0f0732 0x390c3b989830aa6)) (q (w 0x242c50e84ab0342 0xdfc38a87e10fde 0x320c14883f70256 0x111c264828f0046) (w 0x8e00785b10aa6 0x3c5c8879b0631 0x12bc01189f2805b 0x2c00e800f005a)))) (q (q (q (w 0x3ec038401d801e 0x2adc1fb903f010e 0xb3c007801d0016 0x3c00e800b156e) (w 0x3c1cb8dda8017 0x75c007833a803b 0x1e04132844d1f6e 0xdfc3d0867500ea)) (q (w 0x1ef44754023801e 0x23aa016c46b0016 0xce016800b099a 0x7fc72f86090301) (w 0x1b1422b8c65079e 0x1b2024c14d08a6 0x17a44d185090da6 0x23ac4d680490626))) (q (q (w 0x287c01685850016 0xb600089c50066 0xce1e981e50335 0xaf400a890d138a) (w 0x26b447589e708d6 0xb44fa800b1426 0x3b141894049801e 0x420789c5067e)) (q (w 0x23ac02483d30b0a 0xb46d1404f8016 0x331a027c04f143e 0x27142d986d30fd2) (w 0x12401689f50002 0xb6027800b11d6 0x154154842f026d 0xca42ae82990542))))) (q (q (q (q (w 0xdbc11e837f081e 0xb4024c985001e 0xaf45d5890c809f 0x271404087bd13ea) (w 0x11ac4f388eb0002 0x13e007804f0016 0xb6027802d0639 0x1bc0db833907f1)) (q (w 0x232c80083d3078e 0x404c4718775003a 0x103c0118b5311be 0x1411e87f10e2a) (w 0x236405788ed11ca 0x3c55b88dd0002 0x1392011c00b005a 0x13e00787c90aee))) (q (q (w 0x14e1e983c707e9 0x1fc402987bd12f1 0x13c1468399003a 0x103c5a987750efa) (w 0xdfc11e87150b3a 0x41a41ea4053801e 0xe6414680530682 0x16743ba877d009e)) (q (w 0x1fc438a840f16a6 0x3c11e8ab706fe 0x8e011802d0016 0xe5c1f5877f09c9) (w 0xe2029c00f0262 0x34201cc00b0cf2 0x19e43f883490f7a 0xb401c80af0abe)))) (q (q (q (w 0x239403890008073 0x2c01680af11da 0x156016800b04fe 0x127407382571209) (w 0xa6c6468b7f0096 0x1e941f781f301aa 0x15e00786d1000a 0x25fc24e804b11e9)) (q (w 0x1fcc00787a50536 0x12e002867900ae 0x1464680e716fd 0x95c0ed800f0da2) (w 0x11d433c804b141a 0x154057802d0016 0x2402025c0230072 0xfbc019829b093a))) (q (q (w 0x281c00780050f4a 0x14400587f113ee 0x8c01c80550096 0x292019c02d015e) (w 0x2c019802d156e 0x12e0f98cd88073 0x409f80390786 0x2adc01988dd0046)) (q (w 0xcc05c800b005a 0x132a011c02d156e 0x2ec4016c00f0236 0xc50585af0f36) (w 0x8c50d800b11d6 0x8c50d8f2d130a 0xcc0118d268067 0xb63cd802c8067)))))))) (q (q (q (q (q (q (q (w 0x7402780cb1215 0x16745a987750efa 0x260c1e98715081e 0x76007823d06fe) (w 0x2872016c5af0059 0xcc01687e1003a 0x3cfc01987f30046 0x760198023005a)) (q (w 0x8c00587ef11d1 0x12c4c1402d8066 0x8c00089c3005a 0xcc0118f3f003a) (w 0x128200ec0330fde 0x7600e80330046 0x2c47484cd1e7d 0x8c50d801d13ca))) (q (q (w 0x128401189831e82 0x3cb2011c0231436 0x3474024838f099a 0x8c00588eb003a) (w 0xb400081cc805b 0x23ac1c7801d1a3a 0x8a000c0230016 0x97a000c0010fde)) (q (w 0x5c4bc400b91ca 0x8e0338baa803b 0xe02016c13d0a09 0xb4019c00501aa) (w 0xe618f8010805b 0x3c1bf891903cd 0xe5c79d83f48093 0x2d4c3ba80490732)))) (q (q (q (w 0x126c024c00f0e2a 0x236c11988ed07a6 0x8f4000837511d2 0x13ea025c00f081e) (w 0x4dc08b88db16a2 0x3b401e831f0022 0xf0421081df072a 0x1c545a9859d077e)) (q (w 0x3c207823d0002 0x33ac105828a8023 0x28c031829d04da 0xaec207823d04ce) (w 0x9b201ec5b9001e 0x126a027c137012e 0x46007804b0022 0x30442a88009026d))) (q (q (w 0x12e00786e90cea 0x1c2028c6c71a1d 0x126a02ac9d913a2 0x9c4e74057801e) (w 0x39b42d2402793b2 0x1ddc12180e10332 0x1f241af876d0eea 0x4b409183970362)) (q (w 0x1c54000837f0be6 0xd9202cc00f0b72 0x1c540f38399072e 0x9a202ec00f0dd2) (w 0x3b9c058875308de 0x19c46484390a82 0x14413e830b062a 0x17410e82410486))))) (q (q (q (q (w 0x119c363825700b2 0x1c540008027034e 0x196402586e90b72 0x152013c005001e) (w 0x1bc44040598002 0xcbc560405d83da 0xdfc091839706be 0x5944404063801e)) (q (w 0x285c031890f03da 0xe12031c03b04ae 0x144030827d00f2 0x285c12b8063043a) (w 0x75a032c03b0da2 0x1cd41a9806b90fa 0xa0c2c88faf00ea 0x3c38a800106fe))) (q (q (w 0x69c032846680df 0x14013806f00b2 0x169423e82c4804f 0x1dec21f84ab00b6) (w 0x1c2c7a489c10ede 0x72a02cc00f0b72 0x16412184ab0382 0x64259405b801e)) (q (w 0x12a4162820d0ab6 0xdfc04f85410872 0x3c37485b90e2a 0xd541a984ab0396) (w 0x3c50e80590486 0xd7c1978ace8033 0x3c1bf8123072e 0x242c2fe8ba480cb)))) (q (q (q (w 0x95c00089d500ca 0xa5c0c180d280cb 0xc8405d876d0a62 0x181c14987c90026) (w 0x23141bc801383ee 0xdfc33c82f905d2 0xd4c1aa82410e2a 0x282403282430956)) (q (w 0x1960078a1d00de 0x270c032805d1215 0x9c5078a1d0032 0xfb4008800500ae) (w 0x56c2d24019801e 0x1dec21f8137058a 0x10ec38589c10ede 0x9e00785b906fe))) (q (q (w 0x150408b82c50951 0xc5403388c90316 0x7c028827d1cda 0x3c2dc86c704ae) (w 0x281412f846680cb 0x874121806500e3 0x12c3748057004e 0x3c32c80010466)) (q (w 0x40bc12f4027800a 0x15412b806300cb 0x2412031c0010466 0x281423389bd00ba) (w 0xdfc6b7851500c6 0x232202ec00f0e2a 0x4dc567815b1f16 0x48c10d8543065e)))))) (q (q (q (q (q (w 0x95c0324063801e 0x203406c82b680cb 0x4b401d806100f2 0x1014033806300ca) (w 0x144817827d062a 0x2f84119805504ae 0x77c035405580e2 0x15414185910e6a)) (q (w 0x17410e82410486 0x141bf80570e2a 0x9e00780270002 0x1f8450e812300b5) (w 0xbd41624055801e 0x27c2a083990952 0xfbc32c820b181e 0x15400781cf0b72))) (q (q (w 0x16450e82430496 0x1ba41bf849b0fc2 0x7dc0c84055801e 0x4dc2f98b37118a) (w 0x86c2a182430362 0x270c0918515072e 0xbda02cc00f0e2a 0x44ea85fd0fc2)) (q (w 0x15402b80591216 0x460088019004e 0x2784119825f13d1 0x14000801113ca) (w 0x8cc12f88ec8023 0x400888e911ca 0xfdc01e4011800a 0x1fcc2974019801e)))) (q (q (q (w 0x644754027801e 0x3c1398659004e 0xe5401c804e8033 0x234c1df843b03be) (w 0xd7402b87f316a6 0x41bf80190a16 0x3c2078273047a 0xd041fb88ec8033)) (q (w 0x640ce4027801e 0x87472080c28033 0x183c3ba835f01c2 0x23d43e481b10246) (w 0xdfc2f985fd0776 0x25d42dc87150dd2 0xe6007800107ee 0x9f403384390185))) (q (q (w 0x23d40f3860f043a 0x1c54374837f0776 0x171c007800112ea 0x25f436382570072) (w 0x19641fb804b0b72 0x400400780010466 0x4119802700ae 0x4c0fb90508073)) (q (w 0x95c13e807f116a 0xd7c037821d12fa 0x183c3dc858101d2 0x23d43e481b10246) (w 0xdfc2f985fd0776 0x25cc00089750e2a 0x2c22009c00f07ee 0xd7c4be832f04ae))))) (q (q (q (q (w 0xeec38a837f1ade 0x3c1fb88f50246 0x5d403c85ca807b 0x3c12b806104fa) (w 0xa0c1ad8abe80ab 0x1544be806f092a 0x23d4091803d043a 0x25d438a837f0776)) (q (w 0xfdc4bf89730002 0x1cb42e3800f0026 0xfdc4b986d10026 0x9c00c803900ae) (w 0x400400780010466 0xfdc4bb401380ae 0x4c00cc00f11ba 0xfdc4c140138022))) (q (q (w 0x3c008801311d2 0x23400d81de8023 0x3ebc5a9804f077e 0x8f41bf843b081e) (w 0x2adc6724013801e 0x4600880010b0a 0x27641e981f31c2d 0x125c76e401b8466)) (q (w 0x189c0b48bb50276 0x1f2407685f30cca 0x1df43bd801b06be 0x2d4c2ce876f0eea) (w 0x19e44e489d714b6 0x8f40f9800106fe 0x1ffa00dc00f081e 0x58432c83d30092)))) (q (q (q (w 0x103c11e83ef0466 0x6e00780010036 0x8cc00d8a170089 0x6e00881f30002) (w 0x147411984cd13b1 0xe604581b4804f 0x411987bd13b1 0xa9474b403d8022)) (q (w 0x10141c5848304ae 0x35456583f504f2 0x11644f81f307a6 0x114024ca170a09) (w 0xf464b8cf101e6 0x9c00d81f30466 0x4200dc0110002 0x8cc50f40278f7a))) (q (q (w 0x9c4c387f30002 0x6e00d80010466 0x7d429083af026d 0xe5c0c2403d801e) (w 0xdfc2f98a1b0e2a 0x116007840f047a 0xa8401e80910421 0xca41b78357077e)) (q (w 0x8f4000837f03ea 0x287201ec00f081e 0x15650d87e1164e 0x116022803d1306) (w 0x2dc2e689330071 0x392414988c50642 0x127c0768241026e 0x6c41e9858106b2))))))) (q (q (q (q (q (q (w 0x150c50e860f0f92 0x286c3f08715072e 0x3c0f9837f0be6 0x1141f7829b00aa) (w 0x3c6400d801102c2 0x17f459340398036 0x3bf47a0800113aa 0x287400880391216)) (q (w 0x126a008c01b004e 0x6e008800f0fde 0x3332013c37306ad 0x46008801b0ff2) (w 0x3c000837f004d 0x3c11e811b0816 0x9e3f8849a8037 0x9c4e54039801e))) (q (q (w 0x9e00780010022 0x9fc00783750025 0x3c1af40138022 0x1560078356808b) (w 0x49a02cc00f022d 0x3c1bb405b801e 0x186007837c80bb 0xe5a031c00f06fd)) (q (w 0x3c1394065801e 0x1ae00783b680cf 0xf02037c00f03bd 0x3c1f54071801e) (w 0x1de007843480eb 0x31a203cc00f0881 0x3c238407f801e 0x2260078c6a8107)))) (q (q (q (w 0x11da045c00f0a95 0x3c23e408d801e 0x24e00784c08123 0x292a04ac00f0991) (w 0x3c2704097801e 0x27600784fc8133 0x150a04fc00f0a29 0x3c80f40a1801e)) (q (w 0x29e0078498814b 0x1622054c00f0add 0x3c2cb40ab801e 0x2ce007811e8163) (w 0x12ba05ac00f0939 0x3c5c840b7801e 0x2ee00781228173 0x7d205ec00f0255))) (q (q (w 0x3c08d40bf801e 0x30e007823c8183 0xdd2062c00f07ed 0x3c1b740c7801e) (w 0x33600782f48197 0x106a068c00f07b5 0x3c1ad40d3801e 0x386007823a81bb)) (q (w 0x155a071c00f0b21 0x3c1b540e7801e 0x3e007828881d3 0x1fa009c01300ad) (w 0xcdc0de8c0f00fa 0x2d24394836d06ce 0x3144bc82a707a6 0x6943f889ef11be))))) (q (q (q (q (w 0x4c12b80570022 0x3be00f89f281d7 0x3ce3f785b90fe2 0x4243af86010ad5) (w 0xe741b38a8d0852 0x18fc3948311070a 0x2d2422a82cd1446 0x26e4203845b054e)) (q (w 0x95c4f7890113e6 0x1407987f107a6 0x147404387ef01d6 0x4c02b8011004e) (w 0x1a677c806881d7 0x25e436385b507ca 0x21c3f780eb1306 0x147402b8011018a))) (q (q (w 0x9fc0098257004e 0x2862009c0570022 0x4e00980570022 0x1cd43e8806f1801) (w 0x1c5407182830e4a 0xf4c02b800100c6 0x25e411983d50096 0x15c400180c513e6)) (q (w 0x44f688df000e 0x1e01c80130022 0xe02009c2590345 0x8cc4fb89ef000a) (w 0x444fe80010022 0x9e008800713ea 0xf4c0b0834d07e9 0x35f44fb801b0732)))) (q (q (q (w 0x1fe44bc80c10fce 0xc4f68bb10022 0x27cc00887f912f2 0x31cc0038011004e) (w 0xe008802713e6 0x4008851d1395 0xe008800313b6 0x3543f881610bd9)) (q (w 0x1ebc2e987d28037 0x161400d846a804f 0x1fdc3f88a1b000e 0x1fc4672401b8006) (w 0x6c025c0030002 0xa84011890c8037 0x26140658329007a 0x6c003840f0186))) (q (q (w 0x1a2011c0030fe2 0x33f4003403d84ae 0x9443228e7280c7 0x40c5218c5b04aa) (w 0x5141f28b671896 0x80c080806300d3 0x161400d8011000a 0x3d4c00080070046)) (q (w 0x12c00d80030fee 0x33943428a7e8003 0x1e03989d48007 0x27a2008c3d513e5) (w 0x4200dc9e50466 0x74c1fc40238ae2 0x8cc476404b87a2 0x3f4001406391d2)))))) (q (q (q (q (q (w 0xad44a2400399ca 0x29a4105826b0372 0x2ca037c0e5011e 0x67c15c83910492) (w 0x1ce00080950122 0x56c712851100dd 0x24c2958073026e 0x112007c00f017a)) (q (w 0x3429687730f8e 0x3c4e6806b007e 0x154c04a860b051e 0x360008061017a) (w 0x1ffa007c09b053d 0xfe04a87cb0c3e 0xfc1e588730129 0xfc00588d2807f))) (q (q (w 0x1ec4bb400b800a 0xaa005c0050016 0x7c00989ed0042 0x273200fc3d313de) (w 0x7c06382fb01ce 0xe941ce8c8b1072 0x2404511804b0732 0x16c402b8c831706)) (q (w 0x27bc2a980bd012a 0x27cc4ed897911be 0x400280610016 0x7e36e81c68017) (w 0x27444ba825f1395 0x1ef4005c0050016 0x339a005c00b003a 0x31c07380cd058a)))) (q (q (q (w 0x7600080a30b72 0xb146b2402b842e 0x28c0c5805900b6 0xfe00085b9042e) (w 0xdb4070824f005d 0x28c01f813b18c6 0x8741e6402f818e 0x19404f807701ba)) (q (w 0x2dca02cc05d0176 0x1dc446860117fe 0xb2c1cc839d1016 0x24041668a231916) (w 0x26e4213805700b2 0x27ac2af80c7005e 0x41e988df13de 0x7c07789ec80d7))) (q (q (w 0x11440be406f8b72 0x11426a87730efe 0x189c3228249057e 0x2d740dd8a7b015a) (w 0xf4c2f980270442 0x7dc03280bb00ba 0x37c04b40278002 0x33c3af854d0452)) (q (w 0x16401385650ada 0x22fc46f89ef1202 0x27ac21383d30d4e 0x2f02013c00100ae) (w 0x20e400981090452 0x288c6458311073a 0x1bc4dc8027059a 0x1403586a7117e))))) (q (q (q (q (w 0xf4c46f89ef13d6 0xbc4dc40278002 0x157c01386cb0d9a 0x41e988df13d6) (w 0x130a013c00b0916 0x122c00b402f8bf6 0xeac4944027804e 0x38402782a100e2)) (q (w 0x56c0ac84ab00b6 0x31c051803f042e 0x3684462403f8b72 0x2d846798a09003e) (w 0x18e42af803f07a6 0x27cc0f088e913e6 0xfe06482a0803f 0x109c022c05900ad))) (q (q (w 0x447480c713fe 0x13c5b7890a809f 0x1fa027c1e10c72 0xfd47ef8311023a) (w 0x283c0d283d315ca 0x13e0f0804f0926 0x39c069830f026d 0x1b3c06380650142)) (q (w 0x282447483710176 0x16e00089ff0d82 0x242c1bd81ed1649 0x13c3608a0900b6) (w 0x270c00089ff0abe 0x9c4f9800b003e 0x7c65d89f2803f 0x27c4c2401f804e)))) (q (q (q (w 0x56c0ac813701c2 0x2ec2dc80a30316 0x112013c06711a6 0x19c0139007161e) (w 0x9e00088d312f6 0x93c3d0846d0099 0xf4392813b01d2 0xf9463c83011692)) (q (w 0x44bd86cd0b72 0x17cc1108b0a807b 0x5fc516404580ba 0x198c396862f05a6) (w 0x194022828715e2 0x25cc5878c4700ae 0x234c4bc897f007a 0x44bd80270d9a))) (q (q (w 0x260c4bc80050c72 0x2b82013c01f0016 0x9c47a89790796 0x25e43de800b003e) (w 0x278416b400b803e 0x2e00589771322 0x2c409b80e100a9 0x1fcc02b401f8156)) (q (w 0x342013c00b0f7a 0x5a4197803d81da 0x24040a281d1006a 0x31446f80cb016a) (w 0x2c01389cb13ea 0x10242d68078808b 0x154c05a80750c3e 0x232c02b8001017e))))))))) (q (q (q (q (q (q (w 0x34ac157404d818a 0x238c33988d91a76 0x2d2409d825704a2 0xf9463c8301155a) (w 0x134002863903aa 0x4005808b018a 0x2c062808b11b6 0x5aa026c001008a)) (q (w 0x2047e98bab0112 0x9544f6887f1372 0x316c51c875d0c4e 0xf9401a8c4b16ce) (w 0x27ac4ca89cb028a 0x2c06288df0002 0x3d6a01ac045009a 0x191431f89f5007a))) (q (q (w 0x312c07f832f0ebe 0x26540a283e5185a 0xd406288df13de 0x9e00580270196) (w 0xf6000808b00ad 0x28e403440458fe6 0x31446f899507ca 0xd4013800b008a)) (q (w 0x643de89da804f 0x2e00583ef004e 0x332c26d80a711d5 0x347400540198016) (w 0x1fbc005838f0032 0x1fe400540198016 0x2c3f7803d0032 0x64222800a8033)))) (q (q (q (w 0x2adc4c2400b8f82 0x2e404e8b928033 0xb640418248804f 0x2e4c04c80270ee2) (w 0x405e80b90b82 0x13fc50040278de6 0xe400540358002 0x2e75f800a807b)) (q (w 0x2e00580330079 0xce2b281ab0ad1 0xf606080c711d1 0x27fc50180af0069) (w 0x23b201ac00b0002 0xf4022c8dd015e 0x2fda01ec00b018e 0x3a026c00b050a))) (q (q (w 0x34ac267400f842e 0x93c007803b166e 0x210c44c8317009a 0x37d4677830b106a) (w 0xe641ce83a50156 0x4f435f80431446 0x3ca2007c00b000a 0x784007403b8016)) (q (w 0x3c3f883d4801f 0xd401e80b50076 0x3e02b8ab70016 0x3062022c00b0089) (w 0x32bc1cc80290056 0x33e403e83f5188a 0x1fc401181e1005e 0x15c02e8671000a))))) (q (q (q (q (w 0x1afc119800300c6 0x3c00383d1006a 0x15c01d80010016 0x2adc19685f08007) (w 0xc0b083ef005a 0x3e0058f408007 0x2c02440038006 0x285c282803c8053)) (q (w 0x41ac011402b8016 0xdc05280b700aa 0x11401589e9000e 0x19401f40078016) (w 0x339c00e80e1011a 0x16e4225846d0952 0x402e80f10146 0xd9c020805e803b))) (q (q (w 0x3343af8137006b 0x1f41cc839d0066 0xf440e98a230096 0xcc1cc80e68067) (w 0x306402c80431446 0x1c2af801d183a 0x283450b83ef00ba 0xac4f48a030006)) (q (w 0x287c000800b008a 0x2c16d80290016 0x7c1978034800f 0x1f41cc839d0152) (w 0x7b41e88a231bea 0x2d402187f10046 0x237401e8003027a 0x2c0038233015e)))) (q (q (q (w 0x7600380af13ce 0x2c52387e90045 0xb400ec007003a 0x399c0af858c803f) (w 0x534215806d0c4e 0x7c00380030b1e 0x2d34001c00f003a 0xe00187e70016)) (q (w 0x2c00180db130d 0x1fac0018018800f 0xc00380af0786 0x1c0018efd0016) (w 0x2c0018b3f000f 0xc3fc80068007 0x4dc004800c8007 0x27a404980731cda))) (q (q (w 0x170c0628ab700a6 0x9c3ff800b0006 0x271c4ec8037018a 0x1e001800b11da) (w 0x1c004c7e100ad 0x271c00a8308800f 0x3e0058007001b 0x1e00787e9000d)) (q (w 0x1c007c33313b1 0xb6c04540078016 0x1c00080030016 0x27dc005800c802b) (w 0x2422006c00b002a 0x364228824f04ae 0x52c82d80890b16 0x22c0a681f31b5a)))))) (q (q (q (q (q (w 0x220200ac0010006 0x540a58c871426 0x22c0a681f31b5a 0x22a00ac0010006) (w 0x1fac00080030032 0x22c55b8005002a 0x40018007001a 0x1400b8030800b)) (q (w 0x22a002c007001a 0x5652380030002 0x271200bc7e71df9 0x1400680af027e) (w 0x1c00a81768033 0x1400c89c31372 0x143f4800c800b 0x1772002c00b001e))) (q (q (w 0x19a433280130a3e 0xf440f0838900fa 0x2544e685f30042 0x18424085530b62) (w 0x2c00189b1142e 0x30ec00140078002 0x27dc00382d4801b 0x2c052800b11da)) (q (w 0x1c2fc808a800f 0x4001800b13ee 0x20458b808a800f 0x1c4c380c511da) (w 0xc005800113ee 0x260048007800a 0x5840a2834d16fd 0x4e00280090006)))) (q (q (q (w 0x2bc1e183e70061 0x1400480170016 0x3a002c013000e 0xe4002c0050016) (w 0x1e00287e90052 0x2c0038e390009 0x9d2002c0050fd2 0x219c4328815010a)) (q (w 0xe34012804708c2 0x1441118c3118ea 0xc0d6813d04ae 0x42003c0010016) (w 0xc000800b0116 0x3e2af80048013 0x232403f84a50381 0x35c1fa807d001a))) (q (q (w 0x10c05d83d103c2 0xc005851d142e 0x100c233400d800a 0xc5462380070842) (w 0x145c27a824710d6 0x2204334802f10f6 0x14742fe8d4503da 0x1400584810d9a)) (q (w 0x26c450b800d0006 0x40058a030b72 0x1a1a003c00b11da 0x10942028cb304e2) (w 0x7840b28df51a56 0x26c450b80050006 0x1c60c8c47138e 0x2c50186cd130e))))) (q (q (w 0x440008003000a 0x287428e801b0012 0x6005800f000a 0x400587f1143d) (w 0x411988168003 0x2c5a64001801e 0x1f9c00040038002 0xe06280018006)) (w 0x18c28e87fd0011 0x3c000800b0ff2 0x3000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,(R Z4146 u62 62),Z820,Z820⟩,Z1646,Z2347⟩,⟨⟨Z161,Z3746,Z161,Z161⟩,(R (R Z1015 u28 28) u148 148),Z1818,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z607,Z4074,Z607,Z607⟩,(R Z1442 u91 91),Z2168,(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,Z895,Z1712,Z2375⟩,⟨⟨Z186,Z3825,Z186,Z186⟩,Z1041,Z1865,Z2613⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R u120 Z1218 120),Z2026,Z2798⟩,⟨⟨(R Z669 u69 69),Z4091,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,Z2218,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,Z927,Z1755,Z2399⟩,⟨⟨Z353,Z3910,Z353,Z353⟩,(R u85 Z1069 85),(R u101 Z1891 101),Z2650⟩,⟨⟨Z516,Z4019,Z516,Z516⟩,Z1288,(R u120 Z2056 120),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u15 Z740 15),Z4109,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1545,Z2263,Z3155⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,Z959,Z1787,Z2450⟩,⟨⟨(R u65 Z437 65),Z3932,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2681⟩,⟨⟨Z565,Z4042,Z565,Z565⟩,Z1340,Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u15 Z787 15),Z4127,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u27 (R u15 Z1570 15) 27),(R u101 Z2307 101),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z824 u79 79),Z4151,(R Z824 u79 79),(R Z824 u79 79)⟩,(R u128 Z1651 128),Z2359⟩,⟨⟨Z172,Z3773,Z172,Z172⟩,Z1020,Z1837,Z2577⟩,⟨⟨Z477,Z3956,Z477,Z477⟩,Z1180,(R u101 Z1995 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z614,Z4079,Z614,Z614⟩,(R u21 Z1452 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,Z1727,Z2383⟩,⟨⟨(R Z270 u5 5),Z3870,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1049 21),Z1869,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z500,Z4001,Z500,Z500⟩,(R u120 Z1226 120),Z2042,Z2824⟩,⟨⟨Z687,Z4097,Z687,Z687⟩,(R Z1524 u62 62),Z2222,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3599,(R u1 Z99 1),(R u1 Z99 1)⟩,Z932,Z1760,Z2411⟩,⟨⟨Z399,Z3917,Z399,Z399⟩,(R u21 Z1077 21),(R u101 Z1896 101),Z2657⟩,⟨⟨(R u27 Z520 27),Z4025,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R (R u15 Z747 15) u143 143),Z4114,(R (R u15 Z747 15) u143 143),(R (R u15 Z747 15) u143 143)⟩,(R u27 Z1554 27),Z2269,Z3209⟩⟩,⟨⟨⟨Z146,Z3661,Z146,Z146⟩,(R Z983 u91 91),Z1797,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z449 65),Z3937,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u120 Z2685 120)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4047,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨Z791,Z4132,Z791,Z791⟩,(R (R Z1600 u79 79) u91 91),(R u101 Z2316 101),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4157,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2366⟩,⟨⟨Z177,Z3813,Z177,Z177⟩,Z1028,(R (R Z1843 u44 44) u164 164),Z2589⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,Z1193,(R u101 Z1999 101),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,(R u85 Z1481 85),Z2198,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,Z904,Z1734,Z2388⟩,⟨⟨(R Z298 u69 69),Z3900,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1057 21),(R u37 Z1876 37),Z2641⟩,⟨⟨Z504,Z4008,Z504,Z504⟩,(R u57 (R u27 Z1239 27) 57),(R u120 Z2047 120),(R u120 Z2837 120)⟩,⟨⟨Z699,Z4101,Z699,Z699⟩,Z1533,Z2253,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z941 27),Z1765,Z2420⟩,⟨⟨Z403,Z3923,Z403,Z403⟩,(R u21 Z1081 21),Z1905,Z2667⟩,⟨⟨(R u27 Z528 27),Z4033,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1322,(R u57 Z2080 57),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u15 Z778 15),Z4118,(R u15 Z778 15),(R u15 Z778 15)⟩,(R u27 (R u15 Z1559 15) 27),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z151,Z3668,Z151,Z151⟩,Z990,Z1801,(R u57 Z2490 57)⟩,⟨⟨Z462,Z3943,Z462,Z462⟩,(R u21 Z1142 21),Z1958,Z2689⟩,⟨⟨Z593,Z4066,Z593,Z593⟩,Z1432,Z2154,(R u121 Z2937 121)⟩,⟨⟨Z795,Z4136,Z795,Z795⟩,Z1609,Z2325,(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4161,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2371⟩,⟨⟨Z182,Z3820,Z182,Z182⟩,Z1037,Z1851,Z2593⟩,⟨⟨Z489,Z3989,Z489,Z489⟩,(R Z1206 u56 56),Z2016,(R u120 Z2792 120)⟩,⟨⟨Z651,Z4087,Z651,Z651⟩,Z1500,Z2206,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1750,(R u15 Z2392 15)⟩,⟨⟨Z333,Z3905,Z333,Z333⟩,(R u85 Z1062 85),(R u37 Z1882 37),Z2645⟩,⟨⟨Z510,(R Z4014 u62 62),Z510,Z510⟩,(R u57 (R u27 Z1251 27) 57),Z2052,Z2850⟩,⟨⟨Z722,Z4105,Z722,Z722⟩,Z1539,Z2258,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,Z946,Z1774,Z2435⟩,⟨⟨(R u1 Z408 1),Z3928,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1107 85),(R u37 Z1910 37),Z2677⟩,⟨⟨Z542,Z4038,Z542,Z542⟩,Z1336,(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨(R u15 Z783 15),Z4123,(R u15 Z783 15),(R u15 Z783 15)⟩,(R u15 Z1563 15),(R u37 Z2287 37),(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z157,Z3691,Z157,Z157⟩,Z1008,Z1811,Z2541⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,(R u85 Z1156 85),(R u37 Z1962 37),Z2697⟩,⟨⟨Z599,Z4070,Z599,Z599⟩,Z1436,Z2164,(R u121 Z2941 121)⟩,⟨⟨Z815,Z4141,Z815,Z815⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2336,(R u128 (R u120 Z3308 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z821,Z4147,Z821,Z821⟩,(R u128 Z1647 128),(R Z2353 u62 62)⟩,⟨⟨Z162,Z3747,Z162,Z162⟩,Z1016,Z1819,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z474,Z3953,Z474,Z474⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z611,Z4076,Z611,Z611⟩,(R Z1443 u91 91),Z2169,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,(R u1 Z37 1),(R u1 Z37 1)⟩,Z896,Z1723,Z2377⟩,⟨⟨Z187,Z3854,Z187,Z187⟩,(R u21 Z1044 21),Z1866,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,Z1219,Z2029,Z2804⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4092,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1512,Z2219,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R u1 Z90 1),(R u1 Z90 1)⟩,Z929,Z1756,(R u15 Z2401 15)⟩,⟨⟨Z363,Z3913,Z363,Z363⟩,(R u85 Z1073 85),(R u101 Z1892 101),Z2651⟩,⟨⟨(R u15 Z517 15),Z4020,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1305,(R u120 Z2057 120),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u15 Z743 15),Z4111,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1546,Z2264,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,Z968,Z1788,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z440 65),Z3933,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1129,(R u101 Z1933 101),Z2682⟩,⟨⟨Z566,Z4043,Z566,Z566⟩,(R u27 Z1353 27),Z2135,(R u121 Z2930 121)⟩,⟨⟨Z788,Z4128,Z788,Z788⟩,(R u27 Z1571 27),(R u101 Z2310 101),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z827 u79 79),(R Z4152 u62 62),(R Z827 u79 79),(R Z827 u79 79)⟩,(R u128 Z1652 128),Z2361⟩,⟨⟨Z174,Z3774,Z174,Z174⟩,Z1022,(R (R Z1839 u44 44) u164 164),Z2583⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,Z1182,(R u101 Z1996 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z615,Z4080,Z615,Z615⟩,(R u21 Z1456 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,Z900,Z1728,Z2385⟩,⟨⟨Z284,Z3895,Z284,Z284⟩,(R u21 Z1050 21),Z1870,Z2626⟩,⟨⟨Z501,Z4002,Z501,Z501⟩,(R u120 Z1227 120),(R u120 Z2043 120),Z2826⟩,⟨⟨Z690,Z4098,Z690,Z690⟩,(R Z1525 u62 62),Z2250,Z3102⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R u1 Z100 1),(R u1 Z100 1)⟩,Z933,Z1761,Z2413⟩,⟨⟨Z400,Z3918,Z400,Z400⟩,(R u21 Z1078 21),(R u101 Z1898 101),Z2661⟩,⟨⟨Z521,Z4028,Z521,Z521⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R (R u15 Z748 15) u143 143),Z4115,(R (R u15 Z748 15) u143 143),(R (R u15 Z748 15) u143 143)⟩,(R u15 Z1556 15),Z2270,Z3211⟩⟩,⟨⟨⟨Z147,Z3663,Z147,Z147⟩,(R Z984 u91 91),Z1798,(R u128 Z2477 128)⟩,⟨⟨Z455,(R Z3938 u62 62),Z455,Z455⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u120 Z2686 120)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4048 u62 62),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2142 u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,(R (R Z1602 u79 79) u91 91),(R u101 Z2317 101),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4158 u62 62),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2367⟩,⟨⟨Z178,Z3816,Z178,Z178⟩,Z1029,(R (R Z1844 u44 44) u164 164),Z2590⟩,⟨⟨Z484,Z3984,Z484,Z484⟩,Z1196,(R u101 Z2000 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u15 Z621 15),Z4084,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u85 Z1490 85),Z2201,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1735,(R u15 Z2389 15)⟩,⟨⟨Z300,Z3901,Z300,Z300⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1878 37),Z2642⟩,⟨⟨Z505,Z4011,Z505,Z505⟩,(R u57 Z1242 57),Z2048,(R u120 Z2838 120)⟩,⟨⟨Z700,Z4102,Z700,Z700⟩,Z1536,Z2254,(R Z3129 u62 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,Z943,Z1770,Z2425⟩,⟨⟨Z404,Z3925,Z404,Z404⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u120 Z2674 120)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4035,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1325,(R u121 Z2093 121),(R u120 Z2908 120)⟩,⟨⟨(R u15 Z780 15),Z4119,(R u15 Z780 15),(R u15 Z780 15)⟩,(R u27 Z1560 27),(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z152,Z3670,Z152,Z152⟩,Z992,Z1808,Z2511⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,(R u21 Z1143 21),(R u37 Z1959 37),(R u120 Z2690 120)⟩,⟨⟨Z594,Z4067,Z594,Z594⟩,Z1433,Z2158,(R u121 Z2938 121)⟩,⟨⟨Z796,Z4138,Z796,Z796⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2329,(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4165 u62 62),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2372⟩,⟨⟨Z183,Z3821,Z183,Z183⟩,Z1038,Z1853,Z2594⟩,⟨⟨Z491,Z3991,Z491,Z491⟩,Z1213,Z2018,(R u120 Z2793 120)⟩,⟨⟨Z654,Z4088,Z654,Z654⟩,Z1501,Z2214,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,Z923,Z1752,Z2394⟩,⟨⟨Z336,Z3906,Z336,Z336⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),Z2646⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R u121 Z1268 121),(R u120 Z2053 120),Z2858⟩,⟨⟨Z723,Z4106,Z723,Z723⟩,Z1542,Z2259,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z953 27),Z1775,Z2437⟩,⟨⟨(R u1 Z417 1),Z3929,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u120 Z2678 120)⟩,⟨⟨Z547,Z4039,Z547,Z547⟩,Z1337,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨(R u15 Z784 15),Z4124,(R u15 Z784 15),(R u15 Z784 15)⟩,(R u27 (R u15 Z1565 15) 27),(R u37 Z2290 37),(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z158,Z3694,Z158,Z158⟩,(R (R Z1011 u28 28) u148 148),Z1813,Z2551⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,(R u85 Z1158 85),(R u37 Z1969 37),Z2700⟩,⟨⟨Z600,Z4071,Z600,Z600⟩,Z1437,Z2165,(R u121 Z2942 121)⟩,⟨⟨Z816,Z4142,Z816,Z816⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2340,(R u128 Z3309 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z822,Z4148,Z822,Z822⟩,(R u128 Z1648 128),(R Z2354 u62 62)⟩,⟨⟨Z163,Z3749,Z163,Z163⟩,Z1017,Z1825,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z475,Z3954,Z475,Z475⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z612,(R Z4077 u62 62),Z612,Z612⟩,(R Z1445 u91 91),Z2170,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3449,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,Z1724,Z2379⟩,⟨⟨Z188,Z3866,Z188,Z188⟩,(R u21 Z1046 21),Z1867,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z498,Z3998,Z498,Z498⟩,Z1220,(R Z2034 u56 56),Z2806⟩,⟨⟨Z671,Z4093,Z671,Z671⟩,Z1514,Z2220,Z3052⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,Z930,Z1757,(R u15 Z2402 15)⟩,⟨⟨(R Z378 u136 136),Z3915,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2655⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4021,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2059,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R (R u15 Z745 15) u143 143),(R Z4112 u62 62),(R (R u15 Z745 15) u143 143),(R (R u15 Z745 15) u143 143)⟩,Z1550,Z2265,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z139,Z3649,Z139,Z139⟩,Z969,Z1791,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z443 65),Z3934,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),Z2683⟩,⟨⟨Z567,Z4044,Z567,Z567⟩,(R u27 Z1358 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨Z789,Z4130,Z789,Z789⟩,(R u27 (R u15 Z1572 15) 27),(R u101 Z2311 101),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4153,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1653,Z2362⟩,⟨⟨Z175,Z3810,Z175,Z175⟩,Z1026,(R (R Z1840 u44 44) u164 164),Z2586⟩,⟨⟨Z479,(R Z3959 u62 62),Z479,Z479⟩,Z1187,(R u101 Z1997 101),Z2753⟩,⟨⟨Z616,Z4081,Z616,Z616⟩,(R u21 Z1461 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,Z1729,(R u15 Z2386 15)⟩,⟨⟨Z287,Z3896,Z287,Z287⟩,(R u21 Z1052 21),(R u37 Z1873 37),Z2630⟩,⟨⟨Z502,Z4004,Z502,Z502⟩,(R u120 Z1228 120),(R u120 Z2045 120),(R Z2829 u56 56)⟩,⟨⟨(R Z695 u142 142),(R Z4099 u62 62),(R Z695 u142 142),(R Z695 u142 142)⟩,Z1527,Z2251,Z3105⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3602,(R u1 Z102 1),(R u1 Z102 1)⟩,Z934,Z1762,Z2414⟩,⟨⟨Z401,Z3921,Z401,Z401⟩,(R u21 Z1079 21),(R u101 Z1901 101),Z2662⟩,⟨⟨(R u27 Z522 27),Z4029,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1316,(R u57 Z2074 57),(R u120 Z2901 120)⟩,⟨⟨(R (R u15 Z749 15) u143 143),Z4116,(R (R u15 Z749 15) u143 143),(R (R u15 Z749 15) u143 143)⟩,Z1557,Z2271,Z3231⟩⟩,⟨⟨⟨Z149,Z3665,Z149,Z149⟩,(R Z988 u91 91),Z1799,Z2483⟩,⟨⟨Z459,Z3939,Z459,Z459⟩,(R u21 Z1140 21),(R u101 Z1939 101),Z2687⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4049,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z793,Z4134,Z793,Z793⟩,(R (R Z1604 u79 79) u91 91),(R u101 Z2320 101),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4159 u62 62),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2368⟩,⟨⟨Z180,Z3817,Z180,Z180⟩,Z1031,Z1845,Z2591⟩,⟨⟨Z486,Z3987,Z486,Z486⟩,Z1199,Z2009,(R u120 Z2790 120)⟩,⟨⟨(R Z643 u5 5),Z4085,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1493 85),Z2202,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,Z1737,Z2390⟩,⟨⟨(R Z323 u5 5),Z3903,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1060 85),(R u37 Z1879 37),Z2643⟩,⟨⟨Z506,Z4012,Z506,Z506⟩,(R u57 Z1245 57),(R u120 Z2049 120),(R u120 Z2839 120)⟩,⟨⟨Z708,Z4103,Z708,Z708⟩,Z1537,Z2256,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z944 27),Z1771,(R Z2430 u79 79)⟩,⟨⟨Z405,Z3926,Z405,Z405⟩,(R u21 Z1085 21),(R u37 Z1907 37),Z2675⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4036,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1328,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨(R u15 Z781 15),Z4121,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u15 Z1561 15),(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z155,Z3689,Z155,Z155⟩,Z995,Z1809,(R u121 Z2516 121)⟩,⟨⟨Z465,Z3946,Z465,Z465⟩,(R u21 Z1144 21),(R u37 Z1960 37),(R u120 Z2691 120)⟩,⟨⟨Z596,Z4068,Z596,Z596⟩,Z1434,Z2160,(R u121 Z2939 121)⟩,⟨⟨Z797,(R Z4139 u62 62),Z797,Z797⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2330,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4166,Z883,Z883⟩,(R u101 (R u65 Z1703 65) 101),Z2373⟩,⟨⟨Z184,Z3823,Z184,Z184⟩,Z1039,Z1858,Z2601⟩,⟨⟨Z492,Z3992,Z492,Z492⟩,Z1214,Z2020,(R u120 Z2794 120)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4089,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1503,Z2215,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,Z1753,(R u15 Z2395 15)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3907,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1066 85),(R u101 Z1889 101),Z2647⟩,⟨⟨(R u15 Z513 15),Z4016,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u121 Z1271 121),(R u120 Z2054 120),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u15 Z731 15),Z4107,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1543,Z2260,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z954 27),Z1782,Z2439⟩,⟨⟨(R u1 Z420 1),Z3930,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u120 Z2679 120)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4040,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1338,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨(R u15 Z785 15),Z4125,(R u15 Z785 15),(R u15 Z785 15)⟩,(R u27 Z1566 27),(R u37 Z2291 37),Z3263⟩⟩,⟨⟨⟨Z159,Z3696,Z159,Z159⟩,(R (R Z1013 u28 28) u148 148),Z1814,Z2560⟩,⟨⟨Z471,Z3950,Z471,Z471⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z601,Z4072,Z601,Z601⟩,Z1440,Z2166,(R u121 Z2943 121)⟩,⟨⟨Z817,Z4143,Z817,Z817⟩,(R u128 Z1636 128),Z2342,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z823,Z4149,Z823,Z823⟩,(R u128 Z1650 128),Z2356⟩,⟨⟨Z164,Z3756,Z164,Z164⟩,Z1018,Z1831,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z476,Z3955,Z476,Z476⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z613,Z4078,Z613,Z613⟩,(R u21 Z1449 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,Z898,Z1726,Z2382⟩,⟨⟨Z190,Z3868,Z190,Z190⟩,(R u21 Z1048 21),Z1868,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z499,Z4000,Z499,Z499⟩,Z1225,(R Z2035 u56 56),Z2823⟩,⟨⟨Z684,Z4094,Z684,Z684⟩,Z1517,Z2221,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,(R u1 Z92 1),(R u1 Z92 1)⟩,Z931,Z1758,Z2409⟩,⟨⟨(R Z379 u136 136),(R Z3916 u62 62),(R Z379 u136 136),(R Z379 u136 136)⟩,Z1076,(R u101 Z1895 101),Z2656⟩,⟨⟨(R u15 Z519 15),Z4024,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2064,(R u120 Z2895 120)⟩,⟨⟨(R (R u15 Z746 15) u143 143),Z4113,(R (R u15 Z746 15) u143 143),(R (R u15 Z746 15) u143 143)⟩,Z1553,Z2267,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,Z972,Z1796,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z446 65),Z3935,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u120 Z2684 120)⟩,⟨⟨Z570,Z4045,Z570,Z570⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨Z790,(R Z4131 u62 62),Z790,Z790⟩,(R u15 Z1573 15),(R u101 Z2313 101),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4156,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1659,Z2365⟩,⟨⟨Z176,Z3811,Z176,Z176⟩,Z1027,(R (R Z1842 u44 44) u164 164),Z2588⟩,⟨⟨Z480,Z3960,Z480,Z480⟩,Z1190,(R u101 Z1998 101),Z2772⟩,⟨⟨Z617,Z4082,Z617,Z617⟩,(R Z1470 u157 157),(R (R Z2196 u59 59) u171 171),(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1732,Z2387⟩,⟨⟨Z288,Z3899,Z288,Z288⟩,(R u21 Z1053 21),(R u37 Z1874 37),Z2639⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,Z1235,Z2046,(R Z2830 u56 56)⟩,⟨⟨Z698,(R Z4100 u62 62),Z698,Z698⟩,Z1532,Z2252,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,Z1763,Z2416⟩,⟨⟨Z402,Z3922,Z402,Z402⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),Z2663⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R Z4032 u62 62),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1319,(R u57 Z2076 57),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,(R u27 Z1558 27),Z2274,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z150,Z3666,Z150,Z150⟩,Z989,Z1800,Z2488⟩,⟨⟨Z460,Z3942,Z460,Z460⟩,(R u21 Z1141 21),(R u101 Z1941 101),Z2688⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4065,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1431,Z2148,(R u121 Z2936 121)⟩,⟨⟨Z794,Z4135,Z794,Z794⟩,Z1606,(R u101 Z2322 101),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4160,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2370⟩,⟨⟨Z181,Z3818,Z181,Z181⟩,Z1036,Z1846,Z2592⟩,⟨⟨Z488,Z3988,Z488,Z488⟩,(R Z1205 u56 56),Z2011,(R u120 Z2791 120)⟩,⟨⟨Z650,Z4086,Z650,Z650⟩,Z1496,Z2205,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,Z920,Z1749,(R u15 Z2391 15)⟩,⟨⟨Z332,Z3904,Z332,Z332⟩,(R u85 Z1061 85),(R u37 Z1880 37),Z2644⟩,⟨⟨Z509,(R Z4013 u62 62),Z509,Z509⟩,(R u57 (R u27 Z1248 27) 57),(R u120 Z2051 120),(R u120 Z2840 120)⟩,⟨⟨Z720,Z4104,Z720,Z720⟩,Z1538,Z2257,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z945 27),Z1773,(R Z2432 u79 79)⟩,⟨⟨Z406,Z3927,Z406,Z406⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2676⟩,⟨⟨(R u27 Z532 27),Z4037,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1335,(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨(R u15 Z782 15),(R Z4122 u62 62),(R u15 Z782 15),(R u15 Z782 15)⟩,Z1562,(R u37 Z2284 37),(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨Z156,Z3690,Z156,Z156⟩,Z1001,Z1810,Z2537⟩,⟨⟨Z466,Z3947,Z466,Z466⟩,(R Z1154 u151 151),(R u37 Z1961 37),(R u120 Z2692 120)⟩,⟨⟨Z597,Z4069,Z597,Z597⟩,Z1435,Z2161,(R u121 Z2940 121)⟩,⟨⟨Z814,Z4140,Z814,Z814⟩,(R (R Z1630 u64 64) u160 160),Z2333,(R u128 (R u120 Z3307 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,(R Z4167 u62 62),Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),Z2374⟩,⟨⟨Z185,Z3824,Z185,Z185⟩,Z1040,Z1859,Z2610⟩,⟨⟨Z495,Z3994,Z495,Z495⟩,(R u120 Z1215 120),Z2022,Z2797⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4090,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1506,Z2217,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,Z925,Z1754,(R u15 Z2398 15)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3909,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1068 85),(R u101 Z1890 101),Z2649⟩,⟨⟨(R u27 Z515 27),Z4017,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u121 Z1280 121),Z2055,(R u120 Z2889 120)⟩,⟨⟨(R u15 Z734 15),Z4108,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1544,Z2262,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u27 Z956 27),Z1785,Z2444⟩,⟨⟨(R u65 Z434 65),Z3931,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1110 85),(R u37 Z1914 37),(R u120 Z2680 120)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4041,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1339,Z2117,(R u57 Z2928 57)⟩,⟨⟨(R u15 Z786 15),Z4126,(R u15 Z786 15),(R u15 Z786 15)⟩,(R u15 Z1569 15),(R u101 Z2304 101),(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z160,Z3745,Z160,Z160⟩,(R (R Z1014 u28 28) u148 148),Z1817,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z604,Z4073,Z604,Z604⟩,(R Z1441 u91 91),Z2167,(R u121 Z2944 121)⟩,⟨⟨Z818,Z4145,Z818,Z818⟩,(R u128 Z1641 128),Z2344,(R u128 Z3313 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
