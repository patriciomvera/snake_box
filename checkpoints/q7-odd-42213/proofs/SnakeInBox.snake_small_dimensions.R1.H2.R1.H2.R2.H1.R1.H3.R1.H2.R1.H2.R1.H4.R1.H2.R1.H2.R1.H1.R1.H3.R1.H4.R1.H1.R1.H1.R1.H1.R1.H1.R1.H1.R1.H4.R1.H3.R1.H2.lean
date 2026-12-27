import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2543418 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738221977645) (lf 123710025195735) (lf 3539287)) (node (lf 46732801122323) (lf 125907840311429) (lf 16712016041) (lf 126454038577176)) (node (lf 4362280977) (lf 14966989007) (lf 2023651) (lf 13087801408)) (node (lf 3288719399) (lf 9076798001593970114710) (lf 1148553160883421374) (lf 3288719399))) (node (node (lf 13221601413) (lf 139100905971885) (lf 123709958062288) (lf 3244397)) (node (lf 117110136348821) (lf 127008023060679) (lf 15906676941) (lf 11274616867)) (node (lf 55528894341157) (lf 14027432137) (lf 17114800375) (lf 15033172035)) (node (lf 106114751766673) (lf 123709622395033) (lf 3473689) (lf 106114751766673))) (node (node (lf 40134925950983) (lf 17114341567) (lf 9003074083391570215076) (lf 3506557)) (node (lf 14429659287) (lf 119311039013061) (lf 16040911055) (lf 15033720928)) (node (lf 1384489) (lf 14295916691) (lf 8389615675) (lf 117661971955796)) (node (lf 1387141674136010772) (lf 53332555817045) (lf 3375413) (lf 1387141674136010772))) (node (node (lf 918828891648401540) (lf 1728707) (lf 57731273498665) (lf 9664552976)) (node (lf 990878240020267148) (lf 6241787981) (lf 1071986469257216176) (lf 109962437656616)) (node (lf 1532079) (lf 9002984002601856041108) (lf 139104664527037) (lf 15772450916)) (node (lf 2039977) (lf 123709890928797) (lf 3244363) (lf 2039977)))) (node (node (node (lf 1597573) (lf 68723839311901) (lf 140202833862863) (lf 3514795)) (node (lf 46732801155093) (lf 8412634141899923931268) (lf 909419) (lf 138548666662936)) (node (lf 319523) (lf 16040845519) (lf 2056371) (lf 123158187999296)) (node (lf 16040452263) (lf 123709622509769) (lf 3227907) (lf 16040452263))) (node (node (lf 7231862348606289805445) (lf 9298023808194401697964) (lf 15504023779) (lf 3342703)) (node (lf 7822230218758660702340) (lf 127008023044231) (lf 15906480301) (lf 12885426211)) (node (lf 125906229436549) (lf 15101206729) (lf 17114783975) (lf 1597547)) (node (lf 7084346957107568115856) (lf 9150593986187843240088) (lf 3227943) (lf 7084346957107568115856))) (node (node (lf 40134926016521) (lf 1144019871287689390) (lf 13208337187768711561254) (lf 3408255)) (node (lf 1253401) (lf 8560262142083443753096) (lf 16040714415) (lf 15436374118)) (node (lf 10920940888539839889416) (lf 8043744303020015894674) (lf 16980598971) (lf 16644735060)) (node (lf 9002857884217955877012) (lf 68725987057749) (lf 3506485) (lf 9002857884217955877012))) (node (node (lf 113261375774854) (lf 55530505183301) (lf 136904835916005) (lf 10200834072)) (node (lf 778263) (lf 14027432133) (lf 1007699) (lf 16644374568)) (node (lf 7315267629) (lf 1540282755446358086) (lf 1139548160517701820) (lf 2031723)) (node (lf 12819341499) (lf 139103053717709) (lf 3342673) (lf 12819341499)))) (node (node (node (lf 1335443) (lf 106115557187741) (lf 1144036915530088654) (lf 3506533)) (node (lf 86321931657363) (lf 56630151028807) (lf 1925347) (lf 98966515908636)) (node (lf 1368227) (lf 53331750412361) (lf 16712114405) (lf 15772155968)) (node (lf 1450033) (lf 136903762043033) (lf 3350935) (lf 1450033))) (node (node (lf 4765048839) (lf 4362592315) (lf 13134568226422340206628) (lf 3252619)) (node (lf 47830433718291) (lf 1646665) (lf 9298226494919463764140) (lf 1597603)) (node (lf 1368103) (lf 1728595) (lf 2023655) (lf 17047249022)) (node (lf 12148170899) (lf 6376087635) (lf 3457321) (lf 12148170899))) (node (node (lf 110510650499205) (lf 12953575613) (lf 131407143297191) (lf 83572547584016)) (node (lf 14563877013) (lf 1695949) (lf 9372022478413690945710) (lf 2031651)) (node (lf 385069) (lf 1531274456545771540) (lf 2072701) (lf 15772336214)) (node (lf 1107989973884518550) (lf 123709890978005) (lf 3522881) (lf 1107989973884518550))) (node (node (lf 936845489248239752) (lf 55531042086981) (lf 136904835915977) (lf 105563317338136)) (node (lf 532505) (lf 13758931085) (lf 679987) (lf 109963242962996)) (node (lf 15906250925) (lf 122610110881991) (lf 1720444884832075870) (lf 17047683198)) (node (lf 12819325083) (lf 9298154428528259072156) (lf 3473749) (lf 12819325083)))) (node (node (node (lf 10000343173) (lf 139101174472885) (lf 1013431976714764496) (lf 3424615)) (node (lf 86321931657349) (lf 56630687883271) (lf 68726792429613) (lf 116558702215196)) (node (lf 29140078370853) (lf 14027448521) (lf 16980549813) (lf 13422362691)) (node (lf 11215908654132681342992) (lf 136903762026697) (lf 3383707) (lf 11215908654132681342992))) (node (node (lf 13355901063) (lf 8523358271) (lf 9003074085041039229124) (lf 3375485)) (node (lf 5838659603) (lf 12101532526851584983048) (lf 61029808201775) (lf 14228414548)) (node (lf 15503532199) (lf 6107619411) (lf 1121531563521933528) (lf 126457259802696)) (node (lf 1387141674136125476) (lf 14967070875) (lf 3244331) (lf 1387141674136125476))) (node (node (lf 7379454317793767399556) (lf 565315) (lf 9076870068535266164902) (lf 9664225296)) (node (lf 102265051635858) (lf 1794255) (lf 15906709713) (lf 17046683683)) (node (lf 1417379) (lf 121510599237829) (lf 14020088513050138345532) (lf 126458870415456)) (node (lf 1581225) (lf 121510733455517) (lf 3408201) (lf 1581225))) (node (node (lf 14161240211) (lf 125908377215173) (lf 15638241449) (lf 116558433779736)) (node (lf 1946361873) (lf 1695823) (lf 2007267) (lf 16644472884)) (node (lf 15906349229) (lf 8191327264458147414166) (lf 1148555360443678942) (lf 15906349229)) (node (lf 9224227824150620029082) (lf 6376087639) (lf 3408215) (lf 9224227824150620029082))))) (node (node (node (node (lf 1106053) (lf 35738221977629) (lf 140202833862875) (lf 3277149)) (node (lf 29139004497941) (lf 125908377182341) (lf 136904835670185) (lf 10201423896)) (node (lf 6510092313) (lf 14966972615) (lf 2023635) (lf 109964048269376)) (node (lf 91277957943850287122137102) (lf 123709622509781) (lf 3162371) (lf 91277957943850287122137102))) (node (node (lf 11074183301) (lf 139100905971869) (lf 123709823844560) (lf 3342701)) (node (lf 117110136283269) (lf 118210990497927) (lf 15906676909) (lf 11275624488)) (node (lf 55528894275589) (lf 15101206733) (lf 16712130791) (lf 15033983072)) (node (lf 12953460909) (lf 136904298930329) (lf 3490073) (lf 12953460909))) (node (node (lf 40133852209157) (lf 140200686117039) (lf 9003074085041038983332) (lf 3539325)) (node (lf 14429642899) (lf 8560262142083443769540) (lf 16040911023) (lf 15301640227)) (node (lf 22542605918217) (lf 14698602707) (lf 8523833403) (lf 123159530176596)) (node (lf 12685058213) (lf 68725718605909) (lf 3391797) (lf 12685058213))) (node (node (lf 918828892453732493) (lf 1859779) (lf 57731273269289) (lf 16644177936)) (node (lf 990895282651873428) (lf 6241755205) (lf 130857723101360) (lf 116559507521576)) (node (lf 1532067) (lf 9003002017000365523092) (lf 1139548161054703836) (lf 16644866148)) (node (lf 2039961) (lf 139103322218701) (lf 3260747) (lf 2039961)))) (node (node (node (lf 1204359) (lf 33538661785629) (lf 1008928926708973774) (lf 3375461)) (node (lf 46732801187861) (lf 8412670172895966150788) (lf 876643) (lf 139648178307096)) (node (lf 417827) (lf 14966972559) (lf 1859795) (lf 125357211287616)) (node (lf 16040583343) (lf 136904298930391) (lf 3252619) (lf 16040583343))) (node (node (lf 1105927) (lf 9298023808194401697948) (lf 8634112179769926238370) (lf 3482023)) (node (lf 7822230220957885309060) (lf 7896134315035445444742) (lf 139104127590605) (lf 12886237248)) (node (lf 6641602578041397330052) (lf 123709085524113) (lf 17114783959) (lf 2031683)) (node (lf 3959857203) (lf 9150562459341049888920) (lf 3309863) (lf 3959857203))) (node (node (lf 40134926082057) (lf 1581121) (lf 13208364209916567142438) (lf 3441023)) (node (lf 1677910025) (lf 647245) (lf 140203773452495) (lf 876579)) (node (lf 10920940892388331913224) (lf 1744981) (lf 17114816731) (lf 139652204838996)) (node (lf 1564839) (lf 68725718556749) (lf 3522869) (lf 1564839))) (node (node (lf 936828446616682632) (lf 55531042054213) (lf 128108608659657) (lf 10939990040)) (node (lf 237593) (lf 15906513101) (lf 1007667) (lf 139649252048936)) (node (lf 7315365933) (lf 1540282755446358038) (lf 9335178535360133824700) (lf 2031851)) (node (lf 12685107379) (lf 121510330736797) (lf 3375445) (lf 12685107379)))) (node (node (node (lf 1597587) (lf 139101174472891) (lf 1843297) (lf 3539301)) (node (lf 117108257235091) (lf 56630687899719) (lf 2056427) (lf 105563585773596)) (node (lf 1466531) (lf 53331750395977) (lf 16712114389) (lf 16644571200)) (node (lf 35737416622121) (lf 123709622493385) (lf 3449251) (lf 35737416622121))) (node (node (lf 9597689991) (lf 69823350956091) (lf 13134550210374361710628) (lf 3449251)) (node (lf 1677910023) (lf 40136939708425) (lf 1957999) (lf 13422362659)) (node (lf 56628003282983) (lf 5839167571) (lf 2023639) (lf 117661166649416)) (node (lf 1532083) (lf 14967087323) (lf 3506473) (lf 1532083))) (node (node (lf 110511187435657) (lf 12953559217) (lf 9076870068535266394310) (lf 9663963152)) (node (lf 972861642219094152) (lf 1679555) (lf 16040960233) (lf 2031779)) (node (lf 368675) (lf 1531270608053633044) (lf 68727732019293) (lf 16644751446)) (node (lf 1581237) (lf 139103322218715) (lf 3547567) (lf 1581237))) (node (node (lf 10134659219) (lf 55531042021381) (lf 136904835915945) (lf 10201096216)) (node (lf 794649) (lf 15906611405) (lf 1666398938913718322) (lf 116560312827956)) (node (lf 12684992677) (lf 122610110881943) (lf 1720444884831944766) (lf 139654889193596)) (node (lf 16845889723) (lf 1826911) (lf 3490133) (lf 16845889723)))) (node (node (node (lf 11074084997) (lf 106115557073053) (lf 1013431976714764496) (lf 3457383)) (node (lf 117108525703317) (lf 98531217821735768159698950) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 55528357437477) (lf 15101206735) (lf 16443547861) (lf 13423370312)) (node (lf 106114751783057) (lf 119311307448473) (lf 3178773) (lf 106114751783057))) (node (node (lf 13356032135) (lf 12953575611) (lf 9003074085041039229092) (lf 3391869)) (node (lf 5838659591) (lf 12101532530700077023240) (lf 13503516619794991923246) (lf 14362001443)) (node (lf 11745419399) (lf 5839151123) (lf 2056315) (lf 13422649416)) (node (lf 1387141674136125460) (lf 14698569883) (lf 3309867) (lf 1387141674136125460))) (node (node (lf 86321394720901) (lf 581699) (lf 9076870067985174806694) (lf 13087408144)) (node (lf 119859250946194) (lf 1925327) (lf 15906709681) (lf 17046986878)) (node (lf 1532077) (lf 9003002018649834406084) (lf 139105067180221) (lf 15033262176)) (node (lf 1581209) (lf 139103053766813) (lf 3457353) (lf 1581209))) (node (node (lf 7748434236364146507923) (lf 117111478853765) (lf 136904835899593) (lf 117657945423896)) (node (lf 4362313753) (lf 5436465223) (lf 2007251) (lf 138550545711156)) (node (lf 15906218125) (lf 9076798002144061571222) (lf 1148555360443678910) (lf 15906218125)) (node (lf 1548349) (lf 69825364418639) (lf 3424599) (lf 1548349))))) (node (node (node (node (lf 1204357) (lf 68723839311925) (lf 123710025162959) (lf 3342685)) (node (lf 46731190542357) (lf 8412670172896167502018) (lf 9150634525732254580904) (lf 15771828248)) (node (lf 6510092305) (lf 16040714439) (lf 2056419) (lf 116561118134336)) (node (lf 11879702695) (lf 119311441764553) (lf 3187075) (lf 11879702695))) (node (node (lf 13221666949) (lf 139100905906333) (lf 1859683) (lf 3244399)) (node (lf 6641530511650192507012) (lf 127007083520135) (lf 16980484301) (lf 12080021539)) (node (lf 125906229502117) (lf 123709085556881) (lf 16712130775) (lf 15302418532)) (node (lf 11879686289) (lf 136903761928345) (lf 3522841) (lf 11879686289))) (node (node (lf 40134925950981) (lf 17114325179) (lf 1892455) (lf 3359103)) (node (lf 14429642887) (lf 7969930299079227113608) (lf 17114718415) (lf 15302156388)) (node (lf 10920688686960707141640) (lf 14430134419) (lf 17114833147) (lf 125358553464916)) (node (lf 12685058197) (lf 68725718605853) (lf 3424565) (lf 12685058197))) (node (node (lf 5301985295) (lf 1613893) (lf 57731139051561) (lf 139647641436176)) (node (lf 990895282651824268) (lf 7315497029) (lf 130857454665904) (lf 117659019165736)) (node (lf 1053944579064430754) (lf 9003002018649834291348) (lf 1139548161054703804) (lf 139653278580836)) (node (lf 1116998272785121432) (lf 123709890863261) (lf 3293515) (lf 1116998272785121432)))) (node (node (node (lf 1335431) (lf 68723570810925) (lf 1144037465621479638) (lf 3391845)) (node (lf 46732801122309) (lf 1630279) (lf 1941739) (lf 10469269532)) (node (lf 811043) (lf 16040714383) (lf 9224480056518695862450) (lf 126456722931776)) (node (lf 16040452239) (lf 123709622509721) (lf 3293443) (lf 16040452239))) (node (node (lf 4764803079) (lf 9298023808193998979228) (lf 1876069) (lf 3359091)) (node (lf 1237015) (lf 8486430125394151096454) (lf 139104127590573) (lf 548899)) (node (lf 8412526040113757855906) (lf 14027399313) (lf 2089207) (lf 2031811)) (node (lf 3557187603) (lf 6376104027) (lf 3375401) (lf 3557187603))) (node (node (lf 84122371432583) (lf 4362592317) (lf 128108608413863) (lf 3506559)) (node (lf 1261021641035644936) (lf 745551) (lf 140203773452463) (lf 1335403)) (node (lf 11879653541) (lf 51132995510293) (lf 17114816699) (lf 123159664394326)) (node (lf 1564823) (lf 68725718556701) (lf 3375425) (lf 1564823))) (node (node (lf 7674638247921714299016) (lf 46734143692805) (lf 16712016103) (lf 92369177608216)) (node (lf 532509) (lf 14832738501) (lf 811091) (lf 105565196386356)) (node (lf 11879686309) (lf 1540278906820018198) (lf 1139544861982818492) (lf 17047576702)) (node (lf 12685107355) (lf 139103053717661) (lf 3391829) (lf 12685107355)))) (node (node (node (lf 873787397950718084) (lf 139100906021045) (lf 123710025179345) (lf 3359079)) (node (lf 117108525670547) (lf 47833655336967) (lf 1941613) (lf 13087506460)) (node (lf 1859747) (lf 12396644407632502292496) (lf 16980549861) (lf 138551351017536)) (node (lf 35737416605737) (lf 136904298930389) (lf 3514795) (lf 35737416605737))) (node (node (lf 13355786375) (lf 4362592303) (lf 13134568226422339960868) (lf 3187075)) (node (lf 5838675991) (lf 12101532530700077023300) (lf 69826438291535) (lf 13423108168)) (node (lf 56627600613383) (lf 6107603027) (lf 16712130777) (lf 123158724870216)) (node (lf 1482805) (lf 14832853203) (lf 3522857) (lf 1482805))) (node (node (lf 7379454317793297612932) (lf 106115624304816) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 120409073885339) (lf 1794253) (lf 16040960209) (lf 16912449571)) (node (lf 10994736881380318609442) (lf 12544200348022960848916) (lf 1711436586065690684) (lf 139652339056726)) (node (lf 1482905) (lf 123709890977949) (lf 3342663) (lf 1482905))) (node (node (lf 10403111059) (lf 117111747322053) (lf 16712016101) (lf 13087473688)) (node (lf 532497) (lf 15906480269) (lf 2023669) (lf 123157382692916)) (node (lf 11611185293) (lf 122609976533143) (lf 1720444884026638398) (lf 11611185293)) (node (lf 12550824091) (lf 69825498701911) (lf 3539285) (lf 12550824091)))) (node (node (node (lf 13221568645) (lf 139101174472877) (lf 123709958095064) (lf 3539303)) (node (lf 117108257235077) (lf 118211393167559) (lf 13429788191944845393964) (lf 125354795368476)) (node (lf 29139809902597) (lf 123709085573265) (lf 16443547829) (lf 14228676692)) (node (lf 12953460911) (lf 136903762026649) (lf 3375385) (lf 12953460911))) (node (node (lf 1122313) (lf 140200686117051) (lf 8707908163813707907236) (lf 3416479)) (node (lf 10268893331) (lf 12101532530700077006856) (lf 13503584176538449985582) (lf 14362632278)) (node (lf 15503581351) (lf 14430150867) (lf 8523849851) (lf 16644636744)) (node (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3440943) (lf 1387137825643986964))) (node (node (lf 95118293082253) (lf 1614019) (lf 1908841) (lf 109960827043856)) (node (lf 1286173) (lf 1794243) (lf 130857723298000) (lf 105564391079976)) (node (lf 1925293) (lf 8117540287063797563540) (lf 139105067049149) (lf 16644833376)) (node (lf 2040001) (lf 123709890928845) (lf 3490121) (lf 2040001))) (node (node (lf 1220629) (lf 125907571875973) (lf 136904835899561) (lf 123155503644696)) (node (lf 6509797401) (lf 7449747535) (lf 2007219) (lf 139650057355316)) (node (lf 8707709976289488437388) (lf 9076770979996205891734) (lf 1148555360443547838) (lf 8707709976289488437388)) (node (lf 35738222026805) (lf 6376054863) (lf 3473751) (lf 35738222026805))))) (node (node (node (node (lf 1335429) (lf 68723839311917) (lf 140202833862871) (lf 3318163)) (node (lf 29138736029701) (lf 7822338331541218279556) (lf 893035) (lf 16644243480)) (node (lf 303139) (lf 13893165199) (lf 2056403) (lf 117660629778496)) (node (lf 16040468655) (lf 136903762043093) (lf 3195139) (lf 16040468655))) (node (node (lf 13221798021) (lf 7084401006900703232156) (lf 6913040483) (lf 3285391)) (node (lf 7822230220957885309074) (lf 127008023109831) (lf 16980484269) (lf 12080930868)) (node (lf 125905692565637) (lf 14027432081) (lf 2040055) (lf 15436636262)) (node (lf 12953460881) (lf 8265118743802991411352) (lf 3211559) (lf 12953460881))) (node (node (lf 22541666230281) (lf 17114325167) (lf 13208364209916567371846) (lf 3383707)) (node (lf 963853893275631750) (lf 8560262142083443769480) (lf 17114718383) (lf 15435874339)) (node (lf 10920940892388331929636) (lf 14698569875) (lf 16980599003) (lf 15772319828)) (node (lf 12148056213) (lf 53332555767885) (lf 3473717) (lf 12148056213))) (node (node (lf 96216999387271) (lf 46734412161093) (lf 15638257893) (lf 85772107743256)) (node (lf 516119) (lf 7315628109) (lf 129757943038128) (lf 123156577386536)) (node (lf 1417261) (lf 1761367) (lf 1139548161054572732) (lf 16644882534)) (node (lf 1531963) (lf 139103322218653) (lf 3342667) (lf 1531963)))) (node (node (node (lf 1597575) (lf 68723570810909) (lf 1144037465621446862) (lf 3457381)) (node (lf 83418980732527781374738436) (lf 47834058006599) (lf 1958123) (lf 10940022812)) (node (lf 1351843) (lf 1712209) (lf 16980582645) (lf 12885778496)) (node (lf 8781505959783715618958) (lf 136903762043081) (lf 3326211) (lf 8781505959783715618958))) (node (node (lf 4764917767) (lf 1564735) (lf 13134568226422340206660) (lf 3391859)) (node (lf 1677910035) (lf 8486466157489704943750) (lf 130307497500845) (lf 1335363)) (node (lf 8412490009117514285188) (lf 15101206673) (lf 16577781975) (lf 16913031292)) (node (lf 1482931) (lf 6241869907) (lf 3408169) (lf 1482931))) (node (node (lf 84122371432581) (lf 1441187619047702576) (lf 127008828350631) (lf 3539327)) (node (lf 10268876937) (lf 12175328519692063703106) (lf 131407143362735) (lf 1925283)) (node (lf 15637749925) (lf 1531274456545771588) (lf 16846119099) (lf 125358687682646)) (node (lf 1368215) (lf 105181121531399715726917660) (lf 3408193) (lf 1368215))) (node (node (lf 936845489248256140) (lf 55530236715013) (lf 15638257865) (lf 98966247473176)) (node (lf 204817) (lf 15906480325) (lf 811059) (lf 13087703092)) (node (lf 12685025453) (lf 1540282755446259734) (lf 2089087) (lf 16913465468)) (node (lf 16845873339) (lf 139103053652125) (lf 3424597) (lf 16845873339)))) (node (node (node (lf 1089541) (lf 139100906021021) (lf 123709890961617) (lf 3408231)) (node (lf 117110136283283) (lf 56630687948871) (lf 68726792429645) (lf 109961632350236)) (node (lf 1351717) (lf 123709085573321) (lf 16980549845) (lf 139650862661696)) (node (lf 35737416572945) (lf 123709622493337) (lf 3547567) (lf 35737416572945))) (node (node (lf 11208417415) (lf 69823350956079) (lf 130307497435301) (lf 3219847)) (node (lf 47830433718279) (lf 12101424440460528091144) (lf 69826438291503) (lf 14227767331)) (node (lf 10847144907794593103878) (lf 5704933395) (lf 16712114393) (lf 125357748158536)) (node (lf 29140480991253) (lf 14967070931) (lf 3162411) (lf 29140480991253))) (node (node (lf 7379454317793767399558) (lf 1597507) (lf 9076843046387410583718) (lf 105562780467216)) (node (lf 120409073868947) (lf 1695939) (lf 16040960177) (lf 16912769148)) (node (lf 1433773) (lf 1531274456545656852) (lf 1711436586065559612) (lf 125359358771296)) (node (lf 2039989) (lf 139103053766869) (lf 3375433) (lf 2039989))) (node (node (lf 12013756563) (lf 125907840344261) (lf 15638241481) (lf 109961363914776)) (node (lf 794689) (lf 8707854109071898083468) (lf 2056437) (lf 125356405981236)) (node (lf 15906218149) (lf 9076798002144061571270) (lf 14093884496544365527102) (lf 15906218149)) (node (lf 16845856923) (lf 6510338135) (lf 3359063) (lf 16845856923)))) (node (node (node (lf 11074117765) (lf 139101174472861) (lf 123709958095056) (lf 3178861)) (node (lf 117108525670533) (lf 127007486189767) (lf 16980484325) (lf 16644276252)) (node (lf 55528894308389) (lf 123709085556937) (lf 16443416757) (lf 14362894422)) (node (lf 11879702673) (lf 136904298930377) (lf 3408153) (lf 11879702673))) (node (node (lf 22541666164743) (lf 12953575599) (lf 9003056068993060733092) (lf 3441021)) (node (lf 10268893319) (lf 119311039013063) (lf 17114718439) (lf 15033172003)) (node (lf 15503515783) (lf 14698586323) (lf 8389615707) (lf 139651399532616)) (node (lf 11363464594523139899412) (lf 1810525) (lf 3178801) (lf 11363464594523139899412))) (node (node (lf 112710479126669) (lf 1630403) (lf 57731273498697) (lf 123154966773776)) (node (lf 846763051944411276) (lf 1053962173398220994) (lf 130857723297968) (lf 13087604776)) (node (lf 1433763) (lf 9003002018649834406036) (lf 139104664527069) (lf 139653010145376)) (node (lf 1384601) (lf 139103322218709) (lf 3162443) (lf 1384601))) (node (node (lf 29138736029715) (lf 125908377247941) (lf 16712016073) (lf 125354526933016)) (node (lf 6510092317) (lf 14027448519) (lf 2056439) (lf 12885450816)) (node (lf 1433647) (lf 9076798002144061472918) (lf 1148555359906676926) (lf 1433647)) (node (lf 68723570860085) (lf 8523604055) (lf 3490135) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a3bac29306d1 0x14f42b9477787da 0x1dee199836a8ef3 0x8f611e824302c9) (w 0x18323bec4e90ae5 0xbc4030460d8c7a 0x15b427b85688eff 0x15b632385f68ad3)) (q (w 0xae41b785d78bae 0x18ea3c0c29308c6 0x13e4221463b8c7a 0x94144443d887a) (w 0x158c1ad835f093e 0x110e19f85170a8e 0x38407281ed01b5 0x1e162b6859c8f07))) (q (q (w 0xd723c3c4f106d5 0xd7a1aec36509f6 0xd9628b85630a0e 0x1e2628b85450ac5) (w 0xdea3c5c33306a1 0x191c322478d8a56 0x155c2b986390c8b 0xdfa3c7c53d07fe)) (q (w 0xd821bcc3790a06 0x6ea1bfc0a304f6 0xe8c39a47918106 0xe8439e4793874a) (w 0x19f23c9c7930eba 0x1e4c3438677073e 0x1e5e2a285668f2b 0x1e662fb86470bd5)))) (q (q (q (w 0x13ca3cdc3290831 0x14e2316c5990c5a 0x18ac2fe479d8a26 0x12fc2bd479f8c36) (w 0x1e8e31e85ec8f43 0xdf23d2c49f0871 0x18cc2f747a78542 0x1eae13a835a8f53)) (q (w 0xd723d6c5450ac9 0xca421147af84ea 0x1ece24f85688f63 0x1ed628785170e91) (w 0xb3c2dd86070bc9 0x143c37c45e582aa 0x8642b347b78a32 0x13bc21947b98a32))) (q (q (w 0x88c28c85668f77 0x1efe2a481648f7b 0x1f061f6851706bd 0x523e1c63d0b85) (w 0x15a2396c6d30e5a 0x17223e2c3ef094a 0x6f43e3c5f30c12 0x17c23e5c3530f93)) (q (w 0xd4c3e6c60f0c56 0x14c422c47cf8866 0x91612281648fa3 0x15a23e9c6090be5) (w 0x191c30a47d5892a 0xef23ecc60b0faf 0x13c41a947db8a8e 0x16ee2dd81548fbb))))) (q (q (q (q (w 0x13423efc3e70f79 0x2f400a47e1860a 0xb223f1c731017e 0x75c33747e5807a) (w 0x78c33c47e783c6 0x170c31e85ae8fd3 0x1fb613c843e8fd7 0x14e23f7c54f0a19)) (q (w 0x1fce28987f18732 0x14e23fac4f10375 0x18cc2fd47f78a46 0x15e23fdc64b0ff3) (w 0x77433847fd8a8a 0x1942400c0f70fff 0x18c42c448038092 0x592402c0010b72))) (q (q (w 0xda210ac2150442 0x18f42ec422187ea 0x8940b245ed8bda 0x47c2194217842e) (w 0x163e2c8858e900f 0x143203dc1b100f5 0x18242ff41b18366 0x17fe08f81468b23)) (q (w 0x192c2ab824d0ef1 0x17ec2cc85930c72 0x14f419983690bee 0xc3c272424d8792) (w 0x17ee29e85568b33 0x202608f84650865 0x202e385826b0e05 0xb7a406c4a10871)))) (q (q (q (w 0x139426f82ff0952 0x5c426e480f84be 0x13dc29c481189ca 0xdc62c0857b06e2) (w 0x204e28983870a71 0x205626e88110961 0x59240bc2bf1021 0x18242ee48198a9a)) (q (w 0x169240dc5b30bbb 0x77438245a58b2e 0x207e0798800903b 0x1a42410c26b069d) (w 0x1ea431f4085810a 0x155c27483509047 0x164c2ca863f0be6 0x22cac5c50b92))) (q (q (w 0xd422c4c58b0b12 0x18fc27885930bde 0x162e2ca85570376 0x1c1a2c9c5110871) (w 0xc3c26e45c583ba 0x209623282b88bdf 0x20923f7c3430fdd 0x8142c548258096)) (q (w 0x165c2da48278112 0x165e2cb85ca8b6b 0x6ea2e5c80502a9 0x201627585958b2a) (w 0x209e41382050112 0xb3a2dcc5b902a9 0x18f42cf45e18bc2 0x18342ec48298b86)))))) (q (q (q (q (q (w 0x6e00d80549057 0x176a02ac0890379 0x22404245db8c56 0x17b62f68352810b) (w 0x15ca416c4ad0875 0x160c000482f89d6 0x77438a45838b0a 0x16c631585b08b0b)) (q (w 0x152126c3f50499 0x124c40c47158b2e 0x41c08580549033 0x20ce2a2857a9063) (w 0x52241ac283087d 0x1ba41bc11f08ca 0x13ac2ab483980ba 0x20f6141835c9077))) (q (q (w 0x20da41fc04b106d 0x206e02588251036 0x209630486110869 0x16b240fc1e3103d) (w 0xfb41af48418c8e 0x83c04585949087 0x7dc0fa850c8b2b 0x21160f6822883ef)) (q (w 0x8ae115815b0459 0xaaa116c39d0f39 0x20641818539102e 0xdc42bd858109ee) (w 0x148c088813d0396 0x1144226803b04be 0xe76135881a86e3 0x64417787e50289)))) (q (q (q (w 0xca427284dd102a 0x1f9441f873e8fcb 0x7042e1863d0b5e 0x1d2c102811f0112) (w 0x144c29b87730eca 0x170e3b6850f0a22 0x1db600e802100d5 0x1fac0a247e5850e)) (q (w 0x1f9421f81170382 0x6a424f8773040a 0x139440884dd0322 0x12c3a580890e2e) (w 0xe743b286eb0e7e 0x1cfc16882ff060e 0xe541cf82ab0e96 0x1c5c2e185390716))) (q (q (w 0x1bac0eb86fd03ba 0x1a2c3af8139027a 0x148c09881e306e2 0x113401d825f051a) (w 0x4e640f8451089e 0x51621f82ef0875 0x1652183c26506b9 0x191c3054371879a)) (q (w 0xffc11c8572873b 0x83c1e6858a889b 0x6f42778430889f 0x139417584de8ae7) (w 0xa4c1ff836e85d7 0x170e1e683508b2b 0x191e0028003018d 0xdda3b9c4cd02c9))))) (q (q (q (q (w 0xdf23f2c3430802 0x14cc0618817868a 0x20fe061872c9037 0x14cc12084070af9) (w 0x1dec3cc8350908f 0x12c023865c8f33 0x84410d81648cbb 0x212e40583529093)) (q (w 0x392415c82b0571 0x12dc2f2484d82ea 0x13b422444b5896a 0x213e19482c88bcb) (w 0x1562428c42908a9 0x9c424b83551046 0x1f363e6842e86ab 0x108230dc62b0c35))) (q (q (w 0x101421048538636 0xf5420e48558636 0x210430a48578802 0x17ce41285f28c2b) (w 0x114a307c62b0c1d 0x127c2b2462b8966 0xe761ce85f6904b 0x17de1f985f906d1)) (q (w 0x2420c4bf0af1 0xa4c225458f8b1e 0x1e3e11c878e8897 0x1e32122c2470489) (w 0x127c2204247880e 0x17b62f682b88f1b 0x174242cc1ef0a19 0xcbc03845d18ba6)))) (q (q (q (w 0xa4c21384488ba7 0x11343fd836a90b7 0x15ea3fdc53d07fe 0x18cc30c485d9032) (w 0x18ce1ef835e8c33 0x217e25082770871 0x592430c3f30839 0x18aa431c21d0426)) (q (w 0x10a4229462b851a 0x1e66199879890cb 0x11322f9c5f3069d 0x131c40c48678a7a) (w 0x110240cc5810afa 0x21ae2b188698a0a 0x15fe2bf84ff0b01 0x13422c0c0210efd))) (q (q (w 0x97c15744d1891e 0xab612f82ac855f 0xaaa215c2630855 0x97414242ab84be) (w 0xd261308348850b 0xa1a145c25d0515 0x974144428784ba 0x123624684b08513)) (q (w 0x4aa097c10f025d 0x43c096412b821e 0x12c624787e0825b 0x12723bfc5251025) (w 0x121c24d449d890e 0x4de08481368937 0x12f214dc25b0535 0x122425d44bd8912))))))) (q (q (q (q (q (q (w 0x1f8636d87e28977 0x20b23f1c51b0fd9 0x146c41a47ed8a2a 0x20b622f885a9027) (w 0x21aa2cac0b50b29 0x57440748358a2a 0x113e045844e82bb 0x110a1aac3cb06a9)) (q (w 0x122425a444385ba 0x12d62c680008913 0x552000c5870001 0x16f40c141558b6e) (w 0x161e2ef82ce8307 0xb3a2c6c5e3059d 0x18bc27942cf8bce 0x18242d144f38c7a))) (q (q (w 0x55631a81548b47 0x22c3c6350b0d 0x18c42d440018c6e 0x1636313858c8b53) (w 0x5225ac6070969 0x98400a42d785ae 0x97612e801484c3 0x522dbc7290029)) (q (w 0x97c00a425784ae 0x98e131801484bf 0x52169c2d30029 0x1b7c00a42dd85ba) (w 0x177e39280148b7b 0x522f1c71b0029 0x1c0400a45e78e3a 0x182639780148c0f)))) (q (q (q (w 0x52313c7310029 0x1c9c00a462f8e3e 0x18d633a80148c63 0x5231bc7230029) (w 0x196c00a463d8dde 0x5634a80148cb7 0xb7a009c01305bd 0x2416f46758d62)) (q (w 0x3e00782de8013 0x10aa16fc6cf0ce9 0x1b342db442b822a 0x95e35782568b6f) (w 0x16f2131c11504c5 0x1b142ef45bd8d46 0x178e35a85e28bbf 0x181a2f3c6b90bcd))) (q (q (w 0x1b5c30446078d56 0x189e36d86268c13 0x18c2317c6bd0c5d 0x19ac31a46318d92) (w 0x18de36086368c6b 0x196a31ec6a70c79 0x1a3c00a46558caa 0x110e16a8442802b)) (q (w 0x10d22b9c11f0ae5 0x1eec0dc465b823e 0x6ac2e54675823e 0x6ec08e868f835a) (w 0x183433a46958382 0x4c39646758f86 0x1a8e3b58009001e 0x1abe05f80bd04b9))))) (q (q (q (q (w 0x1ac605f80bd0e59 0x1372366c53108ad 0x159a367c4a10646 0xa542c446d782f2) (w 0x1b6e1b5836f0676 0x82610282090d21 0xd8a348c31b0831 0x1f740dd46df84ca)) (q (w 0x1efa377c7c30f46 0x5c62b4856702e2 0x172a2c5c8050b15 0x15f22e5c133026a) (w 0x66c0b247018a8a 0x41c0a341a18342 0x68433141478212 0x1f5238dc6d30ed6))) (q (q (w 0xfa43d5471d877e 0x3c00986068e3f 0x14403847238012 0x10c4361405180b6) (w 0xdfa392c107021a 0x31441f437f8a3e 0x6640aa85be8e4f 0x666245843082ab)) (q (w 0x522245c4bf09c9 0xb9c21a45bf8096 0x14242b342e385c6 0x15fa28cc5190392) (w 0xcb42704729897e 0x1cbe24a856289c3 0x15c2398c04b0575 0x121c0cc47bb85fa)))) (q (q (q (w 0x121e013825c8333 0x177a3dfc13d03a1 0x1f760048013001e 0xe02243c10f090d) (w 0x1c8a402c1d10076 0x16a409b47238e22 0x203e26287fc8b53 0x16ea41fc01304bd)) (q (w 0x115242dc193032a 0x18ba435c4c3027a 0x1d440098009001e 0x14cc393837a8ea3) (w 0xa8c062837c8e4f 0x4c40a4486d8a66 0x8f442e486f83a2 0xae242ec1a3033a))) (q (q (w 0x185c224426f84de 0xc6419086a290e3 0x21d62a4856490e7 0xa22243c00f090d) (w 0x6740b248778012 0xa8c41f48798346 0xcf41bf483f853a 0x10ae248842a86ff)) (q (w 0xb1e163801d0585 0x14e2248c28b0585 0x3141bc487b88fe 0x131440a42a38546) (w 0x21f6263857a86f3 0x10ba43fc5210a71 0xa22134c269092e 0x12f4223449785de)))))) (q (q (q (q (q (w 0xbf417d8446897b 0x114c09c84549103 0x155209cc5210ade 0xdd41554521840a) (w 0x1082441c0390606 0xc0c1574885862e 0xd862898360910f 0xd72444c52d1065)) (q (w 0x127c2b1488b87be 0x2172447c515111b 0x139a42ec529097e 0x3041bd48918942) (w 0x224e25385688183 0x10ea2f2c5e50ee9 0x17ca44ac4a3024a 0x10a421d45f384d6))) (q (q (w 0x11a42148592912f 0x2c405b858e9133 0x1b6e2f082cf0db6 0xd6a44dc79f0891) (w 0xcf41ad489d84ca 0x22861ef8568913f 0x1082451c32909cd 0xec41a848a58652)) (q (w 0x10a428643b1875a 0x941af48a78a22 0x22ae28988a986b6 0x1062456c7c70375) (w 0xd72457c3290712 0x107a458c09f04f6 0xa7c22948b3865e 0x132e29484cb116b)))) (q (q (q (w 0x15fa420c5291081 0x20922bfc4c50812 0x22c0dd48258a2a 0x22e6297837c916f) (w 0x15a245dc1770255 0x14bc3d348bd843e 0x10de21b83628f4f 0x15ae28b83ed0ad5)) (q (w 0x1592248c2c70921 0x12b428a8545043a 0x230628b8632917f 0x21fa461c5970c25) (w 0x17040dd48c588fe 0xe5431948c78c5a 0x11b429c46338a1e 0xe41bd48c98a46))) (q (q (w 0x149429c48cb86ee 0xe2c29c48cd8a1e 0xdf427d88cf8a4a 0xaa422b80370716) (w 0xa1c21f40378a4a 0x2346191842286fb 0x13e409cc4bf0271 0x23560e1843a91a7)) (q (w 0xe1438fc5170e3d 0xd041af48d7867a 0x236e24f887491b3 0xd4a3edc4010fb5) (w 0x141c2b148ad915a 0x237e10281b891bb 0xc9e193805f00e1 0x227a470c1410909))))) (q (q (q (q (w 0xd0c1bd489f84f2 0xfcc187841e91c7 0x1e9628a87a4861f 0xda2472c1e30e55) (w 0x14cc0e848e787fe 0x14542a2888c91d3 0x10bc1df872e911b 0xf7c28b835a8e5f)) (q (w 0x203e204880e91d7 0xa2a476c4a30875 0xa2e16182c705de 0xde6168831b06f1) (w 0x3c00480130bcd 0x50c15c47478e8e 0x6c2477c82d0526 0x14a422c41b18a62))) (q (q (w 0xe543ce4459897e 0x23c6013812a8f3b 0x141421d859302e6 0x23ce24f87b30ac6) (w 0x23d6040808d0b1d 0x2400780130c69 0xd0c3ed48f78d0a 0x91444447db87a6)) (q (w 0x5e40f481649113 0x6ea0f4c5670ac6 0x146c44f468f8d1e 0x1eae1ee87aa913f) (w 0x8a60ab81610451 0x237e083810b11bd 0xa4c416879f06dd 0x41c08485be91f3)))) (q (q (q (w 0x23ee0eb86d08b7f 0x10ca1bfc38506fd 0x23f6086810704d6 0x214247fc0b50199) (w 0x12542184851827a 0x240e24f86c29203 0x99413c84330d85 0xccc35b83930592)) (q (w 0x138213cc10d020e 0x1fb2270c1910966 0x14a441947ed824a 0xa1a483c4bf120b) (w 0xfd42b8490985de 0xc1415543f58a7a 0x237c352490b88aa 0x774368490d91f6))) (q (q (w 0x1f0c48686a9121f 0x24460ee86a8921b 0x11743ce881f0d7d 0x1acc1cc88c49227) (w 0x244e28989130b7e 0x9e427083f50d7d 0xf4329832d08fe 0x16fc0a481970d66)) (q (w 0x16bc0838109028e 0x1b442e3860f0c92 0x1704086810b0c5a 0x190c29e8555092a) (w 0x1a9410288df0b2e 0x11743f9414791f6 0xfec3dd82b684f3 0x22642c38265051e)))))))) (q (q (q (q (q (q (q (w 0x1b0c24d86c70c3e 0x1acc025846508c6 0x1b2c356815304f2 0xebc1738147092a) (w 0x14f42fd862d0aaa 0x43408589130db2 0x81432485d90b5e 0x237c2cb86430b82)) (q (w 0x23ec352890d0da2 0x78429386a10d6e 0x51e48786a90da2 0x19a40a9c1e30da1) (w 0x1f6447e4147828e 0x1acc36186c7105a 0x42423f847508da 0x10a409c427988ba))) (q (q (w 0x16fc22e84630d8e 0x171c2d881e10d42 0x19a447d86a51062 0x1a942e08830856f) (w 0xe7c29c42e791f6 0xd441e486bf065b 0x11ec41885c90fa6 0x14f436c82b70d66)) (q (w 0x42c28882e70c5a 0x1a940448333021a 0x51c0a9866911f6 0x234c36342b78a4e) (w 0xe7c22e84610a72 0x9ac35f87250d66 0xd4c36c83c90aa6 0x183c3e9853d06a2)))) (q (q (q (w 0x17042e385c90c5a 0x224086810b1062 0xb9e36188fb0d4a 0xb9c1d7c1e10d41) (w 0x19a41998527056e 0x51e368814702a6 0x1f520a9c3a10f61 0x23f436142b783f6)) (q (w 0x40c35f42e78d66 0x9ac48143f5873e 0xefc2b183f50d66 0x1f4c29d835106a6) (w 0x20c42e085c90c5a 0x14e40f186690112 0x149c199810d0216 0x1b440a386d50a1e))) (q (q (w 0x23ec352890f0d52 0x19a213cc6d104f2 0x159a1fac83103c6 0x149c3ce44e187ce) (w 0x187e13c86b70b0f 0x19a2329c3591131 0x149c11686ad8206 0x187c35f82790d6e)) (q (w 0xd8a30fc1dd0d52 0xfb42b586a98a0e 0x1f4183456b8d1a 0x1b2e23a861e860f) (w 0x1b1c2df86151059 0x1b0c23f846d0d66 0x187c22e81090d96 0x15aa2dfc1e30cd2))))) (q (q (q (q (w 0x20c0fd849504ca 0x6e4392843300fa 0x185c2cb860d037a 0x1b0c363882d0c3a) (w 0x120c23e84730d66 0x434083810b0212 0x1adc28b88fb0d4a 0x11740a386d504f2)) (q (w 0x16fc35041478c3e 0x51e0f18669028e 0x108a13cc3ed0acd 0x51c36844738602) (w 0xca41c98422828f 0x120e298885088fb 0x4e22b5c7c706a1 0x7342be413988da))) (q (q (w 0xe2c20382470b7f 0x13dc0a386bb0a4a 0x3dc35f461d89f6 0x119447e461d8c3a) (w 0x187c3d886b28c3f 0x1afc1c581e10d42 0x190c2fd83bf0792 0x237c2e385970c1e)) (q (w 0x144c35b81470d76 0x1a9410285110d86 0x1b5430e86d911f6 0x1ab435f461d8a1e) (w 0x51c35d838b0722 0x11d423f82e68c3f 0x183c30f853908ba 0x51c35d85250b8e)))) (q (q (q (w 0x23ec35283f50c3a 0x10cc159844885cf 0x1f5c2d8860f0292 0x41c08485c10b8e) (w 0x210c3464109821a 0x6f436a820300fa 0x1b1c08488df0372 0x11fc23686c30d66)) (q (w 0x42c3bf845d08ea 0x187447d86a5020e 0xb9c35b8387067a 0x24441d781470d76) (w 0x4260138286820f 0x1f12085c32f0841 0x41c368410d843e 0x51e4728672820f))) (q (q (w 0x227a159c50f0f59 0x145446d42e7870a 0xfd629188a6875f 0xde2221c3d70885) (w 0x144447942db85b6 0x15c001805886f3 0x29c00280aa80af 0x103416c840e80b3)) (q (w 0x2ae23a8378814f 0xb3a1bcc073102d 0x201a1e0c3c1078e 0x141c21b43c7884e) (w 0xfb42b385690a32 0x121a206c0a10446 0x1394264840f8026 0xa240a7814d0582)))))) (q (q (q (q (q (w 0x59401382ef025e 0x43c0bb835f06c6 0x124c28385490a8e 0x88c3de85190ad2) (w 0x28628b83ed0142 0x4be32e88030ced 0xd440a6c7c70381 0x158c2b283bf03f6)) (q (w 0x88e1f38692829f 0x10de2a383db0f79 0x10ca243c1e30ce1 0x1f5c2ed860f11de) (w 0xccc41085eb0be2 0xbbc2b44493884e 0x166625985988a33 0x187621d82ed0211))) (q (q (w 0x20841a988f50781 0x2c41b643c1820e 0x230c219433b8676 0x208c2e141bd837a) (w 0x170e27584f10aae 0x109c30fc293088d 0x19a63b087dc8cbb 0x19ce2a2852d0a19)) (q (w 0x1a361e983e30cd1 0x131c0bc81e91031 0x129433484030ffa 0x203c34687970ac6) (w 0x19a62a286c50ec2 0xca41c983e10845 0x1a86149836c8d1b 0x14a422d848f0ee5)))) (q (q (q (w 0x11ce239841c891f 0x14ae29584070701 0x1a9619183e5083d 0x15ca356c38311d5) (w 0xfe41b546b38c1a 0x142c1b146b7816a 0x41c24446bb89f2 0x1a5608386948913)) (q (w 0x160a2e5c1070b95 0x41c0004583820e 0x163e083858e8003 0x12d22c4c1070b11) (w 0x41c2dd44b5820e 0x16e608385b88b77 0x55235fc10710b5 0x41c36d4155820e))) (q (q (w 0x1a3e083868e8d87 0x1cb2083c10711e9 0x1f8a048c0910132 0x12d42dd46c588ee) (w 0x10c4172849c8d8f 0xb9608f8427078e 0x1b2e252832109b9 0xad2167c58f059d)) (q (w 0xdea188c311051e 0xdee1a285330186 0x1a6228cc2ed0a31 0x108a34cc0890106) (w 0x5e407246d1871a 0x20ac21746d582f6 0x55c0b08226885f 0x1b6610188b682c3))))) (q (q (q (q (w 0xd7236dc267059d 0x27613d809d0736 0x9ec1ae80190589 0xffc05a836a858b) (w 0x1c9608f814a8737 0x3323b0c0890199 0x14a42bd47738b4a 0x1eee0ee876a8eff)) (q (w 0x10e23dec025050d 0xaaa3eac43b11e2 0x1ab23ecc38b073e 0xcf445446ad867a) (w 0x1e0a3eec3df0a2e 0x1dd23f1c021004a 0x1df62b686450efa 0x1fce0d581ad0b95))) (q (q (w 0x17521e4c3c9104d 0x9240e845d58b1e 0x200e13583c68493 0x223a2f2c2930bc9) (w 0x3c4342480787be 0x1eec388876b03c6 0x15b43eb85e48d0b 0x1c4623184928bcb)) (q (w 0x7023b5c56d0d41 0x47c0dc47bb822e 0x208e1358352902f 0x15c2011c0230255) (w 0x6ac0dc44898912 0x20ae2e584488ae3 0x46e08d81950295 0x163a418c3fb0bc1)))) (q (q (q (w 0x16ea058c0b1016e 0x116a119c2370466 0xf9c45e42378a62 0x20f604f883c8b77) (w 0x1622421c32f09c5 0x2dc0664851811a 0xa641b6403f807e 0xf3a058c0b10b1e)) (q (w 0xf3a2c6c58d0c06 0x60409b42cd859a 0x1c8a2c7c1490296 0x522301c3d507ca) (w 0x80c0e040318062 0x4c31e485b823e 0x7040b5849c8c7b 0x24007863c82d7))) (q (q (w 0x80409081c08c7b 0x11bc19482c2913f 0x127c23b84e6914f 0x1bf444686f6916f) (w 0xa3c16746f78df6 0x16a42dc46fb84da 0x230e09f84568b53 0x7022d3c5a70b1d)) (q (w 0x15ca469c1190402 0x1e320b5c11f02d6 0x14b40e8478d8a2a 0x904355824491b7) (w 0xf0c2f048df8d0a 0x237c46d48e58796 0x1cd41f3869691b7 0x88e111870891bf))))))) (q (q (q (q (q (q (w 0x16e22b8c1ff0ae1 0xb32118c231046a 0x188c0b542cb8596 0x7ec3dd883482d7) (w 0x1bea166c49f0f66 0x22922dcc267052a 0xf9c0a946fb8742 0xdb401680308f77)) (q (w 0x90438040318176 0x2ec1b648ef8a5a 0x46410581c091e7 0xb8c1d683ce8417) (w 0x14b4120857c85c7 0xa5402082b8875b 0x23ce14a88f2879f 0xf4c1f1880f0c79))) (q (q (w 0x1a1437a86fd0dee 0x8f6342823c8c7b 0x85a0b2c68502c9 0x1a1442442178d0a) (w 0x1bf634288148def 0x218a122c6850489 0x1a1410a48158d0a 0x263428008842b)) (q (w 0x6820b8c68502e1 0x1a1400741a18d0a 0x4e3428012801f 0x21e2424c68510ed) (w 0x1a1442e48638d0a 0x20fe342883e90bb 0x22220f4c68503d1 0x1a1420748778d0a)))) (q (q (q (w 0x1a1614688a6881f 0xdb243cc4270861 0x22437a402d805a 0x22c337436d8cfa) (w 0x15e2042c0850cce 0xabe1578303060a 0x1c0441983090815 0x80409081b88817)) (q (w 0x222617083148403 0x23d611f823b02c9 0x1b6a217c495085d 0xc6c20f46db84da) (w 0x2342c488e491f7 0x23f61a9834f0102 0x1a9c481c1d70da5 0x242e48584568d4f))) (q (q (w 0x1fea486c3330ff5 0x130c22a490f816a 0x244e1ea86a29223 0x245618e83250d45) (w 0x102420183e50d45 0x24661978422922f 0xa1a48dc4c909c5 0x1e7c32e42ed85da)) (q (w 0xad425985ee8f3f 0x18022f7c2930cba 0x9448447738ee6 0x4a484c43f0876) (w 0xd3a48ec3d507ca 0x1cbc1a747cd8f9a 0x247e0c581e88e5f 0x109c2f784950f99))))) (q (q (q (q (w 0x176c2f587d704d6 0x17be19988210be2 0x1a8a3e6c3e51225 0x10ca489c4030812) (w 0x18342798353036e 0x192443341b78f46 0x248618f86a289e7 0x1dd2491c1df0d0d)) (q (w 0x16e447e479f8f3e 0x1e8c3fc8369051e 0x2ec324864b0786 0x219c1ff878f0172) (w 0xc8c14340bb8ff6 0x192e199890e8b73 0x76438980f11245 0x23f61f288f68ff3))) (q (q (w 0x22923fcc1e10ff1 0xa5c16748a5873e 0x13e409c42978532 0x17e401680cc8533) (w 0x6fa016c0b70b3e 0x1a8a05bc7cf09de 0x2da0dfc3d307c6 0x1a8a05bc3530f8e)) (q (w 0xb3e1e983e3101e 0x15a43e3c4a702c9 0x22c2b586d8901f 0x15ae1df83e70d3e) (w 0x59236cc0eb0d3d 0x14ec397490f9222 0x6de3d1860d036e 0x10fa397c2170acd)))) (q (q (q (w 0x9ac0db4923822e 0x9ac3e541b7884e 0x87c2704925823e 0x1f263e48350924f) (w 0x15a4494c4950cb5 0x107a495c3bf069a 0x14e217fc30305fe 0x24b62918471074a)) (q (w 0x2da497c1dd090d 0x1c0205bc26b023e 0x24c62a2857b0612 0x7ec30789290f59) (w 0x202c42580b70be2 0x1bb205bc7030e16 0x13bc3e7480b83ae 0x422492c9251097))) (q (q (w 0x2ac44c843b07c6 0x1dcc3bd4929893e 0x24d6238832c9267 0x249608f826b1249) (w 0x1a8243dc39f10f5 0xffc49947738ee6 0x96436d4937816a 0x24e602589368db7)) (q (w 0x1dca49dc0f3125d 0x143c4934773816a 0x183424a8572924f 0x18042fc85690b2e) (w 0xccc3cc836b077e 0x18042cb81c0927b 0x47c49e877b03f6 0x70415b8572927f)))))) (q (q (q (q (q (w 0x249443d8702856f 0x22436e850f0666 0x24ec38481e1125e 0xe7c381487b83ba) (w 0x33418e804b0842 0x17d407c85a50cae 0x88c1e983510e46 0x3e638483bf07c6)) (q (w 0x1c0a111c47b0659 0x21ec38582231272 0x1b74287893b0e12 0x774497808903c2) (w 0x1dec1ce8430865b 0x24d424a870d084e 0x10b408f80b7029e 0x22436e850f0666))) (q (q (w 0x24ec38481e1125e 0x77419687170a8a 0x1c0c0258932816f 0x143c05b870b0446) (w 0x78449780890dba 0x2de0ee893b0e12 0x1c043fe80f9123d 0x143c19980b707e6)) (q (w 0x24bc04486ab0dba 0x1c5c2a2893b03c2 0x24bc05a81dd065a 0x2de29381dd1016) (w 0x1b7207cc8290199 0x1c0c232832d83c2 0x5040eb8928873b 0xcb4214845d0a1e)))) (q (q (q (w 0xe7c1ce870b0696 0x24ec22e85390e12 0xe760ee850f016e 0xe7438684630659) (w 0x774384839f0e06 0x1174287893b0a72 0xe9437040b7816e 0x149c05b432d8cda)) (q (w 0x218c26084e4816f 0x151c2a486a310e6 0x130426e439d8da6 0xf6c2af86a310e6) (w 0x11ee1d986a2874b 0x20543d6879705e6 0x1c044828931099a 0x145436988bf047a))) (q (q (w 0xa1c10e8518847b 0x10e421d802711e2 0x10a428a849f08ce 0x13360ed868685e7) (w 0x157e3b88241120d 0x133211ec5290479 0x11943b144cd816e 0x9f4094843e8a53)) (q (w 0x103c18c84e684fb 0x10e42a3886304ee 0x20941d785050876 0x1d8c13bc49f0a2a) (w 0xebe22e86d308c2 0x69c3318047126d 0x1c06079875c881f 0x1b4c47a84a71146))))) (q (q (q (q (w 0x1d9c237840f04aa 0x103e05b84cd0112 0x18341a8871d0ae5 0x1cf22b9c7c30f46) (w 0x1d9c2af80b7081e 0x764374440f816e 0x103e05b840f0abf 0x1f7c14f83a90515)) (q (w 0x21cc1ce86a30aca 0x1b6421b846f021a 0x10b406483670696 0x9da086c0b7099a) (w 0x1cf43b1846b0da6 0x1d9c39e810d016e 0x2dc20786f90f6e 0x9de10f86d8821b))) (q (q (w 0x43626680b7021a 0x152447a871b04a9 0x14542b48567095a 0x1e643b18047077e) (w 0x224369893d1266 0x2dc26680b50df2 0xe7605b83af07fe 0x15cc3cb85150ec5)) (q (w 0x1dec3cc85f9077e 0x23bc1f980b50666 0x1be41ce87710112 0x74c05b83af099a) (w 0x2dc39e80b70abe 0xca445b410d821a 0x43413b84cc873b 0x3c2f1410d816e)))) (q (q (q (w 0x249213bc0130012 0x22449c43a988ca 0x133408686f9075f 0x74c05b855f016e) (w 0x8f43b98766881f 0xccc02583a90ec6 0x74c2af86f90112 0x43426680b70ee2)) (q (w 0x2dc389410d881e 0x3b434f40b7821a 0x1d74086c7bb01db 0x21da207c687047b) (w 0x207c33e4437894e 0x24b4291893508d7 0x133607b80b6895b 0x2dc2568687047a))) (q (q (w 0x12b608180b6847b 0x8f22b2c0f1016d 0x53211ec0b701e2 0xefc46f83510406) (w 0x1524435880e8e37 0x1c6c38ec5670a0a 0x32404483a70826 0x2dc19983670696)) (q (w 0x19da391c6f10d6a 0x47c391877383c6 0x1cf437885230fee 0x11bc39e423d847a) (w 0x12b43ab472388da 0x148c49689350cfe 0x8f6391823d0ec6 0x13940cf81050ca1))))))))) (q (q (q (q (q (q (q (q (w 0x130c09e87d1057e 0x19ac07f8667042e 0x24b43fb85650f2a 0x137a082c723016e) (w 0x12fc43b84a702de 0x3dc20742bf8da6 0x41605b81050aca 0x8f2256c0f10cfd)) (q (w 0x3c433b4105820a 0x1cf405b823d83c6 0x10dc2b44105820a 0x132c36586a30766) (w 0x1b4c42084bf057e 0x13dc06a83bc857f 0x130445a43bd89f6 0x59405383bc886f))) (q (q (w 0xe943518569094e 0x104c07f869f0f8a 0x143c36980b706ce 0x13d427c886b086e) (w 0xe960788686814f 0xef628780b70f76 0xffc132868506d1 0x1e542b687d306a6)) (q (w 0x7042b285c10b92 0xef434f808b0406 0x2dc19980a70eba 0x1cf43b887b7023e) (w 0x137a053c7230a1e 0x85c2618911030a 0x159420780ff0d3e 0x1c8c05b80a70ac2)))) (q (q (q (w 0x1cf436984f909ea 0x1cf43b182bf0a1e 0x41427b84f90a1e 0x134c43b40a78e46) (w 0x1d62082c2b3094e 0x3c43ca4185873e 0x183c058816a8567 0x17d42f881ad0b2e)) (q (w 0x9c413983510f92 0xccc08f84270f9e 0x1b1a0b5c4610112 0x18b446981ad0356) (w 0x184c305817f0b2e 0x14ec2a4843102ca 0x159c15fc495094e 0x9cc0b583bf0ad2))) (q (q (w 0x15cc3e785f9005a 0x1d6c08f8461084e 0x1d5c3ac87210d82 0x2dc28785510666) (w 0x9cc15f43bd8112 0x1f3c2b48567005a 0x109c15fc71b0ae6 0x1cdc39c811f08c2)) (q (w 0xe7c39d86b50e32 0x13343ca8089077a 0x2dc28783330a72 0x40c3b943bd8a4e) (w 0x22415f440f816e 0x109c20781e30cee 0x1c6439b8739023e 0x117423f873b0d6a))))) (q (q (q (q (w 0x143c0538333077a 0x40c37a42bf816e 0x149c29c87e7073e 0x1bc423f850f016e) (w 0x21da15fc2bf077b 0x103e10b8225098e 0x1ce2265c46110f1 0x183c2654185830a)) (q (w 0x53c2e3849509bf 0x24fa27ac11f0382 0x89c06e82e30196 0x1afc172814b02ce) (w 0x66425a86050c46 0x6b40d5816b0162 0x15b42d8860f005a 0x1f0c12c8273118e))) (q (q (w 0x14ec2a485c10b8e 0x109c27a81c10f9e 0x1544199811f08c2 0x22405b81fb0496) (w 0x1cdc1cf8756805b 0x143c3ca8185005a 0x1ce401686768163 0x14e423f81e30e6e)) (q (w 0x29c29384cd0162 0xb61de82bf0a1e 0x15f2053c0f30d0d 0x21dc12284c508f6) (w 0x1eb42b384a7094a 0x2c629685450da6 0x2dc2b2810d0d0d 0xb4266875d0e7a)))) (q (q (q (w 0x32e0b684e6805b 0x4363ea843b0582 0x187423a84291132 0x11d421488990fee) (w 0x1f540b9843a82d7 0x145427f8501104a 0x164a0c2c475093e 0xaca086c475021a)) (q (w 0x14540c28539099a 0x66601680b708ea 0x10ea12cc0ff0d3d 0xb3a065c7d50196) (w 0x10ea159c88d0a5a 0x42a15fc7d502da 0xc240d481e50f26 0x10a441284d102de))) (q (q (w 0x61c15982bf0a0a 0x1d741ce832909ba 0x1cf423b849f0a2a 0x66405b824b099a) (w 0x3cc196402d805a 0x11fc28785270a72 0x149c29c41998dc2 0x79623f850f073e)) (q (w 0x1b840f281990dcd 0xe9a016c02d0dd2 0x666293853903c6 0x13bc0d681ab1055) (w 0xace08f85f283cb 0x1a2c04283e70f2d 0x1d7a15fc50f03c6 0x143c3608199020a)))))) (q (q (q (q (q (w 0xafe04482be820b 0xafc1d486690ec9 0xccc1b3834b020a 0x416293850f0562) (w 0xa4c15fc12f0571 0x139434085dd033e 0xc6c43584c90c22 0x129c47b8165086a)) (q (w 0x14142a38549092a 0xf9c27087c50ad2 0x6640f180850cd6 0x143c15883670696) (w 0x67e13584650a4e 0x239a160c1e30d01 0xb0414981b70bf2 0x47c044819f08da))) (q (q (w 0x143c1998465124a 0x6de4358164833f 0x12b2167c5050a92 0x4140cf82e383c6) (w 0x103c0424105816e 0x67e0f1868b0cd6 0xb963e8828d11cd 0x19ac10b813d0986)) (q (w 0xb2c0248888865b 0x17bc1cec2b9056a 0x21419682c10526 0x11942a8833303c6) (w 0x124a0cfc19f04d6 0x11b41608293073a 0x41c2f48605033e 0x17642fc8147079e)))) (q (q (q (w 0x9ac33a80890116 0x15441998465124a 0x2dc08282e303f6 0x19ba082c4cd005a) (w 0x41608281e30aca 0x164c21d85190211 0x127c28788250a0a 0xc34035410988ea)) (q (w 0xa1c010801d0012 0x5bc0d48117087a 0x58426e84e7029e 0xf4c1f38417010a) (w 0xd9c0cc81e307c6 0x127c05b824b0666 0x61428784750a72 0x2ac1a581090aba))) (q (q (w 0x21449b406b8562 0x104c1f3804b0c7a 0xd2c0cc81e30fce 0x143c158855106ce) (w 0x11d4055818500d6 0x1ae0168105085a 0x1ac0f185650cd9 0xc441e783c080d7)) (q (w 0x119419985dd0fa6 0xa3411b410584d6 0x17fc1898131056a 0x12d431186bf093a) (w 0x176c2608031020e 0x17ac2f886a30ada 0x24ac2b4882107b6 0x20404685510f8a))))) (q (q (q (q (w 0xccc1d4808b0d3e 0x200c3b384250b66 0x8042328435092a 0x13bc0dc81fd03f6) (w 0x172413586111012 0x47c3b4872b020a 0x17e41724105816e 0x19d409e84c30ee2)) (q (w 0x1b4c0fd8217081e 0x23ec1818452830b 0x59406a86a30982 0x38c25384f910d6) (w 0x6143e285690e3a 0x38e29883e70da6 0x594181813d08b5 0x151c2a4841f0d46))) (q (q (w 0x129c26c84d30a0a 0x1b4c3e285690ace 0x12ea0c2c53107ce 0xfcc2bb8369051e) (w 0x1afc45982330a86 0x1242ff8663032a 0x18a42d5858f026e 0x19241e78107096a)) (q (w 0x1dc42d785d90bf2 0x85c207867502fe 0x1b4c395876903f6 0x234135811f08ca) (w 0x4143ae83e70102 0x2dc1d4808b0d3e 0x79c35f41378666 0x4c409e85ff02ca)))) (q (q (q (w 0xc414684b508b6 0xfcc2da856d06d2 0x196c20f86130c16 0x129c26c84d309f2) (w 0x4dc2b48185092a 0x1cac3b4853101c6 0x9ac08f84650da6 0xf9c040808d00fa)) (q (w 0x22c34f81050eba 0x111419980b70752 0xda418782b48063 0x182c308856d0bba) (w 0xc43b382931006 0x1a7c082875d07ce 0x119413583a90116 0x13343ae40318666))) (q (q (w 0x12dc30f40e380d6 0x119c1e787670d2a 0x110421d826508ba 0x176c10581c1022e) (w 0x17ac2f885970fae 0x22c10183510bea 0xf9c3b884ef0d3e 0x1eb428283bf0ad6)) (q (w 0x1da419988250f66 0x127c28a80b70e56 0x1632082c0310ec6 0xda43c583b107f6) (w 0x17042e4856d0fa6 0xccc1328267059a 0x1a5209bc4130aa2 0x17d4020859711a6))))))) (q (q (q (q (q (q (w 0xccc09b83530bda 0x7c3c14041816e 0x127c41a812b000a 0x4de1f3888f0a8e) (w 0xc520c2c29311cd 0xb842f486050596 0xae415a81070092 0x1e8c2ed834f079e)) (q (w 0x9940c285f90bfa 0xa4c020807d026e 0x1f5422e84670ece 0x223c0bf87710a0a) (w 0xf9c1128217111a 0x1da42a8833301ba 0x127c28a86d30e56 0x7ec20980310ec6))) (q (q (w 0x1be437480e3020a 0x225a020c02d00d6 0xa4c415410788ce 0x1f5c083876708c6) (w 0x17ac08b8119023a 0x13bc0d681ab029e 0xefc2b5855d06a2 0x2dc39587690666)) (q (w 0xc43b1849f0a2a 0x1142e54137820a 0x6b40d584490bda 0x22b4149861709de) (w 0x9943b3845d0dde 0x5cc41a81070876 0x14142a4822702ce 0x92c1998137111e)))) (q (q (q (w 0x145405b872b0ed2 0x7ec0188763093e 0x1be434f808b020a 0x1ac37480e30082) (w 0x148c49a402d805a 0x12ac1f785628063 0x11608c81b88083 0xd22035c3b901b5)) (q (w 0x6ea03cc0790776 0x173c32287c3105e 0x7e205bc24f0b9a 0x36e0d981b100f2) (w 0xf1a071c3830fb9 0x1474206410588c2 0x53e2888222826f 0x21aa0b3c51d04f9))) (q (q (w 0x11bc21b417f8a62 0x10628a8040830b 0x200a0ccc3390d6d 0xf342e1419f88ca) (w 0x79e12d82968353 0x282086c5110219 0x117c32e40a1826e 0x7e61358710826f)) (q (w 0xc20fec1d70059 0xfcc45242018a1e 0x7f60f081fc8417 0x159c2b485490f8d) (w 0x139210bc2170447 0x171a112c3190992 0x79c224423389be 0x7f42b28686846f))))) (q (q (q (q (w 0xb63fc802c83fb 0x96e27f850903a1 0xb60fe81d50059 0x34a0fec62b0ae9) (w 0x5cc3ea404f809e 0xda213ec429020e 0x7f611c83ff03fa 0xada14bc3df08f9)) (q (w 0xade08f87c30c1a 0x1e74165c0f70cf9 0x3c4343867908da 0x1a3a166c02d0a62) (w 0x48e44f81c10246 0x1d0a170c7c30d65 0x1d5a172c7490402 0xc0e3b187450f3a))) (q (q (w 0x1ba4371879d0dcd 0x232424f810c861f 0x194c1d3410d8852 0xc46464849f0156) (w 0x5aa172c7f105c9 0x127c05583110f3a 0x1eca0b5c4690a46 0xc46233849f04fa)) (q (w 0xc4e04a83410f81 0x148c3da847105c9 0xc560ee870885cb 0x11b4291881d0f3a) (w 0xc66166802d01e6 0x1ffa196c3ed1179 0x1392166c2cd0632 0xb3405343198986)))) (q (q (q (w 0x9540cd81708673 0xadc2cf88fe82e3 0x1d8c39e804b08ca 0x1be43da8311052e) (w 0xb43a483df0dd2 0xb3434383390eba 0x151436b87888337 0x9e433342978a2e)) (q (w 0x16c04f80e484f3 0xf4c1f187468623 0xf5c1f486a28673 0x151c38f86a2873b) (w 0x3c438943a78a0e 0x7640cd81e10753 0x6ac0dd43b18336 0xec40f086868773))) (q (q (w 0xb9439a419b8336 0x7ec101827885cb 0xfb439742798a2e 0x65c0a543b18a2e) (w 0x3c009825c8777 0xa0e141827f05be 0x2124009826106c5 0xef616f800f0012)) (q (w 0xf06088813d042d 0x5c2000c0010b4d 0x39436a858111ea 0x159c2838363043e) (w 0x1a7c10f83ed065a 0xb43da86d30e92 0xea40cd808300fa 0xcb60f081718df2)))))) (q (q (q (q (q (w 0x158c1468265085d 0xb3c3e884250d76 0x55c261817f08ca 0xfb410b83030782) (w 0x1a6c360816b0096 0xe541cc82e5061e 0xb41b388c908da 0x5c4291850f00fa)) (q (w 0x3cc196819b0106 0x66e078881c82d7 0x5ae0b8802d02d6 0x85e28783951191) (w 0x5c410b881f0de9 0x5ae016816b0de6 0xa220b8c1e10dd5 0x166c04742e58eda))) (q (q (w 0x1a1a047c1470b06 0x85c235430382d6 0xc0c016816b0cf2 0x98412e88ea82d7) (w 0x3c004801305be 0x108c23984430646 0xc0e1cb83df02a6 0xadc33a807d0dbd)) (q (w 0xc1c0e0430f8a2e 0xa2447543078cea 0xf063f581c0865b 0x41a015c02b0d29) (w 0x1ddc2b341078a2a 0x80e28b81fb0406 0x125408f8233102d 0x8ce44687890ec6)))) (q (q (q (w 0x13143fe830109c5 0x7a4253816f073a 0x14b43698545048a 0x1a1a0f4c5170162) (w 0x119c13e430181d6 0x76c053427d893e 0xf1e180869e873b 0x10ac11381eb0ce5)) (q (w 0xf5c19f888d052e 0x1d8c278879e83d7 0xf5c259888d0466 0x5840f4840b1066) (w 0x1ba4231852d081e 0x1b4c0da841306ce 0xfdc2a287130406 0x7ac20541618ece))) (q (q (w 0x159c1d88517120e 0x102c41983d7098e 0xd8a0f4c5450a2e 0x240078261014a) (w 0x12ac14182df0026 0x125c1ad41eb8a2e 0x89e28b85631156 0x15b440b84f10441)) (q (w 0x886309860b0b2e 0x20da119c47f0fe1 0x164a1d8c82d0c2a 0x14d4113435986b2) (w 0x1b22113c4ff0a06 0x2921ebc1150272 0x99432d43db8026 0xf8e283849506c6))))) (q (q (q (q (w 0x141c27789010ac5 0xf7c28b830f102e 0x159a187c11f0c1a 0xc3c0fd88a107c6) (w 0xf7c28b82b700fa 0x241ed430f8c1a 0x11cc2218323077a 0x145c10f847d0846)) (q (w 0x1cc21edc30307be 0x138a09bc1370b32 0xf8e18d88fb0612 0x8e220802306c5) (w 0x84c40a88631235 0x14b412281e88427 0x7a61b382970d82 0x88a14bc7c3061d))) (q (q (w 0x12941de4223902a 0xc3e221851706ca 0xf7c28b88a90659 0x7a60eb81e8865b) (w 0x1ecc055850511a9 0x2ae23a849f111e 0x159c25285070659 0x145c1ed83679142)) (q (w 0x141c47543bd87be 0x28c4508567092e 0x9e40e040a3838a 0xcb430985070b2e) (w 0x47c24a84a50996 0x9943078104838b 0x141c091835b0b8e 0x416450856303f6)))) (q (q (q (w 0x172a091c4d109c5 0x6b40cb86590cc2 0x46c0a581490356 0x1b42cb812f0372) (w 0x840fd830b0c26 0x10642658017003a 0x125426d84970ace 0xd9444585070636)) (q (w 0x89c29c8633061e 0x47c1ca851707be 0xc3a00bc2970b5e 0x28a08dc3df08e6) (w 0x28e08d83df0a2e 0xe541de82e30e15 0x1e7208dc3950146 0xf7c23a888f09fe))) (q (q (w 0x7ac46e88ea8293 0x65e1ef85170506 0x3c0d5c2df04c1 0xc4c41e85070082) (w 0xf7c141819711d6 0x65e18d82128083 0xeea0f5c8110489 0x1f435440498092)) (q (w 0x84e28b82b70ac6 0x141410e82190fa9 0x86624f888f0f66 0x8bc056813104b5) (w 0xcc444e82b8845f 0x19c213cc7750526 0x13a43ba42e381e6 0x19142b6844d07fe)))))))) (q (q (q (q (q (q (q (w 0xb2401a82c2861f 0x9be021826e806b 0xb260f181db0e25 0x92c28b81610161) (w 0x80c117836e8163 0x8842b685e50efa 0xfdc14984610c16 0x14ec324844c82c3)) (q (w 0x118428b85630426 0x80c1f682588407 0x10cc2658265092a 0x109c058877102c2) (w 0x1ba43b38461023e 0x586187860a8163 0x1cf43b180b10df1 0x2c616481e30eba))) (q (q (w 0x1d72109c1dd0e19 0x7741714221862a 0x88405880a7045f 0x19bc07986f48443) (w 0xb2607b822084b3 0x3ec34d83ed03d1 0x2c4164875d0cfa 0x19b20f4c2210496)) (q (w 0x3fc33342c98206 0x1254132820307da 0x47c0b084cb0866 0x118c33f868b084e) (w 0x40c34040ff81e6 0x19f207fc2c901fe 0x7a407f816181e2 0x19da07fc0b10442)))) (q (q (q (w 0x3fc05887350206 0x2c605882590442 0x41207fc1e30dd1 0x20b40e281350266) (w 0xa5c00b861700fa 0x1a0c1ca8463125e 0xc0c343866d0cfe 0x2c40a383df0a2e)) (q (w 0x3c41de86dc802f 0x4da082c6e9072a 0x88c2ec8617033a 0x1d8c2428713052e) (w 0xa4c1ef85170da6 0x218413c413388c6 0x46c14b85d90bf2 0x118c1ef8517072a))) (q (q (w 0x3c4099411b8096 0x5c05881050236 0x1c3407882c0802f 0x5c3b38395077a) (w 0x8f438140178162 0x5c39e8395077a 0x3c43f340178162 0xe541de81058dda)) (q (w 0x5e05880170df2 0x2c600b81d50d0d 0x1a7a08dc01703ae 0x5c050875d01fa) (w 0x28600b81d70236 0x5c05881d30751 0x2c41ca80a28163 0x1c4a00bc0a1002e))))) (q (q (q (q (w 0x2863ae839d01ee 0x148c236822d0599 0x5a050c0170142 0x1a1a051c0a1042e) (w 0x28405183030752 0x5c181816b03a6 0x5740b240a18142 0x152c2a6817f08a6)) (q (w 0x12fc42e877f0a0a 0x101c2df40a38482 0x11b443f40b18a66 0x13c43e740fd8532) (w 0x47c232826b037a 0x4ce1c5887e8237 0x219209bc5130465 0x1fd41a8415d8982))) (q (q (w 0x23941e2808e833b 0x23e0a385890bc2 0x71608e826d0f95 0x1d4a0f4c16301b1) (w 0xf4c20e420383c6 0x3c40778656842f 0x7a600881e88443 0x2012111c03b03a1)) (q (w 0x4b401482dd018a 0x18c2b38515050a 0x56c0f881ed03ea 0x14cc2a382d501b2) (w 0x592014c1e90686 0x224a031c8f50f7e 0xe041568063043a 0x2c03a80d700ee)))) (q (q (q (w 0x14cc16c80570052 0x151c3dc80590686 0xe0c1c687db1166 0x10041e982170712) (w 0x23d412a402983b2 0x16ec06a8863094e 0xa63ed8029043e 0x87c07288b300c1)) (q (w 0x4400380a903d2 0x1ee416a802902b2 0xe343ed854707a6 0xa620082170706) (w 0x15e3a9802d0f69 0x159a02cc4030759 0x7743a9405780ae 0xf1a031c02900c3))) (q (q (w 0x157a03ac0c903ba 0xc0c3a4407783ba 0xb403a81dd0d0e 0x87c02b406380c6) (w 0xf4c0148063124e 0x11f400b40298a8e 0x7743a4405787be 0x74c0b5805700c7)) (q (w 0x127c0cb405783b2 0x223c02b8339104a 0x15e02b880700ae 0x8c12983e30505) (w 0x764014821d0ab6 0xf7c0e9850509ee 0x18c1ef87b30a0e 0x11cc1d3402380ae)))))) (q (q (q (q (q (w 0xf7c00b81dd0726 0x8c0e9816b00c6 0x1b4a00bc1d900ae 0xdda00bc01703ba) (w 0x2944604023853a 0x15e19e838301c6 0x87c28c847305bd 0xe0c356805707be)) (q (w 0x15e00886bd0d72 0x21b441f881b04b9 0x1ab407183bd11ae 0x1d4c014833d0706) (w 0x6040a5407583ba 0x2a608f804b106e 0x15c0ee80750e91 0x15e014801703a6))) (q (q (w 0x38c39384050081 0x7743a9833d0706 0x74c02b80630052 0x21d40d04017802e) (w 0xb4030404184a6 0xe240114057802e 0x3bc3314023880a 0x1752031c1dd00c3)) (q (w 0xbc14d81c5015e 0x13b421380cd05f6 0x176415e82b909de 0xadc135811b0b3e) (w 0xbe0258089005a 0x94412d818909c5 0x15a40208563102a 0xbc3b185150956)))) (q (q (q (w 0xe241b986a30e7a 0x5c20f8423080a 0x1be401489150e56 0x774369806303a6) (w 0xf9c36c402f80ae 0x76437481dd005e 0xe24211402f83ba 0x1d8c232873d10e6)) (q (w 0x10428a82188083 0x982020c45d0dd2 0x8c151837b058e 0x14cc1c48317053a) (w 0x74c1794063880a 0x18c39e84630ece 0x5c1a58041037e 0xbc369845d0052))) (q (q (w 0x7740ec86e90d0e 0x18c39e852900ae 0xbc22e8041037e 0xa436986e90d0e) (w 0x5e02b81dd03b2 0xa61c484051109 0xbe3a8802d0e8d 0x1b4200bc1db002d)) (q (w 0x11a422940418646 0x11202bc5230852 0x11a421f4045841a 0x1e84282813880c7) (w 0x66c33c40758a4e 0x13b441140af83c6 0x45422b40c98236 0x22ec2c940d58222))))) (q (q (q (q (w 0x35e23a8511087e 0x36633581e30da5 0x242a071c49f020d 0x41e08a8111001a) (w 0x4b644082910569 0x56608a810f0f19 0x1b120adc08110a1 0xe020c0c115021e)) (q (w 0x43c0a24197855a 0x2240644115822a 0x5161f0835c8193 0xa1c17882e900e1) (w 0x10041e8841c8337 0x71617f82aa8343 0x1d820f4c38706c1 0x147c1ad41ed8096))) (q (q (w 0x144c1f0835a83e3 0x85e1cc835a83eb 0x1b5422081731099 0x5161cb814482e7) (w 0x1fc210cc4011195 0x87623f85130a4e 0x87e238829f0921 0x1f0c31d883b102d)) (q (w 0x576153815c845b 0x77434580f10e2d 0x7a619e81e8847b 0xdda128c5330045) (w 0x94e29784530612 0x23420dec4270379 0x2114072425987ba 0x47c0de425b81c2)))) (q (q (q (w 0x9e620088e2837b 0x18e288842900c5 0x512142c3d906bd 0x11fc46641458136) (w 0x7740824291871e 0x13ec0588246820b 0x22058c13309ee 0x1a2099c83f053a)) (q (w 0x149c1194247831a 0xa6637b8254852f 0x71203cc07903ed 0x10a402b84550076) (w 0xee291814f08d2 0x57202bc3211121 0xc34123415d8a5e 0xa2628d8288848f))) (q (q (w 0x1be2060c5330181 0x69c12a4105820a 0x576233815c8537 0x210a14ec2a91171) (w 0x144c10b429f834e 0x841788286842f 0x2fc05e85e68547 0x14c415288c2856f)) (q (w 0x1ee0e7807a854b 0x4f4241818b03a1 0x217c15542bd8a62 0x1b3418282c18026) (w 0xd14005851d0852 0x61400942c9868e 0x10ec1778287030b 0x14c406d81c3087e))))))) (q (q (q (q (q (q (w 0x141c002851d0852 0x70e1a383450682 0x70c0e582c908a9 0xb020e1c4290a62) (w 0x11540e883050186 0x7cc2a7800b0d9a 0x10a40d781c30a1a 0x612160c51d0a62)) (q (w 0x242421f843b05de 0xb0403d8097038e 0x70c28681f70a9e 0x14740d784290a62) (w 0x4f444a816480f7 0x1ec008851d0852 0x5940e388ec812f 0x14740d78073057a))) (q (q (w 0x616214807b0022 0x49421d81790391 0x9343a941798a3a 0x1d24389875d0ee2) (w 0x71e433874c8387 0x25c0c28179121d 0x10a4298801100f6 0xd2442c407b835e)) (q (w 0x128c16c81c902ca 0x59c21d82ab1212 0x25e28e80030252 0x10e20c2c1c30edd) (w 0x127c167856705da 0x1b3401c82bd042a 0x6bc29882a5027e 0x70e21487ed0a3a)))) (q (q (q (w 0x70c2f3802d0c5d 0x8540e441c380f6 0x59c3238909057a 0x6bc21481c30252) (w 0x38a0e1c1d50a3a 0x614071c1c3021e 0x70e1658670830b 0x7de0ea8753016a)) (q (w 0x1dc43fd82210ce1 0x1b428683310ede 0x59426b84d503de 0x840bc81c90ea6) (w 0x10fc21d8909003a 0x1cb40ea812902ce 0x4f409f824703ee 0xa3422b845301aa))) (q (q (w 0x6bc2148531030a 0x74c071807b0a3a 0x4fc04b825e803b 0x115422984830222) (w 0x1ec0d784290a62 0x972036c4bf0043 0x10fc0128909054a 0x6bc214812502f2)) (q (w 0x1062012c07b0a3a 0xb54143843909aa 0x14341a483b7076a 0x7441d5801d03e6) (w 0x1b3401c81d703aa 0x10a429882a5027e 0x8403d851d035e 0x38e0eb872c812f))))) (q (q (q (q (w 0x1b40b2807b012e 0xed420c4097804a 0x13542868009076e 0x741d581ef0982) (w 0x24240eb82810392 0x4a40b3843f0876 0x594036809703aa 0x14740d784290a62)) (q (w 0xaaa00ec0250042 0x1b3401c825f02ce 0x7409e84cf057a 0x8403d81af0852) (w 0x604083401d9206 0x1b628e88948043 0xcfc141880d001d 0xe40e881f30a1a))) (q (q (w 0x14740d784510556 0x10a40bf806d02ca 0x1304298801d0042 0x4fc094872c80db) (w 0x10fc409825c812f 0x4940eb8096824b 0x1ec0368457027e 0x7401084290a3a)) (q (w 0x4a4092406d8a62 0x1154229813f04be 0x8403d851d0852 0x38a00ec531003a) (w 0x7403682a502ce 0x38a00ec07b0852 0x1ec09280218252 0x1b6481851d0852)))) (q (q (q (w 0x25e29882a91185 0x97414084c10011 0x38c010843e81c7 0x4f401281650fde) (w 0x14c422b845301aa 0x1b403d851d035e 0x86214801d012e 0xa0400487ef036d)) (q (w 0x9412f8129087e 0x1ec28e81af0a62 0xa9c214809700da 0xdf2012c01d0042) (w 0x94003810f022a 0x25c03680210542 0x119c28e8429003a 0x19e4016867a803b))) (q (q (w 0x1b8c01686e48043 0xdc404581a8804b 0x1d24016875280db 0x93c0b4855480f7) (w 0x5341a9408b840e 0xf441ee86a281ab 0x43e28788c881c7 0x16208ac3930f55)) (q (w 0xd0c10c40598a96 0x4a61ca81f4824b 0x8ca02bc47700ad 0x145413e413f8a1e) (w 0x2ae28880aa829b 0x94a051c52d0145 0x83c0364167854e 0x436287810c80db)))))) (q (q (q (q (q (w 0x6f20b4c2d1043d 0x2543d7417988c2 0x14b412288188303 0x6a642e848a830b) (w 0x14cc00580c3032d 0x65e10787908017 0x233a04ac09511b1 0x101434841af88ea)) (q (w 0x6f623f88ce836f 0x1c92058c38b0161 0x142c14e41c988ca 0x1e140f64037806e) (w 0x2d40f9c3330d42 0x78c078868883eb 0x13bc38a41f78b0a 0x47c064811b0bea))) (q (q (w 0x212c3e540c98112 0x81e1f088b08237 0x1dba10ac1f70edd 0xcdc36d421983ba) (w 0x87e1ab8351066a 0x5ee0bd82f50919 0x6ba119c0b506dd 0x119c05141af8a22)) (q (w 0x13e04c804e8147 0x214a04cc3e10835 0x102447d42458812 0xca423781a8849b) (w 0x6861c181a08353 0x1e62129c1d70209 0xf743d7425f8112 0x74e0e9810484fb)))) (q (q (q (w 0xb1a141c4070309 0x108a14ec46f0542 0x4ca152c4210766 0xe24061881b04f2) (w 0x100445741338a66 0x218c254812284f3 0xb4411d88f5047e 0x8ee1c9827c8247)) (q (w 0x19e09d8067031d 0x42209dc0270b71 0x42600e81e1029a 0x6ec24a84eb0a41) (w 0x45c2cb86410876 0xd4c06a85f50fa6 0x53610280890666 0x1d320c7c3050fb1))) (q (q (w 0xd64084423f805a 0x127c08780ab021a 0x2ae00e84690852 0xe54084c1610e11) (w 0x71a086c1dd03c6 0x19140e0836d0722 0x148432186390b2e 0x1d7c3a182050a7a)) (q (w 0x1d2a087c1050e12 0x19140fe868b0112 0x13c429086390ada 0x8140dc81c109d6) (w 0x219c078868a838f 0x71e0e385c10c8a 0x4140e380f10cf5 0x1c5c1d78706838f))))) (q (q (q (w 0x1b7433887050e06 0x36a0e3c105038e 0xe2c0e340db8a9e 0x45c087839f0746) (w 0x148c44c8063092a 0x11a409c81dd003a 0x43405581f70852 0x10ec09d80ca80c7)) (q (w 0x105c26a803a8197 0x72c06d410f8716 0x8ac18484570012 0x96c20f803b038a) (w 0x11a421485110a46 0x19e201dc003003a 0x3ac34940db81e2 0xea0e2c6710277))) (q (q (w 0xa1c3de82a30156 0x128c0b2810f0942 0x41c0bf801d0196 0x10a41c58469073e) (w 0xfd201dc5230a22 0x37a087c54f076a 0xd241f881b103de 0x1403c803b021e)) (q (w 0x5943de82870366 0x41c06584a30942 0x148c1cf838b0546 0x11a40bf801d0a22) (w 0x1dc0ab0852 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,49183545467200383874201322732220628996),(4,119860593524869),(5,69521425950599287018160275),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16980385985),(13,7379454324941129851014),(14,15504023733),(16,1139528367697231896),(17,9076811512392852299977),(18,1139528367697362984),(20,123709488226505),(21,51178016225478991900676069276831260692),(22,16979255381),(23,9335034403677772824780),(24,1121530463137833161),(26,8560262142083443753095),(27,616564265785066216123553464455),(29,5050891988826720966418239109726376),(31,10330568516986596392967),(32,1013430876867502233),(34,11363757328498919055401),(36,89464347903048400192700433),(39,7969700589106730508421),(40,7674750854955835465861),(42,11363577184513824161817),(43,125907840344240),(44,140202833830081),(48,16644177945),(49,75264155698216344772477024),(51,8781505959783715446919),(53,122608030015634),(54,68725181423645),(58,140204444541118),(59,1581096),(61,139104865665236),(66,810733705034899477),(69,114859759342613973703311405),(71,20771337599837721755763337266649415684),(72,1116979029519540358),(74,9003002018649833971859),(75,1044962122311327879),(76,8302034751048126169245),(78,990909029500002437),(80,9335079439123485098071),(81,1148544913941995682),(83,16644243553),(84,732891939054826197901163962393),(85,1139547610426417320),(87,16711843924),(88,1148554809748234455),(91,314465182133603519358027825172),(93,172884213733421723996520405304915589038133),(96,999917878962176153),(100,3726625148993387438105),(106,25692699239116721896062996),(107,75264081897717705106325636),(108,1335320),(109,116558433779777),(113,1117016417478811854),(118,16644276289),(124,1391626030229389320),(126,140204444541144),(127,11275542568),(130,1474612),(132,123158188458080),(133,123709958062225),(134,136903762026592),(138,9003024534998502449353),(141,257522056684620191652699734036),(145,76775275984664294376071330),(146,9076811514592278274183),(148,9187491975735597891741),(149,810742502202318980),(150,886464203882927368394676707396),(151,900803498021822473),(153,8302003219252859125907),(155,136905708183753),(156,140204444541154),(157,105563585773593),(159,1139547611432919241),(162,1013427027301343385),(163,548888),(164,1139547610292166869),(166,332154142371945088816699325495672108916761),(167,1121531562515243209),(169,123709823721625),(170,32038895664264827462058000),(172,139103590449315),(173,14647097636781151133702),(174,127008962699471),(176,123155503644737),(179,70126220951342823417462991),(180,616563963442890313427863593161),(181,1139537711398584407),(184,139654687866920),(185,604183958513357732669514031252),(188,31133566403653505653219348),(189,138554371768461),(192,66498890031623881197068435),(193,126941269622481847775969294),(194,140202632118434),(199,9187555032727920631942),(203,11363757328498918924313),(204,188022595969049),(205,64080448024510723427205252),(206,102770058275970783923052564),(207,107598198429891477224464425),(208,123709756727509),(212,9408879932814342496418),(213,65894242622850078675615876),(215,136904567431383),(219,1013430876934693071),(222,1121530462735098057),(223,1139547060267884750),(225,123158188458008),(226,105563586494528),(228,89464237222577361335427080),(233,1581108),(242,487301963811353665401371977905545115148292),(243,262474421489161483201370275844),(244,1121514519011033236),(245,9408911461860494532770),(246,84627943648308485461057558),(248,8117540287063797563573),(249,255041945365640239257001074710),(250,31133049971391630768676889),(251,16913473660),(252,31133566511758590756855849),(256,1139547610426384585),(257,14362550358),(259,8302007727800288780421),(260,810733703222796349),(261,136904298799199),(265,136904633532480),(266,2064508),(267,9187469457737461080260),(268,16913014908),(270,16711852233),(271,841831266642862133021270769670),(272,12886081561),(273,9076694405056497369223),(274,1044948926493753519),(275,76473745681688469708644552),(276,1135012671898681519),(278,126035128835757662777286697),(279,136899399000128),(280,1783483730917580844),(281,1540282755446259737),(283,487301963811353673864738312059618219671556),(285,1013427027905683604),(286,139654688079998),(287,1139533865389129813),(290,140202833805519),(291,16040190086),(292,628947895979266971046371442838),(294,140202833838287),(296,1013428127752904905),(297,2039860),(299,80273342496835),(300,123709555384525),(301,623988277804270929959699251340),(302,887298196832829572),(303,28413151353713248545480726),(304,950348591616016516),(305,124804368744580),(308,107599010100150317097787465),(311,99135754586070623149301765),(315,981897982156275784),(316,1013430877136019657),(321,1148541614467416226),(322,73752555643291296035217556),(324,9039863975001919627396),(325,586853704731496090487578239174),(328,139104932782281),(331,136905573966025),(332,7121298993149788831901),(333,106115624304785),(334,8523368657784785150085),(335,1071986468787331217),(337,116561655931021),(338,123709756735696),(341,963883583378350214),(342,1035941177416278150),(343,77078245480481431196590214),(345,2190757759251323293913484578168873),(347,954847243776589908),(351,6653125571957956327228293180325929),(354,66498890031625530464845957),(361,923326993851793540),(363,932334193106534532),(365,9408974512256620175567),(366,986377388634980484),(368,126034501659974902867107860),(369,105563317608512),(370,68916446482412814499717262),(371,1031445275377049801),(373,130857454641328),(384,16644243485),(385,139103322153113),(387,567642167764628043597491691458048284762148),(392,8117526762517462917253),(394,136904230830144),(396,1044962121103048879),(403,923334691171475592),(413,1540278906014343187),(426,309521885785468468857410125844),(430,990910679573102740),(435,5132053813380117626610517177598140),(444,9076770979995400183955),(447,968391031363379333),(461,1540300897388216345),(466,16644243521),(472,255046176679795866753950859272),(476,1387141674538803220),(480,1337602078234935316),(483,16644276376),(484,4612122914324849532953),(487,99135754523020228232028167),(491,140204443983974),(549,108202919607636519171989542),(551,563017029335293981),(556,1148545463832068262),(579,136902083084312),(580,63473212966837899587181743815665336364),(582,1135037413527748780),(583,631419243840446821342454792354),(584,574473094970082798742581878982),(589,1639370194458083372),(600,1144045712428294318),(602,1823994134176776196),(606,7424248318089640411994315257593902),(613,13134568225872583925796),(616,1144045712428351662),(633,1873567272363810881),(661,9408852905719624155286),(694,3383639),(696,1387177408666705956),(703,140202833731774),(707,136904768757973),(708,1787965337157812228),(709,4612100396326377136148),(712,3514711),(713,9187541525778134745284),(714,12618144960200697258009),(715,3547445),(721,3514649),(722,3547417),(724,32040297616812779986280454),(728,3481897),(730,3547433),(731,80273342496875),(734,756685010740740136),(738,136903559659584),(741,2150190453584585897409895756611588),(744,3547457),(745,1013406682913538184),(747,2810185),(749,3481929),(751,1026900988382969956),(753,900800198816596040),(755,954843394345042004),(763,1873620046371766342),(765,1711437685778513980),(769,8302030241949530955840),(771,864771401797632064),(772,1134987379439861884),(774,3416421),(775,3481957),(780,3449191),(781,3481959),(787,1143994578694602878),(791,963850593599782998),(792,1035908187637710950),(794,684627416702812184),(795,1008886589873487968),(797,3416445),(802,3383679),(803,117657945956485),(805,4686035992510108016665),(810,657604719426961424),(826,126034354072493372836585513),(838,123709353959581),(839,51177427936563469212387987540404125700),(842,51177427936563469212387987541813526534),(844,954848886466486293),(848,12618036865013211799574),(849,136354073264332),(850,123709957972125),(851,1335348),(854,1139534415213011140),(855,887298197302730884),(856,136349710737540),(861,1022438075987951764),(863,14905446628855839596585),(865,465523892125557326400555437718122614956036),(870,1044962122311188646),(871,1071984270032773325),(877,262470492295739760873408970758),(887,15384967400829514850324),(893,123709957939353),(894,9298230997419579539660),(896,16644833305),(913,15638257736),(916,140203236507838),(918,136349240836228),(949,15237474523479968129046),(954,12618036868861838114889),(956,1720444885033271358),(957,1540282755446382614),(960,255044061059611549399232200712),(963,1540282755446104086),(965,1531274456680013844),(967,4686035995259021303868),(970,119303454654488),(973,1013431976714764489),(974,1121531562716569813),(977,3416405),(978,1139538264443338948),(979,8523368657784919367830),(980,3449173),(984,123709823844553),(993,3416373),(998,1117016417478754461),(999,257522057164249056065618214932),(1001,3514709),(1003,3383655),(1004,9187491977934352736390),(1008,1143998428126150782),(1009,8117549285463402102917),(1010,9076811514592278274246),(1012,136903425425432),(1017,2150190453584401461496005454520324),(1024,136899399000088),(1038,136903425425472),(1039,2039905),(1043,4612100396326712680473),(1048,980486898419931577271290789954),(1051,89464237222577360865640456),(1052,7674638263315883761806),(1059,1148555359034204353),(1063,8560302678878136598664),(1066,123709555400911),(1067,1013430327178879133),(1069,93091014645392451370721300),(1075,1720444885033214017),(1076,9261364533069014925476),(1078,972895731106521223),(1079,6004202366610767000765884610674696),(1080,15348159500319019548710),(1086,1148555360443285679),(1088,13208337187768711651407),(1089,122608969900183),(1091,1035950524204638342),(1101,12654934865557425012774),(1105,1062977070509400240),(1107,8523409190730717511876),(1108,9003002018649834406021),(1111,1013431976714756297),(1113,123709958094993),(1122,1148554810553467081),(1123,36875853429412795251048468),(1124,136905574113496),(1127,1121530463204942039),(1128,123709823844557),(1129,11363487112520941248532),(1131,1139528917520589001),(1133,9408641212894684561472),(1136,9150634525732254580777),(1140,968378385436033174),(1144,887308094182588581),(1145,1540278906820042759),(1146,106115691282594),(1147,981897982155882520),(1148,31133566520765789206003734),(1150,68010231796101449700802584),(1156,604184865318429938479321612437),(1158,4686035992510108016662),(1161,1148554259522642124),(1163,9408956494009484419229),(1164,123709823844497),(1166,1013431426018943123),(1168,9150598490336890831049),(1169,9003056068993060732965),(1175,16710631448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543418,get4 s2543418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xe441a783330e99 0x209c31f867d0f52 0x19f203cc2050bf6 0x1d340a680cb83c6) (w 0x10a43a184690a22 0x774086803b0e12 0x2ac0fb806304ca 0x96a06fc01d020a)) (q (w 0x41e21d89090946 0x9c0b6801b0335 0x40432f810711e2 0x25c1c7867d0546) (w 0x1e41df80df03c6 0x1d7c3a1806d0d36 0x18c132803b0e12 0x4142348511021a))) (q (q (w 0x10a409c81dd003a 0x144446480ab03ee 0x1d9200dc1e1103e 0x108a00ec74f0c96) (w 0x8e405b4027864a 0x1d0406487328077 0x18e012874f0042 0x1c2c38280c90e05)) (q (w 0x47c3e1830680db 0x1e41df822c80f3 0x1a5c064869c812f 0xc5407880ca8157) (w 0xb4418d86fc816f 0x2ac33340cb8fb2 0x1b433840ab889e 0x1ccc064867a80db)))) (q (q (q (w 0x63c06540df8e9e 0x41e0f186468197 0x220c42b86a50011 0x13e427d86cd02ce) (w 0x11b408388cf0716 0xa740634107839e 0x14086c329073e 0x78c083810f8006)) (q (w 0x6c05580ae820f 0x41429e85230f3a 0x41c086846d03ae 0x2ae001800503c6) (w 0x2bc0b580df0209 0x80446781e303ae 0x6c05581f70a1e 0x2ae291846d0f3a))) (q (q (w 0x143c46781e10049 0x96291846d0f3a 0x19b4083c0f10db9 0x4360f181dd03c2) (w 0x4e40b840ab8156 0x1164375414d89f2 0x23240f081cf0196 0x11b400d8025029a)) (q (w 0x1a2a012c0ab0006 0x5963b2873f0192 0x37c0b580cb08b2 0xc40f181cf015e) (w 0x1e7400d88c9119e 0x41405580030a46 0xe012846d03ae 0x1a2c064810f0e7d))))) (q (q (q (q (w 0x1e7409c874b03c6 0x11b40eb81050a46 0xc27c81390eca 0xe00d80ab004a) (w 0x13e409c87e10479 0x59437540258006 0x7840e680af00ea 0x414012803103c6)) (q (w 0x11b43ce801b03ae 0x2142c540258a46 0x24740e2820901b6 0x106406383bf020a) (w 0xca40ee81e303ae 0x104203ac0390556 0xaac1948075054a 0x178a03ac0390ade))) (q (q (w 0x16f42f386350192 0x1d406182a10bbe 0x11540fb80390982 0x13e428785370d9a) (w 0xc291879d0036 0x11b40eb8105004a 0xe0e781e103c6 0x1d608380f100d9)) (q (w 0x1d4497890d0cf5 0x75c0828025015a 0x2bc0f081dd03c6 0x1e7400188cf0062) (w 0x9600d852308da 0x18e082816b00c5 0xc4031802503ed 0x78c0f08003119e)))) (q (q (q (w 0x75c291879d0036 0x1d2001c0b708da 0x78c0f0810503ba 0x148c236879d03ae) (w 0x108a012c0b70036 0x165c32185fb077e 0x20c2031c2050652 0xda419d85890786)) (q (w 0x1f4c146803f06a2 0x1724453856d0b46 0x70413282730b82 0x22429e835501aa) (w 0x108a01fc11f0666 0xfc10786930c06 0x171436e86ff0e1e 0x5a408280f10e0a))) (q (q (w 0x148c236879d0652 0xe7c10081f70036 0x1d1400e870a807f 0x11b43ce801b007e) (w 0x3f410081f70a46 0xefc48c401d873e 0x1f4c08083510cca 0xccc10281c10b92)) (q (w 0x1d5438b811f0112 0x740a687650e96 0xe7c01881f701fa 0x1e7400d80250402) (w 0x2dc0eb81050a46 0x760f081dd08da 0xe2c27d87a700e9 0x78c00d801d119e)))))) (q (q (q (q (q (w 0x414291879d0006 0x77423680b703ae 0x5ec037401d83c2 0x139c1c58037048e) (w 0x64433d832f09ca 0x3d412788670ca2 0x81433a85cf0c92 0x1fa413581050aa2)) (q (w 0x19b400d867f08ca 0xc0f1823903c2 0x2dc0eb85230f3a 0x82012c92f08da) (w 0x7da010c50f119e 0x1e740f18021004a 0x9623680b70a46 0x15e42bd841503d5))) (q (q (w 0x3f409c84bf0a0a 0x108a018c46d0a46 0x21401bc2a511fa 0xca40b480630382) (w 0x1a2c01287950cee 0x840fb82050062 0x19fc3f4892f023e 0x78c00d801d0cda)) (q (w 0x75c08285230f3a 0x6e0f0846d016e 0x57c0b183d70491 0x77400d81130222) (w 0x207c0018523088a 0x13c02682608007 0x8fc3a1401b81a6 0x8619f8284803b)))) (q (q (q (w 0x6aa012c18d00dd 0x1a4a018c00f0012 0x3e40cb403f87c2 0xb842d7404d8106) (w 0x55c24688a2809f 0x124437e84b1030e 0xf8404a40758652 0x2ae29287e4812b)) (q (w 0x9a056c1dd020d 0xe140c0402787ca 0x21c06640b787d6 0x100c20e40438086) (w 0x30e27b8868810f 0x412052c1b50149 0x6d409540c783aa 0x3560da82288197))) (q (q (w 0x21206dc37f0209 0x6d406b4085836a 0x37e0da825a81af 0x70207cc1f10209) (w 0x89c29c40fd8232 0x248421141058a1e 0xa41c487cd10ae 0x100c1ea88b28053)) (q (w 0x9d410b8712820f 0x1e4438410f867a 0x1ba40e884610262 0x1d9c21381d90246) (w 0xc7c173820f0ec6 0x13f413a80f9042e 0xcf408a84f7108e 0xa8414680730022))))) (q (q (q (q (w 0x8ec299838906f2 0x9d410b88d70ede 0x85c05b869f067a 0x1a7a039c33d04ea) (w 0xcf4436872d040e 0x22a205bc1dd0712 0x1dc4396884709ee 0xcf443681dd067a)) (q (w 0x5c10c40f98712 0x16bc091886e8223 0x11c08f80790012 0x1ba422e840106ea) (w 0x76442784190cc6 0x8c15083291232 0x1b4c07c856f0a66 0x27434382e70ec6))) (q (q (w 0x36c10788a909fa 0xd7400c8111016e 0xcf4436872d04f6 0xb1200cc1dd0712) (w 0x21b439680190652 0x660ee8389067a 0x6400880730265 0x85c04983a48033)) (q (w 0x4cc13a823b021e 0x1ce00c833d0022 0x85c396809d0749 0xcf44368275021e) (w 0x6603980190712 0xe2400484010f35 0x6419e85330046 0x24e28981bc8033)))) (q (q (q (w 0xcf443680190e5a 0x94200cc0730712 0x6404980e3067a 0x1ce01682148033) (w 0x24e3e187a30339 0x27642a81bf0845 0xc61a0833f0061 0x1c4a01cc0390445)) (q (w 0x3dc3ae40b783a6 0x38e293813e81b7 0x3fc33680ad0dd1 0x3e6293814e815b) (w 0xab2060c38d0181 0x14941c580ab024a 0x87a055c00305b2 0xc0c03d40ff82b6))) (q (q (w 0x43e20086a280f7 0x44634c80850cf1 0x44e28b83df06cd 0x2ea04bc465012d) (w 0x2b205dc333040a 0x1204056411583be 0x1061f280408233 0x48e08f83c10391)) (q (w 0x5f2092c4a309c5 0x51415b412b8346 0x2f405f80150d5e 0x2fe07b8160817b) (w 0x31e06382530749 0x1b4a098c4790f49 0x774396413383c2 0x1aac07880d88273))))))) (q (q (q (q (q (q (w 0x18da09fc25d0272 0x3640a6c6ad01e6 0x38c369415f827e 0x4fc0ac862f0142) (w 0x32435340e382be 0x4fc0ac85df0bc6 0xa4439640d981b2 0x1cc31780d902b3)) (q (w 0x182405680e30bce 0x78c39640ad8266 0xb5c0f186a281b3 0x38e05682d305ba) (w 0xb7416982530d45 0x282099c0ad05ae 0x78428b80d7052e 0x4fc13186a30266))) (q (q (w 0x2b416982dd05ae 0x53431740a18c12 0x182407186350142 0x56413b40a1827e) (w 0xb4c30482dd005e 0xbe05080ad05ae 0xb7435180c90219 0xbc05682d705a6)) (q (w 0x38c31a80a10bce 0x28609880d6805f 0x1a8c050802f0bbd 0x182416e813f04c6) (w 0x94c05682d705a6 0x286121887c805f 0x2a054c4650151 0x143f1400b868a)))) (q (q (q (w 0x32e0a080ca815b 0x32a017c02f0e59 0x14442c9843f02ee 0x38e08e81e481af) (w 0x18dc05880630c4d 0x11fc1c786070792 0x36431a802f03ba 0x181a031c72d0bc6)) (q (w 0x704102811d8272 0xbc08f80c900c6 0x18e06c86350112 0x1cb406bc47501ad) (w 0x98c09f80630bbe 0x4c60ee860680c7 0x18e39680630219 0x4a431b81030261))) (q (q (w 0x18d409f81e9014a 0x18c2f3833d01b2 0x3ec00a40638e5a 0x4e430380d90c6a) (w 0x172c2a088c6802b 0x17e419d826f0fe6 0xa4c1d884270bb2 0x12c03c8123032a)) (q (w 0x11d408c85e30bbe 0xcc429c813708ba 0x144c09486310a06 0x18bc2db82570006) (w 0x181c017820500c6 0x1f406c86350272 0x4fc00a83e106ba 0xe5439640158e5a))))) (q (q (q (q (w 0x40c31a4015802a 0x5431b811d01b2 0xb0c443810a802b 0x18dc32a8329073e) (w 0x11fc30383c90202 0x177c06485e303ba 0x1cb4001810d01ae 0xbc03180150bce)) (q (w 0x36431a8263027e 0x54129872c802b 0x18e202810e805f 0x4c0078009005d) (w 0x3e1c581b68013 0x4e038803300dd 0xbdc0ba801f0195 0x7e19184a10882))) (q (q (w 0xce1e883dd11ed 0x118c09a889b11e5 0x7fc1dc40718526 0x32e0f1875c814b) (w 0x231c0d687f3046d 0xd4424c83c30aa6 0x1f5c30787d30996 0x9cc2e085c70b92)) (q (w 0x47c3e781c104e2 0x1cc199842708c2 0x1264090843081af 0x3ee00b870481b3) (w 0x12bc09382810185 0x139409288e08187 0x52080c31b098a 0x14aa081c007001a)))) (q (q (q (w 0x30c00a80c50072 0xa0c25484e711c2 0x2c28385090206 0xc8c2968407108e) (w 0x164120857f0012 0xf7413f801e8017 0xbac470850509ee 0x7e12c8008802b)) (q (w 0x7a01cc8550011 0x7e1c188550342 0x215442b80410011 0x1c006802e8083) (w 0x5c34440078022 0x46065867c801b 0x8d4118815b0d1d 0x30e03e80de805f))) (q (q (w 0x316251805d0255 0x74c14181a30015 0x5e4278811a8017 0x2aa065c461023e) (w 0x81401d410384f2 0x42e46880088077 0x42a087c1e3017d 0xefc007c00f0206)) (q (w 0xc9400441038716 0x40c087410b863a 0x198a087c3a50207 0xc8c031411b81ea) (w 0x37a04ec09d083a 0x1bc067806902ae 0x33e02f83270026 0x6440d280c30075)))))) (q (q (q (q (q (w 0x92c02f80cf0496 0x1dc4191811b0ede 0xfcc202840700c6 0x30201dc38d013a) (w 0xc6c19186a30686 0x43c1c6803b0836 0x40c1df80f70eba 0x3f201dc10301da)) (q (w 0xec117409d841a 0x1a1a060c03b062a 0x30606080c38e02 0xec067c0770e25) (w 0x84403580e081fb 0x27c002831100b6 0xefc1c487b0800b 0xf3400f874880d7))) (q (q (w 0x1c4c00b876f0d3e 0x18204fc0c10076 0x1a1c1df80e19166 0x9426841038182) (w 0x198c14f81a700be 0x18c19184a101de 0x1d8c0818405080e 0x27c00f87490192)) (q (w 0x1ac39e868701fa 0x96060803b0e26 0x18204fc0e10d0d 0x12842738061834e) (w 0x119c04f80630646 0x1d240648763004a 0x1ac39e80fd003e 0xec1df87130d0e)))) (q (q (q (w 0xe2c00740258182 0x1254027814a801f 0x47c17584dd0322 0x228c1ba828a809f) (w 0x304007802480d7 0x1c4c0ed800f877e 0xe3402040258076 0x3c0f180248077)) (q (w 0x960038260801f 0x23d2020c007091d 0x1c0c2409f800e 0x6e003801a8183) (w 0x2f2070c0070351 0x1c05140bd800e 0x3f600382988147 0xa7a003c0070015))) (q (q (w 0x2e009806f048e 0x1e3b880a3000d 0x1a1a037c01f0185 0x45c06240a381de) (w 0x13c414d8055013e 0x1e8c049835103f6 0x1a5202ac0890f86 0x165c2bb809d096e)) (q (w 0x57410f87670bea 0x1cac3b4800f05f2 0x17c00540c58a7a 0x2e0d3832f0942) (w 0x15dc04f84b30249 0x1f3406281fb0536 0x39c00580631166 0x19240f680b301d2))))) (q (q (q (q (w 0xcbc0d380550b3e 0x3c29e80a30cc6 0x30c38980170ede 0x1d2406487630112) (w 0x33c343873d00de 0x1d8c00383010d3e 0x1cf403787490192 0x33c38980c30d0e)) (q (w 0x1c01483c6800f 0x76c003c3a50186 0x15606d80298e26 0x152014c0ed0051) (w 0x1e00380290076 0x7740034029821a 0x1b202ac2e30077 0x15438481af003e))) (q (q (w 0xa601480070076 0xa201dc1af017d 0x3dc014405581e2 0x18c00f867c80c7) (w 0x216c333401f80aa 0x9c01c40638222 0x19f41c580ab00c6 0x165c024865101ee)) (q (w 0x19e40cf86130b6a 0x19fc231811f003e 0x43402a86810cee 0xa400380030076) (w 0x61c03588e8803f 0x13c26881890316 0xf9432b88af008e 0x434230813b004e)))) (q (q (q (w 0x1c2c03a80890046 0x6bc38284fb09fa 0x1c2400c8329037a 0x1494001870d01e6) (w 0x7741c7847f0522 0x660788007003e 0x19f411c820b0ef1 0x155c31c86451002)) (q (w 0x1a2c344853d040a 0xa4400780190ce2 0x3e003801f03ba 0x42200cc47f0161) (w 0x3c00c81dd01e6 0x640e18007003e 0x1c00f81dd001e 0x1daa003c00703c6))) (q (q (w 0x134066859d09e2 0x1d4c04180770096 0x3e34380070e7a 0x11dc02b82250d45) (w 0x3f40fd80d70ec6 0x1d4c3b4872b04aa 0xc6407e4019800e 0xc2403380fc803f)) (q (w 0xd04018809f004a 0x146c005836302e6 0xf8435d88b3000a 0x3642b885ca800b) (w 0x1d8c213811f11f2 0x33403e807f000a 0x165c30686630086 0x17e413280ef0b4a)))))))) (q (q (q (q (q (q (w 0xffc2ca87810c02 0x118c02587690e56 0x1a7c39e81f30e92 0x1d7400b876f001e) (w 0x1d4c05a80cf014e 0x163898687000e 0x1a8c26380150141 0x14b402c824d01fa)) (q (w 0xf8400287710482 0x1a7c39e81f30e92 0x5c3b78767001e 0x1c3a980b5019e) (w 0x29c3ae87130d0e 0x16343871300c2 0x7c27384a3013d 0x1142d4400b88ce))) (q (q (w 0x1e1c41b80a9052a 0x15b42d8857106de 0x167c2ce85a10f86 0x9a2007c11f0096) (w 0x6641b586c309da 0x16bc2d6860d0ada 0x2d414782950002 0x362000c4650096)) (q (w 0x15c40aa804509de 0x165c30680a90392 0x8cc30085f90b6a 0x10c066807f0002) (w 0x1d8c08f8465001e 0x3bc331832f0016 0x1da4395877107fe 0x1dbc0038753016a)))) (q (q (q (w 0x1c4c053875d002e 0x1a1c39e80cf0096 0xc0434f8005088a 0x236c44180408003) (w 0x14242a6821b027a 0x1ca412a80fd0a0a 0x425f82410af6 0xc0434f80050a62)) (q (w 0x1c4c34380610e26 0x27405284888003 0x18042c885970c9a 0x97c1cd83cb0786) (w 0xccc05a853d07fe 0x18400c40058112 0x143b8824100b2 0x1a7c34687490112))) (q (q (w 0x1cac3b380cf0602 0x1dbc34380070ea6 0x1c4c053875d002e 0x5ec2e9400f8002) (w 0x334451800b007a 0x180433185a5034e 0x1d24044877b01de 0xffc075869f0d1a)) (q (w 0x3c39180e10ee2 0x2d400082b10652 0x5c34380070ea6 0xe9438980a70eba) (w 0x3dc38981db0003 0x3e08a80008017 0x117423382b30ec5 0x130427184e5092a))))) (q (q (q (q (w 0x1c3a98333001e 0x100c08540158202 0x1c4a00bc41d0846 0x1da439581db0176) (w 0x1dc4039873d0002 0x1a200cc0070ea6 0x5bc02e88390026 0x4e07280df01aa)) (q (w 0x40ed80ed0e25 0x6600c8748803f 0x40ed80f50e25 0x25400d835e8047) (w 0xb94056851b017a 0x37416882d90616 0x5141cb80990696 0x16c144401b8136))) (q (q (w 0x104400982d50042 0x2640a2809b0036 0x7c03d81db072e 0x1d7419780070002) (w 0x8c33180190016 0x641df878e8033 0x1ec3b782050ea6 0x1d740ed8713000e)) (q (w 0x663b880010016 0x1a8c02f80d10025 0x198c19781071232 0x1ec0ed824d0046) (w 0x7c00c80070002 0x52009c00b0eba 0x3040118663034a 0x1f343a489130636)))) (q (q (q (w 0x4c1df83e107ca 0x1d7439e801f0032 0x198a009c00f0016 0xac04840158046) (w 0x14435880d300fa 0x93c04581910326 0x19242e885970c76 0x81443382390c9e)) (q (w 0x14f400f81db0e26 0xcac029807b0ede 0x1da43958771002a 0xe8400780070ea6) (w 0x2c3ae80010026 0x54c48b86fa801f 0x1d74009800f003e 0x32000c0010016))) (q (q (w 0x80c33d400b83c6 0x3e0018212801b 0x4e00080070b89 0x4a00ac10d0001) (w 0x774000401381e2 0x3e00780008033 0x884075803f1231 0x3cc00c8709072a)) (q (w 0x7200dc0f10002 0x1c1200ec02d01f6 0x77438686ff000a 0x85400080150006) (w 0x1c00980f3003a 0x2bc00040058036 0x192c039401b8036 0x1600280130036)))))) (q (q (q (q (q (w 0x88400b83e10275 0x6438b8709072a 0x14000881d01e6 0x540fa800e802f) (w 0xaba007c0170026 0x32c13282c3006a 0x53c462870b09ee 0x3cc384839f0652)) (q (w 0x1c0c38b870d08fe 0x5c044800f03ba 0x149c00a8003000e 0x1607880050002) (w 0x3e002892f0001 0x3a009c1e30001 0x4642c3401781ee 0x6600080050022))) (q (q (w 0x16bc02489190ca1 0x1433f811f00f2 0x41422e811303f6 0xe5415883df0292) (w 0x2c24381e30002 0x14008800103ee 0x19fc04b84f28017 0x1a2c293853908ea)) (q (w 0xe542898007001a 0x140ee8487040a 0x400581e30002 0x1400b80110032) (w 0xcc04380088017 0x141ca8259048a 0x4400581e30002 0x2e0008005002e)))) (q (q (q (w 0x2c0f1821d0ced 0x43f48001000a 0x51c05d400b800a 0x1a0c0058073001e) (w 0x660028007001a 0x12e435f80650305 0x12d434a802f0c32 0x1fcc03884490db6)) (q (w 0x29413684ef035a 0x1f0c37781bb11a6 0x3c1028333028e 0xa4c341800b00e6) (w 0x1a042318007001a 0x5400280010006 0x22cc36d82be8037 0x23cc1f983fd0172))) (q (q (w 0x17642fc87750d42 0x118c14982b10666 0x23cc2eb83ce803b 0x50c0dc401f88c6) (w 0x4b417e84ef0896 0x176c30d82b50572 0x23c1fe87750bfa 0x204046834d003e)) (q (w 0xf0c00e87c30036 0x4419983bf0796 0x1cc0078205002e 0x3414986830016) (w 0xc3408463000e 0x6e00a80050002 0x6ec0e088d301c5 0x24c2fa86170b2e))))) (q (q (q (q (w 0x3c10281470f16 0xa4c341800b00e6 0x1a042318007001a 0x5400280010006) (w 0x186c21284bc803b 0x126c2fe843902a2 0xfe42ac8775092a 0x1b6c31086250a7e)) (q (w 0x3c102814701fe 0x118c149868300e6 0x11d400a80030d02 0x204000867f0a22) (w 0x99c132863b003a 0x3419987a3069e 0x1400c801b000e 0x248c0dc401f8016))) (q (q (w 0x22010c4ef084a 0xaec367812f020e 0x186c22388810966 0xff43ba85fd0bb6) (w 0x84038801f05f2 0x1f0c3d1834f04ca 0x3c10282b10666 0x118c006829300e6)) (q (w 0x11d400a80030d02 0x214000867f0a22 0x1a2c005801b003a 0x1c00b80110032) (w 0x3a43504009800a 0xccc00485f90eea 0x1a04003800d0016 0x2600280010006)))) (q (q (q (w 0x1a04004801b03f1 0x3400580010006 0x78c00a8007000a 0x3e400040098002) (w 0x42007c0050cee 0x19c433f800f01ee 0x14000800903ba 0x144008000801f)) (q (w 0x79c33a85f6802f 0xf2c1e1834d0832 0x11841998073077e 0x1a2a00cc08d0102) (w 0xb6c01b401b8f1e 0x1e5419480190036 0x35c04280170022 0x814007842d002a))) (q (w 0x1a0c33b867108fe 0xb40a380030d02 0x14006800b00e6 0x400481dd000e) (w 0x2dc06380018026 0x82530002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h64 h91 h92 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543418 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1511,Z2409,Z3724⟩,⟨Z469,Z1757,(R u120 Z2691 120),Z3933⟩,⟨(R u16 Z794 16),(R u101 Z1986 101),(R u121 Z2936 121),Z4066⟩,⟨(R u21 Z1130 21),Z2222,(R Z3262 u128 128),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1544,(R (R Z2486 u80 80) u128 128),Z3813⟩,⟨Z504,Z1799,(R u120 Z2791 120),Z3981⟩,⟨Z901,(R u120 Z2049 120),(R u121 Z3026 121),Z4085⟩,⟨Z1222,Z2267,Z3436,Z1222⟩⟩,⟨⟨Z151,(R u91 Z1586 91),Z2592,Z3878⟩,⟨(R u91 Z548 91),Z1855,(R u120 Z2838 120),Z4000⟩,⟨Z989,(R u121 Z2100 121),(R u57 Z3112 57),Z4114⟩,⟨(R (R Z1314 u28 28) u58 58),Z2330,Z3563,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1703 65) 101),Z2651,Z3912⟩,⟨(R Z719 u80 80),(R u37 Z1907 37),(R u120 Z2908 120),Z4022⟩,⟨(R u85 Z1066 85),Z2167,Z3202,Z4143⟩,⟨(R u92 (R u91 Z1429 91) 92),Z2368,Z3665,(R u92 (R u91 Z1429 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1516,Z2416,Z3763⟩,⟨Z475,Z1761,(R u37 (R u21 Z2716 21) 37),Z3938⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),(R u121 Z2941 121),Z4070⟩,⟨(R u85 Z1168 85),Z2254,Z3321,(R u85 Z1168 85)⟩⟩,⟨⟨Z87,Z1548,(R u121 Z2516 121),Z3825⟩,⟨Z509,Z1811,(R u120 Z2795 120),Z3987⟩,⟨Z929,(R u120 Z2054 120),(R u121 Z3036 121),Z4093⟩,⟨Z1229,Z2272,Z3501,Z1229⟩⟩,⟨⟨Z160,(R Z1603 u79 79),(R Z2618 u59 59),Z3882⟩,⟨Z565,Z1870,(R u120 Z2842 120),Z4004⟩,⟨(R Z1013 u28 28),Z2112,(R u121 Z3138 121),(R Z4121 u60 60)⟩,⟨Z1339,Z2341,Z3569,Z1339⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1724,Z2675,Z3920⟩,⟨(R u16 (R u15 Z731 15) 16),(R u101 Z1932 101),(R u57 Z2924 57),(R Z4031 u60 60)⟩,⟨(R u21 Z1080 21),(R (R Z2191 u44 44) u59 59),(R Z3208 u128 128),(R Z4156 u60 60)⟩,⟨(R u85 Z1475 85),Z2372,Z3696,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1529,(R Z2434 u79 79),Z3782⟩,⟨Z486,Z1771,(R u101 (R u85 Z2745 85) 101),Z3944⟩,⟨(R u85 (R u65 Z868 65) 85),Z2016,(R u121 Z2974 121),Z4074⟩,⟨Z1182,Z2259,Z3328,Z1182⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z1556 15),(R Z2563 u58 58),Z3854⟩,⟨Z516,Z1818,Z2804,Z3992⟩,⟨Z936,Z2064,(R u121 (R u91 Z3040 91) 121),Z4102⟩,⟨(R u121 Z1271 121),(R u37 Z2287 37),Z3512,(R u121 Z1271 121)⟩⟩,⟨⟨Z180,(R u92 Z1633 92),Z2639,Z3895⟩,⟨(R u92 Z607 92),(R u101 Z1889 101),Z2858,(R Z4011 u60 60)⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),Z3158,Z4128⟩,⟨(R u91 Z1393 91),Z2356,Z3619,(R u91 Z1393 91)⟩⟩,⟨⟨(R Z405 u80 80),Z1729,Z2681,Z3925⟩,⟨(R u16 (R u15 Z783 15) 16),(R u101 Z1938 101),(R u57 Z2928 57),Z4038⟩,⟨(R u85 Z1106 85),Z2201,(R (R Z3232 u59 59) u64 64),(R Z4166 u60 60)⟩,⟨(R u85 Z1487 85),Z2380,Z3712,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1539,(R Z2482 u128 128),Z3787⟩,⟨Z496,Z1785,Z2771,Z3950⟩,⟨Z894,(R u120 Z2043 120),(R u121 Z2979 121),Z4079⟩,⟨(R Z1206 u56 56),Z2263,Z3341,(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z129 65),(R u15 Z1563 15),Z2588,Z3873⟩,⟨(R u15 Z525 15),(R Z1842 u44 44),Z2825,Z3996⟩,⟨(R u91 Z971 91),(R u57 Z2076 57),(R Z3099 u128 128),Z4107⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 Z2317 101),Z3521,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z193,(R u37 (R u1 Z1666 1) 37),Z2645,Z3904⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1895 101),(R u120 Z2897 120),Z4015⟩,⟨(R u85 Z1061 85),Z2154,(R Z3183 u58 58),Z4134⟩,⟨(R u92 (R u91 Z1425 91) 92),Z2362,Z3653,(R u92 (R u91 Z1425 91) 92)⟩⟩,⟨⟨(R u65 Z450 65),Z1752,(R u120 Z2686 120),Z3929⟩,⟨(R u16 Z788 16),Z1958,(R u121 Z2932 121),(R Z4047 u60 60)⟩,⟨(R u85 Z1111 85),Z2218,(R Z3258 u128 128),(R u85 Z1111 85)⟩,⟨Z1496,(R u15 Z2395 15),Z3718,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1512,Z2411,Z3746⟩,⟨Z471,Z1758,Z2693,Z3934⟩,⟨(R u16 Z796 16),(R u101 Z1995 101),(R u121 Z2937 121),Z4067⟩,⟨Z1154,Z2250,Z3317,Z1154⟩⟩,⟨⟨(R u65 Z69 65),Z1545,(R (R Z2487 u80 80) u128 128),Z3817⟩,⟨Z505,Z1800,(R u120 Z2792 120),Z3982⟩,⟨Z903,(R u120 Z2051 120),(R u121 Z3027 121),Z4086⟩,⟨(R u120 Z1223 120),Z2268,Z3437,(R u120 Z1223 120)⟩⟩,⟨⟨Z156,Z1588,Z2593,Z3879⟩,⟨(R u91 Z554 91),Z1865,(R u120 Z2839 120),Z4001⟩,⟨Z992,(R u121 Z2102 121),(R u57 Z3118 57),Z4115⟩,⟨(R u92 Z1325 92),Z2335,Z3564,(R u92 Z1325 92)⟩⟩,⟨⟨(R Z297 u69 69),(R u101 (R u65 Z1704 65) 101),Z2657,(R Z3915 u60 60)⟩,⟨(R Z720 u80 80),(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128),Z4023⟩,⟨(R u85 Z1069 85),Z2168,(R Z3205 u128 128),(R Z4145 u60 60)⟩,⟨(R u92 (R u91 Z1430 91) 92),Z2369,Z3666,(R u92 (R u91 Z1430 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1517,(R Z2430 u79 79),Z3775⟩,⟨Z478,Z1763,(R u37 (R u21 Z2719 21) 37),Z3939⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1999 101),(R u121 Z2942 121),Z4071⟩,⟨(R u85 Z1170 85),Z2255,Z3322,(R u85 Z1170 85)⟩⟩,⟨⟨Z88,Z1549,Z2537,Z3830⟩,⟨Z511,Z1813,Z2796,Z3988⟩,⟨Z930,Z2055,(R u121 Z3037 121),(R Z4097 u60 60)⟩,⟨(R u57 Z1242 57),Z2273,Z3505,(R u57 Z1242 57)⟩⟩,⟨⟨Z161,Z1606,(R Z2619 u59 59),Z3883⟩,⟨(R u16 Z570 16),(R u37 Z1873 37),Z2849,Z4005⟩,⟨(R Z1015 u28 28),Z2117,(R u121 Z3143 121),Z4123⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2346,Z3570,(R u92 (R u91 Z1372 91) 92)⟩⟩,⟨⟨(R Z401 u80 80),Z1726,Z2676,Z3921⟩,⟨(R u16 (R u15 Z778 15) 16),(R u101 Z1934 101),(R u57 Z2925 57),Z4033⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3209,(R Z4157 u60 60)⟩,⟨(R u85 Z1478 85),Z2373,Z3707,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1530,Z2435,Z3783⟩,⟨Z489,Z1773,(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨(R u85 (R u65 Z873 65) 85),Z2022,(R u121 Z2975 121),(R Z4076 u60 60)⟩,⟨Z1187,Z2260,Z3333,Z1187⟩⟩,⟨⟨(R u65 Z115 65),Z1557,(R Z2565 u58 58),Z3861⟩,⟨(R u15 Z517 15),Z1822,Z2806,Z3993⟩,⟨Z943,(R u57 Z2067 57),(R u121 (R u91 Z3041 91) 121),Z4104⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u101 Z2304 101),Z3514,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z185,(R u92 Z1643 92),Z2641,Z3898⟩,⟨(R Z613 u80 80),(R u101 Z1890 101),(R u120 Z2886 120),(R Z4012 u60 60)⟩,⟨(R u21 Z1045 21),(R (R Z2141 u44 44) u58 58),Z3166,(R Z4130 u60 60)⟩,⟨(R u92 (R u91 Z1421 91) 92),Z2358,Z3620,(R u92 (R u91 Z1421 91) 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1732,Z2682,Z3926⟩,⟨(R u16 (R u15 Z784 15) 16),(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4039⟩,⟨(R u85 Z1107 85),Z2203,(R (R Z3234 u59 59) u64 64),Z4167⟩,⟨(R u85 Z1488 85),Z2382,Z3713,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1540,(R Z2483 u80 80),Z3789⟩,⟨Z498,Z1791,(R Z2776 u56 56),Z3952⟩,⟨Z896,(R u120 Z2045 120),(R u121 Z2980 121),Z4080⟩,⟨Z1216,Z2264,Z3412,Z1216⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1580 91),Z2589,Z3874⟩,⟨(R u15 Z530 15),(R Z1843 u44 44),(R Z2829 u56 56),Z3997⟩,⟨(R u91 Z979 91),(R u57 Z2080 57),Z3105,Z4108⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 Z2320 101),Z3524,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1672 1) 37),Z2646,Z3905⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1896 101),(R u120 Z2898 120),Z4016⟩,⟨(R u85 Z1062 85),Z2164,Z3193,Z4135⟩,⟨(R u92 (R u91 Z1426 91) 92),Z2365,Z3656,(R u92 (R u91 Z1426 91) 92)⟩⟩,⟨⟨Z455,Z1753,Z2687,Z3930⟩,⟨(R u16 Z789 16),(R u37 Z1959 37),(R u121 Z2933 121),Z4048⟩,⟨(R u85 Z1112 85),Z2219,(R Z3259 u128 128),(R u85 Z1112 85)⟩,⟨Z1500,Z2399,Z3719,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1513,Z2413,Z3749⟩,⟨Z472,Z1759,Z2697,Z3935⟩,⟨(R u16 Z797 16),(R u101 Z1996 101),(R u121 Z2939 121),Z4068⟩,⟨(R u85 Z1156 85),Z2251,Z3318,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1546,Z2488,Z3821⟩,⟨Z506,Z1801,(R u120 Z2793 120),Z3983⟩,⟨Z927,Z2052,(R u121 Z3028 121),Z4088⟩,⟨(R u120 Z1224 120),Z2269,Z3439,(R u120 Z1224 120)⟩⟩,⟨⟨Z157,(R u91 Z1592 91),Z2594,Z3880⟩,⟨(R u91 Z558 91),Z1866,(R u120 Z2840 120),Z4002⟩,⟨(R Z1010 u28 28),(R u121 Z2106 121),(R u121 Z3132 121),Z4116⟩,⟨(R u92 Z1326 92),Z2339,Z3566,(R u92 Z1326 92)⟩⟩,⟨⟨(R u15 Z320 15),Z1712,Z2663,Z3917⟩,⟨(R Z723 u80 80),(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128),Z4024⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2169,(R Z3206 u128 128),Z4147⟩,⟨(R u92 Z1446 92),Z2370,Z3668,(R u92 Z1446 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1518,(R Z2431 u79 79),Z3776⟩,⟨Z479,Z1765,(R u101 (R u85 Z2736 85) 101),Z3941⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),(R u121 Z2945 121),Z4072⟩,⟨(R u85 Z1171 85),Z2256,Z3325,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1552,Z2541,Z3833⟩,⟨Z512,Z1814,Z2797,Z3989⟩,⟨Z931,(R u120 Z2056 120),(R u121 (R u91 Z3038 91) 121),(R Z4098 u60 60)⟩,⟨(R u57 Z1245 57),(R u37 Z2278 37),Z3508,(R u57 Z1245 57)⟩⟩,⟨⟨Z172,(R u16 Z1609 16),Z2630,Z3885⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1879 37),Z2850,Z4007⟩,⟨(R u92 Z1026 92),Z2135,(R u121 Z3144 121),Z4124⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2348,Z3614,(R u92 (R u91 Z1373 91) 92)⟩⟩,⟨⟨Z402,Z1727,(R u120 Z2678 120),Z3922⟩,⟨(R u16 (R u15 Z780 15) 16),(R u101 Z1936 101),(R u57 Z2926 57),Z4035⟩,⟨(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),(R Z3210 u128 128),Z4161⟩,⟨(R u85 Z1481 85),Z2374,Z3708,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1533,Z2466,Z3784⟩,⟨Z492,Z1774,Z2753,Z3948⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2035 u56 56),(R u121 Z2977 121),Z4077⟩,⟨Z1193,Z2261,Z3337,Z1193⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1561 15),(R Z2567 u58 58),Z3866⟩,⟨(R u15 Z519 15),(R Z1839 u44 44),Z2823,Z3994⟩,⟨Z946,(R u57 Z2070 57),(R u92 Z3088 92),Z4105⟩,⟨Z1288,(R u101 Z2307 101),Z3515,Z1288⟩⟩,⟨⟨Z191,(R (R Z1656 u80 80) u128 128),Z2642,Z3899⟩,⟨Z654,(R u101 Z1891 101),(R u120 Z2888 120),Z4013⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2142 u58 58),(R (R Z3180 u58 58) u64 64),Z4132⟩,⟨(R u92 (R u91 Z1423 91) 92),Z2359,Z3651,(R u92 (R u91 Z1423 91) 92)⟩⟩,⟨⟨(R u65 Z443 65),Z1749,(R u120 Z2684 120),Z3927⟩,⟨(R u16 (R u15 Z785 15) 16),(R u101 Z1941 101),(R u121 Z2930 121),Z4041⟩,⟨(R u85 Z1108 85),Z2214,(R (R Z3236 u59 59) u64 64),(R u85 Z1108 85)⟩,⟨(R u85 Z1490 85),Z2388,Z3715,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1541,(R (R Z2484 u80 80) u128 128),Z3792⟩,⟨Z500,Z1796,(R Z2777 u56 56),Z3953⟩,⟨Z897,Z2046,(R u121 Z2981 121),Z4082⟩,⟨(R u120 Z1217 120),Z2265,Z3432,(R u120 Z1217 120)⟩⟩,⟨⟨Z141,Z1583,Z2590,Z3875⟩,⟨(R u91 Z541 91),(R Z1844 u44 44),(R Z2830 u56 56),Z3998⟩,⟨(R u91 Z980 91),(R u121 Z2093 121),(R u57 Z3106 57),(R Z4111 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2325,Z3539,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1692 65) 101),Z2647,Z3906⟩,⟨Z671,(R u101 Z1898 101),(R (R u120 Z2906 120) u128 128),Z4019⟩,⟨(R u85 Z1064 85),Z2165,Z3194,(R Z4138 u60 60)⟩,⟨(R u92 (R u91 Z1427 91) 92),Z2366,Z3658,(R u92 (R u91 Z1427 91) 92)⟩⟩,⟨⟨Z459,Z1754,Z2688,Z3931⟩,⟨(R u16 Z790 16),(R u37 Z1961 37),(R u121 Z2934 121),Z4049⟩,⟨Z1128,Z2220,(R Z3260 u128 128),Z1128⟩,⟨Z1501,(R u15 Z2400 15),Z3721,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1515,Z2414,Z3756⟩,⟨Z473,Z1760,(R u37 (R u21 Z2710 21) 37),(R Z3937 u60 60)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),(R u121 Z2940 121),Z4069⟩,⟨(R u85 Z1159 85),Z2252,Z3319,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1547,(R u57 Z2490 57),Z3823⟩,⟨Z508,Z1808,(R u120 Z2794 120),Z3984⟩,⟨Z928,(R u120 Z2053 120),(R u121 (R u91 Z3029 91) 121),Z4090⟩,⟨(R u120 Z1228 120),Z2271,Z3500,(R u120 Z1228 120)⟩⟩,⟨⟨Z158,(R u91 Z1597 91),(R Z2615 u59 59),Z3881⟩,⟨(R Z560 u79 79),Z1869,(R u120 Z2841 120),Z4003⟩,⟨(R Z1011 u28 28),(R u121 Z2109 121),(R u121 Z3137 121),Z4119⟩,⟨(R u92 Z1328 92),Z2340,Z3568,(R u92 Z1328 92)⟩⟩,⟨⟨Z332,Z1723,(R u120 Z2674 120),Z3918⟩,⟨(R u16 (R u15 Z730 15) 16),(R u37 Z1913 37),(R (R u120 Z2911 120) u128 128),Z4025⟩,⟨Z1076,Z2170,(R Z3207 u128 128),(R Z4151 u60 60)⟩,⟨Z1447,Z2371,Z3670,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1519,(R Z2433 u79 79),Z3780⟩,⟨Z481,Z1770,(R u101 (R u85 Z2742 85) 101),Z3942⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,(R u121 Z2973 121),Z4073⟩,⟨Z1180,Z2257,Z3327,Z1180⟩⟩,⟨⟨(R u1 Z103 1),Z1553,(R Z2562 u58 58),Z3835⟩,⟨(R u15 Z513 15),Z1817,Z2798,Z3991⟩,⟨Z932,(R u120 Z2057 120),(R u121 Z3039 121),Z4100⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u37 Z2281 37),Z3509,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z178,(R (R Z1628 u28 28) u64 64),Z2636,Z3886⟩,⟨(R u92 Z605 92),(R u37 (R Z1888 u5 5) 37),Z2851,Z4008⟩,⟨(R u92 Z1030 92),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),Z4125⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2353,Z3615,(R u92 (R u91 Z1375 91) 92)⟩⟩,⟨⟨(R Z403 u80 80),Z1728,(R u120 Z2679 120),Z3923⟩,⟨(R u16 (R u15 Z782 15) 16),(R u101 Z1937 101),(R u57 Z2927 57),Z4037⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3211,(R Z4165 u60 60)⟩,⟨(R u85 Z1482 85),Z2375,Z3710,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨Z35,Z1536,Z2472,Z3786⟩,⟨Z495,Z1782,Z2770,Z3949⟩,⟨Z883,Z2042,(R u121 Z2978 121),Z4078⟩,⟨Z1199,Z2262,Z3339,Z1199⟩⟩,⟨⟨(R u65 Z128 65),Z1562,Z2586,Z3868⟩,⟨Z521,(R Z1840 u44 44),Z2824,Z3995⟩,⟨(R Z962 u27 27),(R u57 Z2074 57),(R u92 Z3094 92),Z4106⟩,⟨Z1296,(R u101 Z2313 101),Z3517,Z1296⟩⟩,⟨⟨Z192,Z1659,Z2644,Z3903⟩,⟨Z663,(R u101 Z1894 101),(R u120 Z2889 120),Z4014⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4133⟩,⟨(R u92 (R u91 Z1424 91) 92),Z2361,Z3652,(R u92 (R u91 Z1424 91) 92)⟩⟩,⟨⟨(R u65 Z449 65),Z1750,(R u120 Z2685 120),Z3928⟩,⟨(R u16 (R u15 Z787 15) 16),Z1957,(R u121 Z2931 121),Z4042⟩,⟨(R u85 Z1109 85),Z2217,(R Z3237 u59 59),(R u85 Z1109 85)⟩,⟨(R u85 Z1493 85),(R u15 Z2389 15),Z3716,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1542,(R (R Z2485 u80 80) u128 128),Z3810⟩,⟨Z503,Z1797,(R u120 Z2790 120),(R Z3958 u60 60)⟩,⟨Z898,Z2048,(R u121 Z2982 121),Z4084⟩,⟨(R u120 Z1218 120),Z2266,Z3433,(R u120 Z1218 120)⟩⟩,⟨⟨Z149,(R u91 Z1584 91),Z2591,Z3876⟩,⟨(R u91 Z546 91),Z1849,(R u120 Z2837 120),Z3999⟩,⟨(R u91 Z982 91),(R u121 Z2096 121),(R u57 Z3111 57),Z4113⟩,⟨(R Z1313 u58 58),Z2329,Z3545,(R Z1313 u58 58)⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1698 65) 101),Z2650,Z3909⟩,⟨(R Z718 u80 80),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2907 120) u128 128),Z4021⟩,⟨(R u85 Z1065 85),Z2166,Z3201,Z4140⟩,⟨(R u92 (R u91 Z1428 91) 92),Z2367,Z3661,(R u92 (R u91 Z1428 91) 92)⟩⟩,⟨⟨Z462,Z1755,(R u120 Z2690 120),Z3932⟩,⟨(R u16 Z793 16),(R u101 Z1985 101),(R u121 Z2935 121),Z4065⟩,⟨Z1129,Z2221,(R Z3261 u128 128),Z1129⟩,⟨Z1507,(R u15 Z2401 15),Z3722,Z1507⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
