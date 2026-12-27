import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2707819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349643374616) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 14832771277) (lf 7584210993)) (node (node (lf 110512261111943) (lf 16107462768) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 1540282755446358086) (lf 141304358969569)) (node (node (lf 86321931657349) (lf 1925187) (lf 86321931657349) (lf 86321931657349)) (lf 1116994424628740264) (lf 53332690034719) (lf 3326251)) (node (node (lf 120409073885339) (lf 16643981419) (lf 120409073885339) (lf 120409073885339)) (lf 125908377215173) (lf 15503769766) (lf 3309929))) (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (lf 828759099802173604) (lf 14027448463) (lf 1007699)) (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 91882494582086001678942224) (lf 123709622509769) (lf 3293443)) (node (node (lf 30238247673863) (lf 13422649416) (lf 30238247673863) (lf 30238247673863)) (lf 11658617006051033448476) (lf 140202833862875) (lf 3522875)) (node (lf 34636696870935) (lf 118211393167559) (lf 8120999977) (lf 3375481))) (node (node (node (lf 1006706695) (lf 876574) (lf 1006706695) (lf 1006706695)) (lf 1925295) (lf 62128917192721) (lf 3080313)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 1794139) (lf 3162391)) (node (node (lf 118207768879239) (lf 123159664394326) (lf 118207768879239) (lf 118207768879239)) (lf 8523341855) (lf 1585320401457348688) (lf 3342663)) (node (lf 319523) (lf 4899528713) (lf 13429734148749316948012) (lf 3383707))) (node (node (node (lf 13355901063) (lf 13422362659) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 8855446076609906966728) (lf 1720444884832075870)) (node (node (lf 46730922074131) (lf 131953610063926) (lf 46730922074131) (lf 46730922074131)) (lf 101717107859607) (lf 139103322218715) (lf 3359007)) (node (node (lf 101715094462601) (lf 139653010145376) (lf 101715094462601) (lf 101715094462601)) (lf 1597507) (lf 1876069) (lf 3490135)) (node (lf 99517145063557) (lf 630851) (lf 69826438291535) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469269532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 13758931085) (lf 132507192107217)) (node (node (lf 110511187370117) (lf 2064547) (lf 110511187370117) (lf 110511187370117)) (lf 16040452239) (lf 12617996332616565440534) (lf 141304224686305)) (node (node (lf 117108257235077) (lf 16107724912) (lf 117108257235077) (lf 117108257235077)) (lf 4094124083) (lf 69825498701903) (lf 3309873)) (node (node (lf 1286173) (lf 17046683755) (lf 1286173) (lf 1286173)) (lf 125908377182341) (lf 6913040457) (lf 3244399))) (node (node (node (lf 2483200005) (lf 1335326) (lf 2483200005) (lf 2483200005)) (lf 828759099802157192) (lf 16040845519) (lf 2072825)) (node (node (lf 17043571204103) (lf 136350717116456) (lf 17043571204103) (lf 17043571204103)) (lf 97318390276241) (lf 119311441666201) (lf 3416479)) (node (node (lf 47830836371475) (lf 16913072200) (lf 47830836371475) (lf 47830836371475)) (lf 139100905906333) (lf 140202699612375) (lf 3408193)) (node (lf 10551960982613777399830) (lf 127007083520135) (lf 7583899689) (lf 3473785))) (node (node (node (lf 1543626759) (lf 2064414) (lf 1543626759) (lf 1543626759)) (lf 3288703013) (lf 132506252353743) (lf 140754200232120)) (node (node (lf 1543675923) (lf 16912908340) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125460) (lf 14967087323) (lf 3326231)) (node (node (lf 819738705199775878) (lf 15772336214) (lf 819738705199775878) (lf 819738705199775878)) (lf 69823216672799) (lf 123710025212065) (lf 3293515)) (node (lf 1368227) (lf 114912455614661) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 14362001443) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 5704933395) (lf 141304358887647)) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (lf 104465954168982) (lf 123709890928845) (lf 3227941)) (node (node (lf 7969714099905612644488) (lf 131956697071716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 811075) (lf 130307497435301) (lf 3293533)) (node (lf 8412526040113556504708) (lf 1794253) (lf 140203907735783) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 2751782949) (lf 6376005711) (lf 132507057660081)) (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 7583703087) (lf 122060287959238) (lf 1157564759124345056)) (node (node (lf 7822230220957683957892) (lf 2064579) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819341499) (lf 52232909938719) (lf 3506485)) (node (node (lf 10478164998020038557708) (lf 139654083887216) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 8412670172895966150788) (lf 7584145449) (lf 3375473))) (node (node (node (lf 11074084997) (lf 548894) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 53331750412361) (lf 2072805)) (node (node (lf 44533509398543) (lf 12080144436) (lf 44533509398543) (lf 44533509398543)) (lf 797232803100295312) (lf 119311307448473) (lf 3383707)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 4228341815) (lf 1144037465621479630) (lf 3522881)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 1925227) (lf 3187075))) (node (node (node (lf 79187223900077411688054791) (lf 12080021539) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094009381) (lf 114912724066449) (lf 17249050861)) (node (node (lf 82814444134824463330082835) (lf 109963377180726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163456660) (lf 53332555817045) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 139652339056726) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015844192430) (lf 9445746397716005191888) (lf 3391829)) (node (lf 55528894308389) (lf 119310502125705) (lf 8855504637150434525356) (lf 116557896908816))) (node (node (node (lf 22541666164741) (lf 15301640227) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 1531274456545771588) (lf 140754603065534)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 101717107974297) (lf 123709890863261) (lf 3227943)) (node (node (lf 7969822190145161560200) (lf 15435915366) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 46734412161093) (lf 7449927719) (lf 3408225)) (node (lf 56628540153895) (lf 1794243) (lf 140203907735727) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 86321394720901) (lf 116559507521576) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 122060220711062) (lf 3195139)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 69825364418591) (lf 3424567)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 8121098341) (lf 3359091))) (node (node (node (lf 11074183301) (lf 14362001438) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 62128917192781) (lf 1876149)) (node (node (lf 97317584773257) (lf 117659824472116) (lf 97317584773257) (lf 97317584773257)) (lf 3959857203) (lf 136903761928345) (lf 3457297)) (node (node (lf 84023517546408279781031942) (lf 131955623329876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228309023) (lf 53332690051153) (lf 3260741)) (node (lf 123156108116112) (lf 4899528773) (lf 1007723) (lf 3309947))) (node (node (node (lf 13355786375) (lf 548899) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 132506252353737) (lf 16980353213)) (node (node (lf 84672462880915) (lf 125356540198966) (lf 84672462880915) (lf 84672462880915)) (lf 1396146124410372118) (lf 51132995575837) (lf 3277083)) (node (node (lf 153933305774088) (lf 15772418144) (lf 153933305774088) (lf 153933305774088)) (lf 21475344444) (lf 9445746397715736690848) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 936859236700815496) (lf 69826572574823) (lf 15771762704))) (node (node (node (lf 40134926082057) (lf 876579) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 1531274456545656852) (lf 141304359002361)) (node (node (lf 86321931657363) (lf 15301640259) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 9298154428528259072156) (lf 3195179)) (node (node (lf 10404368998033204142098) (lf 16913317990) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3539297)) (node (lf 100617059377319) (lf 6241787981) (lf 8855513644349823500462) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 16912678936) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 15906513101) (lf 7584194609)) (node (node (lf 84122371432581) (lf 16643981347) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 1540282755446358038) (lf 141304358904033)) (node (node (lf 99516339658901) (lf 1597547) (lf 99516339658901) (lf 99516339658901)) (lf 1116994424628740248) (lf 53332690001999) (lf 3457327)) (node (node (lf 102265051635858) (lf 16644923512) (lf 102265051635858) (lf 102265051635858)) (lf 117111478853765) (lf 130857387475110) (lf 3342697))) (node (node (node (lf 1409359877) (lf 16912711708) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 14966972615) (lf 1007667)) (node (node (lf 918828891648401540) (lf 11275165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 136904298930391) (lf 3318163)) (node (node (lf 47830433718279) (lf 15772221512) (lf 47830433718279) (lf 47830433718279)) (lf 103916399665309) (lf 123710025162959) (lf 3277117)) (node (lf 52228882882575) (lf 127007486189767) (lf 6778593321) (lf 3408249))) (node (node (node (lf 1543577607) (lf 1925150) (lf 1543577607) (lf 1543577607)) (lf 1532067) (lf 101553901283135817486237712) (lf 17249018073)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 6376104027) (lf 3211543)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 69823216705591) (lf 193520556818512) (lf 3162443)) (node (lf 417827) (lf 5436416069) (lf 139104396091621) (lf 3408255))) (node (node (node (lf 13356032135) (lf 13423108168) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 8855378520966094717072) (lf 1720444884832075838)) (node (node (lf 29139004465171) (lf 136351656640566) (lf 29139004465171) (lf 29139004465171)) (lf 105015642742935) (lf 123709890977949) (lf 3490079)) (node (node (lf 119309428007063) (lf 126459138850916) (lf 119309428007063) (lf 119309428007063)) (lf 565315) (lf 7315693605) (lf 3539287)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 69826438291503) (lf 10200793112)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 15906480269) (lf 132507192107185)) (node (node (lf 110512261111941) (lf 17046683683) (lf 110512261111941) (lf 110512261111941)) (lf 1450033) (lf 122610110881991) (lf 141303956250849)) (node (node (lf 117108525670533) (lf 16643981379) (lf 117108525670533) (lf 117108525670533)) (lf 4094124059) (lf 53332689936415) (lf 3375413)) (node (node (lf 51129237069845) (lf 17047576702) (lf 51129237069845) (lf 51129237069845)) (lf 8412670172896167502018) (lf 6913040425) (lf 3285391))) (node (node (node (lf 4630683653) (lf 11274616862) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 16040714383) (lf 2040037)) (node (node (lf 25840603766799) (lf 16912810024) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833321) (lf 136903762043033) (lf 3449251)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 851282596235411612) (lf 140202699579599) (lf 3440961)) (node (lf 10551960982613777399822) (lf 127008023109831) (lf 8120770601) (lf 3506553))) (node (node (node (lf 2617434119) (lf 17046683678) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 123709085573265) (lf 8523833435)) (node (node (lf 1812127763) (lf 139650057355316) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 14967070875) (lf 3375385)) (node (node (lf 963853893275631750) (lf 131955757547606) (lf 963853893275631750) (lf 963853893275631750)) (lf 69823216607263) (lf 123710025113761) (lf 3342667)) (node (lf 1351717) (lf 119310502125765) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 22541666164743) (lf 14362632278) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 6107619411) (lf 141304358887615)) (node (node (lf 29138736029701) (lf 13423370312) (lf 29138736029701) (lf 29138736029701)) (lf 101167352037526) (lf 139103322218709) (lf 3309861)) (node (node (lf 7969822190145161576596) (lf 136354743648356) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1614019) (lf 129757741613220) (lf 3211615)) (node (lf 1368103) (lf 1695939) (lf 132507192058063) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 7449747535) (lf 1153054011731837136)) (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (lf 3288703017) (lf 999917878962077846) (lf 1157564758855909600)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 12685107355) (lf 69825364451359) (lf 3522869)) (node (node (lf 88521223397525) (lf 16913465464) (lf 88521223397525) (lf 88521223397525)) (lf 1630279) (lf 8121016393) (lf 3457393))) (node (node (node (lf 13221568645) (lf 1597470) (lf 13221568645) (lf 13221568645)) (lf 483363) (lf 62128917192783) (lf 2072789)) (node (node (lf 44533509398537) (lf 13087703092) (lf 44533509398537) (lf 44533509398537)) (lf 1080961229026328744) (lf 136904298930377) (lf 3457287)) (node (node (lf 47832446984199) (lf 126458065109076) (lf 47832446984199) (lf 47832446984199)) (lf 4228341791) (lf 1144037465621446862) (lf 3547567)) (node (lf 123705863938193) (lf 8486466154191170060422) (lf 893035) (lf 3195259))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 132506252353741) (lf 17249050845)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 53332555767885) (lf 3522841)) (node (node (lf 153933305790484) (lf 125359358771296) (lf 153933305790484) (lf 153933305790484)) (lf 139650796044462) (lf 8302034753247350751392) (lf 3424597)) (node (lf 29140078338053) (lf 114912455598217) (lf 9298240007368015970476) (lf 117657408552976))) (node (node (node (lf 40133852209157) (lf 15302156388) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 1531274456545771540) (lf 140754602934462)) (node (node (lf 46732801187861) (lf 14362894422) (lf 46732801187861) (lf 46732801187861)) (lf 136901614297269) (lf 139103322218653) (lf 3309863)) (node (node (lf 1269787) (lf 15772467302) (lf 1269787) (lf 1269787)) (lf 55531042054213) (lf 6912794663) (lf 3440993)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 140203773452495) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 14027448519) (lf 1153054011731607728)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 7583703081) (lf 123709622509781) (lf 3227907)) (node (node (lf 17044108140551) (lf 123158724870216) (lf 17044108140551) (lf 17044108140551)) (lf 4094124085) (lf 69825364353055) (lf 3506487)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 7584129097) (lf 3391859))) (node (node (node (lf 13221666949) (lf 15033171998) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 53331750395921) (lf 1745077)) (node (node (lf 114910844690577) (lf 123157382692916) (lf 114910844690577) (lf 114910844690577)) (lf 3557187603) (lf 9150593986187843240136) (lf 3391763)) (node (node (lf 100615582834835) (lf 136353669906516) (lf 100615582834835) (lf 100615582834835)) (lf 8523341879) (lf 1585320401457348688) (lf 3293509)) (node (lf 123156108083344) (lf 40136939708425) (lf 1941739) (lf 3342715))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 123709085524113) (lf 1153060608667254972)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 12839366271999406604316) (lf 3326235)) (node (node (lf 88520954929301) (lf 131956428636256) (lf 88520954929301) (lf 88520954929301)) (lf 175926021685296) (lf 9445746396616225063072) (lf 3408215)) (node (lf 99517413531813) (lf 972888033719779464) (lf 69826572574799) (lf 131951059927056))) (node (node (node (lf 79791760605864921497911300) (lf 1335403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 990910679573102740) (lf 141304359002353)) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (lf 101716973658265) (lf 1826911) (lf 3244331)) (node (node (lf 10404369013426501156891) (lf 139653412798566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 117111747322053) (lf 15973802182) (lf 3342691)) (node (lf 127005338443943) (lf 6241755205) (lf 9372026984762365821102) (lf 10201423896))))) (node (node (node (node (node (lf 286727) (lf 139648178307096) (lf 286727) (lf 286727)) (lf 127005875298439) (lf 14832738501) (lf 62129722499121)) (node (node (lf 110510650499205) (lf 16644333688) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 1540278906820018198) (lf 141304224751857)) (node (node (lf 117108525703317) (lf 1925315) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 69825498701911) (lf 3178801)) (node (node (lf 119857237680274) (lf 2064491) (lf 119857237680274) (lf 119857237680274)) (lf 125907571875973) (lf 7584145509) (lf 3342701))) (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 828755251310133384) (lf 16040714439) (lf 679987)) (node (node (lf 918828892453707908) (lf 15771959336) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849705) (lf 123709622509721) (lf 3326211)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021021) (lf 140202833862871) (lf 3350935)) (node (lf 52231030431767) (lf 127008023060679) (lf 8121098313) (lf 3424633))) (node (node (node (lf 2617319431) (lf 16107044894) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 123709085573321) (lf 17249018041)) (node (node (lf 7674638256168252850312) (lf 131953475846196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363464594523139899412) (lf 8255152219) (lf 3277079)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 69823216705567) (lf 193520556802128) (lf 3244363)) (node (lf 811043) (lf 4899512329) (lf 132507057823949) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 14227767331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 5839167571) (lf 1720444884831944766)) (node (node (lf 46732801122323) (lf 16912924726) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552431766) (lf 121510733455517) (lf 3522847)) (node (node (lf 119309428072601) (lf 15301697636) (lf 119309428072601) (lf 119309428072601)) (lf 581699) (lf 6778560549) (lf 3178845)) (node (lf 125905424130181) (lf 1695949) (lf 69826438094895) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 8707854109071898083468) (lf 141303419363537)) (node (node (lf 92919001391241) (lf 17046986878) (lf 92919001391241) (lf 92919001391241)) (lf 3288719401) (lf 119311441649815) (lf 1157564759124410608)) (node (node (lf 6641530511650192507012) (lf 16644595832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8254890043) (lf 69825498701855) (lf 3391797)) (node (node (lf 51131384569883) (lf 136355548954736) (lf 51131384569883) (lf 51131384569883)) (lf 7822338331541218279556) (lf 8121098343) (lf 3309935))) (node (node (node (lf 4630814725) (lf 12080021534) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 8781650092566125265038) (lf 2040021)) (node (node (lf 95667176464518) (lf 139649252048936) (lf 95667176464518) (lf 95667176464518)) (lf 132503030833297) (lf 123709622493385) (lf 3514795)) (node (node (lf 30238650327047) (lf 117661971955796) (lf 30238650327047) (lf 30238650327047)) (lf 1135011022429913260) (lf 1008928926708973774) (lf 3473729)) (node (lf 10551960982613777367054) (lf 127008023044231) (lf 13282196226605658701864) (lf 3539321))) (node (node (node (lf 4764917767) (lf 11274616867) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 123709085556937) (lf 8523833403)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 11363464594523139899412) (lf 122060556427418) (lf 3408153)) (node (node (lf 963870385950048390) (lf 136353804124246) (lf 963870385950048390) (lf 963870385950048390)) (lf 140200551866551) (lf 141302345490593) (lf 3178833)) (node (lf 29140078370853) (lf 110514274869385) (lf 132507057627309) (lf 9663922192))) (node (node (node (lf 40133852209159) (lf 15033172003) (lf 40133852209159) (lf 40133852209159)) (lf 3154436111) (lf 5839151123) (lf 140203773386943)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 104465886920854) (lf 123709890928797) (lf 3162407)) (node (node (lf 7969822186296669536392) (lf 16913301604) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1630403) (lf 1892455) (lf 3318163)) (node (lf 30239724216359) (lf 1794255) (lf 132507192058031) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 5436465167) (lf 1153054011731837104)) (node (node (lf 7379454313395251101828) (lf 13087604776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288702993) (lf 122060287959190) (lf 3162371)) (node (node (lf 17044108140563) (lf 17047249022) (lf 17044108140563) (lf 17044108140563)) (lf 12819325083) (lf 69825364418639) (lf 3359031)) (node (node (lf 103914654638235) (lf 139654620758136) (lf 103914654638235) (lf 103914654638235)) (lf 47834058006599) (lf 8121016361) (lf 3482023))) (node (node (node (lf 11074117765) (lf 13422362654) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 53331750412305) (lf 2072757)) (node (node (lf 10035389090457605750796) (lf 109963242962996) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1080961229026328720) (lf 123709622395033) (lf 3178761)) (node (node (lf 84022336846697872777953286) (lf 14227955796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8523341883) (lf 1144036915530088654) (lf 3178821)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 909419) (lf 3219847))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 123709085556881) (lf 16980484317)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 1396149973036711974) (lf 53332555767837) (lf 3162395)) (node (node (lf 1261021641035644936) (lf 126458870415456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 175926021685296) (lf 9445746397716005191840) (lf 3490133)) (node (lf 55528894341157) (lf 972891882211819716) (lf 9298226494919463764140) (lf 125353990062096))) (node (node (node (lf 22541666230281) (lf 15435874339) (lf 22541666230281) (lf 22541666230281)) (lf 7449468943) (lf 1531270608053633044) (lf 1153061708313116862)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 101717107875993) (lf 121510330736797) (lf 3522857)) (node (node (lf 17044376608787) (lf 131956831289446) (lf 17044376608787) (lf 17044376608787)) (lf 55531042086981) (lf 61029808136231) (lf 3490145)) (node (lf 56628540137479) (lf 1679437) (lf 140203773452463) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 15771861020) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 14966989007) (lf 1153054011597390000)) (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 62125695639569) (lf 119311441764553) (lf 3252619)) (node (node (lf 30238650343447) (lf 125357748158536) (lf 30238650343447) (lf 30238650343447)) (lf 4094074925) (lf 105785658228184424664121374) (lf 3522871)) (node (lf 8117414155484147122316) (lf 56630687883271) (lf 7584129065) (lf 3539315))) (node (node (node (lf 13221798021) (lf 15301640222) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 62128917192777) (lf 1135043460841767092)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 9150593986187843240088) (lf 3490067)) (node (node (lf 118207768879251) (lf 16913170516) (lf 118207768879251) (lf 118207768879251)) (lf 4228243487) (lf 1585320401457348688) (lf 3211591)) (node (lf 1335331) (lf 5436416071) (lf 1958123) (lf 3416479))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 132505178546321) (lf 2089087)) (node (node (lf 15944596496403) (lf 12214689846) (lf 15944596496403) (lf 15944596496403)) (lf 105015777091751) (lf 12839352759550854397980) (lf 3440925)) (node (node (lf 101715094462613) (lf 136354475212896) (lf 101715094462613) (lf 101715094462613)) (lf 21475344432) (lf 6913040483) (lf 3424599)) (node (lf 95119098552453) (lf 972891882211819656) (lf 69826572574767) (lf 136349106503696))) (node (node (node (lf 92919001325703) (lf 1925283) (lf 92919001325703) (lf 92919001325703)) (lf 11879702671) (lf 1761367) (lf 141304359002337)) (node (node (lf 117108257235091) (lf 15435874371) (lf 117108257235091) (lf 117108257235091)) (lf 136901614280857) (lf 53332690034775) (lf 3260715)) (node (node (lf 10404369013426366930962) (lf 16107044971) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 125907840344261) (lf 15973802150) (lf 3391845)) (node (lf 100616656707719) (lf 7315628109) (lf 9372022478413690945710) (lf 15771828248))))) (node (node (node (node (node (lf 286739) (lf 10469228572) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 15906480325) (lf 13577312605488510795824)) (node (node (lf 92919001325701) (lf 2064419) (lf 92919001325701) (lf 92919001325701)) (lf 16040583343) (lf 1540282755446259734) (lf 141304224751841)) (node (node (lf 99516071190661) (lf 16107044931) (lf 99516071190661) (lf 99516071190661)) (lf 4228358203) (lf 53332690001951) (lf 3211569)) (node (node (lf 119859250946194) (lf 2064619) (lf 119859250946194) (lf 119859250946194)) (lf 125908377247941) (lf 8121016421) (lf 3211631))) (node (node (node (lf 4630585349) (lf 286750) (lf 4630585349) (lf 4630585349)) (lf 828759099802173576) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 1171471) (lf 131952670539816) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 136903762043081) (lf 3350935)) (node (node (lf 30238650327059) (lf 136352864600136) (lf 30238650327059) (lf 30238650327059)) (lf 103915996946589) (lf 140202833862863) (lf 3375425)) (node (lf 10551816850382935736334) (lf 118210990497927) (lf 8121098281) (lf 3449251))) (node (node (node (lf 4764803079) (lf 16643981342) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 132505178595529) (lf 141303956054201)) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125476) (lf 6376087635) (lf 3293463)) (node (node (lf 118209782145159) (lf 14362173526) (lf 118209782145159) (lf 118209782145159)) (lf 69823216672815) (lf 123710025212113) (lf 3260747)) (node (lf 1351843) (lf 5436416009) (lf 132507057823917) (lf 3506559))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 6107603027) (lf 1720444884026638398)) (node (node (lf 29139004497941) (lf 139650191573046) (lf 29139004497941) (lf 29139004497941)) (lf 104465954168998) (lf 139103053766813) (lf 3178789)) (node (node (lf 6789122479188201341064) (lf 15772450916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 680003) (lf 13134568224772871192612) (lf 3277149)) (node (lf 6641602578041397330052) (lf 1679555) (lf 110620845065368920025317422) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 5436465223) (lf 141303419363505)) (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 3288719377) (lf 122609976533143) (lf 1157564759124410592)) (node (node (lf 7822230218758660702340) (lf 2064451) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3424565)) (node (node (lf 10478164998020038606868) (lf 16913399920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8412634141899923931268) (lf 7584145481) (lf 3342703))) (node (node (node (lf 10000343173) (lf 12214255646) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 1712209) (lf 2039989)) (node (node (lf 113261375774854) (lf 100067638165556) (lf 113261375774854) (lf 113261375774854)) (lf 132503030800529) (lf 123709622493337) (lf 3547567)) (node (node (lf 47830836371463) (lf 123159530176596) (lf 47830836371463) (lf 47830836371463)) (lf 1564735) (lf 1144037465621479638) (lf 3506497)) (node (lf 88521223381137) (lf 7896134315035445444742) (lf 13282196226605658472488) (lf 3162491))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 132505178579145) (lf 13946306040904549089338)) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (lf 1387141674136010772) (lf 1810525) (lf 3424537)) (node (node (lf 1253401) (lf 16913186902) (lf 1253401) (lf 1253401)) (lf 140200551833775) (lf 123709890896033) (lf 3375445)) (node (lf 29139809902597) (lf 114912455614601) (lf 139104127590605) (lf 9663963152))) (node (node (node (lf 13745036271621) (lf 15033720928) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 1744981) (lf 140754603065566)) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 139103322218701) (lf 3211559)) (node (node (lf 7969822190145161576584) (lf 139653278580836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1613893) (lf 7449927751) (lf 3375457)) (node (lf 30239321546759) (lf 1925327) (lf 140203907735759) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 6375989319) (lf 1085498367919390896)) (node (node (lf 15944059559941) (lf 109962437656616) (lf 15944059559941) (lf 15944059559941)) (lf 7583703085) (lf 118761685827734) (lf 3187075)) (node (node (lf 30238247673875) (lf 116561655005256) (lf 30238247673875) (lf 30238247673875)) (lf 104466222637210) (lf 52232641437727) (lf 3408183)) (node (node (lf 103914654638221) (lf 17047715966) (lf 103914654638221) (lf 103914654638221)) (lf 56630687899719) (lf 6912811049) (lf 3539313))) (node (node (node (lf 13221601413) (lf 14227767326) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 53331750395977) (lf 1876181)) (node (node (lf 10035389090457605750792) (lf 116560312827956) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3691421747) (lf 136904298930329) (lf 3293449)) (node (node (lf 84023517438318590189256710) (lf 15772319828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228309039) (lf 1843297) (lf 3227973)) (node (lf 88521156264080) (lf 1646665) (lf 876643) (lf 3277179))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 132505178579089) (lf 16980484285)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711958) (lf 53332555702301) (lf 3244315)) (node (node (lf 153933305790472) (lf 15033262176) (lf 153933305790472) (lf 153933305790472)) (lf 175926021685296) (lf 9445746397716005126304) (lf 3539285)) (node (lf 55528894275589) (lf 7969930299079227113608) (lf 1957999) (lf 126453501706256))) (node (node (node (lf 40133852274697) (lf 15436374118) (lf 40133852274697) (lf 40133852274697)) (lf 91277957943850287122137102) (lf 12544200348022960848916) (lf 140203706269886)) (node (node (lf 83418980732527781374738436) (lf 15033983072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297257) (lf 139103053652125) (lf 3162411)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 55531042021381) (lf 13208364209366475784230) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 9372026984762366017742) (lf 125354526933016)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 16040730831) (lf 1007715)) (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 7583703057) (lf 119311441764505) (lf 3260675)) (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 4094074909) (lf 123710025195735) (lf 3391803)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 8121000009) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 15435874334) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 53331750363153) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 9150562459341049888920) (lf 3178773)) (node (node (lf 100615582834823) (lf 139652204838996) (lf 100615582834823) (lf 100615582834823)) (lf 8523341871) (lf 193520556818524) (lf 3227975)) (node (lf 303139) (lf 44535120453641) (lf 1941613) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 132506252353681) (lf 69827243532351)) (node (node (lf 29138736029715) (lf 15772074038) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091735) (lf 123709890978005) (lf 3490077)) (node (node (lf 101715631349911) (lf 16913268832) (lf 101715631349911) (lf 101715631349911)) (lf 21475328048) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 125905692598437) (lf 972891882211803272) (lf 62129856700463) (lf 16912613392))) (node (node (node (lf 110511187370119) (lf 16107044899) (lf 110511187370119) (lf 110511187370119)) (lf 16040468655) (lf 52232641372183) (lf 141304358969585)) (node (node (lf 117108525670547) (lf 15436636262) (lf 117108525670547) (lf 117108525670547)) (lf 136901614182553) (lf 69825498701915) (lf 3309867)) (node (node (lf 120407060603027) (lf 16108052592) (lf 120407060603027) (lf 120407060603027)) (lf 112713432342661) (lf 130857387475110) (lf 3424615)) (node (lf 127005875314855) (lf 14027432133) (lf 1974385) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd62327c5b90c9d 0xe5c24049998672 0xe6c28184809337 0x236c2c688e0933b) (w 0x1b3c3d38772933f 0x268e23284829343 0x724d2c6210cc9 0x1df24d3c07f0112)) (q (w 0x1024051477d8f7a 0x26ae28384869353 0xadc4d6c0ef0591 0x26c62958490935f) (w 0x1c524d9c7c10eb1 0x26de36589b58f82 0x3bc15b815305ae 0x26ee09281529373))) (q (q (w 0x64e0c980d50305 0x6640cf8313030d 0x26fe4d986ca937b 0x188c16b49c18906) (w 0x1f1438d89c38cca 0x1d743b086ab0d5a 0x271e3128482938b 0x4c44e4c2b705ad)) (q (w 0x27363e087be9397 0x273e23281310909 0x4c428c89c50905 0xe8424949d188ca) (w 0x47c4d549d38a46 0xa0416e820a9357 0x18bc31a899293ab 0x12e425b891a93af)))) (q (q (q (w 0x257425a892693b3 0x12cc3fa49d993b2 0x27664ec88010fde 0x19043df87c10f41) (w 0x1d643e0874e93b7 0x1c3c3d386dc93bb 0xb16162819113bf 0x1dba4f0c7bd0e51)) (q (w 0x27963df89e38f82 0x277423a49e78a86 0x1e6431349e98902 0x12c449747998d62) (w 0x12bc48b49eb9236 0x1c3a4f5c9eb096a 0x12a44a0470f8f4e 0x12d448c49ed9236))) (q (q (w 0x1924f6c9ed094a 0x26d43854065874e 0x27c62f4867093df 0x1dc44f9c7bd0ea1) (w 0x27de4f1875893eb 0x7fc2c049f98a7a 0x16024fec3a513f7 0x1ddc3ba49ff874a)) (q (w 0x1c32501c72f1403 0x28161aa89e193c2 0x281e3e38a010a81 0x1d4a504c3a5092d) (w 0x64423b86dd0f4e 0x1d4e31086608dbb 0x282e23c89f50a79 0x1992506c3a70925))))) (q (q (q (q (w 0x1f043934a0f8676 0x284e2c389529423 0x1c9a361c6c30269 0x1c3c1674a15936a) (w 0xb52387c3550e56 0x11ea136c27104da 0x11642ad427186f6 0x286615b82ca942f)) (q (w 0x286e49486791255 0x287631786291191 0xd72351c6a30d8d 0x1ab436f46c7942a) (w 0x287e319893a8dbf 0x18cc45b4a218c52 0x1ab43d54a238c6a 0x150a356c7750c82))) (q (q (w 0x1db43a447758ede 0x289611a83e30dfe 0x289e31a8629118d 0x72514c1fd05d5) (w 0x1a9c3804a2b874e 0x269423b4701846a 0x28be1d38496945b 0x28c638687bd0f45)) (q (w 0x28d650c8a338c82 0xd7251bc1fd05c9 0x280c1ae4a39865e 0x223c17a88ae9477) (w 0xbec1788890947b 0xffc1ee4891947a 0x1a9c3644a3d87b6 0x94c12246c9826a)))) (q (q (q (w 0x29063de870c947f 0x2436442890d0039 0x290e17a82ff11c5 0x13dc522c5c90cb5) (w 0x1d543bb8710948f 0x292e23a82cb1493 0x293625484b91299 0x293449384ab1231)) (q (w 0x1ffc2cc87f6949b 0x29461a68244949f 0xd7a508ca110f7d 0x1ddc3aa4a5393c2) (w 0x28ae1b68a2a8eab 0x89252ac1b11075 0x196a52bc1c70392 0x1e9c3d24a598b7e))) (q (q (w 0x1e8a52dc72b0f4b 0x2976320847513e6 0x147c5064a5f88ca 0x298e325866494c3) (w 0x11d2532c4ef0aa1 0x1bfc11a4a678c4a 0x29a610082268dff 0xad2535c4250bf9)) (q (w 0x7fc1754a6d84a6 0x132420283f294df 0x29c62ac855b0846 0x89c112834f14d9) (w 0x1332536c1ff05ca 0xaac1144a7382fe 0x172c155861c94eb 0x29e64d2848294ef)))))) (q (q (q (q (q (w 0x20a641488330039 0x20ce0e482eb10ad 0x29ee114825b0c29 0x29f609f813b0039) (w 0x29fe1d583a31231 0xb3a540ca1506b1 0x2a0e0e8829b14a6 0x5a2542c4f504e1)) (q (w 0xcec16a4a87811e 0xcec54082d49513 0x2a3608081709517 0x29f609d8a7d134e) (w 0x5bc0b580f9134d 0xc7c54549a794fa 0x2a3e31282c894fb 0xd723aec7a70eb9))) (q (q (w 0x1e9c38c4a918682 0x199416a8a938f8a 0x2a5e3cf869a952b 0x1d1254cc0090df6) (w 0x2a5e1f18009152e 0x278e2a189e30e29 0x1d1254dc2b7058d 0x14142404a9d8f3e)) (q (w 0x2a8619d835c953f 0x2fa551c2b705a9 0xca41224aa5813a 0xa0c0574aa7864a) (w 0x2aa64f286648507 0x2aae1a0850d0a86 0x1d82352c6a70d49 0x2ab638d86a78eee)))) (q (q (q (w 0x2a8a557c33b1545 0x278e0f5833b13c6 0x2ac626a80f308e5 0x14fa559c6291005) (w 0x11942404ab593ea 0xb244f08358956f 0x2aee21e85449573 0x184a55ec2dd0ce1)) (q (w 0x19ba55fc61b04ae 0x81a560c6490916 0xb62561c2790432 0xadc2438ac5955a) (w 0x1abc3694ac7824a 0x150a564c1590da7 0x3a44064acb8882 0x1a7434d8008959b))) (q (q (w 0x186c20185d48d37 0x1e40ac45d58c2a 0x2b3e286882c8d3b 0x1d40ab4ad18a7e) (w 0x2b56145835c95a7 0x1c7237ac6af0de9 0x3bc50c471d8d5e 0x1abe357871295af)) (q (w 0x8d2389ca990469 0x1d141f146fb8df6 0xc9c19182448e8b 0xc9e3ca87928647) (w 0x1e4e4b6867912dd 0x19e633c867f131d 0x19e44cb86851321 0x19e42cd8a1a8cf3))))) (q (q (q (q (w 0x18a449447938f26 0x2a6631489969437 0x175456cc23b06a1 0x2b6c2cd898e95b7) (w 0x261c4b682070432 0x19c4314828105ba 0x72450d8a991582 0xb761d2857900c6)) (q (w 0x212250dc06702b1 0x166c33c4adb823a 0xe943c982dc95bb 0x1c343de86cc85bb) (w 0xb7631582dc8f27 0x1c343a88a670595 0x1c360ac86cd0d52 0x26e256fc0ef0595))) (q (q (w 0x2b32570c11d0692 0x188c5074acd81de 0x1ac438a87bf1512 0x2b8e2a1876f0f7f) (w 0xd72572c099033d 0x26842a24ae78e56 0xbcc1744ae982b2 0x2bae08e82da85e7)) (q (w 0x3bc55189b702b1 0x2bbe311866495db 0x27cc3664af19512 0x2bd6269847095e7) (w 0x2bae38a8aeb1091 0x2bde472833b03d6 0x1a5634b86950011 0x1a5e15b862f1191)))) (q (q (q (w 0xdcc57cc62b12d9 0x14344244afb9252 0x8a4323849495fb 0x72c4d288ab09f6) (w 0x11d403380790226 0x3bc57689b915be 0x1f1457d862f1192 0x7ac54487190d56)) (q (w 0x1a5c472833b1252 0x1c9c3a7835d0516 0xe9457b86b10e16 0x191e16e88e50676) (w 0x186c2178afd15c5 0xcec393835d0516 0x1a5c3588aea8d2f 0x7ac472833b0c8e))) (q (q (w 0xb7616e898f0af2 0x3bc1b981d10e19 0x1e43158a1d12da 0x191e2d1896c80f3) (w 0xb740ff80791155 0x25b203cc3a51252 0x1e416ec62b0b36 0x25b203cc3a51252)) (q (w 0x1a5e3158a1d03a2 0x1e6559862900f1 0x1aa6354875108e5 0x2122355c4d508e5) (w 0x47c424470d8672 0x1b2c571c1530ea3 0x1212358c7590d62 0x119409289bb137e))))))) (q (q (q (q (q (q (w 0xe4c4d5884895d7 0x2bde26a853e95db 0x1ac2562cac50909 0x253c50e8aed01de) (w 0x121a03cc0791566 0x2bcc0a946b18226 0x70c56f4aed88e6 0x18ac4a14afb837e)) (q (w 0x1b3e3d386ce95ff 0x2c0e0a98b018e56 0x2ad45584b0586ba 0x7245614ab589aa) (w 0x2c1e2328a9e9587 0x20ba03cc62900f1 0x1e4c1654b09823e 0xadc16c4b0b82b2))) (q (q (w 0x2c3e5808156961b 0x562588c64505d1 0x1e449e4b1381d6 0x30a03cc62d0c52) (w 0x1ca41ac4b158136 0x1b563d886d4962f 0x150a58cc5071091 0x2c762438b1b93ee)) (q (w 0x2f4062809d08c1 0x280c2a24b1f835e 0x24a432388aa9407 0x2c860ff86290c56) (w 0x2a42591c083017d 0x6bc3ef88490532 0x1d3c5588823134e 0x2c1c3ac87c10e4e)))) (q (q (q (w 0xbe40e4859d0cf2 0x22ac4b684650972 0x18a4315893d129e 0xe4c1d284b90c92) (w 0x18b40ff8a1d06da 0x261a3acc07905f2 0x1d6459049a78c52 0x2c8604680c48eb3)) (q (w 0x179a592c34913a1 0x143433385430826 0x1be43da87871092 0x2a2c149831b046a) (w 0xadc4c2888706ba 0x1f043b787270676 0x1c643d387c50e2a 0x29f238ac1eb155e))) (q (q (w 0x4c44244719856e 0x1c6c5574787958a 0x1d8658387610eee 0x29f625c82ff0c91) (w 0x108c14083af040e 0x1d844cb866f0ce2 0xe4c0e481eb129e 0x1e42bc806306da)) (q (w 0x24f43ac88e5143a 0x263a3b0c6290c5a 0x22ac11b85d50b3a 0x192417f8ac3040e) (w 0x18c0e487610956 0x261c3ac80790af2 0x1d86314862b12da 0x81c130859d0e29))))) (q (q (q (q (w 0x22ac47280630392 0x18a4315896d041a 0x208c0d780c68e2b 0x1c6412d81e9006a) (w 0xabc30b808d0452 0x10f421f898f0fbe 0xb040e481eb085e 0x191438a88ab13c6)) (q (w 0x18a4472862b1252 0x24a456e862915fa 0x1e42bc856d074a 0x1d64314862b12da) (w 0x1e1a03cc761143a 0x239415b839303d6 0x24f403c894f08ca 0x28743ac86290c5a))) (q (q (w 0x191619c8aa280f3 0x2c8a38ac3410cc9 0xc4c19647198132 0x1d8604981708eb3) (w 0xd7a3c3c4b905fe 0x2ab424249e38532 0x2b760a184949517 0x264257ec2af1641)) (q (w 0x25bc11b859d0baa 0x18a43158207115a 0x192417c82ff1586 0x7244b0898b096e) (w 0x19bc21183ae8bab 0xdb43248ac10972 0xbe417f82069587 0x175433882811586)))) (q (q (q (w 0x253a2eac0630392 0x200c50e88e5158e 0x27bc1644ac38c52 0xe4c0f58ac293df) (w 0x2b0e2bc866f09f6 0x3bc16d89b702a5 0x235c45d892f023a 0x7ac33785251076)) (q (w 0x26de338832f0c5a 0x1fd4563c5250cdd 0x15e43178ac3136e 0x26de2bc8abd00f2) (w 0x108c1d784b312bd 0x192456086290cde 0x15e4031836d136e 0x1e42ea8a9900f2))) (q (q (w 0x1a1c4cb45d58af2 0x26de2ea807912c2 0x254a55ec41b0aa5 0x19fc4ad859d0c56) (w 0x17544db868100f2 0x2b0e581835e9583 0x2c0e1d2859b1235 0xe4c0f581311589)) (q (w 0x250441d8465056e 0x22740ff88d71606 0x254c316892f1582 0x22ec33f895b0c56) (w 0x17544db86810c5e 0x146438a45d580f2 0x186c20186148e2b 0x8dc11d8352936f)))))) (q (q (q (q (q (w 0x34005814a86a7 0x2b0629184908297 0x125a562c51f0921 0x5144864b03828a) (w 0x268c4ee84729643 0x18403182ea9647 0x2ca621285fa964f 0x2cae2f085e31449)) (q (w 0x822596c4cf0aa1 0x15c0b74b2f8502 0xba45938b2e9663 0x2cbe0a1849705d6) (w 0x156a4eec9dd0909 0x20ca599c4ef089a 0x1562597cb2f0286 0x155259ac4490a46))) (q (q (w 0x2a3259bc51f09c6 0x14644244b398112 0x5aa59dc94f132e 0x192259ec16f005e) (w 0xe4c2c04b3f8d16 0x1e825a1c1eb1683 0x126c24a4b459366 0x2d262eb857a968f)) (q (w 0x2d2e2d58595123d 0x160251fc27b147d 0x1a940044b4d80b2 0x169c2d089688d4b) (w 0x23840988844969f 0x29461a78a5096a3 0xd3c338828505cd 0x2d56508866696a7)))) (q (q (q (w 0xf725abc72906b5 0x149424a4b598752 0x34005814c96b7 0x1cc63998730829b) (w 0x263a5aeca5105d1 0xf7214ec7df053a 0x1e9c3bf4b5f88b2 0x1e9e1c98b488eff)) (q (w 0x2c8a5a4c59112ed 0x1ccc3724b2388ca 0x2d8625986488dcb 0xd725b1c3a916bd) (w 0xd045b2c64114b6 0x2da6197867296cf 0x2a7439b4b6b85ae 0xd7239bc37907c6))) (q (q (w 0x169c4924a9d8e62 0x4c44724b6d8b56 0xdc4d44b6f9092 0x16e02d82829353) (w 0x17da141c5bd0bf9 0xdb41da45f78b7a 0x17e62de85f8876b 0xeba1d8c36d0761)) (q (w 0xdac1c543af86da 0xe461b583908717 0xe3a1c6c36b0719 0x12844e9438f86d6) (w 0x81e0e482068bfb 0x822105c1c90415 0xdb41d942098392 0x17ee2de85fa8767))))) (q (q (q (q (w 0x174a2e8c5bb0ba1 0x71c0f345d38b76 0x7a60e381e883cf 0x29aa4e9c1c913a9) (w 0x18a434b49d58b7a 0x28fe0e38a3e8d2f 0x2d82535c5bd1651 0x16cc2e04b298d16)) (q (w 0x7de0e081f68b83 0xe7a1bcc36306f1 0x16d42f3439f86ca 0x157e2db855e8bcf) (w 0x29a20ecc1bf03b1 0x6bc38c4a698102 0x2dc62538a2e8e33 0x29c253dc2ab14f5))) (q (q (w 0x16d45954a7186d6 0x2cbe1698b2e9657 0x22350c6a10011 0x1a7c00446998d32) (w 0x14635980508013 0x34234fc6bb01a1 0x1bdc11a40d18d7a 0x1aee37c82348d67)) (q (w 0x9da11ac6fd0469 0x1c7c18742778e06 0xc3e390830e8d7b 0xf8a37bc74307c5) (w 0x1d241f146f98e8e 0xf8e3a583e28dfb 0x189a2afc77b0abd 0x1e7431347038f36)))) (q (q (q (w 0x1c7e3db864e8c4f 0x193a390c7bb0c9d 0x1ee432747438f66 0x193e3d7864e8e8f) (w 0x1a7a370c7c10dc1 0x1ef435e469f8f7a 0x1c0e3de87028d7b 0x14235cc7950d71)) (q (w 0x1e5413b40518f2a 0x1b463bb86d084ef 0x342371c7770dc5 0x1ccc18740d18eee) (w 0x1b063d886c0861f 0x1aca376c7b10dd9 0x1ec437b46b38f62 0x193e3d8864e8def))) (q (q (w 0x1aea34cc7b50d31 0x1ed43a146bb8f6a 0x1ba63cf86e88e67 0x1cfa378c79f0de1) (w 0x1e2c39c473f8f3e 0x263c580088e73 0x1be211ac78b0469 0x1db435b46f98f16)) (q (w 0x1cee3b6873a8d6f 0x1a823a1c76d0ed1 0x1db437e46a18eda 0x1b6e39286da8dfb) (w 0x72392c9050039 0xdac00e43eb87d6 0x1d2642d801c86d7 0x723a5c9030039)))))))) (q (q (q (q (q (q (q (w 0xdb400e436186c2 0xf9e1f3801c86db 0x721f8c3f10039 0x23ec00e4769912a) (w 0x1dde475801c8edb 0x723bdc8ef0039 0x245400e478b9222 0x1e6e484801c8f2b)) (q (w 0x723cec8f30039 0x23fc00e479f919e 0x1ec647b801c8f5f 0xfca00ec8b30039) (w 0x217c1f9401b8036 0x4600883f28f67 0x1eca00bc01707e5 0x21f439243f390fa))) (q (q (w 0x6f60de87488e4b 0xd823a4c87b0e95 0x7142af436190ba 0x1d2e42787688abf) (w 0x1dda3b4c8730ed9 0x219c3bd476d90c6 0x1dee444878a8eef 0x1e6a3c5c88d0f29)) (q (w 0x21ac3ce47959102 0x1e7642b879e8f37 0x1ec23cfc8770f5d 0x214c00e47af90de) (w 0x1ec603f8b62803b 0x24723d9c31f1045 0x1c4a3dac5ab0b42 0xf7a389c2bb0572)))) (q (q (q (w 0x24323dbc4590702 0x260c00880170036 0x11641c283de8f73 0x4fc09d836a8f77) (w 0x4fc09d890c8f7b 0xce409882d68f83 0x215e38e82d6909f 0x114c309485b8f92)) (q (w 0x149c00b485f8b8a 0x94c0f4486f8a42 0x804534887b844a 0x190452d835890fb) (w 0x223618f88818682 0x19bc339828706a1 0x11b41cc869a912b 0x239a459c483090e))) (q (q (w 0x213a467c3410672 0xdb41ed48eb856e 0x23be09d813f0f7a 0x23ce46285991179) (w 0x23de4b785991321 0x23ee46c859911c1 0x23fe495859f12dd 0x20f4481c59f1069)) (q (w 0x16642d2891c920b 0x23642cf88d09213 0x24c42cf89169223 0x25b42cc898e922b) (w 0x24c42cc893894d3 0x161c2cc897496c7 0x2dd6224855096e7 0xce44684b778a4e))))) (q (q (q (q (w 0x167c45e4b79906a 0x167c4944b7b916a 0xd3451f4b7d92da 0x7fc113822505ce) (w 0xadc4f789ca96ff 0x296c32049ef8672 0x2e060ff857c94b7 0x294c1634b838bd2)) (q (w 0x2e163268a0e94a7 0x2a5e2348467152d 0x11e25c3c0e908f1 0x2e260ac8af395e6) (w 0x29044f98a670591 0x2e3608b869a9717 0xf8a531c4ff14c5 0x14fa5c7c4330872))) (q (q (w 0xa6c1af4b918a02 0x4e400486c49727 0x298c4f2853e972b 0xb5a4f2c4d109fe) (w 0x2e5e08b82bf857e 0x2e662d3859d12d5 0x2e6e26884ff0a7d 0x54a5c8c4d11721)) (q (w 0x11ca5cec0e1022a 0x1dbc4f989cd134a 0x1ee25cfc53f0ee2 0x189416b4ba18a52) (w 0x2e9619c88469747 0x211a5d3c341108d 0x8d43914ba98a1a 0x143433342358642)))) (q (q (q (w 0xe844d843218692 0x1de43988a908e47 0xb525d5c50d0a86 0x5c3c54bad8c46) (w 0x31a5d7c98b0022 0x15125d8c099010a 0xd1433244398872 0x1ac08d8156868b)) (q (w 0x2e360908b8c80d7 0xb5a5d9c1470f15 0x27344e14bb5823a 0x1de43b7871d1387) (w 0x2c860a38b20976f 0x2ee613282690cc5 0x2eee1b3836308e1 0x2ef613282690ccd))) (q (q (w 0x9941318bad1771 0x110c37b874c975b 0x1d361d284908887 0x19ba127c24f0b81) (w 0x19ec33945c18cf6 0x51c0a2877a9773 0x99413182da977f 0x1c407681589783)) (q (w 0x11e41ba8a969787 0x1eb25ddcbbb08e6 0x5f40d54bc58da6 0x38406e84dc978f) (w 0x1d1437c869b0ece 0x93c380878481bb 0x16d4330424f8b66 0x193433247858b72)))))) (q (q (q (q (q (w 0x18ec49e4bc9866a 0x2f361d2857a9797 0xc641ac4bcf8bd2 0x150c209866097a3) (w 0xf41b54bd38a12 0x2f1e1338bc697ab 0x1da25ebc11d1079 0x2f66008801b002e)) (q (w 0x28225edc3f708e1 0x18d45e54bdd893a 0x2f7e2f485829797 0x179a0e3c1c717a9) (w 0xcf41ae47898f12 0x2f86326866297ab 0xdb25f1c5ef0cdd 0x18d44b64be58036))) (q (q (w 0x17a42bd4be78b42 0x2fae2f4857c97d3 0x2fb614682930dfd 0x80e2f682030af9) (w 0x6c00880170f35 0x27343324bef9292 0xe9c0a3849697e3 0x113c1bd83d697e7)) (q (w 0x125c29480550f72 0x2fd61d387230922 0x28925fbc73106b1 0x168c4934bc99792) (w 0x2c040ac4bf992d6 0x2ff64e6866697f7 0x1ee25aacb5506b9 0x2f0a5ffc4f709ce)))) (q (q (q (w 0x2f9c4eb4c018da6 0x270e4da89c297cf 0xf72601c49d0e99 0x113c3dc4c05874a) (w 0x14344cb4c07888e 0x17b42c14c099092 0x2fee5fd835c9817 0x1ac5ce8bc30d35)) (q (w 0x2f0e00b81c680d7 0x1bf2606c5e90cdd 0x1d12607c50909fe 0x160a608c50909fe) (w 0x11d253fc5eb14fe 0x6c5d74c1393e6 0x2ff43b74baf9316 0x2bc64e68af097fb))) (q (q (w 0x150a60ac7c90ccd 0x2f9260bc1591342 0x1e525f2c3a1074e 0x30664bf801b002e) (w 0x306e39389b505ad 0xf6a60ec3a50925 0x270a60fca3d0722 0xa1410349c38676)) (q (w 0x2b9a610c5810af6 0xcc1ea4ae78d9e 0xe441ea4c2387ba 0x27d64fa8472984b) (w 0xa1c2fc4c278a7e 0x30ae339866f1853 0x30b61d381470925 0x2d52617c09d033d))))) (q (q (q (q (w 0x2f52618c50d0682 0x1ab429f4bd5851e 0x30d635685449867 0x47461bc33905ad) (w 0xcdc0f982d49873 0x2e340fa82d89877 0x30f637f86fb0d42 0x124261fc50b0a85)) (q (w 0x7841144c418a52 0x31163d186409887 0x3b423c4c4793e6 0x17542be4c4986ee) (w 0xeba625c65d0af6 0x123e0308423091e 0x150a626ca010f55 0x10ec2a04c4f887e))) (q (q (w 0x314e19d835898a3 0xed262ac4450ab1 0x1fc3a54c578846 0x2d3602b8b4c98b3) (w 0x120a62dc5c50c39 0x27dc2414c5d8c42 0x10fc58e4c5f8a7e 0x31366268542963b)) (q (w 0x318644f8599114d 0x317a631c143092d 0x108c1d84c658a0e 0x31a62ec866698cf) (w 0x268a635c3410a1a 0x164c4504c6d8262 0x1cd41bc4c6f912e 0x26cc4d147358d2a)))) (q (q (q (w 0x15ec03c857c98e3 0x31d6283854298e7 0x120a63bc393160d 0x8142c04c799366) (w 0x1dbc3108c7898f7 0x1862555c5431556 0xdcc5c34c79885e 0x2aa6554853e970f)) (q (w 0x19ca63ec3a507a9 0x116430e4c7f94a2 0x6360c681a89903 0x1284641c4590ab1) (w 0x130c2638472990b 0x7040e182d4898f 0x32260928484990f 0x2972645cb450c81))) (q (q (w 0x32361b1836701de 0x1904647c9b50f41 0xadc649c2d71923 0x325e15b82c8992b) (w 0x32664588635121d 0x2a3264dc629121d 0x18b44764c9d810e 0x328619c835c993f)) (q (w 0x328e07484d508f1 0x3296282833b1389 0xd9424281311061 0x141457b4ca786ce) (w 0x1e844d98a9e9953 0x1e843204cab9226 0x11642508550995b 0x42c1c1847a995f))))))) (q (q (q (q (q (q (w 0x159c301824e8217 0x98c125831b0586 0xce4322835d06b2 0x27cc3be84751062) (w 0x1eb43d187310e3a 0x23b447c88b10c82 0xd9c31986310c6a 0xf841b4836310b2)) (q (w 0xe04474424f921e 0x167c47c43e191f2 0x1a2422f85568c07 0x32ce25284949963) (w 0x233265ac59f11d1 0x93e64d890b049e 0x1212466c3391929 0xe8c2bd4cb79916))) (q (q (w 0x190265dc5f31973 0x148c55e4cbd8f5a 0x28605089bc957b 0x29720c2c1b10309) (w 0x11142a94a5d81b6 0x441b04cbf8a46 0x3cc1644cc18036 0x3316049816c9987)) (q (w 0x331e47e8a0911d1 0x1724612cc231849 0x332664084590942 0x23b242bc8570ec5) (w 0x108c24b4ccb8c66 0x2edc29f4ccd892a 0x63a667c339023a 0x2ed24efc2c913be)))) (q (q (q (w 0x18b44854bb5856e 0x334e60d835899a3 0x198a66ac29906b9 0xd245da4cd78676) (w 0x12440308494976b 0x61e265818699b3 0x125a540c3391501 0x125a66dc05f094e)) (q (w 0xeb42c0805f0946 0x337e0d8855499bb 0x199c670c5d70b05 0x18ac5a68c1e99c7) (w 0x339600583a90c5a 0xadc673c33b05ad 0xd9c077847499d3 0x188c6494ceb86c6))) (q (q (w 0xd9c52e81689927 0xe9c51e4a5d86c6 0x33be100858099db 0xeb46774cf18752) (w 0x33ce226855299df 0x33d6226837d07ad 0x190267bc631121d 0x298400b4cf98f56)) (q (w 0x14942a84a618bfa 0x33f62d0889299f7 0xd7a660c0171981 0x24046604a5b94b6) (w 0x1eee04487ba9983 0x5041d38cf514c1 0x9742e94a6180fe 0x33d622683de8ba7))))) (q (q (q (q (w 0xd5a67fc51f0999 0xce45b24d018676 0x341604983dc9a07 0x242a2c1c3a50b05) (w 0xc9c3034d079936 0x342e28388309a13 0x160260ac71d1829 0x336e1d28c2119b6)) (q (w 0x31a4f3c9e70ccd 0x343e22b8d0d813a 0x33f2688c6411215 0x141c29f4cfd8126) (w 0x34561d884909a27 0xbaa68bc2010449 0x224c68cc1ff05ea 0x93c2c985ab11fa))) (q (q (w 0x347622c83de9a37 0x347e0d88d0b11e9 0x1e844d98d0b0901 0x342e1b383650c82) (w 0xc7c1ac4d2191e2 0x34960ff82249a47 0x23a2693c07f02dd 0x1a0c6064d29896a)) (q (w 0x342e6858d069a57 0x50c2cf8587198d 0x7fc4494cc7849e 0x93c2c385a111fa) (w 0x331c2548cb49a5b 0x33dc47c8d0b11e2 0x24c1ef4d079a0e 0x224c697c4591a17)))) (q (q (q (w 0x167c2d0890711d2 0x23d467b88f90b32 0x34a464d890b1a0e 0x23d467b88f90b3e) (w 0x341e64d890b1a0e 0x34a6019803b02d9 0x318a698c3110cb5 0x13ec2a94d3380b2)) (q (w 0x23e469682ea9a6b 0x242c68d88e90702 0xe06683824f0c5a 0x224c2d085ab07c1) (w 0xe0417c82f51216 0x180a1c0cd07049e 0x1ef41c188e90712 0x341c42e824f0702))) (q (q (w 0x12a4504438199a2 0x3346049816e87c3 0x326c6884d1b896a 0x36c23a89f30f46) (w 0x34b61458b649a23 0x326c48584a9198d 0x242c6908cf711f2 0x3cc64c4cc79936)) (q (w 0x6c44f9880f08ea 0xec24281710eb6 0x50c3de88f10066 0xd9c42e83650226) (w 0x23b4683824f06c6 0x331c47a84b50702 0x242c67e816c9a43 0x12d467b88f91936)))))) (q (q (q (q (q (w 0x34446908cc711ea 0xe04476836306ce 0x242c67b88f9196a 0x149c5f14c9b9936) (w 0x2c0c102836097c7 0x165447e83a50b02 0x23e42d588e9070a 0x242c17a88930b42)) (q (w 0x341c1278c9b05f2 0x5fe0bf80d8996b 0xf342bd85eb1982 0x8141b080f902d2) (w 0x23f41be85a7120e 0x23a41c287bd0b2a 0x224c2d088f90b56 0x326c17c890b05ea))) (q (q (w 0x3306683885d049e 0x23b42c083cd14b9 0x1ef42ca88fd0702 0x23e42d588e9070a) (w 0x242c17a88930b42 0x21741278c9b05f2 0x120468f8cc11a0e 0x1e8407989b3101e)) (q (w 0x32d4478864114be 0x23b41b1836706ca 0x242c17888b10702 0xbc61278c9b05f2) (w 0x15ec2f48cab0c81 0x12a41e588f511e2 0x241c47e82f1096a 0x16ac2d3859511d2)))) (q (q (q (w 0xbe417a890b1126 0xd9c1b28d071936 0x47c65b42f1849e 0xd9c1b288f11062) (w 0x180a1c0c2f10fda 0xe0424e88e90c6e 0x1fb46468c988703 0xe061c088ed05e2)) (q (w 0xb62042c08507ad 0x6c3bb43cb938e 0xf3649b80170022 0x185213fc27f0bf5) (w 0x196c55385ed054a 0x7ec15282268c07 0x21762328cb6901f 0x22c61fe84c307c5))) (q (q (w 0x1a9247cc2f70c91 0x33fa52ec0e501ea 0x113400b4c9989c2 0x16944ba4c9b888a) (w 0x29443384cab8b26 0x4944e382d6996b 0x306265bc9b3136a 0xb2260cc97f0022)) (q (w 0x8fc19647138e26 0x13c242432d846e 0x1e8438e89b305b2 0xe7a660c1330f5a) (w 0x141c4134cc7881e 0x1a9c4d14cf79346 0x272c0988cfd8e36 0x341e37e874699ff))))) (q (q (q (q (w 0xd0414f8a3b1595 0x2b2e19c86c69477 0xd040be80b10355 0x1d1c36c87cf16ce) (w 0x202437e86f9035e 0x2bdc5c8840f07f2 0x28042408c750a7e 0x1eac37287031366)) (q (w 0x19043d687a30f42 0x71400381c308ca 0x141c43c88590466 0x120c4ed89a48163) (w 0x1c0e28c83411916 0x2fea3a3c1ff05cd 0x14fa5fdc0750532 0x51c5144d118a1a))) (q (q (w 0x347e1978b649453 0x34860fe813f05d5 0x6f609f813b0379 0x221a69bc58710e1) (w 0x2f140ac4d398c6a 0x34ee0338bc58c82 0x54c67cc6d119f1 0x1c0e08f87029a7b)) (q (w 0x2e7a69fc4590c2d 0x6d40624d418a1a 0x1d4c2414d4388be 0x351603a81588ea7) (w 0x150a6a3cc9105b1 0x7ec6054d49885e 0x15f421283ae9817 0x4fc03e81669a97)))) (q (q (q (w 0x1f3c2838b1c9a9b 0x44c0de8719104e 0xebc213841b14de 0xedc23e83930766) (w 0x352c4fd41bd9a9a 0x1c661d485808767 0x192258ec5e91895 0x28cc57d4d4f896e)) (q (w 0x285a57dcd3910a2 0x1abc1634a17896a 0x2024320831f0f5a 0x21440df81c30362) (w 0x167c4304d519a72 0x35443188a1710e2 0x3cc4044d538d12 0x214426784f308e6))) (q (q (w 0x28c41654d559a72 0x6fc0798d578c82 0x356669c88510386 0x199c3a983410269) (w 0x193c37b85db0a2a 0xfec26d87650d82 0x11cc23a8a35098a 0x8cc0df8007000a)) (q (w 0x27344d9887910b2 0x35546a9887f0a6e 0x70c3cc8afb0fca 0x119469c8851038a) (w 0x174209acd59110e 0x18c4327c40b04ba 0xb1c18c865b033e 0x70c32087ad0d5e))))))))) (q (q (q (q (q (q (q (q (w 0x1b0669c8851037e 0xeca3b0c4b50ec1 0x164c43a83b383fe 0xbd46a6876110c2) (w 0x2abc42a85a7109a 0x36c360867d1116 0x21fc6ac8809026a 0x7046a88d551aa6)) (q (w 0x21444da888708fa 0x2bec3f284651a72 0x6f44fd8874826b 0x44c67b41bd8b26) (w 0x218404981670d83 0x24c25d41bd837a 0x44c67bc16b02ce 0x7040de885505b2))) (q (q (w 0x220c237847d0386 0x18c443841bd90da 0x6f442685a11a9b 0xe7a0dec883110e) (w 0x13f439985950e7a 0x12144d18505082e 0x1cce2328233000a 0x141c27e86c90e41)) (q (w 0x8cc00380050a0a 0x10243188390800b 0x11c4267819f006e 0xf62003c46f06de) (w 0x142408d490726 0x5a425d83b70e66 0x1f94232846f08fa 0x220c3d58a0110da)))) (q (q (q (w 0x218404787ce800b 0x19c10a85ab0532 0xb4c3608007000a 0x7143cc88870382) (w 0x1abc16383190dea 0x20240df86410f5a 0x34e4428886d1562 0x2bec3f2813508ca)) (q (w 0xc040e189b31106 0x2ac440481bd109a 0x119469c885110da 0x220c57d87e5026a) (w 0x341a002c9b51366 0x150c26284d30866 0x21e442c82330a7e 0x10e62698438800f))) (q (q (w 0x140c27e871f0df2 0x21e442c8233000e 0x18c469b8874800f 0x1c43f867b13e2) (w 0x321c557832f1116 0x280400282f510aa 0x7040de86410f56 0x1e644d989b5110e)) (q (w 0x2bec3f281c50386 0x4d44368ab11012 0x119469c88511106 0x1e0588826800b) (w 0x21440df81c31aad 0x1406d80b19a72 0x1f9409a886d000e 0x220c656888315f6))))) (q (q (q (q (w 0x221c3148883188e 0x1e3198864800b 0x5a2002c887000a 0x10742ad41358126) (w 0x6fe1a08358837b 0x2a7a0e2c3f909b9 0x8ce5e9840f0c42 0x221a20eca4908e5)) (q (w 0xe4c1ed44bb8c52 0x7040898d46898b 0x12ec44188550386 0x218450488748383) (w 0x7040e1c59f0b0e 0x12ec441800510d2 0x7040a181c28383 0x18c4438800510d2))) (q (q (w 0x28220e0c4bb1106 0x167c6a641c3827a 0x21a40e084a910c2 0x1625d8883000a) (w 0x220c05880ef000d 0x1f9469c88510976 0x172c32d4005800a 0x1724229861c800f)) (q (w 0x1600288868163 0x157a0e0c2f10fd9 0x102c2e942f186d2 0x102e67581c086d3) (w 0x70a25dc67b13e1 0x12b43db41c38952 0x174e25a87b08abf 0x702360c68316ed)))) (q (q (q (w 0x128465f46c9991a 0x1c8625a87ba8e3f 0x29822d9c5b31161 0x2c43e47338952) (w 0x1ec624e8bf48e7b 0x33223dbc5051555 0xfb429947bb8d12 0x20439e452f8a5e)) (q (w 0xf6c01d8c1e8a67 0x16542d089628e7b 0x22a404887dc8f9f 0x134426983e28fcb) (w 0x202600d8bc28fdb 0x67a413cb4b18dd 0xb2a327c65b0c9e 0x1439a484d83ae))) (q (q (w 0x214633e866e8e6b 0xf2a42ac4070cb5 0x268a1e5c9b51366 0xb5242cc153137e) (w 0x552430c3070612 0x259c5ec4865824a 0x1f40fe822490d3 0x21c62d088ac90db)) (q (w 0x446009800b0221 0x21d6286850712a1 0x21d441c85051095 0x25a42cf892490eb) (w 0x6f42aa48799212 0xadc60d8356837b 0x12c09b487d8676 0x2b1243fc2d705aa)))))) (q (q (q (q (q (w 0xe0c0424883874a 0x192c2878660810b 0x47c2888482910f 0x22c664986629117) (w 0x26b24dfc741073d 0x47c0ab49ad8572 0x150c1fc853e93e3 0x2aae0028b2a94c3)) (q (w 0x2234ac0050d29 0x1434c4009800a 0x2a5e0028a968d33 0x1a6a352c0050d49) (w 0x14350469b800a 0x1bfe00286fe8d43 0x1bea380c0050e01 0x1435946fb800a))) (q (q (w 0x1aee00286ba8d67 0x2eea459c0051165 0x145ca4afb800a 0x2dde0028bc89657) (w 0x2fb2512c0051449 0x1411a4b95800a 0x1ae002806a846b 0x2e3206ec00501b9)) (q (w 0x1461e4b8d800a 0x1c4e00287129777 0x89a002c00514b9 0x243252ec07d03fa) (w 0xbaa5e1c0f90202 0x7fc69280870f82 0x14345778ab89793 0x1bcc0fb4bd98682)))) (q (q (q (w 0x161c46d46f38d42 0xbd44724bed91b2 0x1be43b34bf59006 0x6ac02486a49837) (w 0x3c40c580e30352 0x6a402481aa81c7 0x714072800502fa 0x1bdc36d876501c6)) (q (w 0x150c530841307c6 0x1c9c37085b50a7e 0x242c024c72f1402 0xd6439587a50c82) (w 0x19943268a630cce 0x38e5ec83410a1a 0x2892078c6a10dfd 0x120a0c5c443052a))) (q (q (w 0x102c64f4c3d825e 0xd64394804913e6 0x19943268bd901c6 0x14341a0866714c6) (w 0x38e0778ab88093 0x2f66494843f0fbd 0x31be23a800507c5 0xd040248bf70f91)) (q (w 0x96c12986168093 0x1ec34a86b497ef 0x76435086ea8d6b 0x1bfc36b8bc6990f) (w 0x199a5e3c6a10d36 0x13446134c8d8a2a 0x14143334c9f89fa 0x33260928858997f))))) (q (q (q (q (w 0x6c00880170f5d 0x113c3094ceb92b2 0x1a941f14d078b92 0x34e60a284949a6f) (w 0x21526a6c5c30c39 0x7441654855880a 0x89c01882209aa3 0x3bc07388129aa7)) (q (w 0xb240148c869aab 0x1a643614c87858e 0x355e08f88588d87 0x356611b823f0655) (w 0x1d12543c4a9150d 0x179a6adc50309fa 0xc7c6614d5d84d2 0x424258847a9987))) (q (q (w 0xbc1eb4d5f8706 0xb5a017c38308f6 0x184a6b0c2b7024a 0x358e2dd85bd08b2) (w 0x16f42be80630af5 0x1d1439f839e9acb 0x1cfe0a182ea873f 0x359e0b780d302e1)) (q (w 0x5526b4c1f11545 0x3f43924d6b81de 0x35be08481709adb 0x26fa6b8c1250795) (w 0xe4c35849bf8d4a 0x189464446b185da 0x1c744d98d7385b2 0x49432087ad0f42)))) (q (q (q (w 0x7ac0ff839311be 0x2f344a4857d0af6 0x2f344914d758b7a 0x2cc602f8b309aef) (w 0x3f609e80fd02d9 0x2564345845f0c25 0x35e62dd85bd18e6 0x25241d285ab1245)) (q (w 0x35f60a1816e9af7 0x117c3098689130d 0xac415985bd0b76 0x15ea6bfc241047a) (w 0x141c4214d818b7a 0x18dc2d089669b07 0x26cc2408465126e 0x32942434d858f42))) (q (q (w 0xc6452d4d878a0a 0x360c6c286409b13 0x36161c98d791306 0x5a408080f906d9) (w 0x36146bd4d8b835e 0x260c6bf89591b02 0xacc15888a51af2 0x34da11ec241047a)) (q (w 0x16f45c042418822 0x35ee4d98ab69af3 0x1eb43d0871d15e1 0x32226bfc64115e3) (w 0x1eb438e81251746 0x262a5d1c7a11366 0x16f4197833b0cee 0x269c4c14d859a5a))))))) (q (q (q (q (q (q (w 0x237a6c2cd851b1b 0x8f46c28d8f9af2 0x16f4031857c9b0b 0xa2c68188429b23) (w 0x35fe19d8d7e9a07 0x19244ac8687130d 0x864681898318e6 0x122c11e85bd0afa)) (q (w 0x36441d78d8f1b0a 0x3632245c23d07de 0x35e446f84fb1afe 0x35b60848d6c9a07) (w 0x44c49b84b102da 0x1ff44d983cb156e 0x13ec3208d750f42 0x260c10d89490726))) (q (q (w 0x7ac10c8d030baa 0x237c6c283a50752 0x8f46c0848b1af2 0x210a10dc5bd0afa) (w 0x18c44c3423d8672 0x122c2c389668917 0x259a10dc21b12e6 0x230c2c3848b8c72)) (q (w 0x340e31b8966956f 0x16f45634d7f8b0e 0x86e10d8d8c958f 0x360618d831d0e01) (w 0x7841124d858fda 0x23c1ee4d8d810e 0x345666c8d149b1f 0xbb26c8c4a91b1d)))) (q (q (q (w 0x28e26c9c32f0226 0x1a0c3094a398516 0x365e08f89a29b2b 0x210a6b1c6831ac5) (w 0x216c3334d998262 0x49419d8ca5138e 0x7ac5574d9b8a0a 0x16f46bc857d11be)) (q (w 0x271c2ba8a949b3b 0x366c2828ca51b0e 0x2e2a54ac1250676 0x271c42d4d8781de) (w 0x366e0e882c690b7 0x54a6cfc37308e9 0xdcc5c54da1822e 0x360c6264da381de))) (q (q (w 0x36964a4842f0c82 0x2ada6d3c51507c5 0x24dc4d3898301de 0x1b4c4c381590c66) (w 0x16f45e689730f5a 0x36a63188966956f 0x1cc03686990e0d 0x1cdc23a4dab8542)) (q (w 0x134c3f68a97000a 0x35fc24589371186 0x1bc03489730b0e 0x117455b8bcd0fb2) (w 0x260c48085b11246 0x16f410d8617134e 0x1f663d189f30b76 0x25243ec859f1b51))))) (q (q (q (q (w 0x150c26185090a0a 0x10bc3d58a010a8a 0x262c4ac86170c82 0x16ec2de867b0d12) (w 0x269c4c1897f0436 0x16f44bf8615130e 0x1f663fe821b0b76 0x1a6a4c3c45b0aa5)) (q (w 0x1a920f7c6fb03de 0x229255bc1190246 0x1f644d389830b4e 0x36b603083ae9b53) (w 0x35ca6d7c4d30a89 0x36c60928047008a 0x155c2aa845b097d 0x7dc35d86ee9b67))) (q (q (w 0xcfc19a86fe9b6b 0x248a6dccc0f1b6f 0x16342d289731aea 0x260c3ec8da90ffa) (w 0x167c24547d9934e 0x34fa3fec9a71306 0x256410d85bb0b7a 0x25fc2cc848a9aeb)) (q (w 0x260c3fe89231aea 0x34fc4914d75934e 0x169c2d58d3f92fe 0x260c10d85bb0b7a) (w 0x34fa6d4c959134e 0x16ec2de858d0b26 0x25644d389830436 0x25cc6488d9c9a7f)))) (q (q (q (w 0x260c6d488a51a7e 0x32466ba88c3134e 0x18dc49b8d9910b9 0x358c4bf859912ce) (w 0x25641f7847d075e 0x36a44528d7911be 0xe4c6b289a71306 0x25cc648898b0af6)) (q (w 0x25fa6b1c5bd1a7e 0x2f3434189230b4a 0x262c6b18949158e 0x256469f89731922) (w 0x25664d389830b7a 0xeba4c5c4131449 0x213a563c57b1aca 0x32462838131138e))) (q (q (w 0x83c5514d3f9086 0x16f4563420f86ae 0x4240b643ef87de 0x21fc00486c48213) (w 0x21fe2548cc48d8b 0x2b1e5ea84351449 0x3342662cd6d0fb1 0x18945584d638952)) (q (w 0x12a409a4d6d9986 0x185c5e68da49aeb 0x16ac4bf89731246 0x16f445285a70b2a) (w 0x269c4c1821b0b76 0x21fc4a44d9992b2 0x1c9440e8d8301f2 0x28040f28d6d0a86)))))) (q (q (q (q (q (w 0x1eac11486af13e6 0x24c21787ad0f46 0x248c30b88c30c82 0x164c4bf89670916) (w 0x29744b9858d0b0e 0x16ec2de82f51af2 0x269c4c187d90436 0x25226bccd9912b2)) (q (w 0x26cc3d6871d1a7e 0x35e446f86410f42 0x34fe4ac89a71306 0x122c30b859912fd) (w 0x35b42a288c3085e 0x86c2dd85bd09aa 0x122e4ac89a71306 0xbec081887f1245))) (q (q (w 0x1a6a3fec7d90ffa 0x1bec0938d6d81ea 0x92c18d88431432 0xd741ac81cb1876) (w 0x24c5e6822312e6 0x86c48085b10b7a 0x12c15b87310fb2 0x1c7455181eb192a)) (q (w 0x34fc3fe88c3047a 0x1eac500848b103a 0x1eb435787a313e6 0x36646bc88df0c82) (w 0x25ca2d8c9a71306 0x16c449185930afa 0x1ff44618aa303d6 0x122c40e8d3f047a)))) (q (q (q (w 0x1c7435789f31402 0x19043d687a30f56 0x16f46cc8d7911be 0x25ca11ec9a71306) (w 0x16f42ca85ab1aee 0x120a245c9a71306 0x19043d089b31b06 0x260c232823d0226)) (q (w 0x310a2d8c959134e 0x1c94043821b05f6 0x229411e8141027a 0x1f642d889490916) (w 0x269c46689828917 0x50c46f88430226 0x8f43ec85b11292 0x11ea11ec48b1186))) (q (q (w 0x359426783c9198a 0x185c21785450af6 0x18dc4b3859912fe 0x86c2dd85bd0962) (w 0x19043d58a010fb2 0x8f449b8d7f12e6 0xfbc4d3898312b2 0x8f449b8d7f12e6)) (q (w 0x340a10dc9a71306 0x86c5e689230b3e 0x8f449b8d7f12e6 0x86e2de89a71306) (w 0x121211ec67d0ce5 0xfbe55b86a5073a 0x122e37c876709b5 0xf6c1ec84590979))))) (q (q (q (q (w 0x53c23e83931436 0x16ee66384808b63 0x1cd22decab70fd9 0x1cda37cc0270776) (w 0x55420b80270776 0x9c0ac43bb890a 0x268c26383ba8e4b 0x1194239847507f6)) (q (w 0x131e5ed85448777 0xcec458857505b5 0x1a644df876b0a3a 0x103c2a1451d882e) (w 0xc740ea82ce8d33 0x1dae3448a1683ab 0x22f23ecc45907a9 0x1e623fec8c90c62))) (q (q (w 0xb3a40ec5b90b6e 0xd120e6c1cd063a 0x192c1f143458c9a 0x1ce41ca83789087) (w 0x136c3b287670dee 0x6c450b44db87f6 0x170e2e1856a8def 0x1ce6199833d0df5)) (q (w 0x11cc23a83fb0e69 0x1d9e25a8c828ecb 0x369a37bc4f30ded 0x1a2446248a58a1e) (w 0x1cec37548b19176 0x4fc3bd48c386f2 0x235c34488e0918b 0x24062fa885091bf)))) (q (q (q (w 0x91215fc12b057d 0x86c53842458436 0x24de10d8aa69247 0x28fa191c21b0645) (w 0x86c52849498436 0x259e10d8b5c92b3 0x424b9c21b16fd 0x86c00b40118436)) (q (w 0x6e10d801a802f 0x2f92437c21b10dd 0x86c63f497f8436 0x1cce10d87329307) (w 0x180a4d3c21b1969 0x86c64d46038436 0x86e10d8808947f 0x1b0e0e080c90d85))) (q (q (w 0x1bfa00ec0110039 0x6c3ce4809866e 0x6c3bd4a518022 0x111451f801114e3) (w 0x5c3cf4a3f889a 0x1212553c0110036 0xadc6604b5d8726 0x6c00b801c96ff)) (q (w 0x77c2e3856a803b 0x4400d874a97b7 0x2144304864e8e97 0x193e2ab865b0c62) (w 0x29c25f2c099007d 0x4d2538c011002e 0x9241ab4135896a 0x1bfa621c2c7190e)))))))) (q (q (q (q (q (q (q (w 0x1d8263fc31b063a 0x24c5af4c838362 0x12d46974c9b896a 0x1f8407987e8996b) (w 0x13142424cc1959a 0x201a0b1c11302c6 0xabc1134a5594aa 0x24c25a816c998b)) (q (w 0x19f449b864e998f 0x340e08f81528c9f 0x91251bc13f146d 0x11d2697c2a50556) (w 0x1b9c0ec4d3f800a 0x35de25a89869acb 0x14b2361c0f50d85 0x14b633986710852))) (q (q (w 0x172c11482590cb5 0x239212cc67b0556 0xb43b248c5918a 0x193e480864e9af3) (w 0x193a480c24906bd 0x5c3a5464f89e6 0x2fd468d89288e97 0x5c5284d7f829e)) (q (w 0x360e13581f694a3 0x26ee3d686d31375 0x366607080ed0d49 0x367623a83730775) (w 0x67a6d2c5dd0cc5 0x9440ec4da7926e 0xb2c6ddc2c91b53 0x36fe4e68cd69b7b)))) (q (q (q (w 0x1602641c1031905 0x29ac2be4d4b9a96 0x6c425b816a94d7 0xda61b4803e9b83) (w 0x18a43bd4dc38ad6 0x122a6e2c13f0276 0x13544fa4dc787f6 0x2d824fac4651952)) (q (w 0x12e46684ca98d02 0x372600f86a099a3 0xa2c14f87e5044d 0x17b42be4dcb841a) (w 0x373e27187b89b9b 0x374622584550f71 0x156a6e9c2a50451 0x122a6eac68908be))) (q (q (w 0x16244bb4dd786ea 0x141465289a29bb3 0x1b4435383ba9bb7 0xeee38b871b13e6) (w 0xe4421183e90a69 0x32d464d84590aa2 0x13bc1c845358d12 0x312a29accb50a6a)) (q (w 0x1f43bd45f58bea 0x2dbc4d14ddd810e 0x40c19182d09bbf 0x106c1c883de8647) (w 0x26fa6f0cc1f07ca 0x1c5c16b404f809e 0x379634286489bc7 0x7a268bc0811a2d))))) (q (q (q (q (w 0x89c1298d4b0016 0x13c400d4de7844a 0x21ec1134de989c6 0x2c96592882c90f7) (w 0x211a6f5c26f0cc5 0x2cfa6f6c33b13a2 0x27742384def896e 0x37c6606897693bb)) (q (w 0x21420a6c14d1a51 0x13c46e74df38be6 0x17141be856a9b9f 0x37de27d8c0c9beb) (w 0xb5a6fcc4b90c91 0xadc19d83931516 0x37ee03681549517 0x274619d89d11091))) (q (q (w 0xf6c6fec3930901 0x7941c2856a9bff 0x380e22687b89c03 0x310e39886af1885) (w 0x7941c283691c01 0x27ec03083b286d3 0xb6420b804e9c03 0x13e23284851346)) (q (w 0x330a20bc0f313e9 0x292615b8ab11492 0x381658c8d571091 0x894105c2790415) (w 0x7ac16c4e078452 0x382e2838d569c13 0x141c706c33919fd 0x384647288491c1f)))) (q (q (q (w 0x32d2709c5db1449 0x385622c8c9b1246 0x14ea70bc69b0e71 0x113c30e45bb8b76) (w 0x386e29087b89c33 0x271a6f7c2ff1bdd 0x29046614e1d89f6 0x273c556884e9c3f)) (q (w 0xecc5a68de6939f 0x2c221d9c2f703fe 0x2d0c6444b09824a 0xeca6f3c9b305b2) (w 0xce44dc43b38c56 0x25261a689489c43 0x89a702ce0512bd 0x388e0ff89fb07a2))) (q (q (w 0xe761ce839b1a6d 0x2652670c39319c1 0x383c4234d379bda 0x383e70f87169bdb) (w 0x199c20a827516ed 0x1a9c37287c7035a 0x31944d183f90ec6 0x279428284650f6e)) (q (w 0xdbc4f444158682 0xb423a49e98726 0x29044f982cb0eca 0xa8c04c8da696ef) (w 0x11043ee81af1762 0x26cc3b78c75085e 0x119463289a3099e 0x20840808507110a)))))) (q (q (q (q (q (w 0x1f044238507156a 0x213a151c11308ca 0xb5a632c50719fa 0xa7c1ae46c78d8e) (w 0x31960988c6499fb 0x1cda6d3cded11c5 0x11cc0018e1f89a6 0x38964f98b7708ea)) (q (w 0x13440bd86d50dcd 0x1a7c18e831b03b2 0xb2c23980030256 0x29044f98b770592) (w 0x5ee2328a49056e 0x330c23a8dd708e5 0x136a34fca4113e6 0x11d42398485005a))) (q (q (w 0x27cc3538cc30596 0xb5c38b871b1482 0x387a26dc2b708ca 0x215c4d140018002) (w 0x215e6f68a428dab 0x292623a8dc708e5 0x11d423983770b79 0xa5c1af45bd88ca)) (q (w 0x37b62ee8b549baf 0x211a70fc699160d 0xf744934e279c16 0x19c1c9842f077e) (w 0x1dc40ac8b070a86 0x1d3c4f986d31366 0x11f429b84bd0eae 0x378a1dfc46f029e)))) (q (q (q (w 0x1454287833b0d3e 0x2daa34fc2b708ca 0xdcc23a87570e3a 0x13cc0d8855513b2) (w 0x1ee25b5c2b708ca 0x15fa6f1c4e109de 0x1f042478d530c16 0x182e4428a6f0c06)) (q (w 0x257449389d91665 0x2dae5b588209c53 0x12041cb8a6f12ed 0xdcc23a874f1366) (w 0xc7420a4e2b88ca 0x38b642384158092 0x25ca717c9951216 0x38c617a87c1010e))) (q (q (w 0x5f439386e10355 0x1b5c0558bd50dc3 0x2794350869b0dfe 0xd04097831d0636) (w 0x6bc3ee88470092 0x265420b88211216 0x2022719c0f501ca 0xcec26d48098662)) (q (w 0xce426d4e358a1e 0xd0463444db8a22 0x38ce7198cf698d3 0x371a71bc5191aad) (w 0xb3a71cc5110a2e 0x29044f98b8b1af2 0x33260778cc89af3 0x38ee0928e21108d))))) (q (q (q (q (w 0x2bb43668dc71825 0x1a7c71a4c1382a6 0x371e17b8a6e8d3f 0x156271ac71d19d1) (w 0x27dc4cd4e3d896e 0x38fe079882493ef 0x390633884290ce5 0x1b5628c83490da9)) (q (w 0x372721c6af059d 0x17ac2bf4e458866 0x39262b284749c8f 0x184a725c5eb0c35) (w 0x19543dc8c070bd6 0x4c436a465589ce 0x166c4c646d5856e 0x10bc53b4e4d92d6))) (q (q (w 0x16ec00287409c9f 0x254a2ddc46508e6 0x31823a0c89d0b42 0x21c44b74c61969e) (w 0x2ad62838ab490e3 0x39464ad859912a5 0x295e431809314ad 0x223a729c5a10fed)) (q (w 0x211a447c8bd0b42 0x29ac2c04e558daa 0x395e1d1857e94d7 0x353272cc63112d5) (w 0xaec3b24e5b88b2 0x132c18b47658816 0x4400b876c8997 0x2d144d1476d8036)))) (q (q (q (w 0x1b4c3924b458c82 0x190452f87ad0e6a 0x1e8c26c86a88e4b 0x1aa623286410e4a) (w 0x1c9656b8da9135d 0x36a651a856514bd 0x54c09181190d51 0x297c3d683630da6)) (q (w 0x16344b146a98c82 0xe8c7234e5d92d2 0x397e2b282ce9c8f 0x1872725c4471c95) (w 0x172c4d34e618b92 0x38de71b88469cc7 0x1a642de4e6581de 0x280454f87850816))) (q (q (w 0x1c444d989cd0eaa 0x3bc16788590e16 0x399e282846503a2 0x1b44734cd03108d) (w 0x74407782cf0e22 0x172c12a86149cd7 0x269c67f88e29cdb 0x13ec19788471cda)) (q (w 0x221460685e90976 0x39b6024884699ff 0x1f74057808f1a85 0x1c3c14582991c96) (w 0x20846ac834101e6 0x257437b85d3108e 0x350e40088c70632 0x36dc37f85e516a9))))))) (q (q (q (q (q (q (w 0x11d41bb86a1172a 0xefc09181190b7a 0x399c42c831d0636 0x242c4c0846501de) (w 0x9d437043bf8a0a 0x1bfc36c8c311522 0x4bc3508009172a 0x105418e831b13ca)) (q (w 0x105c28283410092 0x238a004c0e501ea 0x398c32d42759caa 0x1ee414084c9040e) (w 0x15ec683857d0752 0x17a425d8cff1976 0x81e442867b181a 0x32e22dec1810999))) (q (q (w 0x14bc2de46d98bd6 0x1ee432d85cb048a 0x105c4108a470caa 0x2214513847d0a6e) (w 0x80c36c8629132a 0x1bdc73288008cab 0x1f62370c629144e 0x14641b784810726)) (q (w 0x26cc3aa884708ea 0x39ac385871113b2 0x2084079831f059e 0x119432a895d0dc2) (w 0x249c4ca8a2703a2 0x265451382750c52 0x9e430a46558c52 0x208449b85ed1b9a)))) (q (q (q (w 0x195c7358d43082e 0x249c44286550632 0x18a44ca8a2703a2 0x23c0d78d0c84f3) (w 0x183c61882990fba 0x6bc55246558bae 0x185c02d82b1011e 0x301c3dc86550afa)) (q (w 0x1b6444282450b7a 0x6bc5d842b1908e 0xa6453987dd07e2 0x183c32a8c310f72) (w 0x195644285d70c1a 0x1abc3e38aef0595 0xe4c24087630d4e 0xbb410286550af6))) (q (q (w 0x105408982b106a6 0x211c29783410012 0x2604232847d0406 0x141436c81d11216) (w 0xefc40084171042 0x9d44b5899512ba 0x9e434486530ca2 0x249c4b58207132a)) (q (w 0x269a004c629144e 0x81e49b83290be2 0x25da13aca1115dd 0x24314896b0b16) (w 0x39b44ca40098c62 0xac60f58ce084f3 0x2600486291151 0x18a445485a31cb1))))) (q (q (q (q (w 0x161445040098012 0xefe3508c7e8653 0x11d220bc5dd1c25 0x27cc71284730002) (w 0x14be2df86068003 0x266a328cb25115d 0x6c42ad4653955a 0x13ec6ab4655896e)) (q (w 0xcae188832a8caf 0x31fa370c2b71985 0x18c45cc49a78522 0x22a40048a11931a) (w 0x27420640098c52 0x173c1be84f708a2 0x148467a87b8954b 0x2ab633e86731c82))) (q (q (w 0x2632592ce1b0aa9 0x16444c64b499692 0x2b960808ae49733 0xd5c13ac2751571) (w 0x2ec671b880086af 0xcec502ca050591 0x12844414c07856e 0x32e629484989107)) (q (w 0x28da65dc49f15b9 0xbd44364a3785ea 0x2f8e33e8be290db 0x3f2058c6890161) (w 0xbd452e40fd893e 0x338617d8d8c94bb 0x320a37bc6890ded 0x6d46bb4c8385f6)))) (q (q (q (w 0x334617f8cd099eb 0x2a5a67fc6891cb5 0x11ac445436786ce 0x1cd61b187349117) (w 0x1be24dfc365137d 0x3bc36146f986ca 0xda604583688d87 0x81a54bc4b51c29)) (q (w 0xd8c39b42078cf6 0xe7e1b2839e8e6f 0x38821cec3650739 0x33fc3dd4d43823a) (w 0x327e2358c9e8f77 0x58a5e4c2f51791 0x12d429a416182c2 0x13e653804e82c7))) (q (q (w 0x1be228ec3650a39 0x37f42bd4535808e 0x16e42db86268df3 0x33246b0869f0e3a) (w 0x93c19d8465056e 0x16de0928ddb05a6 0x1f8a313c07702b1 0xbfc6a7469f8daa)) (q (w 0x2004713895c994f 0x18a45d84cc98c52 0x19cc32b88469763 0x22145d8899512b2) (w 0x38ec471845914ee 0x20040048cc90d12 0x27ea32bc629118e 0x26cc71d88e316ba)))))) (q (q (q (q (q (w 0x211c08f8d030d96 0x18c44b5858512ee 0x231c2328657131a 0x195e31488010012) (w 0x367c3ab86d31cd1 0x195c493863112d6 0x195e31484651002 0x11d454f83770739)) (q (w 0x1f0c3e289f30eba 0x29bc4bb8aab0cce 0x242c20a81130252 0xc7464f83411302) (w 0x309c26980490636 0x25744ca851908ca 0x18a44718847118e 0x4a600486571486))) (q (q (w 0x119464d89e91969 0x1d3c0898c70873b 0x10562328d9f1c56 0x1b941ad818d1041) (w 0x1d843b181b10e62 0x1f0401c8b230906 0x29bc6928dcb0226 0x26342c2897703fe)) (q (w 0x10544938093073a 0x11944718a430252 0xd0428c80090cae 0x39643148847132a) (w 0x231c42389950daa 0x10946d641298c52 0x6365c089fb14de 0x29ec12c85ef17fd)))) (q (q (q (w 0x132c29642598cf6 0x9644ac8983048a 0x19ec442820716a6 0x259c727853c84b3) (w 0x2c8c4f981130ee2 0x96441084d51562 0x2214232847d0126 0x211c4ae8507118e)) (q (w 0x195c521862911c6 0xd6e094867b0012 0x7fc606848f17bd 0x249c2c4897714de) (w 0x238c094867b06b6 0x2432b8a430c52 0x249c1518a6e86b7 0x26342c2859b12ee))) (q (q (w 0x231c4718a4306b6 0x18a44ae80090cae 0x25742838e0d1cb2 0xd6e31488c7108e) (w 0x29dc1da806112cd 0x24c22c8c9b12e6 0x2f221cecbe30cfa 0x12ec3e08d531292)) (q (w 0x16244bb8a6f03fe 0x18c44b5839d124e 0xe7652188e3110a 0x25640f4803d1559) (w 0x7fc692822704a6 0x22142b0858512ee 0x290c04984b51cb2 0x10561ce898d11c6))))) (q (q (q (q (w 0x249c247c59b1cb1 0xe761ce898d082a 0xc7c27d8b6b09b5 0xe744f781311c1a) (w 0x4a41ad85370cfa 0x2432b814f108e 0x242c4c0847d118e 0x1be2094c6350c52)) (q (w 0x1114008435b9366 0x73c165439d889a 0x132e0de8b24882b 0x132c6f1852718a9) (w 0x257433e89271c52 0x9d613a83588997 0xc5a26dc7a70ccd 0x108c0c285510cb2))) (q (q (w 0xed4171824507da 0x34a469282251ba6 0x29dc01e800d0016 0x2d7c22c8cb502c6) (w 0x168c4b141858126 0x2631a80088a5b 0x33f232bc06707b1 0x5a232cc4411406)) (q (w 0x3a440547a78106 0x38fc46549498fce 0x22fc079881a92e7 0x178c60a8c3a93d3) (w 0x215c0044a038676 0x29ee32c87dc90af 0x3bc400885712b9 0x18a409488c710af)))) (q (q (q (w 0x369c0498258955b 0x20844ae800908fa 0x4a4077880101e6 0x44c71942598c52) (w 0x260406d846f08fa 0x265428280ef1002 0x26547168b2392ba 0x244858259164b)) (q (w 0x231c493895d1302 0x96655686290252 0x16140d78a6d12ed 0x18c4151896b19ee) (w 0x257406d846f08fa 0x200404980f31042 0x2634004812901de 0x231c4ae8da70c52))) (q (q (w 0x2c8c71742a38c52 0x231c55682590546 0x25744c080090252 0x96631a8629124e) (w 0xa8e14b82910e01 0x215e31488570251 0x257448589811649 0x20047188a6e94db)) (q (w 0x25ac2c4897701de 0x4a442b8a6d0c62 0x369c31482590012 0x231a12cc62912ba) (w 0x96631482590c6a 0x34da247c48f1319 0x6c429b89d90996 0x290c12c80f31042)))))))))) (q (q (q (q (q (w 0x4a407788010012 0x395452144cb8c52 0x4a407788010012 0x13ec32748578c52) (w 0x211c2c48e0d12ee 0x221406d863112d6 0x96407988210362 0x3bc40080091486)) (q (w 0x215c4ca84cb0252 0x18442ab44cb8c52 0x7fc3e0860b1aa6 0x6c4442860314de) (w 0x3962301c68909e6 0x180c4bb860b8b12 0x180e0d88761124e 0x265427d83971be1))) (q (q (w 0x211c36a8e0d139e 0x1a2430188e3056e 0x6c42658761124e 0x2412c80f31042) (w 0x4a4077880101b6 0x1d84493848f0c52 0x208440081b10996 0x36c46380f301de)) (q (w 0x96431480090252 0x1ed444b40098c6a 0x20ac2d0883c8253 0x227c2c388a084b3) (w 0x16543fc43978f9e 0x4a42cf889e8997 0x280434c46038f6a 0x26cc2828a9f0f56)))) (q (q (q (w 0x184623286410f42 0x16ec26984d1073d 0x16ee2328483009a 0x193e2cf85ab113d) (w 0x141454f86110b75 0x26cc3d189f308ca 0x19043d58a010f42 0x2064446883c8d33)) (q (w 0x259434c87410dee 0xe5c2b6814f0382 0x24447864f0252 0xc7c72f8a5e8f83) (w 0x322c636485781e6 0x2bc41588666939f 0x27344d98505153e 0x1b0c00042b18f42))) (q (q (w 0x199c33083410c46 0x268c026856f110e 0x11942828a9f0c22 0x1e844e689b30f46) (w 0x17c430940018c82 0x243188c608c23 0x14143c2869893b3 0x290e32087a1139a)) (q (w 0x25f237cc4fb0df1 0x1e82536c8a30b4e 0x17a4232864106b6 0xe5c33d8c0d09f6) (w 0xcec158435b8012 0x1a6431a888e955b 0x141454f878506ca 0x15b432784650e82))))) (q (q (q (w 0x1e844e689b3072e 0x20f21b2c0090c82 0x21c42d087f70e06 0x96234cc00906b6) (w 0x21c434c87e70e06 0x202a12cc00906b6 0x1bdc3e085a110ae 0x193c094888f04b2)) (q (w 0xd9432087ad0d5e 0x18d4004835b10e2 0x290a094c9d90c62 0x136c24042598d92) (w 0x54a1adc3410a32 0x103c2dd436581de 0x21d42cf8c750902 0x262448988cb1096))) (q (q (w 0x27cc232847d12de 0x28043d089b30f46 0x16ee4b084db8f56 0x193e2f486f91819) (w 0x15b423285bb0cf6 0x2432087a11366 0x44c1c9885c8b77 0x3bc37b88048d33)) (w 0x37cc8cb12e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1416262034386644583660473339970302164989296693),(2,15089819494550180372486),(3,9445872508950931800237),(4,139096274690133),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982156111924),(23,66498890031625530464845957),(36,572010483016966175),(39,465557787601701690339607770583649765965828),(40,128450951049373550557331463),(45,13825794191),(50,64987179143083960426365063),(53,119996218156275477900419097),(60,1121523314164293729),(66,65289853509024612403519621),(80,544759511306622050728527675525),(88,1139543211977056432),(104,129660319644891343849947155),(110,17614157431096058850378155918396276740),(113,3136225748696426758169),(120,262463237744553761983627837444),(126,7933059319581075726472),(132,65289853400911829846261893),(133,8117540287063193264261),(136,954862087519248519),(148,139099495915605),(154,68009493705636830541693076),(165,117657945956485),(166,65289890352963816999035013),(176,846811742625592670095011405906),(177,345768926515665459991209404285671458414724),(189,38091501592240599280801997147843420200528418865158),(191,986374640124461203),(194,12857061558880534451715168613163576575268321601404518796632217),(195,122608030015634),(197,152464114477142015958780081212700852887598),(198,8523359642337582440617),(201,102265387180181),(222,9445746396616225054880),(223,175930383761439),(224,548888),(225,1040449724912705683),(226,12839352759550854438940),(227,108312969494662),(230,1387137825308483604),(234,1387164214124453908),(236,10773348923201055662084),(243,810742502202318980),(244,1026919682631049348),(247,17613609726801645310645872814238875652),(251,10847144907794660253702),(257,132506654793903),(259,77078356138405333248000157),(260,1035923583082487942),(261,1035927981732978822),(263,792375319181330021054232731685),(269,981897982156251301),(281,945892588104301574292467490895),(282,32038784983802034472189980),(286,1148557008301703358),(288,2150170653798360943369593620054020),(290,102266259734690),(295,1491011),(300,314473343748102620391976534069),(310,1396146124410445839),(312,8117540287063462060180),(314,4685896367176086364180),(315,128452426897000134244352014),(316,9372062948129247821877),(319,1144046262788145329),(321,1144045712428351662),(334,1135039057156775977),(337,1842034377115516977),(344,933476609773169363829119238199),(351,1396163717401862163),(354,227799103071384261606796066828),(366,138555176132681),(376,224307217989731),(377,1121500773102297238),(391,130870721258093759498174490),(400,14093884489946423025695),(401,55617266207344130883035289),(403,3481969),(404,1035920280856076328),(405,860291444757594268),(406,138551150149807),(418,1720444882952609823),(425,17047216301),(427,38386863039906499495591956),(429,115465034386544842267836447),(432,80273342496835),(434,1261054628464893974),(435,32039670540121858879045636),(436,76171182104311845520310405),(437,887298196832829572),(438,896305396087570564),(444,11953940561512800755716),(448,14563614787),(453,1026937276964864197),(454,954875284611965060),(455,1026932878649892996),(456,1026937276964839556),(459,126459139391609),(462,1013429776953188485),(463,262474119257666047147497807878),(471,963883583378350214),(472,1035941177416278150),(473,75264155630653003640766633),(474,1035945575865442438),(477,6308091860250353609142682482032660),(479,262463237855265752722788368388),(485,15237433991081509568534),(486,981901280825409620),(496,1040449724912705686),(497,15053020595190753755202),(499,923326993851793540),(501,932334193106534532),(503,8296352310013454361379438493581316),(504,986377388634980484),(505,119860593524899),(517,186922681524277),(522,11363433067675876753413),(523,2576145827664243249198766473297964),(526,1391662868097286164),(540,1585329197751640141),(545,2271892346101135253292025345753104),(581,262472305979671133941301526556),(583,1139547061273690185),(605,1148557009375518910),(610,972888033585070151),(611,106398016348957236963983437),(613,1035911485299433496),(621,62645021597958552260020152195722436693),(654,285874654179276371324398076243527028185122953760915460),(662,1035953265466482729),(663,13577871053491706396720),(665,69823878703367138647023751),(666,3689691127350883926025),(687,8892362091552025682056),(705,1071983719337238694),(728,46528010486804940586365124867493404692),(729,15053034108739421585474),(731,38386604889069510212132884),(733,5132046386646686977498883381977173),(734,999920078253678749),(736,1148557009375576286),(737,1139543212245418148),(744,1080994217999302828),(745,8892371098750474723463),(746,1121523314164293758),(755,13503521126143398363182),(762,140204444541103),(763,1144046262788341966),(764,1080995317645164718),(765,1144046262788145326),(766,1013428127551529110),(769,125357748715641),(773,1139547053220487241),(776,9445881516151260446895),(787,1261048029516038161),(802,1396146124611698719),(803,138553766518825),(807,103372603458566945361289298),(808,6715425560588031008820),(809,11474338736291845914697),(810,77380439947315850935247001),(811,936859236700815369),(812,508960090381336593),(828,141303955308656),(842,1751936540138848260),(843,16710443045),(844,896299347095511125),(845,1787965337157812228),(846,1261048030589820948),(847,45943867010210531381780504),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,3514711),(852,299611715862668706633109151764),(853,12544222866021097381908),(854,2891897),(855,3547445),(856,103370500236976676494098519),(857,1751958533056086060),(858,178283314408939000453610389508),(859,3318025),(860,3481873),(861,1769972931565568044),(862,126035017979635242799349786),(864,9408924968811891458255),(865,25691666153878105062809606),(866,421964425521710937570674693505602948218884),(867,279253416822571030),(868,66526158282805),(871,3449113),(872,3514649),(873,3547417),(874,4685864854622742945823),(876,132506654990537),(877,3350811),(878,227806659927749087301724176396),(879,3514653),(880,1387155418165714973),(881,3514655),(882,3547423),(884,3252517),(886,3186983),(888,3252519),(889,252559716987521837668862312452),(890,3547433),(891,9335137992515777699993),(892,5152358509833485262038767462162453),(893,1783483730447679532),(894,14942340130748496445506),(895,1819512527466643500),(896,1842030525603495980),(897,572023678968258585),(902,16911949879),(903,2287666510257906286612),(905,51177427936563469212387987540404125700),(906,1720444884831887391),(908,127007083249799),(910,3547447),(911,8302025743298712903840),(912,8892362091551219982469),(913,1148536666665377993),(914,6247705145133938837241673724141572),(920,3547457),(921,8449622213886123122823),(922,30225949719762040749342724),(923,262473514794756239832910438404),(924,1783483730783207455),(925,3318085),(926,68916741666347340694462600),(927,968375087236694169),(929,3318109),(930,14610298737421724516418),(931,1040435979876753577),(932,80273342496875),(933,981897982156013608),(934,1040453574210543817),(936,138544303775767),(937,115465033918161135642271766),(938,3514709),(940,1135011022027194523),(942,3449175),(944,68009493773195773224362132),(946,56494218272293882079840806851290644484),(947,77380144799411770624311449),(948,1026900988382969956),(949,76473450434699699231654041),(950,981897982156275784),(954,226505905651792),(955,954843394345042004),(957,138548264091780),(958,3416421),(959,3449191),(962,210015244607582),(963,9187383865151929393300),(964,14610325770565971460142),(965,1143994578694602878),(969,2531609),(970,1080944183911415920),(972,1860053722890649650),(973,963850593599782998),(974,819735405523927094),(975,1035908187637710950),(978,3449209),(979,65287897906426778783719557),(983,1008886589873487968),(984,631424382328659081766752018552),(985,138548934582325),(986,125357748330537),(987,4685909891720205819926),(988,1117012568181407864),(989,626470505961037424157638836400),(990,7268841412844082880644),(991,1860056471401062438),(999,126459139006505),(1004,8892344072204908544196),(1010,9150490359409638965264),(1014,123314344747336099095494722),(1022,12080414772),(1028,1819512527802261548),(1031,8892371076208741654664),(1038,227056332455986),(1043,126457260343417),(1044,80273342496798),(1049,101166009729078),(1057,123315119627687931564097602),(1062,11363649242107861958661),(1063,1396163716932059167),(1064,1148557009174143198),(1066,1153060606586691772),(1068,3468379745755899019284),(1069,115767265224433358701256726),(1070,544983389372465174),(1071,9445818464106740195533),(1072,1396149423549374502),(1074,10330568524683177787400),(1076,1026940575633997924),(1078,824251651548455047),(1079,1148541615004549255),(1082,139652338819167),(1084,131956697792633),(1085,68915560930593840873668740),(1086,4685743240939995267094),(1087,64987179224159199817810068),(1088,69827109027871),(1089,1040455223679312073),(1091,1720444884026613847),(1093,1540281106178498585),(1094,572023676686557213),(1095,1026919682362253364),(1096,833250047327371304),(1098,1153061707239080118),(1106,123315119551120691188826178),(1112,9482765963555997745204),(1113,983027757818548728225922727940),(1121,10810242428942808555524),(1122,9297848146915528572982),(1126,544965795038617622),(1127,139650191056927),(1135,9482765964655509372982),(1141,1396163716932083743),(1143,534850852245957912112554639492),(1145,1080989266975072308),(1147,1144046262049292409),(1148,1153058408301519017),(1149,1080989267109290038),(1151,1144039663100477561),(1152,175925887344677),(1153,109959283777566),(1154,125357748330526),(1156,125357748330609),(1158,1116972980930379896),(1160,1026930678418055222),(1162,1026937276695781460),(1169,77379554463061318557016224),(1179,1139514621251829917),(1188,6198808653876867432469),(1196,1148522920622260386),(1203,9408668240540165488790),(1215,65894390187793823386845316),(1217,9445881505702342918306),(1219,68010268698602296885641361),(1221,2251609936497483573855380341899308),(1228,175925887426591),(1229,12618036868861838114889),(1230,12618036870511105556559),(1231,1080990366620917814),(1232,2892057),(1233,1540282755446382614),(1234,1720444882952806462),(1235,14905478176593420918833),(1236,108313439240333),(1237,12618009843414641926169),(1238,11363577188362718978073),(1239,11363577188362450542617),(1240,1148536666665377990),(1241,3383639),(1242,3383607),(1243,1153054011731583152),(1244,3136225745947647483926),(1245,1697904891965677588),(1246,66498963579883003948712076),(1247,30830486416546749686530052),(1248,1265563178176757782),(1249,1860056471401062422),(1250,12655038443398636167190),(1251,1540282755446104086),(1252,1396149973036736534),(1253,11437373172956055117855),(1254,3383679),(1255,4464535452037144829983),(1256,1134976930924896311),(1257,1035932930072174726),(1258,1144045712428294318),(1259,1482872),(1261,3137657),(1262,27808503967456349481631766),(1263,27807507699143586152136724),(1264,2629941),(1265,175925887311889),(1266,572010485097603134),(1267,4685968444013859700798),(1268,8486313007608073199637),(1269,977365238222061640),(1270,977365238222078024),(1271,3210003715043230998548),(1272,1261055726500126728),(1273,3416405),(1274,4685909891720541347860),(1275,13023865238483448250441),(1276,1544788004811014224),(1277,127006882062505),(1278,1040449724912951465),(1279,127008023060646),(1280,3514721),(1281,4685936917164583174191),(1282,2287666510258040602644),(1283,1724931989905834064),(1284,1040450275608436886),(1285,29319919527918515213860884),(1286,8191327264457543041159),(1287,1720444884831944759),(1288,1139547061273690153),(1289,1026943868463800416),(1290,2629943),(1291,77380144799410671112683673),(1292,1387138925356941332),(1293,153940822007828),(1294,2039860),(1295,139104864895060),(1296,16979525716),(1297,16979230772),(1298,262470492037476332793191841836),(1299,16979525684),(1300,968375087236718727),(1301,7933005284632488460420),(1302,7748722306208515335563014614532116),(1303,972895730502123655),(1304,3088693),(1305,2531449),(1306,544965795038658580),(1307,855784545856987271),(1308,21476401329),(1309,4685981954812741410833),(1310,972890232944377992),(1311,1135030815786934473),(1312,3416373),(1313,2576165631984456666251071767199797),(1314,9445872508950931939516),(1315,9445872508949925167261),(1316,56494339993988603185526910993064755220),(1317,25692699239112873404039188),(1318,977365239832690760),(1319,1080989265096024088),(1320,981897982156128310),(1321,270245118056202276),(1322,725163659088871452),(1323,828755251108716616),(1324,1153060607593250925),(1325,8120664112),(1326,824255500174696583),(1327,544983389372448788),(1328,193520556818509),(1329,1720444883154198590),(1330,77380587521269540660576461),(1331,1531270607113969684),(1332,138554573095033),(1333,1144046262251012262),(1334,131952670613611),(1335,1040432681274646678),(1336,138553096519884),(1337,999920078253432979),(1338,8892159400978538594440),(1339,9445872508950126370985),(1340,115465033918152339079282710),(1341,74958714018894321384390718),(1342,1153058407294771353),(1343,8892371088852520714312),(1344,170978085101599),(1345,4169419057209629024276),(1346,7969952819276588228756),(1347,64987179116064012466552977),(1348,1396185707164614694),(1349,60148745390680774917136406),(1350,65288783381671362859958405),(1351,1387154318989631508),(1352,175930383663135),(1353,3137847),(1354,38387896242242555199545369),(1355,77380144799400223604736153),(1356,17047691390),(1357,1387141674270367780),(1358,29058646064),(1359,12618144956902162448454),(1360,175930383720496),(1361,1396149973036736550),(1362,9335083938325132976273),(1363,1035947774888738918),(1364,4686022487209388245054),(1365,314470321470415540720478142508),(1366,113949781466451338358046775),(1367,1396185707164639270),(1368,12544222866021097578525),(1369,16711352344),(1370,29319661241974634808860701),(1371,15089828501747556081668),(1372,279256165802983444),(1373,1585329197751697481),(1374,68010194893611054185111712),(1375,1153054011731607725),(1376,1013428677844263110),(1377,270242367599198228),(1378,1013430327178879174),(1379,435579043897361968613270922093486078681105),(1380,238045945298952),(1381,170977749499935),(1382,810733700538114069),(1383,810717758425391156),(1384,12987318545649949704244),(1385,1261030437330010129),(1386,21476286526),(1387,11363577185613537116185),(1388,105015575691437),(1389,138542156292119),(1390,999917878961954969),(1391,11363577184513824161817),(1392,4685855830930679390233),(1393,1261146439967514644),(1394,66497856775238581711151237),(1395,18858098736),(1396,3579082725447514095624),(1397,3210116313280386637844),(1398,3394583760612538630164),(1399,1720444882952634419),(1400,13909417040410885677094),(1401,1265562078530797588),(1402,12544222866021097775172),(1403,1585320401457291293),(1404,16913473636),(1405,6896281739058667973788143892611076),(1406,72845455238512379174199438),(1407,136903559774294),(1408,2629913),(1409,972895730301067411),(1410,279249566853939220),(1411,12618144956902162473030),(1412,100061396803607),(1413,1955580071587468181512),(1414,1396146124611698710),(1415,176473294159880),(1416,1157562006184059030),(1417,1261037034399662085),(1418,62870636653085369849487502),(1419,27917795388),(1420,138544975437911),(1421,188572754493520),(1422,140204444623079),(1423,39881383643390443131807643919503704200),(1424,9150553435095270719608),(1427,109413756493959),(1428,1121528813467541688),(1429,212945636025492529259076435972),(1430,9445746397715736690781),(1431,69521204589656107308613785),(1432,7969822193993922060423),(1433,77380587521266241387438240),(1434,77380144799408473029337248),(1435,77379554476576516559077533),(1436,65289410679057909577621637),(1437,139654889914463),(1438,7969822190145161576581),(1439,1121528813467664568),(1440,15503507527),(1441,15502729255),(1442,544987237797502998),(1443,1013431976379195542),(1444,1117024664419237929),(1445,126457259958313),(1446,15503270023),(1447,131956697145385),(1448,1080963973643952151),(1450,572017632124321840),(1451,228702579818544),(1452,8523368653936024158343),(1453,1148541614534877334),(1454,1540340479806816278),(1455,8892344072204908544136),(1456,1153058408905646264),(1457,1080989269122555988),(1458,8120680496),(1459,69827108929567),(1460,140754602934335),(1462,131954818097193),(1463,138550679625751),(1464,1121514518205350023),(1465,131956831363173),(1466,77380144799411771899838671),(1467,567607605098280528745254893184366885879814),(1468,109963377180735),(1469,1026930678283837492),(1470,138553767559289),(1471,13909236889828251312135),(1473,1148550411634270377),(1474,1720444882952609847),(1475,102762421323924269040902169),(1476,3394583752915957219336),(1477,15384967400829514850324),(1478,14647012062339038109700),(1479,123314603042287727034376258),(1480,1585320401255964703),(1481,175929444237353),(1482,1819512527466668073),(1483,1396149973036507155),(1484,1117024657037123625),(1485,1585336894333083733),(1486,1261054626988498963),(1487,38386973864503724162400276),(1488,77078171589914098054824056),(1489,13909236883231651323929),(1490,136347495424055),(1491,136347965653055),(1492,1116962534630105183),(1493,572010484359102495),(1494,14094708658021262041135),(1495,1144034165945630846),(1497,76774722469722402436710526),(1498,11437553313092724842521),(1499,13023973324872827199510),(1500,1148557009375445182),(1501,3456759802610970293228846808983953707041439748),(1502,1720444882952527919),(1503,1135025315879510148),(1504,1396146124343336982),(1505,9150292209824074612856),(1506,66522131365896),(1507,214020291254243630300654520572190951052600703864324100),(1509,1482836),(1510,130857387614409),(1511,1148550411634532553),(1512,21476384830),(1513,14094897809210108289103),(1514,175925014814737),(1515,1026875694313054231),(1516,1135017066924613713),(1517,1085493417432424617),(1518,1040449725718405270),(1520,1720444884026376251),(1521,1148557009375469775),(1522,59243416400319521383055493),(1523,15302303785),(1524,140203907670214),(1525,140203907670182),(1526,1035953270835585078),(1527,981902380337037398),(1528,1860056473280430142),(1529,972895730502393991),(1530,1135008822264774680),(1531,1085498366040055973),(1532,1117018065336205353),(1533,279245718563225617),(1534,1589840494832894014),(1535,9335169515514481582200),(1536,1950105370647273477),(1537,1040453574143418569),(1538,8523368657784785150088),(1539,4685743240939995267092),(1540,139654888955999),(1541,1085494517078286505),(1542,1153061708514517214),(1543,122408425186410819356295234),(1544,119688342092277903713206338),(1545,144295676136054666420131823466145571323924),(1547,3579091732646768836616),(1548,1080983771162443888),(1549,12876304794493026664514),(1550,8523395679932774949014),(1551,68916741666347340694356100),(1552,1040440377788924038),(1553,972891882211819653),(1554,68916741666351189388239046),(1555,3579091739247865643028),(1556,1080995317645164735),(1557,9445881515601102094542),(1558,8191327264457543311495),(1559,66498484090639526938181777),(1560,572017632325533727),(1561,66526963810396),(1562,66526963794000),(1563,1396146124410314774),(1564,1396146124410314777),(1565,1396172513025081391),(1566,12617996332616565121031),(1567,1585320400517718047),(1568,1148538315999994054),(1569,71946493676245762537683182017566621702),(1570,3407993),(1571,2793593),(1572,12544240884268098854917),(1573,140204444598503),(1574,207264452165712),(1575,1585320401457192977),(1576,12986944728738600427537),(1577,175930383761463),(1578,77379554490087314904653984),(1579,1035950524204638342),(1580,60754721230774898969837608),(1581,9445818459157528420528),(1582,1540298698834763798),(1583,3579091739247999860758),(1584,131956697530489),(1585,972895730301067417),(1586,3579060210200169824287),(1587,1035950523265114246),(1588,14093884491596093440031),(1589,14093884491596093464607),(1591,462801633109047799366691630839095225655302),(1593,136905171460193),(1594,1585320400987488287),(1595,12618469232568678670421),(1596,9445818464107209556049),(1597,127006882062471),(1598,8523368657784785150148),(1599,1819512527668027438),(1600,9445818463006959935664),(1601,8301940156211544694937),(1602,77380144799411771564171424),(1603,51177306242105847302383458256748167174),(1604,12617964804669589348377),(1606,14093884489945752133694),(1607,3088695),(1608,12618969115633971027999),(1609,554009278781251606),(1610,544969643463712790),(1611,1387141674270367764),(1612,1139534415481462938),(1613,8892344063958369771673),(1614,65288783422205409042309253),(1615,436899197473169428),(1616,175925551824927),(1617,12544222866020157857817),(1618,12655038445049581330454),(1619,1153058408905384089),(1620,1148554809278275768),(1621,131956831363145),(1622,3375225),(1623,77380144799411771899830473),(1624,76473450434700800018350225),(1625,1013431976378704022),(1626,8892344063958235553945),(1627,15237433991081979469849),(1628,1148538315932745878),(1629,999917329071923353),(1630,3539065),(1631,14093884489946423287870),(1632,810733705034899477),(1633,1387155418031472669),(1634,8892159398779313856648),(1635,68009493773195772754575508),(1637,16979230787),(1638,118761685901462),(1639,38386973864503722148880409),(1640,9187383865151929393302),(1641,279256165937201174),(1642,175926021529617),(1643,1720444884832075831),(1644,122060287959175),(1645,9187518998432269648040),(1646,1121523315909517447),(1647,77379554490089514531528857),(1648,815244452427931781),(1649,115460939060763134205345854),(1650,1121523315305422983),(1651,1396185707164614678),(1652,1396185707164639254),(1653,1008926177124515936),(1654,7969961826475842797703),(1655,127008022798471),(1656,127007083274375),(1657,68010268698602297154412704),(1658,8302034753246343667857),(1660,2302073),(1661,77380661308244735987212496),(1662,175929444253713),(1664,1441221703773904944),(1665,1261055726500126740),(1666,7969930299079226892441),(1667,9445872508952139899081),(1668,15680241429891399680048),(1669,7969930299079092674713),(1670,62871706577752443885592712),(1671,72845344589573134576918664),(1672,1585336894333091871),(1673,1585320401323089951),(1674,8486502191785355886792),(1675,8523301086745326813319),(1676,1040432130579177622),(1677,68009493773195773224362134),(1678,8892344072204908527752),(1679,12818784304),(1680,828762948092764295),(1681,175926021627933),(1682,8523224525001905701000),(1683,65289410679057909309161607),(1685,1148550411634614494),(1686,11879260222),(1687,1085469776657326242),(1688,9445872506202152755387),(1689,7969961814377993674887),(1690,8302025743848535490655),(1692,999917878961954963),(1693,75324666880020),(1694,66522131382292),(1695,1012737713966424133435226759174),(1696,38386973855492675073204244),(1697,382836208453279769),(1698,1261030437329993745),(1699,544965794837348374),(1700,193528073035870),(1701,1040449175089889414),(1702,9445872508951535943856),(1703,1153058408905506969),(1704,11363649242107862130708),(1705,828759099802173573),(1706,954848886466486293),(1707,3468379745756301697044),(1708,103915929854108),(1709,119687567288493311217205314),(1710,13503521126143398363185),(1711,990909029500002437),(1712,11437373172956055117849),(1713,64987179224159200287596694),(1714,14315123785353289572356),(1715,7969822190145161552008),(1716,11437445230550093045801),(1717,10330559516384411435016),(1718,119989023840511190087385094),(1719,65289853400915678338285701),(1720,15237433991081509568537),(1721,846844681832268992830538719254),(1722,64987179156600257604927636),(1724,567607605098280528745254924711213544914950),(1725,1860038328989687878),(1726,65289927187904618030112904),(1727,623989788112905138417150001206),(1728,1842030525804879918),(1729,10847144917140509089798),(1730,2150175606465360032561456914800686),(1731,15384967400829514850329),(1732,12684566576),(1733,4381493223491685054086858595696774),(1735,7969930299079226761361),(1736,7933036810931807658129),(1737,100616454529047),(1738,9408924975959790854352),(1739,12617996332616766447641),(1740,15089819494548301324294),(1741,11363649245956354228265),(1742,3813890259492879036830220177704968389874860052),(1743,12544240880419607224340),(1744,1261038133911388179),(1745,126034243319974085320417305),(1746,14093884496544566591535),(1748,36573732677505322381123604),(1749,152458630924802334858062705820768063848457),(1751,1585320400853270605),(1752,103374594950219900188172295),(1753,42540326459839134726127979782523256977),(1754,262474118076930293647676858374),(1755,1819524075560099884),(1756,314468810091802611547632033836),(1757,6247705145132758223095811149037572),(1758,762659319474213650280250245124),(1759,1860056473280561207),(1760,75263934134592488791523476),(1761,623994323798500117755466940549),(1762,1121496922798088324),(1763,1121523313090568342),(1764,1824030971037630470),(1766,132506654728358),(1767,9150598491985956544632),(1768,9150598490336890331256),(1770,76473450434699700238286993),(1771,175929444237357),(1772,1117019159478968393),(1774,1135000025098764425),(1775,12618707953585297743957),(1776,68916741666350639430566020),(1777,9335169517714511872120),(1778,1139547611097399480),(1779,8377402758951173006399721909198870),(1780,1013431426018943123),(1781,14093884496541143916583),(1782,4685981953161326624815),(1783,1121528813467279513),(1785,9408979015306290381007),(1786,1085493418036633764),(1787,1153061708514517087),(1788,1153058407294894233),(1789,10330505457795518857223),(1791,846816276281933195937739104338),(1792,8523359642337515217047),(1793,74961702832839809687953528),(1794,9298167867300605272084),(1795,69520023849408354581545094),(1796,1396207697397170198),(1797,3579060210198559006740),(1798,3468379745757912539167),(1799,1400666216913584157),(1800,9297978721613948559413),(1803,262463237929012188374643032068),(1804,9445818463005617758384),(1806,1540353673946095638),(1807,871613155500394659892387553359),(1809,69823472874997517238272169),(1818,1950128461331210262),(1820,2150173131190039560047447305871388),(1822,77380439947316950446899353),(1824,140754602811582),(1825,1950091627557322772),(1826,1260136399559330621244211740964267442271469572),(1827,1085494517682479270),(1828,12544240880419606929428),(1830,1117024664285020233),(1832,1080989269927862368),(1833,1026904286044692504),(1835,1071983718800367782),(1836,139104864895076),(1838,1080990369707925604),(1839,11363649250904626339860),(1840,9445872508950126633136),(1846,9150157083689821372469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2707819,get4 s2707819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2707819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x340c1b78cb51009 0x23fc42586f914be 0x19043d686d30252 0x16ec344864f0012) (w 0x119432087a11366 0x61454b45bb8012 0x11d20c2c2f5096a 0x29044f9831f1cbe)) (q (w 0x47c68186cd1826 0x161c4bd464f88ca 0x161c45f46f992de 0x103c1cf4741917a) (w 0x2e442408c3d14c2 0x255441f850718ea 0x11942cf858712e2 0x202e17a89668f83))) (q (q (w 0x1fdc4058c9111b1 0x10bc089811f14ee 0x20f42838c750906 0x28043e0887312a6) (w 0x1e843d5871d1366 0x4a423286410f5a 0x242dd86f90cf6 0x21c6509895490af)) (q (w 0x27a407786f70ff1 0x161c46d891f1b52 0x1fe24b9c0090b3e 0x120c089811f1016) (w 0x29dc4ac867309f6 0x21dc48f883f08b2 0x24232859f0b0e 0x1fda4ecc67b0252)))) (q (q (q (w 0x120c089811f1016 0x29dc4ac867309f6 0x20f42c9891d08b2 0x11944ec896310e6) (w 0x2437c867b0252 0x20f447588d893b3 0x1c744d989d912e6 0x1d0432087ad0f42)) (q (w 0x16ee42b80090b76 0x21742408ab71149 0xdbc1fd83770b62 0x11bc0778a5f08e6) (w 0x1b4c364863f08ca 0x26cc3d189f30f5a 0x2a7a2d8c6410f42 0x254c42bc9b31682))) (q (q (w 0x16cc2b348a58f42 0xf8c30f837508e2 0x199c64686630586 0x2eb41378d01110e) (w 0xafc07a80050de6 0xcec5578da916fe 0x119412c895711ae 0x1c74398824f0ada)) (q (w 0x1e8c3be89f30f5a 0x167c32087a1139a 0x22bc55688ba857f 0x254c55688d88acf) (w 0x11943208567057e 0x26cc4e6835a857f 0x190412c87a11076 0x159e2cf856d08ca))))) (q (q (q (q (w 0x34bc0ce831505cd 0x7a401c8035126e 0x3494407822704a6 0x24c448880d099e) (w 0x1dbc3f48af70a7e 0x20b428288570e06 0x11944298b7b1176 0x83415f81ff05a6)) (q (w 0x67600481290b76 0x67432085671149 0x83423282bf03fe 0x67600485bb0252) (w 0x3bc2db88dd0b61 0x1c0c42085b0857f 0x11941ad87e28acf 0x19043d089cd1366))) (q (q (w 0x3c0c245b38012 0x11f42b385b302c6 0x1974094800908de 0xd6c48241638d12) (w 0x1e844d989cd02c6 0x58e00484650c82 0x20b40c287030fd1 0x11f40b1885316f6)) (q (w 0x1974094800908de 0x58e0ce86890b76 0x2cb22b3c69f0fd5 0xdbc240847109f6) (w 0x12d464d8cb50726 0x119422c82bf0ace 0x244436a8904857f 0x26cc32882bf857e)))) (q (q (q (w 0x19043d187a113e6 0x242dd812902c6 0x29ba0b1c19d0d12 0x26cc17a84830226) (w 0x14643d088d90fee 0x20f432086d50e06 0x4a42328163117a 0x2aba0b1c0090b76)) (q (w 0x164c0008a9f0ae6 0x11944b1896512a6 0x26cc3d6871d0d92 0x26cc3e086410f42) (w 0x19043d58a010f42 0x242dd81630e82 0x16c40c287f88003 0xafc43b8971123e))) (q (q (w 0x11bc23e859f0b0e 0x1e8c4f9865d0252 0x2432087a11366 0x6143fb419d8d12) (w 0x1b54381891d11b2 0x258c439883d0b26 0x1d040008689033a 0x11f42dd865d02c6)) (q (w 0x18c4094800908de 0x58e07a83be8003 0x170a0c2c09314e9 0x15bc240419d8396) (w 0x1fdc2c387f8857f 0x631a80008acf 0x16c6439858710ed 0x16ce2cf8587123d)))))) (q (q (q (q (q (w 0x16cc48e859312c5 0x16de1b6857a8b67 0x16ee439859f14ad 0x9c39a85991089) (w 0x54c0ac81230232 0x119423a847307f6 0x1b4c43c83b71c16 0x19043d189f30f5a)) (q (w 0x187e31a88f28b87 0x293c2e1865181de 0x39722e1c0090002 0x1444327469f96e6) (w 0x25f44228d570a2e 0x1aa471c45118b32 0x14444b2883d1aae 0x11cc2e18879076e))) (q (q (w 0x293c623847506c6 0x187c00484650002 0x293a1b1c0090002 0x2400083630ca2) (w 0x14464ac82e686c7 0x15b43208a4309b6 0x331c34c83da89b7 0xf426d8e51096a)) (q (w 0xedc47981e90072 0x89c129814f0382 0x7fc43c80931a4a 0xbd42dd80010d3e) (w 0x18d4094800906c6 0x1e8c5bf817a89b7 0x11943208c651b52 0x4ac5ae417b856e)))) (q (q (q (w 0xdbc5bb89b307b6 0x36a43d187a116fe 0xedc232864114be 0x5ec72884b5056e) (w 0x24c1db820d11e6 0x53c0e0812910f2 0x426d88fb06c6 0x1442095c6350012)) (q (w 0x12d4262417b83fe 0x9640898e5110ba 0xf40bd88f714de 0x89c2dd825303d2) (w 0xedc0ff82f5044a 0x21e4049869f0ada 0x16645a8425991e6 0x26cc3d6871d009e))) (q (q (w 0x1a7c2b686410f42 0x3d40728879076e 0x96447d82b70256 0x4479812906c6) (w 0x3944632883d0012 0xd8c12c88fb056e 0x2400088f30252 0x29540898134898b)) (q (w 0x1c744d9884f009e 0x14dc1db87ad0f42 0x23ec15b84c50c82 0x3cc07280f504b2) (w 0x15b443c812911e6 0xd8c00480010d3e 0x18c431a812b01b6 0x8b418d8c868003))))) (q (q (q (q (w 0x346c0d881108013 0x2112027c3b5198e 0x163448f41298b1a 0x364c0a9412b924a) (w 0xc7c736422d86b2 0xd8e5d3827484b3 0x54a262c1d11615 0x37b437f44db9382)) (q (w 0x46426d45179b6e 0xc7428b44db88da 0x75c38945178636 0x145a0ebc1d5059e) (w 0x45104517934e 0x170e4d081528b77 0x187e3198001106d 0x19043d686d31a06))) (q (q (w 0x18cc3f8464f8b76 0x193c34cc0010ca3 0x1a2433d89608c9f 0xd644d3835c8d53) (w 0x31723becdb70dff 0x9123e0c7150a32 0xd0413a427b84f6 0x20b614b8db6901f)) (q (w 0x15fa116c31f0459 0x198419785d70d62 0x141442b8621134a 0x204a358c9cd1366) (w 0x27ea42bc4eb09e6 0x31fc0eb489186da 0xd64416835e83af 0x20b41158c7e905b)))) (q (q (q (w 0xa3c1ae477d8efa 0x22962d287fe905b 0xb2246cc1ff0d61 0x23643d048f78572) (w 0x38d43d648d98c82 0x207435d49258c82 0x7dc37986ef08da 0x946d88251060e)) (q (w 0xb644328c9704d6 0x1b4c35789b31ac2 0x19043d687a10e3a 0xb4c12782b7146a) (w 0x3fc486426b824a 0xc7448082ce88db 0xc7414b8c068ddf 0x27344d282b0903b))) (q (q (w 0x2c2158c5050f42 0x6cc65848659a5e 0x5c00d836a9203 0xe1e1c4838707e6) (w 0x18cc49d8703106d 0x10643c443898002 0x1e2624387531166 0x249a459c5a51069)) (q (w 0x11c4df49738b52 0x120c13989a49343 0xe223a9c7890ea6 0x1f0441b43898c52) (w 0x32945498a788f13 0x1f06282833b19d2 0x1d4e4d989cd0ea5 0xd7c1ac83351729))))))) (q (q (q (q (q (q (w 0x24ec2d28938934f 0x296a4dfc0010c66 0x1ad414f8bd518fe 0x19043d687310d42) (w 0x2766539801a9383 0x36ca4f4c31d0e71 0x121c3e884fb0366 0x1a623e804700d2)) (q (w 0xa6c52d89e916c9 0x27c4034869b1382 0x1b4c49a88ed023e 0x19043d089b30f5a) (w 0x19f442b88371276 0x24fc409892f1272 0xe2400089bf0c66 0x193c06f80eb01ce))) (q (q (w 0x26fe15b8c3880d3 0x234c4e0c207148d 0x13ec2908cb7079a 0x30345f187a1065e) (w 0x204c49786410976 0x18cc49d8867127e 0xe2400080690d52 0x1bca034c64f01ce)) (q (w 0x140c4d046a99b62 0x3912242c483090a 0x55c2a18a61008e 0x141c4d5888b1a26) (w 0x26cc5008837023e 0x1eb43d087ab0da6 0x24d449d89390c82 0x3ac000863311da)))) (q (q (q (w 0x2f1a023c0690c9e 0xd740ab830b0082 0x6b4445824706b2 0x20dc4ac811f0352) (w 0x1b944d98cb711a6 0xcbc27d87310da6 0x12ec60687ad0f42 0x219c49f86410cf6)) (q (w 0x18cc47689351276 0x39c1c48001008e 0x10632780df01d6 0x102023c14b03d1) (w 0x213c41b40418c52 0x40208a2280d3 0x1a5435f80f68083 0x10434c40f78382))) (q (q (w 0x190419d82b08083 0xd1c0f68aa28353 0xbd409d8a6e848f 0x4c44e18cac8617) (w 0x107c00b43898a32 0xc7c629464f87fe 0x1afe08987888d33 0x1684379c6311261)) (q (w 0x10435f8d191132 0x19043d089cd1366 0x4319893f1276 0x234c1c488368d7f) (w 0x18cc49d893f0d7e 0x16c21c4c6290002 0x108c1d746bf8c62 0x26d44d98c908f13))))) (q (q (q (q (w 0x1f7403b8926909f 0x268611b8ad890cf 0x1fba4d5ce090b01 0x4aa4f4c7f70b3e) (w 0x11142a8412b9956 0x436069810c93e3 0x37ca509c29916ad 0x135c2a24a238a4e)) (q (w 0xa341ae44d7886e 0x271442d8a789487 0x290a42dc3490262 0xa9c12249c5867e) (w 0x137660d84dc854f 0x150a038c0711625 0x8ce4e689b30466 0x179a3c2c7851311))) (q (q (w 0xe7a139c66104e6 0xe7e2408483009a 0x26aa1a5c34b0ccd 0x313223fc39308fe) (w 0x24aa241c641085e 0x161c41e45e78b4a 0x22ce45988449357 0x55a521c2b10c81)) (q (w 0x1b4c4d982d90d52 0x1eb43d083370e3a 0x190464a80eb01be 0x9ae09282b704d6) (w 0x1aa63fc858d0ffd 0x26cc1e58573090d 0x206c2c6881e8797 0x179e2f3899094ab)))) (q (q (q (w 0xafe23582bf110d 0x24aa116c0e70459 0x22d2235c97b0b26 0x266a443c8bf0b26) (w 0x26cc38a85190c42 0x4c44e14715939a 0x113c00848b58a32 0x6cc4c348bf888e)) (q (w 0x2615c8008930f 0x340252bc88d107d 0x2fc43d04a758516 0x21cc2cf886294ef) (w 0x32606480f690c7 0x1c1207bc1250f81 0x3172382c2a10d66 0x14140928a95194a))) (q (q (w 0x29e65d3899490e7 0xc7c1af89e11b35 0x216e28c885a93c3 0x12421f0c14307c1) (w 0x248254ac5250942 0x25f453685a513fa 0x228c2d5892093fb 0x27f42f48b83179a)) (q (w 0x1264336857e93fb 0x2a5e255849694db 0x149432482df0ce5 0x166c4904aad8946) (w 0x2b6658e8a0912fa 0x2b6656c862b12c9 0x248458e85a912f9 0x371c4518ad9094e)))))) (q (q (q (q (q (w 0x26122d4c98911ba 0x166c4be4ad98c52 0x228a585c921163a 0x1242591c2f70b3a) (w 0x2c8c3248bcd0cd2 0x308c62088bf12fa 0x259458583a5094e 0x5140a387490c56)) (q (w 0x251c4c488dd0b52 0x16a44fe89808b53 0x23744a3898912e2 0x42604481088b53) (w 0x161c4b286311309 0x2b644c045a98b52 0x12945ad45a98b52 0xd0442049fd8286))) (q (q (w 0x19043d089cd0cc6 0x15ea420c5b50b72 0x21042d44ad98bd6 0x16a431489808b53) (w 0xd0433345a9930a 0x2c2e54784729083 0xf94227828317ed 0x142c2a04b23846e)) (q (w 0x7b60f681ee964b 0x263a0f7c5d716a9 0x2782596c95f0d16 0x157c49449e18536) (w 0x157e4af893d12da 0x17ac2468b27075d 0x2c9e2be858105d6 0x1b443aa86a71b39)))) (q (q (q (w 0x19f46154b4188ca 0xc4c0ca818296a3 0x64c01f431381ae 0xdb411d825d04b6) (w 0x33642e883c9079e 0xc4c32d86310922 0x16244a1403f81ae 0x250c2cc894a8327)) (q (w 0xf2601f849484bb 0x196c2e8823904ba 0x41f484cd032a 0x116c0db84590c62) (w 0x97627085550aa2 0x35c01f82430305 0x11641f48c99092a 0x13842aa81b10aa2))) (q (q (w 0x90e2cc8942807f 0x44a580010c62 0x154412e803f08b2 0x33641d8425d89c2) (w 0x2dec15b8d46879f 0x18242be81eb1222 0xc4c0a1865b0c6a 0x326468a84950226)) (q (w 0x15540da84630c62 0xfa427083ed0aa2 0x167c4a144cd84ba 0x18c42668b539232) (w 0x912266c25d0002 0xec42be82030392 0x12542488cd90292 0x65432d85cb0c12))))) (q (q (q (q (w 0x15541f68c990302 0x5262708a730aa2 0x6dc0a4800116a5 0x18c4266825d0aaa) (w 0x606270855108be 0x44a585a51231 0x8ec31885d0832b 0x35c18981830cb6)) (q (w 0x6cc0ca8c99092a 0xfb412e818108c6 0x13842aa855107d2 0x174422f81b68303) (w 0x60c32d823b0c62 0xfa424a80d70626 0x326427085510aaa 0x6cc0a484628307))) (q (q (w 0x15541f483ed0306 0x6fa0a4c4e10aa2 0x18a44a641838e62 0x6040008149032b) (w 0x25341e48c988293 0x52422c8629110a 0x13842a8855507d2 0x25320a4c1810002)) (q (w 0x6040008629007e 0x383c674403f8292 0x2654101c8e3056e 0x57c59f8a271042) (w 0x303424a81130286 0xfc23181951a2a 0x6040a481b1036a 0x15541f483ed0002)))) (q (q (q (w 0x288201fc4e10aa2 0xfc3198631122a 0x18c45b18a208293 0xfc0a484590c66) (w 0x35e201fc4e10aa2 0x22e20a4c6250576 0x1dda0c0c8b70002 0x21ac0cac6330002)) (q (w 0x97600c800f002a 0x27c2189c3a10921 0x128418943c98a46 0x148c62a43138a46) (w 0x25fc3ec445f8942 0x6c0088c1906d6 0xf32266c4a1002e 0xec21e6cbef0002))) (q (q (w 0xfa2e8c41b002e 0xeac2bd46098a3e 0x5141b548b98be6 0x1e2433a49f1828e) (w 0x54a33ac68317d2 0x8f2011c1570046 0x10c57d423d8a4a 0x1e26624815302b2)) (q (w 0x18e5f4806317d5 0x11cc021802706cd 0xd9e0a9815908f2 0xa3e14782910885) (w 0x2f0206cc14501b1 0x110e5b28641191e 0x55c15e804501e1 0x110c16b82db0046)))))))) (q (q (q (q (q (q (q (w 0x1eb438e8b970da6 0x276c5d640238c82 0x235400088d281e3 0x276e18f80488887) (w 0x34921d9c62f0765 0x128c59f4afb85ee 0x21b4043889096af 0xc2c17a81ff044a)) (q (w 0x4319892e9123 0xe940e4858096bb 0x14a400e41c990d6 0x18cc0c04b6b8a56) (w 0x2dde27183f28303 0x37e25c0c6291111 0x2e044424b958cfe 0x222431888629703))) (q (q (w 0x2dde2788b769763 0x7225e0c52510a1 0x3c00c8889032a 0x3e5d88877002a) (w 0x50c65d8c67092d 0x13c46794015893e 0x39407a86c4832b 0x35d418046c5856e)) (q (w 0x15b435f4bb182d6 0x3e5c0800f1112 0x11ca35fc0e51ad9 0xd0c5f04b8188d2) (w 0x2f7e2ec8c309793 0x2f8627484df07e5 0xfc42cc863110d1 0x21a600783e707d6)))) (q (q (q (w 0x21a45f8c6290f71 0x3c1f883e707d6 0x3b435048698ef6 0xa142fd4c1381c2) (w 0x348260ac5810af6 0x19f401f4c1985ea 0x4ec09f879a9837 0x30e61d18c248f37)) (q (w 0x2b6261ec001132d 0x108405e4ad98756 0x10a424840bd818e 0x5145d944218af6) (w 0x13d427280108853 0x311e1d58ac09767 0x21fa624c51f0929 0x14c424a487f85f6))) (q (q (w 0x314e3198996989b 0x67a1cdc39b0901 0x1f620ccc1990eb2 0x9241674759874a) (w 0x18a472c47d98496 0xadc0738ab898ab 0x31962c2896c98bb 0xcec633c2b71571)) (q (w 0x25b42c4897898db 0x25e2643c92918e3 0x16844b64c8b8b2a 0x323e39c835c991b) (w 0x125a2e6c5cd1c31 0xe840084c91827a 0x18c4479497f92fe 0xf9420f8c38994b))))) (q (q (q (q (w 0x289a60ac57b182a 0x121a513c5ff194a 0x4944d98d711686 0xfa427880a0890f) (w 0x2d0e08081688143 0x370261cc289015d 0x2edc2a04cb181f2 0x32ee5db8d48996f)) (q (w 0x150a663c4571cc1 0x6cc2ad4cc9959e 0x316e2278c5a99e7 0x7267bc5251a55) (w 0x311c3ac888306f6 0x7431b8740803b 0x18dc5bd401d8936 0x151200ec01d19ff))) (q (q (w 0x33e40ab45c38b86 0x19c04987e919f3 0x120c5048113180a 0x1d044478c0309f6) (w 0x33fa241c63716f6 0x23ca241c483093a 0x120c45d801d0c6e 0x10861d58420803b)) (q (w 0x30e21e7c3cf1881 0x1b434d44838856 0x18dc1c74c3980e6 0xe3e23d83ff07a6) (w 0xeba1e9c4a915b9 0x14ea1ffcbe900c6 0x106c4d8453b8d5a 0x5ee129817a8d5b)))) (q (q (q (w 0x4743208c9314ed 0x18c43a04a778692 0x60465284a10eb2 0x303256eca1d118e) (w 0x14243c44b6b96d6 0x1eec45d84d515ee 0xa2c36989f31402 0x296c3d687a30f56)) (q (w 0xc6445e88c10c82 0x203400e88b7159a 0xe944478c0b126e 0x231c0c08ca50e82) (w 0x2daa3c4c853143a 0x329433d85e91a0e 0x22f650e88c70302 0x10bc26a8acf0a75))) (q (q (w 0x326c04983dd1176 0x20343c487e90952 0x7445b8853126e 0x32941d2888f1816) (w 0x1d0445e88cb0302 0x232a29dca1d118e 0x231c3a088bd1992 0x28045684789943a)) (q (w 0x287446386410f56 0x7ac3df88ae8fd3 0x1fa429c858113f6 0x1e841d2888f0f12) (w 0x60432087ab1402 0x231c3a088bd1196 0x21546124789943a 0x22c422c84a115ba)))))) (q (q (q (q (q (w 0x289c29d87891176 0x1d041d28ca5003a 0x18c450e88c70302 0x6062868840803b) (w 0x124a29dc50d0a85 0xa142c0474192fe 0xa162fb85fb074a 0x2d422fbc1c707b5)) (q (w 0x143453b47898a4a 0x17bc29585c08f7f 0xdc61b88af48fd3 0x2dea139c2730cc9) (w 0xeb424b401d803a 0x21060a282ea901b 0x30fa011c24b0045 0xcec66a48538862))) (q (q (w 0x3cc5478ab090ab 0x1dc44f987790d5e 0x3140d780a4911f 0xa1c2fd40a58182) (w 0xe0c4f88bdc915f 0x3408080a09163 0x10241c648b78362 0xbfc4014037806e)) (q (w 0xe942fb48bb9156 0x8ca2fbc4a90386 0x4ec3bb42338a0a 0x95413d4777827e) (w 0x1494248427b8622 0x3ac0128a348623 0xbfc66248bd9626 0x1f443d48c1811a)))) (q (q (q (w 0x12ac3178d4b0016 0x157c4c7487b8972 0x45408d8e168abf 0x45408d869a9197) (w 0x11cc1fd8734944f 0x332c4874a7788ea 0x2ac61d48c7a951f 0x2122566c8af0af9)) (q (w 0x2b464cb8acf8e06 0x31ea3cac8690f29 0x1c0c4014add875a 0x2c3e5878a9095eb) (w 0xf6a084c4b10211 0xf7a5a8c36d06d6 0x2dee1bd8b6b889e 0x4945d1857305b5))) (q (q (w 0xb625d1c7ad0e3a 0x125a605c2d71b06 0x28a65148a6f0762 0x31ee252851f0ab1) (w 0x306a3cdc1430f35 0x6bc5724c1b8a42 0x2406279890095cb 0x2a5a1e4c4a10791)) (q (w 0x12843ac4a978286 0x3600680a08eb3 0x19d2050c3f30999 0x8c4147406380c6) (w 0xa3e2548bb08463 0x1b120c5c2310315 0x3fc13842318382 0x2fc13e80ae87e7))))) (q (q (q (q (w 0x12d41ee427d818e 0x164c4bc44cd8126 0xf7a362c9290ceb 0x26ac41f4bb186fa) (w 0x25e42c3896c9357 0x23442c988da9927 0x22ac2d3898e994b 0x33262c68978998b)) (q (w 0x2392094c129107d 0x26ee00088031376 0x332e40180ef1191 0x33124d4c9a90331) (w 0x17e433b4cff8002 0x27643ca8cf11342 0x2dfc28e45f9846e 0x147607280f511d6))) (q (q (w 0x23ea1b4c3690bf1 0x1a341b488f30a3a 0x111422d85551352 0x133451e84cf0986) (w 0xe4c27d8a5f08e2 0x58442e89a306de 0x1d8409a82f50226 0x1c741db84650a6e)) (q (w 0x26cc3d189f30f5a 0x432087a1139a 0x320c04984b50c7e 0x33244c7413599fe) (w 0xdbc1ed83a902c3 0x3e40808a5f0f2a 0x12d4000813501b6 0x58209accff0126)))) (q (q (q (w 0x18e446443698002 0x224228ec0010753 0x325c16788e50396 0x17e641187b301e6) (w 0x1eb4357800f0a3a 0x4d467f80010c82 0x4d60008a6906d2 0x29a40b085f90751)) (q (w 0x1abc00781350362 0x33fc00086410f5a 0x431c8a68826b 0xda46658ae286d3) (w 0x19043d686d31006 0x217209ac1350002 0x464d839316de 0x14846954369826a))) (q (q (w 0xe4c3a8885c8753 0x212228ec00113f6 0x1e844d989cd06b6 0x17e600084650c82) (w 0x2fa233bc785073d 0x6c00b801106da 0x17a46ca4751975e 0x1b643a885c5132e)) (q (w 0x3c09a84590002 0xea44cb46d98bf2 0x42fc81350db2 0x20ac2ca883e8bf3) (w 0x4401836910b6 0xda600088e50bf2 0x26cc41785191b2d 0x30f41b486410f42))))))) (q (q (q (q (q (q (w 0x190419d8ba28db3 0x1b642fc800112f2 0x27721b4cc3d06d2 0xe4c1b78b6f099e) (w 0x12d464d8cb50aa2 0x1b6622c84650002 0xb6a3b0c6391995 0x15cc575478596d2)) (q (w 0x4943b083bb0f0a 0x165445586d91006 0x1584000898512f2 0x4d4341824f0bf2) (w 0x447283690a42 0x171c6968c8086d3 0x19cc007832f12b2 0x13a1ddc6830a42))) (q (q (w 0x2fd431c8c9b0f7a 0x12d439088ab1a16 0x22244bc88030b2a 0x11bc23e82d308b2) (w 0xfb42fc81350002 0x9c39a404f86d2 0x56408c812307f6 0x3a40a9847308ea)) (q (w 0x4568473588ca 0x4d41b483bb009e 0xdf45ed8982809f 0x222433785ef14e2) (w 0x87410b851086d3 0xdf46fa8c5b17b6 0x1a0c1b4852714e2 0x6c441142179112)))) (q (q (q (w 0x2124477888d1afe 0x1c8431c80931192 0xb4c44483b7096a 0xafe28782be843b) (w 0x1d8452485150735 0x26cc4e68735057e 0x1e8c3d086d313e6 0x87440186410f5a)) (q (w 0x119429b8217132e 0x13c2b08135076e 0x1654455890f130a 0x13e00085f912f2) (w 0x212210bc9bb0c81 0x13c472821d90b6 0xdf443742bf8002 0x326c65a86d918ae))) (q (q (w 0x85a1b4c68308fa 0xafc4cb83690ec2 0x25e42ca88ab009e 0x13e2fc81350002) (w 0x195a10bc00f12b1 0x464942bf86de 0x34ac59d4369809e 0x326c1c9848109f6)) (q (w 0x4d4232800108fa 0x19043d089b306d2 0x22aa1cdc0011006 0xe6c1ddc96d0b42) (w 0x2b3a027c04f0002 0x268a1cdc04f0002 0x19c427d89591612 0x4d42f48683181a))))) (q (q (q (q (w 0x19043d089b3009e 0x44cb8369001e 0xe6c61e45118736 0x17a43418abe8737) (w 0x11641b485110736 0x114c3a84135826a 0x17a41d48abf0892 0x8e611c86830cba)) (q (w 0x88c11489d30ce5 0x2c00880330a42 0x18742248453071a 0xaac2e38bdb03be) (w 0x1a0c11c88270b66 0x8e631c88868067 0x85c36285e900c5 0x4d4019800108fa))) (q (q (w 0xf2c656406388de 0x4d42c988350262 0xda44e7883e86d3 0x149c1ff8135194a) (w 0x18c09a847d09f6 0xe36224842c86d3 0xe6e1b486830cdd 0x1db21e5c41d1431)) (q (w 0x206a20ecaa70b26 0x2122216c8110b26 0x3cc00087b313de 0x138c2de4511885a) (w 0x145428882388a2b 0x10740318ca50b66 0x9141b48d2b0bde 0x11bc019839b0be2)))) (q (q (q (w 0x221a019c135001e 0x12fc31c81b10a22 0x11f431f85570aa2 0x1a0c2298063194a) (w 0xda469580330b66 0xf2a11cc13508de 0x72c0f1888701e6 0x13c4202842d0ad6)) (q (w 0xcc2e28239099e 0x34ac41385b3194a 0x4d4232806306d2 0x24a42d2898e8067) (w 0x8e6008879480c7 0x4d4000803300c5 0x63428e8bf48067 0x636000847d11ca))) (q (q (w 0x63436a80011091 0x23240198c3d026a 0x22aa019c0010c72 0xcc0c6c9290b56) (w 0x45be8001026a 0x143c1394033826a 0x9ce421878f07c6 0x409a80330d89)) (q (w 0x220c1be80a08067 0x4d62ff875915b2 0xda61b68c630f39 0xe6e286834913cd) (w 0x36621e5c0011261 0x10760ac81570242 0x1eba21bc4371b5d 0xb5a25fc13d0282)))))) (q (q (q (q (q (w 0x337a183c309060e 0x19f42aa430989c6 0x1154553450f8a4a 0x145631989328a23) (w 0x4ac4bb451d8002 0x2cdc2a9868708b6 0x25142798dd50a3e 0x1442293c1b30002)) (q (w 0x2a9434f45118896 0x2a9c34389770256 0x14442a9855b0a46 0x6cc2798dd50a4e) (w 0x247a288c001128a 0x128c4bb84a11956 0x149e00089450a22 0xc6441f888112f5))) (q (q (w 0x1a244808a470a4a 0x144425189770a4e 0x32aa293c001128a 0x2a9c29185579202) (w 0x25dc250891f0a4e 0x44a285110946 0x149c28f85568a4f 0x1284251891f12ee)) (q (w 0x145400089450a22 0x147628e89448a23 0x1dc14f8113161d 0x291c2e7869e8a4f) (w 0x18a44bb84f30cb6 0x1a7c43283968aaf 0x18c443b8557064a 0x25d22abc62912ee)))) (q (q (q (w 0x124c3fc897b0a4e 0x6c43568449107e 0x6f42a8891f0ba2 0x155c55385230792) (w 0x14443eb84f30c12 0x2d9c4bb41bd8a3a 0xa7c33e897b0c52 0x1f5c0de868912ea)) (q (w 0x16ca0dec83f0a22 0x147425083c98c62 0x6f63148977037a 0x2122288c14705d9) (w 0x149e15b8113186e 0x24f22abcbb51091 0x173e424862d1a86 0x7b22e8c62d1279))) (q (q (w 0x1c3c16d8175049a 0x26d436f818f058a 0x1c2c38887b3060a 0x22ec66181d106a2) (w 0xadc169890f130a 0xcbc41180f31092 0xa1c4b6801f0c92 0x19bc339862b07e2)) (q (w 0x125466c8113027a 0x10043568a710612 0x22242aa8e3d099e 0x24f425185250d02) (w 0x263a0f6c8030c5a 0xa6414f88ab1bde 0x330c520872906aa 0x21243ef87b30672))))) (q (q (q (q (w 0x7b40d881b51046 0xadc401862d127a 0xa1e2e788e483db 0x128c50e8b5b155a) (w 0xbe432443098d02 0x200c50e81ed11ca 0x7b618486810946 0xc2607987b31571)) (q (w 0x265c19d8a1d056e 0xd46472882303da 0x208a2f7c3a512f1 0xc2615b81b10612) (w 0x17c61a487b304e9 0x253c4248b3b1c19 0x37746e2813d11ca 0x6c43408171193a))) (q (q (w 0x208c45d84b7194e 0x36c07980ef1996 0x24f450e863f13ae 0x24a22fcc8ab0c5a) (w 0x195e315896d0b12 0x22ac45d82f7050d 0x19ce2c28b2c850f 0x14dc14386878c92)) (q (w 0x12cc315896d143a 0x1a2c56642878cae 0xbdc0ff87470d02 0x239232bc4b311f2) (w 0x37841c9865715d6 0x24f4259862b183e 0x253c0a7814b0c5a 0x23e43408b3a8d5b)))) (q (q (q (w 0x2b5c16588e5138e 0x27cc4d984750aca 0x55436686cb1482 0x253c23286ad00ce) (w 0x18b449e862b12da 0x23920aaca1d0966 0x55418985cf0cae 0x350c4244155943a)) (q (w 0x287236cc93d0d5b 0x2cfc56647358b9e 0x239417b81ff0e8e 0x128c0f68c470e6a) (w 0x121c23f8c888ea3 0x1d5c3a7871d1366 0x11944728d9f056e 0x24a43a8894f1c02))) (q (q (w 0x18ac4b68a1d02aa 0x367a0aac62d127a 0x359c3bd447f88ca 0x11fc49480930a66) (w 0x27cc16487b3193a 0xcec38b83091482 0x18fc4eb82b70a4e 0x24f4315896d143a)) (q (w 0x1a044cb84b70c5a 0xe8c32b4487994e 0x121c47289fb1c02 0x1ecc1644487929e) (w 0xc2438b8c9d1482 0x1dec1a082b70a4e 0x50409e884911ca 0x1a044cb84870286))))))))) (q (q (q (q (q (q (q (q (w 0x200c45d84b7194e 0x17e4143897902aa 0x22ac316893d143a 0x32c4691882282ab) (w 0x2cf44e188690e4e 0x34644c7854d11ca 0x200c45d8def194e 0x203424a84fb143a)) (q (w 0x265c45584a30682 0x121e0aa884903da 0x173c47282f71451 0x28744558a09090e) (w 0x121e2518155199a 0x200a293c2f70d0d 0x23943398ca70b9e 0x128c24389790a4e))) (q (q (w 0x18ac4b68a1d0a6e 0x2cb45b044879156 0x14dc2c485851252 0x265c5458c148a67) (w 0x18ac2598ca91652 0x18b449e8465143a 0x173e4a78dc711ca 0x18ac4b6859b1659)) (q (w 0x1c6c6f3874e8b37 0x200c6658b4108fe 0x2614494859b194e 0x18fc4eb8537121e) (w 0x24f4232862b12da 0x253c50e82b70c5a 0x173c35688ba88ff 0x25e46e388e508fe)))) (q (q (q (w 0x22ac0aa8487050e 0x556316893d143a 0x22ec17b8adb11c9 0x17c2143c1551156) (w 0x2cf406d88691962 0x239408e880302d6 0x19cc4bc8cdd14de 0x13ec2a68849131e)) (q (w 0x12545ab8649132e 0x44c29b84a303da 0x371c293897883db 0x44c29b84b716de) (w 0x18ac4b681ed129e 0x14cc4bc447f943a 0x200c09288e51b8e 0xa1c0f6894f08fe))) (q (q (w 0x28744b681550226 0x319a0aac8ab0c56 0x27444cb41ed863e 0x11fe3158646850f) (w 0x2c744c7448782aa 0x162c4bc84a38b3a 0x149e0aa862b12da 0x162c4bc8ce51841)) (q (w 0xe4c106862b12da 0x2cec25b84650912 0x1a9c243892916de 0x23244a789cb0e36) (w 0x265c1a4815505fa 0xbe447288490a4e 0xd42244c5d11a9e 0x12246a782f90362))))) (q (q (q (q (w 0x17c21a8c62d127a 0x29c4278882301e6 0x38f463d84fb0a46 0x2124293899706a2) (w 0x24f424482f911ca 0x353c17e88c90c5a 0x1f7c5208a1286a3 0x208c3d981b51986)) (q (w 0x5541a886550ab6 0x149c4cb8349096e 0xbe447282b71092 0x24f46a782fd1192) (w 0x11fc49443518c5a 0x155428f8a3f08ff 0x232425b81550612 0xbe4472834905fa))) (q (q (w 0x212429389971a9e 0xd44316893d0912 0x208c70782d68613 0xadc24a8b370226) (w 0x124c08986c68a67 0x1124225841b053a 0x10042a7853314e2 0x24f41a883090a8e)) (q (w 0xd2415b84890c5a 0xbe417e88e51192 0x149c4cb88491a9e 0x212214ec4b702aa) (w 0xe4c6c742fd8682 0x2245a143098fbe 0x106e2ce896c86a3 0x14dc14e8b2d02aa)))) (q (q (q (w 0x162c57c429d8c56 0x3092244c9790897 0x200a202c3d5080a 0x24a225bc29d0e6a) (w 0x162c2f74487890e 0x2c0c611877a8a4f 0x25b422c8bf30a4e 0x239425981550c56)) (q (w 0x12de243898f096e 0x26cc2a88e1d1aa1 0x1b3436584cf1482 0x119408f8d0315da) (w 0x25b442484b7129e 0x18ac49e88c91996 0x2cb431684590c5e 0x200c0aa8537131e))) (q (q (w 0x167424384b3053a 0x42a08fcaf902aa 0x6544bf429d89da 0xc6454082da832b) (w 0x78467082d103d6 0x121e4728339020e 0x50c24386390775 0x21240898033129e)) (q (w 0x12ce2548c1c890f 0x83e38e8731041d 0x12de0ff8e23164d 0x1b2c36987790465) (w 0x1d8c3bc8e1e8a4f 0x354446445338a0a 0x264c53b86b505e6 0xcbc23a8641004e)))))) (q (q (q (q (q (w 0x1f1c5e98cbf0c46 0x1d3c3d08b070d4e 0x103c20984350862 0x119448785430466) (w 0x104e29986af0a0a 0x371c4648d511155 0x190429a899305e6 0x1984197862308ea)) (q (w 0x103c20c897913ce 0x27343d28b07133a 0x1dbc3b989f31366 0x14cc35784130ee2) (w 0x264a179c50508ca 0x37fa209c11f0066 0x134c34d89291ab6 0x48c03383c5004e))) (q (q (w 0x54c0ac84730232 0x243c4c28a5f06de 0x11bc0a784bd08ca 0x27cc3d686d308fa) (w 0x19043d089b30f46 0x466209895f1326 0x13420784d101b9 0x29842a189a30a7e)) (q (w 0x119448789850902 0x376076841312be 0x33e442e83c10909 0x26cc2328ab707de) (w 0xf8a1e0c6410f42 0x13f41e087ed098e 0x3b407080dd0a06 0x27cc4d98a010232)))) (q (q (q (w 0x19043d187a10f56 0x257c232890f130a 0x264a06ec9930826 0x386209895f11b2) (w 0x134426982330ced 0xd6c02686c308e6 0x27345008b071346 0x1e843d589f31366)) (q (w 0x18e432088c90f46 0x38445583bb0b56 0x265c28284650ada 0xb4c209895f1326) (w 0x3860c08848809b 0x26cc4e68b070ade 0x1904209895f0f42 0x264c4cb804d12f2))) (q (q (w 0x25e42b98d7a809b 0x19040d48af10f42 0x141402688e50676 0x104c4af8993132e) (w 0x29741298966809b 0x22243bd88c510da 0x2ad4424411985a6 0x213c42441a99046)) (q (w 0x264c32082338f42 0x2fd4129c41312be 0x6140b0435b81ba 0x61644488910d8a) (w 0x77c08c830b1925 0x2d1208cc18503ba 0x141c08c880b0226 0x222412988e51092))))) (q (q (q (q (w 0x200c4c9841312be 0x3761ad804d01ba 0x1e844d98b190901 0x25e45f483930c82) (w 0x3744558cc50b2a 0x257c2328993009a 0x376315804d8826 0x13406e84a312d9)) (q (w 0x22ac02684891156 0x13422588aa8233 0x37606e896c830b 0x188c4e682fd0cc9) (w 0x94e23a8a4b0e9e 0x136c29382f302b1 0x141442c81230226 0x1d8a091c41312be))) (q (q (w 0xf8c1cf8ab71802 0x327c42c84d30246 0x11944878985184e 0x48e209895f0a0a) (w 0x1f141ea875d18ed 0xbf4129866706de 0x287434b860d0bae 0x12e417c864918e6)) (q (w 0x13423281231006 0x104c4af89790a0a 0xc2458341239252 0x1f14398875d19aa) (w 0x175c17e86670f92 0xbe43248c730c1a 0x257c282804d0972 0x275c66542538826)))) (q (q (q (w 0x22ac31f812304a6 0x25e40268119132e 0x168c4c78929030a 0x239445580dd0b3a) (w 0x37408c828681bb 0x4664fa882281bb 0x24a2091c6d300d5 0x6164018a7d05ba)) (q (w 0x31cc33587471c21 0x18ac4b6858512f2 0x22ec209895f0d22 0x3740c285ff041a) (w 0x6bc0d44185809a 0x6a6209895f08ca 0x359c598803b0ef5 0x12e43c3845d1a16))) (q (q (w 0x2304046820d1176 0x3e408c42539006 0x466209895f01b6 0x4ec42486d511c9) (w 0x22ec401811902ce 0xa1e02680dd041a 0x44c21787530ee9 0x25b40b380c70b12)) (q (w 0x7c0f28039006a 0x257c33c8505121e 0x22ec15782290826 0x24a4401808d041a) (w 0x13406e898f04a6 0x25e43298aae806b 0x1dec0fe820111ca 0x94c4948287006a))))))) (q (q (q (q (q (q (w 0x119404688c103d6 0x14144c7880301ba 0x257c02681850cf2 0x34fc13940358826) (w 0x2c1c4cd83950772 0x27cc4d989cd06e2 0x10fc2a187710ede 0x24a4129c50508ca)) (q (w 0x1f04089813319a2 0x104c4af890f130a 0x150a139c0dd009a 0x24a45ec897913ee) (w 0x257c2328cd11b8e 0xa1e06e804d0826 0x208c5ec84b91939 0x317c42484d50f6e))) (q (q (w 0xa1c089813b118a 0xd43ef827311ca 0x257c23286790a0a 0x83445d88030826) (w 0xd60c2804d01ba 0x11f431583b318e1 0x4ee494804d01ba 0x1dc458383bd0a79)) (q (w 0x14143a789f31366 0xf0c4fc8b0684e7 0x119413984710772 0x4cc02842738a0a) (w 0x2304053800503d6 0x2f6457e83e308ea 0x10bc21883c70786 0x119448789851636)))) (q (q (q (w 0x239413984d309a2 0x37e449485050276 0x37410688bb006a 0x200c0c2898f009a) (w 0x27cc3af841312be 0xee463740058eb6 0x27cc0028399072a 0x119448789850eb6)) (q (w 0x24a413984d309a2 0x83445d80351bf2 0x257c401804d01ba 0x141409d8ddf0826) (w 0xd46fc841312be 0x13406e820d1176 0x2c7463840059006 0x24a400289970c56))) (q (q (w 0x22ec40180351bf2 0x263c02680dd041a 0x2c746434005830a 0x22ec4018b950c56) (w 0x263c02680dd041a 0x4bc1294035830a 0x1f7c5ec88490f6e 0x9cc26a8823035e)) (q (w 0x257c48789851252 0x30643bd40518826 0x27d4411810116de 0x44c0b680db0232) (w 0x22ec401841312be 0x29e02680dd041a 0x1240d680ab18fd 0x10d442482fd0dfa))))) (q (q (q (q (w 0x134c372876f0a86 0x317c3b189b309a2 0x6a43ef80a71346 0x141402880930972) (w 0x6140028035132e 0x257c232890f130a 0x200c06e804d0826 0x3bc2098e04800b)) (q (w 0x160268a1d000a 0xeea01ac63916f9 0x3844cb40518c6e 0x257c5e685d7179e) (w 0x19043d089cd026a 0x14449e804d129e 0x25e40c68cc50c7e 0x1361dd88ab0b2a))) (q (q (w 0x1460a0813d0ef5 0x29e31781611325 0x1354217836f1415 0x2d7c4af83dd07b6) (w 0x24c17d8d17014e 0x13ec081882301b6 0x3ec3bd83a70926 0x253c08380510952)) (q (w 0x29e31d893d000a 0xe9c05381e30e79 0x12a408380fb0ef6 0x24f4002894f0126) (w 0x2ec0dc40a78c76 0xe940fd8d050646 0x7847038ce10452 0x50c0a08051090e)))) (q (q (q (w 0x264c053887f02e2 0x222431784a90126 0x18ec49e8005129e 0x264a01ac03505f6) (w 0xd601a80a78c5e 0x2ae0a084a91a4d 0x2ee252813d16b5 0xd601a804d014d)) (q (w 0xa9a026c06b191d 0x143455440a7855a 0x4b435040dd8682 0xe9c0478d8a81c3) (w 0x232208cc4930207 0x28744638561003a 0xcfc359401d8ffa 0x4ce1d28a6c825f))) (q (q (w 0x32ca01bc03704bd 0x46c6cc413b8286 0x1d1461c815902ae 0x4620c2cb9d07c6) (w 0x214c0c241198952 0x1e9a0c2cb91086e 0xcdc359418d8202 0x94e19c8cfc8353)) (q (w 0x30aa12fc1211bf5 0x92c4c5427387da 0x298c1a28a610a86 0x28040df8181177a) (w 0x1e843d58731139a 0xa1e1a08b650f5a 0x172432d827b0c31 0xab625d8944854f)))))) (q (q (q (q (q (w 0x2fbc2a58549054d 0xea42f48a23181a 0x2812153c86b0976 0xb7607982b7063e) (w 0xbce27084ef17dd 0x1af217ec1171775 0xaf632682bd0686 0x2992184c4d51279)) (q (w 0xce4633430b8d12 0xd6e31983ca8647 0x2a6a1caca33135d 0x242a107c6af041e) (w 0x14ac5d043818702 0xe7e45883da8733 0x24f21d9c1411019 0x8521dcc94f000a))) (q (q (w 0x2eb413b42158586 0xd1c13685e303e6 0x18cc000893883e7 0x14a45398a2a84db) (w 0xeee35f8a1884ef 0x1e521dec5290929 0x13a413843c181f2 0xfdc090824084e3)) (q (w 0x5642348467004e 0x328c57b81530a8a 0x1b4c26a80e90d56 0x28043d189f30f5a) (w 0x2cba074c6410f56 0x358c59e87950386 0x9060a184a90156 0x1fca1e1c3a51845)))) (q (q (q (w 0x24fa027c7f1009e 0x204a1e5c9510066 0xf521f7c8150066 0x51c0a289f106da) (w 0xdae1b583d4828b 0x24ca138c4ad04e1 0x200a209c9450066 0x298426e4035806a)) (q (w 0x10de5ae89408833 0x26b2225c35b1285 0x31fc4d344658636 0xb8424b4467938a) (w 0x47e08f895e85c3 0xf4413f817b15f5 0x27ec2be8e23084a 0x5ee0ff82f7001e))) (q (q (w 0x1094324866b115d 0xb9c4fd857d02f6 0x19220bdc1ff05ee 0x3804457848d0cd6) (w 0x27ec2be8a6f084a 0x5ec0ff82f705ce 0x303c3be417b91ca 0x5ee314817a88e3)) (q (w 0x156a240c62911c9 0x18cc49c445588aa 0x121e314898e890b 0x5ec315841b1155) (w 0x22aa0bdc629090e 0x2f9c00e441b8c52 0x122631683b8890f 0x123618f80e71505))))) (q (q (q (q (w 0x42251c629023d 0x2bea25cc4f109c6 0xe941e882ab008e 0x160425b8b2714de) (w 0xbdc0ff864910f6 0x5ec240862f0c56 0xf463148488808f 0x1204251807905c1)) (q (w 0x129c1d286490b02 0x168c494407987a2 0x25b4455807905c3 0x11e023862b0c52) (w 0x1e649480411231 0x12de2f583ab0afd 0x2b743078d5306d9 0x128c0bd8c7313f6))) (q (q (w 0x120417b8841008e 0x11c342847e897b 0x7fc25e447f82f6 0x22244a7847f1156) (w 0x5ec02386850902 0x11fc23e848888ff 0x11fe0bd80470d0a 0x12041dc81451411)) (q (w 0x190c316847f0d0a 0x3c2518c730c1a 0xee20a2c17b008e 0x11fc34281450786) (w 0x31cc30686430c5a 0x11e023817b0946 0x2544002c0010009 0x5ee2798cf2828b)))) (q (q (q (w 0xf7223fc2b713c1 0x12061ed857f0c9e 0xb2c244c04b0461 0x1c743578ce9155e) (w 0x20e225ec2b70676 0xc7420b44c78002 0x199c5498ce8882f 0x124424b84fb0226)) (q (w 0x122416a44db8676 0x58a244c2b705ae 0x33a416382cb025a 0x93c38e86af097a) (w 0x200a0b1c2b705a6 0x44c24c44dd8c62 0x1ecc529449999d2 0xe415a8171035e))) (q (q (w 0x89414581cb03ba 0x4f43ca80871aa6 0x19a424884950baa 0x2a6458e8c4b0bea) (w 0x19243148047056e 0xad667784ab05fe 0x18a410681550d21 0x47a0aac65d0c92)) (q (w 0x14c227ec62918e6 0xb2c3d980db02fe 0x199c3e486af058e 0xdb409e849509f6) (w 0x15e41108d530396 0x13f42eb860f09b6 0x197419d81550d16 0x18a46778421056a)))))))) (q (q (q (q (q (q (q (w 0x2acc17f84ab0c92 0x11c317801d056e 0x1e520aac00f07a2 0x330c40c42b58282) (w 0xad424a44219262 0x136e31d801c856b 0xad615a813d0929 0x25b227ecb4d16b1)) (q (w 0x22aa281c62b0c52 0xb86281815505c2 0xb8227bc4f71379 0x336c1dc42e18c52) (w 0xb84023815505a6 0xdb20aac6290c5a 0x308a170c4b91bd2 0xa24061439d873a))) (q (q (w 0x1202144c27f0bf6 0x8e202fc05500be 0x115211cc01b002e 0x176c4f344558366) (w 0x17cc295866e8903 0x149e5fe853e8973 0x36d2298c31f18b9 0x1e4c42645338636)) (q (w 0x14d607580731626 0x2aba29ec31b1571 0x98453545479b6a 0x15262b681eb1b6a) (w 0x11a2a7c44d0471 0x18a449e81550d5a 0x245a023c62d143a 0x6c427c4155800a)))) (q (q (q (w 0xfb41f285510ab2 0x15ce31489788adf 0x11520d4c3310351 0x1c74551433189e2) (w 0x13d424e83f288ab 0x166e441839c87e7 0x22a2143c50d050d 0xc2a2e7c8a1008e)) (q (w 0x14a41e7430b88a6 0x27cc1b843cf87da 0x2614319893486e3 0x175607386ee8ba3) (w 0x720edc1db0039 0xb0408742d185a2 0x3ee07d801c821f 0x72083c1070039))) (q (q (w 0xb0431e45ef8c6a 0x17d631c801c8be3 0x7217dc2fb0039 0xbbc00e41e183c2) (w 0x78e0f1801c85df 0xc02181c2c10605 0xb040f343018582 0x7a616081e883cf)) (q (w 0x722fcc9d70039 0xb0419645fb9796 0x4461608110865b 0x3302306c2c11ab1) (w 0xb04195460f8582 0x436160810c8657 0x662147c2c1051d 0xb0466541998582))))) (q (q (q (q (w 0x7601a801c8583 0xd61bb8a671099 0x9423a862515bd 0x4045f2462f804e) (w 0x18e606d82ca8c6b 0x17f220ac0eb0829 0x18ee11e878905be 0xc42263c4c7106d)) (q (w 0xc4231ec4a1074a 0x2f042508789084a 0x11142a746438c7a 0x153e19e8846888b) (w 0x9ca323c4a11809 0x156464284451106 0x380c2ad42738a4a 0x117c2508dcf166e))) (q (q (w 0x194e31989928c9f 0x11b232ac69d124d 0x1274391446d8216 0x16ee2dd89928caf) (w 0x1a7a298c3390a61 0x2f5c49246618c6e 0x18dc319896c8ccb 0x42c07f83e68cd3)) (q (w 0xbc56284448ce7 0xd8c4ca402f8942 0x2842ff823886c7 0x19de31989788143) (w 0x1a0618980a11106 0x34c1eb80550f29 0x1d645ee83a5005e 0x11341bd82710cee)))) (q (q (q (w 0x25aa017c4a10d02 0x161c33440558b0a 0x18b43198993005e 0x12844bf8ac0805f) (w 0xbc27484df0036 0xc4c11c40198032 0x113601784e909be 0x2f84008836d06d5)) (q (w 0x113422c8313002e 0xbc26f84e90032 0x13bc4bf40198942 0x14a4337402f89c2) (w 0x2ccc01f823886d7 0x2f3201fc4a108be 0x27cc585436d850a 0x684551444d9482))) (q (q (w 0x156a0d0c2b705b2 0xf9a16ccb351bc6 0x36d222fc10101f2 0x1abc0048c43063a) (w 0x33a4183823489bf 0xcec398871d06b2 0xadc18f8cd2860f 0x6a60d48d6489d3)) (q (w 0x379431581931499 0x253417f8047128a 0x19a631889428327 0x253402389450b0a) (w 0x64e4a781931296 0x185233bc6331259 0x2bfa30ac67104f6 0x253402389450b16)))))) (q (q (q (q (q (w 0x19020c9c1931136 0x28d44724681850e 0x15d62ba8a9e8d0b 0xd12343cbdf108d) (w 0x18cc45543458a1a 0x1a465038c688d17 0x13a234bc4450aa1 0x23da34ec3390262)) (q (w 0x18c445546a78636 0x189e07786268d57 0x226a35ec2491535 0x3bc24446c3800a) (w 0x1b1e3448cae8913 0x1b2e551804b1391 0xd9a36ac32f1771 0x22a21b3c47907ee))) (q (q (w 0x113462243f78836 0x324462c8c1e88f3 0x1cd625486ab0d16 0x291c308c611126d) (w 0xca23a3c44f0b92 0x2f3c1cb4329808e 0x224c4518681115a 0xfde41583f70d56)) (q (w 0x291c3d683190305 0x20ac456874b0c82 0x147c29285231152 0x13cc36386890c52) (w 0x60e45583f7113a 0x22a23a5c97f1361 0x1aac44f8c610652 0x60e0c18329914e)))) (q (q (q (w 0x173a01ac0f50069 0x1aac44f86030b12 0x1b0c0c185cf912e 0x22620c1c68b1132) (w 0xe5a301c68b000a 0x1b4c0ac8067180a 0x1f9c4a486410f5a 0x60c355868b1132)) (q (w 0x1164301889b0942 0x1cd20c1c41b1152 0x1aac1cb83a50786 0x106c45486031136) (w 0x180c44d84a10306 0x226a0c1c5cf08b2 0x22742e7860307ee 0x306c34b41838306))) (q (q (w 0xe5e25085250cfa 0x29120c1c1830651 0x147c3dc432989de 0x355430787f087ef) (w 0x173e3658db48837 0x11f44938a4d1419 0x33bc0c146038282 0x2a8a345c5a30c1f)) (q (w 0xd1c4da89cd1bd6 0x1c43508466868f 0x6560ca84928d2f 0x24f2355c4a1130d) (w 0x48434a46c38c62 0x1146054735822e 0x1bb439a8b0d1ad6 0x2a8a022c7250dce))))) (q (q (q (q (w 0xc2441146ed8e1a 0x24fc00089508613 0x1b4c35780448e1b 0x11632087ad0e3a) (w 0x235c469803311a9 0x11615b80448e9f 0x25343a8c28b16cd 0x17ac28e47538c52)) (q (w 0x1a243a985870c36 0x18c44a18629129a 0x167c48c44498892 0x28dc1da84cc8c37) (w 0x23540c18e411706 0x26644f1832f12a2 0x1a2418f8d23037e 0x1f4c37b881508b2))) (q (q (w 0x14721dac839036a 0xed42f744cd8b0e 0x108c17943b58e52 0x1d9c50b8b33184a) (w 0x116425a83b50c66 0x250c30d86310d12 0x20e21dac1930c62 0x186e3d68731037e)) (q (w 0x1d4e0c9863116a5 0xbcc3b582a70999 0x18c44a186890326 0x288c26642a78ea6) (w 0x64c3188943054e 0xa9e18f82748327 0x64c4a884491071 0x17bc66186768893)))) (q (q (q (w 0x6fc39389cd15de 0x1bdc40a83b51482 0x12d4344855109f6 0x1d4c41c834108b2) (w 0x17ba0c9c19312a2 0x20541798193063e 0x64e22487530dee 0x60a179c8bf07ad)) (q (w 0x78c0c142298452 0xed62c08b4a83c7 0x24321ebc1c916a1 0x1702224c13d0282) (w 0x18dc4b544cd8732 0x1f603e81828b83 0xf5a112c2250305 0xf5e254847d0386))) (q (q (w 0x19de4a9859f1235 0x15f41c981eb1ae5 0x26da092c1250af6 0x1c02338c6711472) (w 0xd641af83350526 0x19a219ac9c51b02 0x99438947018b3e 0x1cc435783590baa)) (q (w 0x34f452d87ad0086 0x39c18f8641178a 0x32601480c88ea7 0x163e2c785a512ed) (w 0xe3214ec4ad0539 0x17bc424438d8bd6 0x1ae03586fa895b 0x110a194c6890651))))))) (q (q (q (w 0x2e3c61f44438c66 0x1d6618e8d81144a 0x20da1f4c3e909ed 0x20d227bc935050e) (w 0x1d76490875b8d02 0x20da3afc6811051 0x16c23b0c92f0d02 0x1a0c67d41c98392)) (q (w 0x24340e488628b63 0x1dec23e86310c52 0x1da20e4c77b04ba 0x1dea12ec6310b3e) (w 0x161c3cf47638c66 0xd843a4875e8ecf 0xd863bd8629121a 0x18c43b48bcf0ecd))) (w 0xf343ca8629121a 0xfac1f383f10ec6 0x3a4c77b0392 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,712789),(3,9445872508950931800237),(4,762601289780520574314646487046),(6,8301958159064376705157),(7,163),(8,119860593524869),(10,69521167687169556727668870),(11,119860593524871),(12,123709488275657),(13,119860593524883),(14,16911859736),(17,2454434025279744316572234514898966),(23,76472860120872193237770402),(25,123703179010133),(26,12545173134338767101957),(27,584371778990724007074964283556),(31,633901773527655913400615641248),(32,139103724306519),(34,20106642489640125014014135105067622404),(35,2040039),(36,572010483016966175),(38,53174799168554637821224831493932834841),(39,68009973514660070887989272),(40,1135025313866244228),(42,1117018059967438951),(45,13825794191),(47,69823509836049005923197063),(49,138554572865657),(50,64987179143083960426365063),(52,11437936136655317950514),(53,46525129998359798723265975957856706585),(56,1261037035473543173),(60,1040449175089774664),(62,84121834545192),(66,65289853509024612403519621),(80,8302016736099391078601),(82,4219246330294658315468693994274948),(83,1085469776657268881),(85,7933005276386017091719),(88,1139543211977056432),(93,1148541614467260563),(94,7637744768020833730696),(100,25388807397082652425232390),(104,129660319644891343849947155),(108,968374535534575763),(110,572024229395660831),(112,122406174453913957079072772),(113,3136225748696426758169),(116,299613529620333006754272223257),(120,11437553349376742924335),(123,4685909891718528278553),(125,84122639949876),(126,7933059319581075726472),(129,4381532849361518494536726897410193),(131,84122639835188),(132,7859218300090709098629),(133,8117540287063193264261),(134,5756068781163868618805),(135,7822104116319625445429),(136,954848892909838389),(140,549710364621833915466157047953),(143,16913473632),(145,130880867070920388507852825),(146,103374595630360205105487897),(148,131956831363102),(149,131956832010361),(151,14352138904777051815980),(153,77077544364579097322766486),(154,8892371100951109099721),(157,1013431976378949785),(162,139652339056725),(164,69288037731720674820661510648021286918),(165,117657945956485),(166,65289890352963816999035013),(170,116561655029832),(176,138554573111417),(177,589390163151646873623584365729645225771026),(189,77380587521266241588404369),(191,986374640124461203),(192,1720444884026662943),(193,1376296),(194,7140101458947501073167453675315225),(195,122608030015634),(197,18611342099260499994968271632409772081),(198,65287897924442826694860933),(201,9335137992516650082390),(202,37389040616189916651943943983011700886),(204,623988277066311086771828523061),(206,1139543212245418021),(208,11437229052819035906075),(212,262473513798528459466831339524),(222,1139537164662710374),(223,175930383761439),(224,548888),(225,1040449724912705683),(226,12839352759550854438940),(227,108312969494662),(228,89619996655748),(230,1387137825308483604),(234,1387164214124453908),(235,8194856082979735404881305390972934),(236,10773348923201055662084),(237,95119098552372),(240,92919806599220),(241,125905154768936),(243,774711505958502453),(244,1026915284114505781),(246,279253417023741972),(247,1076430136238653488),(249,1052364497245899770231578312751),(251,10847144907794660253702),(257,614073270296354555387726503958),(259,77078356138405333248000157),(260,1035923583082487942),(261,1035927981732978822),(263,15975159623998408925225),(266,732878941331265312973060743176),(267,140200551833772),(269,981897982156251301),(270,138546988638263),(274,828753601908244520),(276,828759099466383400),(278,96724396570101606156312601),(280,51509329334359951176778211917119528966),(281,1697995604494049335),(282,32038784983802034472189980),(284,131956026753228),(286,1148557008301646014),(288,72543482182154138043023513),(289,1026938370905743446),(290,102266259734690),(291,11437553313092724973609),(295,1491011),(297,1441214006856769553),(300,9150157083689821315101),(302,9334710100518767632457),(303,10330505474288394600455),(309,299612320325492936210538364953),(310,139104327958615),(312,1013427027905683604),(313,77380661308242536896733344),(314,4685896367176086364180),(315,5172559208745083154613084496306308),(316,9372062948129247821877),(317,105016045478050),(318,62871743399174749788635270),(319,1144046262788145329),(321,1144045712428351662),(322,9372026984761090752713),(323,113945944516667357480370207),(324,628946084324630586615332479116),(327,5030569956677744749795134334468149),(334,1013427027636887685),(337,1842034377115516977),(339,4685896367175616405524),(342,77078356138419077612617814),(344,113949781466451338357882935),(346,8855437073259546484868),(350,15385156547615750807578),(351,936859236699774985),(352,1134990674685763605),(354,227799103071384261606796066828),(360,846777896022474804),(364,42540427928838137373727211241558245496),(366,3136225745947647672349),(368,68010231742054406217244806),(375,101717107875892),(376,224307217989731),(377,596752993362621062023832731781),(381,101716168220724),(382,3456759802610970293228846808983953707041480708),(384,1116994424628641845),(385,1116994424628510773),(387,1072094461326869549436589277206),(388,1135023664799686749),(389,9335137992517187469517),(391,130870721258093759498174490),(392,1148541614534877382),(393,123709488226505),(400,14093884489946423025695),(401,270246217769017364),(403,3481969),(404,1139543211977056444),(405,860291444220592181),(406,138551150108725),(408,9445746394416463192209),(410,15090877874001274118185),(418,1720444883153936415),(419,15237582629110666403887),(421,14093884489946221633567),(424,65289410570969868984828037),(425,17047216301),(427,38386863039906499495591956),(429,139103522553943),(432,657599221734563937),(433,76775939671073148889374740),(434,1261054628464893974),(435,6896712543703496560643748416135188),(436,534855082711522775972787028022),(437,1153061708313092311),(438,9372026980363044241609),(440,15385021453372368724041),(444,11953940561512800755716),(448,16644776003),(451,1031444175731146949),(452,139654957162583),(453,1026937276964864197),(454,72846304040975437431095438),(455,66498890031626076663390340),(456,1026937276964839556),(458,4464494904795078238233),(459,77078356133921527313391817),(460,9408956492909435781240),(461,4685968444012919971871),(462,8302016736648811298949),(463,4685771473528129174804678913048712),(468,1148550411634614491),(471,963883583378350214),(472,1035941177416278150),(473,1040450275608043655),(474,900828788266311721),(476,16913187028),(477,983017481616946025062514065414),(478,1148538315999994006),(479,262463237855265752722788368388),(480,8855144304644721787012),(481,8523368657784785150085),(484,139103657590905),(485,9371959417022582866041),(486,9335034403677772824780),(487,9408875425917187055816),(488,2040022),(489,999917328266616985),(491,69823399088004176815374468),(496,1040449724912951449),(497,15053020595190753755202),(499,923326993851793540),(500,76472121976357778191696012),(501,932334193106534532),(503,8301998720048258031644),(504,986377388634980484),(505,7933059331129169125523),(507,74961702855361106359713912),(511,9408924972110023606472),(514,68916926151808524284928198),(517,186922681524277),(521,8486515701484524347494),(522,11363433067675876794373),(523,21103786620225480697436294949458362421),(524,58488181990143066294456934038170517532),(525,954848893110493205),(526,123622995615119366364012552),(528,93095700780472947628744754),(532,9371914363979785339006),(534,1035937875927965724),(539,139103255052384),(540,1585329197751640141),(545,139102583701558),(546,1080987620258488521),(548,9150553418602596302968),(549,139103523487844),(550,15384998935372755279892),(554,1950092727203307558),(559,7563894739682481840262),(562,1387155418434150425),(563,14906410433264178602025),(565,1144040762612105337),(566,5030582340612753309935096401281144),(568,6490685544094578573011241157541941),(572,4464526443736700723220),(575,4169419054460849954845),(576,38387564173825980926386238),(577,16040190086),(578,139104327958612),(579,15301247017),(580,767548819398283230912360726549),(581,262472305979671133941301526556),(582,4169419053360532922393),(583,1139547061273690185),(588,93699942342885268139728949),(593,2039904),(598,426014),(601,8523395679382079217814),(603,1085494518219399334),(604,1153061707843297487),(605,1148557009375518910),(606,8782597821146193096093161044033560),(607,8265109703064537825376),(610,30527332525343722908581896),(611,139102583947294),(613,1035911485299433496),(614,631425893744305124420301193336),(619,1585320400316342301),(621,1744948),(622,15369175064),(623,39553070138614904739396481145914623626402731278342),(628,279253417023741974),(635,113949080490189732205723714),(638,1040450275138674823),(641,2039908),(647,77078356066364783855329440),(648,968378385771577479),(650,139103656788052),(651,122106193763037307189305397),(654,139103657705574),(659,4685968444013859799102),(662,1035953265466482729),(663,13577871053491706396720),(664,247727118644125721),(665,2150187976193165593699170983927814),(666,3726571094802541256709),(669,1585336894332993567),(670,279255616047169556),(675,421971238626584755520611908643265645445126),(676,5152326320365758323935984998473734),(679,136347495424047),(683,11438116302628699152409),(687,76167344654567827294552136),(691,1035953268822319128),(695,5192920848324896140774745310879897),(697,16711991398),(698,846789374361613980964590600231),(705,1071983719337238694),(711,136354877808713),(717,69823768090473734640025733),(724,7181353014),(728,77077913344507014826090704),(729,126459139653753),(731,8781690599669909995652),(733,16643981399),(734,999920078253678749),(736,136353737015396),(737,3579082725447514112020),(742,9445818445962918887597),(743,421967749321867146498696024031951474458663),(744,876628),(745,8892371098750474723463),(746,11807303344999421419545),(755,1144046260170244217),(759,2072628),(760,1135043460841766965),(762,1876020),(763,69823399088010775026008198),(764,983092),(765,688180),(766,1013428127551529110),(769,74961592138833777457561672),(772,9445872500154771898583),(773,1139547053220487241),(774,103915594154037),(775,127008022519848),(776,5192928284428313656703392140247197),(778,77380661380312226971754658),(781,1697974715786379324),(783,16979255326),(787,10330559527381406785553),(791,841892317138354110433968857093),(794,59243416400322270162124933),(796,1387190602403561508),(797,5172640919135090053105432059650231),(798,1148544913673740489),(801,9408979020254092648649),(802,1396146124611698719),(803,8523409190181431484552),(807,633900261816934025358023565432),(808,139098422149144),(809,16644743288),(810,84633957858870501090467860),(811,1148536116775346377),(812,508960090381336593),(816,131956832116857),(818,68913457736019119369003033),(820,139102583029846),(824,11807069268882627608781),(825,4462664967283202742408972254486662),(826,138553901129801),(827,1026943873765548128),(828,141303955308656),(832,4686017988557764313119),(834,9297978734805805989908),(835,74958086829595815662329904),(837,1040449720483094601),(840,314470925933356883129806749727),(842,1751936540138848260),(843,53174799220554466331786296190658822150),(844,1441221703438344221),(845,1787965337157812228),(846,391843407708020765),(847,131956832239737),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,169328750534676),(852,1080990364607651864),(853,68010268698601747129802897),(854,1134953839032967193),(855,3547445),(856,124830114095222515898785879),(857,1751958533056086060),(858,178283314408939000453610389508),(859,3318025),(860,3481873),(861,1769972931565568044),(862,11363464595622852960301),(863,14647097636781151133702),(864,9408924968811891458255),(865,15369666644),(866,138553901777017),(867,76473450434700800018800841),(868,66526158282805),(869,1396149973036736519),(871,3449113),(872,3514649),(873,3547417),(874,1148557009375445055),(876,1135023658021330969),(877,3350811),(878,227806659927749087301724176396),(879,3514653),(880,1387155418165714973),(881,3514655),(882,3547423),(884,3252517),(886,1396254426641375270),(887,1441321209106374676),(888,3252519),(889,139102448812116),(890,3547433),(891,9335137992515777699993),(892,1144040764491153529),(893,1783483730447679532),(894,14942340130748496445506),(895,14906410425567597281333),(896,1139528361589784649),(897,572023678968258585),(898,277330607474187983474303238160),(902,1144053407936053374),(903,2287666510257906286612),(905,51177427936563469212387987540404125700),(906,15237582618667453587487),(908,127007083249799),(910,3547447),(911,8302025743298712903840),(912,8892362091551219982469),(913,1148536666665377993),(914,6247705145133938837241673724141572),(920,3547457),(921,8449622213886123122823),(922,14351864157159685283844),(923,262473514794756239832910438404),(924,1783483730783207455),(925,3318085),(926,68916741666347340694462600),(927,968375087236694169),(928,549711271869839665271319838870),(929,3318109),(930,14610298737421724516418),(931,633902378470253114878900584605),(932,1148528415697059972),(933,631415314462674765064131125410),(934,1040453574210543817),(935,7896161326732369723446),(936,97315302875167),(937,36573917050352873370755076),(938,3514709),(940,3925084980185476497829640486501333848859983903),(941,60450976998720016499671106),(942,7379269653163460329538),(944,67707667889930166877192258),(945,117107787350148),(946,56494218272293882079840806851290644484),(948,1026900988382969956),(950,981897982156275784),(955,7822243730107432730708),(957,138548264091780),(958,14906410433264648798261),(959,3449191),(964,77078356133924276428005582),(965,1143994578694602878),(970,131951194325124),(972,1860053722890649650),(973,824242854582845526),(983,1008886589873487968),(984,631424382328659081766752018552),(985,138548934582325),(986,125357748330537),(988,1117012568181407864),(989,626470505961037424157638836400),(991,4686017983607143129113),(999,126459139006505),(1004,1387137825576951828),(1010,9150490359409638965264),(1012,1148557009375387855),(1014,123314344747336099095494722),(1028,1819512527802261548),(1030,1040450275608019079),(1031,4685896366076104794132),(1038,4685981931720245878804),(1046,175926021578769),(1049,101166009729078),(1056,968375087236694163),(1062,11363649242107861958661),(1063,1860039978256883743),(1064,1148557009174143198),(1066,1441221703438245905),(1067,1139534415614607388),(1071,9445818464106740195533),(1072,1396149423549374502),(1075,9150485859658302169097),(1080,1035953273654157408),(1081,4685936918815998140441),(1082,139652338819167),(1084,131956697792633),(1086,4685743240939995267094),(1089,1040455223679312073),(1093,1540281106178498585),(1094,572023676686557213),(1095,13023838211936069525533),(1098,1153061707239080118),(1106,1080947481573400600),(1112,69823399142073764716929186),(1113,131954818097182),(1114,1860056470931300383),(1115,1013422626637553797),(1116,140203236450511),(1117,1135044007710490648),(1118,10330721647072387473413),(1121,10810242428942808555524),(1125,262463237929012188375112933380),(1126,544965795038617622),(1127,139650191056927),(1135,9482765964655509372982),(1149,1080989267109290038),(1151,1144039663100477561),(1152,9335137992517186986129),(1153,109959283777566),(1154,125357748330526),(1156,125357748330609),(1158,1116972980930379896),(1160,1026930678418055222),(1162,1026937276695781460),(1169,77379554463061318557016224),(1179,1139514621251829917),(1196,1148522920622260386),(1203,9408668240540165488790),(1209,1117002666804650025),(1215,8043748802220925706402),(1217,9445881505702342918306),(1219,68010268698602296885616785),(1231,1080990366620917814),(1234,1720444882952806462),(1237,126459139006494),(1239,11363577188362450542617),(1241,3383639),(1242,3383607),(1243,1153054011731583152),(1244,3136225745947647483926),(1247,1396146124611641369),(1248,633902378470253114877692625053),(1249,1860056471401062422),(1250,175930383654953),(1251,1540282755446104086),(1252,1396149973036736534),(1254,3383679),(1258,1144045712428294318),(1261,572010482547023901),(1263,27807507699143586152136724),(1265,175925887311889),(1266,572010485097603134),(1267,4685968444013859700798),(1268,1026930676404789272),(1269,977365238222061640),(1270,977365238222078024),(1273,3416405),(1278,1148541614467506329),(1279,127008023060646),(1280,3514721),(1281,4685936917164583174191),(1284,1040450275608436886),(1287,1720444884831944759),(1288,1139547061273690153),(1290,2629943),(1292,1387138925356941332),(1293,153940822007828),(1294,2039860),(1295,139104864895060),(1296,16979525716),(1298,262470492037476332793191841836),(1299,14647012049144898576388),(1301,7933005284632488460420),(1302,7748722306208515335563014614532116),(1303,972895730502123655),(1304,3088693),(1305,2531449),(1306,544965795038658580),(1309,4685981954812741410833),(1310,972890232944377992),(1312,3416373),(1313,69820152100728444130148407),(1315,9445872508949925167261),(1317,25692699239112873404039188),(1318,977365239832690760),(1319,1080989265096024088),(1320,981897982156128310),(1322,1080990364876087324),(1323,8486074297586368815133),(1324,1153060607593250925),(1325,8120664112),(1328,193520556818509),(1329,1720444883154198590),(1332,138554573095033),(1333,1144046262251012262),(1337,999920078253432979),(1338,1441249196060934199),(1340,139654620708927),(1341,74958714018894321384390718),(1343,8892371088852520714312),(1346,7969952819276588228756),(1347,64987179116064012466552977),(1348,1396185707164614694),(1350,65288783381671362859958405),(1351,688195),(1352,175930383663135),(1353,3137847),(1354,1148541614467653830),(1355,1121514518004293785),(1357,1387141674270367780),(1358,29058646064),(1360,175930383720496),(1361,1396149973036736550),(1362,9335083938325132976273),(1365,314470321470415540720478142508),(1367,1396185707164639270),(1368,127007083389063),(1372,279256165802983444),(1373,1585329197751697481),(1374,68010194893611054185111712),(1377,270242367599198228),(1379,435579043897361968613270922093486078681105),(1380,238045945298952),(1381,170977749499935),(1383,1134976933206614041),(1384,1144052851938091033),(1385,1261030437330010129),(1386,21476286526),(1387,11363577185613537116185),(1388,132506655056079),(1390,127008022913159),(1391,11363577184513824161817),(1392,4685855830930679390233),(1394,8117414155484079988869),(1395,18858098736),(1396,3579082725447514095624),(1399,1720444882952634419),(1400,13909417040410885677094),(1401,1265562078530797588),(1402,9297843630120083578911),(1403,1585320401457291293),(1408,2629913),(1409,972895730301067411),(1410,279249566853939220),(1414,1396146124611698710),(1416,1157562006184059030),(1418,62870636653085369849487502),(1419,27917795388),(1423,39881383643390443131807643919503704200),(1424,9150553435095270719608),(1425,76775681912113108325081253),(1426,12986944727638283509791),(1429,212945636025492529259076435972),(1436,65289410679057909577621637),(1438,7969822190145161576581),(1443,1013431976379195542),(1444,1117024664419237929),(1445,126457259958313),(1447,131956697145385),(1449,1026938376207409238),(1450,572017632124321840),(1455,8892344072204908544136),(1457,1080989269122555988),(1458,8120680496),(1461,8892303533760948240520),(1462,131954818097193),(1464,1121514518205350023),(1465,131956831363173),(1466,77380144799411771899838671),(1467,1013431426018992285),(1468,109963377180735),(1469,8892303538159263228040),(1470,138553767559289),(1472,1531274456545263635),(1474,1720444882952609847),(1475,102762421323924269040902169),(1476,3394583752915957219336),(1477,15384967400829514850324),(1478,14647012062339038109700),(1479,123314603042287727034376258),(1480,1585320401255964703),(1481,175929444237353),(1483,1396149973036507155),(1484,1117024657037123625),(1485,1585336894333083733),(1486,1261054626988498963),(1487,38386973864503724162400276),(1490,136347495424055),(1491,136347965653055),(1492,1116962534630105183),(1493,572010484359102495),(1494,14094708658021262041135),(1496,8449581677641454919816),(1497,995412629462950021),(1498,11437553313092724842521),(1499,13023973324872827199510),(1502,1720444882952527919),(1503,1135025315879510148),(1505,9150292209824074612856),(1506,66522131365896),(1507,214020291254243630300654520572190951052600703864324100),(1508,1720444884026351671),(1510,130857387614409),(1511,1148550411634532553),(1512,21476384830),(1513,14094897809210108289103),(1514,175925014814737),(1518,1040449725718405270),(1521,1148557009375469775),(1524,140203907670214),(1525,140203907670182),(1526,1035953270835585078),(1528,1139530566318260344),(1529,972895730502393991),(1531,1085498366040055973),(1532,1117018065336205353),(1533,279245718563225617),(1535,9335169515514481582200),(1537,1040453574143418569),(1539,4685743240939995267092),(1540,139654888955999),(1542,1153061708514517214),(1543,122408425186410819356295234),(1544,119688342092277903713206338),(1545,14942245541958624911366),(1547,3579091732646768836616),(1551,68916741666347340694356100),(1553,972891882211819653),(1556,1080995317645164735),(1558,8191327264457543311495),(1559,66498484090639526938181777),(1560,572017632325533727),(1561,66526963810396),(1562,66526963794000),(1565,1396172513025081391),(1567,1585320400517718047),(1568,1148538315999994054),(1571,1040455223477985487),(1572,1013430327178879126),(1574,76775054668777454925627542),(1575,1585320401457192977),(1576,12986944728738600427537),(1577,17047396478),(1578,16979525732),(1585,972895730301067417),(1586,138553766846567),(1588,14093884491596093440031),(1589,14093884491596093464607),(1590,571990141716307988),(1594,1585320400987488287),(1596,9445818464107209556049),(1598,8523368657784785150148),(1599,1819512527668027438),(1602,77380144799411771564171424),(1605,138553901129769),(1606,138553766912041),(1608,972895730300821651),(1609,138553902006393),(1610,544969643463712790),(1611,1387141674270367764),(1612,1139534415481462938),(1616,175925551824927),(1618,1035937877672796214),(1623,77380144799411771899830473),(1627,314466089898014505589604278294),(1628,1148538315932745878),(1629,63171059984759941667151894),(1630,3539065),(1633,1387155418031472669),(1635,9445872508949925068945),(1639,38386973864503722148880409),(1641,279256165937201174),(1642,175926021529617),(1643,1720444884832075831),(1649,115460939060763134205345854),(1651,1396185707164614678),(1652,1396185707164639254),(1653,1008926177124515936),(1654,7969961826475842797703),(1658,8302034753246343667857),(1659,1148550411634614487),(1660,66522131382280),(1662,175929444253713),(1664,1441221703773904944),(1665,1261055726500126740),(1667,9445872508952139899081),(1668,15680241429891399680048),(1670,62871706577752443885592712),(1671,72845344589573134576918664),(1672,1585336894333091871),(1678,8892344072204908527752),(1679,12818784304),(1681,175926021627933),(1688,9445872506202152755387),(1689,7969961814377993674887),(1690,8302025743848535490655),(1692,999917878961954963),(1693,75324666880020),(1694,66522131382292),(1696,38386973855492675073204244),(1697,382836208453279769),(1698,1261030437329993745),(1702,9445872508951535943856),(1704,11363649242107862130708),(1710,13503521126143398363185),(1711,990909029500002437),(1715,7969822190145161552008),(1716,11437445230550093045801),(1719,65289853400915678338285701),(1726,65289927187904618030112904),(1728,1842030525804879918),(1730,2150175606465360032561456914800686),(1731,15384967400829514850329),(1732,12684566576),(1736,7933036810931807658129),(1740,15089819494548301324294),(1743,12544240880419607224340),(1744,1261038133911388179),(1745,126034243319974085320417305),(1746,14093884496544566591535),(1749,152458630924802334858062705820768063848457),(1754,262474118076930293647676858374),(1756,314468810091802611547632033836),(1757,6247705145132758223095811149037572),(1758,762659319474213650280250245124),(1759,1860056473280561207),(1761,623994323798500117755466940549),(1764,1824030971037630470),(1766,132506654728358),(1767,9150598491985956544632),(1768,9150598490336890331256),(1770,76473450434699700238286993),(1771,175929444237357),(1772,1117019159478968393),(1777,9335169517714511872120),(1786,1085493418036633764),(1787,1153061708514517087),(1788,1153058407294894233),(1804,9445818463005617758384),(1825,1950091627557322772),(1827,1085494517682479270),(1828,12544240880419606929428),(1830,1117024664285020233),(1832,1080989269927862368),(1833,1026904286044692504),(1835,1071983718800367782),(1836,139104864895076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2707819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf341b080a10f5d 0x1d243c5877b0ec6 0xfc41f383eb0eda 0x9743bd40a18392) (w 0x1dec1f88bf10142 0x2860e483eb07ce 0x17420e4c005151d 0x1164222425d800a)) (q (w 0x6360d7818c86c3 0x1d32170cb7705c1 0x20c31a43cd8a56 0x9ce25082728107) (w 0x1eea01fcc85007d 0x12a408143e78032 0xfae33d86148207 0x8c2076c0ed0c5d))) (q (q (w 0x20cc4b3423181de 0xbfc0c143f185a6 0x60a222c64905ff 0xaac0c142a98552) (w 0x7760ee81828557 0x60a0edc1db0305 0xabc0c142f785ee 0xa961528182855f)) (q (w 0x60a10cc2190305 0x2440c1408d811a 0x24e04981828123 0x60a043c0870305) (w 0x7840c140818102 0xbd617a818283c3 0x60a177c2ef0305 0x7ec0c141f983f2)))) (q (q (q (w 0x806100818283f7 0x60a0ffc1ff0305 0x7940c141df83be 0x22e045818283cb) (w 0x60a0fec1fd0305 0x8840c142fb85f6 0x87e10f81828443 0x60a113c2270305)) (q (w 0x83410441838446 0x79e10681e68413 0x252111c20d0565 0x8341804095841a) (w 0x2d940118358841b 0xace0ff85808047 0xc06254809307b5 0x16da2e8c3491391))) (q (q (w 0x1e2c3ca85e9001e 0x18563e48a628b6f 0x60a317c58b12d9 0x1604362463583fe) (w 0x1c660ff87188e93 0x263c03181610b4e 0x133c0cc83088e9b 0x10bc22c895f186a)) (q (w 0x1a3c65c821a8613 0x15a430b861d0856 0xf741ec84a106fa 0x28c0dd83088437) (w 0x86c22e8459089e 0x77c0f182f5021e 0xee431f8183044e 0x347c28840a38c6e))))) (q (q (q (q (w 0x20403280a30516 0x25e41dc8595028e 0x2c00985810c6e 0x1a04424400b8e9a) (w 0x2124381894e8027 0x324c2d0871880cb 0x81464540a392da 0xe9c1dc410f83fa)) (q (w 0x43c05186370016 0xaac0ef81828017 0xbac17a8af48147 0x1844cb894f1092) (w 0x1d242d58beb075a 0x43c00589290d8a 0x18e406c400b8e9a 0x79433180a10c46))) (q (q (w 0x60c35789cd0396 0x190414587ad0f42 0xbb4197831516ca 0x175c5f589970bea) (w 0x373405182450afa 0x1d440c140619112 0x1845df884903ca 0x200a030cbeb132e)) (q (w 0x19c089814319f2 0x36642080a08147 0x24f433384fb168d 0x257c3d082c1139a) (w 0x200c3408641178a 0x43e1a08985121e 0x36617a808701b1 0x28c06c810f1091)))) (q (q (q (w 0x10941d7806100ce 0x2fac4cb857d0bae 0x1b143a485ab0bea 0x186494806316fa) (w 0x210417782c11789 0x24c04588030142 0x18dc1dc893d00ce 0x43e31287648147)) (q (w 0x6ee23a83fb06f1 0x1a5439d84691702 0x43c6de86e70dd6 0x2f1469e80ed0086) (w 0x1eb43d186af13e6 0x3bc1db890f0c82 0x8940f28368840b 0xb4c17a84a91082))) (q (q (w 0xbbc0f182248437 0x28c10d8803040a 0xee44ff89790b2a 0x1844448637127a) (w 0x85c56840a38ac2 0x7a400e82ef05ce 0x257c14e8822840b 0x1cc436986b1045a)) (q (w 0x86e32087ad0f42 0x5c45d982af0371 0x12c46af82271a3a 0x265a184c38305ea) (w 0xc24401821b17d6 0x391c01881e10072 0xe65f58ad08063 0x24c1134315929e)))))) (q (q (q (q (q (w 0xaac18a880305ea 0x29a40308031040a 0x28c4b685a11926 0xe44014031929e) (w 0x29a403081830126 0x28c649896d0b42 0xc5a01cc031129e 0x85c17680d71b12)) (q (w 0x914145894f15a2 0x35e44482ab054a 0x81617a80930449 0x52e10b814b05d9) (w 0xbbc0a5821b132d 0x35c3bd808b044a 0xe415582051006 0x29a4030894f0062))) (q (q (w 0x28c4b685a11926 0xf6c0458bbe8063 0xe94458849d17ba 0x324c03088890062) (w 0xc6051896d0b42 0xee201cc4590c8d 0x28c649803113fe 0x774112403180c2)) (q (w 0x22c099821705be 0x28e17a873e80c3 0x2f143d680251c85 0x39c18f86410ea6) (w 0x2e005803081af 0x261406b403183fe 0x2e043504133921e 0x2b9c20e414b9826)))) (q (q (q (w 0x189436e421b866e 0x940138021058a 0xb162868cce804f 0x15142a185090fd9) (w 0xaac152824485bf 0x20c1f4838a862b 0x6bc224813d0132 0x249c5268740862f)) (q (w 0xfb41f2847d110a 0x1b9c00181d886d3 0xc7435186b3026e 0xb241658c7f0636) (w 0xb5424482d703ea 0xe357871d056e 0x265455283990231 0x31ac4c987dd0226))) (q (q (w 0x1c744e68cfd05ae 0x22143cb87910e62 0xb2a09bc339056e 0x60c37d81cb0d7e) (w 0xa5c18d81eb03ea 0xd6461d86450516 0x1cc438e86af1942 0x20a16ac339056e)) (q (w 0x46422481e5070a 0x264c4ca8aa50732 0x24c16a87c918d6 0x4664858981110a) (w 0xce414d8acb1ad1 0x15c44da86448717 0xa7c67e86070e4e 0xe2c08c87dd0882))))) (q (q (q (q (w 0x318a08cc339026e 0x50c0b68bc3074e 0x4de17a80930952 0x89a1c5c4331649) (w 0x834049439983fe 0x370a1ecc16b02d2 0xf721fdc1e5070a 0x148c1fb45118126)) (q (w 0x46c08a8bc687ef 0x24ec01a8b9b06ca 0x27cc5008a910c66 0x1cc436986e50d5e) (w 0x26043e487c30f8e 0xc6c4c983411216 0x15a64ed8049063a 0x30a2b8c67b1381))) (q (q (w 0x282029c0c700a6 0x30e6b3816f027e 0x147230bc6511005 0x28231cc47d0082) (w 0x5ac699865181f2 0x282331c14302de 0xa1420f84fd1846 0x235a20fc3a5179a)) (q (w 0x13f608981430ba2 0xb2e06f82bb0595 0x1ebc26480d308f5 0x111c040808b19d6) (w 0x34e1ea83db089e 0x9da085cbb30215 0x195c0858c4109ca 0xba41a7820884ef)))) (q (q (q (w 0x1fc05081c31082 0x50c0b680890126 0x11ee0ff80a2869f 0x302222c67f0889) (w 0x102406044c988ae 0xabc11383df00b6 0xe7a1f2c45107ca 0x13f441d439f874a)) (q (w 0x79e59181e68813 0x30a272c37d16d5 0xf41ed44fd9ade 0x7ac2bb8393183e) (w 0x3621c9c2270452 0xa0410440d983fe 0x8a410582248413 0xa060ff8bea8417))) (q (q (w 0xae016802b1431 0xbaa2e8c1ff0af9 0x328441d468f83fe 0x1ace21b895e8d63) (w 0x7f417546dd88fa 0x1cfe31b88708e33 0x14a427385bd1129 0x50c1d88cb88e83)) (q (w 0x8821d8c52907a6 0x18dc64941db83b6 0x7ee0fd8dcc8443 0x4400b801b0141) (w 0x6e27784e1002f 0x12421e9c52316e9 0x124629183ab094a 0x386430982a50505))))))) (q (q (q (q (q (q (w 0x22542018d3089c3 0x4ec30485510022 0x6c11e84a5056a 0x260a201c5250972) (w 0x17ac5e64007800e 0x78e0f1856a8973 0x13be39087330141 0xec424a815f0415)) (q (w 0x34740e3837f09f2 0x144404983a71456 0x2ec22c84a10a4a 0x25fc54a415f8362) (w 0x149465784f109c6 0x17140f141c7801e 0x21c05041e3870e 0x96c114420b80fa))) (q (q (w 0x1a8437f425784ae 0x51c175425b9196 0xf8a0a3c2ef03fa 0x47401141fd8546) (w 0xa8e169824f0672 0xf24362437f9076 0xe9e37782fc870f 0xec63d0884f106d)) (q (w 0x35f21e4c5931235 0x4cc41144f985ea 0x6f440d41339006 0x171615188488aa3) (w 0x6a2f5c7ad0e62 0x2ac050474997c6 0x12a4055cb391ace 0x1d043a380168e9b)))) (q (q (q (w 0x23923a3c67b0fd2 0x2823a9cbed0c62 0xdf41c2897f1922 0x1d7e25481df0ad6) (w 0x17345fb866b05d1 0xaac4bf8229089e 0x95c3af869f0e7a 0x1c641a78967077a)) (q (w 0x3c3a982f50286 0x95e1c384a90126 0x3e40808a2b092d 0xd3e254800f02ba) (w 0xa3c41f81131199 0x21122e6c2d30c7e 0xa3c2c68113119a 0x18fc3a6834f0b9a))) (q (q (w 0x72c1dd434f85a6 0x241ddc1830df6 0x325436581eb024e 0xce432282950516) (w 0x25f442287db1942 0x1cc415b858d1876 0x19043d686af0e3a 0x20fc12987d6852b)) (q (w 0xd3c0d7829512ea 0x1cc40a781c10126 0x1abc3708a5516e6 0xeea14ac6410f5a) (w 0x7ac0938009063a 0xa2c64a86cb06b2 0x212465083390c8a 0x24c4bc85871876))))) (q (q (q (q (w 0x1cc415b814f0382 0x19043d686af0e3a 0x18c42104009930a 0xadc370881b0b0e) (w 0xb4c00780090e8e 0xa5432087ad0d5e 0x30fa004c38704ae 0x7f41af42578866)) (q (w 0x1bfc19e83330eb2 0x1cc421c82570dfa 0x1e8c4f9840b0f5a 0xa563d58a011722) (w 0x289c35a8bd50df5 0x3b41a7cb9d0236 0xb44618dbc8777 0x1086239847509a6))) (q (q (w 0xeea239c2950c81 0x1cc436989f30dde 0x2f1469e87ad0f46 0x3bc23989070c82) (w 0x1aa40948a3308ca 0x159e26e856688e7 0x5c29484e7000d 0x19ec3f48571040e)) (q (w 0x119420583ba800f 0x27cc103c0ef0dde 0x1eb43d187310da6 0x3bc3208bc51a7a) (w 0x1c06b88068777 0xeec00788491062 0x16a423985671466 0xeea239c75308fa)))) (q (q (q (w 0x20ec32087ad0d5e 0xedc2d484730fea 0xeee004847d070e 0x1aa43f087471005) (w 0x1abc37082d3001e 0x2022239c6410f5a 0xa2c2c38b6512e2 0x1b9c35082291b7a)) (q (w 0x72c090811700ce 0xd943778bc50e6a 0x11cc07788bd15ae 0xb4c181824f056e) (w 0x1abc36987310c7e 0xeec1c386410f5a 0x190c0b043bb8012 0x4ce0e3813288e7))) (q (q (w 0x4ca0e3c473070d 0x14943418caf0e92 0xe1c1dd8009038e 0x15642b7815e8013) (w 0x32bc3a484a108b2 0x24e2099c5250d06 0x57e00489330b1a 0xc7c49e87471025)) (q (w 0x171c3af41c7801e 0x50c1de89670e32 0x24f21ddc4a905ea 0x1fc406b8813000e) (w 0x24d400788d30776 0x6a21ddc93111da 0xa452d83590492 0x1cc435782c70592)))))) (q (q (q (q (q (w 0xadc49a86410f5a 0x161c1dd82d3038e 0x24499838702be 0x251c14a88388013) (w 0x6a6002894a82bf 0x250c0e3c6310771 0xa562c380050493 0xa541ddc51d12f1)) (q (w 0x2ce406140098012 0x12d40d8809305ea 0x161c36189308187 0x5a004c0091266) (w 0x3c27884e30e96 0x14943418caf0942 0x11ce2f58640852b 0x242f785f51925))) (q (q (w 0xa2c03382288013 0x14742c6894a89c7 0x16c0c140018002 0x16041d6848289cf) (w 0x14ca241c05b0afa 0x98c1ac86cb0496 0x147632283391942 0x18a0afc00502bd)) (q (w 0x100a031c8790c62 0xe141eb44038cfa 0x8041d280930602 0x945e2420193fe) (w 0x93c4728685008a 0x80426e863101de 0x8e2012c56d0ac2 0x12a462083cd147a)))) (q (q (q (w 0x293c11cc3a50126 0x25f44044301804a 0x1a840228aa30b32 0x45c09080ed03d6) (w 0x89438e86af13e6 0x9440e58d3d178a 0x28d469d87ad0f46 0x3bc47d8641072a)) (q (w 0x93c01283030602 0x9611c856d0c7e 0x92112ce490841 0x2403183a50566) (w 0x1acc0af81a8804b 0x71a012c0250c82 0x2403180250c7a 0x18c31e894b0486))) (q (q (w 0x9601280330012 0x19043d6871d0dd9 0x2fac0ff81eb11ca 0x18e00480250c62) (w 0x19ec1b58671002d 0x1cc45be815f8fd2 0x242f486410f5a 0x945e7802500c6)) (q (w 0x7ac5f540638012 0x19043d6871d1546 0x12ec197828111aa 0x9400480050772) (w 0x17d443c402580c6 0x17d447d4063804a 0xb9c03085b68353 0xbbc0ff8841028e))))) (q (q (q (q (w 0x2432e80630352 0xc44724061804a 0x2f3c2fa891080c7 0x2403085e90ba2) (w 0x2cc5b24061804a 0xf8c37e841d1012 0x1b4c169824f086a 0x2ce21d86410f5a)) (q (w 0x17bc00e898508e5 0xee2030c061004a 0x9603080250bde 0x1860128b630d86) (w 0x24f20a3c0090502 0x19043d6873102be 0x2403085e9004a 0x57c034892c82bf))) (q (q (w 0x19043d6871d056e 0x1a6012814711a6 0xd344ac831503b5 0x51e17781ff05ce) (w 0x24b40d4c3b10c81 0x1840a388d302be 0x24bc007800900d2 0x37dc4e341db804a)) (q (w 0xce438e89b305ae 0x20dc3d687a10262 0x24b40ed86830c82 0x1840a388d302be) (w 0x94007800900d2 0x132030c5a7004b 0x1714401404d839a 0x4c62418b1e80d3)))) (q (q (q (w 0x1320a3c1af185d 0x1cc4151404d8536 0x18c45a7415f8f5a 0x1860308025131e) (w 0x65629283bd0329 0x11d46a884d306f1 0x90e1bc847483b7 0x24a2156c2ad0771)) (q (w 0x16ac0308b4b0976 0x12ec4b64301804a 0x942d080610f9e 0xde618e8a5a86d7) (w 0xab43188bcf12f1 0x942ca830106d6 0xab6002832f00c2 0x2d92180cbcf0f69))) (q (q (w 0x18c449442ad855a 0x1841808bcf06d7 0x13ba180c0250b56 0x19ec6a640bb8176) (w 0xa643eb845d12f2 0x942ca87cf1696 0xab6156828b00c2 0x93c3508c131b41)) (q (w 0x18c44bc439585a6 0x168418082488763 0x9261568005004a 0x1f4463a80a718f1) (w 0x256466a85cb106e 0x3c197834d0cda 0x1c40940a78cf6 0xcbc053892d1a46)))))))) (q (q (q (q (q (q (q (w 0x19ec2f784bb0cde 0x280449e85e9001e 0x19043d687ab0e62 0x942ca893300c2) (w 0x6a446940a78492 0x1845e7892d014e 0x165449985ab122e 0x5a053c249004a)) (q (w 0x17a434183a910be 0x6a4053892e8353 0x245c4988be90746 0x16542d585a11266) (w 0x961248061004a 0xe9c0a940618cc2 0x36aa053c2b71876 0xdfc46b41a980ee))) (q (q (w 0x96e08a825a8493 0x42424b80fd1455 0x127417a81430126 0x325c18d80a681fb) (w 0x79411440a7917a 0x1cc44ab82488213 0xab65c68b0c8493 0xc0601286330441)) (q (w 0x300c319863716f9 0x1ed2180c301004a 0x200a1a6c0250c6e 0x18cc472437f8c66) (w 0x18cc01243a7804a 0x200c0828146879b 0xc643d987df099e 0x28041ac8c4f0a7e)))) (q (q (q (w 0x19043d687ab0e62 0xf344af88490672 0x149427d8025074e 0xc042958529002e) (w 0x18cc4c28068820b 0x19043d68731029e 0x4160128105074e 0x19d20a3c1ff05c9)) (q (w 0xf342d2898f0502 0x78c5be4105820a 0x941e685a5131e 0xc042958529002e) (w 0x16ac082c105076e 0x78c1e6892883c7 0x941bf823905cb 0x24c5bd406180c2))) (q (q (w 0xdfc494849f074f 0x5c01280610c66 0x78c180852b0a52 0x1f3c2278c7c80c3) (w 0xd341bd8637169e 0x14a400b8025093e 0x394a0f1c3010a56 0x78c012837f8c6e)) (q (w 0x19cc086406180c2 0x17c0458401071e 0xe945ee83db07aa 0x884007837b093a) (w 0x5c01282e50c66 0x53c180852b0a52 0x18dc5a7405f80c2 0x31f43e74061804a))))) (q (q (q (q (w 0xdec030844f0c6e 0x9402f834d093a 0xc042958529002e 0x5f202fc02509b6) (w 0x1860d681ab0196 0x43617a814302cd 0x16e42da8cd70b51 0x5f60ef822882cf)) (q (w 0x11ac473847b1009 0x11ec41f41ab80be 0x6b641a8593105e 0x70423e85a90d02) (w 0x16a434087e30356 0x78e0d581c108fa 0xb9647f8631132d 0x11d42b283c50841))) (q (q (w 0x2cac23480cd0596 0x10c35789f301da 0x2f143d687a3050e 0xb9432086c91a7a) (w 0x3bc23e85a900be 0x17c17240cd83c6 0xb965d6835c83c7 0xc6c1c3856d1b6a)) (q (w 0x122425e8c9704a2 0xcec1438aaf0d96 0x93c23e81e302ce 0x1abc38e873105a6) (w 0x19043d089cd0f5a 0x167c49541e3819a 0x1bac14587251542 0x48403383950452)))) (q (q (q (w 0xc0c5e288bd0396 0x53c0778adf02a6 0xb4c02f863f03c6 0x1abc3698731056e) (w 0x33606686410f5a 0x24fc32088ed09ed 0x2892066c0cd00be 0xefa0f1caab0696)) (q (w 0x91c19d820f0d96 0xbd4400420f8e3a 0xae429e422985ee 0x1b3c5008184848f) (w 0x12020c2c72b0e5e 0x81c1b242b98a12 0x1cc436986af13e6 0x150c60b87790ee2))) (q (q (w 0x3b40ac430181de 0x289c52089f30d9e 0x1bfc58287290e56 0x91c37e874503fa) (w 0x74c166434b81de 0x289c52081d70292 0xd7c56187290236 0x1d140fe8a251b02)) (q (w 0x3bc2198b8f0dfa 0x7f46c08ac28293 0xc0428581a50fda 0x10cc0fe41a58292) (w 0x9d420b89e716aa 0x4dc40041d7848e 0x27cc07642cd8c52 0x86c3948b8d1482)))))) (q (q (q (q (q (w 0x7f451286ff160a 0x13443f686fd0e8a 0xc74077824709a6 0xc0210dc2b701c6) (w 0xd3621988470a16 0x1afc55c437b8436 0x191461d81f51b02 0x1d1437f8727136a)) (q (w 0x134c26887ed0dfa 0x1cda1c3c339056e 0x10d4382402d805a 0x14244f38a0316aa) (w 0x1abc377438f8676 0x285424443958e62 0xefe19d804906b2 0x2d543e4826308a9))) (q (q (w 0xcec28485e50cce 0xf565708846878b 0x58c218877905bd 0xc6c18e8d81144a) (w 0xb7e555838e82c7 0xb3c4b5836f0339 0x29040778da31716 0xe3e1ac8729033b)) (q (w 0x1dc3bc82a11539 0x10c43838c170a86 0x31fc51286bb181e 0x2e9c123838f063a) (w 0x3bc48589810bfe 0x99c372806080ef 0x178c0f18b550f92 0x17844f340618456)))) (q (q (q (w 0xb2115c5090862 0x29045c582cf03aa 0x99e0038a78805b 0x28946c0802d162d) (w 0x91c26984d10fda 0x7fc2eb8582805b 0x1840c589771862 0x1b6c423850d0602)) (q (w 0x134c26881890fda 0x265448589810bfe 0x3bc12383b7000e 0x211a200c00f059a) (w 0x17b44bb44178ad2 0x291c2c4893707d6 0x1d044b587b90b92 0x3c318867b0fd2))) (q (q (w 0x27344d28d9e87d7 0x16b43b8876f13e6 0x303c21882df0a86 0x360463f8a250f06) (w 0x26046368247063a 0x108619d82b71216 0x3941df82c302c5 0x58e48589810842)) (q (w 0xb0e1cd8d5d1755 0x139c21584270af5 0x31c062809b03d2 0xabc04681af15ca) (w 0xb0c217843f0fba 0x1842d689770ac2 0x17fc0c488470a1a 0x1e343c0822f0676))))) (q (q (q (q (w 0x238c4ca83c50dfa 0x3152062c9811216 0x1b6c06241e98b12 0x9841e289370fda) (w 0x134423e880102c6 0x17fc485898109a6 0x238c26783eb132a 0x14d42d640c5801e)) (q (w 0x1fb437e86a50f02 0x45c09083c503d2 0xcec06289b900ee 0x238c15b83eb132a) (w 0x242c4c084d309a2 0x361402440c58bfe 0x2e9c4bb88470456 0x134403b880108f6))) (q (q (w 0x2654485898109a6 0x1de00780c5000e 0x143403086db0fd9 0x11ec4bb88470456) (w 0x134c26881891002 0xcfc117890b1302 0x314003899500ee 0xf1c5644061801e)) (q (w 0x9a40c089e70f92 0x211c28681851522 0x242c4c0806101de 0x3140038995067e) (w 0x31b2030c00f00ee 0xb7c2d74077877e 0x13446c08a250f06 0x17fc485898109a6)))) (q (q (q (w 0x1dc18d831d056e 0x2ea450140c588fa 0xf1437e87810b5e 0x1d1c15b8995018a) (w 0x260426984d111c6 0x18449385ff1216 0xc7438240c5801e 0x279c13a8b55086a)) (q (w 0x91c01685090bc2 0x3c13380c482c7 0x9d46c08782830b 0xb40b185090b5e) (w 0x17fc4858981030a 0xb340778007132a 0x3c0308927018a 0x179420b8666830b))) (q (q (w 0xcfc2008c550a12 0x1c1668995030a 0x3c0308927018a 0x316247892680c3) (w 0x1de412b418580c2 0xc04400809305aa 0x26041c384330a16 0x26340c283b71216)) (q (w 0x20020f4c84700c2 0x7a44bb823906f6 0x1844c6890b1302 0xb2117c185076e) (w 0x238c16680ef069a 0x26344858981045e 0x8be0c283b700c2 0x134c26883330349))))))) (q (q (q (q (q (q (w 0x238c166884701de 0x242c4c0822f174a 0x6141db8061131a 0x10cc2ef8606834b) (w 0x25ac56b821b0ac6 0x18c452083271002 0x25dc394872d0472 0x260419b81e906ba)) (q (w 0x69414881851216 0x1a520f4c061131a 0x36f43738847022a 0x86e077890b021e) (w 0x16144bb83a50565 0x56407680430436 0x1cac52089f30d9e 0xedc1ae8b050e52))) (q (q (w 0x238c2a782cd01de 0x26340d2829103d2 0xae20d2c18500c2 0x13446c08a25171e) (w 0xc6c18e833b09a6 0x1cb429c8d0883d3 0xa442ee835d16aa 0xc6432d85bf03d2)) (q (w 0x2604267833b00ee 0x296430341e99216 0x9842ee8327126e 0x11c401681fd0e5a) (w 0x75c12385090a72 0x3c26984d1099e 0x238c16680ef174e 0x6944ca869303d2)))) (q (q (q (w 0x242c4c0853708fa 0x6141db8061131a 0x2652016ca210c52 0x1b4c116406184b2) (w 0x16142e041858e62 0x135451041a592ee 0xb6314802d1042 0x9dc2368a850f71)) (q (w 0x3c24e87b10e46 0x86414189b683af 0x7a617682e903f2 0x264a0fec6371c99) (w 0x18ac632421b805a 0x8b64c7804712f2 0x25b2117c21b005a 0x25e431582678b12))) (q (q (w 0x15aa15cc929008e 0xaac2e381df006e 0xbdc35688e4806f 0x129c2ff86790c92) (w 0x77e15c862d127a 0x1574207877f0aed 0x25b40c582630f8a 0x2aac3158c310302)) (q (w 0xc0418e831b02c6 0x212460480490682 0x13441db8985121e 0x25e432e80ef09a6) (w 0x18b449e81df008e 0x30c20b1c2b90bfe 0x1f143bf83930516 0xc7418d8aab0302))))) (q (q (q (q (w 0x134c2ae88490092 0x24f44b6867909a2 0x18b431586490126 0x129c0b188bb1006) (w 0x17fc48789790572 0xb410d8047045e 0x58e3188bf8805b 0x165c016418b9326)) (q (w 0x86e2c5896a83bf 0x264a117c5a318a9 0xb0e01682b99422 0xb3600780070e8d) (w 0x2bbc52582bf0989 0x3bc0e88569134a 0x1f7422e8c550682 0xe94077834117f6))) (q (q (w 0x58c42382cd132a 0xb344ca8ba912ee 0x58c26a88210586 0xb44c986531276) (w 0xb560168b99057f 0xa343e481230df5 0xc6c5558c310302 0x26544238049063a)) (q (w 0x242c26884d3059a 0x58c26a88211302 0x264c329893b057e 0x264a091c2d5005a) (w 0x32ec61141819442 0xf84050811311c6 0xe940e183b3092e 0x211c28683410952)))) (q (q (q (w 0xb40c582cd132a 0x208409188011326 0x25dc161818109aa 0xafe0d78a86851b) (w 0x125a0efc1df0519 0x1f7457284490206 0xc6c5558c310532 0x242c0248319063a)) (q (w 0xb34423800f132a 0x11f40ef8927149a 0x20044c9802d099e 0x208426984d10246) (w 0xb0c146818109aa 0x77e02385728247 0xccc0a4428d8246 0x526219834b067a))) (q (q (w 0x140a161c63712d9 0x48c14682d58b16 0x6f44aa402d805a 0x6f601684a28247) (w 0x2aa146c3fd0915 0x6f450f40ab8126 0x170216fc1bd1326 0x1ca2174c98d0b3a)) (q (w 0x10341aa836f1b0e 0xb643ee81970532 0x172422983310632 0x211c3dc8341148e) (w 0x1a24400860907a6 0x65c2508162832f 0xc9418a80b0832f 0x18241e987b9148e)))))) (q (q (q (q (q (w 0x343a176c00f0d12 0x6cc15783f71436 0x3bc31387dd1202 0xeac1c643019002) (w 0x9142de8017015a 0x172c0fd868b1202 0xca432d897707ee 0x1b340ce83190b12)) (q (w 0x249c318896b0602 0x1a240cb82ed0942 0x107a056c00f1002 0x25dc1d281979606) (w 0x2ed432a88e30b22 0x1c9c39589b50d9e 0x200407788471522 0x2b44c6829b0cba))) (q (q (w 0x133c016895d05be 0x2c0432a4315837a 0x1284423834106ba 0x2004077829b062a) (w 0x257416f80ad131a 0xc560de84cf005a 0x257416f80ad0189 0xc960de84cf005a)) (q (w 0x1f943ee81b31a19 0x2d541b0828b053e 0xcc627d851f07ee 0x122c1fc83fd0c0d) (w 0x1cb4261851b064e 0x1f7414f8a9116aa 0x257426783310d56 0xd040c4890b1302)))) (q (q (q (w 0x17645e689768667 0x211c19283330bae 0x257416f80ad131a 0xc540de84cf005a) (w 0x264a18ac1bd1326 0x350c4718325800e 0x312199c00f1002 0x26544238333072e)) (q (w 0xb44ae82df062a 0x6f44c981bd099e 0x155422983f685bf 0x264c18ac68905b2) (w 0xb7c199c4a50362 0x6f4267802d12ba 0x36c15f8972867f 0x211c1a084fb06ae))) (q (q (w 0xfdc45b8449132a 0xb7c016895d0a4a 0x6f419f898d0536 0x8fc11180528697) (w 0x3540c38bc30476 0xd2c18c819b033e 0xcfc26782df0362 0xfdc04e851f1ba2)) (q (w 0x3560de802d12ba 0x15fc0c3c58f124d 0x9f410c805d1b22 0x2340b780c7017e) (w 0x374404e828901aa 0x147c29181b1094a 0x112419f898d0a4a 0xb44ae83f7116e))))) (q (q (q (q (w 0x284202ec1bd05be 0x6f44c981bd067e 0x53c1148662817f 0x283c325848a81ab) (w 0x2d5439385db139a 0x2fc06a88e306ba 0xd0402e87dd053e 0xfdc4ca83f5116e)) (q (w 0x242c4c084fb0a4a 0x211c0d884a50312 0x2634016895d05be 0x264a02ec1bd067e) (w 0x7620cdc9950a1e 0x72c37483170ac2 0x290415e8a9b0df6 0x21f41308717052e))) (q (q (w 0x44c18c893719d2 0x7c080818d15ca 0x13e40b988e3056a 0x261c6e8808d1932) (w 0x18cc2a9898d1302 0x6c42aa865d0d1a 0x3520c6c00f094a 0x53c1148143167a)) (q (w 0x130c28d828c81ab 0x7662ec8c690c0e 0xad425988b708c5 0x124c55e81d912ee) (w 0x27341938ce90226 0xd74393872d136a 0xd040c687dd053e 0x211c0c4890b1302)))) (q (q (q (w 0x154c217833f131a 0x35447184cf00ba 0x257425281b1017e 0x66c0de82df005a) (w 0x133c16f84a50362 0x17601681bd12ba 0xd8a05fc3530655 0x39c18f84fb0a4a)) (q (w 0x5a06ac8211002 0x1a24185860907a6 0x17406a8993031b 0x133c0de802d12ba) (w 0x67439481be8337 0xe3a0cec31f1326 0x6744ca823d065e 0x24ec4938993108e))) (q (q (w 0xc7c0cd849b0942 0x257402e88211002 0x39620cdc1bd005a 0x188c6d28a2503aa) (w 0x24ec26c80e308ca 0x146c4e68a410c66 0x203c39387290986 0x26044238341037e)) (q (w 0x2004073831f1216 0x66c4c6805d1042 0x6760de8993037a 0xcbc62a8da3162d) (w 0xe5c11e893b124e 0x26544c9831f0c66 0x133c400819b033a 0x174410802d12ba))))))))) (q (q (q (q (q (q (q (q (w 0x74472c419b837a 0x6763ee82990e1e 0x18640e8c28b05b9 0x7660f4828311c6) (w 0x15e416e80a311c5 0x76430e86130516 0x80a0ecc5c9092e 0x6720f4c1130286)) (q (w 0x287c0f481d901e6 0xca41a0860d017e 0xfdc0da854b108e 0x63418a86890a46) (w 0x19742528821063e 0xd0427d82a6817f 0x3cc50f419d908e 0x31b409d88e2836b))) (q (q (w 0x6d409dc19d063e 0x25740cd805d1042 0x6f44c9802d037a 0x5c1d483ce80bb) (w 0x16c4360845908a6 0x100c2128c28833b 0x1494428823d0622 0x26544c984a5033a)) (q (w 0x6f44ae819b00ba 0x14ba016c4cf005a 0x5fc4bf405d864e 0x66e1d98bc282ff) (w 0x1f74433843f15d1 0x13d400b419d924e 0x12740eb865704ee 0xe8417941b5801e)))) (q (q (q (w 0x42c045838307da 0x1cc12d88468217 0x170c1ca81590086 0x2aec3bc87310da6) (w 0x2574493898d087a 0x6f601689811216 0x1b40ab811b108d 0x1ce463f8dd680db)) (q (w 0x1a6c37f8847067a 0x3ac06f806d0d42 0x1de439886d3037a 0x2574493898d1576) (w 0x1b601689811216 0x52208dc3411a81 0x52621c85451722 0x6f61b2820702b1))) (q (q (w 0x1cc436986af13e6 0x211c0a487790ee2 0xedc329893b01de 0x2604016898d00da) (w 0x1b64ae88011216 0x20044108531108d 0x14fc26b8db883af 0x1cbc3bc85d506b2)) (q (w 0x1b3436886d31482 0x32c4ef41d9863e 0x10c0398b2b0576 0x276c0ec815302b2) (w 0x1b52039c0e7063e 0x14fc1c7899509f6 0x2604016847d00e6 0x264c18f888f1216))))) (q (q (q (q (w 0x20840eb86531276 0x249c036895d1002 0xb4162884680e7 0x76619188468197) (w 0x172452384570c21 0x19ec3f487410f72 0x6744c983d5132a 0xb4329893b01de)) (q (w 0x67600782d312ba 0x56413481150351 0x1cc4369835d02a6 0x344418e85270ef2) (w 0x211c02483410a1a 0x249c2ff890b005a 0x1bec5138156822b 0x1b4c54882690352))) (q (q (w 0xc6c29387790e62 0xd042868d11063a 0x3ac06f88470092 0x242c4c0802d022a) (w 0x3ae49385ff12ba 0x238c07583251329 0x1b4039800f033a 0xe5438940739002)) (q (w 0x99402180270d5e 0xd7c1b281590eae 0x1b34208836706b2 0x113429f85450e52) (w 0xb4329893b111e 0x39c18f890b1302 0x3fc1f9817e804f 0x2fcc59080a1092e)))) (q (q (q (w 0x265408580cb11c6 0x9c41081b5093a 0x46c42340cb801e 0x3fe166899501d7) (w 0x32c49d80ef1326 0x1cc0138821005a 0x1b64ae880100da 0x1abc026407385d2)) (q (w 0x5243bc87310da6 0x1cc49d80ef108e 0xb44c68973076e 0x2574400890b1302) (w 0x9c4ae404d80da 0xd045cf40279002 0x264c07f818a80e7 0x24ec07780271042))) (q (q (w 0x2004016804d0ca6 0x5a013c06d12ba 0x13625085fd1892 0x912036c08b07f5) (w 0x3c49b40cb801e 0x42e007897e81ff 0x22c208ac00f04f5 0x3c081411b801e)) (q (w 0xbe007802e8207 0x28aa0a4c00f08bd 0x3c099417f801e 0x1e00780068267) (w 0x6520c5c00f073d 0x3c07e4195801e 0x3160628992801f 0x376207ec6311325)))))) (q (q (q (q (q (w 0xabc47181cb0c6a 0x19c43386e1059e 0xdcc3ab8b890d5e 0x20040738927170e) (w 0x3f44b58181063e 0x676062802d1042 0x3bc1b98af30601 0x200401686331276)) (q (w 0x3f44b58993004e 0x58c49380c5033a 0x75c471419d9326 0x11dc1ba8a24836b) (w 0x29044f98da503aa 0x146c3118625139a 0x38c39387290a26 0xd040df880f048e))) (q (q (w 0x2604016884701de 0x6449d88011216 0x208418f8027033a 0x38e318896b131a) (w 0x77404882e3043d 0x6dc2fe80a10552 0x30b469c82170c76 0x8f431e82730f12)) (q (w 0x38c4ca85250cfa 0x9c0ce84a1036a 0x2c408583e68123 0x38e25086890c12) (w 0x6da017c02f0809 0x116416c80e3055e 0x67425080910d12 0x138a048c993004e)))) (q (q (q (w 0x2b7c0a88a910396 0x26d452086d10e4e 0x26fc08e87170e36 0x3bc4718303056e) (w 0x10bc02e411d9002 0xd741ef856b0e5a 0xa7c045838503ca 0x30b469c87dd0142)) (q (w 0x25dc2ec8331130e 0x4741898285179a 0x24ec4c688470682 0xe5c4ca84a10032) (w 0x674013809109e6 0x6408e893a80bb 0x166a08ec027033a 0x16144bb8151874a))) (q (q (w 0x12846168d390142 0xe940ff857e836b 0xcc42eb85d912ee 0x1744b5811d036a) (w 0xe5c4ca88470682 0x244013819d09e6 0xbb202ec993131a 0x9c0ce84a109e6)) (q (w 0x1764c9805d0122 0x263407e848d12d5 0x246410805d1002 0xc4c6f180d50d8d) (w 0x264c0488027033a 0x17615c805c8123 0x6449d84f30159 0x24402e8295132a))))) (q (q (q (q (w 0x9e4c98027033a 0x263202ec88f0a89 0x7f449d4091830e 0x208418f802d00ba) (w 0x25744c68927087a 0x2b60d2898c80bb 0x35649d80f303b1 0xda2056c31f015a)) (q (w 0x1144060411d8a56 0x4743dc80af013e 0xef411b81b90552 0x44412c899507e2) (w 0xbd4120800f02da 0x50c25483b70126 0x257402e80ad11c6 0x25dc2c880271042))) (q (q (w 0x8e403040ad931a 0x1b8449d40c1804e 0x25ac39486371482 0x44618f847f1726) (w 0x30408883e111c5 0x9c4ae805d015a 0x31b202ec98d1042 0xc7c329893b01e6)) (q (w 0x100c4c940ad91c6 0x2b601380ad132a 0x2b2060c2f50d1d 0x174013809108f6) (w 0x2b64c689731042 0x2b418f801901a9 0x9a06ac82100ba 0x2652088c0f30276)))) (q (q (q (w 0x6449d811113fa 0x2b406a88e3004e 0x132202ec82100ba 0xfc40dc82ab013e) (w 0x27e0a182f509f2 0x25dc4c9860b124d 0xcbc0e889b6815b 0x17a425d893b099a)) (q (w 0x17413c867b0c66 0x20844ae80ad063e 0x11ec47140d59326 0x356056802701aa) (w 0x2574030c0611041 0x264c0b180d48223 0x2fe6f180be81ab 0x2a240f58993096e))) (q (q (w 0x24ec370870b136a 0x238c4ca82b70ca6 0x9c056847b19ee 0x8bc06a882100ba) (w 0x79a056c993124e 0x3562728df50112 0x1c1c34d80970541 0xd5412686bb0df6)) (q (w 0xce40bb817503ea 0xadc61d831f0342 0x1b7c394818f0322 0x1c2c3888a41136a) (w 0x194c49d80f30dc2 0x17fc4c0890b005a 0x25e410831f00ba 0xef402d809f0f71))))))) (q (q (q (q (q (q (w 0x238c0a180a3023a 0x1740498847012e 0x9c05684a9076e 0x1864ae806112ee) (w 0x1844c986310435 0x2fa4088406192ee 0x2b402e8061074a 0x17f405f805c80c3)) (q (w 0x24ec410802703d2 0x264c05680610032 0x2ec10d4097932a 0x9c4bb80970266) (w 0x2b4030801900ba 0x174c1e1890c812f 0x18422c80970386 0x9c02e80ad0952))) (q (q (w 0x186286869080bb 0x5bc0b580f90415 0x178c1b88a24812f 0xc6c11586210ee2) (w 0x279429f8527063a 0x1434024834101ba 0x194c49d8847013f 0x249c4c0890b005a)) (q (w 0xfaa051c977132a 0x249c02e8993000e 0x1e4ae80910146 0x30c4302811900a9) (w 0x18cc49d884700c2 0xb409b88e31326 0x1862ec805d004e 0x2654030829b0d0d)))) (q (q (q (w 0x1a92030c98d12ba 0x2dc05a83e30042 0x7d409381a30a02 0x191416b838b0a82) (w 0x1cbc4da86b91402 0x33f422087270e5a 0x8619c82b7053e 0x28e3ee8103092d)) (q (w 0xef43dc83f50042 0x2604485802d023a 0x4dc47184a9076e 0x264a010c02700ba) (w 0x26457280bd17fe 0x33f414587dd035e 0x26d418c87271942 0x44c22482d719a6))) (q (q (w 0xadc42383390042 0x174049813711c6 0x25745cc898d004e 0x86003897700c2) (w 0x4040bf8631183d 0x18cc04984a901f2 0x111c1d0851080c3 0x49c34d40ad8952)) (q (w 0x10ec56340b5825a 0x2edc4e185410e4e 0x28b205bc50d0676 0x1c2c38889cd0eaa) (w 0x1afc62a884d06ee 0x130405b812d016a 0xcec15b89811216 0x12418d831d0a1a))))) (q (q (q (q (w 0xafc3ee8c4d1326 0x24ec47184a9005a 0x264c05680610c66 0x9c02e8137108e) (w 0x2b1a030c95d132a 0x1f243ee843b14c6 0xc1c57285410e4e 0x44c2248bb71386)) (q (w 0x264c37d8bff00c2 0x280c18c831d0636 0x265419d850d0092 0x6244c0890b005a) (w 0x4dc42388e3056e 0x9c056895d00ba 0x2ee166899280c3 0x5fa030c05d00c2))) (q (q (w 0x6bc6b383dd1672 0x21543ee808f08ba 0x83454489b50e4e 0x17416982b703e2) (w 0x78a05fc0270952 0x27345008a6318a2 0x30c4393872f0bc2 0xd04286829919aa)) (q (w 0x12418e831b0146 0x2fc4718143108e 0x2604485802d132a 0x9c254895d00ba) (w 0x25dc003802100c2 0x17400380210176 0x264c2798314800f 0x9c25281b10043)))) (q (q (q (w 0x84048406180ba 0x17400381b1094a 0xcc43014021804e 0x6c41db828f1786) (w 0x211c06188e30672 0x9c02e80070042 0x2464bb898d0bb2 0x1c9c67a8cfd0fb9)) (q (w 0x339c45b89b507ee 0x13cc04881130892 0x6c432789950d1a 0x30c4718339056e) (w 0x1740038021108e 0x152048c98d004e 0x654224815d00da 0x2ac4c680910c86))) (q (q (w 0x844bb84a50362 0x184013805d000e 0x1b65a48055800e 0x50c224820d1671) (w 0x1b41998dcf0bfa 0x12940d8802100aa 0x1e02e8027000e 0x211c3ee850d1475)) (q (w 0xcec32c4021835e 0x23406c87dd11c6 0x1c013802d00fa 0x265406d80ea80ab) (w 0x382036c49f1276 0x2edc28b80f501ca 0x14340248545173e 0x43442388e3119e)))))) (q (q (q (q (q (w 0x10f44c0890b00da 0x127c49d8021124e 0x154016802700ba 0x1b64ae898d132a) (w 0x154048c19b02d1 0x9c4ca806d0042 0x25744c6800700ba 0x1563078bc28043)) (q (w 0x17401381af14f5 0x51c471406d805a 0x211c036832f0672 0x1b6003802702ca) (w 0xa2c3ee88b90261 0x238c19c8ca10cb2 0x15143bc8731021a 0x1740038055108e))) (q (q (w 0x10f4010806d004e 0xb4493895d131a 0x1f7412988e28043 0x8403e808d01b2) (w 0x211c2a287790e62 0x9c21e8007005a 0x86493895d131a 0x238a02ac80d1785)) (q (w 0x28e17a806d9942 0x5b403e80d900d9 0x1de439880550146 0x174013802d0a8a) (w 0x6bc0484055800e 0x15414f87dd011a 0x1740138021108e 0x249c4c6843d000e)))) (q (q (q (w 0xfa4230402192ba 0xa2c4c980c7017a 0x32da02ac0991942 0x6bc02a406d8a1a) (w 0x19643bc87dd0e62 0x238c5e183390a8a 0x50422488470416 0x10f4010813d0286)) (q (w 0x174013802d131a 0x3282010c95d124e 0x4b439886e5178e 0xc6c3bc80f501ca) (w 0x14fc5cf8bb7063a 0x2654286804913ca 0x15619c89811216 0x13345238115136d))) (q (q (w 0x1f62f484bb0cf6 0x194c49d8055108d 0x238c02e8189005a 0x156003802708f6) (w 0x17402a807d1325 0x168c003802112ba 0x3f44b54021924e 0x18406240218042)) (q (w 0x372460f40218042 0x145c319812d024e 0x2ea4024899300da 0x10bc4c0890b005a) (w 0xe9401384a907ba 0x12619d8021000e 0x1244ae888306c1 0xf744ca88e3108e))))) (q (q (q (q (w 0x24c100823907c2 0x841d280270952 0x264c508898d000e 0x1b421783c28093) (w 0xd2424b81130892 0xb44ca83e111c6 0x1c42383a50952 0x1564ae80270042)) (q (w 0x220c2e9839d1219 0xe940248bcf00aa 0x1c01084a90386 0x13a44084007804e) (w 0x1c314822c8043 0x12604f8848804f 0x77a02ac0ef106d 0x18ac314892904ce))) (q (q (w 0x1cc424405d800e 0x24f44cb82c11812 0x18a408f86290c5a 0xbda030c007005a) (w 0x25e436c88e50c5e 0x18ac3168629008e 0x184253867f0c92 0x200c003802700ba)) (q (w 0x12202ec0070c52 0x24a449e8997130a 0x53c0e0804712f2 0x12625186290c5a) (w 0x18ac023852d123d 0x1862558049088a 0x12ac02482d50889 0x4040bf404980c2)))) (q (q (q (w 0x1ecc03b406181f2 0xc1c30a80b680db 0x7c32840738676 0x44c05a8b7102da) (w 0xc6c50186fb00e6 0x302442487df063a 0x62405581af00ee 0x7044cb898500da)) (q (w 0x53c4bc893d056e 0xbfc316847d008e 0x12431484ab0126 0x276c030882280db) (w 0x50c54b816d1092 0x18a4255899711ca 0x12403682ff0126 0x2c4410482ea80c3))) (q (q (w 0x50c17c8df916e2 0xe14028406d808e 0x11746c883df0206 0x25b43ef8823011e) (w 0x1c9c2c588550d32 0x265c0f88aaf136a 0x18a4255804712f2 0x1b447280610092)) (q (w 0x47c024862900c2 0x18bc4bc40498c52 0x18a4024862b088a 0x11c013805d0956) (w 0x2532003c02d000e 0x395a013c0070b76 0x14c057402d8be6 0xcb412a809b162a)))))))) (q (q (q (q (q (w 0x9a023c19f0332 0x20da003c00707a2 0x106429f40278d3a 0x22c04080a08093) (w 0x14e0df883480a3 0x93c37d8db50559 0x2eb42e7405d85a6 0xcec55781671542)) (q (w 0x1eb438e873101ee 0x1c32087a1139a 0x5e45c686d680c3 0xd0c18784ff1392) (w 0xb4c127864d170a 0x2a6c01487bf0e3a 0x1abc16480df01ce 0x2112014c007056e))) (q (q (w 0x1694483897d0d02 0x1c1db85e7000e 0x1ce2d2800680db 0x1f8a036c06d12b6) (w 0x1de3fd81c10d02 0x263a03ec5ab000d 0x17c039894b0c72 0x208a036c00700da)) (q (w 0x164c03640818c66 0x335c4c4406d800e 0x2362dc85b50b52 0x1c746748117041d) (w 0x26620588ec8123 0x3bc04dc633127d 0x11f462983ca813f 0x2be06b80068147)))) (q (q (q (w 0x97c18e831b0a91 0x1c7415b8a89192e 0x19043d686af0da6 0x18846cf40b5800e) (w 0x2ee0778484816f 0x1bbc0ac8b9d0351 0x24e445982611522 0x23840ff863314d6)) (q (w 0xedc4c780bb016a 0x1cc44ba897d120e 0x19043d686af0da6 0x1c039805f1322) (w 0x18dc4b4407d80fa 0x1b401989390b3e 0x1c039807d1296 0x1c45280070b26))) (q (q (w 0x2554066894480db 0x3344964073800e 0x20ba03ec007125e 0x1c12780b58d02) (w 0x239a05fc8d7017b 0x20fa062c8d500be 0x1c4aa88fd0d02 0x4e4878012818f)) (q (w 0x251206bc6811071 0x137a06cc97b00be 0x2a845cb86cb04c6 0x1cc415b833b155e) (w 0x2bc2a840dd8e3a 0xedc36288fd018e 0x3743d640c7800e 0x93c05f80070c82))))) (q (q (q (q (w 0x2a05fc0070b3e 0x1c05f81ff0c66 0x18c44a940bf818e 0x19a44a740dd92be) (w 0xedc05f80dd019a 0x18a05fc0070b3e 0x1c743198849176a 0x37600386410f5a)) (q (w 0x5a070c665000d 0xabc4808cc70a3e 0x61431388190faa 0x38448881ff096e) (w 0x1c043448631122a 0x1eb4369859f076e 0x151a070c0070c82 0x18840658347060a))) (q (q (w 0x74c18c8475006e 0x26bc56b825f0056 0x1e842cf83b7008a 0x1eb435786d30e3a) (w 0x19043d189f30132 0x7ec03180ef000e 0x374070893d16fa 0xedc00380c7017e)) (q (w 0x18c447f402b80da 0xffc2118be8806f 0xdc02f867b181a 0x265c082894e806f) (w 0xde00383b7006e 0x1164cb805f129d 0xde003803701b1 0x16e42da8dbf0b51)))) (q (q (w 0x190401580bf8f42 0xae003806d006e 0x1c0158639159d 0x174409288e4806f) (w 0x1e844d989970bd2 0xeec32087ad0e3a 0x18e401b800708fa 0x1c2d5806d0056)) (w 0x57 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335133491665801519189),(1,39553070139976034612785375034876251129868921847832),(2,712789),(3,983093),(4,1148544363044741160),(5,138550747381881),(6,8301958159064376705157),(7,7933059328928937877544),(8,119860593524869),(9,1134976933206769761),(10,69521167687169556727668870),(11,14631420108),(12,123709488275657),(13,139103322218702),(14,16911859736),(16,60452046689175717837971478),(17,792318199059693733758357413910),(18,17114497145),(19,7821811346603610906653),(20,8783229182958161035462375614357529),(21,684603223352713241),(22,1148544912465666214),(23,5132014198392018537763210515841225),(24,1135034111972286504),(25,123703179010133),(26,12545173134338767101957),(28,8892371098751414640776),(31,77380587521269540593410208),(32,139103724306519),(34,138546921807958),(35,41875144512382975290056788656792895541),(36,7139670653093636008758477136085020),(38,1013428127350202518),(39,68009973514660070887989272),(40,110510717607976),(41,1441261840444751932),(42,954792260074151957),(45,13825794191),(46,3456759802444654527050658265302535294559502340),(47,17114521721),(48,2576118588750367557111807645909017),(49,1135034107810988072),(50,1135024762365354009),(52,11807051197851215151159),(53,46525129998359798723265975957856706585),(56,1261037035473543173),(57,569520125739493608946569486376),(59,684616970469646360),(60,1040449175089774664),(62,67707668218673696745103400),(64,14295466012),(65,7231862353554964619397),(66,65289853509024612403519621),(67,84121834528808),(69,110510113595432),(70,210023767433302),(72,8782597827190121217891506290106372),(73,110511187370024),(74,7379346223155702169641),(75,65288783381671362860073000),(76,186931204350005),(77,139654956302420),(79,9372085469422966480917),(80,9798992004),(81,1144038008866938967),(82,4219246330294658315468693994274948),(83,3568541233080838878362222924260591483111022612),(85,534855084150508433008705609768),(86,8892299031260832145448),(87,477417847941996569),(88,1139543211977056432),(89,20106723611852411243351437022201061393),(90,55010810810454185213444150),(91,12544339968407703724052),(93,9335133426783810166805),(94,6715186858263579115573),(95,207266465538134),(96,1040432129505411112),(97,8301940157310250983464),(98,819724409534857270),(100,25388807397082652425232390),(102,64987585124560023427915816),(104,129660319644891343849947155),(105,328069424619178852517144594398029149896744),(106,42207877496407196061632697702633873449),(107,64682217367371218611257410),(108,1035897191648772182),(113,9335137992516717584560),(116,299613529620333006754272223257),(118,102770058244427991996243973),(120,11437553349376742924335),(125,84122639949876),(127,139100905914525),(131,84122639835188),(132,8449437544856561950760),(133,981902929958609095),(135,6896266878941755256873348539400196),(141,8523364153085176357047),(143,16913473632),(145,1139537160098857056),(148,131956831363102),(149,131956832010361),(151,14352138904777051815980),(154,8892371100951109099721),(162,139652339056725),(164,923324245542609030),(165,1002834193910409017964586123268),(166,65289890352963816999035013),(168,8523409190731657060485),(170,116561655029832),(175,13909390025409721262105),(176,138554573111417),(179,210015244607574),(189,77380587521266241588404369),(190,8449437544859045003304),(191,968384434159108228),(192,16643981396),(193,792724804889280552),(197,69823436044575708728975496),(198,76473450434700800018809047),(201,9335137992516650082390),(203,628946084029518715183552839863),(213,64987142069435879087472664),(214,64987142191033069026476062),(221,6896821480613601838174692549230596),(222,3791562296360821910171569459100299705796730900),(223,175930383761439),(224,548888),(225,1040449724912705683),(226,12839352759550854438940),(227,15369683156),(228,712771),(230,1387137825308483604),(237,31060522933247843795296878305337394257407141642244),(240,90718635196456),(242,125905155432488),(246,279253417023741972),(247,1076430136238653488),(249,1052364497245899770231578312751),(251,10847144907794660253702),(252,100617059360808),(255,127005875298344),(256,8523427204579470811176),(258,7416415367633520762920),(259,31060478331787853088125497008949655189886819557385),(262,1116994424627699753),(266,732878941331265312973060743176),(270,138546988638263),(272,138553901883513),(274,462835196257918235717822680413424769605652),(275,828759099600601128),(280,6287759928510736227634059071889414),(281,1697995604494049335),(282,32038784983802034472189980),(289,6896821480613306676755415779409924),(292,15975889274212681777177),(295,1491011),(299,1585329197751590943),(302,876631),(309,299612320325492936210538364953),(310,139104327958615),(312,1013427027905683604),(314,4685896367176086364180),(319,1144046262788145329),(320,1148550411634270248),(323,113945944516667357480370207),(327,5030569956677744749795134334468149),(334,1013427027636887685),(337,11806461201006832377881),(338,132503030849576),(343,132503030603816),(344,113949781466451338357882935),(345,127006882062376),(353,16913178724),(357,1387137824704372755),(360,846777896022474804),(366,3136225745947647672349),(368,8302030241950000717958),(370,115464223085589967931891759),(375,101717106917416),(376,224307217989731),(378,101717107744808),(381,101715093651496),(382,3456759802610970293228846808983953707041480708),(388,328067596585846537726327271164720022855720),(393,123709488226505),(400,14093884489946423025695),(404,1139543211977056444),(410,15090877874001274118185),(418,1720444883153936415),(419,15237582629110666403887),(423,239478005721003628410827177768207044091430028649242628),(424,65289410570969868984828037),(427,38386863039906499495591956),(429,139103522553943),(432,123709689569481),(434,1261054628464893974),(435,6896712543703496560643748416135188),(437,15369568328),(438,9372026980363044241609),(444,66524010643501),(447,959350291634135064),(448,16644776003),(452,139654957162583),(456,1026937276964839556),(460,8523224525002375233576),(462,8302016736648811298949),(467,72845750584600684364242984),(468,1148550411634614491),(471,963883583378350214),(472,15436914790),(474,900828788266311721),(476,16913187028),(477,15436791910),(480,8855144304644721787012),(484,1008916275814785120),(486,17114833017),(489,77380144799410672119767247),(491,69823399088004176815374468),(492,5030572432557823320555684132716597),(496,1040449724912951449),(498,596752388493882877387631296552),(499,76473450434696950452895920),(503,8301998720048258031644),(516,767590532135623275130986954805),(521,8486515701484524347494),(522,11363433067675876794373),(525,954848893110493205),(526,123622995615119366364012552),(532,9371914363979785339006),(534,1035937875927965724),(539,139103255052384),(545,139102583701558),(549,139103523487844),(562,1387155418434150425),(563,14906410433264178602025),(572,4464526443736700723220),(573,1040449723704746024),(579,15301247017),(584,1040455223410811033),(588,93699942342885268139728949),(598,426014),(604,1085494518219399369),(606,8782597821146193096093161044033560),(607,8265109703064537825376),(611,139102583947294),(613,1035911485299433496),(621,1744948),(622,15369175064),(624,42540448193915069502559200045826646056),(626,8892362086603686486152),(631,72846230253995293899169938),(636,65289927183388373549121576),(638,65289853400928323191906440),(648,7969930299079226761256),(650,139103656788052),(654,792375320804832650725022826527),(669,1585336894332993567),(676,5152326320365758323935984998473734),(680,1139537164662259740),(683,11438116302628699152409),(687,76167344654567827294552136),(698,846789374361613980964590600231),(724,7181353014),(729,126459139653753),(743,421967749321867146498696024031951474458663),(744,130857387352104),(759,2072628),(760,1135043460841766965),(762,1876020),(763,69823399088010775026008198),(764,983092),(765,688180),(766,1013428127551529110),(772,9445872500154771898583),(779,10201235480),(781,1697974715786379324),(783,16979255326),(796,139098422296663),(803,8523409190181431484552),(827,1026943873765548128),(832,4686017988557764313119),(842,1751936540138848260),(843,53174799220554466331786296190658822150),(844,1441221703438344221),(845,1787965337157812228),(847,131956832239737),(848,1823994134176776196),(849,3318039),(851,169328750534676),(852,1080990364607651864),(855,3547445),(856,1441275032503771184),(857,15034138720),(858,178283314408939000453610389508),(859,3318025),(862,11363464595622852960301),(863,14647097636781151133702),(868,66526158282805),(869,1396149973036736519),(873,3547417),(878,15033172055),(880,1387155418165714973),(881,3514655),(888,3252519),(889,139102448812116),(890,3547433),(891,9335137992515777699993),(892,1144040764491153529),(893,1783483730447679532),(897,572023678968258585),(902,1144053407936053374),(906,15237582618667453587487),(908,828762946817548328),(910,3547447),(911,8302025743298712903840),(912,8892362091551219982469),(920,3547457),(921,8449622213886123122823),(925,3318085),(926,68916741666347340694462600),(927,1035951073892704352),(929,3318109),(935,7896161326732369723446),(936,97315302875167),(941,60450976998720016499671106),(942,7379269653163460329538),(944,67707667889930166877192258),(948,1026900988382969956),(955,7822243730107432730708),(958,14906410433264648798261),(972,1860053722890649650),(973,824242854582845526),(986,125357748330537),(999,126459139006505),(1004,1387137825576951828),(1014,123314344747336099095494722),(1030,1040450275608019079),(1038,4685981931720245878804),(1046,175926021578769),(1067,1139534415614607388),(1072,1396149423549374502),(1080,1035953273654157408),(1081,4685936918815998140441),(1082,139652338819167),(1084,131956697792633),(1089,1040455223679312073),(1093,1540281106178498585),(1094,572023676686557213),(1114,1860056470931300383),(1115,1013422626637553797),(1118,10330721647072387473413),(1135,9482765964655509372982),(1151,1144039663100477561),(1153,109959283777566),(1154,125357748330526),(1156,125357748330609),(1160,1026930678418055222),(1162,1026937276695781460),(1169,77379554463061318557016224),(1231,1080990366620917814),(1234,1720444882952806462),(1237,126459139006494),(1241,3383639),(1242,3383607),(1250,175930383654953),(1254,3383679),(1258,1144045712428294318),(1265,175925887311889),(1268,1026930676404789272),(1269,977365238222061640),(1270,977365238222078024),(1273,3416405),(1279,127008023060646),(1280,3514721),(1284,1040450275608436886),(1294,2039860),(1303,972895730502123655),(1304,3088693),(1306,544965795038658580),(1310,972890232944377992),(1312,3416373),(1313,69820152100728444130148407),(1320,981897982156128310),(1323,8486074297586368815133),(1325,8120664112),(1328,193520556818509),(1332,138554573095033),(1337,999920078253432979),(1338,1441249196060934199),(1343,8892371088852520714312),(1348,1396185707164614694),(1350,65288783381671362859958405),(1352,175930383663135),(1353,3137847),(1360,175930383720496),(1361,1396149973036736550),(1367,1396185707164639270),(1368,127007083389063),(1383,1134976933206614041),(1385,1261030437330010129),(1386,21476286526),(1388,132506655056079),(1390,127008022913159),(1391,11363577184513824161817),(1400,13909417040410885677094),(1403,1585320401457291293),(1409,972895730301067411),(1429,212945636025492529259076435972),(1445,126457259958313),(1449,1026938376207409238),(1455,8892344072204908544136),(1458,8120680496),(1462,131954818097193),(1468,109963377180735),(1470,138553767559289),(1474,1720444882952609847),(1479,123314603042287727034376258),(1483,1396149973036507155),(1485,1585336894333083733),(1496,8449581677641454919816),(1502,1720444882952527919),(1503,1135025315879510148),(1506,66522131365896),(1508,1720444884026351671),(1510,130857387614409),(1512,21476384830),(1513,14094897809210108289103),(1514,175925014814737),(1518,1040449725718405270),(1526,1035953270835585078),(1537,1040453574143418569),(1539,4685743240939995267092),(1543,122408425186410819356295234),(1544,119688342092277903713206338),(1545,14942245541958624911366),(1551,68916741666347340694356100),(1561,66526963810396),(1565,1396172513025081391),(1571,1040455223477985487),(1572,1013430327178879126),(1585,972895730301067417),(1599,1819512527668027438),(1605,138553901129769),(1606,138553766912041),(1609,138553902006393),(1610,544969643463712790),(1611,1387141674270367764),(1612,1139534415481462938),(1618,1035937877672796214),(1623,77380144799411771899830473),(1630,3539065),(1633,1387155418031472669),(1649,115460939060763134205345854),(1652,1396185707164639254),(1654,7969961826475842797703),(1660,66522131382280),(1664,1441221703773904944),(1665,1261055726500126740),(1667,9445872508952139899081),(1678,8892344072204908527752),(1690,8302025743848535490655),(1692,999917878961954963),(1694,66522131382292),(1698,1261030437329993745),(1704,11363649242107862130708),(1740,15089819494548301324294),(1757,6247705145132758223095811149037572),(1758,762659319474213650280250245124),(1770,76473450434699700238286993),(1828,12544240880419606929428),(1832,1080989269927862368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2707819 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x212a01bc4150121 0x2582036c83900be 0x11a063c94100be 0x13ac0c64047813a) (w 0x30ec17e409d8936 0x17c4c440cb856e 0x17c48940dd928e 0x110c47240e191e2)) (q (w 0x1c2c9802a81cb 0xc7435e8d008057 0x1c26e89e881cf 0x206a015c02b076e) (w 0x2aba075c9790246 0x191a07ac33b0b9e 0x1b207bc88306c2 0x3f63d687310546))) (q (q (w 0x40e4b7805f1285 0x3d2082c287107d 0x17b407f410d85ca 0x44634483291a0e) (w 0x4564a5805f1321 0x1b24028818b11d9 0x23a447883a51606 0x18fc12788fd0702)) (q (w 0x33c1124051800e 0x3b459582bb0596 0x41407541198086 0x19040158051015e) (w 0xacc4694105800e 0x18418d8028823b 0x19043d089cd0f5a 0x18cc4244029800e)))) (q (q (q (w 0xd9408c815880c3 0x49641b811981de 0x144143802900c2 0x1eb435786d30056) (w 0x1c32087a313e6 0x54c1a781588053 0x24740778465006a 0x18cc3188835122e)) (q (w 0x1b4c39880511252 0x1e8c4f987ad0d5e 0x235a030c0070c82 0x17c00c849d032e) (w 0x13ec6714127874a 0xcec557849903d6 0x1e844e687ad0e3a 0x1b9c097835c825b))) (q (q (w 0x1ec0878dbd053e 0x56435b804301da 0x1b4c398877d02a6 0x119407787a313e6) (w 0x1c32087ad0d5e 0x17fc2cc8127023a 0x1c32083a5025a 0x235c08d80d280f7)) (q (w 0x64601849d024e 0x6f2069c3a517ba 0x2ee42289390176 0x220c1898111002d) (w 0x46e49788130223 0x4464a981111031 0x2cac16580cf1c91 0x54c0ac8043069e))))) (q (q (q (q (w 0xd601a846501de 0x2ec08d86310222 0x1c069802b00a2 0x2bc096807b00c6) (w 0x4140148061074a 0x1b4c398802b00a2 0x1e8c4f987ad0d5e 0x273404680070c82)) (q (w 0x1c02f86410f42 0xcdc41686b48053 0x48408b805d02b2 0xd9445e80ef08ca) (w 0x1c7436986af127e 0x19043d686330e62 0x17c06e802b00a2 0xacc062405d800e))) (q (q (w 0x24ac1d2804500ba 0xa406c802b00be 0xcec0864029800e 0x250a02ec465128e) (w 0x24b402e8631006a 0x1abc4f989cd0c66 0x1e84398871d0da6 0x14432087ad0f46)) (q (w 0x253c003802b128e 0x3f432040358052 0x1761e6895080a3 0x1c014894f006a) (w 0xd656780068053 0x18600381c904d5 0x222c28382570091 0x26cc002898f1092)))) (q (q (q (w 0x19043d58a010f42 0x1c12e81c9015e 0x29cc55880a08093 0x9c401680170a42) (w 0xa744248d0301b6 0xa0402486dd09da 0x20403080e503fe 0x1b4c01a8997015e)) (q (w 0x1e432083b90f5a 0x9740e486390776 0x1c015802908fa 0x28d41288c968053) (w 0x3bc28a402d800e 0x1abc3ec8378806b 0xd4024c6410f5a 0x14a03cc00712f2))) (q (q (w 0x19043d68731063a 0xa4003805f1256 0x4b404d40538056 0x1eb4357802d01de) (w 0xe94003805f0c82 0xb6029802900f2 0x6fc02a8049000d 0x1eb43988633063a)) (q (w 0x1ee00380290c82 0x12740c5808b0851 0x3bc024408197ba 0x1ec0628081127e) (w 0x17c23e8053005a 0xb60148079000e 0x19043d6871d0aad 0x126003847d008a)))))) (q (q (q (q (q (w 0x1c03c802d00c6 0x186c320402d8052 0x174020831d000e 0xb41dd80290082) (w 0x1844a74029800e 0x14c01880e480a7 0x1c01683bb0052 0x1eb40e780908053)) (q (w 0x36401a8641146a 0x93c003847d12e2 0x1abc01b402d85a6 0x32f4169824f056e) (w 0x1c02f89211256 0x4b2018c02b0052 0x1c01bc641074a 0xb60188029005a))) (q (q (w 0x11f401680dd00a1 0x33c0ed402d800e 0x10c09c814b0576 0x2f1449986a30e76) (w 0x18cc23380711a7a 0xd405780eb050e 0x16a4014802b11fa 0x1b4c398847d005a)) (q (w 0x1e8c4f987ad0d5e 0x852018c0070c82 0x18c43da40358096 0x712025c029000e) (w 0x150c530853f0486 0x2d943cc864b0cbe 0x33c6a8821305e2 0x10c34b82bb0596)))) (q (q (q (w 0x1abc3d08d3d178a 0x1eac50087a313e6 0xcd43698071015e 0x1cc423387430e76) (w 0x15400386410f5a 0x11f42d4802b050e 0xb401486330132 0x1c32087a313e6)) (q (w 0x375414d893880a3 0x128442b81b31522 0x204c49787d1106e 0x1562d3800680a7) (w 0x6c1f380b90ab5 0x207c25c868916be 0x1f2c250845b00aa 0x1aa030c3a5102e))) (q (q (w 0x1a240bd406b938a 0x2114250888306c2 0x154035883b0f9a 0x3514353805300c2) (w 0x16a405786af0e62 0x1e8c4f9809908fa 0x19043d686d30c66 0xd434b4055800e)) (q (w 0x1d414c89e302ae 0x15407780df00a6 0x18cc04c80af00a2 0x1bd44f980310096) (w 0x1eb43d187310da6 0x11f42d480290c82 0x40a016c007005a 0x1c23e85a10c62))))) (q (q (q (q (w 0x296a016c029005a 0xa4003831d0526 0x10bc042402d805a 0x2124569853b0fbe) (w 0x12740898bbf12be 0x1b4c1d28bdd0032 0x19043d58a010f5a 0x2394003847d008a)) (q (w 0x1ac42440318092 0x3bc01ac465039a 0x1b4c3578031127a 0x11432087ad0e62) (w 0x24a4487898512f2 0x1c015847d005a 0x1ac41c402d8052 0x24b40778465039a))) (q (q (w 0x1cc436986af0c66 0x23c401486410f5a 0xb41dd8041128e 0x10402e4031800e) (w 0xb41dd8031000e 0xa431b8c8c8063 0x1c01680310772 0xb612e85a88053)) (q (w 0x39c1ac831b0195 0x93c0b3833b19d2 0x27c053403185a6 0x22f4127803101ba) (w 0x1b4c38e873105a6 0x1e844e687ad0d5e 0x1c02f847d0c82 0x26434081248083)))) (q (q (q (w 0x1eb435786d30c66 0x11f432087a313e6 0xac0148041005a 0x81c08c4049800e) (w 0x24fc077836502b2 0xb402480e10c66 0xac23e805f0082 0x1eb435786d30e62)) (q (w 0xa432087a313e6 0x22f40184041800e 0x1b4c38e873110e6 0x1e844e687ad0d5e) (w 0x2462018c0070c82 0x1a04263404982aa 0x1e8c4f980990097 0x1c31980518c82))) (q (q (w 0xa4018802d0082 0x14e12e89468063 0xc431980250e19 0xa2018c0070082) (w 0xc600380310b2a 0x3bc0878dbb15bd 0x52c06781ba8083 0x1b9c37586950e76)) (q (w 0x24ba020c0ef0082 0x18cc37940558e7e 0x17601480070b0e 0x56407680430081) (w 0x2472020c0ef02a6 0x27cc02040438c62 0x1eb43d186d30d5e 0x161c015805d0c82))))))) (q (q (q (q (q (q (w 0x23b202ec029000e 0x1b2447a88f10032 0x18600381c911d2 0xc4030859500b9) (w 0xc601580070052 0x4a020c5870081 0x4e0188007130a 0x257c494801900c9)) (q (w 0x4c015893d000e 0x243c02040138062 0x27cc3d686af0da6 0xd400386410f46) (w 0x1eb439886d30d5e 0x1c00980ef0c82 0x2614487802b0052 0x88401240138062))) (q (q (w 0xc4009856d132e 0x24aa009c0070052 0x2052014c91900be 0x24fa018c82500be) (w 0x6441b4035804a 0x17623480d08083 0x24fa030c5a1000d 0x13ec01f4065800a)) (q (w 0x6420d81b706ae 0x1f8c1a0802b0fde 0x4c003805f100a 0xf4c1948016807f) (w 0x1a2430484f301fe 0x1f8418f803e80d7 0xa2c15282af00d6 0x1fbc250868901c6)))) (q (q (q (w 0xfe00988030056 0x1a02035c4d508f1 0x20143fd80718382 0xfc3fa800700be) (w 0x1fcc3ff87e30026 0x311c1b6403f8026 0xfc2ff800700be 0x1fcc01587ef0942)) (q (w 0x17fc00386a90026 0x1faa03ac013007e 0x1fbc3f983a50566 0x2a8a03cc02b0026) (w 0x175c0f583211526 0x1e41a48bcd13fe 0x1d43fa802b0fde 0x1fcc02f88050fc6))) (q (q (w 0x1c3548013000e 0xfe009803f0bfe 0xfc03ac0050c2d 0x4d4265403f8026) (w 0x1fbc01f80610fee 0x1ffc00380130056 0x1fd401f85a70026 0xfa030c0070026)) (q (w 0x1c030804f06fe 0x4c3fa802b0fde 0x17c03b88048057 0x1fcc00980070056) (w 0x4e00980750026 0x1e6c0ad8a7f0611 0xf8427e82eb1296 0x7fc17a83b70126))))) (q (q (q (q (w 0x1c23d8b528057 0x12c4015403f8026 0x16ca015c013007e 0xac4aa89450032) (w 0xf468e402b800e 0xbac359894b0f36 0x24c1f0820513da 0xbd40ff803f076e)) (q (w 0x1c841d7403d8026 0x252c060879b027e 0xacc23d84250d66 0x138201fc0130ba2) (w 0x1a2422c804d0b92 0x16cc4ba81430626 0x941dd897912aa 0x4c003802b007a))) (q (q (w 0xac01f83b08057 0x1a7c1f089428057 0x16642ff80131212 0x9fc113403d800e) (w 0x246431b8093004a 0x1744159847b084a 0x4c17a800703fe 0x1341b08bb0807f)) (q (w 0x4ac0a180931892 0xf401f8955128a 0xac2ff85a513da 0x253a015c013000e) (w 0x102201ec6b30326 0x19043d68a090e3a 0x24c01e8039018e 0x1c00983b713da)))) (q (q (q (w 0x641ce8c1e8073 0x252c4ad83a51106 0xedc04989ed0072 0xa2c0f740398026) (w 0x172405884fb0c26 0x6c00b818d08a6 0x1a24304833b0922 0x21e400984a516fa)) (q (w 0x17c47f802b1222 0x19dc003803916a6 0x301a00dc0070072 0x38c079831f0516) (w 0x644998c9301d6 0x25142d9897511b6 0x1c00d895501b2 0xf44a5401b8056))) (q (q (w 0x114c69a40398026 0xb842eb80170cce 0x208c2be8c490362 0x33a466181eb0226) (w 0x1abc4e683ad155e 0x1eb43d0812d0e3a 0x24f419d82b70c82 0x18dc318804511ca)) (q (w 0x4c252800715b2 0x15f42eb8bc8807f 0x2abc36581eb0a92 0x1c7435789cd01ce) (w 0xcec3d687a10e62 0x25f408a88e10c82 0xfe003805f007e 0xe401f863112bd)))))) (q (q (q (q (q (w 0x3aa00dc01b0056 0x1c00d80d914ae 0x250c04980f68037 0x17fc00989091ca2) (w 0x3d201cc0070b32 0x273414886011792 0x1c2c40e8c07136a 0xfe37080f3063e)) (q (w 0x6c01c8631129d 0x4c100836a809f 0xe402780070b4a 0xfc07540398036) (w 0xac46d80d912e2 0x16644b186371266 0x6e01c80070036 0xca4058831914e9))) (q (q (w 0x1e6c0438a8c8057 0xe600982f5012e 0xfe003863300c5 0x21c41b87510731) (w 0x1d3c17a80c10eee 0x1b74019847d007e 0x13e003801b0026 0x13c00d86330439)) (q (w 0x1861c483b8809f 0x13c32e801b08fa 0x18cc2ff8a68809f 0x5c1d480a280c7) (w 0x24c5af83a70746 0x4c0198035095e 0xd43198b7d000e 0x1b7402780070066)))) (q (q (q (w 0xd4319898f0036 0x6c36e8033009e 0x18c01a4075800e 0x13c03a80070066) (w 0xd631b801b0dba 0x4c0d8802707dd 0x9e003803308fa 0x1c01a802500c1)) (q (w 0x11f41dd801b08fa 0x18cc11940358036 0x1c2b680350c82 0x1474036404f807e) (w 0x19043d687310e3a 0x15b402780dd00c3 0xb22027c007007e 0x4c0a782c70192))) (q (q (w 0x21d424f849480c7 0x3d4137866709f6 0x1b2c0b380630636 0x273434c80e71512) (w 0x44c398871d0d5e 0x190464a87ad0f42 0x11bc2b680350026 0xcec32e8007056e)) (q (w 0xcec521804f007e 0x1c2b68035009e 0x2dc4a1403f807e 0x1a9c07a8631068e) (w 0xac4365807d0462 0x1c3419d868101ce 0x7041dc804900a6 0x1e840128013029e))))) (q (q (q (q (w 0x1eb4357871d0e62 0x14dc32087a313e6 0x1c01f856d006a 0x72c56a8182809f) (w 0xac40f5892d097a 0x1c3428e833b1512 0x13c04983b900a6 0x19043d687310e3a)) (q (w 0x15b401a8013029e 0x1c15b803f004a 0x944c48060809f 0x15b401f804f08fa) (w 0xdc0664061800e 0x15b401a803f009e 0x12a01bc061000e 0x51449f402d805a))) (q (q (w 0x13e003803f004a 0x13c016803f0771 0xdc009814f0382 0x1c01f856d006a) (w 0xf8405e80c4805b 0xb423e80cd0b52 0x15b401a803f006e 0x884016c013000e)) (q (w 0x12201ac0070c66 0xd400383bb0b26 0x240324037805a 0xfe003802d006a) (w 0x273433389a50ae9 0x19043d08af11366 0x12619d80070a0a 0x116468e89230a21)))) (q (q (q (w 0x9c2c689390d12 0x394024843713d6 0xb41dc83bb000a 0x24c1db8035000e) (w 0x9e01f8013006e 0xee40298051007d 0x131a01bc007006a 0x245c32087a10e2a)) (q (w 0x1401683bb007e 0x12600380350772 0x36c390877702d9 0x163413a835b04da) (w 0xc7c1a085190b0e 0x12d406183ef098e 0xdc21b80490126 0x1c1dc83bb000a))) (q (q (w 0x9c17a8035005a 0xf2013c03f0026 0x53c0e080010096 0x24b4016800912a2) (w 0xd41dc8027128e 0x1c2000c013000e 0x3e40bf4009829e 0x116414783510a22)) (q (w 0x4c411898f0362 0x9e00080070c7e 0x24bc40986f71271 0x60c14586b0806f) (w 0x1a0405f8640807b 0x11f4009814f0382 0xa01fc0070002 0x1c744e681f302ce)))))))) (q (q (q (q (q (q (q (w 0x19043d687a10f52 0x53c2c38035106e 0xcec15b80070026 0x20fc000847d007e) (w 0x157a001c02d007e 0x4f42774037806e 0x257c6498161004e 0x164c4f6858d005a)) (q (w 0x423e80070036 0x18c443840278026 0xf62024c007005a 0x18fc00983510782) (w 0x1afc02e404b800e 0x31fc05486fb0d42 0x2f540df81a70636 0x39c64c87db02e6))) (q (q (w 0x1b8c39380110106 0x341c281e51482 0x1c5c38d89b5003e 0x4f40ae8ce90142) (w 0x1a7c399804b0226 0x1bdc38f80ab12fa 0x53c0e084f30362 0x1c000802d0026)) (q (w 0x1442006c33b056e 0x116427286090216 0x3440f88190d12 0xd401b80270092) (w 0x27b42c685870126 0x11f4003801b0b26 0x3600980030002 0x161c00680431251)))) (q (q (q (w 0x11f4001801b0b26 0x1c44680070002 0x201c37b8844801b 0x6c2c680271076) (w 0x4c000847d000e 0x441b585b28023 0x11f400d8593005a 0x1b82008c0070002)) (q (w 0xb402a86411462 0x38c422401f800e 0x1040798c070516 0x6c2c68849003e) (w 0xc7c003800108fa 0x164c0068011106a 0x11f400380030036 0x70405a40038002))) (q (q (w 0x4c00388dd029e 0x235c46f8608801b 0x13940568a51001a 0x267c2c684a90126) (w 0x236c4728ca517da 0xb400980070006 0x18c402240038002 0x1be4003800108fa)) (q (w 0x402f802d0006 0x5fc6314003800e 0x24c0b680f90202 0x360a182f50952) (w 0xb406687190029 0xc0a182f5000e 0xe2008c0010026 0x164c4f6891b0362))))) (q (q (q (q (w 0x1c00680110036 0xc000847d0026 0x4240be80a4801b 0x26ac157845d07ca) (w 0xb4056805b0372 0xbac27c800d000e 0x4c0a182f50126 0x4a400ac0030002)) (q (w 0xb40038011007e 0x246c00a895a803f 0x205c2c9858d111a 0x11f4003801f0036) (w 0x34e200ac00d0002 0x1a7c3b486130a9a 0x27541be803b080e 0x5b451e83df03f2))) (q (q (w 0x1c641b084f905d6 0x17c0168093009a 0x4c0a18c4905ea 0x14dc00d85870006) (w 0x6e003800108fa 0x6b400fc88d000d 0x1c00a801b085a 0x4c00182d3005a)) (q (w 0xf2200ac00d0002 0x127c25480730022 0xb40098007094a 0x1aa008c00108fa) (w 0x5b449f896101b6 0x24c007801b063e 0x4400a81ab0062 0x17c23e814f001a)))) (q (q (q (w 0x50c17a82d3000e 0x600080130006 0x17c2001c0090025 0x18fc009868d01aa) (w 0xb842ad8001000e 0x17f402683610386 0x405080951606 0x5a4624800700be)) (q (w 0x260098143094a 0x16403f80570769 0x360008013000e 0xa446883ad0259) (w 0x4c25486411696 0x1c00085ab08fa 0x25ec4b88680801f 0x28ba008c955107e))) (q (q (w 0x2d2a00ac0130282 0x1c0008015101a 0x3e00780130282 0x560008c8b000d) (w 0x4c0a781c10021 0x1a0441e4011800e 0xe14081896512a6 0x70400883a507b6)) (q (w 0x17c23e8013029e 0x400385950b42 0x246c3ae80288037 0x53c0e0801b004f) (w 0x42d5847d0026 0x13bc4ba401b800e 0x169c00981510f9e 0xb600080070b2a)))))) (q (q (q (q (q (w 0xb44688b790041 0x4f4050801b0362 0x4c0b8816d0226 0x18fc106800f0b56) (w 0x42010c001000e 0x4c04480a10386 0x4003859500be 0x4c0a781c1004e)) (q (w 0x400385ab08fa 0xa6416e8550805b 0x1f5c49980150682 0x70c41f897b11b6) (w 0x6404780890142 0x1c2ca805f0026 0x66007802d0002 0x64018c36b0f69))) (q (q (w 0x400385ab0042 0x2240e180a08033 0x6c1eb80268043 0x53c0e0802d0022) (w 0x16542d5805f08fa 0x4c0008007001e 0x9e0a883d68037 0x48c40d834103d9)) (q (w 0x20fc4bd88db002a 0x5600080070b2a 0xc4010c021004d 0x4c00d8537002a) (w 0x1c00785ab00be 0x3e00c80db0002 0x12f438e8211155d 0x248448b87ad050e)))) (q (q (q (w 0x27b4320802911a2 0x704007849f0952 0x16ac23e8013029e 0x42007c0070002) (w 0x282400080070b2a 0x33b2008c00700be 0x3544ba400d801a 0x13400680210f9e)) (q (w 0x1c2ca85a700be 0x4400981430002 0xa2006c0130286 0xe003847d0006) (w 0x13c40a480470011 0x7c40881b1116e 0x18c431b801708a6 0x20d4001891b1892))) (q (q (w 0xb4c2d480130286 0x2b6423e85ab0052 0x2d2c3da8add16da 0x3c0008007001a) (w 0x27b43ad80288007 0xb4c2d480030952 0x4c0a781c1001e 0x1c00085ab08fa)) (q (w 0x12a40a084968007 0xc0e34009874a 0xc31b844a801b 0xb0c00080070b42) (w 0x3e00080070b42 0x112c1dc400d801a 0x3c00085a1001a 0x136c000c003000e))))) (q (q (q (q (w 0x1e0008a1c8007 0x17ba006c0010be9 0x1764150400f8002 0x1c2420e81f700de) (w 0x303c3f686f10d36 0x2f244308bd31822 0x134c11a830d170a 0xa82008c0010496)) (q (w 0x36646098b8f0e12 0x151428483670166 0x92c09080111866 0xd645cb80e901e2) (w 0x59c5508b9b0046 0x1b4c38e87310676 0x27343d189f30f5a 0x19043d58a010f42))) (q (q (w 0x4e00082d08023 0x41a00ac00101f5 0x42fc40198002 0x7e00085fa8037) (w 0x121a010c0010469 0x400e40238002 0x9e00082fa803b 0x782014c0010959)) (q (w 0x4177402d8002 0xc600789928003 0x8201ac11f1325 0x86286834515ee) (w 0xc49a87611275 0x23b43404037849e 0xb4c2d48003106e 0x24ba01bc0370302)))) (q (q (q (w 0x250201bc0370006 0x2f44009403981ae 0xe9401385f70e7a 0x168425480930012) (w 0x1f8c41e89051356 0x1cc4237833b001a 0x27340b386810f5a 0x93c01b86410f42)) (q (w 0x27340b38681105e 0x2612786410f42 0x5400c817f0e79 0x34254809302da) (w 0xb40f5803c8027 0x4c08984bf05b6 0x168448d80270126 0x1fd44a9846f0b3e))) (q (q (w 0x1eb438e87310676 0x2400688d70c82 0x444174009806e 0x59c12782870046) (w 0x3432087a1139a 0x2432087ad0492 0x3c00e4009806e 0x2600480308023)) (q (w 0x6fc5de824b0041 0x1eb439880291522 0x1eac50087a1139a 0x143401440138c82) (w 0xdc16985a90026 0x3c4af40098012 0xe2004c0310012 0x24478894d128e))))))) (q (q (q (q (w 0xb43bb4009800e 0x24002801e8027 0x11640178cae8013 0x3404e86890942) (w 0x34007896c802b 0x5e01580168033 0x1e844e6808d02bd 0x54034401d8cba)) (q (w 0x147c00b8848802b 0x1cc40a780150a46 0x1e844e6808d0f5a 0x4400e865d0012) (w 0x4400c801d1206 0x7fc64940158c82 0x3c00688e50016 0x2e00a80190b42))) (q (q (w 0x1eb439882a3098d 0x444a786330c82 0xe6200ac00b128e 0x33e45b280670516) (w 0xb9c19782eb0226 0x16844a2800103fe 0x235400c80110b0e 0x29a2000c00b002a)) (q (w 0x6c0068001001e 0xcc01386168003 0xee2005c0010012 0x1c9c0a683910056) (w 0x116404988b507be 0xb4c0018915106e 0x34004803308fa 0xbac00982048023)))) (q (q (q (w 0x2454209874f03fe 0x11f429b80110006 0x27ac00680090066 0x3600480330a6e) (w 0x167c00680330c2d 0x64004800b0b0e 0x14000400b8002 0x1600580031276)) (q (w 0x4381861f1091 0x642d0801b000a 0x24e2002c0070036 0x244c680330006) (w 0x600380050002 0x600085990031 0x14dc000800f0069 0xc01240018012))) (q (w 0x400789968007 0x1b0006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h62 h64 h79 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2707819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3937,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u101 Z1933 101),(R u52 Z2866 52)⟩,⟨⟨Z177,Z4010,Z177,Z177⟩,(R u85 Z1166 85),(R (R Z2191 u44 44) u59 59),Z3296⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,(R Z1442 u96 96),Z2386,Z3525⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,Z1752,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3958,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1037 u116 116),(R u101 Z1988 101),(R u57 Z2924 57)⟩,⟨⟨Z291,Z4027,Z291,Z291⟩,Z1205,Z2254,Z3325⟩,⟨⟨Z520,Z4108,Z520,Z520⟩,(R Z1525 u62 62),Z2411,Z3596⟩,⟨Z736,Z1796,(R u52 Z2662 52),Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3975 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1068 85),Z2031,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,Z1288,Z2276,Z3422⟩,⟨⟨Z547,Z4124,Z547,Z547⟩,(R u32 Z1563 32),(R (R Z2459 u16 16) u64 64),Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u52 Z1828 52),(R Z2777 u62 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2058,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z463,Z4061,Z463,Z463⟩,Z1375,Z2358,Z3460⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,Z1659,Z2541,Z3722⟩,⟨Z923,(R u37 Z1874 37),Z2823,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,(R u101 Z1938 101),Z2888⟩,⟨⟨Z182,(R Z4014 u62 62),Z182,Z182⟩,(R u85 Z1171 85),(R Z2196 u59 59),Z3304⟩,⟨⟨Z500,Z4096,Z500,Z500⟩,(R u21 Z1452 21),Z2390,Z3550⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,Z1758,(R u52 Z2650 52),Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3962 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u116 116),(R u101 Z1998 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z305,Z4031,Z305,Z305⟩,Z1220,Z2258,Z3331⟩,⟨⟨Z525,(R Z4112 u62 62),Z525,Z525⟩,Z1546,Z2420,Z3615⟩,⟨(R Z747 u16 16),Z1801,(R u52 Z2666 52),Z3862⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3979 u62 62) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1077 21),Z2045,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u1 Z408 1),(R Z4048 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3430⟩,⟨⟨(R Z559 u79 79),Z4128,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1572,Z2465,Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),Z1845,Z2793,Z3886⟩⟩,⟨⟨⟨Z146,Z3997,Z146,Z146⟩,(R u21 Z1133 21),(R u57 Z2074 57),Z3245⟩,⟨⟨Z472,Z4079,Z472,Z472⟩,(R (R Z1390 u89 89) u123 123),Z2366,Z3491⟩,⟨⟨Z613,Z4144,Z613,Z613⟩,(R u37 (R u1 Z1678 1) 37),Z2586,Z3747⟩,⟨Z934,(R u101 Z1891 101),Z2837,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u52 Z993 52),(R u37 Z1960 37),Z2901⟩,⟨⟨Z186,Z4018,Z186,Z186⟩,(R u32 Z1191 32),(R (R Z2217 u105 105) u123 123),(R Z3314 u96 96)⟩,⟨⟨Z510,(R Z4100 u62 62),Z510,Z510⟩,(R u85 Z1475 85),Z2395,Z3569⟩,⟨⟨(R Z697 u16 16),Z4164,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1763,(R u52 Z2654 52),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3967 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),Z2016,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z363,Z4036,Z363,Z363⟩,(R Z1229 u96 96),Z2264,Z3341⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,(R u32 Z1554 32),(R Z2432 u79 79),Z3619⟩,⟨Z816,Z1814,Z2700,Z3866⟩⟩,⟨⟨⟨Z113,Z3983,Z113,Z113⟩,(R u21 Z1081 21),Z2050,(R u122 Z3195 122)⟩,⟨⟨Z429,Z4053,Z429,Z429⟩,(R Z1335 u89 89),Z2330,Z3437⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4132,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R (R Z1600 u79 79) u96 96),Z2482,Z3708⟩,⟨Z898,Z1853,Z2802,Z3907⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,(R u21 Z1143 21),(R (R Z2138 u44 44) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,Z1423,Z2370,Z3501⟩,⟨⟨Z617,Z4148,Z617,Z617⟩,Z1723,(R u52 Z2601 52),Z3759⟩,⟨Z945,(R u101 Z1898 101),Z2841,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u37 Z1970 37),Z2909⟩,⟨⟨Z284,Z4023,Z284,Z284⟩,(R u32 Z1199 32),(R (R Z2222 u105 105) u123 123),Z3319⟩,⟨⟨Z516,Z4104,Z516,Z516⟩,Z1500,Z2401,Z3575⟩,⟨Z719,Z1774,(R u52 Z2658 52),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3971 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),Z2025,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z396,Z4040,Z396,Z396⟩,(R u57 Z1242 57),Z2269,Z3395⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,(R u32 Z1559 32),Z2437,Z3637⟩,⟨(R (R Z827 u79 79) u96 96),(R u52 Z1821 52),(R u37 (R u21 Z2720 21) 37),Z3871⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3989,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),Z2054,(R u122 Z3203 122)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4057,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1365 u28 28) u59 59),Z2347,Z3446⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4136,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2486,Z3716⟩,⟨Z906,(R Z1867 u116 116),Z2811,Z3913⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,(R u85 Z1156 85),(R (R Z2143 u44 44) u58 58),Z3291⟩,⟨⟨Z486,Z4087,Z486,Z486⟩,Z1430,Z2380,Z3519⟩,⟨⟨(R Z640 u5 5),(R Z4152 u62 62),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1735,Z2639,Z3764⟩,⟨Z967,(R u37 Z1907 37),Z2855,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3938 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,Z980,(R u101 Z1934 101),(R u52 Z2872 52)⟩,⟨⟨Z178,Z4011,Z178,Z178⟩,(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),Z3298⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,(R Z1443 u96 96),Z2387,Z3540⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4157,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1753,(R (R Z2645 u116 116) u123 123),Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3959 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1038 u116 116),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),Z4028,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,Z2255,Z3326⟩,⟨⟨Z521,Z4109,Z521,Z521⟩,Z1532,Z2413,Z3602⟩,⟨Z742,Z1797,(R u52 Z2663 52),Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3976 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1069 85),Z2034,(R u122 Z3090 122)⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1305,(R u37 Z2278 37),Z3424⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,Z1566,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u52 Z1830 52),Z2790,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),Z2060,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z465,Z4062,Z465,Z465⟩,Z1384,Z2359,Z3465⟩,⟨⟨Z601,Z4141,Z601,Z601⟩,(R u37 (R u1 Z1666 1) 37),(R u52 Z2554 52),Z3724⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2824,(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z988,(R u101 Z1941 101),Z2889⟩,⟨⟨Z183,Z4015,Z183,Z183⟩,Z1182,Z2201,Z3307⟩,⟨⟨Z503,Z4097,Z503,Z503⟩,(R u21 Z1455 21),Z2391,Z3563⟩,⟨⟨Z678,Z4161,Z678,Z678⟩,Z1759,(R u52 Z2651 52),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3963 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z308,(R Z4032 u62 62),Z308,Z308⟩,Z1221,Z2259,Z3333⟩,⟨⟨Z528,Z4113,Z528,Z528⟩,(R Z1547 u96 96),Z2425,Z3616⟩,⟨(R Z748 u16 16),Z1808,(R u52 Z2667 52),Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3980 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),Z2046,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z417 1),Z4049,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3432⟩,⟨⟨(R Z560 u79 79),Z4129,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1573,Z2470,Z3670⟩,⟨Z883,Z1846,Z2794,Z3896⟩⟩,⟨⟨⟨Z149,Z3998,Z149,Z149⟩,(R u21 Z1140 21),(R u57 Z2076 57),Z3246⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R (R Z1391 u89 89) u123 123),Z2367,Z3495⟩,⟨⟨Z614,Z4145,Z614,Z614⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2590 u113 113) u116 116),Z3752⟩,⟨Z936,(R u101 Z1894 101),Z2838,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u37 Z1961 37),(R Z2906 u116 116)⟩,⟨⟨Z187,Z4020,Z187,Z187⟩,(R u32 Z1193 32),(R Z2218 u105 105),(R Z3315 u96 96)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R u85 Z1481 85),Z2398,Z3570⟩,⟨⟨Z698,(R Z4165 u62 62),Z698,Z698⟩,Z1765,(R u52 Z2655 52),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3968 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1053 21),Z2019,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z372,Z4037,Z372,Z372⟩,(R Z1230 u96 96),Z2266,Z3345⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,(R u32 Z1556 32),(R Z2433 u79 79),Z3620⟩,⟨Z818,Z1815,(R u37 (R u21 Z2710 21) 37),Z3867⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),Z2051,(R u122 Z3196 122)⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2340,Z3439⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4133,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R (R Z1603 u79 79) u96 96),Z2483,Z3710⟩,⟨Z900,Z1857,Z2803,Z3908⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,Z1424,Z2371,Z3505⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,Z1726,(R u52 Z2604 52),Z3760⟩,⟨Z954,(R u101 (R Z1904 u69 69) 101),Z2849,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,(R u101 Z1985 101),(R Z2910 u116 116)⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,(R u32 Z1200 32),Z2250,Z3321⟩,⟨⟨Z517,Z4105,Z517,Z517⟩,(R u32 Z1501 32),Z2402,Z3578⟩,⟨Z721,Z1782,(R u52 Z2659 52),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3972 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z2026,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z399,Z4041,Z399,Z399⟩,(R u57 Z1245 57),Z2270,Z3403⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,(R u32 Z1560 32),(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨(R (R Z828 u79 79) u96 96),Z1822,(R u101 (R u85 Z2736 85) 101),Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z2055,(R Z3208 u125 125)⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,(R (R Z1366 u28 28) u59 59),(R Z2353 u62 62),Z3449⟩,⟨⟨Z592,Z4137,Z592,Z592⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2487,Z3718⟩,⟨Z920,(R Z1868 u116 116),Z2814,Z3914⟩⟩,⟨⟨⟨Z164,Z4007,Z164,Z164⟩,(R u85 Z1157 85),(R Z2165 u105 105),Z3292⟩,⟨⟨Z488,Z4088,Z488,Z488⟩,Z1434,Z2382,Z3521⟩,⟨⟨(R Z642 u5 5),Z4153,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1749,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3774⟩,⟨Z969,(R u37 Z1910 37),Z2856,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3939,(R u1 Z10 1),(R u1 Z10 1)⟩,Z982,(R u101 Z1936 101),Z2875⟩,⟨⟨Z180,Z4012,Z180,Z180⟩,(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),Z3301⟩,⟨⟨Z498,Z4094,Z498,Z498⟩,Z1447,Z2388,Z3545⟩,⟨⟨(R (R Z666 u69 69) u79 79),(R Z4158 u62 62),(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1754,(R u52 Z2648 52),Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3960,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u116 116),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1215,Z2256,Z3327⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,Z1536,Z2414,Z3613⟩,⟨Z743,Z1799,(R u52 Z2664 52),Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3977 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2042,(R u122 Z3091 122)⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,(R Z1309 u28 28),(R u37 Z2284 37),Z3427⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,Z1569,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),(R u52 Z1834 52),Z2791,Z3883⟩⟩,⟨⟨⟨Z139,Z3995,Z139,Z139⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z469,(R Z4063 u62 62),Z469,Z469⟩,(R Z1388 u89 89),Z2362,Z3467⟩,⟨⟨Z610,Z4142,Z610,Z610⟩,(R u37 (R u1 Z1672 1) 37),(R u52 Z2557 52),Z3742⟩,⟨Z925,(R u101 Z1889 101),Z2826,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,Z1957,Z2893⟩,⟨⟨Z184,Z4016,Z184,Z184⟩,(R u32 Z1187 32),Z2205,(R Z3312 u96 96)⟩,⟨⟨Z506,Z4098,Z506,Z506⟩,(R u21 Z1456 21),Z2392,Z3564⟩,⟨⟨Z681,Z4162,Z681,Z681⟩,Z1760,(R u52 Z2652 52),Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3964 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),Z2009,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4033,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1224,Z2260,Z3337⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,(R Z1548 u96 96),(R Z2430 u79 79),Z3617⟩,⟨(R Z749 u16 16),Z1811,(R u52 Z2669 52),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1079 21),Z2048,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z420 1),Z4051,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1313 u58 58),(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨⟨(R Z564 u79 79),Z4130,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1592,Z2471,Z3689⟩,⟨Z894,Z1848,Z2795,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z150,Z3999,Z150,Z150⟩,(R u21 Z1141 21),(R u57 Z2080 57),Z3257⟩,⟨⟨Z474,Z4081,Z474,Z474⟩,(R (R Z1393 u89 89) u123 123),Z2368,Z3498⟩,⟨⟨Z615,(R Z4146 u62 62),Z615,Z615⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3756⟩,⟨Z941,(R u101 Z1895 101),Z2839,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1010 u28 28),(R u37 Z1962 37),(R Z2907 u116 116)⟩,⟨⟨Z190,Z4021,Z190,Z190⟩,(R u32 Z1196 32),(R (R Z2219 u105 105) u123 123),Z3317⟩,⟨⟨Z513,Z4102,Z513,Z513⟩,(R u85 Z1487 85),Z2399,Z3572⟩,⟨⟨Z700,Z4166,Z700,Z700⟩,Z1770,(R u52 Z2656 52),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3969 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2020,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z377 u16 16),Z4038,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1232 u96 96),Z2267,Z3351⟩,⟨⟨Z533,Z4118,Z533,Z533⟩,(R u32 Z1557 32),(R Z2434 u79 79),Z3632⟩,⟨Z821,Z1817,(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),Z2052,(R u122 Z3201 122)⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u28 28) u59 59),Z2342,Z3441⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4134,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2484,Z3713⟩,⟨Z901,(R Z1865 u116 116),Z2804,Z3910⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,(R u21 Z1145 21),(R (R Z2141 u44 44) u58 58),(R Z3261 u125 125)⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,Z1428,Z2373,Z3515⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,Z1729,Z2613,Z3762⟩,⟨Z956,Z1905,Z2850,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1026,(R u101 Z1986 101),(R Z2911 u116 116)⟩,⟨⟨Z288,Z4025,Z288,Z288⟩,Z1201,Z2251,Z3322⟩,⟨⟨Z518,Z4106,Z518,Z518⟩,(R u32 Z1511 32),Z2406,Z3579⟩,⟨Z722,Z1785,(R u52 Z2660 52),Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3973 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),Z2028,(R u122 Z2998 122)⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,(R u57 Z1248 57),Z2272,Z3408⟩,⟨⟨Z542,(R Z4122 u62 62),Z542,Z542⟩,(R u32 Z1561 32),(R (R Z2457 u16 16) u44 44),Z3644⟩,⟨Z830,(R u52 Z1824 52),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),Z2056,Z3211⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,Z1372,(R Z2354 u62 62),Z3454⟩,⟨⟨Z594,Z4138,Z594,Z594⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z2490 57),Z3719⟩,⟨Z921,(R Z1869 u116 116),Z2815,Z3915⟩⟩,⟨⟨⟨Z175,Z4008,Z175,Z175⟩,(R u85 Z1158 85),Z2170,Z3293⟩,⟨⟨Z489,Z4089,Z489,Z489⟩,Z1436,Z2383,Z3522⟩,⟨⟨(R Z643 u5 5),Z4154,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1750,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3776⟩,⟨Z970,(R u37 Z1913 37),Z2858,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3940 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,Z983,(R u101 Z1937 101),(R Z2883 u64 64)⟩,⟨⟨Z181,(R Z4013 u62 62),Z181,Z181⟩,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3302⟩,⟨⟨Z499,Z4095,Z499,Z499⟩,(R u21 Z1449 21),Z2389,Z3546⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4159 u62 62),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1755,(R u52 Z2649 52),Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3961 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u116 116),(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,Z1218,Z2257,Z3328⟩,⟨⟨Z524,Z4111,Z524,Z524⟩,Z1543,Z2416,Z3614⟩,⟨(R Z745 u16 16),Z1800,(R u52 Z2665 52),Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3978 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,Z2043,Z3097⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),Z3428⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,Z1571,Z2463,Z3666⟩,⟨(R u85 (R u65 Z862 65) 85),(R u52 Z1837 52),Z2792,Z3885⟩⟩,⟨⟨⟨Z141,Z3996,Z141,Z141⟩,(R u21 Z1132 21),(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z471,Z4064,Z471,Z471⟩,(R (R Z1389 u89 89) u123 123),Z2365,Z3488⟩,⟨⟨Z612,Z4143,Z612,Z612⟩,(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3746⟩,⟨Z930,(R u101 Z1890 101),Z2829,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,(R u37 Z1959 37),Z2894⟩,⟨⟨Z185,Z4017,Z185,Z185⟩,(R u32 Z1190 32),Z2214,(R Z3313 u96 96)⟩,⟨⟨Z509,(R Z4099 u62 62),Z509,Z509⟩,Z1470,Z2394,Z3566⟩,⟨⟨(R Z694 u16 16),(R Z4163 u62 62),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1761,(R u52 Z2653 52),Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3965 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),Z2011,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4034,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1227,Z2262,Z3339⟩,⟨⟨Z530,Z4115,Z530,Z530⟩,Z1553,(R Z2431 u79 79),Z3618⟩,⟨Z814,Z1813,(R u52 Z2672 52),Z3865⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),Z2049,(R Z3129 u62 62)⟩,⟨⟨(R u1 Z421 1),Z4052,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3434⟩,⟨⟨Z565,(R Z4131 u62 62),Z565,Z565⟩,Z1597,Z2476,Z3707⟩,⟨Z897,Z1851,Z2796,Z3898⟩⟩,⟨⟨⟨Z152,Z4000,Z152,Z152⟩,(R u21 Z1142 21),Z2117,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z475,Z4082,Z475,Z475⟩,Z1422,Z2369,Z3500⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,Z1712,(R u52 Z2600 52),Z3758⟩,⟨Z944,(R u101 Z1896 101),Z2840,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1016,(R u37 Z1969 37),(R Z2908 u116 116)⟩,⟨⟨Z258,Z4022,Z258,Z258⟩,(R u32 Z1197 32),(R (R Z2220 u105 105) u123 123),Z3318⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,(R (R Z1496 u89 89) u125 125),Z2400,Z3574⟩,⟨⟨Z711,(R Z4167 u62 62),Z711,Z711⟩,Z1773,(R u52 Z2657 52),Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3970 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),Z2022,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z378 u16 16),Z4039,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u57 Z1239 57),Z2268,Z3357⟩,⟨⟨Z534,Z4119,Z534,Z534⟩,(R u32 Z1558 32),Z2435,Z3635⟩,⟨(R (R Z824 u79 79) u96 96),Z1818,(R u37 (R u21 Z2719 21) 37),Z3870⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z2053,(R u122 Z3202 122)⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u28 28) u59 59),Z2344,Z3445⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4135,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2485,Z3715⟩,⟨Z903,Z1866,Z2806,Z3911⟩⟩,⟨⟨⟨Z159,Z4004,Z159,Z159⟩,Z1154,(R Z2142 u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z481,Z4086,Z481,Z481⟩,Z1429,Z2375,Z3517⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,Z1732,(R Z2620 u59 59),Z3763⟩,⟨Z959,(R u37 Z1906 37),Z2853,Z3932⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,Z1036,(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,(R u32 Z1202 32),Z2253,Z3323⟩,⟨⟨Z519,Z4107,Z519,Z519⟩,(R u32 Z1512 32),Z2409,Z3591⟩,⟨Z723,Z1788,(R u52 Z2661 52),Z3854⟩⟩,⟨⟨⟨Z87,(R Z3974 u79 79),Z87,Z87⟩,(R u85 Z1066 85),Z2029,Z3052⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R u57 Z1251 57),Z2273,Z3412⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,(R u32 Z1562 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),Z1825,Z2753,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,Z2057,Z3227⟩,⟨⟨Z462,Z4060,Z462,Z462⟩,Z1373,Z2356,Z3456⟩,⟨⟨Z597,(R Z4139 u62 62),Z597,Z597⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2511,Z3721⟩,⟨Z922,(R Z1870 u116 116),Z2816,(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z176,Z4009,Z176,Z176⟩,(R u85 Z1159 85),Z2188,Z3295⟩,⟨⟨Z492,Z4090,Z492,Z492⟩,Z1440,Z2385,Z3524⟩,⟨⟨Z651,Z4155,Z651,Z651⟩,Z1751,(R (R Z2643 u113 113) u116 116),Z3787⟩,⟨Z971,(R u101 Z1932 101),Z2859,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
