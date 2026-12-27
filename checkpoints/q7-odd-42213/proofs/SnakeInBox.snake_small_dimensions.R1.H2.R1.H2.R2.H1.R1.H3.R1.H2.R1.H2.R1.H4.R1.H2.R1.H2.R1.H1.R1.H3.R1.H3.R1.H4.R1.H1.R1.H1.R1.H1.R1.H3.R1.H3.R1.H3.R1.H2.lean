import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 647245) (lf 132507192058063)) (node (node (lf 86321394720901) (lf 16912449571) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688745) (lf 1008921229322190992) (lf 2105595)) (node (node (lf 6641530511650192507012) (lf 16643981379) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288719529) (lf 53332690034775) (lf 3244315)) (node (lf 8117414155484147122316) (lf 12953510063) (lf 57731273498665) (lf 3293515))) (node (node (node (lf 10000343173) (lf 131951596797976) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123428) (lf 6241755205) (lf 132507057856721)) (node (node (lf 113811198713999) (lf 105565196386356) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 120960373522580) (lf 17248952545)) (node (node (lf 100615985488019) (lf 131956428636256) (lf 100615985488019) (lf 100615985488019)) (lf 4094124059) (lf 122609976598687) (lf 3408169)) (node (lf 106113677910173) (lf 175926223011888) (lf 8121032745) (lf 3514795))) (node (node (node (lf 10134560903) (lf 15771861020) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 5436465167) (lf 991287)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 136354475983000) (lf 3227907)) (node (node (lf 153933305774088) (lf 16643981419) (lf 153933305774088) (lf 153933305774088)) (lf 68723570860061) (lf 1053968771944571074) (lf 3473717)) (node (lf 29139809902597) (lf 1859779) (lf 1925227) (lf 3441009))) (node (node (node (lf 1677860873) (lf 15771877406) (lf 1677860873) (lf 1677860873)) (lf 3288719375) (lf 62128917192783) (lf 68726792364093)) (node (node (lf 29139004465157) (lf 131954281152576) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163571348) (lf 53332555702301) (lf 3326223)) (node (lf 981886983952629915) (lf 106115557138605) (lf 1062975421309026468) (lf 3227973)) (node (lf 810742502202318980) (lf 127008023109831) (lf 139104396091621) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1679555) (lf 16040911055)) (node (node (lf 112711552868493) (lf 11274838056) (lf 112711552868493) (lf 112711552868493)) (lf 62125695672361) (lf 1794259) (lf 16846282975)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297241) (lf 53332689936415) (lf 3522845)) (node (lf 10551960965571011592206) (lf 1581231) (lf 8121032807) (lf 3391835))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 14967038151) (lf 141304224751809)) (node (node (lf 118208171532423) (lf 15301697636) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 1843297) (lf 3522857)) (node (lf 88521223381137) (lf 175926223011888) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 14966989007) (lf 1684412238180040758)) (node (node (lf 14161191059) (lf 15772074038) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 6376087579) (lf 3318163)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 35738221912093) (lf 1603340847951945796) (lf 3506487)) (node (lf 55528894275589) (lf 11953940561512599404548) (lf 1958123) (lf 3539313))) (node (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 7584096337) (lf 1711436585126035516)) (node (node (lf 10537312403) (lf 14362894422) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 14832853149) (lf 3277077)) (node (lf 51131384569883) (lf 139101174472877) (lf 13208364209916567142438) (lf 3227975)) (node (lf 30239724216359) (lf 963883583311200390) (lf 139104396091565) (lf 3539325)))) (node (node (node (node (lf 106662426886276) (lf 10201096216) (lf 106662426886276) (lf 106662426886276)) (lf 10920940888539839889416) (lf 1794255) (lf 1974385)) (node (node (lf 918828892453707908) (lf 125355600674856) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446953) (lf 14698569875) (lf 140754267521246)) (node (node (lf 30238247673863) (lf 15772336214) (lf 30238247673863) (lf 30238247673863)) (lf 136902151184553) (lf 15101321435) (lf 3178789)) (node (lf 88521357615255) (lf 1532063) (lf 7584161893) (lf 3211615))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 14832738501) (lf 2056403)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 2040023) (lf 141303956250849)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2056379) (lf 193520556818512) (lf 3309867)) (node (lf 106113677861009) (lf 17248559281) (lf 132506789388457) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 105563719991326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 16040714439) (lf 140754200363192)) (node (node (lf 12013756563) (lf 12885450816) (lf 12013756563) (lf 12013756563)) (lf 169328817643540) (lf 14967070931) (lf 3449251)) (node (lf 87421711769747) (lf 68723570810909) (lf 130307497681093) (lf 3375425)) (node (lf 99517413531813) (lf 15369543813) (lf 68727060930661) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 1597475) (lf 92919001325701) (lf 92919001325701)) (lf 1433767) (lf 132506252353743) (lf 139105067180221)) (node (node (lf 10537345173) (lf 15302418532) (lf 10537345173) (lf 10537345173)) (lf 101717107859607) (lf 15101304989) (lf 3277079)) (node (lf 88521223397517) (lf 139100905971869) (lf 131407143297191) (lf 3424585)) (node (lf 56627600613383) (lf 5436399625) (lf 130307497500845) (lf 92368640737296)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 128104447402149) (lf 1053962173398220994) (lf 13577312605488510795824)) (node (node (lf 87420906365063) (lf 131952670539816) (lf 87420906365063) (lf 87420906365063)) (lf 91882494649641645491191824) (lf 14161584277) (lf 17249050817)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 9150418326558640242840) (lf 14967070935) (lf 3211559)) (node (lf 10671546511) (lf 1433759) (lf 7047258153) (lf 3408225))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 15906480269) (lf 1728691)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 16711868569) (lf 9482761497348356702400)) (node (node (lf 1261021641035644936) (lf 136354877866086) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738222026805) (lf 123709890896033) (lf 3326257)) (node (lf 319523) (lf 581699) (lf 1080992019110461608) (lf 3285391))) (node (node (node (lf 2751537159) (lf 123155906297886) (lf 2751537159) (lf 2751537159)) (lf 15906218125) (lf 8781650092566125265038) (lf 2056411)) (node (node (lf 29138736029715) (lf 125357211287616) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447589) (lf 68725987057755) (lf 3244301)) (node (lf 120407060603027) (lf 139101174472891) (lf 130307497435301) (lf 3506497)) (node (lf 125906229469349) (lf 6912860231) (lf 68726792429645) (lf 3506553))) (node (node (node (lf 756688309946753158) (lf 15435874339) (lf 756688309946753158) (lf 756688309946753158)) (lf 1958063) (lf 123709085556881) (lf 1153060609606779068)) (node (node (lf 99516339626117) (lf 1925187) (lf 99516339626117) (lf 99516339626117)) (lf 106115288719541) (lf 16980353181) (lf 3424537)) (node (lf 103914386137229) (lf 9298023808194401632412) (lf 1071984270166769830) (lf 3162443)) (node (lf 96218610196615) (lf 1477224662940811272) (lf 9298226494919463764140) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85772107743256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 745551) (lf 132507192058031)) (node (node (lf 95117487743109) (lf 98967321215016) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622097) (lf 1080987069898670224) (lf 17248936159)) (node (node (lf 1237015) (lf 16644595832) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 53332690034719) (lf 3277083)) (node (lf 8117414157133615890572) (lf 12953510047) (lf 66528037642343) (lf 3342667))) (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 7315497029) (lf 9445818464107210014928)) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 1761367) (lf 17248952513)) (node (node (lf 118208171532435) (lf 136354475212896) (lf 118208171532435) (lf 118208171532435)) (lf 172627352576026) (lf 14967038111) (lf 3424553)) (node (lf 123705863954589) (lf 21475369020) (lf 132506789404901) (lf 3539297))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 6375989319) (lf 843863)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 1794139) (lf 3252619)) (node (node (lf 6789122479188201341064) (lf 16644923512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 1876069) (lf 3506485)) (node (lf 55528894308389) (lf 1613893) (lf 893035) (lf 3457393))) (node (node (node (lf 2751602697) (lf 131951999451166) (lf 2751602697) (lf 2751602697)) (lf 7449485359) (lf 6510223437) (lf 208915598770268)) (node (node (lf 10182836931262867980292) (lf 136352327729216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 828761849185206420) (lf 68725987057693) (lf 3457297)) (node (lf 981886983952621714) (lf 106115557138589) (lf 1062977070777794724) (lf 3293509)) (node (lf 1026915284316102788) (lf 118211393151111) (lf 132507057823949) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 1794253) (lf 16040911023)) (node (node (lf 95118293049477) (lf 13087604776) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605713) (lf 1728659) (lf 2056431)) (node (node (lf 17044108140551) (lf 125358687682646) (lf 17044108140551) (lf 17044108140551)) (lf 106115288703145) (lf 52232909938719) (lf 3359007)) (node (lf 1288081172555055126) (lf 1581215) (lf 66527500754985) (lf 3277149))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 876589) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 10035389073414974177288) (lf 125356405981236) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 106114751766673) (lf 14430036119) (lf 141304224686305)) (node (node (lf 118209782210711) (lf 15772450916) (lf 118209782210711) (lf 118209782210711)) (lf 16845873339) (lf 53332690051153) (lf 3162411)) (node (lf 106113677893777) (lf 12953559217) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 16040730831) (lf 2039929)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1558297154291458074) (lf 3326211)) (node (node (lf 10404224882845128286226) (lf 138554572243056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311917) (lf 1603340847951945764) (lf 3522871)) (node (lf 88253503491431971867082756) (lf 15369609413) (lf 1925347) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 12080021539) (lf 92919001325703) (lf 92919001325703)) (lf 1450159) (lf 6510223377) (lf 1711436585126035516)) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (lf 170427993604118) (lf 139103053766813) (lf 3293461)) (node (lf 51131384569877) (lf 139101174472861) (lf 128108608413863) (lf 3293511)) (node (lf 56628003282983) (lf 1035941177349128326) (lf 132507057627309) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 10920940892388331929608) (lf 1925327) (lf 13577312605488510992464)) (node (node (lf 1171471) (lf 126455112319016) (lf 1171471) (lf 1171471)) (lf 62125695639569) (lf 1810643) (lf 17249050873)) (node (node (lf 47830433718279) (lf 131955757547606) (lf 47830433718279) (lf 47830433718279)) (lf 136901614182553) (lf 15101321431) (lf 3227941)) (node (lf 88521357615247) (lf 12282355871) (lf 62129454227497) (lf 3277151))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 15906480325) (lf 2056371)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 1761433) (lf 141303956250817)) (node (node (lf 1253401) (lf 15435915366) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 193520556802128) (lf 3326251)) (node (lf 8264866511433774596240) (lf 9445602263833815416992) (lf 136904835899561) (lf 3162479))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 13893165199) (lf 2072827)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328347742228) (lf 16846119067) (lf 3514795)) (node (lf 102815008792731) (lf 68723570745373) (lf 130307766132933) (lf 3408193)) (node (lf 95119098552453) (lf 1026932878448541828) (lf 62129722662989) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 14362001443) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 123709085573265) (lf 141304224653533)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 12282388631) (lf 139103322218653) (lf 3293463)) (node (lf 103914654638235) (lf 139100905906333) (lf 1071984270166999238) (lf 3457353)) (node (lf 88859811084653856798556166) (lf 5436383241) (lf 139104127393965) (lf 98965710602256)))) (node (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 113809185431687) (lf 136350717116456) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 1810629) (lf 17249018097)) (node (node (lf 100615985504407) (lf 126458870415456) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433495704) (lf 122610245099679) (lf 3227943)) (node (lf 8191075032088930599054) (lf 864793395251757214) (lf 8121098345) (lf 3440993))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 128655344124076) (lf 8707854109071898083468) (lf 137454121795762)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 2040033) (lf 3162371)) (node (node (lf 153933305790484) (lf 138553901154406) (lf 153933305790484) (lf 153933305790484)) (lf 35738222026781) (lf 15101206689) (lf 3375413)) (node (lf 1351717) (lf 1614019) (lf 1117020816129425576) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 125354929586206) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 1712209) (lf 2056379)) (node (node (lf 15944596496389) (lf 126456722931776) (lf 15944596496389) (lf 15944596496389)) (lf 103916265447573) (lf 53332555816989) (lf 3326221)) (node (lf 120409073885339) (lf 103916399665309) (lf 1062977070778040516) (lf 3522881)) (node (lf 125905424130181) (lf 6912925767) (lf 68726792429613) (lf 3539321))) (node (node (node (lf 756688309946753156) (lf 1925155) (lf 756688309946753156) (lf 756688309946753156)) (lf 16040452239) (lf 132505178579089) (lf 1139548160517701820)) (node (node (lf 10537312389) (lf 1597547) (lf 10537312389) (lf 10537312389)) (lf 101717107974313) (lf 139103053652125) (lf 3473689)) (node (lf 8117288054694580748428) (lf 12953542839) (lf 1071983720075411622) (lf 3195211)) (node (lf 127005338443943) (lf 1477237857080344584) (lf 1957999) (lf 9664552976))))) (node (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 12175328519692063703106) (lf 16175194319)) (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 1080987069898653840) (lf 2105583)) (node (node (lf 17044108140563) (lf 16912449603) (lf 17044108140563) (lf 17044108140563)) (lf 101717107875993) (lf 53332690001999) (lf 3293467)) (node (lf 1302559) (lf 1581239) (lf 7584161895) (lf 3391821))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 927837191354318991) (lf 13087703092) (lf 927837191354318991) (lf 927837191354318991)) (lf 106114751766697) (lf 52232641372183) (lf 141304224751857)) (node (node (lf 118209782145171) (lf 138553498501216) (lf 118209782145171) (lf 118209782145171)) (lf 1548475) (lf 14966972575) (lf 3457321)) (node (lf 106113677910161) (lf 175926223011888) (lf 136904835916005) (lf 3391845))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 7449862223) (lf 843831)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 6376104027) (lf 3260675)) (node (node (lf 1269787) (lf 16912449643) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 59930430971941) (lf 3522869)) (node (lf 55528088969221) (lf 6778626117) (lf 909419) (lf 3482023))) (node (node (node (lf 2751668233) (lf 136350046027806) (lf 2751668233) (lf 2751668233)) (lf 3154436111) (lf 7583965261) (lf 208915598770236)) (node (node (lf 99516071190675) (lf 138551351017536) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 12839492372788972978204) (lf 3178773)) (node (lf 1286173) (lf 139101174472885) (lf 1892455) (lf 3342661)) (node (lf 1026919682631049348) (lf 127007486173319) (lf 132507057823917) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (lf 57727649128457) (lf 1925325) (lf 131407143362735)) (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446957) (lf 14698602707) (lf 2056415)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184565) (lf 52232641437727) (lf 3490079)) (node (lf 1288081172555055118) (lf 12550856863) (lf 7047274537) (lf 3293533))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 10035389090457605750792) (lf 126455917625396) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607917) (lf 999917328870719638) (lf 141304224686273)) (node (node (lf 118209782145159) (lf 131956697071716) (lf 118209782145159) (lf 118209782145159)) (lf 1532083) (lf 1585320401457348688) (lf 3195179)) (node (lf 123705863938193) (lf 12953526449) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 14027448463) (lf 25233924200)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (lf 33538661720085) (lf 14967087323) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311901) (lf 1603338648727093284) (lf 3359035)) (node (lf 88255274378863047984037892) (lf 13758931077) (lf 2056427) (lf 3309943))) (node (node (node (lf 84122371432581) (lf 12214255651) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 7583965201) (lf 141304224768221)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 12416639143) (lf 15101305037) (lf 3326229)) (node (lf 10478164998020038606860) (lf 103915996946589) (lf 131407143526599) (lf 3342663)) (node (lf 30239321546759) (lf 5436399685) (lf 139104127590605) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331913224) (lf 1794243) (lf 13577312605488510992432)) (node (node (lf 17043571204103) (lf 11275165736) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446929) (lf 1728709) (lf 17249050865)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 7084382990303170461848) (lf 15101321423) (lf 3309861)) (node (lf 10805829787) (lf 1499311) (lf 8121032805) (lf 3318163))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 13758931085) (lf 1859795)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 16711950551) (lf 141303956119745)) (node (node (lf 13745439023113) (lf 15772467302) (lf 13745439023113) (lf 13745439023113)) (lf 16845856923) (lf 15101305041) (lf 3178801)) (node (lf 8265006124671624773784) (lf 1597507) (lf 136905372803241) (lf 3211631))) (node (node (node (lf 22541666164743) (lf 13087522846) (lf 22541666164743) (lf 22541666164743)) (lf 12684992653) (lf 16040845519) (lf 16980599003)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3547567)) (node (lf 120407194837147) (lf 106115557187765) (lf 130307766132901) (lf 3440961)) (node (lf 125905692598437) (lf 1630279) (lf 68727060930637) (lf 3449251))) (node (node (node (lf 684626317392527492) (lf 15033172003) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 132505178595473) (lf 1153060609606910172)) (node (node (lf 10268876933) (lf 15436636262) (lf 10268876933) (lf 10268876933)) (lf 12282290327) (lf 16980353229) (lf 3375385)) (node (lf 121506572230797) (lf 7084401006900703232156) (lf 1071984270166999206) (lf 3490121)) (node (lf 88859811120685952352403462) (lf 7047094281) (lf 8855504637150434525356) (lf 100065222246416)))) (node (node (node (node (lf 4630814725) (lf 10201423896) (lf 4630814725) (lf 4630814725)) (lf 101716705222821) (lf 5436448837) (lf 13577312604388730732592)) (node (node (lf 96217938927759) (lf 138549740404776) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 1810581) (lf 17249018081)) (node (node (lf 100615582834823) (lf 15033262176) (lf 100615582834823) (lf 100615582834823)) (lf 9150449853405299277976) (lf 14967070879) (lf 3309863)) (node (lf 88521357631641) (lf 1581121) (lf 66528037642281) (lf 3473761))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 1695823) (lf 991335)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 1843353) (lf 3187075)) (node (node (lf 1261021641035644936) (lf 16107044971) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311931) (lf 9445746397716005126304) (lf 3391797)) (node (lf 29140078370853) (lf 1630403) (lf 1117024664621465768) (lf 3342703))) (node (node (node (lf 1677795333) (lf 126454441230366) (lf 1677795333) (lf 1677795333)) (lf 1433647) (lf 6510223439) (lf 16846119099)) (node (node (lf 29139004497941) (lf 12885778496) (lf 29139004497941) (lf 29139004497941)) (lf 101716973625493) (lf 68725718605853) (lf 3211535)) (node (lf 102815008776339) (lf 139100906021045) (lf 1062977070778040484) (lf 3547567)) (node (lf 125906229502117) (lf 5839052807) (lf 110016382146554406048989228) (lf 3187075))) (node (node (node (lf 9887797121270329483268) (lf 16107044899) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 132506252353681) (lf 1153060608667254972)) (node (node (lf 12147990677) (lf 16107044931) (lf 12147990677) (lf 12147990677)) (lf 101717107974297) (lf 9298167940976811278492) (lf 3490073)) (node (lf 8117414157133615939732) (lf 12953542815) (lf 1908841) (lf 3244363)) (node (lf 100616656707719) (lf 1477237857751449608) (lf 13503516619794991923246) (lf 15771762704))))) (node (node (node (node (node (lf 1204357) (lf 10200834072) (lf 1204357) (lf 1204357)) (lf 819750800968704134) (lf 1695949) (lf 16175194287)) (node (node (lf 112710479126669) (lf 105564391079976) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605737) (lf 1761491) (lf 2105567)) (node (node (lf 30238247673875) (lf 16913031292) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297257) (lf 53332690001951) (lf 3326235)) (node (lf 1288046537603203086) (lf 12953444511) (lf 62129454243881) (lf 3359063))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 100344827939109294114897932) (lf 8892402629997261095088)) (node (node (lf 927837191354310790) (lf 117659824472116) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318390276241) (lf 1540282755446259734) (lf 141304224751841)) (node (node (lf 100615985488007) (lf 126459138850916) (lf 100615985488007) (lf 100615985488007)) (lf 12685107379) (lf 8265145767599913156766) (lf 3506473)) (node (lf 123705863954577) (lf 21475369008) (lf 128108608659625) (lf 3457381))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 14027448519) (lf 712759)) (node (node (lf 12013707411) (lf 12214689846) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 6241869851) (lf 3293443)) (node (node (lf 50029859676187) (lf 16913358972) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311925) (lf 59930162274341) (lf 3359031)) (node (lf 55528894341157) (lf 6778560517) (lf 1941739) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 138549069316126) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 62128917192781) (lf 208915598639164)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 16980353243) (lf 3195157)) (node (lf 15944730714125) (lf 106115557073053) (lf 61029808136231) (lf 3211591)) (node (lf 1368103) (lf 127008023044231) (lf 139104396091597) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 10920940892388331929636) (lf 1695939) (lf 8855513644349823500462)) (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 14430134419) (lf 1958111)) (node (node (lf 47830836387863) (lf 14362173526) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280873) (lf 12913148743045081579550) (lf 3522847)) (node (lf 1288081172555022350) (lf 1532087) (lf 66528037642341) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 14027432077) (lf 2056419)) (node (node (lf 114909770817679) (lf 12080472116) (lf 114909770817679) (lf 114909770817679)) (lf 132503030833297) (lf 1843415) (lf 141304224555201)) (node (node (lf 6715326495144419672198) (lf 136354743648356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1532059) (lf 193520556818524) (lf 3244331)) (node (lf 123708011454621) (lf 12953526433) (lf 136905372803301) (lf 3244397))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 14966972615) (lf 17249018041)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 169328817643556) (lf 16846135515) (lf 3416479)) (node (lf 10404369013426366930962) (lf 68723570810925) (lf 13134568226422339960868) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 125907840311429) (lf 1941613) (lf 3375481))) (node (node (node (lf 92918464454789) (lf 12885426211) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 62128917192721) (lf 139105067180253)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 12416639127) (lf 16980386013) (lf 3162391)) (node (lf 88521223397525) (lf 139100905971885) (lf 127008828350631) (lf 3408201)) (node (lf 56628540153895) (lf 4765294601) (lf 139104127590573) (lf 9663963152)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 101716168335525) (lf 1925339) (lf 111225344864161882050265136)) (node (node (lf 9961593105863934074886) (lf 15771959336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91882494582086001678942224) (lf 1728661) (lf 17249050849)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9150449853405433594008) (lf 15101321375) (lf 3326245)) (node (lf 10805829783) (lf 1499295) (lf 66527500738601) (lf 3375457))) (node (node (node (lf 1543626759) (lf 117658213859356) (lf 1543626759) (lf 1543626759)) (lf 1925295) (lf 15906611405) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 15101255833) (lf 141303419248833)) (node (node (lf 1261021641035644936) (lf 131956831289446) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 15101304993) (lf 3211569)) (node (lf 303139) (lf 565315) (lf 1117024664621465828) (lf 3260783))) (node (node (node (lf 1677795335) (lf 117658348077086) (lf 1677795335) (lf 1677795335)) (lf 15906349229) (lf 16040714383) (lf 16980598971)) (node (node (lf 15944596496403) (lf 123158187999296) (lf 15944596496403) (lf 15944596496403)) (lf 101716973740181) (lf 1810525) (lf 3383707)) (node (lf 102814874558611) (lf 106115557187741) (lf 128108474179749) (lf 3473729)) (node (lf 99517145063557) (lf 5839118407) (lf 68727060930605) (lf 3473785))) (node (node (node (lf 756688309476966532) (lf 15301640227) (lf 756688309476966532) (lf 756688309476966532)) (lf 1433743) (lf 132506252353741) (lf 1153060609606910140)) (node (node (lf 12147957909) (lf 876611) (lf 12147957909) (lf 12147957909)) (lf 828762948696850582) (lf 14832738461) (lf 3408153)) (node (lf 103914654638229) (lf 9298023808194401697964) (lf 1044962122311188646) (lf 3539273)) (node (lf 100617059377319) (lf 1477237857751449668) (lf 9298240007368015970476) (lf 117657408552976)))) (node (node (node (node (lf 9463472261) (lf 15771828248) (lf 9463472261) (lf 9463472261)) (lf 6789194545579406164104) (lf 6241787981) (lf 141303419363565)) (node (node (lf 113810124972175) (lf 100067638165556) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 1613973) (lf 17249018049)) (node (node (lf 118209782161559) (lf 15772418144) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 14967038159) (lf 3326247)) (node (lf 88521357631633) (lf 175926223011888) (lf 7584161833) (lf 3490145))) (node (node (node (lf 9597689991) (lf 10469859356) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 6376005711) (lf 991319)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 2039961) (lf 3195139)) (node (node (lf 153933305790472) (lf 16108052592) (lf 153933305790472) (lf 153933305790472)) (lf 68723570860085) (lf 15504023779) (lf 3424565)) (node (lf 55528357437477) (lf 1728707) (lf 1117024664621449384) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 10604077086) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 7583965263) (lf 2072701)) (node (node (lf 29138736029701) (lf 15772155968) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571364) (lf 68725987057741) (lf 3293455)) (node (lf 120409073901723) (lf 139100906021021) (lf 1044961022799544484) (lf 3178821)) (node (lf 125906229436549) (lf 98531217821735768159698950) (lf 110016824881924623630434348) (lf 3219847))) (node (node (node (lf 9887797121271134789636) (lf 16643981347) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416622121) (lf 1080987069898670284) (lf 17249034479)) (node (node (lf 12147925125) (lf 16107724912) (lf 12147925125) (lf 12147925125)) (lf 136901614297269) (lf 1826911) (lf 3522841)) (node (lf 8117414157133615939724) (lf 1581243) (lf 62129454243941) (lf 3260747)) (node (lf 127005875314855) (lf 1477237857751433224) (lf 16175194343) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1433d84f91089 0x1224293494f866e 0x1be43ea879a92a3 0x3e40eb82e692a7) (w 0xdfc1c4823a81f3 0x1e963f187a492ab 0x1e1c25349578f7e 0x256609f86f50dae)) (q (w 0x141c253495b8a0e 0x257e3f5878692bb 0x1bd43a3c7eb0e8d 0x258e3f187e092c3) (w 0x259e33189658f32 0x18dc2ba49698a5e 0x60c194816292d7 0x257c37a496d82f6))) (q (q (w 0x25c6329867492df 0x25724b9c9630f7d 0x1a4c4b8495d821e 0x1aa435388d692eb) (w 0x249435a88e492ef 0xe1c11d46b592ee 0x1a6433c437d86fa 0x1f8c3a943878ca6)) (q (w 0x1a7c34988e492ef 0x25ee3ef877a92f3 0x19e236ec4050dba 0xd941c3497d8ca6) (w 0x1e5e3f5879692ff 0x238a39fc7d50e7d 0x26064bc894d0d32 0x1e1a4c1c5e10ab5)))) (q (q (q (w 0x7fc2bb47978f2e 0x261e3d0879e930b 0xe9429889898eb2 0x26364bb873c9317) (w 0xb4a4c7c3971171 0x1e624c8c6cf0e7a 0x194c33b49938fc6 0x265e34b897c932b)) (q (w 0x8ea4ccc7470ea1 0x3dc416499b83a2 0x135c2e7867a933b 0x26862f0867c933f) (w 0x1e02364c6c90de5 0x8b420287310f2a 0x268e0fe82f68de7 0x269607582c105c1))) (q (q (w 0x19e24d3c0eb0021 0x1b3439949a986ca 0xdc433c4733845a 0xe542f4823a9357) (w 0x3c44ce49ad871e 0x26be4c483a6933b 0x92411d49b18a62 0x26d63f1873c9367)) (q (w 0x19f2481c9030021 0x1d0a4dbc4fb0bce 0x7fc2bc49b98f42 0x26f61c7823a9377) (w 0x19424dfc98d0751 0xc3c32849c18d26 0x27163ea87d29387 0x1fac3d549c78eaa))))) (q (q (q (q (w 0x272631c82f68f57 0x8b24e5c65509a9 0x13bc4cb47318e62 0x273e1008226939b) (w 0x566248815909a9 0x1892248c8550021 0x1cfc3f2485584a6 0xd4433382d10e7f)) (q (w 0x1f924e8c0dd09c6 0x3fc4d349d38faa 0xa444df82d4934f 0x138c33349d58386) (w 0x27662ae890a93af 0x1f824ccc99905d5 0x276e1d1897792ee 0x83c39e87e30e41))) (q (q (w 0x70c1488593059e 0x277e39f82ce93bb 0x278639187d50ea9 0x20324f1c65d0c75) (w 0xf0c1fb49e58c8e 0x27a63ea877093cf 0x27b61fe89eb8f36 0xbb44f249ef8a62)) (q (w 0x27ce329869093e3 0x1cbc4fac7cb0d81 0x94c2fb49f78006 0x8a24fcc55b0abe) (w 0x27ee2fb824d04a6 0x1c8a4fec36f0475 0x28063e089ff8faa 0x27f2501c4d70941)))) (q (q (q (w 0x27d43be49fd86ba 0x19924fac4050006 0x1a0431d4a058b9e 0x1f843334a07858a) (w 0x25943334a098d9e 0xb8a506c5331417 0xf444fc499b9336 0x28461a382ce941f)) (q (w 0x12540088a0713c9 0x13c1de89f9141e 0x284e40f856f0ad6 0x269c50ac2bd05c5) (w 0x83c0dd81c31016 0x18743e086d10e46 0x27940ff88090522 0x284c40c85d10b22))) (q (q (w 0x2094407882108d2 0x1944349869f0d36 0x20541f4840713e2 0x13c0f383bd0962) (w 0xafc11d47238ad6 0x284e2f6855c93e3 0x285e16386570c75 0x8ea50cc33705c1)) (q (w 0x1b2a50dc35f06e6 0xb0406946cb8d9a 0xe34127823a8d9b 0x287615e82e305c2) (w 0x18ea50fc0e70021 0x123432e8a218586 0x288e0e1820e8cbb 0x264c39e4a258b26)))))) (q (q (q (q (q (w 0x14ca4c9c2d10a66 0x26241d14a2792ca 0x232a515c52f1453 0x199a516c8c30ba2) (w 0x26341d149db93b6 0x14ca518c2d1145f 0x17ac20c4a3388d2 0xef43158625088e)) (q (w 0x28de505852e946b 0x28e6431895d1225 0x28ee315824d0c45 0x81c51ec3110735) (w 0x1a4432d827105da 0xef432883e9089e 0x17444ec4a3f809e 0x1f8433289d98b9e))) (q (q (w 0xd1c1d187530d9e 0x23541878217114e 0x9c4176838b040e 0x13c2588a3f0ca2) (w 0x15743238a2c947f 0x1b3c3f086650b9e 0x28b61a383a30ea6 0x28b4520c647113d)) (q (w 0x291632388b89487 0x81c18782171486 0x13c13882ed0716 0x15bc3288a3f0c22) (w 0x2542521c56b0ae2 0xcb4348863b089e 0x81c188839b0662 0x290c328827105da)))) (q (q (q (w 0x13c2948a3f0946 0x25462b785710ad6 0xe6c51fc32d0c75 0x17e2521c2710622) (w 0x1942523c6231476 0x113c29384d11486 0x13c13882070d22 0x196c51e865089a3)) (q (w 0x13c138820709a2 0x238451688b289a3 0xc3c10b821b146a 0x173432c823b0ca2) (w 0xfa210dc04f040e 0xe4410d8691089e 0xef413884d10716 0x86e251804f0a52))) (q (q (w 0x15ac10d82ed0ca1 0x86e4a8856f0ae2 0x9a4268c65b0475 0x113c3158a3b0d22) (w 0x244448983e9088e 0xef44a8821b0962 0x86e2b8856b009e 0xea44a8c9770cc9)) (q (w 0x175c3324a2d868e 0x256e087895a947b 0x1c9c521c7a10ee9 0x11a410983fd1493) (w 0x1bfa525c2910b3e 0x29360a086ff8daa 0x6841d9836706f9 0x2946081813e949f))))) (q (q (q (q (w 0x294e36186c10005 0x1894315842d0bf1 0x295e0328a4a94ab 0x278a52cc59907f5) (w 0x19452c49e3891a 0x116c2e7862694b3 0x2976081813a94b7 0xb7a52fc4230cc5)) (q (w 0x1b543944a61857a 0x1d2e36a874a8e53 0x3e4531c2c10021 0x7ec11d4a6585c2) (w 0x11a42cf83fc94cf 0x5fa535c06514d3 0x1b543a24a6d82a6 0x27de4fb822c8e8b))) (q (q (w 0x2852537c1dd14c1 0x27ac2994a7185fe 0x228452588b294e7 0xf0c2af4a7580ca) (w 0xb1c31d4a778376 0x11a41fb4a798cb6 0x1cbe397822c94f7 0x101253ec5991259)) (q (w 0xd5411d4a7f8efa 0xdb41ad823a9503 0x29961878a651507 0xb9c17081d714c5) (w 0x18cc195899a94c7 0x19444c499b8b9a 0x1f143e14a8588d2 0x1874543c79d0f87)))) (q (q (q (w 0x1a4c4984a898a66 0x1a4c34d894a9517 0x14740aa84d4951b 0x1f8c37b4a8f8cb2) (w 0x1e943b74a918e7a 0x28961488a249527 0x29a43bb87290421 0x221c47080650b3e)) (q (w 0x187436a87c8952b 0xac17046d58eb6 0x2a660118076952f 0x1dca54dc24f05c1) (w 0x2a7637d87738f8a 0x96a54fc0d10591 0x2a740a04aa1810a 0x22e452b88849547))) (q (q (w 0x2a9e17f8a60954b 0x2aa603280610fe1 0x2a8e0328aa314d1 0x2aae0a089530a65) (w 0x4fa556c5ef0ab9 0x1aec0014aaf92c2 0xac50f46bb8d7a 0xbfc5418aa705c2)) (q (w 0x1c8410746bd857a 0x2ac63e28724943f 0x3245034ab38df6 0x2a9c170802b0022) (w 0x134255ac2bd05fe 0x28243a944d18b9a 0x80c35e4ab78752 0x299653282068d7b))))))) (q (q (q (q (q (q (w 0x236255cc111027d 0x2aee0dd81c30abe 0x1d5455ec7d50df1 0x22fa560c13b157f) (w 0x213a561c8d50606 0xef41f44ac5821e 0xb4a564c4b1158f 0x1740a04acb9522)) (q (w 0x2a52567c0df159b 0x221c45088d90386 0x2b1c22789f295a3 0x15c62b8804f0962) (w 0x23544898a571119 0x1b3c39e82d095a7 0x15c256bc79915ab 0x9400845718d26))) (q (q (w 0x8a431c82c10942 0x298c0e8824b05c6 0x122c0084ad9934e 0x269c171863b03ae) (w 0x299427e8ad913e2 0xfa420384110826 0xc3c531899b0962 0x15bc2b581ff03f6)) (q (w 0x266e1de804f134e 0x22124f8c3250475 0x191c4464a638c8e 0x2b661e8855e94cb) (w 0xea456dcabf027d 0x4fa56fc06515bb 0x104c4f84ae180ca 0xb8412784b107d2)))) (q (q (q (w 0x81c17f82bd14e2 0xef44d3899b04e2 0x266e2b8804f0a52 0x2b8e12b832b06f1) (w 0x842572c0df0281 0x2b1a573c1c30b32 0x6ec4ec4ae9809e 0x5f24ecc2cf0cca)) (q (w 0x28a42984aeb82a2 0x1b04567800295db 0x137c202877d0d86 0x1b4c37c879f0a66) (w 0xe8c3aa87590da2 0x21b445d81090226 0x11a44678347118e 0xa9c05d46c19196))) (q (q (w 0x1843fa819f010a 0x1b4437c813f00a6 0xe441d1823b0eaa 0x2bb428086c11192) (w 0xd1c1ea895d109e 0x232c23488bf119e 0x1b0e04280b68d83 0x1e1c36b87510745)) (q (w 0x1b0646783470d82 0x20bc06e84e31325 0x11a455281fb0d82 0xf5421e844707c2) (w 0x22e41a388cb03ce 0x12c457446c1919e 0x1a7c34d86c10da3 0x244a360c5710e46))))) (q (q (q (q (w 0x1cf43f0864713b2 0xd1c1d187530d9e 0xf842b7856b0d36 0xb42367c6c10da2) (w 0x4ec369c6fd1372 0x12c432389168df3 0x1b3e36085710d9e 0x191c39ec4b111a9)) (q (w 0x1a7c36086cf0efb 0x1b3e03289588d83 0x1e7e25387970a61 0x1e7a3f0ca9d027d) (w 0x36409d49938a0e 0x125450380109373 0x2a542038abb141e 0xf541de8ad107d2))) (q (q (w 0x79c34d888711be 0x1c8c2b7856b009e 0x7fc34f899b0ae2 0x282437b43e98d82) (w 0xfa625883e893b3 0x79c1ea8a571519 0x7fc44e872307d2 0x212a503c5710d82)) (q (w 0x1e1c4ae8a3914ae 0xe5c1d187510dae 0x1b5e1ce81e715a6 0x1b5a3c3c06515cd) (w 0x1c8c1f083d50d36 0x1b5e50383470d82 0x281e24582c50c75 0x28e6074815101a5)))) (q (q (q (w 0x1b5c441869b14e9 0x1c8c1ea81e7073a 0x1a7c45046d79336 0xfa64cd86d707d2) (w 0x7fc3608a41114d 0xfa61f0899b07d2 0xbb448b8647119d 0xf841f4821b0ca2)) (q (w 0x1e8a10dc5710ad6 0x15c606a83e9949a 0x12fc027821b1591 0x1b064c485328437) (w 0x2e4058842f08fd 0x1b5e352862a885f 0x28da391ca2f059d 0x1744331499b86a2))) (q (q (w 0xcd4199863a945f 0x175c1a78664949b 0x10144bd879094af 0xca41bb47918a1e) (w 0x8d41c782068653 0xe9614a83a486ef 0x20c24bdc28f0751 0xd1c4ee4a7586a2)) (q (w 0x2a061b08a80952b 0xddc54ec24f06f1 0x1af40ff8a71156a 0x1a7c2b7804f077a) (w 0x1af6323890886ef 0x2ad625d8aa59182 0x2ad24ccc999074d 0x194417684b10436)))))) (q (q (q (q (q (w 0xbfc3284ab58ad6 0x2b3e219855c9577 0x22a454a89f91231 0x15ac09e80d506ee) (w 0x1a4c492891f0ade 0x1c943e286fb080e 0x1e843ba83fb0786 0x84c32388c10e4e)) (q (w 0x1a7c46b829100ca 0x242434d89210b3e 0xf5425f881707c2 0x2ad434e821b03ce) (w 0x43c1cb885886ef 0x242432388c106ee 0x1a7425f881707c2 0xdde368821b156a))) (q (q (w 0xea22b7cac10751 0x7fc55246d1869a 0x2ad434e8377111e 0x18921bbc4b10436) (w 0x29a392c62b085a 0x2acc0a0427384e6 0x1942cf82130eeb 0x2ad60328212954b)) (q (w 0x92416f4ac18b3e 0x2b4612686770c66 0xff209cc96f0271 0x27405c496f88da) (w 0x2bbe29f857695a7 0x140984af18b4a 0x182c11d4af3800e 0xaf454b8aa695eb)))) (q (q (q (w 0xd944a38a80952f 0xd5c1b3823a95ef 0x263e4c7885086af 0x78c16f4af9821e) (w 0xbda57dc231057e 0x60a57ec04d009e 0xef44d34aff84a2 0x2c0629f8574934f)) (q (w 0xb8a3eac7d50f81 0x17443324b0381ee 0x2c1e1ea857a960b 0x2a723d3c7c50f4d) (w 0x2a7617182e1064a 0x18743b8c7d50ee1 0x11b4584c3ff0fab 0xd841be4b0b80c6))) (q (q (w 0xecc155837c961b 0x274c3e94b0d961a 0x274e277867c8fa7 0x2c3e010802305cd) (w 0x9c417a804b040d 0x2c4e2f086769623 0x15da4d9c26b1365 0xafc4d94b15808a)) (q (w 0x2c5e1d982e105ce 0x25ce33189730c39 0xffa58cc63705bd 0x11b41ff4b1b8786) (w 0x1b2e3658002963b 0xbda58fc06307fd 0xe544de4b21840a 0x2c8e0ef82e2937b))))) (q (q (q (q (w 0x2c9615e827105ed 0x254254dca9b05c5 0x1d743ad4b278ba2 0x2ca6236861c8eb7) (w 0x18ea595c39513f9 0x14fc2b94b2d8192 0x1c3e3ae870e965f 0x20ba598c9c7074d)) (q (w 0x20f2599c8cf069a 0xe9a59ac93b069a 0xab41d94b378eb6 0xe4411d4b3986c2) (w 0x18cc2e386769677 0x2c5e1b282e1162e 0x2cf6013825103c5 0x183a139c04704e5))) (q (q (w 0xef41f5460f8b92 0x15061e0854087d7 0x17d21e9c3bb07a5 0x171c2fb45f58b8e) (w 0x17e62e385f88bef 0x2b8a54fc333153d 0x170c2ef4ae38ce2 0x17762e185dc8bbf)) (q (w 0x7ca0fac1b903e9 0xedc1e441f38372 0xf7e1dc83de8793 0x17f20e5c1b70395) (w 0x6dc0e645fd8b8a 0x73e0db81ce839b 0x2b4254bc2ff152d 0x8cc51a4ad186de)))) (q (q (q (w 0x27ee2e389fa946b 0x266a57cc11515f1 0xa4c585499b89c6 0x2c360d28b0c9617) (w 0xa50ecb251439 0x1afc00146c78d8e 0xe36280028d7f 0x8b2362c72b0459)) (q (w 0x1d34191422d8e5a 0x1cae3bc84048647 0x1012396c77b0809 0x1e04202474d8efe) (w 0x10163c184048ef3 0x132a213c785084d 0x1f3432444cb8f12 0x1c2e3f5870a8c93))) (q (q (w 0x109a191c7eb0645 0x1f8c26544278fc6 0x1b8e3e286e28997 0x1c3237ec7a10df9) (w 0x1d74384470d8f42 0x1bbe3ee86ee8e13 0x1eca3aec7dd0f1d 0x1f74362477b8fba)) (q (w 0x1cae3ee872a8d8b 0x1afa373c7df0dcd 0x1f7c11646bf8fbe 0x1cb63ef872c845b) (w 0x1c6a389c7cb0e25 0x1f2c3b0471b8f96 0x1da63e587688ec3 0xa3bfc7b90f6d)))))))) (q (q (q (q (q (q (q (w 0x1ee43a640038f72 0x1b7e3ca86de8e9b 0x1c12375c7950dd5 0x1e543b147058f2a) (w 0x1dae3ca876a8ec7 0x1b1a3c0c7950f19 0x1e543bc46c78f2a 0x1b863a786e08ef3)) (q (w 0x1c1a38bc74f0e2d 0x1d3c38f47078e9e 0x1bb63a786ec8e3f 0x1ce236dc74f0db5) (w 0x103c00847398e9e 0xefe1df8010881f 0x421ddc3bb0021 0x23ec008474f90e2))) (q (q (w 0xed61da80108f07 0x421dec3bd0021 0x102400843c18782 0x105620a80108813) (w 0x423c2c88b0021 0x234c008478991e2 0x1e3e48380108f1b 0x423cac8ff0021)) (q (w 0x22f400847a191d2 0x1ede47a80108f67 0x423dcc8130021 0x229400847c591da) (w 0x4641a80108f97 0x1062007c00f0831 0x3420c40098012 0x10662cf8b0a801b)))) (q (q (q (w 0xb3a3e6c1c305a5 0xd1c42347dd8386 0x26d43ee47df868a 0x3400789028fc7) (w 0x152a3f5c9430012 0x46448148138f4a 0x277c3324835823a 0x19e2438c1c30ba2)) (q (w 0x22962fa888b84ae 0x196c54d837905c1 0x271c1d143798c66 0xa542e88b28917b) (w 0x27cc13c839a91a7 0x1434285877891d3 0x14360eb82e28a17 0x165442d48ed857a))) (q (q (w 0x23d62ca88c291e3 0x23ee1a3834d1059 0x22aa452c8a50ce9 0x165449848ff8b2a) (w 0x8941c789b2920f 0x277e0ff85ab044e 0x2c2e2ff85ab12d5 0x1efc594c9631609)) (q (w 0x2d060ff8574967f 0x16c429f8b438bfe 0x854500861c968b 0xa4c02f846f168f) (w 0x2d2627c867c80bf 0x253a5a5c10d10c9 0x26fc1674b4d8b9e 0x2d3e27c8678937f))))) (q (q (q (q (w 0xb7a5a8c3c30941 0x2bec15f8b538056 0x2b44135823b15f7 0xea2568cb170766) (w 0x60a58bc291164e 0x11a41ff4b55967a 0x29ce53983fe96af 0x1e8c2a387290429)) (q (w 0xa445198a731512 0x17d25acc46900ca 0x2d7621b8b5b84a6 0x27da5afc4ff0959) (w 0x2b420f5c1eb03e2 0x94c0f149f786ca 0x18cc16f82e10056 0xb82568c67d0cf2))) (q (q (w 0x8ea57dc2bf15f6 0x294a155c2ab053e 0x119c2024b61820e 0x18cc33d4b6388c2) (w 0x2d9e2e9861296cb 0x18725b4c0db0281 0x14ba4cfc533133e 0xa441d44b6b8a06)) (q (w 0x170c2e2861496db 0x6e40db820e96df 0x123c09180d296e3 0x39c0a882c116e7) (w 0x45c00186f096eb 0x1b2a5bbc0390de3 0x2ac43eb4b798222 0x24ba5bec64d16f7)))) (q (q (q (w 0x213a5bfc59d0b26 0x2e0e1c28b818716 0x21925c2c2f914c1 0x14643f54b878716) (w 0x3540dd82e49713 0x2e3632b86789717 0x2af40a08b8b0429 0xc3744b8f93fe)) (q (w 0x2e4e086813e9723 0x84c06b80db16ed 0x1ca437f8141027e 0xb9401683d296ef) (w 0x19f425086330866 0x121c27c80fd0cf2 0x41c06b813a972b 0x194c234899e972f))) (q (q (w 0x1f5c3e187d9130e 0x19e25cccb7f0c9a 0x139c3f54b9b886e 0x194c4ca8679086e) (w 0x1dc63b883fe973b 0x238c5cfc10d170d 0x2cde37f8b37027e 0x2cdc3d187c9133d)) (q (w 0x2dfc329806508d2 0x1e6c3e0899e966f 0x194c0328469171e 0x2dfc59b88cd057a) (w 0x35c3634b379732 0x34007878c9733 0x151c30e4ba18012 0x19423483ff042a)))))) (q (q (q (q (q (w 0x1f0c1d488d91747 0x1f5c3ad87291486 0x2dfc32687db0fb2 0x2e9659b8365066e) (w 0x1f0c4978b7f1745 0x1d543ab89ff13d2 0xd945d288e30752 0x2ea59bcb37066e)) (q (w 0x119c2994ba58102 0x154085813e974f 0x6dc2a588769753 0x2eb622286129757) (w 0x28ca5b0c11116c1 0x2ec61c38baf89ae 0xf0c501c0d51405 0x11a41ff81410a66))) (q (q (w 0x261c2438bb380ca 0x1f6c37f87d91486 0x23525dacb7f0c9a 0x2cdc1488bb51762) (w 0x2dfc32687d9130e 0xd945da88d49763 0x2ec659b82911762 0x2e5c09f80db16f1)) (q (w 0x1c3c0c54b798282 0x1045878076972f 0x12b405b80b5075e 0x27cc225845108ae) (w 0x13d42fa851f04b2 0x26041c38995173a 0x238c4008365090e 0xa4c1488bb1122a)))) (q (q (q (w 0x4cc32f8b3704fa 0x25121d7c6110412 0x233a59bc5c30cca 0x18f449d4bb18c82) (w 0x10d401483d2976f 0x2ee607e81830942 0x1ca43ec8a431745 0x19343eb87c30fb6)) (q (w 0x2ef61a086669777 0x2cf417286391771 0x3f41b181ab0306 0x198c26b84e3106e) (w 0xa4c14887f711aa 0x2eec48585d10412 0x258c5da890b122e 0xebc5bf864d0fa2))) (q (q (w 0x2eee0dd854a976b 0x2efe1b184871771 0x1bfc4f489871765 0x198c3f487e50fce) (w 0x121c49785d116fe 0x2ed41d7894d122a 0x21140d58bbe8fcf 0x238c3f384d709c6)) (q (w 0x245414982911002 0x2ece1d78bb5129a 0x2c225dfc4691511 0x12841e1806508d2) (w 0x138c422848701fa 0x17445d987e709ae 0x2ed44978915129a 0x26521d7cb7f075e))))) (q (q (q (q (w 0x42c4fa47e78d32 0x1f9c2f4895493eb 0x2ece06a81409613 0xb9c17282bd0635) (w 0x4fc01c8210976b 0x2f0639486ff00aa 0x170c39587ad0bbd 0x1cd25e2c2451787)) (q (w 0x153a5e3c2990d8a 0xbe4170454f8036 0x1a544f94bc9857a 0x232c46285ff1797) (w 0x2f3e00d8140979b 0x2f464648b091195 0x3545e9c0650281 0x1f6c37f8bd11792))) (q (q (w 0xedc52c4bd586ca 0x19045ea4bd78772 0x17fc2a04bd58c9a 0x1a544f982bd0c76) (w 0x29625ecc4870ca6 0x45c5e0803b0a8e 0x2f0c3d685030dde 0x290c5eb82450bbe)) (q (w 0x4fc0a080bf0fb2 0x177e3ed86ff00ca 0x238446f8bd91171 0xcdc5dd8bb49787) (w 0xe8a5ddc1330746 0x2eec5e14bd9866e 0x118c0a080d50bbe 0x1d6c1d7820900ca)))) (q (q (q (w 0x1f443d287db0dfe 0x190421f84ff0c9a 0x14cc29783af17aa 0x177e32687d9130e) (w 0x1e425e1c3851761 0xe5c43349f593ea 0xf1c4fa850317ab 0x40c25683d514b2)) (q (w 0x118c0a0813f017e 0x1f6c37f88cf00ca 0x251421f87d91486 0x13fc24389051102) (w 0x14bc2ef86410c9a 0x19343ec89870a66 0xa6439c84048bbf 0x27d612f82ea8e73))) (q (q (w 0x198a5edc12b0959 0x6dc1084bdd8b86 0x9043354bdf8372 0x199a5f1c5db17c3) (w 0x190408b4be5867a 0x38c28181178002 0x50409f872d017e 0x198c2ec806517ae)) (q (w 0x1cd45de86e70dde 0x1bfc14c8bc70e6e 0x2f8c5ee8a430fb6 0x14cc21f87d112c6) (w 0x1b9e32687d9130e 0x151c378803b14b1 0x4fc10880bf038a 0x1f6c39486ff0282))))))) (q (q (q (q (q (q (w 0x19432087d91486 0x19343e889630cc6 0x23441c588528ddf 0x71452946ef8dde) (w 0x4fc10881050216 0x18a2429ca7f00ca 0x23cc2e78bbd8bfe 0x23442b485490d46)) (q (w 0x1e941dc83b711fa 0x15a63e787ab0fa2 0x1bfc377850310a5 0x258c5ee87db0e52) (w 0x116c2b4843f0fa2 0x19343ec89870a66 0x1bbe2ec86628ad3 0x1b9c131825f0ad1))) (q (q (w 0x258c377827d0596 0x2f7a2b4c64d0fa2 0x1ca42b486e780ca 0x38a2b4c64d0fb6) (w 0x140c333834d022e 0x50409f86f3017e 0x1bac364806517ae 0x290c3ed86ff0e62)) (q (w 0x14cc377843f17ba 0x258c5f287d9130e 0x9fc373864d0fa2 0x1f6c39482cb0ad2) (w 0x19343e8896317c6 0x15a65c880e2822f 0xebc299846b022d 0x19342ef87d9130e)))) (q (q (q (w 0x177e2918850822f 0x14ba364c1bb1769 0x19343ec8987022e 0x1eae5e688ce822f) (w 0x2c22429c39710a1 0x16c5e74b0986ca 0x4fc05f86ca9723 0x2f3610581c50282)) (q (w 0x2f3e1b28363108d 0x1f6a5f1c3651791 0x148c4334be78dfe 0x2fae2ff862a97d3) (w 0x29822a7c1c50a9d 0x2f325f6c2f906ca 0xd945e84bcd9752 0x232a5e8c8cf1172))) (q (q (w 0x2fbe46788b90d5a 0x294c3c580d709c9 0x19e25f8ca7f0e9a 0xd945f9c2e50c66) (w 0x2f162128bc497eb 0x23825fbc4db01c5 0x143a5fcc6950d32 0x38c08586e50eba)) (q (w 0x131420084e10ad2 0x110c1fe46e5817e 0x252c35188e48ebb 0x2cac33c4bf997f2) (w 0xe1447288df0ca6 0x63a5fccbf917a2 0x10942a44bfb84c2 0x2ffe5f3864c97fb))))) (q (q (q (q (w 0x45c32084d717f1 0x2f145dd4bf9875e 0x50406a839d0412 0xebc295875d098a) (w 0x1f443d2875b022e 0x1bfc10587d91486 0x1d765fc864d0fb6 0xf0c5ddc4870941)) (q (w 0x300601d8a59178b 0x1f6452184d70de2 0x300e05f80d50c9a 0x10144a286951279) (w 0x2f3400186e917ee 0x7141658c031752 0x82c09f8141017e 0x300e32687db0dfe))) (q (q (w 0x1eae3d58523109d 0x2f54602cbd917e5 0x25123d5c63d0f56 0x1ba45fb8405180a) (w 0x1eac5d48bcd0006 0x1d6c26b82cb1806 0x2fc06a81c50376 0x1bfc105813f0282)) (q (w 0x632374c64d0fb6 0x294c39783a30642 0x117437443219752 0x45c1d7875d0a62) (w 0x2fe432687d9130e 0x107c37285308dd3 0x71409f81410dd2 0x1bfc08b82cb0416)))) (q (q (q (w 0x19343ec89870fb6 0x1ba637f8ae08dcb 0x7d23aec64d0fb6 0x2fc35f87190c7a) (w 0x1bfc03282110282 0x19343ed8bc10e52 0x15323aec27f0eba 0x1b943ae87ab9722)) (q (w 0x1f443d287db0dfe 0x1b963208bf90c9a 0x1a5432985cf0ce9 0x220443e8bab0ebb) (w 0x23f43ae85489753 0x2ea437283b7120a 0xebc32687d10f4a 0xff2372c11709ae))) (q (q (w 0x170c2a5475d80ca 0x176c12086649753 0x121c07e8b508483 0x6dc414854d0bb7) (w 0x2f3622e83fc96a3 0x35405f8c010ad1 0x82c0e2813f0282 0x2d443ed86ff0596)) (q (w 0x290c5eb87d10f4a 0x135c271864d0fb2 0x2fde05f85688417 0x142419084410a61) (w 0xc8636586f1080a 0x2f4a220c02d0775 0x1bfc16587ab17ee 0x2d443ec8a4317ae)))))) (q (q (q (q (q (w 0x135c27187d10f4a 0x2d4632687db1782 0x2b825fcc33d0745 0x19343ed86ff16a2) (w 0x300633083a296a3 0x45c372820b16a1 0x82e1308186822f 0x189a130c46b07fd)) (q (w 0x10cc2dd862d0d0a 0x4c1ef83d30aca 0x29fc01d8bf70ed2 0x116c22e813f0282) (w 0xf0c03283ff07f6 0x3f437f8a431776 0x193441d87db0fb2 0xb2c26f84d909c6))) (q (q (w 0x21dc494827d0412 0xebc08b892d11de 0x1a545ca45bb89ae 0x36c19046e586e2) (w 0x24a40328141017e 0x1caa190c8ef10ee 0x73c1fe871108ba 0x402a803b1782)) (q (w 0x136c2708ae10642 0x290c4c386e51076 0x1f643ad86ff0e1e 0x9fc143864d0fb6) (w 0xc8647789290596 0xac33e85e903c5 0xd945f68be30d5a 0x824461832111b2)))) (q (q (q (w 0x502190c64109ae 0x1bfc02a8bc11716 0x1c4602a8ab88dcb 0x24b42dd83211261) (w 0xf22190c3af022e 0x19423183fb1722 0x16ee24384ad07aa 0x1b2a55cc10315c1)) (q (w 0x2e4405f81cf1782 0xfec38b813f0282 0x16ec1ea876500ca 0x21dc1658ab9095a) (w 0xa1c24386ff11de 0x19343ec8a430fb6 0x261c297853309fe 0x230a2ddc64d0fb2))) (q (q (w 0x2d4646c8ab9870a 0x1e222ddc5bb0c82 0x2e2e004800f001a 0x45e08b83210b75) (w 0x14c2190c24517c1 0x2cc432645bb88ba 0x71402d82149663 0x2f8603282149783)) (q (w 0x45c5984be3837e 0x50401c8bf697db 0x300e5b88213027e 0x2f045eb8c0580ca) (w 0x1f6437f87291486 0xb2c271864d0fb6 0x302607f878e980f 0x852605cbff0275))))) (q (q (q (q (w 0x6ec5bdc64d16f6 0x20c41b880fd176a 0x852606c20911ca 0x6ec607c1411566) (w 0x30465e48a6101aa 0x1946068bcf05f2 0x2f3c5ca4c0d8266 0x22e45f7882f119e)) (q (w 0x290c3ec4b95981a 0x2fbe32683ff179f 0x2fc45dd845d0786 0x4fc0a0803901aa) (w 0x2f041098bff09ae 0x19446e886f11a2 0x3042606cc0716fa 0xbe4032838115ee))) (q (q (w 0x13845e88c07181a 0xebc6038b9509b6 0x15e257bcbed022e 0x3545e24b958bfe) (w 0x2bde3208af697a3 0x50410a80d50d91 0x6860d081628d93 0x2fb624380fd0941)) (q (w 0x19325aacb551769 0x301e1d489c7938e 0x303637f87291805 0x1ca4608cbc11805) (w 0x1ca43644c138dfe 0x1b2610481330dfe 0x1b64264807d02d9 0x11ac52986cb080a)))) (q (q (q (w 0x2fc0df846308ba 0x84c299852f0072 0x4fc0a08bc1042a 0x1bfc3948709130e) (w 0x19432687db0fb2 0x5b646f8ba080fb 0x1f2264c3d50959 0x300c19b8b3111ba)) (q (w 0xb2c0328bd70d92 0x1f6452186ff15ee 0x1f6c3948bc116e2 0x152203ec1170c9a) (w 0x19045bb46d98b86 0x1f645b88a4317ae 0x19343ed872900ca 0xe1446384048e13))) (q (q (w 0x1b2c3848503021a 0x84c6018039017e 0x2f5c231813f0282 0x14bc21f807d00ca) (w 0x261c5b88bc10a66 0x1f6437f87291486 0x45c165864d0fb6 0x18144f9407d95ee)) (q (w 0x2bde2f489948e13 0x190445c4b7786de 0x2f5e57d823a9743 0x2da601c2af0546) (w 0x148423a819b02ea 0x5d60948099001a 0x66e04f8475016d 0x1b2260ac69512f9))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c603833700ca 0x1f446c81170c9a 0x1b263208ab8822f 0x2ae61ef876914fd) (w 0x1f603e86c9022d 0x1f208bcb110959 0x254c09f407d8b42 0x14a409984c08d93)) (q (w 0x18f4486407d80fa 0x9fc14387309623 0x180c1018574982f 0x306e32088be9833) (w 0x1e8260ec69516ed 0x24440078009001a 0x15a40dd87aa983f 0xb2c09986e5176a))) (q (q (w 0x2fc3b787a50412 0x1ddc37f813f0282 0x308605380b48dcb 0x67c0b1800b00ee) (w 0x924203840b1002 0x116c235822f0462 0xffc0c081e307a6 0x2ed43728b3d005a)) (q (w 0x21fc104813316aa 0x233415e892f1202 0x3f40328bed0786 0x245426b84e3108a) (w 0x27ac1ff46e580fa 0x27fc60849eb8a62 0x30461d48755157a 0x1b9454183951199)))) (q (q (q (w 0x1f44a184e3108a 0x2e4405f80e28dcb 0x194539813f0282 0x1e8c37f82cb02ca) (w 0x258c5f28c170dd6 0x21fc4a085330f32 0x21141a686669723 0x14cc3cc89631722)) (q (w 0x2f944bb8bf89723 0xe5c4324c238de6 0x118c6118503184b 0x9fc480894110fe) (w 0x10fc03e8c27850e 0x30ae3ad83a29853 0x1f44668c291721 0x2f041a68c049853))) (q (q (w 0x1bfc3948c058752 0xb2c29987a30eb6 0x1d541d34c2d9202 0x19446682bd171e) (w 0x30b25c7c07d1852 0x309c4664c299722 0xcdc55b8c29087e 0x2e3e03e892f171e)) (q (w 0x2fc07181c50f55 0xd34032813f0282 0xb2c60b86eb146e 0x1e8c37f894110fe) (w 0x1e644b18be50f4a 0x1f44978b8f0a5e 0x1d6c37f8729180a 0xb2c5c7852f0f46))))) (q (q (q (q (w 0x1eae03e892f1202 0x27861d389e10425 0x1f447186e50f55 0x2fdc600854e8dcb) (w 0x1e94388813f0282 0x1ddc3b7875b0dfe 0x2fb41e1806507fe 0x135c271852b108a)) (q (w 0x153e480887f0596 0x2ea3d5c34d1415 0x13dc0ba8b3d1532 0x67c07e8b55176a) (w 0xcdc1a6884502eb 0x130c281886513b6 0x116c21f84631846 0x9fc14388011722))) (q (q (w 0x250443f827d051e 0xebc4a489011286 0x1b942a781330412 0x1f4497891511c6) (w 0x2e3e4d7853296ab 0x5d2600c1e913c1 0x130c28188651806 0xd2c4228c011846)) (q (w 0x2adc4008337069a 0x116c21f846308d6 0x153c5aa8065171e 0x24044a1894110fe) (w 0x24bc1d78949122a 0x1b94174831b11c6 0x5d603e81330412 0x4fc08681070299)))) (q (q (q (w 0x1d443aa8323157a 0x1cc20a6c33d0746 0x305c6008c110696 0x1de42028707029a) (w 0xf0c03289eb08ba 0x136442280fd1776 0xb2c26b84e309be 0x536480894110fe)) (q (w 0x434083814b0995 0x19422e813f0ef2 0x305c3d586ef0e0a 0x24044a0887f1722) (w 0x258c5f287a30dfe 0xe9c0a6852f0f32 0x53429787a30eb6 0x238c48a892f02ea))) (q (q (w 0x24ba0a5c6e500fa 0x1d2c175414d8b32 0x52a0bac7a3021a 0x26f20a5c07d029a) (w 0x12b20a6c69516ee 0x27b42994323890e 0x25344a1814c8997 0x1bfc5d98bba8a9f)) (q (w 0x14c44f587a30786 0x25242a788cc8dcb 0x153e03e814b075e 0x19d2377c9fd17ad) (w 0x1fac2f386290856 0x27cc28c851f04d6 0x1a545bb86ef0c0e 0x1bbe4a689430ca6)))))) (q (q (q (q (q (w 0x1c1655e87550745 0x153c174831b0ddd 0x252448a82090266 0x52e03e814b075e) (w 0x1faa2a7cabf0281 0x19ea275c4fb09d6 0x4343f044fb8cae 0xe2c1e1886507fe)) (q (w 0x138c295884517da 0x118c39c46ef89ae 0xc844fa853308d6 0x2af44b187470f36) (w 0x142409f86f70dea 0x24e2383c10d0a06 0x1eae2ff87398c8a 0x24044a08707170d))) (q (q (w 0x16643778065073a 0xe144668065125e 0x173c5de89388ddf 0x14cc33181ef08b6) (w 0x258c558879b0426 0x4fc37b86fb157a 0x7b41e28ab88e0f 0x84c1ff83fd03de)) (q (w 0x4fc37d8ab10ee6 0x166408685030a12 0x14ac38349ed80ca 0xe2c432810d13da) (w 0x166448089410dde 0x23343518065125e 0x24544aa82ad070a 0x1f44a4814b1286)))) (q (q (q (w 0x2ddc4a646ef875e 0x1a8c4a189550dde 0xebc03e89490296 0x1bec3b983fe8ddf) (w 0x200409f846b0e0f 0xf0c43281ab021a 0xd8c5f6838b1772 0x135c2718845090e)) (q (w 0x91411f854a93db 0x5243964ab78f4a 0x2f1c14c87370316 0x11ac22e8463156e) (w 0x1c2c3cd8bfb0a5a 0x4fc37b86f5157a 0x21fc4f68b87021a 0x16641ce89011282))) (q (q (w 0xe144668065125e 0xa6615689548293 0x19643f583e10af5 0x255434885eb0c5e) (w 0x255239bc6a31286 0x146428f87eb0bd6 0x116c49c86290e6e 0x84c29681e703de)) (q (w 0x1bec55e8ab10f36 0x16643d582990d46 0x2e7c09f452d9286 0x16640a489ed0a5a) (w 0xe144668065125e 0x2ddc4aa41499292 0x1a8c3778149129a 0x1f44a489151286))))) (q (q (q (q (w 0xfea03ec14b075e 0x3f45e44149878e 0x13d43f5414b86c6 0x14b60f78210875f) (w 0x852377caaf05d5 0x9d411d47379562 0x18bc32b85770ae6 0x1eae33e86790bd2)) (q (w 0x2ddc4f982791675 0x2abe258807c93db 0xbfc5308a9703c5 0x2ae63018578956f) (w 0x8ec4fe85e90ced 0x2e461e183fa96ab 0x15d25cfc00907a5 0x1a6c2ff86910c5e))) (q (q (w 0x18bc2b94bb38b52 0x2ecc2ff821b0d22 0x276a5d9c69b0b52 0xe8a4edc4e3069a) (w 0x2584175495192a2 0x143e262850e92c3 0x26525dec10d0ddd 0x167c53e4bc78d26)) (q (w 0x2ace559813e94fb 0x294417b4bd78426 0x27843aa81e7157a 0x174430e4c01874e) (w 0x27a43e18ba29807 0x2e8e3aa875713fe 0x14ba602c2911361 0xa8411d4c1189c6)))) (q (q (q (w 0x173434842a1855a 0x40c26442ad8b92 0x309e4a985309847 0x3fc0084c298282) (w 0x1e942a44c2d81fa 0x2c5e1a68b16985f 0x30b250fc813143d 0x9d41034c2d81d6)) (q (w 0x150213ac5770ae6 0x2d4c17045418b96 0x183e13c860e96a7 0x2e6c5e34c3193e6) (w 0x130c36e80969867 0x149c235845d08c6 0x63c1ea844f07fa 0x2ecc2ff84ff0af2))) (q (q (w 0x7b43858773121a 0x1bec0f381ef03d2 0x43409f86ef0dea 0x243c473852910ae) (w 0xa8c59d46dd80ca 0x138c6064c35855e 0x14c45c783c70f46 0x2e3e2cc806513d6)) (q (w 0x245c5bb83990571 0x30d43fb846b171e 0x147460f872504fa 0x2ecc2ff84ff0a4a) (w 0x239c48882090596 0x1a6c55d88bf0dba 0x60a36ec8d50b32 0x191445f4b8f810e))))))) (q (q (q (q (q (q (w 0x1f434d8abb181b 0x13d44b84c37955e 0x30dc4864c398bce 0x2abc03e890b0dba) (w 0xa445d183a68dbb 0x235436e8c379226 0x1b76557890b0b32 0x30de2cc869b186d)) (q (w 0xaf461dca9b1379 0x276c41b4c3d85fe 0x23544888c3d01fa 0x30f603e8aaf122e) (w 0x303261fc6451219 0x1f42d4890d187a 0x2ada61ecaaf0dba 0xe445aa4ab79656))) (q (q (w 0x7bc5de88570732 0x194c5bb8ab7117e 0x8242d4890d187a 0x1b7461b80651222) (w 0x1f4557890b11aa 0x187460987c88dbb 0x11a403285d1162e 0x245a58bc5990522)) (q (w 0xea419b8b1712fa 0xa445ac8ba309ae 0xb2c61b86dd1226 0x166446a88e700fa) (w 0xb8236ecaaf1216 0x2a9a58bc0fd1506 0x2cac55b867704a6 0x194255bc6930ca6)))) (q (q (q (w 0x1f436e8b59861a 0x2e8e1c286dc96ef 0x1bbc609c10d10ad 0x243403281ef0716) (w 0x2ddc5d188bf0b52 0x1f455786dd0d66 0x1f434f86dc96ef 0x17c0d587f6986f)) (q (w 0xb9c31c81bb1772 0x20dc1b180fd05c2 0x1b7418684d709c6 0x244c2e8859300fa) (w 0x17e557890b16ee 0x1bfc5868c13027d 0x28cc14987a30fee 0x2444032805f177e))) (q (q (w 0x164c03e86dd061a 0x244c2e88ba3117e 0x30dc557890b16ee 0x2c3624e82e680bf) (w 0x10f4388876d07bd 0x20dc60f86ff16f2 0x13d427384cb0f46 0x11a4519856509f2)) (q (w 0x21cc10485b900ca 0x242c489859311ce 0xd94568865109ae 0x22fc02f89170d52) (w 0x1b741868b771746 0x17e104807d155e 0x14c203ec06104c1 0x98622e83f70886))))) (q (q (q (q (w 0x1522141c283074d 0xf4a2ecc3c50bb2 0x1d8c3d846dd8866 0x1db62ff86268ec7) (w 0x14c2145c28b0751 0x91c0e54aaf8a12 0x2d0e2d58b4296ef 0x15d25bcc10d05d5)) (q (w 0x2e8e2b9837786ee 0x58a5dfc3470cc9 0x261c3ec4c378196 0x31062358530987b) (w 0x242621c5590941 0x7e05b80b9003e 0x19d2622c6ab0ce9 0x1f0c30d4c478bc2))) (q (q (w 0x11b43b888d29893 0x2c560218b148ee3 0x2a22625c46f0c39 0x14ca626c29508de) (w 0x2552627c61b150e 0x16244494b399672 0x289e513866a98a3 0x314e1718a9b03c5)) (q (w 0x157262ac0850175 0x226262bc5e503ba 0x16a43284c598b36 0x15cc10d857498b7) (w 0x317628385308437 0x194262fc53f0ab9 0x318e34d8c618b5e 0x1b6076806d0285)))) (q (q (q (w 0x31962d2853f0ab5 0x8145784c678b9e 0x31863528c6098d3 0xe1a635c5d112cd) (w 0x86a636c36b09f2 0x1942637c5a50a7e 0x2c3c05a4c718b4a 0x29ba587c27703c6)) (q (w 0x15fc2a54c7386da 0x28cc4b2866a8aff 0xea24b2c4df0baa 0x18ea190c34b0642) (w 0xd1c4384c758a7e 0xb84160844098ef 0x37409d4c7985ce 0x31e663c84a098f7))) (q (q (w 0x239a63ec0fd06c6 0x166c53d4c7f8c8e 0x14f2640c3b70772 0x19044804c8388fa) (w 0x321e2ff8690990b 0xfea644cbcf07f5 0xede1db83b90b42 0x15ea645c25303c1)) (q (w 0xdac33c4c8d8c12 0x32465e7864c991f 0xede03285a1076e 0x19da649c4f90cf5) (w 0x32562f7865306d2 0xb8264bc7450f51 0x12c463f4c99861a 0x326e154872498ff)))))) (q (q (q (q (q (w 0x1ea264ec28f074d 0x10cc2fa4c9f8eb6 0x328e10085769943 0x1572652c1290959) (w 0x17c40f04ca78bc2 0x32ae16c855c9953 0x1a42656c061027d 0x166c648460f8c1e)) (q (w 0xd141684c819902 0x32be1f184ac9923 0x14f2658c5cf1925 0x17fc3114cb389e2) (w 0x32de1358628996b 0x157a65cc2590bed 0x1abc4d44cbb8a7e 0x144432c84d49353))) (q (q (w 0x28f61a58a3c997b 0x1d5265fc2570bed 0x191c02f4cc193d2 0x31fe63f88ba9987) (w 0x2ea662c2910c35 0x27b2663c47b010e 0x13fc29849ed8d2a 0x22ec63f8c849993)) (q (w 0x31fe283852e9177 0xe8a642c63f1201 0x13c44cb4ccb868a 0x333e0ff8224999b) (w 0x2682668c4b311cd 0x1a5433a46ab8d56 0x3212669c6530bc2 0x1a943284c85897e)))) (q (q (q (w 0x32166428cd099ab 0x3346277869712e1 0x335266bc1ff05ed 0x144c3484cd98b52) (w 0x1c2628a870899b7 0x78266ec71b03e9 0xbec1704cdf84a2 0xbec0ec8a1499c3)) (q (w 0x32141db881099c7 0x339624f855e876f 0x23aa673c3851175 0x18fc4738c81095e) (w 0x15e425582f699d3 0x22240ff85ab05f6 0x239c45d82bd076e 0x33a447e85ff0c7e))) (q (q (w 0xe8a675c63d11e6 0x1d6c4828ced868e 0x193434887db0d2a 0x18bc2bc85950952) (w 0x2d145a185ab11de 0x22ec1db888903fe 0x339c468863f11ce 0x23cc67488fd0bfe)) (q (w 0x339e67588a30c7a 0x33a64858643124d 0x286c301829d0c49 0xa741134ceb8cfa) (w 0xb40f04cef83f6 0x1574678c55b049e 0x17844d086750c5e 0x14fc4c24cf38d4a))))) (q (q (q (q (w 0xbfc07e82e299eb 0x1ab433e4cf7857a 0x286c27d4cf986d6 0x166c32644fb8476) (w 0x3400787b899f7 0x1b3267ec81f0012 0x24da366c48b01d6 0x27c267fc5890b36)) (q (w 0x27c633c867504ae 0x340606e84f91085 0xb5e06382d70591 0x2a6a681c35113ad) (w 0x17c42b04d0581e6 0x33d62d38cf49a0f 0xd3c16782470cd5 0x2842335c963136a))) (q (q (w 0xd344144a11836e 0x138c1a68a369a13 0x26f40e88ab69a17 0x21ec1ca89fd05be) (w 0x2cb2686c2ff057a 0x8ec3a785410662 0x21ec0e881fd03fe 0x27fc5604331857a)) (q (w 0x6e440383a70eaa 0xdec43780f70522 0x76443e823b10d2 0xb7c6868c6103ba) (w 0x21ec1ca89fd05c2 0x21ca596c2ff057a 0x1c1409d4d0d8c86 0xd3406a81030e0b)))) (q (q (q (w 0x2cb444080fd1052 0x34362588d0c9a1f 0x343c54d887b1379 0x256a687c2bd05fe) (w 0x132a688c06507b6 0xe144374d1388d2 0x21e2687cd0f1a2b 0x3fc3a782051a1a)) (q (w 0x2a045418a9d01d6 0xbdc5928b2d10f6 0x343668782ff057a 0x1d5c07e8d090745) (w 0x15f40328bdf1562 0xcc210cc21910d2 0x7744de433183b2 0xaf468682df10f6))) (q (q (w 0x327c5d54bdf85fe 0xa442e88593074e 0x1a6c43e4c9f90ee 0x8643288bdf193e) (w 0xcc44348b2d1102 0xb8454b82df05ee 0xbfc59282bd1a1a 0x12c443942199a1e)) (q (w 0x86610c8d148663 0x86610c84bf100d 0x268a286c0ff0a19 0x3ac61d49a3825a) (w 0xaf443d89a30e9e 0x18fc4394b2d85f6 0x86443f8b2d17bf 0x30ee31e8878965b)))))))) (q (q (q (q (q (q (q (w 0x2cb25becb7d0dcd 0x143615e82fb0a1a 0x2eaa596c64d10fd 0x2f7a64fc7a50b9e) (w 0x80c5804bdf823e 0x34262d088689603 0x343610c887f0a1a 0x6c44378a190745)) (q (w 0x1fbc1478d148363 0xaf407b81430362 0x8440298b710eb6 0x21fc32687db0e52) (w 0x34340db81b90432 0x2f7c17e850d10d2 0x201a0d8c21910fe 0x86443f81b116fa))) (q (q (w 0x6c628688691a1a 0x24006800f0e9d 0x1436320886c8433 0x6c443686470661) (w 0x1d3c320887e8e9f 0x19ea0d8c1b110da 0x301c26b85cf066e 0xa5423785330c3a)) (q (w 0x18ec2b684ac8e9f 0x1fbe34d86508adb 0xf545af4a198b6a 0x1a743284b718206) (w 0x2f7e34f8b588d3b 0x14ca686c4e30a65 0x7ec55c4d0f88d6 0x21dc2e88baa9573)))) (q (q (q (w 0x1a8c2ff8a549a2f 0x346e2288ac69a33 0x17ec3094d1d8aea 0x6c4508886a9a3f) (w 0x13dc27482189a43 0x163c68b4d2390f6 0x34744c24d1790ee 0x31bc2cc88769a4b)) (q (w 0x21d42c688790bfe 0x1b9c2cf887d0976 0x349e2ff8ba28dcf 0x34a621c82590be9) (w 0xd1433c84f91051 0x126c6324d2b866e 0x6c4695886a9a5b 0x21dc2c78baa9a57))) (q (q (w 0x191c1c2886c9757 0x34c634d8c5a9a5f 0x22043908c9f178d 0x277454a8a25066e) (w 0x16942d6887710d2 0x6c443581b90afa 0x34c443e8d2f10de 0x190c43c863f10fe)) (q (w 0x1fa43a28d208373 0x34c443e8877160a 0x22041a3864310f2 0x21fc0dc86510d26) (w 0x21bc0d8886b0c7e 0x1a1463749dd9a5e 0x21d4321887913ba 0x21fc0dc86510d3a))))) (q (q (q (q (w 0x2ac437341b98c7e 0x6c44358a110e82 0xc1c4348309100e 0x21fc323886d0372) (w 0x1b9e697886f0c7e 0x6c443581b7137d 0x6e418388690522 0x34bc437864710da)) (q (w 0x1a4c695863f10fe 0x21bc37388810ca6 0x1b9e31f887f1a5e 0x2e5408783d50d9d) (w 0xe5c17684ff1092 0x17fc5d1862f0d22 0x1b9c43e869b0b52 0xc1c434864310f2))) (q (q (w 0x21fc0dc8309100e 0x6e6323886d0c7e 0xcc2373c5a91a4d 0x348444043318372) (w 0x86643d82189093 0x26fe1988cfb10fd 0x27761988c3b10fd 0x28460dc84b310e5)) (q (w 0x147c4f8842b0431 0x1a4428c8a3b072a 0x21e432985ff137a 0xcc443f887b0c7a) (w 0x2d3a10cc1b910e6 0x21ac0db82cf066e 0x26b443e4a958362 0x21fc43d85cf1756)))) (q (q (q (w 0x86443649ad8662 0x866198887f0c82 0x286c582c60b1601 0x13e433a8679135a) (w 0x21e4320886d10f6 0x2a543a087a70c7a 0x1d06198887f0ca6 0x1e9e198859510fd)) (q (w 0x21f243dcb4510ed 0x26d43e889bf0432 0x20a406e81b705a6 0x201c0d8886b0e82) (w 0xcc459642199422 0xb4c4da87d10e83 0x15f40d8886b036e 0x169c43b49ad8432))) (q (q (w 0x2df43d288690a9a 0x2eec1e187410fa2 0x201c06e882909f2 0x6dc4d680d51422) (w 0xcc443f81b910e6 0x8642be81b110d6 0xdac4db421993ba 0x86610c88808e83)) (q (w 0x1e9c43b8b451a11 0x190431e886d10f2 0x1f44198887f0c9a 0x1e9e10c8d21136a) (w 0xcc443f83850a19 0x26b62d08b7c8a1b 0x21b443c8b4310d2 0xcc443f86410c7a)))))) (q (q (q (q (q (w 0x1e9c286886e936f 0x26d43e889be8a1b 0x3452286c50d10fa 0x1904436850d1a42) (w 0x866198887f0432 0x2eec234859b13cd 0x33d41ea83e11a46 0xcc443f81b910e6)) (q (w 0x1e9e25988068a1b 0x21b443c887b10f9 0x190431e859b0b2a 0x201e198887f0c9a) (w 0x21e443b853f136d 0x166c2c4859510fa 0x21ba43bc33110fe 0x1d1435186951092))) (q (q (w 0x26b443488070fb6 0x86610c833110fe 0x18f4436850d10f1 0x1e944408d170c82) (w 0x3543ec8a430fa2 0x1d1416980dd1052 0x26b443488070fb6 0x21ac0db833110fe)) (q (w 0x143643e88750362 0x190411482ef10d9 0x14c2a98559095a 0x2eac27f827d07aa) (w 0x14c44cf83f707fe 0x2eec64983c30b9e 0x1e9428684f90ca6 0x1f644c38a430fa2)))) (q (q (q (w 0xb3c19b87d70f86 0x6e4439848701aa 0x1d1416980dd1052 0x26b443488070fb6) (w 0x21ac0db833110fe 0x21d443e84690362 0x21cc25788770432 0x6e443987a70372)) (q (w 0x6de64288108363 0x32520dcc4391971 0x1ab43a042198d32 0x143617d88ec8663) (w 0x2ae23a0c5ab19dd 0x164446947a78b56 0xde63298378900f 0x2ce2408c6531865))) (q (q (w 0x16443b848298d46 0x21262d58cea8ee3 0x1e603c800500f5 0x1ee24284070905) (w 0x33ca241c6931021 0x36c5cc44858b5e 0x18c462148118362 0x13e433c867d17e6)) (q (w 0x1b72434c0fd06e2 0x19f431884a1005a 0x3f41b889ab17e6 0x1684628486b89f2) (w 0x21be694818290db 0x842439c1c905a5 0x27ca43ac1f100aa 0x1a8464148778d2e))))) (q (q (q (q (w 0x21ee183865090f3 0x19f243ec5b519a9 0x190c39e487f8866 0x22e2440c5a911b6) (w 0x220455d877d8efa 0x16d443d48818d4a 0xb4c64b854c91a7 0x11a42e88a2691db)) (q (w 0x26b632189389357 0x24ac5c549b78c7e 0x2776329863a937f 0x279e2f4836f0cf9) (w 0x284603581fd0449 0x174451988130f31 0x123624684ac952b 0x73a55cc2670bf9))) (q (q (w 0x1904464423f847e 0x2ce6321883c965b 0x190c49d4b7d906e 0x166c2ca892c9717) (w 0x2eae32189349733 0x182c2bc4bf39222 0x30ee33f863a9867 0x245260dc63f1835)) (q (w 0x310e60d88cd0c8e 0x248a3cbc797094d 0x320e4848c518c7e 0x2302642c63f1211) (w 0x172457a4c958c8e 0x1a4c4f94af58af6 0x97c133861a992f 0x32e615e8ce0993f)))) (q (q (q (w 0x4fa670c6350941 0x107c2974ceb821e 0x6c40f54cef8a62 0x1aee0d886ba83d7) (w 0x1afa001c1b10005 0x6c436546bf8362 0x294e0d88a528d97 0x1cc2363c1b10d8d)) (q (w 0x6c439947318362 0x1cbe0d8872e8e67 0x8b2362c1b10d89 0x6c4378422d8362) (w 0x1bce0d886f28de3 0x2fc260bc1b1182d 0x6c42b44bf18362 0x2fde0d88bf68ad3))) (q (q (w 0x18b20d8c1b116c1 0x1bca5b0c27d08b6 0x12c44464cf388ba 0x345607487849a13) (w 0x345e41184b31229 0x348625884bf1029 0x12fc4104d239a2e 0x34ae35288d29a4f)) (q (w 0x34be363871d03e5 0x6323a6c74d0f15 0x1cc201bc18b006e 0x25ac17b478b8d8e) (w 0x242c0e1888c9a67 0x31606284d49a6b 0x34de12982490c4d 0x34e60e686c70e29))))))) (q (q (q (q (q (q (w 0x186a69dcc97119d 0x343e24d3d88d2 0x34fe48f800f0012 0x20326a0c6cb0809) (w 0x35161c28d438c82 0x3514411830d1619 0x207c4aa825312fe 0x21fa586c3650fce)) (q (w 0x8c11044318862 0x95c0c14023844e 0x299c2bc487f84b2 0xb4400c8d389a8f) (w 0x8d41ba4d39859e 0xbec5304d49845e 0x8041f385769a97 0x3cc17e8b229a9b))) (q (q (w 0x354607f84a09a9f 0x34fa583c1e7160d 0x12e425a8cfd00be 0x105c209840d0946) (w 0x354c25d85269aa7 0x16b444b82ad0716 0x105c2098b5918e2 0x2d1a6a9c3b1075a)) (q (w 0x11a42e880650386 0x16a42d6893f112e 0x34fc4a389bf0afa 0x19dc638865119fa) (w 0x173413e84bf0976 0x171c20b8413081a 0x22c41d583b1075a 0x2c1c56043ab9aa6)))) (q (q (q (w 0xeb62e585c90eba 0x2cb21d8c3851191 0xeac583c943070a 0x2d1e0228ac68757) (w 0x23226a9c63f1221 0x172c2e486411682 0x355e2d185749aab 0x18ea6acc1c30429)) (q (w 0x13c2b94d5b892e 0x19044a14d5d8aea 0x32961f38ca49abf 0x24426b0c11f05ed) (w 0xe2c2934d638c86 0x105e20b8413055a 0xec26b2c63d1269 0xeae1d589350c8a))) (q (q (w 0x25c21d8c63d1285 0x175c3794d6789de 0x1b3e1ed86ce8baf 0x18ea6b4c4bb123d) (w 0xaf42e585cd090e 0x1ca44f483ac9ad7 0xeb630e87c90f82 0x210258dc0651635)) (q (w 0x1572420c9471926 0x173433a4d6d8376 0xf442b04d6f8b8e 0x1ac423e86229ae3) (w 0x171c2e4821b123e 0x12cc40f46238b96 0x9f42d08b309ae7 0x250c44b83ab11be))))) (q (q (q (q (w 0x8cc15c82bb0c46 0x250a15cc3ab046e 0x70c5bd46238c7e 0x24ac13e805f1162) (w 0x12bc48f8d7300ca 0x250c2d1857d112e 0x8cc15d82b90b52 0x2dee25182370756)) (q (w 0x2c0e15e82fd1605 0x16a44a18b7b1aa5 0xeac11982bb0572 0x19344a14233846e) (w 0x357a15cc57d0b5a 0x1d544e282b90436 0x17241cb88c9074e 0xeac46f827d0b96))) (q (q (w 0x2cc44a142b98466 0x7fc2ba857d0b5a 0x8dc2e482b90736 0x237c13e85cb0472) (w 0x8de48f82330756 0x8e62e585c91681 0x17341a383451081 0x2e8a15cc3370b8e)) (q (w 0x172432089430b5a 0x8da1d5c2330b96 0x16b44a18d53095e 0x8cc1d588c90472) (w 0x2eaa11bcd650467 0x173466d42338466 0x1944f042398b92 0x173625889108757)))) (q (q (q (w 0xea2420c7330f79 0x12c44a14b41859a 0x8cc4884237846e 0x12c46b14233846e) (w 0x2e8c5d54237926a 0x12c448885cb0b92 0x2eae363871c96f7 0x105a66dc4bf103d)) (q (w 0x35a42e685290946 0x16b411b44178d3e 0x2a4c1fb423796f6 0x8dc44b45cd8a92) (w 0x24fc2d48bf2846f 0x26c2549c4b116f6 0xeb25f9cc9709fe 0x15f42a185b90ba2))) (q (q (w 0x34f21d6c6110412 0x27a43e1875d0ace 0xeac1d387550eae 0xeb449585a5126a) (w 0x15f42e48bf3128e 0x2a4c234829116f6 0x336c20b88df046e 0x153c1d442379ad2)) (q (w 0xfa61f48a32875b 0x2c1a20bc04907d5 0xf6c4884a93846e 0x1204030823907fa) (w 0x116c209840d0ffa 0x103601581e08473 0x1522209ca9311bd 0x3502549c54d16ee)))))) (q (q (q (q (q (w 0x6c5fb4b0781b2 0x1b2c3b283c896ef 0xec611b83b096f7 0x8dc4a185ab1aa9) (w 0x116c1ea875c97e7 0x1724313857319b7 0x168411985cb0b8e 0x1f722e5c2371286)) (q (w 0x1f6c3a28d53868e 0x8dc4a185a10c9a 0x21841cb88c89aab 0x22c402f8ceb022a) (w 0x172c2d1892b1aaa 0x1f6437f8a43027e 0x1684032864d0fb6 0xec449a8bf3112e))) (q (q (w 0x8dc4a18413127e 0x9043c543b1903e 0x1e2e36287ac8b97 0x852430cc170751) (w 0x247a0dfc1bf050e 0xec649f83b10d42 0x122c16281211471 0x11f464e87fc9257)) (q (w 0x8cc2e385c90c52 0x29fa3fec7db0eb6 0x14c426c84df0886 0x294c3fe891f0a66) (w 0x50401d80bf0036 0x1d7403283ff027e 0x1f6437f8a43130e 0x23e42e0864d0fb6)))) (q (q (q (w 0x18942be82371286 0x171c2e4862908b6 0x11f411c45c18466 0x250c32687d91486) (w 0x16ac49a857d046e 0x189431485c1112e 0x24fc2e385c90466 0x14c427f82ac8473)) (q (w 0x1f644c38239123e 0x18a42be845b0c9a 0x171c2e483b10c4a 0x207c209893f0466) (w 0x251a11cc2371286 0xab649f82390d2a 0x118c1ff84210a65 0x8e46b389468763))) (q (q (w 0x35ba209c5c7055a 0x1f644c3853309ae 0x116c209891f0c9a 0xab431286290afa) (w 0x24fc11985c70b92 0x8e44a382371286 0xf145fe85328467 0x1941ff423988c6)) (q (w 0x1cbc0f68a52855b 0x170611b86228827 0x14bc29884d916c5 0x261c23485308b8f) (w 0x44c36545c98fb2 0xcfc33246238212 0x232411b8d5e8ffb 0x225e14683a0903f))))) (q (q (q (w 0xf7452948c98696 0x247e14286f291f3 0x17044888d6b103d 0xae615c83a2903f) (w 0x1d6c15c838511bd 0x8dc4a1864d0fb6 0x250c40f88b1165a 0x8dc4a1859b046e)) (q (w 0x8b438c42338466 0x10fc22183f6845b 0x7ca15cc3c3046f 0x11f431441f3845a) (w 0x22f4326422d8d42 0x24442598232903f 0x135c29942338b82 0x22c60f282228b83))) (q (w 0x237e02a81130279 0x2446222843f0c35 0x7d249ac51710f1 0x24fe108821504be) (w 0x250e1b286af15a1 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(15,515044718053547161499015979150),(17,8560118009301034123397),(27,1288081172555055111),(47,8412530502476195242009),(54,55616491367525793297211525),(60,92369178460297),(61,131956429430928),(62,12101532540045589946385),(98,75566055071195379098886291),(124,6936804533563372576901),(139,8191322758108935422119),(156,1544748417559986184),(164,12101532542244747280389),(165,106115154485405),(166,1139543212580855989),(172,9224371956933029240979),(182,981897982156210240),(186,1589800907581939737),(205,72845418376549429549342860),(208,65893578449967793822720146),(216,14647012062339038109700),(219,548888),(220,138554573168781),(223,89464348029149190027550728),(229,10773132750418941878276),(230,10773348923201055662084),(231,10773348927599370608644),(245,2150190453584585897409895756611588),(249,262474118076930293647676858374),(250,10847144912193109417990),(261,10551758312384208519190),(268,139103590424749),(269,9187550532977523703905),(278,8892402629996791070865),(281,235),(283,1477237858758156356),(284,13135667104731418599501),(287,10773348927599706152964),(288,1711436584655921197),(304,12987985065750416711748),(313,113260906135695),(314,70126220951332925597876358),(321,175926222905361),(325,1441187618913361937),(332,132506856202417),(336,1085496166010273969),(341,1053948428160475281),(342,12101532530699741241369),(348,1477288986652958799),(363,837771247731761301),(400,14020966716625669070893),(401,122060220711062),(404,9298023808193998979227),(408,1139543210634780829),(427,1053948428361777309),(443,9187550532977523704007),(444,9261130317297867784340),(446,128655813869727),(451,139102986444988),(466,1441214007528095761),(469,3837215527698396659737),(470,2398346971949840891912),(471,9335169515515287289976),(472,12987985065750416695304),(474,80273342496835),(475,8120721449),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(484,1459221259950268420),(489,125358017388676),(495,12027736550504854511622),(500,4169401060401426366472),(501,126457663250566),(514,15053020595190753755202),(516,112709740839044),(518,810742502202318997),(519,113809252466820),(521,17613609726801645310645872814238875652),(522,120406322233476),(523,126457663250575),(524,508966136084504593),(531,126034501605920164077404172),(535,594278926303732231058777817224),(536,1153060606586691772),(544,108312969494662),(577,139104932700348),(578,76473745654667421699965096),(582,999919528229519510),(584,711649014467035166),(612,999917328870326343),(613,3837359667078345834504),(616,16845750444),(629,9335169515514481582200),(637,76473266007791356970631325),(645,122407650373614628820762655),(646,824258248953725061),(647,12913148744694349021214),(662,89464348038150891455676424),(672,15436906723),(679,176473294143496),(692,19949194611137382822494212),(694,619042261483807790925434208406),(695,2398346971949840908308),(696,194073801728008),(703,13134590746619634556964),(733,193520556818511),(736,193528878342224),(739,1010265462141191375150966882370),(740,207265525932126),(741,517249969057446105599272303691146228449284),(742,3984965149813216165956),(747,20771479616327491572077834781940203566),(748,1603350193800781901),(749,990910127669485637),(750,13429734148748914294828),(751,1004420927289032734),(762,1080994217999302828),(763,1135039063399170220),(764,1135037413527748780),(766,1648378493358686254),(775,9445858997602965242062),(785,15089828501747556081668),(804,1819520227001155638),(814,1017933926738911415),(821,1878069770264682541),(846,136904768757944),(853,9335137994716412084412),(858,1157562001754161216),(861,1751936540138848260),(862,123159664394295),(863,1769950938648330244),(864,176478126571600),(865,62870636653085369849487502),(866,1751958533056086060),(867,1823994134176776196),(868,194065480204296),(869,1842008532686258180),(870,99516138307731),(871,3800452665380647936022),(872,1441220604597764125),(873,154485410668564),(874,11843318661460032880688),(875,76473745654672370307825840),(876,1603340298196131908),(877,3350797),(878,130307430326404),(879,3318031),(880,3350799),(881,3481873),(882,544758600885731275451612209160),(883,136905372786914),(884,238047019081750),(885,3318037),(886,3350805),(887,247718871904206856),(888,212945636025492529259076435972),(889,262470492037476332793191841836),(892,270245116378267668),(894,3514649),(895,3547417),(898,292766962805817364),(899,1265568675265019912),(900,1153060609002840271),(901,3383583),(902,3514655),(903,3547423),(904,1261038134985170951),(905,3252517),(907,3350821),(909,3252519),(911,3350823),(913,35738154868772),(914,9445818464106941358256),(916,3547433),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(923,15680200863405396230152),(924,136354877866039),(926,136902083264576),(927,3121461),(928,8892371076208741654664),(930,3547445),(931,3383607),(933,3547447),(934,12876304794493026664514),(935,61151627840759837748313717404443615249),(941,3547457),(942,12101532530699875459097),(944,3252549),(945,2990405),(948,3252551),(949,3318087),(950,8892393620598915989680),(952,37783101282018770190213128),(953,3481929),(954,163279154610184),(956,14942340130748496445506),(957,3187055),(958,136902084051008),(959,3285359),(960,3318109),(961,80273342496875),(962,756685010740740136),(963,10920927384338228887577),(964,1026900988382969956),(965,1643872141999194156),(966,864771401797632064),(967,1134987379439861884),(968,262472003637517751443241058334),(970,1080944183911415920),(971,1589822351347335190),(975,3579091736498750930966),(976,963850593599782998),(978,3416421),(979,1085494517078286505),(981,5192923329041120783919621040816316),(985,819735405523927094),(987,1035908187637710950),(988,684627416702812184),(993,3481969),(994,1008886589873487968),(997,810728206269186100),(998,1387164214124421140),(1001,3121529),(1002,12138466566639385706544),(1006,1387164214594281513),(1007,1134992872366907445),(1008,180871340670984),(1009,1878056573977665577),(1011,139104060186812),(1013,1117012568181407864),(1015,136905372795064),(1022,1711436585125765173),(1027,13577366650332836798481),(1032,14942159953224739758086),(1033,1878060425221546020),(1039,66527433334844),(1044,8892384591956030169248),(1050,9150409303414520447096),(1056,1652879341253935148),(1060,5192923329041194579903115133526173),(1065,105565397712926),(1066,77380144857964061660651685),(1072,122113314174702019414540329),(1076,1153060608197173405),(1077,1153060608130064541),(1078,126455112474729),(1079,594282856124500891624589729940),(1080,4612194980714644938793),(1081,1387164214124249093),(1082,89464348038143194538647559),(1083,139104194666718),(1084,8892344075504718184593),(1085,1153058409375260841),(1086,1139547611097137321),(1087,8744747577974843482260),(1088,9335174030108285902912),(1093,9445872513899875238061),(1099,1441214007528095789),(1106,77380587633869427754893516),(1112,4706083583113257583045430704406660),(1117,1491011),(1118,25300574268),(1124,1441220607819128877),(1129,1153058409979240617),(1135,10330568516986596392967),(1140,77380587507742247090569374),(1142,3837377668280903565332),(1144,1026907584580100126),(1146,1026920778719633462),(1148,14647106646730057334788),(1149,810733703222796349),(1151,1026919679208005684),(1153,1116972980930379896),(1155,1135032458745421929),(1160,13577312602189103489072),(1167,18777495598732707710884520403124232236),(1173,100615985537171),(1178,8892344074401180016785),(1183,6004321182859828938078344638955526),(1185,626466576952146184164456439976),(1191,626473226892776309469433274421),(1192,68726725025852),(1193,2892057),(1194,15705055404),(1195,3023205),(1196,3468379737509561810952),(1197,3579060201952221798408),(1198,12618009843414641926169),(1199,3383639),(1200,154485075001366),(1201,3416445),(1202,563012082338471996),(1203,194072191795292),(1204,563009333559541852),(1205,1071984270166614182),(1206,544759509646406076895413289100),(1207,12101573076290661130248),(1208,140754468831452),(1209,37783101313563760603562032),(1210,139104932954332),(1211,3121473),(1212,141303955292224),(1213,1441187618913329169),(1214,140754468700348),(1215,139102986444981),(1216,141295566651456),(1217,9335137996365948010692),(1218,8560329705973257527465),(1219,3514721),(1220,2892097),(1221,3579091732649453518896),(1222,2629941),(1223,105557411676190),(1224,229251731456020),(1225,3579060207452397232150),(1226,140754468831420),(1227,139103322210492),(1228,292764215570382870),(1229,563003286043926557),(1230,84122639171612),(1231,61151627840759840220177423281523654704),(1232,9445872508951536042172),(1233,7932928714643804070023),(1234,103366442524819),(1235,109413554888838),(1236,9335178524913699397813),(1237,4612194980717128286268),(1238,136354877866071),(1239,23689961520),(1240,436900846270685232),(1241,128655344148645),(1242,3416373),(1243,16644882519),(1244,1261037034399776787),(1245,8781695141206178586793),(1246,15704973484),(1247,1026940575633997924),(1248,139104932921528),(1249,1153058409375244457),(1250,3449209),(1251,21542936680),(1252,950360688727212182),(1253,9335052421375286984858),(1254,16980385980),(1255,70126220762169645747732615),(1256,563003283292266521),(1257,1153060608667295932),(1258,34155880939183128199897108),(1259,1711436584387575837),(1260,154489773064252),(1261,68725986828317),(1262,139103389237426),(1263,72846414748440585120850056),(1264,3837215527698396659720),(1265,1017933926738911410),(1266,100065759387672),(1267,9445872508950931742893),(1268,3449161),(1269,3837359668177857445896),(1270,9335137997464989507743),(1271,3837359668177857462280),(1272,9445872513899673911470),(1273,140754468847838),(1274,1396146124343336982),(1275,5192923326925279062998908862267552),(1276,623994323983129723818510745796),(1277,623994324093810174514053849224),(1278,1139539361270243502),(1279,3449129),(1280,3023145),(1281,115461875015701),(1282,208923115102268),(1283,137454121574547),(1284,229256563753020),(1285,194072191664188),(1286,563003285909930044),(1287,623994323983129723818510745733),(1288,70124486763719268796407943),(1289,9335097462319832735908),(1290,828762948898160788),(1291,1139534964633067667),(1292,136905372401833),(1293,1139539361270186141),(1294,70728949673533180117958804),(1295,32644834507252272699064356),(1296,1126024165750956215),(1297,89464348029142593159110694),(1298,89464680070542517336350758),(1299,4612172460519632535612),(1300,23689961532),(1301,436900847075991612),(1302,563009331411722288),(1303,1711436585461653596),(1304,35738154868756),(1305,193521630584924),(1306,633898146676441616215547707565),(1307,563003286044246076),(1309,9445818464106941382829),(1310,1711436585461358637),(1311,137454121795771),(1312,100067638435892),(1313,3514697),(1314,105565330792512),(1315,5192920853161189796119410466488524),(1316,2695465),(1317,34155733387751284634075144),(1318,124258908332187),(1319,77379886400858658216075421),(1320,153941761531912),(1321,1787965337157812228),(1322,5192920853161189796119410466226348),(1323,1711436585461260333),(1324,12101519014403300991001),(1325,8892402627794478932049),(1326,153941761531924),(1327,1711436584052170821),(1328,846777897297813668),(1329,100066833129512),(1330,117659018911784),(1331,8634116660276118233255),(1332,12101573072442370629640),(1333,12101573072442370629657),(1334,66497856896837421320347788),(1335,8449455563656272453805),(1336,1121496924677243028),(1337,3837359667078345818120),(1338,7084252354570109820981),(1339,1044961022798503973),(1340,124258908332179),(1341,12101573076292473503812),(1342,131956697014313),(1343,14610298737421724516418),(1344,1053948428361834670),(1345,1053946228801650845),(1346,8855193813449732988937),(1347,3023201),(1348,34156139369260889183748144),(1349,1157562008733712484),(1350,141303955292272),(1351,990912328638914717),(1352,2531609),(1353,881501563393400291938766487556),(1354,37783101295547713162280996),(1355,1121499673590669445),(1356,756695457309204614),(1357,828761849185280148),(1358,76169411014207791659450516),(1359,100067639189659),(1360,71333560125763489279221905),(1361,4169401048307872243732),(1362,4169180355983011160084),(1363,1121499673590669476),(1364,92368640614409),(1365,3579082725447514095624),(1366,9335097462319832473764),(1367,1585320400517718047),(1368,3481897),(1369,163279154626568),(1370,10920940892388331929625),(1371,76473745623141672069537960),(1372,1648378493358686247),(1373,1153058409375260853),(1374,3449113),(1375,2629913),(1376,10920981424784978264089),(1377,9187442420738211446838),(1378,6715326459403781218327),(1379,117661570228358),(1380,136903023714438),(1381,154484940767252),(1382,153933305774085),(1383,8560320698774472663204),(1384,633901773084911518939671339176),(1385,62870636662092569238446216),(1386,229252201357332),(1387,194067829268500),(1388,1044961022799282309),(1389,176473294159880),(1390,2398346971949840908296),(1391,2398346971950914674710),(1392,153934379556886),(1393,1130533811484336284),(1394,1261037034399662085),(1395,10920927384338228887560),(1396,117661570228391),(1397,66497856775239681491239059),(1398,436900846270685244),(1399,1044962122512515238),(1400,1121523316177813670),(1401,963857191877664901),(1402,8523413684433733386406),(1403,1153060609002537133),(1404,864738961506115607),(1405,8412562077158187901096),(1406,896317493198864519),(1407,66497856833789775383339156),(1408,8781695141208258961583),(1409,100617461989529),(1410,1044962122512392367),(1411,17614096554156082120614521895129235460),(1412,1139543212580937909),(1413,1085494515803168934),(1414,1139516820744765464),(1415,2542568098802359571436761745858609155130138764),(1416,126458199482454),(1417,9445872513900143747260),(1418,1044962122310688903),(1419,8633904988345255444637),(1420,1022420481855627428),(1421,12101951378660031537177),(1422,12101573076290526912520),(1423,12101532530699741241361),(1424,8523224525002509566087),(1425,8449437547608159715461),(1426,828762948898250902),(1427,1445724207446794300),(1428,1878069771674361916),(1429,1139539361270259893),(1431,1071984270167023814),(1432,66527433334832),(1433,9297978754048064987190),(1434,9298194926832661831741),(1435,208924121587772),(1436,126454306889756),(1437,128654538801311),(1438,125355601207437),(1439,1661896989560578108),(1440,11806208970290171781141),(1441,1085494518957400233),(1442,1085494519158726825),(1443,117661570228361),(1444,1153060608666992797),(1445,9150296695275450998807),(1446,626473226892253885865344344117),(1447,1153060609606516893),(1448,125351036977206),(1449,846777897163571333),(1450,633901773896662859063968047278),(1451,12101573076292473487368),(1452,1153058409375342773),(1453,1080994217999302821),(1454,1080994217999442085),(1455,968389381894357087),(1456,9445818463007428714545),(1457,123314603042287727034376258),(1458,1139540462862303411),(1459,111225344864159682825683021),(1460,1261023840260128773),(1461,1585320401323122719),(1462,1441214007528095785),(1463,1657386792460812336),(1464,968389374981496855),(1465,7932901679850289528979),(1466,968373436358566035),(1467,20856405592772658254225414),(1468,1396146123605008409),(1469,30225949706249592599789572),(1470,126458199769116),(1471,1117018059497611305),(1472,106115086336030),(1473,12952453150),(1474,869298094457921700),(1475,136352394838046),(1476,9150589481488167305336),(1477,138553901154391),(1478,1153060607593251003),(1479,66498484090639526938181777),(1480,1477288986652753928),(1481,1261038134314082312),(1482,1085495069048881318),(1483,1950110317778518038),(1484,131956697145449),(1485,9445872513899875115196),(1486,9445872512798282973304),(1487,8634103167071704154309),(1488,105565331071040),(1489,1121527164670107874),(1490,62870636594536924620849285),(1491,1585329197751697485),(1492,1603340298196131876),(1493,1328598175166021636),(1494,111225344855152483168288847),(1495,193528878473313),(1496,138550679928953),(1497,1121528813870366817),(1498,614076294861681134167680811156),(1499,138553901154425),(1500,68916889231285583149793437),(1501,120960709066900),(1502,247718872306884616),(1503,1711436585125814325),(1504,89464348029139843910148101),(1505,138551418126457),(1506,120960708673605),(1507,139104932954300),(1508,869298094457921684),(1509,139104396099806),(1510,12101532540046328512520),(1511,3088713),(1512,120960708026389),(1513,153934379556884),(1514,138550747037726),(1515,31433842382079911780335624),(1516,21476384833),(1517,8191322758108935544991),(1518,208915598762076),(1519,136904768495797),(1520,10920940892388331913241),(1521,89464348029139844178714649),(1522,1711436584052072507),(1523,3088665),(1524,1135029716073283614),(1525,9445818460808339390640),(1526,990910128676315293),(1527,544992734885740552),(1528,168797668150216573936684183442075429158916),(1530,77380587498735597255950484),(1531,19949194611138482535448580),(1532,175930249584699),(1533,10551960975468025602070),(1535,18858582120),(1536,3732416506927321995565603987070984),(1537,111225787599528250737033264),(1538,4169401061504629350441),(1539,544992733879042096),(1540,9297974246605583335548),(1541,544992731194376212),(1542,117659958829142),(1543,31433842382078812268691464),(1544,1585335794821480477),(1545,7895918079571503816727),(1546,139104395952316),(1547,14905446628855839596585),(1548,8892375605650314944687),(1549,14362787961),(1550,139104395632813),(1551,981902380337037398),(1552,4219251282054889266484086431613062),(1553,999917328869679127),(1554,136351723749406),(1555,154487894032464),(1556,3579091732646768836616),(1557,29058670652),(1558,99515802632220),(1559,1878060425221546052),(1560,9445872508401847353550),(1561,1044962120431952038),(1562,1085496164936310929),(1563,981886983952621719),(1564,140754468872397),(1565,1157556511042060466),(1566,3088737),(1567,126458199195703),(1568,193520556818449),(1569,16644751542),(1570,9335178533710866424028),(1571,9445872513900143747292),(1572,15680241429891131244592),(1573,111225344855152483302244369),(1574,34156139369260889183625233),(1575,34156213156237184021954608),(1576,136354475016279),(1577,68915560935102388437680260),(1578,62870636653085369849487496),(1579,8892375604550803300525),(1580,1080956277666684968),(1581,1153058409979633848),(1582,1585320400987488287),(1583,1062977070912282788),(1584,1139547611097505976),(1585,136905372770488),(1586,1121526065091354820),(1587,1121523316177797229),(1588,9187519006128649724039),(1589,1589839395522650204),(1590,16980123805),(1591,1121527164602982497),(1592,1153058409308528824),(1593,8449437548707872874653),(1594,1126026915805282482),(1595,4612194980714980483113),(1596,66498668558093459783843974),(1597,1261037034668236822),(1598,66498668580611457920770182),(1599,1585320401323089951),(1600,66528037576771),(1601,136354475982944),(1602,123159664599136),(1603,1153058959735447774),(1604,1697914238821498888),(1605,1067452079008948356),(1606,1040455772629680294),(1607,9445872513898734166173),(1608,1387144422915022868),(1609,1139548160517439645),(1610,123157516910679),(1611,139104932970718),(1612,9187347846801680384148),(1613,77380144857964063606808745),(1614,175926222856209),(1615,13577312602188096593959),(1616,1080994217999245484),(1617,8560329705973257412743),(1618,8523395679382683246727),(1619,9335137996365948010660),(1620,71637304344289428509073540),(1621,71335183677961894706487477),(1622,153933305790481),(1623,8191322758109539254407),(1624,1139548157295960173),(1625,9445746397715199426717),(1626,9445818463007429943504),(1627,9445818464107209818287),(1628,846777347407683732),(1629,1044962122512498852),(1630,1013430877135978650),(1631,1135039063399170237),(1632,2695489),(1633,8412530502474114867225),(1634,111225344864159681416273961),(1635,72845344589573134576918664),(1636,193529012559952),(1637,175926222954525),(1638,139103321948317),(1639,70126220762173494038659208),(1640,16980476129),(1641,139104396026076),(1642,1139547611097530552),(1643,8523224525002509721750),(1644,1139547611097522360),(1645,12102005474083972915225),(1646,14647174191377277050886),(1647,810740302977540228),(1648,124809335308436),(1649,1031424932129874068),(1650,1044961022799282325),(1651,991299),(1652,126459139768420),(1653,1261055726500126728),(1654,175930249584693),(1655,193520556818509),(1656,584377824689863841435209760933),(1657,2150175605558518084890695901233196),(1658,1040457421293019305),(1659,1121496924677243037),(1660,9335137998564367016093),(1661,25233924209),(1662,981897982155882520),(1663,131956831363177),(1664,76473413523137769741950997),(1665,1711436584387518493),(1666,6789217068525815013509),(1667,8449626711987856973988),(1668,136900472651816),(1669,563003286044024861),(1670,1585335794821365789),(1671,193520556802065),(1672,3800466176179530096665),(1673,4169432588352093732872),(1674,6198813155830516449320),(1675,136347495612440),(1676,5111763977949877277290087855816876),(1677,131406002446470),(1678,70126220951341722831732870),(1679,13577880060690827116624),(1680,16710811672),(1681,8053768216),(1682,574474002033391384641664237702),(1683,136905304703000),(1684,131957302001805),(1685,1139547611097129129),(1686,1121526065091354845),(1687,252559716987521837668862312452),(1688,136905372786872),(1689,71939646596753318401589398),(1690,8412679160296561352741),(1691,8892402627796626940069),(1692,6247229765882061438275931940732934),(1693,9187550527476676395062),(1694,13577312605488242499632),(1695,1008926177124515936),(1696,262470492037476332790507159556),(1697,100065759666200),(1698,106113073618968),(1699,589330189420618157237992784041),(1700,864795044384989340),(1701,846777347407683748),(1702,8560329705974398263431),(1703,8449433044008532385925),(1704,990907379897245829),(1705,11363757354888204820521),(1707,8892402627248280846502),(1708,89464348029142593159110664),(1709,137454121533589),(1710,1071984270166999175),(1712,7932928714643804045465),(1718,1062977070778040357),(1720,1062975421308764293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18724a3c6131279 0x71c16a4a39852a 0x8cc4de41c78686 0x2cb619e8664937b) (w 0x1cba5f9c29116dd 0x2c344124bfd99ba 0x8142bb4b0d9016 0xdec1c0823a99bb)) (q (w 0x6410a437b8466 0x1c6449f4d55802a 0x6f41a182d49abf 0x26604c80509ac7) (w 0xa0410982670c2d 0x168c2ff8b2e8c2f 0xa24140872e9acb 0x35a619f82ce9acf))) (q (q (w 0xf6c202871f03e9 0x13cc41f471f87ae 0xe5c43144f3923a 0x337e0138cde9ad7) (w 0x355a6b7c38511b1 0xfea6abc53f0bfe 0x267a6b9c3dd00b2 0x355c49e4d75866e)) (q (w 0x35e62d1855a9aef 0x22ac4568d571165 0x24a46bb89329af7 0x35f62f781e09aef) (w 0x35e26bfc16b0745 0x8cc4aa4d798a7e 0x8ee119823a92ab 0x283a1bec23306f9)))) (q (q (q (w 0x8cc50e4a0f8466 0x293e1198a4e943b 0x286a52ac23314a9 0x8cc5414a1b8466) (w 0x27e611989f89507 0xd5a540c2331501 0x8cc52343578466 0x26ce11989b2948f)) (q (w 0x2cea4fec23313f9 0x8cc5954b3b8466 0x277e11989de9657 0x27da004c2330011) (w 0x8cc15549f78466 0x36119800c8557 0x532007c233001d 0x8cc4f6414d8466))) (q (q (w 0x1eae11987aa93db 0x2d5214cc2330531 0x8cc5cf4b558466 0x2c5e1198b16973f) (w 0xa82584c2331611 0x8cc55b42a18466 0x20a61198828956f 0x21224f8c23313e1)) (q (w 0x8cc61a48498466 0x13ee11984fa986b 0x351a68cc2331a31 0x8cc5334d478466) (w 0x21341c588a08467 0x73e12381ce94cf 0x184c2fe82810c39 0x360e00487ca9b03))))) (q (q (q (q (w 0x17d26c2c2910c39 0x305433d843910fe 0x3c3d94d878306 0x194c6c34d898012) (w 0x343db4d8786e2 0x2e526c5c009001e 0x346c14d8d8b56 0x17942ae4d83801e)) (q (w 0x3c3c24d8f83aa 0xda44aa4d918012 0x364e1cc8b3a86d3 0x1cc265dc5a71975) (w 0x20aa6cac3390686 0x2346c44d97869a 0x1ef42fe408d8f66 0x366619e881e8f7b))) (q (q (w 0x8ea04ec09d0161 0x8ea6cdc29d0552 0x60c0be808502a6 0x32f400741539436) (w 0x32f60ec8d4a82fb 0xe361c9838d0475 0x426cecb0d101d 0x367e004800f001a)) (q (w 0x1fa6d0c24f0cf9 0x1fe05580ad0486 0xe9a055c9fd0cf1 0x2e0c57c40ad84fa) (w 0xb1466b4243821e 0x17fc154862495f3 0x346c84da38b56 0x36260068d889b23)))) (q (q (q (w 0x8926d2c2bd19ad 0xfda6d3c2010b4e 0x2ea44944da9883e 0x15da6d5c1bb03b2) (w 0x36b62d68d1d9a3a 0x27c26d7c6431159 0x2a1c30d4db1872a 0x87c12589bc9b67)) (q (w 0x36de349897c9b6b 0x2ab26dcc5ad0ca1 0x180c2ba4dbb83aa 0x11cc23c87ea9b7b) (w 0x17842d8855c9b7f 0x370e2f7823a9b83 0x2e8a6d3cb151b4d 0x17da6e2c5ad0c16))) (q (q (w 0xb9a6e3c55d0866 0x1f22077c0ef1506 0x17d45e34dc98eb6 0x17442e64dcb8906) (w 0x373e34989c29b9b 0xb9c15f81d10475 0x374e5418dd185c2 0x19426eac69f11b5)) (q (w 0x17542eb4dd78d52 0x1ecc073882e8baf 0x376658a8dac81cf 0x1f0403089e91639) (w 0x376e6e483a6963b 0xe9a6eec6ff19d5 0x1c1c09f4ddf850a 0x37860878d6a8e0f)))))) (q (q (q (q (q (w 0x378e28885150fd5 0x35026f2c0570279 0x7fc6d64d4187ba 0x335c342896a9bcf) (w 0x26241d44cd783fe 0x2a4409d4de98a66 0x37b657e83bc9bd7 0x177266bc5ad19ad)) (q (w 0xf0c633478b8f16 0xa541d64c678c26 0x153c1d14def80c2 0x37c608c82f68a9f) (w 0x37ce32186471189 0x19426fac15502f5 0x34c44624df78b66 0x37ee14a83a69bf3))) (q (q (w 0xa6e153829b0475 0x2652625c2951895 0x141c6124dfd8bde 0x380623583fc9bff) (w 0x1eae3d38a1b0f55 0x3622701c10f0275 0x2572702c51d0a4a 0x286c33c4e0787aa)) (q (w 0x184c54385309c13 0x86610c8954950f 0x34f268dcd1b04e9 0x79c5784e0b8f86) (w 0x1c6c6b34e0d87aa 0x2cea38dc93f042a 0x37f61cc89fd1bfa 0xdf2707c5e912a9)))) (q (q (q (w 0x782708c6770bd2 0x383c4ca4e13849e 0x156c6be855e9c1f 0x24bc2c889489afb) (w 0x223c2cb89189c2b 0x386630585749c2f 0x2192580c26f1601 0x2a4416a4e1b821e)) (q (w 0x368e2f48da29c3b 0x386611d82331c31 0x195c10d86030475 0x8ea70fc5e90c5e) (w 0x92c3124e218bd2 0xa8c5694e238bd2 0x38961b989bc95a7 0x2654713c5e91379))) (q (q (w 0x140f04e298d2a 0x38b60f385789c57 0x15e2717c5a318bd 0xe5c4254e3185da) (w 0x2cc13682ba9c67 0x141c6b542bb8176 0x370e32b8dc29ad7 0x30a202ac055027d)) (q (w 0x370c33e4e3580ca 0x36126e1ca1b0cf2 0x1941d64e378b9e 0x17bc6d08aac875b) (w 0x38e612785609b43 0x365271dc9571b09 0x29245ab4e3d850a 0x355600a8d551493))))) (q (q (q (q (w 0x15ba0dec1bd059d 0xa445518e35094a 0x164109456f88d2 0x123628c848c80b3) (w 0x36926a7c2bd1a9d 0xc145084da585f6 0x1c2634b87089423 0x2fca0d3c1a71269)) (q (w 0xc346eb49358b3a 0x27b629189ec97e7 0x21ea66bc30719ad 0x16a470f4e3f8d3e) (w 0x175e2e185d69c3f 0x2a52121c2e90485 0xf7438f4a958b22 0x1eae2d587aa8e3f))) (q (q (w 0x156463c80050db9 0x18cc33d86390942 0x3f417384f905c2 0x21a4435463986e2) (w 0xee61dc871e90d3 0x2cac4de85ef178d 0x37f4474471f956e 0x31e61c88b5490d7)) (q (w 0x19e433e86571c41 0x7646e046579436 0xc4c183880c9b83 0x37f603081408627) (w 0x31e25e9cbd31135 0x31e634a86530732 0x17f25cdcb9b1329 0x70416948419082)))) (q (q (q (w 0x2bee1ae8afa9c43 0x852435c69310d5 0x1b046fd4a499492 0x2a6c4de446f88de) (w 0x390e17e8e41857a 0x14fc2d286091745 0x391e192839a9c8b 0xa34724c2850e65)) (q (w 0x392e4fe8dd0851b 0x39362d085951121 0x19da62cc5a118b1 0x17fc4de85e91c46) (w 0x38ba711c6530d2a 0x26f2678c53f19e2 0x213a6d1c6951b46 0x2e3411d4e4f98f2))) (q (q (w 0x16244934b8d93fa 0x2d1c6a34e518b2a 0x1d0611a86030e82 0x3400780090781) (w 0x1f364da87cc9ca7 0x395e0a08e558dee 0x16644554e5980ca 0xfc42984e5b9106)) (q (w 0x246472c88a89cbb 0x1bdc5e94e5f911e 0x22d444d892f0f9a 0x388a730ce230b52) (w 0x39844118e638b52 0x233418a8cd89cc3 0xb4a730c39d1cc2 0x39960848deb9bd6))))))) (q (q (q (q (q (q (w 0x303a733ce591259 0xa440e1859300ca 0x141c1cb885a9cd3 0x39ae73484691c6a) (w 0x380c7194e6d9cce 0x38ca737c7a30dfe 0x22642348e6f18ba 0x17ec6244e339cda)) (q (w 0x5040f385790df6 0x1942348aa507aa 0x220c72d82911546 0x31267308e331166) (w 0xcdc1a28ccd1089 0x39b625d89209cb7 0x12ec48c4e6f9292 0x39ba739c92f1ce3))) (q (q (w 0x223a739ce731cd2 0x22a273ac89b0976 0x39e645a8e778976 0x39846248e751ce6) (w 0x1e8c329899e9893 0xcdc37d86ff0f86 0x194234856f0282 0x38cc45988830522)) (q (w 0x39a4736456f8afa 0x39d42b785bf1ce2 0x31242b78e790ade 0x13e46db456f9cc2) (w 0x275419b83451006 0x202c40488191042 0x15be730856f1046 0x227c4658e691019)))) (q (q (q (w 0x39842b788851186 0x178469684848adf 0xc7c13f86f29893 0xcdc11d84db075a) (w 0x370c33c8da11086 0x14bc677845d09ae 0x194c5828d6b1c6a 0x26d43d18d63151a)) (q (w 0x1940a086f70dfe 0x197c47e893d1196 0x2a9218fc5a50a7e 0x23f61488aa31c1a) (w 0x2e4218fcc49063e 0x2bc42af8a8d87aa 0x1bec0f381bb0ee6 0x14fc0a08aa5181e))) (q (q (w 0xa442cf80650b4a 0x15bc18f8c491cde 0x2e462448a20863f 0xee2696c5a31c45) (w 0xec471a8c9f098a 0x2a8c2348aa51466 0x34b44a482910b3e 0x1bfc3b987c30f46)) (q (w 0x250403281410df6 0x33c435543b9919a 0xea2355c5a30bc2 0x2f4c37e87591cb6) (w 0x13bc35589490522 0x15bc18f83b91246 0x139c27a8d90863f 0x8ec5c88d908773))))) (q (q (q (q (w 0xee433a8da10bda 0x194c5828e450d26 0xc7c44d88850b4a 0x22ca18fc56f0a7e) (w 0x12ec62488a911fa 0x15bc18f88b51106 0x17ec6ed861a863f 0x31bc148859f08d2)) (q (w 0x312440b88210c37 0xc7c41188090976 0x36cc298431f8ade 0x1aae32f89788adf) (w 0x230a47ece5911b1 0x1aa432883031cb2 0xf1c5d5497991fa 0x4f45ab893f0212))) (q (q (w 0x1bdc390876f11be 0x1f360e187cd00ca 0x227c45083031bad 0x1f34461497992f2) (w 0x399c47e83851176 0x141c53347cd8afa 0x22cc03284691852 0x15944bc85a90f9a)) (q (w 0xc0c46b47cd863e 0x1ad432884bb1182 0x12ec46b46b58cbe 0x25e625d8e5e91fb) (w 0x25e2533c4bb1181 0x254c09d47cd8f9a 0x141c087853112f3 0x2e441c1884a9723)))) (q (q (q (w 0x22644478bab88d2 0x221c1818cd90976 0x2e444c74bd3910a 0x169435a88e108d2) (w 0x11a45c88b82931f 0x1aa432883031196 0x169435a8c49131e 0x1ad618f8bd30f9a)) (q (w 0x203a1c3c369070d 0xc7c35a880d070a 0x14a425184c08d6b 0x1942348c288f9b) (w 0x2f4e35a87cc931f 0x248c614c4ef070d 0xc7c35a8bd311c6 0x380c4a98c7e863f))) (q (q (w 0x2f4e5ff81408d6b 0x25c25ffc0650b42 0x305a445c6531116 0x2d3c4014c498672) (w 0x33c6101823a969f 0x34b627384f519f9 0x358e1d18e3d074d 0x35ae04080fb0305)) (q (w 0x36ce2f683cb0ac1 0x211218fc63f063d 0x21ea6e1c8e31922 0x370e6e18dd78b5a) (w 0x335c471894f05a1 0x40c6e1866d0ce6 0x375c6ff466d89f2 0x370c3498c249b87)))))) (q (q (q (q (q (w 0x1bfc3d1852f18fe 0x19b626b866d0276 0x16b46f3804d1309 0x8c12981e49bcf) (w 0x11a45c840238442 0x1d641d388e110a2 0x9341c6813b0dfa 0x14fc33d802304fa)) (q (w 0x335c0818de70c5e 0x128c2d68d2b060e 0x43c612402383fe 0x1ccc2638b6283cb) (w 0x141c35a8c5d0316 0xe5c4a48865050a 0xe9c1a183391b46 0x1c2c48089410e0a))) (q (q (w 0x1e8c37e87590dea 0x238c0f2813b0dfe 0xc7c336897d0046 0xebe27383ae8047) (w 0xb42336c26b0475 0x8e01186b5866e 0x14bc26b8bd912f9 0x25f66e18dd711c6)) (q (w 0x25f42608a5d19ad 0x26d437e89870ea6 0xc7c25180230e86 0x16b418389c08047) (w 0xc7c011892312fb 0x8c4be88b48047 0x13d46c44023863e 0x34ec30489f109ce)))) (q (q (q (w 0x27c24bec6530cbe 0xe644be8e0509ea 0x387c33c4a5d8ca6 0x43c52e884e9a77) (w 0x14bc26b89f094bb 0x25f64be865309fe 0xe646198e07109d 0x257c3d1897d03f6)) (q (w 0x297409d86f50dfe 0x233446086930b5a 0x375a011c31f0046 0x1bfc57246a78d4e) (w 0x29760ff8d2492fb 0x1bdc4da86b51399 0x1a9c45a8c251c06 0x1a9c25d88cc8d4f))) (q (q (w 0x375a011c31f0046 0x30a425184c10d52 0xc443548db88d4f 0xc7c01186a7119a) (w 0x139c27a8d9e8047 0x93411146a789f2 0x14fc0ed8ad88d6b 0xf041de8984984b)) (q (w 0x349644589bc930b 0x1cc26e1c4ef0d2e 0x1532398c33b0692 0x18fc0114e05802e) (w 0x16b418989c08047 0xc7c011863f1046 0xc4e07487ca8047 0x2baa011c6470045))))) (q (q (q (q (w 0xc446dc431f81d2 0xcdc1a28b4e95d7 0x182469689f0969f 0x141c64b88050732) (w 0x34b6349865309fe 0x8526dcc4f91c11 0x3c1dd4e07851e 0x38261e883cb001a)) (q (w 0x2e7c00783bf0941 0x35025cfc00d0012 0x35061ff83fd078a 0x383602b83dd12b1) (w 0xf226afc6bf1abd 0x172467d4e1f8ebe 0x15608980548b93 0x21ea706c1131c19))) (q (q (w 0x2b2266bc5ad19ae 0x338422383d3000a 0x36f42f385e10dae 0x2d0410a46d7853a) (w 0x1bf455887591593 0x2d06148813f0df6 0x33e220cc3c30831 0x7ec36b4d3b9a76)) (q (w 0x180c2d488490f56 0x1b5e35284f90cae 0x1a9427c836b1a75 0x128c6e184c08f57) (w 0x34ee19b881e9093 0x20bc460859b199a 0x8c06e8849119a 0x22e46e188d69093)))) (q (q (q (w 0x30a441c48499092 0x370c4654ccd98da 0x37466688491242 0x36e2424c6470046) (w 0x3492666c6530732 0x5640074d2589f2 0x179c2888d9e9c67 0x194c6688c870e12)) (q (w 0x2e7a71ac6951072 0x1c2466985e70a22 0x31443298cd1190e 0x37406a8e3509f2) (w 0x1f3442486950046 0x1942cf8b408e13 0x212608a8ac48f9b 0x2b22562c6471199))) (q (q (w 0x14c2564c75b0e52 0x1ddc3d18a6b094a 0x11a414887cd1592 0xc523e6c59f00ca) (w 0x1b5e66c87ab0dae 0x4fa3d5cd251071 0x1942348b41984e 0x209c415810f0a0e)) (q (w 0x398c06e8d251086 0x3746eb83970f56 0x325a3d5c6930976 0x33463048c278a4a) (w 0x37471ac647105d 0x38f63d58693199a 0x396e203840b0a4d 0x1a4c637860b1b71)))))))) (q (q (q (q (q (q (q (w 0x1b5c4524e5f8ca6 0x23a464a8e5b1cbe 0x13e4636867906be 0x1a4c3d58e3d1c6a) (w 0x35425184bb0ca6 0x1c26384802301ba 0x1eae67d8c3d1465 0x22d271ac4f51b05)) (q (w 0x27c271ec7090c7e 0x139c71a4e5f8ca6 0x1a4c66883991cbe 0x19e45ec88a099a3) (w 0x1d6c3498653070e 0xfbc2e984269c6b 0x51c2c88d4114fe 0x294c0c588ab02ce))) (q (q (w 0x360c06b80db1c8a 0x13e427384f5105a 0x1c3c4f48e3509ae 0xf5c3d187990f36) (w 0x11a43cf853107ba 0x141c08788a3115e 0x12ec4548cd1109a 0x8e38480231c7a)) (q (w 0x22cc2d48e231481 0x8e3848e3d0046 0x35520a3c19f02a5 0x1bca0a9c59f0036) (w 0x18fc411416789c2 0x262a213c0230317 0x20822e9c4690522 0x203c5a785d31cc6)))) (q (q (q (w 0x194c6eb83851012 0x202c69689e50d26 0x8c21384bb102e 0xc1408c8af88047) (w 0x15ec22b8050884f 0x70c2a5498b87ca 0x2be60f182e493cb 0x128c5a7c3851885)) (q (w 0xda61b48e0e99a3 0x18144f984490c51 0x27c42f4824b075e 0xe547148653137a) (w 0x18f446d4d55919a 0x38a632088ca9c1f 0x20026aac6471aa9 0x122431d4e3580c2))) (q (q (w 0x23a41df8a3e9c7b 0x149c0078009001a 0x1b742504a3f8ca6 0xb241ba800701d2) (w 0x222c4b8863b064e 0x150451f84e70912 0x194c18a8cd918c6 0x190c3db4a3f9872)) (q (w 0x240068bb31cc3 0x27c42738527001e 0x128c51f8e251a92 0x194c61c84bf0a52) (w 0x35266a48e46947f 0x1284723c0070db9 0x2c216bc2d70592 0x1b5c5a3817902ee))))) (q (q (q (q (w 0xb5c31d85411a8e 0x149c13b84810912 0x181c14e88e90c56 0xdcc1af8cd312e2) (w 0x28646a484f90cae 0x128c51f85b511a6 0x194c61c84bf0a52 0x5e632387b282ef)) (q (w 0x3c004800d137a 0x2f1c33c85e909ce 0x5de61c865302ee 0xb5e2f4824b0c51) (w 0x2034442810f0d9d 0xc543238df9109e 0xe6c135862b0b6a 0xc9416b83751c4a))) (q (q (w 0x325c22484ff097e 0x20ba1afc1770c0a 0xb5a315c8b9068a 0xc446fb42d78892) (w 0x31ec06e8e548caf 0x221441788c3021e 0xe14323884f101a 0x1b3e63684bf0432)) (q (w 0x1b5e11782310735 0x309a469c3991cbd 0xe5c1644a198c0a 0x190c6c54a3f8722) (w 0x2400683c10dce 0x234c2738a19001e 0x31c1644c279872 0x1be2063c63b0942)))) (q (q (q (w 0x1944ad4d4781ba 0x397e688884e9a93 0x37470ece1d0281 0x13e46474e67868a) (w 0x1f863f083fc991f 0x311a6a3c3451a8d 0x180424d8e090caa 0x39a62f08c6f18ca)) (q (w 0x81c24e800515f1 0x2be613889fd171a 0x12fc323871f1019 0x39b624d8562971b) (w 0x17842d78b1305b2 0x39be631865319a6 0x1c7c4428d931cbd 0x2be45ca471f983a))) (q (q (w 0x393c4ad863707aa 0x231403285a90dce 0x191c38f8ab7110a 0x1c7e5c68c1d1cde) (w 0x6ca57ccb5b0ced 0x2d542f48621161e 0x18cc59e86771c22 0xa8424e8c9905ce)) (q (w 0x27dc57d8ad116b2 0xd9418684bf10d2 0xa86440830d18c2 0x3264173863315f1) (w 0xc3456884f5093a 0x1034250430d86ca 0x26f464a440d8ac2 0xb5c4f946219116)))))) (q (q (q (q (q (w 0x321a16bc605137a 0x19467546338a22 0x13bc4f389bc8cef 0x7141e3854c9103) (w 0x45437c41c58b32 0x27de321881a93cf 0x2b1c5a380051161 0x6860d081809163)) (q (w 0x325257cc1c31ccd 0x18bc6554afb956e 0x311c63089a1090a 0x18aa242c5af0bc2) (w 0x19e42f484f9137a 0x17a63298337132a 0x14ca315c7310745 0x2c3e231899589c2))) (q (q (w 0x18ac5aac27f074d 0x6ec0318e068c57 0x2e3632188da96b7 0x7e05b8255003d) (w 0x301a151c2a30475 0x265260ec2910b3a 0x3f46c3499588ce 0x1d342724c9989f2)) (q (w 0x13e44378c928e9b 0x2da602d8b6890df 0x24f2655c05b15c9 0x36543ee4935926a) (w 0x16f2512ca25193e 0x6ec2b085630a7e 0x187410a83c30b9e 0xa4e1498063163e)))) (q (q (q (w 0x1cc2070c0e110e5 0x1de42dec3a31bbe 0x170c2e289468e63 0xfdc00b83c8928f) (w 0x30f43264b1f87fa 0x361e4ca8730987b 0x37c6cac0d90d95 0x2b940e48e049bbf)) (q (w 0x3816011881a8393 0xcdc2998b610751 0x17846698b1309ae 0x1f6c3ad86950ca6) (w 0x232a5b0c7d9130e 0x10a42ad4e078b36 0x393e23f8e11885a 0x236a72fc59511b1))) (q (q (w 0x3746484e6f8b12 0x39ce2c488ac9ce3 0x103273ac5891035 0x1224547440d9c72) (w 0x52602e81489c73 0x2b3273cc01b07f5 0x1c6438e86bf1022 0x15cc57485748e3b)) (q (w 0x17d421884a095d3 0x19f4218c2530c62 0x1abc1b28bf51352 0x2b34363467d89de) (w 0xb6411346af9022 0xf2c25049a98446 0x2fd60ef8d70959b 0x238a137c26f0445))))) (q (q (q (q (w 0x15fa356c6a50d5a 0x28922bfc5811c76 0x1de44da89ff0f86 0x14043a987550eae) (w 0x11a42e983a90a0a 0x12fc4db4a258522 0x38ee321891a9ae3 0x24e446d838b0d9d)) (q (w 0x2132367c63f0c86 0x228444f8d110706 0x22b440588a91106 0x1b3e6b886470d9e) (w 0x135c27f85e91455 0xd7c3028c1513e6 0xe744db8c2702ee 0xd7e3e68aa282ef))) (q (q (w 0x231440d87cd1cd5 0x5dc32189371126 0x5de3238d710d9e 0x2be441c84f90c41) (w 0x2464447881700ca 0x5de3678d7102ee 0xa5e14b86c50e69 0x18fc32186931271)) (q (w 0x24e20bbcdaf02ee 0x18fc2f4c6430976 0x2adc462417782ee 0x5dc31f89390c8e) (w 0x18fc6aa41778c86 0x1b164d78c5c8c43 0x234c1d384d70d81 0xa4431f86c510ca)))) (q (q (q (w 0x1b1631f894908d2 0x18843628cd111c5 0x188631f889b1246 0x267a362c291135d) (w 0x21941cc89fd1bb6 0xa4423486c518ba 0x197c4c0863f0ca6 0x226c49785991246)) (q (w 0x1b3e31f89490c7e 0xd1436289951449 0x166431f89411202 0x1f362518c428e6b) (w 0x67443783931435 0x31721c9c0f10ca6 0x1f341c988650d8a 0x22d44c08735108a))) (q (q (w 0x252423486cf0046 0x24bc49181770cbe 0x1a54310863f1136 0x2aec64a43938c42) (w 0x1c7c35285a90046 0xe4c35284bf0046 0x151c10a462182ee 0x11a41488b571b0a)) (q (w 0x1b163e187731562 0xa443628757074d 0x29f432388cb1186 0x26c2367cab700ca) (w 0x208423482911a5a 0x298a367c0230d9e 0xe4c01186cf156e 0x8c57d81770c42))))))) (q (q (q (q (q (q (w 0x1f72310c1770726 0x12fc31046cf931a 0x19460046218726 0x1aac1c9471f8522) (w 0x2adc52246ab8c42 0x1aac3108023061a 0xe4c25f81770726 0x1aae25f8022861b)) (q (w 0x188418686a50542 0x12ec150c1770726 0x13bc16d8996861b 0x10c45da42db8046) (w 0x19f427789d30cf2 0x44c38e81f48727 0x27fc55e813f1582 0xea412e80d70eaa))) (q (q (w 0xe4c19b89fd075a 0x238c18d829105d2 0xa842b282db0cfa 0x208c03289491202) (w 0x8c43488451136 0x44e186863f02ee 0x219408a838d1199 0x1d5455e8677027e)) (q (w 0xcdc1b782910752 0x44c4a18ad111c6 0x5dc011882300ca 0x252444d82a109de) (w 0xa8425e830d0c7e 0x7d65ec89cc8227 0xb6e33b86fd0eb2 0x219425e8c790045)))) (q (q (q (w 0x208c44d88e305b6 0x18fc1868177097a 0x44c1b481130542 0x1bf43ac83a68227) (w 0x1a5c08941778522 0x166c49e41138542 0xb6e1c288c68543 0x25145df8a6f115d)) (q (w 0x168c6ab8b6105da 0xe8c19b89bd0b86 0x20fa186c7db0eb6 0x20744ed82fd01de) (w 0x72c0a6805f128a 0x3be0dd822b115e 0x70c4a28da31129 0x152c00e80ef177e))) (q (q (w 0xe5418689290db2 0x1f443d289330b86 0x251a077c8dd0c9a 0x3bc1c9c93d08d2) (w 0x3be32687d70f86 0xa845a285a11129 0xa842ca89288543 0x19343e980ee8543)) (q (w 0x10c62ed86d881df 0x24a46bb82ed18e5 0x22bc26b883f0862 0x26f45df8bdd069a) (w 0x17fc43b8945166e 0x144c49985c30c22 0x36ac17d82208863 0x25146dd89bc89df))))) (q (q (q (q (w 0x169c27788af177e 0x13be0ff85c30a7e 0x20fc27981ad0a79 0x2efc4a286971996) (w 0x1b642a5801d0396 0xa543fd84ef1252 0x2dbc44a845b04fa 0x10c449e8935128e)) (q (w 0x1d6c3d289630f86 0x19343ed87d10fae 0x2374077891d0a26 0x243c11585c305b6) (w 0x19241508933118e 0x3be49988c70e2a 0x258c3e184311269 0x19343e887d70f4a))) (q (q (w 0x8ae257891c8397 0x4fc06c80570d8d 0x19343ed86ff0276 0xb9a218c01311ee) (w 0x7fc0eb82fb1b6a 0x13bc032889489df 0x4ec09f80d500a6 0x22bc32687db0dfe)) (q (w 0x4b440e87830862 0x3bc081811f024a 0x231c48789330542 0x17c259881c81df) (w 0x258c3e18935061a 0x247432687d10fae 0x369446e88950396 0x10c64878933070a)))) (q (q (q (w 0x24d418689e51251 0x1f5c3d289630f86 0x72c48e864d0fa2 0x243c49985c311ba) (w 0xe4a0e5c8c705b6 0xd1c3e189451b46 0x8ac326881f0fae 0x231c44a838511ba)) (q (w 0x3bc21888af0396 0x24cc48788c70542 0x2504258890e81df 0x3fc59140ef81de) (w 0x3be31e80ee8397 0x15541298e270be9 0x2cac5538bc70906 0x12c44a0422b9576))) (q (q (w 0x2372077c90f01de 0x2cba150c8af177e 0x1a9473442db8c02 0x104e0f48412861b) (w 0x26aa211c4230bb9 0x372430c443189c6 0x13ce31f88d489df 0x290c09f8c2307f9)) (q (w 0x14f63ed87d90dfe 0x1014082810b0d95 0x4de36981368aab 0x8522edc4bb1229) (w 0x70c0328ae704be 0x192625789148beb 0x19f629f8cf10af5 0x38e2364c0650d91)))))) (q (q (q (q (q (w 0x1ad42fb46d389d2 0x2b1c5a383af0402 0x2e7434184d48d6b 0x17dc70c83270666) (w 0x156435a8223049a 0x2c2c02283e70796 0x382424486590c76 0x14fc2d382010aea)) (q (w 0x38641618c428667 0xf9c199855d03aa 0x14fc32c863b0b4e 0x1352199ce090912) (w 0x2b1c06885190936 0x196431d83331206 0x309429f8e090912 0xf842b940d18b4e))) (q (q (w 0x4941dd43338c12 0x5409d46b5825a 0x194c33d4015827e 0x14fc2d285728db3) (w 0x35940278d568e3b 0x6f61a781bc8e6b 0x2d9a149c46d0525 0x2674170446788ce)) (q (w 0x1f4e1658337069a 0x28aa3fdc5a50abd 0x21a6283883f89c6 0x2872437c1d3043d) (w 0x4fc0a0810301aa 0xc1c2d68cce90ef 0x23de01289fa91a7 0x89450880711309)))) (q (q (q (w 0x24a6213830503fe 0x264a49ac5f90c4d 0x2134453893d88d2 0x1a6c4de8a9b1166) (w 0x1c7c44149438c9e 0xe5458b88b31016 0xbbc328857d0b52 0x188427e8dd7019a)) (q (w 0x31bc1e984a10822 0x2b1c203800708a2 0x375c06780c3009a 0x188602f888c819f) (w 0x375c0678815114e 0x12ec08183d51286 0x2b1c2288c6f019a 0x48425f80c3009a))) (q (q (w 0x147c28c8d82819f 0x250e31f88a68e3f 0x36a24c6c5e11c5d 0xd3440f49938842) (w 0x194c34a8b12932f 0x26be2348d0c933b 0x34f24d8c44707d5 0x2eb437949d39bb6)) (q (w 0x27ee25887a093cb 0x198a508c1c31025 0x28142b0466389b2 0x287631e87b6940b) (w 0x303a512c9b510e5 0x18fc4814a458522 0x17240818b5e94c7 0xeec5dd80d51816))))) (q (q (q (q (w 0x261c5d783bf077a 0x12bc69f864d0fb2 0x29be20a8409081e 0x1ee453784b10fd5) (w 0x1054204840f0966 0x12c42cd890294df 0xaf44ee4a6f94de 0x26162d68984954f)) (q (w 0x307a3bfc77f0f25 0x10242078a6f0c7e 0x30b42504793882a 0x18ea568c4d709c6) (w 0x26140bc4afb857a 0x10242078a6f183e 0x29bc60f8e61082a 0x5e620a8409081e))) (q (q (w 0x4fc37b8963145d 0x1e24089878f15a2 0x1ecc13a81150b4a 0x1e1403283bd0782) (w 0xefc25f87b902f2 0x34fc5378c1f0776 0x1054204840f0976 0x9e433e81e2930b)) (q (w 0x33dc58b8a9b046a 0xaf417f8d9f185a 0x28cc2b884a083c7 0x59432f8ad109fa) (w 0x26140f18aa70f1e 0x1e1403283bd0782 0xefc25f87b902f2 0x103c25d8d3f0776)))) (q (q (q (w 0x307c73084150812 0x1054204840f14de 0x15841278afe83c7 0xf6c3de457190fe) (w 0x29a4309873307ae 0x1c843b787bf0c2e 0x12fc3dc881300ca 0x1e0c438834f067e)) (q (w 0x11a45378c1f0b3e 0x102420784bb1a7e 0x78c3e581c3082a 0x185e2e881790f0a) (w 0x26fc4fc85a51cc1 0xf04308865f0c2e 0x10245378c1f0776 0x149a30bc415081e))) (q (q (w 0x18ec2d2860f147e 0x44c32986931afa 0x5e425d86170f1e 0xeec1e0861103c6) (w 0x103c5378c1f077e 0x240a0bcc4150812 0x16fa0bcc1790f26 0x78e2bd857303fe)) (q (w 0xf8431d84d3001d 0x2ddc0a045278a7e 0x168c65f45bf827e 0x2fd417c8bb50abe) (w 0xaf459183d103be 0x1582307c53f19c6 0x293216cc2d915c6 0x1cda30bc6cd0916))))))))) (q (q (q (q (q (q (q (q (w 0x252403286fb0522 0x1cde2be85a30cee 0x1fac3c9c6591c79 0xaf42af855d0866) (w 0x4cc29f831d0636 0xf94068855e8f7b 0x4cc29f831714ba 0x34417d8c4281a3)) (q (w 0x1144176857481a3 0x14fc068831b0f7a 0x73c30a40d18266 0x1c543dd801d1572) (w 0x1f0c2858ab507f6 0x256422f8ab10ee6 0x1f8437d829108ca 0x252439b82cb00ca))) (q (q (w 0x168c44d831d0cee 0x238c068857d0b4e 0x15942a189011282 0xf5448a810f0266) (w 0x46408e87a081a3 0x142e07b82e0839f 0x2db235fc0d90d7d 0x19a61a6866912ee)) (q (w 0x1d4a3ddc069139d 0x2acc10a47bd9026 0x261626f853292ef 0x1945a049bf88c6) (w 0xb6e1f082da939f 0x113605d844d0161 0x1c8a517ca0b1465 0x1b044bd4a3f868e)))) (q (q (q (w 0x4546f546c188d6 0x141422e879e94bb 0x30642688a0695c7 0x14b6032852c95ff) (w 0x2c4e02b8039027d 0x2b9a591c0650a79 0x22559c0651566 0x14f2597c4f709d2)) (q (w 0x261c1f783ed1992 0xcfc20943ed8fb2 0x18ae408862a87df 0xca60bd83290305) (w 0x1fea20ec41d0791 0x146c70447fb8a7e 0x2d0606c86c6966f 0xdde29f83770e39))) (q (q (w 0x2faa38ec1e71391 0x9ec0534b478d42 0x2d7e32188a684f7 0x22dc32186ab1159) (w 0x4025b0c4b1114e 0x12cc4054101800a 0x2ad458985be96cf 0x228c4058065055a)) (q (w 0x220c14884690b3e 0x27a43e487290dfe 0x10cc47b4b6f8f82 0x23de0ed855d0abe) (w 0x22d25bbc3851481 0x2ddc4534b9d8976 0x22d25bbc8b50962 0xe1444f4bad8962))))) (q (q (q (q (w 0x167c144861c975f 0x2f761ea848c97b3 0x35e2069c2c701a5 0x14ca5f5ce090bc6) (w 0x18f4456497992f2 0x303e320889e9803 0x30943e58d8f15fe 0x14fc4598aff9a9a)) (q (w 0x166c2d088830afa 0x386260cc8ff1ce6 0xfb45ab4a7994f2 0x33ec3ec8a4314d6) (w 0x3064243888300ca 0x12bc45484b31016 0x13fc2e443ed9166 0x1352639c8b3184f))) (q (q (w 0x18ec5038c79953e 0x157c24d8e090cb2 0x169c29f8a7903aa 0x169c29f84870666) (w 0x1f2c25788a918e6 0x169c29f8d4d184a 0x168c57f43ed87da 0xfea53cc53f07da)) (q (w 0x1ca4521821114ee 0x19432687db0fb2 0x35ec6b281e707aa 0x184429f85650a86) (w 0xfb453c88830b46 0x9ea1f6cb671832 0x15c529427b88ae 0x14f453bc05d08af)))) (q (q (q (w 0x2bfe2cd88b294f3 0x2b1a61ecc3d0a65 0x321a639cd650e6a 0x13a46c14c958d46) (w 0x21341cb889e9993 0xab2667c10f022a 0x334603280550b7e 0x11fa5afc4b116bd)) (q (w 0x18442058411095e 0x147c5e54ce39286 0x168c16d4cf18c0a 0x30e634a8c3885b7) (w 0xfdc1ff803507bd 0x2e960378ba4806b 0x2ebe5bb8641175d 0x1bf452185bf00f9))) (q (q (w 0x16fe03080311146 0x3436162812505ed 0xc4a696c5030de5 0x5745b9431381f6) (w 0x406005810082bb 0x2dce2d581ff0445 0x29fa69ec4e91be9 0xd5c536445788ae)) (q (w 0x2eea14fc29f0556 0x4b460742ab87a2 0x35561f38c0094db 0x2eb644f86411759) (w 0x16ac6b8c4a91729 0x17244598bad03fe 0x1de41d38c171106 0x1f644c3853108ba)))))) (q (q (q (q (q (w 0x1364451841b09fe 0x1f6c3ad8bf9115e 0x22a460c871f0c9a 0x12c445a88a10a26) (w 0x12c445a8c01175e 0x172461c88b2975b 0x2eb445b8b61116a 0x13fc289871f1152)) (q (w 0x27c413c89f28e3f 0x361c3a64bad8ca6 0x19ec2e78613088a 0x22bc451881f066e) (w 0x1d6c329841b09ae 0x1f0c3ec89870fb6 0x1314234864d0fae 0x2d8445a88b70b92))) (q (q (w 0x2ebc61c88b31142 0x2d8445a8c19116e 0x22dc5d686971152 0x279234bc71f09ae) (w 0x36644648661050a 0x11a42e4881f074e 0x1f6c3eb875b0f86 0x228c45484d90c9a)) (q (w 0x1a5c459841b115e 0x2ebc45a8c191142 0x2d24f2c4b1095e 0x12b423d80870092) (w 0x40c02987f3056a 0x302c5e98dfd1106 0x20b406a831317fe 0x19343ed86ff09c6)))) (q (q (q (w 0x202c24384af1152 0x22d460c86970966 0x220a6bbc71f0962 0x12452c80b5056a) (w 0x12b26bcc3d5008a 0x121c6bc8d7b94da 0x12cc405807d0fe6 0x1c7c25888b51832)) (q (w 0x4fc61183fa9af3 0x1f2c05e8c2394ee 0x9844558a7f1af2 0xf2c1e684350852) (w 0x261c6bb8bbb0786 0x1f6c3ec86ff1486 0x12bc45484d90c9a 0x121c45788a313ca))) (q (q (w 0x106c259880b1832 0x135c38f84b1116a 0x347c34846978d2e 0x22cc45486b908d2) (w 0x279632f88b30ba2 0x35ec2588d551169 0x1c7c25888b5090e 0x355622e8aae9a3f)) (q (w 0x114c13bc277014d 0xad45d280b5033e 0x29641fb888308b6 0x2dcc6004a5987aa) (w 0x66c6c1412f825e 0xad409786d3033e 0x12b40818ae11106 0x1c01287f314b2))))) (q (q (q (q (w 0xf4c016802900fa 0x1a5c2438bbb0786 0x1f6452187db0dfe 0x3064259880b0c9a) (w 0x135c38f84b1116a 0x22a468f83130a86 0x296634a8bac825f 0x2f41308c2314fd)) (q (w 0xaac5dd87cb0786 0x121c45788a30626 0x261c52187db0dfe 0x12cc405864d0fb2) (w 0x1c7c25888b51832 0x29b445a4b7389ae 0x2f141fb4a6d8962 0x2d4058845b02de))) (q (q (w 0x303a0b7c085055e 0x196426a816f137a 0xf8c02280491b06 0x1fcc53684ad07aa) (w 0x4bc4558b730b7e 0x1f6452184df09b2 0x306424388a90c9a 0x12c445a81650d2e)) (q (w 0x296445b84b31016 0x4be25784d70e3e 0x2eec01482770169 0x338c208831314de) (w 0x220c14d805302b2 0x14f403087f300ca 0x33ec25788a908d2 0x22d460c812f1166)))) (q (q (q (w 0x12cc40586d30962 0x135c38f84d502b6 0x5c405c416f890e 0x29b42568049016a) (w 0x1fcc441829b02de 0x14f4029806100ca 0x56c25788a908d2 0x306424384d519c6)) (q (w 0x22cc259880b19f6 0x1c7c25888b5025e 0x29b4657415b89ae 0x1d320b7c71f090e) (w 0x22ac4f281718472 0x15a405e8a6f0556 0x22bc45181031816 0x261c3e887a502ca))) (q (q (w 0x10f43eb87c30fb2 0x15c02e85c9098a 0x22cc67d84690a7a 0x2ebc60c8487025e) (w 0x360c454816f0626 0x12c445a869702b6 0x12cc40584d70e3e 0x1d3432f86b882df)) (q (w 0xf5422889930d22 0x1724262816f095a 0x121c45788a31152 0x1f6452181651832) (w 0x2ebc09788b319f6 0x10f438f84b1116a 0x12bc34b815b1b06 0x2fe448f83a682b7))))))) (q (q (q (q (q (q (w 0x10f426f84d9147a 0x12bc6c188b71152 0x258c0ad86590ca6 0x33ec3ed87d10eb6) (w 0x22bc451812f1166 0x2ebc25888b51142 0x414605412f8d2e 0x29fc3c88bf114f2)) (q (w 0x14f402b805d0946 0x64c05d415b8c9a 0x1b641ba8255016a 0x9f426a85cf02be) (w 0x360c23f884d0c26 0x10f428484451222 0x14f43f9805302b6 0x22cc23485c90e9e))) (q (q (w 0x194c52c89870f86 0x193445b87d90fae 0x22a427184db09c2 0x306424388af1146) (w 0x135c38f84b1116a 0x202c097882d0d2e 0x12bc5d788a10966 0x42c1cb884c825f)) (q (w 0x228c0d88a53113e 0x14fc2d38dba82b7 0x5be06f86be82bf 0x9de192824b0cd9) (w 0x1be214dc5a10c99 0x20da1bac0dd06a2 0x229c1f1c81501ba 0x168414988208b7f)))) (q (q (q (w 0x2052149c8231012 0x12ec257866d8316 0x1d8c20e4697897a 0x7412385470846) (w 0x101c2238934848f 0x2c5c14e87a70e82 0x16d4258821b0c6e 0x168440f4423861e)) (q (w 0x4140858a52888f 0x122c268863a8d7f 0x8c411a853f057a 0x1d0607582e48e3f) (w 0x8ec0ee855d04ae 0x1c7c15e853f0406 0x324345863a8407 0x14fc1018575057a))) (q (q (w 0x157412b82e48193 0x2c1411d420383ba 0x14fc38f80c90406 0x2b641dd40c9857a) (w 0xef40ef871f8abe 0x14fc2ba8573040a 0x5e43ca40c98192 0x1c7e38f81df0ec7)) (q (w 0x77410184990abd 0x14fc34589bd0c76 0x15ca064c0c9057a 0xa6a101c3bd0bfe) (w 0x126603285a11912 0x26f22b9c3e719b9 0xa4c3f647a78be2 0x20b656d8b6c8527))))) (q (q (q (q (w 0x4c248fcaa9027d 0xbe457e82f70706 0x37c46f64131857a 0x24d615e8d4f05fa) (w 0x226c471873710c9 0x169c2d289151046 0x205424c89148e6f 0x34443249e5911a)) (q (w 0x7741c640d19046 0x28f631f8948871b 0x29b606485a30b4a 0x269453cc3811501) (w 0x244a098c2f90262 0x29b606485a314da 0xfea56dc22f1379 0x226c03283a11982))) (q (q (w 0x20aa1d0cc071046 0xa4444d889d132e 0x95c2b083c30742 0x27f4192823b03ba) (w 0x14fc19b8adb1506 0xf542d385a50afa 0x29b4064856b126a 0xe8604882ba864b)) (q (w 0x4c40dd838d0e6d 0x2b6e064856b126a 0xb9406a81770281 0x208c44d806515b6) (w 0x169415e83250c7e 0x3242b589350b4e 0x2ae430a417794da 0x15843af85cf0ef6)))) (q (q (q (w 0x6ec00e845f083a 0x1f0c5608be10eba 0x1f643eb87291486 0xa441e1864d0fb6) (w 0x223440a891513ca 0x14fc2b2854302ee 0xf542d385a50afa 0x29b4064856b126a)) (q (w 0x5dc27988e282ef 0x15ac49a85a50262 0x10dc00441318192 0x5de1558bf5099e) (w 0x158427b838d02c1 0x134c1e587a70942 0x49436686170a4e 0x269c31d8177077a))) (q (q (w 0x4c41f383e1090e 0x582098c2bd0a7e 0xf2c25084f70a46 0x3a0bbc4d3090e) (w 0x12b426981770a3e 0x4c409286cd0c2e 0x14fc15e84870c76 0xc96537879482ef)) (q (w 0xb943378437197d 0xe3615581df17ea 0x81425686890af5 0x3fc1c644cf825a) (w 0xc940758176871b 0x121c31d84cf071a 0x3242d182bd0a7e 0xdbc17241778262)))))) (q (q (q (q (q (w 0x9e433e432583ba 0x4c4267c23b071b 0x149e31f88e289e7 0xb941b6839702c1) (w 0x185c26984f303ba 0x281c07582bd0d9a 0x1bfc48f41618a7e 0x2db455f86768ad7)) (q (w 0x252447188650c2f 0x1f6c32689151136 0x18fc40a466f8ad6 0x19b6337866c8cfb) (w 0x2a6c1aa838d1501 0x4c415e82f91792 0x2a6c19584ce86ab 0x3ac09882bd134a))) (q (q (w 0x2bd21c6c53f140e 0xcac0b0813105e2 0xcae1c6853f140e 0x112c0da853902f9) (w 0xb6405a80b10796 0xcac1b6824b04aa 0x1dc0658a070916 0xbc42bd827b000e)) (q (w 0x2c098853f071a 0x48407583550cda 0x5dc0b081030232 0x15f42d185a50b4e) (w 0x14d41d040cb8192 0x130429b84ed09e2 0xb942ab81dd0942 0x15f415e866d0196)))) (q (q (q (w 0x122c0bb85a50b46 0x46403b81210206 0x32400585a702c2 0x32e0758355000e) (w 0x1f0c15d891f0525 0x24437f87291486 0x14d43ed87d90fae 0x193429b84ed09e2)) (q (w 0x77439b84a10982 0xcdc17281bb0aae 0x168c2be82bd0196 0x40c24581770b4a) (w 0x58408c80770242 0x1c064800b0b4e 0x19ea048c0eb06aa 0x18fc42b40cb89ea))) (q (q (w 0x58631f888c8243 0xf2c4de81dd1a0d 0x7745c241778a7e 0x320bec37b1502) (w 0x15ec125c6090f26 0xaf40bb8131040a 0x47459041318a7e 0x17bc1ae84f28527)) (q (w 0x77c5fa860f05ca 0x4c43b180ff1a9e 0x168c15e853f02ee 0x24604880c90b4a) (w 0x57c6d98e130195 0x194c048853f137a 0x1f6a064c00d0bda 0xe1439b864d0ad6))))) (q (q (q (q (w 0x337c21d84790d2e 0x382427685610376 0x47409681270982 0x33d400680910206) (w 0x14fc2bb857d15e2 0xe5c05240cb840a 0x10ec23c807900a2 0x1a3c25640a589da)) (q (w 0x2942608487023b 0x8142bd860b15e2 0x24429f856119be 0x29d447240a599ea) (w 0x2db2093c2cf0fbe 0x2284459888311f6 0x1d6c3a28127116e 0x313a098c64d0fb6))) (q (q (w 0x238c491829108d2 0xe14098889b1292 0x15f400684d709ee 0x8142bd85fb0aee) (w 0x33144414131897a 0x1d143e181271166 0x49e32687db0fae 0x235c41885071335)) (q (w 0x2284472885111aa 0x1f7c4344127824e 0x211448a892310ca 0x49c45a88e3129a) (w 0x58c057817f070a 0x1ec033809900a2 0x12f4098843b08b6 0x78411880a50966)))) (q (q (q (w 0x15840dd8e1319be 0x33d400680911c12 0x17ec2bb857d15e2 0x32c102853f0af6) (w 0x343d387630192 0x38242ad40678ec6 0x26f2052c5f10133 0x10ea057ccbb03aa)) (q (w 0x1034047817f0a76 0x12840b185f10202 0x27241cb82c3137a 0x13b4057831d15fa) (w 0xe14048853f1c12 0x12ec102800d009a 0x3192057c76300ce 0x335c70487fb1916))) (q (q (w 0xf9c04880af0982 0x19e3b18067009a 0x3232057c63f122d 0x1fea064c20507ca) (w 0x14fc70480991952 0x10d463240cb8b4a 0xb0c4d941018872 0x4c62d28376824f)) (q (w 0x77c17082c102f1 0x6b443c416385ce 0x14c426c8cf282ef 0x213a0efccef0a5e) (w 0x2172102c9bd0c82 0xaee2c488f10122 0x32e40ee805f1095 0x209c19b80fd05ca)))))))) (q (q (q (q (q (q (q (w 0xaf415d8997103e 0xe7425182050dae 0x1bca090c84d0242 0x169c6124205937e) (w 0x73e08f81ce8577 0x57216cc0fd0625 0x1a5457b415d858e 0x5f61c0817c858f)) (q (w 0x2202178c69906d1 0x1a5416b43138d2a 0x8ae349822a85af 0x14b2195c3d715c5) (w 0x6ac14f43558b1a 0xd7606c8e64853f 0x1b121b4c59b1b99 0x9b405343778b32))) (q (q (w 0x24ea059c0bb0166 0x1624462426d8b12 0x6e443f83288703 0xa862e182a0871b) (w 0xe8635086590c65 0x15d2145c34b0515 0x9a631784d104d2 0x252a206c5891079)) (q (w 0x243b1443b8b36 0x5560aa81510897 0x199a267c6b316b1 0x286c64944f3898a) (w 0x14d63648a328a5b 0x10761fe841d07f5 0x9d229bc5991ab1 0xa3c4f04275958e)))) (q (q (q (w 0x14ee0e086ca8a73 0x12fc25980af1299 0x155e15e82f6815f 0x2ad22b5c4f917d9) (w 0x2432307cc170826 0x140c53f46338122 0x22bc1cb815b0242 0xec461e843f1146)) (q (w 0x126400d8a4300ca 0x2fc24384ad07aa 0x261c29784ff17fe 0x4bc60c864d0fb2) (w 0x183a090c8b50206 0x48444f81110d8e 0x12645ff801b017e 0x14bc27f84ad07aa))) (q (q (w 0x258c4c3832117ca 0x1f443ec875b0e52 0x22d460c864d0fb6 0x121c08188a3115e) (w 0x2612090c4b1025e 0x1414280840516c6 0x10e42fc415b8b8e 0x13fc297425984b2)) (q (w 0xddc0328b668873 0x250c2c9864d0fae 0x22a221fcb61116a 0x228421f85c7895e) (w 0x2d8445a8943175e 0x17e61e18498887f 0x4bc25787ab1151 0x2dba336c9430c1f))))) (q (q (q (q (w 0x138c234861d097e 0x10fc2e885930412 0x19b445a8e770522 0x22a423489728cdf) (w 0x17442c9866f173a 0x10fe3368291087e 0x10fe21f8baf1141 0x1fea336c3d71799)) (q (w 0x79c0dd8af1151a 0x27a44ff821317c2 0xabc151421380ca 0x19be1a684308547) (w 0x1a261a684e31bd1 0x1a3e283879718fd 0x28ea362ce4518e5 0x379c66b46c988b6))) (q (q (w 0x1f0239bc89f0d9b 0x31bc2fd8cc50426 0x1dee2cf829108d2 0x220c3bd843f1155) (w 0x1b9c45986470e6e 0x192c5bb88a11152 0x1cde25d88a71016 0x1e4e66b84ab19e9)) (q (w 0x1f2a39bc4b10e6d 0x26ec5798afd019e 0x375c1838685072e 0x229c323889f19ae) (w 0x10fc44185ad0962 0x22a43258b771142 0x14fc45586370976 0x375a067c4bf0e6e)))) (q (q (q (w 0x1b244e747378d36 0x17fc27f8ccf137a 0x1cdc441869b1766 0x16a425d88a91016) (w 0x229c52088a71166 0x33e25f80cf0962 0x29dc706852b0fc1 0x22b23cac6230d96)) (q (w 0xe8a067c0cf16be 0x22d23cbc8a111f6 0x78a3efc0cf1286 0x1bc437411d823a) (w 0x1f7c08e83e70f96 0xe9c13e82950fe6 0x26f467d87db0eb6 0x22cc16286371392))) (q (q (w 0x33c45a83851142 0x4760ff82f71616 0x23dc0ea8da70f95 0x2c2c08e85a702be) (w 0xbdc4de8637058a 0x2f9c656411d83fe 0x78e459815f99f6 0x213606788b50552)) (q (w 0x213411085ab03c5 0x1c4037880b0fe6 0x40c0ff80cf116a 0x47c4a141e3823a) (w 0xa9c3f9884d1016 0x47408181ff043e 0x250a3f9c0cf116a 0x78c3e5c7cb024a)))))) (q (q (q (q (q (w 0x22d408e87f30082 0x1043e541e3819e 0x29ba3e5c0cf116a 0x22cc3ef8d0d025a) (w 0x78c0e987cb13be 0x4764de811d03fe 0x22cc067860f1169 0x152452d83f683c7)) (q (w 0x338427b8cc88a93 0xaa42a483c305b2 0x290c45589bd0f2e 0x1f443ec875b0f4a) (w 0xf8445b864d0fb6 0x16ac6d183d507ce 0x78c5a185ff1b1a 0x22d408e830103fe))) (q (q (w 0xfb445a411d819e 0x23fa08ec11d019e 0x33c45a8aff1aae 0x78c08e894283c7) (w 0x47606788b503fe 0x78e11d84d11441 0x2ebc450812115c1 0x12cc40584af1152)) (q (w 0x4845f3829a8243 0x2f2c45b80cf116a 0x19343ec89870872 0x22cc2ff812f1832) (w 0x22d41f688ab087e 0x250c2e38883019e 0x300408e80cf116a 0xe8a08ec0cf116a)))) (q (q (q (w 0x3040c44121869a 0x315411d412f812e 0xfb60888de48603 0x33c45a811d181d) (w 0x4762298416819f 0x2454621863d0c65 0x10e654080ce882f 0x307a21fc42114bd)) (q (w 0x3022229c5110a2a 0x168c62b451181d6 0x141c4e745158a7e 0x2c6467282e68a93) (w 0xd5c14f809c8b8f 0xa7e5148a32813b 0x2e22307cce71201 0x2fac0b646338a3e))) (q (q (w 0xde61bc80ce8f2f 0x1f2e62980e50ec5 0x1f7e07d80e90ec5 0x4c23f9c0d903d5) (w 0x2d7417341318bfe 0xd961b287e712fe 0x24da3f3c63f1225 0xbe4067480b8c7a)) (q (w 0x4b4092876285f3 0x21a631f8b10909b 0x6820a5c14b019d 0x134c19a84a11c8e) (w 0x20920d0c1810c62 0x18fc48540af815e 0x134e24f87fa866b 0x156a437c69f18e1))))) (q (q (q (q (w 0x230410d861f093e 0x1ac6638853f0d62 0xc9c417819f02fd 0x30ec526884f09c6) (w 0x38645c88a2f0fea 0x23046f784690436 0x12fc25d8497101a 0x31944fc81b9086e)) (q (w 0xd1c35888cb093e 0x14fc2d680d5119e 0x21bc45c8c71117e 0x134c0ec80cf03aa) (w 0x22fc26981d90d56 0x26d43a98cec82ff 0xc4445c834705aa 0xb7401581e1019e))) (q (q (w 0x31943fd82530376 0x1fea015c0d5093e 0xb762d2853f1b8e 0x2946c4449783c2) (w 0xc3c3bd8884814b 0xc34465880d1382 0x12fc25888bf0046 0x2fcc45c449f8b4a)) (q (w 0x12c445f8023093e 0x232a24fc5a5097e 0x299a269c8b90ef6 0x1a7c32b449f893e) (w 0x13be27783a88caf 0x1ecc2458acd1c65 0x9f414a87f50f76 0x135c271882f09de)))) (q (q (q (w 0x30ea355c2bb144e 0x26424d849518f2 0xd1c35585cf0ab6 0x17ec24f88cf019e) (w 0x12c40bf86571172 0x86c33f86831c8a 0x232c23485a50a7e 0x19fe533864f1a62)) (q (w 0x37442ae825705b9 0x34c46e2867f03b2 0x169429f864f02fe 0x2c1a0bfc4b1093e) (w 0x2e441958e0d01be 0x67c42788490a0e 0xa5441787f5071a 0x13bc26b84e309b2))) (q (q (w 0x232c2348965144e 0x33c1a388c71176 0x1b9c2e788cf1172 0x3864196824a85bb) (w 0xf2c0ea82171b5a 0xac16e855b0aba 0x195c0bf8c711386 0x12fc258880d117e)) (q (w 0x86c2fd849f119e 0xae2d2853f14ce 0x5fe26886590149 0x8c405282c91c79) (w 0x9d40058005092e 0x4c4015849f02fe 0x299c10d860b1c8a 0x29625885a50a7e))))))) (q (q (q (q (w 0x134a0bfc4b1117d 0x299c25f880d0dce 0x2f7c01588850a7e 0x2d5a015c0a50b4a) (w 0x17ec234859f18ce 0x2962d2853f0436 0x244c16ec77b1119 0xcb62d2853f0ae6)) (q (w 0x127e16880d91a71 0x212c27186d31055 0x257c4c3895d1466 0x222424f873b0e86) (w 0x127e1a385430ef6 0x31a419683d506bd 0x4c44a58091019e 0x27a41fb44d1913a))) (q (q (w 0x33144fc87c10786 0x19c234859f0816 0x17ec25f8d271012 0x4c42d2853f0436) (w 0x31a41ea83e50016 0xc243428c7089a7 0x193e2d2853f0436 0x196472280cb19f9)) (q (w 0x134c3b1864f140e 0x134e098853f0122 0x134a327c4bf1049 0x3a269c53f0d9a) (w 0x281c32c8e450196 0x2262065c0910a7e 0x134424f88631a92 0xcb41ea8067072e)))) (q (q (q (w 0x1d8c0188c6907ca 0x4cc24b823d0196 0x24406786cd09a6 0x19e25881310a7e) (w 0x19c1e787a718c9 0x4c42d2853f141e 0x1e4c366406780ce 0x170433c432d8a7e)) (q (w 0x1f1c4c384ef066e 0xcb416e43cf8c32 0x19c01188151226 0xac25f84b10122) (w 0x19e0158067061a 0x391456382ed0aed 0x14fc10d868518e2 0x256c42942dd8b4a))) (q (q (w 0x128c16e8c6907aa 0xb76196888700ca 0x2963b987c30149 0xb741f2c4bf101d) (w 0x19e033802b0e7a 0x19c16ec30310dd 0x12ec49240678056 0x283c0658762892f)) (q (w 0x32e2d2853f0796 0x167c10987c10c29 0x31a40658c650b9e 0x248444782910bf6) (w 0x65c2dd11ae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,153933305790469),(15,515044718533180521813973803150),(17,1139537711398584407),(21,1121523316177682486),(26,812187197062890234389511913540),(27,1288081172555055111),(42,1261055727171215367),(44,10920940892388331929607),(47,8412530502476195242009),(51,1121523316176986166),(54,55616491367525793297211525),(60,92369178460297),(61,131956429430928),(62,12101532540045589946385),(63,5517478972235631742642921981149188),(70,539804123523457941504101761078),(72,127008962437301),(76,8707908163813708087502),(78,4462608014786180301107984052879496),(82,1052324297548271392827778605064),(85,9445872513898734067886),(86,21476286529),(87,16912449560),(89,515045321926098099812703469702),(98,75566055071195379098886291),(99,619038332069011620116506788020),(100,1040455772629557383),(101,2810232856133999711983376377860013680694657049),(103,1474612),(104,337598494089150942925688286650964561297528),(105,7748474768760792842387),(112,1387164214124322821),(115,55012803184930330922893340),(119,7181353014),(124,6936804533563372576901),(128,1121523316177870989),(137,139103523110999),(139,8191322758108935422119),(142,15436669071),(144,175930249584669),(147,100617327878309),(151,389327891109150978405987316355696630562822),(152,136905372786917),(155,2213847993370768736264),(156,1544748417559986184),(163,76472675441731484377055377),(164,12101532542244747419653),(165,106115154288692),(166,139104395649205),(169,4169401036213244305413),(170,72543150154257864512987270),(172,9224371956933029240979),(173,1010265462141191375150966825026),(174,968376734893375635),(175,544997678996701201),(176,117659019452456),(177,69217939977471082215030897),(179,17614238568165740544017971682778382365),(182,981897982156210240),(183,14499438108649850052614),(184,3970011783516259728156154518444221234623823900),(186,1589800907581939737),(187,8892344075504718160017),(188,80273342496881),(190,125907034890421),(191,136901412175926),(197,136349643104280),(205,72845418376549429549342860),(208,41709335863394956913749609676515999884),(211,1085491220019667089),(216,14647012062339038109700),(219,548888),(220,138554573168781),(222,1387177408263987241),(223,89464348029149190027550728),(226,195719848075269),(227,11363649248705133256724),(228,107604728590813164038463493),(229,1031425481885761669),(230,10773348923201055662084),(231,824242854582845526),(239,7139717697535322645810782765695020),(241,1017928976788996268),(242,9150409285268282744855),(245,2150190453584585897409895756611588),(249,262474118076930293647676858374),(250,175938840830017),(257,72846340961487377543512196),(258,58488567378209362966962027421277470764),(261,10551758312384208519190),(268,16980418753),(269,9187550532977523703905),(277,139104932520117),(278,8892402629996791070865),(281,1040433780048076967),(283,1477237858758156356),(284,13135667104731418599501),(285,12483674284),(287,10773348927599706152964),(288,1711436584655921197),(289,824206564859781143),(291,504463087085592613),(293,8818584123005593862279),(300,138554371768461),(304,12987985065750416711748),(308,9261337509272361509036),(310,1135033558257049705),(311,72241877799447149084442760),(313,113260906135695),(314,574474002033391397286920388742),(315,1548465),(317,131402243891334),(321,175926222905361),(325,1441220604597739537),(326,15089945617330784911409),(329,8523224525002509590663),(331,277330607474187983474303238160),(332,16174817457),(333,25233924137),(335,508960090381361212),(336,1711473423597674603),(337,132503634845841),(341,1031445275376517253),(342,12101532530699741241369),(348,1477288986652958799),(349,127008962322565),(355,139104395690157),(363,1139543210768965815),(364,86321663098932),(365,1085494519158989007),(376,16980517057),(380,106115288719412),(384,515039277887367902867051651208),(390,9335174030110903541857),(393,1139543211976876213),(399,8117414157133750182035),(400,14020966716625669070893),(401,122060220711062),(402,9335083925129450070164),(404,5111711971772587458231506138464396),(405,53332153065494),(406,1121523316177690793),(408,1139543210634780829),(409,1044962122311327951),(410,125358687854692),(426,10920936392636995239961),(427,106115557081245),(430,391842307055493139),(431,279803768539670353421751623705),(434,76473413554707506147008660),(436,37783396483985288020410436),(442,562979092425809942),(443,128452537753131901211975688),(444,9261130317296189997108),(445,12953510060),(446,12953419935),(448,1035927977974374454),(451,16980345025),(454,5111761502976050173715964948095124),(457,1657456611449176161),(464,132506655138011),(466,1441214007528095761),(469,3837215527698396659737),(470,2398346971950914674708),(471,1139547059999326328),(472,12987985065750416695304),(474,80273342496835),(475,8120721449),(476,1139532215585407016),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(484,1459221259950268420),(487,42540427933751207661403473614834507824),(489,125358017388676),(495,12027736550504854511622),(497,7895909108658213396501),(498,136902083084312),(500,4169401060401426366472),(501,126457663250566),(502,1261038133911388167),(503,170158797070203461017491916287379673071620),(514,15053020595190753755202),(516,112709740839044),(518,1035913684323213340),(519,113809252466820),(521,2150098843603716459575852614696964),(522,120406322233476),(523,1117018616032043094),(524,887271256247050257),(526,99143871166988697640960004),(529,343046002966324820440256761756661417484385),(531,1040432130579177619),(535,594278926303732231058777817224),(536,4612194980717128024093),(540,106115557081140),(541,1135039055815188585),(543,208915598516293),(544,108312969494662),(547,66524816048169),(549,8855419053362740609158),(550,7637744768020833730696),(553,1013432526067826774),(555,2150158270771006118223683747127300),(563,111225344864159682825822285),(567,508960090381361169),(577,139104932700348),(578,77380587629366377950445736),(582,120410953269398),(584,711649014467035166),(587,138555176222816),(588,544974042382540825),(612,999917328870326343),(613,3837359667078345834504),(615,1121528813937238197),(629,9335169515514481582200),(633,1711436584253612092),(637,9335115471767049961629),(645,846777897163571353),(646,824258248953725061),(647,12913148744694349021214),(648,1135006621899997308),(650,1085494519158710445),(659,136352327458880),(662,1139548160517324957),(666,4169401060402500149270),(667,10920927384338698674184),(668,3837215523849904463880),(669,123615100264526885496700934),(670,933473892937211103989964414984),(672,15436906723),(676,29319661219434095207194646),(679,292766962805800968),(682,2150158270771006118226982751887364),(683,828762948898177174),(692,19949194611137382822494212),(693,1139528916379541661),(694,619042261483807790925434208406),(695,34156213156237184156172336),(696,567044850418962585529831628948),(697,8560329705974398378119),(703,279807093676109723846278717476),(733,193520556818511),(734,14906410425567597305885),(735,7896017197252722999317),(736,193528878342224),(739,8560320677882342318244),(740,66528037576798),(741,517249969057446105599272303691146228449284),(742,3984965149813216165956),(745,4169401061503622676521),(747,309519165997544756919495245870),(748,1603350193800781901),(749,123709420404822),(750,13429734148748914294828),(751,1004420927289032734),(756,126458937671767),(762,89464348029142593092001817),(763,1135039063399170220),(764,887275651743424537),(766,1648378493358686254),(775,2031683),(779,34155364430349063527063577),(781,75264155698159163523211305),(784,68916667739741308687400985),(785,15089828501747556081668),(789,6490633536406537321315891968909318),(793,1117015317564457080),(796,139100570427549),(804,136354542321750),(807,138555176222744),(814,1017933926738911415),(817,1711436585126076507),(820,37783101313557161721536541),(821,1878069770264682541),(822,12101532540046865457160),(823,4612194980717128065053),(827,1261055727171264537),(830,117657945710616),(836,4612122911576070422557),(839,3579082729298824781846),(843,1843224),(846,136904768757944),(851,139103053660188),(854,1157564208629350464),(855,122414069709916001290829830),(858,968382234062151812),(861,1751936540138848260),(862,123159664394295),(863,14647012049144898576388),(864,3579082717203525869585),(865,62870636653085369849487502),(866,1121528813870424278),(867,1823994134176776196),(868,9445818464106941096017),(869,1842008532686258180),(871,1445711009750097961),(872,1441220604597764125),(873,14698143901),(874,11843318661460032880688),(875,105565331497118),(876,139104060407996),(877,3350797),(878,130307430326404),(879,3318031),(880,3350799),(881,3481873),(882,544758600885731275451612209160),(883,136905372786914),(884,238047019081750),(885,3318037),(886,3350805),(887,247718871904206856),(888,212945636025492529259076435972),(889,262470492037476332793191841836),(892,270245116378267668),(894,3514649),(895,3547417),(898,292766962805817364),(899,3837283092686849622024),(900,76473081297118850762317849),(901,3383583),(902,3514655),(903,3547423),(904,1261038134985170951),(905,3252517),(907,3350821),(909,402913099930024543022337191212044221743110),(910,950360688727080999),(911,72544109497576523344003206),(913,35738154868772),(914,9445818464106941358256),(916,3547433),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,6490650879657268016648745269075997),(921,1842030525603495980),(922,132506655170695),(923,1121528813870047401),(924,136354877866039),(926,136902083264576),(927,3121461),(928,846776247694688403),(930,3547445),(931,3383607),(933,3547447),(934,307041169708493860410606764060),(935,61151627840759837748313717404443615249),(941,3547457),(942,12101532530699875459097),(944,3252549),(945,131951194325124),(948,3252551),(949,3318087),(950,8892393620598915989680),(952,37783101282018770190213128),(953,3481929),(954,163279154610184),(956,14942340130748496445506),(958,136902084051008),(959,3006815),(960,3318109),(961,80273342496875),(962,756685010740740136),(963,10920927384338228887577),(964,1026900988382969956),(965,277331515939669825596911108140),(966,864771401797632064),(967,1134987379439861884),(968,262472003637517751443241058334),(970,556767917331556939934404151844797021306884),(971,72846304058987636850163776),(975,3579091736498750930966),(976,963850593599782998),(978,3416421),(981,66528037576796),(985,819735405523927094),(987,1035908187637710950),(988,684627416702812184),(990,1445714860993978404),(993,3481969),(994,1008886589873487968),(997,4868342861151581260513422120894596),(998,16644489303),(1001,55617266225352479594782781),(1002,12138466566639385706544),(1006,1387164214594281513),(1007,131951932645510),(1008,3837283093786361249800),(1009,1878056573977665577),(1011,131955757621360),(1013,1117012568181407864),(1015,136905372795064),(1017,144296838723706290205792430200727596605444),(1021,1121523316177797284),(1022,1711436585125765173),(1027,13577366650332836798481),(1029,131956831363184),(1032,14942159953224739758086),(1033,1878060425221546020),(1039,66527433334844),(1044,1085473625417883808),(1046,34154552751081375735660552),(1050,9150409303414520447096),(1055,4612122919272651915293),(1056,33551602663459632861003820),(1060,819741999438700567),(1062,1080982120351064196),(1065,105565397712926),(1066,77380144857964061660651685),(1072,122113314174702019414540329),(1076,15436791929),(1077,626472923960282120206933213365),(1078,126455112474729),(1080,4612194980714644938793),(1081,1387164214124249093),(1082,89464348038143194538647559),(1083,84631596599101415626055688),(1085,1153058409375260841),(1086,1139547611097137321),(1093,140754468700333),(1099,1441214007528095789),(1106,77380587633869427754893516),(1112,38552236797052796731534861818641326246),(1117,1491011),(1118,25300574268),(1124,1441220607819128877),(1129,9187518980837935972488),(1135,10330568516986596392967),(1140,77380587507742247090569374),(1142,3837377668280903565332),(1144,1026907584580100126),(1146,1026920778719633462),(1148,14647106646730057334788),(1150,136902083346496),(1153,1116972980930379896),(1155,1135032458745421929),(1160,13577312602189103489072),(1172,8560329682331811217561),(1173,100615985537171),(1182,4169401057655667286038),(1183,6004321182859828938078344638955526),(1187,1657456611449176144),(1191,626473226892776309469433274421),(1192,68726725025852),(1193,2892057),(1194,1581228),(1195,3023205),(1196,3468379737509561810952),(1197,3579060201952221798408),(1198,12618009843414641926169),(1199,3383639),(1200,154485075001366),(1201,3416445),(1202,563012082338471996),(1203,194072191795292),(1204,563009333559541852),(1205,1071984270166614182),(1206,544759509646406076895413289100),(1207,12101573076290661130248),(1208,140754468831452),(1210,139104932954332),(1211,31433842382078812268707848),(1212,3579082725447514112020),(1213,1441187618913329169),(1214,1950087777387347973),(1215,139102986444981),(1216,141295566651456),(1217,9335137996365948010692),(1219,3514721),(1220,2892097),(1221,69823804943402543954854023),(1222,1139543212379906212),(1223,4169401061502011777044),(1224,229251731456020),(1225,1477237858623922246),(1226,1585329197751574557),(1227,563016480854646813),(1228,292764215570382870),(1229,563003286043926557),(1230,139104396026044),(1231,61151627840759840220177423281523654704),(1232,9445872508951536042172),(1233,7932928714643804070023),(1234,103366442524819),(1235,109413554888838),(1236,70124671222156655263531144),(1237,4612194980717128286268),(1238,136354877866071),(1239,1585335795895246877),(1240,126457864577158),(1241,12483698853),(1242,3416373),(1243,16644882519),(1244,1261037034399776787),(1245,8781695141206178586793),(1246,1499308),(1247,193522435891277),(1248,139104932921528),(1249,1153058409375244457),(1250,3449209),(1251,21542936680),(1252,950360688727212182),(1253,9335052421375286984858),(1254,16980385980),(1255,3579091732647842619414),(1256,563003283292266521),(1257,4169459613798484156464),(1258,34155880939183128199897108),(1259,1711436584387575837),(1260,154489773064252),(1261,68725986828317),(1262,139103389237426),(1265,1017933926738911410),(1267,3210003715043230949396),(1268,3449161),(1269,3837359668177857445896),(1270,1139543211305771167),(1271,3837359668177857462280),(1272,1153060609606779054),(1273,140754468847838),(1274,1396146124343336982),(1275,126454038454296),(1277,1121476580557750358),(1278,139100905971886),(1279,3449129),(1280,3023145),(1281,115461875015701),(1282,114856402490096809503858748),(1283,137454121574547),(1284,229256563753020),(1285,194072191664188),(1286,563003285909930044),(1288,15385071003414905135145),(1289,9335097462319832735908),(1290,828762948898160788),(1291,1139534964633067667),(1292,1139547611097325727),(1293,139100905914525),(1294,1035908187637710969),(1295,32644834507252272699064356),(1297,89464348029142593159110694),(1298,1878056573507633157),(1299,4612172460519632535612),(1300,23689961532),(1301,436900847075991612),(1302,563009331411722288),(1303,563012082338594876),(1304,35738154868756),(1305,193521630584924),(1306,633898146676441616215547707565),(1307,563003286044246076),(1308,111225344855152482161532945),(1309,9445818464106941382829),(1310,136355548889175),(1311,68723839246372),(1313,3514697),(1314,279805883348067319445595521032),(1315,633901471333153050184327495884),(1316,279805884528780543951089467400),(1317,34155733387751284634075144),(1319,9445602261634255151261),(1320,153941761531912),(1321,1787965337157812228),(1322,633901471333153050184327233708),(1323,1711436585461260333),(1324,139104395968732),(1326,3209981195944441618452),(1328,846777897297813668),(1329,1116972980930379863),(1330,117659018911784),(1332,12101573072442370629640),(1333,12101573072442370629657),(1336,1121496924677243028),(1337,3837359667078345818120),(1339,1787965337627672585),(1340,106115557154997),(1341,12101573076292473503812),(1342,131956697014313),(1343,14610298737421724516418),(1345,103915996954781),(1346,8855193813449732988937),(1347,34156213174255431157792848),(1348,34156139369260889183748144),(1349,1157562008733712484),(1351,990912328638914717),(1352,2531609),(1353,881501563393400291938766487556),(1354,4612194980717128286244),(1355,1121499673590669445),(1356,756695457309204614),(1357,828761849185280148),(1358,76169411014207791659450516),(1359,100067639189659),(1360,71333560125763489279221905),(1361,4169401048307872243732),(1362,4169180355983011160084),(1363,1139534964633034933),(1364,92368640614409),(1365,3579082725447514095624),(1366,9335097462319832473764),(1367,1585320400517718047),(1368,3481897),(1369,3726481016212118773782),(1370,10920940892388331929625),(1371,9335174022960856342696),(1373,1153058409375260853),(1374,3449113),(1376,10920981424784978264089),(1377,9187442420738211446838),(1378,136351656640599),(1379,117661570228358),(1380,1072087508490764745174706987016),(1381,154484940767252),(1383,8560320698774472663204),(1384,63475837468670134038831197),(1385,72845455265533977341075592),(1386,229252201357332),(1387,194067829268500),(1388,1044961022799282309),(1390,2398346971949840908296),(1391,2398346971950914674710),(1392,153934379556886),(1394,1261037034399662085),(1395,10920927384338228887560),(1396,8781695141208057888974),(1397,1153058409308233897),(1398,436900846270685244),(1399,1044962122512515238),(1400,1121523316177813670),(1401,963857191877664901),(1402,8523413684433733386406),(1404,30527775260712291088408584),(1405,1126024165750923445),(1408,8560329707621518287023),(1409,100617461989529),(1410,1044962122512392367),(1412,139104395731125),(1414,869278299288141848),(1415,193520556679197),(1417,153934245339143),(1418,1044962122310688903),(1419,828761849185288349),(1421,12101951378660031537177),(1422,13614206090334710210577),(1423,99143871166988698312605766),(1424,8523224525002509566087),(1425,933473892937211103989964546073),(1426,828762948898250902),(1427,1445724207446794300),(1428,1878069771674361916),(1429,139100905988277),(1430,1711436585125814331),(1431,121509860581509),(1432,66527433334832),(1433,9297978754048064987190),(1434,9298194926832661831741),(1435,8449613206687204286623),(1436,126454306889756),(1437,11678351519),(1438,125355601207437),(1439,1661896989560578108),(1440,122406174444903459155132420),(1442,1085494519158726825),(1443,8892375605650248040624),(1444,1153060608666992797),(1445,9150296695275450998807),(1446,626473226892253885865344344117),(1447,16644751553),(1448,125351036977206),(1449,846777897163571333),(1450,175926222905385),(1451,12101573076292473487368),(1453,10921215642753537744913),(1458,1139540462862303411),(1460,1261030437598470149),(1461,1585320401323122719),(1462,1441214007528095785),(1464,968389374981496855),(1466,968373436358566035),(1468,1396146123605008409),(1469,30225949706249592599789572),(1470,126458199769116),(1471,1117018059497611305),(1472,106115086336030),(1473,12952453150),(1475,136352394838046),(1477,138553901154391),(1478,126456722808896),(1479,66498484090639526938181777),(1480,3579060207449779937300),(1481,1261038134314082312),(1482,1085495069048881318),(1483,1950110317778518038),(1484,131956697145449),(1485,1153060609606656188),(1487,8412706209390170570900),(1488,105565331071040),(1489,1121527164670107874),(1491,1585329197751697485),(1492,1603340298196131876),(1493,3914958190338204665874511569297428),(1494,140754468716764),(1496,138550679928953),(1497,1121528813870366817),(1498,614076294861681134167680811156),(1499,138553901154425),(1500,68916889231285583149793437),(1501,120960709066900),(1502,247718872306884616),(1503,1711436585125814325),(1504,89464348029139843910148101),(1505,138551418126457),(1507,139104932954300),(1509,139104396099806),(1511,3088713),(1512,120960708026389),(1513,544992731194359816),(1514,138550747037726),(1515,31433842382079911780335624),(1516,13577312604387119833129),(1517,8191322758108935544991),(1518,120410952876103),(1519,136904768495797),(1520,10920940892388331913241),(1521,89464348029139844178714649),(1522,1711436584052072507),(1524,1135029716073283614),(1525,8892371100950639263949),(1526,990910128676315293),(1527,544992734885740552),(1528,168797668150216573936684183442075429158916),(1531,19949194611138482535448580),(1532,175930249584699),(1533,10551960975468025602070),(1534,262474118076966323544475885574),(1535,66523205148692),(1537,111225787599528250737033264),(1538,4169401061504629350441),(1539,544992733879042096),(1541,544992731194376212),(1542,117659958829142),(1544,1585335794821480477),(1545,7895918079571503816727),(1546,139104395952316),(1547,14905446628855839596585),(1549,14362787961),(1550,544997681681367081),(1551,981902380337037398),(1552,4219251282054889266484086431613062),(1555,122603667595361),(1556,16980385985),(1557,29058670652),(1558,99515802632220),(1559,1878060425221546052),(1560,9445872508401847353550),(1561,1044962120431952038),(1562,132503030718609),(1563,981886983952621719),(1564,16980517069),(1566,544992736026787920),(1567,126458199195703),(1568,193520556818449),(1569,16644751542),(1570,9335178533710866424028),(1571,9445872513900143747292),(1572,122105418783588687511167017),(1573,111225344855152483302383633),(1574,34156139369260889183625233),(1575,34156213156237184021954608),(1576,136354475016279),(1577,68915560935102388437680260),(1580,131952670613609),(1581,1153058409979633848),(1582,1585320400987488287),(1583,1062977070912282788),(1584,1139547611097505976),(1585,136905372770488),(1586,1121526065091354820),(1589,1589839395522650204),(1590,16980123805),(1591,1121527164602982497),(1592,1153058409308528824),(1594,1126026915805282482),(1595,4612194980714980483113),(1597,1261037034668236822),(1598,66498668580611457920770182),(1599,1585320401323089951),(1600,66528037576771),(1601,136354475982944),(1602,123159664599136),(1603,1153058959735447774),(1607,1153060609606557853),(1608,1387144422915022868),(1609,1139548160517439645),(1610,1126032413497737409),(1611,139104932970718),(1612,1139536062198317213),(1613,77380144857964063606808745),(1614,175926222856209),(1615,13577312602188096593959),(1616,1080994217999245484),(1617,8560329705973257412743),(1618,8523395679382683246727),(1619,9335137996365948010660),(1621,1261037035473543173),(1622,153933305790481),(1623,8191322758109539254407),(1624,1139548157295960173),(1625,9445746397715199426717),(1626,9445818463007429943504),(1627,9445818464107209818287),(1628,846777347407683732),(1630,1031427681043259561),(1631,1135039063399170237),(1632,2695489),(1633,8412530502474114867225),(1635,72845344589573134576918664),(1637,175926222954525),(1638,140754468200605),(1640,54504027159388398516486828024410636313),(1641,139104396026076),(1642,1139547611097530552),(1644,1139547611097522360),(1645,12102005474083972915225),(1648,124809335308436),(1652,126459139768420),(1653,1261055726500126728),(1654,175930249584693),(1655,193520556818509),(1656,139104395911375),(1659,1121496924677243037),(1660,9335137998564367016093),(1661,25233924209),(1663,131956831363177),(1664,76473413523137769741950997),(1665,1711436584387518493),(1666,6789217068525815013509),(1668,136900472651816),(1669,563003286044024861),(1670,968375087236694163),(1671,193520556802065),(1672,3800466176179530096665),(1673,4169432588352093732872),(1674,6198813155830516449320),(1675,136347495612440),(1676,623994626140793147029368209580),(1677,591805464999363113123472277638),(1678,8560329705974331129990),(1680,16710811672),(1681,8053768216),(1682,140754468397213),(1683,136905304703000),(1684,131957302001805),(1685,1139547611097129129),(1686,17614238573113873849913672600012554271),(1687,252559716987521837668862312452),(1688,136905372786872),(1689,71939646596753318401589398),(1690,8412679160296561352741),(1691,8892402627796626940069),(1693,103911969849409),(1694,8080394567646874599564),(1695,1008926177124515936),(1696,3657466509564609364549745593785629328673931268),(1697,100065759666200),(1698,106113073618968),(1699,292763114783580182),(1701,846777347407683748),(1702,8560329705974398263431),(1704,990907379897245829),(1705,11363757354888204820521),(1706,193520556695583),(1707,132506655170726),(1709,137454121533589),(1710,1071984270166999175),(1711,402911604467305548626650698080924291088388),(1712,7932928714643804045465),(1713,14906410425567597305909),(1714,132506655170758),(1715,14610330271413866733609),(1716,1387177408666705956),(1717,8117414157133615865989),(1718,1062977070778040357),(1719,125356607307840),(1720,8892375605650113880230),(1721,12101532534548031938567),(1722,61151627840759837453125275979012874288),(1727,1441203012411564053),(1728,7464832940408710983637451789680681),(1730,111225344855152482161532969),(1733,1035947774888738918),(1736,981897982156013608),(1737,1409183),(1738,123615100264518088329838596),(1739,6198808639032118452264),(1741,132503634845865),(1742,684615317376630808),(1744,77380587552798587014054061),(1745,1139543212379529385),(1746,1040432131384615062),(1750,75264155684703894810968198),(1752,1153060609606779063),(1753,1139536614974398628),(1754,57128534202862005302624392),(1755,139104932823228),(1756,1153060609606402205),(1758,8892375605650314879142),(1759,9150598490336890331256),(1760,9335137994716478873769),(1761,16980385975),(1765,9335174029560946065580),(1767,1139547610493132969),(1769,6789217066326523355284),(1770,1157562008867749952),(1771,1153058409308151977),(1772,616564265785070718620582330505),(1774,1950106469487812616),(1775,15089733919008555704326),(1776,8855261375690883407895),(1777,1117016417612955768),(1785,15436529751),(1787,1153058409173942441),(1788,9187564017384837398582),(1789,175929444278289),(1790,153933305774097),(1791,9150409285268954406999),(1792,12101532540045724098568),(1793,1261055726500126740),(1794,9334863232799689334808),(1795,1080963974248079414),(1796,125908712800453),(1797,15680241429891131383856),(1798,51682885181447),(1799,126456723087424),(1800,1044961022799651021),(1801,851279296895164548),(1802,1117024664285020265),(1803,8412724196295184293984),(1805,9150296695277598482455),(1806,2213847999418284015624),(1807,1747451636101980164),(1808,1387137825039876101),(1809,1139543212447031479),(1810,139100905988253),(1812,131953610137712),(1813,810742502202318983),(1814,1071984270166769703),(1815,1085497268072390820),(1816,8781695141206178603191),(1817,75566055071188231870718099),(1818,1116971880478351369),(1819,111229919670200760267186217),(1821,126458870366295),(1823,1121523863517585577),(1824,101167352160404),(1825,100617461899412),(1826,136904701681871),(1828,123616834497173789994262572),(1829,9334881263145949929620),(1830,125355600846953),(1831,72544109497576526230200526),(1832,126459139006569),(1833,124809201172684),(1834,1265567024185417748),(1835,3726481016211246317576),(1836,454892702174224404),(1837,1008928926440464542),(1838,1585320401457176585),(1839,1026926276277772352),(1840,1035908187637710935),(1841,1139547611097522359),(1843,2398315440155648008200),(1846,1062977070777999524),(1847,1035933475532513344),(1848,1387144422915022873),(1850,1035911485299957784),(1852,12101532525199028715525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c0f08005158d 0x39140488c650ff6 0x21646ee87768427 0x1942cf839707f6) (w 0x32c1ea82130786 0x2e8c4478921102e 0x12c425d85a50a7e 0x2422065c02b00ce)) (q (w 0x12c406582138976 0x84a065c4bf00ce 0x12c406584bf0046 0x19e01580670122) (w 0x19a065c73f177d 0xae015832d0262 0x19e2d6868510f5 0x234c11082a700e9))) (q (q (w 0x1d60ff83070b5a 0x235c16ec5911a25 0x4fa196c8e111b2 0x205c24b834713b2) (w 0x244c3478862893f 0x242c347885a89a3 0xcb424f84d105ba 0x1d4124822700a6)) (q (w 0xf4c21384a109ae 0x16b40ff8307077a 0x1d6563840707aa 0x92657981d31251) (w 0x30c54d8075019d 0x1a741cb8249077a 0x40c71f89bd1382 0x25ac02684ab0c6a)))) (q (q (q (w 0x19c4dd85751a66 0x16b4015830703fe 0x3f41cc8dd280cf 0x230c337882f00eb) (w 0x1a7c45c830f0056 0x233c46585ad1386 0x213a061c0671182 0x12c445f80c3127a)) (q (w 0x19c46588c107aa 0x9260fd8c328187 0x3e407386371945 0x5945418dd3162e) (w 0x19bc41740e78492 0x233c01588c301ce 0x22e418788cb1182 0x19c2d689c30d3e))) (q (q (w 0xc7c0bc40c38186 0xd1c4d540e79ad6 0x92634f8aea81f3 0xac46180f91172) (w 0x23e43ca432d819e 0x101438280df01b2 0x22e41a3832b14fe 0x203445f85910492)) (q (w 0x136426f84bf0962 0x22ec06180cf065a 0x233c01588c3118e 0x30e03388cb1182) (w 0x37c512876f16ad 0xcb62c8805d078e 0x1e8c213c75b19d9 0xcb4311815b093f))))) (q (q (q (q (w 0x231c45d84b1117e 0x2122268c8b9019e 0xc3c25888bf00ea 0x20bc25f880d09a2) (w 0x232c01588c30cde 0x22e406188cf1182 0x1a7c328407580ce 0x1d62d680750622)) (q (w 0x5fc2d68dcf0045 0x12ec0338075097e 0x1f044f48cd080cf 0x19bc1bb8d850df6) (w 0x17442c9805f08d2 0x29aa03ac2cb00ca 0x1dbc573871b007a 0x70c03285930e42))) (q (q (w 0x30e2808968807b 0x22e463b8075019d 0x134644288c31176 0xd4c1a082810de5) (w 0x30c54483c507ae 0x138c5398d13144e 0x174403284690b26 0xa062838b808187)) (q (w 0x1cb43e187b51b01 0x27bc29883d70f3a 0x198a1a0c06508d2 0xf143cc834112c6) (w 0x134414089eb0a62 0x22fc08988cf0ba2 0x12fc40680650962 0x22ec2b288c108d2)))) (q (q (q (w 0x19c4428593118e 0x12ec01588c31196 0xc24181880e8503 0x73c59081788683) (w 0x39615e80f301ca 0xeb2079c34b0e65 0x1ba43f441798522 0x210c271834d0cce)) (q (w 0xe144708de1162e 0xaf41ca894b1242 0x248455b805f05fe 0x33b20e7cd271132) (w 0x2b841a9c6fd0eb2 0x23821e2c94b1bc2 0x73c06783c5070a 0x44c44c82810976))) (q (q (w 0x77a0e7c02b00ce 0x2fe41d4828704fe 0x73e0e78d26878b 0x244a1e2c5070789) (w 0x33b20e7c1cf0962 0x20b21ebc3470d9e 0x261c29884d1894a 0x1d64234806506be)) (q (w 0x31dc1a38b6d1216 0x12943ce853089a7 0x1941af837712ee 0x24c448b81c308d2) (w 0x32c2252c4d30522 0x128430e83370c62 0xf0c3e484f916da 0x2b2406a85bf0eae)))))) (q (q (q (q (q (w 0x19452283771492 0x8c69a890b08d2 0x12960678291094a 0x174419f8a110079) (w 0x1c24472803d90e2 0x129446c88dd1586 0xc240e780670aca 0xa0417f80cf0606)) (q (w 0x2092269c02b14fa 0xd0440a8c770046 0x73c01584d31032 0xa0417f80cf0612) (w 0x13be3368d4089a7 0x14061a38b290edd 0x13bc08480d9026d 0xd1c23485910a02))) (q (q (w 0x4de07c84d9065a 0x1ff430e8e4902b5 0x1bfc4b187c30f46 0x29fa277c6f70df6) (w 0x36409a8a770656 0x188c56b815a826b 0x56e19683470276 0x1bdc27789b5038d)) (q (w 0x136409b813502b6 0xd1c2e880f912ca 0x11a4384889d01f3 0x2024443888d0b22) (w 0x134c44a88891122 0xc240e780670056 0xa0417f80cf0606 0x148425641358962)))) (q (q (q (w 0x19bc415413787c2 0x71e02f80ce82b7 0x1522269ca79152d 0x35bc14044ef821e) (w 0xb2c2588133094a 0xac03381cf14fa 0x251c4ab8ba88a03 0x11a40e18565007a)) (q (w 0x2b2c09e403d839e 0x185603285498386 0x13bc472838310cd 0xe0e09982cb0e12) (w 0xe0c30cc38511a9 0x140401e84690502 0xb2c2588133094a 0xac53e8067039e))) (q (q (w 0xe0e0898d20807b 0xe0c1f28c770c9d 0xf40e7802b00ce 0xe0c25f88188707) (w 0xa0201ec02b007a 0x223201ec03d070a 0x164407c43838226 0xe1444340f988d2)) (q (w 0xa0425f880901f2 0x22744468889112a 0x22440e784b10706 0xf6033802b007a) (w 0xe5444e8b1702b5 0x3e644882bd156e 0x134c62980d51755 0x12fc40480f9110e))))) (q (q (q (q (w 0x1a2207cc2bd111a 0x20ec0adc29108d2 0x138c334438391b2 0xf94419807487cb) (w 0x19bc40140758ba2 0x20c203ac07507cb 0x203c46888dd0186 0x2c5c25f838300ea)) (q (w 0x3e41c282bd072a 0x219c37d887680eb 0x11a403284ef06ee 0x1d449880af11ca) (w 0x1d655b838501f2 0x11a46c288130f7d 0x20540728a710376 0x245c02f85930ba2))) (q (q (w 0xe1403a88d51216 0xf406780f9156e 0x19c01581350962 0x26f201ec1cf0502) (w 0xaf414987cb1a0a 0xd3458b883880eb 0x164c5f087211652 0xeb2061c291057a)) (q (w 0x2984538833701aa 0x1d440b80c30376 0x223c14883951232 0x249203ac38511ae) (w 0x12c448480750226 0x1c8402a871a80eb 0x1940e185930dee 0xcfc25889091026)))) (q (q (q (w 0x164c48e856510e2 0x223c25f88170386 0x19c1408075019e 0xf448c81cf0ba2) (w 0x2422061c4bb0056 0x249401180e58962 0x1d425f80c301f3 0xf401581cf0502)) (q (w 0x3e203ac0670976 0xc0c06788d718ee 0x223c03a830905fe 0x12ec0e7803d1232) (w 0xf601580670502 0x44c24b834712f5 0x85455887570412 0x16640e1828f00c6))) (q (q (w 0x5bc47640679232 0x15946b9893f0e32 0x1d62cc81c300ca 0x4f446f81091abd) (w 0x2cbc67085768187 0x1f14040819b158e 0x35406c8d5f0062 0x1d41e183c70186)) (q (w 0x9f40f3819f1256 0x33ac5f0821110b2 0x159437b87210ede 0x16640e188eb1182) (w 0x1fe43f180651212 0x16a425f881700ce 0x24640898497068e 0xac2588909007a))))))) (q (q (q (q (q (q (w 0x19473388390412 0x24640e184bf102e 0x1acc62d40678056 0xf403388d70606) (w 0x1cdc44740679182 0x19e01e88c100ce 0x19c06782ff1a61 0x60a033c03d1182)) (q (w 0x12ec03340759506 0x12e402f880c80cf 0x38b455940c3917e 0x2e0c4ad810f07aa) (w 0x12fc406831500ca 0x16a42b28df90bfe 0x82401588c3007a 0x3e60bf80670596))) (q (q (w 0x2cea061c0c3019d 0x213c22d83991476 0x295209ac95b13de 0x2a0c13e82e510aa) (w 0x15e40f382710756 0x166407e813507aa 0x4d62ff80651186 0x4d44178b33107d)) (q (w 0x2ecc37384ff0c6e 0x30c32f84bf101a 0x33c26788b90056 0x19c01e85a901f2) (w 0x2baa061c03d0d36 0x30c442803d0d66 0xf42b28df881f3 0x14c422d8cb4826b)))) (q (q (q (w 0x25443ac85cf130e 0x2ecc34d84ff19da 0xd1c033803d0b52 0x221409a830f019e) (w 0x30e07c88b90186 0x44c25f830f0045 0xf42d48cd50056 0x30e0bf80c3119e)) (q (w 0x398c01e40f99bae 0x256c43341358186 0x17fc718839707aa 0x2274327891700ca) (w 0x16a403384b1026a 0x30c01e8c5b01f2 0xd1c3f186f6826b 0x2b9c5898d5e82ff))) (q (q (w 0x33b20e7c0650b32 0x5fc0e78ab10eae 0x19470e80d901be 0x239c69a8ac3068e) (w 0xac2b2888d1216 0x33c09a8c5b01f2 0xf42d480c31576 0xd020e7cd210962)) (q (w 0x16a455d80cf1aa6 0x20240158819026a 0x30c62d830901f2 0xe5c0614215807a) (w 0x1d4c1e288050503 0x8543a189b5130e 0x3e440481b7039e 0xd1c0338309103a))))) (q (q (q (q (w 0x2aec0678c5b0682 0x4d401e85a90186 0x8564da8d68826b 0x116c032859913dd) (w 0x28ec425885b07aa 0x26f414084ff1c62 0x16a40158bb30bfe 0xf462d80f900ce)) (q (w 0x1e7a015c1350186 0x38c451d83d508b6 0x30c2d485ff137a 0x43c283803d18b6) (w 0x19c09a802b039e 0x18041f085788057 0xf434d802a80cf 0xf616087408057))) (q (q (w 0x1572061c6470055 0x19441640f98c3e 0x32fc2e34135869a 0x14fc2ae87fb0796) (w 0xad436b8a54839f 0xa4e54788508503 0x23c0c181950301 0x7640e7408f89ee)) (q (w 0x12c43238814832b 0xc0e0618d20839f 0x8cc11d826f0ae9 0x22ec1a783ee84df) (w 0x2b3c3fd430985d2 0xba468d8ba28683 0x14745d943838056 0x3de07b80ce875b)))) (q (q (q (w 0x1d321e3c5ed0131 0x2eb21f7c531098a 0x13e441b44a58d26 0x133e08a8c128973) (w 0x2272269c009077d 0x330c53245019b2e 0x171e14886d08a3b 0x112a300c501110d)) (q (w 0x1884484444b801a 0x112e007844a8c3f 0xd062d2853f0681 0x18c6304851f13e5) (w 0xac327c4b10d79 0xa245f146578976 0x17c2d28bde8513 0x342406786570606))) (q (q (w 0x17e01586470492 0x2f62336c46b0ffd 0xa262cf82891402 0x374a33fc05f0e79) (w 0x3e4637468381fa 0x270c32b853f03b2 0x33a07cc5ad019e 0x30c33f468581fa)) (q (w 0x18dc54d84228cff 0x16b432b821b0d0a 0x3e4067830f10fa 0x3e4301868281f3) (w 0x1a0a07cc0cf061e 0x2ca4431442384f2 0x2af45c9886710b6 0x14c3a987550732)))))) (q (q (q (q (q (w 0xcdc1b889a90746 0x374c17081fb04d6 0x31bc10d86850c6e 0xc3c33f80f90846) (w 0x33c181802b0b5a 0x12c428e40f98cae 0x195c0678c6f0437 0x108e015830301f2)) (q (w 0x364c369808f0895 0x3e410d86568a3b 0x180e067802b0606 0x92c24981010301) (w 0xe6c15f832f18ea 0x12c407e83830a3a 0x3e402f802b05d2 0x14fc06782791506))) (q (q (w 0x108c34586090c06 0x4042d2821a8203 0xc0c07c8657019e 0x9f44cc41018056) (w 0x212c0f38725021a 0x147c2918b951b22 0x191c30f84a90a32 0x3e429480cf110e)) (q (w 0x16a4015805f0606 0x2ecc2ff81310d36 0x4c466181010cae 0xac1818657019e) (w 0x3426940f98202 0x186c36289128203 0x30c31088d5111a 0x17c32b80cf0606)))) (q (q (q (w 0xc3c69841318962 0x65210dc131019e 0x6562d680cf061e 0x2354489866f1215) (w 0x6542588917106e 0x16b410d8dcf0186 0x17c32b80cf0262 0x1334225405f81f2)) (q (w 0x194c34984830cf2 0x4c62df8e5681f3 0x65612f826713a5 0x223427c80650261) (w 0x1c244858249070e 0xc0c099805f0596 0x307c50c89128263 0x135c27384f51466))) (q (q (w 0xe643a1898713e2 0x351c1a284cf05a2 0x1a4c01585bf106e 0x235425d89090ca6) (w 0x17c16587090262 0x22c210dc3030266 0x33645ca8315089e 0x229413582710b52)) (q (w 0x36e45d6888b1cb6 0x12ec10d8ccd09f2 0x17c165802b05d2 0x194c34983030266) (w 0x38ac10341318262 0x31c410dcaf1042e 0x17bc33984510c1a 0x13d463287fb183e))))) (q (q (q (q (w 0xac174849b09ce 0x1c2425d890918de 0xc0c099805f0596 0x183410d42678262) (w 0xb2c01582e908a2 0xaec13a421b80be 0x92a135c53f000a 0x2eb407c85ed064e)) (q (w 0x14fc6d0823b12ea 0x195463a424b8b4a 0x17b460f42bb8912 0x8d416482bb0132) (w 0x85c6d6800b0496 0x368410d826b03c2 0x1c2401582e918e2 0xc0c099805f0596))) (q (q (w 0x31bc34985a50a7e 0x4c425d8909061a 0x4cc02f82cb0e12 0x4c210dc2670606) (w 0xd6433c424b9c8a 0x2c46a82c90d52 0xba444682750c36 0x17c16587090056)) (q (w 0x169429f83030266 0x3e619380f88017 0x3e41198dd904dd 0xaec54f89cb0016) (w 0x12541258c1f0caa 0x86c1a087fb155a 0x2424186891304ce 0x4c429f85a50976)))) (q (q (q (w 0xb2c384802b05d2 0x2e181813300be 0x1745728a9110e5 0x2e258800a81f3) (w 0x2aca07cc0df01f1 0x112a098c11103da 0xe1c0f6c4e709ea 0x37c02d85488437)) (q (w 0xd1c06582ce8467 0x4fc06c8a768197 0x2acc06c83088497 0x1bdc3f1810d0c2a) (w 0x8ce086823315c2 0x254451f85cf1ad9 0x1694133c53f068e 0x17c00584b1122e))) (q (q (w 0x2b8405286fa84d7 0x924489888d00ca 0x242401584cf0d8a 0x9ac46a83030976) (w 0xe2c46a40a58962 0x29605284b104d6 0x112424083110501 0x396c1198a47111a)) (q (w 0x17c01582e910ae 0xc0c487800b122e 0x17fc69880a51216 0x12c425d89091766) (w 0x394a135c69b0b52 0x14946c983151936 0x1a6c13583ad0716 0x1b9c69885ff1766)))))))) (q (q (q (q (q (q (q (w 0xc0c099802b05d2 0x12ec484805f0596 0x287a135c5a90962 0xcfc52984131ace) (w 0x21c4144813101b2 0xba445d81c31cb2 0x2542098c5d10b22 0x92446a826f868e)) (q (w 0x17441968131111a 0x242c135891308d2 0x243c25d8909014a 0xac02f84b1122e) (w 0x34ba005c00b0606 0x30c005402b9626 0x17e3958e1e8017 0x1b2052c30f019d))) (q (q (w 0x3802036c19f0236 0x2232061c7f11552 0x33a098c4b10c86 0x14646c8424986c6) (w 0x9d62718a0c84d7 0x4c600581311125 0xa060ee836105bd 0xa2607d83cd1775)) (q (w 0x226a15dcad1019d 0x26e2181c1310c82 0x29fc36583098d7e 0x2212186c509080a) (w 0x12cc0b0430f870a 0x2262196c809064f 0x2d4c067432f8b92 0xc0e181830e8683)))) (q (q (q (w 0x4f602e80df0279 0x224a187c4af02c1 0xb6c72643638c7a 0x1144d8438390da) (w 0x47404286c30162 0x35ac18f87848737 0x4ec5fd812e863f 0x17402b8a770d7e)) (q (w 0x364461c889c825f 0x33a1d6c4c309b2 0xf0c02b8bed061a 0x2c7c1fb83fd0292) (w 0x135c3ed86ff0a56 0x5263ec8a431326 0x50409f801b0d7d 0x1d7c0a4812f07f6))) (q (q (w 0x1cac53f83a70dc2 0x1c3c37f875b080a 0x1f6452189930fb6 0x13141d6832e825f) (w 0x22544448d55025e 0x290c06180a9130e 0xc0c443864d0fb2 0x34ec18f414987aa)) (q (w 0x30c0a4884b033e 0x1f6452183d509ae 0x226c18188870c9a 0x5261f383e10016) (w 0x3544d38c91019d 0xfdc52c8a84861b 0x2eec1e184a907f6 0x135c3ed8745061a))))) (q (q (q (q (w 0x19343ec8a4307aa 0x2c44d8303110e 0x20ac271889d07ce 0x2c44d81610292) (w 0xf3469e8b9e8293 0x2cbc0408bbb0556 0xa8c180430d833e 0x1e1403b815d15a6)) (q (w 0xf841f3830d033e 0x3ec68a407788b6 0x5841f380770603 0xf5452180c30266) (w 0x52429987ab1132 0x226c32687d9130e 0x27b444e40778016 0x19343ed875b0242))) (q (q (w 0x39c4067800b1136 0x20ac3d588990e8a 0x1f6c0a4884b00ee 0x221c005889b0c9a) (w 0x2c44d81610606 0x2a6459e80b480ef 0x29c4428bb50122 0x97432080cf05b2)) (q (w 0x9f419b8501068e 0xc841d383a30de6 0x17fc5e5889d17ca 0x140c44683e107ce) (w 0x13fc03b818518fe 0x226422d845d08c6 0x5243d585330a5e 0x258c52189870186)))) (q (q (q (w 0x1f6c3e887d90eb6 0x2224005889b0c9a 0x221c1ea8133112a 0x30e413540778606) (w 0xd8a053ccf114b2 0x181c65b407780ee 0x48653b8ae48187 0x36420a4c5050b75)) (q (w 0xb0406741618a42 0xb0626c8a3684d7 0xffa03ac0fd00e9 0x30aa07ec43f08ca) (w 0xdb406742d9869a 0x7460e880ce863f 0x33a164c2cb0591 0xb8c06742df85be))) (q (q (w 0xb8617080ce85c7 0x33a17fc2ff019d 0xb94067432186c2 0xb9e17380ce85cb) (w 0x33a075c0eb019d 0xc2c06740ff81fe 0x75e0eb80ce8617 0x33a17dc2fb019d)) (q (w 0xaf406742fd85fa 0xafe15f80ce857b 0x33a197c35b019d 0x77406741d983b2) (w 0xc76165831c83bb 0xc5218cc2cb0631 0xb2c18b43158596 0x78616581e0862f)))))) (q (q (q (q (q (w 0x33a1adc371019d 0x2984067436186de 0xdb654180ce86c7 0x33a1b7c2cb153d) (w 0x2a6c06743719576 0xffe54e80ce875b 0x33a211c9fd019d 0x2c94067443f9656)) (q (w 0x113e5ba80ce8893 0x33a241c50d019d 0x27b4067414d829a 0x12565f680ce8927) (w 0x33a24dcbb5019d 0x25fc06744a99772 0x133e58b80ce899b 0x33a269cc2d019d))) (q (q (w 0x20a406745019612 0x143663e80ce8a0b 0x33a28eca15019d 0x32e4067452599ee) (w 0x16464d380ce8a93 0x33a2d2cbdf019d 0x352c06745a99aa2 0x16ee6d280ce8b5b)) (q (w 0x33a2dfccbd019d 0x21ac06746038c72 0x185672180ce8c1b 0x33a30dcdc1019d) (w 0xb2c38443138626 0x31e16580c68c3f 0x3812310ce4b019d 0x326406746398596)))) (q (q (q (w 0x195e43b80ce8cab 0x33a339c7d3019d 0x2ac067422b8456 0x8e16580228157) (w 0xca2285c50b019d 0x2bec06743298596 0x1a0e1658e128cff 0x33a347c9a5019d)) (q (w 0x244067469d954e 0x5f60be80ce8123 0x33a150c2cb0541 0x1c7c06746a99c82) (w 0xc9619280ce8d57 0x33a0b1c163019d 0xb2c1c641cb8396 0xe362ab80ce8597))) (q (q (w 0x33a2abc56b019d 0x105c067456b9606 0xf601e80ce882f 0x33a288c511019d) (w 0xd9406745158a2a 0xa0614080ce86cb 0x112a03ac075019d 0xfa2067c4e909ee)) (q (w 0x2c61f43e980ca 0x1ace06f8e208d63 0x26ec31a81170af1 0xf8428f83330c12) (w 0x18d6322880c822f 0x18ea35ec9b71229 0x28b232dc65b057e 0xcbc17246c3852a))))) (q (q (q (q (w 0xcf4079432f857e 0x8bc1268c2081e7 0x1b2e32088c48d8b 0x1b3632c85190d21) (w 0x37c5298cef14fd 0x1b9e04881c68dc3 0x166c46c879711c1 0x1ba600588e30b2a)) (q (w 0xd1c1a284b9122d 0x13e41f189d48973 0x10942ee46f38972 0x17761a38667177e) (w 0x1c260058c0d1219 0x2ca358c6b11229 0x25b4208840b08fe 0x14076806d0102))) (q (q (w 0x3482003c1a9000e 0x2f1a036c9150266 0x13fc2f785d3066e 0x348a076cc97137a) (w 0x9dc312471b8266 0x1cce15f8af48e3f 0x303230cc6191835 0x1cde005890d070a)) (q (w 0x186646a8619122a 0x59a39dc35115a9 0x1914466416789b6 0x394c2f080988e7b) (w 0x18f440d44fd89fa 0x1d0631e891a8e7f 0x206a3b7c63d1189 0x18fc41b46358c6a)))) (q (q (q (w 0x5b414988308ef7 0x13e427384fc82db 0x122c24481008527 0x122632189148203) (w 0x36c2245c33716d9 0x364227ec6530d0e 0x21b4726838317d6 0x1e4e0ee82e48707)) (q (w 0x1e5661a80810335 0x1d4c1818ced110d 0x1e7e1c18c588f2f 0x15142e78c5f1121) (w 0xb3c5df88930376 0xd1c326863d0afa 0x1e5c4da8303110e 0xea41228bbe859f))) (q (q (w 0x109c3ed4245868e 0xb3e1818887059e 0x32ba0b0c51b02c1 0x27c3f844278252) (w 0x30f422d846b08b2 0x22641c1860500ee 0x584187888f0f56 0x27e6c8863f111a)) (q (w 0x135c0c182511b25 0x2024325849b013e 0xb3c3428303064e 0x58418f8d9282c3) (w 0x1f43f84161859e 0x1f6413e8a43016e 0xcdc3268c070146 0x12a4726878500ea))))))) (q (q (q (q (q (q (w 0xf2c1e684350852 0x58427b84950786 0x20241818887090e 0x113c187888f064e) (w 0x1d631f888d059e 0x2aa42358e4d17dd 0x13dc24a83c30796 0xc3c447863f111a)) (q (w 0x2f3c03e40a38fe2 0x12541e1879f0c9a 0x18fc446830f111e 0x58426b809e82c3) (w 0x1d40cf87f10146 0x1b4c1938809059e 0x244436807680eb 0x1409683d3095a))) (q (q (w 0x126c18f89bc813f 0x38cc04f84410147 0x104420586590a32 0x121c187888f0c96) (w 0x223424a86851012 0xb4051409f8c7e 0x223424a86850c96 0x1e7c44640a38c7e)) (q (w 0x1ad425642518c7e 0x223424a84870146 0x223c12880770c7e 0xf7a051c809061e) (w 0x1da409f810b0c7a 0x13640978a7f07e2 0x13fc2978cef0a62 0x1bfc4c38d550146)))) (q (q (q (w 0x94432687db0fb2 0xb3c31f888d013e 0x1d44258641110a 0xc9c4048303110e) (w 0x2254444830f111e 0xbbc26740758152 0x1dc25684590142 0x226428f84750c0a)) (q (w 0x13a43d58d9104a2 0x121c03a84d709ee 0x221415e863f111a 0xc9c40482cf0c82) (w 0x30f203ac30f111e 0x223c26b84e904a2 0x27c0b040a1861e 0x1d43f8846b0142))) (q (q (w 0xc0c3208885059e 0xc3c44783271012 0x20ac30089d680eb 0xc3c447830300ea) (w 0x276c44340758cbe 0x27e187888f0606 0x56418082ab0f09 0x1cd427486590a32)) (q (w 0x19347268c5904a2 0x27c415863d1126 0x223403a87e5138a 0x8e444840758c7e) (w 0x1904442884d0556 0x12841e182370e9a 0x261c0818c0b01aa 0x131425687a51486))))) (q (q (q (q (w 0x1dc27f87d10fb2 0x31642e48cfb0f56 0x222444a80a71132 0x594187888f090e) (w 0x2274259880909f2 0x27e31f888d00ea 0x2860538cf10771 0x1282051c1030645)) (q (w 0x3545f880a78572 0x40c02e80570276 0x1bfc52183230a7a 0x135c27084db09fe) (w 0x172403b87db0fb2 0x31642348cfb0f56 0x222444a80a11132 0x227431f888d090e))) (q (q (w 0x223c04f882b00ea 0x226a03ac32d061e 0x121203ac0750262 0x49425640778d4a) (w 0x168402c409f891e 0x2860e7882280b3 0x4be25784bb1885 0x4c63f5800b1b15)) (q (w 0x176a011c0231359 0x1bda0acc6410c8e 0x1aba0b0c13b185e 0x190435841cf820e) (w 0xb3e6a6807484a3 0x26f2180c0fb0619 0xc0e21f836303a2 0x2062186c4af102d)))) (q (q (q (w 0x1ef41d3430f8b2a 0x126c03a81bb0522 0x203c342836d0a92 0x2542193c8190c96) (w 0x9bc407432d869a 0x200c1ca8327070a 0x203c40c85d1065a 0x33b4048426f870a)) (q (w 0x9bc4e38385101e 0xc9e2df807484df 0x9be2cd826f0e7d 0xc3c5a285a100e9) (w 0xe0e13788211cea 0x77e0ef8d551a59 0xbec26743b98bb2 0x10a615e8803072a))) (q (q (w 0x261c1d3827f0771 0x1f443ec875b0f4a 0x207c19e864d0fb6 0x6dc2148075061a) (w 0x20141c2880f103a 0xe0c4de823d072e 0x205439f80911032 0x8b440b430d8c7e)) (q (w 0xc3419689db0b9e 0xe3c1c2880f0546 0x9bc410873f0bfe 0x1d40318538845b) (w 0x3272031c1e703fe 0xbec110430d938e 0x1d42d58d9b03a2 0x8b43f68063061a)))))) (q (q (q (q (q (w 0x26f41c78385101e 0x1cfc1c1826f1042 0x8b61a3881e80c7 0xe14407838300c6) (w 0x2be4712883680c7 0x16bc0e380651216 0x2424325806d102a 0x20dc27c8db70976)) (q (w 0x19432288bf15f2 0x242c25d8909038e 0x192c03688150b5e 0x2b9a137c00b121a) (w 0x1bfc39481410fe6 0x2d242e7854b0f52 0x2054473890f00ca 0x1604352864b00da))) (q (q (w 0xcdc0e1800b121a 0xd1441b83430672 0x37c72a8caa861b 0xcdc4ce890b061a) (w 0xc36325806d102a 0x16e06f805b1c39 0x1b440a80651c39 0x34d4186c30d0c96)) (q (w 0xf8a196c209133a 0x192c036832d09f2 0x389445f432d9b6e 0x2c48683e30c8a) (w 0xc34196864b00da 0x17847368076861b 0xc340dd8d35065b 0x71a186c26f0412)))) (q (q (q (w 0x192c0368815065a 0xc3410484bb1212 0x1dd41aa432d84de 0x18ac41b433d80ca) (w 0x1bf43ab871109f2 0xd5419e87271562 0x1dc45f832d0376 0x9bc18681c706e2)) (q (w 0x2434473890f0412 0x1b440a86a50016 0x1de25d89090c96 0x1dc03a8d2b0e11) (w 0xe1445f40778c32 0x2c2dc89c084df 0x135c252430d80ee 0x17ec2b78c4f09fe))) (q (q (w 0x24342c380ed08d2 0x244c03a82910016 0xc3439b88d500ee 0x15fc2e78974861b) (w 0x24344858d350de6 0x244c325806d0016 0x1cdc46a807500ee 0x173c26b8974865b)) (q (w 0x3b42fd83cf189e 0x24342c38469065a 0x244c03a82910016 0x194c39b88d500ee) (w 0x3b618682ff0d26 0x5042b38e0b0df5 0x161c0328aa3154a 0x3b4109430d8522))))) (q (q (q (q (w 0x12e451440ed8e12 0x12ec26b89091466 0x244c384839513e2 0xcb6349865300ee) (w 0xcb6196873711a9 0x188219ec5cf150d 0xa7a055c0ab093a 0x396c19b88a509ae)) (q (w 0xe646e588e911aa 0x2ac11782350712 0x37dc45f81591212 0x1a4c19680a50456) (w 0x3b403b89130ca6 0x2ae2a3861280ef 0x1862076c46d1471 0x19044914159873a))) (q (q (w 0x12cc0ac42359182 0xcb6280836482b3 0xb9a114c22900e9 0x18dc17043558492) (w 0x7660ec80748707 0x310a1dcc4690cd9 0x5660ac84a3097e 0x5621e7c6411181)) (q (w 0x1ac03a4159870a 0xf8e320873880d7 0x3252112c22500e9 0x10a628f83330c5e) (w 0x8d221ac385079d 0x10d449142358016 0x30e469f443f8016 0xd1c0e885ac88db)))) (q (q (q (w 0x16544de881f066e 0x368c4928b451232 0x248c21f88d7046a 0x1b244de42358016) (w 0x1f64521875d0d0e 0x248c29f8e1700ea 0x15e41ea82350016 0x8d470b864d0bfe)) (q (w 0x121600589230a7e 0xb92056c0ad0e49 0x20e40dd83370d0a 0x1b4410783a91446) (w 0x70c34281b4841f 0x10dc2a580b719c2 0x189c2e782590866 0x9f414787f908f6))) (q (q (w 0x2b434a8925041e 0x1f443ad87290f4a 0x9cc69f864d0fb6 0x17fc08b85230a32) (w 0x18dc21f88d700ea 0x14fc48c82351c2e 0x12140f3800b1246 0x2c4918c85102e)) (q (w 0x15e466d8d36815b 0x133c34282ed05ca 0xd343ec88391486 0x19344928337068e) (w 0x321c1178695103e 0x14fc70b80ad137a 0x1d42ff862f0c6e 0x235c0058923046a))))))))) (q (q (q (q (q (q (q (q (w 0x24e2056c817087e 0x36d2107c5850b36 0xd04010842303ee 0x75c17d82bd0906) (w 0x7de71d89088043 0x163c42e809110b5 0xa441d342358b06 0x1d6c181807504b3)) (q (w 0x8d611a864d0fb6 0x8d611a84b110c9 0x1b9c176c63d10b9 0xbfc03a88650607) (w 0x12bc42c823505f6 0x219211ac8670946 0x8d442b863f0456 0x12d442c423590ce))) (q (q (w 0x1d408981c710ae 0x44e17f8d2b18c2 0x215c257830310b1 0x44c43280750c7e) (w 0xc0e433823510c6 0x7442a08a170475 0x16ec21183630b7e 0x1244092848f0892)) (q (w 0xc0c17d89a30042 0x44c432863f10ae 0xaf4433823510c6 0x44e3298b9a8043) (w 0xb0211ac5b11305 0x2c730430389e6 0x1d8a21bc7a10683 0x1e8221fc78f05e2)))) (q (q (q (w 0x12fc481863f0966 0x18fc32181308893 0x4c6204840f082a 0x10561df83bd0959) (w 0xfcc20287171525 0x14bc29884db08ba 0x261c587841509fe 0x1f64081805d0f4a)) (q (w 0x19346058bd30fa2 0x1d430d87890b2a 0xed41e0878317fe 0x11243dc84b11206) (w 0x4425787c50ec6 0x1e843c783bb0aae 0x124c47440118262 0x13fc34a814d0cb6))) (q (q (w 0x19343ec89870a5e 0x1d8c25889030782 0x1e8421f84af0f8a 0x35425084d70262) (w 0xeec1df878f0022 0x1654149878887e7 0x35425083f30afa 0x240c204840f0022)) (q (w 0x4c43d084af0962 0x1d8c1dd878f077e 0x1584341899c8023 0xf043b182350bc2) (w 0x1a9c25042358776 0x3052149c0d501ba 0xb4419b83450d4e 0x165432687db0e8a))))) (q (q (q (q (w 0x12c448182350f12 0x1e3409887a10ec6 0x1ee40088293087e 0x1e3c1df840f0892) (w 0x191c12840118776 0x8d60ac8b0c8263 0x187a128c00b1ba9 0x144c22942d18266)) (q (w 0xfce2038bea877f 0x2102204c5990be9 0x170c3c5440f8b8a 0x10fe1a38672882b) (w 0x1832073c19f01cd 0x69404e44538456 0x69634a871e813b 0x60a068c00b01a1))) (q (q (w 0x16d403a41a18342 0xa9615280748907 0x1d2153c2a700e9 0x74c03a42a98552) (w 0x7460e8807483a7 0x1d2158c2b100e9 0x16cc03a42b38566 0x123e2d88074890b)) (q (w 0x1d2248c5a700e9 0xc1c03a44938b56 0xc461888074860f 0x1d2185c30b00e9) (w 0xa7403a42b5856a 0x1ce0398074853b 0x1d2038c07100e9 0x1a403a406f80de)))) (q (q (q (w 0x75e0eb807480d3 0x1d2182c30500e9 0x7e403a42fb85f6 0x7ee0fd807483f3) (w 0x1d2100c20100e9 0x75403a41ff83fe 0x76e0ed807483ab 0x1d210ec21d00e9)) (q (w 0x7f403a4217842e 0x296052807483fb 0x1d2110c22100e9 0x89c03a421f843e) (w 0x1d61118074844f 0x782103c209040d 0x82403c41e18412 0x88e104831a80f3))) (q (q (w 0xc7218dc2090b71 0x82418c431d8412 0x82610483148633 0xc8a18ac4d916d5) (w 0x7642af449b8a46 0x157c12981e08953 0x7fc2bb44b58ab6 0x13ce31f87a08973)) (q (w 0x14065048a0305a9 0x258c28081bb1409 0x81e13882068a03 0x9c615e82fd0a15) (w 0x1d8a285c48f0951 0x172a101c3c10406 0x102429b8d690072 0x146e03281c30f0e)))))) (q (q (q (q (q (w 0x168c10881eb0f6d 0x12d41a7833f059a 0x36428d87890a02 0xed40328bff15c2) (w 0xf041dd87630f06 0x258c3a28729090e 0x1f6c37f8cab0fa2 0x240c00885a10c9a)) (q (w 0x4622487b90962 0x7ae3b184930405 0x12c44818011143a 0x1e8453184370023) (w 0xd0448140118022 0x7aa101c90313f6 0x1ecc31e87b70dce 0x4410184a30c82))) (q (q (w 0x12bc3e284490f72 0xf041de84b88683 0x13ca1dac7630926 0x1d21ddc2030682) (w 0x9b21dec1ff0926 0xd021e0c9071aae 0xd0618280711a1a 0x10ea21bc5e51c5d)) (q (w 0xc146b043c18782 0xa9c03780ba8877 0x7fc1e044498106 0x5041d4864d041a) (w 0x26d437e87530fa2 0x18f4648893b0e86 0x206a106c0dd068a 0x8ea25ac00b097e)))) (q (q (q (w 0x38da14ec2a9053a 0x248c4a486d908d2 0x14de35689a089e7 0xa2620384eb0511) (w 0x13ae2f183cb0ac5 0x14e615986b70c59 0x12bc20583f310d1 0x1526257859b0fce)) (q (w 0x60c574827906ad 0x35406e8845035e 0x208c27684af080e 0x156c2f681b9097a) (w 0xf2c29f855f03b2 0xfcc4a4859f0afa 0x297425d85490816 0x12bc48a837b119a))) (q (q (w 0x6ec2f884bd1046 0x25242cf855f03b2 0x14fc2ad840b07e6 0x152425d83cb0afa) (w 0x1ba4065894c8307 0x17b40dd81d90306 0x156c2af859f0b9e 0x101c1f9853f1292)) (q (w 0x15241e5857d0816 0x69c40040cb8976 0x1bf47018dfd10ca 0x238c1a382d50e86) (w 0x253429c80d51046 0x2643178ce1188a 0x13ac2f181bb03b2 0x83c2c6894908ee))))) (q (q (q (q (w 0x152448a80cb1272 0x12bc20584070afa 0x12ec25e84ed0796 0x200471a896e8197) (w 0x12ec25786bc8307 0x145c70d8958834f 0x33041d241af89fe 0x20020c1c8010306)) (q (w 0x11402480b50d86 0x14fc20384b9158e 0x78a024c4911292 0x134580821d1392) (w 0x7fc25c8049158e 0x17c44a68647119a 0x157c2e785ed0372 0x124404c8e110952))) (q (q (w 0x12bc29f8915080e 0x12ec0d3840b07e6 0x1c7455a40498796 0x26d44ff88cd0a02) (w 0x1d4c3aa8103022a 0x25341a38b6d105a 0xe7429f831d05a2 0x876148882300ca)) (q (w 0x253434281351089 0x6ec19b8db305ce 0x88c08a897715ba 0xa4410e8091119a) (w 0x32c1ce804900ca 0x208c1e584af122a 0xfcc4a4853f097a 0x12625d840b034e)))) (q (q (q (w 0xfe05d803f016d 0x2332065c0911885 0x87609881a7870a 0x12ec02488e3095e) (w 0x9e634283548093 0x225a168c1d3043d 0x75427d42d58686 0x60218ec5ed1426)) (q (w 0x36416943439436 0x34e0ab80d286ab 0x24220abc00b1c75 0x76c56c440b8c86) (w 0xa720edc4910a7e 0xc1421d82270586 0xd060ff83408587 0x49e17b8127044d))) (q (q (w 0x314221dc1d90a39 0x124c11344b982ae 0x14ec202422783fe 0x13b62eb85d51ad2) (w 0x2db227dc7610791 0x145e17e82bd087e 0x89228ec0eb0775 0x120c3f74127824e)) (q (w 0x14e62c4891a844b 0x19d4211842b0185 0x30e32985e70226 0x321428c8c870e81) (w 0x3214678846d0ca6 0xfac1914113924a 0x8ec0e8822887d7 0x2eea021c1f90086))))))) (q (q (q (q (q (q (w 0x8820fcce0909ee 0xa40d0442b83a2 0x124c0fd8dbc8343 0x10cc1ac80c688db) (w 0x133445289710cf2 0x18c410d40c78ca6 0xb601681e08437 0x123c2f282a90c59)) (q (w 0x123c0ec856283c3 0x9a21acce090bc6 0x9a62ff8b471476 0xeea021c0430441) (w 0x26007800d0012 0x17ac314400d88e2 0x75421b400f88ee 0x17bc0ea855c88e3))) (q (q (w 0x1ac0388010899b 0x1c60e8836280d7 0x87a29dc1d705c5 0x358a2a4c1fd00d2) (w 0xf544c945638d8e 0x7f4096838c8acf 0xd84038456f85f6 0x12e4484407185f6)) (q (w 0xa36146840486c3 0xe6c6c94579874e 0x73438987ae8737 0x160e15089448b03) (w 0x44e49286950225 0x2e4043809b0895 0x11cc225409b807e 0x177204dc09b08f2)))) (q (q (q (w 0x118455740b98b02 0x61c281814e88c3 0x1c44de4187831e 0xbd413b821e80e3) (w 0x11ce31e86ca85eb 0x113412d842d08fd 0x9ea216c0850176 0x9cc2ba857707ce)) (q (w 0xc141a0812684e7 0x14fc2b981ff023e 0x13344de411f8922 0x10b213dc4910a7e) (w 0xa741134341854e 0x34cc08c838f00d6 0x17fc24981ff060a 0xccc23b80088233))) (q (q (w 0x144c643862f04d2 0x22113c3a10d42 0x17fc35186cd0852 0x10a63058d5c84d3) (w 0x1a5406186cd0011 0x1c9413440c399e2 0x1a8c2ff849304d3 0x134093442d8566)) (q (w 0x12445778d1d008a 0x1012022c1ff0a7e 0x166c116404d88be 0x17f43bf850e824f) (w 0x10cc65f4479888a 0x26f414e842a8a1f 0x124c17d81ff071e 0x2cc4624881e8857))))) (q (q (q (q (w 0x1660f880588aef 0x2e3a0f8c5ef1379 0x196c11d45818352 0x166e18f87928b1f) (w 0x77a2d3c2bf13c5 0x137c5d345ab937e 0x246c04889188b5b 0x22e22c5c58b0b2e)) (q (w 0x2f5446745979702 0x355c39a82068b63 0x16ce19f8666840f 0x267406186070845) (w 0x35544df85548b6b 0xc543ed86ff15c2 0x25f42aac7d9130e 0x39a2dcc7db00ca))) (q (q (w 0x121c1cc8a1b084e 0x159c53f45bb89f2 0x159e08186bf095a 0x1aac03a804b0645) (w 0x156405e83d50aa2 0x15a44c98ca10aa6 0x3546bf8bf11776 0x1b6436b85670276)) (q (w 0x207c1d3833704fa 0x197c45d884f1aaa 0x131426b84a301de 0x290c3ed86ff0eb6) (w 0x15c02987d9130e 0x172427f853d00ba 0x11a445c8cfb090e 0xc8a2a9c8c11196)))) (q (q (q (w 0xfc61ea83f114a2 0x156613083c30929 0x16fe034806f0ec5 0x138c3c88559104d) (w 0x290c2518867137e 0x156626284d7130e 0x364c1b681d10681 0x13244c943418732)) (q (w 0x59407d874d109a 0x128c17480ef090e 0x170e259873e8993 0x159c6b18b410275) (w 0x14f402b805d0b8b 0x17245198469098a 0x1bfc3ad84871902 0x261c2308a430fb6))) (q (q (w 0x3bc2e5c64d0fb2 0x33fc03884a305d2 0x2eec1e18a7a80e3 0x1c41cb82ec8bab) (w 0x1c62e184731016 0x17122ebc0d90ac5 0x128c17480ef08c2 0x290c3ed86ff0eb6)) (q (w 0x28cc2e484c51902 0x17402b87d9130e 0x171632684690a7a 0x1442176c48705da) (w 0x26f41d684d305b2 0xbb415e82fb0ade 0xe5c405864d0fb6 0x170c67f847300e2)))))) (q (q (q (q (q (w 0xb66613880a80e3 0x1c2176cbf90af1 0x4142b1407185b2 0x1f6c3ad8c0b05b3) (w 0x1742eb85798c9a 0x1d6c243853d00ae 0x15e22ebc64d0fb6 0x302c0a0810b00ba)) (q (w 0x15e632687db0dfe 0x1c670780710e81 0x2964273c4e70011 0x422edcc3919e2) (w 0x1a4037817b02a2 0xad466384f7010e 0x5461a688bc8023 0x14f45fb83f11cf1))) (q (q (w 0x1bfc243813f17a6 0x5ee3ec8a430fb6 0x213415e82fb0a75 0x179e34c8c308bc7) (w 0x302a2f7c4af00e1 0xc542b384051b2a 0xff400b8a330b5a 0x213c2348a7b08c2)) (q (w 0x121c25180ef1182 0x19343ec89871486 0x6ac21740179176 0x23044e8882e885f) (w 0x16b406c84568be3 0x302c18a8461027e 0x1bfc09e87d9130e 0x27222bc64d0fb6)))) (q (q (q (w 0x1b4c07385bf011a 0x115c42781230252 0x3bc4608cad0fea 0x19343ed86ff0946) (w 0x23606781031176 0x18ec25680cd0591 0x27cc2a0837f08a2 0x121c32982190d32)) (q (w 0x14f402e8566813b 0x121c22b83151466 0x19343ec89871486 0x23045c180cd88d2) (w 0x10f445d84a301de 0x11cc1c285ee8593 0xf542c885d486ff 0x115e1c2847288a3))) (q (q (w 0x175642785cb1171 0xf9c25681290c82 0x286c07345ef890e 0x17543a783990fea) (w 0x1f644c386531172 0x175632687d70f86 0x19044178e711171 0x17d632687db0e8a)) (q (w 0x190446585ef0ba9 0x1f0c1c985f509f2 0x12cc6a1864d0fae 0x22e22eac3cf06fe) (w 0x1f6c3ad88cf19da 0x175632085d50c9a 0x272c1e3c3c70895 0x194c0f68c7506de))))) (q (q (q (q (w 0x1904703436f8a7e 0x86a2eac5d50bdf 0xd5c073421b8d32 0x15c3fa80170732) (w 0xf541f383fd00c2 0x17c404680cf095a 0x203446784690592 0x175410d84871196)) (q (w 0x19343ec8a4306fe 0x17bc1e786410966 0x3a45dd4017895e 0xf9c53d83b50786) (w 0x121c42684ad07aa 0x30f4262817080c3 0xc0440284610b92 0xba4077816500c2))) (q (q (w 0x1e9423481b70946 0x20640f68a430fa2 0x194c3a787ed04f6 0x1f0c41287d9130e) (w 0xdfc410864d0fae 0x200a046c0170966 0x1f6c3ad808d1996 0x12cc40788170c9a)) (q (w 0x203c0938820811b 0x16fc168884c81cf 0x12b43f682ef054e 0xf843a789bd013e) (w 0x39c412808d0ca6 0x1f643eb89870f86 0x205c410880f0c9a 0x12cc1bf81ff090e)))) (q (q (q (w 0x314225408d802e 0x1b6436e85f31776 0xf9c40f83b5066e 0x121c42684ad137a) (w 0x7b41bf827b0ca6 0x9840b8885a818b 0x1f443d285cb1466 0x19343ec89871486)) (q (w 0xf3422584c30da6 0x3bc07d8bbb0786 0x39c413d84a305d2 0x19343ed874506fe) (w 0x5c04680c50c1e 0x209a073c64b03da 0x39c2e580e9872e 0x128c17480ef1ce2))) (q (q (w 0x19343ed8745011a 0x136c2b340e7802e 0x3845198c7b08c2 0x1841cb883110a2) (w 0x128c17480ef090e 0x5c4519406191a2 0x112c0b684c308c2 0x59407d8bbb079a)) (q (w 0x38646881ed090e 0x5b651984610acd 0x1bc422280ab06a9 0xf541fb816d0f22) (w 0x136c02b8103095a 0x28cc2e4853d0276 0x38441880dd132a 0x2d4423480610026)))))))) (q (q (q (q (q (q (w 0x3bc24380e711a2 0x1bfc04684a305d2 0x1f443d287db0e8a 0x1f0c3ec89871486) (w 0x5c13d864d0fae 0x38ca009c1ed06fe 0xf9c29683b50be6 0x21342568395137a)) (q (w 0x1860f68653090e 0xfc453f8a7707f5 0x175c06c845f08ca 0x130c36988590af2) (w 0x2eec1e183cd0896 0x39c441c806101f6 0x7b400988eb11ae 0x128c17480ef06fe))) (q (q (w 0x1f6c3a286ff011a 0x5c32687d91486 0xe5c2e288668027 0x121c009892511ca) (w 0x3282009c08d002e 0x2cc0b986d90d8a 0x11fc3ff86d309aa 0xa4012807d0896)) (q (w 0x3ec5dd83c3079a 0x9ec0f68843000a 0x252c73880c50ca6 0x121c009892111c2) (w 0x290c3ed874506fe 0x5c046864d0fb2 0x214423080cc8027 0xba4077822d11a2)))) (q (q (q (w 0x19343ec89870946 0x18600b8397011a 0x184055cced11c1 0x18632687db0eb6) (w 0x184490812711ad 0x9f4029821e80c3 0x30f2059c3a7027e 0x19343ec898707de)) (q (w 0x31423488e0818b 0x2cc5a88c7b0472 0x1e943ed86ff0eb6 0x19343ec89870fa2) (w 0x20427c83428167 0x15e43fc883901aa 0x235c42c815f1ce2 0x1a4435c80b31242))) (q (q (w 0x40c4268c3703a6 0xe544de82ef0c5e 0x2f6c248860f071e 0xf8408b857b095a) (w 0x4c208843d0c12 0x19343ed874500c2 0x7fc243864b011a 0x5c17480ef06fe)) (q (w 0x12bc00b83850946 0x1a2c162856c8027 0x21342b98575076a 0x15f45cc81db0a7e) (w 0x121c00b81ff0026 0x12cc6a1401386fe 0x28cc3208552802f 0x19343ec89870026))))) (q (q (q (q (w 0x18671483cf002e 0x1874309828508f1 0x23651985c908d2 0x57401e81d10475) (w 0x64c05a40b381d6 0x261c04640cd8892 0x19343eb87c30fb2 0x38407687f881c3)) (q (w 0x38632687d70f86 0x3843ff807d1241 0x11fc12684d5019a 0x941e18ca10896) (w 0x76c2d483cd0052 0x1b642e780b303d6 0x6141cc8ca50846 0x159424384a300c2))) (q (q (w 0x1f64521801306fe 0x7b432980170c9a 0x16b417640299742 0x15643208461119e) (w 0x22ec51985c9098a 0x1f644c387db0eb6 0xf3c1c98e290c9a 0x1f632687d70f86)) (q (w 0x48c1e185a903d5 0x11443c884ad046e 0x23426b84c5084a 0x15942518a330b92) (w 0x1f644c38a430026 0xe4c2438ca5030a 0xdfc32687d70f86 0x7ac1e6844a811b)))) (q (q (q (w 0x113c36980cf092a 0x22ec04683ce8167 0x252a046c01300fa 0x2cc046884302a2) (w 0xdfc243807d194a 0xa45d0864d0026 0x20c15380b08053 0x11640f5807b00de)) (q (w 0x65c0cc8d930246 0xf842568609084e 0x4c030807c80df 0x121c1bf802900de) (w 0xda446140299742 0x12541ef81d90786 0x29fc417876904f2 0x28cc2d684d709c6))) (q (q (w 0xc2c45d831508c2 0x18623484a301de 0x74417083830e65 0xc2c13c82490d0a) (w 0x12440ec8c5e80f7 0x31ac4b388c30b9e 0x1ec41784e300fb 0xc410083e700c2)) (q (w 0x1f429940618aca 0x138c286882e80f7 0x11a4030807b09ae 0x121c46088cf109e) (w 0x7444aa40618616 0x1f6009830b04f2 0x86c009864100c1 0x236714802906fe)))))) (q (q (q (q (w 0x290c5dd82b90f21 0x1f6426284d709c2 0x144432685c9187a 0x22ec2518945108e) (w 0x138c03d40b188d2 0x11a40588641105e 0x61403e821b0026 0xf3c243837f194a)) (q (w 0xa67148029011a 0xe341da80ff0bc5 0x7fc17d856f1a1a 0x9ac16781ea80f7) (w 0x157c704865918ea 0x76c0ec853f0666 0x12bc014857d1732 0x121c1bf801300f6))) (q (q (w 0xa611688b88027 0x10b42ed8bb10c82 0x2ec203ec4730026 0x12ac069408d8bb6) (w 0x85c5ca83e70776 0xafc19782e103ae 0xcdc079825d0476 0x1a1424984870746)) (q (w 0xc544df84050dae 0x1d6c4c3882f1aaa 0x19343ed87d902a2 0x128c07788b9109e) (w 0x176c2168bb11176 0x1904239801300fa 0x23c00440b1879e 0xdb417286370666)))) (q (q (q (w 0x54441784d30da6 0x121c65288b90c9a 0x8ec0e88bb10c82 0x10b405883990722) (w 0x176c03e84730926 0xd5c550407d8026 0x120473a89d1081a 0x189427586050966)) (q (w 0x39442f281d503c2 0x14e42ed826d0afa 0x255411786a30566 0x234009408f8026) (w 0x2ce32088f48163 0x1f42be826711e9 0x2e84058864108e6 0x2c62398013085a))) (q (q (w 0x14fc28a81fb0b1d 0x11cc05880b31aae 0x1f6009848700fa 0x8b400985db176d) (w 0x34e1c288da8163 0x2c603e80b10c7a 0x152c02982cd0281 0x189c69b85cf077a)) (q (w 0x355411c80c508b6 0x1f6437f87a5130e 0x83432687db0fa2 0x209449888e5103e) (w 0x124c492890510ce 0xc58552 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(3,39881383678047928786774250131914031237),(4,14631420108),(5,2040039),(6,1085491219885859020),(7,77380144857960215316136109),(8,4888568318259059134431117915365416),(9,1080985970788999208),(10,153933305790469),(11,118209714790424),(15,515044718533180521813973803150),(16,55314185976978668372869145),(17,9335169477575558488117),(20,58035154519361511517241397),(21,5679327248739455240542899692257284),(22,887303695665373225),(26,812187197062890234389511913540),(27,1288081172555055111),(30,103365100068916),(31,7674638256168252833927),(33,574460400068223070638363279400),(34,8523427204028574392360),(36,125909182554232),(38,123314603042283878139658306),(42,1261055727171215367),(44,10921017483819036778503),(45,2213848002167801323525),(47,262473514794756239832709087236),(48,2810208353144638540916037329604083562129555496),(49,824242303082111000),(51,8892375605649576943782),(52,79723788034088),(53,689131016530862120),(54,117658012811350),(55,4868350300882587968611687026909224),(56,72544035688076183792984104),(57,84122371432488),(58,8560081975006121230376),(59,139104932773974),(60,83572548509737),(61,8855477605104288694312),(62,8265141262348870164520),(63,5517478972235631742642921981149188),(70,8892330560854994944121),(71,4665508873080800005695892489674792),(72,127008962437172),(76,8707908163813708087502),(77,4868335443787030466444542472159367),(78,626467181304353016735835013173),(79,999917328065290387),(80,83570937225240),(81,122060220710935),(82,136901613223976),(83,99140034721629317116977231),(85,11806997176646187745333),(86,596757225156509143320321261664),(87,16912449560),(88,569520126108496054861739499560),(89,125356540371049),(92,63140865378312754765464820630931415044),(97,1139543212849553460),(98,103678890822490436631148604405078591381169152934141979276834414632),(99,5192923328738667941059433483215030),(100,1040455772629557383),(101,1117019716550574132),(102,34563498022873369502708616679178412072),(103,131956228079773),(104,38386103579987170020676078650495533176),(105,126456118952000),(114,136904230830166),(116,100615783170076),(117,10000425012),(118,13577312604388730609681),(119,7181353014),(123,10268876852),(124,55528894177285),(126,114860054490514207871180808),(127,10000310324),(128,14161658060),(137,1085490663821090912),(140,8892371075657508495400),(142,15436669071),(143,8523427204578262851624),(144,119996218070699937080950789),(147,563016481458626613),(151,1843382),(152,1753143),(154,37783101119874337782046742),(155,8523364151436311257238),(156,1544748417559986184),(158,1261037034399776773),(163,76472675441731484377055377),(164,193520556761167),(165,106115154288692),(166,139104395649076),(168,207266330976285),(169,4169401036213244305413),(170,72543150154257864512987270),(171,136904230830167),(172,1581209),(173,4612194978515957129245),(176,32644834507263266741469204),(177,69217939977452939333476404),(179,2150175606465101724096830399414301),(183,14499438108649850052614),(186,1589800907581939737),(187,8892344075504718160017),(188,4169256927622238248980),(189,513182699754675912027364706228877524008966),(190,125907034890292),(191,10367633174907889033257),(193,5030394144708872475670471382630425),(195,5801467374145125783318247856291854),(197,136349643104280),(202,4169432588350281605159),(205,72845418376549429549342860),(208,41709335863394957061346095107736240261),(210,9335137999664952705213),(211,136352394838070),(215,614086269790690275904240951304),(216,14647012062339038109700),(219,548888),(220,138554573168781),(222,1387177408263987241),(223,89464348029149190027550728),(226,195719848075269),(227,8412152194057900466201),(228,107604728590813164038463493),(229,1031425481684066356),(230,10773348923201055662084),(231,1002816059063748978364282757126),(232,95118829191208),(233,95118829854760),(234,125905692565544),(235,90718635196456),(236,125905154768936),(237,127008962027560),(238,125905692565556),(239,58488567378209362450399145763029745695),(241,1017928976788996268),(242,9150409285268282744855),(246,139104328851662),(248,139104127590583),(249,262474118076930293647676858374),(250,175938840830017),(251,126458871332960),(252,69219046921740840957354132),(254,100616522227752),(255,127005875298344),(257,80273342496888),(258,58488567378209362966962027421277470764),(259,1085494519158718505),(260,7084382990301290471465),(261,10551758312384208519190),(263,136354877808745),(265,136903559741526),(266,1878069768050090020),(268,16980418753),(269,1139542662623977665),(270,136353804722296),(271,6789194543930004275240),(272,8560118009300832780328),(273,9150449853405433364521),(274,136905372401704),(275,1085495069049102551),(276,8560118009300698333224),(277,139104932519988),(278,563016480854646837),(281,309517050082054886406555426841),(282,106111194005528),(284,13135667104731418599501),(285,12483674284),(287,10773348927599706152964),(288,1711436584655921197),(289,824206564859781143),(290,14020966716623857033261),(291,504463087085592613),(293,119996218070699937080983573),(296,141303955112000),(300,175929444278313),(304,12987985065750416711748),(308,633898146676441623363447169200),(309,12013690932),(310,1135033558257049705),(311,117660696887350),(312,103366375186484),(313,70126220951342273057243279),(314,563003285104459805),(315,1548465),(316,869295894159401012),(320,8449478081654073696308),(321,175926222905361),(324,76473708644072485601452152),(325,1441220604597739537),(326,2292174755704676234238833057022001),(329,76472306650985532246663189),(331,277330607474187983474303238160),(332,16174817457),(333,25233924137),(334,132503634845736),(335,508960090381361212),(336,1711473419906539573),(337,132503634845841),(338,106114751766568),(339,97318390079528),(340,132503030833192),(341,1031445275376517253),(342,12101532530699741241369),(344,106114751537192),(345,132504104607784),(346,132503030603816),(349,63475837256996001871011892),(350,12282388532),(352,563003286044237884),(353,596757224566015142690160705576),(355,139104395690157),(357,5111761502976050173704969630416949),(362,1441214007528038445),(363,1139543210768965815),(364,435580207154340540889087062156956280078340),(365,1085494519158989007),(366,4169419077553211621384),(367,846777896962129972),(369,828760198978109492),(370,846774597487591476),(371,846777896022474804),(376,16980517057),(378,57128534202859255516692520),(380,106115288719412),(381,101717106917416),(382,101717107744820),(383,136901614297140),(384,7933027780640057204869),(385,1711436584387829820),(386,101717107744808),(387,136901614297128),(388,983009018435173887866153623556),(389,106115287646248),(390,34155954870277359087591444),(391,1026904286045216792),(392,136902151184424),(393,1139543211976876084),(394,1585335794821455903),(395,9150449853405433364533),(396,9150418326556760252457),(397,1080992019110461481),(398,5132024103121443125869674379845672),(399,103915459944500),(400,106115557072948),(401,122060220711062),(402,9335083923479846879284),(403,1031427681042202664),(404,5111711971772292256281481385705525),(405,53332153065494),(406,9335079428127294914612),(408,1139543210634780829),(409,1044962122311327951),(410,125358687854692),(414,71633024271780577085734992),(416,4868332950376900308455966959370280),(425,154489772843061),(428,72846230222465148972859432),(429,139100905775156),(430,391842307055493139),(431,279803768539670353421751623705),(432,15034138720),(433,846777897297674292),(434,76473413554707506146738228),(438,103915527053364),(439,42041703719476843025592538348505186357),(440,1153058409375260724),(442,562979092425809942),(443,128452537753131901211975688),(444,9261130317296189997108),(445,12953510060),(446,12953419935),(448,1035927977974374454),(451,16980345025),(457,1657456611449176161),(461,69520577224704019966173329),(464,132506655138011),(466,1441214007528095761),(469,3837215527698396659737),(470,828760199582089268),(471,1139547059999326328),(472,12987985065750416695304),(475,8120721449),(476,131951059804241),(477,9798992004),(479,123710025072726),(480,1134998373884960873),(482,479170744280076426255796059554922390429727),(483,76473413572741698684666062),(484,1459221259950268420),(487,123157517115488),(489,125358017388676),(491,563005483121025065),(495,12027736550504854511622),(497,16644882487),(498,386283236050378982394293657624),(500,4169401060402500149268),(501,8486502191234995634310),(502,1261038133911388167),(504,10331176598597561540633),(505,1085494519159013581),(511,76169411014206140915548212),(514,15053020595190753755202),(516,10920927384338631565337),(517,123159664451680),(519,4095636594410358423596),(521,2150098843603716459575852614696964),(522,33853944789819433645621292),(523,1117018616031264820),(524,887271256247050257),(526,99143871166988697640960004),(529,139100905914420),(532,1044962122311000199),(533,1085494516070645800),(534,1085494518219284520),(535,4868332964280801698196205312524424),(536,4612194980717128024093),(538,123158255312992),(539,1085494519158644900),(540,106115557081140),(541,8449437548705657290792),(543,6789203543979815608381),(544,108312969494662),(547,66524816048169),(549,131956026753228),(550,7637744768020833730696),(551,968361341596360756),(553,76473745600620376001822772),(555,15436619897),(560,1585329197751590943),(563,111225344864159682825822285),(566,1085494518957334568),(567,508960090381361169),(568,1085494519158644776),(569,15436529785),(577,136905372803112),(578,136904835899432),(580,136353804124263),(581,1441255792191217705),(582,120410953269398),(583,132506789388328),(584,128108608659496),(585,132506789404712),(586,990910128676118580),(587,138555176222816),(588,544974042382540825),(589,118210788843670),(591,194072191442997),(594,139104932839644),(596,8560320698773867495464),(602,16710942744),(604,15033172055),(612,29963459956913802038202314204090799509859155427394),(613,3837359667078345834504),(614,9335097462319832473640),(615,828760199649271860),(616,2292147520116859287201885414694920),(627,139103053660364),(630,28135300469020532069232304747031250388287192449030),(631,3579060207450451075097),(633,500937685973619976815002565263087681151017),(637,1787984032748314628),(638,139103187992759),(640,8458527445006288408157860892475445),(642,1085473625417711668),(645,8892362092100639424552),(647,1135039063399112893),(650,1085494519158644788),(651,792336939144157443855495888937),(653,34714098604284611795312093153019641677493777350660),(654,81922609938484),(658,1121496923536334900),(659,136352327458880),(662,1139548160517324957),(666,4169401060402500149270),(667,76473450452714096868393024),(668,1035951067718557792),(669,6789203541231573303336),(672,15436906723),(676,55617340003327623834951720),(679,292766962805800968),(682,7646777937626614280294928774012932),(683,1139528916379344948),(689,6490650879656382514373764449353732),(692,19949194611137382822494212),(693,100616321048628),(695,968374534258720808),(696,567044850418962585529831628948),(699,122105972370582123825242153),(703,279807093676109723846278717476),(704,66498484090637877402304657),(705,1711506409751666741),(709,67706597951743497194602537),(712,109411407282228),(715,100059853537310),(717,8449410521610939695156),(722,136904768495668),(723,1017933926738911284),(725,7139717697535322519705594347487263),(726,1585335795895246925),(728,138546787041310),(729,1711436584052023349),(730,1139543212245573684),(732,7646777937626614280301526514917401),(733,626464763194423315257837625457),(734,14906410425567597305885),(735,1080944184649654312),(736,193528878342224),(737,126458266591256),(739,11806479219254303727645),(740,66528037576798),(742,3984965149813216165956),(745,4169401061503622676521),(748,1603350193800781901),(749,139104395968727),(750,940944446718664416743829970988),(751,1004420927289032734),(755,9335133491666339086529),(756,126458937671767),(763,1135039063399170220),(764,887275651743424537),(769,139100570230836),(778,100615582810164),(779,34155364430349063527063577),(780,14362001472),(785,15089828501747556081668),(789,6490633536406537321315891968909318),(793,1117015317564457080),(794,126456052252696),(796,9334737104521325355032),(804,136354542321750),(807,136904230830135),(810,1139536060789006388),(811,84631596599089313817501704),(813,124258908332084),(814,1017933926738911415),(817,1711436585126076507),(820,37783101313557161721536541),(821,1878069770264682541),(823,4612194980717128065053),(827,1261055727171264537),(830,117657945710616),(831,1126024165750923316),(834,10537312308),(836,4612122911576070422557),(839,103366442246196),(843,1843224),(846,1139534964633034804),(852,101167351889972),(854,1157564208629350464),(857,1387137825039917061),(858,968382234062151812),(861,1751936540138848260),(863,14647012049144898576388),(864,3579082717203525869585),(867,1823994134176776196),(871,1445711009750097961),(873,14698143901),(874,11843318661460032880688),(875,105565331497118),(876,139104060407996),(877,3350797),(878,130307430326404),(879,3318031),(880,3925075450783760369066426662858031348259635206),(881,3481873),(882,544758600885731275451612209160),(883,69822218027972258880102425),(884,8523377660035163037760),(885,3318037),(886,3350805),(887,247718871904206856),(892,270245116378267668),(894,3514649),(895,3547417),(898,292766962805817364),(899,3837283092686849622024),(900,136903560446038),(901,3383583),(902,3514655),(903,3547423),(904,1261038134985170951),(907,3350821),(909,10268639318),(913,35738154868772),(916,3547433),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,6490650879657268016648745269075997),(924,136354877866039),(925,1878069767647240212),(926,136351656640615),(928,126458870571104),(930,3547445),(931,3383607),(933,3547447),(934,307041169708493860410606764060),(941,3547457),(945,131951194325124),(948,3252551),(949,3318087),(950,8892393620598915989680),(951,126456051998774),(952,37783101282018770190213128),(953,3481929),(956,14942340130748496445506),(957,117658214146076),(958,136902084051008),(960,3318109),(968,262472003637517751443241058334),(970,72845418304491285621383301),(978,3416421),(990,1445714860993978404),(993,3481969),(998,16644489303),(1002,12138466566639385706544),(1006,1387164214594281513),(1007,131951932645510),(1008,3837283093786361249800),(1009,1878056573977665577),(1011,131955757621360),(1013,1117012568181407864),(1022,1711436585125765173),(1027,13577366650332836798481),(1029,131956831363184),(1032,14942159953224739758086),(1046,34154552751081375735660552),(1050,9150409303414520447096),(1065,105565397712926),(1072,122113314174702019414540329),(1076,15436791929),(1080,4612194980714644938793),(1082,89464348038143194538647559),(1106,77380587633869427754893516),(1117,1491011),(1124,1441220607819128877),(1144,1026907584580100126),(1146,1026920778719633462),(1150,136902083346496),(1153,1116972980930379896),(1160,13577312602189103489072),(1173,100615985537171),(1183,6004321182859828938078344638955526),(1191,626473226892776309469433274421),(1192,68726725025852),(1193,2892057),(1194,1581228),(1196,3468379737509561810952),(1198,12618009843414641926169),(1199,3383639),(1200,154485075001366),(1201,3416445),(1202,563012082338471996),(1211,31433842382078812268707848),(1212,3579082725447514112020),(1213,1441187618913329169),(1216,141295566651456),(1219,3514721),(1220,2892097),(1221,69823804943402543954854023),(1222,1139543212379906212),(1223,4169401061502011777044),(1224,229251731456020),(1225,1477237858623922246),(1227,563016480854646813),(1229,563003286043926557),(1230,139104396026044),(1231,61151627840759840220177423281523654704),(1237,4612194980717128286268),(1239,1585335795895246877),(1240,126457864577158),(1241,12483698853),(1242,3416373),(1243,16644882519),(1246,1499308),(1247,193522435891277),(1250,3449209),(1253,9335052421375286984858),(1254,16980385980),(1255,3579091732647842619414),(1261,68725986828317),(1262,139103389237426),(1267,3210003715043230949396),(1268,3449161),(1271,3837359668177857462280),(1274,1396146124343336982),(1275,126454038454296),(1279,3449129),(1283,137454121574547),(1285,194072191664188),(1286,563003285909930044),(1301,436900847075991612),(1302,563009331411722288),(1303,563012082338594876),(1304,35738154868756),(1305,193521630584924),(1306,633898146676441616215547707565),(1307,563003286044246076),(1310,136355548889175),(1311,68723839246372),(1313,3514697),(1317,34155733387751284634075144),(1319,9445602261634255151261),(1320,153941761531912),(1323,1711436585461260333),(1324,139104395968732),(1332,12101573072442370629640),(1333,12101573072442370629657),(1337,3837359667078345818120),(1339,1787965337627672585),(1341,12101573076292473503812),(1343,14610298737421724516418),(1347,34156213174255431157792848),(1349,1157562008733712484),(1354,4612194980717128286244),(1361,4169401048307872243732),(1362,4169180355983011160084),(1365,3579082725447514095624),(1366,9335097462319832473764),(1368,3481897),(1370,10920940892388331929625),(1374,3449113),(1376,10920981424784978264089),(1378,136351656640599),(1380,1072087508490764745174706987016),(1391,2398346971950914674710),(1392,153934379556886),(1395,10920927384338228887560),(1398,436900846270685244),(1399,1044962122512515238),(1404,30527775260712291088408584),(1410,1044962122512392367),(1415,193520556679197),(1417,153934245339143),(1418,1044962122310688903),(1421,12101951378660031537177),(1422,13614206090334710210577),(1425,933473892937211103989964546073),(1427,1445724207446794300),(1430,1711436585125814331),(1432,66527433334832),(1434,9298194926832661831741),(1435,8449613206687204286623),(1436,126454306889756),(1437,11678351519),(1439,1661896989560578108),(1444,1153060608666992797),(1445,9150296695275450998807),(1446,626473226892253885865344344117),(1447,16644751553),(1450,175926222905385),(1451,12101573076292473487368),(1453,10921215642753537744913),(1458,1139540462862303411),(1460,1261030437598470149),(1462,1441214007528095785),(1464,968389374981496855),(1468,1396146123605008409),(1469,30225949706249592599789572),(1470,126458199769116),(1471,1117018059497611305),(1475,136352394838046),(1477,138553901154391),(1478,126456722808896),(1480,3579060207449779937300),(1481,1261038134314082312),(1482,1085495069048881318),(1483,1950110317778518038),(1484,131956697145449),(1488,105565331071040),(1494,140754468716764),(1499,138553901154425),(1501,120960709066900),(1502,247718872306884616),(1504,89464348029139843910148101),(1505,138551418126457),(1512,120960708026389),(1515,31433842382079911780335624),(1518,120410952876103),(1520,10920940892388331913241),(1524,1135029716073283614),(1531,19949194611138482535448580),(1532,175930249584699),(1534,262474118076966323544475885574),(1535,66523205148692),(1537,111225787599528250737033264),(1538,4169401061504629350441),(1541,544992731194376212),(1544,1585335794821480477),(1546,139104395952316),(1547,14905446628855839596585),(1549,14362787961),(1550,544997681681367081),(1555,122603667595361),(1556,16980385985),(1562,132503030718609),(1564,16980517069),(1566,544992736026787920),(1567,126458199195703),(1568,193520556818449),(1569,16644751542),(1571,9445872513900143747292),(1573,111225344855152483302383633),(1574,34156139369260889183625233),(1582,1585320400987488287),(1585,136905372770488),(1589,1589839395522650204),(1590,16980123805),(1594,1126026915805282482),(1595,4612194980714980483113),(1601,136354475982944),(1603,1153058959735447774),(1607,1153060609606557853),(1609,1139548160517439645),(1611,139104932970718),(1614,175926222856209),(1615,13577312602188096593959),(1616,1080994217999245484),(1618,8523395679382683246727),(1619,9335137996365948010660),(1621,1261037035473543173),(1622,153933305790481),(1625,9445746397715199426717),(1631,1135039063399170237),(1635,72845344589573134576918664),(1637,175926222954525),(1641,139104396026076),(1648,124809335308436),(1652,126459139768420),(1653,1261055726500126728),(1654,175930249584693),(1660,9335137998564367016093),(1661,25233924209),(1664,76473413523137769741950997),(1665,1711436584387518493),(1669,563003286044024861),(1670,968375087236694163),(1671,193520556802065),(1672,3800466176179530096665),(1673,4169432588352093732872),(1675,136347495612440),(1676,623994626140793147029368209580),(1680,16710811672),(1681,8053768216),(1682,140754468397213),(1684,131957302001805),(1687,252559716987521837668862312452),(1693,103911969849409),(1698,106113073618968),(1699,292763114783580182),(1706,193520556695583),(1707,132506655170726),(1709,137454121533589),(1711,402911604467305548626650698080924291088388),(1713,14906410425567597305909),(1714,132506655170758),(1715,14610330271413866733609),(1716,1387177408666705956),(1720,8892375605650113880230),(1722,61151627840759837453125275979012874288),(1728,7464832940408710983637451789680681),(1730,111225344855152482161532969),(1737,1409183),(1742,684615317376630808),(1755,139104932823228),(1759,9150598490336890331256),(1761,16980385975),(1775,15089733919008555704326),(1777,1117016417612955768),(1785,15436529751),(1789,175929444278289),(1791,9150409285268954406999),(1795,1080963974248079414),(1796,125908712800453),(1798,51682885181447),(1799,126456723087424),(1802,1117024664285020265),(1806,2213847999418284015624),(1809,1139543212447031479),(1810,139100905988253),(1817,75566055071188231870718099),(1818,1116971880478351369),(1831,72544109497576526230200526),(1838,1585320401457176585),(1839,1026926276277772352),(1843,2398315440155648008200),(1847,1035933475532513344),(1850,1035911485299957784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fc35f824b1815 0x176418a81c91aaa 0x33b4468885111b2 0x1d6c37f87a5130e) (w 0x2b43ed87d10fb2 0x26f406280630c9a 0x7fc6ab8575072e 0x2c42ff8493085a)) (q (w 0x3bc25980130bb6 0x2b6251807d05d2 0x1d4c00c89630171 0x33b43918a31047a) (w 0x23c7378347137a 0x176c308826d0b2a 0x23e056807d0026 0x254400c85450171))) (q (q (w 0x1d4c4b187231462 0xd1c4de823d19da 0x7fc6ab83c11cbe 0x1844056808f085a) (w 0x4e03e80130bb6 0x121c35485910959 0xeec07f853a811f 0xbec2b7808f024a)) (q (w 0x4e03e8013057a 0x4a03ec493044d 0x2742f34013895e 0x2762348b22811f) (w 0x2b624388cb101a 0x1684259864d0c82 0x2e61e780b18026 0x12cc40782911661)))) (q (q (q (w 0x1934243809d0026 0x2e41c280130b42 0xfc42fc8bba818b 0x2ffc59180d51a02) (w 0x1bfc243894b1042 0x1684259864d0fb6 0x2ffa062c0c50026 0xa44070c0651592)) (q (w 0x19341c287db11ae 0x16840628921102e 0x31605c84b30026 0x2064073c53f0a01) (w 0x36041e185d10cc2 0x1cb43b487b5006a 0x30f418a846114fe 0x1f6c3a287d10b5a))) (q (q (w 0x1f0c3ec89871486 0x1594234864d0fae 0xf0c3ef8bba81e7 0xf9c1f08a7b019e) (w 0x3ee24384ad07aa 0x3bc24380f31009 0x16841db84a305d2 0x3ce2e184b30026)) (q (w 0x4ac07d8d031005 0x1f444b185c301e6 0x12cc32687d91486 0x272079c0130b42) (w 0x193406280f3090e 0x3ce00985a10172 0x1d6c07983850155 0x4c2d0864d0fb6))))) (q (q (q (q (w 0x1d04055c0c50172 0x1f7c0678bba8173 0x121c25683e107ce 0x21c40738918819f) (w 0xf0c067883906a2 0x121c25683d50932 0x1f442598817018a 0x167432687db0e8a)) (q (w 0x2e405580131242 0x12cc40b806514a2 0x167432687db0dfe 0x2ae05580131242) (w 0x1c4408386c70aed 0x1acc37f85a115c2 0x2e614d87db0e8a 0x13ea046c08d0155))) (q (q (w 0x117424c8a7f0a36 0xfc44df830301b2 0x2b845ff8cab1646 0x1bfc2d08487068e) (w 0x258c3ed87450e52 0xa6c3ec89870fa2 0xa845d080c58026 0x4c14d87d112c6)) (q (w 0x19042cb40cf9176 0x39e14d88bb0b72 0x128c073864101dd 0x5c067839d0026) (w 0xce4397408d811a 0xa1c2d884470d7e 0x2b8465580e104fe 0x128c17480ef11ca)))) (q (q (q (w 0x1bfc2d08825076e 0x12cc009829b0fb6 0x23405585db1786 0x3142dc8852819f) (w 0x12cc03180ce818b 0x3bc14d80c5011a 0x33c1db84a305d2 0x2341c28013011a)) (q (w 0x235c1a38446811b 0x2344928013086a 0x3072046c0ab0bb6 0x11a4148899f066e) (w 0x194c25988211b3a 0x261c2d0808d015e 0xa6c3eb87c30fb2 0x18ac0bd40ab8026))) (q (q (w 0x1d6c2d08bff0e22 0x19414d87db0dfe 0x27447040c58026 0x2ac09980ad018a) (w 0x22ec04684870726 0xa6c3eb87c30b42 0x31446740ab8026 0x176c057894511ca)) (q (w 0x2ae45d808d0156 0x30744c387c31ae9 0x11a414887d90fae 0x20846ce86530536) (w 0x202a056c5a1015e 0x2b4373829b013a 0x168425984870946 0x8fc43a409d8026)))))) (q (q (q (q (q (w 0x1d9435d871700b2 0x126400d83c90ebe 0x1ca409f83f1017e 0x2c8c3ed84630dfe) (w 0xa6c2a1893b17fe 0x24140e380650dce 0x168404e85db015e 0x2ac00984870946)) (q (w 0x8645e1401b811a 0x4c11a84a3038e 0x2dea00dc08d0036 0x41c0bd849916d2) (w 0x2b841d8871107e2 0x150c03284871646 0x1f6c37f84a3038e 0x19343ec89871486))) (q (q (w 0x1e5418040598026 0x1bb43b2409d833e 0xfc4000841d01c6 0x2c8c570817b017e) (w 0x22e4055c15117fe 0x150c03288bb090e 0x1f6c37f84a3038e 0x168432687d91486)) (q (w 0x168445d80590026 0x145423940598026 0x4c25181c712aa 0x6c046801700b2) (w 0xe6c25640178162 0x2741dd8ca50252 0x113c2438c35033e 0x1de460b83a680b3)))) (q (q (q (w 0x1d6c18a8bf91aaa 0x1f644c389bf0fb6 0x12cc031409d8536 0x2aa031c01b002e) (w 0x150c03285a1090e 0x1f6c37f84a3038e 0x4c14d87d91486 0x128c3738e0e8157)) (q (w 0xe1400983b70156 0x23400d801700c6 0x248200dc3cf002f 0xe140a688d704b2) (w 0x162c32687db0eb6 0x305c1238b2c80c7 0x2ad410886eb0522 0x401c80e30932))) (q (q (w 0x4fc0bd80bf07e2 0x52c46b8bff1646 0x23ac48e84871072 0x258c3ed87290dfe) (w 0x1942c5864d0fa2 0x12cc40b8063124a 0x5c009808d0036 0x2b61a684468157)) (q (w 0x23400d8063124a 0x4e05580170026 0x4c031c38511ad 0x4e25780170036) (w 0x160200bc5c91195 0x30e400b401b81e2 0x144c27f88c1119e 0x4c28f85190012))))) (q (q (q (q (w 0x8642a080c6811b 0x30e427a86990436 0x190404640ab890e 0x205c2e48820811b) (w 0x2427a84fc8163 0x316009851f0a32 0x35c2063ce091775 0x252c5db849303fe)) (q (w 0x31449284ff0b92 0x2360098513011a 0x2343208e070051 0x23d41f98380818b) (w 0x2406286410052 0x234009851f0a32 0x13fc00b88c08053 0x5e32080130a26))) (q (q (w 0xa400b842d08e5 0x208461380128053 0x12cc40b40c58966 0x3860ea81e2819f) (w 0x2c1429f8e090abe 0x2382071c57d1732 0x1c407185c9045a 0x147c28c84ff090e)) (q (w 0x4c2898029011a 0x18a071c029070a 0x144c0718921024e 0x18e014808d0026) (w 0x8b473a83f3061d 0x146400484b3101e 0x18c04680130a3e 0x23411685de81c7)))) (q (q (q (w 0x42c37040e78026 0x3ce0a0813f01b2 0x3cc02e830914ed 0xc5411688d114fe) (w 0x1f6437f89871aaa 0x177207dc64d0fb6 0x1bf44b18759048a 0x1cac07987ad0dee)) (q (w 0x16542988d5507ea 0x23ba079c3470582 0x3ca08bc8f307e6 0x1ba473740f3893e) (w 0x16242ca811701e6 0x1844004841b01f6 0x23c41f9885c81e7 0x38c07980e70b12))) (q (q (w 0x1464004852309fe 0x3bc04680130a3e 0x18c251802905d2 0x16541f9891881c7) (w 0x38c46b822d0a72 0x147c28c80090a26 0xe14031808d0026 0x1ec00b40298052)) (q (w 0x4c014851300e2 0x1dbc249876c802f 0x20bc15a84950866 0x146400486410fea) (w 0x14c422d8c110a3e 0x1f644c3852f09ae 0x310400984ff0c9a 0x13fc32687d9130e))))))) (q (q (q (q (q (q (w 0x4c0148017011a 0x241ac80b280c7 0x18c009851f0a32 0x19fa031c029002e) (w 0x2ce21585410d1a 0x121c00b835900c6 0x4c28f85190012 0x1ec03840178052)) (q (w 0x2ca031c0130a26 0x1904460806306b2 0xa42898487002e 0x4c28f85190012) (w 0x232c0308472802f 0x197c00985230a26 0x5c0148385011a 0x10b422b40298c82))) (q (q (w 0x238200bc0170052 0xedc2e48863013a 0x19343eb87c30726 0x10cc64940298b42) (w 0x210c3298293066e 0x3744a588e1088e 0x2c40148bff0b92 0x144c27f84870966)) (q (w 0x147c28c80090a46 0x31a030c0170026 0xa406a894b09ea 0x2c40e38bff0b92) (w 0x13fc25180610966 0x146400485230a26 0xa600b80130a3e 0x252c030c3850155)))) (q (q (q (w 0x146400484ff0b92 0x18e01480130a3e 0x31c19b87e31259 0x135c42180f10036) (w 0x14bc4cd88210772 0x2427f85c90a62 0x1f44009851f0a32 0x168432687d9130e)) (q (w 0x210a00dc063002e 0x172406e894b18da 0x1724431406397fe 0xe4c00d80630b72) (w 0x19341db87d70f86 0x1684009852309fe 0x31a00dc029002e 0x2ffc29780d509ae))) (q (q (w 0x4c28c851f09fe 0x261c00d84a3038e 0x1684062864d0fb2 0x1d6c665401b802e) (w 0x2392014c64d0fb6 0x14640048c391786 0x203a031c0130a3e 0x351440e81b7013a)) (q (w 0x148c2598805002e 0x2400d8c39015e 0x1c6009851f0a32 0x42c0e185651abd) (w 0x2fa43208931176e 0x2b8439483b700ca 0x3643ed86ff1956 0x135c5ff80d5018e))))) (q (q (q (q (w 0x13fc3ec89870a5e 0x5c2d080710c9a 0x1464004801b1872 0x216a03dc0130a3e) (w 0x1ec2aa808d8a36 0x6c61c85230b06 0x1d1439483b70012 0x32ac57087d112c6)) (q (w 0x31c06c87db0dfe 0x14bc26b8bff01aa 0x1c432687d9130e 0x146427f80170b42) (w 0x3ba03dc0130a3e 0x232055c5b9021a 0xe7403180ab10be 0x36426b80c700f6))) (q (q (w 0x2b84655852f01aa 0x147c27f84a317fe 0x6c00985230a32 0x1d1439486ff076e) (w 0x261c3e889630fb6 0x1684038864d0fb2 0x31c0e3401b802e 0x14bc00d80d509ae)) (q (w 0x19343ec898717fe 0x147c27f84a300e2 0x5c2d080130a32 0x4c28980cf0037) (w 0x70c31e893e80c7 0x13dc38c80c71232 0x434085883902de 0x2ffc09f80d501ba)))) (q (q (q (w 0x23ac28f85190012 0x1bfc032852310b2 0x18c32687db0e52 0x144c00d80170b42) (w 0x153448c40718026 0x15a406383c30032 0x240b284f7092a 0x20e200cc0d511d6)) (q (w 0x24840898019015a 0x23041c288d704b2 0x4fc05f810d0216 0x216428c851f17fe) (w 0x1bfc3ad80650a46 0x19343e887a50fb6 0x6c00b85a100c6 0x4e03880130a26))) (q (q (w 0x1aa00cc1ff1729 0x124c0ff82c31a1a 0x18e0428d928037 0xc7411d865d0895) (w 0x14fc19984cd160a 0x1ee4b0813a80e3 0x21652c8c390c65 0x200471a846b0dc9)) (q (w 0x2ae26b8084811b 0x2b623089891ac5 0xa242f686dd1775 0x3294225852d0fbe) (w 0x219429186d30732 0x121c4a08739015a 0x1e0421e86531292 0x2ce1cb88cc8163)))))) (q (q (q (q (q (w 0x1e0405688650162 0x1d3427289411292 0x25040b2865f09ae 0x1d9a056c0ab1202) (w 0x17340b083df02de 0x14fc199836e8163 0x2c44978491018b 0x1c1c02b86451272)) (q (w 0x121c48084a3021a 0x2c7407640b185d2 0x1b4c22585bb1002 0x12cc41180b110ca) (w 0x83a058c6331292 0x2c42be8e15018a 0x18cc4a4848705d2 0xaac35a83228163))) (q (q (w 0x264c26483d51776 0x253a062c40109ae 0x1ddc3ad83a303e2 0x194c480865f018a) (w 0xc8a062c41b0c66 0x17344ee83d505e6 0x33e243892f0a82 0x1d643d289870471)) (q (w 0x1f1c23340e38ea6 0xa1401a840f1486 0xe9c16a876b0672 0x10042348d630746) (w 0x24bc067856501c6 0x18cc4a084a3018a 0x108421280b1119a 0x11a405684010836)))) (q (q (q (w 0x83a01ac0ab1292 0xd42be8e1500e2 0x108421280b1119a 0x135c05684010836) (w 0xd6055894908d2 0x26f2038c73d1271 0x194c1d1894f0be6 0x1b7c1428096815b)) (q (w 0x358c1d38037031a 0x18cc22585bb10ca 0x1d6c4a08071015a 0x11a429887a30e1e) (w 0x208c04680a91292 0x103c19e40378966 0xb5419c894f050a 0x1d6c32983a3074e))) (q (q (w 0x51a046c5310f46 0x148c1cc8ca50fbe 0x15940464097890e 0xde4a48469006e) (w 0x83c29f8333078d 0x131c01b857d1c2a 0xd420184c3098a 0x12c4055894909ae)) (q (w 0x3741a28a30806b 0x128c6918845006f 0x348a01ac4b1006a 0x92c382408d8946) (w 0x41409086be8153 0x261c6aa8a7f0152 0x33b43aa8759157a 0x250443280a9868e))))) (q (q (q (q (w 0x23426c84df1202 0x1c41cb8035129a 0x24044a080a88157 0x15142a38260815b) (w 0xbac0d8895114fe 0x27a44c3822103ce 0x1d543ac81bb0e8e 0xd1c6768a3f0ea2)) (q (w 0xe74466831701f2 0x4cc4a689011282 0x11c449783970926 0xe441cc829d0476) (w 0x23405580ad10ca 0xd44a684d909be 0x2c6056808c8157 0x14c430984450519))) (q (q (w 0x261c2e887fd1806 0x24bc70a89630f86 0x31c3a987570eb2 0x32943ef806f19da) (w 0x121c48089410a52 0x148c369894908d2 0x1be1cb88cd0e72 0x2192062c4910ab9)) (q (w 0x211405580b100de 0x253427184df09b2 0x194201ac03509ae 0x12c401a406f890a) (w 0x327c06c84ec806b 0x50430e89110076 0x2af43e18a69156a 0x1d5c4da89e913fe)))) (q (q (q (w 0x2db42e987530eaa 0x167c1488469105a 0x1faa055c065068e 0x24bc39c82db07e6) (w 0x1b4c1cb88cd07ae 0x2ac4a480ad10ca 0x128c69189411202 0x137c26c84b1108a)) (q (w 0x2cda056c03509c6 0x2b243d140b18a42 0x11a4032898f0a62 0x2144a4859f0522) (w 0x2b44a684ff019f 0xab2071c03509ae 0x1d3421084250faa 0x140c284859f0522))) (q (q (w 0x296406789490a56 0x24044a0803509ae 0x39e07180ad129a 0x2eec2e784191001) (w 0xe643ef852d028e 0x329452c86531292 0x38c0738865090e 0x253401a84d71272)) (q (w 0x2c6a073c845015a 0x3545648bbb0eee 0x25242958291061a 0x253426b8a59019e) (w 0xd42c68065015a 0x2522067c0e701c6 0x1bf44c6875916da 0x2be40a081bb125e)))))))) (q (q (q (q (q (q (q (w 0x3741a280651c3a 0xc34042894881c7 0x33c06e80e31272 0x2b44a6803509ae) (w 0x1f0c2794035811a 0x174c29883370f3a 0x2524234859f0a52 0xd62588034811b)) (q (w 0x18bc653802d0ab5 0x1a942d785e1188e 0x2b62578922805b 0x80a01ac4b1006a) (w 0x6b4226809b0102 0x21c00440818b7e 0x6b46df80810176 0x128c38d40818b7e))) (q (q (w 0x1f7c15583ba8137 0x7600e83c88177 0x18610c80611149 0x135c4c08653010a) (w 0x197c258803511c6 0x29dc0d8813e819f 0x7406f82d281c7 0x25403f401d8792)) (q (w 0xfe42c283df0002 0x1b8c3b9801d16ae 0x32b437b86fb136a 0x608688011c6a) (w 0x1bdc38389b50039 0x264203fc13d00ba 0x4ec1a786f7039a 0x1c1c02b8ddf0df2)))) (q (q (q (w 0x38ca03fc07f0792 0x6e404380990cb2 0x393c21780b70b7e 0x83c29f833304e6) (w 0x6ac158807f0afa 0x2404251810d0002 0x21944a48845129a 0x1da42a186db1246)) (q (w 0x1cac53f87150ebe 0x13fc2848779080a 0x11a443289011282 0x622000c9231292) (w 0x196426a8093028a 0x10f431987eb085e 0x377c5dd84050796 0x14c02b80d50562))) (q (q (w 0x32b409f813b1002 0x14c43d186ff0e1e 0x211448089410002 0x11a4432810d090e) (w 0x77a000c9231292 0x1ff4601861304c6 0x258c3e187a314ae 0x11a437b86fb0dfe)) (q (w 0x1ff40a7407f8ba2 0x24c38789630312 0x118421787a30f32 0x1014381843d0a12) (w 0x3641588ddf0006 0x4ec400805300ae 0x3e403f8cad027e 0x44978e150ba2))))) (q (q (q (q (w 0x252442289011282 0x21940868923129a 0x233426c84df09ae 0x138c1c58823070a) (w 0x238c49180cf129a 0x1cf2000c4b1006a 0xe2168939070a 0x12c401a88e30002)) (q (w 0x26d43af801c8003 0x1c1c28486f70e56 0x43411989cf15c2 0x377c0a0401d80ca) (w 0x42c28486ff080a 0x29ac3f089ef0eee 0x21e234859f00ca 0x2b8405d807f125d))) (q (q (w 0x27c1918103025a 0x25242cf89011282 0x31c28d892e80ff 0x364394874512c6) (w 0x1e8c3cc80d501be 0x147c298898f139e 0xf5403f84ff0a32 0x219400e88cd010e)) (q (w 0x25042cf84690716 0x135c4a689491202 0x136426f803511c6 0x764a684e3108a) (w 0x191403fc2071271 0x69a043c385119a 0x2504043892f0466 0x238c1c588651046)))) (q (q (q (w 0x208c000801d006a 0x12c449180cf129a 0x28ca000c09b095e 0x18200ec73b0f32) (w 0x197c1ce89810ca6 0x374000801c806b 0xd44a6894900c3 0xd641188451246)) (q (w 0x69c174851f011d 0xd610d803503da 0x211401a80611299 0xd64a489231046) (w 0x9940c3406198da 0x29dc380872f05d6 0x258c335813f0b66 0x3643a586ff0e1e))) (q (q (w 0x28cc4bc87a30f32 0xe2c432810d08d2 0x252448089410002 0x253401a882302ca) (w 0xc0d3892300c2 0x13dc27480088007 0x38d42358aaa806b 0xd1414f40619002)) (q (w 0x158a043c9490002 0x5041f6810700ba 0x1bfc3ad846912f2 0x2002047ca330f46) (w 0x256471894908de 0x25e27c809700e1 0x2de432282850055 0x25c04a402b874e)))))) (q (q (q (q (q (w 0x364015886505d2 0x1d6c3a586ff01be 0x25240478a330f46 0x2504480892311c6) (w 0xd1c517402b8002 0x2524000802b129a 0x21c422892311c6 0x248c00188e31046)) (q (w 0xe5c16c88648057 0x25e40a0803300ba 0x28cc3d1875b0dfe 0x248c471894908d2) (w 0xce00089411202 0x24bc10781db0405 0x219416e8d131256 0x15c09f810b0076))) (q (q (w 0x37c06c85630062 0x332c42288cd0066 0x28cc3d1875b0dfe 0x240449188e31292) (w 0xc01580011282 0xdc471402b9046 0x176a018c823108a 0x1e8c4a6852f09fe)) (q (w 0x437b86ff0e76 0xc600180308067 0x28c201bc4f90109 0x18c0cd403b868e) (w 0x1b4c0cf80110012 0x140c0544011856a 0x20040088865010b 0x4687852f137e)))) (q (q (q (w 0xdc4a689011282 0xd1c01d80d51416 0x238c0008037129a 0xc5405440119246) (w 0x21e24f803b937e 0xc01580110061 0x3741f440039046 0x248c4118001108a)) (q (w 0x29ca008c9490006 0x11a403283e917a2 0x208c00084f90b3e 0x359a015c0031246) (w 0x2a545f080fd09f6 0xb34394896313d2 0x1e8c3cc879b067e 0x28cc5398a0d01be))) (q (q (w 0x11a4032894107d2 0x4015894d0b3e 0x248c00889490006 0xcc0a040119046) (w 0x248c008800300ca 0xae422882301ba 0xd9c1d983850631 0xadc0d589550d46)) (q (w 0x248c411800100c2 0x238c01580110006 0xd4c01b894c8063 0x208c01880650282) (w 0xc601580110006 0xf4a019c38b11c5 0x33e45dd8c8f0342 0x13e4356836b0a6e))))) (q (q (q (q (w 0x104c37740618662 0x1bdc4b1866b0b66 0x36406f810d15c2 0x1844a681a700ca) (w 0x2504000803310ca 0xce47180d51202 0x66c49781f90011 0x18c1c882a307ae)) (q (w 0x1b04400819f0da6 0x401b894d068e 0x1b1c5fc88608003 0x2b843d1810b0eb6) (w 0x25341a983470076 0x25040008865006e 0x37c06c80331202 0x208c015803101aa))) (q (q (w 0x12bc00880031246 0xc1400d40018136 0x1a8c2ff82688007 0xa941be40118532) (w 0x1a7c037401b949e 0x12c4000402b8622 0x15c401383288003 0x1d8c16583d10ac2)) (q (w 0x410e40278fbe 0x4621403191c6 0x429484c08067 0xee00084c0806f) (w 0x1be2030c0010911 0x383419584051bbe 0x23e29f80c480c7 0x25600080231229)))) (q (q (q (w 0x12401380c90fd5 0x2002013c4f10a7e 0x252413e82950102 0x24bc63b85d1145a) (w 0x24ac0d186d3004e 0x252437c80dd108a 0xdc491839d1046 0x2544a683470066)) (q (w 0x12442ba40278062 0x382040c53f03fe 0x2c1430480d10202 0x114248808115de) (w 0x1260ff853f0092 0x12449785d112a1 0xe7401980371246 0xd1c01388650c2e))) (q (q (w 0x25240188095129a 0x24e400089151046 0x4411891503ca 0xea2013c0610066) (w 0x254c62040378daa 0xe5c0194049995a 0x256087837480c3 0x10241ee81bd17f9)) (q (w 0x2ac46b484a715ce 0x1bd437d89b512be 0x25e0e180650dee 0x253204cce251829) (w 0x8e00089150046 0x17fc1d08a351729 0x190c49c849303fe 0x191c46689bd0552))))))) (q (q (q (q (q (q (w 0x9c00089150d42 0x10dc49c409b8076 0x399c321892f0376 0x23344de806515f2) (w 0x208c013809b0c8e 0x27e00089150062 0x13c40bb897b1001 0x1bf43ac809f108a)) (q (w 0x26c03088650cee 0x4013891509fe 0x8c1a3803b1046 0x64466409b8062) (w 0xf6c49c86470926 0x2194087895907aa 0x4013891500c2 0x24ba00cc09b1046))) (q (q (w 0xf6c49c80971aca 0x19dc323895907aa 0x640308865021e 0x401389151282) (w 0x6604d80231046 0x2544f380b310c9 0x448a884501ba 0x208c0188023068e)) (q (w 0x331c6f18cb28047 0xad43508023035a 0x14c71a806508fa 0x9c411803b0032) (w 0x8e41a81428033 0x50a013c0010261 0x46c0ce892b00d6 0x28aa01dc0f1060a)))) (q (q (q (w 0x11470a406b89ae 0x16da04ac949041e 0x8a401781ff07a2 0x3d40e98083043e) (w 0xbe1538073060a 0x240c4c583af16c9 0x18dc1628253049e 0xbc41a82f7043e)) (q (w 0x200403989bd054e 0x1e8c3ad8345074a 0x24bc337894d03fe 0x31742448939008a) (w 0x191c466830508d2 0xc400c806110ca 0xbe4a48001122a 0x29643488605075d))) (q (q (w 0x26da041c6950ca6 0x6401780978232 0x448a8647119a 0x26e2838d0a805f) (w 0x2534041806b09f9 0xbc2e989490136 0x21942838647119a 0x2454018834500c2)) (q (w 0x2d34625402f8002 0x194c4a48031074a 0x1cc003802280d7 0x2002003c3050352) (w 0x1d6c3e1800700d6 0x219462e87a30f3a 0x245427c80f10076 0x11a401788450a52))))) (q (q (q (q (w 0x6418280951292 0x1a011c0010066 0x26ac40084d701e2 0x24e4022892f100e) (w 0x31743ce87c30912 0x25341a3839710ca 0x6401983050046 0x14a400089150062)) (q (w 0x2524234802f108a 0xcc6ff808c800f 0x2114000891509f2 0x8e0188007005e) (w 0xd1c0198dff0ba5 0x25240038023129a 0x1e00089150062 0x1a011c4f90131))) (q (q (w 0x245400c8033012e 0x9fc20a403b8002 0xea43ee81bd0cca 0x1d6c3a2896317f2) (w 0x1ae1a387a30f32 0x1ec43ee81bd0bb9 0x1d4c3bc89b512c6 0x137c03583c50292)) (q (w 0xd1c28382c1146e 0xec030886500d7 0x25044808023129a 0x211400089150062) (w 0xcc0038611005e 0xb1c16b83ae800f 0xbe04189bd09fa 0x1c49184bd0031)))) (q (q (q (w 0x157415285f6800f 0xd4413a40198452 0x46f980768063 0xc2019c0070016) (w 0x190c49b403188d2 0x18600083608077 0x2172039c00b1be5 0x3745c88083872e)) (q (w 0x403b800b0c72 0x1dc2348643000e 0xec0198001000e 0x400380770016) (w 0x1dc0058b388067 0x12fc01980070002 0xce0008361000e 0x245a046c6431189))) (q (q (w 0xc600089130062 0x24ec06e84e30039 0x76321800b1036 0x1c01dc00b0075) (w 0xc4003801d012b 0x4cc25a401d8066 0xcc018801d0c86 0x2c0008b7d000e)) (q (w 0x55c484401d800e 0x7600e80608063 0x12d2019c1c100b5 0x12ec003405b8c86) (w 0x2e3200ec01d00c3 0x1b440a40978016 0x244a04cc64300db 0x244a04dc9370c86)))))) (q (q (q (q (q (w 0x245a04ac001012a 0x31b446d407780ee 0x74321800b1276 0x27e000800700ee) (w 0x2bb2054c64300ed 0x36dc252833709fe 0x246c49d84f908d2 0x1dc00e86430016)) (q (w 0x27e04f8001000e 0x2de03b800b1715 0x27c000803b00ed 0x27e00384bb000e) (w 0x2354013c02704dd 0x90420740bb8002 0x1f0c3fe861d04c6 0xcac3cc879d12c6))) (q (q (w 0x141c2348531150e 0x21742be85d1021e 0xac00d8651124e 0x246c46d82510622) (w 0x7404f86430016 0x215a00dc0bb000e 0x4c445f801d872e 0x243c47380850002)) (q (w 0x27c1a3800112ca 0x127c298402b8036 0x6c04f84690056 0x191c1cb88c48057) (w 0x141c003800b10ba 0x21601586430056 0x45408780831189 0x2c479893300c6)))) (q (q (q (w 0xb044b2802b000e 0x27c00d8347010a 0x40fb802b0c86 0x404d80070016) (w 0x9a00dc0070016 0x1fa418140278002 0xa4418680ab1592 0x19401388d5068e)) (q (w 0x161c48788e7013e 0x4003800b121a 0x13bc1c5885c804f 0x1c00588db08d2) (w 0xd7c26885d28057 0x27c032802b068e 0x6e00d80270c86 0x1c00d80010061))) (q (q (w 0x2c4fb401b812a 0x1c25f800100da 0x461f401b8036 0x6a013c0070016) (w 0x9c45f401b80c2 0x1c00d8225060e 0x318c48540278002 0x4cc17483d70412)) (q (w 0x2ec1ce802700ee 0x9e000801b000e 0xae0008397117d 0x9c015808710ad) (w 0x1dc05d890f11ce 0x1c1098001000e 0xc1c32840278002 0x120c013800b1be6))))) (q (q (q (q (w 0x139a015c0070036 0x30e464b8bad0c0a 0x2c6f980268063 0x1a6c0154061800e) (w 0xb2015c01b000e 0x1a9427c8b4906e6 0xb600d85e1000e 0x34a031c47b0011)) (q (w 0x190c00380610016 0x12ec48d406d804e 0x21632180838016 0x24ea043c39700c1) (w 0x351c41e802d00d6 0x249c043885d021e 0xac013801b0c22 0x2c49988f300da))) (q (q (w 0x85460b402d800e 0x357c1d486c70e42 0x5fc01986cf00aa 0x20f4011893b068e) (w 0x70c2cc8af906ba 0x2c4798933005a 0xba4013801b000e 0x1b4015806500c2)) (q (w 0x1a00dc0270c86 0x9c321801b0106 0x600080990037 0x4003801b0969) (w 0x2ffa003c6410003 0x306a00dc00101ba 0x18fc00040278026 0x192c00984c08057)))) (q (q (q (w 0x310a019c001005b 0x30a446a40618026 0x1d6c48b81f5122e 0x40098cfb0fb6) (w 0x49c5a788d480d7 0x1ac00080130c96 0xce000863f0066 0x2035cca50775)) (q (w 0x43f3806d8026 0x4c33e40338066 0x21e00988148107 0x22fa04ac0171219) (w 0x5e0008007002e 0x245a04cc013117d 0x254249806d1c46 0x4c48640958002))) (q (q (w 0xcc04a80168137 0x2560098916802f 0x5e000863f002d 0x20dc05c8d25117d) (w 0x243c00d86190d2a 0x5c1db803300da 0x5e0158001012a 0x186200dc01311a9)) (q (w 0x242204fc0010026 0x20448540ab8026 0x8b42ff80990b2a 0x26c00980010c82) (w 0x27c1a384470002 0x5e00b80010066 0x25742838e5d027d 0x18fc00b4033821e))))))))) (q (q (q (q (q (q (q (q (w 0x11dc00640178002 0x20600988e6801b 0x21c000863d002d 0x5e000863f0002) (w 0x242a04fc4f509cd 0x4c48940b98026 0xc2ca890a8177 0xe00b80011732)) (q (w 0xd82062c4b7002d 0x2ac0628017097a 0xc1402240c58002 0x31e08c8016808b) (w 0x316000863f0189 0x33e00081270175 0x140c11c8ccb0e99 0x215c6aa85310a66))) (q (q (w 0x4cc0db80cf072e 0x2ec23480170172 0x1e943ed875b018e 0x19343ec89870fa2) (w 0x26400184b30002 0xe07780170002 0x404c811f0089 0x18fc0628003002e)) (q (w 0xe00086410002 0xac04c83850035 0x21a40018001000e 0xe00080130002) (w 0x1e000806d1835 0x18640118029106d 0x245c00380011226 0x122c36c402380da)))) (q (q (q (w 0x13e42348d850b9e 0x1f5c3e187db0eb6 0xc48b86190c9a 0x1dec03683610002) (w 0xa6011800100da 0x186401483451839 0x1b400080030046 0x272011c017097a)) (q (w 0xc00b8133036e 0x74036890f0002 0x1864003806d0046 0x12f4036836100da) (w 0x1684000863f002e 0x324a000c0030002 0x105a001c00106b6 0x310a003c64b0c7e))) (q (q (w 0x12fc00080f70c2a 0x42d340178966 0x11b42858e090476 0x429f851505b6) (w 0x1a3c58a83ba803b 0x12a42198cbf0032 0x14fc248808f03b6 0x66000830b03b2)) (q (w 0x9ac01e867118e9 0x72c28e40238002 0xaf417d856f0876 0x400340298002) (w 0xf44058806a800f 0x4c003402b890e 0x1c258894c800f 0x12c40148070808b))))) (q (q (q (q (w 0x10a4481406b800e 0x196c55680230476 0x14fc248808f03b6 0x114243800700d6) (w 0x8e00084b103b2 0x128c035c0071a45 0x42da804480db 0x88c2a8869c80e3)) (q (w 0x121c30185570006 0x2f5a04ec0010ca6 0x7bc6028a4b16e2 0x11a42cf829100ca) (w 0xaf419289bc8163 0xc3406a80b1119a 0x31600084871272 0x6ec1f380a312ed))) (q (q (w 0x28e00082e702c6 0xd2422181e902cd 0x2a8c5528aab0676 0x194602829102f2) (w 0xe645a540c788d2 0xcdc21180cf95be 0x13fc06380d50146 0x2444668223180a)) (q (w 0x11a404e8845018a 0x1c44a482910b3e 0x24044a08045002e 0x8c003806511c6) (w 0x1c056800100da 0x86402240178962 0x32c49c4017802e 0x1c00b89150c86)))) (q (q (q (w 0x5c05b40078002 0x5c0544023800e 0x69422a809e808b 0x16bc4ce8cd30062) (w 0x1da018c6930bc2 0x1b6003801700b6 0x1ba022c045000d 0x114a037c001014a)) (q (w 0x217427f838b0722 0x45403784ef139e 0x1a4c1158469118a 0xc4022891b126e) (w 0x1dc01184bb00da 0x400b80070016 0x23c287855e800f 0x764003865f0922))) (q (q (w 0x191c69140178002 0xb8a018c6410047 0x9e2022c26b01d6 0x1ce2036c0010616) (w 0x19044a48641003a 0x17dc01586d6803b 0x5c2548433007a 0x197c29f8491011e)) (q (w 0xf8c00081d9000e 0x7430882e9073a 0x238c00c8738802f 0x197c00e8611002e) (w 0x190448a8641000e 0x660008044802f 0xeaa00bc647002d 0x148c02c8801051e)))))) (q (q (q (q (q (w 0x7bc2c68bbd10ca 0x1904018801700ca 0x5c174807f0002 0x168c008401d8c82) (w 0x7447186451272 0xdb2008c641108a 0x24e40518337019e 0x301411184ff0162)) (q (w 0x4cc174839d0522 0xc4342848700ca 0x252423480170b3e 0x211425789230022) (w 0x125200ec0010c82 0x1bfc1e187a30b82 0x4086813f0e0e 0x744718b870057))) (q (q (w 0x444a4859f08d2 0x19442284af1246 0x4601880170c82 0x2e4c081849b10c9) (w 0x1e8c1ea86ff027e 0x25242cf8a331a26 0x138c3228939040e 0x5c03282e9000e)) (q (w 0x190448a80110062 0x191c3208915015a 0x5e31f80990023 0x7f417d82770441) (w 0x18f404d401d8002 0x5e00080170122 0xc617c828106f5 0x5f200bc63f002d)))) (q (q (q (w 0x3dc30a403d8002 0x400b8011119a 0x1522022c0171046 0x238c4a4818304ee) (w 0x7401e857d091e 0x245419b890307b6 0xa419380190396 0x24e415e81d905f6)) (q (w 0x5c00888cd0122 0x26f2014c001008a 0x233415e86850b36 0xf600080170022) (w 0x11ec2658bdd0fd5 0x95401f845b08ea 0x19409689bd055e 0x7a01fc6c11002))) (q (q (w 0xfac08e89b1080e 0xbbc51584ff095a 0x163401f89bd055e 0x200424380911272) (w 0x21141a684e30d82 0x6d44918029000e 0x2334257803d030a 0x1140998011002e)) (q (w 0x153a00fc001073a 0x7c172403f869a 0x211401f80d5057a 0x19400888cd007a) (w 0x1c00b80450052 0x7744de401f8002 0x444668949003e 0x2ca00fc001002e))))) (q (q (q (q (w 0x1aa202cc011002e 0xfc00f806f81aa 0xf4422805910ca 0x24540148065000e) (w 0x4400b88cd008a 0x42c5fb401f8002 0xf6402f403d8002 0x1f8438384df09b2)) (q (w 0xe5c432803d0a6a 0xc3423481530d12 0x1c2a1801f0522 0x163403289011282) (w 0x248c04889390052 0x444668915095e 0x7e0008017008a 0xaf400f803111c5))) (q (q (w 0x40088017119a 0x5c4668091136e 0x12c4008c0010022 0x2c6f980110e12) (w 0x56c40140178022 0x741dd401f9042 0x72c0ec83270032 0x400882ff057a)) (q (w 0x4417f8c628033 0x6200ec001002e 0xc3200cc011090a 0x12c4486891300de) (w 0x4417f801d0016 0x400b806b0032 0x12c40be88d48053 0x400880170052)))) (q (q (q (w 0xc634286a88053 0xbfc00e8019003e 0x1c00b8011097e 0xbfc018401f8002) (w 0x1a2407480318002 0xec148846909de 0xa400c8007003e 0x1e0088017003a)) (q (w 0x214a00ec05b0021 0x5f400588db1a22 0x440148007003a 0x1e00080170032) (w 0x12c400384bb06c1 0x418f40078022 0x5e00082de8023 0xc8200cc00105c5))) (q (q (w 0x4172401d8002 0xa600082e6803f 0x3aa01ec0010d09 0x407f403f8002) (w 0x16600082bc808b 0xd8a02dc00106b5 0x41b6405f8002 0x1be000843880d7)) (q (w 0xeb2038c00106e1 0x41ff407f8002 0x2460008422811f 0xde204cc001089d) (w 0x42b4409b8002 0x27e0008bf6813b 0x133a051c001038d 0x428240a98002))))))) (q (q (q (q (q (q (w 0x2c60008524815b 0xc4a059c0010b49 0x432a40c58002 0x32e0008656818f) (w 0xaea067c0010455 0x434740d18002 0x366000855681a7 0xd9206ec0010ad5)) (q (w 0x407b40df8002 0x39e00082fc81c3 0x196a074c00105fd 0x405240eb8002) (w 0x3b6000832c814b 0x82077c0010615 0x40eb40218002 0x3ce00082fa81e3))) (q (q (w 0x9c207ac00103a1 0x428b40f78002 0x10e000804281f3 0x30a07dc0010681) (w 0x2ef443240018002 0x3f624b894c8187 0x12e407fc0ab1245 0x6e00d88e28203)) (q (w 0x18e05a847500c5 0xfe01f80450775 0x2d602280f10031 0x3bc15280f5043d) (w 0x11407880288207 0x4e2014c0d30776 0xcd4497404581aa 0x12c447140d3800e)))) (q (q (q (w 0x238c0ac8822820b 0x1cf42b28472820f 0x16fc0cf80fa8217 0x26c50340fb8132) (w 0x17a04dc03f0776 0x1044de80f505ea 0x2a404d81fd05ee 0xe540798059016a)) (q (w 0x15942a0810b0137 0x348a054c007073a 0xa2c10240b580c2 0x1d643d1828317f2) (w 0x140c28486fd0dfe 0x1260868049195a 0x15c10580c10139 0x30c03d870d00ba))) (q (q (w 0xa5c4fa825f0e92 0xe8c5fc83a70696 0x23344328049021a 0x17645d80611282) (w 0x33841f380bd0881 0x2e5403a809d006a 0x2c4c02980670aea 0x4ec5c9801503ce)) (q (w 0x1d543a38abd05d6 0x200415a805d0ea2 0x22ec432810d0092 0x124c30888cd1282) (w 0x5942ff8001129a 0x245403e80ff007a 0x2d405480611272 0x17ac1998008806b))))) (q (q (q (q (w 0x22c00f825b0c6e 0x2cec035829d01e2 0x32941cc83910776 0xd429186d30132) (w 0x2a449c8493007a 0xd60308915090e 0x253401a89db1089 0x1f407f85ff0002)) (q (w 0x2a40308939122a 0xd61ce86d68003 0xd40c8813702a9 0x1b742198181000a) (w 0xc02d8d291942 0x194c06384f901b2 0xf424380a91272 0x1c0308001122a))) (q (q (w 0x16ac0f981748007 0x2fe41d388c9050a 0x26fc6aa828c800b 0x261c59686631806) (w 0x1d5c3ac89630f86 0xac02b80050ea6 0x342002c5d108d2 0x38d462687710786)) (q (w 0x148c65280fb1002 0x25342e8800510ca 0x12bc07f8e150006 0x24bc4a088bb090e) (w 0x24540548939119a 0x1840008949016a 0x2e5c3d14003800e 0x59c0b484610a12)))) (q (q (q (w 0x35c37f80e2800b 0x28cc4bc87a301b6 0xcec142872f000a 0x11a41d183a70692) (w 0x35c6974005821a 0x4ec00a8b13032a 0x1d543a38abd16f2 0x1608680050ea2)) (q (w 0x272c0668dfb1001 0x934012800908fe 0x328436e8433087a 0x19ec25087311a52) (w 0x194c26b84e109b6 0x329401f83990122 0x144328523090e 0x253470a84af01fe))) (q (q (w 0x44a48003108a 0x22ec4a088cd016a 0x18448a80a91272 0x15c4084015800e) (w 0x73a012c979027e 0x1e8c37f80250222 0x22ec2de80151466 0xc42288cd1282)) (q (w 0x12bc07f8469016a 0x1840008949122a 0x136c0538790802b 0x2c3c519853109ae) (w 0x1d543ac89e9130e 0x148c652803f002a 0x3fc234800510ca 0x250445d8487095e)))))) (q (q (q (q (q (w 0x25240548939119a 0x470a8003108a 0x1c0308915016a 0xd34218892e800b) (w 0x3fa00ac007108a 0xc0028015095e 0x18448a80011292 0x26a000c061158a)) (q (w 0xfa001c0070a82 0x5c00c82f50082 0x7fc17b89bd01ea 0x1641ce8003000b) (w 0x3482000c00101e6 0x2c40d80038c86 0x4c42588000802b 0x12c432188be802f))) (q (q (w 0x40058017118a 0x15041ce809a802f 0x1c00b80010016 0x1b407a89548003) (w 0x18c0448632802f 0x12c023848d0646 0x1a411d8103009e 0xacc07780290712)) (q (w 0x238c216854101d6 0x6600384870002 0x6cc00c838900dd 0x41c09980170716) (w 0x447180ef015a 0x3d402180288033 0x124c68c8231003a 0x245417886431272)))) (q (q (q (w 0x252407782b30032 0x14a4000806111c6 0x5c4714019800e 0x12741c3401d8002) (w 0x1c471894d01be 0x26bc2718c6a804b 0x7442280250053 0x238c0778611125e)) (q (w 0x6403080070002 0x762578c428033 0x6600c80611246 0x1607980590009) (w 0x142a083850135 0x1df4002c0070032 0x2c2a0809b0002 0x3b200cc007000a))) (q (q (w 0x140528387093a 0x62012c0070032 0x190c30c4017802e 0x2c00089370962) (w 0x600280a5044a 0x14258800b19d1 0x12c405b4019800e 0x20da012c025000a)) (q (w 0x1425886430052 0xa441e402b802e 0x1400580250056 0x12c40fb8019002e) (w 0x12ec00080050016 0x191c0514001800a 0x28a002c0070002 0x1c05140178c7e))))) (q (q (q (q (w 0x18fc30c40198002 0x12fc01188cc804b 0x8c050880c8047 0x34ec07b4023804e) (w 0xa604180010b42 0x37407b824f1379 0xac00a88228057 0xb200ac0230052)) (q (w 0x2b1405140238266 0xb600380010053 0xb400580050119 0x1600080070146) (w 0x28c25180730981 0xb600380010266 0xb4460864f1245 0x272011c0150046))) (q (q (w 0xcc02a885b038a 0x1f443d283b70146 0x1f644c387cf12be 0x1f6c37f813f017e) (w 0x45ff80650536 0x19dc42c402d800e 0xa6c3ed86ff0156 0x54401640358002)) (q (w 0xd405180330042 0x257c3ed86ff0046 0xa6c3ec89870f9e 0xe5c0008007002a) (w 0x2d542d5402d8046 0x1d643d181bf17f2 0x1bec37e86ff1562 0x21944a6859919d6)))) (q (q (q (w 0x1944a0892f1202 0xce00380010146 0x28c2a786431669 0x354000800700ca) (w 0x2c0748031011e 0xce02c839d0066 0x102a017c0cf005d 0x248c005891b0962)) (q (w 0xb41cb802f0066 0x12d200ac0150046 0x9c001c1070006 0x4c012402d802a) (w 0x1862002c005004b 0x230449184b10c8e 0x540168025000a 0xc00a8024800b))) (q (q (w 0xe140824003802a 0x2572019c4c1005b 0x236c1ed808f008a 0x2c032805910a2) (w 0x90c1c2800101d2 0xcc0188397010a 0x94017802d0c32 0x5400280030266)) (q (w 0x1605d8d228007 0x190c49b800b1479 0x248400b8005800a 0x5600380010006) (w 0x28c00a803b1291 0x40018921000a 0x1634b8003800e 0x5da00ac12f0005)))))))) (q (q (q (q (q (w 0x327441b87f709e2 0x5e0008013132e 0x26f41d3827d001d 0x21a42ff8017077e) (w 0x1d6c2d080130d42 0x31404a829b0fb6 0x18fc0008003002a 0x7c5ad88008027)) (q (w 0xf4278801102ee 0x1c000892f0b32 0x32401f801e8023 0x18a4004825304ae) (w 0xd341cf827d001e 0x321c3178011108a 0x3f425d80590d42 0x342ff8529018a))) (q (q (w 0x14401f40098742 0x17c00f81e705de 0x26cc13b8bd700f2 0xf54049827d0546) (w 0x378c0d7818f001e 0xe3c4de800909fe 0x1bf43858ab10eb2 0x43c67586f50df6)) (q (w 0x17a42ff839710ca 0x24bc2cc84af122a 0x19409984bb0026 0x16400186a1000a) (w 0x160038001002a 0x12ec012838511c5 0x160018005002a 0x12ec4a48a3d0175)))) (q (q (q (w 0x249a001c003000a 0x2dfc2c985870016 0x2c9a002c0070002 0x2607c80e7087e) (w 0x6ec3ac848b003d 0x1409f89770dfa 0x252006c0010522 0x2e4497400f939a)) (q (w 0xa44914011800e 0x4e0038001004e 0x400380a301c9 0x3da00ac00b1be6) (w 0x40438c1d066e 0x39c03f89bc802f 0x16400b882301c2 0x5c015818a802f))) (q (q (w 0x8c00180af019e 0xa605180fe803f 0x272015c001000e 0x4240a9816b1202) (w 0x4fc0a08a330c7e 0x1bec3ce8b6d00aa 0xc14883770eae 0x34c641800100ca)) (q (w 0x82015c02b0946 0xddc27786fb0196 0x86000806508d2 0x2a2c01080cf1249) (w 0x12c418d865100ee 0x7c015800b01d2 0x1c00186110046 0x33ec68b401f8002))))) (w 0x4460187c1138a 0x4042348291000a 0xc00f87cd0002 0x43))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,112),(2,925801),(3,229),(4,453139857222688730249083494441),(5,2040039),(6,53802659718039310000373768),(7,1013413278573862998),(8,16643817558),(9,136354475720729),(10,136904231534617),(11,9150409281419925266456),(12,6510264345),(13,136352327450688),(14,16644841654),(15,15033401409),(16,1117015865104539672),(18,991296),(19,1491065),(20,9150612004426052083737),(21,136354474762265),(24,16711606429),(27,34156139369251541522808880),(30,1286293),(38,123314603042283878139658306),(44,1499315),(56,140754200363191),(64,8120877123),(67,83571004588056),(71,9298023805445085560980),(75,136902083272768),(79,2435096331165020241924),(87,16912449560),(88,136901479923869),(89,16712007873),(110,12282265753),(115,12416639129),(116,16711622839),(124,96720817766620781720641577),(128,16644833376),(131,136347495432216),(154,37783101119874337782046742),(188,4169256927622238248980),(242,9150409285268282744855),(397,1080992019110461481),(498,386283236050378982394293657624),(543,6789203543979815608381),(547,66524816048169),(659,136352327458880),(672,15436906723),(703,279807093676109723846278717476),(739,11806479219254303727645),(785,15089828501747556081668),(794,126456052252696),(804,136354542321750),(820,37783101313557161721536541),(916,3547433),(941,3547457),(990,1445714860993978404),(1150,136902083346496),(1376,10920981424784978264089),(1439,1661896989560578108),(1504,89464348029139843910148101),(1535,66523205148692),(1537,111225787599528250737033264),(1661,25233924209),(1675,136347495612440),(1680,16710811672),(1709,137454121533589),(1761,16980385975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743026 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x39c601843f167d 0x5c31f8823125e 0x404234802100b2 0xc00f8291000a) (w 0xf9200bc001000e 0x11a42bf81bb0162 0x205c40d86350ba2 0x5c00584bf1032)) (q (w 0x1c0008003003e 0x23a010c02b002f 0x1c401886811ab6 0xc6c00a805901d2) (w 0x5c010800b0a82 0xe74308801f0cbe 0x5600380010006 0x370c0574017803a))) (q (q (w 0x3e40dd87bc803f 0x1744002808701ba 0x5c00f80030022 0x8668b8001002a) (w 0x18fc4118009125d 0x54001801f0042 0x1c000801700b2 0x3c19b84468013)) (q (w 0x27a007c6490002 0x171c5608bc10072 0x3543ad8729001a 0x33ec0408bff0fb6) (w 0x19402c8291000a 0x5c004800f0022 0x19240008003002a 0x370c4a6400f802a)))) (q (q (q (w 0x18fc00740118c7e 0xf40f2800c803f 0x188c026400d80b2 0x36c01b84dd083e) (w 0xd34334813502f2 0x24042e8800d108a 0x4400f8941125e 0x5c0048065001e)) (q (w 0x540018291000a 0x52002c0070002 0x41a002c0050976 0x4c004c005004a) (w 0x1c0148008801b 0xe1429340098002 0x26002800d0012 0x9c00283850035))) (q (q (w 0x74004400d8c7e 0x1400688e3070a 0x23f2006cd210013 0x3400480050032) (w 0x184418d80b2801b 0x24001c00b0006 0x2e0008007001a 0x2c0048005012d)) (w 0x400380090006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h59 h64 h81 h95 h106 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u37 Z1873 37),Z2838⟩,⟨⟨Z284,Z4013,Z284,Z284⟩,Z1189,(R Z2059 u100 100),(R u127 (R u95 Z3241 95) 127)⟩,⟨⟨Z506,Z4097,Z506,Z506⟩,Z1425,Z2383,Z3445⟩,⟨Z722,(R u95 Z1584 95),Z2651,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1037,(R u37 Z1910 37),Z2897⟩,⟨⟨Z336,Z4035,Z336,Z336⟩,Z1217,(R (R u106 Z2168 106) u122 122),(R u127 Z3298 127)⟩,⟨⟨Z550,Z4137,Z550,Z550⟩,(R u21 Z1455 21),Z2426,Z3509⟩,⟨Z806,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u36 Z2667 36),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3956,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u37 Z1962 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u1 Z411 1),Z4056,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1271 121),(R u108 (R Z2274 u100 100) 108),Z3321⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4156,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1510,(R Z2537 u81 81),Z3568⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2700,Z3828⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3976,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1132 21),Z2019,Z3178⟩,⟨⟨Z476,Z4075,Z476,Z476⟩,(R Z1337 u122 122),Z2344,Z3390⟩,⟨(R Z668 u69 69),Z1537,(R Z2592 u122 122),Z3635⟩,⟨(R Z930 u81 81),Z1808,Z2790,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,(R u101 Z1890 101),(R u127 Z2849 127)⟩,⟨⟨Z289,Z4020,Z289,Z289⟩,Z1195,(R u121 (R u106 Z2096 106) 121),(R u127 Z3251 127)⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,Z1430,Z2391,Z3458⟩,⟨(R Z746 u16 16),(R u127 (R u95 Z1588 95) 127),(R u36 Z2655 36),Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,(R u101 Z1932 101),Z2909⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1221,(R u108 Z2201 108),Z3303⟩,⟨⟨Z556,Z4142,Z556,Z556⟩,(R u85 Z1481 85),Z2435,Z3515⟩,⟨Z814,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2678,Z3783⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3961,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R (R u59 Z3024 59) u63 63)⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),(R u37 Z2291 37),Z3326⟩,⟨⟨Z634,Z4162,Z634,Z634⟩,Z1514,(R (R Z2562 u49 49) u58 58),Z3578⟩,⟨Z903,(R Z1737 u42 42),(R u101 (R u85 Z2742 85) 101),Z3832⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,(R u85 Z1156 85),(R u36 Z2028 36),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4084,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1341,(R u106 Z2362 106),Z3417⟩,⟨Z681,Z1541,(R Z2617 u49 49),Z3645⟩,⟨Z941,(R Z1813 u100 100),Z2794,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3926,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1013 u28 28),(R u101 Z1895 101),Z2859⟩,⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1200,(R u121 Z2109 121),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z520,Z4128,Z520,Z520⟩,Z1438,(R u127 Z2411 127),Z3488⟩,⟨Z751,(R u127 (R u95 Z1595 95) 127),(R u36 Z2659 36),Z3752⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,Z1225,(R u108 (R u106 Z2252 106) 108),Z3307⟩,⟨⟨Z560,Z4146,Z560,Z560⟩,(R u95 (R u85 Z1488 85) 95),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3524⟩,⟨Z820,(R u95 Z1641 95),Z2686,Z3816⟩⟩,⟨⟨⟨Z139,Z3966,Z139,Z139⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z449 65),Z4065,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2313 101),Z3333⟩,⟨Z645,Z1519,Z2573,Z3614⟩,⟨Z920,(R u106 Z1758 106),Z2764,Z3859⟩⟩,⟨⟨⟨Z181,Z3990,Z181,Z181⟩,(R u95 (R u85 Z1166 85) 95),Z2045,Z3193⟩,⟨⟨(R u106 Z498 106),Z4088,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1375,(R u106 Z2368 106),Z3427⟩,⟨Z699,Z1545,Z2639,Z3654⟩,⟨Z946,(R u36 Z1825 36),Z2798,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64)⟩,⟨⟨Z331,Z4030,Z331,Z331⟩,Z1206,(R u106 Z2152 106),(R u127 Z3294 127)⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,Z1444,(R u127 Z2420 127),Z3500⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1599 95) 127),(R u36 Z2663 36),Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,Z1229,(R u108 Z2259 108),Z3316⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4151,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1501,Z2476,Z3551⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2696 u100 100),Z3823⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3972,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1112 85),Z2009,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z462,Z4071,Z462,Z462⟩,Z1325,Z2332,Z3375⟩,⟨Z651,Z1530,Z2586,Z3618⟩,⟨Z924,(R u36 Z1771 36),Z2770,Z3863⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4003,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u95 (R u85 Z1170 85) 95),Z2052,(R Z3207 u122 122)⟩,⟨⟨Z502,Z4092,Z502,Z502⟩,Z1421,(R u106 Z2374 106),Z3434⟩,⟨Z714,Z1550,(R Z2645 u123 123),Z3661⟩,⟨Z968,(R (R u36 Z1840 36) u44 44),Z2804,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u37 Z1879 37),Z2839⟩,⟨⟨Z285,Z4017,Z285,Z285⟩,Z1190,(R Z2062 u100 100),(R u127 Z3245 127)⟩,⟨⟨Z512,Z4098,Z512,Z512⟩,Z1427,Z2386,Z3446⟩,⟨Z723,(R u95 Z1585 95),Z2652,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u37 Z1911 37),Z2906⟩,⟨⟨Z343,Z4036,Z343,Z343⟩,Z1218,Z2170,(R u127 Z3299 127)⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,(R (R (R Z1470 u25 25) u31 31) u61 61),(R u127 Z2427 127),Z3510⟩,⟨Z807,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2674,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3957,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1079 21),(R u37 Z1969 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2276,Z3322⟩,⟨⟨Z612,Z4157,Z612,Z612⟩,Z1511,Z2541,Z3569⟩,⟨Z898,Z1712,(R u37 (R u21 Z2710 21) 37),Z3829⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3977,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1133 21),(R u36 Z2022 36),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z484 u42 42),Z4076,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1338 u122 122),Z2345,Z3395⟩,⟨(R Z670 u69 69),Z1538,(R Z2593 u122 122),Z3639⟩,⟨(R Z932 u81 81),Z1809,Z2791,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u101 Z1891 101),(R u127 Z2850 127)⟩,⟨⟨Z290,Z4021,Z290,Z290⟩,Z1196,(R u121 (R u106 Z2100 106) 121),(R u127 (R u95 Z3252 95) 127)⟩,⟨⟨Z517,Z4125,Z517,Z517⟩,Z1431,Z2395,Z3460⟩,⟨(R (R Z747 u16 16) u31 31),(R u127 (R u95 Z1589 95) 127),Z2656,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1048 21),(R u101 Z1933 101),Z2910⟩,⟨⟨(R Z375 u16 16),Z4042,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1222,(R u108 Z2205 108),Z3304⟩,⟨⟨Z557,Z4143,Z557,Z557⟩,(R u85 Z1482 85),Z2437,Z3517⟩,⟨Z817,(R u95 Z1634 95),Z2680,Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),(R u101 Z1987 101),Z3052⟩,⟨⟨(R u65 Z443 65),Z4061,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R (R Z2299 u41 41) u61 61),Z3327⟩,⟨⟨(R Z639 u5 5),Z4163,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1515,(R (R Z2563 u49 49) u58 58),Z3579⟩,⟨Z904,(R u106 Z1755 106),(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩,⟨⟨⟨Z175,Z3983,Z175,Z175⟩,(R u95 (R u85 Z1157 85) 95),(R u36 Z2029 36),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4085,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R (R Z1362 u25 25) u28 28) u31 31),Z2365,Z3418⟩,⟨Z690,Z1542,Z2630,Z3649⟩,⟨Z943,(R Z1814 u100 100),Z2795,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,(R Z1014 u28 28),(R u101 Z1896 101),(R Z2880 u64 64)⟩,⟨⟨Z300,Z4027,Z300,Z300⟩,Z1201,(R u108 (R u106 Z2144 106) 108),(R u127 Z3291 127)⟩,⟨⟨Z521,Z4129,Z521,Z521⟩,Z1440,(R u127 Z2414 127),Z3491⟩,⟨Z752,(R u95 Z1596 95),Z2660,Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3947,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,Z1226,(R u108 (R u106 Z2253 106) 108),Z3308⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,(R u85 Z1490 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3525⟩,⟨Z825,Z1658,Z2688,Z3818⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 Z2322 101),Z3337⟩,⟨Z647,Z1520,Z2579,Z3615⟩,⟨Z921,(R Z1761 u100 100),Z2765,Z3860⟩⟩,⟨⟨⟨Z184,Z3997,Z184,Z184⟩,(R u85 Z1167 85),Z2046,Z3198⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R u95 Z1379 95),Z2371,Z3428⟩,⟨Z700,Z1546,(R Z2641 u123 123),Z3656⟩,⟨Z959,(R u36 Z1831 36),Z2799,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z1905,(R Z2884 u64 64)⟩,⟨⟨Z333,Z4031,Z333,Z333⟩,Z1214,(R u108 (R u106 Z2154 106) 108),(R u127 Z3295 127)⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,Z1445,Z2421,Z3501⟩,⟨Z772,(R u95 Z1600 95),(R u36 Z2664 36),Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,Z1230,(R u108 (R u106 Z2261 106) 108),Z3317⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4152,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1503,(R u108 Z2479 108),Z3563⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3824⟩⟩,⟨⟨⟨Z155,Z3973,Z155,Z155⟩,Z1128,Z2011,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z470,Z4072,Z470,Z470⟩,Z1326,Z2333,Z3380⟩,⟨Z654,Z1532,(R Z2588 u122 122),Z3619⟩,⟨Z925,(R u36 Z1773 36),Z2771,Z3864⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4006,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1171 85),Z2053,(R Z3209 u122 122)⟩,⟨⟨(R u106 Z503 106),Z4093,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1422,Z2375,Z3436⟩,⟨Z719,(R u95 Z1580 95),(R Z2646 u123 123),Z3663⟩,⟨Z969,(R (R u36 Z1842 36) u44 44),Z2806,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u127 Z2840 127)⟩,⟨⟨Z287,Z4018,Z287,Z287⟩,Z1191,(R Z2063 u100 100),(R u127 (R u95 Z3246 95) 127)⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,Z1428,Z2387,Z3447⟩,⟨Z724,(R u127 (R u95 Z1586 95) 127),(R u36 Z2653 36),Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1039,(R u37 Z1913 37),Z2907⟩,⟨⟨(R Z350 u69 69),Z4037,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1219,Z2188,Z3301⟩,⟨⟨Z554,Z4139,Z554,Z554⟩,(R u95 (R u85 Z1475 85) 95),(R u127 Z2428 127),Z3512⟩,⟨Z811,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2675,Z3776⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R u37 Z2278 37),Z3323⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,Z1512,Z2554,Z3570⟩,⟨Z899,(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3830⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3978,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1141 21),(R u36 Z2023 36),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z488,Z4077,Z488,Z488⟩,(R Z1339 u122 122),(R Z2354 u42 42),Z3412⟩,⟨Z671,Z1539,Z2594,Z3641⟩,⟨(R Z934 u81 81),Z1810,Z2792,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3924,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1008,(R u101 Z1892 101),Z2851⟩,⟨⟨Z291,Z4024,Z291,Z291⟩,Z1197,(R u121 Z2102 121),(R u127 (R u95 Z3253 95) 127)⟩,⟨⟨Z518,Z4126,Z518,Z518⟩,Z1433,Z2400,Z3465⟩,⟨(R (R Z748 u16 16) u31 31),(R u95 Z1591 95),(R u36 Z2657 36),Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z2911⟩,⟨⟨(R Z378 u16 16),Z4043,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1223,(R Z2222 u123 123),Z3305⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,(R u95 (R u85 Z1484 85) 95),(R (R Z2457 u16 16) u44 44),Z3519⟩,⟨Z818,(R u95 Z1637 95),Z2682,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),(R u101 Z1988 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4062,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1305,(R u101 Z2304 101),Z3328⟩,⟨⟨(R Z640 u5 5),Z4165,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1516,(R (R Z2565 u49 49) u58 58),Z3589⟩,⟨Z906,(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101),Z3856⟩⟩,⟨⟨⟨Z178,Z3985,Z178,Z178⟩,(R u85 Z1158 85),(R u36 Z2030 36),Z3187⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R u95 Z1372 95),(R u106 Z2366 106),Z3420⟩,⟨(R Z695 u16 16),Z1543,Z2632,Z3651⟩,⟨Z944,(R u36 Z1819 36),Z2796,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1015 u28 28),(R u101 Z1898 101),(R Z2881 u64 64)⟩,⟨⟨Z305,Z4028,Z305,Z305⟩,Z1202,(R u108 (R u106 Z2145 106) 108),(R u127 Z3292 127)⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,Z1441,(R u127 Z2416 127),Z3495⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1597 95) 127),(R u36 Z2661 36),Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3948,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,Z1227,(R u108 Z2255 108),Z3309⟩,⟨⟨Z567,Z4149,Z567,Z567⟩,(R u85 Z1493 85),(R u108 Z2472 108),Z3545⟩,⟨Z826,Z1659,Z2691,Z3820⟩⟩,⟨⟨⟨Z149,Z3968,Z149,Z149⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,(R (R Z1314 u28 28) u58 58),Z2325,Z3339⟩,⟨Z648,Z1527,Z2580,Z3616⟩,⟨Z922,Z1765,Z2767,Z3861⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3999,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1168 85),Z2047,(R Z3205 u122 122)⟩,⟨⟨(R u106 Z500 106),Z4090,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u95 Z1384 95),(R u106 Z2372 106),Z3432⟩,⟨Z706,Z1547,(R Z2642 u123 123),Z3658⟩,⟨Z962,(R u36 Z1837 36),Z2802,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1026,(R u37 Z1906 37),(R Z2885 u64 64)⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,Z1215,(R u108 (R u106 Z2156 106) 108),(R u127 Z3296 127)⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1446,(R u127 Z2424 127),Z3505⟩,⟨Z804,Z1606,Z2665,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z1958,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,(R u121 Z1265 121),(R u108 (R u106 Z2262 106) 108),Z3318⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4154,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1504,Z2485,Z3564⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),(R Z2698 u100 100),Z3825⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3974,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1129,(R u36 Z2016 36),(R u121 Z3150 121)⟩,⟨⟨Z471,Z4073,Z471,Z471⟩,Z1328,Z2339,Z3384⟩,⟨Z656,Z1533,(R Z2589 u122 122),Z3620⟩,⟨Z927,(R u36 Z1774 36),Z2776,Z3866⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4009,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,Z2057,(R Z3210 u122 122)⟩,⟨⟨(R u106 Z504 106),Z4095,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1423,Z2379,Z3437⟩,⟨Z720,(R u95 Z1582 95),Z2647,Z3665⟩,⟨Z970,(R (R u36 Z1843 36) u44 44),(R Z2832 u63 63),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u81 81),(R u101 Z1889 101),(R u127 Z2841 127)⟩,⟨⟨Z288,Z4019,Z288,Z288⟩,Z1193,(R u121 (R u106 Z2093 106) 121),(R u127 (R u95 Z3247 95) 127)⟩,⟨⟨Z515,Z4100,Z515,Z515⟩,Z1429,Z2389,Z3449⟩,⟨(R (R Z745 u16 16) u31 31),(R u95 Z1587 95),Z2654,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,Z1931,Z2908⟩,⟨⟨(R Z352 u69 69),Z4040,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1220,(R (R Z2192 u41 41) u44 44),Z3302⟩,⟨⟨Z555,Z4141,Z555,Z555⟩,(R u85 Z1478 85),Z2430,Z3514⟩,⟨Z812,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2677,Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u37 Z2285 37),Z3325⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1513,Z2560,Z3572⟩,⟨Z901,(R u36 Z1728 36),(R u101 (R u85 Z2736 85) 101),Z3831⟩⟩,⟨⟨⟨Z172,Z3979,Z172,Z172⟩,(R u21 Z1142 21),Z2025,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,(R Z1340 u122 122),(R u106 Z2361 106),Z3413⟩,⟨Z676,Z1540,Z2613,Z3644⟩,⟨Z936,Z1811,Z2793,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3925,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1011 u28 28),(R u101 Z1894 101),Z2855⟩,⟨⟨Z293,Z4025,Z293,Z293⟩,Z1199,(R u121 Z2106 121),(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z519,Z4127,Z519,Z519⟩,Z1435,(R Z2408 u63 63),Z3467⟩,⟨(R (R Z749 u16 16) u31 31),(R u127 (R u95 Z1592 95) 127),Z2658,Z3750⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨Z388,Z4044,Z388,Z388⟩,Z1224,(R u108 (R u106 Z2250 106) 108),Z3306⟩,⟨⟨Z559,Z4145,Z559,Z559⟩,(R u95 (R u85 Z1487 85) 95),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3521⟩,⟨Z819,(R u95 Z1638 95),Z2684,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u108 Z3097 108)⟩,⟨⟨(R u65 Z447 65),Z4063,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 Z2310 101),Z3331⟩,⟨(R Z643 u5 5),Z1518,(R Z2567 u58 58),Z3613⟩,⟨Z908,Z1757,Z2753,Z3858⟩⟩,⟨⟨⟨Z179,Z3987,Z179,Z179⟩,(R u85 Z1159 85),Z2031,Z3192⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,(R u95 Z1373 95),(R u106 Z2367 106),Z3422⟩,⟨Z698,Z1544,Z2636,Z3653⟩,⟨Z945,(R u36 Z1822 36),Z2797,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1017,(R u101 Z1901 101),Z2882⟩,⟨⟨(R Z323 u5 5),Z4029,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1205,(R u108 (R u106 Z2147 106) 108),(R u127 Z3293 127)⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,Z1443,(R u127 Z2418 127),Z3496⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1598 95) 127),Z2662,Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3951,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,Z1228,(R u108 Z2256 108),Z3310⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4150,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1500,(R u108 Z2474 108),Z3546⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),(R Z2694 u100 100),Z3822⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3971,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,Z1317,Z2329,Z3341⟩,⟨Z650,Z1529,Z2583,Z3617⟩,⟨Z923,(R u36 Z1770 36),Z2768,Z3862⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4001,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u95 (R u85 Z1169 85) 95),Z2051,(R Z3206 u122 122)⟩,⟨⟨(R u106 Z501 106),Z4091,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1391 u123 123),(R u106 Z2373 106),Z3433⟩,⟨Z709,Z1548,(R Z2644 u123 123),Z3660⟩,⟨Z967,(R (R u36 Z1839 36) u44 44),Z2803,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3935,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1036,(R u37 Z1907 37),Z2887⟩,⟨⟨Z335,Z4034,Z335,Z335⟩,Z1216,(R u108 (R u106 Z2158 106) 108),(R u127 Z3297 127)⟩,⟨⟨Z548,Z4136,Z548,Z548⟩,Z1447,(R u127 Z2425 127),Z3506⟩,⟨Z805,(R (R (R Z1627 u16 16) u28 28) u31 31),(R u36 Z2666 36),Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u1 Z408 1),Z4055,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R u108 (R u106 Z2265 106) 108),Z3319⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4155,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1507,(R u121 Z2516 121),Z3566⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),(R Z2699 u100 100),Z3827⟩⟩,⟨⟨⟨Z158,Z3975,Z158,Z158⟩,(R u21 Z1130 21),(R u36 Z2017 36),Z3158⟩,⟨⟨Z473,Z4074,Z473,Z473⟩,(R Z1336 u122 122),Z2343,Z3388⟩,⟨Z660,Z1536,(R Z2591 u122 122),Z3632⟩,⟨Z929,Z1791,Z2777,Z3868⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4011,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1187,(R Z2058 u100 100),(R u127 Z3239 127)⟩,⟨⟨(R u106 Z505 106),Z4096,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1424,Z2382,Z3439⟩,⟨Z721,(R u127 (R u95 Z1583 95) 127),Z2648,Z3666⟩,⟨Z971,(R (R u36 Z1844 36) u44 44),(R u127 Z2837 127),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
