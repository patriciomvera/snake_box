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
private def s1885564 : Store4 := (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 3162463) (lf 7315365933) (lf 7315365933)) (node (lf 12027736550504854511622) (lf 117660629778496) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15973810407)) (node (node (lf 1543675923) (lf 3408153) (lf 1543675923) (lf 1543675923)) (node (lf 169328817643556) (lf 3539313) (lf 169328817643556) (lf 169328817643556)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 153933305790484) (lf 3522857) (lf 153933305790484) (lf 153933305790484)) (node (lf 4094124059) (lf 1179664) (lf 4094124059) (lf 4094124059)) (lf 1761433) (lf 13577312604388730732592)) (node (node (lf 56628540153895) (lf 3506497) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244535) (lf 1474612) (lf 35738356244535) (lf 35738356244535)) (lf 12913148743045081579550) (lf 208915598770236))) (node (node (node (lf 4630683653) (lf 3326211) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 3473761) (lf 4228243495) (lf 4228243495)) (node (lf 1477237857751449608) (lf 138551351017536) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 7584161895)) (node (node (lf 15944596496389) (lf 3522841) (lf 15944596496389) (lf 15944596496389)) (node (lf 12752191671) (lf 3449251) (lf 12752191671) (lf 12752191671)) (lf 6510223439) (lf 1941613)) (node (node (lf 10478164998020038606860) (lf 3260715) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570860085) (lf 100066027552796) (lf 68723570860085) (lf 68723570860085)) (lf 6376104027) (lf 9445818463007429755056)) (node (node (lf 26940786647049) (lf 3227975) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691372703) (lf 1835104) (lf 106115691372703) (lf 106115691372703)) (lf 193520556818524) (lf 1139548160517701820))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 3391845) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241787981) (lf 131956697071716) (lf 6241787981) (lf 6241787981)) (lf 8121098345)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 3187075) (lf 106115288719541) (lf 106115288719541)) (lf 1761491) (lf 13429788193594314162220)) (node (node (lf 10551960982613777399822) (lf 3391797) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723839311901) (lf 136349911810076) (lf 68723839311901) (lf 68723839311901)) (lf 53332555816989) (lf 991287)) (node (node (lf 10920940892388331913224) (lf 3539273) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 175926223028284) (lf 2031736) (lf 175926223028284) (lf 175926223028284)) (lf 59930162274341) (lf 140754267390142))) (node (node (node (lf 1677860873) (lf 3162391) (lf 1677860873) (lf 1677860873)) (node (lf 91882494649641645491191824) (lf 3285391) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 13758931085) (lf 132506789404901)) (node (node (lf 84023517546408279781031942) (lf 3260711) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 3441021) (lf 136902151184567) (lf 136902151184567)) (lf 14430134471) (lf 131957436235982)) (node (node (lf 55528894308389) (lf 3277119) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 126454441230366) (lf 139101174472885) (lf 139101174472885)) (lf 12839492372788972978204) (lf 140754200363192)) (node (node (lf 127555698237576) (lf 3260747) (lf 127555698237576) (lf 127555698237576)) (node (lf 1459221259950268420) (lf 125356540198966) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 15839592677) (lf 17249050817)))) (node (node (node (node (lf 141838207991812) (lf 3260675) (lf 141838207991812) (lf 141838207991812)) (node (lf 3288719399) (lf 3211615) (lf 3288719399) (lf 3288719399)) (node (lf 14362984647) (lf 125357211287616) (lf 14362984647) (lf 14362984647)) (lf 15571148998)) (node (node (lf 1220629) (lf 3424537) (lf 1220629) (lf 1220629)) (node (lf 12617973941) (lf 3252619) (lf 12617973941) (lf 12617973941)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 153933305790472) (lf 3162411) (lf 153933305790472) (lf 153933305790472)) (node (lf 4228341787) (lf 136349106503696) (lf 4228341787) (lf 4228341787)) (lf 2040033) (lf 141303419363565)) (node (node (lf 56627600613383) (lf 3522881) (lf 56627600613383) (lf 56627600613383)) (node (lf 35738356244511) (lf 1490998) (lf 35738356244511) (lf 35738356244511)) (lf 14967038111) (lf 208915598639164))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (node (lf 1450033) (lf 3490145) (lf 1450033) (lf 1450033)) (node (lf 1477237857751433224) (lf 125358687682646) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 62129454227497)) (node (node (lf 29138736029701) (lf 3522845) (lf 29138736029701) (lf 29138736029701)) (node (lf 104465954168982) (lf 3473785) (lf 104465954168982) (lf 104465954168982)) (lf 6510223437) (lf 68727060930661)) (node (node (lf 8117414157133615890572) (lf 3309867) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 105563585773596) (lf 68723570860061) (lf 68723570860061)) (lf 6376087579) (lf 2048210)) (node (node (lf 10920940892388331929636) (lf 3424585) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12953575607) (lf 1867876) (lf 12953575607) (lf 12953575607)) (lf 193520556818512) (lf 17248936127))) (node (node (node (lf 22541666164743) (lf 3195157) (lf 22541666164743) (lf 22541666164743)) (node (lf 62126769446957) (lf 3178861) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241755205) (lf 136354743648356) (lf 6241755205) (lf 6241755205)) (lf 66528037642281)) (node (node (lf 17044108140563) (lf 3326245) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107974313) (lf 3219847) (lf 101717107974313) (lf 101717107974313)) (lf 120960373522580) (lf 13429788191944442740780)) (node (node (lf 10551960982613777367054) (lf 3522869) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570810925) (lf 138548935098396) (lf 68723570810925) (lf 68723570810925)) (lf 68725987057741) (lf 843863)) (node (node (lf 101166882300040) (lf 3162443) (lf 101166882300040) (lf 101166882300040)) (node (lf 175926223028272) (lf 2064508) (lf 175926223028272) (lf 175926223028272)) (lf 1603340847951945764) (lf 140753462083774))) (node (node (node (lf 2751668233) (lf 3277079) (lf 2751668233) (lf 2751668233)) (node (lf 132503030800529) (lf 3441009) (lf 132503030800529) (lf 132503030800529)) (lf 1695823) (lf 136904835916005)) (node (node (lf 118209782161559) (lf 3424553) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297257) (lf 3506557) (lf 136901614297257) (lf 136901614297257)) (lf 999917328870719638) (lf 1974385)) (node (node (lf 55528088969221) (lf 3350935) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100905971869) (lf 131951999451166) (lf 139100905971869) (lf 139100905971869)) (lf 1826911) (lf 2072827)) (node (node (lf 163831125229612) (lf 3293515) (lf 163831125229612) (lf 163831125229612)) (node (lf 15302492357) (lf 126456051843126) (lf 15302492357) (lf 15302492357)) (lf 15571132612) (lf 9482761497348356702400)))) (node (node (node (node (lf 1409359877) (lf 3293443) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 3318163) (lf 4228259887) (lf 4228259887)) (node (lf 1477237857751449668) (lf 131954281152576) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 15973802182)) (node (node (lf 15944596496403) (lf 3473689) (lf 15944596496403) (lf 15944596496403)) (node (lf 12349513876) (lf 3408249) (lf 12349513876) (lf 12349513876)) (lf 16040714439) (lf 136904835899561)) (node (node (lf 153933305774088) (lf 3195179) (lf 153933305774088) (lf 153933305774088)) (node (lf 1548349) (lf 1245208) (lf 1548349) (lf 1548349)) (lf 2039961) (lf 132507192107185)) (node (node (lf 10847144912193109417990) (lf 3547567) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11732417495893935570990) (lf 1572928) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 1843297) (lf 1711436585126035516))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622121) (lf 3514795) (lf 35737416622121) (lf 35737416622121)) (node (lf 647245) (lf 136353804124246) (lf 647245) (lf 647245)) (lf 8121032805)) (node (node (lf 10182836931262867980292) (lf 3359007) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12349530262) (lf 3506553) (lf 12349530262) (lf 12349530262)) (lf 7584096337) (lf 68726792429645)) (node (node (lf 52231030431767) (lf 3178801) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723839311925) (lf 117658213859356) (lf 68723839311925) (lf 68723839311925)) (lf 1810525) (lf 991335)) (node (node (lf 10920940888539839889416) (lf 3457353) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12819292319) (lf 1884262) (lf 12819292319) (lf 12819292319)) (lf 193520556802128) (lf 140754267521246))) (node (node (node (lf 22541666164741) (lf 3277077) (lf 22541666164741) (lf 22541666164741)) (node (lf 62126769446953) (lf 3195245) (lf 62126769446953) (lf 62126769446953)) (node (lf 7315628109) (lf 138553766936676) (lf 7315628109) (lf 7315628109)) (lf 7584161833)) (node (node (lf 17044108140551) (lf 3162407) (lf 17044108140551) (lf 17044108140551)) (node (lf 136901614297269) (lf 3391869) (lf 136901614297269) (lf 136901614297269)) (lf 1761367) (lf 1957999)) (node (node (lf 106113677893777) (lf 3178813) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714816837451367415836) (lf 100066161770526) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 53332555702301) (lf 712759)) (node (node (lf 127555698294953) (lf 3195211) (lf 127555698294953) (lf 127555698294953)) (node (lf 175926223011888) (lf 131952670539816) (lf 175926223011888) (lf 175926223011888)) (lf 1603338648727093284) (lf 137454927200446))) (node (node (node (lf 9887797121270329483268) (lf 3293463) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 3457393) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 128108608659625)) (node (node (lf 118209782210711) (lf 3457321) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614280873) (lf 3539325) (lf 136901614280873) (lf 136901614280873)) (lf 1843415) (lf 13577312605488510992464)) (node (node (lf 10773348927599370608644) (lf 3440961) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 138551351550108) (lf 138549069316126) (lf 138551351550108) (lf 138551351550108)) (lf 53332690034719) (lf 68726792364093)) (node (node (lf 4094042157) (lf 3342667) (lf 4094042157) (lf 4094042157)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (lf 15839568068) (lf 3195139)))) (node (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 3288719375) (lf 3440993) (lf 3288719375) (lf 3288719375)) (node (lf 1477237857080344584) (lf 136352327729216) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 1908841)) (node (node (lf 29138736029715) (lf 3490073) (lf 29138736029715) (lf 29138736029715)) (node (lf 12617949332) (lf 3424633) (lf 12617949332) (lf 12617949332)) (lf 1712209) (lf 1117020816129425576)) (node (node (lf 51131384569877) (lf 3244331) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 1277980) (lf 68723839311931) (lf 68723839311931)) (lf 136354475983000) (lf 8892402629997261095088)) (node (node (lf 1384489) (lf 3342661) (lf 1384489) (lf 1384489)) (node (lf 11732412989545260630046) (lf 1753174) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 53332690051153) (lf 1153060609606779068))) (node (node (node (lf 4765048839) (lf 3244301) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446959) (lf 3539297) (lf 62126769446959) (lf 62126769446959)) (node (lf 181425459019852) (lf 138552827412566) (lf 181425459019852) (lf 181425459019852)) (lf 7047258153)) (node (node (lf 12147990677) (lf 3522847) (lf 12147990677) (lf 12147990677)) (node (lf 12752183446) (lf 3539321) (lf 12752183446) (lf 12752183446)) (lf 6510223377) (lf 68726792429613)) (node (node (lf 10551960965571011592206) (lf 3211569) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723839311917) (lf 125354795368476) (lf 68723839311917) (lf 68723839311917)) (lf 68725987057755) (lf 991319)) (node (node (lf 10920940892388331929608) (lf 3490121) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1581121) (lf 1966192) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 140754267521214))) (node (node (node (lf 22541666230281) (lf 3293461) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695639569) (lf 3309933) (lf 62125695639569) (lf 62125695639569)) (node (lf 15906480325) (lf 138555109113976) (lf 15906480325) (lf 15906480325)) (lf 8121032745)) (node (node (lf 47830433718279) (lf 3211559) (lf 47830433718279) (lf 47830433718279)) (node (lf 106115288719529) (lf 3416479) (lf 106115288719529) (lf 106115288719529)) (lf 52232641372183) (lf 16175194343)) (node (node (lf 55528357437477) (lf 3211583) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 105563719991326) (lf 106115557138589) (lf 106115557138589)) (lf 68725987057693) (lf 25233924200)) (node (node (lf 127555161366664) (lf 3244363) (lf 127555161366664) (lf 127555161366664)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (lf 13134568226422339960868) (lf 17249050865))) (node (node (node (lf 17043571204103) (lf 3375385) (lf 17043571204103) (lf 17043571204103)) (node (lf 33538661720085) (lf 3482023) (lf 33538661720085) (lf 33538661720085)) (lf 5436465167) (lf 136905372803303)) (node (node (lf 1253401) (lf 3506473) (lf 1253401) (lf 1253401)) (node (lf 4228358203) (lf 3383707) (lf 4228358203) (lf 4228358203)) (lf 2040023) (lf 13577312605488242360368)) (node (node (lf 56628003282983) (lf 3473729) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 1376296) (lf 1564735) (lf 1564735)) (lf 53332689936415) (lf 208915598770268)) (node (node (lf 7315267629) (lf 3277149) (lf 7315267629) (lf 7315267629)) (node (lf 6912925767) (lf 138550679928886) (lf 6912925767) (lf 6912925767)) (lf 1892455) (lf 3227907)))))
set_option maxRecDepth 65536 in
private def p1885564 : Prog := (q (q (q (q (q (q (q (q (w 0xad2148c2b70521 0xa6411c42b5856e 0x76c0fc81e68473 0xc66159827483cf) (w 0x76c07581b703dd 0xb5416c82dd05b6 0xa2e146828a83df 0x7a60a681a903d1)) (q (w 0x9ea103c2070439 0x1ec087824b050a 0x94615b8250843b 0xa9e12e82a9054d) (w 0xb8a125c24b00f5 0xaa413540ad815a 0x7b60ed81ec856f 0x91c16cc2a303fd))) (q (q (w 0xaa411d42db8006 0xb760a681328477 0x43c00182d904ed 0xc6e0d481e085b3) (w 0x5b2104c20b0411 0xa34137420b825a 0x8a211fc23f04df 0x7fc0014229841a)) (q (w 0x63c08341ff8402 0x83412042018036 0x4b40ca81088483 0x94a18fc01b063b) (w 0xb6c03d420d841a 0x91e123807a84a7 0xa7213bc277021d 0xb6e144829d853e)))) (q (q (q (w 0x894136c29f04d9 0x6c18e80450643 0x8f614f823c863b 0x10a111c2a90445) (w 0xac022429f8036 0x1640c7806c8057 0xc8619080428647 0xa0a192c01b0645)) (q (w 0xc660b0810f0632 0x1ba0ecc0b503b1 0xaa414d43278036 0x9ae08581c104d6) (w 0x98a104c2090005 0x3ac055426384ca 0x8be132822e8553 0xa154c0b10551))) (q (q (w 0x7f40014205840a 0xe101800283fb 0x1ea101c24300f5 0x92403d4243848a) (w 0x916139810e80f7 0x43a124c275021d 0x9ec087427384f2 0x43e13e810e84eb)) (q (w 0x89a116c2bf0459 0x9941154227851a 0x86615882188457 0xa0211ac2b10469) (w 0xac410142658562 0x91615882448407 0xa52109c2b30425 0xacc0fe42798566))))) (q (q (q (q (w 0x90e159824283fb 0x9a2124c2b30491 0xa6400142698546 0x1ee14c807a8007) (w 0x85a139c29904e5 0xa141024217850a 0x9d61428274840b 0x282119c25b0465)) (q (w 0x946128825b80b2 0x60213dc2a701e1 0x4b4085427d836e 0x17c03182528503) (w 0x18e0ed81f080bf 0x7a60b681e90381 0x86e01c80030435 0x6ce13a82970365))) (q (q (w 0x2c401e80e90155 0x75c11e82aa807b 0x64c0c583128157 0x106019804081d3) (w 0x62e0228023014d 0xc10a41938446 0x9d601780a68447 0x64c143829b03d1)) (q (w 0x3a40ed801b025a 0x1c40b881c08327 0x7a600d812d0216 0x9bc14e80f50606) (w 0xab415582630482 0x31407481d7055e 0x7a2142c19301b2 0xadc14e831301d2)))) (q (q (q (w 0x3d412e825f0476 0x31406c8285060e 0xd402141938326 0x48c0de423b8026) (w 0x79c0a6820a8247 0x3dc01182dc83cf 0x4b4085804502da 0xa2c09882858036)) (q (w 0xabc11482ad04de 0xc02143c0e903ae 0x64c04a828703ce 0x3a40eb82ad0516) (w 0x364143830083cf 0xbc40c9809503ce 0x4cc08c80fa8327 0x7a2025c02f0096))) (q (q (w 0xabc12082ad04de 0x4660eb82ab053a 0x29a065c0cb03c5 0x55c166802f01ae) (w 0x6ac04a830103be 0xc2c18781190616 0x75c15282b5050e 0x12a08cc19301d2)) (q (w 0xa12025c0d70262 0xaec11482b70516 0x3a40ef82bd0572 0xc3409883130356) (w 0x79e08c8193062e 0x55c16880550095 0xb0c18381e7029a 0xc5c1868097012a)))))) (q (q (q (q (q (w 0x9aa025c1930232 0x4cc07b801b025a 0x55c1688131005e 0x6ac02581e7029a) (w 0x464189830d062e 0xb62025c0e90326 0x2c0364055806a 0x90411480130086)) (q (w 0x18e0768062812f 0x2640d88279049d 0x91414981b081d3 0x80c126411980fe) (w 0x240bb41938132 0x6c603f81b083cf 0xbec0db81f703d9 0x2402241e985fa))) (q (q (w 0x9ae00d804483db 0x9e609881db0395 0xc620fac1db03e9 0x9e4179405580aa) (w 0x6bc03e81e4850b 0xa1e06381e283cb 0xe600081d10071 0x924010802d02ba)) (q (w 0x6b400d80450086 0x32c109821903be 0x2640c9824f049a 0xad40f282af0452) (w 0xa2c0b6811d054a 0x80204cc1d7055a 0x16c0b8821b001a 0x114021806d0042)))) (q (q (q (w 0x9bc15782410452 0x77c00d81d1055a 0x32e0eb82a5056a 0xcc01a805b03fd) (w 0x9dc00d804300da 0x90411480cb02ba 0xa2c0b6811d055e 0x77a019c1d7055a)) (q (w 0x20c01940cb835a 0xad4065809d0132 0xb2019c1d7054a 0x5740f180d10072) (w 0x114021821d0042 0x92c10b82070036 0x32c08e82af0452 0xa1c156828b02da))) (q (q (w 0x2340eb82a5056a 0xad40f2809d0066 0xb2019c1d7054a 0x4bc01940398446) (w 0xab4145804b02da 0xa2c0b481d7050a 0xbfa019c1d7055a 0xf40f7409983d2)) (q (w 0xc2403182d6807b 0x2b2031c099007a 0x540f640cb8162 0x10c010820881a3) (w 0x576034805b008a 0xb4a0d6c2790611 0xaba06bc0d901ae 0x58c0f841df8452))))) (q (q (q (q (w 0xb5c17b81db01da 0x16c0f340ed8612 0x32e06582e483c7 0x36605880d90145) (w 0x3920aec23b02b9 0x13c061807b04b2 0x4540bb404f80a6 0x940ac407b8226)) (q (w 0x9dc13981ff04fe 0x39603f80e88187 0xb2074c1150231 0x7e4182411382a2) (w 0xaa40d6411983ee 0x5660e881cd0132 0xd4108826502c1 0x4340aa8039005a))) (q (q (w 0x562016c0210292 0x1a4021803102b6 0xd60eb82af0452 0x52407481e300a9) (w 0x48408440558042 0x156021804500aa 0x10410440e980f6 0x52418c810f0186)) (q (w 0x46608c82f2821b 0x3940b9406380c6 0x8a40b380e9002e 0x1ec15782ad04de) (w 0x75c1528291006a 0x7340e8806281d3 0x1b400a810d02be 0x25c03d80e90106)))) (q (q (q (w 0x904114815b006a 0x75c1528291055e 0xb8c01e80ec806b 0x32c171403d8232) (w 0x214043805280c7 0x2160ef81d680a7 0x74403180310086 0x194036408780d2)) (q (w 0x39411a8017003e 0x6c40298293009e 0x7340b9803d00fe 0xa44116823d00f6) (w 0xa7c110821f044a 0x5c0188062802f 0xcc0e88035010e 0x59c02a40178096))) (q (q (w 0xa9414880330096 0x8a403482ad04de 0x4ca00fc1d7055e 0x80407b80358262) (w 0x44c087403d801a 0x8ec0ae8003042a 0x2640b182d48007 0x3c406f80ae809f)) (q (w 0x73402780a7018a 0x98c04e80030062 0x114010802300b6 0xabc11480690086) (w 0x304028400383ae 0x7fc12380e301e2 0x4a4001404f8476 0xcc025801f02d6))))))) (q (q (q (q (q (q (w 0x5c0eb82ad0516 0x444016816a8007 0x16c02180450006 0x8a4019809d00d2) (w 0x75c156828b055e 0xabc114829e8007 0x734032401f83ae 0x840fe8237005b)) (q (w 0x8a400d806d008a 0x75c15780970482 0x5d2028c08d003e 0xc028805381a2) (w 0xa9414882af0452 0xe0e8801703ae 0x5e0d7807d03c1 0x8c010803d0071))) (q (q (w 0x1a402d8043008a 0x9bc1578229013a 0x5340ab81d7055a 0x1460108038807b) (w 0x57c027811f02d5 0x13e104821b021e 0x274029805104d5 0x55c15282910452)) (q (w 0x14e0eb82af012e 0x15606380e301e1 0xabc1148053053d 0xcc001803d03ae) (w 0xce097810a8007 0x7240e381eb015d 0x45c03081a705f2 0x40407d806d02fe)))) (q (q (q (w 0x340288269000e 0x10c02282770062 0x42c08381270252 0x9bc01a80f70036) (w 0xab401782290482 0x55c0eb82cf055e 0x19c04e8153029e 0x12c00183110116)) (q (w 0x36c13a403d829a 0x84014804e8097 0x912014c01b008a 0x17408482310252) (w 0x4009800d012e 0x5440aa829f0052 0x9bc145804b059e 0xab41318229045e))) (q (q (w 0x23404881d7055e 0x3641814001813a 0xc540e882f90002 0x3e2000c003007a) (w 0x6c095810701a2 0x36098813b01fa 0x822009c031053d 0x344010805d012e)) (q (w 0x41c1198043008a 0x3407e82670036 0x8a404e80130276 0x9bc15780910262) (w 0x5b40ad81d7055a 0x75c156828b02d2 0x4e00982a8801b 0xbe40eb82af0452))))) (q (q (q (q (w 0x400681d10606 0x13407340018006 0xc094816a8007 0xa2c10e824304ae) (w 0x3d407980bf055a 0xe0eb82af04c6 0xc006c089064d 0xabc13180f30482)) (q (w 0x33c114829f03ae 0x75c157826301ea 0xb2001c153029e 0x8e402b806b012e) (w 0x90412b82590486 0x3cc07a80bf01ce 0xa60eb82af04c6 0xb602d801500e1))) (q (q (w 0x81406a80250081 0x96101824b04aa 0x15c01ec01b00e1 0x8a4014823b004a) (w 0x98c07a80f3017e 0x75c1578241005a 0x3cc120800c804b 0x940eb82af04c6)) (q (w 0x40e8809d0006 0x11400580508007 0x6c006c06f0086 0xabc1148241005a) (w 0x9604e815703ae 0xa6184804b0595 0xa406b80b10145 0xb2406b82748053)))) (q (q (q (w 0xab2014c02905ee 0x75c085804184de 0x30c01a812901ee 0x10c022800b0046) (w 0xb40378085029a 0x55401280ab0036 0x4012802902a2 0x75a001c1d10006)) (q (w 0x62a011c0f5054e 0x7402440258452 0x824087820f0296 0x4ac094812f03fe) (w 0x5a4005802100ae 0xb4038806f02da 0x8ac1458043008a 0xabc15682290482))) (q (q (w 0x34062801b03ae 0xc04e801b004a 0xabc120802d0452 0x92001c00103ae) (w 0xabc01180c50036 0xc181800103ae 0x74400982f88003 0x40eb82af0452)) (q (w 0x51a000c1970006 0xbc40008165007e 0x67c13e4001827e 0x360a481608007) (w 0xca000c00105cd 0xa2c15640138032 0x760c882f48033 0x1da011c041020d)))))) (q (q (q (q (q (w 0x972012c0110136 0x2540df4029856e 0xce06680f0805b 0xd605a802f0149) (w 0x40a01fc19103ad 0x1260c18181024a 0x6f40df807f0365 0x13e09681be8097)) (q (w 0x1c2028c1990301 0x27c07a405380b2 0x16e066825a80af 0x5aa00bc01704a5) (w 0x176156828b025a 0x18608e81210209 0x1c2031c27b03ad 0xb92003c005000e))) (q (q (w 0x324050406581d6 0xbb40db805080cf 0x702028c2eb05de 0x31c0314069812a) (w 0x1be0d1804880d7 0xa8203bc2db037d 0x70203dc0f304c6 0x8fc140407d853a)) (q (w 0x72002c005000e 0x1dc0b5401d832e 0x65c042804480ef 0x17401f407f8036) (w 0x15e02b807080bb 0x894113823d04c2 0xbc2042c0950086 0x6540424087839e)))) (q (q (q (w 0x90402b40858036 0x4dc0b5405784c6 0x15c138828f063e 0x6c0968095010a) (w 0x641054057832a 0x240024019807e 0x74c1764005832a 0x21619081088013)) (q (w 0xaa044c0a305c1 0x6341754015802a 0x23602b831c8057 0xa04034817100e1) (w 0x9b411e812d012a 0x2cc03a4069853a 0xee01d80ae80eb 0xbc4048c1cf05cd))) (q (q (w 0x73c0a182f0812f 0x26e09e82e68133 0x6c191808300e1 0x26404d407180b2) (w 0x2660a282f08107 0xb1204dc09505bd 0x9e417340998132 0xbcc050c1cf013b)) (q (w 0x29e0a080908147 0x3204cc099058a 0x8741418055039e 0x6e408d82490096) (w 0x24c0478115033a 0xb402781bd05be 0xabc1558263053a 0x6402e803f0292))))) (q (q (q (q (w 0x4b40b78187036a 0x3c10d400d85de 0xc7c0268021026e 0x10c0228327000e) (w 0x8a412082b701e6 0x1dc150829b04c6 0xb7c00d8095005a 0x6d400682f1034a)) (q (w 0xbbc0968099030e 0x3603d804e800f 0xbac12f81ab00f9 0x1e404581a501e6) (w 0xc4042801100e6 0xb8c04c80bb015a 0xc7c01480f2801f 0x7d40fd4011812a))) (q (q (w 0x37c0ad81b503e6 0x3dc030821c8053 0x5e4003817d01c2 0x7ec0d581f305d6) (w 0x6a408a80a105e6 0x13c0de8093011e 0x5940dd80df0052 0x1740a4815b025a)) (q (w 0xa74156826f0032 0x64407781d70556 0x48c10e400785e2 0x18c035815303ba) (w 0x24c155829d0292 0xabc13180f3011e 0x17400c80a303ae 0x3200cc12d0322)))) (q (q (q (w 0x4416f400d8136 0x6040c281a301fa 0x68c00640118132 0x4e40e5400d830e) (w 0x34024818303b6 0x272014c011036a 0xbc401482ed03a6 0x26c07940298032)) (q (w 0xbc06e402d817a 0xb840168089014a 0x3bc14782630066 0xa4179801905e2) (w 0x23400782de805b 0xbc409681d501fe 0xbcc04c81890032 0x4fc173400f8052))) (q (q (w 0x64178800f005f 0xb8c0ea82e6801f 0x3c1708035027e 0xb41058157058e) (w 0x64178802905e6 0x3409f8048801f 0x3c1768011036a 0x1a006c01905e2)) (q (w 0xe2007c00d027e 0x15c0028021006e 0x114021820b008e 0x97c112828901ea) (w 0xbac00d809500d2 0x1bc0c3819b05be 0xbb400782e70092 0x74c00680070132)))))))) (q (q (q (q (q (w 0x160068007005e 0xbc416f801d003d 0xc416280b9016e 0x6ec057803b0152) (w 0x25a003c00505ca 0xb9400380a90172 0x141718065000a 0x12003c1d5000b)) (q (w 0x1c017400583a2 0xbc2002c00505e2 0xc6c0be4007827e 0x3e0e682ec801b) (w 0x21c002814305d1 0x1409e82e88023 0xf2002c01105ce 0x65c0eb4011832e))) (q (q (w 0x7600282ee8033 0x6c0cb80230031 0x7c03a82de803f 0x5040ec82c505e2) (w 0x70c0e280fd01ee 0x5e40c1817b0302 0x86024800505de 0x8601081990039)) (q (w 0x72011c00500a1 0x63c029402984fa 0x600082e0805b 0xb82001c0030039) (w 0x4a010c0010042 0xbca009c1d70082 0x940834031813a 0xb0400f826f05be)))) (q (q (q (w 0x75c00980fd055a 0xba407b801d0306 0x2040c9401f8106 0x5dc033807100b6) (w 0x83414882510022 0xabc15280590482 0xb7c00c80010026 0x1400e801f0342)) (q (w 0xba401882eb01ee 0x1c007802b0106 0x73c000c09905ce 0xe0018008800b) (w 0x4002800785e2 0xe00182e68003 0x7340114005827e 0x14178800102de))) (q (q (w 0xb9c04880068003 0x29c1784005850a 0x63c0384009828a 0x4e0d082de8023) (w 0x5a006c2b50019 0x4401680670016 0x2e00d8059064a 0x664036805f05d9)) (q (w 0x5ec06980c9013e 0x9c00582eb001a 0x7400d807f053e 0xad410682410002) (w 0xabc1148015054a 0xbc4002819703ae 0x600482c5027e 0x1600e80130051))))) (q (w 0x4fc1788001001e 0xb9c04380030003 0x1c01740018002 0x84002400385e2) (w 0x74417181cd05da 0xb140008003026a 0x24409e82e90012 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885564 : (runProg 5 (evenMask 217) (s1885564,get4 s1885564 0) p1885564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h59 h64 h81 h106 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885564 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1085 21),Z3750,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1791 u33 33),Z4069,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R (R (R Z2642 u83 83) u113 113) u123 123)⟩,⟨⟨(R u1 Z408 1),Z3433,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3832,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,(R u37 Z1969 37),Z2680⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z3515,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1455 21),(R u81 Z3899 81),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u108 (R u106 Z2253 106) 108),(R Z2885 u64 64)⟩,⟨⟨Z945,Z3618,Z945,Z945⟩,⟨Z1554,(R u81 Z3984 81),Z1554,Z1554⟩,(R Z2408 u63 63),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1140 21),Z3761,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R u36 Z1843 36) u44 44),Z4077,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,(R u36 Z2653 36)⟩,⟨⟨Z470,Z3439,Z470,Z470⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),Z3861,(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,(R u36 Z2016 36),Z2753⟩,⟨⟨(R Z695 u16 16),Z3522,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1507,Z3945,Z1507,Z1507⟩,(R u37 Z2278 37),Z2911⟩,⟨⟨Z1001,Z3645,Z1001,Z1001⟩,⟨Z1585,(R u81 Z4000 81),Z1585,Z1585⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,⟨Z1193,Z3776,Z1193,Z1193⟩,⟨(R u37 Z1907 37),Z4144,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u36 Z2664 36)⟩,⟨⟨Z512,Z3488,Z512,Z512⟩,⟨Z1421,Z3866,Z1421,Z1421⟩,(R u121 (R u106 Z2093 106) 121),(R Z2777 u53 53)⟩,⟨⟨(R Z748 u16 16),Z3564,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1516,Z3958,Z1516,Z1516⟩,Z2333,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R Z1015 u28 28),Z3660,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R u81 Z4012 81),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2560,(R u127 (R Z3260 u123 123) 127)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3422,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1206,Z3823,Z1206,Z1206⟩,(R u101 Z1938 101),Z2674⟩,⟨⟨Z538,Z3503,Z538,Z538⟩,⟨Z1427,Z3876,Z1427,Z1427⟩,(R u108 Z2198 108),(R (R Z2855 u87 87) u117 117)⟩,⟨⟨Z898,Z3610,Z898,Z898⟩,⟨Z1539,Z3974,Z1539,Z1539⟩,(R Z2354 u42 42),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z3666,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z1737 u33 33) u42 42),Z4057,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R (R (R Z2589 u82 82) u113 113) u122 122),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3323,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u21 Z1130 21),Z3752,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z4071,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R (R (R Z2644 u83 83) u113 113) u123 123)⟩,⟨⟨Z459,Z3434,Z459,Z459⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z3854,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,(R u37 Z1972 37),Z2682⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z3517,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1461 21),Z3915,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u108 (R u106 Z2261 106) 108),Z2887⟩,⟨⟨Z946,Z3619,Z946,Z946⟩,⟨Z1556,(R u81 Z3986 81),Z1556,Z1556⟩,(R u127 Z2427 127),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3328,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1182,Z3762,Z1182,Z1182⟩,⟨(R (R u36 Z1844 36) u44 44),Z4125,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,Z2660⟩,⟨⟨Z473,Z3458,Z473,Z473⟩,⟨(R (R Z1390 u89 89) u123 123),Z3862,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,(R u36 Z2022 36),Z2764⟩,⟨⟨Z723,Z3524,Z723,Z723⟩,⟨Z1510,Z3946,Z1510,Z1510⟩,(R u37 Z2291 37),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R Z1011 u28 28),Z3654,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u127 Z1586 127),(R u81 Z4002 81),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R u127 Z3246 127)⟩⟩,⟨⟨⟨Z149,Z3413,Z149,Z149⟩,⟨Z1197,Z3810,Z1197,Z1197⟩,⟨(R u37 Z1910 37),Z4145,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2665⟩,⟨⟨Z513,Z3496,Z513,Z513⟩,⟨Z1422,Z3868,Z1422,Z1422⟩,(R (R u106 Z2168 106) u122 122),(R Z2778 u53 53)⟩,⟨⟨(R Z749 u16 16),Z3570,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1518,Z3959,Z1518,Z1518⟩,Z2343,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z3661,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R u81 Z4014 81),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R (R Z2563 u49 49) u58 58),(R u127 (R Z3262 u123 123) 127)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3427,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1227,Z3828,Z1227,Z1227⟩,Z1958,Z2675⟩,⟨⟨Z548,Z3510,Z548,Z548⟩,⟨Z1429,Z3878,Z1429,Z1429⟩,(R Z2222 u123 123),Z2859⟩,⟨⟨Z899,Z3613,Z899,Z899⟩,⟨Z1545,Z3977,Z1545,Z1545⟩,Z2382,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3668,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z4058,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3325,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1131 21),Z3756,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R u36 Z1839 36) u44 44),Z4075,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,(R (R (R Z2646 u83 83) u113 113) u123 123)⟩,⟨⟨Z460,Z3436,Z460,Z460⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3859,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,(R u101 Z1996 101),Z2688⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z3519,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1500,(R u81 Z3921 81),Z1500,Z1500⟩,(R u108 (R u106 Z2265 106) 108),Z2889⟩,⟨⟨(R Z962 u17 17),Z3620,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1575 u63 63),(R u81 Z3988 81),(R Z1575 u63 63),(R Z1575 u63 63)⟩,Z2435,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z3763,Z1187,Z1187⟩,⟨(R u37 Z1873 37),Z4130,(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u36 Z2661 36)⟩,⟨⟨(R Z484 u42 42),Z3460,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),Z3863,(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,(R u36 Z2028 36),Z2770⟩,⟨⟨Z743,Z3545,Z743,Z743⟩,⟨Z1513,Z3951,Z1513,Z1513⟩,Z2329,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z1013 u28 28),Z3656,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u127 Z1598 127),(R u81 Z4004 81),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R u127 (R Z3258 u123 123) 127)⟩⟩,⟨⟨⟨Z155,Z3417,Z155,Z155⟩,⟨Z1200,Z3811,Z1200,Z1200⟩,⟨(R u37 Z1913 37),Z4146,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u36 Z2666 36)⟩,⟨⟨Z517,Z3498,Z517,Z517⟩,⟨Z1424,Z3874,Z1424,Z1424⟩,Z2170,Z2806⟩,⟨⟨Z817,Z3598,Z817,Z817⟩,⟨Z1525,Z3965,Z1525,Z1525⟩,Z2344,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z3663,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z4030,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R (R Z2565 u49 49) u58 58),(R u127 (R Z3263 u123 123) 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3428,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1288,Z3829,Z1288,Z1288⟩,(R u37 Z1960 37),Z2677⟩,⟨⟨Z557,Z3512,Z557,Z557⟩,⟨Z1435,Z3879,Z1435,Z1435⟩,(R u108 (R u106 Z2250 106) 108),(R Z2880 u64 64)⟩,⟨⟨(R Z908 u17 17),Z3616,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1550 u86 86) u93 93),Z3979,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,Z2386,Z3178⟩,⟨⟨(R u21 Z1078 21),Z3670,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1765,Z4061,Z1765,Z1765⟩,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1132 21),Z3760,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨(R (R u36 Z1842 36) u44 44),Z4076,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,Z2647⟩,⟨⟨Z462,Z3437,Z462,Z462⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3860,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,Z2011,(R Z2697 u100 100)⟩,⟨⟨Z690,Z3521,Z690,Z690⟩,⟨Z1504,(R u81 Z3942 81),Z1504,Z1504⟩,(R u108 (R Z2274 u100 100) 108),Z2908⟩,⟨⟨Z989,Z3641,Z989,Z989⟩,⟨(R Z1579 u63 63),(R u81 Z3998 81),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2437,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,Z3764,Z1191,Z1191⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z4131,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R u36 Z2663 36)⟩,⟨⟨(R u106 Z504 106),Z3467,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z3864,(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,(R u36 Z2029 36),Z2771⟩,⟨⟨(R Z746 u16 16),Z3546,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1515,Z3953,Z1515,Z1515⟩,Z2332,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z1014 u28 28),Z3658,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1606,(R u81 Z4010 81),Z1606,Z1606⟩,Z2541,(R u127 (R Z3259 u123 123) 127)⟩⟩,⟨⟨⟨Z158,Z3418,Z158,Z158⟩,⟨Z1201,Z3816,Z1201,Z1201⟩,⟨(R u101 Z1937 101),Z4165,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u36 Z2667 36)⟩,⟨⟨Z521,Z3500,Z521,Z521⟩,⟨Z1425,Z3875,Z1425,Z1425⟩,Z2188,(R u127 Z2837 127)⟩,⟨⟨Z896,Z3608,Z896,Z896⟩,⟨Z1538,Z3966,Z1538,Z1538⟩,Z2345,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z3665,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1712,Z4050,Z1712,Z1712⟩,(R Z2567 u58 58),(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z305,Z3432,Z305,Z305⟩,⟨Z1305,Z3830,Z1305,Z1305⟩,(R u37 Z1962 37),Z2678⟩,⟨⟨Z565,Z3514,Z565,Z565⟩,⟨(R u21 Z1449 21),Z3881,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u108 (R u106 Z2252 106) 108),(R Z2884 u64 64)⟩,⟨⟨Z943,Z3617,Z943,Z943⟩,⟨Z1553,(R u81 Z3982 81),Z1553,Z1553⟩,Z2391,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u21 Z1080 21),Z3746,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u36 Z1773 36),Z4063,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2594,Z3321⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885564 ok1885564)
