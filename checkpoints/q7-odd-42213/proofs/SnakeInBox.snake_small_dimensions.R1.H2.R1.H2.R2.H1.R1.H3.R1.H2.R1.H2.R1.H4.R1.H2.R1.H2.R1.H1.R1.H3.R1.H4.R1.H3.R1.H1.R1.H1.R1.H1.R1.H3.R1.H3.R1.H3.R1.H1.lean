import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2733157 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 8707709976289488437388) (lf 139103322218653) (lf 3473689)) (node (lf 6493974569610265067656) (lf 104465886920854) (lf 1612349146650951718) (lf 3178845)) (node (lf 153933305790484) (lf 21475344444) (lf 62129856897103) (lf 1277980)) (node (lf 125906229469349) (lf 16040714439) (lf 2072701) (lf 125906229469349))) (node (node (lf 13221601413) (lf 16040452239) (lf 140202833862875) (lf 3424553)) (node (lf 15944596496403) (lf 4094124061) (lf 66528037642343) (lf 3457383)) (node (lf 120407060603027) (lf 5839052807) (lf 140203773255855) (lf 100066832859176)) (node (lf 10847144912193109417990) (lf 132506252353743) (lf 210015244632126) (lf 10847144912193109417990))) (node (node (lf 7305658333200028598407) (lf 1080961229026328720) (lf 9371954918371161129118) (lf 3277117)) (node (lf 30238247673875) (lf 139100905971869) (lf 136904835916005) (lf 3449251)) (node (lf 8117414157133615890572) (lf 1695949) (lf 141303419347177) (lf 1884262)) (node (lf 26940786647049) (lf 188022327394326) (lf 141304358969585) (lf 26940786647049))) (node (node (lf 92919001325701) (lf 846776247694688404) (lf 1876069) (lf 3424585)) (node (lf 100615985504407) (lf 69823216672815) (lf 13429788193594314162220) (lf 1179664)) (node (lf 123705863954585) (lf 13758931085) (lf 991333) (lf 139653278580836)) (node (lf 1532077) (lf 1794139) (lf 3252619) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 3288719375) (lf 53332690034775) (lf 3326235)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 131407143526567) (lf 3318163)) (node (lf 10268893333) (lf 1613893) (lf 69826438291535) (lf 136349911810076)) (node (lf 125906229436549) (lf 8781650092566125265038) (lf 141304224653533) (lf 125906229436549))) (node (node (lf 2617319431) (lf 3288703017) (lf 123710025162911) (lf 3195179)) (node (lf 29138736029701) (lf 8389107765) (lf 66527500754985) (lf 3342701)) (node (lf 1286173) (lf 127008023109831) (lf 1144045712428351662) (lf 131952670539816)) (node (lf 100616656707719) (lf 123709085556881) (lf 141304358887647) (lf 100616656707719))) (node (node (lf 22541666164741) (lf 12550856883) (lf 1585320401457348688) (lf 3440961)) (node (lf 47830836387863) (lf 1564735) (lf 136904835915945) (lf 3187075)) (node (lf 105014032031895) (lf 5436448837) (lf 8892402629997261095088) (lf 2080894)) (node (lf 10920940892388331913224) (lf 14967038151) (lf 141304224751841) (lf 10920940892388331913224))) (node (node (lf 86321394720901) (lf 1396149973036613654) (lf 1062977070778040516) (lf 3162443)) (node (lf 118209782161559) (lf 140200551866551) (lf 132507057823917) (lf 92369177608216)) (node (lf 1008894837821505688) (lf 5436465223) (lf 827445) (lf 136355548954736)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 3350935) (lf 3288703013)))) (node (node (node (lf 2483134469) (lf 12819243183) (lf 53332690001951) (lf 3178789)) (node (lf 10134659219) (lf 12819325107) (lf 1071984270166999206) (lf 3473761)) (node (lf 720660063086346376) (lf 1459221259950268420) (lf 132507192058063) (lf 1294366)) (node (lf 1368103) (lf 62128917192783) (lf 1153060609606910172) (lf 1368103))) (node (node (lf 10134560903) (lf 7583703057) (lf 140202699612375) (lf 3326251)) (node (lf 99516339626131) (lf 33538661785629) (lf 8121032805) (lf 3375473)) (node (lf 10478164998020038557708) (lf 117661570228358) (lf 13577312605488510992432) (lf 117659958689846)) (node (lf 127005875364007) (lf 14698602707) (lf 1153061709118554334) (lf 127005875364007))) (node (node (lf 2751602697) (lf 1482805) (lf 15101321425) (lf 3547567)) (node (lf 47830836371475) (lf 4228309039) (lf 136905372803241) (lf 3359103)) (node (lf 8191210140627843104918) (lf 7315497029) (lf 2056419) (lf 131955757547606)) (node (lf 1044931881915957412) (lf 16711950551) (lf 1157564759124345056) (lf 1044931881915957412))) (node (node (lf 87420906365063) (lf 1396149973036613654) (lf 1062977070777794724) (lf 3293515)) (node (lf 100615985488007) (lf 140200551833759) (lf 139104127590573) (lf 117657945423896)) (node (lf 55528894308389) (lf 5302181903) (lf 17181909224) (lf 139654620758136)) (node (lf 7315365933) (lf 68725987057741) (lf 3547567) (lf 7315365933)))) (node (node (node (lf 10000343173) (lf 11745419407) (lf 69825364451415) (lf 3211559)) (node (lf 14161207443) (lf 16845856923) (lf 1908841) (lf 3391845)) (node (lf 10404369013426501148690) (lf 1630279) (lf 132507191861423) (lf 136350046027806)) (node (lf 56627600613383) (lf 7584096337) (lf 1153060608667254972) (lf 56627600613383))) (node (node (lf 13355835527) (lf 97318390276241) (lf 122609976598687) (lf 3424567)) (node (lf 99516339626117) (lf 139100906021045) (lf 66528037642281) (lf 3539313)) (node (lf 8117288054694580748428) (lf 1477237857080344584) (lf 141303419363565) (lf 139650191573046)) (node (lf 1035923583082487942) (lf 1761367) (lf 1148555359906676926) (lf 1035923583082487942))) (node (node (lf 92918464454791) (lf 99517816152213) (lf 17248821409) (lf 3342661)) (node (lf 47832446984199) (lf 8523341871) (lf 68727060930661) (lf 3539327)) (node (lf 88521357631641) (lf 15906513101) (lf 1859763) (lf 125359358771296)) (node (lf 1044931881915941000) (lf 16644833494) (lf 3187075) (lf 1044931881915941000))) (node (node (lf 113811198828687) (lf 105015642742935) (lf 1612349146718330918) (lf 3424599)) (node (lf 6715326495144419672198) (lf 1144019321196298398) (lf 1135039063399170220) (lf 136349643374616)) (node (lf 99517413531813) (lf 14966989007) (lf 17114816731) (lf 99517413531813)) (node (lf 12684992677) (lf 139103322218715) (lf 3277077) (lf 12684992677))))) (node (node (node (node (lf 1106053) (lf 1433647) (lf 139103053652125) (lf 3490073)) (node (lf 7674566190327676371080) (lf 855784546461073558) (lf 131407277777063) (lf 3277149)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 62129856897071) (lf 117658213859356)) (node (lf 125905424130181) (lf 13893165199) (lf 8389501021) (lf 125905424130181))) (node (node (lf 11074183301) (lf 1450033) (lf 123710025195679) (lf 3457321)) (node (lf 29138736029715) (lf 8389107771) (lf 7584161895) (lf 3506535)) (node (lf 120409073901723) (lf 6912794631) (lf 1144046262788341934) (lf 1376296)) (node (lf 100617059377319) (lf 123709085573265) (lf 210015244501054) (lf 100617059377319))) (node (node (lf 1122313) (lf 12282405043) (lf 1843297) (lf 3350935)) (node (lf 47830433718291) (lf 139100905906333) (lf 128108608659625) (lf 3473785)) (node (lf 1302559) (lf 1794253) (lf 141303419347121) (lf 1966192)) (node (lf 10920940892388331929636) (lf 1540282755446259734) (lf 141304358969569) (lf 10920940892388331929636))) (node (node (lf 92919001391241) (lf 103366241058964) (lf 59930162274341) (lf 3457353)) (node (lf 118208171548823) (lf 69823216672799) (lf 13429788191944442740780) (lf 117657408552976)) (node (lf 123705863954577) (lf 15906611405) (lf 991285) (lf 131956831289446)) (node (lf 1532079) (lf 6376104027) (lf 3260675) (lf 1532079)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 69825498701915) (lf 3391773)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 127008828350631) (lf 3375457)) (node (lf 10805780631) (lf 6778626117) (lf 69826438291503) (lf 139648446742556)) (node (lf 810742502202318980) (lf 1712209) (lf 141304224653501) (lf 810742502202318980))) (node (node (lf 4764803079) (lf 7583703085) (lf 140202833862863) (lf 3244331)) (node (lf 29139004465157) (lf 4094009373) (lf 7047274537) (lf 3211631)) (node (lf 51131384569877) (lf 118211393151111) (lf 1974385) (lf 139649252048936)) (node (lf 127005875314855) (lf 132506252353681) (lf 141304358887615) (lf 127005875314855))) (node (node (lf 1677795333) (lf 12282388627) (lf 193520556818512) (lf 3473729)) (node (lf 30238247673863) (lf 4228341815) (lf 136905372803301) (lf 3219847)) (node (lf 105014032031887) (lf 6241787981) (lf 9445818464107209818288) (lf 123159664394326)) (node (lf 97318121808009) (lf 14967038103) (lf 141304224686305) (lf 97318121808009))) (node (node (lf 95118293082253) (lf 170428463505446) (lf 1062977070778040484) (lf 3195211)) (node (lf 100615985488019) (lf 140200551866527) (lf 139104396091597) (lf 98966247473176)) (node (lf 1351717) (lf 7449747535) (lf 2039929) (lf 138554572243056)) (node (lf 4094042157) (lf 1810525) (lf 3449251) (lf 4094042157)))) (node (node (node (lf 2483200005) (lf 11879702671) (lf 69825498701903) (lf 3227941)) (node (lf 10403094675) (lf 12819325083) (lf 1044962122311188646) (lf 3490145)) (node (lf 32437673631771) (lf 125907840311429) (lf 132507192058031) (lf 117658348077086)) (node (lf 30239724216359) (lf 6510223437) (lf 1153060609606910140) (lf 30239724216359))) (node (node (lf 11208302727) (lf 97318524493969) (lf 122610245099679) (lf 3391797)) (node (lf 86321931657349) (lf 68723570745373) (lf 66527500738601) (lf 3441009)) (node (lf 88521223397525) (lf 126457663250566) (lf 13577312605488242360368) (lf 126456051843126)) (node (lf 127005338427527) (lf 14430134419) (lf 1153061709118554302) (lf 127005338427527))) (node (node (lf 2751668233) (lf 33538661720085) (lf 17248821471) (lf 3178821)) (node (lf 47832446984211) (lf 4228309023) (lf 1117024664621465828) (lf 3383707)) (node (lf 8191210140627843104910) (lf 7315628109) (lf 2056403) (lf 136353804124246)) (node (lf 8560081976655523119240) (lf 15101255833) (lf 1157564758855909600) (lf 8560081976655523119240))) (node (node (lf 96217938927759) (lf 1396149973036613654) (lf 1892455) (lf 3342667)) (node (lf 118208171532423) (lf 140200551768223) (lf 130307497500845) (lf 125354526933016)) (node (lf 55528088969221) (lf 7449862223) (lf 17114833147) (lf 139654889193596)) (node (lf 11879686309) (lf 53332555702301) (lf 3383707) (lf 11879686309)))) (node (node (node (lf 11074084997) (lf 16040452263) (lf 69825364418639) (lf 3227943)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 62129454243941) (lf 3539301)) (node (lf 87421711769747) (lf 5839118407) (lf 140203773452495) (lf 138549069316126)) (node (lf 56628540203047) (lf 6510223377) (lf 2089087) (lf 56628540203047))) (node (node (lf 11208417415) (lf 132503030833321) (lf 140202699579551) (lf 3473719)) (node (lf 702645114753925252) (lf 139100906021021) (lf 7584161833) (lf 3252619)) (node (lf 8117414157133615939732) (lf 1477237857751449608) (lf 132507192107185) (lf 1753174)) (node (lf 1035927981531652230) (lf 52232641372183) (lf 141304359002361) (lf 1035927981531652230))) (node (node (lf 92919001325703) (lf 103366241173668) (lf 9445746397716005126304) (lf 3227975)) (node (lf 87421443301523) (lf 8523341855) (lf 62129722662989) (lf 86871082516496)) (node (lf 88521357631633) (lf 14027432077) (lf 1728691) (lf 126459138850916)) (node (lf 385069) (lf 15034138776) (lf 3195139) (lf 385069))) (node (node (lf 927837190414786694) (lf 104465887019174) (lf 13208364209916567142438) (lf 3473751)) (node (lf 7895918115861830975622) (lf 1144019321196232862) (lf 1135037413527748780) (lf 138548666662936)) (node (lf 95119098552453) (lf 16040730831) (lf 17114816699) (lf 95119098552453)) (node (lf 11611185293) (lf 123709890977949) (lf 3375385) (lf 11611185293))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 1008927827197264028) (lf 3522841)) (node (lf 7674638247921714299016) (lf 1531963) (lf 128108608413863) (lf 3293533)) (node (lf 153933305790472) (lf 21475344432) (lf 69826572574799) (lf 126454307012636)) (node (lf 99517413499013) (lf 16040845519) (lf 1711436585126035516) (lf 99517413499013))) (node (node (lf 13221666949) (lf 3288719401) (lf 123710025162959) (lf 3506473)) (node (lf 15944596496389) (lf 4094074925) (lf 62129454243881) (lf 3539303)) (node (lf 981886983818403986) (lf 56630687883271) (lf 1080995317645164718) (lf 117659019165736)) (node (lf 96218610196615) (lf 132505178595473) (lf 1720444884026638398) (lf 96218610196615))) (node (node (lf 22541666164743) (lf 12550840499) (lf 53332690051153) (lf 3375425)) (node (lf 17044108140551) (lf 851282596235411612) (lf 136905372803303) (lf 3506553)) (node (lf 10551960982613777399822) (lf 1794255) (lf 9445818464107210014928) (lf 2031736)) (node (lf 10920940888539839889416) (lf 14967038163) (lf 141304358904033) (lf 10920940888539839889416))) (node (node (lf 684626317392527492) (lf 1499191) (lf 13134568226422339960868) (lf 3490121)) (node (lf 100615582834823) (lf 69823216607263) (lf 139104396091621) (lf 131951059927056)) (node (lf 88521223381137) (lf 15906480269) (lf 1024101) (lf 136354877866086)) (node (lf 12483674284) (lf 14967087323) (lf 3293443) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 53332690001999) (lf 3522845)) (node (lf 1543675923) (lf 12685107355) (lf 131407143297191) (lf 3408225)) (node (lf 10268893321) (lf 5167947781) (lf 13503521126143398363182) (lf 92369580261406)) (node (lf 1026915284316102788) (lf 6510223439) (lf 141304224522429) (lf 1026915284316102788))) (node (node (lf 2617434119) (lf 3288670225) (lf 123710025097375) (lf 3260715)) (node (lf 10182836931262867980292) (lf 8389107757) (lf 7584161893) (lf 3285391)) (node (lf 10478020865789331144716) (lf 127007486173319) (lf 62129856716849) (lf 1474612)) (node (lf 127004935774343) (lf 1080987069898670284) (lf 140204578693311) (lf 127004935774343))) (node (node (lf 2751537157) (lf 12550824083) (lf 193520556802128) (lf 3506497)) (node (lf 47830433718279) (lf 4228341791) (lf 132506789388457) (lf 3391869)) (node (lf 7010483411371519295630) (lf 7315529805) (lf 9445818464106941382832) (lf 125358687682646)) (node (lf 128104447385737) (lf 14430036119) (lf 141303956250849) (lf 128104447385737))) (node (node (lf 112710479126669) (lf 170428463505430) (lf 1044961022799544484) (lf 3244363)) (node (lf 118208171532435) (lf 105015642808479) (lf 139104396091565) (lf 100065759117336)) (node (lf 29140078370853) (lf 6375989319) (lf 25233924200) (lf 139654083887216)) (node (lf 7315267629) (lf 68725987057755) (lf 3482023) (lf 7315267629)))) (node (node (node (lf 4630683653) (lf 16040468655) (lf 53332689936415) (lf 3309861)) (node (lf 14161191059) (lf 16845889723) (lf 1071984270166769830) (lf 3514795)) (node (lf 50029859676187) (lf 15302492357) (lf 140203907735759) (lf 125354929586206)) (node (lf 30239321546759) (lf 7583965261) (lf 1153060609606779068) (lf 30239321546759))) (node (node (lf 13355786375) (lf 132503030849705) (lf 140202699612319) (lf 3522869)) (node (lf 99516339658901) (lf 95509714816837451367415836) (lf 7047258153) (lf 3457393)) (node (lf 121506840682645) (lf 5436399625) (lf 13577312604388730732592) (lf 131953610063926)) (node (lf 127005875298439) (lf 14698569875) (lf 1153061709118423230) (lf 127005875298439))) (node (node (lf 79790579942186610048679940) (lf 1387141674136010772) (lf 17248821469) (lf 3227973)) (node (lf 47830836371463) (lf 8523341879) (lf 1117024664621449384) (lf 3441023)) (node (lf 8191210140627843072142) (lf 14027432133) (lf 2056371) (lf 138552827412566)) (node (lf 1044928033423917192) (lf 16711868569) (lf 1157563659344281824) (lf 1044928033423917192))) (node (node (lf 113810124972175) (lf 105015642841255) (lf 61029808136231) (lf 3359055)) (node (lf 118209782210711) (lf 860289795624386718) (lf 139104127393965) (lf 126454038577176)) (node (lf 10773348923201055662084) (lf 100949364644900102929432590) (lf 16980599003) (lf 10773348923201055662084)) (node (lf 12685025453) (lf 68725987057693) (lf 3211529) (lf 12685025453)))) (node (node (node (lf 13221568645) (lf 12819226767) (lf 69825364418591) (lf 3309863)) (node (lf 7748434236364146507923) (lf 1548349) (lf 66527500755045) (lf 3359079)) (node (lf 102815008792731) (lf 6912860231) (lf 140203773452463) (lf 139648580960286)) (node (lf 56628540137479) (lf 7583965201) (lf 69826438225983) (lf 56628540137479))) (node (node (lf 13355901063) (lf 132503030833297) (lf 140202699514015) (lf 3506487)) (node (lf 1237015) (lf 103915996946589) (lf 8121032745) (lf 3375481)) (node (lf 8117414157133615939724) (lf 1477237857751433224) (lf 141303419363537) (lf 1835104)) (node (lf 1384489) (lf 188022797295686) (lf 141304359002353) (lf 1384489))) (node (node (lf 84122371432581) (lf 103366241173652) (lf 15504023779) (lf 3375433)) (node (lf 100615582834835) (lf 69823216705591) (lf 68727060930637) (lf 92368640737296)) (node (lf 123705863954589) (lf 14832738501) (lf 137454121795762) (lf 131956697071716)) (node (lf 163831125229612) (lf 16644751512) (lf 3219847) (lf 163831125229612))) (node (node (lf 927837191354310790) (lf 104465887019158) (lf 1612345848116068390) (lf 3490135)) (node (lf 1253401) (lf 1144019320927797406) (lf 1957999) (lf 139648178307096)) (node (lf 125905692598437) (lf 14027448463) (lf 16846119099) (lf 125905692598437)) (node (lf 15906218149) (lf 139103053766813) (lf 3408153) (lf 15906218149))))) (node (node (node (node (lf 1204359) (lf 4228259887) (lf 1826911) (lf 3293467)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 131407143526599) (lf 3211615)) (node (lf 153933305774088) (lf 21475328048) (lf 69826572574767) (lf 131951865233436)) (node (lf 125906229502117) (lf 16040714383) (lf 141304224768237) (lf 125906229502117))) (node (node (lf 13221798021) (lf 7583703087) (lf 140202833862871) (lf 3522857)) (node (lf 29139004497941) (lf 4094074909) (lf 8121032807) (lf 3309933)) (node (lf 981886983952621714) (lf 12027736550504854511622) (lf 1144046262788145326) (lf 125355600674856)) (node (lf 127005338443943) (lf 132506252353741) (lf 141304358985919) (lf 127005338443943))) (node (node (lf 1677795335) (lf 12148170899) (lf 193520556818524) (lf 3408193)) (node (lf 30238650343447) (lf 1135011022429847708) (lf 132506789404841) (lf 3539321)) (node (lf 10551960982613777367054) (lf 14631420108) (lf 9445818464107210014896) (lf 2064508)) (node (lf 10920940892388331929608) (lf 14430134471) (lf 141304224751857) (lf 10920940892388331929608))) (node (node (lf 9887797121270329483268) (lf 34638307581975) (lf 130307766132901) (lf 3539273)) (node (lf 118207768879239) (lf 105015911309471) (lf 132507057823949) (lf 139647641436176)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 1024053) (lf 139653412798566)) (node (lf 1417261) (lf 14967070931) (lf 3326211) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 69825498701911) (lf 3522847)) (node (lf 1812127763) (lf 16845873339) (lf 1071984270166999238) (lf 3440993)) (node (lf 10805780629) (lf 6778560517) (lf 140203907735783) (lf 100066161770526)) (node (lf 1026919682631049348) (lf 7583965263) (lf 139104127525053) (lf 1026919682631049348))) (node (node (lf 4764917767) (lf 7583703081) (lf 140202833862815) (lf 3309867)) (node (lf 99516071190675) (lf 8389107741) (lf 62129454227497) (lf 3309935)) (node (lf 10478164998020038606868) (lf 127008023044231) (lf 13577312605488510992464) (lf 1490998)) (node (lf 100617059360903) (lf 1080978823360118928) (lf 140203773386943) (lf 100617059360903))) (node (node (lf 1677860873) (lf 837769598330101906) (lf 15101321437) (lf 3522881)) (node (lf 47832447000599) (lf 8523341883) (lf 136904835899561) (lf 3416479)) (node (lf 8191075032088930599054) (lf 6241755205) (lf 9445818463007429755056) (lf 126458199326806)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 1157564759124410608) (lf 792726454291169416))) (node (node (lf 918828892453707908) (lf 170427993604118) (lf 1062975421309026468) (lf 3260747)) (node (lf 118209782145171) (lf 140200551833775) (lf 139104127590605) (lf 1245208)) (node (lf 29139809902597) (lf 7449731143) (lf 17249018089) (lf 138555109113976)) (node (lf 4094009381) (lf 53332555816989) (lf 3514795) (lf 4094009381)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 69825498701855) (lf 3326245)) (node (lf 12013723795) (lf 12550824091) (lf 1071983720075411622) (lf 3539297)) (node (lf 10404369013426366930962) (lf 13691822212) (lf 140203907735727) (lf 126454441230366)) (node (lf 56628540153895) (lf 62128917192781) (lf 1139548160517701820) (lf 56628540153895))) (node (node (lf 11208351879) (lf 132503030849681) (lf 140202699579599) (lf 3359031)) (node (lf 99516071190661) (lf 103916399665309) (lf 8121098345) (lf 3482023)) (node (lf 103914386137229) (lf 1477237857751449668) (lf 132507192107241) (lf 136351656640566)) (node (lf 819750800968704134) (lf 119861130453138) (lf 1153061708313116862) (lf 819750800968704134))) (node (node (lf 84122371432583) (lf 103915996995733) (lf 17248821457) (lf 3293509)) (node (lf 47832447049751) (lf 4228243487) (lf 1941613) (lf 3506559)) (node (lf 8191210140077751713934) (lf 14832771277) (lf 1859795) (lf 139652339056726)) (node (lf 1044931881915957384) (lf 16711950489) (lf 3162371) (lf 1044931881915957384))) (node (node (lf 113810124955783) (lf 100617327796375) (lf 1612349146718330950) (lf 3359063)) (node (lf 118209782145159) (lf 1144019321196298414) (lf 1080994217999302828) (lf 131951596797976)) (node (lf 10773348927599370608644) (lf 14027448519) (lf 16980598971) (lf 10773348927599370608644)) (node (lf 15906250925) (lf 12839492372788972978204) (lf 3293453) (lf 15906250925)))) (node (node (node (lf 11074117765) (lf 16040583343) (lf 105785658223678075989245982) (lf 3375401)) (node (lf 1220629) (lf 4094124085) (lf 7047274597) (lf 3424615)) (node (lf 120407194837147) (lf 6912925767) (lf 131407143362735) (lf 98967321215016)) (node (lf 10847144907794660253702) (lf 62128917192721) (lf 210015244632158) (lf 10847144907794660253702))) (node (node (lf 13356032135) (lf 132503030800529) (lf 8265145767599913156766) (lf 3522871)) (node (lf 17044108140563) (lf 139100905971885) (lf 132506789404901) (lf 3424633)) (node (lf 8117414155484147122316) (lf 181425459019852) (lf 141303419363505) (lf 1867876)) (node (lf 26940786663461) (lf 188022797295638) (lf 141304359002337) (lf 26940786663461))) (node (node (lf 92918464454789) (lf 99517749035156) (lf 15436906723) (lf 3408201)) (node (lf 87421443301511) (lf 69823216705567) (lf 68727060930605) (lf 100065222246416)) (node (lf 88521357598865) (lf 15906480325) (lf 1024121) (lf 136354743648356)) (node (lf 1433773) (lf 16644833432) (lf 3227907) (lf 1433773))) (node (node (lf 114910844559503) (lf 100617260679318) (lf 13208364209916567142438) (lf 3539287)) (node (lf 13745439023113) (lf 175926021685296) (lf 69826572574823) (lf 100066027552796)) (node (lf 99517145063557) (lf 14966972615) (lf 1144052860663316666) (lf 99517145063557)) (node (lf 15906349229) (lf 139103322218701) (lf 3424537) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xef23bac2d30601 0x1b043474777863e 0x1dee22387798bfe 0x2e40c282bd04c5) (w 0x1dfe121827c8efb 0x1e0605c817f04c5 0x10b40aa803d0711 0x78c1088215024e)) (q (w 0x1a6636786988f07 0x17ec2f986770785 0x10441e14785820a 0x1e2636986768f0f) (w 0x19ec2f686a108f9 0x1e2e36986368bdb 0x404136878d8bf6 0x1b3636786cc8f1f))) (q (q (w 0x4fe1b0835d027d 0x1e4602280490001 0x4023c9c5590921 0x13fc2d04795819e) (w 0x50414681268f2f 0x1e242fd41278272 0x168a3cdc3bf0f33 0x1e7633c85eb0daa)) (q (w 0x1e7e2168423068d 0x16423d0c0d704d9 0x2dc00447a38ae6 0x1b4c36847a5815e) (w 0x36c06f80088f4f 0x10743ce83be81b7 0x3243c3479d81ae 0x1ea62dd87a28f0f)))) (q (q (q (w 0x1d0c3a384e50e7d 0x182e367860a8f57 0x19aa3d6c6cf0c8d 0x15cc2ca466b8d96) (w 0x1ec6369868a8f5f 0x1ed622587b38da2 0x16fc2b982bf0b29 0x1ee625085328f6f)) (q (w 0x19ee35086b70cf5 0x9f2350c2f10501 0x1ec433b47bb85e2 0x124a3dfc3bd0f7b) (w 0x1a5434947c18356 0x112c3e2c64d0f87 0x18ca3e4c3030f8f 0x1f0c22447ad8f5a))) (q (q (w 0x15cc2c944498dae 0x1f3616a85a28f97 0x19123e7c1ad0081 0x16fc3d747d18da6) (w 0x1f563c586448fa7 0x4423ebc30504d6 0x18dc13547d982b2 0xfac26b85968fb7)) (q (w 0x1f7e36986b08fbb 0xfcc19f47e18d3a 0x13942cc47e387de 0x1f9e3ea83048fcb) (w 0x19c23f4c68b0895 0x77419f862f0d12 0x1fb6123825c8fd7 0x18c21b8c3710779))))) (q (q (q (q (w 0x19cc318c1dd0bd2 0x1fc616085948fdf 0x1cb23f9c2c90609 0x1fde38087f5816a) (w 0x18ca3fcc1f303c9 0x13ac2cc47fb8d9e 0x6ac24a47fd8806 0x2006160825c8fff)) (q (w 0x792401c1a30501 0x1f44368480585d2 0x1eb63d683068fa3 0x1afa403c5bb0ae1) (w 0x1a7235fc6490d82 0x156c13f469d8da6 0x202e2ba83e89013 0x772406c3fd068d))) (q (q (w 0x1f7c368462f8c5e 0x1f7e20087f08da3 0x4861da812107d1 0x200206dc0db0e21) (w 0x1f5418043b58486 0x8bc3d682549003 0x15242e847ad82e2 0x8bc3eb44fb89f6)) (q (w 0x171c3ab875105aa 0x11ac39f480f8b76 0x9a63ea82689023 0x1f5a3edc5f30fb5) (w 0xb54135481385aa 0xb54400826a902b 0x18843608648902f 0x206e1af84f89033)))) (q (q (q (w 0xef22bec57d0ab9 0x9ac31e85ef0cfa 0x19e240ec2d5081e 0x208636a881f8d82) (w 0x1b043304823877a 0xcec413c68f104b 0x16c2415c44b1053 0x1b0431c482d8ae6)) (q (w 0x168c13586d5105f 0x11b40fe84f89063 0x7f40ec483388d2 0x79241ac4f903ee) (w 0x1b043104837857e 0x20de15c88368c43 0xa542bf483984ba 0x20ee125855d04fa))) (q (q (w 0x92c2ae85a704f9 0x112c3d886368b4f 0x9ce169841104e6 0xef23d8c24304bd) (w 0xee41ed43bd881e 0xc1241fc443107b 0x1f6c32e48418c8a 0x47c1fe83e89087)) (q (w 0x211616a830487d3 0x112a423c4ef08d5 0xb0c0f248498b3a 0x100c40642bb8576) (w 0x13d40128366901b 0x24c1a381e50012 0x50409e811f023a 0x4821b3c80d0576)))))) (q (q (q (q (q (w 0x1a41a380090aea 0xd9e406836700da 0x79400480230401 0x50409e85770126) (w 0xd641ad807f0b2e 0x1f415d8367075a 0x1ee406821900f6 0x105c22587b30b45)) (q (w 0xa4c17b407d85b6 0x179a03fc155029e 0x150c40d40938bd2 0x11ac0ec846d03ee) (w 0x7e40f243678302 0x1dfc12f825d05ce 0x2c400445438486 0x17a6124855c8bcf))) (q (q (w 0x17ac36a850d0b41 0x20c413584130c72 0x206e34a867c8c73 0x243f6c0b10fd9) (w 0x70a3c0c7811097 0x213625781c382e2 0x1572427c24903c9 0x12142b848518aea)) (q (w 0x21561cc844a90a7 0x111c3e2c7c50601 0x1efe3df844690af 0x111a42cc3990899) (w 0x21763c3885b8f7a 0x9ba42fc5670e59 0x19f633e85ef0c7a 0x792430c22f0609)))) (q (q (q (w 0x8bc0e348638af6 0xcec33285ef0c4a 0x14c432c4bb0732 0x21a640e873490cf) (w 0x1894332c6950cc9 0x21ae0e3833b0c4b 0x412302c5f10c09 0xe7c225486d817a)) (q (w 0x17842ef800090df 0x1dee3bd810690e3 0x542439c4b50671 0xec42be4875823a) (w 0x139c0f283470afb 0x14c439487789d2 0x21e6427827c90e7 0x9d443b487b8362))) (q (q (w 0x9d627481b110f6 0x2418b83431075 0x9d4234846b004e 0x20ee121825a84eb) (w 0x18fa313c5f10c4d 0x91c004463f8be2 0x21f60d381e490ef 0x21fe1cc84bb0675)) (q (w 0x20ea31ac5f10c69 0xd7c18b4881830e 0x11ac236801d1107 0x11321b3c18106ce) (w 0x18ac0ee4885904e 0x221e02983388c57 0xcfa444c4b50eb9 0xadc0f2466d8cda))))) (q (q (q (q (w 0x5fc43b488b857a 0x1ad243bc26304ba 0x223634886b58d6e 0x1daa447c44d0a6a) (w 0x1db2448c5bb0b82 0x1dce44887730b8e 0x18ce31986cf0bf9 0x1ae2367c22f1099)) (q (w 0x17c632785350be2 0x972426c02304b9 0x171c2b8489183f2 0x17cc31b88149127) (w 0x1f9e3f38814912b 0x198a03dc07b00fd 0x225e30086638d6e 0x93a03dc15b00f5))) (q (q (w 0x88c3f3409b8136 0x41a3f3c1d905aa 0x22543454897912e 0x192418248998896) (w 0x14c02786dc9137 0x14c44b887e913b 0x22863bc844c913f 0x13c423548a3820e)) (q (w 0x229e0638270914b 0x9c4454c78d0209 0x17642eb80009157 0x176633e83c08baf) (w 0x20ec12e80230bcd 0xf6a2f3c2431116 0x1adc311467d8886 0xf0235bc6010c47)))) (q (q (q (w 0x2442d348ad8f32 0x9740118009012a 0x21722d3c2431076 0x6c42f3485d8822) (w 0x22be06581048bcf 0x17842ef87910002 0x178608f83468bbf 0x19242ffc6c10bfd)) (q (w 0x22c618281010f23 0x1bfe37f881d0e15 0xef2459c2d304e1 0x16ca42dc40f10b6) (w 0x12c08348b58ae6 0x17cc33b83bc916f 0x1fba45cc44b0d16 0x1e0438087e30542))) (q (q (w 0x11341158227053a 0x191434583050602 0x1c8c44c8413112a 0xc6416a88670732) (w 0x16ec3a4803f0322 0x1bbc42985c70e86 0x1fbe09584468fc7 0x22ee0d588670e45)) (q (w 0x64418c87e30e5e 0x1bbc42985c70e86 0x64418c88ba8fc7 0x1bbc42985c70e86) (w 0x1ec20b87109177 0x1c8c3708899034e 0x8bc11883990e02 0xca41e483cd054e))))))) (q (q (q (q (q (q (w 0x207439d88171026 0x1f8c39688bb0e5e 0x110c18c87490e86 0x171c2dd803f0322) (w 0xe6445c407b90a6 0x7942c385e88fc7 0x14b6296844a8bd3 0x21da3f1c7e30e69)) (q (w 0x20e244cc1a7106e 0x1f3241cc1b70486 0x17ae33c85eb0daa 0x13ea33cc68b088d) (w 0xf0227dc0090312 0x16e427d48b98cee 0x9741318555048e 0x1e4408244fb8ae2))) (q (q (w 0x2f41e048bb860e 0x17cc33b82430f76 0x19de15783070c8a 0x19dc39780cf1171) (w 0x1a4c223840f0e92 0x191432685f30bde 0x217438882af060e 0x216c3a445ef87ea)) (q (w 0x8bc2f9c7430b82 0x1cfa2f7c3f50bde 0xf1c13a86778aca 0x122c242803f079a) (w 0x1cba13ac7470652 0x17043a48275102e 0x17bc39d88670e86 0x1bbc42981910632)))) (q (q (q (w 0x9d603d8747055e 0x1c8c1b3c3670ced 0x214c245848504ea 0x1e0213ac07b0e8e) (w 0x219a2f7c1a71116 0x1aac31c47818632 0xa8c0ee86290bba 0x1d2416a8817055a)) (q (w 0x11cc3c087430b82 0x1ec3a388530322 0x1c8c0db82030dde 0x1c042f3872f0bde) (w 0x1b8213ac03f04ea 0x9d442f45dd8112 0x1d1a03dc07b0e8e 0x2a408342758ace))) (q (q (w 0xf0c3de844a8bdf 0x1c94207872a8c73 0x207420787e28d57 0x1c7406b82728f03) (w 0x144373808902be 0x1cac1cc88650086 0x9ce3c087390ee6 0x9cc392880f0e61)) (q (w 0x6c42dd85c707aa 0x64444c8839041e 0xcc41c183770632 0x1ec01f87a507aa) (w 0x1b9e0b2808884e7 0x15c439682730e8d 0xe6431c4273890a 0x1cae1ea807a8c73))))) (q (q (q (q (w 0x17a239cc05d0105 0x1423588a5076e 0xc5618a8317004e 0x92400283b70ab9) (w 0x161c27881e50316 0x21922c3c46908da 0x15a439f45e980a2 0x1d1c18a85870fc7)) (q (w 0x1cac1988341068a 0x6ac0d88251007e 0x15c4242848b04e6 0x1b4c30f4315890a) (w 0x207439245878c6e 0x21a43a847218e42 0xc640c88780901f 0x1b8c03180888f03))) (q (q (w 0x20e618282230462 0x8c438181650dc5 0x20e440b8305054e 0x205431b86d30c8a) (w 0xddc3c0873105aa 0x203c01f83310706 0x15c42e381910632 0xc54139807b090a)) (q (w 0xb6c3e446378e56 0x57c37f870f054e 0x14436f808902ca 0x207443283990086) (w 0x1cec117859b081e 0xe0c1bb8319101e 0x1b7c2e3854c8dbf 0x18dc0db8721041e)))) (q (q (q (w 0x123424283190322 0xddc18a827300f6 0x9ce01f872b0662 0x1d2218ac2e30f39) (w 0x121413985710b76 0x18de16987d684e7 0xcea139c2730e8d 0xb6c2d146df8086)) (q (w 0x1c3e2b382728dff 0xa6614c82970ab9 0x1c8605e80430221 0x107c19f866b0d0d) (w 0x6dc17485b8883f 0xc1a2bdc1e30af6 0x113434986950c9a 0x1a1e387872c8cd7))) (q (q (w 0x169c2bd81f9058d 0xfc2f381ab0f62 0x1b9a2bdc48d0916 0x17a443286e10086) (w 0x20743a485c10e86 0x6c416387230e5e 0x77c0f1820f034e 0xd9c0db45a78322)) (q (w 0x122c29585d10af6 0x169c1bf87a50886 0x16041bb83830e76 0x1cac198831904e6) (w 0x121403d8687007e 0x222c38083f50be6 0x9cc2c083190b4e 0xfc198838306ee)))))) (q (q (q (q (q (w 0x1ec343872b0e76 0x83c10b84fa86cf 0x90c00481b7030a 0x21dc131825d048e) (w 0xd041bf837706ce 0x1ec3d2872b0662 0x123422185810d0e 0x214c139803f090a)) (q (w 0x61620787cc80f7 0xc12139c3d50e75 0xf4439e426984d2 0x5441c185e086cf) (w 0x11aa0a8c79f02aa 0x1ec39e437f86be 0xe0e42987490b86 0x9f2245c41d0dfd))) (q (q (w 0xd642a3448d81c2 0x22a445344fb8a9a 0x169e16a857b818e 0x12ec0e386b7020d) (w 0xca41ed45e780a6 0x17ce02981c68bd3 0x7cc12d46878976 0x1a4e0fb85930aaa)) (q (w 0x167a373c0730111 0x1b0436a46ff89fe 0x13142e685708e1f 0x77c0f082fa8e57) (w 0x130422e84928e63 0x90c426883a8f03 0x1e7e06487108f3b 0x96a3e4c42f0b69)))) (q (q (q (w 0x1f5e0f08245031a 0x203e01e803f04fd 0x1faa41cc3810a4d 0x1242426c5090a16) (w 0x1b04359485388ba 0x216e35885328d83 0x9fa34fc70f0d3d 0x98a387c191017a)) (q (w 0x1b04330485d816a 0x1b0608e829a8cc3 0x1d1a410c821077d 0x13942c948658abe) (w 0x1d0c27f874090cf 0x1fe610887f890d3 0x16ca43bc0350925 0x156412d48998aa2))) (q (q (w 0x22a62ac825e914f 0x124a049c0930001 0x9fa45cc45d097e 0xc7c23f48bd836a) (w 0x23060398154917f 0x2012461c28b05f5 0x78c163480585de 0x231e0c4825e918b)) (q (w 0x16cc464c21b04f5 0x9fa465c57305de 0x2336121877f042e 0x7923e8c7d10b49) (w 0xcea467c577119a 0xe7427f85330cc2 0x1dfc46688c28cc3 0x2246448825e9187))))) (q (q (q (q (w 0x1b92468c4ff0a61 0x193a469c22f045a 0x1b64181864f8ca2 0xa0410c81548607) (w 0x20143bf421985da 0x235e18f847c91ab 0x236620e88210915 0x97446685431185)) (q (w 0x232c41b48db8486 0x218c2d948dd8486 0x1c00180ba91bf 0x238e01d827a91c3) (w 0x183a472c45d091d 0x145c431460f8ca2 0x16d2473c5b70b6a 0x23a643181e505d6))) (q (q (w 0x23ae00f81fb0319 0x235a04dc2970135 0x35c4594297893e 0x1a4e15f86929167) (w 0xdc20a8c15d02a1 0x84c3c143718836 0x150e46685428427 0x2330c4a30cc1)) (q (w 0x176c00045e58bca 0x62f180008bb7 0x7722f1c62903b9 0x19a419f41dd8c5a) (w 0x18b6337833e8c53 0xcfa334c671067d 0x19d41ba433f8ce6 0x1a5430143758da6)))) (q (q (q (w 0x1836328860c8c07 0x176a314c6c90c51 0x1b2c2f145db8d96 0x184e35d86128bc7) (w 0x195230dc6bb0c35 0x1aec32d46518d76 0x635680008cab 0x18b20eec6ad03b9)) (q (w 0x1a242fb462d8d5a 0x181e34486068bef 0x1a1232bc6890cad 0x1a242f2465b8d12) (w 0x19a634486688bcb 0x182230bc6430c2d 0x21ec14046098c86 0x84e00382128c87))) (q (q (w 0x97c448801b0319 0x39406e80088cdf 0x19ce16987a08ce3 0x1b6433ac63f04d9) (w 0x91427482c68d0b 0x22a4131825f08d6 0x1652163c4cd0302 0x902344c4f703fe)) (q (w 0x201413e46958422 0x1aee35f83008d5b 0xbd22b0c5610e7d 0x15cc41685b5043e) (w 0x90c0bf825e85eb 0x12c6258873e8d7f 0x111a344c6890b21 0x87404046c987d6)))))))) (q (q (q (q (q (q (q (w 0x8c12d46cb8422 0x1e0e3eb82450da7 0xcf23d0c3990679 0x15943aa47d7910a) (w 0x21ee2b985b48eab 0x221626b84fd0a61 0x235e122878304b9 0x11e2476c0c110e1)) (q (w 0x23c627f88ef832e 0xcfa479c40b0b45 0x165a47ac391072e 0x29408348f78aaa) (w 0x11343ee853491f3 0x23ee12286c08fbb 0x23f60828267038d 0xc1a424c8490a65))) (q (q (w 0x15843a248ff845e 0x10cc1d883e89203 0x3b404e43e98aea 0x2c408d82470766) (w 0x189c30288fc81db 0x1a5c35c88488867 0x19a435384e29093 0x124022809291fb)) (q (w 0x24163d984469207 0x24c483c0c104d9 0x7240e38173032a 0x111a481c9071206) (w 0xd8c27b49098816 0x24362bb85949217 0x77615a81dd0c81 0x32c000c0010bf1)))) (q (q (q (w 0x7244838013015a 0x18fc2198107020a 0x242215ac6270c0a 0xe643ee45f987de) (w 0x18fc31389028c83 0xd8e1b185949207 0x14d2484c0a10bc9 0xcf4231c1c908c6)) (q (w 0xc1a487c0530732 0x24462b686c70c9e 0x244e3e584d70a5d 0x23b216fc2df0b45) (w 0x5ac41d48ed8196 0x245e3d385fa922b 0x1d1a48cc7a70b45 0x82c2d2491b8cee))) (q (q (w 0x16f4416420b840e 0x247e178887a923b 0x20da490c5bd10f5 0x405649238436) (w 0xbe017847c8003 0x2b61b6837308ed 0xdce0008053020d 0x41c082808d0125)) (q (w 0xba0e0c1c102e6 0x1814363402f805a 0x712493c105124b 0xe34336492980a6) (w 0x1a0c05083f69257 0x24b6336862d10e2 0x24be13085550b29 0x15b2498c2cf0b45))))) (q (q (q (q (w 0xa741804925924a 0x24d6029833a9267 0x104c225836b0b3d 0x60468000926f) (w 0x712046c045115d 0x1240e448af8026 0x1adc0e4493982e6 0x1994362493b820e)) (q (w 0x24fe2878494927b 0x20b24a0c0f50505 0x13b43e549438a2a 0xca41c44945857e) (w 0x10e403a83a50a22 0x251e2de87ae874b 0x252611282290c5d 0xcf24a5c5bd1289))) (q (q (w 0x1912413c44b104e 0x20640e349199232 0x64c1688819860a 0x1ece3d987cc929b) (w 0x16f44a288050b69 0x193c180494f8ae6 0x20a6414844c92a3 0xb644a9c2ab0c5d)) (q (w 0x25561828307059e 0xfdc15089190601 0x18a43f58681059e 0x71c016892c92af) (w 0x188408281071272 0xfdc4aa86490bfe 0x12d431486690d02 0x24c43f5468180a6)))) (q (q (q (w 0x19b448385de925b 0xc3c185863f0c0a 0x12d422687d70d2e 0x8944ab45df80a6) (w 0x1e9c3e649318452 0x25563c881069273 0xc124abc7a70b49 0x15dc2cb47d18fa2)) (q (w 0x246648c830492b3 0x23bc32a808d064d 0x167433686050d3a 0x177c18586970d16) (w 0x12d441487d7089a 0x177e205841300a6 0x239a4adc78b04d9 0x257644582bd05de))) (q (q (w 0x168a4afc5770b25 0x87c4744905920a 0x25164a2887b105a 0x6e23c6c78d120d) (w 0x1dfc13d851701ee 0x1d1a4b0c2430b6e 0x192449949638aca 0x41400485ff0f3a)) (q (w 0x24ce05e80f701de 0x236c461878305f5 0x24cc3c1c77f119a 0x25963a482db1187) (w 0x7124b3c5c10e22 0x2ec311895d122a 0x41c00380030c02 0x9fc04f81910372)))))) (q (q (q (q (q (w 0xbbc40289331122 0x6f407e89610592 0x25942b884c50486 0x24560de89670e22) (w 0x63641d879d0319 0x24524aec5130929 0x20ea48ac73f096a 0x714180816b053a)) (q (w 0x18042ff86230c92 0x12d42a1809f020e 0x6443bf82c90e7e 0x164a4b0c24304fe) (w 0x25960f2883709da 0x24544b0c0f512c1 0x245648080530e5e 0x1dfa4b3c3090671))) (q (q (w 0x15724b4c2c90796 0xf2c22f877f0b5a 0x17042b884c5078a 0x25a446143c58486) (w 0x1cbc0de8961078a 0xf160298901122a 0x12421e5c2d504d9 0x170428785b10aa2)) (q (w 0x105c2d145ad898a 0x1d042d687490b47 0x1e9c1388191032e 0x31c08285fb0f16) (w 0x154424748c385a6 0x16b4287807b0b62 0x1a922d6c5c1098a 0xbcc47349158c7e)))) (q (q (q (w 0x25a64a2896292c3 0x25a24b5c63f04d5 0x230c388873f0b82 0x104c20586689187) (w 0x2340e081c492d3 0x23630286271206 0x19b20e0c2251299 0x20c4481c4130816)) (q (w 0x22ac187830b11da 0x210c19e494d85aa 0x253416a84b50726 0x13840f888169087) (w 0x2340b9869b08ca 0x240c19f86a711da 0x104c205884312d2 0x253416a88ab096a))) (q (q (w 0x412046c2d51062 0x5ce47688710f1a 0x241c08387ef06e5 0x18fc30287c30602) (w 0xdce36c86d70c9e 0x19b41b7838d1055 0x240c1b988f30b4a 0x12d4187830b02e6)) (q (w 0x1e9c2d0417385aa 0x143419388730cba 0x25a448186af0caa 0x11921b7c41305aa) (w 0x197c15a8699037e 0xcf41f983530cce 0x7041b783930bbe 0x6540b98197096a))))) (q (q (q (q (w 0x17e40ee41bf811a 0x1b5c14287c30fd6 0x13f428985a503ca 0x88c2a7854d09da) (w 0xa16180830503d6 0x23cc22389310d01 0x191432687a70f86 0xe2c1c68393050a)) (q (w 0x13140b981bf104e 0x2340cb81950e82 0x15943a385c70382 0x12d4461874905aa) (w 0x14ac48082510e7e 0x187a0dfc3c500a6 0x10ec38841c18fb6 0xb5416982b58e92))) (q (q (w 0xad42b2808c86df 0x14ac1b788ab018e 0xf2449f408d8e7e 0xdce3a48741098a) (w 0x12543d384fd0b49 0xe4c14283c90c8a 0x209c2e3838b071a 0x12d40b984c50e8e)) (q (w 0xdcc12887410aca 0xdbc0c88193032a 0x101c480808d032e 0x6fc1e280530e7e) (w 0x5ce169857a811b 0x6fe2e382c10ff9 0x1f2a142c0f50f75 0x12ec444436f8b76)))) (q (q (q (w 0xf1635b810486e7 0x64405e8465838e 0x90c270c27b0efe 0x20640c8827e8a1b) (w 0x90c28682c91266 0xdcc3a1872f045e 0x17fc436827e8a1b 0xc1440c86490322)) (q (w 0x234029850c8af7 0x177e2dd887a8a1b 0x1ae43a384d90a69 0x197e16484330bbe) (w 0x188441286b5121d 0x1d22333c6490c96 0x199c18282d50cbe 0x197e1cc822f0e7e))) (q (q (w 0x1d0a219c4330609 0x14c48083730cbe 0x1d0a32fc08d0a1a 0x193c2194667811a) (w 0x10ce117844b0d2e 0x197c20386670732 0x234286805306e6 0x14361fa8446811b)) (q (w 0x112a09ac1350175 0x124a32fc1070ef2 0x1d82333c3cf0aae 0x256c32246818aca) (w 0x123c10d81b68d33 0x17fc44d469b8926 0xb5449c88408d4f 0x1ade369825c8d5f))))))) (q (q (q (q (q (q (w 0x1a94369c63f1029 0x14923b0c19711e2 0x21ec416878d843e 0x1fbe1b1836e8fb7) (w 0x1d3240bc4f706dd 0x3f433e47558eaa 0x1cc043408d811a 0x23740c64827846e)) (q (w 0x210607e83da9063 0x20c42c981fd1075 0x20c62dd857311ba 0x210e20b82db0fa1) (w 0x9b2436c37b0a4d 0xc9a439c0c705a6 0xc9e19e8337008e 0x9ba056c0ad0895))) (q (q (w 0x18ac2f288ed033a 0xda423b433d8c5e 0x112a056c0ad06d6 0x68c13d4369882a) (w 0xe0e1c18490882b 0x1b12444c59b091e 0xe6c225489b8f86 0x23c605e82809187)) (q (w 0xbf2487c5250b65 0x164217cc2f903c6 0xc7c33042fd89ca 0x21de01988768cc3) (w 0x1ef622387bd077d 0x1f2498c7890eed 0x13fc2d249338732 0x14cc446844c929b)))) (q (q (q (w 0x1f863f0847e92db 0x11aa38fc5630e3d 0x15c24b7c4e9030e 0x1ec2484971898a) (w 0x1044225407b891e 0x25d6176848c92e7 0xefa4bbc45d08d5 0x132c2b849798f12)) (q (w 0x4424bec5c112f7 0x11a202ec0b300ba 0x2322059c4c108ba 0x238c3bf48c9843e) (w 0x171c4bd48e38486 0x26061c5854a92ff 0x1ea4c1c03b0371 0x15c24c2c4c108ba))) (q (q (w 0xdc41ba49878982 0xdc63c485050636 0xdd61e1867b08ed 0x14ba4c4c3410809) (w 0x232443146d18da2 0x232640285b70b6a 0xf02330c04f0cc1 0x197419d498b8f12)) (q (w 0x263e34f85a0931b 0x231a15ec2bd1101 0x33c1e048818172 0x264e22e855c9323) (w 0xc124cac0a70201 0x103c2f5499785a6 0x19d633a867e8bd7 0x5524ccc5170b6d))))) (q (q (q (q (w 0x15b24cdc5b70442 0x1e40aa499d896e 0x267e0c0826280f3 0xce24d0c50f0b61) (w 0x10b403c493d927a 0x268e21785b680f3 0x269628a843d0b6d 0x269e35e87891321)) (q (w 0xc024d4c2d31209 0x8b418249ab8d32 0x26be3228774935b 0x11aa4d8c2d50b41) (w 0x13f424a49b389ca 0x26de31f83ca936b 0x4124dcc0df02a9 0x1e342da49bb809e))) (q (q (w 0x65c40e478d8b62 0x17660cb85d8903b 0x152a4afc4e512bd 0x117423649bd8422) (w 0x270611786ae937f 0x270e118839d0a65 0x98a4e2c22f0a65 0x211c18b858b004a)) (q (w 0x271e0c0846d08d6 0x1f924e4c7b50b49 0x16f44a249cb8582 0x273628c8546928b) (w 0xc024e7c411088d 0x6ac0ea49d1854e 0x27562e587e493a7 0x15cc27285bd0b21)))) (q (q (q (w 0x27662ad827c93af 0x9fa3d1c5bf0f45 0x131444949db8356 0x250e215894293bb) (w 0x1ec230dc61b0341 0xbac47d49df8302 0xcbc03887ce91f7 0x278610a85268f9f)) (q (w 0x278e0c0824504b5 0x27960d3823503ad 0x279e1a983e3067d 0x7e44f4c0270315) (w 0x16442a8846b08d2 0x7e62e384e50fca 0x4924f5c45d0f81 0x16fc3e441258526))) (q (q (w 0x129c25b876293db 0x27c640288b493df 0x1e2c4f9c0cf04d9 0x7fc14581e493eb) (w 0x73a4fbc5950b22 0x53a011c0230032 0x13cc2374125824a 0x27ae26189ea89e7)) (q (w 0x27e611083870a49 0x122a4fdc40f077d 0x19ec1e149fd8f4e 0x231a33dc31f052e) (w 0x7d401149ff816e 0x20a61cc88289403 0x280e0bf801903a9 0x214a46cc0c911b1)))))) (q (q (q (q (q (w 0x249408048538362 0x281e207859e940b 0x22922c3c5871029 0x143c45a4a09830e) (w 0x135c14e85969417 0x113429a891107d6 0x1f3a506c231073e 0x121c1e747cf80b2)) (q (w 0x17042b84a0f8aba 0x15c2509c4d11423 0xe642994a158b86 0x25760d3895c942f) (w 0xcc250cc0bd079d 0x28762488a1b8702 0x165250fc50f1111 0x17ac4fd4a218802))) (q (q (w 0x1b9e11986e68bd7 0xfda511c2db0601 0x17044b84a258696 0x287e2628a1e944f) (w 0x14a2424c8490609 0x151e2a3854f06f6 0x1662514c027062d 0xe9c2a74a2b89da)) (q (w 0x16f450543a789d6 0xbe24e802e9417 0x27923e7c0f30f9d 0x131c4ae49e5898e) (w 0x1fbe2b987ee92bb 0xdc2109c3450425 0x133c4e343718836 0x1fbe2dd87ee938f)))) (q (q (q (w 0xdc20fcc4cb03f1 0xd8409e4371871e 0x1c09a4a2d86ba 0x29448441358006) (w 0x272e20089ca9213 0x1fc2517c5bf1059 0x224a518c57507fa 0xd7c2cc4a3389a2)) (q (w 0x1e663cc8990946b 0x11ac51bc35d1451 0x28ee26885709473 0x9aa3cdc79b0201) (w 0xc7c23b4287850e 0x28f6067810288ef 0x28fe27682bf0b31 0x752520c0c3077d))) (q (q (w 0xf02521c05b0352 0x7a40bb4a45863e 0x105c2088756948f 0x1c4c207871c8eaf) (w 0x10741df471d8eae 0x16ec416475781ae 0x292e21383ce9493 0x9723dac7b50dfd)) (q (w 0x1a6417f4a4d8486 0x10642cf469985aa 0x53e0b1814e949f 0x1642528c5bf123d) (w 0x412529c68909e2 0xd2c2234a558192 0xe2c2a74a578896 0xf543774a598446))))) (q (q (q (q (w 0x1d0a52ec73b14b7 0x168a52fc7470b8e 0x18740cf45a385b6 0x18b43414a618bca) (w 0xefa341ca250c5b 0x1e4c13f40d581aa 0x6ac2618490944b 0x14a42a44a6388ba)) (q (w 0x25464a886d88a53 0x16922d1c2db0b46 0xd7451a4a65881e 0x75c00d81d086bb) (w 0x28d605387008037 0xb12533c87d0929 0x124a534c1df03c6 0x19b2535c1ad065e))) (q (q (w 0x213a536c40d0812 0xa0413e884f8346 0xa0442786ac94df 0x29c640285b8909f) (w 0xb4c13687d50ee9 0x1f56514846a8eeb 0x1242539c0350661 0x5c40e44a75897e)) (q (w 0x29e60cb826a94ef 0x9f253dc4df0fd5 0xcda4c1c27b1306 0x27a42344a7d863e) (w 0x34c1df49e988d6 0x1abe20786ae94ff 0x1b1a369c6d30d8d 0xf44198496b92d6)))) (q (q (q (w 0x2a0e18f898a9503 0x18c2542c24304f5 0x2062543c29f054a 0x65c40a481980a6) (w 0x1faa544c6c70c7e 0x1fca545c2a3055a 0x3641e04a8d8446 0x3243c24a8f864a)) (q (w 0x2a4e3d387969523 0x202607a8809079d 0x23c254ac0530391 0x2a242b648f18592) (w 0x2a6601f8332952f 0xc1a281c5030fd5 0x20044f9425384a6 0x33c4108a069003))) (q (q (w 0xe643da4821881e 0x1a7423b49f3881e 0x2a6e20b87b4940f 0xc1a424c64b1091) (w 0x1a143e64a9d92aa 0x208c37f4685819e 0xc0c3cb47cd863e 0x208e476862a8607)) (q (w 0x2a7e20985090b3d 0x1682550c5e51291 0x8bc29a4aa3859e 0x30c0668092954b) (w 0x14cc0f6852e954f 0x1b143e1885483db 0x2aa6185833690ab 0x2aae067802904dd))))))))) (q (q (q (q (q (q (q (q (w 0xc022f1c5e30c31 0x178c0cf4aad8592 0xb64167862e833f 0x11fa558c969155f) (w 0x1af2559c2810322 0x24c435e4ab59272 0xdac3f54ab78ada 0x2ae606c887086d7)) (q (w 0xc5a35dc6bb0ad9 0x6542f24abb803a 0x29462178a50957b 0x27255fc5bf10f5) (w 0x8140d0409d8162 0x272a560c1c50392 0x76c0d049cb8b96 0x71452381c69587))) (q (q (w 0x2b161188534948f 0x124a1dac0b50769 0x344574ac7836a 0x3400981c8915f) (w 0x2b2e121827e9593 0x2b360b682a504a9 0x2392567c5070b49 0x18aa568c4bf0a1e)) (q (w 0x952166c2cd05ae 0xf020b6c16d0562 0x143c53a42b181a6 0x65c23f4a7588ba) (w 0x185632b861495a7 0x28ba033c0670259 0x12fc2344ad58a3a 0x2b66069826c95af)))) (q (q (q (w 0xc0256dc4f10315 0x117456b412b8256 0x2b76168862e95af 0x232256fc4ff1389) (w 0x1ede12185bf0f6e 0x232607082f1109d 0xbc43dd85550b69 0xd442974ae181c2)) (q (w 0x2666179899895c7 0xbcc0f24ae5906e 0x2ba612282f495cf 0x37c03b812502a9) (w 0x37e26189be80ef 0x49614f82a50c5d 0x266a4dfc2f310f5 0x2bae474899b85e6))) (q (q (w 0x251e2de8ae5128d 0x105206fc18101bd 0xaec3d74415900a 0x8ec0f24ae58b7e) (w 0x3244ca4aed846a 0x1ac08e81e495df 0x2bc615d81410276 0x792579c1811075)) (q (w 0x10fa173c2ed05ce 0x10fe43d88b5070a 0x243a427c805109d 0x2b842aa81ab087a) (w 0x1eee17887bb0d42 0x276a487c8370b29 0x90c4ed4ae18496 0x2bde41b883a95eb))))) (q (q (q (q (w 0x2be62e583a108b5 0x21d6173887503c9 0x14c2559c2c91565 0xd2c19b45078a0e) (w 0x132450e849295f7 0x2bf641c8490943b 0x179257fc88d0a65 0x28041734b01819a)) (q (w 0x28ee2e68a3a9403 0x13fc3cb869f08fd 0x134411a801a8d3f 0x1ebe2dd87ae9607) (w 0x75a510c5c91441 0xe040f2823b14e6 0x1e4c3e0821f1072 0x9242ac82810992))) (q (q (w 0x13242b84b0584fe 0x2292584c5c9160f 0x144c2484b0b82fa 0x79443188fa961b) (w 0x17b62f6899091f7 0xbf257cc42d15f1 0xb0442e4b0f8b96 0x2c4627881e490bb)) (q (w 0x278c45388a503c9 0x7540ec820f106e 0x98c4df883693c7 0x2c4e441846a937f) (w 0x222c1314b1588da 0x26fc17a4b17816a 0x1ae24dfc2630572 0x1fbc40b4b198c9e)))) (q (q (q (w 0x168427e8490902f 0x278e0c089e29637 0x11b423580251105 0x9140bc81e49107) (w 0x222c58ec25d04c6 0x2c8618c8990963f 0xc1253dc4dd14f5 0x1a9c0824b199632)) (q (w 0x27b2353c04f0462 0x89c18249ed8ae6 0x148629085b89647 0x20ca590c7891641) (w 0x15cc3e44b25862e 0x2ca6331833a964f 0x17ea474c96111d1 0x146c51749619506))) (q (q (w 0x2cae1f284049507 0x15dc0f2887d1619 0x19d45224b2d8aa2 0x141e11385068ceb) (w 0x2c12597c0470205 0x27e42dc4b318356 0x6ac50e49f982aa 0x29be1738a6e9667)) (q (w 0x276c14085ab0f25 0x263c23c47938356 0x263e264879288f3 0x44259ac20f0375) (w 0x130c4e946df8dbe 0xc7c4c5898c966f 0x2ce643882cc931b 0x1eee42781df0f75)))))) (q (q (q (q (q (w 0x213e02782311539 0xc0259dc2ed0505 0xbc4246495592aa 0x26d618c89b4891b) (w 0x79259ec2310609 0x2b7259fc2390466 0xbcc45a4add8596 0x10045724b418a3a)) (q (w 0x253616d894c95cb 0x13c41fe8805087d 0x1eea5a1c7cb0b2a 0x223422547bb81c2) (w 0xe1c03f488d8a5e 0x21fa03fc51f070a 0xe1443d405180a2 0x1a6a43fc5730b66))) (q (q (w 0x86c3c04a1b9436 0x285a5a2c5270662 0x24413f4b478d6a 0x1e025a5c1b91693) (w 0xa025a6c3190322 0x2b6c2364b4f8436 0xec2494adb88d2 0x2d4628e84908077)) (q (w 0x19257ecafd0925 0x18cc12a40658062 0x2d4e145827a8c67 0x2d460f2887d16a1) (w 0x7925aac3fd0b29 0x145c4f84b5785d6 0x15125acc2bb0586 0x14dc4f845198a32)))) (q (q (q (w 0x117451c80b28a6f 0x6444da45458996 0x14de2768536936b 0x2b9a1f3c3e7076d) (w 0xc7c40e4a3985d6 0x2b9e20087d2903b 0x11a4235835d1451 0x13942e388670aa2)) (q (w 0x12fc4bb4b5b8996 0x27c428e82ba92ef 0x149445a4b5d8586 0x64c0e086ce96bf) (w 0x15dc58841c185a2 0x2d0e2b98b429623 0x100e27784030b21 0x286a5b0c0450209))) (q (q (w 0xd643444b638006 0x165458885988d13 0x21fc5af45998576 0x2d7e14582c49623) (w 0x542344c6890b21 0x147c3c08b45007a 0x2cee0d88b3a82a3 0xb9c0d8815110a5)) (q (w 0x100c2ca8a530576 0x2d120a8c4c10802 0x214c141851f01e2 0x2d1626081b105da) (w 0xc56dc31715b5 0x2a760298a9c96cb 0xe3c1b8850510b5 0x2d9e113812490b7))))) (q (q (q (q (w 0x38445a84830d41 0x27d42fd4b6985e2 0x2b2431287a096d7 0x10042cc4625801a) (w 0x16642aa8b448b33 0x186c166415182a2 0x140428142cd85ae 0xa9401482cc85af)) (q (w 0xc1c18286cf0392 0x5c4117864f0c4e 0x1f1c18342cd895e 0x186e12189fe8a07) (w 0xe9a3e3c5bf1285 0x10ec4a243a78b96 0x23ee44588fa9287 0x14da4a2c5bd16b1))) (q (q (w 0x90c57445378a82 0x1de00380768a83 0x1fb203fc51b00fd 0x127c23b49ff8582) (w 0x1de1a2807688ef 0x27da49dc0531275 0x28f2564c87b15aa 0x13c41b74a3d80a6)) (q (w 0x260c41888dd100a 0x20c612185bb1196 0x2d2a175c2eb12c9 0x63405d81df000e) (w 0x636121879d04ba 0x1242465c0fd1079 0x64423586b5110a 0x41c2f3816b0c02)))) (q (q (q (w 0x14c260845d1276 0x1bda442c22f0976 0x1d8a49dc6f513e6 0x11c24c1c4bb0956) (w 0x13c0834ae9862e 0x1b9c2288154968b 0x124443b803d043e 0x69c0398a1d0f02)) (q (w 0x14c2373c16308ba 0x230443a4a1d83e2 0x10bc4a3487585ce 0x2d041758a0a9183) (w 0x1f2a175c5bd0ae6 0x2af4092436386c6 0x235a0e0c1c10d9e 0xbcc29046cf8572))) (q (q (w 0x146c4444521887a 0x116a444c45d0982 0xc7c2f648d782ba 0x8442a64abd832e) (w 0x1314227845113ee 0x17244d08a0b0a1e 0x2aac082444f8ae6 0x1914324878b0bfe)) (q (w 0x75c1248b3e8a9b 0x89c3184aab84f6 0x20145054b4b8456 0x26d42d24b599296) (w 0x1e2420783bd0da6 0xc5a369c6bd0f4e 0xb242d249b586aa 0x12542ac84fd0506))))))) (q (q (q (q (q (q (w 0xefc18c80bd0926 0x103c3c487a7077a 0x8361068a60877b 0x243641b890d03c9) (w 0x9ec2ac824916a1 0x1cb2530c1ab100a 0x2dbe39f8b6d8ad2 0x6825b8c0c30f35)) (q (w 0x15140fc41a18052 0xc644b3454589ca 0x1c04528815092cf 0x1cbc39e85c90e22) (w 0x1514442874282a3 0x1bbc391874516de 0x221657f844a8a8b 0x41a57fc7790201))) (q (q (w 0x249602984bd124a 0x15125b7c5630e59 0x1c7e2a2871f124a 0x1baa5b9c4bd0ad9) (w 0x6c40f246eb8ac6 0x151438f86ea96eb 0xc045b383048a8b 0xd1a38fcaaf0dd7)) (q (w 0x2d9e1fc83ff87fe 0x2c160d5898f1609 0x1324599803d0f81 0x2dde10881e49667) (w 0x14ba5bccb090e89 0x2ca43004b7b872a 0x15145bc883c9653 0x20f61158aae8a8b)))) (q (q (q (w 0x1c022a2cb6f0a89 0x5ec4e94b798802 0x254e150895296fb 0x20f6180883d060d) (w 0x293c19f84db16f5 0x27ee3c489fa949f 0x15cc2df842f1591 0x20f40ed81249593)) (q (w 0x20f62f2871f8e3e 0xc1a4bcc0cf12f1 0x7a6152825503d2 0x20024bcc40f12f1) (w 0x154458d480185a6 0x94e12981c89637 0x28c05480451079 0x2dee2b18744808b))) (q (q (w 0x11438f8b010209 0x28c05486450bf6 0x29560298a54808b 0x28c05480cd1079) (w 0x11c1908784907b 0x1a408d80088643 0x1cb208dc13b0282 0x21544ce4b0196f6)) (q (w 0x2d860668b6090ab 0x15c2190c0cd0641 0x19e2582c4c9160a 0x2a345554679881e) (w 0x21bc02186e103ae 0x19142fd868b020a 0x1cf41de80bd081e 0x2c240d58b0514be))))) (q (q (q (q (w 0x16041dc872f0ae2 0x94a1decb010992 0x180430186230c9a 0x14c25d886f820a) (w 0x193c41e4a8d845e 0x103c1cc844b0d2e 0x2b02022c04513f6 0x18643108171096a)) (q (w 0x5442ed86490e7e 0xee406480cd107a 0x28c05480a708e6 0x21bc39180530e86) (w 0x1c8c11780530976 0x1d0c39180450e86 0x1144ee8b00808b 0x1161de85451602))) (q (q (w 0x103c410852d0d5d 0x1b9c58d868882a3 0x101c578845b034e 0x59c3ab83bf0e22) (w 0x18fc370881b0db2 0xb541e586a70c7a 0x1d0c06783b90992 0x70439f43bd8b92)) (q (w 0x18ec34c84c10c46 0x1c8c1e5822f0ae2 0x1cf42e48b79077a 0x28c0548b01013e) (w 0x29c3808045019e 0x33c2f587430a8a 0x2d541a34045808a 0x2c044ee80448383)))) (q (q (q (w 0x25e43458150808b 0xc04167894882a3 0x11439643bd860e 0x4860908346808b) (w 0x94a1e5c9450ff9 0x2922129c64f0c4e 0x702296c51b087a 0x2d0429682bb0fde)) (q (w 0x1d0a0e0c5bb0ae6 0x113e39e844f151a 0x201416684ed0e85 0x1cfc4e7843f0d2e) (w 0x16545a183eb07fa 0x113c2218b5d06de 0xee41328b070e46 0x3242dd857308e6))) (q (q (w 0x29c38081c10e22 0x2dec02287490a8a 0x2b9c14e8800859b 0x113e3398710887f) (w 0x4143c383350895 0x18f4301881b0f86 0x10fc39e8411089e 0x1c4406482cd0e5e)) (q (w 0x1143a487010382 0x1165bd8545014e 0x35443841c18e5a 0xb360ad8af081ab) (w 0x295c22585f91255 0x12ec00a8624866b 0xe641178502887f 0x36606c83be889f)))))) (q (q (q (q (q (w 0x1b720e0c1c10ddd 0x2b82296c22f0462 0x1cc434a454581ba 0x189603880828c33) (w 0x70439e83d71601 0x5d600881748c77 0x2aa234ac0a70f35 0x1e2c33946998726)) (q (w 0x15cc17989f68d4f 0x64405e867a8d5f 0x219a33dc27b04fa 0x2ca408346dd8aa2) (w 0x18ce31981068dcf 0x17623abc2a7014e 0x10844d045d9863e 0x1e6e0cb82968f0f))) (q (q (w 0x41221ec43d1331 0x2006067805316d6 0x1a741e1870f052d 0x792387c31f0f12) (w 0x15dc5858aed139a 0x208626684e50aa2 0x2a0a3abc1710ead 0x2c8424a483d8856)) (q (w 0x22ac08281910bf6 0x28fc486486f819e 0x252620e8a909257 0x273606488ad15dd) (w 0xdd627e840706e9 0x29e24e7c4ab1579 0x13f41648ad3122a 0x16442778346922b)))) (q (q (q (w 0x269421e8b5693f7 0x26961f9844c887b 0x8941824a3f8726 0x26be35389ae844b) (w 0x1a2a112c2d90449 0x8dc0f24a798d4e 0x8bc25c8910846f 0x2a363f985b29507)) (q (w 0xc1c180822b15b9 0xe5e1cb89a49523 0x3461df80d101a9 0x23e206ac62d07ed) (w 0x1242f7462d8092 0x23e63d389368bdf 0xc1a1e0caa70781 0x111a155c2ab0452))) (q (q (w 0x23d249bc40907de 0x23d6225844707de 0x15b2172c2e50b49 0xb4459149a5956a) (w 0x19a4554ca9112a6 0x18c26189e29557 0x34e0698ab893c7 0x244255ac9531521)) (q (w 0x1abc2db4a5994b2 0x226e44d856c8d5f 0x1542fa82b10bb5 0x2a3c19b833b001e) (w 0x33c4ca400f863e 0x2a4051809280ab 0xafc20a88368563 0x70437a43378486))))) (q (q (q (q (w 0x176e18f8886882b 0x281a2fac09f1249 0x2a9c32c488789fe 0x281e4848952932b) (w 0x2ad2547c41d1271 0x11fa55cc1011212 0x99e34e898b04ce 0x27d219bc33715e5)) (q (w 0x22dc2f249f585aa 0x6ac54248b79212 0x2af649885fa950b 0x1a5c27e864f1519) (w 0x2a362088973110a 0x2b0627e84071109 0x178a53cca7912e5 0xc1c16781a1054a))) (q (q (w 0x5c418281c90386 0x5c632782250c4e 0xe6411784630f41 0x68635a86630c46) (w 0x14920e1c7b30895 0x263c2b842a58702 0x8bc29844638992 0x7f429b84f68a4b)) (q (w 0x20ec1b787ef08ce 0x2392233c57111ba 0x2f446d44f78a22 0x178e16d85a48a6f) (w 0x1fa2311c4bb142d 0xfc0db46639262 0x15823d9c491091e 0xbf43a147e9961e)))) (q (q (q (w 0xf72258c4b1096e 0x21ec3a448e58ad6 0x2a624c7c2c905b6 0x90c41b82831676) (w 0xf3c2b1872d0b2a 0x1d2416a872f01ea 0xb244c7887b0e22 0x165243dc4b10d76)) (q (w 0x23941d8887b053a 0x21ee1fc8575068a 0x135c27e852f0e85 0x1cb42c886af128e) (w 0x15b436186b50ac6 0x116c1c585750962 0x1abe1fc887b02c2 0x135c55289e30e45))) (q (q (w 0x1d0431d85910d12 0xd142958887075e 0x110c1fc85750686 0x1ad435e83d30e76) (w 0x1a263a4838b0d86 0x1abc34487e90e85 0x12c42b6816108b6 0x1a262ba83f910f6)) (q (w 0x2b544d08a531219 0x29142b187410e5a 0x1c4418a80d70e92 0x15b435e87890d12) (w 0x15d41fc84b10686 0x1a2643d83d30e76 0x1aea357c7b716dd 0x12c416d8595053a)))))))) (q (q (q (q (q (q (q (w 0x86441b44b18e92 0x5845b780e10b2a 0x1cbc35784b10e22 0xfe42ba887b0d12) (w 0xfe610f82f68433 0x125a027c04f0dc1 0xd1a258c45d16ea 0x14142d246898752)) (q (w 0x128c53e45a58826 0x146c194848e8d5f 0x41400681008a37 0x67419285ec801b) (w 0x241c0068092864b 0x1914324878b0bfe 0x1fa62138abe8f6f 0x21ee22e84c1091d))) (q (q (w 0xfe568803f14e9 0xcfa472c4c71659 0xac23e490d87da 0xa601781050052) (w 0x862015c20504d5 0x1aa4271402f8846 0x16ec58342058c62 0x19bc08585dc84d7)) (q (w 0x230c108821d0716 0x1a2c17d807d0f4a 0x1e0c4fe867b01ca 0x1b3c39e87490e3a) (w 0x1d041dc83d71062 0x50e39f82430286 0x19bc47586cb1115 0x1fdc0b2825f04ba)))) (q (q (q (w 0x230c28686e10e02 0x104433d870f0d16 0x87639f824304a2 0x8741c5c3d70e79) (w 0x50e3a081430e8e 0x9fc40281091121 0x1cfa10ec24304f6 0x13f426c847d930a)) (q (w 0x1c8c25d89c5154a 0x1ad449887410356 0xe64225868b0d22 0x17042dd87430e8e) (w 0x201446f44d98822 0x6c424187a51122 0x25ca271c243036a 0x10441cc89310d16))) (q (q (w 0x134426581428bbb 0x138c3a085dd0e86 0x1c4410e84d90ae2 0xf5c39e8243091a) (w 0x14dc1e1421d84e6 0x1b54286881f0fee 0x9444fe848b0d16 0x50a1e1c31f081e)) (q (w 0xf0c3a3897f1466 0x1d2413983d70e7a 0x24aa0a1c741043a 0x14341f5874714be) (w 0x1fdc498868b088e 0x1c4407089750a86 0x1d044f987430286 0x1d24207824304a2))))) (q (q (q (q (w 0x87413983d70e7a 0x150c0da87a48287 0xf0e12180e104fe 0x39406e800b0011) (w 0x1fdc33688db01a2 0x1f0c223850d07da 0x1b5c1c68393103e 0x1d1c245807d0daa)) (q (w 0x1cf4207825113ba 0x874139874907ae 0x3460a183c30e22 0x1c4410e807d0e91) (w 0x1d0c1cc81430786 0x1f61eb873d01a2 0x142068c4c108d9 0x201c13a4051904a))) (q (q (w 0x50e3a4807d0e5a 0x3940868b7d0011 0x1324582854514c2 0x217a10ec3d50e92) (w 0x1c421e1c74700fa 0x1d1c2b98b69151a 0x15bc3918567045e 0x87439184bb0286)) (q (w 0xf5c52e873d0732 0x3f43a48a270e86 0x24cc0a1c07d0e5a 0x289210ec0e10e22) (w 0x77c0d88643043e 0x13f40b8847c8917 0x12ec22588850d2e 0x2cc4391822f0732)))) (q (q (q (w 0x1cb413283b9081e 0x50c2cd847300fa 0x50e1c58273043a 0x50c3a189dd0785) (w 0x5c615485a28287 0x1f4396897f0fc5 0x1f439685670e8e 0xaa64be8748843b)) (q (w 0x188a1e1c5a30e21 0x1a2a26cc4a50fc2 0x25cc20884e39262 0x16cc2dd82748a1b) (w 0xc7c11784d909fa 0x204229bc9f30e92 0x5ec0ec856503ee 0x15bc004874700c2))) (q (q (w 0x1eec46481a90b76 0x156412585370e46 0x1c4424682f10aaa 0x1f439681910a1a) (w 0x29744f987490732 0x1d0c07e81430e82 0x1f61eb873d043a 0x1f4350850d0e21)) (q (w 0x29744f987490732 0x8743a181430e82 0x1f61eb873d01fa 0x2f40bdc31f0c71) (w 0x1d0c0a187410822 0x1c44074873b043a 0x1f61c5807d01c2 0xbbc4f883750bbd)))))) (q (q (q (q (q (w 0x27343808ae503be 0x127c2e185650e8e 0x50e03e86ef063e 0x50c3888a5112c5) (w 0x1cb423389628287 0x50e2e1873f0286 0xbc43e4855504f9 0x50c05e80c90e22)) (q (w 0x50e2e1807d0dde 0x1f412881c104e9 0x224404880fa843b 0x16cc2db8863085e) (w 0x238c13d81b10906 0x170c2b882430efe 0xdd6117857a81f7 0x289c3a180fb0592))) (q (q (w 0x12d410e872d0486 0x14c03e86ef0772 0x50c3a08b070e46 0x1cfc03e86ef0b86) (w 0x3ee1dc807d07b6 0x13820a1c07d107d 0x1d0c117857b0592 0x1d5c39682430e56)) (q (w 0x12d403e86ef00a6 0x222c35b884a843b 0x90c471827b0362 0xb241ba8742891b) (w 0x2db4121848d0e56 0x1bbc029821d0e02 0x12d40a1873d00fa 0x10643bb421d8e7e)))) (q (q (q (w 0x3ac3be800886eb 0x9ec13f82e701e2 0xeac413448d8486 0x1ec441d81371116) (w 0x8b40b587430dc2 0x14c2f981c5045e 0x6440ae807d0dde 0xa5c3528627091a)) (q (w 0x4de25a848d0322 0x41c05e809f0a85 0x1674180415d820a 0x1a74387864d08ee) (w 0xa740ae85fb0c06 0x1cb41218137031a 0xc7c4a487110ad2 0x6f4029821d0e82))) (q (q (w 0x1d2403e86ef0e7e 0x4de0a1873d01f6 0x6360d1883712c5 0x1ec40c68a0104f5) (w 0x876121879d02fe 0x9fc0bc818d1075 0x220c6c24314de 0x8740c680f101d6)) (q (w 0x1d1c5848740831b 0x1c4420e86770f9a 0x1cf451d8743031a 0x1cfc09b87230286) (w 0x274a07dc0fb0e92 0x8ec17341378992 0x3ec5b641438036 0x7441a40fb8e7e))))) (q (q (q (q (w 0xd041aa8528831b 0x290c0308008843b 0xa5e2a281ab03aa 0x11de05389610201) (w 0xd1a246c08d0e49 0x143621b84e18862 0x25da294c5bb1621 0xd3c57d453789ca)) (q (w 0x15be2138a2e869f 0x219a237c4ef08dd 0x11fa2bdc5730b7a 0xcca0cec19d0646) (w 0x23c44c5433386ee 0x285a1bbc7a70f2e 0xb742d0447f9632 0x167627f884285bb))) (q (q (w 0xc1a2dbc5790f19 0x20bc13645dd8462 0x123c10d85268c47 0x2b0c0bb46398926) (w 0x175c2f286110c3a 0xb400980cf0186 0x17cc0e48107020a 0x4e11784bb00a6)) (q (w 0x2ad22f9c0e50011 0x72230ec0c1116e 0xfc422641c9878a 0xca427b43c58726) (w 0x7cc0fe85468c87 0xdf404041f383be 0x139c234437d8116 0x12ec23f45478996)))) (q (q (q (w 0x10440bd466f845e 0x1aa60ef85268d43 0xb6023802d0209 0x161201dc03b0d35) (w 0x2a52159c2b309be 0xd2418844df897a 0x34622e80d08623 0xd2622e838310f5)) (q (w 0x16da181c2d50605 0x24e43224383868a 0xe6c4508b448b6f 0x122c41c8a248d97) (w 0x8c4330448b879a 0x11b41af818c8cc3 0x1ea0c6c18308d6 0x103c34246cf9132))) (q (q (w 0x1b5e57f844c8d0b 0x21c2387c0f5079d 0x113238ec04b008e 0x105c2f147259136) (w 0x156c13b83ce8bc7 0x145421b891c84ef 0x190e25f86428a2b 0x1aea3bec0570c49)) (q (w 0x130c535478385a6 0x3cc0aa47bb88ba 0x92c077827e8f93 0x1f8620b89048497) (w 0xcd2408c9b70d8d 0x87c416482f9206 0x20c62b985b513ee 0x26b21b4c38d06d1))))))) (q (q (q (q (q (q (w 0xa4c5bb483585aa 0x212e1e485b8907f 0x214044816500dd 0x218e10f852680df) (w 0x235405781870f61 0x11742618b0a90f7 0x841b08316910b 0x76429d84708043)) (q (w 0x277c2668019004a 0x2d4c576489b82fe 0x604579824303a2 0x236439d48a1899a) (w 0xb244a885a09193 0x6a400480910efe 0x277c27e889b1142 0x226e3a48af3053a))) (q (q (w 0xc4450c0910011 0x68c40181cf0046 0x226c291821f042a 0x220a011c9df0302) (w 0x277c011845d0986 0xc400440238302 0x2bd2401c0910032 0x2dda2f9c5450be6)) (q (w 0x1d0a44dc28b03ea 0x126425081d1046a 0x60441b81a30ada 0x298c3a0886515e6) (w 0x2192011c59b0046 0x15840118749066e 0x4dc59b89008047 0x8a09bc17f00be)))) (q (q (q (w 0x8e57a80bd124e 0x6ac2648a030f61 0x13c011433782fe 0xcdc3a280b70dde) (w 0x96a09bc1370d7e 0x1afe1218b3f0516 0x132402180230e89 0x2a1435f81d1039e)) (q (w 0x8e2f986ef0356 0x20ea032c065039d 0x2a1401180651136 0x4dc2f98af50356) (w 0x19607d873a8047 0x2c74048800901ee 0x8c0c0817f15ea 0x2404542889b0422))) (q (q (w 0x276a011c0230302 0x31459c413781ea 0x61c58a40c5817e 0x87c14145f388ba) (w 0x214e0d888530d7f 0x2356121828b04b9 0x25446a80990efd 0x2660778330812b)) (q (w 0xa5452680910efd 0x117404a855d051e 0xabc38040958486 0x6c42f981e491ab) (w 0x2d222f9c095000a 0x98246cc5f30486 0x7fe0c3846b03fe 0x214a46fc55f0e89))))) (q (q (q (q (w 0x23640ff81e50132 0x17cc24984910702 0x90c22e8007012a 0x62444188c6812b) (w 0x6d440784928133 0x254004824308ba 0x256121845d0132 0x14c25e893d16e5)) (q (w 0x7fe1978ac68133 0x11ba2f9c3b110a1 0x1d0a237c3470626 0x11ba407c095097e) (w 0x92c004446f8312 0x214e1178a9c90a3 0xc42428c61b10a1 0x5c0f781770c2a))) (q (q (w 0x199417f84df126a 0x1b1c362864f0c4e 0xb2411780990ada 0x90c12880ef0506) (w 0xf84237886482ef 0xe541c786530c52 0x1b1433289350622 0x117423080990ada)) (q (w 0x1d140bb80090016 0x203c42887230dde 0x1264230832f0652 0x121418c84c30982) (w 0xf0432c4177812a 0x137c49a80170622 0x1b1431387890cca 0x2642b686c70d7a)))) (q (q (q (w 0x1cec18c86ef045e 0x186c338827e83df 0x1184391874503de 0x130c26084990486) (w 0x5de0bb8095090a 0x53e08f8423029d 0x25425f81770e85 0x61c15f826082ef)) (q (w 0x12c40d886be83df 0xf060bb824303ca 0xf8647f879114a9 0x22f2242c18709e5) (w 0x3dc45e44b181ca 0x186c258800889bf 0x1ab446d44b18486 0x12c2279c2431122))) (q (q (w 0x2e40044615815e 0x185446d46298162 0x186c33884b110f6 0x130443287448c2b) (w 0x13043a24653812a 0x6c457b46bf812a 0x147c41b825a901f 0x624237880f092e)) (q (w 0x11742f980f70012 0x203e32981770486 0x11843a180130e75 0x1b1c313860504a2) (w 0x4e39186ef0ada 0x126423984b1101e 0x1afc04a84c3097e 0x3bc06e80128963)))))) (q (q (q (q (q (w 0x12fc24c84730962 0x4e35f80950986 0xd1c15f835d0909 0x15dc22984250782) (w 0xecc2ae83cf07be 0x4c30a83dd0be6 0x194c04a84c102ee 0xa0a1aec45d0486)) (q (w 0x240da849710c6 0x18541ee85f308de 0x12fc26081770026 0x11741218653012a) (w 0x14943b643c186ba 0x11542cb44858b42 0x121439144b18b26 0x20dc16484b109ae))) (q (q (w 0x13f4241851f0506 0x1e9c1e785530486 0x15b436186b50d7a 0x18541ee83c1084a) (w 0x12fc26086530026 0x254261849902ee 0xe8c04240138d7e 0x1adc004428380ea)) (q (w 0x125c0d881b5106e 0x90c32981770026 0x18541ef835d08ba 0x7ba009c0950982) (w 0x1f7c402846f0176 0xf7c3f4883d0b7e 0x17cc1ae80130ae6 0x1304329861507ba)))) (q (q (q (w 0x4e22e8243012a 0x2561b283610165 0x2ee41c81e30afd 0x5de3168b6110e1) (w 0x139456b8a370a6d 0x12440d3888a8363 0x604441899f058e 0xd220f7c4c708ba)) (q (w 0x12fc27b42c78982 0xd762dd84668693 0x176a1b0c3a30d11 0x56c43a43658956) (w 0x109625188868783 0x263210ec35f0439 0x56c08d44678946 0xd2e1a586828237))) (q (q (w 0x682015c2e10055 0x127401441a1896a 0xb862568a4e8053 0x1524248820f0f65) (w 0x17142bc878688df 0xfec21188d68907 0x108e40288e687f7 0x117406f81811625)) (q (w 0x7429d81d8890b 0x60424281ef08d6 0x23120f7c45d01be 0xb8c4e4449783be) (w 0xb040a042e3882e 0xcb41a441418802 0xcb622e8547068e 0xd2616a89511361))))) (q (q (q (q (w 0x6240c089b508dd 0x12fc56b897708ba 0x127638e862a88df 0x5541c4821f0a45) (w 0x502258c0f30656 0x3b4004862900d2 0xc4419c416782ce 0xb5433a43118676)) (q (w 0x13de11888448677 0x1d82291c4b514ed 0x12944684525894a 0x181434b88f88a77) (w 0xc59245498bf6 0x117431c869b0682 0x176e198869a8aff 0x185647d8187162d))) (q (q (w 0x194e2e0850f0d9d 0x10d62bc84350b69 0x1532341c0530ef5 0x259c068454d819e) (w 0x2a540c8816b0f02 0x14c4128621038e 0x8de11e8236838f 0x20d211ec2db0fc1)) (q (w 0x23e2310c6d90c9e 0x1a26322864d0f86 0x19ae15783f50cd5 0x1afe53988770d35) (w 0xc020c2c6210309 0x71c359462185aa 0xe644c284fd138a 0x27aa0e3c4bb045e)))) (q (q (q (w 0x20aa231c463079a 0x112a18dc38d0636 0xcc0dd46cf871a 0x1d860658b2e8377) (w 0xd6c1d6837900ed 0x1c402b80890102 0x112c0f5836a80ef 0x82c47982df14ae)) (q (w 0x1e9c3e18a230bc6 0x1b1c35e86c50c9e 0x862105c2db1232 0x10ac1a342198842) (w 0x117425f896e85bf 0xe8c109808886b7 0xdae3e288588427 0xb1a1bcc4310705))) (q (q (w 0x3bc00442c78a1e 0x1cb2215c0f701df 0xc414045e3946a 0x2594396477b8066) (w 0x1f161fa87008f0f 0x1f7e29381df13d1 0x221447281b105f9 0x11ac0c489e88fc3)) (q (w 0xd0441984f9062e 0x123c0ef81b30662 0x6ce22e87b30922 0xef2198c4c10909) (w 0x217a092c225024a 0x1f437743bd8026 0xef61de874689f3 0xeb2407cb331609)))))))))) (q (q (q (q (q (w 0x118c245483386f6 0x11740d589eb101e 0x71c37744638982 0x1cbc3a184630e46) (w 0xef44bf872f00fa 0xc4c1a344638e5e 0x118e23183668627 0x1cba245c3811501)) (q (w 0x70439d43bd877a 0x4c23183bd00fa 0xf3440741c18e5e 0x9ec1dec5590f82) (w 0x15c40d587930b56 0xef414044638992 0xef626481ab04f6 0x1cf43a488430e21))) (q (q (w 0x2024215801b0446 0xe1427e81ab07a2 0x1f042ac89db10c6 0x118c1de821f1072) (w 0x172413a47938992 0x8c39684c90ae2 0x2c72011c79307b6 0x1cc40f2818f0516)) (q (w 0xc400480eb0122 0x8c00d81d103ae 0x1f042ac89db0356 0x118c1de821f1072) (w 0x1ce2011c4c90382 0x75c0048619003e 0x384085810d01ca 0x276c01182970a8a)))) (q (q (q (w 0x21b41c387c10ab2 0x118c10f88631072 0x7e1de84c90356 0x1ffc51283cd00c9) (w 0x13240e081ab003e 0x8e4b4871e803f 0x5da00fc01f0e5d 0xab431840919482)) (q (w 0x42e27c872e81cb 0x704086c3d100c9 0x159439341778e5e 0xab62b4874c852f) (w 0x14c12981a11091 0x94e257822f0732 0x41a00fc01f0e45 0x684396860104a6))) (q (q (w 0x94e0298749011a 0x1f72231c08d0e59 0x16ec2b986b916ba 0x9d431386910e02) (w 0x1cb429181a10eae 0x8bc1cc805304a6 0x7041b9873f011a 0x7c1dc87430e5e)) (q (w 0x1f41ed401f94b6 0x7e0bb872f003e 0x7c0bbc1770e79 0x287c2878898803f) (w 0x94e4b8801e8343 0x7fc29f801b0011 0x5dc00f84c500f6 0x7fe397824b04a6))))) (q (q (q (q (w 0x90c19b84df0011 0x92e39781ab0496 0x4de09b855903fd 0x5dc0e0808d10bd) (w 0x1cbc27c81c1052e 0x1cb4125806483ff 0x22125c72f0382 0x3ac07883bd0286)) (q (w 0x17042628b310e26 0x1cbc0d5801f04a6 0x50c09b87108287 0x5dc0d5824b02e2) (w 0x171c3a381ff0e5e 0x1d1a09bc01f04a6 0x19f40bb41438b8e 0x5de03e872e82e3))) (q (q (w 0x4de09b83b902e2 0x1a020b8c6290e01 0x4dc29587730382 0x7e00f82530b82) (w 0x149c34d834116c9 0x11aa09bc45d1072 0x63419841ab8a72 0x140a0c6c4c908ba)) (q (w 0x7bc0c641c18462 0x1cb426485810cee 0xe640e141ef8ace 0x1cf452e840f003e) (w 0x9ac1eb87430e92 0x7bc377874713ba 0x7be3d389b08387 0x10c42f982910bbd)))) (q (q (q (w 0x15dc126899283ff 0x9362b287148497 0x26a2129c38b0ddd 0x147c09b426b882e) (w 0x130400f82651112 0xa5e33e8252826f 0x29e438086150e21 0x8bc1cc851d0cd6)) (q (w 0x160422187430ba2 0x261400f81c30e46 0x1df2198c98704a6 0x1b84388833782be) (w 0x2cc0c283150042 0x289c29c853d0e92 0x26144c38a1b0662 0x1c8c39f845d0982))) (q (q (w 0x7c13285670e5a 0x61614b82530386 0x297214bc37f01a1 0x29e20c2c565030a) (w 0x296c0c243318732 0x13044038746830b 0x1bda1b9c73f030a 0xb54337437f8cde)) (q (w 0x261c2e3837e8717 0x1bcc37d898509fa 0x6140e182530dd2 0x7c1b9874905aa) (w 0x6ff 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918587497101152796676),(6,153933305790469),(7,56831149707677812535844767440579002384),(9,127008962437301),(13,1044931881915957381),(15,16711999542),(16,1613965),(17,96718751551125146785382453),(20,108209191577182775023968263),(21,1396185707164606511),(22,153934245339143),(23,9445872500154771431545),(29,70126220951332925597876375),(31,1148550411634647175),(34,76473081297118850762317849),(39,9663881225),(40,15532667470152347230225),(42,10330568524685056909337),(46,5903665252851260727429),(50,136904500232375),(51,47193029724323313617874886896212115460),(55,4219246330294658315468693994274948),(59,4868332955212640489415878787604615),(60,68009715161149554038136982),(61,9187550532977523703905),(62,16711606425),(63,72241841050081336164081814),(70,8412530502476195242009),(72,983027764680769056538171252761),(73,224851335888900),(74,1121523316177870989),(76,544974042382540825),(77,100067639189659),(78,63475284052849770200481939),(86,13209454081026391023695),(89,1121526065091354820),(93,76776087835077566113988807),(98,2324487928715115945988),(104,1121523316177797284),(105,1787976884513071108),(106,4575211414528572620828),(108,1540282755446136839),(109,84122774044702),(111,1040457421158785193),(114,1842040971165384750),(118,968373436358566035),(119,968374535333134468),(125,136904499978327),(133,16710549528),(134,136904500322487),(141,66497856770734981748236422),(144,75566055071188231870718099),(146,1819630179841384489),(147,544759509646406076895413289100),(149,1441203012210237461),(154,995384038536683655),(155,5132066196407804497637959884243112),(159,7564052382712138514580),(160,76472859940697968619978892),(161,141303956250748),(167,68010157743385838343037070),(168,4685981954812271845401),(174,10331000939525630533640),(179,626465669888670932639407022214),(182,11363433064927097757716),(184,99515802632220),(185,247718872306884616),(186,10773348923201055662093),(187,16711360566),(189,4169428084752600719382),(194,136904700829720),(198,76171514195261264894533801),(206,13208364209916567019527),(207,30829748429675369062522886),(208,9445881520549642690750),(213,77682376317371322138902692),(216,1139543212379906269),(217,5111761503278724526144718397423784),(221,1035927981531652233),(223,9335174030109158318237),(224,4169401061504629309457),(225,136904701190168),(227,75264155698159163523014681),(228,31433842382078812268707848),(238,37478951172067865758367772),(244,1441321209106374676),(246,13577312605488242360365),(247,227057674862647),(249,77380624486820780614983845),(252,76473745654667421699965096),(255,77078356174454473648431291),(258,37480722248663321169739820),(261,1697926885017370655),(262,33551454810262423126196228),(265,4564054720894298257203219592708231),(268,9445881522747592106105),(270,628946386297930151885222052014),(274,175930383654953),(283,132503634845841),(286,69825498677279),(293,9335092958719131476115),(294,125354929791006),(297,16710893592),(307,1022571721747150195295640870967),(308,279253416688271382),(309,572010485164466207),(313,16711360598),(314,2064437),(315,8191322751510859112615),(321,68009715098090362155139208),(322,1148536114761842847),(323,1396149423549374502),(331,75264192600718290529656996),(332,124258908332187),(338,1080995317645107374),(340,136905372770430),(341,175924880678941),(342,125358687567925),(344,1842001386330562566),(345,14020088508101261893661),(346,122609975935006),(349,139100905914525),(350,1031424932129906845),(355,9408961006405741748350),(358,76472675441731484377055377),(363,34156250045217882449068076),(366,1720444884026351671),(367,1148541615004664012),(368,8276169015705756950008345565782094),(369,4685968444012919971871),(370,14093884489946221633567),(371,105015642783903),(373,9408979020804250837151),(378,77380661434346623051677854),(380,139650796011678),(382,9445872513900143747292),(385,4685981958108994789424),(392,99143871166988697640960004),(393,1031444175261311109),(394,69824827285535),(397,3837359668178327298056),(400,51682885181447),(402,3837386685925652897799),(403,6653437518339196800118881595719705),(406,75264524642111616764641415),(408,508960090045734943),(409,126457864577158),(410,14611406643272297988125),(411,7674561691126296838279),(413,572013783363805206),(414,6287802010311564353210281994895364),(415,224306412503116),(420,69826370830391),(421,4575211414528773963804),(423,1477237858623922246),(429,1085494519158710445),(430,1148557009911996597),(432,123709689569425),(433,9445881522749269713084),(434,12101528030948404568089),(435,16711868512),(436,193520556695583),(437,508960090381336636),(439,1148557009912430780),(440,1860056472676393039),(441,1148554809680101400),(442,1540300898462031959),(443,1022593786930862528104986501190),(444,9445881515601102069975),(446,7637744768020833730696),(447,1121523311009628184),(449,9445881515601102094555),(453,4685981961959768514601),(459,1585329197751574557),(466,8892371093253319286929),(467,9335137996365679403184),(474,1139511323186667673),(480,67102135271649454511538321),(481,86869942214716),(482,193522435891277),(485,77380661434357069687218333),(496,4169356006814040449049),(499,122609909522578),(500,1139531116677685405),(508,1144045709810942134),(509,9445746396065931976861),(511,1139534415615705294),(513,9445872513899338244253),(522,9334863232799689334808),(527,38084668604606074516504606),(529,9445881516150320717996),(530,1860056472676524119),(533,118209782145156),(537,2292169806060729590862042806558728),(538,1153061707037786271),(542,9445881516149313994911),(543,4169401036213244305413),(548,1724931989905834064),(551,508960090515537961),(561,8412152194057900466201),(562,31433842382079911780335624),(563,4169428079254102523912),(567,72846562344937014544482485),(571,3800421121490753363990),(572,4685968447862754230310),(574,1121527164601925729),(575,4169459613798484131888),(577,1148550411634614491),(578,8560329707621384003716),(581,1121527713955897478),(582,68916667739741308687400985),(587,138551150108828),(590,2140029502324100710409),(600,345766766297050945559740203866483701432455),(620,279807698139001511263657599014),(624,1148540514956067020),(625,194070715285591),(633,100617461874836),(635,1441221707330674705),(636,16711606296),(637,9445818464106941358256),(643,13577375657532561621039),(646,140202699579596),(650,1148557009375387855),(652,77380144848956864553672879),(653,9408884439714182652111),(656,1148555357825917087),(657,10920927384338698674184),(658,572019281995685929),(660,77078356174462170967818414),(662,92368641335345),(667,1139543212379906212),(669,111225861386506744732450857),(672,77380661434346622716108958),(673,824258248282652820),(675,9187564042126802657476),(676,154489907322959),(678,1445703312832929799),(688,1867897),(695,1148557009174143191),(701,1148557009375502524),(702,1017933926738911410),(703,5152356033651433625926523992588456),(707,163286000001062),(716,9445872502354197463197),(718,4685981958111477760031),(721,69825498415135),(722,14093884491595690663998),(723,4685720713594532995080),(726,9408961006405741690977),(731,176480139853879),(747,213856219611140),(748,463918594066292758),(749,574474002033391397286920388742),(750,175929444237329),(751,1148557009912316094),(752,927853684095951003),(753,98966515687445),(754,222652312633348),(755,4169180355983011160084),(756,1040454673118060696),(757,572010484828921878),(758,31435871731111196889497625),(759,1261037035473543173),(760,11843318661460032880688),(761,1139534965237276850),(762,81921736777753),(763,3318029),(764,1585336894333083677),(767,3449113),(769,3514649),(770,3547417),(771,3318043),(772,3350811),(773,3416349),(774,3547421),(775,3547423),(777,3252517),(779,3350821),(781,1031424932129742981),(782,6491064353744718101759973612773382),(784,175930383761463),(785,231451358846998),(786,62870046294216368882516103),(787,3547433),(788,99516339626118),(789,217707194990636),(790,1261030437598470149),(791,222105241501740),(792,224854020571180),(793,2213847999418284015624),(794,3547445),(795,30239791300639),(796,76775645027646455489872070),(797,1139537711398125655),(799,3547447),(800,7464798320405253933127126865420336),(801,1085494519158989007),(807,3547457),(808,3252549),(809,77078208564476386293039201),(810,3252551),(811,3318085),(813,3318109),(815,3579091732646768836616),(816,4685981958110806482961),(817,463924094242054224),(818,3514697),(819,70126220933327874010955926),(820,222657145061452),(821,563003285104361501),(822,217709342736460),(823,508967237542461481),(824,100615582834820),(825,170430141227039),(826,463918594536169494),(827,1867901),(828,1855552871975321687),(829,57430728741723228793978967),(833,3579091739244912386068),(834,4685909891718998056985),(835,10920981424784978264089),(836,176480139878479),(841,1153060604975915181),(842,3468379728163981434902),(844,12101532542246559785030),(845,70126220951332925597876358),(846,3383655),(847,38387564205356125449076774),(848,4169428084752130498582),(851,227054990057503),(852,1144046262788145325),(853,9371909852130196578344),(854,1148518522240204950),(855,12101573075742046683204),(858,3481969),(859,103366241173637),(861,66527433310268),(863,574474002033391397286920388745),(864,75564874335441879278280861),(868,193528878342238),(869,436899743067701265),(870,3416445),(871,193520556818511),(872,14130714927699797540944),(873,933476915841682148304714448951),(875,3579082725447514112020),(878,9445872508951536099516),(879,812137028449373353370882539590),(883,3837283093786361233416),(885,1819630178901934133),(895,1720444884228038750),(903,8191322758108935544991),(910,218254735982601),(911,1819630179841876021),(912,720660062951104521),(914,544992736026787920),(917,136905372786913),(938,138553767673942),(944,1261038133911388167),(954,32989040074774),(955,188023401332823),(956,2892057),(957,104465886683271),(959,104465887043734),(960,1121523316177813670),(961,544992733543456799),(962,3468379737509561810952),(963,77380587633869974691758132),(964,3383639),(965,3383607),(966,77380661420845722727334094),(967,279253415144636436),(968,2629913),(970,1261055728110739476),(971,1720444884228038718),(972,1265559328744988697),(973,13208332683068834242601),(974,103366375415941),(975,86867257270295),(976,12101573076292473487368),(977,1148557009039925468),(978,99516071190662),(979,3383679),(980,1148557009912430812),(981,130300450308196),(982,4169419057209629024276),(983,1148557009912299708),(984,100617461989524),(985,71939646596776408078729384),(986,4685981958111478136912),(987,123624508144544569790480390),(988,111225640025578959729721392),(989,1040457422433755271),(990,436900847076171798),(991,436900847076171846),(993,3514721),(994,85770296369245),(995,1148557009375469775),(996,67103315944335515105476743),(997,1153061709319864508),(998,572019281996005463),(999,8523364128893101547655),(1000,572017632124321840),(1001,1148557008301686972),(1002,8707908163813707972805),(1003,3837359667078345818120),(1004,5866771764703841648776),(1005,77380661434356521609445582),(1007,42207857236282629327687354801838260392),(1008,9445872508951670333609),(1009,1867829),(1010,9445872508951536042172),(1011,70123933275810520164130854),(1012,1148557008301646014),(1013,3320765255823988736044),(1014,103366241001619),(1015,1148557009912176828),(1016,9445872513898734067869),(1017,21476401200),(1018,86321931657268),(1019,84122639171612),(1020,105015844151461),(1021,3416373),(1022,9445872508949925167261),(1024,391847256133017625),(1025,10134659209),(1026,140200551833772),(1027,140204713124072),(1029,9335052421375286984858),(1030,139103053660317),(1032,207266465112086),(1033,69822679744550),(1034,170432825581606),(1035,77078356174462170833584300),(1036,3837202016899514548249),(1037,3514711),(1038,4685936918815998140457),(1039,3449175),(1040,77380587638373577205080233),(1041,17531453733450004876681220),(1042,3449161),(1043,72845455265533977341075596),(1044,4169432588352093732872),(1045,3837359668177857462280),(1046,1153061709319880926),(1047,14611406643272297840669),(1048,1153061709319749852),(1049,1080995317242536140),(1050,1441221703438245905),(1051,139100905971886),(1053,103366375415972),(1054,1148557008704381135),(1055,105015240130715),(1056,15034138649),(1058,175930383720496),(1059,9335097462319832735908),(1061,9408965508355027689662),(1062,38387490413869084560539692),(1063,508939744919584785),(1065,508939745993367572),(1066,66528037576798),(1067,436900847075967036),(1068,193521630584924),(1069,4685981958660562739248),(1070,1139510222534189209),(1072,175929444253737),(1073,1144046262788145343),(1074,2064505),(1075,9445872513900143747260),(1076,131956831412335),(1077,31435023104310517017395208),(1079,589329584920166268654061821960),(1080,218254266122244),(1081,170427993546777),(1083,1044962122310688903),(1084,855784546192687254),(1086,1040433780048076967),(1087,1153061709319626942),(1088,1031423832416821381),(1089,1044961022799282325),(1090,1139537714687090857),(1092,1148554809681158351),(1093,103915996954781),(1094,34156213174255431157792848),(1095,34156139369260889183748144),(1096,99517749108884),(1097,139104932995304),(1098,227057674412070),(1099,180871340654600),(1101,12819341489),(1102,92368640614409),(1103,4169401048307872243732),(1104,83023128215684),(1105,3579082725447514095624),(1106,9335097462319832473764),(1107,124807187701924),(1108,124806717800596),(1109,2287643984011888607240),(1110,154487222747158),(1111,10920940888539839766533),(1112,279249566853939220),(1113,1396163716931960863),(1114,1153061709319880894),(1115,14943123723544997019654),(1116,1085494519158849702),(1117,270242367599198216),(1119,13208364209916567281702),(1120,77078356138425126940483743),(1121,193520556818449),(1123,1031423832416747653),(1124,117656267251737),(1125,15033098265),(1126,100617462079638),(1127,9335183005420965167254),(1129,131951059410985),(1130,10470006845),(1133,1144014922813980820),(1134,9445881522745175892149),(1135,2031741),(1136,85772108734599),(1140,9445881516150320627871),(1142,1787959290313760772),(1143,13208364209916567019561),(1145,1720444883154198590),(1146,15054128493344745832477),(1147,1139540462862303411),(1148,1860180168674123855),(1149,9408654724793481027741),(1150,37480722248671019093557292),(1151,175929444237353),(1152,2031844),(1153,1783495277937418316),(1154,572010485298987070),(1155,1396149973036507155),(1156,1823973793681547270),(1157,1080994217999442092),(1158,15053106167432971141196),(1159,9445872513898734067886),(1160,66527433293872),(1161,7464560636522284730386103480942672),(1162,72240364846641241030844457),(1163,3137817),(1165,2064612),(1166,1148557009375576286),(1167,9445881522747390484639),(1168,1148557009375445182),(1169,1139542110049312935),(1170,66523205148692),(1172,10920940888539839889433),(1173,9445872508950931742894),(1174,945824576877196547209141010476),(1175,77380587498732848476881044),(1176,227056064118871),(1179,1585320401255981085),(1181,72544035363768625735065624),(1183,9408924972660920205478),(1184,7932955736241568268447),(1185,9408979020803177095327),(1186,9408979020801432281245),(1188,4685864846374794895368),(1189,1148557009375109293),(1190,14093884491596093440031),(1191,9408979020803646873781),(1192,25703202876),(1193,222105442828317),(1194,279256163923689480),(1195,1860056472475123774),(1196,1139540462862303419),(1197,227053312335894),(1198,1085494517078286505),(1199,9445872508951535780027),(1201,2064485),(1204,1824027674583752780),(1205,207262103035942),(1206,34156213156237184021954608),(1207,8892375604550803300525),(1209,1585320400987488287),(1211,1085497268072390820),(1212,15237582615368918556697),(1213,140754200436965),(1214,140204444623077),(1215,139104932995301),(1216,9445818464107209556049),(1217,131956831232041),(1218,1121527164602982497),(1219,140754200355045),(1220,1008927827197288604),(1221,227054990180374),(1224,1540278906014588953),(1225,1126026915805282482),(1226,1463717709329129476),(1227,175925551824927),(1228,9445881516150320652447),(1229,77380661294709194334920854),(1230,25233924209),(1233,9445881514501254660255),(1234,572023680109625399),(1235,1697904892972556313),(1237,34088887443478),(1238,175926021529617),(1239,47832782790687),(1240,210015244632119),(1241,9335137996365948010660),(1244,67102393472023290648313991),(1245,153933305790481),(1246,77380144857966262831538351),(1247,633902378470167533840254664852),(1248,572019281391706153),(1249,1657386792662138897),(1250,13577312605488242360361),(1251,77682819084263437972709545),(1252,4685968444013859700798),(1253,9335137994716411764893),(1255,463918594066292761),(1256,175926021627933),(1258,9335137994716412084412),(1259,1148557009375502556),(1260,116011228913814),(1262,139104932995303),(1264,1144046262788145329),(1266,1085494515534733448),(1267,1837528577726980174),(1268,71335183677961894102401192),(1270,1148557008301441183),(1271,131956831363177),(1273,572019281996030039),(1274,1860056470931300377),(1276,5172633491494854327299237135769750),(1277,77380587633863379904053454),(1279,139100368904339),(1282,544992731194376212),(1283,2250709958520020836358),(1284,9335097462319832539309),(1285,1148557009375518910),(1286,7464798320405253631385951831597073),(1287,619042261483807790925434208406),(1288,140204444623080),(1289,140204444623017),(1290,140204444549345),(1291,13577312605488242499632),(1292,999917328870719511),(1294,111225344864159680141066285),(1296,9335178538108174434461),(1300,13691822245),(1301,9445872508950931800237),(1302,7564052382712339865754),(1304,1153060607526084765),(1306,85765463941141),(1308,140200551743647),(1310,10330568524684251570196),(1311,193520556679197),(1314,188023401275414),(1315,6004316231099598000573751083728900),(1316,1148557009912447198),(1317,9408852905719624155286),(1320,1148557008301383839),(1322,1261055727171264537),(1323,193520556818509),(1324,633898146602654586588019433532),(1326,16710811672),(1327,141303955292272),(1330,14093884489946423287870),(1331,71939646596761015184359593),(1332,103915929854108),(1333,8560329705974398263431),(1334,1783478785128718412),(1336,9408965508355497320620),(1337,117661570228361),(1338,1148550411634647206),(1341,37783101318059662709833774),(1343,1540282755446136851),(1345,66528037273641),(1347,224854221955118),(1348,1697926885419704361),(1349,4612091385279905505326),(1351,1860056470931300383),(1352,1819630178901917751),(1353,1860056472676524094),(1355,4686017987458655248425),(1357,4685981958111478022175),(1358,270242368672964628),(1359,1720444883556900943),(1360,2140043011473245519876),(1361,210015244632123),(1363,1842020078028251140),(1364,1819630178901876765),(1365,96718234938697844852711453),(1366,21476401212),(1367,222109872152620),(1368,4685909896117984157740),(1369,886420382019098321365909422143),(1370,14906410425564174598173),(1371,544992736429457495),(1372,6491064353744718101759973612765190),(1373,13691822217),(1374,154488296685655),(1376,72241545478794906656440368),(1378,13577312604388730732561),(1380,9408979015306290364575),(1381,100617462005910),(1382,1387137825308483604),(1383,14093884491595489198127),(1385,108202919607636518030991401),(1387,1085497268072390852),(1388,1396163717401862163),(1389,626467786025566779028117192836),(1390,222105577119788),(1391,111225861386504545709457449),(1393,111225344864159681416372293),(1395,1148557008301424797),(1396,8707908163812231250052),(1397,77380661294707545067479190),(1401,1031427681043259561),(1404,76473450434699699634307231),(1406,76775645027646455489609894),(1409,9187564012436163182725),(1414,8892375605650314879142),(1415,9335178533710396661980),(1416,77380661434356521609183406),(1419,815247201072816281),(1423,815247201408360596),(1426,76171182117838041390874756),(1427,9445881522747591868575),(1429,1008928926910218396),(1434,1035927981732978822),(1438,175929444253713),(1440,9445881522747994398879),(1443,15680241429891131383856),(1445,224857711657009),(1446,1121523316176773159),(1447,1076464776828543126),(1448,77077581330138582339649705),(1452,9408979020804250853557),(1453,1139547611097505980),(1455,860291444757594268),(1456,1261055727171215367),(1457,591805464999363113123472277637),(1459,139103322218702),(1464,423386195406520339),(1465,25233924137),(1468,139103322218524),(1469,2031669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733157,get4 s2733157 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733157 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc3a4838b04a5 0x1aaa1c5c4fd003e 0x57c29687d107aa 0xdcc3a482d500fe) (w 0xec27e837f04a6 0xe0400f826508ba 0xef60e187270982 0xe641de82e30e19)) (q (w 0x1d2400f81c30716 0xb8e27e825306e6 0x21403781fb1149 0x1d42042c22311a6) (w 0x2143e8840f07aa 0x1e0434d80330006 0x1ca43ae845d0982 0xe041bd82e30ed6))) (q (q (w 0x99427e8511070e 0x7c16a81850386 0xdfc12983730e92 0x7ee129847d0682) (w 0x1b82171c3d506fd 0x1c443278337106a 0x2cc18a86d906aa 0x1cec39184ef14ca)) (q (w 0x1d2416a81850e8e 0x261427e837f06e6 0x117426085db04a6 0x7c13281fb0386) (w 0x7ec1718347012a 0x7e435441fb8e7e 0x14437141f993d2 0xc1420786490ea2)))) (q (q (q (w 0xe403780850fa2 0x18e44f088330632 0x2b6c0598a0909ca 0xc3a38723062e) (w 0x110c13285db0d7e 0x1d2416a81850386 0xd141bf801f06e6 0x130422e81fb0686)) (q (w 0x94c39f898509fa 0x20c2028c37f07aa 0x27043a1406f8b76 0x94c52e840f13ba) (w 0x6143a38723003e 0x135c44740858386 0x20dc487836f07d6 0xe6419887111682))) (q (q (w 0x1cb44ee8743045e 0x16ec2b9801f04a6 0x1c8c25a80850e92 0x1440e181850e8e) (w 0x14652e80510ad2 0xd22042c1ef0bf5 0x25e433c4185855e 0x6160c287028387)) (q (w 0x1d2a0f7c32f0929 0x93438d41fb891a 0xabe0468722849b 0xb8e3ac808d0e4d) (w 0xa745038b79125d 0x22ec0b581950326 0x33c04f81c908ca 0xb542ef87488327))))) (q (q (q (q (w 0xefc203826d0592 0x1e24028801f019e 0x64c51e85fb0f16 0x8bc33b87470b92) (w 0x2d8c59241938e86 0x3420cac45d0366 0xeba0c4c1890626 0x4e62f0813900d2)) (q (w 0x412189c5051391 0x2d344c84349818e 0x1b5431f881f04e2 0x33c16a89b10db2) (w 0x6160c2801f00a2 0x14407e872b07b5 0x130422e829686df 0x9640938184852f))) (q (q (w 0x55405d83b71326 0xd0c04a8297000e 0xe0401c84fd10c6 0x6cc0ca848b007a) (w 0x1d243a3818d0afe 0x172422c845508a6 0xf6c1b78987142a 0x14407e801f04ca)) (q (w 0x1e1b384c10e5a 0x6442ab8a191155 0x1d2201cc495091e 0x7c16482d50342) (w 0x144c5b3892a807b 0x19dc3a3886f0a22 0x1cb426285cd007a 0x1cf4029801f0e76)))) (q (q (q (w 0x12d4029819300a2 0x7c39f873b0e5a 0x246a01ec73d00a2 0x1c8c26485710b92) (w 0x1c1b3873d007a 0x21641cd86e4800f 0x232c028403d889a 0x167a04ac0070886)) (q (w 0x56c44e8107122e 0x4fc2038441013e 0x166c14c83cf145a 0xd1c196888b09fa) (w 0x794122857d0c86 0x2614289872d06b6 0x3f41ed832f0076 0x994003844300a2))) (q (q (w 0xee22e84c5003e 0x20c44e85a70e21 0x97400f80510266 0xec2a986c10536) (w 0x841aa8191006e 0xcb443b83470f02 0x222c32184c5065e 0x3f41ed82450afa)) (q (w 0xd6c0f2844300a2 0x1c4c285130e5a 0xa6404e403b88ba 0x1a6c1e383cd0012) (w 0x9142be81890076 0x131400f826503ca 0x190c396835b08ba 0x110c02880fd07b6)))))) (q (q (q (q (q (w 0xabc00389850a26 0x25402880070e5a 0x2340e387428077 0x144041c72d0e46) (w 0xee04a803b000e 0x1a04ec1c700a1 0x20e02880950106 0x1d2404184c50ca5)) (q (w 0x1c4201dc0070076 0xc0432485ff0692 0x2407687ed053a 0x2c0c021803507b6) (w 0x3f40d3895d13ca 0xb54028872d0886 0x13243298749003e 0x7ba041c0070076))) (q (q (w 0x2ee2648009035a 0x199c2fd840712ad 0x75c0218031020e 0x24093c1ad065e) (w 0x2ec27e853f0267 0x27c05c80b107b6 0x110c07e8083163e 0xb54028872d0ae2)) (q (w 0x13243298749003e 0x2612041c0070076 0x1c22e81810356 0x616264872d0ae2) (w 0x6263148a6b07b5 0x220c9c2c10ba1 0x29cc2e8832f13fe 0x147400d849303ae)))) (q (q (q (w 0x2c7c0d382150a3e 0x14740c9401b8312 0x1c420c4cb1f04ba 0x75c11188b105a6) (w 0x283c05e80f30062 0xc622185d10b52 0x22c41c380bd0081 0x49c11181cb13c2)) (q (w 0xb043a4825b05aa 0x18a41ed80310b76 0x12242438189013e 0x6c2a885590aae) (w 0x110c07e801f09fa 0xec264872d0ae2 0xc602880070106 0x2e405880bb07b5))) (q (q (w 0x110c396805101fa 0x212c3aa4041800e 0x78c53382c10ba2 0x10458f889104ba) (w 0xc403d85510ab2 0x15c404a80070886 0x20c01d84c90e5a 0x117400d89848063)) (q (w 0x1c221805101fa 0xec264872d0ae2 0x283a018c0310106 0x18a417c838501e6) (w 0x87c0c485ab0a4e 0xee2ab85590aa2 0x5fc1ed80ed0175 0x3f403d80411152))))) (q (q (q (q (w 0x1324003844300a2 0x4cc1ed40838e5a 0x2c7c04f80b90162 0x20c27e85130a7e) (w 0x9942e0874905f2 0xc4164844301fa 0x7c264872d0ae2 0xf6a041c051000e)) (q (w 0x93200dc01b0076 0x192417985ff0692 0x75c18085d10086 0x69c108829d0582) (w 0x1042ac8b1f04ba 0x20c00d898500f6 0x7c13284c90ae2 0x110c396805101fa))) (q (q (w 0x6e01882c9000e 0x3f41ed83b9055d 0x6c00384430e5a 0xee003898500a2) (w 0xb24391866f0e85 0xec01884fd0036 0x88c134403b800e 0x1c340c884fb018e)) (q (w 0x10dc21d893f068e 0x232c0fd83c90862 0xc416484430e5a 0x131400f80510036) (w 0x143c2cd82c70b82 0x10601d80070b5a 0xb1c02088010119 0xb24003872d0b36)))) (q (q (q (w 0xec00f80510062 0x1ee09f85468083 0x41a041c3b107b5 0x28b404f815b113a) (w 0x20c1a3854700f6 0x110c07e845d1326 0x99417c8051000e 0x6c01d8041003e)) (q (w 0xa54145872d048a 0xb8a03dc0310526 0x181403d80838aca 0x14441fc89b10db2) (w 0x144221872d09fa 0x6c01d801f04ca 0x1043a480070062 0x1ec4c2808280f7))) (q (q (w 0x6c02884430e5a 0xe203dc747000e 0x14441d28439113a 0x28c41ed83470bd2) (w 0x3f403d85c7037e 0xb2400384430e5a 0x99417c84c500a2 0x6c01d8041003e)) (q (w 0x1043a486850062 0x14400f80310592 0x2104028401b800e 0xc02018c0070886) (w 0x26c436c864f11aa 0x1d0a01cc74705aa 0x7c01c8749058e 0x2744c284fd0036))))))) (q (q (q (q (q (q (w 0x25fc3a14039800e 0x23404e80390077 0x1cb402880310772 0x297a018c723000e) (w 0x15c429581850cee 0x40201cc0310992 0x70c32285fb0256 0x10616a80cf12f2)) (q (w 0x112c2fc84131555 0x1ee322868b072e 0xc2c315871d0fad 0x8ac11382a107e6) (w 0x12b442283011556 0x23cc2d2878b120e 0xb541cc807b0f4e 0x41418788ec8107))) (q (q (w 0x195438e808d864e 0x17fc3e183970cda 0x20c324864d104a 0x1e9c48385a511e6) (w 0x12b41cc807b0f16 0x11cc020874d0ea2 0x544383404185aa 0x1ea020c0410e06)) (q (w 0x17fc046407b8732 0x192432a871d104a 0x1cfc041866d095a 0x1e2c4838399072e) (w 0x1ec3d388f30b4a 0x32c45b408385aa 0x89c311808d92a6 0x193c30288450602)))) (q (q (q (w 0x241c04186970d1e 0x297c16a807b0f16 0x17442c084730e02 0x1d2402083b90886) (w 0xc426485710072 0x7c02880070036 0x6c22e89c68037 0x15c400384430ba2)) (q (w 0xe401884c90e5a 0x246c0c6872c800f 0xc42648007100e 0x193c55640078072) (w 0x101c16485de8037 0x16541f283468063 0xe62b985bb0fde 0x1cea020c569000d))) (q (q (w 0x3f40038251008a 0x1f54059404580a2 0x1e0203dc4c108ba 0x2b6c1e484f110fa) (w 0x1141a1880b00f6 0x26c2ad84c108ba 0x1c128824f000a 0xf0a002c01f04ca)) (q (w 0xa7411083c902ae 0x1d2429388630c72 0xd1c27787a90b2e 0x26c1278097000a) (w 0x1c12882650aaa 0x130422e8045003e 0xb40cf4005930a 0xc0440a81eb053e))))) (q (q (q (q (w 0x1b64327863f108a 0x80c04282d51362 0x7e43a48527037a 0x17cc1a384ef0f52) (w 0x14400f8473000a 0x261427e800704a2 0x1602284c108ba 0x1d0c38082a706d5)) (q (w 0x22145a8874905aa 0xfac260845d003e 0x20e0038005101a 0x15c440385890fbd) (w 0x130422e800704a2 0x1cf44c280050106 0x1602283d112fe 0x13bc29381ff068d))) (q (q (w 0x7c13289e90f66 0x130422e800704a2 0x1cf2041c1e303c2 0xf440ff8527130a) (w 0x25fc00281e308ba 0xecc1254085808a 0xd1c14b81830012 0x1404187bb010a)) (q (w 0x1f9a002c97f008a 0x240c180d1003a 0x1e040c887bb0766 0x123c09b801f0e92) (w 0x14407e83d10bd2 0x94402284c108ba 0x25fc0028889000e 0x178c0ad804e8107)))) (q (q (q (w 0x18f43018101020a 0x2f407c826f02a6 0x92c4c983cf0522 0x1eec2bb80830532) (w 0x4dc1c2838703ca 0x123c27881910436 0xd042f4807b0f02 0x1174260897f000a)) (q (w 0x1c12880fd04ca 0x1141e88051003e 0x14020873e800b 0x1600385670e8e) (w 0x1e00284210705 0x40a00fc6b70e59 0x82a020c04b0152 0x26f42d94045882e))) (q (q (w 0x10ec474404f8a2e 0x1ee3bf872c80a3 0x202041c2470e59 0x1cb2040c1531136) (w 0x156c12d40858f3a 0x154c2cb40959496 0x25417b85cf0e1e 0x29c0f4409587ba)) (q (w 0x1b441382ba812f 0x2be41fd83470ffa 0x2de40b183ab0b96 0x1fdc1ee409b8252) (w 0x158c39682c10276 0xfa41fd85c90e8a 0x58c0948b79023e 0x20fc27a8094813b)))))) (q (q (q (q (q (w 0x21c01a82110ff2 0x52c08e81490c4a 0x50409e86290fee 0x4a45bc872d0582) (w 0x114c2e4806d02c6 0x21e2e48b7a806b 0x4ec08d80570425 0x2de40b180b5059a)) (q (w 0x15e03a82c10252 0x6d400984d50ccd 0x12c41c487cf00fe 0xf740b3832b01e6) (w 0xd41a3807500ae 0x115c22980870e5a 0xd60b185bf0b92 0x116c03880f302aa))) (q (q (w 0x10a41f4836102ce 0x26c0948b7902c6 0x114c4dc83dc80af 0xcdc1ee40758b92) (w 0xd1c3a0806d000a 0x1d0c203842d0f9a 0x1d2036c3610e76 0xd84036845b006a)) (q (w 0x26c0948b7902c6 0x15c1608ae70e92 0x27202bc0710e5a 0x1cb402b8a3108ae) (w 0x15c314811a80af 0x4a45bc872d0582 0x1b6036874880af 0x1d41fd845b085e)))) (q (q (q (w 0x26c0948b7902c6 0x10a43e4407580e2 0x1d6038816300ea 0x116c217842900d9) (w 0x58c03a809d006a 0xd604d812916f2 0x18ec39786750e81 0x1cec05e80f10592)) (q (w 0x47c1f4814f02a6 0x1c401a845106c2 0x15c12881630886 0x640398080806b) (w 0x288403481390576 0xbc09087450012 0x11441b085e10aea 0x58c1d484570746))) (q (q (w 0xd404d812916f2 0x1d142b180568033 0x4a45bc845b0b92 0x1d0200cc01902c6) (w 0x1d2439d863b0f9a 0x64203842f0852 0x1d0c221805704a2 0x5e439640198136)) (q (w 0x15e12d872c806b 0x1cb2034c25f0e59 0x984396406d84ba 0x1d6131872c80e7) (w 0x1cb203fc0b90e59 0x2bc39640818162 0x25605b872c810f 0x1cb204dc17f0e59))))) (q (q (q (q (w 0x944162409d8486 0x2c612b872c815f 0x1cb2059c2450e59 0xae439640b5856e) (w 0x2e60c0872c816f 0x62a05dc1870e59 0x9440c740d184a2 0x3e6160872c81e7)) (q (w 0x1cb2081c2bf0e59 0x20ec396411b8fe2 0x47e2a1872c823b 0x1cb2090c88b0e59) (w 0x1a4c39641278f62 0x4de41b872c8267 0x1cb209cc8db0e59 0x2334396413b91ba))) (q (q (w 0x4fe463872c827b 0x1cb20a0c8a70e59 0x3b439641499152 0x52e4a7872c81db) (w 0x1cb20a7c94b0e59 0x248c39641519286 0x55e15e872c82a7 0x1cb20adc8810e59)) (q (w 0x272c39641638f4a 0x5e630d872c82cf 0x1cb20bfc25114d1 0xed43964181919e) (w 0x616565872c8307 0x1cb20c3c5410e59 0x23ec39640df81be 0x62e579872c8313)))) (q (q (q (w 0x1cb20c6cb170e59 0x2174396418f937e 0x656460872c8327 0x1cb20cfc9ff0e59) (w 0x2d6439641a185d6 0x6b61288b5e8357 0x10520d9c2510c75 0x24ac39641b584a2)) (q (w 0x5760ae872c837f 0x1cb20e1c35d0e59 0x13cc39641c7921e 0x7be242872c8397) (w 0x1cb20fcc96f0e59 0x4c39641fb8c52 0x7fe237872c8027 0x1cb20b8c1710e59))) (q (q (w 0x143a0420386b6 0x11d4188420b8e8a 0x84e44b87a08423 0x139c2a7835508e1) (w 0x66c11388128437 0x12c1868212843f 0xb7419e87eb0152 0x128c3c587a7120e)) (q (w 0xe644e4840b0826 0x2a1c4f3421389fe 0x1ac418088590a5e 0x104c10986450d16) (w 0x87c23f89c90456 0xe6416a84ff0946 0x2cc05a80728427 0x8860a4846c843f)))))))) (q (q (q (q (q (q (q (w 0x242072c2a301c9 0x191432487890bfe 0xc041558aae8123 0x103c334866d0122) (w 0x2dc2048c3f307de 0x18ac5b088711212 0x89431682cf155e 0x1a242a483010556)) (q (w 0x24b2048c40f0122 0xf5c3a2424394ae 0x1d244f68710848b 0x91e16482d505a6) (w 0x16c2125c09500e9 0x15b2126c5790862 0x65c4b5424f894e 0x95e15389aa84a3))) (q (q (w 0xaea12cc3d70ea5 0x16442c9880d0a42 0x9cc3a9425b8ae6 0x8bc0cb863684bb) (w 0x163428c813684bf 0x98e47e853484c3 0x1fec096801104a9 0x11244a640118c16)) (q (w 0x9a64a88796825b 0x9be16980d704ad 0x8ac29881f105fd 0xa4616c8ace8517) (w 0x11143f582270a65 0x262403742938826 0x142dd83790fb6 0x117c2be83fe852b)))) (q (q (q (w 0x61c28782f51062 0x1f1c2b7814b02a2 0x1e9c16e4151884e 0x9144e786ee830f) (w 0x2ae45bc42978416 0x1f4c32285fb0e86 0x1d244ad819b1426 0x1cec18a831f0bda)) (q (w 0xa6616980c7093e 0x127c14c83250e75 0xc0214cc56b0416 0x643808795140e) (w 0x19142fd89bb0dc2 0x1d2214fc0cf12b6 0xa7c16482d5164e 0xc7c2f683250336))) (q (q (w 0xa64388873b053f 0xa662b5820b093e 0xa64157c3d70ddd 0x240214cc9010e7e) (w 0x83214cc2990b92 0x9c456c82e1001a 0xdc421285ff0d6a 0x15343db878b0f4e)) (q (w 0x33c32286490c96 0x1da416a830105aa 0x158437c875f0ee2 0x362e585c90b7e) (w 0xb543a28a130e91 0x2914105420d8602 0xa7410686450f12 0x1c42106c743019e))))) (q (q (q (q (w 0x82c256829f0eea 0x1bbc067820d0e7e 0x6f414e800d0ac2 0x1584122873b0532) (w 0x1cec4e7820a801b 0x83600687230dde 0x1c8c106829704b1 0x2d9c3e9400d801a)) (q (w 0x1584006420d907a 0x1d0418f8ad2801b 0x152c2a784fd097e 0x1eac37085cb0756) (w 0x88c117822d0e86 0x12f400684610b02 0x8b65b986bd0d3a 0x193c11682470609))) (q (q (w 0x1bba116cb730d8e 0x27d405c81ef0496 0x834122c7490366 0x130c12382ff053a) (w 0x1b1c32786bd0886 0x20845b3424b8ada 0x9662e589d510ce 0x10bc3e584f115d5)) (q (w 0x268a138c7490b7e 0x99c3a484fd0b7e 0x1f82133c2c905aa 0x12dc3a087430b96) (w 0x2d9c4fd4297894e 0x8662b98219107a 0x740178283068d 0x7bc38888470042)))) (q (q (q (w 0x6cc54780b901be 0x8c437082190e92 0x117426187e10e86 0x912010c2230886) (w 0x8418085bf053a 0x110c26182470496 0x15b4363864f0d7a 0x15b413386bc8043)) (q (w 0x1d0c2128270805f 0x2f4377825902c2 0xc0452289a7053a 0xc7c3398711005e) (w 0x18fc3c480210e82 0x15b436386bd0c9e 0x341168723052e 0xbe067833a8043))) (q (q (w 0x165203bc15f00ed 0x37e2b98b1102fe 0x5fe2c9890b0b29 0x4962f785e50249) (w 0x1c8a0d9c5630025 0x32c2eb418b8316 0x1f143a341ef8182 0x8b615684628433)) (q (w 0x12605480490c65 0x28fc02588ed105d 0x180c3e181070202 0xd041a284048153) (w 0x11d45a38600848b 0x14c44f85e7020e 0x1bc2123c22f094a 0xc4219422d845a)))))) (q (q (q (q (q (w 0x8bc1cc80531032 0xd1c20180ae8063 0x10d40ef81e30072 0x14294887f0bbe) (w 0x168201cc5bb0ae6 0xb5413440af8da2 0x92e1ce8ac483c7 0x1c8a0ecc1d90e45)) (q (w 0x20c03440b98172 0x3a409e4083810e 0x1cf4208871081d3 0x1c241fa826a84b3) (w 0x1d12133c7370e32 0x16c391426989f2 0x9ae0cb886a80b7 0x18c20eac1d50e45))) (q (q (w 0xc0418382cf0452 0x812114c225150e 0x143a74205869a 0xa0e2af86f884e3) (w 0x1af214bc4070cf5 0x15cc1b142999526 0x1e2e18006853f 0x1e3202ec16500b9)) (q (w 0x103418d4165800a 0x460558010855b 0x9820e0c39f0381 0x16fc0a842618b1e) (w 0xade268872282a3 0x1c8a11cc2390e45 0xd4391423b8476 0xae62678722806b)))) (q (q (q (w 0x1c8a15dc4cd0e45 0x131c39142bd8986 0x8fe11f8722857f 0x1c8a11ac2350e45) (w 0x18c39142338466 0x186030872280c7 0x1c8a02fc05f0e45 0x26c391405980b2)) (q (w 0x68e0d187228137 0x1c8a0d2c1a50e45 0x5f439141a7834e 0x7360e6872282fb) (w 0x1c8a0d4c1a90e45 0x73c39141d183a2 0x75e0eb8722839f 0x6da0e9c1d30e45))) (q (q (w 0x6f40dc41b7837a 0x3460de80d08373 0x11b2018c4bb0061 0x85c0db41bd8172) (w 0xee4010873c836f 0xb060d48008842f 0xb1611d823503c9 0x1d2163c5bd0795)) (q (w 0x752166c0950136 0x792170c1d9166a 0x92414082e38346 0x1a7a175c6ad100a) (w 0xadc50842f78946 0x1a745598a9285f3 0x2e409342ff89fe 0x73404180088617))))) (q (q (q (q (w 0x224a0e6c05b00c2 0x226c0e8430d856e 0x142c2d0430f84f6 0xd5c027431585b2) (w 0x13ac14f8591026e 0xd40ec404f8ae6 0xce0d2803303ca 0xc6e15f81a71619)) (q (w 0xc9635e869d11dd 0x11a44d983a71451 0xbf41478551058a 0xa3e15d84e50fca) (w 0x26ca193ca2b0845 0xaec05c82610dba 0x9e01380d084c3 0x346272801303fd))) (q (q (w 0xcae15d80b908e1 0x11aa019c03303a1 0x762196c4f102fa 0x4720fbc1f703fa) (w 0x21c0e541fd806a 0x25416040dd81ba 0xb0606e81cb030a 0x31606285e50dd5)) (q (w 0x3de0d480f70309 0x1b20fec10303f9 0x4dc0d4801f1142 0xbac402827b0346) (w 0x1cbc2b1809d03fa 0x5fa00fc56b0baa 0x15cc09d81fd0316 0x4ee5a5833e80db)))) (q (q (q (w 0x1cbc2b1806d10c9 0x2e4269401f803e 0x6320bfc1cf03ae 0xfc40ee41d7806a) (w 0x64414387eb07e6 0xf8c370806302fe 0x88c11582270462 0x1e0c1b48855089a)) (q (w 0x18fc327856b132e 0x15b436287c30d8e 0x5fe3a1839913de 0x58c51c823900ed) (w 0x57c08889f90fea 0x15cc50686e100c6 0x1ad436287c30e8e 0x1d0c4f7856d0d86))) (q (q (w 0x5641b686de82c7 0xfd43e2841f0fee 0x215422683c507c6 0x15b436287c30cca) (w 0x38c0b187110732 0x27bc2cd83b9056a 0x158c0bf87110e86 0xb2c16b40e3803e)) (q (w 0xd44488840903e2 0x230c12589c3167a 0x1cec00786af0462 0x1d043a1839901c6) (w 0x1e2433287c30d6a 0x1af436286c30c9e 0x7c4f7856d0d8e 0x15ac1ef873d01fa))))))) (q (q (q (q (q (q (w 0xc2c08482c0803f 0xa7452c872481c7 0x275c272857b07d6 0xd1a084c5bd0576) (w 0x1840044163809e 0x87c11a803303b2 0x20c15d87f5031a 0xa5c39f417f8172)) (q (w 0x38c0a5809d100a 0x4242b040e3829e 0x1d0400f8865094e 0x2ab43f4401f8e7a) (w 0x15b4363864f10ca 0x2ad2084c01f13de 0x67429888b7044e 0x2de426b872f120e))) (q (q (w 0x164c03682c909fa 0x15cc3f4856f0fa6 0x157c3a187470b7e 0x18fc302869d0d6a) (w 0x1b1c35e86c30c9e 0xa741e986ef0ada 0x27bc00f85630212 0x1b439741098e82)) (q (w 0x63639d85bf0042 0x21920cec191117d 0x7c0848563031a 0x20c43e38b668213) (w 0x7c62758346831b 0x54428a8b67051d 0x17140c641518b8a 0x158c0a8418d884e)))) (q (q (q (w 0x54600f810910ca 0x1cbc39d856301c5 0x8443240e390ca 0x75c0c440218e76) (w 0x38e01080e28313 0x2194528879f1315 0x93c4d386bd0e5e 0x1cec18f80e30dde)) (q (w 0x7c084874102a2 0x38e0c881d0803f 0xc9a084c4e915d1 0x25141a3843107fa) (w 0x5462de8515058e 0x1b20ebc23503b1 0x226c0e7406d8b7e 0x1b443241cf84f2))) (q (q (w 0x8041ac83ac80db 0x8e4035808b06fa 0x22e0d889d680d7 0x11ac441858b00e9) (w 0xd1a100c45d0172 0x14542de804f049a 0x7940598068843f 0x80c05c831b1106)) (q (w 0x63a125c2bf08ba 0x146c441884709c2 0x117415e80b90402 0x93605980568403) (w 0x58e2e287c702c5 0x158c00f80130ac1 0x158c100856084f3 0x8064328279003e))))) (q (q (q (q (w 0x9e6100856b07b1 0x1b613c856300d9 0x2b2414e89af0e21 0x7c41e8b67041a) (w 0x1cec036872f04f2 0x2192036c8650402 0x22c2b04201843e 0x7e432801f00da)) (q (w 0x1a9c38881a110c9 0xbbc5a78a7080db 0xa9413b408b83be 0x22c140827d0b72) (w 0x13bc3d1408b8aaa 0x8360a088828343 0x190213bc0b30af9 0x1f0c35a8a83053a))) (q (q (w 0x12e42b686c50d86 0x7c3a1822f0e7a 0x9e62af87470ae6 0x21943f4822f0fe5) (w 0x12e42b686c70c9e 0xa1e00f874304f2 0x7bc07f8611148d 0x8bc4cb41ef915e)) (q (w 0x1f4c43f8b66851f 0x23fc182829d0592 0x12e42b686c70c9e 0x9e43a3822f0b7e) (w 0x9e62af801f0e86 0xfe53a803f036d 0x15ec10f8517026d 0x1c0416489d0836f)))) (q (q (q (w 0x21940a8814b1242 0x1b1c327872f04f2 0x158c027421f8ada 0x157c13c87470b7a) (w 0x87c21b8431068e 0x247427e8324809f 0x7c2b6827910ca 0xad41698250843f)) (q (w 0x7c2cd856d043e 0x1dda027c741009e 0x9e42de891f04b2 0x1af43c4873b0e82) (w 0x1cbc432804f0ada 0x25cc11b8980843f 0x26b427687110dc2 0xba42d7880505e2))) (q (q (w 0x6fa11bc5bd0592 0x22d42b185170d92 0x9e43a385bd046e 0x1b143e186c70c9e) (w 0x157c203801f0ada 0x1cec39e872f043e 0x48c1a341bf809e 0x10f4059829b053e)) (q (w 0x53c3c381371472 0x15cc2de89990ac6 0x6fc353871104f2 0x13c39d856d0d7a) (w 0x101c498412390ca 0x1cec2b686bd0246 0x1c02027c741009e 0x8dc39d89d102a2)))))) (q (q (q (q (q (w 0x6ac505882d0592 0x1f0c432850f0b7a 0x15b436386c50c9e 0x9e4027873d003e) (w 0x80439d41238e5e 0x158c13c804f0a1e 0x15b435e856300da 0x13e091804f04f2)) (q (w 0x21940b184210295 0x1cbc02782790ac6 0x65421e8b6680db 0x63439d88b30e22) (w 0x7c0cb8563029e 0x1b1c31f82790b8a 0x158c0b141238e8e 0x1d1c09187410906))) (q (q (w 0x1b42b68279009e 0x6cc39f404f8abe 0x13c25487410966 0x282c432406d803e) (w 0x12cc39f806d007e 0x13c254874104f2 0x17c004401f803e 0xd4035403f80b2)) (q (w 0x13e1798a390242 0x9f202cc0bf0189 0x187455c405f8116 0x514047811680d7) (w 0xe6456f406d828e 0xe4c114833e8117 0xb943f540bf8816 0x92417140c5909a)))) (q (q (q (w 0x45e13e828103ce 0x7a2091c4130625 0x1b20a2c64f0c6a 0x1f4436c82090c1e) (w 0x1b60ed850b018a 0x104c1c685091391 0x1a5c35280ac818b 0x1a2c3d38a9e815b)) (q (w 0x51e1c684130896 0x2b432d864f0e3d 0x1d12056c0d507ee 0x6c45a414b861a) (w 0x223422584fd0d2e 0xa742dd87430732 0x1bc3d784d7080e 0x1ed200dc7490f52))) (q (q (w 0x2b61cc80ad0816 0x1c3a0a7c399015d 0xb5439780f513b2 0xc640a781518592) (w 0x1acc3888825069e 0x22342978407082e 0x16041cc80ad06a6 0x21a43a1820b0252)) (q (w 0x52c00283eb0036 0x128c3a140ad8e8a 0x128c37a414f8416 0x52c0a780ac82c7) (w 0x1884054864c815b 0x63606387748297 0x22dc2fb808f00cd 0x18340a2871f0202))))) (q (q (q (q (w 0x11c025864f0c0a 0x213c225865f0d2e 0x19e1cc82a7014e 0x1ea4037843103e1) (w 0x13d40d641958a2a 0x1ebc2dd850d01be 0x37e00287a900de 0x82c13481e30e5d)) (q (w 0x1d2438082a70e86 0x1d141f5830d01be 0x7b414941ab815a 0x192c3d386b51546) (w 0xe6403380230c8a 0x6ac25183ef07e6 0x21a4380820b0e86 0xfac18680df0e92))) (q (q (w 0x8e3a28005015a 0x1882056c19501bd 0x15c206fc2a70b6e 0x8c13a41958572) (w 0xb2408b8aae8047 0x6ae1738878822f 0x6b632786050249 0x1fec35a8acd04c5)) (q (w 0x6ce11786470c96 0x6cc35a85011389 0x14320d9c4a50c96 0x15cc03785bb0806) (w 0x26cc0138468837f 0x9e27282fd0aa2 0x1a1c051802d0249 0x13e432786050c4e)))) (q (q (q (w 0x1494045872f0d72 0x1d0c252822f0036 0x1d240df87e2805b 0xfac01687468117) (w 0x82c3a285670046 0x1cbc12384f8805b 0x1d1c04587430a4a 0x5b43f5408b87d6)) (q (w 0xe4422282911546 0x191c0d987a70ff6 0xa9c18387ad0c8a 0x1c0411783f307de) (w 0x2b43a4874310d2 0xfac016808b0e8e 0x1d1400285670046 0x25fc39f40238416))) (q (q (w 0x159c3a280230e8e 0x132c01340238ad2 0x8c1b340278b8e 0x13fc05740238e8a) (w 0x1c744768104805b 0x179456e86ea8117 0x41c3b080c10096 0x193c1cc86d7028a)) (q (w 0x28e42c86970c0a 0x81c144808f0939 0x4bc18386d7020e 0xa9c0538301012e) (w 0x111c51f8ab0811f 0x193434b80970602 0x17f430186050ff6 0xe4c2264097854e))))))))) (q (q (q (q (q (q (q (q (w 0x23b432689030f86 0xb544d5830110ae 0x10ec178805e815b 0x2be20b812c80bf) (w 0x23e31a860d011d 0x101c18c81511525 0x1c4407a86ff05fe 0x1a2c39780af0f4e)) (q (w 0x53c42c82130732 0x8c37787410e86 0xf4439e8745000a 0x2fa057c7490e8a) (w 0x16438840bf8f22 0x28c0a2872f00be 0x2f4023804b0c9e 0x216436b88a30d2e))) (q (q (w 0x8c3a18399000a 0x244a023c0af0e8a 0x20b418084fd053a 0x1ad443f84370592) (w 0x1a5c348880d0c9e 0x166c2dd88590036 0xe6400287410946 0x11c51a82750e86)) (q (w 0x297405787450046 0xf4439e87450772 0x13c451c401b8e8a 0x193c3f988b48047) (w 0x11344b6869709fa 0x1d141ea801a808f 0x11c410e8aba8037 0x8ec274817d03b2)))) (q (q (q (w 0x6ec0ec405983be 0x2fc083405f83a2 0x228c1c680530d06 0x25fc13a40a380a6) (w 0x6e00d87450fc6 0x13fc34e819d06ed 0x2b8c35740af863e 0x1a8c34e86650d62)) (q (w 0x138c47a40bf872a 0x12c38e8aa714da 0x11dc1f980c30dce 0x12e18f8399014e) (w 0xcd2060c5f1060d 0x2af4083871d09c6 0x11dc06180a7081e 0xcfc1588682824b))) (q (q (w 0x19fa096c3930696 0x30c0968375035a 0x103c19087851056 0x14c25582ad063e) (w 0x1e61768078825b 0x3ca0a2c2cf1541 0x103c06f40f383e6 0x55411c8a3881bf)) (q (w 0x1c60af807100ee 0x5d408c83ef0261 0x15a4008861304aa 0x8ac2f2862b0156) (w 0x36430382d10596 0x2a44180830714fe 0x193c31a860d0f12 0x112c34b868d0d16))))) (q (q (q (q (w 0x1efa008c2a70732 0x86c084407787ea 0x12ac18f826a8157 0x1c144f9870a81b3) (w 0x33c23b41098e0e 0x215c45b81168233 0x113c03383f3012e 0x49415380050ec6)) (q (w 0x1a5406680c3017a 0x18140474067881e 0x24ea047c6970c9e 0x1d02033c00500ce) (w 0x25e002874313e6 0x181402a80670e65 0xe640da844b0d2e 0x1cec207800513e6))) (q (q (w 0x1bda033c7450036 0x140338763024a 0x4243a2801b0e76 0x1d14002801b0e76) (w 0x12c047885880cf 0x1db41cc804b8946 0x42403386fd0ece 0x1d1400d873b000a)) (q (w 0x1563cc805480cf 0x19e13a80670e79 0x6c12e80970e89 0x19e033873d0e92) (w 0x1d6c16480390e2d 0x15a4067878f04de 0x23e00281b5014e 0x8c43c48825001d)))) (q (q (q (w 0x25b4345868f045e 0x13f41f58055089a 0xc7c1cc8a4900de 0x101c331400f8946) (w 0x3e1cc808f001e 0x3c376804b0e65 0x1cd2007c0050732 0x3c3b186f70232)) (q (w 0x6c3a2873b000a 0x10c04486da801f 0x25b441482230462 0xe1c1f5816906f6) (w 0x1bc48f816509fa 0x16ec20384111492 0x128c33183990ae6 0x1cec1cc820b063e))) (q (q (w 0x19c007801b0e8a 0x592007c7010e86 0x15cc2dd806f048a 0x101c22780108097) (w 0x19c153826f0096 0x1cbc3a2801b0e76 0x3c03e87010e86 0x3e13a873d0e8a)) (q (w 0x122008c01b0e75 0x974378404982de 0xb5401c87668097 0x9bc12b87170592) (w 0x1439980cf001a 0x1cba02ac7450036 0x1d1c02a8477019e 0x1562b3800f0022)))))) (q (q (q (q (q (w 0x19e2e4819500c9 0xa9c00d874710a6 0x1d0c2b38745014e 0x1d1202ac00f00aa) (w 0x154007807d855e 0x1944188400f8e02 0x197433680410a46 0x10641ca85fb0c3e)) (q (w 0x1f3442d84671316 0x106029831f094a 0x1f8a02ac01b1081 0x25c3a485bb032a) (w 0x1d1400d873b0e8e 0x1cfc01180388113 0x1c442dd825b0ad2 0x224292825f0e92))) (q (q (w 0x1cf402a86ef02ee 0x3c00287470e82 0xb7a011c7430e8a 0x1d24003806f0342) (w 0x1cbc017800d000f 0x143a0840100ce 0x1cec0118747001e 0x1c4201cc01b0e8a)) (q (w 0x2f420386e10782 0x1043e686611292 0x1c029831f045e 0x1cbc032859903be) (w 0x143a08401139e 0x8c3a385c9001e 0x6c3a2873b0e86 0x1d1401182af0072)))) (q (q (q (w 0x15444d940078ace 0xadc2b8400f85fa 0x1c0a18745000e 0x1cba011c5670e8a) (w 0x441058039939e 0x24405140418046 0x9a033c0a7054e 0x19c09640278586)) (q (w 0x5144aa40678ace 0x29c1538a9d0092 0x19c3a0404980a6 0x8c0088745000a) (w 0x1c045bc802680cf 0x122013c0070e8a 0x9c23b80c3019a 0x44011800716b6))) (q (q (w 0x6c03280050e82 0x19c39e87450082 0x110c02a402784ea 0x1d2452882748093) (w 0x12439e8041004e 0x3244568a54804f 0xc7c01180270e22 0x762008c0110416)) (q (w 0x18c02e823f01e6 0x1a2c4bf88c30dc2 0x2f43808a5f0e8e 0x17ac06f85671262) (w 0x1d24377810b081e 0x12c29580050416 0x1c15b801b0022 0x207408540238e8a))))) (q (q (q (q (w 0x1d14013c0050e82 0x6c008804b0046 0x1c17c80238e92 0x245449040418e8a) (w 0x9d43a280071492 0xc7c2558023080e 0x1d14085820b0082 0x10600d80110096)) (q (w 0x1a2c13a86c913ad 0x15a439f80411262 0x12c00380230416 0x1cf2003c01b0022) (w 0x158c008800700fa 0x460f58a1c800f 0x1c0438880190dc1 0x3fc4ca83108033))) (q (q (w 0x14c41c7813a8037 0xc6445c40238a5e 0xc240e280990322 0x139429b8ad702d6) (w 0x1b1c3138053097a 0xa4188404196e6 0x195c2f2871d0646 0x1814253862f0c56)) (q (w 0x199435e869d0d8e 0x19a2014c24f0d8a 0x28fc2fc89690d9e 0x15617389408093) (w 0x243202ec01f0e91 0xeec34c406387e2 0x6bc17d406794da 0x165c13f827d0aee)))) (q (q (q (w 0x12f454b406f91ee 0x794003827680fb 0x9b4483808c8113 0x18fc30288450056) (w 0x15b435d86c70c9e 0x5400d402b85aa 0xd94492831f020a 0x1994363860500a6)) (q (w 0xa6200ac56d0d8a 0x1aea00dc56d05aa 0x1241558953155e 0x193c11286c50f86) (w 0x23625e856d0d8e 0x1914080812b10b1 0x18f43c586030f86 0x23e06382d310e6))) (q (q (w 0x2e42e582bb001d 0x2dc4af400f800e 0x5042354091800e 0x26606b86a0812f) (w 0x23cc18083c51515 0x1e9c3268697062a 0x51c2fd86030c0a 0x52c05280ac8147)) (q (w 0x41c2c381ee814f 0x65c25580a31156 0x2b600382d500a6 0x1dea061c3f510b1) (w 0x6a40e881d51136 0x182403680e4818f 0xfc41f680630546 0x105c16d823d0b46))))))) (q (q (q (q (q (q (w 0x19ac111805e80c7 0x5c19c405f892e 0x197430f804d038a 0x2404386ee802f) (w 0x2dc01282350066 0xcac0a08149026e 0xaec05c84e51366 0x21941334025800e)) (q (w 0x226c146810f029a 0xdc059805700d2 0x39c0ec81d5058a 0x5fc15d80b900b6) (w 0x1841704037800e 0x157c3b8404d8012 0x20c125804d006e 0xa0c00382bb0172))) (q (q (w 0x9639d80250e8e 0x96012801f0e89 0x69409b824d03c9 0x16c0ec81d50266) (w 0x69c09b4037800e 0x13403082cd03aa 0x1c04180370012 0xfcc150813a806f)) (q (w 0x1c9423f86bb0816 0xe6416a89c90246 0x1d0c397870110d2 0xaf43a2874900af) (w 0x1d1c0c980370932 0x110c01285d30172 0x1d12030c8df000e 0x1cec0128061050e)))) (q (q (q (w 0x1f43a040258dde 0x25640f240618e92 0x1b61f5823c80d3 0x7c272897700c1) (w 0x18600f8060816f 0x344289813700d1 0x2dc05d80610362 0x1cbc003886509ca)) (q (w 0x1d0a030c0250e8a 0x15b4363864f10c2 0x9403082d5097a 0x1d14397801f0e92) (w 0x16c0eb8136804b 0x14dc4d9804d0282 0x1c05c80830576 0x1b4c3a0406190ca))) (q (q (w 0x12fc16a856d1512 0x1cbc40e84bd0e82 0x1a6012806100ba 0x64c24c82bd00ad) (w 0x1c05c8747006e 0xde00f87490abe 0x103c3a184b91349 0x174c01b872f0e92)) (q (w 0x7c012844300d2 0x7dc04b401f8dde 0x1c05c81d903ea 0x7e00f8744804b) (w 0x110c00f80fd07bd 0x7c01d8746803f 0x5fc03b8700806f 0x1d24013831f081e))))) (q (q (q (q (w 0xf5439d856b0416 0x7c01b800712fa 0x101c03b40378dde 0xdc3a1403b80e2) (w 0x15e4bf8746806f 0x1a600380b50499 0x2403f801d0441 0x1a4162803303b2)) (q (w 0xce00380b901da 0x7a034c20d00e9 0x18c388405780ae 0x1c63e283f50066) (w 0xcc38088d5014d 0x51c038823d0e22 0x110c17c874907b6 0x15ac10584cb01fa))) (q (q (w 0xf3c00183328067 0x88c05e80ab0a9e 0x16d416488191156 0x13a40fc85510aae) (w 0xad42e080510176 0x1cec0b987490e22 0x12ac0298197015a 0x11841058033139e)) (q (w 0x1c265856b000a 0x1cbc00f803700ae 0x27cc13940338e86 0x71a01bc56b0416) (w 0x13f41f588b505e6 0x8bc38884d9008e 0x65418f8099032e 0xf542dd85730e76)))) (q (q (q (w 0x128c1cc80370e92 0x1d1c003856b0416 0xec38040478dde 0x1c4410781890482) (w 0x36c0ec802503aa 0xc02d831f0132 0xf54041804d0096 0x1422180b90572)) (q (w 0x11c2b5820b0a56 0x1c00f86ef0066 0x9619882728007 0x12c2ec872101b1) (w 0x94388815907aa 0x8bc33587010fee 0xdc3a483990006 0x11c2b5820b0dde))) (q (q (w 0xe003801f0066 0x2e415c800700d1 0xfc0ec4025800e 0x4841ed823301da) (w 0x1c05c82b9004a 0xe001872e806f 0x19342c187c30079 0x1b8411885dd0182)) (q (w 0x14ac0c68711006e 0x110c07e8025053a 0x1d2440387470732 0x17c38040378572) (w 0x1d244038747006e 0x141cc84a303c6 0xae405c80030066 0x1c00f8025053a)))))) (q (q (q (q (q (w 0x32c3358000806f 0xc421f84650e8e 0x1d241cc824700a6 0x8bc29580051306) (w 0xdc0038525032e 0x1d040018033003e 0x6397801f000a 0x17403e80610ddd)) (q (w 0x79428980d08007 0x80c3a385cb0122 0xc3a0855f000e 0x1d0c39e82af0e8a) (w 0x1c03940038002 0xc60038074803f 0x252019c007010d 0x1c04e4037800e))) (q (q (w 0xf600380b08077 0x2ea01fc0070165 0x1c07c4047800e 0x1460038102809b) (w 0x47202bc0070235 0x1c03d405b800e 0x186003811e80bf 0x212034c007024d)) (q (w 0x1c09b4071800e 0x1d6003813c80e7 0x1e1a03bc007027d 0x1c0ee407b800e) (w 0x216003815280ff 0x55a043c00708c5 0x1c0ad4095800e 0x2760038166812f)))) (q (q (q (w 0x602053c00702f1 0x1c0c140ab800e 0x2c60038a46815b 0x63a059c0070271) (w 0x1c0cf40b5800e 0x2ee003815c816f 0x72a060c0070385 0x1c00940cd800e)) (q (w 0x33e00381fe8027 0x5c2068c0070309 0x1c10140d7800e 0x206003808081b3) (w 0x7ea06fc0070fe9 0x1c0de40e5800e 0x2e600380b881cf 0xd204dc0070135))) (q (q (w 0x1c0744035800e 0x20e003808281d3 0x62a076c0070399 0x1c18540f3800e) (w 0x37600380dc81f3 0x98207fc00703f9 0x1c07b4101800e 0x40e00381b681ef)) (q (w 0x792003c007009d 0x13e06c80cf0a26 0x402067c0010e79 0x172c0078b670742) (w 0x3c432876e801f 0x237a007c0cf07a2 0x3e00780cf07a2 0x663a3802b0031))))) (q (q (q (q (w 0xae1e8807d0e89 0xac3a380410e81 0x172c048804e8083 0x1043b2876f09ca) (w 0x1d12015c3d10056 0xf44015804180ba 0xc067800f0abe 0x3e06783d10e8a)) (q (w 0x860078021019d 0x1d14015c5cd0329 0x1cea027c0cf0042 0x82c001807d939e) (w 0x1d0c0078021009e 0x24c0cc80b08007 0xc397400f8c2e 0x1bbc1e980ce8007))) (q (q (w 0x27bc00d80028043 0x1d143a080030a56 0x7a00dc0cf07a2 0x225201fc1e5007e) (w 0x13e27e84910322 0xa2c40882dd1045 0x193c16a8507009e 0x1ad435e87a70d8e)) (q (w 0x8425b899d0d86 0xd7c18b800b09ae 0x39c00180b908d6 0x2e00d845d057a) (w 0xca40d38089068d 0xfa027c48f0922 0x74a01fc085034e 0x13c01f8afd042a)))) (q (q (q (w 0xf44005876f065a 0xd7c18b801d1106 0x33c2cd80b908d6 0xaf407380030a56) (w 0xf4446f801b08ba 0x13dc00c400b819e 0x15b4363864f051e 0x8400180cf0972)) (q (w 0x6c00287450016 0x2c292820b0abe 0x88c071400b8006 0x6e13887528033) (w 0x219200ec00b0e75 0x1d14000801d042e 0xb5400c8478803b 0x1bd427f80198606))) (q (q (w 0x128c00c402182c6 0x662b5801b09fe 0x8400c802f0415 0xae4012829d07ae) (w 0x2e400e80050ad6 0x2e00580cf0006 0x7400285250e81 0x104001c0030016)) (q (w 0x33c50a87488017 0xe001800b0572 0x6600583d1019d 0x1f4005800104a5) (w 0x143a080030032 0xc3a000c72f0016 0x1d1c15d80730346 0x3cc05c803b0e86)))))))) (q (q (q (q (q (q (w 0x20c00440038002 0x2e00080b9014e 0x8f438880f50355 0x1cf402c87490f8a) (w 0x157c3a283d112fa 0x35c09484970026 0x3e405c82bb018e 0x662c0800101e6)) (q (w 0xb243de80bd00bd 0x1d243e2840f120a 0x1d14015897d0e7a 0x4a400c873b0abe) (w 0x1d0c15d80c701ae 0x407980f90172 0x20400440038006 0x407c803b012e))) (q (q (w 0x2f403a80728033 0x12842af8a050e8e 0x1d0407c809f01e6 0x3dc00586ef0026) (w 0x4ea005c0030002 0xb5c50b847b063a 0x161408a811309ba 0x1a7435a812f0566)) (q (w 0x1a44388860d0d9a 0xa1434b868d0d16 0x1d1c10c85d10186 0x128c0c881a300e6) (w 0x1d1415c8571061e 0x1d0406b873d0016 0xa7405c80130076 0x14ac07c809f01e6)))) (q (q (q (w 0x407b80190006 0x9ec40181ce8017 0x2e401d81a300ea 0x6600080f901e6) (w 0x1d1400c807310c9 0xf4400dc00101e6 0x64039400b8016 0xf6a00cc00101e6)) (q (w 0x2c13288df02ee 0x7600c87470002 0xb3c05f8a7b0045 0x1ac420d841905b2) (w 0x64427f82f70902 0x128c18f80af0f9a 0xae450a830f0e92 0x643a3801d0036))) (q (q (w 0x4c01d87410e76 0xc00080f30172 0x1b403740038016 0x16c02381ab0e22) (w 0x374074800900e6 0x1d2400080a70ce2 0x17d400f400b8e7a 0x1bbc00080030076)) (q (w 0x1540c889288033 0x12a401d816b008e 0x400987410006 0x13404687008037) (w 0x189c388801b0032 0x1bbc2b686c7008a 0x40c3a4873d0016 0x4c3a080030952))))) (q (q (q (q (w 0x844551400b8002 0x5ac0148659038a 0x7c11282ab001e 0x193c31387a70cca) (w 0x1b1404f80a50142 0x2dcc49286c70d7a 0x1d2401d846100a6 0x1d0400184a90206)) (q (w 0x27438080010026 0x2e00583d30dde 0xb6c38880f500e9 0x2c14e80730d76) (w 0x4c3a080030952 0x1d2423087ab0002 0x2e3a387430206 0x1d0c005897f0e89))) (q (q (w 0x44102400b8e8e 0x89455187b90a76 0x193c3d386b511fe 0x118436386bd0d86) (w 0x13fc00184a5045e 0x1d14020856d001f 0x4c3a0800b094a 0x182008c0030002)) (q (w 0x91c388809f01ea 0x30439e87490b3a 0x8bc00883d109f2 0x1d0400187470016) (w 0x237c005c0010026 0x8f41fa80628023 0x17c16480a28033 0x6438880f50176)))) (q (q (q (w 0xf443a4873d028e 0x2c009874112fa 0x4427c800300a6 0x10ac066400b8002) (w 0x66000803b00ee 0x6404f824706cd 0x4427c800b0e86 0x400180130e82)) (q (w 0x6e404a88e08017 0x17c068807505ce 0x107455b401180c2 0x1d043a280410952) (w 0x4005873b0026 0x13e400040198006 0x2c464801b8032 0x7e1548742803b))) (q (q (w 0x16a00cc019003a 0xf840e4829d02d6 0x1cec25280c900a6 0x6c00580130e82) (w 0xc00c822f0002 0x2e005873a8033 0x400180130021 0x23e449b82428023)) (q (w 0x2d9a00dc7a7081e 0x4587807b00f2 0x16a00ec5cb0122 0x74055804700a2) (w 0xaac00d873d02c2 0x1b1432787c3044a 0x1c042b686c70d7a 0x12a43a1800b015a)))))) (q (q (q (q (w 0x38400987410006 0x219400080190e22 0x413486ef0082 0x12a423080148037) (w 0x2c3a280130e82 0x56001801b0002 0x103c04b87c50f79 0x3c4075873d0012)) (q (w 0x4452f85cd017a 0x5dc00f871112f6 0x6401d82650e86 0x2e00080150016) (w 0x15b4005855f001d 0x1d043a28041094a 0x2c00180010026 0x13e4429800a801f))) (q (q (w 0x27c038829d0006 0x3c4075800900ee 0x1c4413281770022 0x4007803b0032) (w 0x294045882e8003 0xe3e180a9147e 0x2aa403587790091 0x17fc48380028017)) (q (w 0x1914324864d0f16 0x1a3c06586228007 0x2aa411380490016 0xe16a8003108a) (w 0xc2005c0011201 0x2607280090136 0x1a4059809b01dd 0x246a007c0f701ca)))) (w 0x118002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(1,4685981954810124148761),(2,2040039),(3,42374010698603939561121821333847605288),(4,846763051407425576),(5,248),(6,1139536065151549495),(7,1144032515134300200),(8,252),(11,15200585529583575810053),(19,9187050559192185511960),(22,38387564223371075929112638),(24,12617810068),(25,10268876947),(26,11611185192),(27,10268876933),(28,819711762869067801),(30,12685041813),(32,2031742),(37,117655797940248),(38,16980091037),(43,1153060609606779037),(46,1032313),(47,12752183446),(50,136904500232375),(51,980547646868607261539073450007),(57,16980091054),(62,963826948797440025),(63,4575067281746162974748),(67,1026874047126118425),(71,4169401040060863979545),(76,4169428084752130695199),(77,11074052136),(90,77380661434346622783094932),(91,16979828883),(96,140204713124023),(98,572013784035090494),(105,1787976884513071108),(106,4575211414528572620828),(109,84122774044702),(111,10537345173),(118,128103373414440),(125,136904499978327),(127,139100503253032),(133,16710549528),(134,136904500322487),(154,995384038536683655),(178,77380661420850671200747726),(189,4169428084752600719382),(195,1860056472474837047),(224,508960090515537937),(261,983142),(278,8412679151501206798377),(290,123160135065756),(302,117658012811350),(330,631425893781194101271981383836),(343,16711950360),(346,122609975935006),(371,105015642783903),(378,77380661434346623051677854),(380,140204444622888),(390,139104932995112),(437,508960090381336636),(499,122609909522578),(572,4685968447862754230310),(575,4169459613798484131888),(646,140202699579596),(688,1867897),(748,463918594066292758),(818,3514697),(827,1867901),(846,3383655),(848,4169428084752130498582),(869,436899743067701265),(955,188023401332823),(973,13208332683068834242601),(1004,5866771764703841648776),(1015,1148557009912176828),(1027,140204713124072),(1030,139103053660317),(1035,77078356174462170833584300),(1037,3514711),(1068,193521630584924),(1087,1153061709319626942),(1105,3579082725447514095624),(1165,2064612),(1201,2064485),(1229,77380661294709194334920854),(1252,4685968444013859700798),(1255,463918594066292761),(1273,572019281996030039),(1308,140200551743647),(1326,16710811672),(1357,4685981958111478022175),(1376,72241545478794906656440368),(1429,1008928926910218396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733157 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x19da009c2e700bd 0x439f40158002 0x35426d802c8033 0x1a2a00dc5810936) (w 0xdac42c807f030e 0x2724115840b0036 0x66c1cc80c508fe 0x1d0c24d84ff08f2)) (q (w 0x64094858105aa 0x1cbc0058011061a 0x1d0439d859b001e 0x2a007c00b000a) (w 0x3d4009401994ba 0x1c44001872f01fe 0x1d0c1cc8a9b0e02 0x643a0873b061a))) (q (q (w 0x3c0058011000a 0x21c37740038e7a 0x2c00183d50002 0x8b43a5400f8e7a) (w 0x15ac001800f04ba 0x1582001c0010016 0xc343a1400f8002 0x4600a800b0e8e)) (q (w 0x82c0328039004d 0x2c000856b0772 0xc2008c0030022 0x27cc1054013806a) (w 0xc008800b0ad6 0xf443a240038e7a 0x1cba007c003001e 0x463a38001001a)))) (q (q (q (w 0xa007c00f0e75 0x5400783b90022 0x2c07d800e8007 0x1f62001c0010006) (w 0xc3a4400f81be 0x15ac1ea804a8023 0x201c48d40158016 0x101c0e040198002)) (q (w 0x6e01880b5053a 0x28e42da8ac10b65 0x1b84118801b006a 0x15cc1cc811102be) (w 0x1c442b287470b76 0x1d0c00287410132 0x1cfc1eb873d05f2 0x59200dc0010016))) (q (q (w 0x16543f782451656 0x266a00ec5bb0ae6 0xf4039855d07ce 0x6c019810f003a) (w 0x15943a385730b76 0x1cfc04c8711001e 0x126408587410e86 0x541dc873d0032)) (q (w 0xf5c17c800508be 0x3e000800b0022 0x16ec05a840702f5 0x36c01b809b12c6) (w 0x1d0c39e873f0d42 0xbe400280150e82 0x2f4005801107ae 0x62002c001001e))))) (q (q (q (q (w 0x2c008800501da 0xbe40098816800b 0x14377400f8002 0xa5404782b4800b) (w 0xc22187430e02 0x1b8402180068027 0x1b2c451887f05ea 0x20340f0850d013e)) (q (w 0x3c00483eb026a 0x2dc02b88170fde 0xe641ed8013009a 0xbe43a180fd0886) (w 0x16ec2b980050e5e 0x400580110e8e 0x1cf41e8800c800b 0x2c3978747000a))) (q (q (w 0x1600086770002 0x2c00880c11235 0x1dda002c001000a 0x206c00b80d300ce) (w 0xc7c351869d0cca 0x10452e85d90f36 0x82c0cb873f093e 0x4001800500ba)) (q (w 0x144e78086800f 0x17410580070002 0xee404340078006 0x1c397810b00ca) (w 0x1400080410e7a 0xabc02040078006 0x1f2004c0070006 0x174105872f07a2)))) (w 0x1400380090082 0x43402040058006 0xc0008007000a 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h42 h44 h58 h64 h92 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2733157 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1128,Z2371,Z3436⟩,⟨Z400,(R (R Z1392 u92 92) u123 123),(R (R Z2620 u49 49) u59 59),Z3742⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2812,(R (R Z3950 u42 42) u106 106)⟩,⟨Z924,(R u101 Z1996 101),Z3158,Z924⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),Z2411,Z3510⟩,⟨Z460,(R u32 Z1503 32),Z2652,Z3789⟩,⟨Z651,(R u36 Z1774 36),Z2852,Z4018⟩,⟨(R Z962 u17 17),Z2045,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z962 u17 17)⟩⟩,⟨⟨Z139,(R Z1232 u96 96),Z2432,Z3602⟩,⟨Z515,Z1545,Z2675,Z3861⟩,⟨Z723,(R u101 Z1889 101),Z2896,(R (R Z4117 u42 42) u106 106)⟩,⟨Z1001,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3295,Z1001⟩⟩,⟨⟨Z181,(R Z1339 u122 122),Z2541,Z3654⟩,⟨Z544,Z1571,(R Z2777 u53 53),(R (R Z3907 u42 42) u106 106)⟩,⟨Z810,(R u101 Z1938 101),(R u58 (R u57 Z2948 57) 58),Z4147⟩,⟨(R u85 Z1062 85),Z2276,Z3322,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1132 21),Z2383,Z3449⟩,⟨Z404,(R u21 Z1461 21),Z2633,Z3756⟩,⟨(R u108 Z595 108),Z1712,Z2823,Z3958⟩,⟨Z929,Z2009,Z3198,Z929⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1193 32),Z2415,Z3519⟩,⟨Z473,(R u32 Z1513 32),Z2656,Z3817⟩,⟨Z671,Z1808,(R Z2858 u117 117),Z4030⟩,⟨Z970,Z2052,Z3245,Z970⟩⟩,⟨⟨Z155,(R u121 Z1274 121),(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨Z519,Z1553,Z2682,Z3866⟩,⟨Z762,(R u37 Z1906 37),Z2908,(R (R Z4123 u42 42) u106 106)⟩,⟨(R Z1015 u28 28),(R u108 Z2201 108),Z3302,(R Z1015 u28 28)⟩⟩,⟨⟨Z284,(R (R Z1362 u25 25) u28 28),(R Z2588 u122 122),Z3661⟩,⟨Z548,Z1592,Z2792,Z3922⟩,⟨(R Z826 u96 96),(R u37 Z1959 37),(R u58 (R u57 Z2955 57) 58),Z4162⟩,⟨(R u21 Z1077 21),Z2325,Z3328,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1157 85),Z2389,Z3488⟩,⟨(R u65 Z434 65),(R u85 Z1484 85),(R Z2642 u123 123),Z3761⟩,⟨(R Z612 u92 92),(R (R Z1737 u33 33) u42 42),Z2838,(R (R Z3970 u42 42) u106 106)⟩,⟨Z936,Z2019,(R Z3205 u122 122),Z936⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1202 32),Z2420,Z3525⟩,⟨Z491,Z1517,(R u36 Z2661 36),Z3826⟩,⟨(R Z697 u16 16),(R (R Z1813 u97 97) u100 100),(R Z2881 u64 64),Z4055⟩,⟨Z980,(R u121 Z2102 121),(R Z3258 u123 123),Z980⟩⟩,⟨⟨(R u36 Z160 36),Z1288,(R u108 Z2466 108),Z3620⟩,⟨Z525,(R u32 Z1558 32),Z2691,Z3880⟩,⟨Z773,(R u37 Z1911 37),(R u121 Z2939 121),Z4129⟩,⟨(R Z1037 u92 92),(R u108 Z2255 108),(R Z3314 u96 96),(R Z1037 u92 92)⟩⟩,⟨⟨Z331,(R (R Z1366 u28 28) u59 59),(R Z2593 u122 122),Z3668⟩,⟨Z555,Z1598,Z2797,Z3930⟩,⟨Z898,(R u37 Z1971 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4166⟩,⟨(R u21 Z1085 21),Z2343,Z3339,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1167 85),Z2394,Z3500⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),Z2647,Z3776⟩,⟨(R Z644 u5 5),Z1765,Z2842,Z3978⟩,⟨Z946,(R u36 Z2028 36),(R Z3210 u122 122),Z946⟩⟩,⟨⟨(R u65 Z127 65),Z1220,Z2426,Z3575⟩,⟨Z502,Z1533,Z2665,Z3832⟩,⟨Z719,(R (R u36 Z1842 36) u44 44),Z2887,Z4064⟩,⟨(R Z985 u81 81),Z2170,(R Z3263 u123 123),(R Z985 u81 81)⟩⟩,⟨⟨Z173,Z1322,(R u108 Z2480 108),Z3641⟩,⟨Z532,(R u32 Z1562 32),Z2764,Z3886⟩,⟨Z804,(R u101 Z1934 101),(R u121 Z2943 121),Z4133⟩,⟨(R Z1041 u92 92),(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3318,(R Z1041 u92 92)⟩⟩,⟨⟨Z346,Z1384,(R (R Z2616 u49 49) u59 59),Z3719⟩,⟨Z559,(R Z1602 u96 96),(R Z2803 u117 117),Z3937⟩,⟨Z920,(R u101 Z1986 101),(R u121 Z3143 121),Z920⟩,⟨(R u85 Z1107 85),Z2358,Z3417,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1129,Z2375,Z3437⟩,⟨Z401,(R Z1393 u123 123),Z2627,Z3746⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2813,Z3951⟩,⟨Z925,(R u101 Z1997 101),(R u58 Z3175 58),Z925⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2412,Z3512⟩,⟨Z462,(R u32 Z1504 32),(R u36 Z2653 36),Z3791⟩,⟨Z660,(R u36 Z1775 36),(R Z2854 u117 117),(R (R Z4023 u42 42) u106 106)⟩,⟨Z967,Z2046,(R (R (R Z3234 u59 59) u61 61) u64 64),Z967⟩⟩,⟨⟨Z141,(R u121 Z1265 121),Z2435,Z3613⟩,⟨Z516,Z1546,Z2677,Z3862⟩,⟨Z724,(R u101 Z1891 101),Z2900,(R (R Z4120 u42 42) u106 106)⟩,⟨(R Z1011 u28 28),(R (R Z2195 u44 44) u59 59),Z3296,(R Z1011 u28 28)⟩⟩,⟨⟨Z184,(R (R Z1340 u92 92) u122 122),Z2560,Z3656⟩,⟨Z545,Z1572,(R Z2778 u53 53),Z3908⟩,⟨Z812,(R u101 Z1939 101),(R u58 (R u57 Z2950 57) 58),Z4150⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3323,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1133 21),Z2385,Z3452⟩,⟨Z405,(R u85 Z1475 85),Z2636,Z3758⟩,⟨(R u108 Z598 108),(R u36 Z1724 36),Z2824,Z3960⟩,⟨(R Z930 u81 81),Z2011,Z3199,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1197 32),Z2416,Z3521⟩,⟨Z476,(R u32 Z1514 32),(R u36 Z2657 36),Z3820⟩,⟨Z690,Z1809,Z2859,Z4033⟩,⟨Z971,Z2057,Z3246,Z971⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1277 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3617⟩,⟨Z520,(R u32 Z1554 32),Z2684,Z3868⟩,⟨Z764,(R u37 Z1907 37),Z2909,Z4124⟩,⟨Z1027,(R u108 Z2203 108),Z3304,Z1027⟩⟩,⟨⟨Z287,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2589 u122 122),Z3663⟩,⟨Z550,Z1595,Z2793,Z3923⟩,⟨Z883,(R u37 Z1961 37),Z3052,Z4163⟩,⟨(R u21 Z1078 21),Z2329,Z3333,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1158 85),Z2390,Z3491⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),(R Z2644 u123 123),Z3762⟩,⟨Z621,Z1757,Z2839,Z3971⟩,⟨Z941,(R u36 Z2022 36),(R Z3206 u122 122),Z941⟩⟩,⟨⟨(R u65 Z117 65),Z1214,Z2421,Z3564⟩,⟨Z496,Z1520,Z2662,Z3828⟩,⟨Z698,(R (R Z1814 u97 97) u100 100),(R Z2884 u64 64),Z4058⟩,⟨Z981,(R u121 Z2106 121),(R Z3259 u123 123),Z981⟩⟩,⟨⟨(R u36 Z161 36),Z1305,(R u108 Z2467 108),Z3632⟩,⟨Z528,(R u32 Z1559 32),(R Z2694 u100 100),Z3881⟩,⟨Z774,(R u37 Z1913 37),(R u121 Z2940 121),Z4130⟩,⟨Z1038,(R u108 Z2256 108),(R Z3315 u96 96),Z1038⟩⟩,⟨⟨Z334,(R (R Z1367 u25 25) u59 59),Z2594,Z3670⟩,⟨Z556,Z1599,Z2798,Z3932⟩,⟨Z899,(R u37 Z1972 37),(R u121 Z3132 121),Z4167⟩,⟨(R u85 Z1103 85),Z2344,Z3341,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1168 85),Z2399,Z3501⟩,⟨(R u65 Z449 65),Z1496,Z2648,Z3783⟩,⟨Z645,(R u36 Z1770 36),Z2849,Z3979⟩,⟨Z954,(R u36 Z2029 36),Z3211,Z954⟩⟩,⟨⟨(R u65 Z128 65),Z1221,Z2427,Z3577⟩,⟨(R Z507 u106 106),Z1536,(R u36 Z2666 36),Z3854⟩,⟨Z720,(R (R u36 Z1843 36) u44 44),Z2889,(R (R Z4114 u42 42) u106 106)⟩,⟨(R Z988 u81 81),Z2188,Z3291,(R Z988 u81 81)⟩⟩,⟨⟨Z175,(R (R Z1336 u92 92) u122 122),Z2485,Z3645⟩,⟨Z539,(R u32 Z1563 32),Z2765,Z3897⟩,⟨Z805,(R u101 Z1935 101),(R u121 Z2944 121),Z4141⟩,⟨(R u21 Z1044 21),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3319,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1389 u92 92) u123 123),(R Z2617 u49 49),Z3721⟩,⟨Z560,(R Z1603 u96 96),(R Z2804 u117 117),Z3938⟩,⟨Z921,(R u101 Z1987 101),(R u121 Z3144 121),Z921⟩,⟨(R u85 Z1108 85),Z2359,Z3432,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1130 21),(R Z2377 u106 106),Z3439⟩,⟨Z402,Z1447,Z2630,Z3747⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2814,Z3954⟩,⟨Z926,(R u101 Z1998 101),(R (R Z3182 u61 61) u64 64),Z926⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1187 32),Z2413,Z3514⟩,⟨Z470,(R u32 Z1511 32),Z2654,Z3792⟩,⟨(R Z669 u69 69),Z1785,(R Z2855 u117 117),Z4024⟩,⟨Z968,Z2047,(R (R Z3236 u59 59) u64 64),Z968⟩⟩,⟨⟨Z149,(R u121 Z1268 121),Z2437,Z3614⟩,⟨Z517,(R Z1547 u96 96),Z2678,Z3863⟩,⟨(R Z748 u16 16),(R u101 Z1895 101),Z2906,(R (R Z4121 u42 42) u106 106)⟩,⟨(R Z1013 u28 28),(R u108 Z2197 108),Z3298,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z189 u100 100),Z1341,(R Z2564 u49 49),Z3658⟩,⟨Z546,Z1573,Z2790,Z3914⟩,⟨Z814,(R u101 Z1941 101),(R u58 (R u57 Z2951 57) 58),Z4151⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2304 101),Z3325,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1142 21),Z2387,Z3458⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),Z2639,Z3759⟩,⟨(R u108 Z600 108),(R u36 Z1725 36),(R Z2829 u53 53),Z3963⟩,⟨(R Z932 u81 81),(R u36 Z2016 36),Z3200,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1199 32),Z2417,Z3522⟩,⟨(R Z484 u42 42),(R u32 Z1515 32),(R u36 Z2659 36),Z3823⟩,⟨(R Z692 u16 16),Z1810,Z2869,(R (R Z4039 u42 42) u106 106)⟩,⟨Z972,(R Z2058 u100 100),Z3253,Z972⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1280 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨Z521,(R u32 Z1556 32),Z2686,Z3874⟩,⟨Z771,(R u37 Z1908 37),Z2910,Z4125⟩,⟨Z1031,(R u108 Z2205 108),Z3307,Z1031⟩⟩,⟨⟨Z288,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2591 u122 122),Z3665⟩,⟨Z551,Z1596,Z2794,Z3924⟩,⟨Z894,(R u37 Z1969 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4164⟩,⟨(R u21 Z1080 21),Z2332,Z3335,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1159 85),Z2391,Z3495⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),(R Z2645 u123 123),Z3763⟩,⟨Z622,(R (R (R Z1759 u97 97) u100 100) u106 106),Z2840,Z3973⟩,⟨Z944,(R u36 Z2023 36),(R Z3207 u122 122),Z944⟩⟩,⟨⟨(R u65 Z118 65),Z1215,Z2424,Z3570⟩,⟨Z497,Z1525,(R u36 Z2663 36),Z3829⟩,⟨Z710,(R u36 Z1825 36),(R Z2885 u64 64),Z4061⟩,⟨Z982,(R u121 Z2109 121),(R Z3260 u123 123),Z982⟩⟩,⟨⟨Z162,(R (R Z1309 u25 25) u28 28),(R u108 Z2473 108),Z3635⟩,⟨Z530,(R u32 Z1560 32),(R Z2699 u100 100),Z3883⟩,⟨Z775,(R u101 Z1932 101),(R u121 Z2941 121),Z4131⟩,⟨(R Z1039 u92 92),(R u108 Z2259 108),(R Z3316 u96 96),(R Z1039 u92 92)⟩⟩,⟨⟨Z335,Z1378,Z2613,Z3680⟩,⟨Z557,(R Z1600 u96 96),Z2799,Z3933⟩,⟨(R Z906 u17 17),Z1983,(R u121 Z3137 121),(R Z906 u17 17)⟩,⟨(R u85 Z1104 85),Z2345,Z3352,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1169 85),Z2401,Z3505⟩,⟨Z455,Z1500,Z2649,Z3784⟩,⟨Z647,(R u36 Z1771 36),Z2850,Z3980⟩,⟨Z956,(R u36 Z2030 36),Z3231,Z956⟩⟩,⟨⟨(R u65 Z129 65),Z1224,Z2428,Z3578⟩,⟨Z512,Z1543,(R u36 Z2667 36),Z3858⟩,⟨Z721,(R (R u36 Z1844 36) u44 44),Z2893,(R (R Z4115 u42 42) u106 106)⟩,⟨Z989,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3292,Z989⟩⟩,⟨⟨Z178,(R (R Z1337 u92 92) u122 122),(R u121 Z2516 121),Z3652⟩,⟨Z541,Z1566,Z2767,Z3900⟩,⟨Z807,(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4144⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3320,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z1390 u92 92) u123 123),(R (R Z2618 u49 49) u59 59),Z3722⟩,⟨Z565,(R Z1604 u96 96),Z2806,Z3939⟩,⟨Z922,(R u101 Z1988 101),(R u121 Z3150 121),Z922⟩,⟨(R u85 Z1109 85),Z2365,Z3433,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1131 21),Z2382,Z3447⟩,⟨Z403,(R u21 Z1449 21),Z2632,Z3752⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2815,Z3957⟩,⟨Z927,(R u101 Z2000 101),Z3186,Z927⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1191 32),Z2414,Z3515⟩,⟨Z471,(R u32 Z1512 32),(R u36 Z2655 36),Z3816⟩,⟨(R Z670 u69 69),(R Z1791 u33 33),(R Z2856 u117 117),Z4026⟩,⟨Z969,Z2051,Z3241,Z969⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1271 121),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3615⟩,⟨Z518,(R Z1550 u96 96),Z2680,Z3864⟩,⟨(R Z749 u16 16),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2907,(R (R Z4122 u42 42) u106 106)⟩,⟨(R Z1014 u28 28),(R u108 Z2198 108),Z3301,(R Z1014 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),Z1358,Z2580,Z3660⟩,⟨Z547,Z1591,Z2791,Z3917⟩,⟨Z818,Z1957,(R u58 (R u57 Z2953 57) 58),Z4153⟩,⟨Z1076,(R u101 Z2313 101),Z3327,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),Z2388,Z3467⟩,⟨(R u1 Z417 1),(R u85 Z1482 85),(R Z2641 u123 123),Z3760⟩,⟨(R u108 Z604 108),(R u36 Z1728 36),Z2837,Z3965⟩,⟨(R Z934 u81 81),(R u36 Z2017 36),Z3204,(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1200 32),Z2418,Z3524⟩,⟨Z488,(R u32 Z1516 32),Z2660,Z3824⟩,⟨(R Z694 u16 16),Z1811,(R Z2880 u64 64),(R (R Z4054 u42 42) u106 106)⟩,⟨Z979,(R Z2060 u100 100),Z3257,Z979⟩⟩,⟨⟨(R u36 Z159 36),(R Z1282 u81 81),(R u108 Z2462 108),Z3619⟩,⟨Z522,(R u32 Z1557 32),Z2688,Z3875⟩,⟨Z772,(R u37 Z1910 37),Z2911,Z4126⟩,⟨(R Z1036 u92 92),(R Z2222 u123 123),(R Z3312 u96 96),(R Z1036 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2592 u122 122),Z3666⟩,⟨Z554,Z1597,Z2796,(R (R Z3929 u42 42) u106 106)⟩,⟨Z897,(R u37 Z1970 37),(R u108 Z3095 108),Z4165⟩,⟨(R u21 Z1081 21),Z2333,Z3337,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1166 85),Z2392,Z3496⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),(R Z2646 u123 123),Z3764⟩,⟨(R Z643 u5 5),(R (R (R Z1760 u97 97) u100 100) u106 106),Z2841,Z3974⟩,⟨Z945,Z2025,(R Z3209 u122 122),Z945⟩⟩,⟨⟨(R u65 Z126 65),Z1218,Z2425,Z3572⟩,⟨Z499,Z1532,(R u36 Z2664 36),Z3830⟩,⟨Z714,(R (R u36 Z1839 36) u44 44),Z2886,Z4062⟩,⟨(R Z983 u81 81),(R (R Z2112 u97 97) u106 106),(R Z3262 u123 123),(R Z983 u81 81)⟩⟩,⟨⟨Z172,Z1320,(R u108 Z2478 108),Z3639⟩,⟨Z531,(R u32 Z1561 32),Z2753,Z3885⟩,⟨Z776,(R u101 Z1933 101),(R u121 Z2942 121),Z4132⟩,⟨(R Z1040 u92 92),(R u108 Z2268 108),Z3317,(R Z1040 u92 92)⟩⟩,⟨⟨Z344,Z1381,(R (R Z2615 u49 49) u59 59),Z3716⟩,⟨Z558,(R Z1601 u96 96),(R Z2802 u117 117),Z3936⟩,⟨(R Z908 u17 17),(R u101 Z1985 101),(R u121 Z3138 121),(R Z908 u17 17)⟩,⟨(R u85 Z1106 85),(R Z2354 u42 42),Z3378,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1170 85),Z2408,Z3508⟩,⟨Z459,(R u32 Z1501 32),(R u36 Z2650 36),Z3787⟩,⟨Z648,(R u36 Z1773 36),Z2851,Z4017⟩,⟨(R Z959 u17 17),Z2031,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2430,Z3579⟩,⟨Z513,Z1544,Z2674,Z3860⟩,⟨Z722,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2894,(R (R Z4116 u42 42) u106 106)⟩,⟨Z990,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3293,Z990⟩⟩,⟨⟨Z179,(R (R Z1338 u92 92) u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3653⟩,⟨Z543,Z1569,Z2768,Z3902⟩,⟨Z808,(R u101 Z1937 101),(R u58 (R u57 Z2947 57) 58),Z4145⟩,⟨(R u85 Z1060 85),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3321,(R u85 Z1060 85)⟩⟩,⟨⟨Z389,(R (R Z1391 u92 92) u123 123),(R Z2619 u59 59),Z3724⟩,⟨Z567,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2811,Z3945⟩,⟨Z923,(R u101 Z1995 101),(R Z3155 u117 117),Z923⟩,⟨(R u85 Z1111 85),Z2369,Z3434,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
