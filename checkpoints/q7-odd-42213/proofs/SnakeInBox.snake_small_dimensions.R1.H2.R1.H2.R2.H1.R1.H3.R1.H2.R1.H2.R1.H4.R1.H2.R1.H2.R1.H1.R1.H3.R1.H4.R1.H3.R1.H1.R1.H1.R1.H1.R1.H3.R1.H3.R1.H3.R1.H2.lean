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
private def s2751466 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131953610063926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 132506252353681) (lf 141303956250849)) (node (node (lf 112711552868493) (lf 2064632) (lf 112711552868493) (lf 112711552868493)) (lf 97318524493969) (lf 53332689936415) (lf 3227975)) (node (lf 47832446984211) (lf 4228341815) (lf 132506789404901) (lf 10939924496)) (node (lf 10551960982613777367054) (lf 1477237857751449668) (lf 141303419363565) (lf 139648580960286))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 1540282755446259734) (lf 3547567)) (node (lf 10035389090457605734408) (lf 103915996995749) (lf 140202699579599) (lf 3539285)) (node (lf 118209782145171) (lf 140200551833775) (lf 1925347) (lf 92369177608216)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 1859763) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 15302656096) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 16644833432) (lf 3522845)) (node (lf 10403094675) (lf 105015642841255) (lf 17248821409) (lf 3408231)) (node (lf 10268893321) (lf 565315) (lf 9298240007368015970476) (lf 10469269532)) (node (lf 99517145063557) (lf 7449747535) (lf 139105067180221) (lf 13087604776))) (node (node (node (lf 2751602697) (lf 15772467302) (lf 2751602697) (lf 2751602697)) (lf 11745419407) (lf 123709890977949) (lf 3309867)) (node (lf 99516339626131) (lf 16845856923) (lf 13208364209916567142438) (lf 3506545)) (node (lf 33537050976269) (lf 5839052807) (lf 140203773452463) (lf 10603487262)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 141304358887647) (lf 1867956)))) (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 14698602707) (lf 3187075)) (node (lf 918828892453707908) (lf 132503030833321) (lf 69825364418591) (lf 3424585)) (node (lf 84023517546408279781031942) (lf 4228309023) (lf 132506789404841) (lf 117657408552976)) (node (lf 7010483411371519295630) (lf 1477237857751433224) (lf 141303419314385) (lf 1474723))) (node (node (node (lf 13221601413) (lf 2064579) (lf 13221601413) (lf 13221601413)) (lf 1433763) (lf 14967038103) (lf 3244303)) (node (lf 114910844559503) (lf 103366241173652) (lf 9371954918371161194702) (lf 3490135)) (node (lf 118209782145159) (lf 1144019321196298414) (lf 1639371844329750572) (lf 13087473688)) (node (lf 1335331) (lf 14027432133) (lf 17181909224) (lf 1925283))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 14967070875) (lf 3195173)) (node (lf 14161240211) (lf 104465887019158) (lf 130307766132901) (lf 3539303)) (node (lf 17044376608787) (lf 1728707) (lf 62129856897103) (lf 100066027552796)) (node (lf 125905692565637) (lf 5302181903) (lf 139104127525053) (lf 126455112319016))) (node (node (node (lf 92918464454791) (lf 139653412798566) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 139103322218653) (lf 3473719)) (node (lf 702645114753925252) (lf 4094009373) (lf 127008828350631) (lf 3187075)) (node (lf 86322065875085) (lf 98531217821735768159698950) (lf 9372026984762365821102) (lf 100066161770526)) (node (lf 127005338443943) (lf 6510223437) (lf 1153061709118554302) (lf 16107602032)))) (node (node (node (node (lf 1335443) (lf 1867843) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 6241689621) (lf 3260675)) (node (lf 113809185431687) (lf 1080961229026295952) (lf 140202833862871) (lf 3195211)) (node (lf 87421443301511) (lf 8523341855) (lf 136904835899561) (lf 131951059927056)) (node (lf 8191210140627843072142) (lf 1679555) (lf 8892402629997261095088) (lf 1335363))) (node (node (node (lf 1105927) (lf 15302574166) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 16711950551) (lf 3277079)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1585320401457348688) (lf 3375457)) (node (lf 13745439023113) (lf 4228358193) (lf 132507057823917) (lf 126454038577176)) (node (lf 1368227) (lf 14832738501) (lf 17114816731) (lf 2031779))) (node (node (node (lf 1122313) (lf 15436906598) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 6510321755) (lf 3375401)) (node (lf 1677893651) (lf 4228358203) (lf 1062975421309026468) (lf 3211631)) (node (lf 102815008792731) (lf 565253) (lf 110621361574202983892762670) (lf 123155772080156)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 1139548160517701820) (lf 16644374568))) (node (node (node (lf 92919001325701) (lf 2031851) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688745) (lf 1826911) (lf 3350935)) (node (lf 30238247673875) (lf 139100906021021) (lf 1044962122311188646) (lf 3383707)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 62129856913457) (lf 123155906297886)) (node (lf 127005875364007) (lf 6510223377) (lf 141304359002361) (lf 12214362166)))) (node (node (node (node (lf 1409359877) (lf 1925187) (lf 1409359877) (lf 1409359877)) (lf 1044928033423917192) (lf 52232641372183) (lf 3416479)) (node (lf 113810124955783) (lf 12550856883) (lf 140202833862815) (lf 3391821)) (node (lf 118207768879239) (lf 105015911309471) (lf 893035) (lf 85772107743256)) (node (lf 123705863954589) (lf 1794255) (lf 2056419) (lf 15033172003))) (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 16644833494) (lf 3473689)) (node (lf 7674638256168252833928) (lf 170428463505430) (lf 193520556802128) (lf 3490145)) (node (lf 153933305790472) (lf 175926021685296) (lf 139104127590573) (lf 16644243480)) (node (lf 1315075282931302404) (lf 14832738445) (lf 141304224768237) (lf 17046986878))) (node (node (node (lf 1677795333) (lf 2031844) (lf 1677795333) (lf 1677795333)) (lf 12819243183) (lf 6510321693) (lf 3522857)) (node (lf 1677893637) (lf 12819325107) (lf 61029808136231) (lf 3375473)) (node (lf 981886983818403986) (lf 1630279) (lf 140203907735759) (lf 131951865233436)) (node (lf 30239321546759) (lf 13893165199) (lf 210015244632158) (lf 1474627))) (node (node (node (lf 9887797121271134789636) (lf 17047576702) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288670225) (lf 53332690001999) (lf 3506497)) (node (lf 47830836387863) (lf 139100905906333) (lf 7584161895) (lf 3539327)) (node (lf 8117414157133615890572) (lf 5436399625) (lf 13577312605488510795824) (lf 15771877406)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 141304358969569) (lf 15302311990))))) (node (node (node (node (node (lf 1106053) (lf 16644489270) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 1080987069898670284) (lf 1157564759124345056)) (node (node (lf 95118293049477) (lf 17047683198) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849705) (lf 69825498701855) (lf 3342663)) (node (lf 47832447049751) (lf 4228341791) (lf 136904835916005) (lf 92368640737296)) (node (lf 105014166282395) (lf 1477224662940811272) (lf 141303419363505) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 2031683) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 14967038163) (lf 3383707)) (node (lf 114908697059469) (lf 103915996995733) (lf 122609976598687) (lf 3359063)) (node (lf 100615985488007) (lf 140200551833759) (lf 2056427) (lf 12080840728)) (node (lf 123705863938201) (lf 1679437) (lf 1728691) (lf 15436374118))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 14967087323) (lf 3359007)) (node (lf 14161191059) (lf 100617327796375) (lf 9445746397716005126304) (lf 3424615)) (node (lf 10268876937) (lf 581699) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 125906229469349) (lf 5436465167) (lf 141304224653533) (lf 117659019165736))) (node (node (node (lf 2751668233) (lf 131956831289446) (lf 2751668233) (lf 2751668233)) (lf 16040452263) (lf 139103053766813) (lf 3326251)) (node (lf 99516339658901) (lf 9224227824150620029082) (lf 128108608413863) (lf 3539313)) (node (lf 10478164998020038606868) (lf 6912794631) (lf 131407143362735) (lf 10940039198)) (node (lf 88859811120685952352403462) (lf 6510223439) (lf 141304358887615) (lf 15436513382)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 14430134419) (lf 3195139)) (node (lf 1171471) (lf 132503030833297) (lf 105785658223678075989245982) (lf 3457353)) (node (lf 87421443301523) (lf 8523341879) (lf 136904835915945) (lf 123154966773776)) (node (lf 8191075032088930599054) (lf 647245) (lf 141303419314353) (lf 12214255651))) (node (node (node (lf 11074183301) (lf 17046683715) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 14430036119) (lf 3490065)) (node (lf 114908697043081) (lf 99517749035156) (lf 9371954918371161129118) (lf 3539287)) (node (lf 6715326495144419672198) (lf 1144019321196298398) (lf 1639370194860736556) (lf 117657945423896)) (node (lf 303139) (lf 14832771277) (lf 17114833147) (lf 16107044899))) (node (node (node (lf 13355901063) (lf 16644833376) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 14698569883) (lf 3227941)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 1062977070778040516) (lf 3178861)) (node (lf 50029859676187) (lf 1859779) (lf 69826572574799) (lf 10469531676)) (node (lf 125906229436549) (lf 7449862223) (lf 1153060609606910172) (lf 11275165736))) (node (node (node (lf 92919001325703) (lf 16107044971) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715618958) (lf 139103053652125) (lf 3506487)) (node (lf 810733705035423876) (lf 1423171021246398492) (lf 131407143297191) (lf 3219847)) (node (lf 88521223348365) (lf 127008023109831) (lf 9372022478413690945710) (lf 10603749406)) (node (lf 100616656707719) (lf 7583965261) (lf 1153061709118423230) (lf 2031796)))) (node (node (node (node (lf 1597587) (lf 1867971) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 761877) (lf 3293443)) (node (lf 96217938927759) (lf 12282405043) (lf 123710025162911) (lf 3244363)) (node (lf 100615985504407) (lf 69823216705591) (lf 136905372803241) (lf 16644177936)) (node (lf 8191210140077751713934) (lf 1794253) (lf 9445818464107209818288) (lf 1597603))) (node (node (node (lf 1543577607) (lf 126458199326806) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 15101255833) (lf 3375385)) (node (lf 7674638247921714299016) (lf 34638307581975) (lf 1585320401457348688) (lf 3408225)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 139104396091597) (lf 10201423896)) (node (lf 1466531) (lf 15906480325) (lf 17114816699) (lf 2064419))) (node (node (node (lf 22541666164743) (lf 1867883) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 53332555816989) (lf 3424553)) (node (lf 1946329107) (lf 4094124059) (lf 1062977070777794724) (lf 3285391)) (node (lf 120407194837147) (lf 125907840311429) (lf 140203907735783) (lf 15302098972)) (node (lf 1368103) (lf 14027448463) (lf 1153060608667254972) (lf 16912810024))) (node (node (node (lf 92919001391241) (lf 2064491) (lf 92919001391241) (lf 92919001391241)) (lf 7583703087) (lf 53332690034775) (lf 3375425)) (node (lf 47830433718291) (lf 103915996946589) (lf 1071984270166769830) (lf 3441023)) (node (lf 8117414157133615939732) (lf 1035945575865442498) (lf 13577312605488510992464) (lf 15302115358)) (node (lf 127005338427527) (lf 7583965201) (lf 141304359002353) (lf 13087719478)))) (node (node (node (node (lf 2483200005) (lf 1597547) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 188022797295686) (lf 3449251)) (node (lf 927837190414786694) (lf 12282388627) (lf 140202699612375) (lf 3359055)) (node (lf 118209782161559) (lf 140200551866551) (lf 909419) (lf 86871619387416)) (node (lf 88521357598865) (lf 1925327) (lf 2056403) (lf 15033720928))) (node (node (node (lf 4765048839) (lf 16644751446) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 15034138776) (lf 3490073)) (node (lf 1543675923) (lf 170427993604118) (lf 15101321437) (lf 3514795)) (node (lf 153933305774088) (lf 21475344432) (lf 130307497500845) (lf 16912678936)) (node (lf 99517413531813) (lf 15906480269) (lf 141304224768221) (lf 12080971816))) (node (node (node (lf 2751537157) (lf 2064612) (lf 2751537157) (lf 2751537157)) (lf 11879702671) (lf 53332555702301) (lf 3162411)) (node (lf 1946329093) (lf 12819325083) (lf 1612349146718330950) (lf 3441009)) (node (lf 981886983952621714) (lf 5839118407) (lf 140203907735727) (lf 16644276252)) (node (lf 56628540153895) (lf 16040845519) (lf 210015244632126) (lf 1597620))) (node (node (node (lf 86321394720901) (lf 16644964464) (lf 86321394720901) (lf 86321394720901)) (lf 7583703081) (lf 69825498701911) (lf 3522881)) (node (lf 30238247673863) (lf 851282596235411612) (lf 62129454243881) (lf 83572547584016)) (node (lf 1302559) (lf 7047094341) (lf 13577312605488242360368) (lf 131951999451166)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 141304224751857) (lf 126456051843126))))) (node (node (node (node (node (lf 1204357) (lf 16912924726) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 1008921229322190992) (lf 1157564758855909600)) (node (node (lf 112711552966797) (lf 17047715966) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849681) (lf 69825364451415) (lf 3375433)) (node (lf 47832446984199) (lf 8523341883) (lf 128108608659625) (lf 12080775184)) (node (lf 105014032031887) (lf 1477237857080344584) (lf 141303419347177) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 2031811) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 14430134471) (lf 3293449)) (node (lf 88520417992841) (lf 103915996881045) (lf 140202699579551) (lf 3424599)) (node (lf 118208171532423) (lf 140200551768223) (lf 1941613) (lf 100065759117336)) (node (lf 1008894837821505688) (lf 7315529805) (lf 137454121795762) (lf 1925155))) (node (node (node (lf 11208351879) (lf 15033262176) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 14832853203) (lf 3522847)) (node (lf 14161207443) (lf 105015642742935) (lf 15504023779) (lf 3457383)) (node (lf 720660063086346376) (lf 1614019) (lf 1957999) (lf 92369446043676)) (node (lf 125905424130181) (lf 6375989319) (lf 141304224653501) (lf 123156577386536))) (node (node (node (lf 79790579942186610048679940) (lf 16644882534) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226767) (lf 139103322218701) (lf 3359031)) (node (lf 99516071190661) (lf 1548349) (lf 131407143526599) (lf 3252619)) (node (lf 88521223397525) (lf 56630687948871) (lf 140203773255855) (lf 92369580261406)) (node (lf 100617059377319) (lf 7583965263) (lf 140204578693311) (lf 1474667)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 14698569875) (lf 3227907)) (node (lf 9961593105864873598982) (lf 1080961229026328744) (lf 140202833862875) (lf 3490121)) (node (lf 100615582834835) (lf 4228243487) (lf 136905372803301) (lf 15302000656)) (node (lf 8191210140627843104918) (lf 12175328519692063703106) (lf 9445818464107210014928) (lf 12215148598))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 122609976533143) (lf 3178773)) (node (lf 114910844559501) (lf 846776247694688404) (lf 1843297) (lf 3211615)) (node (lf 7895918115861830975622) (lf 1144019321196232862) (lf 139104396091621) (lf 123155503644696)) (node (lf 319523) (lf 15906513101) (lf 16980599003) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 16913268832) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3309863)) (node (lf 1220629) (lf 104465886920854) (lf 1062977070778040484) (lf 3309933)) (node (lf 10404369013426501148690) (lf 1613893) (lf 69826438291535) (lf 13087506460)) (node (lf 6641602578041397330052) (lf 100949364644900102929432590) (lf 1153060609606910140) (lf 15771959336))) (node (node (node (lf 84122371432581) (lf 16108052592) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 1008927827197264028) (lf 3522871)) (node (lf 1237015) (lf 103916399665309) (lf 1071984270166999238) (lf 3416479)) (node (lf 121506572181645) (lf 118211393151111) (lf 1974385) (lf 13087522846)) (node (lf 127005875314855) (lf 62128917192781) (lf 1153061708313116862) (lf 2064564)))) (node (node (node (node (lf 873787397950718084) (lf 15435874371) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 186923151294484) (lf 3326211)) (node (lf 113810124972175) (lf 12550840499) (lf 140202833862863) (lf 3293515)) (node (lf 118208171548823) (lf 69823216705567) (lf 1080992019110461608) (lf 16912613392)) (node (lf 88521357631641) (lf 1925325) (lf 9445818464106941382832) (lf 14362001443))) (node (node (node (lf 4764803079) (lf 14362173526) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 16711868569) (lf 3408153)) (node (lf 7674638256168252850316) (lf 1396149973036613654) (lf 193520556818524) (lf 3440993)) (node (lf 153933305790484) (lf 175926021685296) (lf 139104396091565) (lf 15771828248)) (node (lf 1859747) (lf 13758931085) (lf 16846119099) (lf 2064547))) (node (node (node (lf 1677795335) (lf 1925348) (lf 1677795335) (lf 1677795335)) (lf 7449468967) (lf 6241869853) (lf 3457321)) (node (lf 15944596496389) (lf 12819341499) (lf 1892455) (lf 3309935)) (node (lf 120407060603027) (lf 112163408068740) (lf 132507192058063) (lf 126454307012636)) (node (lf 30239724216359) (lf 14966972615) (lf 2089087) (lf 139649252048936))) (node (node (node (lf 684626317392527492) (lf 2064619) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288703017) (lf 69825498701915) (lf 3440961)) (node (lf 17044108140551) (lf 139100905971885) (lf 1071983720075411622) (lf 3473791)) (node (lf 8117414157133615939724) (lf 963883583311200390) (lf 13577312605488510992432) (lf 126454441230366)) (node (lf 127005875298439) (lf 62128917192721) (lf 141304359002337) (lf 117659958689846)))) (node (node (node (node (lf 4630683653) (lf 1925315) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 188022797295638) (lf 3482023)) (node (lf 927837191354310790) (lf 12550824083) (lf 122610245099679) (lf 3375445)) (node (lf 100615985488019) (lf 140200551866527) (lf 1941739) (lf 10200834072)) (node (lf 123705863954585) (lf 1794243) (lf 2056371) (lf 1867811))) (node (node (node (lf 9597689991) (lf 16913186902) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 136354475983000) (lf 3522841)) (node (lf 1812127763) (lf 1396149973036613654) (lf 17248821471) (lf 3539297)) (node (lf 10268893333) (lf 21475328048) (lf 139104127393965) (lf 139648178307096)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 141304224768189) (lf 100066832859176))) (node (node (node (lf 22541666230281) (lf 17047519358) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 6241755165) (lf 3244331)) (node (lf 10182728842672787832836) (lf 16845889723) (lf 1612349146718330918) (lf 3457393)) (node (lf 1286173) (lf 6912860231) (lf 132507191861423) (lf 16912711708)) (node (lf 56627600613383) (lf 16040714383) (lf 210015244501054) (lf 14362771542))) (node (node (node (lf 95118293082253) (lf 16913399920) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 53332690001951) (lf 3547567)) (node (lf 47830433718279) (lf 1135011022429847708) (lf 7047274537) (lf 85771570872336)) (node (lf 52231030431767) (lf 5436383241) (lf 13577312604388730732592) (lf 16644292638)) (node (lf 1384489) (lf 132506252353741) (lf 141304224751841) (lf 12214689846))))) (node (node (node (node (node (lf 1335429) (lf 139650191573046) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 1080987069898670224) (lf 3162371)) (node (lf 918828891648401540) (lf 97318390276241) (lf 69825364418639) (lf 3408201)) (node (lf 84022336846697872777953286) (lf 4228309039) (lf 136905372803303) (lf 13087408144)) (node (lf 105014031999119) (lf 1477237857751449608) (lf 141303419347121) (lf 1474595))) (node (node (node (lf 11074117765) (lf 2064451) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 14967038151) (lf 3244301)) (node (lf 97317584773263) (lf 103366241173668) (lf 140202699514015) (lf 3473751)) (node (lf 118209782210711) (lf 860289795624386718) (lf 62129722466349) (lf 10201096216)) (node (lf 1008894837687255184) (lf 100344827939109294114897932) (lf 17249018089) (lf 1335403))) (node (node (node (lf 13355835527) (lf 15772418144) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 14967070931) (lf 3178789)) (node (lf 12013756563) (lf 104465887019174) (lf 8634112179769926238370) (lf 3506535)) (node (lf 1269787) (lf 1630403) (lf 69826572574823) (lf 12080873500)) (node (lf 125906229502117) (lf 7449731143) (lf 141304224522429) (lf 15302197288))) (node (node (node (lf 84122371432583) (lf 16913317990) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 123709890863261) (lf 3424567)) (node (lf 99516339626117) (lf 4094124061) (lf 131407143526567) (lf 3449251)) (node (lf 121506840682651) (lf 56630687883271) (lf 8855513644349823500462) (lf 12080889886)) (node (lf 96218610196615) (lf 62128917192783) (lf 1153061709118554334) (lf 1925300)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 981902380672499858) (lf 3252619)) (node (lf 87420906365063) (lf 1080961229026328720) (lf 123710025195679) (lf 3539273)) (node (lf 118207768879251) (lf 8523341871) (lf 132506789388457) (lf 126453501706256)) (node (lf 8191210140627843104910) (lf 1695949) (lf 9445818464107210014896) (lf 1597475))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 999917328870719638) (lf 3211543)) (node (lf 6493974569610265067656) (lf 103366241058964) (lf 53332690051153) (lf 3318163)) (node (lf 1253401) (lf 1144019320927797406) (lf 132507057823949) (lf 15302066200)) (node (lf 1351843) (lf 14027432077) (lf 16980598971) (lf 2031651))) (node (node (node (lf 7305658333200028598407) (lf 139653010145376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 1810525) (lf 3326247)) (node (lf 15944596496403) (lf 855784546461073558) (lf 1044961022799544484) (lf 3342701)) (node (lf 87421711769747) (lf 630853) (lf 110620845065368920025317422) (lf 117658213859356)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 1153060609606779068) (lf 131952670539816))) (node (node (node (lf 92918464454789) (lf 2031723) (lf 92918464454789) (lf 92918464454789)) (lf 3288719401) (lf 1135028616763637916) (lf 3277117)) (node (lf 17044108140563) (lf 139100906021045) (lf 1071984270166999206) (lf 3359103)) (node (lf 121508719730829) (lf 127007486173319) (lf 62129856946225) (lf 117658348077086)) (node (lf 127004935774343) (lf 7584096337) (lf 1148555359906676926) (lf 17047126142)))) (node (node (node (node (lf 1089541) (lf 15436636262) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 1761367) (lf 3350935)) (node (lf 96217938911367) (lf 12148170899) (lf 123710025097375) (lf 3342667)) (node (lf 100615582834823) (lf 69823216672799) (lf 1117024664621465768) (lf 139647641436176)) (node (lf 88521357631633) (lf 1695939) (lf 9445818463007429755056) (lf 14362632278))) (node (node (node (lf 2617434119) (lf 15772336214) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 16711950489) (lf 3424537)) (node (lf 7674638256168252850312) (lf 170428463505446) (lf 193520556818512) (lf 3473761)) (node (lf 1261021641035644936) (lf 21475344444) (lf 139104127590605) (lf 131951596797976)) (node (lf 1351717) (lf 15906611405) (lf 9372081034554964132026) (lf 17046683683))) (node (node (node (lf 22541666164741) (lf 16107995248) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 6510321741) (lf 3506473)) (node (lf 1946361877) (lf 16845873339) (lf 61029942616103) (lf 3342703)) (node (lf 981871590655615122) (lf 125357547602052) (lf 132507192058031) (lf 10469859356)) (node (lf 56628003282983) (lf 16040714439) (lf 69826438225983) (lf 12215287862))) (node (node (node (lf 756688309476966532) (lf 17046683755) (lf 756688309476966532) (lf 756688309476966532)) (lf 7583703085) (lf 53332690034719) (lf 3473729)) (node (lf 30238650343447) (lf 139100905971869) (lf 1908841) (lf 3506559)) (node (lf 8117414155484147122316) (lf 1035941177349128326) (lf 111225344864161882050265136) (lf 10604077086)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 141304358969585) (lf 123157516910646)))) (node (node (node (node (lf 9463472261) (lf 16107044931) (lf 9463472261) (lf 9463472261)) (lf 385069) (lf 188022327394326) (lf 3514795)) (node (lf 10035389090457605750792) (lf 6863008549520194945170) (lf 140202699612319) (lf 3391829)) (node (lf 118208171532435) (lf 105015642808479) (lf 1958123) (lf 10939990040)) (node (lf 123705863954577) (lf 1925339) (lf 1859795) (lf 1867939))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 16644751512) (lf 3293467)) (node (lf 10134659219) (lf 1396149973036613654) (lf 17248821457) (lf 3359079)) (node (lf 10805780631) (lf 1597507) (lf 8855504637150434525356) (lf 86871887822876)) (node (lf 125905692598437) (lf 5436465223) (lf 139105067180253) (lf 11274838056))) (node (node (node (lf 1677860873) (lf 15435915366) (lf 1677860873) (lf 1677860873)) (lf 12819226791) (lf 139103322218715) (lf 3260715)) (node (lf 99516071190675) (lf 12550824091) (lf 1612345848116068390) (lf 3482023)) (node (lf 33537051025429) (lf 6912925767) (lf 140203773452495) (lf 139648446742556)) (node (lf 56628540137479) (lf 8781650092566125265038) (lf 1720444884026638398) (lf 15033860192))) (node (node (node (lf 112710479126669) (lf 139654083887216) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 69825498701903) (lf 3211591)) (node (lf 47832447000599) (lf 1564735) (lf 7584161833) (lf 86871082516496)) (node (lf 10551960982613777399830) (lf 7046995977) (lf 132507192107241) (lf 16912728094)) (node (lf 57727649128487) (lf 123709085556881) (lf 141304224686305) (lf 15772074038))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a443c309066d 0x11e420d488986be 0x1b9c35a436586ca 0xb22446c6371117) (w 0x704157488f8526 0x12c1ef489181ce 0x9740ad84970322 0x1082449c22b04b2)) (q (w 0x4e431986230d46 0x225e37886a2912b 0x1b1426f48998d0a 0x108444dc6a70c3a) (w 0x10861af84fd03b6 0x18cc44ec6f10cc9 0x4d4450c2b9113f 0xed41d881769147))) (q (q (w 0x229e2d084ee914b 0x176a454c0ff0269 0x24405948ab8a8e 0x18ca456c3a10112) (w 0x22c620e88af912e 0x1a9430d86f30bb9 0x22d608182b89167 0x5245bc5ab0b95)) (q (w 0x1bba45cc0df01ca 0x40c20f48bb8de2 0x22ce459841c917b 0x22da45fc1030912) (w 0x1fb43f788b78be2 0x14b43f048c18fd6 0x1a72461c7e90fda 0x106c20a86a30de2)))) (q (q (q (w 0x1a463758690918b 0x1ac2463c5ab0b9d 0x232e37788c98de2 0x1b7c35348cd896e) (w 0xc8c16648cf8d8a 0x234e19182c891a3 0x1acc46ac6ed0d3d 0x236646486a291af)) (q (w 0x7b427848db8836 0x237e35d86b891bb 0x238e25b88e18cf2 0x187c37b48e58672) (w 0x23610f808c91cf 0x177210fc5ab0b99 0x1bc433948e98616 0x23b62fa88c691d7))) (q (q (w 0x19ca083c62f020d 0xcec15b862f913a 0x23c60ca818a91df 0xada479c3bb0ba1) (w 0x14942e848f58cca 0x1bc436c48f7889e 0x174a47dc6bf11f3 0x16742e648fd8a5a)) (q (w 0x2406317833a91ff 0xe3433086af0d29 0x7ac16549038442 0x241e14b82a8920b) (w 0x198a1e4c3c90835 0x173a331c2210c2e 0xbfc19d490985ee 0x2436470833a9217))))) (q (q (q (q (w 0x209400a490f896e 0x14cc2e948258f62 0x12e2489c46b1223 0x7b4279491591ae) (w 0x246617b82a8922f 0x8c248dc1e50599 0x23ac377431b8636 0x247e2f885a8923b)) (q (w 0x24860d181950ee1 0x248e0d781b10431 0xe82492c6f10d7d 0x1984110492788c6) (w 0x1bbe47c86ee8cc3 0x113247cc4691211 0x22aa0aac40d02aa 0x1db400a4929923a))) (q (q (w 0xb2c3c6476d8ec6 0x2462495c1b10366 0x43400a49198526 0x24b64168807022e) (w 0xcda497c22b053d 0x164430149318c5e 0x9ec47745438a86 0x17ec41f88390616)) (q (w 0x18bc15a49338be2 0x23d631188f4856b 0xada49ac30b11dd 0x24c415b49378616) (w 0x1b9c33a49318616 0xecc2a049398ca6 0xf5422484a89277 0x16920c4c1910312)))) (q (q (q (w 0x1aa420d44498b6a 0x11ec15b866b0c3e 0x1b9c352493d8616 0x106c4a0c6f3127f) (w 0x2516188833a9287 0x1ad44a3c6e70d11 0x252e25b83871293 0x16ac2f3494d80c2)) (q (w 0x199e3738666929f 0x25462ee82b70de6 0x1cba4a9c6e50c19 0x91c2a049558996) (w 0x8724abc4cb099e 0x25662a08241048e 0x194a4adc2f50461 0x80c36d895d8dce))) (q (q (w 0x133c29281b70afa 0xbbc4ad495f8996 0x1a4a4b0c2a912b7 0x254e1c6800112a6) (w 0x258e30d86a50835 0x169416482dd0b6d 0x232433249658536 0xc2423e82bf096e)) (q (w 0x188c33282ba9193 0x25a614982aa92cf 0x25524b5c47b0835 0x1a1a4b6c34d0a4a) (w 0x10ea343c69f0dda 0x25c6256896f882e 0x82c12084cd0e5d 0x82e12b8291051e)))))) (q (q (q (q (q (w 0xa1c11882950e45 0x16b42d287350362 0xa4612b84e90812 0x7dc4b9c2930e45) (w 0x6c412b820b0522 0x16942fd84e3009a 0x25c439584090b5a 0x19cc19d420b89d2)) (q (w 0x25d649a87248523 0x25ce0e9827b12e6 0x170c00a81550111 0x133c26581c5037e) (w 0xd34028872f0166 0xd641a38381070e 0x23d434249778b5a 0x7b4392830b12ee))) (q (q (w 0x74c0d889730e42 0xfbc27484e3009a 0x74c0f6897492e7 0x11340a9871892eb) (w 0x1ad425c844f08b2 0x120c344871b0c36 0x1c84030894d070e 0x25cc37d827f12ea)) (q (w 0x17c439e83590416 0x16942fd873707de 0xdac1d084090b5a 0x25c439583470e6a) (w 0x118c226420b89d2 0x54c38d494d82a6 0x1164241844d0e32 0x25ce25c84b7089e)))) (q (q (q (w 0xc2c4b988f50d61 0x13fc39081ed0e4a 0xe8420485ad0416 0xdac39a81d3068e) (w 0x17c439e89710e56 0x82e2fd873707de 0x74c0f689370e49 0xe044b6857c92e7)) (q (w 0x25cc39084ff04f6 0x187433286890dba 0x1ad435b86230c36 0x13a427183590d62) (w 0x132a4b6c73707de 0x25ce1a6872f0a6e 0x13324bac30b0675 0x16bc2d249778a6e))) (q (q (w 0x8c44bdc29d12f3 0x13341a981bf002a 0x1cbc4bec5370996 0x1340d8834703d2) (w 0x25fe27184e90e6a 0xcec2ebc5d7096d 0x19d435a86db0af6 0x9ec1c086890c36)) (q (w 0x10944bf872109fe 0x138c1ac820b12e6 0x1cf44b8872b09d2 0x17ec39b83ef0be2) (w 0x25ce0cb81908417 0x100c1d483ad12a9 0x138c256820b12ab 0x25c4395836b09d2))))) (q (q (q (q (w 0xbe4118420b8bf6 0x12b44aa497f85e2 0x249e235892692ab 0x5429e802d0779) (w 0x54406083a10462 0x25fc0bc817502a6 0x16b40aa4981924e 0x1fc03d83a1002a)) (q (w 0x12e24c1c9271302 0x1cdc1f7845912da 0x1c640cb898292db 0x26c04e895512da) (w 0x6c41a3820b04c2 0x1cd427484e3009a 0x17ec4b8872b06d6 0x932105c5f10e7a))) (q (q (w 0x30411880150056 0x17440bc81750b5e 0x100c1d683af0152 0x26c04e897f1306) (w 0x2a649381b104c2 0x12dc201c8cb0bb9 0xca24aac3110906 0x25b60c8818b05b6)) (q (w 0xaba30ac6170c29 0x161c49d461785ca 0x133410e84cf0482 0x16c42d245878386) (w 0x15041138603053e 0x255c2048355000a 0x8c249dc5870742 0xaac15483190486)))) (q (q (q (w 0x16924c1c293111e 0x82c39d49858532 0x261e35d86a88417 0x54483c0e1120d) (w 0x38448c49899122 0xb2417f85dc9317 0x263e14c8230931b 0x1c924c8c0e71231)) (q (w 0x1694379829311d2 0x1a9422385ad0c36 0x11c420b841b0952 0x109c39544478e7a) (w 0x1c8c39d85f1088e 0x12b410583d506b2 0x16b42d2420b89d2 0xe8429e8230888f))) (q (q (w 0x174c2e785ad0b5e 0x16a2254c92712fe 0x82e105899389c6 0xcda4cac3ef096d) (w 0x266625a899791c2 0x12e246dc8db0969 0x236425a499b87de 0x267e21385e6933b)) (q (w 0x19ac30f86a9083d 0x19ac15d49a1857a 0xcea354c6a90c3e 0x16cc11849a384f6) (w 0x195c13d8206934b 0xfbc1c3868d0c3e 0x269e031861f89fe 0x1a324d4c6210d1d))))))) (q (q (q (q (q (q (w 0x26b632b89ab8d76 0x18f24d7c207070e 0x26c609d863d8c42 0x1d1a4d9c3f5096d) (w 0x183400049b581ae 0x1a1c1c1460d8c1e 0x269c42b460f882a 0x5440c646878f8e)) (q (w 0x17602e8138936f 0x164401783a906a9 0x102422449b9899a 0x14bc11883a11377) (w 0xb224dec51d0a62 0x26fe0d881f1131e 0x7c44df82c11379 0xb0628e85310362))) (q (q (w 0x25924dcc9b90995 0x541aa8393072a 0xb0426584cd005e 0xe4e06684148583) (w 0x194a4b2c293054d 0x222e25c86539116 0x26fc14c82dd0b49 0x26f60f881b10462)) (q (w 0x19b24e0c6210cb1 0xa5c00a466d8c42 0x27160f482309387 0x271e1f784ff070d) (w 0xfbc30749c980c6 0x272e0e389648c1f 0x133c01283b306a9 0x27360e18587099a)))) (q (q (q (w 0x8024e7c9490971 0x1c4413c83f11116 0x1fa2445c0630c3e 0x16924e8c0630c3e) (w 0xe024e9c5b3053a 0x197411049d587de 0x275e03183848cbb 0x8c2349c6930719)) (q (w 0x270a4ecc2f305da 0x270e15782a90382 0x1adc36ec6df0db9 0x277625c857d13b7) (w 0x277e42d85f110b9 0x27862f885f710f9 0x278444285fb10fd 0x216c2d5899e93c7))) (q (q (w 0x267e4ef84eb10ba 0xecc1aa80251275 0x8c249dc4cd099e 0x7140df801513a6) (w 0x7b40f484251276 0x278c2fb89a70fa6 0xd1c43a88850b52 0x74c0d884ad06b2)) (q (w 0xdac27484e3009a 0x8c4205897a9277 0x25ee0e281bf002a 0x10242d282950fdd) (w 0x14e429b82310742 0x7a44bd84cd0b72 0x17c443c89a70faa 0x6c41ac834713c6))))) (q (q (q (q (w 0x13a4271804d03a6 0x16a44cf893b06d6 0x1dc059493b89c6 0x267e01783a9076a) (w 0x19ec2be86210dc5 0x19d433389368c43 0x279601582a893a7 0x1c0c3a289730ec9)) (q (w 0x12dc13f84590906 0x19cc358833b0972 0xc2c15b86650c46 0x7dc3de826104be) (w 0x1da4b9c1d30362 0x7243e340778046 0x116406b860e93cf 0x26041de8745069a))) (q (q (w 0x16ec2d6832d0742 0x5414d85a50592 0x101c381805f13ce 0x12b41ac8347015e) (w 0x91411e82270f9a 0x71c3e343bd848e 0x262c3dd40eb81d6 0xcb40c180cb01d6)) (q (w 0xd1c00a829b0592 0x269c4f34183844e 0x3ac065440783a6 0xb24054809d030a) (w 0x540c1829b077a 0x25cc0f889bd080e 0x12b41ac89a70f9a 0x17ec2ea81d30362)))) (q (q (q (w 0x10941f78077084e 0xdac49d89930856 0xd1c02684e90416 0x3ae12182a880ef) (w 0x16e40fb892f0b49 0x72426581cb137a 0x60e0d88005005e 0x267c3ac84591115)) (q (w 0xe84130825701c2 0x16b40fb84cb0552 0x16944de85b90b7a 0x544e88297038e) (w 0x1f3c43686870306 0x6c41ac834700ee 0x82c274804d03a6 0x264c2fd81b706d6))) (q (q (w 0x1de27184250856 0x6ec14b89790461 0x14741aa84ca8307 0x16920e4c97b072a) (w 0x1f8414b81830a46 0x6c41a380150392 0x7a427484e3009a 0x7040e287e08307)) (q (w 0x109403b81830393 0x60e2fd85a880ef 0x24da1dec4e30fd2 0x16ee31184078cca) (w 0xbdc3ac460f8c66 0x222e06680d71386 0x8c42d782950b49 0x17c10e8711050e)))))) (q (q (q (q (q (w 0x183c445813b00a2 0x17ec4368801084a 0x6c41a383bd0b52 0x24ec274804d03a6) (w 0x7a40f680770416 0x16f42d243bd89c6 0x1ffc118488b854e 0x6c417282f51262)) (q (w 0x240449b492f83a6 0x133c49a87f892e7 0xd1c49789c3005a 0x25e602681d30362) (w 0x270c13680210439 0x6c41a3892f12f2 0xa5c14a8015009a 0x1340d883471116))) (q (q (w 0x2a6054896c9117 0x18e4497c6df0d15 0x2a60cb80a892f3 0x29605380a50439) (w 0x11641a684cf0ea5 0x1ad41f784b90706 0x187434586370c36 0x29e4da813b0c72)) (q (w 0x169416f82d90319 0x87414382310b5e 0x2a405280a700a2 0x17542b684ad0136) (w 0xd640d88347009a 0xb7c16c8192814b 0xa7a054c5af0b4a 0x20412640c7818e)))) (q (q (q (w 0x13341d0870d050e 0x16942dc85bd0b5a 0xca41188193018e 0xd1c2ea80a50152) (w 0x932040c1b11116 0x144053897f00fa 0x25ca052c287043a 0x1fe410e830b04da)) (q (w 0x169414e801500de 0xd1c05282310b5e 0x24d43eb40a586b2 0x1bc059826d014f) (w 0x14fc00a83bb075a 0x74c0d88227053a 0xe82054c56d03da 0x8c4063853d089a))) (q (q (w 0x170c2dc85a50152 0x74c0d88347014a 0x2740f684e909c6 0x8c204ec04d03d2) (w 0x14e422685a505be 0x13341d085c30b72 0x27438640a592fa 0xd1c0268081014a)) (q (w 0x13a40f681e91116 0x222c3f381b109c6 0x138c27481ed03d2 0x2764bc813a8103) (w 0x222c040827f014d 0x74c213842b084a 0x7a40f6836b09d2 0x9fc49a408189c6))))) (q (q (q (q (w 0x12dc2dd86b0814b 0xef403b8080814f 0x1052040c20b1276 0xb9449840a9922a) (w 0x138c04085a8850f 0x65c05287028103 0x1ec0bc40a58322 0x9fc0738703032e)) (q (w 0x29408f8935002a 0x120c3b287bb05ee 0xd641a389a7014e 0x269c3de40a587de) (w 0xd1c49380a4853f 0x186434f8414814b 0x133c359834d077b 0x116406b87c70972))) (q (q (w 0x14f61f789a70e8a 0xd642e885390d0d 0xd1c3e689270ada 0x187633a833a8c33) (w 0x18642dc84cd0d0d 0x15b42158425137a 0x25fc1a3836b0952 0x138c274853d03e2)) (q (w 0x74c4d381b10f9a 0x11c405244a986b2 0xa7c130825f014e 0x14f43e684a903ee) (w 0x74c0d88359134e 0xdac27484e3009a 0x1dc105893b07de 0x17c38140a58102)))) (q (q (q (w 0x2744e3429f80c6 0x223425c409d80c6 0x14f629c84cc8953 0x1a1a2dcc0f70579) (w 0x17ec43689bd0a7a 0x138c0e983590b52 0x1866212842b09d2 0x4ec06686171261)) (q (w 0x1f3c03187e90c1e 0x74c2d485fb1002 0x1dc04080a50c32 0x1de271820b1276) (w 0x36407d845112a5 0x4ec09c84b501a2 0x101c31186330d62 0x20605383e907c6))) (q (q (w 0xaf4052c89f0271 0x185e46a86348c1f 0x101e40281d3080d 0x181e30486070001) (w 0x4ec1bd84110971 0x27343e98063040a 0x216c26781b70fda 0x64a304c875069a)) (q (w 0x120c076877f02a6 0x97c040813908e2 0x7dc1d0806304c2 0x26e44e6852f0fa6) (w 0x21d443981d30362 0x216c40288270f66 0x1341a380d70eba 0x1f4c4c4875c8103)))))))) (q (q (q (q (q (q (q (w 0x4ec20a806308b2 0x1340d883470102 0x74c1a386090fda 0xcec19b826d05ca) (w 0x1944339869d0d62 0x138c20386230c66 0x21f41b584e909d6 0x20649d88050616)) (q (w 0x5d4051842b0315 0x1dfc3ae819702a6 0x11c4241844f08b2 0x29c25c84050742) (w 0x163c2ca83e1075a 0xcec19b826d05ca 0x12b41a386730d62 0x2042dd830b10ea))) (q (q (w 0x13ac27181d3100a 0x20649d887d06d6 0x109442d81b10581 0x1341a380810856) (w 0x17541b584e909c6 0x16a2040c87d1276 0x175427184ad0c06 0x1dc49d80810ada)) (q (w 0x1aa420f40778416 0x28e256843a8103 0x1b7c32a407780ee 0x107a160c6390417) (w 0x101607f88a9115e 0x2692203c4590969 0x3ec09c46098a46 0x18d637386368c33)))) (q (q (q (w 0x195609a86378cea 0x26744b546878676 0x16ac2f4468b88f6 0x1a7e22c87488d3b) (w 0xdd2354c0f90ed1 0x16409d488b868e 0x23ae47586a2922b 0x1ac431186a312d5)) (q (w 0x20041f784b70c47 0x7a44ad89c2924f 0xa4c4b049318362 0x23a249ac1b103ee) (w 0x186e352861b0de6 0x150e00a81cb0a85 0x150a352c0630271 0xabc2ce82970bde))) (q (q (w 0x4e22a1c5a90552 0xb5c17e493b8c6e 0x27644c449618492 0x17ba4b9c1b103d2) (w 0x3b40c4497b8646 0x260618e85ee92fb 0x12e24c4c9b10d79 0xd344af499d91c2)) (q (w 0x9ec27f87e10702 0x1bc40f686850f76 0xfbc49e86a30fae 0x17c43f487ef12d6) (w 0x74c3f687dd0bf6 0x138c21a84e906b2 0x11ec49346a380ee 0x40c4644927927a))))) (q (q (q (q (w 0x1c5c05b819b0f02 0xfbc30f805100c2 0x249c40389e30faa 0x1f0c49987f49193) (w 0x17c42fd84351192 0x24c449a825703e2 0xf3c1cd835903a6 0x22e421a837507b2)) (q (w 0xd1c03b804d0362 0x1c540d080b69193 0x150c028806105fa 0x8ac12b825f0c3e) (w 0x74c0fb87d30446 0x150e0d888b9095a 0xd642a189cd10b5 0x13a4271804d068e))) (q (q (w 0x278a275c07709d6 0x74c40284eb127a 0x43420744eb86b2 0xb5416b888f0b4a) (w 0x25a415482430462 0x20f4275829303e2 0xf6435188b91192 0xe3c1cc83d5079e)) (q (w 0x6c421a83750736 0x1dc274804d068e 0x1a1203bc4e30b52 0x11643ae44eb8de2) (w 0x1a8e03680b08a87 0x199445cc6f10ca1 0x232618888e48ccb 0x22fa493c5fb0b29)))) (q (q (q (w 0xc2447748bf862e 0x24c618885dc91df 0xb8617082df0b49 0x12c2499c0ed0101) (w 0x1a44356495f91b2 0x2602245c48b071a 0x98404d45b38b66 0x1aec33c833c8137)) (q (w 0xcf2348c4b90d72 0x66c05b46ad84f2 0x2606062840e8d73 0xcea4cfc47b11d1) (w 0x13fc10342b5856a 0xe3c4ab49a584f6 0x10c41c28375069a 0x13321bac34706b2))) (q (q (w 0xe124abc4cf0766 0x26a41ba49a7935a 0x13fc103885d0cb2 0x21fc43c827b00c6) (w 0x196606b840486eb 0x7b44b988070ebe 0x10c441f83750faa 0x74c3f784370e7a)) (q (w 0x138c026834706b2 0x18042fe887909d2 0xdd64c98077109e 0x17e403b85f11099) (w 0xcf21bac99306ea 0x122449844e98caa 0x24c608982c88cab 0xeb62ca83ad0b1d)))))) (q (q (q (q (q (w 0x29607b80a50b71 0xb0409d45958616 0x16e603184ff040e 0x81a4b9c36b0875) (w 0x26a627f899380c6 0x148440e89810b49 0x4b240ec523073e 0x1d224c0c011001a)) (q (w 0x8f415349b981ae 0x90612085cd0b3a 0x17624dec3f3070d 0x1bbc2bd49c38a8e) (w 0x271e37386f28ddf 0x239e31d88e70bb9 0x273611182270659 0x274628184c509e1))) (q (q (w 0x279e00280030259 0x279614989e512c9 0x1b1a4f4c1211049 0x12642f549eb8d76) (w 0x1384467841e93db 0x1a364f5868c93df 0x89c14a81cf054d 0xe1c4bc813293d7)) (q (w 0x12c02682ca8267 0x27c61eb856892f3 0x13ba4f9c8990709 0x1b9c36d49f5898a) (w 0x27e636c857a93ef 0x1b124e3c9c70d85 0x22e435f46c58dbe 0x22e607182ae8dbf)))) (q (q (q (w 0x9aa344c9f70d11 0x167415449f78126 0x27f60f882c693f7 0x10724ffc15105c5) (w 0x8c1574a019282 0x71c42c4a038042 0x281e29685cc940b 0x17a2504c04309e1)) (q (w 0x16841534a0b8b32 0x283e1f98388941b 0x2508c5a10555 0x1841c446158c2a) (w 0x28560fa82ca9427 0x1dea50bc35f1341 0xcb250cc8010206 0xc8418d4a1b85aa))) (q (q (w 0x287611582fc8637 0xb1a50fc1cb0555 0xc842f48a2184c6 0x97c1654a238b56) (w 0x177a512c293111e 0x151c19c891d923a 0x16bc5128230944f 0x15ec34483869453)) (q (w 0x286a515c3f30a8e 0xaaa50dc88f144a 0xc4451340eb81d6 0xbfc1664a2d8912) (w 0xb5c2d24a2f83a6 0x19ee33e867a9463 0x642519c6f90672 0x28d618f82cd04c2))))) (q (q (q (q (w 0x195251bc31b111d 0x286a51cc4891402 0xa4c1548a251306 0x151c1af89ee9477) (w 0xa4c511895a93df 0x10402280ae947b 0x1afc2758384947f 0x2c00180e889d7)) (q (w 0x290602482c68d7f 0x13b2361c6e70d85 0x1844de46e7898a 0x1bcc24489629487) (w 0x191633e864492c7 0x17b42f5855b0c11 0x291e33d833a948b 0x29263bf81031009))) (q (q (w 0x17aa525c59909a1 0x29363048231063a 0x293e3ba81030ff5 0x29460138245039d) (w 0x294204dc0450135 0x148c2db4a51835e 0x15ae28f856a8b6f 0xdca2b3c51f0acd)) (q (w 0xd1c1bb4373868e 0x131e1a584c686ef 0xd52207c349081d 0xd141ab4355868a) (w 0x7de0d881f686af 0x7e20fdc1b103f5 0x147c2b441f98362 0x14fe28e853e8ad3)))) (q (q (q (w 0x73a2a0c51d0a81 0x6bc0e641cf835e 0x7460d781d0839b 0x2582063c2df018d) (w 0x147c4f842df8b82 0x14ae28c852a92c3 0x78a294c5190a51 0x6b40f041e3835a)) (q (w 0xda61a1836883c3 0x153a2a8c51b0aa1 0x6ac0dc454f8a36 0x24b63dc892c8373) (w 0x2562120c2f50481 0x8bc4f549598a3a 0xf2624383c893d7 0x224a4f7c4f913dd))) (q (q (w 0x28944c1489384b6 0x27c627c8a2a9307 0x2456c00f1159 0x182c00046138c26) (w 0x630880008c17 0x882308c65b0441 0x1a541c642218cbe 0xe3634b838c8cb7)) (q (w 0xf321d3c699074d 0x1bc432143cd8d36 0xf3637883cc8c87 0x18aa1d3c6ed074d) (w 0x1aec31d462b8d76 0x190633e86408c77 0x1922308c6e90c21 0x1bac30546498dd6))))))) (q (q (q (q (q (q (w 0x192e372864a8c17 0x232fc6e50d01 0x1b4c11040018da6 0x189635786248443) (w 0x184a31fc6af0c7d 0x1abc32d46138d5e 0x193e338864e8cb7 0x521cbc3970029)) (q (w 0xd1400a43498692 0x19c63c78014868b 0x5233ec81b0029 0xd1c00a433f867e) (w 0xd2e1a58014868f 0x521c8c3910029 0x1f0400a439d873a 0x1a5640980148d03))) (q (q (w 0x5234bc8290029 0x208400a4699905a 0x1abe40580148d37 0x5235dc7f30029) (w 0x1ca400a46d3902e 0x1ba640780148dcb 0x52375c7db0029 0x1d3400a46ed8e0e)) (q (w 0x4e00983a0802b 0xe82378c7930741 0x3c1d040098012 0xe863d486f0801f) (w 0x31a263c1b5098d 0x6a433840c78366 0x19f63d3867c8ce3 0xd2a19fc791067d)))) (q (q (q (w 0x1e14340434b836a 0x1a563cf86948d03 0x1a6234bc7b50d2d 0x1eb434d46998f72) (w 0x1abe3cb86ae8d37 0x1b4a35dc78d0d75 0x1c7c37246d38f46 0x1ba63cd86e88dcb)) (q (w 0x1bb2375c7890dd5 0x1d0c00a46ed8e02 0x1bc64df82cc802b 0x161a380c00b1125) (w 0xc45645878a22 0x3c00988248e0f 0xd12394c8710012 0x20923a6c117021a))) (q (q (w 0x22d23c7c117021a 0x19b415c47938612 0xbf23e0c6f90f53 0xaac26682950a62) (w 0x143c0e18a11055e 0x123424a800e8fb7 0x14fc12485ce8fe7 0xa3e12c828e9017)) (q (w 0x203e0e182970555 0x1f8a409c31b0591 0x99c193481786be 0x206e2d5894f0bd6) (w 0x20863f485470fc5 0x20a614981c10555 0x1df2405c80b0b95 0xac153482d894a))))) (q (q (q (q (w 0x22b64f582951127 0x10524dfc3ef0711 0x35c30bc13b0c2e 0x273c1c449eb88b2) (w 0x28ae2d585ea939f 0x294e29285450ae9 0xaa40158247039d 0x174c2e7859d054e)) (q (w 0x295e0e9820294ab 0x296614a88ad0551 0x137252dc0f10c19 0x177252ec54703b6) (w 0xfb41c64a5f88ea 0x16742e84a6187ce 0x12e447b857c94c7 0x11de23b84b491ef))) (q (q (w 0x81a532c29513fd 0x179a159c1390566 0x15ea533c54508e2 0x9ec19e45d78bae) (w 0x146428d857494d3 0x6b40d5820294d7 0x1274204894c94db 0x47c065494d8b5a)) (q (w 0x3840a782970816 0x270431e82b294df 0x1af437185d68567 0x42400086308baf) (w 0x36406880370003 0x18f409d8139040e 0x14aa084c9c114da 0x1852318c65b0d9a)))) (q (q (q (w 0x4e406c80d101f6 0x34409a46cd8276 0x14c30a4a7181e2 0x1b3653886cd00ae) (w 0x12d2538c47f0719 0x11d452f8a739196 0x3c415c4a5f88a2 0x29de23a84b494eb)) (q (w 0x12945154a7988a2 0x11de228847694f7 0x29f606880ef0269 0x19e436e88df11ed) (w 0x19ba53fc33b0cee 0x29da110c2eb0442 0x76c26f42eb88a6 0xc5c24185de88a7))) (q (q (w 0x29de1db85ce8cdf 0x12dc35e867b1289 0x33c3094a818906 0x2a0e2a384da819f) (w 0x240a542c67b0679 0x3c34c4a8788ae 0x15ca544c8790012 0x28fc0274a8b8a4a)) (q (w 0x2a361f684b8947f 0x4e218ac3150bb9 0x296a547c05301ea 0x6dc4b24a5b81f6) (w 0x2a4e07b82b89523 0x177254ac8bb0c65 0x4a44f44a979176 0x94412985da93d3)))))) (q (q (q (q (q (w 0x2a6628d85da84a3 0x253a4fbc31f13ed 0xc8c5154a9b8be6 0x2a7e2f98a2a953b) (w 0x6c428f826312b5 0x4a409086969543 0x6b40d582049547 0x2a9e06c813a954b)) (q (w 0xf2c26d4aa980ae 0x18c09d43c5878a 0x2214252877e9557 0x2abe0318204955b) (w 0x182a558c3e30d25 0x3be547813901de 0x2ace34980d10c19 0x2ad6156859d0b9d))) (q (q (w 0x177255bc51b0bb1 0xc8c3bf4ab9860a 0x2af617283369577 0xe1a55fc5250b95) (w 0xf042ec4ac180c6 0x12da561c47f096e 0xbc1a243c38786 0x18660298618958b)) (q (w 0x812563c0ed0d49 0x3c34a4ac98036 0x822565c0090026 0x13ca566c13b0582) (w 0x6bc5624acf8aa6 0x2b4609382ce958b 0xaea569c30d0675 0x14d410f4ad581ee)))) (q (q (q (w 0xdac1ef4ad785ea 0x128c04a83fb0aaa 0x2b662f988c687f7 0x11dc5478a7d12a5) (w 0x2434a49539552 0x9bc13a866095b7 0x155c0f884ee95bb 0x2b862f98ad695bf)) (q (w 0x4c004800f0d5d 0x25241c44ae3906e 0x13b2572c4b71293 0x81a573c42f0b3e) (w 0x23a2574c33b1272 0xc6c2f54aeb9196 0x2bb62d585f315ae 0x240a577c67b066d))) (q (q (w 0x19d419b4ab99572 0x18f43664af18c6a 0x9bc55c838d0df2 0x22ec4744af384ea) (w 0x2bde31b813a95eb 0xcea57cc8bb0bbd 0x118c394491d923a 0x16bc2e84afb88d6)) (q (w 0x2bfe31e813895fb 0x2c0631c892f0711 0x8c2581c89d0571 0x16bc27884ed04c6) (w 0x174c2e785350b32 0x2c1e2d785cc960b 0x2932539ca730bb9 0x2b5c515894f04ce))))) (q (q (q (q (w 0x2c2644f8a7495af 0x1a4c1c6860d0d9a 0x33431a813a8d9b 0xc6c19d80eb0cea) (w 0x120c4424b0b85fe 0x22b41964b0d8efe 0x223c5128a3b1436 0x25944f281ce915b)) (q (w 0x2c462ab84f2961f 0x21543cf8aed10b5 0x3b4473813895db 0x21742418311115a) (w 0x1e7c42a877315da 0x14d42e648ad83fa 0x10ba473c23112b6 0x7d403b86950816))) (q (q (w 0x6dc10284fd10a2 0xcdc172896513ca 0x18e431a820b0cea 0x21544c180cd0276) (w 0x24ac16582ff03a6 0xa4c4568127111e 0xda44a38384915b 0x3bc4a9867f0d6a)) (q (w 0x249a077ca8f1552 0x177c19d854504da 0x18cc31a88bb0cea 0xf8426a850701de) (w 0x120c57283e907c6 0x29f4554860c81df 0x22b43fc467f951e 0xe12456c85900c6)))) (q (q (q (w 0x17942d24927869a 0x108c21484c7111e 0xa4c2fb85a90a0e 0x286c4e68b0e8bcb) (w 0x108c2d24953911e 0xa4c2f285230a42 0x7f421489528847 0xfa455c44298846)) (q (w 0x12dc53c83c104de 0x19d435a85df0676 0x4ec31986351176 0x260c11880cd0466) (w 0x214c3ce881110ba 0x289417f831910aa 0x10a4093888f1256 0x22b43fc842308e2))) (q (q (w 0xae2211c06310b2 0x166427744298616 0x141c2fb85530bce 0x179c2cc84ec8bcb) (w 0x141c2f2855300ee 0x19b436445e58bee 0x254e1928a44915b 0x196a50dc2f313b2)) (q (w 0x1a4a522c47f08ea 0x4e2547c47f08ea 0x2ae652d860d1612 0x602572c8bb0bb5) (w 0x18d432186b50786 0x60607b81390c66 0x1b321e1c8f50ca1 0x185c1f183e901b2))))))))) (q (q (q (q (q (q (q (q (w 0x2a2247aca5f139e 0x13ca4e7c8790026 0x216a544c55506d6 0xc2c42e85f71456) (w 0xf0c1024aed85fe 0x1e7430386470372 0xf0e07d80f11022 0x17ec56b8af310b9)) (q (w 0xe2442d83e3095e 0x185c497845108ae 0xd4455480d90c72 0x3dc13a87730786) (w 0x1e7c576860f15d2 0x20443ce885310aa 0x29c23f86cc8787 0xc2c1bd8351069e))) (q (q (w 0x21540078ada814f 0x15541b58ae686f7 0x253417b891306f6 0x1d4c537885b0bf6) (w 0x3b407d80a713d6 0x165452f860f0ee6 0x21442f2885d0616 0x214c1e184f709fa)) (q (w 0x1ac2053c8110f3a 0x252c25b83c715f2 0x2ae43668a8f07c6 0xf0e52f8351069e) (w 0x16b4537836b06f5 0x24243b98913160a 0x216c2fd80ef05ee 0x27ac47a8753089e)))) (q (q (q (w 0x214c42a879f0786 0x216428388110f3a 0x2a241bd40ef8616 0x17ec17b894d1226) (w 0x1dcc3a98a6f10b6 0x4e409d80f701ae 0x7fc19d86750c6a 0x179442e830b01de)) (q (w 0x76c0ec88510a0e 0x18c42c80a703a6 0x12943b940a78846 0xdee185830910ba) (w 0x1daa052c3090149 0x2a1a1e1c82b094a 0x12d423b827505a6 0x1ad40bf833b066e))) (q (q (w 0x18d40ea86430cea 0x60409c860f0c66 0x2174252877301ee 0x214c3ce881106f6) (w 0xfa4259418188e2 0x104c25a41d588ae 0x16ec31986b10276 0xf8c36642d388e2)) (q (w 0x237c55484b703aa 0xcec33a86790c6a 0x204442880ef03fe 0x6b40ed81d910a6) (w 0x6041858a5f05a6 0xbdc48940ef88e2 0x3bc05341818bf6 0x234a053c0630846))))) (q (q (q (q (w 0x17c410f40ef824e 0xb4e27f885683ff 0x3b410382c10271 0xa4c163888f03a6) (w 0x2ba40e982ca8583 0x1dcc14980ee86f7 0xdea077c7f910ba 0x42414981270bae)) (q (w 0xfbc40887f90ee6 0xb4c077885704f6 0xa4c58582c081df 0x1e7c42a87f910ba) (w 0x426169885704f6 0x215c13d83ef121d 0x3bc08484830622 0x28aa077c0a700c6))) (q (q (w 0xacc19d41098be2 0xbfc084885a8583 0xe24208899a86f7 0x18d44a388df0276) (w 0xf1e1f786750cf2 0xcec185837b10b9 0xb4c42b827b078e 0x29c077806310b2)) (q (w 0xf1e053885686f7 0x1af4160c67b0581 0xfbc209c27b096e 0xb4c1bd8471078e) (w 0x29e05380ef00c6 0x3be0d981af054d 0xdee09d888d096d 0xf1e217859f09e1)))) (q (q (q (w 0x1a6a211c9490961 0x12be4368013001e 0x19ca259ca610971 0xa5415646439606) (w 0x6cc22383a08d9b 0x7da47ac34b068e 0x252627884ed04c6 0x131a30ec6350c39)) (q (w 0x2bd414844c78a42 0x194c10342918616 0x252e0ed8ae88ca7 0x24da449c8930551) (w 0x76c52e86c90cda 0x2986133856694bb 0x7fa543ca2b129e 0x14fc0ff4a8994ee))) (q (q (w 0x24a6494833a9573 0x113c22c89090e91 0x12d446585d895af 0x29c09780a29197) (w 0x156c19285e88147 0x2b6e51e8b0e814f 0x10ea4fec31f13f9 0x23c0574ae7825e)) (q (w 0x1734123896495db 0x17c42d58a3d15b6 0x120c188891c95b7 0x2c0e07b876e95e7) (w 0x15a2582c6650409 0x1a0c1b44b0987a2 0xc2441685ee9617 0xc2415c482d85fe)))))) (q (q (q (q (q (w 0xe0402a83689627 0xf1425b4b158712 0xf041df84da878b 0xc8416343c1878a) (w 0xd0c1a08380878b 0x120624084b6962f 0x13ba58cc1e5058d 0x2c6e276837586ea)) (q (w 0x10b44454b1d8baa 0x103a216c04b07aa 0x7c0444b1f818a 0xaa2590c0b5016e) (w 0x8ac1974b2381c6 0x14b42e5432b8656 0x2c9636e8572865f 0x27c2593c6f70bbd))) (q (q (w 0x10450449f186be 0x12d446c841c9413 0x2ca61af88da91b3 0x2552595c8971111) (w 0x151c2ef4b2d87de 0x2cc61888483165f 0x15ec599c9db0971 0x222453384da966b)) (q (w 0x15142d94a6786be 0x14c40e384cc8b67 0x2ce628385a8966f 0x1de276807709dd) (w 0x22242a38987164d 0x2cee23e84b6964f 0x133259ec31f1261 0x14342d44b3f898a)))) (q (q (q (w 0x132a5a1c5f71683 0x14945a2c503098a 0x28861338a20968f 0x223a5a4c1f513a1) (w 0x2d02520c2931482 0x28f42e74b4b8bf6 0x7e25a6c5ab0be2 0x131403b4b4f8092)) (q (w 0x140c2d44b518a06 0xd6c1e483cc96a7 0x11b21e4c8970a96 0x17c4f843cd871e) (w 0x2d5644b841e93e3 0xe1a5abc25d0bd9 0x1140c843878d0a 0x271c2ed4b59859a))) (q (q (w 0x26f602f89bc938f 0x287a179c2f31395 0x6b415b4b5b81ce 0x2d7e07f841e96bb) (w 0x27aa5b0c4c50b49 0x92417e4b6380c6 0x2d9e184833a96cb 0x2da606b84590829)) (q (w 0x1efa30dc47b0c35 0x141c289881508a6 0x13dc1c083ef103e 0x1b1449783410686) (w 0x2d425b5c6a70b52 0x2dbe4088b6d8a8a 0x2c9c37b88150bbe 0x2dce22c868a96e3))))) (q (q (q (q (w 0x101a5bac34316bd 0x1ea4355440788f6 0x2de62ad85ec96ef 0x2dee2f682690321) (w 0x2df6081847d11b1 0x179a5bfc1c3055d 0x6740ab4b818aa6 0xd0c22941578346)) (q (w 0x2e0e2d588f888a7 0x224a5c2c0cd1145 0x16ac0534b8785ee 0x16ac19289ec9713) (w 0x17f447c49ed8bfa 0x2e3627b85a89717 0x51246bc8d716d1 0x20225c7c19b00e6))) (q (q (w 0x13f42294b91886a 0x2e4e13c833a88a7 0x176a4ebc9d70f7d 0x1b1437a8b958616) (w 0xd041a189d4972f 0x2e66092842e93ab 0x13325cdc183104d 0xd542674b9d8a5a)) (q (w 0x2d7a5d0c977173f 0x16a25d1c3851132 0x4440c84ba58a22 0x17aa0abc00b02ae) (w 0x24f25d3c5e714c2 0x19b43c9493d83b6 0x76c0404ba98d56 0x17dc4cf882a8103)))) (q (q (q (w 0x17dc415896b1282 0xdb421749418686 0x267e2968b0686db 0x133a583c2590b25) (w 0x114c40a4bab898a 0x3fc2144bad8a0e 0x1b1c4d58b168853 0x2ec627c84db175f)) (q (w 0x16a427b851113ad 0x24bc41385fd1022 0x20243938b5f0d4e 0xd0c4118431086e) (w 0x20324ebc7f10682 0x24bc27b89d713aa 0x20545d784529767 0x13dc3f888110a06))) (q (q (w 0x114e4eb880d07de 0x1a741e182ff1525 0x136c4158545129e 0x1a1449288271506) (w 0xd0c21a8727162e 0xfbc5d9866909ee 0x142c40a89d7101a 0xf0e3f884530f7e)) (q (w 0x249441385ab14cd 0x25ac58b882b0d0a 0x142c40a83c31012 0x1a9c1f784530f7e) (w 0x20341a184f71766 0x15ea1e1c5a913ae 0x261c5b8445384f6 0x2a0e23d83430836))))))) (q (q (q (q (q (q (w 0x222427c8899162d 0x249426f4a9387de 0xd0c2a38bb096e3 0x2dbc5ca87f0975f) (w 0x205458b86851176 0x17c441583ef175e 0x275c40683c3104e 0x2dbe07682b8962f)) (q (w 0xd542e2802d055d 0x70c26784cd12ee 0x2ece46685de9763 0x20442628bb10fb1) (w 0x2c5c27b84ff0f7e 0x20ac1f78baf102a 0x275c40688270be2 0x25042d443c38786))) (q (q (w 0xf0c40f84351012 0x2c5e3f889d7101a 0x207c58b850d1021 0x2dac5ba4b178786) (w 0x20341e1881f1282 0x2c5c39387f113ae 0x2dae17b88fc9283 0xd525bac2f7104d)) (q (w 0x16642ce84cb170e 0x209c2968181140e 0x207c3ec80a316ea 0x25044f5874b0786) (w 0x18c4eb880d0682 0x281a3a5cb170e4e 0x209a4a0c5ab05ee 0x1d2c1e1881f0bf6)))) (q (q (q (w 0x13dc2758bac8e97 0xd041a180630e96 0x1c9c1e1881f0fe2 0x144c5cd44eb962e) (w 0x13ac3df83c3103e 0xf442c743c39046 0x17cc5c444eb8b2e 0x1fc62ae858e8e97)) (q (w 0x81a4ebc1ef0431 0x7b410c4b1783a6 0x2e1e48582ce96eb 0x1efc26281c5099d) (w 0x2a4c27b84ff102a 0x209c5a5881f13aa 0x208c21b880d08fa 0xd0c20f86a7125e))) (q (q (w 0xcfc08d880901da 0x44c3b58117021a 0xc6c3784b898786 0x2e6e1e188190f22) (w 0x2d145cd8247099d 0x13145c488230a06 0x207c17f8a829737 0x1dc12385810de2)) (q (w 0x133c40688090b52 0x10dc21a8503168a 0x13141e18b891032 0x2a0e4118b9b1056) (w 0x172a5cdc5ff11f9 0x2eb62d5852d0be6 0x207c5d7cb4b104d 0x137a5dbc4f9176b))))) (q (q (q (q (w 0x1dac49288d103a6 0x11ec23e86851056 0x2ebc40f8a9313aa 0x10d44068809176e) (w 0x2a0c40a8823086e 0x20441e183431712 0x20262278abe8ed7 0xb2a468c4371019)) (q (w 0xbfc5234a8383da 0x207c5a588109527 0x10dc40689d5104e 0x205255fc9ab13ab) (w 0x16ac2d4850314ce 0x20ac40888270be2 0x2afc363834312d6 0x141c0c1482b91a2))) (q (q (w 0x1a9c49789d491a3 0x2042415cb911056 0x2dd43df49d5976e 0x13342c0881f09fe) (w 0x13dc1e18025005e 0x99c1184a67898a 0x6fc16582cd0532 0xf0c40c879103da)) (q (w 0x1efc27f8bb49033 0xd541d984cd1032 0x13142d48a670e9a 0x275440a881116a2) (w 0x20ac27b8437101a 0x1d363b583c30f22 0x1dae0e180df0555 0xb3a3a6c74d1045)))) (q (q (q (w 0x70c4b4480d8646 0x205618e8a649023 0xa9a40cc25d0ad1 0x86a415c1c3052a) (w 0x1aaa4eac1e90506 0x76c307841d0566 0xbc0e64a6581fe 0x166426684cb0486)) (q (w 0x17ec29688fd0b96 0x23f626288dc839b 0x28f42e684c912c9 0x2bf2533c5a90b56) (w 0x1b9255fc23112fe 0x1cd4004800f0026 0x56616d81588dcb 0xae25c4c31b0d39))) (q (q (w 0x8c25c8c89d01fe 0x173c2e5824905aa 0x21b400484ae975f 0x9c00f8212895f) (w 0xac0108212803f 0x5660ac818a8057 0x23f25dac0e501d5 0xf742b348fd8a0a)) (q (w 0x11ec20e4bb784d2 0x137c36f8a6c9773 0x1e843d5835f04f6 0x6b427b85030a1a) (w 0x10d43ca85a90f3a 0x19ac4c3841c9777 0x22d45dfc103177b 0x28c2188798916b)))))) (q (q (q (q (q (w 0x19c450f81c10f06 0x25a43ca81290242 0x7b41634bc18526 0xaa405f86709787) (w 0xb1c0f2895b13ca 0x1e940d4888f1482 0xac4144bc58526 0x2f26288879c978f)) (q (w 0x1e725e5c03f0436 0x2f2c33880bf101e 0x39450f480f978e 0x45c0868671178f) (w 0x27d43d04bcb8526 0x257453684f709f6 0x1eac13d833b0cea 0x203c3c1879d1696))) (q (q (w 0x2894510825f04b2 0x1e82407c2ff0526 0x25e45a48af30a8e 0x262c5c586710f32) (w 0xc643b082dd13ca 0x8c413d831b0f6e 0xa9c0e18783038e 0x6a43d2880f12b6)) (q (w 0x1e745a587ab0526 0x19d44ae89a89317 0x9ec0d6871d0676 0x1ac445d8b3094db) (w 0x11640fa84b50f42 0x1e6433882cb0906 0x29b421b80df1796 0x1edc3b0898b0e82)))) (q (q (q (w 0x8c418d87830632 0x2d2c0e381c30f56 0x279415482a70f3a 0x6a417f880f12b6) (w 0x13a23a0c2930f4a 0x19c44f282e504f6 0x3b452080cd017e 0x2d2c3d58bc50f06)) (q (w 0x1d044478bcb0e3a 0x2f045168760901f 0x19c413d87a1023a 0x24d450f82e503e2) (w 0x29043d2880f0552 0x2f143c18293058e 0x2f2c38e8b4b0f56 0x299a338c741111e))) (q (q (w 0x6a433887b70be2 0x6a63d9879d0f4a 0x2ca338caf10269 0x2412059c0b702d6) (w 0x6a43d7416b8252 0x70401082188353 0x1e960f889f48e83 0x1eba407c4370f5d)) (q (w 0x1ebc5c6898b8bfa 0x1ebc4c585a893eb 0x42417f8b5c9317 0x24dc3b087b70932) (w 0x194444e87af15aa 0x6b44fa8063040a 0x1e2c407871d0356 0x2f243c147618352))))) (q (q (q (q (w 0x1d863d7898b0ec2 0x14f2407cbc90b51 0x82c557498b838e 0x6b407f82bb0cd2) (w 0x13dc40787830356 0x6ae0d4878b0b52 0x1c744078bbb0f05 0x1a743db41ab8356)) (q (w 0x2d742a2854705fe 0x1eac44e892509ba 0x140c28686510f42 0x1c7403180a3154a) (w 0x6a43c581ad086a 0x203c3c187610f32 0x6ac3ca85a909ee 0x1c762a9869c8357))) (q (q (w 0x10ba0d5c1ab0f5d 0x1eaa3cac5a509ca 0x13742a387af0bf6 0x6b449b86690d8a) (w 0x15145a8879c901f 0x1e8433686f90bb6 0x1edc185880f126e 0x1e2c0d687af0be2)) (q (w 0x6ac3b087990352 0xcec3178b5c835b 0x17ec27c87aa8ec3 0x13145d847998356) (w 0x1e840d584f70f3a 0x1d820d6c1ad0f32 0x1eac0d6878304f6 0xc2c0d587af0bf6)))) (q (q (q (w 0x6a63db81a90f16 0x6ac0d485f10f5d 0x6ae2fb85a88353 0xecc1aa41ad8a26) (w 0x10ba3c1c0250ec3 0x1eca3c5c5ef0b36 0x17e42d441a98352 0x1e761f7857a8f33)) (q (w 0x2c423d0c3f10971 0x3b421747ab83d2 0x13bc1eb888a8f5f 0x1ede2a98b1c8f67) (w 0x92e1dd824b0a7d 0x1e1a1ddc4571519 0x186c5dc41a98352 0xcda3c3c0ff0c37))) (q (q (w 0xa644ff480f8622 0x28b62fb8b3893eb 0xcea3dbc5070f6d 0x1441024a678bae) (w 0x2a36017835494db 0x1c72393c74d0e4d 0x17cc4a0471d8be6 0x250628489d48e9b)) (q (w 0x2a22284c5090f55 0xe6438047ab8b56 0x18c628c86308e03 0x2ec21e4c4870791) (w 0xa5c3b549d58a22 0x1eae2f887aa8ed7 0x2c9a0e6c50d0399 0xf941e44a8988f6)))))))) (q (q (q (q (q (q (q (w 0xec41da81748793 0x114422b838c82eb 0x6a406a80ce954b 0x3562348b6a819f) (w 0x253a125c24b02f1 0x6640ad4aaf8bea 0x73c0bb8179000a 0x118c484415b94a2)) (q (w 0x144c0c141778b5a 0x2c461d985d295e3 0xd7c09b88af16bd 0x2a32457c0ff00c6) (w 0x3cc20f4b278762 0x144c2d44b5d86be 0x22c6458813496d7 0x136a5d8c2d1056d))) (q (q (w 0x3fc09b4bb986be 0x2f0624487729777 0x1692565c8551595 0x7ac10c4bc58b56) (w 0xd7c20f4bc980d6 0x2f36204842e9797 0x6a4303862d01b9 0x8d611a81b881bb)) (q (w 0x18b6241847d107d 0x18b43b7847b0f01 0x2f3e2b085ee8c5b 0x3725e8c5f1129d) (w 0x2f4e07f8101020a 0x18c25eac4690ba1 0x8de2b9857b046e 0xaa2466c8cd1385)))) (q (q (q (w 0x1bbc2ef4bd78526 0xc5c08182bc8ddf 0x2f6e24285d897b3 0x4e25eec5f51539) (w 0x6a43034bdf81f2 0x182e0d4860a8c0f 0x183230ac1a90c29 0x6a4309460d8352)) (q (w 0x19860d486608c27 0x1972331c1a90cc5 0x6a4308465d8352 0x60d480008c23) (w 0x2b72481c1a91205 0x6a41104add8352 0x19fe0d4867e8443 0x296a559c1a91565))) (q (q (w 0x144442841a98352 0xfbc4724a5b8a16 0x184c32681e091cb 0x2f8e45382ca97c3) (w 0x1be25f2c56b0b21 0xfbc3774aef95de 0x2fa607f88b097cf 0x3c3744beb81ae)) (q (w 0x2fb642380130012 0x2b725f7c6150719 0x2fc619b833d0602 0x852588c3b11621) (w 0x172a5f9c21b0046 0x6c44e24bf58b3a 0x41a5fbc4f3138b 0x3e445841078c16))))) (q (q (q (q (w 0x88c11582fa9163 0x7bc1b884f097f3 0x37605d80dc97f7 0x2ff623c84730d25) (w 0x263a129c2530a9d 0x153e16682c903ca 0x221a4c7c31b0bdd 0x2ffe18482b90c5e)) (q (w 0x1332600c34f17dd 0x14741ca84cb151a 0x10c44543958a42 0x301628084ee9807) (w 0xb2a5ccc3711731 0x40c4d04c078236 0x302e33282069813 0x4da606c1db056d))) (q (q (w 0x1b7c4d44c0f8c7a 0x1b7e2a384fb09c2 0x2d3e1638b4f0591 0xd52467c8cf1111) (w 0x11ec1484c11805a 0x305617f85e89827 0xb2a60bc35f16a9 0x215240ec293103a)) (q (w 0x38c17e4395872a 0x2ba260cc2a70556 0x148c60a4c1b80c6 0x144442a4c158a3e) (w 0x307e21b8734983b 0x22aa39ac4350e69 0x308e36c8c219176 0x18c1044c258f3a)))) (q (q (q (w 0x1b5e33186d6984f 0x147c29184990bcd 0x30ae1f788cc9853 0x24945dc4c2d88f6) (w 0x76c07f89ee985f 0x7e4005840e9863 0x148c149881d0b4a 0x1444290839f045a)) (q (w 0x2332116c3950a06 0x11ec258439f8906 0x30741ca481d87de 0x23ee47d8bb8919b) (w 0x21523e6c8cd0f99 0x21b61ca886d0a1a 0x2f4417f8471121d 0x147c43a85f10d3a))) (q (q (w 0x1f3443683ef04f6 0x270433b8a668a3f 0x1a243ce48758416 0x21841a685470712) (w 0x6dc42a850309a2 0x147c43c88750412 0x13dc290851d00c6 0xfbc3e6827b072a)) (q (w 0x1b6228ec73510da 0x21842a3879d1656 0xe5427b88550a06 0x11ec43687cd04f6) (w 0x147c43c851d106e 0xcec31b8bde8a3b 0x9ec6148c150ef2 0x1f3428e884710da)))))) (q (q (q (q (q (w 0x1b7c517891c8a3f 0x21e43ff80ed0a8e 0xd7c28f8a65112a 0x13dc2d38431106e) (w 0x1474423886d04f6 0x2154031850310c2 0x2e9a28fc7cd072a 0x15b41cd85230bf2)) (q (w 0xe6e28e884710da 0x1f9a290caf70679 0x20dc61887ff045a 0x21841cd88790862) (w 0x147c23888550a06 0x1474423886d072a 0x1f04474422d8f9a 0xe6e185839581fe))) (q (q (w 0x2b0228fc9431385 0x8b460f45238d12 0x147a116c51d108e 0x26244cd451d86be) (w 0x1a2651988aa8a3f 0x6a2023c04706ed 0x3c409a46df80b2 0x1de606881368e6b)) (q (w 0x176a116c22d10e1 0x18c1c447c1860a 0x1f9e13d857c8f9b 0x1ffe07980fd0c29) (w 0x106a1d2c3a50a55 0x2f40a6483786b2 0x53622b84b8817b 0x19821e5c3cb0915)))) (q (q (q (w 0x1382245c30f060a 0x74c15e48478a8e 0x218645d89c290ab 0xd52436c44f0971) (w 0x38434a4871804a 0x12645ee487581ce 0x22562fa8a2a90f3 0x21a2466c5ff11f1)) (q (w 0x210c3aa88671706 0x250e07080ca921f 0x3524c4c03b0409 0x15cc43540d58bfe) (w 0x81411a8206945f 0x1f7c43c87ee846b 0x28ce3eb87670fda 0xa4c16581b1146d))) (q (q (w 0x2b741994a65845a 0x7d406f86e894cf 0x2bde07189189583 0x2cae1a8835b17dd) (w 0x2e0e3af8af7100d 0x13c2514c22d1451 0x645644bdd83ea 0x6400d82089593)) (q (w 0x305614982ca8037 0x177260ec53909a1 0x9542bb4c1f85a2 0x1b9a12ac271040e) (w 0x1972138c5010aa6 0x78a181c303061a 0xd6c1af838d0c9e 0x15de2b28aae861b))))) (q (q (q (q (w 0x2caa0afc15f0665 0x262232ec34f06c2 0xcc1024989806a 0xce4c4841f006e) (w 0x26260d981b1058d 0x2cae26285531809 0x1a5a602c1db09c1 0x15845574c29822e)) (q (w 0x30ce28084ca9863 0x8d261ac1010571 0x4140ec841f006a 0x30ca01ac6490c16) (w 0x230c3f481d9898a 0x8c2305c7e10fc6 0x8b43834231845a 0x1bc611686f08c93))) (q (q (w 0x161a383c22d1305 0x8b44bf4587845a 0x260e11689d892ff 0xc6a49ac22d1269) (w 0x8b44ad431b845a 0x27661168a4c92b7 0x28f251dc22d1475 0x8b451b4a3d845a)) (q (w 0x204e1168812946f 0x3a004c22d0011 0x8b4009400f845a 0x1fce11687f28027) (w 0x286a473c22d11cd 0x8b456d4a1b845a 0x2b6e1168b4c949b 0x2e225a6c22d175d)))) (q (q (q (w 0x8b455f4b89845a 0x153e116854e957f 0x2fda4c7c22d131d 0x8b44e24baf845a) (w 0x1c9c05d8106845b 0x2fde00486ea938b 0x1982619c1230599 0x6543b44c37860e)) (q (w 0x151c2294c3995ee 0x4c00786d29877 0x74c26e4c3d8012 0x4c0078bf6987f) (w 0x6cc0d782aa97ef 0x2400986809883 0x29e05389d89887 0x2de64ad832516f1))) (q (q (w 0x31162d58ae1014d 0x2f5a623c3250461 0xa5440d4c49947a 0x2640ac81909897) (w 0x14145d541598222 0x2d3423286e4989b 0x2abc51585610abe 0x31462ad895a989f)) (q (w 0x17d42d5871f189d 0x314e1b0841e989f 0x312c62ac3251455 0x31045bf82ab12b6) (w 0xc945bd4c578386 0x316629c85cc96f7 0x6745bd895b13b2 0x1c8a62dc5f50b56))))))) (q (q (q (q (q (q (w 0x1fc29f49b5936a 0x31760bc85d100fa 0x27625e7c325179d 0x4146294b7b96f6) (w 0x6540cd86fc98a7 0x1cfc0d086fe8dfb 0x70c62646ff8dfa 0x6c44c082ca989b)) (q (w 0x17d44bf88c69303 0xd6447e8816918f 0xa0c144823091fb 0x31860e1896498bf) (w 0xc6618f83190461 0xabc2ce81c318b9 0x164a62ec2f70552 0xbbc4ad8c5f0ab6))) (q (q (w 0x14cc2e585cd0756 0x2bdc3dd4c638b56 0x2592632c7bd0e8a 0x25c0274c678376) (w 0x3c00a4c6983ce 0x1c9200ac0090026 0x3e451949b99372 0x311624c8c449467)) (q (w 0x1c4386876b0dd9 0x2012039c06b00e6 0x17d46224c299852 0xfc1094c459882) (w 0x31b614d8a8298d7 0x1d7a621c00f1885 0xa4c5414c6f88b2 0x1ffc1df838c98e3)))) (q (q (q (w 0x36425b8a7903aa 0x23ca1dfc34308f6 0x31740dd80870b3a 0x224415781790552) (w 0x30ce0f58c3291e7 0x246a62ec2e30461 0x31ce17a895b0632 0x31d603581110289)) (q (w 0x1852600c3511801 0x1d4a63bc0d101b2 0x318263cc85b1232 0x256c6304c7b98e6) (w 0x31f642887a310ce 0x84a48dc31f1235 0x86263fc95b04b2 0x320e0f78c818a0a))) (q (q (w 0x8c25d5c1c31755 0x106a642c319136e 0x2a0c3d14c8793e6 0x91c1184c898366) (w 0x7b426e885e9917 0x3236165851b03a6 0x323e0d789690f11 0x3ac4c183191631)) (q (w 0x209258cc2930552 0x13c2648c123023a 0x324e28587b38f66 0x1ce264ac96109dd) (w 0x1e6264bc75b01ae 0x276c2bd4c998a22 0x1d7c06b873c8af7 0xac451d892d1937))))) (q (q (q (q (w 0x28e43be4c9d819a 0x213264fc0ed0226 0x1dc2650c75d080e 0x106a651c73f080e) (w 0x261c46f841d077e 0x32963c78a36877f 0x329e39f80d70e35 0xc7c18c898318cd)) (q (w 0xa961528c7e98cf 0xc843b68a390d31 0xb1c076810d022e 0x2c640e081e5144a) (w 0x2c8c64789691306 0x4b251cc29301c6 0xb1c633825918d6 0x2c66149898303ca))) (q (q (w 0x319e4b281bb146d 0x16925b5c60116d5 0x3a2635c34b0692 0x31fe05f8003022e) (w 0x2fca654cc990875 0x86a655c5130506 0xf5c11882891806 0x229c46e826712c2)) (q (w 0xa642d082cd0a16 0x258c32a4cad8596 0x21ec4f8871292c7 0x143c136828110ca) (w 0x4b43a0802b13fa 0x2fc63f873901d2 0x20441498417193e 0xd7c4b1402b83ca)))) (q (q (q (w 0x31c463988650efa 0x31844ad82f70056 0xf14441402b8f62 0x31844ad81e50056) (w 0xa4c3d8888110b2 0xf164088c788057 0x215c0918bc10a39 0x1ed24b1c8510d2a)) (q (w 0x70c6308b1905ee 0x2f0628585a89633 0x258e5b589630bfa 0x1dcc4208b2d10ad) (w 0x1a54091896315e2 0x38420b8b1910b6 0x258e0ae83c501ce 0x7ac4c18c6110e9))) (q (q (w 0x258c51282cb0362 0xa4c0ae8a39078a 0x1a9c3628bb8878b 0x296c43acbcb0a8e) (w 0x216c42b85fd0b52 0x7b44f78c7c92c7 0x21f43a081d303ca 0x10dc05f85fd01d2)) (q (w 0x258c28888110b52 0x23624b1c0ed16d6 0x1d4c420847b08b2 0x2c6609e843a9473) (w 0x258c51c8b2d9022 0x258e015841701da 0x215c43e8c7b0ef5 0x60c5b58ca09473)))))) (q (q (q (q (q (w 0x19544558a390a26 0x1b1c36288df0dea 0x74c0d8835f09be 0x289416582ff18fa) (w 0xf144b18c71111e 0x4b21e2c02b0526 0x21e423480bf18fe 0x217456d84371892)) (q (w 0x195642d89df0f3e 0x32642d485fd1109 0x28f463349638a22 0x277c3cf885d0caa) (w 0x312232ac96310b6 0x277c3cf885d1632 0x1954596865510b6 0x16a410689648cab))) (q (q (w 0x6c442d89df12b6 0x8740a18ca8841b 0x260c17e8885047e 0x70c63082d512b6) (w 0x6c410685111022 0x19544478a250596 0x105c01583c50526 0x17645b687e28057)) (q (w 0x6fc29e420d9386 0x24fc47e841a85fb 0x1fbc23d820d0de6 0x16a42fe85f10fbe) (w 0x1f8457885110fd2 0xae01587eb0fda 0xf1608581111049 0x205232ac55709dd)))) (q (q (q (w 0x872304c2310c12 0x226c5af48118506 0x7c1ff8088902b 0xa040f480b7015e) (w 0x7e4ad82f50126 0x164a47ec4970e51 0x256c2e482830aba 0x3940ac882492c7)) (q (w 0x127c394415981be 0x1164484875a9473 0xa041094adb889e 0x21640e1871300e6) (w 0x514038882480e7 0xd6c1c34b1998ea 0x17fc19743878792 0x74c4f78864965b))) (q (q (w 0x256c3898073003e 0x133200fc19d0f62 0x2192039c52d0a1e 0x14dc5fa4c499796) (w 0x1254246872908ca 0x17d40e182ab18ae 0x84c1528b5698af 0x256c29b81e70fe6)) (q (w 0x16ac0e188ed0b96 0xbdc45c4b578bea 0x319e29c82309173 0xa941b983d50321) (w 0x256c0f3809718d2 0xdce12c8190854b 0x8c40f380970426 0x17442e78539097a))))) (q (q (q (q (w 0x12ec0ac872887ab 0x16741ea845f08ca 0x320c152882b054e 0x2c64072882500d6) (w 0x22e43b587b1033a 0x14f411841598386 0xf561d88354854b 0x2f2c0e98c8110c9)) (q (w 0x19cc44e8897057e 0x21ec00f827f0672 0xabc50882e500e6 0x3b41e280e500e2) (w 0x70c45c841702b2 0x1df200fc30b10b2 0x56200fc01f117e 0xbbc40d4159878a))) (q (q (w 0x1fcc0ac8c4b054e 0x20940358b5708ca 0x220c2fa8c5701ca 0x70c20b8803003e) (w 0x7e3d888590ed6 0x256c4158a0d0549 0x56610c821d04ae 0x10e2152c1011801)) (q (w 0x19c200fc417003e 0xb9417b8c970616 0x261c62442bf8e72 0xae4267866b0a0a) (w 0x2f5429b830b06aa 0xa9c2ce829701d2 0x220415f82af141a 0x1ce407f88590386)))) (q (q (q (w 0xabc62a895a878b 0x17b41348192897b 0x304153895b064a 0x12f40748297017e) (w 0x16ac2fa849911f2 0x22043d883c51106 0x2192060c8590386 0x133c43d850510ea)) (q (w 0xabc506802d00e6 0x1ce407f81c3057e 0x21941af8404857f 0x16ac3d8895b179e) (w 0x28ac29c8c46897b 0x325c25e882b043e 0x16ac2fa849911f2 0x200c06082bf1106))) (q (q (w 0x1ce442c88810f62 0x220415f83c48183 0xb945ff42bf90b2 0x8c424a8576878b) (w 0x117c23285390e52 0xf1441588ed043e 0x1df415f88830bea 0x216444087b10182)) (q (w 0x10f4401873901fe 0xac4408417003e 0x30608586ba803f 0x2c7215fc5131021) (w 0x1a5a1e2c50b0ac2 0x2c8a25ec07100d6 0x15de4c18231052a 0x42e34a810b0ee5)))))))))) (q (q (w 0xaac266829516c9 0x70c2888b7f1422 0x20ae3b084cc9023 0x260c1574875899e) (w 0x18345fe4b1981c6 0x106c1a783510202 0x23544c384151796 0xd7c26f86c10d8e)) (q (w 0x1a5c0188c8310ce 0x204422c80cd01ca 0x95c4268b190eba 0x87410c843703a6) (w 0x14440e1876b097a 0xf0c40287b510b6 0x360c01f0056 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(13,10920940892388331790341),(15,1116992224732446807),(21,100616656191575),(25,103374078517964623246032903),(26,65305262609910379665970351535225454596),(35,126457663250575),(46,1261030437330010129),(57,9335137994716478775460),(59,9187550532977523703905),(64,3800421130838347161622),(70,9961593105315117785094),(77,113260906021007),(78,4169401048307872243732),(81,8412530502476195242009),(82,247718872306884616),(83,633902378359572659780545953951),(84,436899746759082004),(89,62870636581021727692275848),(94,10404369013426501148695),(96,55011991546214832195797046),(99,100067639189659),(103,14942159953224739758086),(106,9335137994716411764893),(110,19948309149408545967489028),(117,99517749108884),(119,12617949347),(131,163424406791147737239764647940),(132,1148557009912316094),(133,8412404431376664789022),(153,31435023104297871358459912),(166,193520556703821),(170,9224371956933029240979),(171,4564091872092536202133049573490823),(172,626467786025364097802358243464),(173,310374907631947240924395466014091417723028),(175,11806195456741235449877),(181,968374537145360519),(186,7564052382712339865754),(187,1153060607526084765),(192,9335174030109158318237),(193,139104932995304),(196,5152286701149998147341654684778638),(212,14647012062339038109700),(213,140204444623080),(214,140204444623017),(220,160531650748420),(228,11342749829),(230,76473745654667421699965096),(231,1026915284316102788),(232,1026919682631049348),(234,193520556818509),(236,1085497268072390852),(240,10847144907794660253702),(241,10847144912193109417990),(251,819750800968704134),(252,1035923583082487942),(253,1035927981531652230),(255,1148557009912430780),(261,3481897),(262,945861454095721044207530156126),(271,1153061709319864508),(272,3910984495092619116572),(278,1040433780048076967),(280,102266259734690),(282,89471284018418509091504132),(283,7464206541841990579492301730054210),(288,1153060604975915181),(293,594282856124500891624589729940),(296,210015244132399),(297,13503521126143398363185),(298,7464659628803211030386869069488136),(312,1148550411634647238),(323,103912372101158),(327,1080968925809049744),(328,69825297047600),(335,92368640614409),(338,2150158273491163012866235582046214),(345,1072087508416986776079123554312),(346,279253416688271382),(351,9187564012436163166344),(352,130870057143775310284791816),(361,131956697014313),(367,138004615635100),(368,124258908332187),(373,1585336894333083677),(377,1031424932129906845),(382,9335097462319832473769),(385,1783483730783207455),(390,17614096576439003012277370320161398790),(394,1720444882952609823),(396,860288145685758111),(397,1148522920622260386),(405,139650796011678),(407,9445872513900143747292),(415,80273342496835),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(426,13691822212),(427,15302434948),(434,1540287703919812687),(436,12027736550504854511622),(438,8191322758109539254407),(441,67101913924231918769062030),(442,75264413966151874183225470),(443,126457663250566),(445,3579091732646768836616),(451,38387564205347330027282440),(454,15053020595190753755202),(456,923326993851793540),(457,186926976696388),(458,4685896380920115945497),(459,932334193106534532),(461,572008835561480217),(462,986377388634980484),(463,4685981958111478022175),(464,119860593524899),(466,200118431785004),(467,126034501605920164077404172),(470,9445818464106941358256),(477,193521630584909),(478,229254348963860),(479,1062190941012775684812910567445),(480,13209454081026391023695),(481,1491011),(482,9408961000907847622825),(483,70126220933327874010955926),(484,1860056472676393039),(485,2555858464788871334371309776289822),(486,1008927827197288604),(490,14832672900),(509,8892371093253319286929),(513,194072325898302),(514,391851654179397652),(515,1585336894333050909),(519,119861130453138),(521,2292169806060729590862042806558728),(528,3800452665381587591190),(529,31435650401719606072344584),(532,1396185709312139289),(534,14966907031),(547,1139534965237235890),(548,1017933926403367090),(553,13577312605488242360361),(571,193520556793887),(576,1585320400517718047),(581,1819524075560099884),(596,154487894016080),(599,1080983771162443888),(601,1010265461698437987236408148034),(606,1135000025098764425),(611,15436906723),(628,270242367599198228),(629,9445818463007429746864),(644,1085494517078286505),(654,572019281996005463),(655,4169401060401426366472),(656,270242367599181832),(657,13614165544744058691609),(660,200118633340972),(661,200118431744044),(670,9335097462319832473764),(671,1080994217999302828),(672,1135039063399170220),(673,138548934877277),(679,7010587001310781128854),(680,13503584176538181550126),(691,1080995317645164718),(692,1144046262788145326),(693,1144045712428351662),(699,6678505075586893062297),(701,13023910283276955811888),(707,636377351706831180215142916232),(714,4685720713594532995080),(729,1148539963320819823),(731,1144052860663316666),(732,4169180355983011160084),(733,227057674412070),(747,1069618581506773910340428619824),(754,9408961006405741690977),(771,1751936540138848260),(772,631406246227570903356657623197),(773,107764220035174),(774,1787965337157812228),(775,2287643984011888607240),(776,1751958533056086060),(777,1823994134176776196),(778,1842008532686258180),(779,414368550791315464),(780,1261038134985170951),(781,572010484828921878),(782,18858098736),(783,4169401048307872350216),(784,11843318661460032880688),(785,1589840493960421446),(786,3318025),(789,3514641),(790,1144031963700273247),(791,2629943),(792,4021795574921199894572),(794,3449113),(795,2629913),(797,3514649),(798,3547417),(799,3318043),(800,3547421),(801,176475777458198),(802,3547423),(804,4422080338314117699579800034803847),(805,3252517),(807,3350823),(809,13023869716791220813832),(810,8892375605650314879142),(812,391851654179430425),(813,14942340130748496445506),(814,32039855025573145724076050),(815,3252551),(816,1819512527466643500),(817,1842030525603495980),(818,2548009),(819,3449143),(822,3547447),(823,14093884489946423025695),(824,279256163923705876),(829,3547457),(830,80273342496875),(831,14647975838707683155993),(832,756685010740740136),(835,279249566853939220),(836,4685981958109129048112),(837,572010485164728390),(838,2941257),(840,436899746759016496),(841,14610298737421724516418),(842,125354124558468),(843,138548264091780),(844,1143994578694602878),(845,1080944183911415920),(846,1153061709319880894),(847,819740900598718518),(849,62870046267194771252543621),(850,153934379556886),(852,6715326459403781218327),(854,175925887311889),(855,963850593599782998),(860,62870636590031125970272392),(861,819735405523927094),(863,85772108734599),(864,76169005118268777643704407),(865,3449191),(866,3481959),(870,846779546430898324),(873,1035908187637710950),(875,1652879341253935148),(878,3481969),(879,14647012062339038109705),(882,981897982155882520),(883,1071984270167023814),(884,1008886589873487968),(885,98965845491844),(886,657604719426961424),(887,314470926191642825358326612016),(888,1040435979809554582),(894,725166961448943632),(895,725163654659670032),(896,557135889458790364289495687303),(899,6752323571581363339412),(910,1148557009375518910),(915,548888),(916,136354073264332),(922,1261038133911388179),(928,8560104494653659848837),(933,1148557009375060127),(934,9408979020804116619421),(944,15906414724),(949,1031423831812808851),(950,711649014467035166),(956,1261021641035636744),(961,15906414729),(963,572010484828921881),(965,77077802650529023699435670),(967,1116993323170717828),(969,170430141227039),(970,619042261483807790925434208406),(972,140204444549345),(974,13577312605488242499632),(976,193520556802065),(978,8781695141208258961583),(980,238048428613654),(981,1148557009912176828),(983,999917328870719511),(985,8560329705974331129990),(987,1148554810352263394),(992,210015244632123),(998,12101532530699741241369),(1005,76171218997788997823201428),(1011,13577312604388730732585),(1016,77380144848956864486310063),(1017,1148541615004549255),(1023,15089828501747556081668),(1028,1153060609605869661),(1029,77380587633869427754893516),(1030,9408663734191356371094),(1031,175930383761439),(1033,9408663734191759048854),(1034,31435871731111196889497625),(1035,126455917502535),(1036,1144046262788145329),(1037,77380661434346623051677854),(1038,12987079847173117673559),(1040,1080990366486749295),(1042,136349240836228),(1044,824258248953725061),(1045,8560320698773935521924),(1046,77078245489493028563836983),(1051,188029843783767),(1059,108203546837467972772610086),(1066,1396207697866973206),(1072,1860056472676524126),(1078,193528878342224),(1080,13691822217),(1082,1044961022799282308),(1084,1148557008301383839),(1091,175925887426591),(1092,188023401332823),(1093,117661570228358),(1094,2892057),(1095,104465887043734),(1096,846776247090651269),(1097,103366241173637),(1098,1148557008301703358),(1099,3383639),(1100,2810185),(1101,1544791853705510950),(1102,3383607),(1103,2547993),(1104,154485544902678),(1105,279253415144636436),(1106,7564052382712138514580),(1107,1071984270166614182),(1108,1261055728110739476),(1109,1720444884228038718),(1110,2941239),(1111,3800421122591070298132),(1112,423386195809214484),(1113,572008835561537558),(1114,423386197889835039),(1115,1148557009912430812),(1116,1139510222534189209),(1117,3383679),(1118,1540278906014588959),(1119,69824827285535),(1120,129757137502334),(1121,15906275440),(1122,3468402264856567775252),(1123,77078356066364781036322973),(1124,38386973864497125414797343),(1125,572017632325910620),(1126,9335178533710127866013),(1127,197369250168919),(1128,139104932995303),(1129,1148518522240098454),(1130,3416405),(1131,1589823999339372569),(1132,436900847076171798),(1133,436900847076171846),(1134,8560329705973257527465),(1135,3514721),(1136,2892097),(1137,176478126587984),(1138,4169401061503421349936),(1139,633901773896662832675353378978),(1140,210015244501047),(1141,2810177),(1142,1148557008301686972),(1143,30239791300639),(1144,67101249760377172994998414),(1145,5132043907440586469611377580548244),(1146,626461136084909589234153734276),(1147,61151627840759840220177423281523654704),(1148,9445872513899069612189),(1149,1661888742619406423),(1150,9150598493086273863839),(1151,1153060608666992819),(1152,20871364656),(1153,262470492037476332793191841836),(1154,824256599686299783),(1155,103366241001619),(1156,9445872513898734067869),(1157,21476401200),(1158,23689936944),(1159,77379738772830982207438876),(1160,9445872508950931939516),(1161,9445872508949925167261),(1162,153933305774085),(1163,8781695141206178586793),(1164,1139511323186667668),(1165,824254950418931862),(1166,572017632124321840),(1167,140204713124072),(1168,725165861937872926),(1169,127554691555464),(1170,3383655),(1171,1477288986652753928),(1172,572019281995743280),(1173,10939973686),(1174,9371635123209427206198),(1175,3481929),(1176,855784546461016217),(1177,680091377186824230),(1178,76471236595698683505442950),(1179,170432825581606),(1180,2629929),(1181,176473294159880),(1182,38387195238940657773371433),(1183,3449175),(1184,1085494515534733448),(1185,63475284052849770200481939),(1186,175930383663135),(1187,3449161),(1188,70126220951332925597876358),(1189,31435871618512959398289416),(1190,1139531116677685405),(1191,1153061709319880926),(1192,572008833883758630),(1193,633902378027445672222330732703),(1194,69825498578975),(1195,1044961022799618212),(1196,76171182140357687318487176),(1197,1139514621721690274),(1198,3449129),(1199,1544788004811014224),(1200,1144046262788087982),(1201,42540427911500931567403969048862859426),(1202,103366375415972),(1203,227052842434582),(1204,100617461989524),(1205,1540300898059345990),(1206,628940642055360348704992313486),(1207,15033630807),(1208,10201342039),(1209,1040454673118060696),(1210,175930383720496),(1211,9335097462319832735908),(1212,109413689344135),(1213,9408965508355497320607),(1214,5152286701149998147341654684712983),(1215,1139514621251829917),(1216,7896030720146971803800),(1217,851279847053607069),(1218,1126024165750956215),(1219,3514711),(1220,12752183459),(1221,9335097462319832539309),(1222,14094136728912508477534),(1223,77078245444448234050519202),(1224,1139511323186667653),(1225,10920940892388331929625),(1226,193521630584926),(1227,23689936956),(1228,436900847075967036),(1229,193521630584924),(1230,176478126571600),(1231,9445872508951535780027),(1232,3210048754887929675798),(1233,175929444253737),(1234,1333127614860410888),(1235,1337626268631859208),(1236,10920981424784978264089),(1237,3514697),(1238,2695465),(1239,31435023104310517017395208),(1240,238045945298952),(1241,1585329197751713809),(1242,98966516727829),(1243,67102393593621030745907350),(1244,819740904289386517),(1245,1017933926738911410),(1246,12101573076290661195793),(1247,12101573076292473487368),(1248,3547433),(1249,1720444884228038750),(1250,16321605477540953281576964),(1251,197370860912702),(1252,12101573072442370629657),(1253,1031427681043259565),(1254,139650795937950),(1255,1144034165945630846),(1256,1121523316177813670),(1257,176480139534374),(1258,77682819084263437972709545),(1259,8560329674634894049415),(1260,77380661294708645384437919),(1261,3023201),(1262,34156139369260889183748144),(1263,141303956144254),(1264,141304358969456),(1265,141303955308656),(1266,103366375415941),(1267,963857191877664901),(1268,1117010917370028164),(1269,436886549196644360),(1270,9408979025201894645919),(1271,4685981958110806589462),(1272,38387564200843728251985937),(1273,1544791851490902024),(1274,75564874335441879613825181),(1275,71937838568131166416920721),(1276,15200626083974682902576),(1277,138001327235220),(1278,1040432131183337631),(1279,75564874335441879278280861),(1280,210562785665046),(1281,103366240837765),(1282,136351589965989),(1283,9445872513900143747260),(1284,1044962122310688903),(1285,1153061708313157822),(1286,124807187701924),(1287,12101573076290526912520),(1288,124806717800596),(1289,12101532530699741241361),(1290,1040432131183132807),(1291,3800421126440300625942),(1292,8855256897381701705751),(1293,5192928280800835009900675947815069),(1294,1135011021691650204),(1295,1031423832416747653),(1296,131403921899695),(1297,9445881522744773197999),(1298,100617462079638),(1299,38387564200847577482494000),(1300,76473819180408546650243222),(1301,1153061709319749822),(1302,140204444623079),(1303,111230030337156604477898832),(1304,1017928977191755954),(1305,54406310894558284276244503),(1306,8191178623676855869590),(1307,9408663735841026490518),(1308,9408956492908831801503),(1309,9371770247692936200340),(1310,77380661434328480908484770),(1311,4016352904779426658705620790739079),(1312,104465887043719),(1313,12101573076290661326865),(1314,122408425186410819356295234),(1315,29058646064),(1316,1135007172259405847),(1317,1130533264211607716),(1318,631425893781140035533712720034),(1319,8486322015906839584791),(1320,125355601207437),(1321,13577880128860883583024),(1322,77380587534779238151790760),(1323,10921224649951651635236),(1324,1026924081684324520),(1325,136904835407974),(1326,4685981958661636284457),(1327,69825498669118),(1328,1080995317645164735),(1329,1139540462862303411),(1330,1148518522441531542),(1331,122113314174700370147098665),(1332,175929444237353),(1333,1657386792460812336),(1334,10921089541962360733732),(1335,968373436358566035),(1336,1010197459362789713817104908354),(1337,572010485298987070),(1338,1396149973036507155),(1339,9445872513899875115196),(1340,193522570109019),(1341,9445881522746920779935),(1342,153933708468243),(1343,5132068656567198261872026637025328),(1344,572010484359102495),(1345,1040432131183288470),(1346,29058629680),(1347,77380661434356521609445582),(1348,4685981958111478079550),(1349,13577871053491706593360),(1350,13691822245),(1351,119688342092277903713206338),(1352,103366375415845),(1353,29059702832),(1354,3137817),(1355,227057674731582),(1356,210015244607550),(1357,1148557009375576286),(1358,9445881522747390484639),(1359,1148557009375445182),(1360,1139542110049312935),(1361,1135025315879510148),(1362,15053020599040051101762),(1363,153933305675781),(1364,153934379556869),(1365,153934379556884),(1366,1135029716073299998),(1367,1148557009174143198),(1368,119687567288490562035482690),(1369,2150158270771006118223683948429316),(1370,77380587498732848476881044),(1371,210015244607582),(1372,631425893781194103469796458668),(1373,1148556456263868446),(1374,21476384830),(1375,76473265944715673285705885),(1376,4685791270896170439204197865914464),(1377,1720568580225638479),(1378,108312969494662),(1379,153941761663001),(1380,10920940888539839766533),(1381,125358956986572),(1382,31433842382078812268691464),(1383,9408924972660920205478),(1384,7932955736241568268447),(1385,175925082054687),(1386,1396146123605008409),(1387,633901773896397117542921642038),(1388,1148557009375428796),(1389,77380587633873822646280285),(1390,1819512527466668073),(1391,8892375605650314944687),(1392,1148557009375109293),(1393,981902380337037398),(1394,227057674862654),(1395,15034138649),(1396,3837202016899514548232),(1397,194072325898295),(1398,53198639737299335484866695),(1399,25703202876),(1400,139104932995241),(1401,572017632325533727),(1402,227057674731575),(1403,1139511323186667673),(1404,1860056472475123774),(1405,1139547059999326365),(1406,1139540462862303419),(1407,238045945315336),(1408,1265568675265019912),(1409,7895918079571503816727),(1410,11474343210751126437896),(1411,77380144857966262831538351),(1412,1144046262788169902),(1413,15053002578593220976646),(1414,1144052854421200991),(1415,8412562074958963245224),(1416,1153060606586691772),(1417,170427993546774),(1418,6653437518339196800118881595719705),(1419,10921224649951651635208),(1420,6678505071188846551193),(1421,9187550532977523703934),(1422,9408961004756541432034),(1423,119861130453143),(1424,515044718053547161499015979150),(1425,846776247694631065),(1426,15680241429891399876688),(1427,14832672933),(1428,463924094242095191),(1429,1148550411634647206),(1430,9335178533710396661980),(1431,14093884491596093440062),(1432,14093884491596093464607),(1433,202866405638224),(1434,34156213156237184021954608),(1435,8892375604550803300525),(1436,140754200436967),(1437,1585320400987488287),(1438,824256600089026713),(1439,1062977070912282788),(1440,140754200436965),(1441,140204444623077),(1442,1121526065091354820),(1443,1121523316177797229),(1444,9187519006128649724039),(1445,139104932995301),(1446,77380587633858430155210914),(1447,8486358058452854882472),(1448,1121527164602982497),(1449,140754200355045),(1450,227054990180374),(1452,67102393575606632236368007),(1453,1031423832416821381),(1454,1540287703248216083),(1455,1540278906014588953),(1456,1126026915805282482),(1457,436886550001983513),(1459,175925551824927),(1460,1531277204183556121),(1461,136905372737705),(1462,1121523316177100897),(1463,170434436251703),(1464,1860043827621445670),(1465,572010484829044765),(1466,8560329682331811217544),(1467,188570405363734),(1468,5192928284428313593642551459725471),(1469,633902377326244210292368334998),(1470,436899747228737567),(1471,1031427680908943508),(1472,9445881521099398504670),(1473,76776124413265903276703772),(1474,671070433029857302),(1475,11806740463773598007344),(1476,77380661434355418943291554),(1477,9335178538108174377117),(1478,17181909097),(1479,6235715653377287422097),(1480,1860034479021023257),(1481,175926021529617),(1482,210015244632119),(1483,197370860912695),(1484,8523395679382683246727),(1485,9335137994716412084412),(1486,9335137996365948010660),(1487,8560320698774405283972),(1488,9335097462319832400004),(1489,31435281358738545006813192),(1490,140754200338601),(1491,77380661420845722727334094),(1492,188572083085343),(1493,8560329707622390735017),(1494,1148557009375502556),(1495,71939646596761015184359593),(1496,1396149423549374502),(1497,4685968444013859700798),(1498,815249400700018821),(1499,131957436235919),(1500,1612349146718330967),(1501,10330568524683177787400),(1502,170980367065110),(1503,1400671166997651487),(1504,140754200354985),(1505,1040435979809603753),(1506,1148557008368713906),(1507,1031423832416788613),(1508,8560113501852780404871),(1509,188023401275414),(1510,999919528229519510),(1511,9408965504507206557855),(1512,1148557009912447198),(1513,26296571794549288422514692),(1515,103366375415956),(1516,11437553330685045162015),(1517,1720444884026613847),(1518,8560329705973257527431),(1519,1261055726500126728),(1520,252559716987521837668862312452),(1521,8781695141205171814550),(1522,5152328797761643523430703074508974),(1523,314470926191642827008533577776),(1524,423386197419827220),(1525,423386197419859993),(1526,1008926177124515936),(1527,262470492037476332790507159556),(1528,14906410421716219519017),(1529,1044931881915957381),(1530,1153060608667254963),(1531,119860593524916),(1532,103915929854108),(1533,8560329705974398263431),(1534,119687567288493311217205314),(1536,32039854985039649364393990),(1537,117661570228361),(1538,108202919607636518030991401),(1539,968374537145335961),(1540,3210048754887929675807),(1541,11474343214599618478088),(1542,1396172513494884393),(1543,1950072384023330824),(1544,13691822229),(1545,572010484828921904),(1546,100617462005910),(1547,227056064061462),(1548,76169189639766458592690329),(1549,3837202016899514548249),(1550,9335083949869669654692),(1551,1720444882952626235),(1552,1860056472676524094),(1553,1661898089072222270),(1554,314470926191642830307269787696),(1555,10920940892388331913241),(1556,9297848146915528572982),(1557,572019281996030046),(1558,572019281996030039),(1559,1860047126223708247),(1560,9408979015306290380975),(1561,855784545857036423),(1562,1396163717401862163),(1563,14905446627756328017964),(1564,76471236537145840095379486),(1565,111225861386504545709457449),(1566,1035947774888738918),(1567,1612380483202383975),(1568,12148039828),(1569,981897982156013608),(1570,77078356138425124323057812),(1571,9408699767386824523935),(1574,1040457421158785193),(1575,631425893117043759524246388760),(1576,77078356138432821441503394),(1577,188022327271431),(1580,9445872513899338105005),(1581,42374274382318465582653206826595852438),(1582,619027450555899340452879679642),(1583,1085469776657326242),(1584,1031427681043259561),(1585,633902378470253114877558464674),(1586,9334809190150695092252),(1587,9335119980315284979874),(1589,9224173766658688598148),(1590,1040432130579153043),(1591,1144000075715584093),(1594,6235720160275651002503),(1595,1842008533156143110),(1599,824244503850426503),(1602,4503148070659668846165739286274198),(1603,3837346153530013548552),(1604,824251651481321574),(1605,1067455377946484898),(1606,108205613165573941303795816),(1607,12282257556),(1608,1116993323573371012),(1609,75264155684703894810968198),(1610,628946084066479763372562038950),(1611,136349912072213),(1612,1148554809546907817),(1613,1144000077460652053),(1614,628928854991671572526755987477),(1617,106393736979086900808310814),(1618,631424380188683624286507966596),(1619,711654513232298005),(1621,9187564012436163182725),(1622,5152348603290450520519535800631446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751466,get4 s2751466 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751466 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a410c806b1925 0xe0423982a48d8f 0xd7c44483651796 0x1b1c42842a598a6) (w 0x225c4a382a514b6 0xfbc25c86b10d6a 0x2bc4420885708b2 0xabc508895b086e)) (q (w 0x22e43a9879f082e 0x1b1e33d86e286cb 0x204652d89d710a1 0x1ad444b89470549) (w 0x215c1f784b90d62 0x10dc420845915e2 0x1ac40888b90ea6 0xd9406f80e50d2a))) (q (q (w 0x86a152c3c30ff2 0x13bc649825d00d6 0x15dc59181e90b42 0x1eac55c436585ee) (w 0x6ec0d783648aef 0x151427743658a16 0x116440e49d78bb6 0x21a43aa884310c6)) (q (w 0x2144616885c9573 0x105c17b83650aee 0x215c21b88410376 0x188c40e436595e2) (w 0x11c419281088c47 0x21742bb88db12b6 0x2072311c8570c46 0x16a44ef847b15d6)))) (q (q (q (w 0x1dcc311835f14b6 0x2bc442b845916fa 0x188c1b287528c47 0x6ec0d784371082) (w 0xac15287f906cb 0x1332152c6c1003e 0x188e1578a110b8a 0x5660e1892302b1)) (q (w 0x1c4035834b1741 0x14440e1876b02b2 0xa96360801f054a 0x27ea360cc0f0d55) (w 0x1d4c46dcb8b05ee 0x215a491c0cd01ae 0x21442a389df95e2 0xae252dc5fd1782))) (q (q (w 0x16ac2f48aeb85fe 0x2ee42a28a5b10ba 0x1aac353866d0d8a 0x17f45e088511796) (w 0x1fe4397843b01fe 0x7c015841710b6 0x1e0c2664a5b854a 0x13145d58bc10b0e)) (q (w 0x15023c1c1c30a22 0x133412483b316d6 0x144450882af099e 0xb43b04b238386) (w 0x22aa3b0c4cf099a 0x2ee418586c50dea 0x1cf439887370a8e 0x14409b4b578e4a))))) (q (q (q (q (w 0x1b1426f81d30432 0x2d7c35586a70c7a 0x219c1af880501fe 0x2dac06681c316ae) (w 0x1e0c2888c991646 0x14442d4843b0bfa 0x7c015841714b6 0x77c4d0401f854a)) (q (w 0x97410a42a586ce 0xabc03b895b1542 0x6ec11843679422 0x260c15482af052a) (w 0x118423380128f07 0x2c8e363833a94b7 0x1f825abc01f0fd9 0x1fac5ab85fd174a))) (q (q (w 0x7c3f04b65803e 0x2e865a587e896d7 0x2f9c0cd827f0e09 0xf6c1ee830b12da) (w 0x1d9c0f485450ad2 0x3b408189d116a2 0x25ac20e8359102e 0x1fac5d0856d0fae)) (q (w 0x2ee25d5c7ef08f6 0x2a2a5dcc7e31042 0x2f065a88b450a8a 0x2eac4c386f70419) (w 0x1fac5d087ef08f6 0x1c8c5b58511123e 0x1f7c5ab802b0fd6 0x1f5a106c01f16ca)))) (q (q (q (w 0x144448f87ef0f0e 0x2d943ef820d16d6 0xac00f87eb16ae 0xae1fc8086803f) (w 0x17c13f861d0271 0x10fe20b843e841b 0x107230ec2730675 0xd844f94b5796ee)) (q (w 0xd6c5d149f398a6 0x27ce4f98c77071a 0x228a580cb010271 0x254c4ec4b6581fe) (w 0x2dae512895a92a7 0x305c3194ba381da 0x258e1fb89629757 0x1cc038806b0695))) (q (q (w 0x70c3b5850f02b2 0x2aba5ffc85917ab 0x129c51c4aaf8abe 0x303e221846c9473) (w 0x2f2a0a3c14702fd 0x2dde08482ff16ee 0x305e22f846517ed 0x32b2624c055026d)) (q (w 0x2edc2f74c4b83da 0x121c6004c558322 0x315e0f68c92890f 0xc642a74c69898a) (w 0x30608880c08a9f 0x2a0c16685e3114d 0x271c26e4c7183da 0x271e4bc834689bb)))))) (q (q (q (q (q (w 0xe02639c50b18e1 0x95c0fd48999132 0x22d618488b498f3 0x257c4444c7b88fa) (w 0xd345a3495f87de 0xc744db4b478ae6 0x17c13f8520936f 0x320618f82ce98fb)) (q (w 0xb2a350c9b10d41 0x2ea445e49b1821a 0x2ea61918930917b 0x320e0d781b10429) (w 0x2ef623e8bbd0f25 0x238c649c27f0675 0x11943944c9987ea 0xc0461b4c9f88be))) (q (q (w 0x1584192869c986f 0x231e23488c69943 0x1ce596859900e5 0x289a654c311165d) (w 0x14e410f4a2784fe 0x25fc62f87f0995f 0x317c27542f185e2 0x143c29682f1133e)) (q (w 0x13ae24488b085e3 0x1a62542ca850dc5 0x15ec4d94c5f8222 0x210a658c3f504fe) (w 0x117c5a64cb3886e 0x16ac5158c4f1862 0x28043374c4f8e3e 0x1f12337c47b0206)))) (q (q (q (w 0x2102500c721086e 0x1d4a65ac84316a6 0x25b265bc75516a6 0x32e62b183db07ba) (w 0x99c134818913a1 0x283a0c4c56904c6 0xfc45094cbb80c2 0x141c2868850997b)) (q (w 0x1fe42868800997f 0x17a41ed8a2a9983 0x132447f4cc38b56 0x1fa2662c2af0552) (w 0x331e3f187df185a 0x11b41cc8443174d 0x1eac2e78cc501c6 0x3012664c5030b56))) (q (q (w 0x28ac2a28471119e 0x233e1af85ab0bd2 0x132a0c4ccb90311 0x53c29c853d158a) (w 0xf741ed88f1190a 0x44c26285030ac6 0x222c13189d091e3 0x2582478c8f10ad2)) (q (w 0x7d45a482cd063e 0x1e7218fc11311e2 0x2fc16548f18dba 0x1072665c1f9190b) (w 0x1b045e54ccd8d82 0xd061a08c008d83 0x333e3f188af0fad 0x2762668c2630599))))) (q (q (q (q (w 0x28ac192895b195e 0x14c1f38ab293b3 0x4e425b83bb14f2 0x1ac4355863d01b2) (w 0x14e23d841d112e 0x1ca2657c0970461 0x7d44124cd38886 0x335e22c875a99ab)) (q (w 0xd5266cc04909e1 0x133426581cb1622 0x216443d84c50a5a 0x13ba66dc4f709fe) (w 0x32542784cdd8ac2 0x13f466d8864992b 0x8c41168cdc99b7 0x16bc23185ce845b))) (q (q (w 0x155c2aa82310e52 0x8c2489c9130f62 0x155c55f4cdd8a6a 0x27d41184abf8b02) (w 0x15762ae858c93eb 0x2f62536ca6d0289 0x17aa5dfc489177e 0x2e2418d855919a6)) (q (w 0x87c2e785350a66 0x2f662f985ab0f62 0x17422bfc57f1711 0x15fa2d6c5ad08c6) (w 0xc74623457f8a6a 0x24f61af893c988f 0x1cc2669c46911d9 0x2b7c1184cb39966)))) (q (q (q (w 0x121a56fc5990b5e 0x197420f841b01fa 0x13345888a8c890f 0x17ec50385990996) (w 0x1f8232ec50d0a5a 0x1fac546c5fb1682 0x2cfe2808b3e99bf 0xbe45c4856112fd)) (q (w 0x33862b3869c85f3 0x2e4058825b0519 0x338e18c86f084b7 0x27d2633c5af18cd) (w 0x27d62e885390632 0x339629b846b0b95 0x15142a38b510e61 0x33a60c48b5099cf))) (q (q (w 0x2d443fd40c18182 0x78a675c5450a8e 0x8e4100820909f6 0x184c187864d0916) (w 0x3f4098833b067a 0x36402986790cae 0x9ec1df8c1301a2 0x18c1bd405388f6)) (q (w 0x2224208889883c7 0xdee1f7895f06be 0x25fc2e78c670ba5 0x22666618ce08c9b) (w 0x78a17dc2d505f5 0x14943f34c1387de 0x200463d877a98cf 0x32060f88c8099c3))))))) (q (q (q (q (q (q (w 0x217a290c0630a41 0x23ee28d8a6b11f6 0xd7c0e989d110d1 0x9ec04e85b906b2) (w 0x15f41a7863094d7 0x33b649786dd0702 0x186a677c195063d 0x33bc674880101da)) (q (w 0x2d443d68417032a 0xa644984cef9092 0xcd2678c3190462 0x152c4fc43358d8e) (w 0x27421e4c3e50792 0x114c1ac8379162e 0x270449f86dd0836 0x2f6c37c86f30dea))) (q (q (w 0x4221bcc27b09fe 0x237c25b84711216 0x114c37186e10cf6 0x27e613d8b510a8a) (w 0x113c36e8c671181 0x13fc20d895f0d4e 0x2c5e3f1881707de 0x1f5c36c89251809)) (q (w 0x1d9c2a2832308a6 0x11c423e8bd10212 0x13fc3f18817162e 0x1f8258bc3ef0fde) (w 0x2c5c1f784ff13f2 0xac451949f98fde 0x1f8c0318ccf0d82 0x2c5e21b87229467)))) (q (q (q (w 0x222a519c7df1466 0x14dc08489d10fe6 0x16e44608b4d03a6 0x1c8c2af8561182e) (w 0x140c2628437163a 0x27e43ef8a330fc2 0x1fa413d8789082e 0x1fbc2f885ab0f76)) (q (w 0x27e43f447f399be 0x28ce5c8863293f3 0x2e245ef82ff0fae 0x27b42b087670d3a) (w 0x26d403188c70446 0x10dc2f887890e46 0x3e45d58bde9723 0x18c46389ed0ece))) (q (q (w 0x10dc3c48723136a 0x27e43ef8b910fc6 0x337c3dd87ef0fe6 0x101c18f87468fe7) (w 0xc2c0cd88df0fae 0x2f9c38287670dc2 0x15146588af30f3a 0x78c39187e116a2)) (q (w 0x175413d8789082e 0x12b466383ef08f6 0x2cea18fc7e909fe 0x2712463c94511c2) (w 0x6c4b5841d06c2 0x1b6418589c1112e 0x15143ce8be70dc6 0x14c46387e116a2))))) (q (q (q (q (w 0x9ec3ec87e5063e 0x12b466383ef08f6 0x193218fc7e909fe 0x2d4c3f048e188d2) (w 0x1eec18f87df0bfa 0xe143468bb8938b 0x1b0407e80f31802 0x13fc3ec87e500c6)) (q (w 0x1a3640b87e30fd2 0x130c1f0852308a5 0x1c144da819f08d2 0x10dc39189f10d1a) (w 0x11c424484850ece 0x20843f188170a3a 0xc7c3ef85fd138a 0x13fc13d87f30792))) (q (q (w 0xc7e66f87e90f76 0x238c19e45238fd6 0x78c20c84e88d1b 0x1fce1f7827b013a) (w 0x914041835509a1 0x112c2074085810a 0x261417180c98192 0x19c41242458532)) (q (w 0x112e24d8bcc8533 0x41a40bc293178d 0x1c9c06e41078e4e 0x26060d9898081bb) (w 0x318a304c9830c11 0x31043c149858be6 0x271627f8cba8f07 0x1c1a2bfc5850afd)))) (q (q (q (w 0x157c65c45859882 0xa9608282a48e0f 0x26324f6cc411475 0xbdc479498d8b3a) (w 0xe1e1f2838691e7 0xc324b1c5ff12c5 0x126462d430d86c2 0x27c617b890686c3)) (q (w 0xc324fcc5f5189d 0x142c1b3430d8686 0xd9e4bf89f48687 0x290416581230659) (w 0x2c3c34c822303ea 0x26441498a59149a 0xcb617b80ef13e2 0x247c34c89791691))) (q (q (w 0x26444f8832d0a06 0x18c566432d8526 0x24ac09e80e89323 0x29340088007191e) (w 0x27d619682b110ba 0x11641f785451669 0x213c27f827b16a2 0x247c2fe89e30ebe)) (q (w 0xcb44fa85030b52 0x247c2818a4c865b 0xc7c19687d50f0a 0x2f442af8aca865b) (w 0x27d63fc8be908e2 0xcec3fc86371151 0x28ac17f872f04f6 0x1eac2e7846d0886)))))) (q (q (q (q (q (w 0x256a221c5f10b56 0x1da43c68b919942 0xb9427480f901fe 0x256c650871a9757) (w 0x1c6438f845916fa 0x2f425d5cbab0e4a 0x2fac4ad84710ac2 0x1fdc3a8872d0f36)) (q (w 0x15da221c4431756 0xbdc45c81ff048e 0x28ac44e8aea9757 0x2eea575c4710c66) (w 0x9ec4d44bb980c6 0x74c550865d10fe 0x2d7c1ac89d109da 0x18cc31c88970416))) (q (q (w 0x2eee26285031772 0x6540e58c5f0311 0x2d4446889f11172 0x12e20c4c437109e) (w 0x6243af8bc788b2 0x19b446f87930f02 0x151422986e30dc2 0x21fc1f78b5109fe)) (q (w 0x1cf421b88d1109e 0x105c403885d1776 0x2ee45758ccc8f27 0x215a575c06301fe) (w 0x27d43974bbb91a2 0x17c417b81770f56 0x9ec2f8844293eb 0x2bae2f88aea8887)))) (q (q (q (w 0x11c424c88b50e35 0x110c3fc8aeb13f2 0x7fa221cbbb13ea 0x2df429287731722) (w 0x1e7c3a9845913ba 0x9ec27f85f107de 0x10dc5d587f91082 0x110e5dd856d0886)) (q (w 0x110c45ac503123d 0x22d43e344438f26 0xc7c19684430faa 0xc6405f82c8865b) (w 0x279415481c701d2 0x2602221c29312ca 0xac4647892b027a 0xc6c29c81fe8f27))) (q (q (w 0xc8c3c98a4d147a 0xa4c2f88a23169e 0x256c47084428f27 0x3b407c8a250f02) (w 0x18c42786c10bfa 0x21fc3dc873d14d6 0x71c678492b9696 0x257c4ad862d12ca)) (q (w 0x213c4968459144a 0x24ac21b88171706 0x1f5442e8b4b10fe 0xac43c988690f72) (w 0x24ae196831f082e 0x38c0d089330289 0x12e45b886b0925b 0x24b43af893388b2))))) (q (q (q (q (w 0x187c02880610e2e 0xd7c0ed884f07de 0x1cf45a5887f09fa 0x1cf421b885d115e) (w 0x21a43ea8807115e 0x22be4ec881a8e2f 0x256c3d5492d88e2 0x129c24f83250dca)) (q (w 0x27d618e88e69303 0x1fe24b8c12f12e1 0x25c43fb849913b2 0x18c36080f90ed2) (w 0x257a4b8c78d0be2 0x2d0c66482ef125a 0x1fdc56b87f91982 0x25c43928437123e))) (q (q (w 0x17c42d587fb0f1a 0x2f1a496caeb0f1b 0x1d5419e867911be 0x9ec1f782e505ee) (w 0x21445a188631992 0x1cc421b891f1086 0x26044ec49718be2 0x17c438f871b0e5e)) (q (w 0x1dcc19289f49303 0x27e628a85ab0f3e 0x9ec348c3ef0d21 0x11c44af4a6b8f5a) (w 0x99c192894f0ef6 0x29ae1728a6b12b6 0x1d0c39f832512b5 0x332417b8a6b08b2)))) (q (q (q (w 0x260448f89f91686 0x233c17f89a10206 0x13f41af85f1095a 0x21024c0c97103b6) (w 0x27624d0c72f086e 0xc2460449f98932 0x1cb44fc871a94d7 0x1b146024aeb8e3e)) (q (w 0x1a743538b4f8a8a 0x256c23883251112 0x1e6c3b88cc913b2 0x2bac21b891f1686) (w 0x13f44c089a114d6 0x24b44b881db06be 0x1e3638b85f10f1a 0x2df423889d90ec9))) (q (q (w 0xbdc3a2845912be 0x1f1c5a187cf1992 0x1c8421b891f0f8a 0x1ef43c2835f080a) (w 0x1c5c2f8878d0f92 0xcb618f832d1256 0x1c5e17b846914a9 0x3a4111800b1995)) (q (w 0xa4c4f282a9161e 0x24ae26485d28f1b 0x24b617b846912ca 0x25ba4b8c30b16c9) (w 0x32fc2d44981825e 0x6c44ad49d98bf6 0x1b040768a250596 0x2d2c38b878d13b2)))))))) (q (q (q (q (q (q (q (w 0x17ec097829311a2 0x1c5c5a587f88e2f 0x2a4238bc0631302 0x1dcc4fe899112b6) (w 0x215c13d82930f3e 0x16a427b84eb0a06 0x1e3638b89810bfa 0x1dec3608ba30885)) (q (w 0x27f609788630f5a 0x1dd422182e50a41 0x264a290c12f0f46 0xe140e9868f1382) (w 0x3cc07e83410596 0x1474360848501da 0xe1c47d852106be 0x145449689fd04f6))) (q (q (w 0xa4c2d484f70f1a 0x26042fe84eb00c6 0x294c27745218e2e 0x18e40e984cd0dba) (w 0x264409d85b9036e 0x13fc0318503098a 0x30bc342478d84f6 0x3cc07e8341070a)) (q (w 0x14743608547090a 0x1fe43c687fb06be 0x1ff440084ff070e 0x3ce03187170a42) (w 0xc2c07f88a11771 0x2dcc3a940f381e6 0x2bdc428835f1082 0x23445a584170876)))) (q (q (q (w 0x2b02290cb4b0ff2 0x338c4f682cb176a 0x1b063cd82930226 0x1dcc33d890b1261) (w 0x9ec20388c70d7a 0x210442b875307de 0xa4c079872f15ee 0x11642a288ca8e2f)) (q (w 0x21243ac847b16a2 0x24d409e82c88f1b 0x2f9c5a484f105fe 0x2d442a28a2112c2) (w 0x140c14985d508f6 0x20dc276413d898a 0x24743398545112e 0x1dc424483110676))) (q (q (w 0x13fc13d813d0d82 0x131421d8af70f1a 0x1c5c2ea84170a06 0x1cc46168736827b) (w 0x116459446c18e5a 0x21243ac886308f6 0x24c454986bc906f 0x30b446387751572)) (q (w 0x228641b85d507de 0x2cf418c895b1395 0x147424487711262 0x9ec4508cb30f36) (w 0x4f43608af7106e 0x3cc29082930e2e 0x1fe40e580c0827b 0x1fec20b8c391172))))) (q (q (q (q (w 0x20043fb847b0a3a 0x232a060c7690baa 0x1d243fc845919d6 0xfbc13d88c70182) (w 0x1c943fb880108f6 0x4f60798521027a 0x1cba290cb4b0e5d 0x3cc2fe85a90a06)) (q (w 0x27ba360c13d086e 0x289416380ed03a6 0x1c5e17a895b0632 0x1474244871b0886) (w 0x1b0428a8cb3125a 0x16a438f85210e6e 0x12b40798293086e 0x1c92290c13d0bfa))) (q (q (w 0x3cc09e8521086e 0x32fc49e8840827b 0x1cba290cb4b0306 0x13fc13d86ef19ce) (w 0x1cb439b847b07de 0x91c2e646c18616 0x1dc01185a7039e 0x3b437f8545028a)) (q (w 0x11ec30d8c9917ce 0x215c13d88410616 0x22e4154859d0b42 0x22fc0ae82f701c6) (w 0x4f429082d30d82 0x2434203402381e6 0x9ec18585a78ea6 0x1da602d8bee8ddf)))) (q (q (q (w 0x1bbc420483787d6 0x4f4290802310ae 0x1754677877a8047 0x11ec5b68be68ddf) (w 0x44450481449143 0x22843b889210dd2 0x72c37784ff04f6 0x140c07188b913e2)) (q (w 0x270452b46ef898a 0x23a42a286f909de 0xd042678379036e 0xf242628503069a) (w 0x404082827b09fe 0x1da21bcc30b1166 0x2314643845d08aa 0x24742a284ed06b2))) (q (q (w 0x22cc082810106f2 0xf2426285030616 0xd021bcc27b09fe 0x270444b8c350066) (w 0xce37186d90cda 0x225c61a8c530681 0xdf41048651113a 0x14940db80330fce)) (q (w 0x13fc1a684cb099e 0x2b94339403384f6 0x14435c437d8676 0x1a3c4e283850e16) (w 0xf3c1ec8257148e 0xd64026888b03ee 0xdf42a284ed09de 0x1d441bc84850066)))))) (q (q (q (q (q (w 0xf2445088450ee2 0x1bbc3c684ff04f6 0x105c0118503098a 0x22fc18582b10e4e) (w 0x3cc09e85210d82 0x212449e88628047 0xdf649e885086f3 0x19c36944559082)) (q (w 0x22e44f881450396 0x243455c445d81c6 0x3b4387819b08ba 0x11ec30d8c990eea) (w 0x175445f830b127a 0x210a22ec37904f6 0x9ec22a845d1252 0x1484360802306f2))) (q (q (w 0x8e09e830b01e6 0x3cc01184370e5d 0x2d4a22acb4b06f3 0xde401185218bfa) (w 0x1cc413d892886f3 0xde421b830b0e6e 0x3cc09e802308aa 0x13fc27e88628047)) (q (w 0x1f1c5b688ca81e7 0x11ec4b78c6508b2 0x140c3e3413d8f8a 0x8c09e85fd0b52) (w 0x1f3c5a587c6827b 0x1f3a1bcc47b0a3a 0x2d2c49684430e2e 0x1c8427587650f8e)))) (q (q (q (w 0x1f142fe84370b52 0xa4c09e87c906f2 0x4f601187850f7a 0x1c0c0cd8ce90f8d) (w 0x1d9446887cf1932 0x2fa407681030e42 0x105c3e2847b0c36 0xc2c15880230baa)) (q (w 0xfe46214443827a 0x5dc2e984c30a6e 0x215222ac2f708d2 0xd6431989d1113a) (w 0x11543a286591152 0x1f1c2388703033e 0xc2c07f88b3041a 0x22fc3b284430bfa))) (q (q (w 0x8c09e88d10f9e 0x8c22184ad1402 0x110c1bc87c88887 0x101409e43798046) (w 0x8c22187c906be 0x4f421b8720827b 0xcb401183790f8a 0x247c3f74023863e)) (q (w 0x174c2d78cdc827b 0x8c2196c97f0b9e 0xd9c2cc85af05fa 0xde6429801e85fb) (w 0x17f42d48ba509ee 0x101609784170876 0x110e625811718d1 0xde627b851106f1))))) (q (q (q (q (w 0x4ea09ec023027a 0x17f421d405f80be 0x1ae62fe85a88cb3 0x312c08989550ee5) (w 0x215c28e83ef10a2 0x1fe44208af108f6 0x1b062ea84170f3e 0x110e634800d0885)) (q (w 0x1b045d084f90fc6 0x1f5c2ea84170876 0x217a38bc3790d72 0x21ac4228443185a) (w 0x1ff4578843710a6 0x105c38b801f0e66 0x1e3238bc4050baa 0x2124670886319de))) (q (q (w 0xac42ea89d910ae 0x24dc26b85de8ea3 0x1aac4c3866d0dee 0x2a34424847b12d6) (w 0x1c5c185875106be 0x1a5226bc4170876 0x1bfc67447519022 0x26cc20380ed0ed3)) (q (w 0x1bdc49f88df083a 0x19bc2ef87670de6 0x1f843f18b510a8a 0x175420b847b0cdf) (w 0x1f7c2b6830b0562 0x105c21d84d709f2 0x4f6011813d0e2e 0x8c09e87e5003d)))) (q (q (q (w 0x4f60118405162e 0x2e9431181430cb1 0x10ea202c1590386 0x1d4226bc4170d82) (w 0xd0c07280df0286 0xd0e3cf885106ca 0x10ec1a184f913bd 0x2104429801f09ae)) (q (w 0x247c20b840510ba 0x4f435c83790687 0xb3a011c02306f2 0x123c47e413d8b3a) (w 0x101601187ea86cb 0x2eb42f982f115f5 0x91411842f18f62 0x262c4ad8adf0632))) (q (q (w 0x91614984c51902 0x10f2247c8650a02 0x223a21ec023082e 0x3b445d85dd05fe) (w 0x116420388d90d62 0x11ec2028af70eb6 0x212c21e80231106 0x1f4221ec0231006)) (q (w 0x335226bc7391556 0x27b4165889301be 0x3b44328a2512b6 0xa4c3d8841d1112) (w 0x2224076848e8cb3 0x123e3d88417083a 0x13f45ae84870709 0x912243c06306be))))))) (q (q (q (q (q (q (w 0x2cfc0e585011922 0x123c242848710ca 0x18e43be8897125e 0x1f4426b84eb0c66) (w 0x1ec4411886f082e 0x14b44018883080a 0x916011873910b2 0x31840398963193d)) (q (w 0x28a2039c7b10386 0xa4c50382a7038e 0x91440b878f16d6 0x1ec42ff885900e6) (w 0x10f40118803080a 0x9160e98b8680e7 0xd2221fc023087d 0xb2c2d280df03ea))) (q (q (w 0x13143c7898d13da 0x219437b8859102e 0x1ec432c851d130e 0x220c039887b0526) (w 0x8c2028803087e 0x71c18c8b5880e7 0x224c06f882510b2 0x28d44ad82a70552)) (q (w 0x12243be8113033a 0x10f421f807308e2 0x10143d888030526 0x220a039c0231106) (w 0x8c03987390736 0x1ce44b888828737 0x2afa21ec02300e6 0x262c383891315f6)))) (q (q (q (w 0x140426282f709e6 0x1bfc1ac88650eb6 0x2e4c20d8889080e 0x19ec49f88df0fa2) (w 0x1bcc37b81d317aa 0x23a44a888590df2 0x22fc30d877d01da 0xc2c15884050f62)) (q (w 0x212c23d839b00e6 0xab221fc0231106 0x38c17b84f11256 0x113c56d875b0b3a) (w 0x106c40e840706b2 0x1bdc262893f11be 0x23a442c81d30de6 0x11ec1cd840512a2))) (q (q (w 0x21ec54488650c0a 0x1cc185884b087e 0x21c21cdc0231106 0x10fe626815912ee) (w 0x256a243c4c50386 0xff4588858d0aae 0x2cfc26581cb06aa 0x14b42ff8501098a)) (q (w 0x135e45684de87fb 0xd7c27e81db056e 0x2f541fe87d110ca 0x1ec443d843d10b2) (w 0x220c039830b080a 0x1ca1cdc39b0046 0x220c1cd827b0522 0x20dc1c242918046))))) (q (q (q (q (w 0x1a3a21ec4ff0702 0xd0421e84df948e 0x9ec08081050832 0x40448082b88203) (w 0x9ec1e48291090a 0xc2c411886f09fe 0x8c44180730736 0x2194262843e80e7)) (q (w 0x7c0e184f709f2 0xe6c42c80730fa2 0x1ce011840510de 0x1ec45ec8c511711) (w 0x29a080cae10be6 0x31ec40140a79472 0x8c20280730202 0x336c5c888648523))) (q (q (w 0x1c721cdc7b109fa 0x17cc2d58ca113ea 0x13ae44d8888887f 0x10fc432835f03b6) (w 0x200c2f987b10736 0x8c20280730202 0x21941fe88588737 0x40c14884211096)) (q (w 0x200c3d8839b0efa 0x8c20280730202 0x1df45bc8a068523 0xd7c0ed8a6b10b2) (w 0xa442388b8110ca 0x200c2f985ab0f62 0x1014039887b0202 0x2c4c3be42918046)))) (q (q (q (w 0x17cc2d580a68737 0x29e3d8898515c2 0x1df44588bff0e71 0x21ec14887d1014e) (w 0x10fe011840500e6 0x2e04432835f1179 0x29c3be843f08e2 0x40440182910fa2)) (q (w 0x1014011887b0be6 0x87a053c0730b56 0x2964645429194ee 0x288c51e82a7043e) (w 0x8c4588738887f 0xa9c0e38a368b1b 0x163440b8a3d0f1e 0xa4c01187b110b2))) (q (q (w 0x163603985f5080a 0x256c10f853910b1 0x11c42f583210636 0x13ec101458d8b1a) (w 0x256c50289648cb3 0x1ae63d88a25146e 0x3b403984050046 0xd6c36b85508d83)) (q (w 0x1f9c11d8301060e 0xcec444841b0f3a 0x19ec44b86dd067a 0x12dc35e86b10d6e) (w 0xd6e1f7827b09fe 0x106e20b84ad0871 0x106c425836110b1 0x40c07f877d0e72)))))) (q (q (q (q (q (w 0x1ec407686c11006 0xd8603984050046 0x1b74186863104a9 0x18e41a782390416) (w 0x11e42398b01159a 0x18c09a809d0b72 0x9ec27f81e30fe6 0x205c42c425587de)) (q (w 0x95439c86b90f1e 0x1cc202882310de 0x8c4018361014e 0x17d42c6877c84ab) (w 0x200c12a884b10f2 0x1cc2d584050f62 0x106a12ac0230fa2 0x27e41cd430d8046))) (q (q (w 0x1074355866d10b2 0x17d412a83610f62 0x1014039830d1096 0x27e442c439b8046) (w 0x29aa20dc5f50f62 0x2abc432835f03b6 0x23b422f84650e52 0xc24321833305ca)) (q (w 0xe6c238841b0efa 0xd8412a830d1096 0x101401187d104f6 0x1b3212ac0a700e6) (w 0x14f43b0822d05de 0x216443281c3098a 0x95400f84f709f2 0x8c3d8886f014e)))) (q (q (q (w 0x2192011c073080a 0x13dc27c8859090e 0x29e0a9818c80e7 0x80a116c293087d) (w 0x183a12ac2bb0cca 0x1ea434742bb83a6 0xcc4f983eb0f9a 0x22e40db82548067)) (q (w 0x1ac4203875284ab 0x2d2c42e841d112e 0x2172186c9ed01da 0x310457b8c9d102e) (w 0xfbc3ac4361819a 0x1ac42038ca31676 0xc341b0841d112e 0x3b457b84170c5a))) (q (q (w 0xc3606689ed0226 0xc3437488171081 0xc7c4f6810d022e 0xc364b78023019a) (w 0x187a1b0cb4b10b9 0x21a402d835f03b6 0x105c0ae818901ba 0x40c3c08105025e)) (q (w 0x149c676439b900e 0x11e423984190d6e 0xd6c25c89dd17fa 0x1d7c06d84590c1a) (w 0x2ec082885d0736 0x201c43b812f0e4e 0x1f5413d84ff07de 0x2ef40c487808737))))) (q (q (q (q (w 0x105c12a81db10d2 0x1b442a84189900e 0x2f2c01a879d060e 0x270444b86dd0676) (w 0x1af435886b70cf6 0x11641ad84b908f2 0x6243af80db01a6 0x13fc13d839b10ba)) (q (w 0x201c1b0887f07de 0x4bc39387d510ee 0x23441be87f8806b 0x6265a587c71696) (w 0x1bf404c8067147d 0x12bc34d8a190e22 0x11ac21183ef07e2 0xd642e885ad089e))) (q (q (w 0x73c643823d048e 0x5c1a8805b0b3a 0x241c06e82a914a2 0x3340ae82f71172) (w 0xb4c08280ed025e 0x215c13d85a680b7 0x11ec18588b300b6 0x16e3e381890ff2)) (q (w 0x30446f84070e91 0x9ec3ce8af30dc2 0x2664008ceb09fe 0x2e4c20387691945) (w 0x1be437b867b11be 0x1bbc5a885450bbe 0x22cc45f80ed08ba 0x11ec20b80990616)))) (q (q (q (w 0x33a40cd87028133 0x1d9407687c91932 0x22fc30d851d0616 0x16c04c87cf0f7a) (w 0x105c01a847b0312 0x16e5a58840806b 0x99c0cd897d083d 0x1c2c1ac896104d2)) (q (w 0x74c03089d109de 0x188c0db82030412 0x13542628503196a 0x26642484ff082e) (w 0x3061af81db108d 0x24944ae80991086 0xcec3398675112e 0x9ec45f87711082))) (q (q (w 0xc2c02d884909fe 0xd43e2884f0fee 0x3344b7831f061a 0x307c11040358046) (w 0xcec19b826f04ea 0x74c56e820080b7 0x4c407e82cf0c26 0x65c389409981da)) (q (w 0x113c31e817900ba 0x26420e88d90d56 0x208c43780cd14a2 0x2a9202ec1b70fa2) (w 0x12dc25a87ff07c6 0x225c31e86b10272 0x174031848f0d56 0xc14401877d0526))))))))) (q (q (q (q (q (q (q (q (w 0x16c17f830b0622 0x1bdc17b887b055e 0x1fac02986790cae 0x36406b80d1077e) (w 0x8c0668739192e 0x11ec3e8882310de 0xc4418a8a6680a7 0x22ec01c81070c26)) (q (w 0x1ac434588d90cf6 0x101c22c82e50d7a 0x1d6c15480db01a6 0x3341588af70526) (w 0x11ec411886f0046 0xd442c4039825e 0xb9c56e833a80b7 0x184c35e89990cf6))) (q (q (w 0x11ec06d840708b2 0x11ac1da817880bb 0x140426284cb06aa 0x334296893d10ca) (w 0x1df43ad819505ee 0x17406e8017117e 0x4bc43788230176 0xc2c4598023020a)) (q (w 0x26601c847b1006 0x13fc1c489ad0035 0x26443d827b07de 0x17406e801d0032) (w 0x22cc05d810500b6 0x148c01c88030616 0x220c23d8053025e 0x21bc41187d11096)))) (q (q (q (w 0x1d0a00ec023006a 0x296201ac71f01ae 0x40c3b9403985de 0x17a423882ff16ae) (w 0x1d2c2ad80539036 0x8b42d587f911ce 0xe42f880cd1882 0x87c12382ae80b7)) (q (w 0x176620895b0462 0x174650856100a5 0xe402d85150ff2 0x17c42d485ab045a) (w 0x22ba01cc0cd1882 0x257c3fd40538be2 0x218a02dcad71002 0x233c02ec85f06b6))) (q (q (w 0x286204cc5f10baa 0x17206cca4f06f6 0x26419280d90842 0x28f4029847100b6) (w 0x331428182ef12b6 0x310427b80391686 0x16ac01180cd0b52 0x742f885d50a46)) (q (w 0x14c238837a8073 0x1f3c1778a3d0f92 0x1f1c5a18cc50a06 0xe43c285a909ee) (w 0x148c01180cd0be2 0x26746494039803a 0x3ac652405b87ea 0x1763d88293102e))))) (q (q (q (q (w 0xe601c84170871 0x2d4c3c940999082 0x157c58e40d98be2 0x17a206dc4c50a06) (w 0x222419286a7169e 0x14c53584710ee2 0x76c177895b06be 0x16a465a84f7198a)) (q (w 0x148c04c80d90fee 0x16ac01180cd082e 0x212c2f887c50f36 0x1cba00ec01d0072) (w 0x91c0ad40399246 0x5dc2e98ab50b5e 0x17f42348b8b05ee 0x37606b87528133))) (q (q (w 0x33421b80990e5e 0x1c8406b87448133 0x7404c802281fb 0x19441044099863e) (w 0x1d641af827b16aa 0x41606b8063196e 0x1214083c3410879 0x14741e481dd0d0a)) (q (w 0xd7c13d89ef16aa 0x1c64659873701a6 0x3b408287270e66 0x2d2c0db84f70a06) (w 0x26e44b485a91476 0x236c01a8c9b01fa 0x4162fe84ad019a 0x56e4e785631635)))) (q (q (q (w 0x6262b182bb09dd 0x3c00988f51291 0x56c18580630312 0x20520adc0ff0562) (w 0x3cc0c4c1db06be 0x2c1415e41cf921e 0x67c1fc84c283bb 0x22cc387877508e2)) (q (w 0x218c61e820d117e 0x18c07981dd03b6 0x3fc0ad81cf0616 0x5dc234815d095a) (w 0x17f45c5859b0b32 0x5e401584c282b7 0x22fc38d8199092e 0x1152015c73d0dca))) (q (q (w 0x1c0c3b28471033e 0xc2c10688bf1166 0x3fc0ad87d50f9e 0x14dc26488e10056) (w 0x6bc0db81c70396 0xbdc0bb8ab50ba6 0xae2fe846901aa 0xca0adc1db142d)) (q (w 0x13fc4598387090a 0xff426285030eb2 0x1d5c031815b0eaa 0xac41e180d701fe) (w 0x1cc2019c30b006a 0x19cc49285210182 0x1cdc13d84ff0676 0x3f418580331696)))))) (q (q (q (q (q (w 0x334082802b1936 0x26418f801d0046 0x372015c01d086e 0x12b44d085ab1716) (w 0x1694009840e8067 0x23b43d5829508be 0x262c2b0895b0462 0x131428180db163a)) (q (w 0x35c39840998b56 0x40c0ad8099121e 0x26e44fc8ca70612 0x12b420b803501fa) (w 0xcc2d58b8b0baa 0xcc06c84370bfa 0x8c20b831f0056 0xb54193402b803a))) (q (q (w 0xd601588588067 0x5fa04cc37312d9 0xd9426140c182be 0x27ec48440d98332) (w 0x325c23487eb05ee 0xac00e8023019a 0x2cb425d8a3481bb 0x3ac1548a2912b6)) (q (w 0x1ec414988170f1e 0x135c49b4105833a 0x220c082880303b6 0x219427e835f188a) (w 0x8c0668cdf07fa 0x7401a87d10f62 0x72082c0dd0056 0x1ca20afc02b0836)))) (q (q (q (w 0x14dc04380d907f2 0x2ad42e981790396 0x238417b81770446 0x1472043c7b108d2) (w 0x219451a80d988e2 0x3ac1548ce312b6 0x5fe3d882930226 0x17742428419020d)) (q (w 0x22ec4a38c530572 0x19cc33a889d112e 0x5fc401830b0676 0x21c3ad80d3020f) (w 0x148c0af88830792 0x41443d827b09fe 0x7401180cd033a 0xac3e8882310de))) (q (q (w 0x17b2043c0dd006a 0xfdc2ac859304b2 0x87c64f895b092a 0x41629687b1175a) (w 0x9b464f83f70b25 0xb945148333165a 0x205c07582a90f1e 0x57e29687b10526)) (q (w 0x57c40181db177d 0x19ec36284db0a8a 0xd7c44486ab0d4e 0xc441fe886509fa) (w 0x33408288830912 0x1f443d8801d0046 0x21c3be80dd006a 0x302082c5230056))))) (q (q (q (q (w 0x1074355867b0c8a 0x17ac64f8b4c8183 0x3042388c31155e 0x40c184815b10ca) (w 0x17447c88030eb6 0x7401180cd0b56 0x1df406e80350f62 0x21ec13d8523010e)) (q (w 0x17601587d1020a 0x205c154878f16d5 0x220c45f88030526 0x1ec401180cd00ba) (w 0x21c3be80dd006a 0x107202ec5230056 0x1224188833b11d6 0x364432408781f2))) (q (q (w 0x324418c8c810322 0x200a060c7b10526 0x194444e80c10852 0x20941188209012e) (w 0x53c0a8806309fe 0x21c3be819902e6 0xabc0db81c70396 0x1ce464b846905ee)) (q (w 0xd43d88023019a 0x1f4413d85f51106 0x7402e85ff10f6 0x1942043c5230056) (w 0x22cc5e9801b152e 0x14e404240c189fe 0x1f9c36e8668810b 0x13441f985250572)))) (q (q (q (w 0x1ec0148bd30e26 0x57441180170396 0x269c00d401789fe 0x2f4c20c83410032) (w 0x24bc52140d98176 0x107c05b86a70e26 0x12fc27a83590086 0x17fc43d84ff0346)) (q (w 0x55c133825901b2 0x2094018809703e6 0x13140428231002e 0x54c0bc80350f62) (w 0x68c0b98151029e 0xf2423480cd05ee 0x304242847109fe 0x200c18588bf0efa))) (q (q (w 0x148c0ae808715ee 0x1f442ff887b04f6 0x220c011886f1046 0xac00e805d0bea) (w 0xa9406c815a802f 0x304242801710ca 0x200c18584ff0792 0x21bc011815d15ee)) (q (w 0x9ec2fa88831046 0x1742ff887b0fa2 0x21c291802b003a 0xc64558864802f) (w 0x67427f83c9020d 0x220c411886f019a 0x21ec3e8827b0bea 0x148c00e805d0bfe))))))) (q (q (q (q (q (q (w 0x5c3ad80d3010e 0x27b200bc0230056 0x22fc40188170f1e 0x33404380170efa) (w 0x17d444180350046 0x148c015801d00ba 0x1f945c6801e802f 0x764b785fd002e)) (q (w 0x13e43f184430fc1 0x13dc48f8af10fd2 0x1fa427c866e8057 0xac3eb830b151a) (w 0x13dc48f87ef08f6 0x105c3ef87e5003e 0x7421b8017003a 0xde400b8343003b))) (q (q (w 0x10dc01c402b802e 0xac2fe8ba50046 0x1fac00ec017003a 0x1e1c48c88028057) (w 0x8c0668739192e 0x212c00b8bff003a 0x325a01ac01d0fd6 0x220c42c8bd505e2)) (q (w 0x5c01187eb006a 0x1cc0154035803a 0x5c00f803510f6 0x222a01ac01d10de) (w 0x66447940398ac6 0x167445f88cd0efa 0x334c15488031106 0x33417b84691232)))) (q (q (q (w 0xd400e80170046 0x2ffc00b40358056 0xac0118035192e 0x1cc43d4023803a) (w 0x5c00f802b0046 0xd5200bc01d10de 0xd64493401d8752 0xae2bd84b68047)) (q (w 0xb2a01ac88d0269 0x8c202ec1b30362 0x2540c8407383e2 0x32246564085892e) (w 0x21e0f684d518e6 0x142c62b804b11b9 0x30612c8230812f 0x34e1a5834711b9))) (q (q (w 0x34c18c81bd16e9 0x198206cc123023a 0x275a06ec2e705d2 0xe427841058b32) (w 0x41e0e989928073 0x21e28580870b51 0x1aa20abc4ff0f99 0xbac558415b81fe)) (q (w 0x1a320afc1d5096e 0x31b20b9c3ef04f6 0x2734147417f821a 0x40c07f871a833b) (w 0x68e2cc8a068207 0x1e8a040c35f0101 0x164a0e7c1b50f6e 0x28cc09c41dd87b6))))) (q (q (q (q (w 0xc2c0f9c0ff00c6 0x8b61d083488403 0x3cc3e784f90f91 0x62627e8188847b) (w 0x12e212ac0dd17e1 0xa961f4828f88b6 0xc1c15dc26f0675 0xc3c15d425584aa)) (q (w 0xb4e14282308577 0x30da077c0ef0f11 0xbc619e833704ee 0x21da147c3ed051d) (w 0x9d419e430d956e 0x131428b42e985d2 0x14940db84d109a6 0x284c2be8209069a))) (q (q (w 0x8c213ec27d00c2 0x149429c85730b66 0x2f1218fc5ab179e 0xc1c30e43278526) (w 0x196c1a1c2f101ba 0x146428d8a2e86a3 0xbc606e82f086b7 0xbc2147c28f06a1)) (q (w 0x184a1a8c135019e 0x240a067c0cf122a 0xc2c3de4361860a 0x9144d443658faa) (w 0x18e431d820b0cf2 0xf5c2b3424584f6 0x21ac1f7835a86e7 0xde62f8887286b7)))) (q (q (q (w 0x1324123857f0a7d 0x28f44b281ff0f56 0xde443982478b52 0x1ff43d3886f0fca) (w 0x10c4437437b90ee 0xe1e21a886e86fb 0x1b9a1bec37d1069 0x4a433e439b8aaa)) (q (w 0x49c16443bf8242 0x176c24182ff0eee 0x1d04508430d861a 0xefc21584f10382) (w 0xa4c541850b03da 0xf265788872877f 0x1ddc49281271919 0xfbc1ad839f0db2))) (q (q (w 0xf2442f886b09f2 0xc321adc293077e 0x28ea186c5d50a36 0x4ec09c80cd01da) (w 0x18c18686f90c7a 0x20d43d3835b0f96 0xc3643782930baa 0x21121adc27b15e5)) (q (w 0xbf2186c733061a 0x1f9217ec91b0a22 0xdec1c3837d061a 0x21f2186c7fd106a) (w 0x7da1bdc84d0c02 0x7de27784ed009a 0xca21bec6c70af1 0x6d42d2432984ce)))))) (q (q (q (q (q (w 0x13416743878366 0xe7e00b87dc809b 0x86a1dfc0170f2d 0x164a03acbf300ea) (w 0x6c403943c987ae 0x2b8a039c4c509ea 0x152c2ef43eb802e 0x6409a43ed88fe)) (q (w 0x324416743f58272 0x124444a43fd8526 0x17442d58604880b 0x140c276441b8ba6) (w 0x5c3fa441f898a 0x9f61f9827c8843 0x108e33186cf0a55 0x2f8a214c503099d))) (q (q (w 0x88c0f886f104ce 0x10f605f812c8873 0x4ec07680cd0b09 0x944ac443f8272) (w 0xe3c1d48be48887 0x2f2403880d288ab 0x116e0bf81ed0432 0x13c222ec0a30f85)) (q (w 0x2fda239c1b1036a 0x121625084798936 0x30621dfc431077d 0x8bc0d781b3044a) (w 0x8be267879e844b 0x10d43cb80170449 0x121e2f88898844b 0x1baa244c27b0d01)))) (q (q (q (w 0x4438f87b1044a 0x2cfa112c00d000e 0x343d9448f8a5a 0x134224bc1b50362) (w 0x12841d044bb8a6e 0x17cc50343a18936 0x14dc12544bf8b56 0x92e2358ad90ba2)) (q (w 0x6441ec83dd0f15 0x77c1b184e089af 0xdde1e7837683bf 0x136e0da81af12ad) (w 0x1064000c03b0001 0x6c4e4817d0176 0xcec09c813b1326 0x19ec31e89c1128e))) (q (q (w 0x114c01586e30db6 0x1444340806304f6 0x3400380110f62 0x89427b85450f22) (w 0x1b8a00dc7ad07de 0x18c13d84530582 0x4428886948077 0xec3c2800d000e)) (q (w 0x151427b822507de 0xcdc17280ee8077 0xc2c45586f90cf6 0x3be591879c8177) (w 0x5f613d84df1391 0x3400880071049 0x106636f813a8583 0x172244c48901dd))))) (q (q (q (q (w 0x4405d86bb024e 0x1b4a02ec00d000e 0xec07f849716ee 0x17c45e88a9d0d76) (w 0x11ec23e87b90ec6 0x340038011082e 0x8ba05dc471044a 0xee0da81af0076)) (q (w 0xec48f801b0d29 0x2f44543838f06aa 0x11c42b687b90be2 0x3400380110f62) (w 0x120c02e87628037 0x2ec35786d30036 0x3400880070f62 0xd640be86808037))) (q (q (w 0x4427784f50a16 0x6d40d8800d000e 0x142c244403b844a 0x34003801109ee) (w 0x16ac212838680bb 0x174239896102fb 0x1abc00d803b0a8a 0x1c008856d0176)) (q (w 0x6e3d88229001a 0x125c239817d0f71 0xec2a2805d0bbe 0xd5426886948077) (w 0x159c2b9838f0a4a 0x6d40d7856d0a8a 0x4436984f90452 0x1eaa02ec00d000e)))) (q (q (q (w 0x1745e883a1157a 0x2cbc3dc88890d5e 0x22ec36e803b0da6 0x1ac435b867b112e) (w 0x4400d84b70d7a 0x1ec41f7800d000e 0x2b443b1401b8f6a 0x4418583110d76)) (q (w 0x6c400680070366 0xbfc4c4403b85fe 0x4243da405d8036 0x1aec1848763094a) (w 0x4401d87b900ba 0xb0417f800d000e 0x140c34a403b8036 0x443d1803b092e))) (q (q (w 0x176160800d000e 0x30b43dc84870f69 0x15b400d82ff0582 0x6e114805d09aa) (w 0x1c00d803b0d5d 0x176a00dc00d0022 0x16c45d3403b8626 0x1e6c1df87b480bb)) (q (w 0x49c406401b8036 0x1c00d88248177 0x1b4a00dc00d0022 0x20920bec1d309ea) (w 0x10d441241b58862 0x129421742258dca 0x17c45d286948453 0xcec13d86810e52)))))))) (q (q (q (q (q (q (w 0x6c1ce8391072e 0xf145a68108845f 0x1b4c227868108e2 0x13e44cd84ff096e) (w 0x6d45f6834b07de 0x6c1ce8391072e 0x4aa160c5f10b56 0x10bc5d3831f05f2)) (q (w 0x173c5fa880b002a 0x12dc227845908e2 0xd1c21a83ef1336 0xe441cb81b517da) (w 0x19dc36e856d073a 0x6c1a485a50be2 0x237c16085ab0696 0x1a5c412822f0cf2))) (q (q (w 0x1a5c0848824836b 0xbfc184876d094a 0x11dc25941b5836a 0x1aec1938696845f) (w 0x6c1a58349036a 0x107c34a41b58dd6 0x32a42ef86d30a8a 0xfbc25b86b11176)) (q (w 0xc4400d83470906 0xb060da86990eda 0x2fb217cc50b01a5 0xe5c1ce82c10862) (w 0x1b4a160c01b0722 0xbe600d82f910c2 0x264c09c80d10001 0x18c60984ff1392)))) (q (q (q (w 0xbe4340827b1552 0x1ad431e89c1128e 0xfbc25b86bd0d62 0x10bc218847117da) (w 0xac4160817b024e 0xe5c1a3839d067e 0x105c00d83490722 0x5f2000c1b50d32)) (q (w 0x24742dd8b2f0a8a 0x22ec00d83470696 0x346185833b0ce6 0x3442388ac7085d) (w 0x9ec19d86750c6a 0xc2c00d8349068e 0x435d81b50d32 0x5f633382b881a3))) (q (q (w 0x113c0cb8b8511e5 0x1ad4147899b002a 0x1bac34b817d0cea 0x11d423f820d0dda) (w 0x10bc5f680ed0256 0x19f42b684710862 0xe5c1a3839d067e 0x4bc00d83490722)) (q (w 0x1aec0da86990616 0x5606886810002 0x1514369850b09d9 0xd1c1a585df165e) (w 0x26545f6412b8036 0x4ac37b88df0862 0xc2c0688681002a 0xe5c1ce80010d76))))) (q (q (q (q (w 0x6d434c801b0722 0xe5c1c88225104a 0x15a2000c01b073a 0x5627884ed04c6) (w 0xe5c00083eb0d2d 0x34600d839d0722 0x2202095c2df09a1 0xc641fe41b5802e)) (q (w 0x13fc43d420d8f62 0x37c07286ae844b 0x43408b86ae851f 0x1ac03886ae8583) (w 0xbc606782f085bf 0xdac1cd42f981e2 0x2e41e980ae8627 0x143429784ca863f))) (q (q (w 0xcfe13d8658864f 0xd2613d84ff01dd 0xe1e1f8899d0d59 0xde02a80370271) (w 0x10a21c8ccd91291 0xdd420f439d898a 0x29143304375898a 0xc2c34443a18576)) (q (w 0x1761cc805c877f 0xc6c0848cc308f1 0x17c43c485370a72 0xf4e5a08898878b) (w 0xec42358b4517f2 0x424661849b17ee 0x1f5c1e281ff0be2 0x9ec23888e4878b)))) (q (q (q (w 0x134c28687e9174e 0xfae1c783b1168a 0xfbc27f827b1669 0x2e943dd8b410fd2) (w 0x151424d8bd087fb 0x1eec1f583fd08da 0x16ac1e28ba505fe 0x113c256839f0be2)) (q (w 0xf160ae81ff05ca 0x2f4434e84a50065 0x140c2b340338be2 0x11b41cc85a90a1a) (w 0x1eea1f5c4ad07d6 0x16ac17f83eb174a 0x2fe401982e50be2 0x23041e282b102ba))) (q (q (w 0x1fb41cf81ff0baa 0x134c28688988067 0x126c5fb83b1168a 0x2fe401981091986) (w 0x1754460839f0be2 0xce0ae87ed03fe 0x2fdc250856517a1 0x1d1c672897f08c6)) (q (w 0x1e2446081ff0066 0xe7c2f885ab0baa 0x13e459240338fda 0x36c25c87e30d6e) (w 0x1934227846317ee 0xf161f785f10f12 0xe642228b6114c1 0xb641e28b4d08da)))))) (q (w 0x2f442a282670462 0x14dc29c84850212 0x1e24292852d1186 0xe7c25685f10b56) (w 0x99c11843c58fda 0xfae0848bd105aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,968354193227153521),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76775645027646455489872070),(11,2072663),(13,1335409),(14,14027366532),(15,92915846938711),(17,1477290092405784584),(21,34156213156237184156172336),(24,14094429491474046263358),(25,77078208541956735465980001),(26,194065480204308),(27,153934245339143),(28,591805464999363113123002499206),(29,1720444884026351671),(35,126457663250575),(38,7342659925882862485639),(41,5172640921855136240223457207820450),(45,508960090381336593),(46,9445881515601102094555),(47,153933305774097),(57,71939609694265668510605484),(58,70124191552762044587573382),(59,9187550532977523703905),(64,463918594066292758),(66,68009715161141307633746065),(67,9187518997881305768086),(70,9961593105315117785094),(75,75264155684703895750516887),(76,628940642055373859503874424974),(77,113260906021007),(78,4169401048307872243732),(81,8412530502476195242009),(82,247718872306884616),(83,67103463518288104782012566),(84,436899746759082004),(89,62870636581021727692275848),(93,9408807852129016660127),(94,10404369013426501148695),(96,860289795288826018),(99,100067639189659),(100,14363025563),(103,122414069709916001290829830),(104,80273342496881),(105,574474000446768720772995268740),(106,9335137994716411764893),(108,4706091014078297540169694620868744),(109,1148554809681158351),(110,1819512527667970077),(117,99517749108884),(119,4169459613798484131888),(121,131956831232041),(126,756690509506084885),(128,9408979024653212639413),(129,711652309847171095),(130,115461677083684206663426110),(131,10921224649951651635225),(132,1148557009912316094),(133,8412404431376664789022),(149,75868544807525020297625756),(153,31435023104297871358459912),(158,1130507972356915350),(163,10552235719785313460246),(166,193520556703821),(170,9224371956933029240979),(171,12101573063096387575833),(172,9335097462316812542088),(173,819741999438700567),(175,980554901272097694702830632989),(181,968374537145360519),(185,508960090515537961),(186,7564052382712339865754),(187,1153060607526084765),(190,231451358846998),(191,1040432130579177619),(192,9335174030109158318237),(193,139104932995304),(196,463918594066292761),(206,9372026958370261155984),(209,9445872508951536099516),(212,14647012062339038109700),(213,140204444623080),(214,140204444623017),(218,2031703),(220,160531650748420),(228,11342749829),(230,76473745654667421699965096),(231,1148554810351706214),(232,1026919682631049348),(234,193520556818509),(236,1085497268072390852),(238,77380144848951916751347888),(239,13208364209916567019527),(240,10847144907794660253702),(241,3579091732647842619412),(249,391847256133017625),(251,71939646596776408078729384),(252,1035923583082487942),(253,1035927981531652230),(255,1148557009912430780),(256,572004985123184665),(261,3481897),(262,74960153139684088223096964),(271,1153061709319864508),(272,3910984495092619116572),(274,136355548831785),(276,9408807866973765755030),(278,65894242622850078675615876),(279,1010265461698437987236407951391),(280,102266259734690),(282,89471284018418509091504132),(283,7464206541841990579492301730054210),(286,131956831748201),(288,1153060604975915181),(290,84933791137981881846669337),(291,77380661434361466257318050),(293,631425893817929943637071995028),(296,210015244132399),(297,13503521126143398363185),(298,14906410421715883859997),(301,594274089346039146732810502280),(312,1148550411634647238),(318,500950148459655933253255014664146889547793),(323,103912372101158),(327,7896021699202881994838),(328,9445881522749269713084),(332,9150274191577006022788),(335,92368640614409),(338,193520556679197),(345,1072087508416986776079123554312),(346,279253416688271382),(349,175930383654953),(351,9187564012436163166344),(352,7896030706402270937174),(361,8892168410377017901201),(367,7895967656007152246870),(368,124258908332187),(372,175924880678941),(373,1585336894333083677),(376,435607954930828453738943761955108021223430),(377,1031424932129906845),(380,435607954930828453738943761955108021264390),(381,860291444757594268),(382,42041886253732309411570960041178800278),(385,1783483730783207455),(390,7181353014),(393,8892375605650516533455),(394,1720444882952609823),(396,860288145685758111),(397,1148522920622260386),(399,7637744768020833730696),(403,9187564042126802657476),(404,1144045709810942134),(405,139650796011678),(406,77380587593326032367927453),(407,9445872513900143747292),(410,202864056565808),(415,10920981455021548027940),(416,3911115110478472429574),(417,14906410425567597223965),(418,887298196832829572),(419,896305396087570564),(420,508967237542461481),(421,124804368744580),(424,435607954930828453738943761955108021256198),(426,13691822212),(427,15302434948),(429,4685981961959768399903),(432,2576128490155799620174094440710188),(434,1144014372185038888),(435,5132068668962635871980456785469597),(436,12027736550504854511622),(438,8191322758109539254407),(441,1080995317645107374),(442,9187550532977523728510),(443,126457864577158),(444,141304358969451),(445,1157563659410341984),(446,11843318662559812943920),(451,436899745416683537),(454,15053020595190753755202),(456,70126220951332925597876375),(457,186926976696388),(458,4685896380920115945497),(459,932334193106534532),(461,8892375605650516467910),(462,1121523316177797284),(463,16980295860),(464,53171695959888906963146080612499423273),(466,200118431785004),(467,126034501605920164077404172),(470,9445818464106941358256),(477,193521630584909),(478,229254348963860),(479,4685981958108994789424),(480,13209454081026391023695),(481,1491011),(482,9408961004206583873633),(483,70126220933327874010955926),(484,77380144848943670346965168),(485,2555858464788871334371309776289822),(486,1008927827197288604),(489,633902378470289157421694173358),(490,14832672900),(501,77078356174452272611557538),(502,14093884491595690663998),(506,153933305790469),(509,8892371093253319286929),(513,194072325898302),(514,1148557008301646014),(515,1585336894333050909),(519,119861130453138),(521,2292169806060729590862042806558728),(524,119996218070701036592619540),(525,76473708756679523212951740),(528,139102583701558),(529,4021867631414518071340),(534,14966907031),(540,1044962119425319062),(542,7895918115861831000198),(543,10331000939525630533640),(545,623994324093810174514926264453),(547,1139534965237235890),(548,1017933926403367090),(549,1148538315932745878),(553,13577312605488242360361),(554,5152328797761643523429053203087534),(557,70126220757662197494333593),(558,68916667739741308687400985),(569,127558852591779),(571,193520556793887),(576,1585320400517718047),(578,1148540514956050612),(581,1819524075560099884),(583,1139543212379906212),(596,154487894016080),(599,1080983771162443888),(605,9335083949870273822884),(606,1135000025098764425),(607,1148557009375502524),(611,15436906723),(619,631416523351564853400065794198),(621,127558718431395),(622,4685968447862754230310),(628,270242367599198228),(629,3837386689776091447334),(644,1085494517078286505),(655,4169401060401426366472),(660,200118633340972),(672,1135039063399170220),(673,138548934877277),(679,6752283043033209102486),(686,77380144848956864553672879),(691,1080995317645164718),(692,1144046262788145326),(693,1144045712428351662),(699,77078356174462170833584300),(706,824258248282652820),(707,636377351706831180215142916232),(714,4685720713594532995080),(731,1144052860663316666),(732,4169180355983011160084),(747,1069618581506773910340428619824),(754,9408961006405741690977),(771,1751936540138848260),(772,77075699505508196780597405),(773,107764220035174),(774,1787965337157812228),(775,2287643984011888607240),(776,1751958533056086060),(778,1842008532686258180),(779,414368550791315464),(780,1261038134985170951),(781,572010484828921878),(783,4169401048307872350216),(784,11843318661460032880688),(786,3318025),(789,3514641),(790,1144031963700273247),(791,2629943),(794,3449113),(795,2629913),(797,3514649),(798,3547417),(799,3318043),(800,3547421),(802,3547423),(804,4422080338314117699579800034803847),(805,3252517),(807,3350823),(809,13023869716791220813832),(810,8892375605650314879142),(813,14942340130748496445506),(814,1139547611097505980),(815,3252551),(816,1819512527466643500),(817,1842030525603495980),(818,2548009),(822,3547447),(824,279256163923705876),(829,3547457),(831,14647975838707683155993),(835,279249566853939220),(840,508960090381320240),(841,14610298737421724516418),(842,125354124558468),(843,138548264091780),(845,1080944183911415920),(846,1153061709319880894),(847,819740900598718518),(848,187468410421256),(849,62870046267194771252543621),(850,153934379556886),(855,963850593599782998),(863,85772108734599),(865,3449191),(878,3481969),(895,725163654659670032),(896,557135889458790364289495687303),(915,548888),(916,136354073264332),(922,1261038133911388179),(928,8560104494653659848837),(934,9408979020804116619421),(944,1044961022799282325),(949,1031423831812808851),(950,711649014467035166),(956,1261021641035636744),(961,815247201408360596),(963,572010484828921881),(967,1116993323170717828),(970,619042261483807790925434208406),(972,140204444549345),(974,13577312605488242499632),(976,193520556802065),(978,8781695141208258961583),(981,1148557009912176828),(983,999917328870719511),(992,210015244632123),(998,12101532530699741241369),(1005,76171218997788997823201428),(1011,13577312604388730732585),(1016,77380144848956864486310063),(1028,1153060609605869661),(1031,175930383761439),(1033,9408663734191759048854),(1035,1031424932129742981),(1036,1144046262788145329),(1037,77380661434346623051677854),(1040,1080990366486749295),(1042,136349240836228),(1044,824258248953725061),(1045,8560320698773935521924),(1046,77078245489493028563836983),(1072,1860056472676524126),(1078,193528878342224),(1080,13691822217),(1082,1044961022799282308),(1091,175925887426591),(1092,188023401332823),(1093,117661570228358),(1095,104465887043734),(1096,846776247090651269),(1097,103366241173637),(1099,3383639),(1102,3383607),(1103,2547993),(1105,279253415144636436),(1106,7564052382712138514580),(1107,1071984270166614182),(1109,1720444884228038718),(1114,1148557009912389861),(1115,1148557009912430812),(1116,1139510222534189209),(1117,3383679),(1119,69824827285535),(1120,129757137502334),(1121,15906275440),(1124,38386973864497125414797343),(1128,139104932995303),(1129,1148518522240098454),(1130,3416405),(1131,1589823999339372569),(1134,8560329705973257527465),(1135,3514721),(1137,176478126587984),(1139,633901773896662832675353378978),(1143,30239791300639),(1144,15680241429891131383856),(1147,61151627840759840220177423281523654704),(1148,9445872513899069612189),(1151,1153060608666992819),(1153,262470492037476332793191841836),(1154,824256599686299783),(1155,103366241001619),(1156,9445872513898734067869),(1157,21476401200),(1160,9445872508950931939516),(1163,8781695141206178586793),(1164,1139511323186667668),(1165,824254950418931862),(1167,140204713124072),(1170,3383655),(1172,572019281995743280),(1175,3481929),(1176,855784546461016217),(1177,31435871776152691727974429),(1179,170432825581606),(1180,2629929),(1181,176473294159880),(1184,1085494515534733448),(1185,63475284052849770200481939),(1186,175930383663135),(1187,3449161),(1188,70126220951332925597876358),(1189,31435871618512959398289416),(1190,1139531116677685405),(1191,1153061709319880926),(1193,77380661380303426583543967),(1197,1139514621721690274),(1198,3449129),(1200,1144046262788087982),(1202,103366375415972),(1203,227052842434582),(1204,100617461989524),(1206,628940642055360348704992313486),(1209,1040454673118060696),(1210,175930383720496),(1211,9335097462319832735908),(1212,109413689344135),(1213,9408965508355497320607),(1215,1139514621251829917),(1216,15033098265),(1217,851279847053607069),(1221,9335097462319832539309),(1223,77078245444448234050519202),(1225,10920940892388331929625),(1227,23689936956),(1229,193521630584924),(1231,9445872508951535780027),(1233,175929444253737),(1234,1333127614860410888),(1236,10920981424784978264089),(1237,3514697),(1239,31435023104310517017395208),(1240,824256599484997779),(1242,98966516727829),(1243,77077212197062438848536726),(1245,1017933926738911410),(1246,12101573076290661195793),(1247,12101573076292473487368),(1248,3547433),(1249,1720444884228038750),(1251,7342628397935618048132),(1252,12101573072442370629657),(1254,139650795937950),(1256,1121523316177813670),(1257,176480139534374),(1258,77682819084263437972709545),(1261,3023201),(1262,34156139369260889183748144),(1264,141304358969456),(1265,141303955308656),(1266,103366375415941),(1267,963857191877664901),(1268,1117010917370028164),(1269,436886549196644360),(1270,1144014922813980820),(1272,139100368904339),(1275,71937838568131166416920721),(1276,633902378470199082677146239135),(1279,75564874335441879278280861),(1281,103366240837765),(1283,9445872513900143747260),(1284,1044962122310688903),(1285,1153061708313157822),(1286,124807187701924),(1287,12101573076290526912520),(1288,124806717800596),(1290,1040432131183132807),(1293,5192928280800835009900675947815069),(1294,1135011021691650204),(1295,1031423832416747653),(1296,131403921899695),(1298,100617462079638),(1299,38387564200847577482493969),(1300,76473819180408546650243222),(1301,1153061709319749822),(1302,140204444623079),(1304,1017928977191755954),(1307,9408663735841026490518),(1312,104465887043719),(1314,122408425186410819356295234),(1316,1135007172259405847),(1317,1130533264211607716),(1318,631425893781140035533712720034),(1325,1013431426018943123),(1326,4685981958661636284457),(1327,69825498669118),(1329,1139540462862303411),(1330,1148518522441531542),(1332,175929444237353),(1334,6003989429740413057247955105660964),(1335,968373436358566035),(1336,1010197459362789713817104908354),(1337,572010485298987070),(1338,1396149973036507155),(1340,193522570109019),(1341,9445881522746920779935),(1342,153933708468243),(1343,5132068656567198261872026637025328),(1344,572010484359102495),(1345,1040432131183288470),(1346,24763662384),(1347,77380661434356521609445582),(1349,13577871053491706593360),(1351,119688342092277903713206338),(1354,3137817),(1356,210015244607550),(1357,1148557009375576286),(1359,1148557009375445182),(1360,1139542110049312935),(1361,1135025315879510148),(1362,15053020599040051101762),(1363,153933305675781),(1364,153934379556869),(1365,153934379556884),(1366,1135029716073299998),(1369,2150158270771006118223683948429316),(1373,1148556456263868446),(1377,1720568580225638479),(1378,108312969494662),(1379,153941761663001),(1380,10920940888539839766533),(1381,125358956986572),(1382,31433842382078812268691464),(1383,9408924972660920205478),(1384,7932955736241568268447),(1385,175925082054687),(1386,1396146123605008409),(1388,1148557009375428796),(1390,1819512527466668073),(1391,626473528865958842727098843298),(1393,981902380337037398),(1395,15034138649),(1396,3837202016899514548232),(1398,53198639737299335484866695),(1399,25703202876),(1400,139104932995241),(1401,572017632325533727),(1402,227057674731575),(1403,1139511323186667673),(1404,1860056472475123774),(1405,1139547059999326365),(1406,1139540462862303419),(1407,238045945315336),(1409,7895918079571503816727),(1411,77380144857966262831538351),(1412,1144046262788169902),(1413,15053002578593220976646),(1414,1144052854421200991),(1418,6653437518339196800118881595719705),(1420,6678505071188846551193),(1423,119861130453143),(1424,515044718053547161499015979150),(1427,14832672933),(1429,1148550411634647206),(1432,14093884491596093464607),(1433,202866405638224),(1434,34156213156237184021954608),(1435,8892375604550803300525),(1436,140754200436967),(1437,1585320400987488287),(1439,1085497268072390820),(1440,140754200436965),(1441,140204444623077),(1442,1121526065091354820),(1443,7464543298107294035887320063410245),(1445,139104932995301),(1446,77380587633858430155210914),(1448,1121527164602982497),(1449,140754200355045),(1453,1031423832416821381),(1455,1540278906014588953),(1456,1126026915805282482),(1457,436886550001983513),(1459,175925551824927),(1460,1531277204183556121),(1463,170434436251703),(1469,633902377326244210292368334998),(1471,1031427680908943508),(1472,9445881521099398504670),(1476,77380661434355418943291554),(1479,6235715653377287422097),(1481,175926021529617),(1482,210015244632119),(1483,197370860912695),(1484,8523395679382683246727),(1485,9335137994716412084412),(1486,9335137996365948010660),(1487,8560320698774405283972),(1490,140754200338601),(1491,77380661420845722727334094),(1492,1148518522240098457),(1495,71939646596761015184359593),(1496,1396149423549374502),(1497,4685968444013859700798),(1499,131957436235919),(1504,7464543298107294409687738402742352),(1505,1040435979809603753),(1506,1148557008368713906),(1509,188023401275414),(1512,1148557009912447198),(1515,103366375415956),(1518,8560329705973257527431),(1519,1261055726500126728),(1520,252559716987521837668862312452),(1521,8781695141205171814550),(1527,262470492037476332790507159556),(1529,1044931881915957381),(1531,119860593524916),(1532,103915929854108),(1533,8560329705974398263431),(1537,117661570228361),(1539,968374537145335961),(1541,11474343214599618478088),(1542,1396172513494884393),(1543,1008928926910218396),(1544,13691822229),(1546,100617462005910),(1549,3837202016899514548249),(1550,9335083949869669654692),(1552,1860056472676524094),(1553,1661898089072222270),(1554,314470926191642830307269787696),(1555,10920940892388331913241),(1556,9297848146915528572982),(1557,572019281996030046),(1558,572019281996030039),(1561,855784545857036423),(1563,1819512527802261548),(1565,111225861386504545709457449),(1566,1035947774888738918),(1567,1612380483202383975),(1568,12148039828),(1569,981897982156013608),(1571,1148522919883980959),(1572,1261021641035644935),(1574,1040457421158785193),(1578,5172633491494854327299237135769750),(1580,9445872513899338105005),(1582,619027450555899340452879679642),(1584,1031427681043259561),(1589,9224173766658688598148),(1591,1144000075715584093),(1592,77682892794679635771465878),(1594,6235720160275651002503),(1595,1842008533156143110),(1596,1035927981732978822),(1597,53332152868895),(1598,508939744919584785),(1599,824244503850426503),(1601,127555161366691),(1602,824256599484965011),(1610,76775645027646455489609894),(1611,136349912072213),(1612,508960090515554321),(1613,1144000077460652053),(1615,1139547060267884750),(1619,711654513232298005),(1621,9187564012436163182725),(1623,6862963503626974257287),(1630,12101532540045590077457),(1633,1153061709319626942),(1640,1076464776828543126),(1643,136349911621725),(1653,616563357282479176532825481270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751466 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac2f882fb07a5 0xfac24283b1168a 0x1e240ff80330486 0x175446087ed073e) (w 0x12142358bf9078a 0x7fc019824307d6 0x17543c483c51182 0x1f7a019c7ed073e)) (q (w 0x1fb41cf80330862 0x118c5fb40338fc2 0xbee00b87ec8487 0x58c09a84750179) (w 0xcc431e864110c2 0x266c59a86bd0d62 0xc143a389b508b2 0x1c8c1f784f90622))) (q (q (w 0x1b74545824c817b 0x266c59a86b704da 0xd9c3f0430587de 0x25fc0418305089e) (w 0x18fc21a81bd017a 0x167414d848b0002 0x246c16484f90466 0x30cc3f488210a9e)) (q (w 0x1f5c3b38af1024e 0x1e2417f830b0622 0xbec3ee87ed0fca 0x2f601987ef09aa) (w 0x1fb43c482fd0fc1 0x10640be42fd8ece 0x176c37c86f30c7a 0x1f5c5cb81df18ee)))) (q (q (q (w 0x2a3c23f8aa509f2 0xfbc2a38bb308ae 0xbf2182c7e50fb2 0xbec3ee8305024e) (w 0x2ecc22784830ece 0x1fbc1f78547017a 0x10d439142fd8066 0xbec3ee82fd060b)) (q (w 0x12e461086b085fb 0xbf43a3433187de 0xcc3f7833108b2 0x2bc43f440bd817a) (w 0x2aca05ec7ed017a 0xfd409c813500aa 0x12dc0ea863307c6 0x120c07b840315ea))) (q (q (w 0xf165fc856a85fb 0x17e1f884a900bd 0x2f021e9cb510fc1 0xd343f0837f86fe) (w 0x235436e813b16d2 0x1af435986b70c7a 0x1f8c4da84591336 0x4bc3a383ef017a)) (q (w 0xbec3ee84350e46 0x25845f143eb8fd2 0x2eca1fac42b0872 0x49c17f87670906) (w 0x16842a28a831786 0x7b41fa88dd09e6 0x27443f043f58fde 0x2aca1fec0bd0fc6))))) (q (q (q (q (w 0x1be409a83bb07da 0x15402c863b11be 0xaf4307866b0cda 0x2a3a20cc30b14be) (w 0x88220fc4b70776 0xcdc5d8827704e6 0x10a633d866d0676 0xd041b480590705)) (q (w 0x107c1f6865f0352 0x10a434786bd0df2 0x1f6420c80fb01e2 0xc2c52f83ef0fca) (w 0x9a4063819286d3 0x4144b0879504ce 0xbec3ee86f907a6 0x1f8c3eb830b0a16))) (q (q (w 0x31e01987ef017a 0x9cc5f08059154d 0x18f419d8a75006e 0x1094063867b0cda) (w 0x74c1fe84270856 0x297c17e876706d2 0x1f641fa87d70616 0x1fbc28581fd0fca)) (q (w 0x1f8c21a87230066 0xfbc17d87dd017a 0xde1f5815d0fd2 0x2f65b4834d0c15) (w 0xde3f68af1006d 0x1eec03186a10179 0x18c35040bd806e 0xf12063c0370f76)))) (q (q (q (w 0x9b42c7859707a2 0x143426981b7159a 0x2da41a687e10cba 0x135427e88c3018e) (w 0x1fb42b685fb017a 0xdc3dd80630066 0x2f63a3812f136a 0x116405e851f0fd1)) (q (w 0x1eec031812f136a 0x114a05ec747006e 0x1fa441080c787de 0xc12082c7e309fa) (w 0x2f617d87dd017a 0x2cd4134c54507a5 0xfbc01b87bb09fe 0x1eec3f4827b0fd2))) (q (q (w 0x104409d42fd806e 0x13fc39180630f9a 0x1b8c31e87bb07de 0x10d4182c6db128e) (w 0x13fc17d87dd08a6 0x9a401b87bb07de 0x90a134c7e905fa 0x15542ab832d08d6)) (q (w 0x9a42fd83d30f12 0x266a121c7ed017a 0x1b8446f8435060a 0x1fbc29688c3020a) (w 0x1f7401b87bb0066 0x9a612187ed05f6 0x151c08283051669 0x13f42b683ef04f6)))))) (q (q (q (q (q (w 0x2fda082c7bb0fc6 0x1c1423182850fe2 0x25fc227838708d6 0x19740e6850d05ca) (w 0x1e2421a81050fd2 0x1f7405e80370f76 0x1fbc12187ed05f6 0x41205ec2690066)) (q (w 0x2f42fd87e9086a 0x1fbc3f682fb0fba 0x1f8401b82430066 0x1fb4218839e8067) (w 0x24a2019c0330fbe 0xecc22140378622 0x2f60e284cd099e 0x8ba082ca0b00ed))) (q (q (w 0x11ec1ca41c58cc6 0xd601a84b8839b 0x1832117c127085d 0x173a121c05900aa) (w 0x10ba134c5d10b02 0x2a6a142c5a30586 0xc4a161c5590942 0xf8c25842fb8a02)) (q (w 0x14145fd42fd88fe 0x4841654305898a 0x19140a343138536 0xcb62418a72828f) (w 0x253a0afca8f02bd 0x16ac2f58b4d04ce 0xe1e1f1848086d3 0x17ba1cac30b1725)))) (q (q (q (w 0x99c2b4439f884e 0x37c0e38968878b 0xed41aa43d394ca 0x8fc06040298052) (w 0x8fe10980c185aa 0x7b4285874112d1 0x1b2c29443b58382 0x103422443eb8c22)) (q (w 0x13140e3887487eb 0x106613382ce87fb 0xaa220fc1f10f4a 0x223a214c29305aa) (w 0x30e0618429018a 0x223a214c1211115 0xb5c16e8bd7017e 0xa4c26280c30b4a))) (q (q (w 0x7c41fe82308187 0x160618011000a 0xb5e00282931909 0x71c26682490559) (w 0x8c4214841e8493 0x13bc1eb82d70492 0x44061800509e2 0x1614984c50016)) (q (w 0x30e0e58761143d 0xab4118840f1461 0x222c3b085310732 0xb5e00181cb099a) (w 0x2b7c13483d50995 0x107c2b4895b0a5a 0x13c4277804b06de 0x13144c5829303ea))))) (q (q (q (q (w 0x9a400b86ae84d3 0x123c3d64269800a 0xf563da81af0036 0x256c0f880390f49) (w 0xc0e58761055a 0xe614984c504d2 0xab42a082ef0461 0x13343b083530492)) (q (w 0xd1c0e582d7099e 0x13b43d281b103ea 0x1414984c509de 0x3244ad8c5c8363) (w 0x2f142d585610636 0xa4c262898b0072 0x1d8412440398362 0x32614984c5038e))) (q (q (w 0x13140fa897909e1 0xe400286970526 0xf5414984c50186 0x30e068869a8073) (w 0x15020d8c37117b9 0x133400482ef0aaa 0xb45628353055a 0x1a5a124c4c5068a)) (q (w 0x72c000869b0a5a 0x26ec12484cf0996 0x11cc0f880c90462 0x1414984f109da) (w 0x92626280390362 0x7c432a85c10a81 0x26ec20482310b4a 0x1d841a982ad0012)))) (q (q (q (w 0xd1c0e584cf099a 0x6c400282930192 0xe4124836b098a 0x6bc26d8b9e800b) (w 0x162628005000e 0x21ea00dc01b0f59 0xe600285010a06 0x12ea064c409088d)) (q (w 0x6c60e5800906a6 0x9ec4a28939184d 0x220c39c87d10efa 0x6c418980008493) (w 0x138c14984c50192 0xe41b58371000a 0x1428188808073 0x271a01cc03904d3))) (q (q (w 0xb5e14988171362 0x1d3c39580d70ce1 0xb942db8919002e 0xa4c07582a90636) (w 0xf5616e82ff0036 0x39c449802d0255 0xf5405f83470396 0x3b41cc8b1f0b4a)) (q (w 0xb1c4bc82cb1116 0x138c16b8293098a 0xe400285010036 0x4ae122813a8073) (w 0x9160e382f50559 0x8c403981f10831 0x14280801b0526 0x45c50a40738072))))))) (q (q (q (q (q (q (w 0x140414988170186 0x204c4f641f1800a 0x7c216bc29301d6 0x39c06143d581be) (w 0xf544f643d781c2 0x205c3c781f107a6 0x9220f8c0050a06 0x7d4167820d0636)) (q (w 0x6dc0e581c70186 0x21ec00d84f70526 0x140c28281f10a02 0x24ec4a241f5800a) (w 0x334031812a841b 0x21ec28287d10526 0x140c0f887390a02 0x102c0fa412b800a))) (q (q (w 0xbbc2d782ad0b4a 0x1314095824500e6 0x9a400b883b0526 0x13d2039c0050a06) (w 0x18e42af820b020e 0x6c410681391106 0x4a409380c30efa 0x32403980ed0242)) (q (w 0x9ec39c883b00c6 0x1f4443d81f1002e 0x140427b8293098a 0xe400285050a06) (w 0x5c395400584d2 0x1ce00b87c28073 0x2132083c1c71839 0x31e43e87d3018e)))) (q (q (q (w 0x20ea095c2250fa1 0x5c41d41f1836a 0x764593848e83eb 0x140c1ba42258a5a) (w 0xaa414b80d08493 0x63a134c2af0396 0x73c00d437582a2 0xb0608d82c0839f)) (q (w 0xe6a042c19f0109 0x17c4123439b8a02 0xf4e25384d6848f 0xfaa1eac5190845) (w 0x6c5bd43eb8a32 0x92e2d5824a87fb 0xb5a204c3b308a9 0x7f413e42d79882))) (q (q (w 0x13bc12b81f684fb 0x2406141f78b22 0x31340e1882a84af 0x88c50e440f898a) (w 0x120c18b8bb28833 0x107e00b8830862f 0x4ec09c80fb18ed 0x2a3c1c682430847)) (q (w 0xfa40a6442988fe 0x6a45598134829b 0xe34211805900aa 0x115c22884398d26) (w 0x185463b87348887 0x108e211805900aa 0xe6a15cc2d10571 0x1314193800f06de))))) (q (q (q (q (w 0xc2c5778b94864f 0x70c00e81f686df 0x76459f84c50396 0x5c419401d8a02) (w 0x21cc27c801e83b3 0x2f420787ec83ef 0xe6e285885b098a 0x1f4c2b681f710ce)) (q (w 0x2e9442d41f7907a 0x1f4c25681f706f6 0x9fc4ba41f78862 0x21f40e989a486f7) (w 0xd6442d827113a2 0x624433806316be 0x18e41058633112e 0x7da138c139110a))) (q (q (w 0x18c138873b0402 0x10dc0fb873b01fe 0x9c627d8a5c8403 0xaf64d486650579) (w 0x80610084311079 0x161418c82f30d7d 0x2894165877f03f2 0x1ed407680f9111e)) (q (w 0x3e600282930e76 0x2f7c38a89f70efd 0x2884136827903a6 0x6dc4c18209040a) (w 0x35c4b482a90eba 0x18cc3288137019a 0x13f407c8bcb112e 0xa4c42d800510ce)))) (q (q (q (w 0x20140fe87b50066 0x1cec0fb80630402 0x3e6218883d086e 0x2cec4428ba90efd) (w 0x3e442683ef185a 0xc44498877e826f 0x234c3bf41f785fe 0x81607c88808403)) (q (w 0x21f2165c0050fd9 0x21345a8855309fe 0x216c0da87d3040a 0x111e27e8866888b) (w 0x1f4a222c7d3088a 0xb2c42d444989fa 0xb2e402844910ce 0x1d744c1815102e9))) (q (q (w 0xd541ca84070dfe 0x1bdc017867b11be 0x8c45a28b3f0df2 0x155c59b85810bbe) (w 0x2d442628b390a8a 0x22fc185847b0f6a 0x1cec158861b1492 0x6d4102884d0f0e)) (q (w 0x1fb427b8447005f 0x22143e9887d10b6 0x1f4c27f82cb088a 0x2214017885a8597) (w 0x141c3f687d3145a 0x216a017c867036a 0xe560da886716a6 0x101e30481c71631)))))) (q (q (q (q (q (w 0x101c3ae84591669 0x180c63d85610efe 0xb2c3e987b504f6 0x216c5a88545072a) (w 0x6d43f6886707de 0xbc43e8205109a 0x31c57f86e2872b 0xe5439d80ff00c6)) (q (w 0xbc42d8b510a8a 0x6d4102884d10ce 0x1f4a017c2cb0fa6 0x2132063c02f0312) (w 0x2ba21cac20514e6 0x150c1ca440784f2 0xd7c275444581c6 0x1f4c01781db0596))) (q (q (w 0x11260768080888f 0x51407189330eb9 0x18438a819b0892 0xb2c1f7861f00a2) (w 0x111c23e877f06be 0xbc0ed80c70e76 0x81442687d30fda 0x21f45a1885a805f)) (q (w 0x11ec44281b5005e 0xbe102884d088e 0x31e0da8b4110b5 0x1dfc0b881470d55) (w 0x30a409f8027083a 0x25a40768113021a 0x11643ae80e305ae 0x2014102884d089e)))) (q (q (q (w 0x10ec0fb8395005e 0x20140198293082e 0x31c4f1847b005e 0x81442681b50ada) (w 0x17dc2a98104818f 0x272409b873a820b 0x1a9c44b892f0d62 0xbc40287d3036a)) (q (w 0x81442680c710fa 0x11f4100413786be 0x4dc5e5888901da 0xbc4028205109a) (w 0x6d40198293110a 0x216a09bc02f100a 0x20144338147800a 0x4dc0da8033005e))) (q (q (w 0x20140a38032826f 0xbe0da802f028f 0x21f40178c2d10cd 0x8140638137109a) (w 0x131405e840e805f 0x13dc27c886710b6 0xcc439801f10fa 0x216a00fc1b5005e)) (q (w 0x1e1c39d84bd0ed6 0xcc00f81ad110a 0x81442681b5005e 0x5040a182d6817b) (w 0x105c05e88050876 0x2f610281b50066 0x30a2063c2051301 0xac44f68829021a))))) (q (q (q (q (w 0x31c39d81f7088a 0x6b4442847b0526 0x6d40178033003e 0x1112063c205109a) (w 0x1e1c39d830b08f6 0x6b444280c7100a 0x6d40178033003e 0x216a063c205109a)) (q (w 0x216a086c2bf0386 0x31c08687830fb6 0xbc019801f017a 0x10d4440401f836a) (w 0x219a017c01f107a 0x2f60e981db1656 0x6dc4e880230739 0x25741038c2703a6))) (q (q (w 0x52011c063128e 0xa2c169401586b2 0x436188832c818f 0x1b6a09bc30b066d) (w 0x2d442a284530046 0x50e27f827b07de 0x1faa0b8c67f0d25 0x3d463b40338066)) (q (w 0x1a4c121813b0272 0x12da0d6ca7d071a 0xe1c0d641f787c6 0x18420d6c477029a) (w 0x1040fd4201860e 0x90e07d8c48840b 0x222023c3d9008d 0x11945714089875e)))) (q (q (q (w 0x1254571428b88be 0x140459b42bf891a 0x44408542cb898a 0x1274565410b82f6) (w 0x2ac1ef41118946 0xfe438080b68157 0x9ac05683de82f7 0x2aa056c85d0aca)) (q (w 0x1e1c41840ab8086 0x20c400b885a84d7 0x44603f811105a7 0x55414e816f13fd) (w 0x2b2c11886950b6a 0x1e7c04a8093011e 0x44403d807f00fa 0x210430d80ac82ab))) (q (q (w 0x1243fc883102f6 0x48c092803f0096 0x8c40768acb0d2a 0xdd40c88153029e) (w 0x65c3cf8155031e 0x44403d807f00fa 0x494135872e8093 0xfe402788410216)) (q (w 0x96405580b7079e 0x1fe4118832904be 0x1e7c623885d0632 0x2b609282d28157) (w 0xc64055822b12da 0x62a055c79f188e 0x2ac5658153015a 0x44403d807f032e)))))))) (q (q (q (q (q (q (q (w 0xb4a055c07d0092 0x1a540a7818b023e 0x44403d81970156 0x32c0b6844c8157) (w 0x1a5420682dd05b2 0x23c0c28acb0462 0x2ac0c380950126 0x1fc03d81110092)) (q (w 0x266a024c79f00fa 0x7c41e40ab932e 0x32e24d805c815b 0x7ea085c5530491) (w 0x484061411184be 0x239c019411f8252 0x556017873a82a7 0x1ef20b6c017105d))) (q (q (w 0x17ec4ea88010286 0x108421a8725098a 0x5be28185a90066 0x5bc3fb84310841) (w 0xdf419e416f900a 0x13fc5a389be82f7 0x131403b854507de 0x10d405641858a06)) (q (w 0x63e1fa8012830f 0x21a0c3c1870e75 0x21b42e74087812e 0x1b8446f817b05ca) (w 0x1401940978af2 0x29a0b7c16f000b 0xd4c00440a7893e 0x7ee07c884c82f7)))) (q (q (q (w 0x168446e842b010d 0x31c42f182c7010f 0x9ae28585a903da 0x7b416380870599) (w 0xed401940878a16 0x23742d08a83023e 0x9ac043826712c2 0x17f407c429d8a16)) (q (w 0x142c2d4829d0876 0x67401386a2853b 0x50408b821b01a6 0x116c0bf8113027e) (w 0x23742d08a83053a 0xf144b08b0907ba 0x7b400d826b04ce 0x672069c0870a16))) (q (q (w 0x271c10d80270162 0x5fc089813f0282 0x9e0f6801b08b6 0x4b405f8bd70065) (w 0x45e043801b0182 0x271c01080eb0065 0x45c08e80d90632 0xf3c1ec80270036)) (q (w 0x21c025842b1116 0x3e430140d98a16 0x180a08bcb2113e2 0x45c26081a513e2) (w 0xd1c08e89cd03a2 0x3645f9821500ea 0x16a40f6801b004e 0xf641e7838f010e))))) (q (q (q (q (w 0x12c285842b1116 0xd1c0bf843a804f 0x6f422d40758036 0x1e64191807513ce) (w 0x10ac2cc8027131e 0x2f8c453842d0096 0x21c069891709de 0x142c00d816f03da)) (q (w 0xbdc4488000804f 0x5bc3fc400193e2 0x7a013c02700eb 0x2854068401f802e) (w 0xa4c07280df0582 0x5c2188830810f 0x1d3a068c0f902de 0x5bc42b40d3802e))) (q (q (w 0xdac251842e81b3 0x45e29281fe81f3 0x4fe013816f0f8d 0x5060b784350e5d) (w 0x5bc0bfc0a30065 0x4fe0a0813f082e 0x23220a0c0730fa5 0x44c1f7876f0c5a)) (q (w 0x21c15482d705ca 0x20fc051827b0e56 0xcc0a0801f0526 0x6c526885a810f) (w 0x5bc09f8033010e 0x9e06c8075004e 0x9c068816f1081 0x51a03acb39004f)))) (q (q (q (w 0x9e01380750bf6 0x20fa03ac56d13c5 0x2d1442e4087803e 0x7a432a40d1869a) (w 0x44e218808681b3 0x21fa09fc435010d 0x22120a3c84f0286 0x51c2ab89830cba)) (q (w 0x1cf405182490f72 0xcc0438417027e 0x21720a3c113109e 0x21fc3018001060a) (w 0x142c01985a9010e 0x1d408981470faa 0x51c3ea850b0b52 0x275401285868003))) (q (q (w 0x13142d4840f189a 0x61443f40758a06 0x1b742d482490b02 0x4ec0688639125e) (w 0x1d43ea806313d6 0x1d7c64d80330a06 0x1cf4089884f0002 0x1332000c85d027e)) (q (w 0x1dac16f40d18b02 0xcc00b883102b2 0x1cea089c0ad0a16 0x1cba089c1130072) (w 0xcc089843500ea 0x1cec21880388227 0x5c0fd413f8e5a 0x10dc21a8147905e)))))) (q (q (q (q (q (w 0x10d439b413f827e 0x140c48f80ac82df 0x1cea0c2c43505a6 0x6160c2872f116a) (w 0x2d4c2fd83490e6d 0x1cbc39d8b510a8a 0xc2c089813f0e42 0x67601381850002)) (q (w 0x67442d8435083d 0x67621a819c837b 0x5c46883491071 0xc2c08980ad00e6) (w 0x151401381850002 0x67409f81bd16a2 0x4fe2f883688227 0x8b20c2c0ff1605))) (q (q (w 0xdc4279419d8012 0x7460078256837b 0x1f1a0f6c45d105d 0x95e420822d8146) (w 0x119c52d846103a1 0x74600981d084d7 0x5ee0e5817b0739 0x2aa430c83bb17dd)) (q (w 0xe341f18bb2853b 0xac41e184230852 0x9d41d042df94be 0x19e401d85df0676) (w 0xf0c319863b1176 0xb7a182c30b0562 0xc2c18286a501e2 0xc163b2877705bf)))) (q (q (q (w 0x7ea09cc0f70271 0x4bc21d8b530bfa 0x541c243078226 0xe3c1d889ab116e) (w 0x72c10483550cae 0x2d14266834d036e 0x18c28184c50066 0x25d412440158226)) (q (w 0x5429285750a8a 0x9ec01186750db6 0x7ec5a5884909fe 0xc1c21880750f8a) (w 0x560198113004e 0x8e00a84311081 0x74c2cf87af0c1d 0xb4a03ac4f309da))) (q (q (w 0x253a00ac023002a 0x44a011c55f0942 0x82600a84ad1302 0xa7c09d8a950bb1) (w 0x11c425580cd032e 0xb842178175114a 0xc9c4c185450baa 0xa544dd82fb001e)) (q (w 0x155c01982cb0462 0x10ec1b8839116a2 0x542568113025e 0x131428380270562) (w 0xa7c2ca830482eb 0x9c08981650162 0xaa400a8b510a8a 0x5d42cd89ff05c6))))) (q (q (q (q (w 0xea41d181d3008a 0x282400789d10052 0xbec2838371064e 0x10ec14a89bb1306) (w 0x8c42568113025e 0x2d442ab80330596 0x250a0b2c4c5002a 0x1094215834705c2)) (q (w 0x26ec0bd81651292 0x9c1588231052a 0xcc16584c50a0e 0x44c097843b05f6) (w 0x545a88557095a 0x136c1aa839c82cb 0x141c0b28007035e 0x44c00a8033045a))) (q (q (w 0xec11041658412 0x2c5413982770ae2 0xd3c33d894712ea 0x1a0c1c686bd0d6a) (w 0x110c211899b0156 0xfbc52f82b10786 0x782055c30b07da 0x193c15c8bb101f6)) (q (w 0x9cc13b838d1206 0x1af44ba8337029a 0x2ac31d863d0cf2 0xf0c44e88bb07da) (w 0x2ae1858a5f0562 0x108c0a68a71096d 0xfbc05586330d62 0xf0c3e587cf14be)))) (q (q (q (w 0xe0a055c30b0562 0x251c21186191616 0xd3c35e86b50c7a 0xb7c1c5814d07d2) (w 0x2d440a1854510d6 0x135405580a300c6 0xac408980330786 0x574055c015004e)) (q (w 0x596104816502eb 0xbdc0bb87ab1885 0x1f0c3e985f10046 0x50c08940238066) (w 0x1eac0bb84ae8287 0x50c0bdc87d0be2 0x2d4406d85611306 0x5401980230146))) (q (q (w 0x40e781130412 0x41206dc4d502ca 0x59400080db0a0e 0x4e43bf40db802a) (w 0xcdc33a81658c6a 0xd2c537890705ca 0x32ac02880430876 0x7a428480d91282)) (q (w 0xcc57884ad025e 0x4013830b0226 0x5406d850b020a 0xd2c0f781bc8087) (w 0x2be206cc50b00ee 0x4ec1e3863308e2 0xdc410d8051007e 0x160c34b81bd83de))))))) (q (q (q (q (q (q (w 0x38421d80d90a8a 0x10c3c180cd01ce 0x2bc42d484ad025e 0x9c18581130066) (w 0x36c28581050002 0x3445a84043802a 0x16a400a84c50386 0x10ea068c50b0066)) (q (w 0x180a082c3d717f6 0x27c406141cf85ee 0x86c601860306e2 0x158c2b08bf309e2) (w 0x4143c181e904ba 0xaa42b081ce820b 0xc243bf41cf8f06 0xfc10d826d0d0e))) (q (q (w 0x17843ca80ed024a 0x13a0f0c4ad0c06 0x206434383dd01da 0xc2c0de826d041e) (w 0x17c417b8001054e 0x3341eb843b03c2 0x167c27384e5039e 0x151408285990b42)) (q (w 0x16a4256812f004e 0x10c06d850b0066 0x10ea027c113002a 0x4bc07380e101b2) (w 0x5425680330226 0x180c1cf883083c3 0xaa41158baf05ee 0x16840f0878301d6)))) (q (q (q (w 0x12b402780770b32 0xcc2d48209002a 0x13e02180db0a16 0x4bc262810516a1) (w 0x16a400a84ad0226 0x10c06d850b0066 0x4943ca4043809e 0x15a41eb832b07b6)) (q (w 0x166413381cf0bc6 0x362027c59f0b42 0x28440e0843b14de 0x44c097807703c2) (w 0xcc2858015095a 0x10ec0de8c6a81b3 0xb7406680e701c2 0xca43c18c83052a))) (q (q (w 0x3642a285570b06 0xac42fb80010656 0x10c17f84ad025e 0x9c28580330b52) (w 0x10ea06cc113002a 0x592027c105009e 0x180c0288675064a 0xb9417b821b066e)) (q (w 0x1e0c15481e904b2 0x13c03b81e10b42 0xac428585a901b2 0xcc089812f004e) (w 0x10c17f8015095a 0x8c0558000809f 0x4bc21d84170146 0x57400a84ad0066))))) (q (q (q (q (w 0x2d4403bc113009e 0xd240bd40ab802a 0x151402782ff0046 0x157c00d82671306) (w 0x105c01980ab0086 0x12b4089812f0876 0x3fc0ba401b802a 0x62c0cb829f0c1e)) (q (w 0xf741ed839103a6 0xf144b08c9505b6 0x6c000832b0652 0x2ac1338077098a) (w 0x44c027804305fe 0x1da00dc0270562 0xad200dc01b0a06 0x74c1d680f704da))) (q (q (w 0x12945678c430eca 0x7b4213849b0942 0xbfc25680331302 0x9c089804f0086) (w 0x175408585f70a0e 0x6c00a85e50aa6 0x8c0f980a28047 0x5401985d50216)) (q (w 0x9c089804305fe 0x3c0ce40238036 0x26ec1d18b61031e 0xca416f829505ba) (w 0xbec2628b510a8a 0x1f4c439883d0146 0x44c02780430066 0x400d80270562)))) (q (q (q (w 0x1d203bc0150046 0x15541fd84a3053e 0x10ec0518c4312e6 0x17ec0c08b4b02ee) (w 0x12b4019812f00ee 0x141c08982ff002a 0x8c01382b10656 0x734021804f0036)) (q (w 0x10c17f80230002 0x6e00a8113004e 0x542568ae70225 0x27ac1a782de8047) (w 0x10e031875d10e6 0x10c000810b10f9 0x1514089801b004e 0x10e00a814316a2))) (q (q (w 0xd3c16f891f0001 0x2d2c435875913d6 0x140c031801b0086 0x28c0a18b510a8a) (w 0xcc0898023082e 0x1f4a021c015004e 0xcc12b804f9696 0x5420b8113095a)) (q (w 0xdfa03ac0230086 0x4ec20a8257069a 0x1adc31e88d50dba 0xfbc4cd86bd0d66) (w 0x12b401980750f9e 0x35c00a8459082e 0x10c089801b0e8a 0x2bc442d40238046)))))) (q (q (q (q (q (w 0x266a021c02301a2 0x1de358807588b2 0x5f406e80fb019d 0x9cc54c82b10786) (w 0x19ec31e8975066e 0x29d403a86bd0d6a 0xc2c03b889d1176 0x10c000875310ae)) (q (w 0x9c08980150036 0x426289d48003 0x16a400a84ad0c06 0x10c011850b0066) (w 0x448f839a8003 0x602180230a16 0x5623882ff0211 0x22dc1b48537057d))) (q (q (w 0x74200dc5fd0f2e 0xdba011c46308d6 0x76c19f402785ca 0x1d618082008087) (w 0x176000848d00b9 0xca03bc547062d 0x2c1c2f440a39126 0x12944a940ab8ab6)) (q (w 0x366071803281a3 0xca06dc88f0065 0x279401940e3852e 0x3fe0dd803281d7) (w 0xca082c2a70065 0xaa401941098556 0x44e15680328217 0xca0a1c2af0065)))) (q (q (q (w 0x38401940e781ce 0x37e06f803281c3 0xca072c0e50065 0xa8401941658526) (w 0x5de151803282eb 0xca0bdc2950065 0xbbc019418185da 0x6760e18032831f)) (q (w 0xca0ddc1c70065 0xbdc01941bd8396 0x70e17a80328383 0xca0e3c9090065) (w 0x161401941cb92ca 0x73e4c18032839b 0xca0f0c9690065 0x90401941ed9406))) (q (q (w 0x7ce4ad803283df 0xca100c9ed0065 0x28940194209946e 0x86e50f8032841f) (w 0xca115ca0d0065 0x29bc019422d9422 0x92641480328483 0xca12bca1b0065)) (q (w 0x23e401942599542 0xa4e520803284cf 0xca14ac2f30065 0x2d6c019429796fe) (w 0xa863a68032853f 0xca06ac0d50065 0x2bdc01942a39452 0xaa660a8032854f))))) (q (q (q (q (w 0xca155cc610065 0x56401942ad9172 0x406080803282b3 0xca157c9f90065) (w 0x27c4019405380a6 0xae621f8032856b 0xca123c2470065 0x6c401942bf85ae)) (q (w 0xb4e59b80328363 0xca122c2450065 0x9a401942d787ae 0x41e083803284d3) (w 0xca00ec01d0065 0xb2c019428f851e 0x48c08e86ae8067 0xb2e00b876e8247))) (q (q (w 0x13a216dc62f15a9 0x8b426742dd81da 0xb8616181f485bf 0x126c2f342e3993e) (w 0x75434942ed8b62 0xbbe21b883a83ab 0x20ec179cb4b1061 0xbde185833085eb)) (q (w 0x20fc48f85111061 0xbee000883305ee 0x1d3c156819d1061 0x20e417d883a8603) (w 0xbee177882f05ea 0x20bc17d84590601 0x3ba17dc83d05de 0xb04482430184fe)))) (q (q (q (w 0xa3e0b280e5051e 0xa3c12482c1057d 0x1f0a147c2fb0fea 0x20cc2a3828f06b6) (w 0xbbc417883b0002 0x9ec0ed88ee8583 0x5cc17281fe85f7 0x2f445c484710a72)) (q (w 0x202404b41738be2 0x14540b98545166a 0xfbc17d87f5123e 0x20fc2f885ab0f2e) (w 0x20ec000883309f6 0x1f0c13d82ef105e 0xcc204bc839051e 0xc1617f82fb88b2))) (q (q (w 0xc1e34e80c10b1d 0xcdc15d82e906c1 0x20e417a883c862f 0x1dbc182893085eb) (w 0x59441f874f0582 0x20cc3cb8247054e 0x20ec177882f0002 0x7ca160c83d05ea)) (q (w 0x1dbc34e81ff064a 0x25c2a285250be2 0xbdc59a89dd107e 0x20cc27d856d0f2e) (w 0x1f0c13d883b0002 0x20f417a83ef051e 0xbbc41782c10fea 0x70406c810a812f))))))))) (q (q (q (q (q (q (q (q (w 0x20bc22c8096864b 0x45c41f409785de 0x227437189370fce 0x6dc02186511382) (w 0xfbc27d81c1055a 0x20f4177882f05ea 0x441987c303b6 0xa3c16087f51076)) (q (w 0x10c04b874e8087 0x56c0c287f48087 0x12e025804c812f 0x13629881bb09a5) (w 0x45e2e3855d03e5 0x22aa0adc4830629 0x30ac3e2418595de 0x7c3e187d10862))) (q (q (w 0xa3c02787ce851f 0x14dc621428f8fa2 0x1cc45b84a10936 0x1e143e887d3027e) (w 0xa3e14780738faa 0x5e2160c0010fa1 0x1f220bcc07b01ce 0x15ca147c28f0582)) (q (w 0xa405c42ef87ca 0x19c08c814485eb 0x5160a6823680cf 0x1f2c3318aa505ed) (w 0xcd43ce42378f7e 0x13e411b82770476 0x308c2b942378a8e 0x17543de8365046e)))) (q (q (q (w 0xfbc3e4854709f2 0x8cc18c80da846f 0x240a119c1270f0a 0x1b8446f8233029a) (w 0x13e43df87cb0ae6 0xbfc06d423387de 0x1f2c3318aa50662 0x2a143ce42f78f7e)) (q (w 0x8cc17b82770476 0x49c3e4854709f2 0x11fc3b28233846e 0x1f4211bc48308ea) (w 0xbde3e2823b8862 0x8de160828f046e 0x1bdc36e88df0289 0x11d423f87c10dea))) (q (q (w 0x1efc11d87c507de 0x5163e4854709f2 0x13e418782731849 0xbdc3e4823b8a8e) (w 0xa3c1608145046e 0xd3c1f48380828b 0x1f3c02787d0846f 0x13e0a08073028a)) (q (w 0x1ce3e884310281 0x5062058121085d 0x15142b989db1335 0x7fc5e8823d0a4a) (w 0x12841f787d10002 0xa840e08c430f9e 0x13c227846308d6 0x1f0c3e980730f8a))))) (q (q (q (q (w 0x69412d4145803e 0x2a1c0e18051094a 0xee41d587ab0276 0x1af4236863d071e) (w 0x42b6899b0196 0x113c07e805f0e06 0x1f142f884350e42 0x7cc2ad830680bf)) (q (w 0x1f3c2868a070a5a 0x13c3c285f100be 0x1f0c3e985ab00e6 0x17e3e88145003e) (w 0x1f043b2823b0465 0x270c598854708ea 0x22ec3e880010f92 0x3f600f87c30d62))) (q (q (w 0x3f445d847f1385 0x113c3e7899b0d62 0x1f2402f87d5009e 0x1cc3e287d10002) (w 0x13e3e987d11696 0x1f1a02fc3930225 0xf3409f404f809e 0x42f880cb150e)) (q (w 0x32e232891080e7 0x3f639480011879 0x3a40d981af0225 0xb640644145872e) (w 0x3445c0881b098e 0x1ca40fa8c0f153e 0x1ec417182e115f6 0x14b41db85bf0b86)))) (q (q (q (w 0xb1a064c2b10a6a 0xaac02741af847e 0x7d603084068367 0x7fe07880fb0c0d) (w 0x20fa119c00119ad 0x31fc0a2423b802e 0xa8c234828b017e 0x132421d85cd0ba6)) (q (w 0x42c07587970b52 0x2fe0e581bb02ca 0xb2c09183190591 0x2fc2fe816d15e6) (w 0x5940e580eb0376 0x1e5c123823b0a8e 0x40ec8b4b1072 0x83c06b82dc817f))) (q (q (w 0xb940e081f301a6 0x2d2c41c827b017e 0x20e205fc797025e 0x34e000883304e2) (w 0xa9402c81a902bd 0x18ec46f813b026a 0xe3c1cc846c80b3 0x1cac0bf804e828b)) (q (w 0x113c09f415f8086 0x15140158b3508e2 0x13ec3cb817307de 0x13c13d80011066) (w 0x57e0af82f31072 0xd242eb863d0571 0x1dbc13d83ef00c6 0x57c41f854715e6)))))) (q (q (q (q (q (w 0x9ec000883309f6 0x1cac1798839009e 0xfbc015415f8086 0xae2a3827b09f6) (w 0x18e20abc94702ad 0x16e409d84d911e2 0x9ec27d8063013a 0x16a405f8514813b)) (q (w 0xbcc021872b0002 0x57c41785fd009e 0x20fc00d8830817f 0x1fd402782f301a6) (w 0x25c15e401b817e 0x330c17f883904f6 0x76c069883f0be2 0xa2c17980011066))) (q (q (w 0x1cac05f87f50036 0x20c200dc04f0086 0x17c43cb801b055e 0x13c17980d3107e) (w 0x1caa00dc0bf0fea 0x54209409782fe 0x1cac1f780631836 0x20fc13d84fb0086)) (q (w 0x441981db01a6 0x20bc05f87f5009e 0x5617988390036 0x542f88ba5083d) (w 0x545d288308037 0x9e2a38026817f 0x36c061811d0879 0x7b41aa40d38526)))) (q (q (q (w 0x5641158977099e 0x544188511033a 0x5661858184823b 0xfc05b8089015d) (w 0x994513812d0e12 0x69406282ff0182 0x48c2d282c70c5a 0x5643fa81e5041e)) (q (w 0x1e5c0ce8175098e 0x10c41f80011066 0x1fd2044c2e5105e 0x20cc2a381e106de) (w 0x72404440af8002 0xc6401f843c8113 0x794069820f035e 0x564419403f82ee))) (q (q (w 0x20fc08e82e50002 0x31617988390036 0x79401f8021035d 0x2bc0bb80c50fea) (w 0x70c0f981c10112 0x17f408e82e50b7a 0x20e40218797017e 0x6c41f801505e6)) (q (w 0x13a00dc83b002b 0x674027403f843a 0x37c07181088113 0x2fe08d820e815f) (w 0x31608781191049 0x17cc56c80c9043d 0x238c5b340c9805e 0x32443d827b07de))))) (q (q (q (q (w 0x34c15f880281a7 0x12943be84710232 0x42614b885881a7 0x200a069c0d3009e) (w 0x32601780c90202 0x29fa080c119057d 0x4ac0c8827b05fe 0x43e5c7808f009e)) (q (w 0x326422884570795 0x1b8202dc30100b6 0x151404f84530c56 0xbfc0c885ef0116) (w 0x13c095806100b6 0x31d413f83ef0baa 0x4bc393810f0e26 0x21ec1f7811910de))) (q (q (w 0x34c064802f0b56 0x1df402184331096 0x13c13e885880b7 0x4244a386dd047a) (w 0x1ad435b83711382 0x168c25c842f0d7a 0x1d6c085871308b2 0x1df402d81950336)) (q (w 0x32443d83ef0232 0x10c219884b01a6 0x4ac13d8a7e80b7 0x16c1848109009e) (w 0x21ec1f7802f0b56 0x212c08088030192 0x13a017c0430866 0x76c4d7405b80d6)))) (q (q (q (w 0x22e10c804e80d7 0x20ca064c11b0411 0x13e443240d38002 0x7cc0f281ae8203) (w 0x59412480a30042 0xad43b640a38392 0x1d8c0b2816b0146 0x43e218877c8213)) (q (w 0x33431e8ac70401 0xfbc04e83490bae 0x1e042a3827b09f6 0x36a08cc0010eea) (w 0x42408f873f060a 0x1e0408c804f0146 0x1df400082470eea 0x43c3b8856d0ec6))) (q (q (w 0x28e3bf82cb0efe 0x5fc3b784310ee1 0x2bc45a5804f002e 0x1dfc051877b0efa) (w 0x32e2ff80ca8147 0x742084c5ab0521 0xd52087c49b0942 0x1ec4061850d09b6)) (q (w 0x8a208cc357068a 0x17e402e411d822a 0x48e0008ba680bb 0x14a095c5f5055d) (w 0x172408b4053848e 0x4b6289804e822f 0x13a0acc289009d 0x144402740ff81fe))))))) (q (q (q (q (q (q (w 0x5ae287804e82bf 0x13a0b6c505009d 0xa0402741738506 0x1c6038804e82eb) (w 0x13a037c06f009d 0x724027406980d2 0x6160f2804e82ef 0x13a0cec1e7009d)) (q (w 0x6fc02741a583d2 0x6be108804e8353 0x13a0dfc1eb009d 0x84c02741c9842a) (w 0x13e10b804e83cb 0xa320f3c1fd03f1 0x143441241e983fa 0xd2c34a852d0996))) (q (q (w 0x46634b80c30232 0x217a0f5c089099d 0x8c20f6c86f0002 0x79a0fcc15902e6) (w 0x152417741fd811e 0x2e401e80b48413 0x18c13d894a807b 0x5dc0a140b989f2)) (q (w 0x79a109c0e50423 0x48418982c904be 0x31e404542158536 0x4b40d54217807e) (w 0x54465781188357 0x53e0c68191029e 0x7820a8c89d1819 0x2bc08c418d8112)))) (q (q (q (w 0x6be02d8071035e 0x86613a8c37056d 0x722096c12d0305 0xf220c1c2c70182) (w 0x774217421d879e 0x7cc1d580aa83bb 0x16ac29981090b96 0x8c407f803e8157)) (q (w 0x772084c19d0082 0x4c08c41dd843a 0x117c004c009001e 0x68c5ce400f88ca) (w 0x14b4002801c8027 0x5ac04484d28347 0x42608481c8843b 0x1332049c09303f9))) (q (q (w 0x31520fec5390352 0xaa210fc4a50646 0x20ba094c1bf0252 0x29c00441bf803e) (w 0x2440e840a787a6 0xf601e80b700fe 0xf41ff83f903a1 0x1fe0e981c8807b)) (q (w 0x17a048c3e70901 0x134c266834d0b42 0x16ac133405f8a4a 0x1c0068118816f) (w 0x3040f240078022 0x17140a1400d858a 0x2ac17680088023 0x412055c2c30be6))))) (q (q (q (q (w 0x33444c740c182f6 0xa120e8c2230642 0xb3416485ef06e6 0x26a0e8c59d03a2) (w 0xf4c0c8813d0126 0x24e1918127043e 0x17bc167826303cd 0x9840f3404b8096)) (q (w 0x114c1d285748137 0x1d42f785450d96 0x9ec19d82e905fe 0x24423b817080eb) (w 0x8ac3b040918776 0x5c616b8268827b 0x2da10fc17b1375 0x10443e640b78bea))) (q (q (w 0x8a61f7899b013a 0x7fc09886470469 0x9ec5b341319592 0x26e022809a83ff) (w 0x201211ac11b01b5 0x156c0f9423d9576 0xdb2055c4bf0156 0x1bc061423f824a)) (q (w 0x744164406980d2 0xbe41a8406f800e 0x1be093806e8187 0x74643f8c6f1335) (w 0x92628d8b950619 0x30ea12dc1270e35 0x237c0d6425f87de 0x98633a86790c6a)))) (q (q (q (w 0x8f4556806f0efd 0x96a037c805110a 0x311c0a7411b8236 0x1ee003807b00fa) (w 0x11fc1f1854d1765 0x1af436483c080fb 0x8f627c8730829f 0x16609b80590cf1)) (q (w 0x16a212dc16d0999 0xfbc540426582be 0x2c10a426784f6 0x1294049400b8002) (w 0xfe41ff80088127 0xcec31b8aaa842b 0x11c1bb80b084d3 0x24646f809084fb))) (q (q (w 0x22dc09f8537021d 0x3dc451413f800e 0x19ec31e82f08503 0xb3a141c0fb01e2) (w 0x11c11785a30136 0x26e0038230808f 0xc6a0e7c007039d 0x1c0f9422f800e)) (q (w 0x54e003815283e7 0xc62118c00704ad 0x1c0954257800e 0x14e00380528257) (w 0x91a142c00706cd 0x1c6234247800e 0x31e00380c68513 0x45a068c00701a1)))))) (q (q (q (q (q (w 0x1c0394117800e 0x32600380c880e7 0x7e2006c0070019 0x1c08441f9800e) (w 0x60e00381828213 0x642003c0070155 0x1540994047808e 0x11a02ac36301ea)) (q (w 0x9441034047824e 0x17c413240ab83ae 0x242c34e40f59082 0x2cd435e85450cf6) (w 0x102443841338972 0x14c40d4803f09a6 0xfa0acc22302b2 0x96a0c8c1c9040a))) (q (q (w 0x188419e41a9898a 0x1b603682988393 0x75e1f882791501 0x1ae27e835f00d5) (w 0x1caa102cc0b1819 0x5441e42518086 0xcbc2cc8b9c84b7 0xa3621088048517)) (q (w 0x4a147c01f04a1 0x124c023401382d6 0x29140fb865a808f 0x2b420fbc2a505d6) (w 0x8fc08c429184ae 0x48609081188527 0xc5a14bc01b1079 0x26a06ec1f701ba)))) (q (q (q (w 0x151c1a4421f843e 0xa9406e42998616 0x1af40a780ab05d6 0x18f445d820b0cf2) (w 0x13f431986390c76 0x17fc0b5828a8157 0x63c4cf40dd8112 0xa2e18e8052829f)) (q (w 0x42408c80df0e71 0x7cc0c7802d02e6 0x2e7410e822b045a 0xb60b580890a5a) (w 0x37e08c8071042d 0x26a016c02d02a9 0x7bc0ce81f30182 0x5ce02d803f0116))) (q (q (w 0x84c04581a503e5 0x5cc08c80df00e2 0xc2c17d4071815e 0x200c441887b0eb6) (w 0xab4038816d10ca 0xb4302808902aa 0x7cc02f4173895a 0x22c136819d13ba)) (q (w 0x2bc06f805b007e 0x12e435988d50112 0x126c11681b080b7 0x4642f780e50942) (w 0x9b40f2819d0222 0x2bc2b9857d0a8a 0x79202fc5ab0112 0x224136856f187e))))) (q (q (q (q (w 0xce42a2882c8117 0x7cc02f808b166a 0x1af433d85ab05ca 0x1adc36e86b1124a) (w 0x6bc40188650972 0xab43ad845900b6 0x149402f408b8112 0xd3408384d10136)) (q (w 0x50c0bd80cd082a 0x6bc04581050456 0x1acc46a810100b6 0x116425c86b70dba) (w 0xfbc04482ad0eb6 0x1d84008807080b7 0x16c262816d0352 0x2240b9887b02aa))) (q (q (w 0x4639c8251005a 0x26a016c1f704a9 0x68418f405b95fa 0x24bc65e80250e26) (w 0x19a41a6802906aa 0x13442c5846b15f6 0x23fc5318937173a 0x3640e081130b42)) (q (w 0x162417a405f8a5a 0x2e74268806d018e 0x1684071817b11fe 0xd3c1de40718a5a) (w 0x954016865b0d66 0x22e1858a5f08b2 0x44a057c0cd13a6 0x66c057828700e2)))) (q (q (q (w 0x4343be81f50e26 0x17c3ad845900fa 0x13f40ed830b10de 0xd3c1f483a680bf) (w 0x196c1f586b302c2 0xb415d808b05ce 0x116409b825505d2 0x1e82016c30b14be)) (q (w 0x1c603082790ca6 0x16e2ab81f300b5 0x1c438981a100cd 0x89443281db09fa) (w 0x6f45318119089e 0xab40e08325056a 0x29b2033c52d01b2 0x31433a819b12ba))) (q (q (w 0xb4057877d0e26 0x43403881b7037a 0x76c27e805f00fa 0x220c185886f0ada) (w 0x19c3ad8459000e 0x68c019805a80bf 0x14b402f8865044a 0x441e1880302aa)) (q (w 0xa4a02dc7391076 0x44c2cd84a3037a 0x106c47f85cd0046 0x17e06c81c10482) (w 0x200c18589a310f5 0x17c11984b880cf 0x97c3f388650a4a 0x19dc33c86dd11be)))))))) (q (q (q (q (q (q (w 0x18143be815500ce 0x1ce425685d504ce 0x17e43d83ef09fe 0x47407c806d04f9) (w 0x2e4c04185a30e26 0x6f417f82890226 0x92c08c8009014e 0x25341208195005e)) (q (w 0x20ec08a80d90382 0x116459980748013 0x1df425280090eb6 0x9ec41d886f16ce) (w 0x262d583ef09fe 0x23dc22c81c10eb5 0x19e436e88df0972 0x5542d580090cee))) (q (q (w 0x13fc1f7805f1106 0x1ce441d887b04f6 0x6d4008805b1006 0x76c56182528013) (w 0x25d456e82190076 0x25d413d86d50492 0xbe53c84388023 0x227445d86790021)) (q (w 0xbc52286330c76 0x4625a82fd029a 0x7c44080071075 0x16e31d80908077) (w 0x12b4004812f0881 0x10d400f80428013 0x5545a5873700bf 0x18cc0d640678012)))) (q (q (q (w 0x2c343bf840315ea 0x302036c30b10e6 0x9416f40718302 0x42401f811901ce) (w 0x224120807103f2 0x1d609e814280e3 0x35c02c808385ca 0x21cc03680710eba)) (q (w 0x6ac1328b4b13c6 0x7c12d850d0112 0x108c44f821880b3 0x1b622b8aa50cb6) (w 0x185c35e89c10261 0x3ec1a0806d0022 0x1f43078c1b01e2 0x219c43981db09fa))) (q (q (w 0xc2c52f8063003e 0x2212038c0011696 0x9b4126408b9696 0x1d7417f82311836) (w 0xa42cc8b630bd6 0x14c402682d3069a 0x1dfc55680d10376 0x219c05e84fd014a)) (q (w 0x1c44f1808b000e 0x96c286800100c6 0x2012014c059003e 0x19c1e180291696) (w 0x53401740298012 0x19d433c863511be 0xbc0418336805f 0x9944f1830b00fa))))) (q (q (q (q (w 0x2ec2026c08902be 0xcdc35e82210cda 0x1b40178011005a 0x297c03e826f04ea) (w 0x18c00f830b15d2 0x1294145401183b6 0x444f1887f14f6 0x18c0ed80a50ef6)) (q (w 0x218c435804d01e6 0x7c12d887d0002 0xf0c00480671002 0x33405440118052) (w 0x1c64116834d08b2 0x17140e084cd09a6 0x10d413283ef00ea 0x9440aa808902be))) (q (q (w 0xa643984029803e 0x440008029086a 0xb6004801f04a2 0x17c409f844f0265) (w 0x15b439e83ef009b 0xa4079827b086a 0x55400f8251005a 0x442b680090002)) (q (w 0xb621a80088053 0x166044815f00e9 0x5d41208069007d 0x57c02c81cf0876) (w 0xb4392403f8112 0xa72014c28f0052 0x18d446f8a7507da 0x19d433c889d1176)))) (q (q (q (w 0xc2c4ba8a5f0ce6 0x7c12d402d84f6 0x9241f6802e80cf 0xc2c19b86731176) (w 0x984443402f85ca 0x149411684cc80db 0x9fc63e81c9019a 0x1b43bf803f0e2a)) (q (w 0xb9409783ef09f2 0x1640e0860306f2 0x2242d484ad0ada 0xa400883c302be) (w 0x93c141403f8012 0x7440f980350d7a 0x31bc64d875f07de 0x15b425688770c06))) (q (q (w 0x9b43484035825e 0x247c2a184190322 0x105c017803f006a 0x1642d482e50876) (w 0x12b41e1808902be 0x4409780090002 0x1af411440358052 0x2e403182b30d1e)) (q (w 0x401a80f304f6 0xa4008856d0012 0x247c0178868806b 0x219c00f815f00b2) (w 0x134434402f8002 0xbc079827b005a 0x7b41f7886700ce 0x2400083c3006a)))))) (q (q (q (q (q (w 0xb600880290ada 0x134c4cd834d11ad 0x7042e287490d3e 0x16401680290022) (w 0x240af80890b52 0x55a017c02d100a 0x97c59a86db0822 0x9ec27c83ef19d6)) (q (w 0x43fd802f013a 0xb400880290012 0x201402680668053 0x1fec27c83ef0ada) (w 0xbc13d80090002 0xb401488070022 0x10d4219884a8013 0x46004801f052e))) (q (q (w 0x1cb401c84310e71 0x460aa80090022 0x212a014c43110f5 0x26a016c8430002) (w 0x76019801d0aae 0x212c0048b4b1099 0x45a017c0091092 0x374009800f07ee)) (q (w 0x22040b580890bfe 0x5f2009c02f0862 0x18ca019c30b01ee 0x35464b8aab02a2) (w 0xc2c09784311102 0xfe0738118806b 0x14b42ff814f0039 0x10c401a88651102)))) (q (q (q (w 0x7401d8882803b 0x4401780130862 0x2b400b801a8023 0xba008c0110027) (w 0x2e6200dc0110052 0x50c08282d70b46 0x6c00f8838803b 0x10c440140118022)) (q (w 0x44004801b8fee 0xb2008c011051a 0x9c421402984e2 0x44425800100b2) (w 0xa400840278012 0x1ce2013c009004e 0x9c21880298866 0xc2c0188010805b))) (q (q (w 0x262017c0270862 0x1a408c803d011e 0x2534120817916de 0x67c24984690382) (w 0x1d6c06783428063 0x1c4c019877d0062 0x1b0c1bd8a7503be 0x1bcc33d866d0c7a)) (q (w 0x2204185802f0df2 0x21bc2ea856d0786 0x4044328547005a 0xbe01384310022) (w 0xc604d817b0225 0xdac0d2821f01f9 0xce26a84ed09de 0xc612c81a50061))))) (q (q (w 0xc464a825d009d 0x10c444081fd0066 0xecc1aa80250ec2 0x9c2ea8089099a) (w 0x5b40f580110ada 0x2192012c02f098a 0x9c4008402f8862 0xbe013802f004a)) (q (w 0x42a018c1fb1101 0x62c04c80b502d2 0x2e6404781250b46 0x15b44a68171042a) (w 0x19c4930022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,15504023735),(3,1148557009375502551),(4,15369420897),(5,1121514516997365801),(6,57733181580107307199561768),(7,139103322218702),(8,15369420912),(9,214),(10,139104932773974),(11,2072663),(13,118209714585654),(14,594281042514388022798444650653),(15,87),(17,1139542661952815261),(18,8449577159742940700712),(19,1031447472185008183),(20,136354543099928),(21,4685981958111478136873),(22,8449577159742940700696),(23,8486533716430776426551),(24,2064480),(25,2832539044354816735926747596374500488149966993),(27,572019281995628575),(28,139102583455768),(31,86321663197318),(33,14362550358),(35,569520428081583985585034616873),(36,1026908136752160909),(37,42374213537564627163338301114913308713),(41,9408979025202163466426),(42,31435871699564557007749127),(44,136904567128104),(45,1062186709772407018214549348377),(46,1148554810285105371),(47,2039961),(51,2040022),(52,1080944184649654312),(53,31133049948863736691630088),(55,76171182108823138842624030),(57,631425893781194101271981383836),(59,38387564200849227957854239),(61,631416521322206814367288270989),(63,1044931881579380775),(64,463918594066292758),(66,8301967182756440096913),(67,17047404670),(68,15369281576),(70,9961593105315117785094),(73,631421964071191466391366787113),(75,8412679151501206798377),(77,12483674284),(78,4169428084749043441684),(81,100615917387801),(85,5699671567436432561671309776625672),(86,2064598),(89,62870636581021727692275848),(91,140204712927389),(93,9408807852129016660127),(95,118209782341785),(97,53174799185892145231804658441785647110),(100,1148536114761793689),(101,1139543211977056444),(105,136903559790678),(106,1139543212245655709),(109,12752183446),(112,10537312403),(115,10537312389),(117,12617965701),(119,4169459613798484131888),(122,9408979025201826889768),(127,11611185192),(129,711652309847171095),(130,12617924772),(133,12617924756),(134,69825498677279),(135,1148549861341847756),(137,103366039732372),(140,9798992004),(141,968374535332282392),(143,1080982120351064196),(144,968374535333134468),(145,77380661420850671200747726),(148,118209782013992),(149,1148557008570163359),(150,139104932995112),(156,1261038134314082312),(160,999917328065290387),(162,123160135065756),(163,136904231796832),(167,1153060609002873019),(169,9445872513900143394990),(170,2064408),(172,76775681921134053354217512),(173,1720444883153936415),(175,136904835899432),(178,1499315),(181,132506789388328),(183,1121528263039909912),(187,11074052136),(191,1026874047126118425),(193,70124671231164953828556840),(194,100617059360808),(195,16913473560),(196,463918594066292761),(198,125906363514920),(213,140204444622888),(217,125906699345960),(218,2031703),(220,160531650748420),(221,15369347237),(222,15369281669),(223,15034138720),(224,16980091037),(225,16980091053),(226,58488323989294119220649868754719965215),(227,1153060609606779037),(229,12617965732),(230,100615985479828),(231,12685000861),(234,980554900497293909560847351874),(235,572010481741717521),(236,139103657705574),(238,5192893616968319584908098972024982),(240,12282265748),(241,3579091732647842619412),(243,1035923583015108649),(244,1080961229026328617),(248,2031830),(249,16980091054),(253,16913473632),(255,1441214006856851487),(256,139650258878612),(258,257522660298858163390787141640),(260,13577312604388730921039),(261,3481897),(262,4685689184548448026632),(263,12282355862),(264,103364026212392),(266,123709689569425),(269,125906027970693),(272,3910984495092619116572),(279,140200551833772),(282,118210252169369),(283,1477237858892357702),(285,139654957023358),(286,1035911484763086872),(287,8191322758109539328135),(289,1261038133911388167),(290,1139536611752910996),(291,140204713124023),(296,14362001432),(299,105015642783903),(301,16711860310),(304,11843287130212776796185),(307,572019281592918047),(308,279249567927705620),(309,1080987620459790493),(312,572019281995685929),(320,279253415547314196),(322,626473226191728011716364329117),(326,14362787894),(328,7932924208294994952351),(330,125906363719837),(335,125906028044421),(339,139100503122073),(340,12282282134),(346,16979828883),(349,175930383654953),(351,12282151060),(363,131951932645510),(365,1445685719506083865),(372,175924880678941),(384,4169459613798484131857),(385,1783483730783207455),(390,7181353014),(416,3911115110478472429574),(445,1441221707330674705),(479,4685981958108994789424),(481,1491011),(490,490934144717930540),(510,633902377990552182424838856854),(514,1148557008301646014),(549,1148538315932745878),(622,4685968447862754230310),(673,138548934877277),(691,1080995317645164718),(699,77078356174462170833584300),(732,4169180355983011160084),(774,1787965337157812228),(786,3318025),(789,3514641),(794,3449113),(795,2629913),(797,3514649),(798,3547417),(800,3547421),(804,4422080338314117699579800034803847),(805,3252517),(816,1819512527466643500),(829,3547457),(831,14647975838707683155993),(863,85772108734599),(878,3481969),(956,1261021641035636744),(972,140204444549345),(981,1148557009912176828),(992,210015244632123),(1031,175930383761439),(1037,77380661434346623051677854),(1091,175925887426591),(1117,3383679),(1130,3416405),(1135,3514721),(1167,140204713124072),(1172,572019281995743280),(1180,2629929),(1186,175930383663135),(1187,3449161),(1203,227052842434582),(1213,9408965508355497320607),(1225,10920940892388331929625),(1229,193521630584924),(1237,3514697),(1243,77077212197062438848536726),(1246,12101573076290661195793),(1264,141304358969456),(1265,141303955308656),(1268,1117010917370028164),(1283,9445872513900143747260),(1287,12101573076290526912520),(1301,1153061709319749822),(1317,1130533264211607716),(1327,69825498669118),(1332,175929444237353),(1337,572010485298987070),(1361,1135025315879510148),(1364,153934379556869),(1365,153934379556884),(1384,7932955736241568268447),(1385,175925082054687),(1396,3837202016899514548232),(1398,53198639737299335484866695),(1401,572017632325533727),(1434,34156213156237184021954608),(1440,140754200436965),(1445,139104932995301),(1460,1531277204183556121),(1485,9335137994716412084412),(1499,131957436235919),(1539,968374537145335961),(1543,1008928926910218396),(1544,13691822229),(1555,10920940892388331913241),(1580,9445872513899338105005),(1611,136349912072213),(1619,711654513232298005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751466 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xdea01ac0f70419 0x6dc3898c271272 0x70400e81990066 0xd43be849309fe) (w 0x9ec2b685d500c6 0x9c00080250022 0x7464b8268803b 0x9ec016812f0062)) (q (w 0x401280090616 0x1de200ec011005e 0x9b403f402581e2 0xb6069883a804f) (w 0x1372017c01d03e1 0x13e41df830b004e 0xb9400f802d0a8e 0x224017815f00b2))) (q (q (w 0x762013c01d0022 0xbc00080ad04e2 0x76008801d004e 0x20ec00480291095) (w 0x220c05b8030804f 0xa6004801d1096 0x4ac17f82810ef9 0x2401885f51456)) (q (w 0x4bc00e8c971106 0x220c24880270052 0x74004884b1076 0x247c4264027836a) (w 0x9c0af8009109e 0x1e640434029803a 0x9c0af80290862 0xfcc0354029803a)))) (q (q (q (w 0xb6c0ff402d80c2 0x7fc31b8138805f 0xce21a80268063 0x210c0ed802f0021) (w 0x1cb401480270002 0x1e201ac0090066 0xd3c3138629011a 0x283c30680a106ba)) (q (w 0x2aa41f989bd013e 0x18c13d84fb0e16 0x14c426403b8e5a 0x3ec01d8197136e) (w 0x18ac0ae83c301da 0xd43b884a51356 0x18ec012801d109e 0x76c27d89930cae))) (q (q (w 0x9ec01380011086 0xcc39680630022 0x19444b380290012 0x210c27d81db1326) (w 0xcc39680270002 0xa4008800904f6 0x94039884c804b 0x129401380110ada)) (q (w 0x7442780350ee2 0x9601384310012 0x9c00e84370e79 0xce0048025037e) (w 0x2c417f80510409 0x9ac03d8095010a 0xd60cf849903b6 0x14ec1d88a4b0245))))) (q (q (q (q (w 0x6ec01a846f071e 0x67c10a83fd0986 0x126413d802d0df6 0x8f404080ed0206) (w 0x17421b87310072 0x6fc12880330bf2 0xa4008856d0012 0xb601280270002)) (q (w 0x940138009028d 0x2411d81fa8067 0x760128027003a 0x76c01781890edd) (w 0x1dd40318030805f 0x4ac0fd402f805e 0xb40128009005e 0x40148033003a))) (q (q (w 0x6c008c011004e 0x9ec01b40098012 0x44004828c8037 0x60c0b587368013) (w 0x61400f8251180e 0x2240b2815503e6 0x60a008c0090366 0x22040b581f3030a)) (q (w 0x6cc044816510f6 0x434051401d8012 0x26c16a80db024e 0x21f442681590a86) (w 0x278c0c281f3039e 0x57c2d4818313c2 0x140b2801d0862 0x4400481b30112)))) (q (q (q (w 0x38408c40118026 0x240c68165053e 0x27a4010800c803b 0x7cc0c2820f058e) (w 0x6cc04481651102 0x822006c009031a 0xd341a084d30a4a 0x58c5b4814b0292)) (q (w 0x1adc32088d50dba 0x266c02a86bd0d66 0x1bc22c83ef09f2 0x61c0fd88670eba) (w 0x63406682e5000a 0x741588417061a 0x7cc30185d50252 0x5940448183030a))) (q (q (w 0x340af85a90366 0x46008856d0012 0x4c00884310019 0x8d417f8928801b) (w 0x46006827b0012 0x59410d811f057d 0x6ec0e540138012 0x4343be401d83e6)) (q (w 0x11640e581bb04ae 0x8d405f875b03e6 0x864258009054e 0x18d446f867f03a9) (w 0x2bcc33a86790a9a 0xc4452f8483128a 0x3341228290804b 0x594574826903a6)))))) (q (q (q (q (q (w 0x1443284fd00c6 0x1102013c00d0012 0x220a010c8810042 0x1e43d8881000e) (w 0x95c02340298042 0x166c1fb81dc805b 0x17fc5cd8a07001e 0xc442ed400f8a5a)) (q (w 0x1c4c20085930a8a 0x14b42ff826d04f2 0x325c55586331176 0x34219873901aa) (w 0xc66088a4a805f 0x6dc0658a070226 0xbc1998c2705ca 0x14b42ff81650622))) (q (q (w 0x82c002886509fa 0x2aac31d86790c72 0x10cc39c80d5192e 0xb2017c00d0012) (w 0x3c38981c3033e 0x34002826d04f2 0xc2007c009024e 0x70c12281530196)) (q (w 0x74c0db82910446 0x1df40078993184e 0x13f431c820b005e 0x325c0a787391556) (w 0x3542ff852d0866 0x59443d88651102 0x340148009000a 0x325c2dc4007800e)))) (q (q (q (w 0x2b4402381d30332 0x6c3be802705fe 0x220401080110e72 0x24002816510ca) (w 0x3e006800704f6 0x2405f801d0191 0xba435e81c48023 0x4d43ad863d08b2)) (q (w 0x6f408980cd01ce 0x15b40b280ed023e 0x9ec19d82d115a6 0x16c33c8a6905ca) (w 0xac420b830d1046 0x4439c80070012 0x34440800f1106 0x6e43258302803b))) (q (q (w 0x81c10180570472 0xbfc00e82cf03a6 0x19e432b833b14d2 0x105c186816500b6) (w 0x13ec411827b0562 0x34004800510ca 0x220c0088739000e 0xa1200ec881001e)) (q (w 0x1922010c00902ce 0x3a40d3824503d2 0x1041c783d10042 0x64c0f385670006) (w 0x2edc131844b0282 0x1294049897b0096 0x1df409383230176 0x140b2884b003a))))) (q (q (q (q (w 0x1c2b68009001a 0x3c44180110b56 0x7cc62c40039102 0x17d42028321045e) (w 0x220444185ab0006 0x5ba001c009001e 0x1e00181551696 0x1c6c35f829504ad)) (q (w 0x83c0f384350012 0x46c06d82bf0552 0x2cc1f081e2801f 0x33415480450082) (w 0x42c551811901d2 0x203c38a82e501d6 0x9413081d704da 0x209c43381fb0906))) (q (q (w 0x5945a08b4b13c6 0xac420b830d000a 0x4bc00180090016 0x882005c00d000e) (w 0x2ac13a88bb02b6 0xaec40789450c66 0x18c130887f0276 0x21240098247019a)) (q (w 0x2c40f886310fa 0xac420b830d000a 0x3400380030012 0x79c14a86be8017) (w 0x36c154820f04ae 0x340028127039a 0x2c05180118012 0x10c40048007025e)))) (q (q (q (w 0x10d439e40078006 0x2e0018009048e 0xac39882a70ea9 0x24003800d000a) (w 0x7422c8a72803b 0x1cb200ec3110906 0xc005801d086a 0x99c003400b82aa)) (q (w 0x274434401d801a 0x4c0668005003a 0x3400480070ada 0x210c00d884e803b) (w 0x1c0048005003a 0x219a00dc00b001a 0x3400281fb013a 0x1c2b68013019a))) (q (q (w 0x6c12380090006 0x2e00480030016 0xc002800f0019 0x1dd2007c00b0012) (w 0x4bc0088771013a 0x34002800b001e 0x1c2b68013019a 0xe00184310012)) (q (w 0x7c001825b1076 0x462002c8590007 0xfa003c2d70422 0x5dc090400981c2) (w 0x4a400481e10402 0x2e001885a8013 0x124034819715d9 0x3bc3b9870d04da))))))) (q (q (q (q (w 0x1c18580770602 0xad400481c10ff2 0x214427c85470baa 0x4b442b83ef0002) (w 0x6403240098006 0x2da41c4841506c6 0x19841a782370c4a 0x1b743e0857307aa)) (q (w 0x1adc46a88bb128e 0x9dc35986b10d6a 0x2cd425c827f04e6 0xfbc004875308b2) (w 0x214442b854709f2 0xc096800110a6 0x2104002800b002a 0x5fc39740018006))) (q (q (w 0x421a80030013 0x360018841000a 0x340218097105d 0x19a000c0030002) (w 0x60028001082e 0x4418843110b1 0xc42d80170006 0x3612180c28003)) (q (w 0x3e001800110b9 0x1eac0a28c0f0245 0x462f885ab0b9e 0x12009c4350009) (w 0xc397401580be 0x168c11f4015802a 0x3fc087881b020a 0x1eac0038023044e)))) (q (q (q (w 0x70415a81c70aee 0x142f885ab0356 0x6ac42b40078006 0x5e0018005001e) (w 0x214c39f8ca70019 0x1af433d863d110e 0x11c4252824f096e 0x4403982e503e6)) (q (w 0x5c1f7800b000e 0x54256812f0786 0x1400781ab00ce 0x1e00187f90006) (w 0x7ec21880f5109d 0x4003800500ce 0x3c123800a8003 0x22000c0050002))) (w 0x21040018001082e 0x1421880130006 0x500ce 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h16 h28 h32 h36 h42 h44 h58 h64 h92 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751466 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4061,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),Z2057,Z3307⟩,⟨⟨Z289,(R (R Z4165 u60 60) u62 62),Z289,Z289⟩,Z1214,Z2391,Z3645⟩,⟨Z528,(R u32 Z1554 32),Z2674,Z3899⟩,⟨(R Z749 u16 16),(R (R u36 Z1839 36) u44 44),Z2887,Z3980⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨(R Z379 u16 16),Z1319,Z2425,Z3715⟩,⟨Z554,Z1597,(R u101 (R u85 Z2745 85) 101),Z3922⟩,⟨Z814,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4133 u50 50),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3458⟩,⟨(R u65 Z437 65),Z1378,(R u108 Z2480 108),Z3786⟩,⟨(R u108 Z600 108),(R u37 (R u1 Z1666 1) 37),Z2803,Z3941⟩,⟨Z923,(R u37 Z1961 37),Z3193,Z4021⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4149,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1167 85),Z2359,Z3524⟩,⟨Z491,(R u85 Z1493 85),(R Z2619 u59 59),Z3831⟩,⟨Z688,(R u36 Z1774 36),Z2850,Z3961⟩,⟨Z959,Z2011,Z3245,(R (R Z4042 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),(R u121 Z2102 121),Z3318⟩,⟨(R Z298 u69 69),Z1221,Z2401,Z3654⟩,⟨Z538,(R u32 Z1559 32),Z2680,Z3908⟩,⟨Z771,(R (R u36 Z1844 36) u44 44),Z2902,(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4100 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1065 85),(R u108 Z2203 108),Z3385⟩,⟨Z389,(R (R Z1337 u92 92) u122 122),Z2429,Z3722⟩,⟨Z558,(R Z1601 u96 96),(R (R Z2775 u50 50) u62 62),Z3927⟩,⟨Z830,(R u101 Z1932 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u101 Z2317 101),Z3489⟩,⟨(R u65 Z450 65),(R (R Z1390 u92 92) u123 123),Z2580,Z3792⟩,⟨Z619,(R u101 (R u65 Z1703 65) 101),Z2812,Z3945⟩,⟨Z928,(R u37 Z1971 37),Z3204,Z4027⟩⟩,⟨⟨⟨Z173,Z4153,Z173,Z173⟩,(R u85 Z1171 85),Z2371,Z3577⟩,⟨(R Z507 u106 106),(R u32 Z1514 32),Z2636,Z3866⟩,⟨Z702,Z1791,Z2856,Z3965⟩,⟨Z969,(R u36 Z2022 36),(R Z3259 u123 123),(R Z4046 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4087 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1031,(R u42 Z2135 42),Z3323⟩,⟨Z333,(R Z1233 u96 96),Z2414,Z3663⟩,⟨Z543,(R u32 Z1563 32),Z2688,Z3914⟩,⟨Z775,(R u101 Z1890 101),Z2908,Z3991⟩⟩,⟨⟨⟨Z88,(R Z4125 u50 50),Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u108 Z2255 108),Z3427⟩,⟨Z401,Z1341,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨Z567,(R u32 Z1608 32),Z2792,Z3933⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),(R u121 Z3143 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4141 u50 50),Z141,Z141⟩,(R u21 Z1131 21),(R u42 Z2330 42),Z3508⟩,⟨(R u42 Z463 42),(R u21 Z1449 21),(R Z2592 u122 122),Z3820⟩,⟨Z647,(R u42 (R u36 Z1727 36) 42),Z2832,Z3952⟩,⟨Z934,(R u101 Z1987 101),(R Z3209 u122 122),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z181,(R Z4157 u60 60),Z181,Z181⟩,Z1189,Z2382,Z3613⟩,⟨Z515,Z1536,(R Z2644 u123 123),Z3881⟩,⟨Z719,Z1811,Z2866,Z3972⟩,⟨Z980,(R u36 Z2029 36),Z3291,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u92 92),Z2188,Z3331⟩,⟨Z344,(R u121 Z1274 121),Z2418,Z3672⟩,⟨Z547,Z1591,(R u37 (R u21 Z2710 21) 37),Z3918⟩,⟨Z807,(R u101 Z1895 101),(R u121 Z2939 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3436⟩,⟨Z405,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2797,(R Z3937 u60 60)⟩,⟨(R (R Z908 u26 26) u50 50),(R u101 Z1940 101),Z3186,Z4016⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4145 u50 50) u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1157 85),(R u42 Z2342 42),Z3515⟩,⟨(R u42 Z474 42),(R u85 Z1484 85),Z2613,Z3826⟩,⟨(R Z669 u69 69),Z1765,Z2840,Z3957⟩,⟨Z944,(R u101 Z1997 101),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4036 u26 26)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4161,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1199 32),Z2387,Z3618⟩,⟨Z519,Z1546,(R u36 Z2653 36),Z3886⟩,⟨Z723,(R u36 Z1825 36),(R Z2883 u64 64),Z3976⟩,⟨Z985,Z2046,Z3296,(R Z4057 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1011 u28 28),(R Z2058 u100 100),(R Z3314 u96 96)⟩,⟨⟨Z290,(R Z4166 u60 60),Z290,Z290⟩,Z1215,Z2392,Z3651⟩,⟨Z531,(R u32 Z1556 32),Z2675,Z3900⟩,⟨Z753,(R (R u36 Z1840 36) u44 44),Z2894,Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4097 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u108 Z2197 108),Z3341⟩,⟨Z383,Z1320,Z2426,Z3716⟩,⟨Z555,Z1598,(R u101 (R u85 Z2746 85) 101),(R Z3923 u26 26)⟩,⟨Z816,Z1905,(R u121 Z2944 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z2304 101),Z3460⟩,⟨(R u65 Z441 65),Z1381,Z2485,Z3787⟩,⟨(R u108 Z606 108),(R u37 (R u1 Z1672 1) 37),Z2804,Z3942⟩,⟨Z924,(R u37 Z1962 37),Z3198,Z4024⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4150,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1168 85),Z2365,Z3525⟩,⟨Z497,Z1496,Z2630,Z3832⟩,⟨(R Z694 u16 16),(R u36 Z1775 36),Z2851,Z3962⟩,⟨Z962,(R u36 Z2016 36),Z3246,(R Z4043 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u121 Z2106 121),Z3319⟩,⟨Z300,Z1224,Z2408,Z3656⟩,⟨Z539,(R u32 Z1560 32),Z2682,Z3909⟩,⟨Z772,(R u37 Z1873 37),Z2903,Z3985⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u108 Z2205 108),Z3397⟩,⟨Z392,(R (R Z1338 u92 92) u122 122),Z2432,Z3724⟩,⟨Z559,(R Z1602 u96 96),(R (R Z2778 u50 50) u62 62),Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1933 101),(R u121 Z3132 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4138 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u101 Z2320 101),Z3491⟩,⟨Z455,(R (R Z1391 u92 92) u123 123),(R Z2588 u122 122),Z3810⟩,⟨Z622,(R u101 (R u65 Z1704 65) 101),Z2814,Z3947⟩,⟨Z929,(R u37 Z1972 37),(R Z3205 u122 122),Z4028⟩⟩,⟨⟨⟨Z175,Z4154,Z175,Z175⟩,Z1180,Z2375,Z3578⟩,⟨(R Z511 u106 106),(R (R Z1525 u26 26) u62 62),Z2639,Z3868⟩,⟨Z708,Z1808,Z2858,Z3967⟩,⟨Z970,(R u36 Z2023 36),(R Z3260 u123 123),(R (R Z4047 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4088 u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1036 u92 92),(R u58 (R u42 Z2136 42) 58),Z3325⟩,⟨Z334,(R u121 Z1265 121),Z2415,Z3665⟩,⟨Z544,Z1566,Z2691,(R Z3915 u60 60)⟩,⟨Z776,(R u101 Z1891 101),Z2909,Z3992⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4126,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u108 Z2256 108),Z3432⟩,⟨Z402,Z1358,(R (R Z2457 u16 16) u44 44),Z3759⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2793,Z3934⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1937 101),(R u121 Z3144 121),(R Z4013 u62 62)⟩⟩,⟨⟨⟨Z149,(R Z4142 u50 50),Z149,Z149⟩,(R u21 Z1133 21),Z2333,Z3510⟩,⟨(R u42 Z466 42),(R u21 Z1455 21),(R Z2593 u122 122),Z3823⟩,⟨Z648,Z1757,Z2837,(R Z3953 u50 50)⟩,⟨Z936,(R u101 Z1988 101),(R Z3210 u122 122),(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z184,(R Z4158 u62 62),Z184,Z184⟩,(R u32 Z1191 32),Z2383,Z3614⟩,⟨Z516,Z1543,(R Z2645 u123 123),Z3883⟩,⟨Z720,(R Z1812 u100 100),(R Z2880 u64 64),(R Z3973 u50 50)⟩,⟨Z981,(R u36 Z2030 36),Z3292,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u92 92),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3333⟩,⟨(R Z349 u69 69),(R u121 Z1277 121),Z2420,Z3680⟩,⟨Z548,Z1592,(R u37 (R u21 Z2716 21) 37),Z3919⟩,⟨Z808,(R u101 Z1896 101),(R u121 Z2940 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4130 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3437⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u108 Z2462 108),Z3763⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2798,(R Z3938 u62 62)⟩,⟨Z920,(R u101 Z1941 101),Z3187,(R Z4017 u26 26)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4146 u50 50) u62 62),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1158 85),Z2344,Z3517⟩,⟨(R u42 Z477 42),(R u85 Z1487 85),(R (R Z2615 u49 49) u59 59),Z3828⟩,⟨(R Z670 u69 69),(R u36 Z1770 36),Z2841,(R Z3958 u60 60)⟩,⟨Z945,(R u101 Z1998 101),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4037 u26 26)⟩⟩,⟨⟨⟨Z284,(R Z4162 u60 60),Z284,Z284⟩,(R u32 Z1200 32),Z2388,Z3619⟩,⟨Z520,(R Z1547 u96 96),Z2654,Z3895⟩,⟨Z724,(R u36 Z1830 36),(R Z2884 u64 64),Z3977⟩,⟨Z988,Z2047,Z3301,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4063 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),(R Z2059 u100 100),(R Z3315 u96 96)⟩,⟨⟨Z293,(R Z4167 u62 62),Z293,Z293⟩,Z1218,Z2394,Z3652⟩,⟨Z532,(R u32 Z1557 32),Z2677,(R Z3901 u26 26)⟩,⟨Z764,(R (R u36 Z1842 36) u44 44),Z2896,Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4098 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R u108 Z2198 108),Z3357⟩,⟨Z384,Z1331,Z2427,Z3719⟩,⟨Z556,Z1599,Z2753,Z3924⟩,⟨(R Z826 u96 96),(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z2307 101),Z3467⟩,⟨(R u65 Z447 65),Z1384,(R u121 Z2516 121),Z3789⟩,⟨(R Z612 u92 92),(R u101 (R u65 Z1692 65) 101),Z2806,Z3943⟩,⟨Z925,(R u37 Z1969 37),Z3199,Z4025⟩⟩,⟨⟨⟨Z162,(R Z4151 u60 60),Z162,Z162⟩,(R u85 Z1169 85),Z2369,Z3572⟩,⟨Z499,Z1500,Z2632,Z3854⟩,⟨Z698,Z1782,Z2852,Z3963⟩,⟨Z967,(R u36 Z2017 36),Z3253,(R Z4044 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R u121 Z2109 121),Z3321⟩,⟨(R Z326 u5 5),(R Z1230 u96 96),Z2411,Z3658⟩,⟨Z541,(R u32 Z1561 32),Z2684,(R Z3910 u50 50)⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),Z2906,Z3986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),Z2214,Z3412⟩,⟨Z395,(R Z1339 u122 122),Z2435,Z3752⟩,⟨Z560,(R Z1603 u96 96),Z2790,Z3931⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),(R u121 Z3137 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4139 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,Z2325,Z3505⟩,⟨Z459,(R (R Z1392 u92 92) u123 123),(R Z2589 u122 122),Z3816⟩,⟨(R Z644 u5 5),Z1712,Z2823,Z3948⟩,⟨Z930,Z1983,(R Z3206 u122 122),Z4029⟩⟩,⟨⟨⟨Z178,Z4155,Z178,Z178⟩,Z1182,(R Z2377 u106 106),Z3579⟩,⟨Z512,Z1532,(R Z2641 u123 123),Z3875⟩,⟨Z715,Z1809,Z2859,Z3968⟩,⟨Z971,Z2025,(R Z3262 u123 123),(R (R Z4048 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4089,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1037 u92 92),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3327⟩,⟨Z335,(R u121 Z1268 121),Z2416,Z3668⟩,⟨Z545,Z1569,(R Z2696 u100 100),(R Z3916 u62 62)⟩,⟨Z804,(R u101 Z1892 101),Z2910,Z3997⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4127,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u108 Z2259 108),Z3433⟩,⟨Z403,(R (R Z1362 u25 25) u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2794,Z3935⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1938 101),(R u121 Z3150 121),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4143 u50 50),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1142 21),(R u42 Z2336 42),Z3512⟩,⟨Z470,(R u85 Z1475 85),Z2594,Z3824⟩,⟨Z651,(R (R Z1760 u100 100) u106 106),Z2838,Z3954⟩,⟨Z941,(R u101 Z1995 101),Z3211,Z4033⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4159 u62 62),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u32 Z1193 32),Z2385,Z3616⟩,⟨Z517,Z1544,(R Z2646 u123 123),Z3884⟩,⟨Z721,(R Z1813 u100 100),(R Z2881 u64 64),Z3974⟩,⟨Z982,Z2031,Z3293,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u92 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3335⟩,⟨(R Z352 u69 69),(R u121 Z1280 121),Z2421,Z3707⟩,⟨Z550,Z1595,(R u101 (R u85 Z2736 85) 101),Z3920⟩,⟨Z810,(R u101 Z1898 101),(R u121 Z2941 121),(R Z4001 u50 50)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4131 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R u108 (R Z2272 u106 106) 108),Z3439⟩,⟨(R u1 Z417 1),(R (R Z1366 u28 28) u59 59),(R u108 Z2467 108),Z3764⟩,⟨(R u108 Z595 108),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2799,Z3939⟩,⟨Z921,Z1957,Z3188,Z4018⟩⟩,⟨⟨⟨Z158,(R Z4147 u50 50),Z158,Z158⟩,(R u85 Z1159 85),(R u42 Z2347 42),Z3521⟩,⟨(R Z480 u26 26),(R u85 Z1488 85),(R (R Z2616 u49 49) u59 59),Z3829⟩,⟨Z671,(R u36 Z1771 36),Z2842,(R Z3959 u62 62)⟩,⟨Z946,(R u101 Z2000 101),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4040 u26 26)⟩⟩,⟨⟨⟨Z287,(R Z4163 u62 62),Z287,Z287⟩,Z1201,Z2389,Z3620⟩,⟨Z521,(R Z1550 u96 96),(R u36 Z2657 36),Z3896⟩,⟨Z743,(R u36 Z1831 36),(R Z2885 u64 64),(R Z3978 u60 60)⟩,⟨Z989,Z2051,Z3302,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1014 u28 28),(R Z2062 u100 100),Z3317⟩,⟨(R Z296 u69 69),Z1220,Z2399,Z3653⟩,⟨Z533,(R u32 Z1558 32),Z2678,Z3905⟩,⟨Z767,(R (R u36 Z1843 36) u44 44),Z2900,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4099 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u108 Z2201 108),Z3375⟩,⟨Z387,(R (R Z1336 u92 92) u122 122),Z2428,Z3721⟩,⟨Z557,(R Z1600 u96 96),Z2769,Z3926⟩,⟨(R Z829 u96 96),Z1931,(R u108 Z3095 108),Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z2313 101),Z3488⟩,⟨(R u65 Z449 65),(R (R Z1389 u92 92) u123 123),Z2537,Z3791⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),Z2811,(R Z3944 u26 26)⟩,⟨Z927,(R u37 Z1970 37),Z3200,(R Z4026 u50 50)⟩⟩,⟨⟨⟨Z172,(R Z4152 u62 62),Z172,Z172⟩,(R u85 Z1170 85),Z2370,Z3575⟩,⟨Z502,(R u32 Z1503 32),Z2633,Z3861⟩,⟨Z701,Z1785,Z2855,(R Z3964 u26 26)⟩,⟨Z968,Z2019,(R Z3258 u123 123),(R Z4045 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,(R Z2112 u106 106),Z3322⟩,⟨Z331,(R Z1232 u96 96),Z2412,Z3660⟩,⟨Z542,(R u32 Z1562 32),Z2686,Z3911⟩,⟨Z774,(R u101 Z1889 101),Z2907,Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R Z2222 u123 123),Z3424⟩,⟨Z400,(R (R Z1340 u92 92) u122 122),Z2437,Z3756⟩,⟨Z565,(R Z1604 u96 96),Z2791,(R Z3932 u50 50)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1935 101),(R u121 Z3138 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,Z1129,Z2329,Z3506⟩,⟨Z460,(R Z1393 u123 123),(R Z2591 u122 122),Z3817⟩,⟨Z645,(R u42 (R u36 Z1723 36) 42),Z2829,Z3951⟩,⟨Z932,(R u101 Z1985 101),(R Z3207 u122 122),Z4030⟩⟩,⟨⟨⟨Z179,(R Z4156 u60 60),Z179,Z179⟩,(R u32 Z1187 32),(R Z2380 u106 106),Z3602⟩,⟨Z513,Z1533,(R Z2642 u123 123),Z3880⟩,⟨Z717,Z1810,Z2863,Z3971⟩,⟨Z972,(R u36 Z2028 36),(R Z3263 u123 123),(R Z4049 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,Z1038,Z2170,Z3328⟩,⟨Z343,(R u121 Z1271 121),Z2417,Z3670⟩,⟨Z546,Z1572,(R Z2698 u100 100),Z3917⟩,⟨Z805,(R u101 Z1894 101),Z2911,Z3998⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R u108 Z2268 108),Z3434⟩,⟨Z404,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3761⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2796,Z3936⟩,⟨Z883,(R u101 Z1939 101),Z3155,Z4015⟩⟩,⟨⟨⟨Z155,(R Z4144 u50 50),Z155,Z155⟩,(R u85 Z1156 85),(R u42 Z2340 42),Z3514⟩,⟨(R u42 Z472 42),(R u85 Z1482 85),Z2601,Z3825⟩,⟨(R Z666 u69 69),(R (R Z1762 u100 100) u106 106),Z2839,Z3955⟩,⟨Z943,(R u101 Z1996 101),Z3231,(R Z4034 u26 26)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4160,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u32 Z1197 32),Z2386,Z3617⟩,⟨Z518,Z1545,Z2647,Z3885⟩,⟨Z722,(R Z1814 u100 100),Z2882,Z3975⟩,⟨Z983,Z2045,Z3295,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4095,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1044 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3337⟩,⟨(R Z378 u16 16),Z1282,Z2424,Z3708⟩,⟨Z551,Z1596,(R u101 (R u85 Z2742 85) 101),Z3921⟩,⟨Z812,(R u101 Z1901 101),(R u121 Z2942 121),(R Z4002 u50 50)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3447⟩,⟨(R u65 Z434 65),(R (R Z1367 u25 25) u59 59),(R u108 Z2478 108),Z3784⟩,⟨(R u108 Z598 108),Z1659,Z2802,Z3940⟩,⟨Z922,(R u37 Z1959 37),Z3192,Z4020⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4148,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1166 85),Z2358,Z3522⟩,⟨Z488,(R u85 Z1490 85),(R (R Z2618 u49 49) u59 59),Z3830⟩,⟨Z677,(R u36 Z1773 36),Z2849,Z3960⟩,⟨Z956,Z2009,(R (R Z3236 u59 59) u64 64),(R Z4041 u26 26)⟩⟩,⟨⟨⟨Z288,Z4164,Z288,Z288⟩,(R u32 Z1202 32),Z2390,Z3644⟩,⟨Z522,Z1553,(R u36 Z2666 36),Z3897⟩,⟨(R Z747 u16 16),(R u36 Z1834 36),Z2886,(R Z3979 u62 62)⟩,⟨Z996,Z2052,Z3304,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
