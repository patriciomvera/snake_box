import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408159) (lf 286725) (lf 286725)) (node (lf 30239321546759) (lf 125357211287616) (lf 30239321546759) (lf 30239321546759)) (lf 141300197630113) (lf 107598678076773038304280612)) (node (node (lf 42333143965709) (lf 3211609) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906218125) (lf 138554572243056) (lf 15906218125) (lf 15906218125)) (lf 1925339) (lf 68727060930661)) (node (node (lf 118209782145171) (lf 9663963152) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 1728595) (lf 1007733)) (node (node (lf 35736342749213) (lf 15033172003) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 14832738461) (lf 1153061709118554334))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1597547) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1459208065340948484) (lf 108202919607636519910162470)) (node (node (lf 43432789811215) (lf 3375461) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 10404369013426366930962) (lf 86871887822876) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12617949362) (lf 5839151175) (lf 8389566565)) (node (node (lf 106113677910161) (lf 17046683683) (lf 106113677910161) (lf 106113677910161)) (lf 35738356211759) (lf 69825364418591) (lf 141304224751841))) (node (node (node (lf 4764803079) (lf 3522871) (lf 4764803079) (lf 4764803079)) (node (lf 792726454291169416) (lf 138552827412566) (lf 792726454291169416) (lf 792726454291169416)) (lf 14430101703) (lf 1621357445551800360)) (node (node (lf 6493974569610265067656) (lf 3285391) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 14966972615) (lf 132507192058031)) (node (node (lf 33537050976269) (lf 10603487262) (lf 33537050976269) (lf 33537050976269)) (lf 100617260679318) (lf 2818144) (lf 16980599003)) (node (node (lf 319523) (lf 139649252048936) (lf 319523) (lf 319523)) (lf 106115691372703) (lf 140202699514015) (lf 3187075))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430754) (lf 139653278580836) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 127557309087940) (lf 15638241449)) (node (node (lf 30238650327047) (lf 3375485) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 16174948559) (lf 62129722499121)) (node (node (lf 86441664369572614550798350) (lf 138549069316126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738221977629) (lf 53332555702301) (lf 141304224522429)) (node (node (lf 88255274378863047984037892) (lf 12214362166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 141302345490593) (lf 3260685)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 56628540137479) (lf 131954281152576) (lf 56628540137479) (lf 56628540137479)) (lf 9445602264933595480224) (lf 130307766132933)) (node (node (lf 95117487743109) (lf 3342681) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 139654889193596) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 68727060930605)) (node (node (lf 118209782145159) (lf 100065222246416) (lf 118209782145159) (lf 118209782145159)) (lf 12550856883) (lf 1794259) (lf 1007667)) (node (node (lf 53330676293663) (lf 15435874339) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 1826911) (lf 1148555359906676926))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 2031811) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1876165) (lf 128108608413863)) (node (node (lf 113809185431687) (lf 3539301) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 1695823) (lf 69826572574823)) (node (node (lf 120407194837147) (lf 98966515908636) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 5839052823) (lf 17181909224)) (node (node (lf 12953329821) (lf 105564391079976) (lf 12953329821) (lf 12953329821)) (lf 69823350956079) (lf 123710025162959) (lf 141304224555201))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 1044931881915941000) (lf 15033262176) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14430036103) (lf 128108608659625)) (node (node (lf 7674638256168252850312) (lf 3441009) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91880723694654925561987088) (lf 14966972559) (lf 140203773452495)) (node (node (lf 85837127663781805736280076) (lf 100066161770526) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8254906427) (lf 14832853203) (lf 2072701)) (node (node (lf 1368227) (lf 13087703092) (lf 1368227) (lf 1368227)) (lf 140200686117023) (lf 9371954918370892693662) (lf 3260675))) (node (node (node (lf 1188972292462395396) (lf 3244363) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7315267629) (lf 16644882534) (lf 7315267629) (lf 7315267629)) (lf 127557309087880) (lf 16712016041)) (node (node (lf 10256777031044682629126) (lf 3473789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 132504104607889) (lf 132505178595473) (lf 13577312605488242360368)) (node (node (lf 105014166282391) (lf 12080021539) (lf 105014166282391) (lf 105014166282391)) (lf 68723839311901) (lf 139103322218715) (lf 1153060609606779068)) (node (node (lf 99517145063557) (lf 125356540198966) (lf 99517145063557) (lf 99517145063557)) (lf 1441187619047702576) (lf 1153045214564942032) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 14362001475) (lf 96218610196615) (lf 96218610196615)) (lf 581699) (lf 1062977070778040484)) (node (node (lf 95118293049477) (lf 3490139) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 7315497029) (lf 139104396091621)) (node (node (lf 1310870) (lf 123154966773776) (lf 1310870) (lf 1310870)) (lf 33538661834773) (lf 14698569875) (lf 13651140117477859147826)) (node (node (lf 53330676293649) (lf 1335403) (lf 53330676293649) (lf 53330676293649)) (lf 139100905906333) (lf 53332690001999) (lf 141304359002305))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 17047249022) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 13758931077) (lf 1071984270166769830)) (node (node (lf 113811198828687) (lf 3457383) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 6375989319) (lf 69826572574767)) (node (node (lf 981886983818403986) (lf 117658213859356) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149973036711958) (lf 12617996332616565440534) (lf 2056315)) (node (node (lf 123708011454621) (lf 123156577386536) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705567) (lf 123710025097375) (lf 141303419248833))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 1433773) (lf 138553498501216) (lf 1433773) (lf 1433773)) (lf 127008023044231) (lf 16712016103)) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 62128917192783) (lf 9372026984762366017742)) (node (node (lf 990879889489084556) (lf 117658348077086) (lf 990879889489084556) (lf 990879889489084556)) (lf 1548349) (lf 14967070875) (lf 14020088513050675347516)) (node (node (lf 29140078370853) (lf 126455917625396) (lf 29140078370853) (lf 29140078370853)) (lf 105015642808479) (lf 53332690051105) (lf 3416479))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 12685025453) (lf 16108052592) (lf 12685025453) (lf 12685025453)) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (lf 8855301943827497320592) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 7010483411371519295630) (lf 12885426211) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570745373) (lf 139103053766813) (lf 69827243663423)) (node (node (lf 125906229436549) (lf 131953610063926) (lf 125906229436549) (lf 125906229436549)) (lf 1441187618913386528) (lf 1153045214564843680) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 15301640259) (lf 127004935774343) (lf 127004935774343)) (lf 1630403) (lf 57731273252903)) (node (node (lf 918828892453707908) (lf 3473761) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 14832771277) (lf 139104396091565)) (node (node (lf 1269787) (lf 131951059927056) (lf 1269787) (lf 1269787)) (lf 11363716796102272647188) (lf 1720516) (lf 1859795)) (node (node (lf 123705863954589) (lf 2031651) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 53332689936415) (lf 141304358904033))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331913224) (lf 14362173526) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56630687948871) (lf 57731273498665)) (node (node (lf 44531361882121) (lf 3178861) (lf 44531361882121) (lf 44531361882121)) (lf 26941055115281) (lf 14027448519) (lf 110621361578709332567638062)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (lf 105015642841255) (lf 118211594469526) (lf 8523833435)) (node (node (lf 123708011454609) (lf 15771959336) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405495) (lf 140202699612319) (lf 9482770506746634698944))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 1433763) (lf 15772450916) (lf 1433763) (lf 1433763)) (lf 15638077639) (lf 16175145189)) (node (node (lf 1243008891726479364) (lf 3252619) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 97318390276241) (lf 62128917192721) (lf 9372022478413690945710)) (node (node (lf 1302559) (lf 10604077086) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 68725987057755) (lf 14020088509751603462204)) (node (node (lf 55528088969221) (lf 16644472884) (lf 55528088969221) (lf 55528088969221)) (lf 7084410014100092207262) (lf 6510321697) (lf 3383707))) (node (node (node (lf 1122437) (lf 3424599) (lf 1122437) (lf 1122437)) (node (lf 11611185293) (lf 16913358972) (lf 11611185293) (lf 11611185293)) (lf 1925325) (lf 1958123)) (node (node (lf 14429642887) (lf 3506559) (lf 14429642887) (lf 14429642887)) (lf 3691421747) (lf 15101206673) (lf 8892402629997261095088)) (node (node (lf 8191210140627843072142) (lf 1335363) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103916399665309) (lf 139103322218701) (lf 1720444884026638398)) (node (node (lf 8412526040113556504708) (lf 12885450816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744801) (lf 8634112179769926238370) (lf 3391773))))) (node (node (node (node (node (lf 286727) (lf 3490079) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 126456722931776) (lf 56628540153895) (lf 56628540153895)) (lf 869299194305052832) (lf 107598382910851810972958756)) (node (node (lf 9887797121270329483268) (lf 3227993) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488437388) (lf 139654083887216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1053962173398220994) (lf 62129722662989)) (node (node (lf 100615985488007) (lf 10939924496) (lf 100615985488007) (lf 100615985488007)) (lf 12282405043) (lf 6107619411) (lf 958515)) (node (node (lf 53328528793629) (lf 15033720928) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472885) (lf 16980353181) (lf 1153061709118554302))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 16107044931) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1679557) (lf 13208337187768711561254)) (node (node (lf 43432789794823) (lf 3391845) (lf 43432789794823) (lf 43432789794823)) (lf 12819226767) (lf 14832738445) (lf 9298240007368015970476)) (node (node (lf 10404369013426501148690) (lf 10469269532) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148162724) (lf 5839151127) (lf 8389566517)) (node (node (lf 123705863954577) (lf 17046986878) (lf 123705863954577) (lf 123705863954577)) (lf 35738356211743) (lf 123710025195735) (lf 141304224751809))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 1044931881915957412) (lf 139652339056726) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15503843527) (lf 1621357445551783976)) (node (node (lf 7674566190327676371080) (lf 3342703) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 16040714439) (lf 140203907735759)) (node (node (lf 51129237020685) (lf 10940039198) (lf 51129237020685) (lf 51129237020685)) (lf 104465886920854) (lf 1794139) (lf 16980598971)) (node (node (lf 417827) (lf 100067638165556) (lf 417827) (lf 417827)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3195139))) (node (node (node (lf 22541129293831) (lf 3342663) (lf 22541129293831) (lf 22541129293831)) (node (lf 1417261) (lf 15435915366) (lf 1417261) (lf 1417261)) (lf 114362498449544) (lf 16712081641)) (node (node (lf 47830836371463) (lf 3391869) (lf 47830836371463) (lf 47830836371463)) (lf 106114751733905) (lf 14027448465) (lf 13577312605488510992464)) (node (node (lf 86441664369572614550765582) (lf 139648580960286) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311925) (lf 68725987057693) (lf 139104127525053)) (node (node (lf 99517413531813) (lf 13087719478) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 141302345474257) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 16644571200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1153027620231053472) (lf 130307766132901)) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 7315529805) (lf 68726792429645)) (node (node (lf 7896026205551422750854) (lf 105562780467216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388627) (lf 1728659) (lf 811091)) (node (node (lf 35736342732817) (lf 15436374118) (lf 35736342732817) (lf 35736342732817)) (lf 103915996946589) (lf 53332690034775) (lf 141304359002361))) (node (node (node (lf 9463472261) (lf 3375413) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 16912449603) (lf 1384489) (lf 1384489)) (lf 1613957) (lf 1071984270166999238)) (node (node (lf 96217938927759) (lf 3359079) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 5436465223) (lf 62129856897103)) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 52232641470535) (lf 2097401)) (node (node (lf 15100813469) (lf 11274838056) (lf 15100813469) (lf 15100813469)) (lf 69823350956063) (lf 140202833862871) (lf 141303956250849))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 385069) (lf 15772418144) (lf 385069) (lf 385069)) (lf 15503777927) (lf 136905372803303)) (node (node (lf 7674638256168252833928) (lf 3457393) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 16040714383) (lf 140203773452463)) (node (node (lf 121506840682637) (lf 105563719991326) (lf 121506840682637) (lf 121506840682637)) (lf 12819341499) (lf 16846135515) (lf 68727732019261)) (node (node (lf 1466531) (lf 117659824472116) (lf 1466531) (lf 1466531)) (lf 105015911309471) (lf 1843297) (lf 3293443))) (node (node (node (lf 9731907719) (lf 3293515) (lf 9731907719) (lf 9731907719)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 127557309071496) (lf 9150666052579048063144)) (node (node (lf 10671546515) (lf 3506557) (lf 10671546515) (lf 10671546515)) (lf 7084346957107568115856) (lf 15101206733) (lf 13577312604388730732592)) (node (node (lf 122608365609119) (lf 12080930868) (lf 122608365609119) (lf 122608365609119)) (lf 33538661785629) (lf 123709890977949) (lf 1139548160517701820)) (node (node (lf 125906229469349) (lf 126456051843126) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047702560) (lf 1013431976714698912) (lf 3457297)))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 14362894422) (lf 127005338443943) (lf 127005338443943)) (lf 680003) (lf 1044961022799544484)) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (lf 7449468943) (lf 7315628109) (lf 132507057823949)) (node (node (lf 1228936) (lf 125353990062096) (lf 1228936) (lf 1228936)) (lf 11363464594523139899412) (lf 14832787653) (lf 2056419)) (node (node (lf 10805829789) (lf 1925283) (lf 10805829789) (lf 10805829789)) (lf 9298023808194401697964) (lf 69825498701911) (lf 141304358969585))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 89464347790445215167578120) (lf 123159664394326) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125907840311429) (lf 1071983720075411622)) (node (node (lf 927837190414786694) (lf 3539303) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446959) (lf 7449731143) (lf 69826438291535)) (node (node (lf 981886983952621714) (lf 123155772080156) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396146124410372118) (lf 118211661586583) (lf 8523849851)) (node (node (lf 12953329809) (lf 125355600674856) (lf 12953329809) (lf 12953329809)) (lf 69823216672815) (lf 140202833862815) (lf 9482770506747171700960))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 1417379) (lf 139653010145376) (lf 1417379) (lf 1417379)) (lf 8486466157489704943750) (lf 136904835915945)) (node (node (lf 945853788618670227) (lf 3391859) (lf 945853788618670227) (lf 945853788618670227)) (lf 132504104607919) (lf 53331750412305) (lf 9372026984762366017710)) (node (node (lf 990895282853224602) (lf 123155906297886) (lf 990895282853224602) (lf 990895282853224602)) (lf 35738222026805) (lf 14698569883) (lf 14020088513050675216444)) (node (node (lf 55528357437477) (lf 12080472116) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 6510338129) (lf 3449251))) (node (node (node (lf 9731907717) (lf 3342673) (lf 9731907717) (lf 9731907717)) (node (lf 11879686285) (lf 2031723) (lf 11879686285) (lf 11879686285)) (lf 1695949) (lf 876643)) (node (node (lf 12282224791) (lf 3408255) (lf 12282224791) (lf 12282224791)) (lf 8855301943827497287824) (lf 123709085556881) (lf 141303419314353)) (node (node (lf 8191075032088930599054) (lf 12886237248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557187765) (lf 15101305037) (lf 1720444884832075870)) (node (node (lf 6641602578041397330052) (lf 16644489270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421873) (lf 1153045214430625952) (lf 3277079)))) (node (node (node (node (lf 873787397950718084) (lf 3506473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360903) (lf 15302418532) (lf 100617059360903) (lf 100617059360903)) (lf 1728707) (lf 56631493189671)) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 15906513101) (lf 132507057627309)) (node (node (lf 17044376608787) (lf 16644177936) (lf 17044376608787) (lf 17044376608787)) (lf 11363716799950764670996) (lf 14765670596) (lf 1859763)) (node (node (lf 10805829777) (lf 2031779) (lf 10805829777) (lf 10805829777)) (lf 35738356244535) (lf 69825498701855) (lf 141304358904001))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 15772336214) (lf 92919941079177) (lf 92919941079177)) (lf 56630687883271) (lf 62129454243881)) (node (node (lf 82209907429036952849072140) (lf 3162479) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695672361) (lf 14966989007) (lf 110621361574202983892762670)) (node (node (lf 51131384569883) (lf 16644276252) (lf 51131384569883) (lf 51131384569883)) (lf 105015642742935) (lf 122060220711062) (lf 8523833403)) (node (node (lf 8265006124671624773776) (lf 131952670539816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405471) (lf 140202699579599) (lf 9482770504547611443392))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 1532079) (lf 131956697071716) (lf 1532079) (lf 1532079)) (lf 15637995657) (lf 132506789388457)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 12396644407632502292496) (lf 1974385)) (node (node (lf 34636696870935) (lf 15771877406) (lf 34636696870935) (lf 34636696870935)) (lf 68723570860085) (lf 53332555816989) (lf 141304224768221)) (node (node (lf 55528894341157) (lf 138550545711156) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751548574) (lf 6510223393) (lf 3178761))) (node (node (node (lf 11342585993) (lf 3473751) (lf 11342585993) (lf 11342585993)) (node (lf 15906218149) (lf 17046683755) (lf 15906218149) (lf 15906218149)) (lf 1794255) (lf 1925347)) (node (node (lf 14429905047) (lf 3539327) (lf 14429905047) (lf 14429905047)) (lf 3959857203) (lf 16174948497) (lf 9445818464107209818288)) (node (node (lf 8191210140077751713934) (lf 1597603) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100906021045) (lf 123709890863261) (lf 14093884496544365527102)) (node (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 1876069) (lf 3490077))))) (node (node (node (node (node (lf 286739) (lf 3522847) (lf 286739) (lf 286739)) (node (lf 56627600613383) (lf 12885778496) (lf 56627600613383) (lf 56627600613383)) (lf 1153027620231151792) (lf 107598678058756990325784612)) (node (node (lf 9887797121271134789636) (lf 3277145) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1433647) (lf 16913465468) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 62129722662957)) (node (node (lf 118208171532423) (lf 92368640737296) (lf 118208171532423) (lf 118208171532423)) (lf 12550840499) (lf 6107586579) (lf 1007715)) (node (node (lf 35736342749201) (lf 15301640227) (lf 35736342749201) (lf 35736342749201)) (lf 106115557073053) (lf 139103053652125) (lf 1153061709118423230))) (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 16107724912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15369609413) (lf 13208364209916567142438)) (node (node (lf 9961593105863934074886) (lf 3424613) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 87421711769747) (lf 10940022812) (lf 87421711769747) (lf 87421711769747)) (lf 103366241173668) (lf 6376054855) (lf 7852564533)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956087) (lf 140202833862875) (lf 141304224686305))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 1044928033423917192) (lf 125359358771296) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13893165191) (lf 136904835916005)) (node (node (lf 7674638247921714299016) (lf 3375473) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 13893165199) (lf 140203907735727)) (node (node (lf 51131384569877) (lf 92369580261406) (lf 51131384569877) (lf 51131384569877)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 17114816731)) (node (node (lf 811043) (lf 105565196386356) (lf 811043) (lf 811043)) (lf 106115691307167) (lf 9371954918371161194654) (lf 3227907))) (node (node (node (lf 22541129293829) (lf 3162443) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288703013) (lf 15772467302) (lf 3288703013) (lf 3288703013)) (lf 1044949476048404616) (lf 136905372803241)) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 132506252353743) (lf 13577312605488510992432)) (node (node (lf 88521357615255) (lf 11274616867) (lf 88521357615255) (lf 88521357615255)) (lf 35738221912093) (lf 68725718491165) (lf 1153060609606910172)) (node (node (lf 95119098552453) (lf 117659958689846) (lf 95119098552453) (lf 95119098552453)) (lf 35738356260913) (lf 141302345474209) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 138551351017536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1153027620096835744) (lf 128108474179749)) (node (node (lf 112710479126669) (lf 3391835) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 5436448781) (lf 68726792429613)) (node (node (lf 10805764233) (lf 13087408144) (lf 10805764233) (lf 10805764233)) (lf 1482805) (lf 14698602707) (lf 811059)) (node (node (lf 53328528777233) (lf 876579) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971885) (lf 69825498701915) (lf 141304359002353))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 16913031292) (lf 26940786663461) (lf 26940786663461)) (lf 15369543813) (lf 1071984270166999206)) (node (node (lf 113810124972175) (lf 3408231) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 6376005711) (lf 62129856897071)) (node (node (lf 120407194820755) (lf 105563585773596) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579116744491030) (lf 47834326425623) (lf 2040040)) (node (node (lf 106113677893777) (lf 13087604776) (lf 106113677893777) (lf 106113677893777)) (lf 34638576148511) (lf 123710025162911) (lf 141303956250817))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 368675) (lf 131956428636256) (lf 368675) (lf 368675)) (lf 127008023109831) (lf 16175145191)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 121508719763613) (lf 10603749406) (lf 121508719763613) (lf 121508719763613)) (lf 12685107355) (lf 14832853147) (lf 68726792364093)) (node (node (lf 1859747) (lf 123157382692916) (lf 1859747) (lf 1859747)) (lf 140200551866551) (lf 6510338141) (lf 3326211))) (node (node (node (lf 9731907719) (lf 3342667) (lf 9731907719) (lf 9731907719)) (node (lf 7315365933) (lf 139653412798566) (lf 7315365933) (lf 7315365933)) (lf 745549) (lf 1925227)) (node (node (lf 12282159251) (lf 3539325) (lf 12282159251) (lf 12282159251)) (lf 8855301943827497320616) (lf 16174948557) (lf 132507192107185)) (node (node (lf 105014032031895) (lf 12214255651) (lf 105014032031895) (lf 105014032031895)) (lf 68723570810925) (lf 16980353243) (lf 1153060608667254972)) (node (node (lf 125906229502117) (lf 12214689846) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779502624) (lf 1153045214564941984) (lf 3490065)))) (node (node (node (node (lf 1597575) (lf 3408169) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 15033172035) (lf 100616656707719) (lf 100616656707719)) (lf 811075) (lf 1062975421309026468)) (node (node (lf 918820095555379332) (lf 3375457) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702695) (lf 7315496973) (lf 132507057823917)) (node (node (lf 10738647176) (lf 126453501706256) (lf 10738647176) (lf 10738647176)) (lf 11363716799950764785700) (lf 14765670596) (lf 2056403)) (node (node (lf 88521357631633) (lf 16107044899) (lf 88521357631633) (lf 88521357631633)) (lf 9298023808194401632412) (lf 53332690001951) (lf 141304358969569))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (node (lf 10920940888539839889416) (lf 125358687682646) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15369543813) (lf 1908841)) (node (node (lf 927837191354310790) (lf 3178857) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695688721) (lf 7449862223) (lf 69826438291503)) (node (node (lf 1286173) (lf 125354795368476) (lf 1286173) (lf 1286173)) (lf 1396149973036613654) (lf 122060220809414) (lf 8389615707)) (node (node (lf 15100813457) (lf 126455112319016) (lf 15100813457) (lf 15100813457)) (lf 69823216672799) (lf 140202699612375) (lf 9482770506747171700928))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 1532077) (lf 126459138850916) (lf 1532077) (lf 1532077)) (lf 15637995717) (lf 15638257833)) (node (node (lf 29139004465171) (lf 3424627) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849681) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 990895282651873420) (lf 125354929586206) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738222026781) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (node (lf 29139809902597) (lf 15772057652) (lf 29139809902597) (lf 29139809902597)) (lf 140200551833759) (lf 6510338081) (lf 3514795))) (node (node (node (lf 9731907717) (lf 3359063) (lf 9731907717) (lf 9731907717)) (node (lf 15906250925) (lf 2031851) (lf 15906250925) (lf 15906250925)) (lf 1679555) (lf 1007723)) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (lf 8855301943827363070096) (lf 132505178579089) (lf 9445818464107210014928)) (node (node (lf 8191210140627843104918) (lf 548899) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 16980386013) (lf 1720444884832075838)) (node (node (lf 8412490009117514285188) (lf 138550679928886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421857) (lf 6913040483) (lf 3162395)))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 15435874371) (lf 127005875364007) (lf 127005875364007)) (lf 1859779) (lf 13208364209916567371846)) (node (node (lf 17043571204103) (lf 3514795) (lf 17043571204103) (lf 17043571204103)) (lf 12819226791) (lf 14832738501) (lf 139104127590605)) (node (node (lf 32437673631771) (lf 138548129792016) (lf 32437673631771) (lf 32437673631771)) (lf 103915996995749) (lf 1802436) (lf 1728691)) (node (node (lf 12953329823) (lf 16912449571) (lf 12953329823) (lf 12953329823)) (lf 35738356244511) (lf 69825364451415) (lf 141304358772929))) (node (node (node (lf 1543577607) (lf 3473719) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 131955757547606) (lf 97318121808009) (lf 97318121808009)) (lf 12027664488512300269574) (lf 62129454227497)) (node (node (lf 82209907429036952849055752) (lf 3211631) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605713) (lf 16040730831) (lf 140203907735783)) (node (node (lf 51129505521685) (lf 138548935098396) (lf 51129505521685) (lf 51129505521685)) (lf 104465887019174) (lf 2818134) (lf 8255135803)) (node (node (lf 1335331) (lf 16644374568) (lf 1335331) (lf 1335331)) (lf 140200686117051) (lf 122609976598687) (lf 9482761497348356702400))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 1925295) (lf 16644866148) (lf 1925295) (lf 1925295)) (lf 15638077637) (lf 16712016101)) (node (node (lf 30238650327059) (lf 3187075) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766673) (lf 12396716465226540220432) (lf 62129856946225)) (node (node (lf 86441664234464075638292494) (lf 131951999451166) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723570860061) (lf 68725718605853) (lf 141304224768189)) (node (node (lf 55528894275589) (lf 139650057355316) (lf 55528894275589) (lf 55528894275589)) (lf 9371810785588751483038) (lf 12986944728738600452128) (lf 3211529))) (node (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (node (lf 12684992653) (lf 17047576702) (lf 12684992653) (lf 12684992653)) (lf 1925327) (lf 2056427)) (node (node (lf 100615985488019) (lf 85771570872336) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 1318945) (lf 14362001443) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 139103322218653) (lf 141304358985951)) (node (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (lf 141300197728433) (lf 59930162274341) (lf 3522845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 15772155968) (lf 56628540203047) (lf 56628540203047)) (lf 1153027620231151776) (lf 107598678076773038304034852)) (node (node (lf 86321394720901) (lf 3293529) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719399) (lf 17047683198) (lf 3288719399) (lf 3288719399)) (lf 5436448837) (lf 68727060930637)) (node (node (lf 118209782210711) (lf 98965710602256) (lf 118209782210711) (lf 118209782210711)) (lf 12148170899) (lf 1761491) (lf 1007699)) (node (node (lf 53328528793617) (lf 15302156388) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472877) (lf 9298167940976811278492) (lf 1153061708313116862))) (node (node (node (lf 4630683653) (lf 3326251) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 2031683) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13758931077) (lf 13208364209366475784230)) (node (node (lf 87420906365063) (lf 3457381) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 102815008792731) (lf 92369446043676) (lf 102815008792731) (lf 102815008792731)) (lf 12617949348) (lf 6376054807) (lf 17181909224)) (node (node (lf 10805813393) (lf 100066832859176) (lf 10805813393) (lf 10805813393)) (lf 35738356146207) (lf 123710025195679) (lf 141304224686273))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 1044931881915957384) (lf 126458870415456) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15503909063) (lf 15638257893)) (node (node (lf 7674638256168252850316) (lf 3408241) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 16040845519) (lf 132507191861423)) (node (node (lf 85837127663781805736280084) (lf 98966650126366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228358203) (lf 14967087323) (lf 17114816699)) (node (node (lf 1351843) (lf 12080144436) (lf 1351843) (lf 1351843)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 3195211) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094042157) (lf 131956831289446) (lf 4094042157) (lf 4094042157)) (lf 127556637982856) (lf 16175145129)) (node (node (lf 47832446984199) (lf 3441021) (lf 47832446984199) (lf 47832446984199)) (lf 132503030800529) (lf 123709085573265) (lf 13577312605488510795824)) (node (node (lf 88521357582479) (lf 11275624488) (lf 88521357582479) (lf 88521357582479)) (lf 68723839311917) (lf 15101305051) (lf 1153060609606910140)) (node (node (lf 125905692598437) (lf 123157516910646) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 141302345375905) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 139650862661696) (lf 100617059377319) (lf 100617059377319)) (lf 565315) (lf 1062977070778040516)) (node (node (lf 112711552868493) (lf 3440987) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 10738647176) (lf 117657408552976) (lf 10738647176) (lf 10738647176)) (lf 33538661834789) (lf 14430134419) (lf 679987)) (node (node (lf 53330676293661) (lf 1925155) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971869) (lf 53332690034719) (lf 141304359002337))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 10920688686960707141640) (lf 17046683715) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15369609413) (lf 1044962122311188646)) (node (node (lf 113811198713999) (lf 3424615) (lf 113811198713999) (lf 113811198713999)) (lf 26941189333009) (lf 7449747535) (lf 69826572574799)) (node (node (lf 981886983952629915) (lf 13087506460) (lf 981886983952629915) (lf 981886983952629915)) (lf 1396149973036711974) (lf 52232641372183) (lf 17181909224)) (node (node (lf 123705863938193) (lf 117659019165736) (lf 123705863938193) (lf 123705863938193)) (lf 69823216705591) (lf 140202833862863) (lf 141303956119745))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318609442) (lf 16644833376) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 118211393151111) (lf 132506789404841)) (node (node (lf 1812111379) (lf 3539313) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 1712209) (lf 140203773255855)) (node (node (lf 846764701413228684) (lf 13087522846) (lf 846764701413228684) (lf 846764701413228684)) (lf 9224227824150620029082) (lf 14967070931) (lf 14020088513050675347548)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 53332690051153) (lf 3350935))) (node (node (node (lf 11342520455) (lf 3178833) (lf 11342520455) (lf 11342520455)) (node (lf 11879686309) (lf 16107044971) (lf 11879686309) (lf 11879686309)) (lf 745551) (lf 893035)) (node (node (lf 14429642899) (lf 3359103) (lf 14429642899) (lf 14429642899)) (lf 8855234388183685070992) (lf 14027432081) (lf 141303419347177)) (node (node (lf 122606218043535) (lf 12215148598) (lf 122606218043535) (lf 122606218043535)) (lf 68723570810909) (lf 14832853149) (lf 2089087)) (node (node (lf 125905692565637) (lf 15772074038) (lf 125905692565637) (lf 125905692565637)) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (lf 1614019) (lf 1892455)) (node (node (lf 918828892453732493) (lf 3408225) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819243183) (lf 14027432133) (lf 139104396091597)) (node (node (lf 1310856) (lf 15771762704) (lf 1310856) (lf 1310856)) (lf 11363716799950764785684) (lf 1802450) (lf 2056371)) (node (node (lf 106113677910173) (lf 16107462768) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 69825498701903) (lf 141304358969537))) (node (node (node (lf 882795696314450053) (lf 3359031) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10920940892388331929608) (lf 126458199326806) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1630279) (lf 62129454243941)) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 7449731087) (lf 110620845065368920025317422)) (node (node (lf 33537051025429) (lf 126454307012636) (lf 33537051025429) (lf 33537051025429)) (lf 11437260579116744491030) (lf 122060220809366) (lf 8389615675)) (node (node (lf 15101075617) (lf 11275165736) (lf 15101075617) (lf 15101075617)) (lf 69823216607263) (lf 122610245099679) (lf 9482770506747171569856))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 1925293) (lf 15301697636) (lf 1925293) (lf 1925293)) (lf 13356277897) (lf 136905372803301)) (node (node (lf 29139004465157) (lf 3539315) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766697) (lf 53331750395921) (lf 9372026984762365821102)) (node (node (lf 990895282853224588) (lf 126454441230366) (lf 990895282853224588) (lf 990895282853224588)) (lf 68723839311931) (lf 1810525) (lf 114852565098911132447113276)) (node (node (lf 55528894308389) (lf 131953475846196) (lf 55528894308389) (lf 55528894308389)) (lf 140200551768223) (lf 6510321745) (lf 3547567))) (node (node (node (lf 11342520453) (lf 3408215) (lf 11342520453) (lf 11342520453)) (node (lf 12684992677) (lf 16912449643) (lf 12684992677) (lf 12684992677)) (lf 1794253) (lf 1941739)) (node (node (lf 12282159239) (lf 3473791) (lf 12282159239) (lf 12282159239)) (lf 1466419) (lf 16175079633) (lf 9445818464107210014896)) (node (node (lf 8191210140627843104910) (lf 1597475) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472891) (lf 15101304989) (lf 1720444884831944766)) (node (node (lf 8412526037914533249156) (lf 139650191573046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691323553) (lf 15504023779) (lf 3293467)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 1925187) (lf 127005875298439) (lf 127005875298439)) (lf 1613893) (lf 13208364209916567371814)) (node (node (lf 25840603766799) (lf 3539297) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 15906480325) (lf 139104127590573)) (node (node (lf 50029859676187) (lf 139647641436176) (lf 50029859676187) (lf 50029859676187)) (lf 103366241173668) (lf 1761367) (lf 137454121795762)) (node (node (lf 15100813471) (lf 16912769148) (lf 15100813471) (lf 15100813471)) (lf 69823350956091) (lf 69825364418639) (lf 141304224751857))) (node (node (node (lf 2617319431) (lf 3506487) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 16644751446) (lf 128104447385737) (lf 128104447385737)) (lf 12027736546106338197510) (lf 1621357445551800420)) (node (node (lf 97316511015053) (lf 3244399) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446957) (lf 14027448463) (lf 132507192058063)) (node (node (lf 51131384602653) (lf 139648446742556) (lf 51131384602653) (lf 51131384602653)) (lf 104465887019158) (lf 23086235734) (lf 17114833147)) (node (node (lf 303139) (lf 138549740404776) (lf 303139) (lf 303139)) (lf 106115691372719) (lf 140202699579551) (lf 3162371))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532067) (lf 138553766936676) (lf 1532067) (lf 1532067)) (lf 15637979273) (lf 136904835899561)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 15101206735) (lf 62129856716849)) (node (node (lf 86441664369572614550798358) (lf 16644292638) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977645) (lf 68725987057741) (lf 141304224653533)) (node (node (lf 88253503491431971867082756) (lf 105565330604086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9371810785588483047582) (lf 141302345490653) (lf 3326217))) (node (node (node (lf 1384585) (lf 3178841) (lf 1384585) (lf 1384585)) (node (lf 15906349229) (lf 16644964464) (lf 15906349229) (lf 15906349229)) (lf 1794243) (lf 1941613)) (node (node (lf 118208171532435) (lf 86871082516496) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 8855446076609906966672) (lf 9445818463007429755056)) (node (node (lf 18144022470673) (lf 14362632278) (lf 18144022470673) (lf 18144022470673)) (lf 106115557138605) (lf 16980353229) (lf 141304358756543)) (node (node (lf 56628003282983) (lf 123158187999296) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728417) (lf 107598678076773038304280644) (lf 3359007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a2e0c083a307d5 0xd843b585831275 0xc0c19f4a8d86a2 0x2a460f48326951f) (w 0xed4549c7330eed 0xef41e38260952b 0x2a5e3838776877b 0x228a54cc79d0be5)) (q (w 0x2a6e46388a391ca 0x14d254ec3810641 0x23c443a4a9f8b76 0x2a86478883690eb) (w 0x238a551c59b1529 0x2a9e44b8aa591ca 0x93c1d981fd065d 0x1f1c403882303c2))) (q (q (w 0x1c3df87c50f82 0x2aae15380b29553 0x1dd2556c71b0c59 0x2a40624aaf8d52) (w 0x1e02054c4830132 0xd340994ab18e2a 0xcc2559c15102ae 0x20fc55ac7770e12)) (q (w 0x21f43e987d511ea 0x1c5428b47d390f2 0xcc255bc76510f3 0x1d9255cc0e505f2) (w 0x3d429b4abb8e7e 0x2afe47888ee957b 0x1d4c3bb8ac191c2 0x6a561c7330b42)))) (q (q (q (w 0x14ea562c0eb01e2 0x1462563c5a90882 0x2b2e38a8ac98856 0x1d3c566caa5118d) (w 0x1e844ff4acf8dc6 0x1ebc5064ad18f46 0x452568cad114a2 0xf141304ad3833e)) (q (w 0x67408a43bb8776 0x2b562fa861c878b 0x1da23fcc8e50ff1 0x282a56bc73f0f22) (w 0x2b66527895f034a 0x2a0a56dc8e5108d 0x1e2c5064add8cc6 0x1e8c5074adf8f2e))) (q (q (w 0x219a570cadf1512 0x11c43f28ae391be 0x6dc0ce89528fcb 0x2b9e27b85e895cb) (w 0x1da20b8c3c902e1 0xe0c56b4ae98e7e 0x23bc478889495d7 0x1f64468871095db)) (q (w 0x2bbe328872c91a3 0x1c9a578c79d0bd9 0x236c4174af38f16 0x2bd6224805e905f) (w 0x2a1454387911415 0x2a844154af795c2 0x2bee1ea834295f3 0x27cc57ec6690e5d))))) (q (q (q (q (w 0xf5419f4aff934e 0x2c0e330860e9603 0x213444dc89d1135 0x2c1e56d882c960b) (w 0x14e2584c89b0bb9 0x16b429b4b0b888e 0x5c60ce8170961b 0x1d9a587c4230a29)) (q (w 0x112429d4b118e7e 0x1dda58ac5bf1627 0x23c44224b17874a 0x2c6e0d489209633) (w 0x211258ec8f111c1 0x198c3974b1f9542 0x2c8e16b82609643 0x5ca592c4230a39))) (q (q (w 0x20dc1974b278326 0x2cae27b85f29653 0xc4e18d87030625 0x22ac18dc8f11189) (w 0x2cbe334872c965b 0x1fea598cb1f07dd 0x224c43547d58faa 0x1fee1278471104a)) (q (w 0x1012599c3070641 0x112400d4b3585ca 0x2ce61cc833e966f 0x2cee0ce83c90815) (w 0x209e12787cf104d 0x181259ec5070a2d 0xe3c3b44b3f8e1a 0x2d0e3a182609683)))) (q (q (q (w 0x2a5255ec5bf1579 0x43a576c5dd15da 0x160c28b4b458326 0x2d260c98944968f) (w 0x2d2e233849708d1 0x20b25a6c26f04c1 0x28a400d4b4f91ca 0x1a5c3b64a299336)) (q (w 0x112429c4b518b0a 0x108c2c0851c96a7 0x2d5e1c7832096ab 0x23ba5acc3cd04c1) (w 0x2d6e1f78b199632 0x27125aecb0707e1 0x2cda5afc9cd036e 0x6dc4fe4b378832))) (q (q (w 0x64c4a94b619466 0x7241224b638356 0x19fc3b64b65838e 0x2da60d5810e96cf) (w 0x22845b5c8f11155 0x2dbe39c877696db 0xd025b8c71d0681 0x20941274b7385ee)) (q (w 0x67c2d985f0904b 0xc6e18d88ee96eb 0x4ac2aa48ef8eea 0x78c1244b778a22) (w 0x2c645574b7985ae 0x164165824696f7 0x344182810b04c2 0x45a5bccb7916ca)))))) (q (q (q (q (q (w 0x253c00d4b7d8352 0x3e407789439286 0x2b144a8494f81ea 0x2b164a7897f1426) (w 0x7240e5834112dd 0x2d5e1818b5696ff 0x2e0607b80ed0035 0x2e0e33382e5048d)) (q (w 0x2e065188b8113ed 0x239a5c2cb1f07d5 0x236c4734b87905e 0x2e1e5c387529713) (w 0x2d741894b8b8626 0x1d4a5c6c1d70586 0x152c38f4b8f8ac6 0x2e4658383168a97))) (q (q (w 0x43a5c9c2c1121d 0x6342ee4b9580fa 0x2e6621a8518972f 0x1d425cdc5070a6d) (w 0x2c7c1964b9d9582 0xcba196c3a31516 0x2e141974b9f874a 0x2b6c4714ba1874a)) (q (w 0x20525d1c3eb15b7 0x8c45d2c82d11ca 0x75c161863d062a 0x205c46d8848974f) (w 0x1c7c3ad85169753 0x2eae314872c8eb7 0x23b25d6c4290c25 0xc525d7c7530fae)))) (q (q (q (w 0xdbc2b18b87970e 0x2b8c45e4bb18e46 0x8c2571c6b708e2 0xda41f84bb3839e) (w 0x2ede1b083f0976b 0x2ee60c483ab07dd 0x20ea5ddc73f0f01 0xcbc41dc8f511b6)) (q (w 0x23643e24bbd8eee 0x1a8a5dfc0071046 0x2f06307861304f6 0x205a5e1c38d04c1) (w 0xdec5e1481791b6 0x1f4447187529787 0x2f1e17c8314978b 0x18025e4c8e30ea1))) (q (q (w 0xc0c1914bcb8e0a 0x1a7634e860e979b 0x9825e7c2f9065d 0x18121bec37d0722) (w 0x1f3c3e6439183ae 0x1f3e18380d28f9b 0xc841e5827704c1 0x2f461818a8f0646)) (q (w 0x21f25e9c3090e3d 0x75c118487d913a 0x9825ebc63d17ab 0xe945e74bd98612) (w 0x2f761d28bbc97b7 0x2ef25efc7330ea5 0x2f86399859b076a 0x27c25f1c3b9080d))))) (q (q (q (q (w 0x1d4a5f2c9e90d02 0x2c1c1f54be79746 0x120a5f5c31717d3 0x1bf437b84b90d36) (w 0x9d437a4bed8832 0x1bd43528bef8dfa 0x2fce3a3826097e3 0xfc45facadb0ea1)) (q (w 0x1d425fbc3630e46 0x1f445e44bf98d12 0x1b7636e87509793 0x2fde161868117ed) (w 0x1a5fdc2f91741 0x2ca23e2c7c70f8a 0xa5420247c78fb2 0x126c35247d9853a))) (q (q (w 0x5d2594c6f70dfa 0x2f6419f4bfd824e 0xc7a5ecc1c9043a 0x1f5c40e4bff8606) (w 0x30063eb8840903b 0xe643ba4c03865e 0x301e3eb8834980b 0x93a5dfcbbf049d)) (q (w 0x1c3419748239046 0x302e1cc87889813 0x11c2606c7050bfd 0xdcc130486990d2) (w 0xe2c1bc8260981f 0x304e56d87589823 0x2264465c8cd1195 0x297c3c58a60982b)))) (q (q (q (w 0x1e2c3c98a80982f 0x2a243cf8a829833 0x4a42aa4c1b9832 0x2f5a60ec7450b72) (w 0x228c40a4c1f8586 0x1bac3eb88ce9843 0x9dc19047d7909e 0x309604381569847)) (q (w 0x1a613c7090eed 0x5d23dfc7c10f7e 0x211c1f847c1824a 0x206646688189853) (w 0xcd25f9c67d17e5 0x1cfc3c14c2b8746 0x30be17c8332985b 0x213a618c5570a2d))) (q (q (w 0x1c0c5f34baf975e 0x30ce3998ba1074a 0x54a61acb85179d 0x1c243a94c37824a) (w 0x238c61dc3171873 0x1fd23e8c7d1105a 0x164c4e047f591ba 0xc2c38f482d935e)) (q (w 0x49406948e38a16 0x30fe1e78788987b 0x1c8c47588331875 0x310603980c29877) (w 0x20dc621c8f11025 0x31160be8110906f 0xc52623c3a3179d 0x1a043a74c4997d2))))))) (q (q (q (q (q (q (w 0x313617c8be09897 0xe4a627c0871881 0x1d1c61f4393869a 0x314603f8116987f) (w 0xfc2629c2c707d9 0xdbc4964c558582 0x303e1bf8c0e98af 0x1b9262cc2770729)) (q (w 0xc5a62dc7730636 0x2c7c19a4c5d95f2 0x1472630c3ef18bf 0x20741184c63883e) (w 0x319e283851898cb 0x31a62d083ab0eed 0x1802635c0f3067d 0x229418c8c6d8e1a))) (q (q (w 0x239c42888db106a 0xa7c05a483591da 0x23be47786e4853f 0x1d9c38b826f063d) (w 0x2ac0644c6f84ea 0x31c635487728157 0x31ce08e811f0ff5 0x23d263ac31b0dd1)) (q (w 0x1ebc3954c7791b6 0x94412a83dc98f3 0xa6c13882ee98f7 0x229263ec40b080e) (w 0x31fe3a88b899712 0x14d2640c3030641 0x14e2641c50d0b46 0x4045144c858a0e)))) (q (q (q (w 0x10341378326990f 0xdd41c282609913 0x322e2d9878486eb 0x187c3a88b1d1155) (w 0x1cb258ec5f50d02 0x1c8458e4c8d8cba 0x323e3d7872e963b 0x324602d805d0681)) (q (w 0x1b5a649c1cf064d 0x1ad43fd4c958986 0x236c4644c978d66 0x892464c8af0dca) (w 0x2dc419f8c99853a 0x16743fd4c9b8e3a 0x122c34483af0766 0x1b943ba8773095a))) (q (q (w 0x236c46288f50dd2 0x189445588af11e2 0x12b635487330406 0x1a04464c8c90c3d) (w 0x327e0278114993b 0xd0419f8c911931 0x2c72648c0fb0a72 0x327258ec7330d52)) (q (w 0xc8a64cc5f50d52 0x2a5264ec117005a 0x1c2419b4ca18b42 0x233447a883d0ef6) (w 0x328e45788b111b6 0x102a652ca9b0dc9 0xefc1ba4ca785a6 0x2f8a654c40b081a))))) (q (q (q (q (w 0xb7c169826106ea 0x1c1430e4be39952 0x1c3442083369957 0x328c47d861f10a2) (w 0xed407285a11942 0x328e27585f29083 0x236c4524cad8af2 0x1d5c5c48600914b)) (q (w 0x1d5e390868d03a6 0x1d9a657c66314e1 0x31dc4574cb18cfe 0x103416f83ba98ef) (w 0x23344584cb3880e 0x32d627285f09163 0x2dfa3abc3710ead 0x32466488cb781f6))) (q (q (w 0x32e62d1856b0bd9 0x45a455cc431155 0x27c6394c4380f2 0x27404f8bbe9977) (w 0x57c0b1811d0236 0x1a043a8409d82fe 0x14e431483408237 0x229e46688a6823b)) (q (w 0x147265ec02f0a31 0xbc28e4cbf8aae 0x330e322872c9983 0x33163d5864b0e5d) (w 0xc8c190834b18b1 0x331e1a8832098b3 0x982664c2950815 0x10341dc83bf05be)))) (q (q (q (w 0x87419e4ccb880e 0x333e1dc8260999b 0xcf2668c127069d 0x49c0a94cd38786) (w 0x327e02c8c9e99ab 0xa7419d80590441 0x3366348876699af 0x18ba5a6c2971699)) (q (w 0xc145a64cdb80a2 0x33762068321064e 0x337e3a78acd0dd5 0x1e0a670c71b0645) (w 0x1f340034ce38536 0xd441cc84068f9b 0x339e1698c0e99cb 0x33261df8cc90679))) (q (q (w 0x303a674c21f0681 0x33ae206840b077e 0x33b654182c5123d 0x2102677c2c51235) (w 0x3944ae48418d52 0x29c0644cf193e2 0x33d61a583dc99e7 0x2d6267bc3ab1585)) (q (w 0x96c1ca4b5987a6 0x33ee0f8832299f3 0x1e0c67ec2a10679 0xd0267fc73f07a6) (w 0x34061818a8f053a 0xfb4681cb190ef1 0x17d430f4d058d52 0x2a3c6808cf49a0f)))))) (q (q (q (q (q (w 0x3426225846899eb 0x42a611cc230645 0x3412685c00b0012 0xeac6824d0d8586) (w 0xe641a14d0f8b42 0x324a689c1fb1a23 0xb0448c4c9386a2 0x179408b4d158586)) (q (w 0x213e428884e9a2f 0xfb268cc8fb07da 0x2d645474d1b8756 0x347e01881569a3b) (w 0xc846808bd119e9 0x2b42664bd18606 0xc0c67f8bc29a43 0x348e5f9878299ff))) (q (q (w 0xc8c28c842903e9 0x24741628a809a4b 0x13dc32684689a4f 0x6941dd840a9a53) (w 0x34b602c833c9a57 0x32da457c8db115d 0x72c1914cb78652 0xddc1304d2f838e)) (q (w 0x96c1cb4d31870e 0xa6c616439784a2 0x304c1f64d339a62 0xb145044d358d02) (w 0x34646344d379216 0x201269cc3ab0e66 0x2e74549480590a2 0x34ee0798110973b)))) (q (q (q (w 0x31a2694c44b1a51 0xda44954d3d8e66 0xda449b4d3f93ea 0xe643c24d4194d6) (w 0x34f41d58b5a9a87 0xc0c0798b0096b7 0x33ac6738cca9a8b 0xdfc16f840c99cf)) (q (w 0x9841e7878499d7 0x19dc3b34d4797e6 0x101c1908cdd0e2e 0xc1c0854cdd8706) (w 0x9e40fa4d498606 0x132c5554d4b8062 0x15602a829e9557 0x352a14fc1c919ad))) (q (q (w 0x7241134cd7838e 0x88e0e48222844f 0x1b4236cc6790db1 0x106422946d18cf2) (w 0x1b5633c86d488a7 0x17e2369c6790da5 0x72411045f9883a 0x8a60e482288443)) (q (w 0x1b5a112c1c90449 0x19dc35046d78cf2 0x1a8e33b86a28d43 0x7d2352c6770d49) (w 0x71c0f941f5838e 0x7de0e381f683e7 0x2d320fcc1c703f1 0x19e464a4b4d838e))))) (q (q (q (q (w 0x352e3d58b20992b 0x82a347c66f0d1d 0x704106420b8382 0x10f6208843c841b) (w 0x77a21fc411087d 0x19c435c41df837e 0x108620784208d73 0x1ada35dc6710d75)) (q (w 0x6fc0f046b78ce2 0x2c560828b1483c3 0x313a5c0c9a31701 0x3946154c4f834e) (w 0x31be1c68c6e9857 0x20d25f6c25717d9 0x18dc64c48358e4a 0x2c7631b8b1c9933))) (q (q (w 0x34ca69ac7211a69 0x19c464b4d3387fa 0x32461948c90992f 0x12b2054c0150151) (w 0x6fc55444ad8c76 0x1f2e3e580069553 0x1a3e1c7c3000d 0x207c12740078f92)) (q (w 0x93e410824e8f93 0x11c240fc86508e1 0x21ac238482190ce 0x11c6436847090cb) (w 0x1512433c88b0a89 0x22442a2486b911a 0x1516447854490db 0x1c42445c8d30e21)))) (q (q (q (w 0x235c388488d91aa 0x1ffe47887fe8e23 0x21aa433c8f110cd 0x2394445486b91ca) (w 0x1fae46687ea9117 0x1fb2446c8db1119 0x227440147ed913a 0x21b644e886c9007)) (q (w 0x22ea3fec8510ff9 0x23743e4485191ba 0x207e46e881e8f93 0x1f0a404c8df1011) (w 0x237c12747c391be 0x208646f8820849f 0x203a405c8d91015 0x236442a480f91b2))) (q (q (w 0x217e46c885e90ab 0x22da441c8d91105 0x230442b488f9182 0x1f8646087e090af) (w 0x1fa2003c8c1000d 0x224c3fb47e99126 0x216644988588fef 0x221a430c89310c1)) (q (w 0x224c3e548879126 0x219644988648f97 0x1f8a3efc8430fbd 0x106c00d47e39086) (w 0x105e20b801a8837 0x6a421c9770035 0x106400d48919442 0x107620e801a8833)))))))) (q (q (q (q (q (q (q (w 0x6a23ac4750035 0x26b400d447f88fe 0x227650d801a9127 0x6a45bc9fb0035) (w 0x28c400d48bb945a 0x2336512801a9183 0x6a469ca130035 0x285c00d48d593c6)) (q (w 0x23664e4801a91af 0x6a46dc90d0035 0x64241401b925e 0x23764bd84828033) (w 0x120a007c00f0905 0x264c46e4015802a 0x17e60e685f88907 0x2242421c1bd1085))) (q (q (w 0x73420e48919322 0x224e4b38892883b 0x22da44ec9871139 0x267c45d48b792e6) (w 0x23064d188c09177 0x234a466c9971199 0x25bc46a48d392fe 0x235e4c188d691ab)) (q (w 0x236a46cc96b11b1 0x249400d48db9206 0x23765ec83428037 0x34ca46fc725174d) (w 0x2405443f387e6 0x23961818b788153 0x23c600a800f0835 0x240e2858ab10d86)))) (q (q (q (w 0xe8c55c8b1f07cd 0x24960eb8606921b 0x24be0eb8b3f0629 0x1a5c48185af11e1) (w 0x2adc28585090cee 0x34a233bc5750a2e 0x10ac20d48f180e2 0x15d428b851d0a16)) (q (w 0xd841b1893c9207 0xbf417d8bbe92df 0x308c01681f492e7 0x228c49749778646) (w 0x28a2497c725169e 0x29d400780150032 0x211c451860092f7 0x1a045fb83f10e0a))) (q (q (w 0x264631e872503ae 0x26b607b80ed082d 0x272607b80ed1451 0x301c4528c6d0629) (w 0x1a043a888ed11ce 0x278e39181d70c7a 0x27ee1d180e50661 0xcc208dc7210235)) (q (w 0x328447d8a139802 0x285e07282f9076a 0x1a8450dc27f0ed1 0x289624f87151443) (w 0x15d455b85170a3a 0x46c09d874e945b 0x23cc4028aa502be 0x16841da8ca111f6))))) (q (q (q (q (w 0xc82518c6810e66 0x1c5c3a38c23072a 0x2de65ac833e967f 0x1fea5d3c41f0a31) (w 0x181433782690922 0xa941ec4bd98c02 0x2fde39f8bbb0f0a 0x31b64eb86a913a1)) (q (w 0x34a61d583a313ed 0x119a699c2f913f5 0x3b407b89ad0832 0x353e0f483229a9b) (w 0xda44944d518606 0x28843b24d5386c6 0x355628584169443 0x28826abc51d0a2e))) (q (q (w 0x2aec39f8515093e 0x1c845184d598aea 0x57c65d81629463 0x2432050c1630142) (w 0x317455c490d86c2 0x3b446c4c5d85f2 0x229c3004cbb81ee 0x278c18a87051062)) (q (w 0x1a040eb87250c7a 0x35761e3840a9ab7 0xc521f9cd3107e6 0xb746674b5d96ba) (w 0x333e206840705a2 0x17726afc3bf0815 0xfcc2034d618aae 0xb0c1b1899087e7)))) (q (q (q (w 0x278c3848d5a9323 0x356e17b833093c7 0x207c0ec88530841 0x157c26886010bfe) (w 0x1d6437587050e6a 0x228c55288cb0236 0x18f41f888471096 0x358e16186810e42)) (q (w 0x35961938cd702ad 0x2a9430087050e9d 0x1a826b3c7211146 0x35ae2508d6984f6) (w 0x1db43b482751685 0x7fc1028bbe9687 0x35be39f87849adb 0x9826b8c3050641))) (q (q (w 0x187a6b9c2dd05a2 0x35d62fa86a90406 0x11c26bbc58d16dd 0x1b8a6bcc4d109aa) (w 0x80c6834d7b8d06 0x33461828cd09afb 0x1b926bfc2c307e1 0x8c26c0c66f0ce2)) (q (w 0x34a6c1c1c1037e 0xcc26c2c50f01fe 0x18f452e4d878602 0x362e25086a09b13) (w 0x188a6c6c5b512f5 0x36462fa8d8f8406 0x364e1da859b0ef1 0x1da26cac44508c5)))))) (q (q (q (q (q (w 0x110454f4d978942 0x2c3e2bf8b0e9b33 0x366e2de85b712f5 0x2c3c0838d9d8a6e) (w 0x1c241974d9f8a0e 0x368e10083329b43 0x369604380750195 0x33ca6d3c7911add)) (q (w 0xf242044cf380da 0x17d4354861c9b53 0x36b61d887769b57 0x6fc0e286011309) (w 0x4160828b129b5f 0x22546008abf1569 0x1a042ff4b13913e 0x105450c8a2b1b63))) (q (q (w 0x1ccc08d4db3881e 0x100c1e187b29b6b 0x19d43a74db7881a 0x36ee2de853a9b73) (w 0xd746dec7370ea5 0x3706215846a9b7f 0x2c42643c109190d 0x22e43474dc38f22)) (q (w 0x36a2347c66f103e 0x1f3442d48b98f36 0x103c0138da98842 0x371e3c68bba9b8b) (w 0xcba6e4c6730c01 0x19bc6dc4dcb8512 0x373613387589b73 0x188a6e7c3571b79)))) (q (q (q (w 0xa1c68340498092 0xe0c6404dd18516 0x12602380489ba7 0x10826eac5bf12c1) (w 0x37545444dd7890e 0x37661cc832e9bab 0x58a6edc5f50bfd 0x11b426e4ddd814a)) (q (w 0x19c43b9446d88de 0x111c315446f8cea 0x378635e864d1bbf 0x37226f1c35107d5) (w 0x99c3a84dc98cde 0x30343a84de58d1a 0x37a601a84169bcf 0x37ae1ab839d07d5))) (q (q (w 0x8d26f6c69903e9 0x9a46e64def804a 0x1e2435e87bc9b9b 0xe643bb4df18f0a) (w 0x37a60e38de89be7 0x37d621b85890a75 0x20c26e87e310e5 0x1cec3ba4083891a)) (q (w 0x146424e8586891b 0x1f8e34c8b10893b 0x13a40634873871a 0x1e345744df7815a) (w 0x37e600c841895d3 0x18126fdc8c30d6d 0x8743164dfd83b2 0x1e34439421d8d82))))) (q (q (q (q (w 0xfbc5d482368d83 0x321e64385369bff 0x2b241838c231a49 0x112408485389a4b) (w 0x13b421184629c03 0x14e42da804d12f6 0x11242838d990a6a 0x381642783ea9c07)) (q (w 0xfba703c84907d5 0x31dc3bc4d039a06 0x382e40181629c13 0x2afc1988709162d) (w 0x22ac11b4e0d9542 0xb4c1de8d229c1f 0x25ea691c79b05be 0x2afc3bb4e118afe))) (q (q (w 0x38565c485fe9c27 0x1c8434584870e9e 0x35f425986229c2f 0x12ce10185f50c72) (w 0x31270cc4230a31 0x14ea0b3c0cb02ce 0x111c2344e1b886e 0x13b44bd4e1d8c9a)) (q (w 0x2e8c5ef4e1f89c2 0x1d9a710c3a51747 0x166c5444e238e86 0x192c3964e2592c2) (w 0x2f0c34c87669c4f 0x1e4c3954e2984c2 0x33d667a8c809c57 0x18aa716c0151bd1)))) (q (q (q (w 0x22ca717c7810e26 0xda45f34e319802 0x2fd41f54be78ac6 0x165c2c6886497eb) (w 0x165c2c688689c67 0x38de3e388129c6b 0x17d41018e0f0c45 0x1e2c5884e0f8c72)) (q (w 0x38ee34086ea9c73 0x38f616f82d304c1 0x38fe0e581c7063d 0xc8a439c8730779) (w 0x1eb43954e418e2e 0x11042248df89c87 0x6400a88cc9bf3 0x2a841984e4594e2))) (q (q (w 0x30542ee4e47908a 0x2b22724c6eb182b 0x109c2354e4b8a0e 0x393e39a874e9c9b) (w 0x1a24609cc1307e1 0xda46094e5186ce 0x304e39086810ac6 0x394e22085bd0a69)) (q (w 0x13fa706c3a51c19 0x11a227fc4691696 0x19ec2fc4e558976 0x11a401784608bf3) (w 0x383442283ee9caf 0x80c6304e59874a 0x37fa72ec3a31cb7 0xd446b14e5f8406))))))) (q (q (q (q (q (q (w 0x2ece40b8bb29cc3 0xca42998b7f1935 0x141c22a85188a67 0x399615286d49cc7) (w 0xfba733cd971c71 0x32c25bdc73316f6 0x8b43724cb186a2 0x39a646586011a0e)) (q (w 0x42622481090a75 0x356a735c50f0835 0x1ccc3b94d5b9802 0x39be3618bf09cdb) (w 0x2aea738c6c50f05 0x3202739c6970afe 0xf446664cff99fe 0x39de60883209ceb))) (q (q (w 0x33fa73cc7b90e55 0xeac6814cff8f16 0x22bc4244e7b8b36 0x1e8c3954e7d87de) (w 0x3a0625e86d69cff 0x10f2741cdd107dd 0x81c1974e858096 0x8241994e878742)) (q (w 0x12bc255861c9d13 0x3a362da85349d17 0x3a3e35e864d0c55 0x2eae3158bab0c59) (w 0x7d2748c3630ea1 0xac04c4e938852 0x1772015c0c70192 0x137c2f840c789ae)))) (q (q (q (w 0x2b3a74bc5b11d2b 0x2ca74cc6a90e66 0x5ce0ba81730546 0x23ca74dc47b0b4e) (w 0x1ccc62d4e9d9116 0x1e843954c5b8d52 0x23cc552811a9d3f 0x3a8e03e81169d43)) (q (w 0xf6e1ed825b07bd 0x28c21efc7950e55 0x1ccc4774a3181ca 0xdfc64448ef8d02) (w 0x224a644c79d077a 0x1472752c0eb01e2 0x15d428e4ea78bca 0x3aae34887649d53))) (q (q (w 0x357a1f9c3c307e5 0x332c1bb8d311c7a 0x357e3048a209997 0xbc756c71d0a31) (w 0x3ec0884eaf993a 0x348e35e8d229d63 0x336a586c0f51619 0x1e5c3954cdb809e)) (q (w 0x2a9e55385dc9d67 0x3ad61a0804f0225 0xd8c3408e150eb1 0x3ec29b4eb78e4a) (w 0x10143768dc29d73 0x1bb661686c51a62 0x2a4c3998bc511e5 0xfca5e2c56306de))))) (q (q (q (q (w 0x1e4461643f38f22 0x332e3d38cca9d77 0x1caa75ec073022d 0x2dc429c4ebf8f3e) (w 0x13643754ec181f6 0x3b16038841a9d87 0x1ac0cd80f10229 0x3b2635487789d8f)) (q (w 0x44a765c3ab0b36 0x3b3e0308ecd81b6 0x3b4667583bd080d 0x7d2769c4e30189) (w 0x44a76ac0350c1a 0x2e243ac4ed781f2 0x44402681169db3 0x45c1ff83269db7))) (q (q (w 0x3a4a76ec02f006a 0x1e6c59d4e938856 0xc8c61181f49dbf 0x3b8e04580ca9dc3) (w 0x1ca2772c3d118d5 0xa9467e47298cae 0x3f4081889299fb 0xc0c6968a8e9dcf)) (q (w 0x1bb643986ec9a5b 0x2b5a439c0590449 0x2eaa774c3890b06 0x26d45d5c6450bee) (w 0x9d42024eeb8d52 0x3bae3538eea9ddb 0x36c62fa87211b61 0x31c418dc31b0dc5)))) (q (q (q (w 0x35cc2014eef8d52 0x10a428a41a18342 0x3bce63b87749de3 0x1802060c2710181) (w 0xfc277ac5f50c6e 0x17c26e6c3671b9a 0x70c1974ef789ee 0x10ac28a4ef98382)) (q (w 0x3bf61b189e29df7 0xc9c19083071bd1 0x15342a985169dff 0xfa436e87748aa7) (w 0x234442388f311c2 0x104c17c83631116 0x1b761d28733082a 0x1e1a780c6a71755))) (q (q (w 0x10ac28e4f038d8a 0x13e627c85ea9e0b 0x110c31541af835e 0xc9a784c6c91e0f) (w 0x141c55e4f0b83d6 0x2ace0498ab29e1b 0x3c3e2d484df0bd5 0x3c4636185af0f0d)) (q (w 0x1462789c02d022d 0x3bfc7564f158852 0x6740884f178642 0x3c6e0d481109e33) (w 0x44a78ec27b03e5 0x10446c74f1f80fe 0xe243b44f21882a 0x1b0c2e087869e47)))))) (q (q (q (q (q (w 0x3c9e2c1876a9e4b 0x2872794c5831e09 0x103c1c84f2b8ca2 0x31944544391882a) (w 0x3cb660388a898cb 0x3cbe089845f0a31 0x2cf2798c4410a71 0x66c5ca4f338afe)) (q (w 0x3cde2c18b3c9e6b 0x145a79cc78b1add 0x391c1f5449d893a 0x3cf616083ee9e77) (w 0x2c5a79fc6a70c39 0x1e543934f418e66 0x3d1632e87269e87 0x2abc7a3cc770c39))) (q (q (w 0x3d2620a84110d52 0x3d2e50c87211b65 0x10443548f4718e1 0x3c827a3c733082a) (w 0x14d26d9cdb316da 0x16c29b4f218a0e 0x113c29d4f4d8a6a 0xe8c0c483ee889f)) (q (w 0x3d462838f4c9e9f 0x20fa7a4c63b1e91 0x3e45a94f539006 0x1a443084b538a0e) (w 0x3d5e02c85389eab 0x3d662ff8a9b0dc5 0x17b236ec7230db9 0x18243934f5b8332)))) (q (q (q (w 0x1e12304cab71d52 0x2e7a7aec7811cca 0x1c247afc8b31802 0x10443548f490c4e) (w 0x189e1d28203082a 0x288c4d587211b65 0x197433186691432 0x3d026d9ca2b0c6a)) (q (w 0x1c8c18b4f498b26 0x1d841904f6185f2 0x3d8e28c851d0e3a 0x1da27b2c42918cd) (w 0x1c40874f678e2a 0xcc27b5c0f11ed3 0x45a7a9c15f1ea6 0x13ac2f54f6d836e))) (q (q (w 0x3dc6214851c9edf 0x3bc183850f01a5 0x3dd628585169ee7 0x388a7bbc5071615) (w 0xa5c37d4e238d22 0x113e07c844e9ef3 0x17aa7bdc50b1e29 0x12f43c34f7d8b62)) (q (w 0x142428b4f7f8976 0x10be217851c9f03 0x18c27c1c07908c5 0xd9c5fc4f85888e) (w 0xbe41d2833097f3 0x3e262b38f809f0f 0x1cb26d9cdb31e55 0x3d2c5154f8b8ca6))))) (q (q (q (q (w 0xe4639283909e97 0xc527c6c2c30dd1 0x143c5854f8f86c6 0x3e4e06d83309f23) (w 0x28ba7cac65f0e59 0x1e2c50e89f90c4e 0x36cc32889ab0f46 0x1cac4f0872d165e)) (q (w 0x2786331872c8c4f 0x25da313c6271446 0x2340654db380fe 0x138437e408d89ea) (w 0x1bfc25e86f69f2f 0x3e6e21484609f33 0xfaa7cec44308d1 0x189c5134f9f831e))) (q (q (w 0x3e862838d988c4f 0x44a7d1c50d0a6d 0x3ec5cd4fa580f2 0x184c78e860e9f4f) (w 0x13dc2354f1d8e32 0x3eae07b8f689f53 0x289a592c5731649 0x3dc75a4fad8e5a)) (q (w 0x289c32e8fac9d6b 0x1a443c687649f5b 0x1e2c3954faf8e7e 0x3ece3cb8c949f63) (w 0x36c4a685950a61 0x104419e834107aa 0x3ada209c6270826 0xc0c28a89c70aae)))) (q (q (q (w 0x188c0fd84130e3a 0x228450e887516d6 0x28ac7a589f90ca2 0x103c2088fb10f2e) (w 0x1cac31a8a19082a 0xe444e344138c4e 0x28ac45189ab1ec6 0x36ac7a388ad165e)) (q (w 0x18d43958a190822 0x1cb42098a2f0b26 0x289c3968f2b1f5a 0x288c4f08a268723) (w 0x319c50843918722 0x67c08843918722 0x253420ac0f30827 0x3d2c4508abf1a7a))) (q (q (w 0x18d45178a2313f2 0x1cb41ef87ab0f5e 0x3a7c5158fad0e56 0x28443138391142a) (w 0x1c7419f439198ce 0x27e62ba8514929b 0x3b021c8c391144d 0x171a50ac04f00a2)) (q (w 0x26b40894a1988ee 0x25e4396842b08be 0xe463138a270722 0x2c424bcc6650e59) (w 0x36cc0894a1d9dda 0x28ae13c81f29447 0x4ae288812b01a5 0x118a6d9c36307d5))))))))) (q (q (q (q (q (q (q (q (w 0x1394737407580ea 0x3342737c79908e6 0x2fcc6088cd1879e 0x3b0617082d504c2) (w 0x14ec29b84511cd5 0xe6c0668bbe9cd7 0x3bb61978e870666 0x18c2591c2cb1645)) (q (w 0xa3c1054f2b8d7a 0x34827a3c61d0c46 0x62447f4d2189c6 0x1c0c1984f4b8322) (w 0x3ed628587ce9f5b 0x3ede26f84eb0029 0x9827dccb591859 0x1d9413f8fbb8696))) (q (q (w 0x3c7224fbd8ed2 0x25cc18b4e4594e2 0x14362868e8c92e7 0x33725a2c0f11689) (w 0xdbc5c74cdd8f46 0x368c0f04b8f8e66 0x208c3e5880b01ce 0x9ac3ac4e8d904a)) (q (w 0xa9c26586d49f7f 0xdb47df8314854f 0x3322265caa5169e 0x12ac21f4cc98e2e) (w 0x2e7c41b8d829f7f 0x2684161863d106f 0x7043d58795132a 0x70c7c74fc18386)))) (q (q (q (w 0x3af44214f8f837e 0x3f0e763811101d6 0x25b27e2c22f12c9 0x3ec4a08fc797c2) (w 0x3f260e181c101ea 0x25b40768c431085 0x1340e181c117c2 0x2064162822e9f97)) (q (w 0x1dc41e8fcd92ca 0x24044b688430666 0x25047e180f301d6 0x36c030804d1f96) (w 0x7040d48111022e 0x24027e1c1bf0386 0x1cc03b883d1f9a 0x25b442180610666))) (q (q (w 0x3cc07580f1022e 0x6fc0e181c1033a 0xffc64e4fcb81b6 0x3b464083031086) (w 0x25045f0896d01ee 0x2ec44b481c11f96 0x70c3998fc31246 0x2a3c7e34fcb837e)) (q (w 0x4440ce83f91282 0x248c5d889691f96 0x26744ca87331f86 0x1e8c3d689a11302) (w 0x70c0e087970f5e 0x6f45e84fc3837e 0x2fa47c74fc7931e 0x3f1c4b4872306c6))))) (q (q (q (q (w 0x6241d58be112da 0x1dbc4b881c30382 0x25a45d8892297d3 0x70c0888fc70326) (w 0x2e6c4be4fc7837e 0xe945de85890b26 0x70c0e08fc712da 0x2504399876f12e2)) (q (w 0xb0c41b4be997d2 0x25b45478968906f 0xfbc5cf83610732 0x7044278c0107e2) (w 0x226c6b04fc78386 0x1364285881b0a2e 0x25944808843045e 0x1fc03e807900e2))) (q (q (w 0x4440be81bf0382 0x35862c9811300c2 0xb0c480807b12c9 0xeac6ff4fcb858e) (w 0x66c03d894112ca 0x3f36030817d0382 0x2f41f881411245 0x20643f6884b1e6e)) (q (w 0x1fc4b2822f1036 0x18d47e6890109b2 0x5f40df81c10e5a 0x44c7e580610222) (w 0x5046b0897c8283 0x1e7c4ca81131f96 0x3f0c4b88be9133a 0x197c40b8fc48283)))) (q (q (q (w 0x304c1f889851092 0x2fa60df81c106d2 0x2f437584950109 0x206c40e87ed119e) (w 0x2592042c24d0002 0x1364042822f00fe 0x69c3f889010fc2 0x18d45f4892301b2)) (q (w 0x704088817d0e5a 0x26740df80050002 0x3f0c4b88fcb00c2 0x26843c58793132a) (w 0x2622042c1130282 0x46c55789851986 0x3f1c1d588ed11f6 0x67c491894106d2))) (q (q (w 0x4447e5817d0356 0x26744d087330226 0x1eac3d08795132a 0x3f0c4b880851302) (w 0x50642283e8810b 0x26247e08f8b12c9 0x1e544d081c11932 0x2402126c7ab132a)) (q (w 0x210c5ad818500e6 0x3cc076897d1282 0x2614126896d01f6 0x1343ca89a1191a) (w 0x3cc5ee896c849b 0x206411744959282 0xccc03b883d12ca 0x3cc075896d1086)))))) (q (q (q (q (q (w 0x36c0df81c30382 0x2cc23f0c04d00c2 0x210a3f6cc2b0746 0x1fb44b680ed00f2) (w 0x25040c4804d0382 0x37fc4b24b318fc2 0x25b442183a300ee 0x2cc44be80fb01de)) (q (w 0x26040c4872d0c6a 0x13403081c1049a 0x25b2126c7e11282 0x39645eec97d01f6) (w 0x26042cd81891662 0x26743c587a11342 0x36c3f08941049a 0xd8c5e68968849b))) (q (q (w 0x213c42183eb005a 0x31a44b688fb01da 0x7040c483ab17c2 0x25f4399804d0386) (w 0x25f42c984951f92 0x26044d087331f92 0x1e7c3d58793133a 0x7041268fcb132a)) (q (w 0x9367e189710386 0x1aa424ac6511311 0x10dc215899508ce 0x1de44ce85310f3e) (w 0xe942c98a93152e 0x2cc63918f8e8fc3 0x240449182c71769 0x45c0be819b0326)))) (q (q (q (w 0x1e4c3c58995133a 0x3f0c4b887e11342 0x2a84422883f10fa 0x7041998c0111f6) (w 0x67c08b47e18386 0x25f442187e11302 0x3d407580f112da 0x1f8612680db01e6)) (q (w 0x26540d382c71201 0x26741b0879f1246 0x211459883ef07d6 0xcd441c8aa1169e) (w 0x2ed60be81c10746 0xb0c1f78ba91b05 0x18d41d58b2f12ca 0x1e7c39689a1132a))) (q (q (w 0x1b842ee4ba98f16 0x69c49185630eb2 0x26542ca82c71202 0x26843ca87931302) (w 0x211c4768d3d07e2 0x2d3c6038abf1136 0x1c8c1b1882b1066 0x25f45d4899d1662)) (q (w 0x5f45da896d01f6 0x1f844a0824d022e 0x1b867e1897101b6 0xb0c1a88a9112c9) (w 0x26040c48ba89523 0x25047e189710f42 0x2a441f74ba98fc2 0x2a844ca884507d6))))) (q (q (q (q (w 0x26841d183350f26 0x3bc7e4896d1086 0x25c40e080fb01f2 0x1f844a080db1f86) (w 0x2ea44ce86e112d2 0x69c1b489229523 0xb1c422890107d6 0xe8c61587ed1542)) (q (w 0x25923f6c17d0382 0x7a419089851cc2 0x2f34181884303e2 0x1fb44b680f701da) (w 0x1fb60be898d12ea 0xc0c4278de30641 0x2f8469e896d11f6 0x26543c989a10756))) (q (q (w 0x704548897d0fda 0x25047e189710386 0x267437089690fc2 0x2f72370c17d1752) (w 0xda4163832d16b6 0x26544d089231202 0x1eac3ca81ab036a 0x7040be86e11302)) (q (w 0x36c7e189710386 0x2ea44ce87e11282 0x936042824d022e 0x83c196cbc30641) (w 0xc0c4c781bd067a 0x1f8633482468dc3 0x3b442147ed809a 0x12523f6cd510fda)))) (q (q (q (w 0x166c64083511a1a 0x3afc4c089950312 0x12564b2872d1d3e 0x25c44a089a10fda) (w 0xf4414e829707a6 0xcb41cc83bf1a02 0xcb618181bd131e 0x3cc4a083ab0929)) (q (w 0x268454787a312e2 0x1b844c781bd19fe 0x1802196c72b065a 0x308c68e44958d02) (w 0xc0c4c781bd01f6 0x140c39a88d0837b 0x136403387dd1042 0x231c11986eb09aa))) (q (q (w 0x228445186ab103a 0xb0c6d788c91152 0x25944c487210d02 0x32345978651130a) (w 0x1cb431a81bd12fa 0x1e5c3c98971132a 0x40e181c10e56 0x25d40e281bf0006)) (q (w 0xe196899d131a 0xe00183df1301 0x6f64a0839918d5 0x22c447b8d3d0eea) (w 0x7140e086a90c3e 0x30846d742338e66 0xb0c39086811b06 0x194c3228965130a))))))) (q (q (q (q (q (q (w 0x301454746e18c6a 0x25f445880fb11ee 0x262435482330c3e 0x25c43d589950dc2) (w 0x1cb463c872b0c6a 0x1ccc18181c50382 0xcb44ce80031342 0x1dd42cd81bc8467)) (q (w 0x187c45888f718e2 0x6f60e281c10d52 0x6f4370c6631329 0x267439983030c6a) (w 0x26241198981065a 0x6f639680031342 0x23a449185630e9d 0x36bc3dc88a7153a))) (q (q (w 0x261439086810e56 0x18d43258645132a 0x8cc4c081bd0e5a 0x267400189a10e66) (w 0xe4cc8303065a 0xfaa0dec3031445 0x3ec7bb42338302 0x13f40da80c8865b)) (q (w 0x1f7607d81128c97 0x1b823f6c2c31b05 0x7140e0861f0d52 0x1c7419146e18c6a) (w 0xe6461689a09087 0x187c77c86a70d52 0x250635e8c2c9203 0x25924bac72b1331)))) (q (q (q (w 0x17dc6ef498d8fda 0x18d43968998931f 0x268441b89949523 0x1e8c3c5879f12e2) (w 0x25b44cc81c30382 0xe54889750006 0x259241bce090c3d 0xe4cc8003165e)) (q (w 0x1dd24bac5571679 0x2ed61d28ba99076 0x25c25eec7150a6d 0x16246384be99d66) (w 0x26843f68be8980b 0x228440e8b6b0dc2 0x1c8434086011152 0x25944c48995130a))) (q (q (w 0x19a432886630cba 0xc4ce81c5037e 0x1e5c4b840038c6a 0xc39647ed9342) (w 0x31c478089888007 0x164c3b94be98ee6 0x390c4b84c138e66 0x31ae2bb85169843)) (q (w 0x2ca268ec50b1a49 0x329a692c79b0d7a 0x3b446758c0f077a 0xe0018998994f) (w 0x1814300868b0841 0x1c8c0e281bf0002 0x215c548800312d2 0xdbc18c80d90fe2))))) (q (q (q (q (w 0x6fc00280010386 0x228c00189690e46 0x3c544c28315169e 0x25a439181bf0386) (w 0x222c2808b4f0006 0x71400189690e46 0x1a044ca40018386 0x197c33289851b5e)) (q (w 0xc4b487230c6a 0xc5988968800b 0x215e3618f968fe3 0x2664548c7970e4d) (w 0x1ccc4d087f112e2 0x2d3c3f84d618c6a 0x1d2c32e8dae9bbf 0x1c8c0df81c3062a))) (q (q (w 0x2a446b0800312d2 0x1ccc4d08ddf12e2 0x44cc8b4f1146 0x307c37087ec8003) (w 0x19444b289851312 0x25a40e08b2f0cba 0x2054395872d0006 0x1d2e4cc8001115a)) (q (w 0x389c4c486e10e59 0x1d2c4ca8e2b1342 0x64cc8001115a 0x1a823a5c35116cd) (w 0x22ca3f6c4a50502 0x1c943708319180e 0x197c32989851312 0xc4b481bf0386)))) (q (q (q (w 0x2fa44c246e18e5a 0x2afc18c87010e4a 0x360c40a8813169e 0x93437089650586) (w 0x26844ca89710b26 0x3ec475f8e7f0e56 0x6fc0e18e9f1302 0x44ce800312d2)) (q (w 0x34c2000c72d0c6a 0x12ec2f946e18d8a 0x600089989303 0x301c476897517bd) (w 0x268439183631662 0x25f43cf8793133a 0x2c8400189690002 0x2e9c3024a919842))) (q (q (w 0x1aa430f88ad1146 0x26144c489a10e4a 0x1cac32f86530f16 0x25a40e281bf0382) (w 0x18d454889950006 0x2686000897d0a0e 0x25f407d80850e55 0x24044b640858002)) (q (w 0xc4c0428989049a 0x2a845b588310c8a 0x237c4098819130a 0x25c416183611b06) (w 0x248c4d089651cfe 0x6fc0e181c1168e 0x26540018969038a 0x44be85071522)))))) (q (q (q (q (q (w 0x1fc44ce40018c6a 0x144c640038002 0x20540018831114e 0x18d454889951bbe) (w 0x1caa000c001133a 0x1cb400089711f86 0xe0778f908003 0x1b62000c0011331)) (q (w 0x1637b86ff097a 0x2160da84fd0be1 0x25020dfcc7718e1 0x18ec6ba41c18f1a) (w 0x71631b8daa8387 0x2432126c7251249 0x1cfc59f47f18302 0x243600b8d1c9203))) (q (q (w 0x399a491c7211bc9 0x11f473749258e7e 0x25963918b8e9283 0x356233bc7990ced) (w 0x63c5f349698f1e 0x25c62448e1692db 0x329a4bec1891cf5 0x1c846f349858f36)) (q (w 0x263615f8e509313 0xbd2376c79b0dd9 0x1722179c2f304a2 0x35f217ac5c508f6) (w 0x1e2c49245c58c72 0x24963918bc48b93 0x17d40eb87250c09 0x266600c8e2c932b)))) (q (q (q (w 0x26762c188791681 0x2efa4d0c7ed02ad 0xa241a380cd0092 0xccc1188319062a) (w 0x300440e8c07179e 0xd1e000820305f2 0xd1c11882670629 0x80c17c881d180e)) (q (w 0xa4471b823084cf 0x171410186391ba2 0x12406687ca868f 0xc643028333004e) (w 0x204c5a788a31542 0x189c17c8725102a 0x18e40eb85f50652 0xc62548c0010406))) (q (q (w 0xbe46038267003e 0x1082133c3290c4e 0x181430080230922 0x2a4411a82671152) (w 0x18e4392882510b2 0xbe41a385f50406 0x42e2867103ae 0x1cf42828710868f)) (q (w 0x21a442a84208a0b 0x36a239ec4910e23 0x9a41a3873d0a0a 0x22a430286010922) (w 0xca4313872504ce 0x8c42e286710966 0x18e431182350082 0x99e00085f50406))))) (q (q (q (q (w 0x1812259c1dd0631 0x141639283191e5a 0x3a0239ecc090c3d 0x1cfc38f48598536) (w 0x15dc0d885f29523 0x23020d8c7b109ee 0x2a1a598c0f901de 0x64c0984b3f8e56)) (q (w 0xcca098c17902f6 0x1aea5a0c0df0602 0x1c745644b67851e 0x161c28d4b8f9a9e) (w 0x11d623a847f082e 0x11fe2cd85951485 0x11fc4a8859312c5 0x146e108824088ff))) (q (q (w 0x2bf25dfcbcb0235 0x2cbc5274bc587fe 0x364c3408af697cf 0x1a9c4518abf0c06) (w 0x17741548897112a 0x180e0be83e307f2 0xef45428a31167d 0x17d430184050ece)) (q (w 0x1a8453f8a6909b2 0x2e0c31a86550b2a 0x98448d895f147e 0x14c02c88e51646) (w 0x6cc0ce893b01f2 0x29d452e89f302fa 0x2cbc6288b7d0226 0x107c20b855700fe)))) (q (q (q (w 0x78c70c85190a2e 0x1c741838305039e 0x38fc64083270e2e 0x3bd2301cf0b0642) (w 0x29a434088e59db2 0x1c84333865514fe 0x2974542893b0ac6 0xd4411f8117178a)) (q (w 0x180c0e783810706 0x8fe0f58b8f17ce 0x8f61fd823d022d 0x2cfe11e807f048d) (w 0x2ca423d845309fd 0x3bc1508213093a 0x29d451482610a16 0x6cc1ff80590e5e))) (q (q (w 0x2cfc11d81170226 0x71c0f5823f047a 0xe041b9838306fe 0x7ae5c78be70c06) (w 0x1bc591851b04c1 0xc1c24e84750902 0x7ac19181cb0e3a 0xdfc1c183730702)) (q (w 0x7ae5f38b8f0c06 0x8f647f818d1241 0x8f40c1818711f9 0x8fe4c085ec847b) (w 0x322a23ac78b1775 0x391c1f444ff8792 0xa8c13e8fba8a37 0x5d4593815102a6)))))))) (q (q (q (q (q (q (q (w 0xcbc02380e882eb 0x17429d40e98662 0x31d43bc427d80b2 0x124434287fa8547) (w 0x180e00086050c02 0x1d24c0c4471905 0x16743b940758856 0x218c21f4b238e72)) (q (w 0x16742cf87fa887f 0x213c1f44b278002 0x404e4b3f91da 0x2e3e0008c72813b) (w 0x325a256c0010959 0x46b64bc58002 0x2f660008bd897cf 0x1a3dfc0010f7d))) (q (q (w 0x43e140078002 0x1f3600087cc8f87 0x1f2a3e2c0010f89 0x441247cb8002) (w 0x28600080a0904b 0x208a413c001104d 0x43e448238002 0x93e000824e8f93)) (q (w 0x37123fdc0010ff5 0x47764be98002 0x25ce00089729813 0x170a000c0011d19) (w 0x3e5452d4c218a8e 0xd40fc4c7394fe 0x92423586910d32 0x3e0263ac6670df2)))) (q (q (q (w 0x1fc63a8e1f0ada 0x19245104c7594fe 0x85c2ab8485048e 0x29a42ee87fb00f6) (w 0x1b7c35787bb1236 0x1b6c15f82c71d96 0xf8c54289f318ea 0x1a9c0c485cb0ede)) (q (w 0x1cc46bb8a930ce2 0xaac1c887770e76 0x166c1d587790516 0x194c32f8a548c93) (w 0x1b7e79b89388cbf 0x29aa63acf37126d 0x29a2641ca811d96 0x29fa645cd050caa))) (q (q (w 0x28fa645cc8b0cce 0x10ac2334c978fba 0x36c6a68531086e 0x2faa64bcc970226) (w 0x1ddc3808c270312 0x325a653c3ab0b36 0x322a64bc59b16ca 0xc341948c970c92)) (q (w 0x226c4228875152e 0x166c0c483eb109a 0xaac64546498756 0x2f6c0fd82450482) (w 0x73c2cd864913e6 0xeac1f588451542 0xc52324c07f0312 0x1ddc3808649105e))))) (q (q (q (q (w 0x381c1d5859b184e 0x171a324c3ab0312 0x20be29c84c10a8e 0x29fa4c7c647131d) (w 0x191c32c8a690d52 0x297478a8719175a 0x166c3bc89bd03ae 0x2d3c18a81cf0756)) (q (w 0x62432483eb108e 0x166c3bb8701184e 0x195c39646498756 0x1de43538bab1906) (w 0x20925d5c59b0756 0x25e473c4c838f96 0x2eac52f81d7137e 0x25e62e5876f07c6))) (q (q (w 0x14f4321888f1109 0x14f444188689757 0x197c3964c8b89aa 0x197c77589b28cbf) (w 0x166c1d587791d96 0x325e64689b28cbf 0x31cc3cf86650e5d 0x57a32fc65f192e)) (q (w 0x1fba067c0cd019e 0x48606c81210fea 0x1f240ed81d10cbd 0xa4c3bb873b0ce2) (w 0xeac3bc818902c6 0x135c052465f8b36 0x1143e287e710d2 0x197c43f853d0a62)))) (q (q (q (w 0x12dc09081390bba 0x2a5c0af81630526 0x33c43a80250ce2 0x35dc3ff89790312) (w 0x2a4c3bb873b0ef2 0x3d1a022c3ab0b36 0x1adc0ed81d10c86 0xa4e45f86711046)) (q (w 0x18fe0f0863f046d 0x17fa321c8b5100e 0x190c2ffc1d70c82 0x92c35a828b051e) (w 0x122c26b80670526 0x12bc6eb8d7910d2 0x22d442987db0ce2 0x21a425b81608527))) (q (q (w 0xa4c2ee85610272 0x1f143e587cd1022 0x309c4fd852901c6 0x1c046bb87790ce2) (w 0x3643bb873b0e0a 0x166c0c480cf0fde 0x21fc29e80250756 0xa2c2ff863e8527)) (q (w 0x122125c24b0d6a 0x1adc0ed81d11756 0x2024447824b1046 0x14f444088851106) (w 0x322c40f848b090e 0x48409c85dd095e 0x11c01e804302c2 0xa4c42887bf01c6)))))) (q (q (q (q (q (w 0x1c143808671008a 0x6240678b6b004a 0x1de46bb87ff1542 0xeac2cd87770e76) (w 0x228c40b889b0722 0x21144238849109a 0x329c1d5818907d6 0x309c0c48c490c92)) (q (w 0xeac2cd87770e02 0x10e5568340807b 0xf4022ce0511f5 0x1be201ec1890756) (w 0x20da024c27b04de 0x33e2fa86a90c6e 0x2032090c7bf0fb5 0x82a09cc1e10f96))) (q (q (w 0x1de20b0c823101e 0x5446b41e18b26 0x82e5258019001e 0x187a125c7cd08e1) (w 0xa2e5b583330e1a 0x1ad41d98ba9179d 0x40429b4293840e 0x75c18c44b78a1e)) (q (w 0x18fe3708eba8bff 0x55a320c49908c5 0xcfa321c28104fe 0x4e2324c71d01f6) (w 0x4e618a8317004a 0x102613f82750811 0x197e2c8858b10d1 0x25a35bcb590f11)))) (q (q (q (w 0x2c7c54546e18502 0x3c5a3f3c3a30662 0x3ec1a047f59db6 0x203607681109013) (w 0x2aba408c203179d 0x1aa4477481f8e66 0x214e32c860e90a3 0x1fea440ce1b0c49)) (q (w 0x117c08b48858d12 0x22d6112833c911f 0xc541d7826d068d 0x2a845a782f91022) (w 0x228c300881316d6 0x18e42fa81d7102a 0xcf4439833e84db 0x22fe07d834290e7))) (q (q (w 0x22d2477cc650c01 0x3db245acd2d0606 0x164c62d497980f2 0x1ebc538820b0d02) (w 0x120423e84790f5a 0x11f6136823088f3 0xc520dcc1b90be5 0x75c17c8239174a)) (q (w 0x1f3421f44818e4a 0x2e9621a8614887f 0x45a509c0db1425 0x2eae03e8ba98366) (w 0x44a632c0590441 0x3ec08a4c7381de 0x3940c48e589917 0x69c0874ca78b26))))) (q (q (q (q (w 0x353e1818ee09a3b 0x356655f8c27065d 0xd0a6b0cb710a6d 0x16fc3c44d6d81e6) (w 0xe8c1d2895b14fa 0x19e633c867d0732 0xd0a6bac17d022d 0xd7c4134d7d820e)) (q (w 0x2c1c1f44d8386a6 0x214631b88509b27 0x80c0eb872508f9 0x1f34431447d8c72) (w 0x4840334da9887a 0x36ae2b18e488243 0x202e0ef880b1045 0xe944ad8d7d13dd))) (q (q (w 0x14ea6bec3990756 0x1747ab4daf81ea 0x374641388c29b8b 0x341a6ebc6ad0ff5) (w 0x502455cbd51156 0xd1a0a0caa10586 0xd6c0eb8ef516da 0x1c8c34089e306da)) (q (w 0xcc4066813896db 0x82417c8811062e 0xd8c5ed8bf90236 0x301c60087330e46) (w 0x207c4798aa511f6 0x8b430f40cd874a 0x26e445188af1dea 0x304c33488f311ea)))) (q (q (q (w 0x1c84396863508f2 0x29c435486810bea 0x4e63cb8a7d0f5a 0x23a45b588a51cd1) (w 0x11e62fa88e111ce 0x11e43a7c9750e9d 0x4e451d86691372 0x1ccc39687210c6a)) (q (w 0x1eb453886a90d02 0x1cac532879714fa 0x4e673f8a7915de 0x292a4dcc6691371) (w 0x1cb209cc13918f2 0x197452c4a71995e 0x2ef209cc72d0272 0x100c41283991c66))) (q (q (w 0x2aba5dec35106b6 0x23dc08d86e507ca 0x2dac4588aa5118a 0x1ccc3548681115a) (w 0x2fe60fd8d7c87cb 0x245a4dcc9b90e59 0x245e0be81911d46 0x35f46b085891a05)) (q (w 0x358c64989d4995f 0x19b41018b6d11de 0x1c842fa82c3143e 0x155c69a466d8d02) (w 0x353c1a883991e0a 0x26444ea8c81116a 0x18d412e866d13de 0x26e453882c30456))))))) (q (q (q (q (q (q (w 0x197452c865114ca 0x4e450389170e5a 0x1c743b085168cdb 0x10ac76a8ee1064e) (w 0xe646b64a1f9ec6 0x27bc0fd895b1a9f 0x11f4455897d1a06 0x164c3958a1f13aa)) (q (w 0x29e47d88a7d0d52 0x18d412b89170cda 0x281c4dc82c30456 0x19445328a710272) (w 0x95e396865d14b2 0x80c69a8c9311dd 0x1c842fa82c30cf2 0x19b64c889d50d02))) (q (q (w 0x19b44f780fb0379 0x29e44ba899113aa 0x194453289b90c6a 0x95c51d865d14b2) (w 0x281c48b872d14e2 0x39f40e141bd8272 0x9f2336c2c30cf2 0xd046868c9b0b12)) (q (w 0xc0c1a883990e3e 0x264c33e8c81116a 0x4e4503867b04ba 0x299453889b90456) (w 0x22ac0fd8cae84bb 0x27bc07d825d13aa 0x3ec453e86a90cda 0x95c51d8917037a)))) (q (q (q (w 0x194432e8a6514b2 0x26e4161872d0c6a 0x6f65388139140e 0x95e34286830ff5) (w 0x9760de83df1495 0x18d462d865114c9 0x4e450382c30e5a 0x29c452c86811372)) (q (w 0x6f45258e9f14f2 0x712336c25d14fa 0x14943288a6507ca 0x4e4503872d0c6a) (w 0x19e612e8a7d14e2 0x29944288bf91931 0x19b433c8a3b15de 0x29c41618e9f14f2))) (q (q (w 0x292c4dc8139140e 0x296412e8a7d037a 0x6f607a81108273 0x4e6396865d0271) (w 0x9760eb87250629 0x46a336c3a51cbd 0x2c641f44679967e 0x75c24a467b903e)) (q (w 0x1dca24ac7230bea 0x30f233ec5970d66 0x3f6285830b01fa 0x31c248bc2c307d1) (w 0xe7c412495b8e66 0x32ac55749918752 0x26e601781169327 0x187a4eac06b1689))))) (q (q (q (q (w 0x1aa463889ef8e0a 0x287e2ac87fa940f 0x1f1251dc07d0191 0x1fbc06c4a4b81ce) (w 0xa4430f40d98f7e 0x8b418a428d851a 0x300460383e9179e 0x1c3f947ef909e)) (q (w 0x3d479a400781d2 0x1fce0c88f3c81d3 0x29d252cc19d0805 0x74c41241398272) (w 0x1cdc3a84a6590ca 0x75c1b0831294e3 0xd7c0ed831294eb 0x8b61168d0694f3))) (q (q (w 0x22ea53ec2ff1049 0xe046b24b3f80e2 0x29c61ab8a7097f3 0x324e1c187a90819) (w 0xcfa5fcc1a917f1 0x37cc19f4c9b8786 0x7241304caf8e62 0xcfc1a083b9077e)) (q (w 0x7c6f74d0d8272 0x35b618183409acb 0x208a6bec64d1e55 0x6dc64942af855e) (w 0x36b639d8dac9927 0x2aa26efc6b10ef1 0x1852554c2f903a2 0x75c5544de38d3e)))) (q (q (q (w 0x37960d58b2a9553 0x8d2157c2b9055d 0x208c15782870242 0x208a143c3910f8a) (w 0x8c2157c39d074e 0xa1e1c88be7050e 0x2ee0a1813d0175 0x4f6197834911a1)) (q (w 0x248215cc57d1bc9 0x12443754349833e 0xc60188a2a9bcf 0x28ae6bc8de708e1) (w 0x187a6f3c3c31b4d 0x72419e4def97ce 0xdac1894df38396 0x80c3124e0583a2))) (q (q (w 0x381e07b88ba8c4b 0x101a6c3c0df1b0d 0x322609c81b71912 0x9821dec1390779) (w 0x4e405442618272 0xeee09c83ba8153 0x2ca246ec13911b9 0x4e41be4b298272)) (q (w 0x304609c8c1086fb 0x303a5e0c1391781 0x4e41ba4c0f8272 0x2fc609c8bf086eb) (w 0x32ca654c1391951 0x4e46734cb38272 0x2d3609c8b4c99cf 0x34aa5acc13916b1)))))) (q (q (q (q (q (w 0x4e46984d2b8272 0x2f0e09c8bc29a63 0x2f426a3c1391a8d 0x4e45bc4bd18272) (w 0x3e09c800e96f3 0x2d0a667c139199d 0x4e46b94b438272 0x5609c80149ae7)) (q (w 0x38a200cc1390031 0x4e473b4e098272 0x1bb609c86ec9c2f 0x33fa70dc1391c79) (w 0x4e44c24cff8272 0x348e09c8d22930b 0xfca665c1391995 0x4e45f143f38272))) (q (q (w 0x37e609c8df897c7 0x3ef20d0c1390341 0x4e47dc4e298272 0x38de09c8ec09c5b) (w 0x5d271ec1391f6d 0x4e44cc41758272 0x349609c8d249333 0x18fa35bc1390d6d)) (q (w 0xbfc09e41398272 0x1aec15886ea827b 0x3ac45d463f8dc6 0x339e3d88ce69c8f) (w 0xcfa728c00f11b1 0xf0618180f30782 0x209272cc2c30dd5 0x334c46a4e5f8742)))) (q (q (q (w 0x6400a8e5099a7 0x4c0e48cd29ca3 0x334e00b81cb001a 0x398600780191125) (w 0x3c0a58dc19d1635 0x39a65e18e6787ae 0x982737c5f50c01 0xc145fb4e7787ae)) (q (w 0x39f61b187589cf7 0x249a740c7090629 0x3a043a94e8d86d2 0x3b062fa86049d03) (w 0xd265b183491265 0x2d8e0c9819b11f9 0x2d8c49081a711fd 0x2d265a489269da3))) (q (q (w 0x39a63c68e6915d1 0xfca303c6810c0d 0x6944a443f399a6 0x13e627c89049db3) (w 0xf2e1e883cb04c1 0x114c26084c30f01 0x5d609281749dd7 0xc52703ce0713e9)) (q (w 0x2f3a776c35f03b6 0x2d9e35d8b670742 0x982730c0151cc1 0x1ab43744ef98772) (w 0x3b6676c89e69e17 0x3be20bac0eb02e9 0x5c0ba4ef9877e 0x3c5e0cf895482eb))))) (q (q (q (q (w 0x7ec10b861f14c5 0x18b2795c6730ce2 0x6ac0884c95992a 0x3d1e1e98e289e5b) (w 0xc0c6118d0d17a1 0xc845e18c589eaf 0x246048814e9f03 0x21f445888f9140d)) (q (w 0x3c044e8487b90f6 0x46a3b9cc710ee6 0x3c45144acd959a 0x15ac4bd4f0181d6) (w 0x9845f98cd09f17 0x16942bd897a99a3 0x13f42f94f8f8b5e 0x3e5e2d8897a9f23))) (q (q (w 0x1bea74dc12d1d35 0x16e44bd4fb78d8e 0x32ae3548caa9f73 0x14c27ddc2c71a69) (w 0x10dc2984fbd90ea 0x3f0e07588d49f83 0x1a8a606cc0d1895 0x3f163098611093e)) (q (w 0x343a7e3c84f119d 0x9943724fc9858e 0xbfc74e848c9f97 0x81c30f4e9d8e76) (w 0x1a1c4424fcd8d5a 0x3f3e07588d8910b 0x45a7e8c7050c05 0x12bc3724fd38356)))) (q (q (q (w 0x136448d4fd58dd6 0x3f6615983ee9faf 0x3e2a367c6cf0f11 0x16bc4bd4f8b8af6) (w 0x17047dc4fdb8b4a 0x29341ef8a829f73 0x3f7e07588cc9fbb 0x114a723c0f11c8d)) (q (w 0x3f86233846b0972 0x1e227f1c6a70c61 0x25ea0bcc179054e 0x3c47e14fe589d6) (w 0x3c407588c09f87 0x3fa67798d069fcf 0x9147f5c2950451 0x13142314fed8492))) (q (q (w 0x2ff61e78bfc9fdf 0x3d227f8c4e512f5 0x17ca7f9cbdf1582 0x1d1427f44f189e2) (w 0x17c424c8f7f12f6 0xf242d981a50bda 0x3fd62d2897a89ff 0x5422d9c5b31eb5)) (q (w 0xdd42064f5b8252 0x10e41254ff78352 0x10dc7f1424b8876 0x3fe626c86e89fc7) (w 0x3fee0c882c707dd 0x25ea7fec0ad0191 0x293a2bcc5690af2 0x3944f94fff995a)))))))))) (q (q (q (q (q (q (w 0xb1c761500192be 0x397e1cd8e5ea007 0x3b22802c6c91775 0xb1c68250078756) (w 0x1a7e34f8b10a013 0x291a805cde7150d 0x2dac133500d9d3e 0x2aa60ea8aa8a01f)) (q (w 0x403a808c65d13d1 0x180445488a1103a 0x403e17c85f503ae 0x35ba09ecaa10279) (w 0x404e39f8783098e 0x405619e87d910e5 0xf5c5e1869f1a8d 0xa8436a469f9ade))) (q (q (w 0x35be35f86309a8f 0x275a80bc6990779 0x1afc37e50199a96 0x1ac43578fd08dfb) (w 0x3f466d687790eee 0x1af40e090170ded 0x1c451450179a46 0x10947cc8998a037)) (q (w 0x184430787411c36 0x1a4466c8e230e26 0x1b2e3658eba9333 0x118a5b2c07f16c9) (w 0x2afc5034e238986 0x32543174ebb96d6 0x405e3269016992b 0x34c41c383bd0d95)))) (q (q (q (w 0x266632c89988d97 0x1a726b7c4431add 0x138437e469d884a 0x407634c82608dfb) (w 0x2aa80fc3cf04c1 0x1e480d40ab85aa 0x3c1e35f8f06a037 0x1bd2737c6391cdd)) (q (w 0x2c6461346f58d8e 0x2e84811c3eb2043 0x15c43b55025874a 0xf3c73b50278e82) (w 0x40a655f8b169cef 0x3cd2815c0f3021d 0x2a8455c502d81e6 0x32966528ef4a05f))) (q (q (w 0x40c6408883b1d91 0x69c6218cbb0229 0x1d9424d8a20a067 0x40de54d8e58a06b) (w 0x17b26ebc6ab1bad 0x74418a4ff59fea 0x40ee03c810ea073 0x1b82810d02117d5)) (q (w 0xc0c67d44a5894a 0x33ee0798fc28dc3 0x26526b7c64d1add 0x1e9415c49958c72) (w 0x3c1e3268f068573 0xf92259c7250965 0xe4409043e58c6e 0x10fe208843e8243))))) (q (q (q (q (w 0x3bb224ac6370929 0x1c843034eed8e4a 0x30466088cd08c0f 0x3a421f9c32907e5) (w 0x1c8c73e4cd18e46 0x312e3908c4a9cfb 0x132a748c0111d35 0x1e7464444cb8e46)) (q (w 0x39ee1818e7a9913 0x95a442c66f1109 0x104412542578cde 0x10463ce84fe8497) (w 0x2f4227fc6711bad 0x18e44554bd19a5e 0x32be38b8cae9157 0x403a6ebcd2f1f01))) (q (q (w 0xebc74e4e9b8c72 0x329631b8ca49d3b 0x11e2133c1d704cd 0x5fc05044798c76) (w 0x28ae2078a2a8143 0x145a301cdc90c05 0xe3c2c183210e3a 0x9b6392826c9f03)) (q (w 0x28aa74dc7251d35 0x1a7c5fb4a2b9b02 0x3e345968d068d3f 0x69c08b4bf783f6) (w 0x3a5e0cf8e969f87 0x20dc47d870d1805 0x3982601c6a91d92 0x1d0c80e500f89ce)))) (q (q (q (w 0xdf43a1c7690eda 0x40f632e8a60a03b 0x20ec81fc5a1200d 0x2be440850419572) (w 0x2dac40c826695f3 0x188e2948622a087 0x411641c88ad066a 0x4102823c83b1571)) (q (w 0x169c7cb5041874a 0x4076733901c9f2f 0x3a824c07108d1 0x2c42825c4eb09be) (w 0x1b246904b119b2e 0x18ec1184d218b82 0x1aee6e886ba9b2f 0x3fd26e8c1851235))) (q (q (w 0x16bc74a4ff5847e 0x3ffc7fa8579209b 0xfaa2bcca4f0f1e 0x2a846ac4ff5a042) (w 0x3ffe1bd8d709ab3 0x1b3a34fc78b0d3d 0x43a1ebc5c107ae 0x20ec19a46cf80e6)) (q (w 0x179e2f38116a043 0x3df2827c9ef155d 0x1c6c19f4f7d89be 0x268c35e862ca0a3) (w 0x3f3a829c1c9039a 0x36c7c34fcf81e2 0x30f62858c3c9f0f 0x29e418981dd12e5)))))) (q (q (q (q (q (w 0xfc10649738e4a 0x2882106cc1f0472 0x15fc7304a798e82 0x142c5a350558ada) (w 0x41661e19012a0af 0x17b2365c6cb15ad 0x2b644af8cad1f2e 0x416e5058a4f0f52)) (q (w 0x286e39f8a1b1575 0x41760e581c90681 0x2eb25b9c1fb16e5 0x384282fc5f70c8e) (w 0xa5c1304e118ada 0x1d04587897a852f 0xd9441250618e2a 0x1ce42a2506386aa))) (q (q (w 0x20922a2c59d0a06 0x17fa2cec35906d6 0x404c70845ff8e4a 0x14745128ab6a0cb) (w 0x2512c583168e 0x189c17c81d703a2 0x11dc2e140018652 0xe4406c41d188e6)) (q (w 0x419e2b087fa81b3 0x41a616182c71209 0x27e26d1c0e71b45 0x64241841b082e) (w 0x2caa4fcc015001e 0x24ba835c7a50aea 0x209c6fd506d98c6 0x237677c88dc9bf7)))) (q (q (q (w 0x167406a80d70f95 0x364e6c9825c8b3b 0x17fa837c2f904b9 0x3d4c41c8137169e) (w 0x41ce2c18152a0e3 0x26f403f86550491 0x41de5b58346a0eb 0x3824564825103e9)) (q (w 0xc847ff87170e3a 0x38261c18999064e 0x2fa2259c0d70965 0x14525f4c31305fa) (w 0x99a7ffc56d0a12 0x206445885ff01ae 0xbe441c883d169e 0x2e0e03f8b8284cf))) (q (q (w 0xcf283cc19d1995 0x9541f0507b8e3a 0xef409c507d84a2 0x9c437d4139870e) (w 0xf6283fc4bb0d32 0x17fa1ecc25104aa 0x22a440e8c071aca 0x18e40eb8e9b1cde)) (q (w 0x3a6e10182f90e4a 0xbe474d8cb104b9 0x3c8e2c18f229963 0x2aec510849f0a39) (w 0x107c1264abb8e7e 0x34c470d8fb6a103 0x41fc5dd437786ee 0x399a716c6c31c5a))))) (q (q (q (w 0x34c43a14e678b82 0x3ede1e48f248e87 0x8fa54cc1b71531 0x15d4304507f836e) (w 0x420e241841a8c13 0x32c2842c2d31a61 0x399c80f4af995f2 0xab41f74e679e4a)) (q (w 0x43c2858ec4a03f 0x105a843cf050a2e 0x421c28e80f101d6 0x42262c190879e0a) (w 0x407a37ec64d0df9 0xb54130501f8752 0x102620486a0a117 0x247a846c07d08c5))) (q (q (w 0x423e5418ced1d86 0xc82848c07d08d5 0x80c75d4ead9d5a 0x38fe71f896aa127) (w 0x254a84ac1fb1d75 0x3cc7ab50979a76 0xfac15f8e5ea133 0x33cc449509b87e2)) (w 0x679c1951b4a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,15503909011),(2,633902075796053850299794063534),(3,51509329287318229683920250671667920900),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,515044718053547161499015979150),(24,98967322140813),(30,4685909879624235917343),(33,8781695141205171814550),(34,1724914395572043808),(36,8892402627796626940069),(42,113260906135695),(58,114362498031749),(65,33852911673054519103692804),(66,1153054010859307153),(70,72845344589573134576918664),(72,6936754982421794078853),(78,389300641935207681905832873525591345864708),(80,389300641935232441916208542080267184160785),(84,4422080338314117699579800034803847),(85,72845455265533977341075592),(93,673467491848248150193405566990),(96,57128128270896396512624776),(99,106389051217826614702506001),(102,314474553079777614694311190581),(103,38387564200851427920691238),(108,126112335646474244),(116,14429708433),(126,100615985537171),(130,122060220391559),(132,122060220588167),(141,14020088513050473963580),(142,70428452356703584127434902),(144,81073589989720068),(149,986386185466331283),(152,549711270910478344306795102350),(156,9408979020801700765858),(158,124825870961233410323308582),(160,11474383756343523115049),(176,262460819745340580137078677510),(179,62870636590030026458628232),(184,9408708759741464232078),(185,549707643026093256057979797638),(186,8191345248616664244371),(188,5172633491494854327299237135769750),(208,58337681405932862709162129),(215,1013431976714281105),(216,132506252222621),(220,9445746396615688069265),(222,14429716639),(223,13245334269153927553118),(224,1148557009375518910),(225,108203546837467422882455593),(226,13208440776058035019846),(232,1008928926440464542),(239,10773132750418941878276),(240,14093884489946423287870),(245,123158255804585),(249,810742502202318980),(250,1026915284316102788),(251,1026919682362613892),(252,1026919682631049348),(261,1008926177124515936),(262,27041058653990799869635227655073473096724599087140),(270,8892375605650314944687),(272,819750800968704134),(273,1035927981531660455),(274,1035923583082487942),(275,1035927981128999046),(276,1035927981531652230),(278,886398317425758372751909134373),(281,11806208975238779363357),(286,711654512695975969),(287,1153045214430617760),(293,262474421489161483201370275844),(294,107598382910851808959569961),(295,1769972931565568044),(299,279807395833728110513388732462),(302,11363649245956354228265),(304,102266259734690),(307,93997782959210404992327709),(310,89767428043307229095829545),(318,122060220457095),(323,402911936814960922834865905627892243546116),(325,1022632168259496368033604354070),(326,13208337187768711503919),(329,4686022490505305563183),(331,860289795288826018),(335,105014636109975),(337,314470926191642825358326612016),(339,131957436235919),(343,14610298723676822274079),(348,139104395993245),(377,1080969475564830864),(378,1144037465621446814),(393,1387141674136010772),(397,14130714927699797540944),(406,15503909047),(419,886396201694690895436865437737),(420,88517128732700),(442,869298643609600157),(443,5192923329041194462796328870584482),(446,1139514621251829917),(456,67),(457,9298023808193998979227),(459,1135011022027219100),(477,869299742987010207),(478,1148524020670759074),(480,106115154485407),(482,106113543618696),(485,860288145685758111),(491,1148555357825917087),(492,864796144030818462),(493,1144019871287656606),(495,17114800353),(498,108505778346419773397311553),(505,1148557006153900192),(516,633897844408075202315341512864),(520,1148554259522396319),(521,15100797078),(522,15100993695),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,124804368744580),(528,178125984538628),(535,15369732301),(542,1468220762757849094),(543,3763487110841554223108),(551,122060220784775),(553,1035945575865442438),(566,1513271053555212304),(567,210015244607582),(568,15053020595190753755202),(570,1148557009912447198),(572,943345372953688209717109497897),(574,38387195256937462955900969),(575,1144031963700273247),(576,257522055762161382530610438152),(577,119860593524899),(582,1720444884026376251),(586,107599010140683813456879657),(590,1135030266031128732),(594,130302598054029),(598,172884213875445638383925584918761343156265),(601,11363649242107862032389),(603,122060220588179),(613,15385147558008279416877),(632,9445818456959310471328),(636,68010268698575905854128144),(639,279808000370424893023302664236),(642,257522057164172478927826354196),(646,140202431144134),(653,19647332235249081641205782),(665,69521167678161807717236870),(674,15495837029652341907482),(677,1017935026519163058),(681,1794203),(700,1148557009844699232),(718,262463237855265752723526688774),(729,9445881507354093281437),(738,13208364209366676987945),(740,1148557009912176828),(755,141302345375880),(764,15436906723),(767,11363649242107862130708),(769,3969690555134157295794631275832246199942234148),(771,107599010140684363212816420),(772,1153060609539743969),(785,108202698242201286250643479),(786,108202919607636518030991401),(787,1491011),(799,61151911480016112704235382378603331625),(800,995408230879887496),(801,1067474069577007261),(804,118211661512887),(805,8892344050210917433480),(815,119687567288493311217205314),(822,2576123542324171682469133957726216),(827,1148557009375469730),(828,309521886228262374873621823536),(829,314474553079777614144354091056),(830,14093884496543895789647),(839,307042983687519092713074475052),(846,1139538264443338957),(847,42374274431837276079937585243319869602),(848,1080994217999302828),(849,1135039063399170220),(850,1135037413527748780),(859,77078245444448234050519202),(860,13503584177088541343790),(861,311994441502579288907440308268),(864,1148557009375109293),(869,9408979015305954599074),(871,87970997739653),(872,1144046262788341966),(873,1144046262788341934),(874,1080995317645164718),(875,1144046262788145326),(876,1144045712428351662),(878,38388006967726499579748405),(879,1139542661549391900),(880,125906363785349),(886,9408979020801700700322),(890,77380144848956864553672879),(894,1153054011261837488),(904,32039854985043497856811012),(916,140754200436965),(926,886458763938104537795170590758),(929,77380587593326033643094178),(933,1153060607592603709),(935,14020493838666808852588),(939,2535603289261842429467073706270749),(941,1157564207623454898),(953,7748497031952146794153035915051060),(991,1751936540138848260),(992,67102393472023290916814995),(993,1769950938648330244),(994,1787965337157812228),(995,1860020734655873062),(996,1751958533056086060),(997,1823994134176776196),(998,1842008532686258180),(999,945855437886111891),(1000,126035128903311657187844116),(1001,12655038443398636167190),(1002,3514653),(1003,11843318661460032880688),(1004,1153027620096827559),(1006,14429905032),(1007,3350793),(1008,1121493075581255816),(1009,9445881522748665594029),(1010,9998612718994336612418),(1011,19647258425752038611853334),(1012,3318031),(1013,3481873),(1014,131957302001805),(1015,8782570580117619737042018246213673),(1016,26296534901074886576562205),(1017,11806353092076256960529),(1018,12617949344),(1019,3318043),(1020,3416349),(1021,262470492037476332793191841836),(1022,3547421),(1023,3383583),(1025,3514655),(1026,3547423),(1028,118209782366374),(1029,262460819671553603842240454660),(1030,12282232979),(1031,3252519),(1032,11437445230550093045801),(1035,3449129),(1036,3481897),(1038,3547433),(1039,14093884498193834369086),(1040,14499618272979467206722),(1041,1783483730447679532),(1042,1819512527466643500),(1043,1842030525603495980),(1046,9371909852130196578344),(1047,628941248031114869486241693846),(1050,115154169283443240294711316),(1051,314470019275912684102266372134),(1053,3137847),(1056,2576175538829575279709225532833823),(1057,14161453220),(1063,3547457),(1064,38388006967746293205024816),(1065,1085497267938148548),(1066,3252549),(1067,9445881516150992003248),(1068,1144046262788169905),(1071,3252551),(1072,3318087),(1074,14942340130748496445506),(1075,124826092304153396034289690),(1076,14610298737421724516418),(1077,126035018123768025208995866),(1078,129661795582611912733114394),(1081,8486358058452854882472),(1082,3383639),(1084,2056412),(1085,103670075013913113367658534),(1086,3514711),(1088,886432171444096440866301599782),(1089,3252569),(1090,309519165997544756919495245870),(1091,3318105),(1093,15385134060406556999730),(1094,15532708012996233412658),(1095,15637979296),(1096,80273342496875),(1097,756685010740740136),(1101,3514721),(1102,1026900988382969956),(1105,3416421),(1106,3449189),(1107,3481957),(1109,33249260523574189116170278),(1111,3449191),(1112,3481959),(1114,8486358058453056209064),(1115,864771401797632064),(1116,77077913200374231879385247),(1117,1134987379439861884),(1119,118210252169382),(1120,1143994578694602878),(1124,279807698323500495343442067494),(1125,3481969),(1126,1080944183911415920),(1128,15237560107816880586802),(1129,963850593599782998),(1130,819735405523927094),(1131,1008886589873487968),(1132,810728206269186100),(1133,657604719426961424),(1134,8523265057398753345686),(1135,279804976653788186214161260582),(1137,137454121574547),(1138,2535588436701712375976671587041316),(1143,2353026940507877404979661744947236),(1144,132506655137927),(1152,1148555906575147164),(1153,139103321735302),(1158,12148080787),(1163,11806425149670295044137),(1169,14020088513049668231213),(1170,38388006895683748747452445),(1175,126034354072493372836585513),(1184,77078319244940828349309135),(1185,711649014467035166),(1190,116011228913814),(1191,118207634505758),(1197,14093884498193834369118),(1202,14020097521897922011165),(1204,9408979020254294057170),(1206,37783433390982034291671069),(1207,1134992872366907445),(1208,37783433336941040001228877),(1209,51177428023221085793878941840464576518),(1210,1761373),(1211,1026920232789541001),(1212,15101075589),(1213,136354073264332),(1214,4685968444011913281567),(1216,127008694296791),(1218,9408924951217087725728),(1220,940942028867007175288410374204),(1222,37783212016539602115731488),(1223,130857387729111),(1224,14905541226988472623148),(1225,7748766872050630666602952947974206),(1226,13134545706772720951337),(1228,77380587593330981445533858),(1230,140754468380829),(1232,72544293960510362747142301),(1238,887309742778802308),(1244,13221757061),(1252,136351724003460),(1258,87421711687815),(1264,2040049),(1265,4612194980714644938793),(1271,13208422760010325221414),(1276,1139534415414280396),(1277,11437373174605322534943),(1283,945894393560867997995703713830),(1289,1950141655940522034),(1290,118209782030471),(1291,4686035992508094652447),(1292,9371954918370355814558),(1293,1153061709319733421),(1294,77380661434330680401559725),(1295,20771337609745775615891122542405337132),(1296,77380587633869427754893516),(1297,125356473729174),(1298,1153060608935755933),(1300,136349240836228),(1301,8276134276314787336632057165553712),(1302,1153060608935756001),(1304,2576175538829464527169595507990557),(1309,936845490254913678),(1317,119989097627488584571437060),(1324,869299194305052831),(1330,17614319690372888063741565640026431525),(1336,14020088509751603241019),(1338,93091014645392451370721300),(1340,77380587588826833874542796),(1342,14905446623357811671084),(1349,11806208974138932191261),(1350,76473782579684604398510133),(1351,104465887043734),(1352,1148557008368713906),(1353,1720444885033271358),(1354,14093884498192558907423),(1355,1720444882952806462),(1356,1148541614803255489),(1357,3023205),(1358,106115020243101),(1359,1148536116574019782),(1360,3383607),(1361,14093884498192760234015),(1362,3416445),(1363,14056855885013754445856),(1364,421971238626495623837783361260723659489286),(1365,131401304367238),(1366,1071984270166614182),(1367,14093884496544566927422),(1368,1153061708313116883),(1369,544759511306622051278887469189),(1370,115463853326531619990200342),(1371,140754468831452),(1372,11437373172956055117855),(1373,9445881522748598812892),(1374,140202162667679),(1375,3383679),(1376,3137917),(1377,314474553190408551085338230815),(1378,83021986971678),(1379,123709488226454),(1380,1720453),(1381,2056325),(1382,13614260143428863828028),(1383,2535603292889062664220725840937040),(1384,1157562001754161216),(1385,123705729663112),(1386,13208364209916567396422),(1387,1148557007965921468),(1388,1116981224716894238),(1389,3121473),(1390,1144051210187161712),(1391,1157565308677881920),(1392,1157562001888608320),(1393,2271904730338006202848682145497134),(1394,106113677393950),(1395,1153054010859307228),(1396,1148557009375428796),(1397,1148557007965921461),(1398,2576175533993503016825790451154975),(1399,2040039),(1400,9408852909568585900192),(1401,140204713124072),(1402,7932847631706153353351),(1403,141295700901952),(1404,5192923331756370241040753789149225),(1405,1148518521434792086),(1406,17181909161),(1407,140749702610984),(1408,1148518522240098454),(1409,1062975421309026473),(1410,2892097),(1411,2629941),(1412,15827743316089871400992),(1413,127008023134358),(1414,123709488251039),(1415,16980263117),(1416,9445881522749269713084),(1417,13023973324872827199510),(1418,140202162249863),(1419,14093884496543291547703),(1420,3137857),(1421,106113676853276),(1422,38388006967746293205008422),(1423,2629943),(1424,17181909233),(1425,1720444884026613847),(1426,1843405),(1427,2576128491667288936085707345477676),(1428,633901471333153050184327233708),(1429,1153054010859290784),(1430,3023207),(1431,2039977),(1432,1144032512986611838),(1433,12617949331),(1434,9445818439365111021737),(1435,968383332164452484),(1436,100617260548159),(1437,1153061705292841119),(1438,1802455),(1439,1134987379641188476),(1440,1396163716931960851),(1441,77380587498732848208527522),(1442,87421711614087),(1443,16980263069),(1444,756693250768879644),(1445,127557107761288),(1446,105015844151461),(1447,3416373),(1448,9445872508949925167261),(1449,1761415),(1450,1679517),(1451,139100503318685),(1452,1148522920622260386),(1453,38388006850631808615448607),(1454,287221736372624968617094840352),(1455,810736450055700532),(1456,963858837386477632),(1457,88521356574736),(1458,15570641059),(1459,7424129475846127265390361259204661),(1460,123705595445384),(1461,3383655),(1462,37783101291044110716018729),(1463,1720444882952871998),(1464,116010759012502),(1465,100615380688935),(1466,1153061707440586911),(1467,9224371956933029240979),(1468,9408663734191759048854),(1469,314474553079777614144353992736),(1470,12953297032),(1471,10939973686),(1472,1143997327339405366),(1473,132504104542374),(1474,1400655222401368096),(1475,309521886338902304169849667620),(1476,3121509),(1477,309521886338902304169849552916),(1478,279804976653788186213557207060),(1479,2150128559605231334346751075393563),(1480,11843332145867213127700),(1481,7895855029177391915049),(1482,10738647185),(1483,106389051217826614903808017),(1484,15369650309),(1485,14899929238),(1486,314474553411877577907929333820),(1487,11437553318590417354790),(1488,38385793119740276106379296),(1489,314474553190408538990710325280),(1490,1062975421308764293),(1491,1720389),(1492,12953198728),(1493,1581201),(1494,127558718603428),(1495,11843372712352948125756),(1496,37783433305389451108974621),(1497,15532901661179784798246),(1498,11474446838077608960055),(1499,11806208970290171740189),(1500,11806488217657465503775),(1501,1153061709319880926),(1502,79404434030883806236469449231226834069769747437486137863678820390),(1503,63145550647122476797166260155119534116),(1504,76171182117838041390874820),(1505,1139514621721690274),(1506,314470321470415540720478142508),(1507,11363716799950899028004),(1508,15385147574505182167100),(1509,107598936367221066481573924),(1510,12282405028),(1511,1396149973036736550),(1512,1144019870750777494),(1513,1126024165750956215),(1514,89464348029142593159110694),(1515,89464680070535919931039782),(1516,3969690553638714945877731433676775144420655140),(1517,11437553318590417379366),(1518,138003609215126),(1519,14020097521899197399100),(1520,38388006895662307465281567),(1521,77380144655275139454468253),(1522,8855464076159572877366),(1523,2150190453584585897409895756611588),(1524,762594036336287854582221275142),(1525,287221736446443471758726266900),(1526,633898146676441616215547707565),(1527,9445818464106941382829),(1528,633901471333153050184327495884),(1529,1148555905367113890),(1530,309521886338974364513270726688),(1531,3387442211508004882837244383600681),(1532,8412706195644597207197),(1533,38385793119740276307705888),(1534,77077212197062438848536726),(1535,103366375415972),(1536,3547447),(1537,314470925970277392872976605222),(1538,14094316844858177626215),(1539,3547445),(1540,3456759802610970310560007358970267057571020804),(1541,1148555359906676799),(1542,63145550647122476797166260155119796292),(1543,869298644079460514),(1544,77075699505508196780597405),(1545,14093884498193632993367),(1546,13614134027244725207072),(1547,9482747975546707083364),(1548,1157565308677881968),(1549,1157562001888608368),(1550,9408830389920510238877),(1551,89464680070542517336350758),(1552,8265145769249180598430),(1553,12148162733),(1554,8117414157133615865989),(1555,1720444882952634419),(1556,1873533183140954144),(1557,11437373174605322436639),(1558,1153061709319880894),(1559,1396146124611698710),(1560,1720413),(1561,314474552304843223513463832608),(1562,19647332235249081842450464),(1563,8117414157133750182035),(1564,14020088509750529458227),(1565,15790975927630359339028),(1566,801728155383677075),(1567,1148548761762881695),(1568,7674566190327676371077),(1569,1310853),(1570,1228833),(1571,11437274089915827929119),(1572,287221736446443471758726299680),(1573,14020088513050473963612),(1574,38388006895662307666608159),(1575,936835043887792261),(1576,1384608),(1577,96718234826099057001496593),(1578,11806208974137992675345),(1579,7084252354570109820981),(1580,9298023809293577765020),(1581,314474553079800153585719427120),(1582,287228385538451353318900097044),(1583,1445689568937689110),(1584,19647332212727234408218646),(1585,1802309),(1586,819750800968704151),(1587,1761476),(1588,14093884496542821785631),(1589,15101214877),(1590,8855473082259450224692),(1591,1153060604975915181),(1592,14093884496544566927454),(1593,14429610120),(1594,1139537163991171100),(1595,3137895),(1596,16711950529),(1597,1144019871287582878),(1598,633897844481704544924962390160),(1599,13171538285660035973180),(1600,12617965749),(1601,262463237744553761983627837444),(1602,14430027926),(1603,9150584977888808198276),(1604,9408852893623519715490),(1605,118209782218888),(1606,2040037),(1607,136904768757953),(1608,8486470663287281696936),(1609,1139534413736353968),(1610,76775645027646455489609894),(1611,136900472766504),(1612,38388006967746293204910118),(1613,1148524020133937302),(1614,99517749002373),(1615,11208491143),(1616,14093884498192089145375),(1617,1153045214430601376),(1618,287236245327382478658266857508),(1619,38386973832963681350451231),(1620,77378373722804218773110941),(1621,108203546882508916916019270),(1622,1153060607928934560),(1623,14094442976435948740702),(1624,6247616059698610531864942471454761),(1625,77380144655277888233537695),(1626,9445818456959444705440),(1627,14429905059),(1628,9445746396066401747101),(1629,824257697989820468),(1630,14093983877),(1631,1605725),(1632,14765072517),(1633,16711999717),(1634,136905372786913),(1635,12148162621),(1636,9445863475360914858144),(1637,9335137974922383736992),(1638,1040435979809603759),(1639,77378373745326065200660625),(1640,14020088513050138124341),(1641,140200685887542),(1642,8117414171977224282269),(1643,125355601207437),(1644,9445872513900143747260),(1645,1044962122310688903),(1646,9335174003719268483232),(1647,2535603292889062655211326757535792),(1648,15235195044),(1649,9445881521095975510191),(1650,1153027618216861757),(1651,72846082535909922618753184),(1652,1040432131183132807),(1653,9445818439364506919072),(1654,9372026932528314458153),(1655,1116971880008785961),(1656,8855256897381701705751),(1657,515036255277603405470345863208),(1658,9371810781190369296534),(1659,314474553190408551085539557407),(1660,9298023808193663434908),(1661,87421308928054),(1662,131403921899695),(1663,9408979025199076122786),(1664,100617462079638),(1665,38387453479834795660148768),(1666,2576145825245948775514051426254880),(1667,13208364209916567396390),(1668,1044962121102721159),(1669,963870386419851397),(1670,869295345343234198),(1671,2576145825245690521095919175467039),(1672,100616455241791),(1673,100615380787239),(1674,1080943079768596521),(1675,141302345474184),(1676,14130498728526183006240),(1677,96718751334932020552007711),(1678,86321730297992),(1679,8117414159882596360325),(1680,9408879922918536241297),(1681,9408924972108614082722),(1682,5172638443557316751253578446143660),(1683,9298239956233342033961),(1684,1144014365272825887),(1685,77379554359460933129224351),(1686,104465887043719),(1687,1482915),(1688,1139516821281816738),(1689,11437373174605322559519),(1690,2535581005434108737882547498123296),(1691,8855301925678172479529),(1692,314474552120375782775898505247),(1693,12282232991),(1694,14093884498192089227295),(1695,9297978754048064987190),(1696,9298194926832661831741),(1697,1153061709118423103),(1698,140200014946463),(1699,1080995317645164711),(1700,7896021713497137275014),(1701,16712081633),(1702,8560113498003617153156),(1703,100616455315519),(1704,100617462030469),(1705,810733703222796349),(1706,950367834143244420),(1707,120957151789188),(1708,15237582613717973393446),(1709,1950157049103310870),(1710,9445881489758954578080),(1711,5192923331761425261500518847054021),(1712,999917327058518166),(1713,20771479608898340437291402634765606944),(1714,10920940888539839766533),(1715,126035128867289459990429732),(1716,1080994217999302821),(1717,1080994217999442085),(1718,100617462005910),(1719,132506654990502),(1720,12617998517),(1721,869296994543485073),(1722,1114145),(1723,1720444883154198590),(1724,123314603042287727034376258),(1725,111225344864159682825683021),(1726,1148550411634393254),(1727,11806425149670160670752),(1728,1657386792460812336),(1729,15089914069593136472110),(1730,968371787091099795),(1731,1396163717401862163),(1732,1117018059497611305),(1733,1080994217999442092),(1734,9408956492909435797708),(1735,108202698242201285109932073),(1736,108202698242202934377373737),(1737,250083535267882063511752671273),(1738,936862535100989575),(1739,89464680079540369936924708),(1740,140202162667727),(1741,1117015317564457119),(1742,9150553449942234685590),(1743,1139547059596484767),(1744,1396183508611162150),(1745,11437373169107428777991),(1746,7674638256169058181253),(1747,1148557008100139198),(1748,25994783133581884581265412),(1749,20771479613851007288923743741341335581),(1750,1720444882952609823),(1751,122060220711071),(1752,107599010140684363347304516),(1753,11806479192865823432736),(1754,14020097521898996146236),(1755,5111781310923520682971924109066400),(1756,1711436585663029340),(1757,968387732626989206),(1758,14020088509750529458235),(1759,14020088509750529450013),(1760,127557308579973),(1761,1148557009039663292),(1762,118211594215559),(1763,1148557009375576286),(1764,13134604256868827963428),(1765,11437229051170506792998),(1766,940931148534666665823371108384),(1767,14020088509750529499195),(1768,1116971876787429407),(1769,139101174423733),(1770,9298163434072474353694),(1771,7084410011351044702364),(1772,1396220891536703526),(1773,107598678076773038438522948),(1774,389327891109150983242244042177918649106438),(1775,14093884491595489198127),(1776,1148550411634622679),(1777,9335083949869669654692),(1778,1153054010859290781),(1779,1148557008100139191),(1780,108312969494662),(1781,11806479192865621934111),(1782,76473450488747290592059524),(1783,3991983132392807325053001755931206494487461892),(1784,5172638446277990141194655717916862),(1785,12752183459),(1786,118207567093831),(1787,72845418376549429549342860),(1788,8043748802220791185540),(1789,277332120402588641210264829996),(1790,881448370657337264748827582469),(1791,257511175503540295367743766536),(1792,118211594346631),(1793,1148554260596318343),(1794,11363433064927097757716),(1795,9297839136966555172918),(1796,77380587593311189430763682),(1797,129660762420795607546511374),(1798,15237582613718174720022),(1799,31133566412661804285370376),(1800,139104865722574),(1801,1860056473280430142),(1802,115154464449364470646194244),(1803,815249400767201437),(1804,1720525),(1805,1085473625552068770),(1806,1085494518219407496),(1807,136355616866513),(1808,314474553190408538990576066592),(1809,1076474674043977864),(1810,9372080983420290474079),(1811,16712081639),(1812,77380587633858430155210914),(1813,17114800369),(1814,633902378470253115977607078050),(1815,77380661366798129219485894),(1816,2941239),(1817,122408425186410819356295234),(1818,119688342092277903713206338),(1819,631422264494694302494345109649),(1820,1148557009912430780),(1821,111225787599528250737033264),(1822,123709689569415),(1823,12617801780),(1824,16845807780),(1825,16712081601),(1826,1080983771162443888),(1827,1134994527406293116),(1828,2292179711696774801765023678332960),(1829,1761413),(1830,1044949476517675141),(1831,14020088509751603462235),(1832,981897982156111924),(1833,118211594543263),(1834,1044957722989609096),(1835,127557309087877),(1836,111225344855152482161532969),(1837,255035295425001063863829135382),(1838,255035295166715117785609134102),(1839,14905446628856175190060),(1840,981897982156013608),(1841,15638126791),(1842,1080995317645164735),(1843,77380661380295180246335647),(1844,631425893485965129097560735903),(1845,8523395679379461947524),(1846,1720444885033402462),(1847,107598678076772488547999780),(1848,9445881521099398168751),(1849,1153061709319905485),(1850,1040432131183337631),(1851,1148522919883980959),(1852,9372081033455855206592),(1853,633902378470167539337812926622),(1854,14020088505352482988085),(1855,16980582593),(1856,940927521757207821935511511076),(1857,7261894951168312449307894763348000),(1858,1468220762757849127),(1859,11437445232199360462895),(1860,11437445226701466550279),(1861,13208337187768711651407),(1862,6198808639032118452264),(1863,1148550411634622662),(1864,68010157747890537482051728),(1865,108313439436965),(1866,1153045214564835488),(1867,140752589545631),(1868,2576175539736601708340871393149008),(1869,3984960646211910934569),(1870,38387674912839417496821815),(1871,16980582625),(1872,14130768977492731273276),(1873,1310865),(1874,756692158707171368),(1875,141302345269409),(1876,16980385988),(1877,9445872513900143747292),(1878,13154877621),(1879,99516540854405),(1880,14429905056),(1881,17114800321),(1882,12282380423),(1883,2535581006341135292622127065735221),(1884,122060220809399),(1885,124826276857169123925016614),(1886,10738606213),(1887,16980582641),(1888,107598678058758090038738980),(1889,111225344855152483302244369),(1890,950348591616041092),(1891,10671497351),(1892,14093884491596093440062),(1893,115457101755155197662339103),(1894,1114135),(1895,188425),(1896,88512699531280),(1897,7637744759774295195784),(1898,1049447026616762533),(1899,14429520007),(1900,7121262956101197283358),(1901,1310855),(1902,1157533419083047045),(1903,1148550409084076191),(1904,1026920232789540996),(1905,62870636653085369849487496),(1906,100617260753055),(1907,6752265023136403062824),(1908,140204712665245),(1909,77380661420840224095264902),(1910,11363649248705133297709),(1911,314473646385435442613838397520),(1912,15369732306),(1913,1616862093402554430),(1914,107598678099293235598630948),(1915,1153054010859307168),(1916,869299743725289634),(1917,14765670533),(1918,4612194980714980483113),(1919,108314513285254),(1920,136350113390724),(1921,9445881516150320775343),(1922,1802373),(1923,132506655146191),(1924,1148545463832297679),(1925,111225344837137533896097839),(1926,17114521759),(1927,1013430876867518624),(1928,9445881516150522241214),(1929,11074273413),(1930,1876178),(1931,1026944420903944222),(1932,12953313430),(1933,12953297046),(1934,70126147096801536703266948),(1935,1384598),(1936,14899929286),(1937,1153060609606557853),(1938,9445881516149314142367),(1939,1139548160517439645),(1940,16979828869),(1941,13208693008427788361832),(1942,15100780694),(1943,15638085782),(1944,118211594543254),(1945,16980304077),(1946,10671538321),(1947,16980304029),(1948,1148557009912316094),(1949,19647332235249081641074710),(1950,11806208975237504303121),(1951,13208945174268498165830),(1952,14093884498192558989367),(1953,140204444549345),(1954,17181909221),(1955,633902378470293655521213210786),(1956,115457101809195093984813111),(1957,711647912471830561),(1958,122060220809351),(1959,11806353092075787255839),(1960,14899929223),(1961,232751467765222564116929134614),(1962,9335137996365948010660),(1963,1144014922814079126),(1964,2353039321721917269672125079879748),(1965,8117553768722198667404),(1966,77380661420845722727334094),(1967,13245334237813953413158),(1968,11363757332347545362452),(1969,141304224317621),(1970,1876183),(1971,1153060607593439420),(1972,10738647175),(1973,10738720903),(1974,15101075592),(1975,1013431976714674336),(1976,1876188),(1977,118209647952019),(1978,1802387),(1979,15503909014),(1980,77380144857966262831538351),(1981,1876115),(1982,1013430876330262687),(1983,1153061706366836926),(1984,16980025501),(1985,114362498449541),(1986,1071984270166909094),(1987,11437661439067005837365),(1988,1843419),(1989,1117016417478754461),(1990,111225344864159681416273961),(1991,9408956494009484419229),(1992,9445818456959310102673),(1993,1396198901773951026),(1994,16711983273),(1995,1117016417612955807),(1996,9445818463007429746864),(1997,127558718456006),(1998,1044962121103302792),(1999,11806353092076257116189),(2000,17114521807),(2001,122060489285782),(2002,1228933),(2003,14899929271),(2004,1085495068646211720),(2005,12282232967),(2006,1396180210076278806),(2007,1148557009375502556),(2008,17114833145),(2009,77682671469783947396260014),(2010,99516138307731),(2011,9445881516149314166943),(2012,1148554259388268703),(2013,2535581005434108737882547497992209),(2014,15237433991083321770006),(2015,1468229559052197894),(2016,12618469214426065682454),(2017,10537279624),(2018,76171182117838041390612644),(2019,3023169),(2020,2576145825245690521095918101717009),(2021,111225344864161882049978405),(2022,108203030288100962167349295),(2023,810735354235617332),(2024,285878856063413158846321044646055350073418363743535135),(2025,15100780680),(2026,13577312604388730724400),(2027,1116971880009179217),(2028,11806425149670294937632),(2029,1148554259522642124),(2030,1121528257067221088),(2031,8855153310743458250864),(2032,8560325195776425787526),(2033,1044962118283944007),(2034,1117016417277452494),(2035,1144001726661034110),(2036,314473646274736963223181312038),(2037,1035927981732978822),(2038,70126183859670450447646854),(2039,936862535101046920),(2040,9150670551779823460556),(2041,2576175539736011340463570250334263),(2042,2576153250165031468994611160285204),(2043,9445602257236074447005),(2044,111225344864159682556985361),(2045,11806425167262682431505),(2046,62871780364728738858016904),(2047,16980336836),(2048,1116992773749923863),(2049,111225344855152483302383633),(2050,9445881522747994783951),(2051,115457101755155197461012511),(2052,2576145825245948775514051426123793),(2053,9335169516063365193854),(2054,1139547610358268000),(2055,68010121075103512023670824),(2056,1121524412534521910),(2057,1153061709319626942),(2058,633894820470041541673359917224),(2059,77380661434357071432130722),(2060,1121520014353891380),(2061,16644194441),(2062,5192928284428313593659592614863005),(2063,11806488200064071442464),(2064,1724912745834659862),(2065,38386863053418398359117856),(2066,38386863053417298511839264),(2067,1139540462795194525),(2068,15237582629113283747895),(2069,100616052662408),(2070,12282224785),(2071,15237402452140222750751),(2072,314470925933343354736255344681),(2073,6752319065232017260596),(2074,77380587633869427754893521),(2075,107900798851212251931090985),(2076,93091568025196665124528169),(2077,10738647173),(2078,1144051210187161700),(2079,115457101755155196991250463),(2080,314470925933311831188131192863),(2081,8621046651157975999391358970568708),(2082,1029997548557217048855180664870),(2083,14130597807717649653791),(2084,127557309087879),(2085,123709689569413),(2086,1153061707440578720),(2087,7748766872050630666602952947908646),(2088,124807321936022),(2089,1085495069048594558),(2090,1139532215585407016),(2091,16979828883),(2092,9445881522746383933623),(2093,9335169514957343031326),(2094,12282257558),(2095,15504023716),(2096,139105067270350),(2097,14905446628856040898589),(2098,9445881522749135626430),(2099,17614238568165740544017971682778382365),(2100,756683909819277361),(2101,139104395993248),(2102,126038633730647414276530217),(2103,11363649245956488470569),(2104,28409064391208423985656142097124633493288001970198),(2105,1139514070556450970),(2106,1117019712993394728),(2107,1022569606016082725675769102377),(2108,9335137974922383736991),(2109,116011228913830),(2110,1144019320927789214),(2111,1153045214430617793),(2112,107601666449312979251273769),(2113,65894242622850078675615876),(2114,9335137974922786513058),(2115,120957152002207),(2116,1139499776905306269),(2117,8892168410377017901201),(2118,114362498449553),(2119,7464555680224634095876149718294569),(2120,127557309071505),(2121,1022576860013929463193736241193),(2122,124827752659750363341840478),(2123,1008906932583137310),(2124,1144014922814079135),(2125,1000352269977598010409483690016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c12e8be9125d 0x1aac21c8ad497d3 0xd9415b83f08d57 0x13bc2718e60a13b) (w 0x42260c99088a13f 0x42864ae89971272 0x1de2591c6a91645 0xe847ec50a3876e)) (q (w 0x21947ecd09b20c6 0x355c07b8112a0c7 0x1fc330846aa14b 0x37c52550a78852) (w 0x42a62718f9c9497 0x40727fec4e31ff9 0x14ac30e501d8f1a 0x19845d6452b8e16))) (q (q (w 0x126c24b860ea157 0x42be007841aa15b 0x2aee2ba878f1575 0xd1260ec5091839) (w 0xd8411941038206 0x1f2c5258e888467 0x3a261cd8e5f1046 0x42c62d080e51c19)) (q (w 0x2afc0e285251d91 0x13b400750b396d6 0x35a419250b589c2 0x87c0814d698ed6) (w 0x87e35382a28207 0x282a5d2c1f11749 0x97285bc79f0f4e 0x298285cc5ff0b3a)))) (q (q (q (w 0x312285dca6d1d36 0x3bd285ec361031e 0x20a281bc639206e 0x1cec30148298f92) (w 0x27cc84c895e8c07 0x2a1c4cd83a50756 0x63c0c888fca17f 0xfc4583825ca183)) (q (w 0x3f42583c18f06c2 0x42c44224b6f96de 0x27041d289a69fa3 0x3c9c24f8d68a187) (w 0x2d1c28e87150e3a 0x30a26b4c583071e 0x1cc7ef492f925e 0x66c76381170222))) (q (q (w 0x1cec1d787769853 0x431607d8b0a9fbf 0x8743158bed04c1 0x1e0c38987450e8e) (w 0xf0c3cd86bd1a46 0x27b41968a62843b 0x23a466847479472 0x19bc0eb8dc9114e)) (q (w 0x4225f6c7210cea 0x340454782250efe 0x28145f689d31ada 0x26dc31c872b1d66) (w 0x185c6468a57165e 0x4267d88a7701f6 0xcfc1858fa51121 0x28e40848a729123))))) (q (q (q (q (w 0x4263a38a7b13da 0x36041618669136d 0x34423a3c63514de 0x194c5318aaf1e56) (w 0x1de25f6c6350cea 0xd0c6b083990b12 0x298c314853a9a03 0x19d43bc8aaf0b12)) (q (w 0x323452b4aaf8ce2 0xe6454789d317ae 0xb0c68081fb155e 0x2dac55f8bed136e) (w 0x1d1c46788c5103a 0x3afc3968a0514de 0x2abe07d86711cfe 0xcfc38e8dc51121))) (q (q (w 0x141c08e489181f6 0x19cc31a883714c6 0x7ec07d872d0ce2 0x47644883390732) (w 0x18a45318ef30c41 0x14ec21b872d0c6a 0x19c433a811d0b12 0xe640fd80fb0ce6)) (q (w 0x2a943a7411d9122 0x274c3918d0111e6 0x29dc08e83410606 0x19c433a866f155e) (w 0x4764f68a7301f6 0x42219cce57082d 0x1772084ca39023a 0x177208ec8271af2)))) (q (q (q (w 0x157406c45998b32 0x18861c887c510d2 0x19d652887ab1501 0x2c1a3a7c4ff1bdd) (w 0x17445ef48378586 0x301c55f88ed1e82 0x18f437245d19056 0x81c7f448918d02)) (q (w 0xdcc70d4aaf8766 0x2fb66758cb31a56 0x1d0427b8ef12069 0x15a42f485090ad2) (w 0x1b9e7e386e68ad3 0x1db2675c05d0689 0x15a2688c699070e 0x228c6ed45698b46))) (q (q (w 0x35b626186fa9a57 0x18ca6c0c5a91d29 0x27e26f7c5350e32 0x6dc6c08569195a) (w 0x1c043ac45698f52 0x153c2e347558eaa 0x30722e3c53b0a72 0x373c41149f98ade)) (q (w 0x32a74acdcd183b 0x146a065c4fb05c2 0x1cfc3dd451b9cbe 0x18023b6c76d0ed6) (w 0x23d445188af045a 0x256c3548c5b11e6 0x8b634087210bea 0x147428c85490b0d)))))) (q (q (q (q (q (w 0x3cae03e89068a93 0x1e447f80eb11b5 0x45c0888edb00fa 0x3f1e1c383ba91b7) (w 0x38627f4c36d2071 0x156423850358e3a 0xc2c08080d2a073 0x1c7429a50c78a1e)) (q (w 0xe943998678a193 0x35ee26a8d7a8cf3 0xf2709ce131089 0x87c31950cb86c2) (w 0x43361b1803c843f 0x19ea867c3091c35 0x73431750d18586 0x434e4bf84470392))) (q (q (w 0xc2308dc50671 0x17446244339888e 0x75c392836304ba 0x208a230c3a505f2) (w 0xbc22e8c43d10be 0x94c1218fed00f6 0x9640e481c70026 0x261c3228fc485e3)) (q (w 0x71c12987491dfa 0xf72322c997039a 0x23546f9905d19f6 0x964009800d002e) (w 0x11844cf425f84be 0x2d943cf89831126 0x3400b8b211a96 0x268c12f86630026)))) (q (q (q (w 0x4c69788d9116e 0x266c7158017001a 0xf74646898687bb 0x19a417843dd9336) (w 0x1dbc12f83290c2e 0x413a178c3dd1336 0x20f460088b111f6 0x224c10188110c76)) (q (w 0x1aa412f83a505e2 0x34bc46c88b70ede 0x265c00b800d0026 0xd8c1f4425f87ba) (w 0x11863348b6485e3 0x323444e8efd12ce 0x97c4608fb1133e 0x266c69788d9116e))) (q (q (w 0x265c00b800d0026 0x194c5b2425f87ba 0x19443c58c948ca7 0x9640e681c90e56) (w 0x194c4498645133e 0x23641ee825f1316 0x5c45b899b1a5e 0x25aa12fc013001a)) (q (w 0x155c3aa43dd8646 0x17f620f85fd0a3a 0x1fea322c57b1edd 0x116c29c46538962) (w 0x71c32c8bac88b7 0x15cc65148b7839a 0x15cc3d88b2a96cb 0x261c32e8bac9657))))) (q (q (q (q (w 0x224c0e681c716da 0x5c009800d08c2 0x261e12f8e43132e 0x97c4c38e7f133d) (w 0x18e411649879336 0x265c44e899f175b 0x390c6468e7f1126 0x33ec4a185a108c2)) (q (w 0x268c0e582531a1a 0x97c65b897f19a6 0x5c009800d11aa 0x228c5d3899484a7) (w 0x341298a2888c3 0x94e4c38013002e 0x38fa44ecd2f12d5 0xf7246ac96b0706))) (q (q (w 0x72e0e381cb04a6 0xb22129c36f13c5 0xebc24642c99052 0x18b47d9872e87bb) (w 0x72c4c586510c5e 0x9640e681c904be 0x1236354897c84b3 0x187212cc6db04b1)) (q (w 0x1082414c61f1d0a 0x1564727485b90b6 0x235618688d4930f 0xbe441590431061) (w 0x2e9e13682349347 0x40c264ac5770a39 0x16a47904ca3876a 0x1ccc56686e48b53)))) (q (q (q (w 0x2b3634086370d52 0x120a65bc5670bd9 0x28a2241c5730ace 0x4c00b800d04b2) (w 0x334e2b38ef084b3 0x1462686c41718cd 0x9646e2c41b082e 0xbe41b18f3a9be7)) (q (w 0x2a461818a909c7f 0x424a727c65d1781 0x23ec5034e858c76 0x3dbe41e8c011162) (w 0x2d362038b4d0819 0x3ece26c82c50dd5 0x2bc27e2c3030e3d 0x6145ad4af1836e))) (q (q (w 0x7cc016846496b7 0x2f04307827b0936 0x26446ef882488cb 0x1ec427e81b89783) (w 0x3bc5cc841c8373 0x2e6638c85371e9a 0x3fb607680f711a5 0x3a0e2fa828d1d05)) (q (w 0x37ca2d9c7950b65 0x64722ce45001e 0x1694821c4eb1c7a 0x1e542f6823f0be6) (w 0x211c5528754847f 0x1d5456d8d7ea09f 0x390c5d5908ea0bb 0x2a9461c825ca11f))))))) (q (q (q (q (q (q (w 0x64462a4c39969e 0x2d3c5528e8098ab 0xb040c283f09d03 0x43563828752a127) (w 0x1c9a304c6091459 0x2adc38a849f1abe 0xc8224fc5170a3a 0x13323aec7170eba)) (q (w 0x2cc47f3805305ea 0x15b400a86d30226 0x2bbc22e845508be 0x308c3b58eff206a) (w 0xd4128838d04f6 0x1e7c3968f631daa 0x3a7c597872b0eba 0x181c54d908e88bb))) (q (q (w 0x294c3dc8a610d02 0x179420f860d1506 0x145c28c86350cc6 0x1fd4190871d0e5a) (w 0x270422e8a89039e 0x27843dc46d38e56 0x32741ff85e50ebb 0xc74395845d1dc2)) (q (w 0x17943dc431d8da6 0x230432b8edb07fe 0x7c478a850b0e5a 0x1b4c395845d063a) (w 0x147476a872c863b 0x2cbc3698277063a 0x15943fd431d93ba 0x11761ae83710aba)))) (q (q (q (w 0x12053c0a70189 0x16128826f04f6 0x23ba137c5fb2079 0x2a1a369c2030bea) (w 0x18340fb431d863a 0x35fc60d4a2d806a 0x2ade1018c2e9537 0xdd2617c0350a39)) (q (w 0x40f439642d185a2 0xc340fb85fb1abf 0x3924340903ca11f 0x1eb45418ced09b2) (w 0x1cac23f891f0c6a 0x5f40ce81b30e5a 0x146408b85570a0e 0x423c0168035185e))) (q (q (w 0x39fc5448c7914a6 0x2dc0904ced9382 0x3e3205bc5cb0376 0x247c10184d916ce) (w 0x2dc079819b13ee 0x35401f87c3117a 0x232c18982310472 0x212c5508b4f102e)) (q (w 0x2a6c42288471092 0x24fc00783610952 0x1ee43a485830afe 0x283c51786db0586) (w 0x2b740be801d0b96 0x1424396872b0c6a 0x30bc28c81170226 0x2de0e7802d006a))))) (q (q (q (q (w 0x270405b826f03ed 0x2de396830d19da 0x3e8a137c2c31b2d 0xd8c6244a2f8b6e) (w 0x30bc8474a9b8e46 0x2b7605b8a530aea 0x294c0cf8fe70221 0x258c0cf8f13016e)) (q (w 0x2f1c4158aa113f6 0x2b74544872306c6 0x33b450781cf05f2 0x30ba5b3c0b714a6) (w 0x25326cbc02d1a2e 0x17940cf851518f6 0x365c0f98b810222 0x27dc395872d145a))) (q (q (w 0x2dc5298ced061a 0xbc616182f0929b 0x20445368cc51506 0x2d3c6948aa1108e) (w 0x2c345e389631056 0x290c39183630a0e 0xca456e8b671512 0x283c05b8a53129a)) (q (w 0x2a1c0e789c119da 0x2de18e8a87165e 0xc762c0856f001d 0x4ca278c57309e1) (w 0x142c28c41338a9a 0x5d60c98174929b 0x5460a8839302ad 0xe4e1b4818b07e1)))) (q (q (q (w 0x3e8a516c7ab0e51 0x278454345a38b46 0x2c362b7851695bb 0x197478a87190c25) (w 0x15dc2f54b678852 0x3d0425a87749703 0x3540238abf0c42 0x3cec2b28845004a)) (q (w 0x38841f58a9b17d6 0xe9439982f91742 0x294225ac3690e46 0x2a222b2cfb107be) (w 0x18862b28a531d3e 0x3bec28c85e51371 0x330c4088a6a9373 0x31ee4228a5f1542))) (q (q (w 0x172c54086751641 0x31ec1f44cc39d3e 0x31ee17c82c31b26 0x45c28b802f1aa9) (w 0x6ac2bb8c951db6 0x26fc4b78c7a998b 0xe945978cc51986 0x3a7c4cf85cb0c42)) (q (w 0x37fc0fd8b7098f7 0x44c2f280610a2e 0x1cb431a872b0222 0x343c5778a6a96e3) (w 0xb0c5b880fb1482 0x25bc3958675137e 0x6042e586210756 0x331449e841512c2)))))) (q (q (q (q (q (w 0x3a7c4cf8c7b13ea 0x17944474621965e 0x3a9a33ac5170a32 0x308c1918edb1daa) (w 0x19d438e850b0836 0x365c42189b88ceb 0x1cac39686758cea 0x267c31089db165e)) (q (w 0x2b4439546219d3e 0x223e2e586218c42 0x41724b7c1851e79 0x38cc412499f9aa6) (w 0x2b4607785389373 0x2dc6239847b0b0d 0x3a63dc65d1f35 0x2762661cdf90882))) (q (q (w 0x31e44e24ced95de 0x365e1d2867a9aab 0x33965668ce510a1 0xe643a88ac1103d) (w 0xaac206840b06a2 0x1ccc390868119ca 0x11dc2bd8ab299cb 0x2ace77985c48af7)) (q (w 0x37e64ed85751e09 0x312a719d04f0725 0x3a9e3998a951582 0x2d7e0be899f16bd) (w 0x2b34779c3df13b9 0x32344e782c31aa6 0x339475989dc9df7 0x2d7c77d89c50f5e)))) (q (q (q (w 0x1e42ab85cb1fa6 0x19444e88669134a 0x1cb433189d70d02 0x3c146fc8c8d139e) (w 0x37e63848f3a96bf 0x3cb263ecc7d0f05 0x3bee5af89c31976 0x32ec39585e10221)) (q (w 0x3a822f0cb5f1386 0x35543998f411aa6 0x3bcc2c48c8d139e 0x25ac66245e18bc2) (w 0x6d47c845e18bc2 0x2d6e1608b5a9aab 0x178644785e12031 0x3a8607c80ef11b1))) (q (q (w 0x2744779c3e50389 0x3a8429d8e6b086e 0x354c7e44f1392d6 0x6d40d58947120e) (w 0x45608a8ad302fa 0x70c5668efb1aa5 0x1f403f89a520d2 0x1e844ed89d107ca)) (q (w 0x1e544ee87af138a 0x273c39587ab13ae 0xaac3f04acd991a 0xe941018851134a) (w 0x2b3408a8cbb1386 0x18dc1f28d0703f6 0x3c4c4e589d118da 0x1ebc4e287a113b6))))) (q (q (q (q (w 0x2d7c2f087ab13ae 0x1e544ee8c8d139e 0x2dc208acaef0e56 0x17722f0c4c5189e) (w 0x178422947e19626 0x133c26c8463120e 0x178603c8009139a 0x1e42718fef189d)) (q (w 0xdc0a58116959b 0x1bac4638d67039e 0x2dc45668907058a 0x1a0408a87490c6e) (w 0x19020a5c0790aae 0x52c7288acd88a6 0x45400480790bc2 0x39220a5c74913a2))) (q (q (w 0x138c48382c5030e 0x118c26784991ca2 0x251c02d804d0b2a 0x144c0a58fcf1be6) (w 0x274431b89cb0aae 0x1a0408a89cd15de 0x27120a5c5090a16 0x300461545e19d66)) (q (w 0x270c4a388a90406 0x107c4d68fcf1bb6 0x26940a5851d1e0a 0x18dc4e5896b165e) (w 0x1a043908aef13a2 0x3cac08b414b8bc2 0x354c5afc1a71627 0x23a48018755120e)))) (q (q (q (w 0x376c45188a7118e 0x52c28c8c31083e 0x1c8457789d10c6e 0x17843408115139a) (w 0x241c0d987b88297 0x269426c8afd18a2 0x164c399822d1dde 0x1d24340814b13ba)) (q (w 0x1b6c4e58115139a 0x52e57789d10c6e 0x13442f0cb8f02bd 0xd9440281ff09aa) (w 0x343c47d80cf0546 0x24a44a3903f0756 0x45c0be81a70336 0x18dc4e989c700fa))) (q (q (w 0x32ee16186a90b26 0xe944a380f31385 0x241c26c82a30756 0x164c31b80db1976) (w 0x1d6a65dc2c30d52 0x23644e1850b0616 0x18403c80710cda 0x32ec088811302fa)) (q (w 0x27343d189c50586 0x185c2fc8637022a 0x1cac7d889dd0bf6 0x236659789a48eb7) (w 0x27423adc9db0eb6 0x276a3adc75b15de 0x1ce46384cbb9f62 0x217442f88211c6a)))))))) (q (q (q (q (q (q (q (w 0x80c6d08ab29043 0x2ace2e288b31802 0x2e6c2db8cc30a71 0x354e08385071e66) (w 0x300a6d0ce7f13b5 0x300e31d83a50406 0x1cb432e875b139d 0x354c4be89468eb7)) (q (w 0x25ae4d282c312d6 0x25ac4e183a51565 0x1d6c4e58c8d139e 0x271475f89d718da) (w 0x2bbc4e689d11b42 0x27744ed89a51d3e 0x1cf23adcb2f1976 0x2dea39ecc01115e))) (q (q (w 0x1dcc4e7496b8756 0x22545528abf1896 0x8b44e84773912e 0x3c644a3859b15de) (w 0x390c4eb863d0eb6 0x3c12116cc8d139e 0x270c2cd8ea70aae 0x3d475080fb128e)) (q (w 0x269411688d8934b 0x275c3ad8c8d139e 0x1dcc2ee422d9c86 0x24a4483856309b2) (w 0x1ccc0be81a90366 0x1ccc3b949a58eb6 0x310c7e747738eb6 0x13642ee8187128e)))) (q (q (q (w 0x269408887731626 0x275c11689cb0b26 0x52c4e747739c86 0x4443b985571ee2) (w 0x8b44e58593134a 0x52e3ad8e4313ae 0x1012116ceb313b1 0x35747fb4773a19e)) (q (w 0x1cf447a49478352 0x276239ec77511f6 0x52e11689dd0296 0x2afc116c8211051) (w 0xb44667482196d6 0x4544e642d19952 0x52e4ec814b134b 0x1c7a4e5cd191525))) (q (q (w 0x166c57649db81a2 0x2c4e1d2877495db 0x40ca636c0f51f45 0x1c647274ca980fa) (w 0x3c8265dcf150852 0x2afc4c94ccf8972 0x2e5a4c9c6a916d6 0x330c29d4b9789b2)) (q (w 0x14d421b861c9a33 0x18ba30ec5010e16 0x111c2fb86470542 0x118a317c6d10dae) (w 0x1e476246d180e2 0x1c2e2398a188daf 0x24e2138093094d 0x129e36185bb1b8d))))) (q (q (q (q (w 0x39ca3adc75b13b1 0x16847534a198f1a 0x114622885389abb 0x368618581010681) (w 0x231a3a1c7a70e85 0x2cb43714d2b9a56 0x371e1478824965b 0x281a71ac56f1eb5)) (q (w 0x3d72689cec91a26 0xa945dd4e4f8e8a 0xa9639f87851c52 0xe943f94e298f1a) (w 0x3240d380989ca3 0x2a944c44e73818a 0x34ac37249899146 0x15ea695c6a90c6e))) (q (q (w 0x3da22bdc1ab0016 0x31dc0e24ea181f2 0x3d41e24ec5a00e 0xd2c1388296878b) (w 0xd2e3908986852f 0x1f22210c0230841 0x152a1cec3a7073a 0x22dc4cb45118a22)) (q (w 0x37cc466454b84b2 0x233612c8996916f 0x10ce0f884330c29 0x3be460781ed17fd) (w 0x3bee2d08d02930f 0x2f42674c0f719d1 0x2f461818c2316f2 0x34da6f1c1ed1bc5)))) (q (q (q (w 0x6144a94d379a2a 0x41a44dd4f139222 0x159c2b98e609e5b 0x3d6e16083929e7b) (w 0x119a7b4cd452131 0x106420b88b70c9a 0x108c276846a9f23 0xa2424587fa9f37)) (q (w 0x373c1f883eb0eb2 0x196430842899b9a 0x265c0e681c70d22 0x3cfc3c441cd84b2) (w 0x1d4212cc7310e0a 0x18461b383e904d2 0xa4654982911cd9 0x1d462b3857312f5))) (q (q (w 0xda41f48adb17bd 0x49c0bb4759874a 0x265e82988cc82ef 0x3eda6e6c79120b1) (w 0x3ec7f64dcf8f36 0x16de2db8c6c9e7f 0x1f8a46ac8d519b9 0x1e8430447e38f1a)) (q (w 0x2b462878ad08c13 0x40aa4c3c3bf130d 0x1b740664c6d833a 0x1b763c89016819b) (w 0x38b24ccc7a71331 0x1c8c7f44cdd8f1a 0x333e25d8cce9c5b 0x3d5a6fdc6711bf5)))))) (q (q (q (q (q (w 0x1e9c1bb4f579a5e 0x2fb63d88bec86ef 0x3a020e4c1c90671 0x34bc5e843398e46) (w 0x30e63908c3897a3 0x38ca369c6390da5 0x2d3c5f44d2f86d2 0x38ce6dc8e9497d3)) (q (w 0xa225b7cdc916dd 0x6dc77b42899b72 0x17aa6e4c7b11b73 0x4aa740c5cb0692) (w 0x158c561412b8616 0x33e61288cf89587 0x45a5bac79916e9 0x28c452a4e95833a))) (q (q (w 0x3f2677c833c9f6f 0x8c27e7c7331895 0x3e446b4dcb9b96 0x15dc2d94fd381de) (w 0x8c00f85048b67 0x9b45e382351346 0x75c2fa82f90406 0x95412d82ec803f)) (q (w 0xbb61d58efa84db 0xf6a282c5a7196d 0x284c47d43db82d2 0x1c1c2808b130a72) (w 0x2faa4d1c3a50e1e 0x15dc0d74a1385f2 0x2ace3548ab2835f 0x32de10186a90e79)))) (q (q (q (w 0x319a77dc5771e09 0x15ac2aa4435886a 0x142466941298252 0x15ae10188aa8aab) (w 0x482045c08b0195 0x32e11a8231058a 0x2cfa090ce871d11 0x33241774b3f80f2)) (q (w 0x102c203827118fa 0x3b47034c7d8786 0x334e4fa8d511993 0x29aa6a8cb2f1509) (w 0x18d41518aef0d52 0x13644fa872d076a 0xffc5408d271902 0x2a1439587ad15ee))) (q (q (w 0x6dc52883e3137e 0x6744b081b3123a 0x3f9e32684529d13 0x29444b085951d11) (w 0x3a266a881b7033a 0x22ea664ccc913e9 0x3fa64868c431db6 0x1192744cd511d12)) (q (w 0x11962fb905f0852 0x22ee07c80ef1175 0xb0c54089e11509 0x26fc0c083a318c2) (w 0x2bbc5424fed9aa2 0x36c7f6820314d6 0x35444df8e4712c2 0x223c5424fed9992))))) (q (q (q (q (w 0x31447f44fef94a2 0x4b4092849c9fd3 0x2cfa096c50b0f9e 0x1f3e0898f1f121a) (w 0x3141368e271509 0x152443980b50932 0x6ec62c8cf9072a 0x30bc0a68b711d12)) (q (w 0xc8c6118de919ae 0x3dc37083211482 0x332407d830301da 0x3fbc2e589f519a6) (w 0x2d67f487cf021a 0x1f3c633842b1175 0x24741608c6084db 0x24f453581a70406))) (q (q (w 0x9b46858fed15de 0x5f450683a3150a 0x3fa43e780db12c2 0x2d64df80b50652) (w 0x22ec76e872b1509 0x2d47448a4118ce 0x152205acd510f9e 0x10ac5778b71159a)) (q (w 0x3c47f785cb1e0a 0x64c07a8e47021a 0x2d65428fe9016a 0x9b665e802d1085) (w 0x2ad205ac0b50f9d 0x111423447cf876a 0xd440e788e49177 0x239634083210646)))) (q (q (q (w 0xfc250ec3871439 0xadc1b3868d209e 0x2cfe27b8b74956b 0x2e52664c2c70725) (w 0x158c4d24b958366 0x63c4cf49a59252 0x33b44e84cd39252 0x2244356882693a3)) (q (w 0x1cdc39a863d1456 0x26964d28cd29457 0x363c4e1cca91385 0x27442fa88b1134a) (w 0x107c2318437120e 0x396426790031e56 0x52c4e2875b0d02 0x276408a89cd0c7a))) (q (q (w 0x24a42b18cd2934b 0x1d541b38a2a9253 0x26944748cbf1896 0xb0c4e889d3083e) (w 0x1d6c3408e5909a2 0x273431e814b138a 0x19a4d2c9d9022a 0x363c11b81d90082)) (q (w 0x270c2fa82030da6 0x23a41a584710fbe 0x2284453881d16d6 0x241c4d28ddb1152) (w 0x396480184d109aa 0x1c8431e89c713a6 0x273449482c313a2 0x52c4e289d9022a))))))) (q (q (q (q (q (q (w 0x241a020c75b0d02 0x2734340892916be 0x52c4e289d9022a 0x149441440678eb6) (w 0x1e2412c86a70962 0x3924719858910be 0x3fec0c88399051a 0x2774398806709b2)) (q (w 0x17d465f8fcf1896 0x276408a89cd0586 0x233c427814b138a 0x107c4628b6b154a) (w 0x10446388a31bb6 0x1d6c340872113a2 0x7fc30f40418c7a 0x1044e740678d5a))) (q (q (w 0x3cea020c9d70cba 0x147208ac35705fe 0x33f4439414b8862 0xb86170908a84b3) (w 0x34a17fc4c317e1 0x1f468e434b8232 0x23ec4278e508863 0x106331804088e3)) (q (w 0x1cb2238c4711e91 0x3e7a020c8d90082 0x10ac01b44b1874a 0x1d6e2a887888c3f) (w 0x1f223efc2d118f9 0x191c232485f8742 0x236623d8e4e88cb 0x1b8c37482690591)))) (q (q (q (w 0x10602089d88593 0x682483c0f5021d 0x386a0d0c14f024e 0xe0c64989299ae2) (w 0x24a61c18928934b 0x7ac4bf87a71c11 0x355a4d2c97f134a 0x3cfc54749c39d5e)) (q (w 0x20746e546e18dc2 0x32d24e2c1fd1802 0xddc3b349c78b5e 0x26164c2804086ef) (w 0x1024e6cc0f0081 0x9c38849cf8706 0x37407080d8804f 0x2a6c5f58f3b004a))) (q (q (w 0x363a06cc3a305f2 0xeec0bb471198ee 0x363216ecd7305ba 0x32ac63843bb8b76) (w 0x114607c845093a3 0x3aba480c9010081 0x390c54149d3821a 0x2766721895c93af)) (q (w 0xe6449c8267179d 0xaac20684050352 0x80c00f847d06a2 0x296c4dd8a670e4a) (w 0x3d1457e86350ca2 0x2ef2328ce430e5e 0xa4c15582690d16 0x18e41018e9b003e))))) (q (q (q (q (w 0x1c8c39982f908fa 0x9a45778a6684d3 0x75c5d889390352 0x293417c8a6f0722) (w 0x1e8c54087330f5e 0xa4e72189f10ca2 0x24e42cd83b51249 0x29340ce81a913b2)) (q (w 0x19443d18a810f5e 0x19467218eb313ae 0x275c1498c511375 0x390c4f886511d66) (w 0xa4c6468a5a8527 0x3ac45b42939c86 0x29324eecf6b0ca3 0x3b845618f450f5e))) (q (q (w 0x3bc1838c51147a 0x3b6c45b4a2b9c86 0x310c7218a2b151f 0x42a515c3b50082) (w 0x296c7b28edb1ef6 0x2bf662189dd0e42 0xd441c08a2b1271 0x2bf43fa80411c86)) (q (w 0x27640208e4313e2 0x275c621811113ba 0xa4c73f8a811d66 0x3eb43a942939c86) (w 0x1ccc1c880a106e2 0x2bb426b83b50b36 0x23ec4028c010ac6 0x28ae55188f3154a)))) (q (q (q (w 0x36fc3ab85d11b1d 0x171439085f50d6a 0x32344dd863514b6 0x33c40708b2f0e5a) (w 0x134c55288af1456 0x2a8c57688f311ea 0x24644ec89390ac6 0x6cc0ce81a9149a)) (q (w 0x1ccc149817d036e 0x2bbc5338e7f1502 0x275c7218a6f13e2 0xffc19042939d66) (w 0x114a2e8c72b0606 0x3c143abc46316e2 0x43445b8aef0856 0x133c07d80f701da))) (q (q (w 0x2594475889b0bba 0x2a0452685630b36 0x1cb2515c17d1272 0xe6419f871d1e5e) (w 0x17440208a2b124a 0x29344ec89390b36 0x275c0db819d0352 0xa4c73f8a811d66)) (q (w 0x276608889d79c86 0x27640768c43116d 0xa4c4eb8fab1c86 0x275e3998b9c8527) (w 0x2e6a094c5a70251 0x2b2445b40ff81fe 0x416283810501fe 0x1d142da8b77166d)))))) (q (q (q (q (q (w 0x1d34840851c8b4f 0x1b4445b474d8aae 0x22da368c003088e 0x276681d810f00e2) (w 0x2bc2515c5b51f45 0x3bfc6334af18ace 0x2bac6b5832695fb 0x29fa1c1c3831b86)) (q (w 0xc2c45b4aeb8526 0x3ddc7d28c911c02 0x22da5afc0fb0a0e 0x1dcc80a4b7781da) (w 0x16a622085a88ee7 0x13e027804d0685 0x434a5cecf3f0221 0xdd466a4bbd8c9a))) (q (q (w 0xdd60cb82d31c36 0x145c7ba8c2f0835 0x303e169840497e3 0x2942373c6e707e1) (w 0x1d346b34c7d911e 0x37ca3a6c1d71146 0x209a648cf051eea 0x3bf44964c9386ce)) (q (w 0x30a44ae4ca9926a 0x155c61c4cab9232 0xf4c6664cb5a0da 0xefe1df8ccc997f) (w 0x33361a8867f1c71 0x310250ec3c31439 0x1e5c3ef4c418366 0xd4c1cf8d928fbf)))) (q (q (q (w 0x3bf45204cd385f6 0x1cc6f94cd593fa 0x45c76d80ed19db 0x34760d38cfd8222) (w 0x1c844518aa5177d 0x4cc0a74bbf8d02 0x355e0cd902a9aa3 0xc726b5c50b0dad)) (q (w 0x2b2478287191e0e 0x372e16188909b1b 0x20da192c3070649 0x1ac20d483785f2) (w 0x302367c10f0d9e 0x145a060c151015a 0x2a9460641519086 0x303634087211146))) (q (q (w 0x52e007831d0295 0x452704c3631ec1 0x194408841158736 0xfac2ec8bde8ca3) (w 0x23ec479884f154a 0x943e54e279e92 0xc5c7768e5f01ce 0x2f3c1998b41062a)) (q (w 0xca43138c01180e 0x323c5194bcf85f2 0x3941d18f3a991f 0x391e07c88b69c67) (w 0x393e1d283a10d75 0x39aa3f7c2f90fdd 0x368c85c4e479c8e 0x189c6008c07138a))))) (q (q (q (q (w 0x27160eb82f90652 0x39aa57ecafd0081 0x36ea723ce4701de 0x14245864dbb81ea) (w 0x34862218d20961b 0x2efa6b1c3691ac5 0x2a9434089890bfa 0x26265f78e768bfb)) (q (w 0x342272ccfb50081 0x1e46e04cdb99b6 0x337e3988cde9a13 0x66c7638ebd0ca1) (w 0x1c845e58cd08ca3 0xe8c0c48e3e9797 0x3346194895d19e2 0xe8c0c480e51e75))) (q (q (w 0xd8c6688efd128a 0x1e2c1524cd185f2 0x180426a8a649b83 0x95c38087050dd6) (w 0x232c6bb8b171fbe 0x1ac43578abf1146 0x2114423884b0ce2 0xca431383ef1a06)) (q (w 0x2f0212bc3a50586 0x11c55f87cb1fbe 0x7740ed80d5108a 0x3fd41f58ba11e76) (w 0x1abe0c78361217a 0x42ba532d04b1cad 0x13ae27584df1c7a 0x3a4a735c00f2105)))) (q (q (q (w 0x26fa024c3250092 0x30bc4214e899d1a 0x3a244d44c2f8a2e 0x27f41b489309d13) (w 0x30c13980989d1b 0x5472240c38192 0x2ed41984e458032 0x2ed61d2870f0e0e)) (q (w 0x3f3a2aec55d0ff5 0x46e399811b08ba 0x391222ec0151cd5 0x39122c2c5710b0a) (w 0x1baa735c56d0afe 0x2f2a243c24d090e 0x20c460388a711da 0x2f2e1b18723062a))) (q (q (w 0x46a757c3a31c7d 0x1aa431b86ab155e 0x2b046da411b8e66 0x288276ec95b1d8f) (w 0x9944c84f1f961e 0x207c77a86e510c2 0x2afc45288cb1052 0x238447388e91d16)) (q (w 0xf942fa8fcf159e 0x1ccc31b86810d52 0xf961638d1a84cb 0x2faa414c5771ee9) (w 0x22ea430c2f9074a 0x208245dce451c7a 0x312c56788e109aa 0x17d435486810c6e))))))))) (q (q (q (q (q (q (q (q (w 0x2cb411648218e66 0x19f4410855f0b9e 0x1ccc31b85f512b6 0x3292116c6a90d02) (w 0x173e15f868503b6 0x2702137c20304dd 0x3cf2410c9b11e86 0x8fe3ca823f209a)) (q (w 0x89242fc39b10bd 0xc2c19f834107a2 0x3f821e8cee71126 0x15b428b4acf8856) (w 0xe061c08040965b 0x10253cc47714f1 0x18dc6d847f58fea 0x8b45608fce9a37))) (q (q (w 0x2704618822d8e42 0x26dc4d585071d66 0x26d44d98c791362 0x147c72189bb15de) (w 0x175c5528fce9b63 0x1ccc6098eef11e6 0x3acc4e0882d0d52 0x18dc3408db1135e)) (q (w 0x26c457789b51366 0x323472189bb18f2 0x29e62b68a788baf 0x175e2eb8e7f137d) (w 0x16ec54f84c31775 0x1c543a2849c953f 0x3b9e07a8f189b63 0x366418ec31d1e09)))) (q (q (q (w 0xc840204eef8a0e 0x3cbe38a85189e57 0x17c42f985af1e79 0x39842d285ec9e87) (w 0x13c47a184e51e7a 0x3d862eb89bc9e87 0x224a6ddc4411b75 0x19347c24fa39e0a)) (q (w 0x102c84284069f0b 0x3f865868e609f6b 0x18027f4cf651365 0x224a7e5c6851f96) (w 0x403a612cc25186e 0x141c70c4c37961a 0x141c6cc8e611fdb 0x12a421e4ff58a1a))) (q (q (w 0x26fc127905510ba 0x155c4db8fcf1f96 0x81c30c8e9d1fd2 0xcd47d6804b0c36) (w 0x228446288fb1802 0x38344d18ec911c2 0x162428f89a9074a 0x3d8464280db1e42)) (q (w 0x26d47fa89c10d52 0x12e21b89bd15de 0x145a21ec0fb1909 0x10dc21e89a70096) (w 0x3cc4730404b8a0e 0x386419880db1456 0xe8c4fd89af0a0e 0x32346178ee0887b))))) (q (q (q (q (w 0x1c243a98557137a 0x2704550843d05ee 0x10f60208abf1546 0x1cb4089850708b5) (w 0x27ec4de80db135e 0xe8c21e87031f5a 0x2bbc4da443d9542 0x27044dd87b50d52)) (q (w 0x1b147bc87828c33 0x14ec02e85328c37 0x17607d8eb91ac2 0x1f42299c8e50081) (w 0x194483447d18e46 0x1e4c54589bb128a 0x21cc1f890c3134e 0x316467c818f1f3e))) (q (q (w 0x3b5428e8581124e 0xc8c6118cc70e5a 0x2bbc39590350642 0x217602085d71352) (w 0x241461f8589172d 0x1e4c32889bb0daa 0x3d2421e89c1128a 0x33e41ca8873134e)) (q (w 0x155c2c0892718b2 0x331c3968ed50a3a 0x40d419083231846 0x175c4d48aef0e56) (w 0x3fb402089af08e6 0x2a944228abf137e 0x2174426889b108e 0xe5684f8cf28643)))) (q (q (q (w 0x15c33180c51e59 0x1264231846b08a6 0x386428e850b0dae 0x175c4d48aef12ce) (w 0x15e155842308e6 0x198c42385fd1375 0x15c23583f10c6a 0x142c36b84a30932)) (q (w 0x108c4d98e190a3a 0x26a41b18967191a 0x3a9436740578bae 0x16040a58e191eea) (w 0x6444a28927120a 0x15c0be8189031e 0x26a44df89670642 0x3fb423b84730bae))) (q (q (w 0x16dc6dd8e6080af 0x175c4d48189128a 0x28ac4ed88928297 0x17e473084490e8a) (w 0x3d946cc842b1fea 0x319c02b8aef0a0e 0x151c2de8e608643 0x330c0688510887b)) (q (w 0x2e6c7a88f211126 0xd44024444992ce 0x1345d180411126 0x131c23483ab219a) (w 0x330c4a28f31199e 0x11242a3843d1cc2 0x1c8413289bb0cc6 0x3d9421589b30bf2)))))) (q (q (q (q (q (w 0x2cf42ab83211382 0x147c0a5850718ce 0x26d44df8967136e 0x15c2eb89a915de) (w 0x1a0470a8c4a8093 0x38ac39389bb0c6a 0x26d42fa87210efa 0xbd20a5c73115de)) (q (w 0x1c7a132c5cb1d4a 0x34428c841f0296 0x27ec4d340d18a16 0x20e402082f70606) (w 0x52c6068eb70e3e 0x134231841f0a26 0x25144dd88930c6e 0x9942e08e2b01a2))) (q (q (w 0x155c4d785d71352 0x31ec4d985f50bf2 0x2bbc4da84bb0982 0x10ac36b8462809b) (w 0x134005c00b1592 0x13625d84c112ce 0x118a005c9670015 0x3464b385191ad6)) (q (w 0x25147e28c2b134d 0x281c4e085c10296 0x20e445688f30082 0x7ec4dd8c0d1d6e) (w 0x11a402f86350cc6 0x16242eb89a900e2 0x26cc2fa85f90992 0x26d425d84c118f6)))) (q (q (q (w 0xc1c020426595de 0x1c7c31b8eb7060f 0x26a4715814b1376 0x2bbc4da85f50bae) (w 0x1041b18ff28297 0xbd407e812d134e 0x994449814b1382 0x2c068841f0a26)) (q (w 0x26cc2fc8721009a 0x26a457789bf18f6 0x155c02489af0bae 0x12ec26085cb0b0e) (w 0x2e02b85471cc2 0x5f476d89c3022d 0x3b82026c04112ce 0x147438e872d0c1a))) (q (q (w 0x1040a88c2f0a2e 0x33442e089c081a3 0x3ad44dd89a7019a 0x11a44d988930cc6) (w 0x259c63d8f050dae 0x175c4d48aef136a 0x142c25d84c10e3a 0x145c2848e610a2e)) (q (w 0x15c4df800b01a2 0x20e2005c049135e 0x269c20f89fb181a 0xbdc38e83030a32) (w 0x18d433189bb11ca 0x32344d9872d0e42 0x2bbc4da80d10aae 0x4b602085d71352))))) (q (q (q (q (w 0x1c741cc82590f11 0x211c28c83eb0e2a 0x269c75b85fd083e 0x26ec66885f50c6e) (w 0x6246468e2b1366 0x4b486689c106c6 0x26a457789b5128a 0x3ad47d1414b8bae)) (q (w 0x36438e850b134e 0x52c2ab85630a2e 0x62409683630e46 0x4b62eb89a9128a) (w 0x23a415f8a710ff5 0x22b445383f11d06 0x1a042fe8ddb108e 0x41220a5c7210c6e))) (q (q (w 0x52c4dd84e10cc6 0x398422289b30952 0x3dd4449841f0852 0x26ac782851d161a) (w 0x15c2eb89a9136e 0x15642ab8aef136a 0x26fc2b189270abe 0x52c1b180d08297)) (q (w 0x26fc2ab85d71352 0x330401980c08297 0x2c344498c251cc2 0xc340ba89d50a3a) (w 0x5f40c8804d120a 0x155c2b189270296 0x4b402b85d71352 0x26fc02489af0016)))) (q (q (q (w 0x44475e8ea4809b 0x1244d7800b025a 0x644482817d137e 0x3c92060c5d71352) (w 0x1e4c27086631312 0x9b4752414b8d86 0x54602081170222 0xaac834850b0729)) (q (w 0x211c20f83f10a32 0x17d431b85fd1d6e 0x32340a589b31376 0xd8c3918e211382) (w 0x2d2469d89a702a2 0x26a457789b512ce 0x11ec09a81590bae 0x2c09680571fc2))) (q (q (w 0x1344df8049135e 0x27844dd40578182 0x34bc3408c968183 0x26a4328890520d2) (w 0x249c06086db0bae 0x2c096804d00ae 0x2e4df8049135e 0x102026c18512d5)) (q (w 0x1e9c68840579902 0x4b607c8f768183 0x1020a5c38b0081 0xc7c020415183c6) (w 0x78e191804082eb 0x10212cc3730081 0xc9c020426586fe 0x7a60f48040863f))))))) (q (q (q (q (q (q (w 0x102181c3030081 0xde40204305860a 0xc8e1bd80408643 0x1020f6c1ed0081) (w 0xc340f941f183e2 0x7de18681f683e7 0x1020fcc30d03f1 0xe340204327871e)) (q (w 0xde65ff804086e7 0x1021bdcbcd0081 0x31bc020437f9a8a 0xe3661180408717) (w 0x1021c7cc590081 0x327402043959786 0x11266708040887b 0x1021cbc30d072d))) (q (q (w 0x352402044779ae2 0x131e4bb80408947 0x102289cdd30081 0x243402045598d82) (w 0x183670b80408b7b 0x102360c6ed0081 0x33d402046cf9a5a 0x1bb667f80408dab)) (q (w 0x102398cf630081 0x3dcc020477d9dfe 0x21ce46a804090bb 0x3c72449ca230081) (w 0x38dc02048d5861a 0x7ae0f5804091cb 0x102486c99d0081 0x2d5c02048b5916a)))) (q (q (q (w 0x25de644804092d7 0x1024c4cbf90081 0x39ec020499d9eae 0x26ae73480409347) (w 0x1021e0c3c10081 0x304402049c3953a 0x276e6eb804093ab 0x102503cce70081)) (q (w 0x1a7c0204a239f02 0x29c67b480408d3f 0x10254ecead0081 0x42fc0204b49974a) (w 0x2e6e663804096af 0x1025d1cbed0081 0x2ccc0204ba59ad2 0xc618680309667))) (q (q (w 0x1024cfc30d133d 0x19d40204a919522 0x261e4c380408ceb 0x1025e1cbd10081) (w 0x378c02044338866 0x2d605a8040979b 0x11925e8ce410081 0x210c020430d861a)) (q (w 0x9b6136804088cb 0x102370c6e10081 0x269402045d18ba2 0xc9619280409087) (w 0x1024d2c9d30081 0xe0c02049299252 0xe0e0728eae8083 0x2aa24e9c7af0be1))))) (q (q (q (q (w 0xf744dc4aa9875e 0x234a4dcc6a912b6 0x25e45194bed993e 0x2e761f18b61173a) (w 0x246a5fcc36920b9 0x211c1c94bff9992 0x35fc3e888468727 0x137e26f90429823)) (q (w 0xc86182832102e9 0x2362097c54d025d 0x17c477b84df1302 0x3f942f9454d8b56) (w 0x308e6c08f8b1972 0x30961d582c71395 0x324a617c5931d75 0x3e0c3684c3f86ae))) (q (q (w 0xa7c3c446d1888e 0x3c2436486551bde 0x14d438c87150a76 0x63c6b1429f888e) (w 0x158c553896498b3 0x30ce1018c3298df 0x2b1a640d09d1321 0x15cc2b3801901de)) (q (w 0x2bac5044c89967a 0x120c0078d0c9927 0x15cc64485a9002a 0x442241cb3d0ace) (w 0x16a60ce8c4313ba 0x30346df80291015 0x202e3408aa51ace 0x32263c083f90f11)))) (q (q (q (w 0x9942528433012d 0xdc22481a90366 0x310c03c842d063e 0xed4067442d83e2) (w 0x35440ab44338b36 0x28721c2c255070a 0x38419944498f22 0x1a4c42944a58402)) (q (w 0xd8479d4425884a 0x1e7c51e469385f2 0x13842228c7a90a7 0x1d7c25080151976) (w 0x7c4393860f11a6 0x2d9c28e87190a12 0x10a44a6865d1e2a 0x1c9e1d28ab28943))) (q (q (w 0x1e843d58cd51479 0x33543318a3c8ebf 0x28d24a6c74907c6 0x26bc396894d0cba) (w 0x1c7478a494d947e 0x1e6c6074a1d9e56 0x16c32085489567 0x234c36b81131eda)) (q (w 0x3dc47bd842d1e2a 0x28741c089cf0852 0x28fa216c9fd12fe 0x3f1c6594641991a) (w 0x45a469c7a71f6a 0x290a50ec5cb16c2 0x2bbc51b804d07be 0x28f2026ca410582)))))) (q (q (q (q (q (w 0x243c74f804d1a96 0x45c0cf81b512a2 0x1e459789af143a 0x26bc3af872a809b) (w 0x28fc59783e3146a 0x1cac33a872c8ebf 0x28fc3af897f165e 0x1d7e763881e8ceb)) (q (w 0x28fc33a8c7913f9 0x1ba426789d28ceb 0x207474288cf0b12 0x2b4c03082371026) (w 0x102c4a88ac50556 0x1ccc39e8399076a 0x18d43d781b7009a 0x2e744f28203191e))) (q (q (w 0x28dc35489af0b96 0x290c51e888f15de 0x28fc33a8eb3145a 0x1c247af89ee93a7) (w 0x27ba50ec3a50e7a 0x27be41e873d1162 0x28b61d28bdb0d52 0x2b4e5458b1f188d)) (q (w 0x2d8610183a50e79 0x2e764fe83631339 0x2544185819f17d9 0xe641d5833f0686) (w 0x279479f8b9d0cf6 0x18ec16186a916c2 0x29045218a3d0e66 0x3d143d087950f56)))) (q (q (q (w 0x28dc4d789d313fa 0x28fc33a804d15de 0x13651f86751f2a 0x290233acb2f147d) (w 0x342c08849d39cfe 0x99c3948a3496c3 0x2bbc51b88431022 0x28fc3d18675135e)) (q (w 0x136416282a28e53 0x24c2151c63b0d52 0x2112394c1a90e52 0x1ca44fe8e511ab2) (w 0x13451982a3147a 0x28dc33a89af0406 0x28fa394ca3f15de 0xb0c68148439d7e))) (q (q (w 0x26bc2cd89fd0756 0x2bbc51b86a90cea 0x2e760268a33147e 0x28fc4218a3d1cfe) (w 0x3ec4521484382fa 0x210e51f8a411086 0x28fa5edce2b147d 0x323451a4bed9d66)) (q (w 0x1d245f68cd5181f 0x28fc33a89af1086 0x12862508a3e98f7 0xe8c6068839065d) (w 0xbdc4f2841f0406 0x14cc38e83030a32 0x155c2508a350e42 0x28dc31d89fd01a2))))) (q (q (q (q (w 0x28fc33a89af15de 0x12864218bed18f6 0x28f25f6c3631869 0x28fc2508c0d9c56) (w 0x31bc26c82928943 0x6a40d98931121e 0x19d451f894d13fa 0x11fc521884302fa)) (q (w 0x13451981590942 0x272c0628b92986b 0xdec04d835119ae 0x36c086816300ae) (w 0x195c37886f30daa 0x23ec402872b0e5a 0x17444fe83ab1526 0x11fc0be8675135e))) (q (q (w 0x28cc2508a4302b2 0x28fc61a8843009a 0x28d44c386e08ba3 0x174451e8bad173a) (w 0x5f433a89af12fe 0x28cc0ac847f1086 0x28dc2508a43009a 0x174661a8a3f15de)) (q (w 0x243c2b18b970525 0x28fc0d481b31262 0x23e444d815908fe 0x210c2e889e51546) (w 0x13451984a11486 0x243c0d38e8c8dab 0x1b544fe8e51204a 0x80c55188fb109e)))) (q (q (q (w 0x290c23f85d113ca 0x28dc0ac88430942 0x1345198a3f15de 0x12860be8675135e) (w 0x19d44bf894d14e1 0x12844a8819d13fa 0x28e462c8c0e8ba3 0x30cc5218c0d1422)) (q (w 0x3a340be8aef146e 0x17444f28a3f0ac6 0x19d44d781931262 0x12844a8819d13fa) (w 0x2fda2e8c04d1466 0x18d451a84d90d52 0x1cb46468a3d0682 0x28cc75f80f30606))) (q (q (w 0x27f433a89af009a 0x25440cd890f033a 0x29047d88a430942 0x28fc5778a370ba2) (w 0x18ec429872e8dab 0x28fc5778a370c6a 0x17445208675135e 0xc046d48d8e8dc3)) (q (w 0x2e7c03180650e1a 0x2a845b586e11bfe 0x394439488450b2e 0x1b544f28203074a) (w 0x28cc5778a371422 0x243c160817d009a 0x27f433a89af0336 0x290c2508951033a)))))))) (q (q (q (q (q (q (q (w 0x28fc2e88a411f62 0x13643548f8c80cb 0x1cb44658a3d0c6a 0xd841f8884b1d7e) (w 0x29047d88a4300ca 0x24c448782c10ba2 0x6740c9819b13fa 0x28dc0be84a112a2)) (q (w 0x1345198a3f15de 0xd1a032c675135e 0x3afc52043018736 0x342250ca3d147e) (w 0x165e51f86750aae 0xeac55182032041 0x36c79f8ac513ca 0x2f6c0888c431486))) (q (q (w 0x2bbc51b8a3d0942 0x19d44d7804d1466 0x3972250ca3f00ca 0x3cfc56289e50312) (w 0x28dc0888c4301b6 0x28cc51f806515de 0x26bc25082c3009a 0x19443944a18cea)) (q (w 0x174651f84a113fa 0x28fa36ac0650fe9 0xaec4dc46e18e56 0x221474c86e509aa) (w 0x16341e089e507ba 0x232c4ad867d08fe 0x1d4c47088e9157e 0x1345198a111472)))) (q (q (q (w 0x1ccc2cb84a113fa 0x290c35485d11482 0x28dc33a89af0c76 0x28d21e0ca3f15de) (w 0x28f41e08721085a 0xa1437087970f5a 0x290436a8351139a 0x27f451f897f0ba2)) (q (w 0x190451a42858942 0x2bbc51b84950783 0xf7651f8675135e 0x22941ee8e431479) (w 0x134519896511ce 0x27f47598a43050a 0x20421eeca3f0942 0x274a216c20313de))) (q (q (w 0x28fc25089fd07ba 0x128414989fc87bb 0x9a41e0458d947e 0x1e5c3d18a431482) (w 0x28cc5088a390dc2 0x12844fe8065009a 0x2bbc51b8675135e 0x11fc5d64269947e)) (q (w 0x28cc3208a351a76 0x1f7c52189af009a 0xf74498858d0db6 0x19d403284a113fa) (w 0x28fc5778a3712fe 0x28fc25089fd13a6 0x27941348284809b 0xc1c61e404d809a))))) (q (q (q (q (w 0x9a63b186a280cb 0x2e8a142cb350ee5 0x5a408b41a5834a 0xda1e0c1131a16) (w 0x7be0f786150502 0xf063c486b70781 0xf763dd8ea90f69 0x12b2250c87b0a61)) (q (w 0x27cc48d8a85058a 0x31045398a3f14d2 0x1a8c30a8031016e 0x141c38c81ef0722) (w 0x368c00080ca8063 0xecc1d788131682 0x164c2168c2f1ede 0x293c354820305f2))) (q (q (w 0x28fc53489f3150e 0x2bac018890314e6 0x7421b86351ec2 0x7bc38a85070782) (w 0x131422284190e32 0x11cc23184c30982 0x11ac32e86590c8e 0x10a47bd86d7214e)) (q (w 0x80c5fd40318a96 0x29a44f989bd1416 0x98405b834f06a2 0xbcc04b82a9006e) (w 0xf6c0cd819302ca 0x3e9408b8d0b02fa 0x196438e82270062 0x7bc1e084c508e6)))) (q (q (q (w 0x111426084190e32 0x11ac32e86470986 0x1b5c853842908c6 0x152c38a85071ef6) (w 0x5ec09385868063 0xe640798e970262 0xd8c67b867b12be 0x155c2398a850e46)) (q (w 0x49e0fd8c2e806f 0xe640798845068a 0xd84681895f1afe 0x24ec2c990cb031e) (w 0xdc4818583149e 0x282c54386a90586 0x28fc53489bd14fe 0x18d4284871d07ba))) (q (q (w 0xf047b884c50cb2 0x130420c871903de 0x197432384c3088a 0x429c214846308d6) (w 0x1c542838f7b0dae 0x128201bc0310a96 0x29a4543895f0b42 0x3e9419e80db03f6)) (q (w 0x2bac6368ef90c82 0x1c541e08031006e 0x18d428385010e3a 0x11ac32386590cba) (w 0x7bc26084c3086e 0x1b5c23184450832 0x10a438c8f7b0a96 0x2d2413481748063)))))) (q (q (q (q (q (w 0x3dc40f7803103e2 0x1c7423984450832 0x11ac32c84630e32 0x10a47bd854b0dae) (w 0x114c02d81128063 0x11ac32385070062 0x152c36b842908c6 0x12642c340319ef6)) (q (w 0xc42758f71006f 0x4c62a58f7b0a12 0x79c70f849b0d45 0x10a48558b2f1606) (w 0x59601885090e32 0x5ee62a8339108d 0x5ec0f3cb7d1415 0xd8c0f3417b937a))) (q (q (w 0xfe41c2417b82f6 0x1e043c48b450f7a 0x3a640f78a870836 0x185433f86a30502) (w 0xc34534817b039e 0x12ec53f87231236 0x293c25e84e30972 0x155c22e8e1f150a)) (q (w 0x4c428e8b55191a 0x1b5c38c87150852 0x152c01884eb099e 0x4c60b28f7b0a12) (w 0x12640bdc4b9001d 0x18d47b8846711aa 0x142421481650262 0xc47bd854b0dae)))) (q (q (q (w 0x5961588f0a8263 0x11720f3c55b20cd 0x2c0c233849b0972 0x142438c84290cc2) (w 0xc47bd854b0dae 0x235434e817a844f 0x14720bdc71908ce 0xed421642699cd6)) (q (w 0x2724354895f13e6 0xf8c0898af71e02 0x7ec07b805e8503 0x205c408823113e6) (w 0x211442483991542 0xf745468c550f12 0xb143a482811416 0x17e38a841b14fe))) (q (q (w 0x1aa42c98c150dd1 0xa041e08a868503 0x634162805f03de 0x29fc534891b1276) (w 0x141c02689bd149e 0x155c38c8615039e 0x17e38a851d0b06 0x24ec0c682c50501)) (q (w 0x293c53f8a691236 0x2dc0f7c04d137a 0x155c2c1805f1776 0x141c38c86150a3a) (w 0xe6419e89f280bf 0x30bc0f081fb0406 0x78655f871d0d52 0x1e2457b83990fe5))))) (q (q (q (q (w 0x213c0f08a871776 0xb1437588cf118a 0x293c53f8a691236 0x17c33f804d137a) (w 0x12f425f84e30976 0x1964323845904d2 0x1d240bd86350cba 0x141c38a84290262)) (q (w 0xc427584cf0dae 0x89c7bd85090a96 0x80c0728c6080bf 0x39dc4f9895f0263) (w 0x1e2435b8af70732 0x7bc0c68a871776 0x1d245e685831276 0x29a4527804d0aae))) (q (q (w 0x26f453f891b058a 0x1e041408a8682f7 0x270c50587bd0322 0x155c267817b006e) (w 0xb145348a4f009a 0x191c4de8a7f1236 0x12e425d84670c6a 0x117427084bd09c6)) (q (w 0x17c7b88499191a 0x1b5c01884eb044e 0x1c7438c85090a0e 0x3dec214854b0e2a) (w 0x38f46ca8e448063 0x3bc421485550ae6 0x2b247bd88b700e2 0xc478a405f8062)))) (q (q (q (w 0x142c284845c8063 0x16e02d8cea82f7 0x3f220f0c79b1ce1 0x89e18188b50436) (w 0xe52036c06d014d 0x17c2053c7610dea 0x412134cfdb0f3a 0x1dfc7a341059b36)) (q (w 0xc9467642a98e7e 0x1fb413d806d018a 0xd841558e390d3e 0xfbc25e890506a2) (w 0xf3c73b8ffb07d6 0x3ce415383991cca 0x63c577896708ea 0x1b6c4de85d71352))) (q (q (w 0x3fec328890480db 0x26a403690c3054f 0x1b636d89bd0bae 0x40b45389069176d) (w 0x175c4d4818f12ce 0x1bb2179c06d137a 0xc3679c83990466 0xeac1818b9b07d5)) (q (w 0x259c18689c12196 0x26f42eb89a9031e 0x10e421d8ddc861b 0x2ed447d8531100a) (w 0x394354903f0fa6 0x3d14350434f8746 0x1e2c71c85c907b2 0x1fa41a789c11e72))))))) (q (w 0xd9416382b3104a 0x2a2c7a7835106aa 0x25142ca830d134e 0x63c57789b5136e) (w 0x1b6c4de85d71352 0x61b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,15503909011),(2,77380624486820780614983845),(3,51509329287318229683920250671667920900),(5,1135044006570106920),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2576153253188748146221171624812585),(19,32039854985043497856811029),(21,515044718053547161499015979150),(24,229),(27,9298167940976811319452),(30,4685909879624235917343),(32,9408979020254293794868),(33,8781695141205171814550),(34,1724914395572043808),(36,9298280527665604337704),(37,968366286445273128),(38,1753174),(39,104465886683271),(42,113260906135695),(43,12617965620),(45,896320791733747847),(46,1035949974515802280),(47,16108003553),(50,716158662482223156),(51,108203030288100962167283753),(54,53174251830726748555092991984527540253),(58,114362498031749),(65,33852911673054519103692804),(66,1153054010859307153),(69,8892109854235006476424),(70,72845344589573134576918664),(72,6936754982421794078853),(73,8707854109071897763973),(78,389300641935207681905832873525591345864708),(80,389300641935232441916208542080267184160785),(83,42041724011790268927789950927698673716),(84,4422080338314117699579800034803847),(85,72845455265533977341075592),(90,16912449588),(91,17047003262),(93,673467491848248150193405566990),(96,1139543211641413805),(97,515044717463179285298995593348),(99,106389051217826614702506001),(101,6003873048563357055581494565715972),(102,38388006967746290789048373),(103,38387564200851427920691238),(104,136903962984500),(108,2535588422192831436970870953992220),(116,14429708433),(126,100615985537171),(127,122060220391571),(129,8523251546600273862791),(130,1117024663413293215),(132,7181353014),(138,4611978784842451255318),(141,4237628893174279194863951178591881846625591325),(142,3925084980185476507737997389529068100477354016),(144,3456759802611396243640586916833859183545827332),(147,1022588949788674976496357220439),(148,9224385467181551575197),(149,986388934245400723),(150,15503908999),(151,995397782834741403),(152,2089303610390289922561633939619871),(153,995397782834733202),(156,9408979020801700765858),(158,124825870961233410323308582),(160,11474383756343523115049),(165,103915459944500),(168,95119098552372),(176,262460819745340580137078677510),(178,111225344837137533896089641),(179,62870636590030026458628232),(184,9408708759741464232078),(185,549707643026093256057979797638),(186,103366039732276),(187,67102393593621030745907342),(188,5172633491494854327299237135769750),(189,14161658060),(208,3914975527545191823957096362287244),(210,8892344059557907259444),(215,123709957578897),(216,132506252222621),(220,1085491220019945617),(222,14429716639),(223,13245334269153927553118),(224,1148557009375518910),(225,108203546837467422882455593),(226,13208440776058035019846),(228,8560329699926749085863),(229,1335399),(230,16980418723),(232,1008928926440464542),(239,10773132750418941878276),(240,9408965510002818662575),(241,11946721332),(243,2150175606465101724096830399414301),(244,92919806599220),(245,123158255706164),(246,125905692565556),(247,2765619113909890038932020680190259743425265744),(248,125905155432500),(249,774711505958502453),(250,1026915284316102788),(251,1026913085091250229),(252,1026915284114505781),(261,1008926177124515936),(262,27041058653990799869635227655073473096724599087140),(270,77077913376038257987870882),(271,314458461742156200117205365360407328833584),(272,819750800968704134),(273,1035927981531660455),(274,1035923583082487942),(275,4665432111125777069031348109369396),(276,1035927981531652230),(278,21104030014092485154350856367713730626),(281,11806208975238309601309),(286,711654512695975969),(287,77078208559968934146867240),(293,262474421489161483201370275844),(294,107598382910851808959569961),(295,1769972931565568044),(297,4612194980714175078429),(299,21103786602892809248501934089470025760),(300,106115557187636),(302,11363649245956354228265),(303,1573027),(304,102266259734690),(306,106115557072948),(307,93997782959210404992327709),(308,77078171598917448884560032),(310,9195003956),(311,89464680079549716725309476),(318,122060220457095),(320,21103786602893413711402746301108322336),(322,633898146381118055256826503330),(323,402911936814960922834865905627892243546116),(324,4237577169922017619586524747367021285474795552),(325,1022632168259496368033604354070),(326,13208337187768711503919),(328,1720444885033271343),(329,16711688304),(331,105016045478050),(335,1148544913472413903),(337,314470925933356883127793164305),(338,9445881522747390787746),(339,6490965335168142515585025535623208),(340,77078356057357582922604706),(343,14610298723676822274079),(348,139104395993245),(356,500914421684389411279827512961182669799440),(360,77378373722796522057474193),(366,4503172830366779974592985813885070),(368,1085469776657268881),(374,38387453448309597328900127),(376,96718677764131257546350633),(377,6490997537929994748837374642683933),(378,1144037465621446814),(383,5192920853160968408155732638793927),(384,7261357684283166105865730734260265),(385,12282388532),(386,12550823988),(387,12013690932),(390,53174251830722516945582284928601882653),(393,1387141674136010772),(397,14130714927699797540944),(398,13825712261),(399,12617809972),(400,102815344336948),(401,139100906020916),(402,103365100068916),(403,139100905775156),(406,15503909047),(412,15385147558008749203492),(419,886396201694690895436865437737),(420,88517128732700),(421,945853788350210075),(441,139100905906228),(442,72845898068465885713260701),(443,5192923331761462150471321870934178),(444,103366375276596),(445,12282265652),(446,1139514621251829917),(447,140200014766132),(448,106115556941876),(449,37782141889190203077427231),(453,1153060604707446836),(454,11946795060),(455,9298023809293376258100),(456,67),(457,15348254055017117622289),(458,1139514621251829812),(459,1135011021691519029),(462,14352044306644888551455),(477,1148554259388358860),(478,1148524020670759074),(479,1040437629077045423),(482,118210453299336),(485,860288145685758111),(488,69519986892864312807817256),(491,1148555357825917087),(492,864796144030818462),(495,17114800353),(498,792320012706673068033370742801),(505,1148557006153900192),(516,633897844408075202315341512864),(520,1148554259522396319),(521,15100797078),(522,15100993695),(523,887298196832829572),(524,896305396087570564),(526,124804368744580),(528,178125984538633),(530,132506520928461),(534,314470019275912664308439752745),(535,15369732301),(536,10537320593),(537,314470925933374899175100301343),(538,15369691269),(542,97867273379892),(543,3763487110841554223108),(548,1148557006153900205),(551,122060220784775),(552,127008023134343),(553,1035945575865442438),(557,1049456924771401865),(560,15385530370027141111849),(562,14161313844),(566,1513271053555212304),(567,210015244607582),(568,314474552489409746191140593681),(571,12617998388),(572,943345372953688209717109497897),(574,38387195256937462955900969),(575,1144031963700273247),(576,257522055762161382530610438152),(577,1843415),(579,61151708623732123861249260337978802217),(582,38387564200849226951163935),(586,107599010140683813456879657),(590,1135030266031128732),(591,1153060609539834076),(593,7896012694752540540980),(594,11437229051169969790983),(595,1148557009375387855),(600,96718751479049958212427805),(601,11363649242107862032389),(602,314474552821352054828417941533),(603,122060220588179),(611,1026918582850756660),(613,15385147558008279416877),(623,131956496613585),(629,8302016733900568805522),(632,1153054010859167904),(636,68010268698575905854128144),(639,279808000370424893023302664236),(642,1153045214363123871),(646,140202431144134),(648,1017935026518900883),(649,139101174423604),(653,8194355942810861777645007886712854),(661,108202919607636519708975187),(665,440744437197611923515934212148),(674,15495837029652341907482),(676,1135030265091489948),(678,1153061707440644256),(681,1794203),(684,1148557009375043636),(686,20771337599837721755952508793843449885),(690,140204443664480),(692,139103322169537),(693,33249260523575288963399721),(700,1148557009844699232),(701,1013422626704695429),(706,1139542661952815261),(716,106389051208812818512216095),(718,262463237855265752723526688774),(721,123709756727446),(723,631415919036265032420110344324),(724,16107708575),(729,1148554809277931677),(731,14698602655),(734,11275493428),(738,13208364209366676987945),(739,76775054655261157344133270),(743,287236245327359959558202499117),(747,136902151045160),(752,26125523834744543262775689672621798926481331822614),(755,141302345375880),(764,15436906723),(766,15385147569556574478396),(767,11363649242107862130708),(769,32519827695370897247811887619988051895008146866212),(771,107599010140684363212816420),(772,139104932987105),(774,801736402056486964),(776,940931148534693700615275003949),(780,636377956280470972875318091816),(781,77380661420846272885686447),(782,108207052178212438181470291),(783,90169349832837),(784,136904298168416),(785,108202698242201286250643479),(786,108202919607636518030991401),(787,1491011),(791,9372026984762030350542),(799,61151911480016112704235382378603331625),(801,1067474069577007261),(802,1013431975707672733),(804,118211661512887),(805,8892344050210917433480),(808,16107430033),(809,2150170653798176453410861072367660),(815,119687567288493311217205314),(822,2576123542324171682469133957726216),(827,1148557009375469730),(828,314474553079768606944965091376),(839,307042983687519092713074475052),(841,19647332212729982784610326),(850,1135037413527748780),(853,108203030288100962368938063),(855,95043279612811680623459137951651500832986439092682781),(859,77078245444448234050519202),(860,13503584177088541343790),(861,311994441502579288907440308268),(864,9408979020801700544564),(869,9408979015305954599074),(871,104465886666804),(872,1080990918592037060),(873,287234733911821991750637264932),(875,116009349562505),(876,1144045712428351662),(878,9408979020804250935458),(879,1139542661549391900),(883,279807698323392388059114111008),(894,1153054011261837488),(901,1144037465621373086),(904,115758484614792717451845673),(915,38387564200851425974476841),(920,141304224317492),(926,314473646274736963220564008998),(929,9335137989766461898914),(931,13577925166514477817921),(933,1153060607592603709),(934,1032479775680835256239520129065),(935,267897727153599900899482910248017527917375774766809092),(936,136354543149262),(938,1711436585126035516),(939,41875347376097628528194821716127580294),(940,314474553190408538990240464925),(941,9408965508355296051355),(942,9482770506747238678720),(943,38388006967746293205024828),(950,626472622134718654160500687036),(958,108314512900148),(991,1751936540138848260),(992,67102393472023290916814995),(993,1769950938648330244),(994,1787965337157812228),(995,1860020734655873062),(996,1751958533056086060),(997,1823994134176776196),(998,1842008532686258180),(999,115463853326531619520241686),(1000,15385147558008749203476),(1002,3514653),(1003,11843318661460032880688),(1004,1153027620096827559),(1006,14429905032),(1008,2576106208444534829790038247866390),(1009,1148557009375166637),(1010,9998612718994336612418),(1011,19647258425752038611853334),(1013,3481873),(1014,131957302001805),(1015,1072091135268264128056886992937),(1016,26296534901074886576562205),(1017,11806353092076256960529),(1018,12617777204),(1019,3318043),(1020,3416349),(1021,262470492037476332793191841836),(1022,3547421),(1023,3383583),(1025,3514655),(1026,3547423),(1028,118209782366374),(1029,38091780377421361216578730962790555272452992466973),(1030,12282232979),(1031,3252519),(1032,11437445230550093045801),(1035,3449129),(1036,3481897),(1038,3547433),(1039,14093884498193834369086),(1040,9187523476188339896360),(1041,1783483730447679532),(1042,1819512527466643500),(1043,1842030525603495980),(1044,15100780691),(1046,9371909852130196578344),(1047,628941248031114869486241693846),(1050,115154169283443240294711316),(1051,279804977834402326029422370845),(1053,3137847),(1056,2576175538829575279709225532833823),(1063,3547457),(1064,38388006967746293205024816),(1066,3252549),(1067,9445881516150992003248),(1068,1144046262788169905),(1069,224305472905220),(1070,118207835955252),(1071,14352044306644888641580),(1072,314471831225602389870454767636),(1074,14942340130748496445506),(1075,124826092304153396034289690),(1076,14610298737421724516418),(1077,126035018123768025208995866),(1078,129661795582611912733114394),(1082,3383639),(1084,2056412),(1086,3514711),(1088,886432171444096440866301599782),(1089,3252569),(1090,309519165997544756919495245870),(1091,3318105),(1093,15385134060406556999730),(1094,15532708012996233412658),(1095,16711950460),(1096,111225787599531549271654441),(1097,125356272173108),(1101,3514721),(1102,1335348),(1105,3416421),(1107,3481957),(1109,33249260523574189116170278),(1111,3449191),(1112,3481959),(1115,131951194325124),(1116,77077913200374231879385247),(1117,72544109479557728331432071),(1119,118210252169382),(1120,1143994578694602878),(1124,279807698323500495343442067494),(1125,3481969),(1126,1966243),(1128,15237560107816880586802),(1129,9335137974920974434463),(1131,1008886589873487968),(1132,9445881515601102094555),(1133,10737664016),(1134,8523265057398753345686),(1135,279804976653788186214161260582),(1137,137454121574547),(1138,631422264347052794260856381492),(1143,2353026940507877404979661744947236),(1144,132506655137927),(1152,1148555906574942260),(1153,139103321735302),(1155,118208238706824),(1158,140754468184116),(1163,11806425149670295044137),(1169,14020088513049668231213),(1170,38388006895683748747452445),(1172,9335137974921981083700),(1175,2109620683221846651329439890481184),(1184,77078319244940828349309135),(1185,711649014467035166),(1187,9445881489758954471581),(1191,118207634505758),(1197,14093884498193834369118),(1202,14020097521897922011165),(1204,9408979020254294057170),(1205,139100503121972),(1206,37783433390982034291671069),(1207,11806208975237504294929),(1208,37783433336941040001228877),(1209,51177428023221085793878941840464576518),(1210,1761373),(1211,9408852893623519559732),(1212,15101075589),(1213,136354073264332),(1214,4685968444011913281567),(1216,127008694296791),(1218,9408924951215812640820),(1220,8412706195643724701748),(1222,37783212016539602115731488),(1223,130857387729111),(1224,14905541226988472623148),(1225,124826276857169123924820030),(1226,13134545706772720951337),(1227,127558852305022),(1228,9335137994714264338594),(1230,139650258878516),(1231,3164365417335621246404594833367072),(1232,72544293960510362747142301),(1233,633902378470167539337678536756),(1234,83022322901044),(1237,631425893485965129096285642804),(1238,887309742778802308),(1250,8782545833105299738314094001070109),(1251,9445881516150522241184),(1252,136351724003460),(1254,869298643609600052),(1255,139101174472756),(1256,945894393560867997995703713862),(1258,77075441242078467832651828),(1259,38388006981259840396443708),(1260,131952133980306),(1261,7084410009701508677684),(1262,1080951882170687620),(1264,2040049),(1265,4612194980714644938793),(1276,140202430685341),(1277,11437373174605322534943),(1283,72846082535909921343668276),(1289,287221736446443472858439221268),(1290,118209782030471),(1291,4686035992508094652447),(1292,140204713058509),(1293,1153061709319733421),(1294,38387453524891682856165414),(1295,20771337609745775615891122542405337132),(1296,77380587633869427754893516),(1297,16979828788),(1298,1153060608935755933),(1300,136349240836228),(1301,140202431144086),(1302,314470925970277376929588224038),(1303,120410952949910),(1304,2576175538829464527169595507990557),(1309,936845490254913678),(1317,14647106643980540108804),(1324,869299194305052831),(1330,1044958823239434373),(1336,100616186880052),(1338,93091014645392451370721300),(1340,1153060608935755995),(1342,14905446623357811671084),(1349,11806208974138932191261),(1350,76473782579684604398510133),(1351,131952133947524),(1352,9408979012556504358964),(1353,1720444885033271358),(1354,14093884498192558907423),(1355,1720444882952806462),(1356,1148541614803255489),(1357,37781330218939061262123040),(1358,13154877492),(1359,9445881522746920943823),(1360,3383607),(1361,14093884498192760234015),(1362,3416445),(1363,14056855885013754445856),(1364,421971238626495625348940635779010127872006),(1365,131401304367238),(1366,1071984270166614182),(1367,314473646274736963223181254703),(1368,1153061708313116883),(1369,9408924951217691918511),(1370,37782658519626953905217568),(1371,11437445226701668032534),(1372,11437373172956055117855),(1373,1148557009308385505),(1374,140202162667679),(1375,3383679),(1376,3137917),(1377,2576175539736011317931827882352669),(1379,123709488226454),(1380,1720453),(1381,2056325),(1382,569519219118942952499522371718),(1383,8560325195772399239301),(1384,14430027923),(1385,19647258425753688349073437),(1386,13208364209916567396422),(1387,1148557007965921468),(1388,1116981224716894238),(1389,3121473),(1390,17047625854),(1391,1157565308677881920),(1392,1157562001888608320),(1393,2271904730338006202848682145497134),(1394,106113677393950),(1395,1153054010859307228),(1396,1148557009375428796),(1397,16107708528),(1398,314474552489432272435614580767),(1399,2040039),(1400,1148541614937563329),(1401,140204713124072),(1402,7932847631706153353351),(1403,141295700901952),(1404,5192923331756370241040753789149225),(1405,1148518521434792086),(1406,118210117550132),(1407,140749702610984),(1408,1148518522240098454),(1410,2892097),(1411,250093206785087918140614320157),(1412,15827743316089871400992),(1413,127008023134358),(1414,1794205),(1415,16980263117),(1416,9445881522749269713084),(1417,14093884496544365289527),(1418,140202162249863),(1419,14093884496543291547703),(1420,3137857),(1421,106113676853276),(1422,38388006967746293205008422),(1423,2629943),(1424,17181909233),(1425,14093884491596093415511),(1426,1843405),(1427,2576128491667288936085707345477676),(1428,633901471333153050184327233708),(1429,1085491219013312672),(1430,16980336850),(1431,2039977),(1432,1144032512986611838),(1433,12617670708),(1435,968383332164452484),(1436,100617260548159),(1437,1153061705292841119),(1438,1802455),(1439,140203907621023),(1440,1396163716931960851),(1441,77380587498732848208527522),(1443,16980263069),(1445,127557107761288),(1446,9445602263833949544608),(1447,3416373),(1448,9445872508949925167261),(1449,1761415),(1450,1679517),(1451,1144050649156542516),(1452,1148522920622260386),(1453,38388006850631808145678353),(1454,287221736372624968617094840352),(1455,131955825238184),(1456,963870386554126469),(1457,88521356574736),(1458,140752589529248),(1459,16711983268),(1460,123705595445384),(1461,3383655),(1462,37783101291044110716018729),(1463,4259926916113691908810741788105534876766470175),(1464,1135030266232430748),(1465,100615380688935),(1466,1148550411231821983),(1467,1080964526017396868),(1468,9408663734191759048854),(1469,314474553079777614144353992736),(1470,12953297032),(1471,10939973686),(1472,1013431975908999325),(1473,132504104542374),(1474,1400655222401368096),(1475,309521886338902304169849667620),(1476,3121509),(1477,309521886338902304169849552916),(1478,279804976653788186213557207060),(1479,2150128559605231334346751075393563),(1480,11843332145867213127700),(1482,12953239697),(1483,106389641527148872808505361),(1484,125909316911319),(1485,11945877556),(1487,11437553318590417354790),(1488,38385793119740276106379296),(1490,1139542662422175796),(1491,21103604058730494755186195042805252104),(1492,12953198728),(1493,1581201),(1494,38388006967746293205286953),(1495,11843372712352948125756),(1496,37783433305389451108974621),(1497,15532901661179784798246),(1500,11806488217657465503775),(1502,132506654629974),(1503,126035128889807458127020068),(1504,8195039304452853096163089016373292),(1505,105565398417460),(1506,314470321470415540720478142508),(1507,11363716799950899028004),(1508,15385147574505182167100),(1509,309517654655852330344134361124),(1511,71946818293846412130159858474379812902),(1512,16845668404),(1513,1126024165750956215),(1514,89464348029142593159110694),(1515,89464680070535919931039782),(1516,3969690553638714945877731433676775144420655140),(1518,138003609215126),(1519,14020097521899197399100),(1520,38388006895662307465281567),(1521,77380144655275139454468253),(1522,8855464076159572877366),(1523,2150190453584585897409895756611588),(1524,1032473428561901739074327486470),(1525,287221736446443471758726266900),(1526,37781330218940160975093792),(1527,9445818464106941382829),(1528,120957353345158),(1529,1148555905367113890),(1530,309521886338974364513270726688),(1532,309519165960660268822827368477),(1534,77077212197062438848536726),(1535,96723215802817967316017181),(1536,3547447),(1537,38387564200847577683779625),(1538,14094316844858177626215),(1539,3547445),(1540,3456759802610970310560007358970267057571020804),(1541,1148555359906676799),(1544,2535581002713029497046704324870164),(1545,14093884498193632993367),(1547,9482747975546707083364),(1548,1157565308677881968),(1549,1157562001888608368),(1550,8032775075259130361906439567818796),(1551,89464680070542517336350758),(1552,8265145769249180598430),(1553,9445849982156366151837),(1554,2576175538829206173676120551186449),(1555,1720444882952634419),(1556,131952066830448),(1557,11437373174605322436639),(1558,1153061709319880894),(1559,1022576860013929463193937829926),(1560,1720413),(1563,68009789011172395167391784),(1564,126035128835757662777286697),(1565,15790975927630359339028),(1567,15089999660526313381934),(1569,1310853),(1570,1228833),(1571,11437274089915827929119),(1572,287221736446443471758726299680),(1573,14020088513050473963612),(1574,38388006895662307666608159),(1575,936835043887792261),(1576,1384608),(1577,96718234826099057001496593),(1578,11806353092076122742801),(1579,7084252354570109820981),(1581,314474553079800153585719427120),(1582,287228385538451353318900097044),(1583,1445689568937689110),(1584,19647332212727234408218646),(1585,1802309),(1586,819750800968704151),(1587,1761476),(1588,14093884496542821785631),(1589,15101214877),(1590,106115154305160),(1591,314474552489441279634735104029),(1592,14093884496544566927454),(1593,14429610120),(1594,1139537163991171100),(1595,3137895),(1596,16711950529),(1598,138555176222816),(1599,13171538285660035973180),(1600,8194885799887723269927340828000285),(1601,262463237744553761983627837444),(1602,14430027926),(1603,9150584977888808198276),(1604,9408965508355497402529),(1605,118209782218888),(1606,2040037),(1608,14765047921),(1609,16107044928),(1610,15101100189),(1612,38388006967746293204910118),(1613,1148524020133937302),(1616,14093884498192089145375),(1617,314470925933343350887830331423),(1618,287236245327382478658266857508),(1619,38386973832963681350451231),(1620,564558692109422070631152033820),(1621,131948911771664),(1622,1153060607928934560),(1623,14094442976435948740702),(1624,6247616059698610531864942471454761),(1625,77380144655277888233537695),(1626,126035128849273409461723177),(1627,314473646385417427662821318697),(1630,14093983877),(1631,1148544910854865071),(1633,981902929958592674),(1634,15100821661),(1636,11806479219254303629329),(1637,9335137974922383736992),(1638,1148557009911390269),(1641,38387121307833780555612201),(1643,125355601207437),(1644,9445872513900143747260),(1645,1044962122311270535),(1646,77078356138415229255475362),(1647,5091194330589408840910329814319152),(1649,9445881521095975510191),(1650,633883636688441236072824627301),(1652,127005875388551),(1655,1116971880008785961),(1656,8855256897381701705751),(1659,314474553190408551085539557407),(1660,1135012671898640540),(1661,87421308928054),(1662,100616052547697),(1664,115460348697398782632910958),(1665,38387453479834795660148768),(1666,2576145825245948775514051426254880),(1667,13208364209916567396390),(1668,15570960517),(1669,963870386419851397),(1670,968362990125498500),(1671,2576145825245690521095919175467039),(1673,7748766888976957276835357435682910),(1674,1080943079768596521),(1675,141302345474184),(1676,8191336271656999207062),(1677,13134644792563942072388),(1678,100615851221105),(1679,8117414159882596360325),(1680,1148544912465322129),(1681,9408924972108614082722),(1682,5172638443557316751253578446143660),(1683,9298239956233342033961),(1684,1144014365272825887),(1685,314471832996706020120186093616),(1687,37782916774043986040168465),(1688,1139516821281816738),(1689,11437373174605322559519),(1690,2535581005434108737882547498123296),(1691,1080969473349263401),(1692,314474552120375782775898505247),(1693,12282232991),(1694,14093884498192089227295),(1695,9297978754048064987190),(1696,9298194926832661831741),(1697,1153061709118423103),(1699,1080995317645164711),(1701,16712081633),(1702,8560113498003617153156),(1703,100616455315519),(1705,1139528915506970783),(1706,1153054010859290769),(1707,100615985438856),(1709,1950157049103310870),(1710,314474553079768621790184005663),(1711,139654687866980),(1714,10920940888539839766533),(1715,126035128867289459990429732),(1718,77380144848943670346965168),(1719,132506654990502),(1721,869296994543485073),(1722,1114145),(1723,1720444883154198590),(1724,123314603042287727034376258),(1725,111225344864159682825822285),(1726,1148550411634393254),(1727,11806425149670160670752),(1729,15089914069593136472110),(1730,968371787091099795),(1731,1396163717401862163),(1732,1117018059497611305),(1733,1080994217999442092),(1734,132506654580869),(1735,108202698242201285109932073),(1736,108202698242202934377373737),(1737,250083535267882063511752671273),(1739,314474553079777614144219832368),(1740,140202162667727),(1741,1117015317564457119),(1742,9150553449942234685590),(1743,1139547059596484767),(1744,118209782268051),(1745,11437373169107428777991),(1746,7674638256169058181253),(1747,1148557008100139198),(1749,20771479613851007288923743741341335581),(1750,1720444882952609823),(1751,122060220711071),(1752,1148556460290736284),(1753,11806479192865823432736),(1754,14020097521898996146236),(1755,5111781310923520682971924109066400),(1756,1153054010859307201),(1757,14430101663),(1758,14020088509750529458235),(1759,14020088509750529450013),(1760,9408979025201693687970),(1761,1148557009039663292),(1762,89070240841860),(1763,14905469169393964777511),(1764,132506252460225),(1765,111225787599531549271793705),(1766,1148557007093506231),(1767,1148550410023739551),(1768,1116971876787429407),(1770,9298163434072474353694),(1772,1396220891536703526),(1773,107598678076773038438522948),(1775,14093884491595489198127),(1776,1148550411634622679),(1778,1153054010859290781),(1779,1148557008100139191),(1780,108312969494662),(1781,11806479192865621934111),(1782,76473450488747290592059524),(1784,5172638446277990141194655717916862),(1785,80273342496881),(1786,118207567093831),(1787,72845418376549429549342860),(1788,37176867309135595300978710),(1789,33854018585804027250196524),(1790,881448370657337264748827582469),(1792,118211594346631),(1793,1148554260596318343),(1794,11363433064927097757716),(1795,9297839136966555172918),(1796,11363757335096324431892),(1797,129660762420795607546511374),(1798,15237582613718174720022),(1799,31133566412661804285370376),(1800,139104865722574),(1801,1445725307562344510),(1805,1085473625552068770),(1806,1085494518219407496),(1807,136355616866513),(1809,1076474674043977864),(1810,9372080983420290474079),(1811,2576175539736011317933477284249655),(1812,9408979020803647176866),(1813,17114800369),(1814,11363757328498919055401),(1815,77380661366798129219485894),(1816,2941239),(1817,26296534923593984359268383),(1818,986376289995956364),(1821,111225787599528250737033264),(1823,37781330218940160975044630),(1825,16712081601),(1826,131956026753228),(1827,8855477608954727776388),(1828,2292179711696774801765023678332960),(1829,1761413),(1830,1044949476517675141),(1831,2251609940124150302693580440264748),(1832,96718751479049957876768785),(1833,118211594543263),(1834,1044957722989609096),(1835,127557309087877),(1836,84672462872628),(1837,255035295425001063863829135382),(1839,14905446628856175190060),(1841,15638126791),(1843,77380661380295180246335647),(1845,139104328851662),(1846,1720444885033402462),(1847,107598678076772488547999780),(1849,515044718053547153251739172996),(1850,1040432131183337631),(1851,1148522919883980959),(1852,9372081033455855206592),(1854,14020088505352482988085),(1855,16980582593),(1856,8302034753246812422172),(1858,124826276857168573564903465),(1859,11437445232199360462895),(1860,9298023796647515365416),(1861,13208337187768711651407),(1863,1148550411634622662),(1864,68010157747890537482051728),(1865,108313439436965),(1866,12953313416),(1867,140752589545631),(1869,3984960646211910934569),(1870,38387674912839417496821815),(1871,16980582625),(1872,14429716615),(1873,1310865),(1875,314474553079768622890031177759),(1877,9445872513900143747292),(1880,14429905056),(1881,17114800321),(1882,12282380423),(1884,122060220809399),(1885,124826276857169123925016614),(1886,10738606213),(1887,16980582641),(1888,107598678058758090038738980),(1889,111225344855152483302244369),(1890,314470925933374897526839713823),(1892,14093884491596093440062),(1893,115457101755155197662339103),(1894,1114135),(1895,188425),(1896,88512699531280),(1897,7637744759774295195784),(1899,14429520007),(1900,7121262956101197283358),(1901,1310855),(1902,38388006967746293205286972),(1903,1148550409084076191),(1905,62870636653085369849487496),(1906,100617260753055),(1907,14429986975),(1908,140204712665245),(1909,77380661420840224095264902),(1910,11363649248705133297709),(1911,140202162233477),(1913,38388006967746293205090369),(1914,107598678099293235598630948),(1915,1153054010859307168),(1916,869299743725289634),(1917,15100780677),(1918,4612194980714980483113),(1920,136350113390724),(1921,9445881516150320775343),(1922,1802373),(1923,132506655146191),(1926,17114521759),(1927,1013430876867518624),(1928,9445881516150522241214),(1929,8264852992934283845665),(1930,1876178),(1931,1026944420903944222),(1932,12953313430),(1933,12953297046),(1935,77380587633869427754893522),(1936,14899929286),(1937,1153060609606557853),(1939,1139548160517439645),(1940,16979828869),(1941,12617924660),(1943,2056388),(1944,118211594543254),(1945,16980304077),(1946,10671538321),(1947,16980304029),(1949,19647332235249081641074710),(1950,1013431426019033128),(1952,14093884498192558989367),(1953,77380661380305075582533672),(1954,17181909221),(1957,711647912471830561),(1958,122060220809351),(1959,11806353092075787255839),(1961,232751467765222564116929134614),(1962,9335137996365948010660),(1964,2353039321721917269672125079879748),(1965,11806479192864413949969),(1966,77380661420845722727334094),(1971,1153060607593439420),(1973,10738720903),(1974,15101075592),(1975,93998668456996079970009126),(1978,1802387),(1982,1013430876330262687),(1983,1153061706366836926),(1986,1085498367583903910),(1987,11437661439067005837365),(1988,1843419),(1991,9408956494009484419229),(1992,8523125425466923597956),(1993,1396198901773951026),(1994,16711983273),(1995,1117016417612955807),(1996,9445818463007429746864),(1997,132506722082952),(1998,1044962121103302792),(1999,11806353092076257116189),(2000,17114521807),(2002,1228933),(2003,14899929271),(2004,1085495068646211720),(2005,12282232967),(2006,1396180210076278806),(2007,1148557009375502556),(2008,17114833145),(2009,111225344855152483302187025),(2011,313097663141318795318183817996187671453725),(2012,1148554259388268703),(2013,2535581005434108737882547497992209),(2014,15237433991083321770006),(2015,1468229559052197894),(2016,12618469214426065682454),(2017,10537279624),(2021,7464808182514804135206361469042733),(2022,108203030288100962167349295),(2023,14020097521898996146268),(2024,11843381700307326525471),(2025,1008924524165496928),(2026,13577312604388730724400),(2027,1116971880009179217),(2028,1000352269977598010409147957277),(2029,1148554259522642124),(2030,1121528257067221088),(2031,1720444882952609847),(2033,1044962118283944007),(2035,8892380099902751432838),(2037,1035927981732978822),(2038,1761485),(2039,16912449632),(2040,9150670551779823460556),(2041,2576175539736011340463570250334263),(2042,1148536115768393768),(2044,111225344864159682556985361),(2045,11806425167262682431505),(2046,7637744768021773295752),(2047,16980336836),(2048,1116992773749923863),(2049,111225344855152483302383633),(2050,9445881522747994783951),(2052,2576145825245948775514051426123793),(2053,9335169516063365193854),(2054,1139547610358268000),(2056,1121524412534521910),(2057,1153061709319626942),(2061,16644194441),(2062,631425893485965129096285642909),(2063,11806488200064071442464),(2065,38386863053418398359117856),(2066,38386863053417298511839264),(2067,1139540462795194525),(2068,15237582629113283747895),(2070,12282224785),(2071,15237402452140222750751),(2072,314470925933343354736255344681),(2074,1679539),(2075,2353039321117269878901727427895332),(2076,1010196854899879905402200621122),(2077,10738647173),(2079,115457101755155196991250463),(2080,314470925933311831188131192863),(2082,1029997548557217048855180664870),(2083,14130597807717649653791),(2084,127557309087879),(2088,124807321936022),(2091,16979828883),(2093,9335169514957343031326),(2094,309519165960660268824102510624),(2096,139105067270350),(2097,435580207154399965940830382033066233430045),(2098,9445881522749135626430),(2100,756683909819277361),(2101,139104395993248),(2103,11363649245956488470569),(2104,28409064391208423985656142097124633493288001970198),(2105,1139514070556450970),(2106,1117019712993394728),(2107,1022569606016082725675769102377),(2108,9335137974922383736991),(2109,116011228913830),(2110,1144019320927789214),(2111,1153045214430617793),(2115,120957152002207),(2116,139099093852317),(2118,114362498449553),(2120,127557309071505),(2121,11806208974137992667153),(2122,124827752659750363341840478),(2123,1008906932583137310),(2125,1000352269977598010409483690016),(2128,1139542654636507164),(2129,14093884489946221633567),(2130,990892534208200836),(2132,1044962121035686024),(2134,1044961022799651021),(2136,15237582609869884022815),(2137,124826276857168574034927678),(2138,132505782591621),(2139,141304224686144),(2141,628943061603883831368224251945),(2142,287231407963689860433635999773),(2144,702640713217089569),(2145,9371765736939972976680),(2146,127008023134391),(2147,118209782169747),(2148,122060220711091),(2149,4685909879623765975069),(2150,4686035998006323879967),(2152,314474553079777614144354091049),(2154,14020088509750999482428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37da1a7c7991e21 0x26ca043c8e5010e 0x2cb466143858062 0x2c3c4b38ff50783) (w 0x394c5968e44879f 0x26f42838ebf161e 0xf3e28383ce87b7 0x166c7628f151365)) (q (w 0x26c402583cf1382 0x26d475f84831376 0x141c2eb89a915de 0x12e1ed8945137a) (w 0x12c02484831361 0x1cb44de4049937a 0xf3e32e89b28097 0x175c4d490c30ebe))) (q (q (w 0x26f457789b50ede 0x2b9a025c04b082a 0x17c21edc9bd0f56 0xf6c79e84e5033e) (w 0x26f402589bb0f56 0x145c27585ea8097 0x2c342bb8f750332 0x175c4b3804b1d12)) (q (w 0x137a025c749137a 0x2bbc1ed85e911b2 0x26f402589c10f2a 0x34bc34083ce87b7) (w 0x26f42eb89a920d2 0x2c844dd43cf920a 0x20843ca81a3079e 0x27042d989270b96)))) (q (q (q (w 0x3d0c11f41a3937a 0x1e541ed85570346 0x223c4de804b1382 0x394349404b937a) (w 0x168461241a38746 0x1e543d589c11376 0xd8474f872b137e 0x3440d58905124e)) (q (w 0x175c4d4817d036a 0x25144de8049135e 0x13cc61b423f8096 0xbb41f590691d12) (w 0x34f447d884f0756 0x26a44df8049135e 0x13e21e7c9bd0bae 0x27044dd83cf030a))) (q (q (w 0x1e843ca87ab0c32 0x26a411f85eb0bda 0x12c4a289bd0bae 0x34f41d58044847f) (w 0x27041ef89bc808b 0x60402489af008a 0x26fc4de85d71352 0x15d42bb89271d12)) (q (w 0x175c0258945047e 0x3ec4005404b937a 0x8fe4de804b1362 0x26ec42282f30619) (w 0x26bc4de800b1d7e 0xbce02589b10092 0x40fc68980f31289 0x26ec1798b6b157e))))) (q (q (q (q (w 0x26d43968ebf0c6a 0x26bc2eb89a915de 0x12441689bd0016 0x12c4d8823f1382) (w 0x213c036830c85e7 0x2bbc4da8ec911f6 0x20b44e0800b135e 0x430c02589b10092)) (q (w 0x175c4d4823f05e6 0x3afc4dd406d937a 0x26c4005806d047f 0x2512036c9bd0096) (w 0x270482082f3a112 0x259c068849f0f16 0x160c4d48aef136a 0x249c75f89bb134e))) (q (q (w 0x12c4d8800b00da 0x26f42eb8049135e 0xc3639589bc81a3 0xacc067835302c1) (w 0x173c4be83ab007a 0x2e9417986a90e4a 0x175c4d489b71366 0x324401c8329105a)) (q (w 0x344186879f1376 0x27040248aef136a 0x1b449385831b82 0x259c02589b10016) (w 0x12e4de8c8d137a 0xa9a036ce9f1379 0xbd476488fb109e 0x2bbc4da876f074a)))) (q (q (q (w 0x162402485d71352 0x269c4de86db0096 0x2702036c06d1362 0x1b64de806d1f62) (w 0x44c7d2807107a1 0xc343c582f501e6 0x1b4025804915de 0x26c2024c5cb137a)) (q (w 0x8fc4de80491d3e 0x318c68d4049937a 0x23cc45189bb0bbe 0x1eac2eb86191cda) (w 0x26c418687951382 0x26fc02585890016 0x26f457789b50092 0x9ac372400b870a))) (q (q (w 0x1261af82bf062a 0x1872025c3a91bbd 0x1b63548707180a 0x1a5c5a8861b06f9) (w 0x29e472240d189da 0x15d4018907f20d6 0x5863d481b7195a 0x8fe66c8ded0ecd)) (q (w 0x41aa135c1e9063d 0x6040d142a7833e 0x211438090288347 0xbd6181889285e7) (w 0x8c34187cd10b5 0x712011c6050c02 0x6cc51d430d837e 0x1d9c6c5876886fb)))))) (q (q (q (q (q (w 0x36d45608d3c870b 0xf3e61887528753 0x1dd2058c0b10999 0x4bc42e431b8636) (w 0x1df420b838104b2 0x3b9c6338b3d113a 0x106360804087a3 0x2a1edd0b508c5)) (q (w 0x273c79542498492 0xfe65e8878287bb 0xf4220bc71b1e55 0x3caa20dcb5304da) (w 0x72c4c5445d8e3a 0x106e20d804c88cf 0x13223ac30703c5 0x3e41e884999c96))) (q (q (w 0x2ef445b43d1809a 0xf44089449b9f22 0xc1c1ee43d18836 0x7c60f8831e8837) (w 0x28a2250ce31066d 0x14e2256c0ef01f2 0x3e4089805108ba 0x12fe4518ec088bb)) (q (w 0x2ac4728ee313a9 0x1c0c3848bc88157 0x13961f58f3b108e 0x16f47b58c431451) (w 0x13ae0ce85cb03d6 0x3caa27cc19d0fe9 0x338c20245398e2e 0x36aa2a5c3bd04c2)))) (q (q (q (w 0x136416280b50d02 0x246c0208a5d1b12 0x6a40d981ed1276 0xc145a6854b02fa) (w 0xf4427c895f0b2a 0x3acc0f5800b149e 0xc7c0e389770a72 0x2e5c5d5891a8083)) (q (w 0x16542b18d67112e 0x2c6c48a4f07a2 0x155652e868103d6 0x4ce0a781331311) (w 0x335c2aa893b0352 0x13e44af831f039e 0x10457b803103d6 0xf8c18283071d66))) (q (q (w 0xc7c0e389770ede 0x12842e240419e56 0x1a9c35e8a690406 0x12ec6108516829f) (w 0x2c0a78c890df6 0x9ec0a8839914ba 0x3942a5840503da 0x27cc4c2879b1c36)) (q (w 0x147c27c895f14fe 0x71c4bb853907a2 0x1c7417b8041063e 0x3acc7958303060a) (w 0x319410f81ee8083 0x111408984d9058a 0x384403882511236 0x3a4c6c481b30aae))))) (q (q (q (q (w 0xc43fa85171bd2 0x27cc2c983b5153a 0x39fc0058a4f12be 0x106c20b851f03d6) (w 0x10405b83dd0e3a 0x2d41e88513063e 0x53c73f8a7e829f 0x32347db414f816a)) (q (w 0x27ac4ab89370306 0x80c42041ed95de 0x2eb431d901112aa 0x2cbc005872d191a) (w 0x7b61e8859303da 0x257c49d80310aa9 0x7b618f81cf03da 0x80c5228f950015))) (q (q (w 0x2a9445783370236 0x23ec47988f51802 0x2a541da8a4705ee 0x2bbc79580e50b42) (w 0x292449989e712a6 0xf441c881ed149e 0x10418f8aeb016e 0x2a3a08dc057029e)) (q (w 0x53e59981a904d6 0x6a418f8cd70265 0x4cc0f88a8e8267 0x3cac5998305029e) (w 0x3caa08dc11b0352 0x147c76d81110946 0x13e408d81b707a2 0x45c01688b68237)))) (q (q (q (w 0x135c05041339db6 0x98c576893b1236 0x6a40d988051862 0x23ec38e8e9302fa) (w 0x7ac7958a9d0fea 0x27cc65083b501ca 0x11fc56e8a7312be 0x15c1e8851f0722)) (q (w 0x356c47d414f9c86 0xed407287771e56 0x254c4f387330b42 0xc7c02b814f14a6) (w 0x10408d84f907a2 0x2e0c564823e829f 0x1c7418283e10fb2 0x24a428983dd080a))) (q (q (w 0x13e40a780b50f4e 0x10418f81c70a72 0x11dc5a640418236 0x46c02081b70f62) (w 0x16f40854041863e 0x69208dc3d10a3e 0x22da08dc11b113a 0x25e4088811b0b7a)) (q (w 0x46e0db8c511db6 0x273436280311651 0x53e02089cf04ca 0x6960e589971315) (w 0x9640d28e1b029d 0x145a0a7c76f0082 0x3dfc61085c30a9e 0x1a9430583f8834b))))))) (q (q (q (q (q (q (w 0x3c0c0e881a50df6 0x147c4e683bd0d8a 0x1044e7826507a2 0x386c59d814f0236) (w 0x53e44e804104b2 0x147428b8e9308c9 0x72e0188a44834b 0xc452e41ed8bfa)) (q (w 0x2a943aa868103df 0x87e5cb81f1912e 0x246c53f85630b2a 0x1cac527893b12be) (w 0xf4459d840b0366 0x273c05a838106a2 0x53c13283bd0236 0x87a11fc041113a))) (q (q (w 0x24ec48d8a7f0ac6 0xe041a8872b149e 0x53c08d89cf016a 0x1e1c2c482591ae6) (w 0xef44e6823f0536 0x53e0208265113a 0x1cac10fc4eb149d 0x1c840f7423f8236)) (q (w 0x2a1c12cc3b51586 0x257c52789f31276 0x2d41c0835107a2 0x53c08d8041139e) (w 0x72a0a7c72b047e 0x1eb45238aeb0ebe 0x273c05a835115de 0x293c4a989e7076a)))) (q (q (q (w 0x8fe08d814f0082 0x8fc5298797149d 0x246a11fc11b029e 0x158c0f88b971d46) (w 0x257c53f893b0b2a 0xd441e8879b0f2e 0xffc4e780b50702 0x7c611f8041029e)) (q (w 0x3b6c5b085bd1be5 0xf4428f83ff03d6 0x9ae020814f0236 0x257c4f982591275) (w 0x9ac57587ad150e 0x2d41c0835107a2 0x8fc0a78041139e 0x1eb42d481f183e2))) (q (q (w 0x46c0f8821f029e 0x89c5b88acc8237 0x6947498549098e 0x273c1e8851f0062) (w 0x3be41bd81eb0702 0x22744e683bf04ca 0x10608d83030082 0x3dc45b89a51ed9)) (q (w 0x6dc44e8a0701da 0x6dc08880410236 0x1bc00540418082 0x46e1818ce880df) (w 0x18ec4ad8c770c49 0x166c637414f8d52 0x1ebc3cb8a52834b 0x3d422d83c483d7))))) (q (q (q (q (w 0x2d7c65189f483e3 0x25847128b2f0016 0x2a243d68a8103e2 0x141c759872b0e5a) (w 0x10473f8a6b18fa 0xd4452c421f95de 0x7c4b083990556 0x2c651903108fa)) (q (w 0x2cbc31b80410e4a 0x2a040188a5f0b26 0x2bbc535804d0f5a 0x87c7598a8918fa) (w 0x231484a8342844f 0x136415186e90732 0x1aa45ca891d1a4e 0xdc3ab423f9502))) (q (q (w 0x1e408b85090352 0x381c7828ac90856 0x2c11f80ed01ee 0x18dc11389f5165e) (w 0x1eb4540803114be 0x164c4478aef14d6 0x87c0268eb31512 0xde73f872b18fa)) (q (w 0x2aa40658d650631 0x204c415843b1682 0x164c617814f1ede 0x1cf417c87230722) (w 0x18ec35482030e66 0x1744f340cb8016 0x279a0a7caef18f2 0x16845728c79212e)))) (q (q (q (w 0x256c2c4814f009a 0x72a0a7cb2f006e 0x228c24a821f98f2 0x53c4798b2f0016) (w 0xf3a0a7c041006e 0x256a113c723154a 0x23cc19986250a5e 0x18ec3548839115a)) (q (w 0x2db410f423f8406 0x2c01b8041029e 0x19bc62d414f965e 0x2c31d85930196) (w 0x3c6c21a894e843f 0x1cb40f889551242 0x100c155821f009a 0x2db4399822706a2))) (q (q (w 0x18ec354842d0732 0x313455289651636 0xdc597800b0406 0x32a10fc041029e) (w 0x141c445804d0ce6 0x1ccc391821f0a02 0xbe40a78b2f006e 0x10dc64240cb8082)) (q (w 0xccc312804d01b6 0x32c41c88ad047e 0xdc02082f90406 0x2cbc005863b0d52) (w 0x166c02e89488197 0xc44f4405d8b12 0x1745d68b5f043f 0x2bbc283872d03e2)))))) (q (q (q (q (q (w 0x2cbc00586db006e 0x2dda02ec0cb029e 0x6a478d8c431f56 0x87c018893503e3) (w 0x23cc5d68aa512ca 0x1740268c130b26 0x2cbc005814f0196 0x1b6c01b80410d52)) (q (w 0x164c7d3804c80bb 0x6cc67e40cb8b12 0x2efc44b8b97122a 0x7c449b836f0ac6) (w 0x19a452a800b03ae 0x18d452380cb0062 0x104577872d18f2 0x53e02e80370db6))) (q (q (w 0x89e59789e30015 0xdc020823f86de 0x2bbc02e803114aa 0x32442ab8ea684b3) (w 0x310c4ee8edb12ae 0x96449b81a91e36 0x53c4f586db006e 0x2bbc02e803114aa)) (q (w 0x255c2cd8a46829f 0x3c6c62189dd198a 0x1b6c57784670352 0x24da0a7c14f00ba) (w 0xc452a814f047e 0x17401b8aef0082 0x3c644b1405d8526 0x80c19980db01ca)))) (q (q (q (w 0x174536804105f2 0x2c41e8eb315de 0xdbc2b18754829f 0x7ac0f8893f047f) (w 0x2cbc0a789f70e56 0x23a40188a610d02 0x17475980370082 0x29820a7c2930db6)) (q (w 0xdc00584950062 0x2bbc02e8a6d0082 0x53c45382931d66 0x32f45984037965e) (w 0x32120a7c50708b6 0x31cc2338b31166e 0x3acc02e872d029e 0x53e01b804d15de))) (q (q (w 0xde0a780370931 0x1daa0a7c6950df5 0x2a0f5c76507fe 0x119c68641f1848a) (w 0x147c6398ed70936 0x147c001849a848b 0x141c79983c084b3 0xe7c15b882684cb)) (q (w 0x407c6c183eb07e2 0x394705883e84d7 0xa0a14dc5951572 0x41843b4428385be) (w 0x26b464a42df9c22 0x269407680f70036 0x63c0c48920877b 0x62c03988fe877f))))) (q (q (q (q (w 0x23f21e0c9211286 0x6040c2801b00e6 0x3b6c08b80ed0782 0x6e20a817d0222) (w 0xf8c12f83bd1889 0x5f408b801b026a 0x235c0c489428037 0xef67a58f1284bf)) (q (w 0x3dc076825f1d7a 0x44400d817d01e6 0x2cbc005401b82fa 0x141c132853484bf) (w 0xf0639f8b1084cb 0xf162da85bb1c89 0x2a1e7c4fb2119 0x13dc26f43d18cce))) (q (q (w 0xf86577900c87bb 0x1aaa0e6c1cd1331 0x16ec14f43f98c6e 0xffe1e38ab2853f) (w 0x3d720f0c3c703c1 0x6b416843c795de 0x19e31d8066835b 0x391a0e3c1c717e1)) (q (w 0x19c435d42d1919a 0x59631d8164882f 0x41d220dcaef1be1 0x2bbc5ab443595de) (w 0x11de1b18b9a88b7 0x2b8a23fc6b5155d 0x103c01344998ce2 0xb760cb82dc804f)))) (q (q (q (w 0x173a207c6711c9d 0x6141f2449b8e4a 0xbd601882f4830b 0x2f3a00fc639003d) (w 0x1e9c1bb43e58e4a 0x21e006808686ef 0x2053c763014d 0x6540d0400183aa)) (q (w 0x6863418486832b 0x14ca243c2f90a35 0x1d3465a44a18e42 0xca45bf8b78898f) (w 0x13ae332800a89bf 0x2a16bc2d70015 0xb6c00542d985b2 0x7960f2800a85b7))) (q (q (w 0x2a0a8c1510015 0xb8c00542cb8596 0xb96172800a85c7 0x2a27cc6690015) (w 0x193c00545138cb6 0x14be32a800a8a37 0x2a173c2e70015 0xb3400542cf859e)) (q (w 0x1ee03d800a859b 0x2a03fc07f0015 0x7a4005407780ee 0x83e107800a83d3) (w 0x2a108c2110015 0x86400542138426 0x85e10b800a8433 0x2a11dc23b0015)))))))) (q (q (q (q (q (q (q (w 0x90c0054215842a 0x906120800a8487 0x88a005c2470015 0x8ac11042238456) (w 0x89611582248443 0x7ca0fac22b03e9 0x8ac0fb41f38456 0x91e11582ea83ef)) (q (w 0x19aa175c22b05dd 0x1c84405422b8456 0x184c13d81f285df 0xb9400541f38c1e) (w 0x14d60188a008a67 0x3fca142c3c30509 0x119c6e2453986d2 0x18aa233ca2915de))) (q (q (w 0x22dc35e89970832 0x22dc28d88c1083a 0x107603f800a8833 0x7c419e81e51df1) (w 0x152e10a846683cb 0x39dc0b6814b0121 0x3afc506409182d2 0x2bbc01b8a028297)) (q (w 0xb6c167826082d3 0x11cc4cd8d1882db 0x2c7c7a7447b88f6 0x153e1d182c31022) (w 0x16622aac07f0fb9 0x2e4484d44d189a2 0x161e0048ace8ab7 0x163603f83d108d1)))) (q (q (q (w 0x119a2cbc0771ed9 0x119a027c117009e 0x16a608b859980de 0x44a2d9c1a91d61) (w 0x1a0426345bd80ee 0x336c72b8466898f 0x191c2fb862f097a 0x169a25ec447131e)) (q (w 0x3e8418e850d0ade 0x3dc07684668b4f 0x3c407584668b93 0x71c0a681328b9f) (w 0xc0c17a8eb501da 0x8922e8c37b00ae 0xc2c6d0833f07a6 0x1fc03884670006))) (q (q (w 0xf4e07d811300f2 0x8922ebc3a31425 0x2c7c178427d84fa 0x82a178c3a3188e) (w 0x3bbc7e98a2b16aa 0x2932105c5071b32 0x29322efc6631dfa 0x2f740bc45f79c56)) (q (w 0x166603b85988c0b 0x217c61f85fd2089 0x23bc46481d30d5a 0x279c43f88890406) (w 0x28cc52485d10a82 0x2bbc52385f50416 0xb0c34086350e42 0xdc4ff872d09f2))))) (q (q (q (q (w 0x82e5278e2b149a 0xdc4ff8efd04bd 0x82e527820b0bee 0x2dac19985291b1d) (w 0x72a2e8c2031542 0x2d54510420b8416 0x1e2c75f85830cba 0x82c63e8af30e7e)) (q (w 0x292c243420b949e 0x1cd4343886910ca 0xd8c39187530eaa 0x17de1cd8000890f) (w 0x80c1d181411855 0x10be2c0842e8283 0xbe483785d11055 0x293a2e8c6390bea))) (q (q (w 0x3ad4233460b8e5a 0x72a307c71d0a16 0x15943c98a4d1dfa 0x293c01b89ff0e56) (w 0x3a1c2fb826e8c27 0x20642fbc32f1682 0xbe441588311542 0x398c28646158406)) (q (w 0x211a30cc507093a 0x19444888cc903da 0x29341b4814112a6 0xcf20f6c04113fe) (w 0x3ad41c78cf9044a 0x279c30dc30300ae 0x159430c8a3303da 0x38ac52386350f16)))) (q (q (q (w 0x24cc577872d0e56 0x10430d41ed8082 0x184c0f68a4e8c33 0x43546c741ed8416) (w 0x20ac6038b6b11da 0x1c346ec87888417 0x2dac3128d8f0d4e 0x44a309c2031542)) (q (w 0x97c527461b99f6 0x86431841ed83da 0x3ac069461d8896 0x127456485530832) (w 0x1dbc3168aad0e32 0xdea075c6bd0c3a 0x1ec0dd462b83d2 0x312316c1130222))) (q (q (w 0xdc52744f589ea 0x1b4468462f93fe 0x2202036cb6b157e 0x344c680858903f6) (w 0x18c63548b6b157e 0x792320ca151dad 0xb2c0fc82610612 0x85c00581f105ae)) (q (w 0xc240b641e58a5e 0x2442323c8090016 0x69c327c3ab12de 0x7b452989330692) (w 0x37d44c946558c5e 0x12f232ccabf1d92 0x18d430544bd8006 0x195464083ee8cb7)))))) (q (q (q (q (q (w 0x14fc422817d110e 0x147c07d86311d62 0x294c5778a471492 0x18bc52682c303da) (w 0x126c538453f949e 0x260c1d5899112a6 0x294c354862f1492 0x35d41f7449b83da)) (q (w 0x221c24d90b3108a 0x279c29f8a330a82 0xb0c0188a450e4e 0x18bc0f68a53149a) (w 0x196c5278aef148e 0x97c5278a511d7e 0x13e4397449b949e 0x1d2436d87b90a7f))) (q (q (w 0x196e31783e303da 0x196c52684eb0e59 0x39e2275c49b149e 0x177c52246578cae) (w 0xf8c0f6860b0cae 0x126c3a48a4f0c5e 0x11451945df89d6 0x11dc5e1895301f6)) (q (w 0x7b4529898314e2 0xc0c317801b07c6 0x19522efc49b0bbe 0x44c08b80db18be) (w 0x18bc0f68a53074a 0x291c2ef89e70406 0x182e52784eb15de 0x36c0be8b850669)))) (q (q (q (w 0x182c1b48113022e 0x7b452983a50936 0x177c4f382030c5e 0x13ac5278aef148e) (w 0x13ae0f4831e8937 0x319a0f9c71903e5 0x115c642402f805e 0x126c0178c671fa6)) (q (w 0xcfc14e8224805f 0xc2c0808da1053b 0xc2c14e834088af 0x1c403c88d701da) (w 0xa76527849b15de 0x14942948e0d1025 0x80c31c8e0f046e 0xb0403e89108bbf))) (q (q (w 0x293c5778a470bbe 0x294c0e5829d13ce 0x126c030862f03da 0x126c03f802f1466) (w 0x72e03b8116805f 0x7b61248feb03e1 0xc241a1820f04c1 0x92214ecb7916b2)) (q (w 0xc2c2a5449b85b6 0x2a2efcb0115f6 0x2f52305c2170a36 0xa3e1588891051e) (w 0x18be076830b1935 0x195631d82031459 0x197421481f30a29 0x39b4146865283e7))))) (q (q (q (q (w 0x17d45e2877515aa 0x76c300428d8e66 0x1a3463f87230d1a 0x35b2214c72306da) (w 0x15c415244b98972 0x1af430e42a58b6a 0x1af4112451587a2 0x326c38b81e10f06)) (q (w 0x7861e188bf01f6 0x41f21ffc39707fd 0xe1c2068405033a 0x1fc5648244870f) (w 0xa6412342458a0e 0x6400a8466848f 0x16942f7400f801e 0x4c23340158ace))) (q (q (w 0x16a2006c017001a 0x4e0db880d0b2e 0x5e28285b1001d 0x662f6856707b9) (w 0x17c214cc5af001d 0x169400740198032 0x10365b280190b5e 0x159e13a827b0491)) (q (w 0x2f0a1bcc15106f1 0xdcc1bc457181da 0x165e046800e86f3 0x3a2d2c0f11555) (w 0x1e3425382a501a2 0x28ac00740d18e7e 0x3fe2152cdbb01ea 0x1fc08b45a9858e)))) (q (q (q (w 0x126a2f7c1ab0b63 0xa5c120449b82a2 0x1fc7b642978676 0xa7c5a58e448677) (w 0x111c297807f0a1a 0x96428690b48be3 0x145428d807f0392 0x1c6422386bd1f0a)) (q (w 0x5b430542599bc2 0xcf407683cd0b32 0x146c10b8aad0086 0xc140ba40438d7a) (w 0x1bc03b841881db 0xb3c109800a82db 0x64c0de43cd8a36 0x1c5421b8612837b))) (q (q (w 0x181220cc5370a76 0x65c2df83c901ea 0xd141508224832f 0x16e38e805b0f12) (w 0xa863ce81b70a99 0x245c0be839902f1 0x347c0ba41799afe 0x14342138e448a9b)) (q (w 0x111c14f86d105a2 0x3ae402d853a85a3 0xbe4716405b81f6 0x14ee1ad8dbc884f) (w 0x2e1a302c0411401 0x1cc2cb461386c6 0xd8c3f74073810e 0x7843248e00810f))))))) (q (q (q (q (q (q (w 0x2bf20f0c79b0786 0x117659e876108ba 0x233479983c504c9 0xf162b6800e84cb) (w 0x14dc0778ac908cd 0x2322cbc5071e9a 0x2d54007408d834e 0x19262cb85bb0b6a)) (q (w 0x194e1e8807f1f35 0x252a32bc36318ad 0xefe1df892d0306 0x16ec2da8fed001d) (w 0x67446945978b2e 0x13a400745b5801a 0x2f1485187fa89d3 0x1b1c856800e8cb7))) (q (q (w 0x197637f86f70e26 0x347148a190775 0x29a431b81ee8cc3 0x12c417988608cc7) (w 0xd8c06c42f386c2 0x2d544bd40d98e46 0x141c6cc85a70ccb 0xc2419f45a7801a)) (q (w 0x199e00683cb04c2 0x34206cc18901b1 0x80c5d040d1801a 0x246c46390028cd3) (w 0x268412681a71146 0x29fc31e85fb0cfe 0x17ee4ca8a5a849b 0x297a14ac2950445)))) (q (q (q (w 0x3e1c32c466b8062 0x344a32cc3a51542 0x193a338c8ad11e6 0x18c41a481a7108a) (w 0x19544f380fb1d62 0x115a1a4c63b026a 0xfaa008caef0022 0x13cc007464f9c26)) (q (w 0xeac4a444e789ce 0x19ce16190d11b2e 0x193a178c20305e1 0x1a4432e46758756) (w 0x1d2c00f465d9d56 0xc6a33dc7251d36 0xad4374431b8d52 0x1c5c6a38782856b))) (q (q (w 0x197233ec33f0686 0xb9475585130e82 0x197600690b70e86 0x7ec10b8ebb14d1) (w 0x85402885328d2b 0x8564f18a5c80a3 0x25ea299c59b1945 0x154679885370aa2)) (q (w 0x144c3488f991c21 0xf8c85b82e50cba 0x16042b7800e8cbb 0x1c2c18e8c868adf) (w 0x19822c0c50708e6 0x1772253c4a71c22 0xc74233466189a6 0x141c07e8e011ca6))))) (q (q (q (q (w 0xc7486384668d23 0x38042c08f310aa2 0x28bc007431d8a0e 0x2b1c2d1897a8aa3) (w 0x98600682608b03 0x27322d1c00d17e5 0x346594697801a 0x1a7e0068b588d3b)) (q (w 0xe52350c00d1a61 0x346a64395801a 0x19de00686768d47 0x240a355c00d1685) (w 0x3430646b5801a 0x1aee0068e1a8c1b 0x2f8a360c00d1a45 0x3447246c7801a))) (q (q (w 0x1ade00686b68dab 0x3be2370c00d1355 0x341e546e5801a 0x1bae0068cca8797) (w 0x1b2a36ec00d0db9 0x3409c46cb801a 0x1bb600687428273 0x3372378c00d20f1)) (q (w 0x3484446f3801a 0x1bfe00690868deb 0x4292385c00d11b9 0x3410e4713801a) (w 0x1ca60068946843b 0x39da0d6c00d0359 0x3436b473d801a 0x1d060068e288daf)))) (q (q (q (w 0x354a170c00d05c1 0x340ca4743801a 0xdd60068374832b 0xdda16ec00d05b9) (w 0x346624377801a 0xaa600682a88e97 0x2cda053c00d014d 0x3480e474d801a)) (q (w 0x2ae00680aa8eaf 0xa123b2c00d1ccd 0x340214285801a 0x191e00686468087) (w 0x79214bc00d052d 0x3404841e5801a 0x36006829c8123 0xa7678f8a9f1cd5))) (q (q (w 0x23120d2c1830349 0x11f437489f30c62 0x1aa45ca891b058a 0x2c2c5348b951fae) (w 0x29746c48a87095a 0x141c01882651592 0x293c505824514fe 0x166c6d7895e88fb)) (q (w 0x94c0f747678b12 0x2a1453f893b048a 0x2114258447d88fa 0x39f232cc3610cb2) (w 0x1a04545876995b6 0x9947868a8512be 0x198c52e8659150e 0xd8453f89750062)))))) (q (q (q (q (q (w 0x23142d4465994d2 0x11ea3b9c6a90c62 0x15544f9447b8b76 0x24ec527847d0cb2) (w 0x257c3a18a848b77 0x16a3bad0cb12ca 0x16fc1ea8abd0e2a 0x29741298a8480b7)) (q (w 0x2a1c53f803104ca 0xfc44238aa50eea 0x19644f985bb0586 0x24ec1b0818f14fe) (w 0x36ba1eaca4f08fa 0x2a1c865895f1b36 0x1fc29785f11696 0x20dc0f745bb888e))) (q (q (w 0x196419689f28cb3 0x293c23e83d50b76 0x208a196ca7f1276 0x120c19643d59106) (w 0x11f670880c0865b 0x16ee17b8b39184d 0x16240e78b991ea9 0x2d3c0c782f30626)) (q (w 0xc4e1b084b1108e 0xbe406a80d7000d 0x29742898312800f 0x2a845a7800712e6) (w 0x21144238209040e 0x432c1d284b11742 0x29cc28f84a7150e 0xbe41b0832d144e)))) (q (q (q (w 0x320a003c93b031e 0x211c06b87370996 0x25b407080dd040e 0x1f9c5698a8b0bae) (w 0x2a1c786895f0746 0x29cc4ba8723096a 0x63c17c8361144e 0x1c3348a868627)) (q (w 0xcb41898a85094e 0x24ec0c782f906c2 0xb6c04784f4800f 0x3ec645800d0376) (w 0xed46dd895e801b 0x99c33d88111c22 0x27cc49d803114ba 0x2a1c505832d0f4e))) (q (q (w 0x7ba047c24514d2 0x2a141b78723003e 0x29a449d89f3011e 0x28a200fca87048a) (w 0x3ec3208fa508ae 0xd1a00fc245003e 0x12945f483ad115a 0xdbc345868d1022)) (q (w 0x2a1474d82670c72 0x3c342538a5d12be 0xbe4196893b0062 0x91400f81e113e6) (w 0x7e534832d1416 0x1b6434d82db0df1 0x1fc323820f0cce 0x23e6dd80f507a2))))) (q (q (q (q (w 0x30e4444884704d5 0x367c52e853d150a 0x29cc4ba851f0062 0xd8401e895f031e) (w 0x387c4bd808f1276 0x36ec00389f3145e 0x2a1c01e895f01ea 0x24ec1b08a69065a)) (q (w 0x13b47268a28811f 0x16fc58a82a501fe 0x25ea07fc07f07a2 0x11ec5158055001a) (w 0x1c4f980fb0c8e 0xcb41e8807f01fe 0x7c04783e314d2 0xe7443f400d949e))) (q (q (w 0x2ad4423853d0466 0x297454281d70672 0x25d428f8031094e 0x63c1b0832d14e6) (w 0x27cc02d895f1276 0x7c047800d000e 0x3872003ca4f14d2 0x28bc5858e1f0dae)) (q (w 0x28a2006c00301ea 0xc09685071592 0x1c647834007800e 0x111c07d90c50b8e) (w 0x1c6470f81c8803f 0x1567478d7d0a1a 0x3cdc003c483000d 0x3e9c21783ba811f)))) (q (q (q (w 0x36477e89f314ba 0x3cdc7868a8512be 0x1ca206cc007026a 0x2d5408240ff8f36) (w 0x27cc122853312be 0x2a1c0038a0b0b66 0x64c483410594fe 0x72679b8a84825b)) (q (w 0x1c2aa89f3019a 0x27cc348895e83c3 0x7841618655091a 0x293c0038a87020a) (w 0x724003410594fe 0x206c2c48b0883c3 0x18428782370a6e 0xb1426c810f13b2))) (q (q (w 0x29fc31d8975030e 0x80c0cb895f0352 0x91400385b313e6 0x65e5348a4f020a) (w 0x1c0cb84311235 0x17742c78884832f 0x136476184d102ca 0x59631d8187058a)) (q (w 0x6a40cb8c430959 0x91406c80071416 0x293c5348a7f020a 0x75c31c8ba681b3) (w 0x1c6c6cd842514ba 0x1840928d8502e6 0x3cd4750810f1452 0x257c07a8dbb2076))))))))) (q (q (q (q (q (q (q (q (w 0x293c54381e117c2 0x80c17c81a901b2 0x1c50585b313e6 0x1c2d38a69048a) (w 0x4960de8006820b 0x5ce27084410b19 0x37607080dd0f89 0x4944af90cd0391)) (q (w 0x3865278a87000e 0x37455284cb1839 0x2fac0128207108e 0x2a6c5f68e3f1b66) (w 0x34454283630e46 0x257c0c480e10746 0x15544f982f9024a 0x1c5398a2712ea))) (q (q (w 0x1f47e14025949e 0x2114728891b01a3 0xbe41018b9f1542 0x1a4400340dd800e) (w 0x9454380dd13e6 0x29a452780d9020a 0x35dc063865a81c3 0x21343598abf1136)) (q (w 0xb044b7897d108a 0x31e1d5859b0312 0x27cc07d80e10639 0x293c0038a8701ba) (w 0x41453480d9004a 0x1602012c0070b4e 0x6ac07a85ad0c8a 0x96241802481b3)))) (q (q (q (w 0x25ea06ec59b0fc1 0x10bc06d8b0d1e62 0x3a9c6008a5d0662 0x2a8c1da859b11f6) (w 0x3d44ec40e18a0e 0x1c0d480250006 0x228c47d8b6e820b 0x49619888391802)) (q (w 0x29fc4ba80e1150d 0x3ac44f982f9149e 0x4144af80070352 0x1992047c08f150a) (w 0x23c14f80e18a1a 0x23e0128447000e 0x3d409686d71615 0x203c10641058006))) (q (q (w 0x1ac44248823102e 0x25f45dc825706be 0x4144af8189007a 0x29746c481d719a6) (w 0x29cc54384bd0ece 0x942238617000e 0x282c1228a7f0586 0x382047ca4f011e)) (q (w 0x94047829f088e 0x2e24303408f800e 0x29746c48c4b03ae 0x2a1454384bd0e66) (w 0x29fc4ba85690542 0xf74368841f048a 0x386012808f1302 0x25ec2bd8ea11451))))) (q (q (q (q (w 0xc3da857d1e1e 0x1c0d58c2301b2 0x384012808f1302 0x3642d582d081b3) (w 0x94047898107ba 0x30047c985c6811f 0x2a8c0fd88fb1ade 0x7241da844717c2)) (q (w 0x2a1c00f89f305f2 0x23c006895f000e 0x152003ca4f004a 0x28a2006c64d088e) (w 0x1c4c088f114ca 0x111c047864d001a 0xa72001c0250006 0x372003c73f0a0e))) (q (q (w 0x23b45ef401f876a 0x961d28363010e 0x9202ac3610961 0x1b447040878e46) (w 0x1ccc31b85f51f9e 0x189c11689e880db 0x39fc500408f8212 0x120c4f340d994be)) (q (w 0x3862418a4c81bb 0x1a04188830f1069 0x18dc0368fcf044e 0x324c50781691402) (w 0xed4074894a80db 0x18ec2b5842d1a6e 0x3fe2074cc930d52 0x196a082c90b1a6e)))) (q (q (q (w 0x22c439c873b11ee 0x118c21b81c5061a 0x166c26885dd099e 0x41403e902d1296) (w 0x26547e58d7b083e 0x18c444a88a1118a 0x28141c88e9f13fe 0x1c9464986a90c76)) (q (w 0x3ac40be80fb0bea 0x323450080e913be 0xdc12f8169141e 0x3a40368a0c81d3) (w 0xdc6468a010e4a 0x2b7c0038a0c80db 0x69c4854007806e 0x14ec3aa865702ca))) (q (q (w 0xe446b38897118e 0x1a0439281d70c76 0x27fc24a88a711d2 0x16c75883df1296) (w 0x28040038b6d13be 0x324c0b4806d0062 0x1e12f803715de 0x16e2cd818904ad)) (q (w 0xe9452390bd18e9 0x75c53682f90906 0x97c77e8a6b0e4a 0x1b65778a67000e) (w 0x226c48a84d90bb9 0x2ee449b884d034e 0x1d0c4ab90cb0b36 0x27ac1f08eb102fa)))))) (q (q (q (q (q (w 0xb0c77e8a6b00da 0x2bbc5338a6d14aa 0x41da036c25f000e 0x237c074c81306a6) (w 0x80c5308685183e 0x42617c86552176 0x27dc0478f3313e9 0x23e57781090a3e)) (q (w 0x3d449f877316c5 0x12546ea412d8326 0x228c7d3874314c2 0xfc442288470c62) (w 0x3ac40be812d06c2 0x36ec2db800f011e 0x18ec161815901ea 0x23e003825f00da))) (q (q (w 0x4b64fb848d1291 0x298412e8b73183d 0x21243188b4f102e 0xb0c1f88845108e) (w 0x1dcc76841658c76 0x44a0cbc0fb091a 0x1d320decf310dae 0x161400784590126)) (q (w 0x19fc81381bd0b8e 0x1cb448f84d9206e 0x24fc0eb8725034e 0xd840cb8a611512) (w 0x5f40b2835106c6 0x4b407d8eb10022 0x18ec16185cb011e 0x2bbc12f806d0212)))) (q (q (q (w 0x42406e4011800e 0x2bbc12f800700da 0x25d400180310022 0x294c1a48932811f) (w 0xd8c1b08c7d1d3e 0x3ec758817d02ca 0x1c12f8011011e 0x25d4001803100da)) (q (w 0x42f436f8a808023 0x75c17c83a5004a 0x5ac13e40258e4a 0xbdc19f83411dca) (w 0x64c68a8939160e 0x3ac407d8aef205a 0x69c0638918811f 0xf449c835f06a6))) (q (q (w 0x3ac4047895d2196 0x1c1c8802513e2 0x296c0708a6f04be 0xc03680111506) (w 0x29aa008c03112ea 0x299c52a8efd04ca 0xd8c60b402595de 0x21144098179183e)) (q (w 0x16fc38a83c70832 0x2bbc07a8dbb157a 0x94101863b0ede 0x237c666896080db) (w 0x1b44aa8efd1d36 0x9417c82030a9e 0x3bf413289f480db 0x1c1e9806d13d2))))) (q (q (q (q (w 0xf7c522406d84be 0x23c77e8564811f 0x1b6003825f00da 0x1a344568737068d) (w 0x2a041b18c390c26 0x1c17c8e9b04ca 0x23e392825f03ae 0x296c04783d313e1)) (q (w 0xc4008802500da 0xc4ba825f000e 0x3d62001c00313c2 0xc32003c48f0912) (w 0x4639984390b3e 0xa3a003c493000d 0xfc2012c815118e 0x13243a8406d8fae))) (q (q (w 0x24e7dc8756811f 0xf2416586a1080d 0x31e3c88b3b033a 0x32e2c480cb2015) (w 0x165454380c712bd 0xe2483940dd8b26 0x4645c7893b0352 0x35ec7e5815f07f2)) (q (w 0x22844628805115e 0x42cc47d88f5040e 0x17d476486a9019e 0x29cc5138a690cc6) (w 0x3f8c29840e1876a 0xcdc54b877903f6 0x4b65508875157e 0x100416583fb0d55)))) (q (q (q (w 0x9ec43c81ea82cb 0x3c140b2843503f2 0x24ec48d8b970aae 0x37401881a90366) (w 0xc51f8a0b150a 0x4b444a811702cb 0x28fc06e8a7f0a5e 0x3a544af83b505f2)) (q (w 0x282c0018a8500fe 0x61c74e82c882d7 0x71407085210bb6 0x23dc10388af1196) (w 0x3b2435480cf11ea 0x5ac53486630bea 0x1c9453f8a73076a 0x28fc06e803114ba))) (q (q (w 0x2a1403f8e9512be 0x369a0b5ca0b0006 0x2b5c51083f503a2 0xe6480941798e7e) (w 0x172c0bc8e11205e 0xc51f8a8512be 0x155c44a8b96832f 0x6cc0bc81971236)) (q (w 0x2bdc774893b022e 0x29fc2e5816b150e 0x3a5451f80dd0062 0x282c0018a8500fe) (w 0x41ec56489c882d7 0x42cc34a8d130732 0xc452e8b6b157e 0x6f67828712832f))))))) (q (q (q (q (q (q (w 0x24ec48d8b970aae 0x225403f81a90366 0x27cc08b80dd032e 0x30840bc40dd80fe) (w 0x2a1c57b8de71b9a 0x29a4331811701ba 0x3a540b589f303ca 0x28fc50585cb00fe)) (q (w 0xc542803114fe 0x5e60ce86fe82d7 0x30e03a80ad0185 0x2e5c22184cf1236) (w 0x155c708857f0bba 0x1bd449d819d02f2 0x1f46778480832f 0x18652e863d00c2))) (q (q (w 0x110c48d84e30185 0x65c708857f031a 0x1bd40ce893b02f2 0x30e2c983b512be) (w 0x2a1c57b90650d95 0x29a41cc80610186 0x2a8444d8ab70662 0xbe4837882b1066)) (q (w 0x297453f8a3f1416 0x5ac0018a850062 0x2314093834280c3 0xb1415186e90732) (w 0x6cc4e4891b09b2 0x18f451f81170b0e 0x1aa4065803114ba 0x142c23040c394d2)))) (q (q (q (w 0x1c44e488b70ce2 0x29a411580c300f2 0x29fc0188a5d0c7a 0x30e54280030196) (w 0x2e3c093c50310d5 0x2841db87710ff6 0x22543ff8abf1b5a 0x1a1434188cb0dd2)) (q (w 0x392425488971132 0x6f42ab8e110bba 0x24ec48d84d9058a 0x257c0be81a90366) (w 0x29cc5138c6d022e 0x32c0188a5d0c7a 0x145c0ce812e8143 0x142c40680d304aa))) (q (q (w 0x22dc78d870b0616 0x28403c80711392 0x2a1453f8a3f0186 0x6742e140a18006) (w 0xfcc6f38dcd14f2 0x27cc0508a8715ee 0x172c018816b00c2 0x1860018a851416)) (q (w 0xe1c0fc8d0b0b79 0x161c00281f88197 0xf4412480cb0c16 0xb9485b876f00fe) (w 0xc505865d0b6a 0x161c23e81f8800b 0x1fc1e888570492 0x19740028a870dba))))) (q (q (q (q (w 0x42dc0018a0b05ca 0x1f3c2da895e800b 0x41bc4158aa1157e 0xf6a065c03114ba) (w 0x10ac28085091f82 0x2724089416b9592 0x65e43a816b02f3 0x242298f2f06ed)) (q (w 0x3ffc70f846302f2 0x2654737841f0cfe 0x1c9451f81971142 0xc0188a5d03ae) (w 0x8941a1400994d2 0x145c097825b0772 0x28a4185850b01a6 0x2403c8071021a))) (q (q (w 0x2637581a90de2 0x6f470884e11f39 0x4bc06041978c9a 0xc2c28580d304aa) (w 0x1c40868a290e16 0x6a4004819700f2 0x32c4f986f10dd6 0x32e0018a3f0b26)) (q (w 0x7ba09cc1390509 0x4e44f98ab704ce 0x3ba436e893b14d2 0x42dc00280cb150e) (w 0x1865058a8500c2 0x158c11f84d9154d 0x6a40d9893b1236 0x1a042ca811702fa)))) (q (q (q (w 0xc474a8a5d12be 0x29fc03f8003147e 0x3fa065c0611416 0x2dc438940ff85ca) (w 0x79402884530856 0xc42c6846b13e6 0x69449284cf076a 0x1fc3a485cb1276)) (q (w 0x28fc543859507a2 0x3a544af8b7d0006 0x159c37b405180fe 0x1e6c17286bd1a4a) (w 0x8a402c8112838b 0x7e413b84050786 0xc01881c50b0e 0xb9403f82490016))) (q (q (w 0x3fc1ff879b07a2 0x1d2450580cb00a2 0xc410a405180c2 0x71678d893a8197) (w 0x14403080cb14fd 0x310c4e48f1a8393 0x1b1a0f0c93b0352 0x1c438941eb8352)) (q (w 0x1b0c6108f051452 0xc6d887830f0a 0x4420fcc62f0786 0x67474a80791e02) (w 0x2e3c281886c80f3 0x2dac55f8e8b051a 0x238447583b70762 0x6944b2892512e2)))))) (q (q (q (q (q (w 0x17d421485950ac6 0x17444f981e10e66 0x29745398a270c72 0x2a1c03c895f0062) (w 0x20aa106c003147e 0xbe483783b5025a 0x1c2c68489c8842b 0x39b42578dfb04c6)) (q (w 0x23841db83b1157e 0x6944b28925099e 0x28fc03c895f0b2a 0x27cc0f08a690006) (w 0x834534864d042a 0xc452e86db150e 0x28fc03c895f0b2a 0x7ac0fc41a58006))) (q (q (w 0x28fc53485d113e6 0x1e40188a5d0006 0xe6481741e18f36 0x9fc83784051056) (w 0x87469286f713e6 0x78432686bd0d82 0x1e44af81a50f36 0x1440e4803114ba)) (q (w 0xc51f80610e92 0x3b32028ca0b0b96 0x696028806180fe 0x1c8c83786390415) (w 0x14b409e83468393 0x72441588ad0d1a 0x41bc61c8e9b0bea 0x28a209ec2030e46)))) (q (q (q (w 0x6f403881c99eea 0x1fec3b8812683c3 0x36b437483b702b6 0x228c55f88cb16de) (w 0x225c44a88990d06 0x38442ee8e490952 0x1c2c13181e10aae 0x136407289f30186)) (q (w 0x257c39281d7058a 0x29746c4891b047a 0x3e945ca8f1b00f2 0x29cc5138a850062) (w 0x28fc543859301b6 0x692061ca7f0006 0x158c0e241278196 0x29fc09380c2838b))) (q (q (w 0x49e0d280511416 0x1b941a1821b0391 0xdda060c0c10dda 0x23dc7378caf0cfe) (w 0x72645688b11146 0x1b941fa86990505 0x18e40e4862283c3 0x7262c980db0bea)) (q (w 0x7240f5cf0714d1 0x784828834303f6 0x38442bf84e1012a 0x3944f986eb0182) (w 0x7dc4af872503ae 0x2e5478d807914ba 0x36c54280311f4a 0x2560018a3f150e))))) (q (q (q (q (w 0x134c26b886d0931 0x17740ad8523041a 0x1e448d823d12be 0x226c5138b951e36) (w 0xa447368a9311d6 0x7143a988e1157e 0x164c391873301b6 0x2540018a3f150e)) (q (w 0x14450581270db6 0x1c2c33e40c1834a 0x27cc1e184491b9a 0x2bdc03c895f01ca) (w 0x36c5058a3f150a 0xc53f80cb0ede 0x32e06081a500a2 0x1b7409c80792001))) (q (q (w 0x49e3cd8a3f150a 0xd340b88f6b0165 0x1a7417486bb05a6 0x1e6c0ce8edf1b9e) (w 0x1aec39481f88167 0x3944f98c9b0612 0x49c3a480b312be 0x36c06080cb0f36)) (q (w 0x172c0018a3f00a2 0x16940bb40519416 0x652059cbfd0f12 0xf2420182dd017e) (w 0x2cc49d40bf8352 0xb5c1b785a304c2 0x100c54282e30596 0xf240ce8351018e)))) (q (q (q (w 0xc420440b39416 0x2a1457b8dc30782 0x231a060ca871416 0x29746c48e3b098e) (w 0x246c26c82c50062 0x2a1c2ca895f0166 0x16240018a3f0b26 0xdbc49d80bf00a2)) (q (w 0x257c0ce83c90182 0x16242c98595150e 0xd445058003147e 0x282a059ca7f00a2) (w 0x313c780407980f2 0x225205fc0ad09c6 0x3842978165025a 0x2cc53f82f9076a))) (q (q (w 0x2974392807912be 0x28fc5438a850062 0x18650580610006 0x794534866301b9) (w 0x2a140188a3f13e6 0x306505807f0006 0x246c0c38061022d 0x30403f807912be)) (q (w 0x1fc5d48a7f150e 0x4ec7a940619416 0xbe407283b5003e 0x282c06180a0803f) (w 0x492050c061150e 0x27cc17c80e5076a 0x1846c481d70142 0x28fc53f8a27150e)))))))) (q (q (q (q (q (q (w 0x1c9403c895f0166 0x186001803114ba 0x246c41f889b172d 0x7ec0d98399066e) (w 0x1fc1208117080a 0x155c774893b14fe 0xe1413a827b15ae 0x27cc6e180310e7e)) (q (w 0x2a143c882df1b9a 0xdf448d40a19416 0x40145cb84bb0992 0x3a6c4e28a69113e) (w 0xbe407280a11b12 0x19fc6e6827513e6 0x24ec16f83850aae 0x1cfc3c88ad71b86))) (q (q (w 0xc452e80611dd2 0xd445058a73150a 0xc51f8a7f00a2 0x18603c895f0166) (w 0x226c2ee855702ad 0x61c549827311f2 0x246c1cc86e509b2 0x27cc6db81ad080e)) (q (w 0x172c54387b3142e 0xc51f8a7f06a2 0x1d2403c895f0166 0x1841b7893b0352) (w 0x16c2050ca0b00a2 0x1841b7893b0352 0x1d6a060ca0b00a2 0x15bc4bd815310f2)))) (q (q (q (w 0x1b8c31f86a70952 0x140c29840c38ede 0x230c0618d791f7e 0x2ae4413839910c6) (w 0x21dc4638025094a 0x1a045b684c71072 0xc45aa8a5d1b12 0x29fc1a88a73144e)) (q (w 0x6a41b6835b0166 0x144030836f1276 0x39417c80a11416 0xc51f807912be) (w 0x310c02740258182 0x944f9862f0786 0xdbc49d81a90142 0x960288a0b00c2))) (q (q (w 0x2e3a002ca85000a 0x3d4c14d84d7013e 0x3941da836b003e 0x6cc4af893b1236) (w 0x289c0be819d0352 0xb7c2548a0b14e6 0x1441a88025216e 0x28fc5438593150a)) (q (w 0xcc200fc2f90006 0x3941da818320e2 0x297485b869d12be 0x1441a88a85039a) (w 0x2a1c2c980251416 0x1417c8003147e 0x21e4791401f803e 0x434828404f8b06))))) (q (q (q (q (w 0x1bf40cb8f0707ee 0x27cc37580950012 0xb7c5438593003e 0x24ec002805106a2) (w 0x9485b8a3f009e 0x265058a850006 0x19fc5348e9b13e5 0x246e186dd1b9a)) (q (w 0x73416f8a5d000a 0xd445058a85216e 0x2ada002c02500a2 0x2a8a004c3471c62) (w 0x1e44af83b5208e 0x2a1c0028003147e 0x203480d8116803f 0x6a400f89f3009f))) (q (q (w 0x144002836f1276 0x15bc1ba401f9416 0x190a030c8b91b9e 0x349437b88570ade) (w 0x29a432686bd0d82 0x1844af80e50012 0x3fc51f803114ba 0x6a43cd86c713e6)) (q (w 0xdb449d801f0006 0x143a4836f06b6 0x282c0288351004a 0xe9417c86ae800b) (w 0x289449d401f8e4a 0x1eec0188a5d003e 0x172c5398a2714fe 0x2a1c2c9800507c6)))) (q (q (q (w 0x7e0018a3f150a 0xbe432787011891 0x371c3bc4025874a 0x11c39d8abf0f96) (w 0x21140ee81db01aa 0xbcc81286930c9e 0x63c1b08055217a 0x11e39283a505f2)) (q (w 0x194c0bd84452091 0x240f5405187a2 0x2d540bd835f06a6 0x387c01e80e500a2) (w 0x2c344af8a290e32 0x1bd47948b4720ae 0xc452e80471276 0x29cc5138a85003e))) (q (q (w 0x28fc5438593000a 0xd8c713401f8006 0x141d2801f0e46 0x7e0018a3f150e) (w 0x1562c18f290e25 0x3f4030d01b021d 0x412203cc19301e6 0x1fc08940958dde)) (q (w 0x432c4af80f3013f 0x7c4f98a87000a 0x1c647838a7e8143 0x3c145648bd71c22) (w 0x40c1a2846703f6 0x2ce079803114ba 0x8c4248820517d1 0x1c9431c89951cde)))))) (q (q (w 0x1772060c8a303ae 0x8bc2ab81490172 0x34c0fd85170232 0x29a405983450a16) (w 0x25941cc8a850182 0x2a9440b889b0c9e 0x213417b87090ff2 0x315458388471092)) (q (w 0xd840c785930582 0x2a1c865895f01e6 0x75c002801f13e6 0x28fc0188a5d0142) (w 0xa18006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,1761333),(2,136345951928373),(3,287236245327364463160044789837),(4,255046175609803645685705547798),(5,1044931881714384936),(6,1148554260596449495),(7,14631420108),(8,38388006967746293205229647),(9,123708011634728),(10,9445881507354026573984),(11,9445746398264686805151),(12,140752589668512),(13,100609676443681),(15,1144050651303960629),(17,484581366593525060521805467553631968501766),(18,314465182133594509409993916448),(19,3911115110478942609429),(21,515044718053547161499015979150),(23,1835104),(24,229),(27,2040001),(30,4685909879624235917343),(32,1581108),(33,1148550411634270248),(34,38388006850631809420754975),(35,21103644618596734414470504948317986845),(36,61150735075500300195430143892107182125),(37,14093884491595489222703),(38,1753174),(39,16644497568),(40,1085483522632769576),(42,139100503122056),(43,12617965620),(45,2576145825548438628951577661349919),(46,16711688319),(47,16108003553),(48,136350180491410),(50,716158662482223156),(51,13208377720165357707305),(54,279807093712908628154850344992),(55,9195020328),(57,42374030966153729269544127122904227892),(58,114362498031749),(59,9195003944),(60,136351724069021),(61,9731907624),(63,1122344),(65,33852911673054519103692804),(66,1153054010859307153),(67,38388006873149807222235177),(69,8892109854235006476424),(70,8892253978219175354504),(71,1117016417613095055),(72,77076068372827429485453364),(73,631425893744305114523957977245),(74,9482711951702993977479),(78,389300641935207681905832873525591345864708),(79,1228840),(80,9372062935481911058449),(83,626470506219318860588716105780),(84,4422080338314117699579800034803847),(85,5172611198900157805622016743637044),(88,71939277558301698171461791),(90,16912449588),(91,17047003262),(93,673467491848248150193405566990),(95,9150517393104515031185),(96,1032531457075142807560235909161),(102,38388006967746290789048373),(103,38387564200851427920691238),(104,1286289),(108,1121521659863138368),(116,6024130698460414200997749151072297),(117,42374254129621538826251285387751424040),(118,103366643712052),(130,61149356059823507139028638123241766953),(132,5152301560658536708710076179193897),(138,4611978784842451255318),(141,127005875036212),(142,3925084980185476507737997389529068100477354016),(144,3456759802611396243640586916833859183545827332),(148,9224385467181551575197),(149,986388934245400723),(151,995397782834741403),(152,2089303610390289922561633939619871),(153,131952469606546),(158,20771276772420183075677318927635259415),(160,279805581928377254618731978783),(165,1121528811252318272),(167,77380144857962414540718253),(168,95118829191208),(176,16980385985),(179,62870636590030026458628232),(180,16710942784),(181,103372049520256995595837462),(182,1040411787466358824),(185,132505581248552),(186,103366039732276),(188,136351723880580),(189,14161658060),(194,96718751551107552250159121),(208,7464808181607777688554819541139497),(209,3210026233041367851037),(215,123709957578897),(216,132506252222621),(220,1085491220019945617),(222,14765449352),(223,13245334269153927553118),(224,1148557009375518910),(225,108203546837467422882455593),(227,14765301894),(229,10738507816),(232,1008928926440464542),(239,10773132750418941878276),(241,11946721332),(243,2150175606465101724096830399414301),(244,90718635196456),(246,70126183859667699789512744),(247,2031716),(248,1044926384022028328),(249,9187509993977162407977),(250,1026915284114505769),(263,100617059360808),(264,96218475716648),(265,127005338427432),(267,127005875298344),(268,127004801294376),(271,12214632502),(272,819750800901324841),(273,1035927981531652137),(274,1035923583015108649),(275,9187041560789963472949),(277,9150666052579048063017),(281,11806208975238309601309),(285,91820295004200),(287,14020088505352818434077),(289,1044931881714614312),(291,7084346956006177234985),(292,1044931881580167208),(293,262474421489161483201370275844),(294,2765619115072883341229198844102130878432845865),(295,1769972931565568044),(297,4612194980714175078429),(299,21103786602892809248501934089470025760),(300,1148550411634532392),(302,11363649245956354228265),(303,2039848),(304,12483674284),(306,140204713050327),(307,93997782959210404992327709),(308,77078171598917448884560032),(310,9195003956),(311,89464680079549716725309476),(320,21103786602893413711402746301108322336),(323,402911936814960922834865905627892243546116),(324,4237577169922017619586524747367021285474795552),(325,1022632168259496368033604354070),(329,16711688304),(330,1035927981732978729),(331,57733181580107307199561768),(332,1148541615004664012),(339,139104395993247),(340,9408979010907908071607),(343,14610298723676822274079),(346,111225344864159681416126481),(348,139104395993245),(358,97318524297256),(359,132503030849576),(364,97318390079528),(368,132503634845841),(371,132503030603816),(373,8855234388183684874281),(374,38387453448309597328900127),(375,4649875533854591027643909671721600993779318813),(376,309519165776071225399040090143),(378,12282150964),(383,5192920853160968408155732638793927),(384,7261357684283166105865730734260265),(385,12282388532),(386,12550823988),(387,12013690932),(390,38387896287281850947977286),(397,314473646385435442613838282814),(399,12617809972),(400,102815344336948),(401,139100906020916),(402,103365100068916),(403,139100905775156),(412,15385147558008749203492),(413,15101075496),(419,886396201694690895436865437737),(421,945853788350210075),(423,1148550411231813822),(441,139100905906228),(444,1139511322648936488),(445,12282265652),(447,140200014766132),(448,106115556941876),(449,37782141889190203077427231),(453,1153060604707446836),(454,11946795060),(455,9298023809293376258100),(456,67),(457,15348254055017117622289),(458,139100905914420),(459,1135011021691519029),(462,14352044306644888551455),(468,314474553079768619039928582175),(477,1148554259388358860),(478,1008893187613794337),(479,864778000343506977),(482,139103053660364),(485,105015642783903),(486,1085494515534463016),(487,132504440307857),(488,16175145000),(490,1553800149451784236),(491,1148555357825917087),(492,864796144030818462),(493,8892312537111576248453),(494,15101280465),(495,17114800353),(498,8782545832198088765692615363829798),(508,13208377720165559361615),(518,140754602959008),(519,274853519207739438184538759212),(520,1148554259522396319),(521,15100797078),(522,15100993695),(523,38085258954455229361668140),(525,631425591586592153365460287678),(526,127555161341992),(528,178125984538633),(531,11363757329598632009769),(537,314470925933374899175100301343),(542,97867273379892),(543,3763487110841554223108),(551,122060220784775),(552,127008023134343),(553,1035945575865442438),(557,1144041303307706420),(558,141304224473140),(562,14161313844),(563,9798992004),(566,1513271053555212304),(567,210015244607582),(568,314474552489409746191140593681),(570,11007057972),(571,97864924012605),(572,943345372953688209717109497897),(575,38387896246749454301323311),(577,1843415),(579,284361177800778518173198787046958210091618364102639620),(582,38387564200849226951163935),(586,107599010140683813456879657),(589,8892375573758436868136),(590,1135030266031128732),(591,1153060609539834076),(592,53801811167832815182774324),(593,7896012694752540540980),(598,136353871487108),(601,11363649242107862032389),(602,314474552821352054828417941533),(603,122060220588179),(604,9445818463005751959728),(607,126034796807881184953008164),(613,15385147558008279416877),(616,106389641527147772424486943),(623,1148518522240204950),(626,309517653216830649460676886550),(627,123709689569425),(628,1085487370991141009),(629,103363018915880),(632,1153054010859167904),(636,16712015912),(639,279808000370424893023302664236),(642,1153045214363123871),(648,1017935026518900883),(650,1148550411633877032),(653,132506789404712),(661,108202919607636519708975187),(663,15638257704),(665,314470925933356861686712442911),(666,12885721152),(668,2576175539736011340463570250293277),(671,17181909032),(674,15495837029652341907482),(676,1135030265091489948),(677,824250550828695592),(678,66497856856305024539598900),(680,968387183273828502),(681,1794203),(684,1148557009375043636),(685,549915581042350186385196155090118658752532),(686,20771337599837721755952508793843449885),(695,14832746653),(696,105565398392884),(700,1148557009844699232),(707,1044961571749560453),(710,132505111412776),(715,2089175),(716,9799016488),(718,262463237855265752723526688774),(724,111225344864159682557124625),(728,1310760),(733,14094136713517801914419),(738,13208364209366676987945),(740,12282159236),(743,10671546500),(751,9408663723744921944104),(752,26125523834744543262775689672621798926481331822614),(755,141302345375880),(759,15100780584),(760,1148549861878718504),(763,3457018418872176609000645377316319898015965222),(764,15436906723),(765,881485851932587390877892517929),(766,15385147569556574478396),(767,11363649242107862130708),(769,32519827695370897247811887619988051895008146866212),(770,125351036977204),(771,107599010140684363212816420),(772,139104932987105),(774,97868213100596),(775,14161469572),(776,940931148534693700615275003949),(778,6267544374017579297857590547357737),(780,9298194941679692578857),(781,87420302295094),(782,1071984270166253608),(783,90169349832837),(784,136904298168416),(786,108202919607636518030991401),(787,1491011),(789,100614239846440),(790,8265006123022223065128),(804,17114521757),(805,8892344050210917433480),(807,38387896201692564689485856),(808,16107430033),(809,16174915624),(810,38387564200831634094071849),(812,614052415218913844139710029853),(815,119687567288493311217205314),(816,106389051217826614836723729),(821,16912449636),(822,2576123542324171682469133957726216),(825,3691789775305025165071558646399017),(826,38387896201692564555038751),(827,140204713058529),(828,314474553079768606944965091376),(839,307042983687519092713074475052),(840,118209782210717),(841,19647332212729982784610326),(843,106115557081140),(847,140200551833772),(849,1044935728998449284),(850,1135037413527748780),(858,16980385926),(859,9408965508355497320620),(860,13503584177088541343790),(871,104465886666804),(873,287234733911821991750637264932),(874,77077913128300693647663156),(875,14161166473),(880,77078356138423477672861748),(883,279807698323392388059114111008),(889,9408979020802640289975),(890,16979845277),(895,14765260959),(904,115758484614792717451845673),(915,38387564200851425974476841),(920,141304224317492),(926,140200551743647),(928,1148557009375445212),(929,139102650818719),(931,13577925166514477817921),(933,1843357),(934,118210855846020),(935,267897727153599900899482910248017527917375774766809092),(936,136354543149262),(938,1711436585126035516),(940,314474553190408538990240464925),(942,9482770506747238678720),(943,38388006967746293205024828),(946,9445881516149313994911),(948,11843372704654755897397),(950,626472622134718654160500687036),(958,108314512900148),(991,1751936540138848260),(992,67102393472023290916814995),(993,1769950938648330244),(994,1787965337157812228),(995,1860020734655873062),(996,1751958533056086060),(997,1823994134176776196),(1000,15385147558008749203476),(1002,3514653),(1009,1148557009375166637),(1010,9998612718994336612418),(1013,3481873),(1014,131957302001805),(1016,26296534901074886576562205),(1017,11806353092076256960529),(1019,3318043),(1021,262470492037476332793191841836),(1022,3547421),(1025,3514655),(1026,3547423),(1032,11437445230550093045801),(1035,3449129),(1036,3481897),(1038,3547433),(1039,14093884498193834369086),(1041,1783483730447679532),(1042,1819512527466643500),(1043,1842030525603495980),(1044,15100780691),(1047,628941248031114869486241693846),(1051,279804977834402326029422370845),(1053,3137847),(1063,3547457),(1064,38388006967746293205024816),(1066,3252549),(1067,9445881516150992003248),(1068,1144046262788169905),(1070,118207835955252),(1074,14942340130748496445506),(1075,124826092304153396034289690),(1082,3383639),(1084,2056412),(1086,3514711),(1091,3318105),(1094,15532708012996233412658),(1095,16711950460),(1097,125356272173108),(1101,3514721),(1105,3416421),(1107,3481957),(1109,33249260523574189116170278),(1111,3449191),(1112,3481959),(1117,72544109479557728331432071),(1124,279807698323500495343442067494),(1125,3481969),(1133,10737664016),(1135,279804976653788186214161260582),(1137,137454121574547),(1152,1148555906574942260),(1158,140754468184116),(1169,14020088513049668231213),(1175,2109620683221846651329439890481184),(1184,77078319244940828349309135),(1204,9408979020254294057170),(1205,139100503121972),(1206,37783433390982034291671069),(1207,11806208975237504294929),(1208,37783433336941040001228877),(1213,136354073264332),(1222,37783212016539602115731488),(1226,13134545706772720951337),(1230,139650258878516),(1231,3164365417335621246404594833367072),(1233,633902378470167539337678536756),(1234,83022322901044),(1250,8782545833105299738314094001070109),(1251,9445881516150522241184),(1252,136351724003460),(1256,945894393560867997995703713862),(1259,38388006981259840396443708),(1261,7084410009701508677684),(1264,2040049),(1265,4612194980714644938793),(1276,140202430685341),(1277,11437373174605322534943),(1291,4686035992508094652447),(1292,140204713058509),(1293,1153061709319733421),(1294,38387453524891682856165414),(1295,20771337609745775615891122542405337132),(1297,16979828788),(1300,136349240836228),(1303,120410952949910),(1304,2576175538829464527169595507990557),(1317,14647106643980540108804),(1338,93091014645392451370721300),(1340,1153060608935755995),(1342,14905446623357811671084),(1350,76473782579684604398510133),(1352,9408979012556504358964),(1353,1720444885033271358),(1356,1148541614803255489),(1357,37781330218939061262123040),(1360,3383607),(1362,3416445),(1368,1153061708313116883),(1370,37782658519626953905217568),(1372,11437373172956055117855),(1373,1148557009308385505),(1375,3383679),(1380,1720453),(1381,2056325),(1384,14430027923),(1388,1116981224716894238),(1389,3121473),(1390,17047625854),(1391,1157565308677881920),(1392,1157562001888608320),(1396,1148557009375428796),(1399,2040039),(1400,1148541614937563329),(1401,140204713124072),(1402,7932847631706153353351),(1403,141295700901952),(1404,5192923331756370241040753789149225),(1406,118210117550132),(1407,140749702610984),(1410,2892097),(1411,250093206785087918140614320157),(1414,1794205),(1417,14093884496544365289527),(1419,14093884496543291547703),(1420,3137857),(1422,38388006967746293205008422),(1425,14093884491596093415511),(1426,1843405),(1427,2576128491667288936085707345477676),(1429,1085491219013312672),(1433,12617670708),(1438,1802455),(1439,140203907621023),(1440,1396163716931960851),(1443,16980263069),(1447,3416373),(1450,1679517),(1453,38388006850631808145678353),(1454,287221736372624968617094840352),(1458,140752589529248),(1459,16711983268),(1460,123705595445384),(1461,3383655),(1462,37783101291044110716018729),(1463,4259926916113691908810741788105534876766470175),(1464,1135030266232430748),(1466,1148550411231821983),(1469,314474553079777614144353992736),(1472,1013431975908999325),(1476,3121509),(1477,309521886338902304169849552916),(1478,279804976653788186213557207060),(1479,2150128559605231334346751075393563),(1483,106389641527148872808505361),(1487,11437553318590417354790),(1490,1139542662422175796),(1494,38388006967746293205286953),(1495,11843372712352948125756),(1496,37783433305389451108974621),(1497,15532901661179784798246),(1504,8195039304452853096163089016373292),(1505,105565398417460),(1507,11363716799950899028004),(1509,309517654655852330344134361124),(1513,1126024165750956215),(1516,3969690553638714945877731433676775144420655140),(1519,14020097521899197399100),(1522,8855464076159572877366),(1523,2150190453584585897409895756611588),(1524,1032473428561901739074327486470),(1526,37781330218940160975093792),(1527,9445818464106941382829),(1530,309521886338974364513270726688),(1532,309519165960660268822827368477),(1535,96723215802817967316017181),(1536,3547447),(1537,38387564200847577683779625),(1539,3547445),(1540,3456759802610970310560007358970267057571020804),(1541,1148555359906676799),(1544,2535581002713029497046704324870164),(1548,1157565308677881968),(1549,1157562001888608368),(1551,89464680070542517336350758),(1552,8265145769249180598430),(1555,1720444882952634419),(1556,131952066830448),(1557,11437373174605322436639),(1558,1153061709319880894),(1559,1022576860013929463193937829926),(1560,1720413),(1564,126035128835757662777286697),(1565,15790975927630359339028),(1567,15089999660526313381934),(1569,1310853),(1577,96718234826099057001496593),(1578,11806353092076122742801),(1582,287228385538451353318900097044),(1584,19647332212727234408218646),(1587,1761476),(1588,14093884496542821785631),(1589,15101214877),(1592,14093884496544566927454),(1596,16711950529),(1606,2040037),(1609,16107044928),(1610,15101100189),(1612,38388006967746293204910118),(1616,14093884498192089145375),(1618,287236245327382478658266857508),(1619,38386973832963681350451231),(1620,564558692109422070631152033820),(1621,131948911771664),(1624,6247616059698610531864942471454761),(1626,126035128849273409461723177),(1627,314473646385417427662821318697),(1631,1148544910854865071),(1636,11806479219254303629329),(1638,1148557009911390269),(1647,5091194330589408840910329814319152),(1650,633883636688441236072824627301),(1656,8855256897381701705751),(1659,314474553190408551085539557407),(1660,1135012671898640540),(1665,38387453479834795660148768),(1666,2576145825245948775514051426254880),(1667,13208364209916567396390),(1669,963870386419851397),(1671,2576145825245690521095919175467039),(1674,1080943079768596521),(1675,141302345474184),(1677,13134644792563942072388),(1678,100615851221105),(1680,1148544912465322129),(1684,1144014365272825887),(1685,314471832996706020120186093616),(1687,37782916774043986040168465),(1689,11437373174605322559519),(1690,2535581005434108737882547498123296),(1691,1080969473349263401),(1692,314474552120375782775898505247),(1693,12282232991),(1694,14093884498192089227295),(1695,9297978754048064987190),(1696,9298194926832661831741),(1697,1153061709118423103),(1701,16712081633),(1703,100616455315519),(1706,1153054010859290769),(1707,100615985438856),(1710,314474553079768621790184005663),(1711,139654687866980),(1715,126035128867289459990429732),(1719,132506654990502),(1723,1720444883154198590),(1724,123314603042287727034376258),(1725,111225344864159682825822285),(1727,11806425149670160670752),(1731,1396163717401862163),(1732,1117018059497611305),(1734,132506654580869),(1735,108202698242201285109932073),(1736,108202698242202934377373737),(1737,250083535267882063511752671273),(1742,9150553449942234685590),(1745,11437373169107428777991),(1746,7674638256169058181253),(1754,14020097521898996146236),(1756,1153054010859307201),(1757,14430101663),(1759,14020088509750529450013),(1764,132506252460225),(1765,111225787599531549271793705),(1768,1116971876787429407),(1773,107598678076773038438522948),(1778,1153054010859290781),(1780,108312969494662),(1781,11806479192865621934111),(1788,37176867309135595300978710),(1790,881448370657337264748827582469),(1792,118211594346631),(1793,1148554260596318343),(1794,11363433064927097757716),(1796,11363757335096324431892),(1798,15237582613718174720022),(1800,139104865722574),(1807,136355616866513),(1809,1076474674043977864),(1813,17114800369),(1815,77380661366798129219485894),(1817,26296534923593984359268383),(1818,986376289995956364),(1823,37781330218940160975044630),(1826,131956026753228),(1828,2292179711696774801765023678332960),(1829,1761413),(1832,96718751479049957876768785),(1834,1044957722989609096),(1835,127557309087877),(1836,84672462872628),(1837,255035295425001063863829135382),(1839,14905446628856175190060),(1849,515044718053547153251739172996),(1850,1040432131183337631),(1852,9372081033455855206592),(1855,16980582593),(1856,8302034753246812422172),(1858,124826276857168573564903465),(1859,11437445232199360462895),(1861,13208337187768711651407),(1863,1148550411634622662),(1864,68010157747890537482051728),(1867,140752589545631),(1869,3984960646211910934569),(1871,16980582625),(1872,14429716615),(1873,1310865),(1881,17114800321),(1886,10738606213),(1887,16980582641),(1888,107598678058758090038738980),(1889,111225344855152483302244369),(1892,14093884491596093440062),(1893,115457101755155197662339103),(1895,188425),(1896,88512699531280),(1897,7637744759774295195784),(1900,7121262956101197283358),(1901,1310855),(1902,38388006967746293205286972),(1909,77380661420840224095264902),(1910,11363649248705133297709),(1913,38388006967746293205090369),(1914,107598678099293235598630948),(1915,1153054010859307168),(1917,15100780677),(1918,4612194980714980483113),(1920,136350113390724),(1922,1802373),(1923,132506655146191),(1931,1026944420903944222),(1936,14899929286),(1939,1139548160517439645),(1940,16979828869),(1941,12617924660),(1943,2056388),(1944,118211594543254),(1946,10671538321),(1949,19647332235249081641074710),(1952,14093884498192558989367),(1954,17181909221),(1959,11806353092075787255839),(1961,232751467765222564116929134614),(1965,11806479192864413949969),(1971,1153060607593439420),(1975,93998668456996079970009126),(1978,1802387),(1982,1013430876330262687),(1983,1153061706366836926),(1988,1843419),(1991,9408956494009484419229),(1995,1117016417612955807),(1998,1044962121103302792),(1999,11806353092076257116189),(2002,1228933),(2004,1085495068646211720),(2006,1396180210076278806),(2007,1148557009375502556),(2008,17114833145),(2009,111225344855152483302187025),(2012,1148554259388268703),(2013,2535581005434108737882547497992209),(2014,15237433991083321770006),(2022,108203030288100962167349295),(2023,14020097521898996146268),(2024,11843381700307326525471),(2026,13577312604388730724400),(2028,1000352269977598010409147957277),(2029,1148554259522642124),(2030,1121528257067221088),(2031,1720444882952609847),(2035,8892380099902751432838),(2038,1761485),(2039,16912449632),(2040,9150670551779823460556),(2041,2576175539736011340463570250334263),(2045,11806425167262682431505),(2046,7637744768021773295752),(2047,16980336836),(2049,111225344855152483302383633),(2052,2576145825245948775514051426123793),(2057,1153061709319626942),(2061,16644194441),(2063,11806488200064071442464),(2065,38386863053418398359117856),(2066,38386863053417298511839264),(2070,12282224785),(2072,314470925933343354736255344681),(2074,1679539),(2075,2353039321117269878901727427895332),(2076,1010196854899879905402200621122),(2077,10738647173),(2082,1029997548557217048855180664870),(2084,127557309087879),(2091,16979828883),(2093,9335169514957343031326),(2094,309519165960660268824102510624),(2097,435580207154399965940830382033066233430045),(2101,139104395993248),(2103,11363649245956488470569),(2120,127557309071505),(2121,11806208974137992667153),(2128,1139542654636507164),(2132,1044962121035686024),(2136,15237582609869884022815),(2138,132505782591621),(2144,702640713217089569),(2148,122060220711091),(2149,4685909879623765975069),(2150,4686035998006323879967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc0508f351235 0x2a1c00290cb12be 0x252050c01f13e6 0x1eec54684451c3e) (w 0x2c3443c817b1452 0x2d1c82b8f291ece 0xf454283510b06 0x1e45aa895f219a)) (q (w 0x7c4f980a11276 0x141f185cb150e 0x1a4c7768e5e803f 0x21944238a4b169e) (w 0xbe40c790630cbe 0x384201ec5910b16 0x1cfc3a087810d86 0x2f4c13040958f1a))) (q (q (w 0x1b147d78a1b0bf2 0x404c6168e1102f6 0x28643c6873f0382 0x24c719895e8143) (w 0x160c50c8ae906a2 0x35c2ad4093947e 0x1c9417c803d10ca 0xf62c8858b06c2)) (q (w 0x1b9c0ed8637081d 0x1c9417c8b5d00da 0x5ec56440b38736 0x66c79a8f011ffa) (w 0x2cc15582c71236 0x174c24286830d26 0x289c2c8803d0a4e 0xc4f98a3f14e6)))) (q (q (q (w 0xd8453f803114ba 0x1f6c03440b3800a 0x50c05e803b0f7e 0xc5c2ee80d50176) (w 0x7745a787eb1136 0x2d74423884b109a 0xbe416384d907e2 0x236a01dc3610e4a)) (q (w 0x1a648d819b02b2 0x27cc51380b30076 0x29fc0188a5d000a 0x3dfc711403b80fe) (w 0x38fc21583990f0e 0x3ee44bd80db1e02 0x27e40888a850f7a 0x24ec37a8b550326))) (q (q (w 0xf8c2e5807f0076 0xee4f98005003e 0x3bf449d86f51509 0x27cc002803b0cb2) (w 0xee53f803114ba 0x160c3b687ed02a9 0x3d4c54283510232 0x3941c1893b1e76)) (q (w 0x257c2ca81a30746 0x28fc1f185cb0076 0x144f982f90006 0x2fbc3b2403b8062) (w 0x1d0470886c309c2 0x1cdc4b640b38f1a 0x2e643287fb1cbe 0xc5c0a480d50245))))) (q (q (q (q (w 0x8fc4768c070ffa 0x397c34580810fee 0xd8439282f90172 0xe4a040c3a10ac6) (w 0x20405cc4cb057a 0x3c02040c56305f2 0x3cd40b390910066 0x2ee48d82e709f6)) (q (w 0x149c34981150102 0x29cc513858b0b22 0x144f98003147e 0x1fc0ac803114ba) (w 0x194c7dc80b3150a 0x2f600f803b07a2 0x3ac4128e8714d1 0x77439b87cb1542))) (q (q (w 0x39c42281fb03b6 0x2fb454d896d01be 0x29cc51386931f3e 0xbe40018a3f0b96) (w 0xc452e872513e6 0x2a14002893b06c2 0xf443298fb90166 0x3ef2061c01f0076)) (q (w 0x77447084371496 0x387c5d887530b1a 0x289c2a187350a06 0x27cc17c8003147e) (w 0xd840188a5d0e4a 0x482063c563000a 0x1f4453484b301aa 0x225c20d8c01180e)))) (q (q (q (w 0x25ec2ee8745113e 0x31c04084a909a6 0x172c5398a271046 0xc51f801f07c6) (w 0xd840188a5d05f2 0x2a142b1803b0ca6 0x27cc1cd83a10732 0x27cc17c80b9000a)) (q (w 0x2ec5428563000a 0x3ee405980bd0186 0x7c03f865307a2 0x20649d81590076) (w 0x20458382c100d1 0x27cc17c80051276 0x3c02034c03114ba 0x1a40c981111886))) (q (q (w 0x24ec0498a8480d3 0x1a44af81a30706 0xc51f801f0076 0xee00289f305f2) (w 0x27e408880bf12f5 0x246c49d895f16aa 0x5f40c8818f0312 0xee00f80050076)) (q (w 0xd8c1f88adb090d 0x3cc7d285de80d3 0x232c0d080268103 0x211c425892f1146) (w 0xb0c6bf8b8d1b12 0x24ec0c783610102 0x29cc018807914ba 0x162c01d8005003e)))))) (q (q (q (q (q (w 0x28fc2ca895f0b22 0x6f2013ca7f0006 0x224062409380fe 0x131426086b705b2) (w 0x44c4e480750986 0x1fc0498e1109c6 0x1540dd40898e7e 0x1fc08b80810112)) (q (w 0x1cd4281886680ab 0x209c26a8d79171e 0x37ac26885dd074e 0x23ac427889b0466) (w 0x8fc4c688ed11c2 0x155c3b440898ac6 0x27241638f0507e2 0x24ec0d381131236))) (q (q (w 0x28fc5398a270112 0x257c39280270006 0x1fc08b817d0102 0x154542868106c6) (w 0x141f1801f0076 0xc452e8a7f0b96 0x8e401f8be8804f 0x205c46581a1183e)) (q (w 0x211c424884b1146 0xb0c0c783611afe 0x2a3201fc1d70c7a 0x107c4978351049a) (w 0x160c4af851d0312 0x1cfc01f893b0dea 0xb0c77e863d150a 0x7c0188a5d004e)))) (q (q (q (w 0x5e2013ca7f000a 0x1fc02183d10b0e 0x9c00f803b0006 0x1f8c3798e108087) (w 0x254050869f0552 0x56c255853080ab 0x1c1c47681470512 0x30ec5c58c070faa)) (q (w 0x21dc423872514ea 0x2061b081d70672 0x1d45b88fe72121 0x1d627d8f050856) (w 0x20c47687fd0291 0x20e0ae80a30512 0xc2c04189c90695 0x38c03a84670a16))) (q (q (w 0x35406b87c50072 0x1774437846d0102 0x257c2ca82af073a 0x3e7c48d807d1aae) (w 0x211c40088971eb6 0xd842b18ab50672 0x29cc513893b031e 0x1b6c0018a3f0b96)) (q (w 0x10c0eb80050e4a 0x154542803114ba 0xe600f803b004e 0x112c4bd812b08cd) (w 0x1c6428b40818886 0x29a44e480811d1e 0x32d42ab86391e0a 0x10c0188a5d1872))))) (q (q (q (q (w 0x9c02a8a8506c6 0x2d54002801f0076 0x272408740818072 0x69c03e84fb1b4a) (w 0x31541f8891b0556 0x257c0c48081108e 0x2a1401c836300f2 0x1400f804300aa)) (q (w 0x1032002c0270076 0xcec505401f8f3a 0x21640054027949e 0x14013403988d2) (w 0x3a5c5b2897a804f 0x1bfa01dc19f0a0a 0xec3da80438aea 0x24ec0d1895f033e))) (q (q (w 0x293c00183e3147e 0x67c2d8403b800a 0x24ec0d1895f00f3 0xc0138a3f13e6) (w 0x3f6a040c005149e 0x20e2f685f3092e 0x2a140d78dd10705 0xc51f85791fb6)) (q (w 0x145278b550356 0x3f7c4438bc08113 0x22454385a10a82 0x30045a788fb1dda) (w 0x3c044af8d331072 0x17c77d8b6914ba 0x145278a3f14e6 0x1fc0018a7f05f2)))) (q (q (q (w 0x2064f980270102 0x2dd427885051fe1 0x17aa044c19f0f32 0x104c0b780ad0ea2) (w 0x13f4173807b0c96 0x2a1c25a818b1236 0x67c1538a850112 0x20401389f314e6)) (q (w 0x257a044c005149e 0xc51f80890346 0x17aa044c9f3004e 0xcc7cb8e351fe2) (w 0x32542bb81ab164a 0x2da441485988067 0x1452780331e02 0x2a1c3cc80828067))) (q (q (w 0x34cc60088fb1a7a 0x41ac542803312be 0x24ec0d58577192a 0x293c0018a3f0112) (w 0x20401389f3000a 0x2a142ba81bc804f 0x137a019c95f0752 0x3c1438e8a1b1392)) (q (w 0x17c2ba89690f1e 0x3cbc6a18fba8103 0x10ac7ed85570bca 0x27c4e48b251e0a) (w 0xcc5438081150a 0x5f40da83611236 0x105408b8a5d1416 0xc51f805f0026))))))) (q (q (q (q (q (q (w 0x17bc49d807f14fe 0x4e0138005149e 0x3ea404f842b1391 0x9c009807f07a2) (w 0x2a62009c005149e 0x139a013c57309e6 0x9c1348fdb15e2 0x23c0154027836e)) (q (w 0xba427e81b9029e 0x1dec52e891b0d4e 0x23ec8378427013a 0x300406b8b4f1006) (w 0x2ae462e8839107e 0x3e5c4af80e5076a 0x1c8c399836f0b12 0x1ec45958a851b72))) (q (q (w 0x29cc51381b702c2 0x293c0098003147e 0x112015c93b000a 0x3f6c04240338302) (w 0x246c0da879909e2 0x20e02f8a5c808b 0x14527801304a6 0xec82d408594fe)) (q (w 0x140ac8085150a 0x584505403b9276 0x285c3f88089950a 0x14527803b12be) (w 0x24ec0018a3f150e 0xf7474880608077 0x293c0cf80f30bd6 0x6dc027408f800a)))) (q (q (q (w 0x2972049c005149e 0x193c384805f1b26 0x24c50583610756 0x257c2d0809382fe) (w 0x293c01d89f3011e 0xc51f8a87000a 0x4c48d8a7f058a 0x2c947cb408f9276)) (q (w 0x2760028a4f012b 0x27cc04e809312bd 0x293c04785890076 0x29fc1628a87000a) (w 0xee49d80131236 0xec2ba80851509 0xee0028a4f1276 0x216002874b149d))) (q (q (w 0xea047cb551f2d 0x2ebc7ad403b810a 0x37242f58a0b0aae 0x1ccc04a809389ee) (w 0x41ac542872306de 0x145278013033e 0x24ec01d891b150e 0xeac8118d92812b)) (q (w 0x282c52e83610582 0x293c00981610062 0x28fc54385a1000a 0x2544af817f0006) (w 0x27ca04ec91b1276 0x282c0db804f0056 0x257c04e8a8516b6 0x145278013012a))))) (q (q (q (q (w 0x246c0018a3f150e 0xe643e0402b8076 0x213c08783e92036 0x2f7c4f988ed01e6) (w 0x155c1608363010e 0x4c6e48e811416 0x1c8c0d5813509ee 0x1452782b9150a)) (q (w 0x246c543808f02b2 0xec0028a4f0056 0x2d6c0d88a0a809f 0xae4542804f12be) (w 0x4c48d803b0056 0x28fc5438005149e 0x6d4751402b8006 0xae0028a4f0056))) (q (q (w 0x2a1401dcefd0105 0x67c20885791416 0x29fc0158005149e 0x6dc00f404f8026) (w 0x28fc4f987f11416 0xac0028a4f0006 0x2060408a4e803f 0x204542803b149d)) (q (w 0xb14027895f003e 0x14015801314fe 0xe5c13882ea8107 0xf0c3ce840b080e) (w 0x2040418a0b036e 0xb14027895f003e 0x4c0028a4f1236 0x13e49d8a7f0056)))) (q (q (q (w 0x2a14013803b1415 0x4c02781b50af2 0x29fc0158005149e 0x107c25f4027810a) (w 0xf9c7978a69108e 0xe643c086350c9a 0x1d441a786c31282 0x297427b87990bd2)) (q (w 0x5fc0188a5d03ae 0x154542872306c2 0x6dc50582c1003e 0x24ec59f895f0026) (w 0x1452780270056 0x4c5928fda8027 0x10340028a4f0056 0x293c01580270f32))) (q (q (w 0xac0138045000a 0x3bda009c005149e 0x4c0d58de51f1e 0x293c01580270f32) (w 0x167418c4005800a 0x1ec08b4013862a 0x9e001804c803f 0x1a0c12482ab00d9)) (q (w 0xf427c807f09aa 0x298408483610c6e 0x2dc01b8031141e 0x29b453d8a8313ee) (w 0xae57786270b26 0x5a4018804714a9 0x2bbc3138a6314da 0xdc502403b800a)))))) (q (q (q (q (q (w 0x11601b8a0e807b 0x12027c0310211 0x1c040df405584be 0x429480130c4a) (w 0xebc1998da31682 0x40c47b7882b0766 0x11435480019d0a 0x18ec17c8627007a)) (q (w 0x154577804f0406 0x9c002802b0076 0x1fc2c3861a8027 0x432c01f894909f2) (w 0x27dc01b821f13be 0x1457780030026 0x73c5b38a5a8027 0x27c41b08025008e))) (q (q (w 0x4c5378c931506 0x1401386270056 0x1e8c00f890a8027 0xdc506401f82fa) (w 0x13e400f872e804b 0xbe41018000803f 0x277a000c63b0d52 0x7c000802b806e)) (q (w 0xf40228593004a 0x63c0c681691926 0x1401386270026 0x4e01b8a008003) (w 0x22a440c80230469 0x27144188b411b46 0x17d465881d704ce 0x13e410180130e4a)))) (q (q (q (w 0x3d1439f8af30c6a 0x324c56f803d004a 0x17da00fc2f902d2 0x3d143a38a550406) (w 0xbe4577878b15e6 0x2a8440b88cb0cd6 0x35fc42288491096 0xd84002825f106e)) (q (w 0xe6c15b83468047 0x271457c8b071166 0x2bcc7a2863514b6 0x29bc5408c190e7e) (w 0xbe400f802314ce 0x8e002825f15de 0xdc10f803f13bd 0x1412f802313e2))) (q (q (w 0x7c01540238c4e 0x189c0008023031e 0x31c2000c027000a 0xfe40338b230c06) (w 0x20c45b58abf114e 0x7e2fa863b1056 0x740fd85c90681 0x207445782871a0e)) (q (w 0xc3447d88f50876 0x1c2417d82fd18e2 0x18ec2ff8e0505ee 0x1c940eb801f0d52) (w 0xaec143401d8722 0x23cc21d881d0182 0xbec638830d11f6 0x7c31d83150e12))))) (q (q (q (q (w 0x7e1c8872503ae 0xac444a85450239 0x341c4558c2f115e 0xdac0a2813717ce) (w 0x35406b801f06b2 0x164c31d8391003a 0x11464680d90d52 0x97c0b48c93007a)) (q (w 0xc452a401d800a 0x135402487fa803f 0xe7c38487010872 0x2c8c63889d10dd2) (w 0x7c31d8d050d52 0x357c2c9846f0096 0x2dac55f8b4f1196 0x35fc42288471096))) (q (q (w 0xe44577803f0586 0x16ea011c25f06c2 0x34dc5ae8c551632 0x3cc39281d71232) (w 0xc44ae8a5b1852 0x8c54185932196 0x97c00e83e306c2 0x3ec4012401d800a)) (q (w 0xae7d8866a8047 0xfc01dcc190e55 0x7412f80230056 0x40b4485401d800a) (w 0x9473f8023877e 0x400e818f031a 0x4a000c027000a 0x324c12f803113c6)))) (q (q (q (w 0x961b7801d800a 0x18ec1258d8f17c9 0x19bc577801f16ce 0x73c38287350d0e) (w 0x2dac55283390ea6 0x35406b8845108e 0x30444cf8efd1afe 0x22015c36f0e46)) (q (w 0x2fb41cd813d156a 0xc452d40098406 0xac53389f10012 0x158c1b7802500aa) (w 0x1457780270002 0x240c7801c8013 0x8fa004c00106de 0x4c34084951712))) (q (q (w 0x324c0b4825f191a 0x1cd43a7401d800a 0x2a943a98dbf0e0a 0x2114423863b16d6) (w 0x35c3378687003e 0x3bf46bf898d01aa 0x2bbc12f8c11133e 0xe442b1836f0e46)) (q (w 0x122c3848bca804b 0x21bc74584dd12e2 0x25742ca839d0bba 0xfc462a8d15205a) (w 0x211c44b88ad1f3e 0x75c31c8ab51872 0x323452d85f504be 0x740128a6714de)))))))) (q (q (q (q (q (q (q (w 0xdbc013800515de 0x600480010ac6 0x63c0c680370045 0x600280090002) (w 0x42474d8ccd11bd 0xc449a80550406 0x24b45778937127a 0x2617c8005006e)) (q (w 0x97c00ec0311951 0x1401b80098012 0x24840fd8d4e8047 0x1aa417688ab1a06) (w 0x97c49f82c30b26 0x2bbc49b893d1f62 0x323449a8037125a 0x94654825e804b))) (q (q (w 0xdc011892b191a 0x24e40018931000a 0x2449540238002 0x24b41df90c1205a) (w 0x449c8023006e 0x3392000c02f000a 0x2822004c5a11db2 0x10544ae4023806e)) (q (w 0xd842e58fdd0066 0x44478004804b 0xf63d7853e8057 0xf41b782270a69) (w 0x14d201ecc93000a 0x1401e803704a6 0xf601580011926 0xfe4f480cd14c1)))) (q (q (q (w 0xbc43ca8f170819 0x3bf400f89e9007e 0xc0201fc00515de 0xf9434688111166) (w 0x296c1018e9b04ce 0x299c5378a3d13e2 0x2bbc001805f007e 0xac1b78001000a)) (q (w 0x255201fc055007a 0x357c0198c8d082a 0x9c1ef8efd06de 0xf401f8001000a) (w 0x1082013c0550056 0x9451e404590aa 0xac01e803f004e 0x9600080050006))) (q (q (w 0x400e8c790009 0x9449c80550056 0x7601b80048003 0x252c570853313bd) (w 0x2d1c37a849f0c1e 0x280c50685831e52 0x14577801d13fe 0x7664980550002)) (q (w 0x7ca012c4e3001d 0x64c69d40279e0a 0x255c65389ea8057 0x2bbc79486f50c1e) (w 0x127c3c58a6d168e 0xbc161800515de 0x201ec0010b06 0x183c5a3403f8dea))))) (q (q (q (q (w 0x3ca401f8949008f 0xb0c0008655091a 0x7402a803d005e 0x127a01fc003009a) (w 0x2bbc08480498f16 0x27da013c583004e 0x3ca40138049008e 0xf40008583007e)) (q (w 0x14026801d00aa 0x3c1430740278006 0x114157403d8a2e 0x228c3f98239132a) (w 0x227c44b884f103a 0xac4b085950bba 0x1a0c342803d0aae 0x24740c884d9206e))) (q (q (w 0xb0c001804d1a3a 0x2bbc535863b14ee 0xfe0eb8725000a 0x9bc12e8eed01d1) (w 0xfc4fa82f90c2a 0x29ac53b866b03ae 0x2bbc02a802f004e 0xc002804d0002)) (q (w 0xc42fd4027803a 0xfe2c98e0d1142 0x27c401f80e52141 0x306c20f825f007a) (w 0x2a042c1849f0a3a 0x740138a67149a 0x134000813515de 0x144478003000a)))) (q (q (q (w 0x30046d18c08803b 0x287a013c48711da 0x1a41cd83a10abe 0x1764013403f97da) (w 0x38245e381d5007e 0xbe41018615084e 0x9e16183630e46 0x5a45b680310025)) (q (w 0x359c4638ec28027 0x75c4858d370aae 0x14d468e803d0d02 0x18ec009803713be) (w 0x74000800502d2 0x2552009c055005e 0x4018821f0056 0x15400e80131dfa))) (q (q (w 0xc026802f0b2a 0x9c337905c807f 0x164401f85cd0baa 0xc026802f0722) (w 0x4c77e801f06c6 0x145778055003a 0x3c2548026807f 0xc45aa8b0d14ae)) (q (w 0x7c01783910002 0x15400e80131dfa 0xc026800515de 0x424c58285dc8007) (w 0x155c4aa83bd09b2 0x347401e802b1226 0xfc001821f0062 0x15400983631dfa)))))) (q (q (q (q (q (w 0xe017801d0002 0x211c62a80d11231 0x296c12f8639196a 0x299c01183630062) (w 0x14577802f0006 0x252a001c01d0002 0x1d2c0014013806e 0x18844f340018002)) (q (w 0x144f080008007 0x162bf83c48003 0x9200ec4d90569 0x2d9400b401f89de) (w 0x157c81c40178032 0x5ec094800e8033 0x15dc5928f7d10f2 0x743fd40238332))) (q (q (w 0x173c088401d89fe 0x3d46dd8550804b 0x13c400a800e804f 0x6d427e8799138e) (w 0x11345688466802b 0x3ec4ce402b88a2 0x422e872a806f 0x41938f26807f)) (q (w 0x2d1c38e8174808b 0x112023c001064e 0x192022c58310f2 0x402040498002) (w 0x2ac04684e88083 0x173c024846700d6 0x27e40c986d500e6 0x7f453e404b8002)))) (q (q (q (w 0x11d2027c3350662 0x98c02740558002 0xde000803680bf 0x19ca032c59b0ce9) (w 0x2a8414540679a7e 0x119c03b81ec80d3 0xe54076826080d7 0x9240f8838b0422)) (q (w 0xe52039c00100de 0x1dc27581f10426 0x11d4039846700d6 0x1c243e3406b8002) (w 0xda44b683eb108a 0x63c49b4073831e 0x3b6c75e84668103 0x40ba4083834e))) (q (q (w 0x21e00081e2810b 0xc7a046c0011e55 0x4183408f8002 0x27600081de812b) (w 0xc1204fc0010605 0x419140a38002 0x2b600083728157 0x15a059c00106f5)) (q (w 0x434b40578002 0x2ee000837e8173 0xe3a05ec0010719 0x41ca40bf8002) (w 0x30e000843c8183 0x2402062c0010945 0x42ac40c78002 0x336000860c8197))))) (q (q (q (q (w 0x1cc2069c0010d9d 0x43be40d58002 0x366000885c81af 0x396206ec0011125) (w 0x448640df8002 0x38e000896a81c3 0x1b82073c0011345 0x44ed40e98002)) (q (w 0x3b6000845a81d7 0x2cca07ec0011749 0x454840ff8002 0x4260008bc28207) (w 0x2d2086c0010941 0x423240b58002 0x466000826c8223 0xc9208ec00115f9))) (q (q (w 0x44d241238002 0x49e0008a22824b 0xbba094c0010701 0x4190412b8002) (w 0x29e00080a6825b 0x7a208dc0010235 0x400d41378002 0x4e600082f48037)) (q (w 0x13aa09dc00102a1 0x42b8413d8002 0x51600083788287 0x18620a3c0010935) (w 0x404841498002 0x53e000862a8123 0x15320a8c0010c09 0x422e41538002)))) (q (q (q (w 0x9662180248003 0x982094c1290119 0x20ec4fd41558146 0x566380870318d2) (w 0x56e1d1818107dd 0x2a20aeccf90449 0x6ec111829504a2 0x586750807115ea)) (q (w 0x9541a681f50245 0xc459e80d9025e 0x113c26481608247 0x1384091846701f2) (w 0x15b40028fed1c96 0x5cc0024123967a 0x14f2091c123167a 0x213c80f8a7307aa))) (q (q (w 0x2a4c1b3835711f6 0x624694859b00ca 0x282c4af87330ede 0x2cf40b9856e825f) (w 0x1d34864847682c3 0x257c39980651c96 0x12742a9854701b2 0x19659e8507077e)) (q (w 0x282a06cc12f02c1 0x19605a80d900ca 0x12ec37d82e10375 0x3c840558763022e) (w 0x1134000811d0232 0x48c228802b0d7e 0x2cf40328b47000a 0x3a015ca7f0a0e))))))) (q (q (q (q (q (q (w 0xac02640659e0e 0x3fb4013402b805e 0x25c09b861e804f 0x51c0c9819b0b9e) (w 0xf4432980250226 0x9c026409780fe 0x20bc25b402b8056 0x380423385170202)) (q (w 0x2ae283876f1c96 0x28bc3a186910939 0x2ae0558507020e 0xaa06cc137010d) (w 0x232015c76f006e 0xf2c1a1820f0182 0x28fa01bc09f028a 0x5340e5402b8056))) (q (q (w 0x3e407780d708ce 0x2cf4283856f1e62 0x392c25640ef98ce 0x9e07780270c5a) (w 0x16c4af80f51b39 0x141c7f680271b12 0xac0188a5d13e6 0x2ac505802f147e)) (q (w 0x4f42334027947e 0x104013402b81fe 0x1dbc3ae872a804f 0xfe01f802700b7) (w 0xe9472d8ecf0cd9 0x3be1018a1c8157 0x252c462819b0209 0x28040e1843316d6)))) (q (q (q (w 0x1b6c354820301de 0xfc01340f58062 0x142013c04d0082 0x3dd4284810b1c3e) (w 0xfe28f862d0a2e 0x3dd40bd844508cd 0x194c782858d0a2e 0xac17380a880a3)) (q (w 0x45c27080a70376 0x194c002856d028e 0xca401f83d100fe 0x2d404b8027024e) (w 0x2a617f800e812f 0x1fc3298e1f08d2 0x3e6586803107a2 0x3e449d85630a71))) (q (q (w 0x282c3908749004e 0x1dbc04b87490f6e 0x23204bca7f03de 0x51c06082610146) (w 0x33207cc51b079a 0x146c1e6814702aa 0x172401b862c81ff 0xb3c1e8841c806f)) (q (w 0x37c2a54101841e 0x334075834d0686 0x2f42e4810104c2 0x27cc04f814f00ae) (w 0x25e12f809714fe 0x309a066c1930049 0xcd45cf85290e22 0x177206fc203074a))))) (q (q (q (q (w 0x24ec2b0848b031e 0x73c0e980470d1e 0xf3c20f8ec11bb6 0x35dc21b891b0e02) (w 0x23ec6c78e51162e 0x3004458889b108a 0x37c41e883f1542 0x3bc82286b31146)) (q (w 0x164c10185f50c72 0xc41d28a7f14ba 0x21412881f481d7 0x29e82480a70442) (w 0x114023869903e9 0x192022c0311e52 0x147438c85090846 0x395c05340478a2e))) (q (q (w 0x110c78384e10e36 0xc402380051ade 0x3ac032ca690c9a 0x29e194802714fe) (w 0x1d8c0dd82d50971 0x3541ed80f3000a 0x4e428e80c31ffe 0x15c06080e3013e)) (q (w 0x7d4059802d006a 0x27cc04f80b3017a 0x2d453f8a0b014e 0x29e01880970722) (w 0x3ae39d83550c9d 0x7ec1018d6f14d1 0x300408780db066a 0x246c47d81a700fa)))) (q (q (q (w 0x164c2388f41074a 0x310c0a68f048203 0x2cc05e81f5020b 0x4044f9809f00ae) (w 0xc45868b55001e 0x27cc07981388203 0xda467b8ff312be 0x1c84080893b0ac6)) (q (w 0xc40138a5d14fe 0x29e05380971416 0x116018804501f9 0x3ce0188ebf14b5) (w 0x7d2080cebf1271 0x1c740888107817a 0x42e0188f050a2e 0x35dc0e7815917b1))) (q (q (w 0x30a447d808f12ba 0x345460088a306a2 0x2ac06f9045204a 0x299c2fa86390406) (w 0x42c00284a91d7e 0x37e1d28aef0b26 0xab453386390155 0xe4457780df1d7e)) (q (w 0x63c1d280eb01e6 0x1162c980450202 0x1cac02b87610215 0x11475f89f10157) (w 0x29c04b8027016a 0x1140a58a08808b 0x16c0534045814e 0x11602080450e92)))))) (q (q (q (q (q (w 0x57c052811f0fc9 0x246c328895f02c6 0x232c1fc8d7b0b52 0x23d447b8805115e) (w 0x3b24104820711f6 0x164c31b86a9019e 0xe9419486270db6 0x391202dc18f14e6)) (q (w 0x7c85490910846 0x1ac09b8f010376 0x36c02d8a690a5e 0xca403f81170226) (w 0x1eec53c81ef1416 0x24ec3b780450db6 0xc401380b5024e 0x24ec0c78256803f))) (q (q (w 0x7bc00f80e10c7a 0x9c2c98a0b016a 0x1dbc02286db0f76 0x2d40718036803f) (w 0x7c4f9809f01b2 0x185c1158586806f 0x16e01886db0a3e 0x228c3bb870116dd)) (q (w 0x257c4228847157e 0x29a40768e7507da 0x73c0fa802d00b6 0x2cc05e83510182) (w 0x1dbc1c880b500ae 0x6c0f7809f0b26 0xdc01882c31b12 0x7c4f980451416)))) (q (q (q (w 0x1c74618401f804e 0x275c55284771f9e 0x282c7a083a511e6 0x7bc34087210b26) (w 0xb600f8045004e 0x27cc0a785c90271 0x11dc4eb4037805a 0x27cc534809f01da)) (q (w 0x2eb4340876f1416 0xb42c981ef0e42 0x7c0228027006e 0x2954601825e803f) (w 0xb60188aef1402 0xde27c807f08d1 0x95a02dc25f003d 0x1ae31e87270102))) (q (q (w 0x3d421980250025 0x18f40358a030406 0x2d407e802d00b6 0x11436d80270b26) (w 0xb6018801f15de 0x16e01880ab13d1 0xd940ff88050bc1 0x3b2c68780cf11f6)) (q (w 0x44c4a480db0756 0x1364484807d0ca2 0x1414084a909aa 0xb0c0c7810b0aae) (w 0x277c4f689eb1256 0x3f457785930156 0xe44018863d0db6 0xb405a825f00b6))))) (q (q (q (q (w 0x9e00f8045004e 0x1d243dc872b003d 0x1dbc02286db004e 0x120c00fc02f0082) (w 0x29746a5801e804f 0x44a016c03114b6 0x9c0264045895a 0x16e1b48032804f)) (q (w 0x1ae2ba84f700a1 0x257c035805b0169 0x7c3a580791276 0x20601380411416) (w 0x9204bc3510119 0x1045024025833e 0x21413c81f4814b 0x29e018815702a6))) (q (q (w 0xeac4b78fd113e5 0x35544af891b007a 0x7c3d28575054e 0x1502055c0411416) (w 0x3004308804f110e 0x39447d884511c2 0x7c2e58d3d2162 0xb43908733004e)) (q (w 0x1f47fe404f874a 0x1d6404982ab1236 0x3c49d855706d2 0x2c9401186ff1f2e) (w 0x3e2439980411416 0x13c4af801f033e 0x2ac05a872114e6 0x282c01680270102)))) (q (q (q (w 0x24ea011c9f30082 0x1d2c04b895f0066 0x104505801f004a 0x2d4011802d813e) (w 0x8e04080270156 0xce0188107010d 0x1632011c9e10045 0x345c028404f8152)) (q (w 0x2c9402784f700fe 0xc41e884f71f12 0x2060208a0a809f 0x16e4ae805b1271) (w 0x16a043c02314fd 0x9c447874b004a 0x16e00f80870046 0x34c19e815d0119))) (q (q (w 0x324a043c09f15de 0x3ba011c02300b6 0x7a02dc0230d52 0x67c0214093804a) (w 0x27a402d8a548087 0x350433c40978062 0x16e01182c300b6 0x2763e488070139)) (q (w 0x29c054c71d18d5 0x276014809c814f 0x3572054c0a90251 0x9c0118a31027e) (w 0x8c31d80968157 0xc452e8aef14aa 0x139c03d80c8812f 0xaac489809b036a))))))))) (q (q (q (q (q (q (q (w 0x39469c818502c6 0x25541b485a10302 0x1d2c7c48079126a 0x23ec402884f004e) (w 0x295400f888f103e 0x8c1d28a5d15de 0xc44f480970062 0x246c8048a6880f7)) (q (w 0x22ec1a881b50a5e 0x16840c0808d0266 0x1c7408886d70d6a 0x145c5928f7512be) (w 0x24ec1d28f8900f2 0x1b6c74f812713e6 0x7c2ba80270046 0x112c01c861c812f))) (q (q (w 0x1b6c3b7852f0432 0x1f0a01cc06f0046 0x346c30088710052 0x300445184db1b0e) (w 0x23ec47982c712e2 0xe9458988510636 0x1c84399801f0b96 0x17d435480110d02)) (q (w 0x9c0118ef30876 0x1fc2f380368053 0x10dc01489f315fe 0x1ec31380231de6) (w 0x7c2e580971fde 0x35041d489568053 0x8c577874b00f2 0x7c2e58fef004e)))) (q (q (q (w 0x60451889f2806f 0x1e43a5895f1276 0x3fbc03d80270046 0x1be00f85cb012e) (w 0x1bc01b86370051 0xa604b807b0046 0xd443038b891b69 0x1cb404681cf0c6a)) (q (w 0x147438e8111083e 0x7c011857718d6 0x42c4422815a806f 0x3f4021893b12be) (w 0x7c01386db13e6 0xc401180290586 0x15dc0d580a68087 0x19e41a883691276))) (q (q (w 0x172c4f980431fde 0xa4161801f00f6 0x19c4f540438046 0x3fbc01b805b004a) (w 0x172c0218aef1d3e 0x8c014863d003e 0x3a7c044402980f6 0x10e00f85cb1fde)) (q (w 0x1aa4695809d1949 0x1574095405b8046 0x207c18d88f312e2 0x16c15584030732) (w 0x2ac1ae837115b2 0x189c00f85cb06a2 0x1a043908a0b14e6 0x11fc2fa80270022))))) (q (q (q (q (w 0x1ccc0118a5d0c6e 0xc44f980290086 0x2dac295888c8023 0x2c7447088e70656) (w 0x446da875f1dba 0x8c35486370bea 0x1c844f98733004e 0xc4014804314ba)) (q (w 0xd4401c802a8023 0x2a449d801114d2 0x16e00f80291416 0x19e29781c70485) (w 0x1d4422186cd0161 0x2c940338f970bc6 0x2e41fe8213003e 0x257c00b80390056))) (q (q (w 0x238455f8ca115b2 0x44534805b1b6a 0x7c2e580a91276 0x27cc52e80430046) (w 0xc40148a0b004e 0xa4021401184be 0xe60148080802f 0x3f3c4918007164d)) (q (w 0x11fc23c8c99075e 0x80c5d68cb70bea 0x18f439086810d52 0x9c0a880a502d2) (w 0x1ccc00880290c4e 0xc401c8023002e 0xc0048bac800f 0x27a457787af13d6)))) (q (q (q (w 0x4400389f313be 0x8c00f85cb0052 0xf4001c031004e 0x7c2e58fef0aea) (w 0xc0168026800f 0x4612f8009800e 0x35fc4248bb30165 0xcf40fd805706a2)) (q (w 0x27c31d8b7b0732 0x1c00880230586 0x2fd200bc0030036 0xdc0438d410732) (w 0xf8c00887330e92 0x1a0439080030036 0x24577801714aa 0xe01880070046))) (q (q (w 0x2eb42d080930025 0x1c004802702a2 0xc401180030022 0x4602e8008800f) (w 0xc00880071405 0x142001c00915de 0xb9c27d88571c22 0xf4403f81170376)) (q (w 0x2a1c03581270f1a 0xc05a83e314fe 0x1c7c00080e6800f 0x141c7f6873f0776) (w 0x17e41f1804d150e 0x601880030c2e 0x26400282cd1da5 0x40d409d851704c2)))))) (q (q (q (q (q (w 0x23c029871d0146 0x1fc093802b011a 0x1474211817a8013 0x39ca008ce110a2e) (w 0x11cc2718013815e 0x30405682cd0022 0x18b40dd8d0b0012 0x147c1f1807f022e)) (q (w 0x2a1c55d81270002 0xc405a80070db6 0x44456440018006 0x1fc0898f01026e) (w 0x3a2000c001000f 0x1d94002800f0b72 0x1650c878d0196 0x28fc03f8e4b0089))) (q (q (w 0x127404a85108013 0x139200bc4670a2e 0x35a00dc68d06ce 0x1634235814d088a) (w 0x2c3400784e100a2 0xf445aa85b100fe 0x647e68c3e803f 0x231472485fd16d6)) (q (w 0xb1c26c84a9118e 0x3c31b86812006 0x7c5868b5514fe 0x5f40d385951236) (w 0x33408b802f12be 0x7bc2fa86270bde 0x27cc53980090002 0x164229401980fe)))) (q (q (q (w 0x13ec5b8800b0b1a 0x147c01f83d105ce 0x1fc08b81bb0226 0x13545c7400b800e) (w 0x225c0af84d10bba 0x18dc2fe401f9002 0x34d415982bf003e 0x158c2ca800b14fe)) (q (w 0x189c30b83e30b96 0x29cc004874903de 0x400c893b06d2 0x44c06d811702fa) (w 0x1c4af83a300fe 0x211c629400993e6 0x29fc48d86370bfa 0x24017804f036a))) (q (q (w 0x45c4af817d0746 0x27cc3a481ef000e 0x6449d836900fe 0x37e44b640018002) (w 0x1724084400986d2 0x41f1809f01b2 0x35bc2b785168003 0x5b428580550476)) (q (w 0x3e72005c00301fe 0x2a1a00cc00f07ba 0x29a40018a3f04b2 0x17c453440238002) (w 0x8c5438a3f0002 0x2fc20d40238006 0x3e45b88c21018a 0x1454023862d018e))))) (q (q (q (q (w 0x2a1c003800b00fe 0x453483e30006 0x2e01185cb0a3e 0x1b242218e551c5d) (w 0x2d5458687bd001e 0xacc00f4027824e 0x1d5469a8aa5057e 0x2a1434083690ac6)) (q (w 0x24ec0dd90a90022 0xe8c2ca8189004e 0x1fc4af811701ca 0x189c1f180070a5e) (w 0x27cc5438a5d14e6 0x8c2e5800114d2 0xc4001800b14fe 0x1fc5928018800f))) (q (q (w 0x45348f890a5e 0x4f2003c007149e 0x4ec2e48077052e 0x85c1a0833d0d3e) (w 0x1c04f8a8714d2 0x612f80030002 0x23a003c041141d 0x17f477a8351039e)) (q (w 0x202005c6811146 0x2a0a000c25f0002 0x29fa00cc00315ba 0x39ca00fc0e10f1a) (w 0x1f400884e102d6 0x21f448d81630136 0x20fc15582c11006 0x30ac07285951cb6)))) (q (q (q (w 0x28640c7895f0746 0x282c49d80cb000a 0x1041018a3f14fe 0x405a8597005e) (w 0x140328a7e800b 0x400c80b5003e 0x1600c803b13e6 0x23fa00fc649147d)) (q (w 0x1c403e84670092 0x4d4768903b021e 0x9e03187ca8047 0x8c411b8b4103b2) (w 0x1a445988131802 0x93c45e86b90b8a 0x1bfc2ab8ab51cbe 0xe841d1895f0326))) (q (q (w 0x80c31c8c61022a 0xc00082c114e6 0x64c02480608053 0xae06d80e512be) (w 0x4a014c1910051 0x7d4096826105c2 0x12c045810f1a16 0xa448d81a700fa)) (q (w 0x387c00784a90056 0xe440408b0d16aa 0x40f7801f0c92 0x1c6c01940138062) (w 0x2d540078d8d1e0e 0x40098a69161a 0x17e400b401394fe 0x342838e031c96))))))) (q (q (q (q (q (q (w 0x643a48a7f147e 0x3c403a400d8062 0x1cf200bcf350b9e 0x7e000839900be) (w 0x41d081fd00e5 0x1fec2c886608053 0x1a2c6df87530e6a 0x21346978aa51136)) (q (w 0x1c847ad82c1108e 0x158c0c78ab506d2 0x394004402d8002 0x257a004c18f0746) (w 0xb448d8009002e 0x20453f893b0052 0x1c843a4839114e6 0x3428f802f03de))) (q (q (w 0xbc00c80050026 0xe8c098400d93e6 0x34468a40138002 0x33c41d181891cb6) (w 0x5e00080cd12ba 0xa4004802d1955 0x1c8453780171272 0x28f44f8803114b6)) (q (w 0x28245268a670b2e 0x3457782931c56 0x1600c8391000a 0x18a403a80d51dd5) (w 0x42d41ed81bb08d6 0x3c145658509029a 0x28f419e8ac91886 0x3dc07d81250d3e)))) (q (q (q (w 0x42401980bd006a 0x10405d80570166 0x6ea004c001013e 0x284061810500ea) (w 0x2f407b869f14fe 0x2ec02b81090066 0x2428f809f0082 0x260008019000a)) (q (w 0x15c0a481050065 0x245778fb1001b 0x400c8005013e 0xf7414c8b80800b) (w 0x260d58f89164a 0x115437d82470999 0x2ac41ec85190d4a 0x2cfc1a786c31282))) (q (q (w 0xf740208799002a 0x3e24592800f0b5e 0x5633b80310002 0x250400a864d0291) (w 0x3c1ef8a7f0cee 0x147c48009164a 0x1601880010032 0x2ca00ac121065d)) (q (w 0x1a00bc003016e 0x1d8473c40078006 0x1b6c085808f0e56 0x400180b7000a) (w 0x6600183e3150e 0x106a014c5870b9d 0x173c2e08acb0122 0x4a011c0230ade))))) (q (q (q (q (w 0x8401340138312 0x3f645a0826f046e 0xb0c4278c01103a 0x79a010c0010406) (w 0x1a145cb8e5b0736 0x3f347d985250a52 0x227c45988cf1b22 0x63c2fa82c30042)) (q (w 0xa479a40278002 0x9c48d402980fa 0x257c37a893b0052 0x1b6c534822b0026) (w 0x29745398d890586 0xc400080110952 0x10fc20f8dfc804f 0x1c3c38c85310a32))) (q (q (w 0x27ec6c386330e1a 0x228c0fd82011f5a 0x211c6308aa110ea 0x16547a783a3108a) (w 0x430b818901ca 0x162c432801e806b 0x1dac2ab8b970a4e 0x226c7d9867f0d06)) (q (w 0x212c4268aa11196 0x3041cc8ffb108a 0xf5c48d87891276 0x257c69085c10dea) (w 0x9c22186c9006a 0xb0c39f80110952 0x452e8a731b12 0xbdc19940118062)))) (q (q (q (w 0xd440158c01010a 0x3ecc036893b119e 0x246c26c8191005a 0x257c35681cf0052) (w 0x80c00988c90da6 0x1b6c534822b0bea 0x1c845398d890586 0xc40008a5d0d02)) (q (w 0x372c7ea8416803f 0x6c63088cb03fa 0x3d3c1d181151096 0x1a04161818901ca) (w 0x337a00dc0010006 0x155c011878109b2 0x3c7dc86ff0d92 0xb0c5868b550326))) (q (q (w 0xf8c36d87bd1b12 0x257c52e86810e42 0x2fe2011c0010062 0x8c49d8563031e) (w 0x1a0400f86170036 0x362452e8011016a 0xc4000804d005e 0x7645a080148023)) (q (w 0x1b4c17b883903a6 0x1c84340810d0016 0x80c009895912aa 0x4e01880010586) (w 0x4c4ab801b14a9 0x45400e40138062 0x2e5c293858b0b22 0x1a1c344889f119e)))))) (q (q (q (q (q (w 0x24d44898bf90042 0xc400090c114ae 0x231c7d988fc802b 0x1c84340800b17f2) (w 0x5600090c1002a 0x245449b86811a5d 0x1944066801514aa 0x42c05a85570026)) (q (w 0x1cac396878b0c6a 0xb0c36d801115de 0x4018802f009a 0x5f469f905c8023) (w 0x119c4848edb0106 0x2544638ac91f66 0x1a04086800b0e3a 0x27ac05a85570e42))) (q (q (w 0x18f45778fb10216 0x189c00889e913e6 0xc40008597005e 0x2952008c019000a) (w 0x362431e863b15de 0x1a8a009c0310002 0x238c36b80dd0b0e 0x1cfc13281030456)) (q (w 0xc42fc809f1f62 0x27c00640158002 0x1b6c00a800d8002 0x15240e8841a802b) (w 0x414565869f0182 0xcc05e8cbf1bd2 0x50c02b811b0b2e 0x5c00a80b30176)))) (q (q (q (w 0xf8c0028011013e 0x211c0ad40118002 0x1c84005893f12c6 0x2d4536874b004a) (w 0x27dc543860915de 0x4c36d8a61002e 0xc400180050586 0x2aec05a40158002)) (q (w 0xa45ff40178062 0x5042fe895f108e 0x24ec11589f306d2 0xf7c004800d14ba) (w 0x1d2424180130db6 0x5c01880010c2e 0x44241804d002a 0x257a00cc0050db6))) (q (q (w 0x33240c0891b1a42 0xda42fe88471afe 0x297449d8a69001e 0x3e241ef8b250012) (w 0x6401880010026 0x1436d8015002e 0x3e04080098022 0x36c2a38c0b066d)) (q (w 0x117c0418113093a 0x3ecc28c86a71216 0x1c5c38e80950b8a 0x20e445688c705ee) (w 0x1a042ab800b021a 0x3ec457b810b0e42 0x2804009872d0e56 0x80c00289ff141e))))) (q (q (w 0x240078aef1406 0x277c01880030002 0x2bbc00640018012 0x283c000800f1f62) (w 0x283c1ef80030012 0x6001800f0012 0x2001c009000d 0x1800f1d66)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h28 h44 h59 h60 h64 h74 h76 h92 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z944,Z4071,Z944,Z944⟩,Z1652,Z2563⟩,⟨⟨Z262,Z3726,Z262,Z262⟩,⟨(R u85 Z1112 85),Z4163,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1901 101),Z2764⟩,⟨⟨Z554,Z3898,Z554,Z554⟩,(R u57 Z1251 57),Z2064,(R u57 Z2915 57)⟩,⟨⟨Z780,Z3999,Z780,Z780⟩,Z1538,(R u106 Z2373 106),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z4093,Z983,Z983⟩,(R (R Z1734 u36 36) u42 42),Z2617⟩,⟨⟨Z309,Z3775,Z309,Z309⟩,(R u85 Z1168 85),(R u101 Z1939 101),Z2802⟩,⟨⟨(R Z643 u5 5),Z3940,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u44 Z2172 44),(R u57 Z2951 57)⟩,⟨⟨Z811,Z4015,Z811,Z811⟩,Z1558,Z2401,Z3302⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u92 92),Z4131,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u100 Z1796 100),(R (R Z2672 u36 36) u60 60)⟩,⟨⟨Z400,Z3823,Z400,Z400⟩,Z1199,(R u101 Z1995 101),Z2839⟩,⟨⟨Z688,Z3961,Z688,Z688⟩,(R (R Z1391 u92 92) u123 123),(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u60 60),(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4033,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1585,Z2428,Z3318⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4147,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R (R u100 Z1865 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨Z529,Z3873,Z529,Z529⟩,Z1224,(R u100 Z2043 100),Z2875⟩,⟨⟨Z748,Z3979,Z748,Z748⟩,Z1512,Z2344,Z3200⟩,⟨⟨Z906,Z4051,Z906,Z906⟩,Z1605,Z2471,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z956,Z4075,Z956,Z956⟩,Z1656,Z2579⟩,⟨⟨Z285,Z3732,Z285,Z285⟩,⟨(R u21 Z1131 21),Z4167,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1907 37),Z2768⟩,⟨⟨Z558,Z3902,Z558,Z558⟩,(R u121 Z1274 121),(R u121 (R u106 Z2096 106) 121),(R u57 Z2925 57)⟩,⟨⟨Z787,Z4003,Z787,Z787⟩,Z1542,Z2382,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R Z4098 u60 60),Z988,Z988⟩,(R u106 (R u100 Z1752 100) 106),Z2630⟩,⟨⟨Z333,Z3783,Z333,Z333⟩,Z1180,Z1958,Z2811⟩,⟨⟨Z648,Z3944,Z648,Z648⟩,Z1341,(R u44 Z2179 44),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z815 76),Z4019,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1562,Z2413,Z3306⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1041 u92 92),Z4135,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u100 Z1800 100),Z2677⟩,⟨⟨Z404,Z3828,Z404,Z404⟩,Z1203,(R u101 Z1999 101),Z2849⟩,⟨⟨Z695,Z3965,Z695,Z695⟩,(R u21 Z1462 21),(R u101 Z2307 101),Z3158⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4037,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1589,Z2433,Z3323⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3665,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u21 Z1080 21),(R Z4151 u60 60),(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R (R u100 Z1869 100) u108 108),(R u100 Z2693 100)⟩,⟨⟨(R Z534 u12 12),Z3877,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1228,Z2047,(R Z2884 u64 64)⟩,⟨⟨Z756,Z3983,Z756,Z756⟩,Z1516,Z2358,(R Z3207 u122 122)⟩,⟨⟨Z923,Z4057,Z923,Z923⟩,(R (R Z1628 u28 28) u64 64),(R Z2482 u108 108),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z4083,Z968,Z968⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122)⟩,⟨⟨Z290,Z3739,Z290,Z290⟩,(R u21 Z1144 21),(R u37 Z1911 37),Z2790⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z3909,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,Z1294,(R u121 Z2109 121),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z797,Z4007,Z797,Z797⟩,Z1546,Z2387,Z3294⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1011 u28 28),Z4102,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u106 Z1756 106),(R Z2645 u123 123)⟩,⟨⟨Z346,Z3789,Z346,Z346⟩,Z1189,(R u37 Z1969 37),Z2815⟩,⟨⟨(R Z669 u69 69),Z3951,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1364 u28 28) u59 59),(R Z2196 u59 59),Z3105⟩,⟨⟨Z819,Z4025,Z819,Z819⟩,Z1569,Z2417,Z3310⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1060 85),Z4139,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1811,(R u100 Z2681 100)⟩,⟨⟨(R u65 Z446 65),Z3833,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,Z2019,Z2853⟩,⟨⟨(R Z719 u74 74),Z3971,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1500,(R u101 Z2317 101),(R Z3180 u64 64)⟩,⟨⟨Z894,Z4043,Z894,Z894⟩,Z1596,Z2439,Z3331⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3690,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u85 Z1104 85),Z4155,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z543 76),Z3881,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1232,Z2051,Z2902⟩,⟨⟨Z771,Z3987,Z771,Z771⟩,Z1520,Z2365,Z3226⟩,⟨⟨Z929,Z4061,Z929,Z929⟩,(R (R Z1632 u28 28) u64 64),(R Z2486 u108 108),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4087,Z972,Z972⟩,(R u101 (R u65 Z1698 65) 101),Z2604⟩,⟨⟨(R Z298 u69 69),Z3761,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1933 101),Z2794⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,(R Z1312 u28 28),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z807,(R Z4011 u60 60),Z807,Z807⟩,Z1553,Z2391,Z3298⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨(R Z1015 u28 28),Z4127,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1782,Z2651⟩,⟨⟨Z366,Z3810,Z366,Z366⟩,Z1194,(R u101 Z1985 101),Z2830⟩,⟨⟨Z678,Z3957,Z678,Z678⟩,Z1378,(R (R Z2220 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z823,Z4029,Z823,Z823⟩,Z1580,Z2424,Z3314⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1065 85),Z4143,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u100 Z1850 100),(R u100 Z2685 100)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3854,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1220,Z2031,Z2858⟩,⟨⟨Z724,Z3975,Z724,Z724⟩,Z1506,Z2332,(R Z3184 u64 64)⟩,⟨⟨Z899,(R Z4047 u60 60),Z899,Z899⟩,Z1600,(R u44 Z2448 44),Z3341⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3719,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u85 Z1108 85),Z4159,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z547 76),Z3885,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u57 Z1239 57),(R u100 Z2055 100),Z2908⟩,⟨⟨Z775,Z3991,Z775,Z775⟩,Z1532,Z2369,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z934,Z4065,Z934,Z934⟩,Z1642,Z2537,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,Z4072,Z945,Z945⟩,(R Z1653 u92 92),Z2564⟩,⟨⟨(R Z270 u5 5),Z3727,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1128,Z4164,Z1128,Z1128⟩,(R u101 (R Z1904 u69 69) 101),Z2765⟩,⟨⟨Z555,Z3899,Z555,Z555⟩,(R u121 Z1265 121),(R u57 Z2076 57),(R u57 Z2918 57)⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,Z1539,(R u106 Z2374 106),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,Z4095,Z984,Z984⟩,(R u106 (R u100 Z1749 100) 106),(R Z2618 u59 59)⟩,⟨⟨Z318,Z3776,Z318,Z318⟩,(R u85 Z1169 85),(R u101 Z1940 101),Z2803⟩,⟨⟨(R Z644 u5 5),Z3941,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u44 Z2174 44),(R u57 Z2953 57)⟩,⟨⟨Z812,Z4016,Z812,Z812⟩,Z1559,Z2409,Z3303⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u92 92),Z4132,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u100 Z1797 100),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨Z401,Z3825,Z401,Z401⟩,Z1200,(R u101 Z1996 101),Z2840⟩,⟨⟨Z689,Z3962,Z689,Z689⟩,(R (R Z1392 u92 92) u123 123),Z2276,(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4034,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1586,Z2430,Z3319⟩⟩,⟨⟨⟨Z147,Z3651,Z147,Z147⟩,⟨Z1076,Z4148,Z1076,Z1076⟩,(R (R u100 Z1866 100) u108 108),(R u100 Z2690 100)⟩,⟨⟨Z530,Z3874,Z530,Z530⟩,Z1225,(R u100 Z2044 100),(R Z2880 u64 64)⟩,⟨⟨Z749,Z3980,Z749,Z749⟩,Z1513,Z2345,Z3204⟩,⟨⟨Z920,Z4052,Z920,Z920⟩,Z1606,Z2475,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z957,(R Z4076 u60 60),Z957,Z957⟩,(R Z1657 u92 92),Z2580⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,(R u21 Z1133 21),(R u37 Z1908 37),Z2770⟩,⟨⟨Z564,Z3903,Z564,Z564⟩,(R u121 Z1277 121),(R u121 (R u106 Z2100 106) 121),(R u57 Z2926 57)⟩,⟨⟨Z791,Z4004,Z791,Z791⟩,Z1543,Z2383,Z3291⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z4099,Z989,Z989⟩,(R u106 (R u100 Z1753 100) 106),(R Z2641 u123 123)⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,Z1182,(R u37 Z1959 37),Z2812⟩,⟨⟨Z651,Z3945,Z651,Z651⟩,Z1352,Z2181,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z816 76),Z4020,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1563,Z2414,Z3307⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1044 21),Z4136,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1801 100),Z2678⟩,⟨⟨Z405,Z3829,Z405,Z405⟩,Z1213,(R u101 Z2000 101),Z2850⟩,⟨⟨Z712,Z3966,Z712,Z712⟩,(R u85 Z1475 85),(R u101 Z2310 101),Z3167⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4040,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1591,Z2435,Z3325⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3668,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1083 21),Z4152,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R (R u100 Z1870 100) u108 108),Z2695⟩,⟨⟨(R u76 Z539 76),Z3878,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1229,(R u100 Z2048 100),(R Z2885 u64 64)⟩,⟨⟨Z760,Z3984,Z760,Z760⟩,Z1517,Z2359,(R Z3209 u122 122)⟩,⟨⟨Z924,Z4058,Z924,Z924⟩,(R (R Z1629 u28 28) u64 64),(R Z2483 u108 108),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z4084,Z969,Z969⟩,(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122)⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,(R u21 Z1145 21),(R u37 Z1913 37),Z2791⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z3910,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,(R Z1309 u28 28),(R u106 Z2148 106),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z804 76),Z4008,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1548,Z2388,Z3295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1012,Z4124,Z1012,Z1012⟩,Z1757,(R Z2646 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3792,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1191,(R u37 Z1970 37),Z2823⟩,⟨⟨(R Z670 u69 69),Z3952,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2211,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z820 76),Z4026,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1571,Z2418,Z3311⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1061 85),Z4140,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1817,Z2682⟩,⟨⟨(R Z455 u74 74),Z3835,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1217,Z2020,Z2854⟩,⟨⟨(R Z720 u74 74),Z3972,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1501,(R u101 Z2320 101),(R Z3181 u64 64)⟩,⟨⟨Z896,Z4044,Z896,Z896⟩,Z1597,(R u44 Z2440 44),Z3333⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3696,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1105 85),(R Z4156 u60 60),(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z544 76),Z3882,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1233,Z2052,Z2903⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,Z1527,(R u106 Z2366 106),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z930,(R Z4062 u60 60),Z930,Z930⟩,Z1634,(R Z2487 u108 108),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,Z4088,Z979,Z979⟩,(R u101 (R u65 Z1703 65) 101),Z2610⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,(R u85 Z1159 85),(R u101 Z1934 101),Z2795⟩,⟨⟨Z619,(R Z3915 u60 60),Z619,Z619⟩,(R Z1314 u28 28),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z808 76),(R Z4012 u60 60),(R u76 Z808 76),(R u76 Z808 76)⟩,Z1554,Z2392,Z3299⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z4128,Z1018,Z1018⟩,Z1785,Z2654⟩,⟨⟨Z377,Z3818,Z377,Z377⟩,Z1195,(R u101 Z1986 101),Z2832⟩,⟨⟨Z681,(R Z3958 u60 60),Z681,Z681⟩,Z1384,(R (R Z2221 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z827,Z4030,Z827,Z827⟩,Z1582,Z2425,Z3315⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1066 85),Z4144,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u100 Z1854 100),Z2686⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,Z1221,(R Z2033 u36 36),Z2859⟩,⟨⟨Z736,Z3976,Z736,Z736⟩,Z1507,Z2333,Z3187⟩,⟨⟨Z901,Z4048,Z901,Z901⟩,Z1602,(R u44 Z2453 44),Z3351⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3721,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u85 Z1109 85),Z4160,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z548 76),Z3886,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u57 Z1242 57),(R u100 Z2056 100),Z2909⟩,⟨⟨Z776,Z3992,Z776,Z776⟩,Z1533,Z2370,(R Z3237 u59 59)⟩,⟨⟨Z936,Z4066,Z936,Z936⟩,Z1646,Z2541,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z946,Z4073,Z946,Z946⟩,(R Z1654 u92 92),Z2565⟩,⟨⟨(R Z272 u5 5),Z3729,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1129,(R Z4165 u60 60),Z1129,Z1129⟩,Z1905,Z2766⟩,⟨⟨Z556,Z3900,Z556,Z556⟩,(R u121 Z1268 121),(R u57 Z2083 57),(R u57 Z2923 57)⟩,⟨⟨Z785,Z4001,Z785,Z785⟩,Z1540,Z2375,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z4096,Z985,Z985⟩,(R u100 Z1750 100),(R Z2619 u59 59)⟩,⟨⟨(R Z323 u5 5),Z3778,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1941 101),Z2804⟩,⟨⟨Z645,Z3942,Z645,Z645⟩,(R (R Z1339 u74 74) u122 122),(R u44 Z2175 44),(R u57 Z2955 57)⟩,⟨⟨Z813,Z4017,Z813,Z813⟩,Z1560,Z2411,Z3304⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1039 u92 92),Z4133,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u100 Z1798 100),Z2675⟩,⟨⟨Z402,Z3826,Z402,Z402⟩,Z1201,(R u101 Z1997 101),Z2841⟩,⟨⟨Z690,Z3963,Z690,Z690⟩,(R Z1393 u123 123),Z2299,(R u121 Z3143 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4035,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1587,Z2431,Z3321⟩⟩,⟨⟨⟨Z153,Z3661,Z153,Z153⟩,⟨(R u21 Z1077 21),Z4149,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u100 Z1867 100),Z2691⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,Z1226,Z2045,(R Z2881 u64 64)⟩,⟨⟨Z751,Z3981,Z751,Z751⟩,Z1514,Z2349,(R Z3205 u122 122)⟩,⟨⟨Z921,Z4055,Z921,Z921⟩,Z1608,Z2477,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4077,Z962,Z962⟩,(R Z1658 u92 92),Z2583⟩,⟨⟨Z288,Z3735,Z288,Z288⟩,(R u21 Z1140 21),(R u37 Z1909 37),Z2771⟩,⟨⟨(R u76 Z596 76),Z3905,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1288,(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,Z1544,Z2385,Z3292⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z4100,Z990,Z990⟩,(R u100 Z1754 100),(R Z2642 u123 123)⟩,⟨⟨Z335,Z3786,Z335,Z335⟩,Z1187,(R u37 Z1960 37),Z2813⟩,⟨⟨Z657,Z3946,Z657,Z657⟩,(R Z1362 u28 28),Z2185,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z817,Z4021,Z817,Z817⟩,Z1565,Z2415,Z3308⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1045 21),Z4137,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1808,(R u100 Z2679 100)⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,Z2009,Z2851⟩,⟨⟨Z713,Z3967,Z713,Z713⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3178⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4041,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1592,(R u44 Z2436 44),Z3327⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3670,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u21 Z1085 21),Z4153,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1875 37),Z2700⟩,⟨⟨(R u76 Z541 76),Z3879,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1230,(R u100 Z2049 100),Z2889⟩,⟨⟨Z762,Z3985,Z762,Z762⟩,Z1518,(R u106 Z2361 106),(R Z3210 u122 122)⟩,⟨⟨Z927,Z4059,Z927,Z927⟩,(R Z1630 u64 64),(R Z2484 u108 108),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3509,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z4085,Z970,Z970⟩,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122)⟩,⟨⟨(R Z295 u69 69),Z3758,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1156 85),(R u37 Z1915 37),Z2792⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3911,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R Z1310 u28 28),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨Z805,Z4009,Z805,Z805⟩,Z1550,Z2389,Z3296⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1013 u28 28),Z4125,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u106 Z1758 106),Z2647⟩,⟨⟨(R Z352 u69 69),Z3793,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1192,(R u37 Z1972 37),Z2824⟩,⟨⟨Z671,Z3953,Z671,Z671⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2217 u108 108) u123 123),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z821 76),Z4027,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1572,Z2420,Z3312⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1062 85),Z4141,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u100 Z1847 100),(R u100 Z2683 100)⟩,⟨⟨Z465,Z3837,Z465,Z465⟩,Z1218,Z2025,Z2855⟩,⟨⟨(R Z722 u74 74),Z3973,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1503,Z2325,(R Z3182 u64 64)⟩,⟨⟨Z897,Z4045,Z897,Z897⟩,Z1598,(R u44 Z2442 44),Z3337⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3716,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1106 85),(R Z4157 u60 60),(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z545 76),Z3883,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1234,Z2053,Z2906⟩,⟨⟨Z773,Z3989,Z773,Z773⟩,Z1529,(R u106 Z2367 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z932,Z4063,Z932,Z932⟩,Z1635,(R u57 Z2490 57),Z3441⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z980,Z4089,Z980,Z980⟩,(R u101 (R u65 Z1704 65) 101),(R Z2615 u59 59)⟩,⟨⟨Z305,Z3763,Z305,Z305⟩,(R u85 Z1166 85),(R u101 Z1936 101),Z2796⟩,⟨⟨Z621,Z3916,Z621,Z621⟩,Z1319,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z809 76),Z4013,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1556,Z2394,Z3300⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,Z4129,Z1027,Z1027⟩,(R Z1787 u36 36),Z2660⟩,⟨⟨Z379,Z3820,Z379,Z379⟩,Z1196,(R u101 Z1987 101),Z2837⟩,⟨⟨Z684,Z3959,Z684,Z684⟩,(R (R Z1389 u92 92) u123 123),(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u60 60),(R u57 Z3124 57)⟩,⟨⟨Z830,(R Z4031 u60 60),Z830,Z830⟩,Z1583,Z2426,Z3316⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1068 85),(R Z4145 u60 60),(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u100 Z1856 100),(R u100 Z2687 100)⟩,⟨⟨Z524,Z3866,Z524,Z524⟩,Z1222,(R Z2034 u36 36),Z2863⟩,⟨⟨Z746,Z3977,Z746,Z746⟩,Z1510,Z2339,Z3188⟩,⟨⟨Z903,Z4049,Z903,Z903⟩,Z1603,(R Z2459 u64 64),Z3352⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3722,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u85 Z1110 85),Z4161,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z550,Z3896,Z550,Z550⟩,(R u57 Z1245 57),Z2057,Z2910⟩,⟨⟨Z777,Z3997,Z777,Z777⟩,Z1536,Z2371,Z3240⟩,⟨⟨Z941,Z4069,Z941,Z941⟩,Z1647,Z2560,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z4074,Z954,Z954⟩,(R Z1655 u92 92),Z2567⟩,⟨⟨Z284,Z3730,Z284,Z284⟩,⟨(R u21 Z1130 21),(R Z4166 u60 60),(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1906 37),Z2767⟩,⟨⟨Z557,Z3901,Z557,Z557⟩,(R u121 Z1271 121),(R u121 (R u106 Z2093 106) 121),(R u57 Z2924 57)⟩,⟨⟨Z786,Z4002,Z786,Z786⟩,Z1541,Z2379,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z4097 u60 60),Z986,Z986⟩,(R u100 Z1751 100),(R Z2620 u59 59)⟩,⟨⟨Z331,Z3780,Z331,Z331⟩,(R u85 Z1171 85),Z1957,Z2806⟩,⟨⟨Z647,Z3943,Z647,Z647⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u44 Z2177 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z814 76),Z4018,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1561,Z2412,Z3305⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1040 u92 92),Z4134,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u100 Z1799 100),(R u100 Z2676 100)⟩,⟨⟨Z403,Z3827,Z403,Z403⟩,Z1202,(R u101 Z1998 101),Z2842⟩,⟨⟨Z694,Z3964,Z694,Z694⟩,(R u21 Z1449 21),(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4036,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1588,Z2432,Z3322⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3663,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u21 Z1078 21),Z4150,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R (R u100 Z1868 100) u108 108),(R u100 Z2692 100)⟩,⟨⟨Z532,Z3876,Z532,Z532⟩,Z1227,Z2046,(R Z2883 u64 64)⟩,⟨⟨Z755,Z3982,Z755,Z755⟩,Z1515,(R u106 Z2356 106),(R Z3206 u122 122)⟩,⟨⟨Z922,Z4056,Z922,Z922⟩,(R Z1627 u28 28),Z2481,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z4078,Z967,Z967⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z289,Z3737,Z289,Z289⟩,(R u21 Z1142 21),(R u37 Z1910 37),Z2777⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3908,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,Z1293,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨Z793,Z4006,Z793,Z793⟩,Z1545,Z2386,Z3293⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1010 u28 28),Z4101,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u106 Z1755 106),(R Z2644 u123 123)⟩,⟨⟨Z336,Z3787,Z336,Z336⟩,Z1188,(R u37 Z1961 37),Z2814⟩,⟨⟨(R Z668 u69 69),Z3948,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1363 u28 28) u59 59),Z2188,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z818,Z4024,Z818,Z818⟩,Z1566,Z2416,Z3309⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4138 u60 60),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1809,Z2680⟩,⟨⟨(R u1 Z411 1),Z3832,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2011,Z2852⟩,⟨⟨(R Z718 u74 74),Z3968,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1496,(R u101 Z2313 101),(R Z3179 u64 64)⟩,⟨⟨Z883,Z4042,Z883,Z883⟩,Z1595,Z2437,Z3328⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3689,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u85 Z1103 85),Z4154,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z542 76),Z3880,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1231,(R u100 Z2050 100),Z2896⟩,⟨⟨Z768,Z3986,Z768,Z768⟩,Z1519,(R u106 Z2362 106),Z3211⟩,⟨⟨Z928,Z4060,Z928,Z928⟩,(R (R Z1631 u28 28) u64 64),Z2485,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4086,Z971,Z971⟩,(R u101 (R u65 Z1692 65) 101),Z2594⟩,⟨⟨(R Z297 u69 69),Z3759,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1932 101),Z2793⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z3913,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R Z1311 u28 28),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z806,Z4010,Z806,Z806⟩,Z1551,Z2390,Z3297⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3572,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1014 u28 28),Z4126,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1765,Z2648⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,Z1193,(R u37 Z1974 37),Z2829⟩,⟨⟨Z677,Z3954,Z677,Z677⟩,(R Z1367 u59 59),(R (R Z2219 u108 108) u123 123),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z822 76),Z4028,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1573,Z2421,Z3313⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1064 85),Z4142,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u100 Z1848 100),Z2684⟩,⟨⟨Z476,Z3841,Z476,Z476⟩,Z1219,Z2026,Z2856⟩,⟨⟨(R Z723 u74 74),Z3974,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1504,Z2329,Z3183⟩,⟨⟨Z898,Z4046,Z898,Z898⟩,Z1599,(R u44 Z2446 44),Z3339⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3718,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1107 85),Z4158,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z546 76),Z3884,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1235,(R u100 Z2054 100),Z2907⟩,⟨⟨Z774,Z3990,Z774,Z774⟩,Z1530,(R u106 Z2368 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z933,Z4064,Z933,Z933⟩,Z1640,(R u121 Z2516 121),Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z4092,Z982,Z982⟩,Z1712,(R Z2616 u59 59)⟩,⟨⟨Z308,Z3764,Z308,Z308⟩,(R u85 Z1167 85),(R u101 Z1937 101),Z2797⟩,⟨⟨Z622,Z3917,Z622,Z622⟩,(R (R Z1336 u92 92) u122 122),Z2170,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u76 Z810 76),Z4014,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1557,Z2399,Z3301⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,(R Z4130 u60 60),Z1031,Z1031⟩,(R Z1788 u36 36),(R (R Z2668 u36 36) u60 60)⟩,⟨⟨Z382,Z3821,Z382,Z382⟩,Z1197,(R u101 Z1988 101),Z2838⟩,⟨⟨Z687,Z3960,Z687,Z687⟩,(R (R Z1390 u92 92) u123 123),(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u60 60),(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4032,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1584,Z2427,Z3317⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨(R u85 Z1069 85),Z4146,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u100 Z1860 100),Z2688⟩,⟨⟨Z528,Z3868,Z528,Z528⟩,Z1223,(R u100 Z2042 100),Z2869⟩,⟨⟨Z747,(R Z3978 u60 60),Z747,Z747⟩,Z1511,Z2343,Z3198⟩,⟨⟨Z904,Z4050,Z904,Z904⟩,Z1604,Z2464,Z3359⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3725,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u85 Z1111 85),(R Z4162 u60 60),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1898 101),Z2753⟩,⟨⟨Z551,Z3897,Z551,Z551⟩,(R u57 Z1248 57),Z2061,Z2911⟩,⟨⟨Z779,Z3998,Z779,Z779⟩,Z1537,(R u106 Z2372 106),Z3247⟩,⟨⟨Z943,Z4070,Z943,Z943⟩,Z1648,Z2562,Z3460⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
