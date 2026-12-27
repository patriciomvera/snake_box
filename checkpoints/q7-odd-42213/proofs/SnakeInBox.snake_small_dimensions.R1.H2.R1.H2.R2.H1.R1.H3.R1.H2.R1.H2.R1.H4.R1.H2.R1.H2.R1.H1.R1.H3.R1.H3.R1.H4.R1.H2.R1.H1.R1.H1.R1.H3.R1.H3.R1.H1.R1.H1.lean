import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (lf 123705863954589) (lf 55530505183301) (lf 1062975421309026468)) (node (node (lf 110511187370119) (lf 3473789) (lf 110511187370119) (lf 110511187370119)) (lf 1384489) (lf 1925339) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 12080021539) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 1728595) (lf 8389615675)) (node (node (lf 828746454143238280) (lf 16644595832) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614280873) (lf 16980353243) (lf 3244315))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (lf 303139) (lf 56630687948871) (lf 1908841)) (node (node (lf 9887797121270329483268) (lf 136349106503696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034107016) (lf 13758931085) (lf 7584211053)) (node (node (lf 6641530511650192507012) (lf 13087604776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 14765555860) (lf 139105000063164)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 12550824091) (lf 53332690001951) (lf 3457321))) (node (node (node (lf 2617434119) (lf 3506535) (lf 2617434119) (lf 2617434119)) (lf 125905692598437) (lf 48933166964805) (lf 57731139051561)) (node (node (lf 113810124955783) (lf 15771828248) (lf 113810124955783) (lf 113810124955783)) (lf 4094009381) (lf 16040730831) (lf 811091)) (node (node (lf 87421443301523) (lf 125356405981236) (lf 87421443301523) (lf 87421443301523)) (lf 11363716799950764670996) (lf 999917328870719638) (lf 3195139)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685058221) (lf 14967038111) (lf 3473717))) (node (node (node (lf 22541666164743) (lf 3391859) (lf 22541666164743) (lf 22541666164743)) (lf 56628540137479) (lf 8560226109437932765320) (lf 1117020816129425576)) (node (node (lf 5570207763) (lf 136349911810076) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 62128917192777) (lf 7852564533)) (node (node (lf 7896026205551489900690) (lf 136351656640566) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 828762948696850582) (lf 104576584825608357357961242) (lf 3244301)) (node (lf 122606352326807) (lf 12685025441) (lf 1053968771944571074) (lf 3195205)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244369) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954577) (lf 13758963909) (lf 108203214782563847118798918)) (node (node (lf 92919001325701) (lf 83572547584016) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 7315529805) (lf 130307497500845)) (node (node (lf 10268876947) (lf 13422362659) (lf 10268876947) (lf 10268876947)) (lf 62125695639569) (lf 1761491) (lf 16980599003)) (node (node (lf 32437673631771) (lf 123158724870216) (lf 32437673631771) (lf 32437673631771)) (lf 16711622809) (lf 15101304989) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 113812943986823) (lf 57731273498665)) (node (node (lf 112710479093893) (lf 10200834072) (lf 112710479093893) (lf 112710479093893)) (lf 385059) (lf 8707854109071898083468) (lf 7584194609)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 52232641372183) (lf 16779165918)) (node (node (lf 981871590655615122) (lf 15033262176) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 15101321435) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (lf 125906229502117) (lf 99135164195684672269221896) (lf 66527500509225)) (node (node (lf 1187857) (lf 86871887822876) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 13893165199) (lf 2056419)) (node (node (lf 118208171548823) (lf 136351522422836) (lf 118208171548823) (lf 118208171548823)) (lf 828761849185206420) (lf 66526426882121) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 16643981419) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16980091053) (lf 6510338129) (lf 3408183))) (node (node (node (lf 40133315338245) (lf 3375481) (lf 40133315338245) (lf 40133315338245)) (lf 100617059377319) (lf 630851) (lf 909419)) (node (node (lf 12013707411) (lf 98966650126366) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 101553901283135817486237712) (lf 7986798679)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 14832853147) (lf 3457297)) (node (lf 999887088878010510) (lf 12617908384) (lf 107598678076773038304280612) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (lf 10805813393) (lf 15369609413) (lf 131407277777123)) (node (node (lf 110512261243017) (lf 98965710602256) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331913224) (lf 7315496973) (lf 62129856897103)) (node (node (lf 10537345173) (lf 15435874339) (lf 10537345173) (lf 10537345173)) (lf 11879702673) (lf 14430134419) (lf 2072701)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (lf 4228358203) (lf 16980353229) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 43432789811215) (lf 10201096216) (lf 43432789811215) (lf 43432789811215)) (lf 1532077) (lf 7449747535) (lf 958563)) (node (node (lf 30238247673863) (lf 136350717116456) (lf 30238247673863) (lf 30238247673863)) (lf 837769598330101906) (lf 103367511405016791359471638) (lf 16779165918)) (node (node (lf 85835946946058649289785356) (lf 138553498501216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570810909) (lf 123710025162911) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (lf 1026919682631049348) (lf 99135754527527676485861384) (lf 136904835915977)) (node (node (lf 6493974569610265067656) (lf 100066027552796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 53331750412361) (lf 1859763)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 53332287234073) (lf 3391749)) (node (node (lf 52231030448159) (lf 16643981424) (lf 52231030448159) (lf 52231030448159)) (lf 139100905906333) (lf 123709958095056) (lf 3359035))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 745539) (lf 1958123)) (node (node (lf 12013756563) (lf 117658348077086) (lf 12013756563) (lf 12013756563)) (lf 11879702671) (lf 123709085573265) (lf 13872496543863466164312)) (node (node (lf 10330320810210796666888) (lf 15301640259) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416639129) (lf 9224371956933029675162) (lf 3522835)) (node (lf 53328528793629) (lf 581699) (lf 125909316706469) (lf 3490121)))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (lf 123705863905425) (lf 1630279) (lf 1071984270166999206)) (node (node (lf 15944059559941) (lf 117657408552976) (lf 15944059559941) (lf 15944059559941)) (lf 6789194545579406164104) (lf 15906513101) (lf 16040911023)) (node (node (lf 99516339626117) (lf 16912449571) (lf 99516339626117) (lf 99516339626117)) (lf 797232803100295312) (lf 14765670596) (lf 8389500989)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 8254873627) (lf 9298167940976811278492) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275589) (lf 8486430125394151096454) (lf 62129454227529)) (node (node (lf 113809185431687) (lf 123155503644696) (lf 113809185431687) (lf 113809185431687)) (lf 3288703013) (lf 7449862223) (lf 974947)) (node (node (lf 47832446984211) (lf 13087703092) (lf 47832446984211) (lf 47832446984211)) (lf 11363716799950764785700) (lf 122060220809414) (lf 8121098337)) (node (node (lf 121506840682651) (lf 136354743648356) (lf 121506840682651) (lf 121506840682651)) (lf 12685107357) (lf 14967070935) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 30239321546759) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 7674638256168252850312) (lf 123155772080156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 53331750395977) (lf 8121131109)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503480342) (lf 6376104027) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 1432179320012849198) (lf 123709823778976) (lf 3244351))) (node (node (node (lf 84122371432583) (lf 3342715) (lf 84122371432583) (lf 84122371432583)) (lf 127005875298439) (lf 1794253) (lf 68727060930661)) (node (node (lf 15944596496403) (lf 10604118046) (lf 15944596496403) (lf 15944596496403)) (lf 16040452239) (lf 123709085524113) (lf 16712007864)) (node (node (lf 10330573015638421454856) (lf 1925187) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12416622761) (lf 68725718491165) (lf 3408153)) (node (lf 53328528777241) (lf 1630403) (lf 130307497435301) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 286725) (lf 286725)) (lf 10805829785) (lf 55530236715013) (lf 1062977070777794724)) (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (lf 26940786663461) (lf 1053962173398220994) (lf 110016824881924623630434348)) (node (node (lf 29139004465157) (lf 12214255651) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688721) (lf 6107619411) (lf 8255135803)) (node (node (lf 828750302635278472) (lf 16912449603) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614280857) (lf 14832853149) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (lf 319523) (lf 56630687883271) (lf 62129454243941)) (node (node (lf 86321394720901) (lf 138548129792016) (lf 86321394720901) (lf 86321394720901)) (lf 385069) (lf 15906611405) (lf 62129856946225)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 1761367) (lf 139104999932092)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 16845856923) (lf 52232909938719) (lf 3506473))) (node (node (node (lf 4764917767) (lf 3539303) (lf 4764917767) (lf 4764917767)) (lf 99517145063557) (lf 40136939708425) (lf 66528037642313)) (node (node (lf 927837190414786694) (lf 10201464856) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234853) (lf 14027448463) (lf 811059)) (node (node (lf 100615582834835) (lf 126455917625396) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 53332287348809) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685058205) (lf 14966972575) (lf 3506485))) (node (node (node (lf 40133852209159) (lf 3473779) (lf 40133852209159) (lf 40133852209159)) (lf 88858040197222780681601030) (lf 1044945627757707400) (lf 1049465172316979368)) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719375) (lf 53331750363153) (lf 8121147495)) (node (node (lf 7896026202252887867526) (lf 138550679928886) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101167352037526) (lf 14967087323) (lf 3162383)) (node (lf 720663361889681550) (lf 103366442483872) (lf 1876069) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (lf 15100813471) (lf 125907840344261) (lf 108203214782563847118798886)) (node (node (lf 110511187370117) (lf 86871082516496) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331929636) (lf 5436448781) (lf 1067481769849749676)) (node (node (lf 10537312403) (lf 14362001443) (lf 10537312403) (lf 10537312403)) (lf 11216124826914795126800) (lf 1794259) (lf 16980598971)) (node (node (lf 50029859676187) (lf 125357748158536) (lf 50029859676187) (lf 50029859676187)) (lf 136901614182553) (lf 139103322218701) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 127008023060679) (lf 66528037642343)) (node (node (lf 918828891648401540) (lf 92369177608216) (lf 918828891648401540) (lf 918828891648401540)) (lf 483375) (lf 1695823) (lf 7583965233)) (node (node (lf 17044108140551) (lf 126455112319016) (lf 17044108140551) (lf 17044108140551)) (lf 12148170899) (lf 103367511432038939215151174) (lf 2048238)) (node (node (lf 981886983952629915) (lf 15772418144) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 123710025195679) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (lf 125906229436549) (lf 99135754491495030974873608) (lf 136904835916005)) (node (node (lf 44533509398543) (lf 10469269532) (lf 44533509398543) (lf 44533509398543)) (lf 12685025453) (lf 16040845519) (lf 2056403)) (node (node (lf 100615582834823) (lf 138550545711156) (lf 100615582834823) (lf 100615582834823)) (lf 846776247694688404) (lf 48934106505241) (lf 3293443)) (node (node (lf 8117414157133615890572) (lf 16644923512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16980091037) (lf 106389051217826615441096736) (lf 3473719))) (node (node (node (lf 22541666164741) (lf 3408249) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196615) (lf 745549) (lf 876643)) (node (node (lf 14161191059) (lf 100066161770526) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 101553901350691461298487312) (lf 7986798647)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974297) (lf 14967070875) (lf 3358995)) (node (lf 1318945) (lf 12349472928) (lf 107598678058756990325784612) (lf 3375433)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (lf 123705863938193) (lf 13758931077) (lf 131407277777095)) (node (node (lf 6198790635083801870468) (lf 100065222246416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289447) (lf 100344827939109294114897932) (lf 62129856897071)) (node (node (lf 99516071190661) (lf 1925155) (lf 99516071190661) (lf 99516071190661)) (lf 11879686313) (lf 14698569875) (lf 8389615709)) (node (node (lf 10404369013426501156891) (lf 138551887888456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124083) (lf 14832738461) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 118211393151111) (lf 66527500754985)) (node (node (lf 9961593105863934074886) (lf 13087473688) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 5436465167) (lf 958547)) (node (node (lf 47830433718279) (lf 138549740404776) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 103367511432038939215052822) (lf 8389599345)) (node (node (lf 85837127663781805736280084) (lf 126459138850916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 15101321423) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 110514274869385) (lf 136904835915945)) (node (node (lf 7674566190327676371080) (lf 10469531676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218149) (lf 62127843434569) (lf 1728691)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 66526963769369) (lf 3482023)) (node (node (lf 34636696870935) (lf 16912449648) (lf 34636696870935) (lf 34636696870935)) (lf 9298010295745849426076) (lf 123709958095008) (lf 3244349))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774343) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 14161240211) (lf 123155906297886) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 123709085556937) (lf 2040040)) (node (node (lf 84628054144109948558278664) (lf 15435874371) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16711622839) (lf 1810525) (lf 3178773)) (node (lf 18144022437905) (lf 680003) (lf 130307766132933) (lf 3539273)))) (node (node (node (node (lf 1409359877) (lf 3178845) (lf 1409359877) (lf 1409359877)) (lf 15100813465) (lf 47834058006599) (lf 1044962122311188646)) (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034123428) (lf 14027432077) (lf 131407143362735)) (node (node (lf 10537312389) (lf 98967321215016) (lf 10537312389) (lf 10537312389)) (lf 1466419) (lf 14765670548) (lf 8389369917)) (node (node (lf 102815008792731) (lf 14362173526) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665754) (lf 1826911) (lf 3309863))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (lf 88253503491431971867082756) (lf 8486466154191170060422) (lf 62129454227497)) (node (node (lf 96217938927759) (lf 125354526933016) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 100949364644900102929432590) (lf 974931)) (node (node (lf 47830836371463) (lf 109963242962996) (lf 47830836371463) (lf 47830836371463)) (lf 11363716799950764785684) (lf 122060220809366) (lf 211114555015264)) (node (node (lf 103914386186381) (lf 138553766936676) (lf 103914386186381) (lf 103914386186381)) (lf 16980091067) (lf 14967070879) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (lf 56628540153895) (lf 128107132035209) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 62127843418185) (lf 8121131061)) (node (node (lf 118209782145159) (lf 12214689846) (lf 118209782145159) (lf 118209782145159)) (lf 101717107859607) (lf 6241869907) (lf 3358983)) (node (lf 86441664369572614550798350) (lf 1432179320012783646) (lf 1859683) (lf 3277119))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (lf 819750800968704134) (lf 1695939) (lf 62129722662989)) (node (node (lf 29138736029715) (lf 136350046027806) (lf 29138736029715) (lf 29138736029715)) (lf 1071953480082833550) (lf 1008921229322191048) (lf 16712007864)) (node (node (lf 10330573015638421438472) (lf 917571) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12416622745) (lf 12839366271999406604316) (lf 3473689)) (node (lf 53328528744465) (lf 1728707) (lf 1062977070778040516) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 11953832472922519257092) (lf 1892455)) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 1679437) (lf 139104127590605)) (node (node (lf 10182728842672787832836) (lf 548899) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 26941055115281) (lf 5839151123) (lf 13946297033705294348346)) (node (node (lf 828750302635262088) (lf 16913031292) (lf 828750302635262088) (lf 828750302635262088)) (lf 12416524441) (lf 15101305037) (lf 3293467))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (lf 417827) (lf 118211393167559) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 368675) (lf 14832738445) (lf 7584211025)) (node (node (lf 17044108140563) (lf 117659019165736) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 48934106488855) (lf 1139548160517701820)) (node (node (lf 120407194820755) (lf 125359358771296) (lf 120407194820755) (lf 120407194820755)) (lf 1126003273486450842) (lf 52232641437727) (lf 3522857))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 125906229469349) (lf 57729259986953) (lf 66528037642281)) (node (node (lf 927837191354318991) (lf 136349643374616) (lf 927837191354318991) (lf 927837191354318991)) (lf 7315365933) (lf 14966972615) (lf 679987)) (node (node (lf 118207768879251) (lf 12080472116) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571364) (lf 66526963769431) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 917611) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091061) (lf 8265145767599913156766) (lf 3522869))) (node (node (node (lf 40134925950983) (lf 3539315) (lf 40134925950983) (lf 40134925950983)) (lf 88859811084653856798556166) (lf 1044949476249747592) (lf 1117020816129196200)) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 62127843385361) (lf 8121147479)) (node (node (lf 7896026205551489900678) (lf 13422362691) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 100617260679318) (lf 14832853203) (lf 3244303)) (node (lf 999887088878043286) (lf 12617973936) (lf 55531981545509) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (lf 10805813401) (lf 15369576645) (lf 108203214755541699262988326)) (node (node (lf 110512261111941) (lf 9663963152) (lf 110512261111941) (lf 110512261111941)) (lf 10920940888539839889416) (lf 7315497029) (lf 1135037413930401964)) (node (node (lf 12147925139) (lf 15033172003) (lf 12147925139) (lf 12147925139)) (lf 11879702697) (lf 1728659) (lf 2056411)) (node (node (lf 32437673615379) (lf 126457259802696) (lf 32437673615379) (lf 32437673615379)) (lf 9150418326558640242840) (lf 123709890863261) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 118210990497927) (lf 62129454243913)) (node (node (lf 918828892453707908) (lf 98966247473176) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318609442) (lf 5436465223) (lf 111225344864161882050265136)) (node (node (lf 30238650343447) (lf 11275165736) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 103366625961301253300994070) (lf 2048222)) (node (node (lf 981886983818403986) (lf 15033303136) (lf 981886983818403986) (lf 981886983818403986)) (lf 33538661785629) (lf 123710025162959) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (lf 810742502202318980) (lf 99135754527523827993837576) (lf 128108608659657)) (node (node (lf 82209907429036952849055752) (lf 92369446043676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906250925) (lf 16040714383) (lf 2056371)) (node (node (lf 118207768879239) (lf 12214362166) (lf 118207768879239) (lf 118207768879239)) (lf 846777897163456660) (lf 66526426882073) (lf 3326211)) (node (node (lf 1302559) (lf 16912449643) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 123710025113761) (lf 3506487))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 647235) (lf 1007723)) (node (node (lf 10403111059) (lf 10603749406) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122137102) (lf 123709085573321) (lf 7986667575)) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297269) (lf 14698569883) (lf 3391763)) (node (lf 18144022470681) (lf 1597507) (lf 107598678076773038304034852) (lf 3408201)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (lf 15100813469) (lf 15369543813) (lf 128108608413863)) (node (node (lf 7379454313395251101828) (lf 9664225296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289445) (lf 14027432133) (lf 13503521126143666798638)) (node (node (lf 10268876933) (lf 917539) (lf 10268876933) (lf 10268876933)) (lf 11879686289) (lf 14832787605) (lf 8389615677)) (node (node (lf 10404369013426366930962) (lf 123159664394326) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341787) (lf 16980353181) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 127008023044231) (lf 57731273269289)) (node (node (lf 87420906365063) (lf 109961363914776) (lf 87420906365063) (lf 87420906365063)) (lf 128655344124076) (lf 6375989319) (lf 958515)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 103367511432038389123694614) (lf 8389599329)) (node (node (lf 85837127663781805736230924) (lf 15301697636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11658900734477227950124) (lf 123710025097375) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (lf 30239724216359) (lf 128107132035271) (lf 128108608430249)) (node (node (lf 7674638247921714299016) (lf 109961632350236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992653) (lf 53331750412305) (lf 137454121795762)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503578646) (lf 66526426767385) (lf 3514795)) (node (node (lf 52231030431771) (lf 138555109113976) (lf 52231030431771) (lf 52231030431771)) (lf 34638576148511) (lf 1013431976714698912) (lf 3162431))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360903) (lf 1695949) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 125354929586206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 114912724066449) (lf 16712007864)) (node (node (lf 10330573015638421454868) (lf 15436636262) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 101717107875993) (lf 68725718605853) (lf 3277077)) (node (lf 53328528793625) (lf 811075) (lf 130307766132901) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3244381) (lf 2483101701) (lf 2483101701)) (lf 15100813457) (lf 56630687899719) (lf 1071984270166769830)) (node (node (lf 42333143965709) (lf 126453501706256) (lf 42333143965709) (lf 42333143965709)) (lf 8560118005452542083208) (lf 14832738501) (lf 16040714415)) (node (node (lf 12147990677) (lf 100066832859176) (lf 12147990677) (lf 12147990677)) (lf 3691421747) (lf 14094467220) (lf 114852565098911132447113276)) (node (node (lf 120407194837147) (lf 15772336214) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 53332690034775) (lf 3375401))) (node (node (node (lf 2617319431) (lf 3424615) (lf 2617319431) (lf 2617319431)) (lf 88255274378863047984037892) (lf 8486466157489704943750) (lf 66527500738633)) (node (node (lf 113810124972175) (lf 126454038577176) (lf 113810124972175) (lf 113810124972175)) (lf 3288702989) (lf 14027448519) (lf 974899)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 11363716796102272647188) (lf 118211594469526) (lf 3162371)) (node (node (lf 121506572230797) (lf 15435915366) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021045) (lf 14967038159) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56627600613383) (lf 1044949476249747652) (lf 136904835670185)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 44535388905489) (lf 8389566565)) (node (node (lf 6715326495144419672198) (lf 15772074038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167352135846) (lf 6376087579) (lf 3383707)) (node (lf 86441664369572614550765582) (lf 12685090993) (lf 6913040483) (lf 3547567))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (lf 1035927981531660455) (lf 1794255) (lf 68727060930637)) (node (node (lf 15944596496389) (lf 138549069316126) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 941365585509941392) (lf 2056315)) (node (node (lf 720660063086346376) (lf 1597552) (lf 720660063086346376) (lf 720660063086346376)) (lf 16711622837) (lf 15101305051) (lf 3490073)) (node (lf 88521357631633) (lf 1859779) (lf 1062977070778040484) (lf 3342667))))) (node (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (lf 10805829777) (lf 11953940561512599404548) (lf 57731273252903)) (node (node (lf 110510650499205) (lf 3211649) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663433) (lf 5436448837) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 1597475) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 6107586579) (lf 2072827)) (node (node (lf 17044376608787) (lf 117661166649416) (lf 17044376608787) (lf 17044376608787)) (lf 16711622825) (lf 16980386013) (lf 3391773))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 811043) (lf 127007486189767) (lf 57731273498697)) (node (node (lf 112710479126669) (lf 86871619387416) (lf 112710479126669) (lf 112710479126669)) (lf 483373) (lf 15906480269) (lf 7584210993)) (node (node (lf 30238247673875) (lf 123156577386536) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 65427317907527) (lf 139104060407996)) (node (node (lf 837756402579759250) (lf 126458870415456) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 123710025195735) (lf 3162411))) (node (node (node (lf 79187223900077411688054791) (lf 3195245) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 125905424130181) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 927837191354310790) (lf 138548666662936) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234829) (lf 16040714439) (lf 111830139851395718072385586)) (node (node (lf 87421443301511) (lf 12080513076) (lf 87421443301511) (lf 87421443301511)) (lf 846777897163571348) (lf 53332287348761) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 1925232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12684992669) (lf 1843297) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (lf 88859811120685952352403462) (lf 1044949476249731208) (lf 893035)) (node (node (lf 10403094675) (lf 92369580261406) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 62128917192721) (lf 8121147447)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639157) (lf 16846135515) (lf 3260687)) (node (lf 999887088878043278) (lf 12617973920) (lf 107598678076773038304280644) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (lf 123705863938201) (lf 13490495621) (lf 108203214782563847118569510)) (node (node (lf 110512261177481) (lf 92368640737296) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929608) (lf 5167947789) (lf 1957999)) (node (node (lf 99516339658901) (lf 15301640227) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 14698602707) (lf 2056379)) (node (node (lf 50029859659795) (lf 13422690376) (lf 50029859659795) (lf 50029859659795)) (lf 1531963) (lf 139103322218653) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (lf 29139809902597) (lf 127007083520135) (lf 62129454243881)) (node (node (lf 25840603766799) (lf 100065759117336) (lf 25840603766799) (lf 25840603766799)) (lf 1433773) (lf 6376005711) (lf 974965)) (node (node (lf 47830836387863) (lf 11275206696) (lf 47830836387863) (lf 47830836387863)) (lf 12282388627) (lf 103367511432038939215151126) (lf 1949918)) (node (node (lf 981886983952621714) (lf 136354475212896) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810925) (lf 15101321431) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (lf 1026915284316102788) (lf 99135754527527676485877768) (lf 128108608659625)) (node (node (lf 97317584773257) (lf 98966515908636) (lf 97317584773257) (lf 97317584773257)) (lf 12684992677) (lf 1712209) (lf 1859795)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 66526963769417) (lf 3350935)) (node (node (lf 52229017165851) (lf 16913358972) (lf 52229017165851) (lf 52229017165851)) (lf 139100905971869) (lf 123709890896033) (lf 3522871))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707719) (lf 745551) (lf 1941739)) (node (node (lf 14161207443) (lf 109961766567966) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 114912858284177) (lf 2039929)) (node (node (lf 18143619751945) (lf 15033983072) (lf 18143619751945) (lf 18143619751945)) (lf 12416639145) (lf 16846119067) (lf 3490067)) (node (lf 18144022470673) (lf 565315) (lf 130307497681061) (lf 3457353)))) (node (node (node (node (lf 106662426886276) (lf 3391835) (lf 106662426886276) (lf 106662426886276)) (lf 10805780625) (lf 8412634141899923931268) (lf 1071984270166999238)) (node (node (lf 7379454317793297612932) (lf 109960827043856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128105521225897) (lf 14832771277) (lf 16040911055)) (node (node (lf 12147957909) (lf 16643981347) (lf 12147957909) (lf 12147957909)) (lf 11879653521) (lf 14832672917) (lf 8389501021)) (node (node (lf 10404369013426501148690) (lf 125358687682646) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254906427) (lf 139103053652125) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (lf 55528357404677) (lf 7896134315035445444742) (lf 66528037642341)) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 7449731143) (lf 1007735)) (node (node (lf 47830836371475) (lf 12080144436) (lf 47830836371475) (lf 47830836371475)) (lf 11363464594523139899412) (lf 122609976533143) (lf 8389533793)) (node (node (lf 88521223397525) (lf 15301738596) (lf 88521223397525) (lf 88521223397525)) (lf 12685107381) (lf 15101321375) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (lf 56628003282983) (lf 128106595147913) (lf 136904835899593)) (node (node (lf 7674638256168252850316) (lf 117658213859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 62127843434513) (lf 8389599349)) (node (node (lf 118208171532423) (lf 125356540198966) (lf 118208171532423) (lf 118208171532423)) (lf 11437512780695877238806) (lf 1794139) (lf 3522821)) (node (lf 86441664234464075638292494) (lf 34638307647519) (lf 123709957996704) (lf 3211583))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 1679555) (lf 1941613)) (node (node (lf 1220629) (lf 126454441230366) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 123709085556881) (lf 2039992)) (node (node (lf 10330573011789929414664) (lf 876611) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614297241) (lf 68725987057693) (lf 3375385)) (node (lf 18143888220177) (lf 1614019) (lf 128108474179749) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 47833655336967) (lf 1071983720075411622)) (node (node (lf 24740957888517) (lf 9664593936) (lf 24740957888517) (lf 24740957888517)) (lf 8560118009301034123400) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 12147925125) (lf 11274838056) (lf 12147925125) (lf 12147925125)) (lf 3959857203) (lf 120960373522580) (lf 139105000063196)) (node (node (lf 102814874558611) (lf 14362214486) (lf 102814874558611) (lf 102814874558611)) (lf 16845873339) (lf 53332690001999) (lf 3408169))) (node (node (node (lf 4764803079) (lf 3457383) (lf 4764803079) (lf 4764803079)) (lf 99517413531813) (lf 1646665) (lf 66527500738601)) (node (node (lf 113811198713999) (lf 10201423896) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 14966989007) (lf 1007715)) (node (node (lf 47832446984199) (lf 123157382692916) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025196665124454420) (lf 122060220711062) (lf 3187075)) (node (node (lf 121506840682645) (lf 15435956326) (lf 121506840682645) (lf 121506840682645)) (lf 139100906021021) (lf 122609976598687) (lf 3424565))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 936859236700815496) (lf 1117020816129425608)) (node (node (lf 1812111379) (lf 10469900316) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 62127843418129) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 12214730806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101167352135830) (lf 8255135771) (lf 3178765)) (node (lf 88521357615255) (lf 12685090977) (lf 15504023779) (lf 3178821))) (node (node (node (lf 92919001325703) (lf 3441021) (lf 92919001325703) (lf 92919001325703)) (lf 1035923583082487942) (lf 1794243) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 11274616867) (lf 29139004497941) (lf 29139004497941)) (lf 26941189333009) (lf 1008921229322190992) (lf 8389615707)) (node (node (lf 828750302635278484) (lf 16643981379) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973658265) (lf 139103322218715) (lf 3522841)) (node (lf 10805829789) (lf 1613893) (lf 1044961022799544484) (lf 3391821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14aa336c66d0e09 0xd7a382c41d0a86 0x90c1a649d7864e 0x21f441749d98232) (w 0x14cc35d852c905f 0x1ddc3ae880b0a5b 0x151c4edc1790a67 0x151c29649dd8b42)) (q (w 0xdec1a349df8b42 0x14e24f1c3c313c3 0x221440549e58b7a 0x14b44f3c7eb1017) (w 0x1834361835693d3 0x1d4c3aa883f0f9a 0x96c296880f1022 0x1d4e376841d0c6a))) (q (q (w 0x1ddc4f5c8850f8d 0x27b618e817506aa 0x1ca243dc87d10f5 0x39c0d349ef8d96) (w 0xe740d741b7836e 0x1dda0e1c1c30396 0x27ce29789f19016 0x1cc2a589f582f2)) (q (w 0x1af4362852e93ef 0x27ee365851a93f3 0xc741aa49fd8e3e 0x1c7a500c13d13ff) (w 0x52429d4a038e0e 0x281e09e8530940b 0x28262d684250a7d 0x282e08f840f0a39)))) (q (q (q (w 0x277a506c0ff0675 0x82c47e49df825e 0x80c0c14a0f9362 0x284e2ee86089423) (w 0x1c8a3c3c87d0f0d 0x45c28d4a158e0e 0x26bc10588fa942f 0x286e1c486fa9433)) (q (w 0x24c250ec3870df5 0x285250fc389070a 0x217c3634a21878a 0x16dc2e9485f8eba) (w 0x1bca512c20b1447 0x21b43df4a278ca2 0x14242e0853a8f7f 0x20fc42c880e9453))) (q (q (w 0x28b64f587ba9457 0x2312517c65d0df5 0x28c645a88bb0cae 0x17ea519c40d08c5) (w 0x20a44134a358cb6 0x157c1cc8196904f 0xe66215853c832f 0x287c45583871189)) (q (w 0x28de20485188abf 0x14fa51cc7070e41 0x1d243b34a3b885a 0x1d9e18982b48e93) (w 0xd4a51ec4090a41 0xc7419e4a3f8f8e 0xd0435a83369483 0xd063aa8788866f))))) (q (q (q (q (w 0x1fea3aac117128d 0xab423987af1042 0x43419583468f13 0x291608680169487) (w 0xd32523c42d002d 0x80c1f54a49847e 0xab43a787b09497 0x2936216853c8f63)) (q (w 0x293e3de887d10d5 0x1c8a528c5090a35 0x170450243cf879e 0x294e2ca851a940b) (w 0x2956231849508c9 0x5a52bc87d0f79 0x20a43e149819302 0x296e085852094b3))) (q (q (w 0x291a52ec26906c5 0x86c4ca4a4787f2 0x298633b872694bf 0x20b4531c8851071) (w 0x15c2533c60d14cb 0x1ebc1564a698e12 0x29ae2c38a148f5f 0xf3a536c5b70bad)) (q (w 0x6842b843cf8b1e 0x16dc0f441a18a26 0x43c0c245138416 0x15dc0da4a6f841a) (w 0x29ce2a2852c94e3 0x29123dfc7bf10fd 0x164c51e4a45823e 0x29de20a851c94eb)))) (q (q (q (w 0x1bca53cc5090a75 0x21f43cf4a7b8c2a 0x10342ff4a7d8f7a 0x2a06383872894ff) (w 0x1d0a541c0751111 0x2a1600487ab10ce 0x17ec2ff82d30d19 0xef41e682b4950f)) (q (w 0xf3618e8338877b 0x17ea544c3270691 0xc741a94a8b8d0a 0xefc1e882b4951b) (w 0xf4611885ea877f 0x3d23a6c74f0e99 0x20a4408474f8656 0xa2a547c7cd1023))) (q (q (w 0xcb415a4a918462 0x8c432085ea9527 0x28063768a00952b 0xd5a54bc70f0569) (w 0x4bc4ee4a8f951e 0x1fc641487f093bb 0xfaa3bfc7590efd 0x1d0c0044a9983fe)) (q (w 0x1d7451f47438e8a 0x28fe17783e48e8b 0x79254dc6410899 0x19e44c74a9d8336) (w 0x1c40bc4a9f9316 0x2a6e03b8a9a9543 0x1e92551c3270689 0x1d643e747a58eb2)))))) (q (q (q (q (q (w 0x2a9613682b48f9f 0x1dc2708647089d 0x2aa60cd81c6954f 0xab23acc7590f89) (w 0x1eac1564a85950a 0x2aae03b844c8f57 0x11ca556c641136d 0xedc15a47f98ff2)) (q (w 0x16ec0ce8570955f 0x21f43bc419d8e1a 0x2ac60bd87bd8f7a 0x1e7a559c82f0fd9) (w 0xb3c1a34ab5905e 0x1fbe42c87ee956f 0x3c41984ab98ef6 0x138427388969577))) (q (q (w 0x1dc039888e957b 0x1cfc39e8008957f 0x1cfe40587ba8e7b 0x1dec3d0c8590f41) (w 0x2b0e54785309583 0x2b163768135063a 0xf8a54bc675152d 0x7d44ee4ac7840e)) (q (w 0x2b26383872a93bb 0xd461ac86bd06a1 0x23aa1acc37312a5 0x1ef419e4acb825e) (w 0x2b3e18e8356959b 0x14c2568c4150bfd 0xdb437a4ad38d8a 0x2b5e080817a95ab)))) (q (q (q (w 0x2b6611886410519 0x1d763ae87c706ad 0x3623e3c1990389 0x296419d4adb80be) (w 0x5e252cc6af0efa 0x10542904add9572 0xcec07b851e95bf 0x143419786d495c3)) (q (w 0x34424d84fa95c7 0x22143ce4ae581b2 0x2b0e3768ac295cf 0x2ba61d183a10da9) (w 0x30a575c70f0e61 0x2440c240c385ea 0x2bbe1c186f895db 0xcea557c3c1155d))) (q (q (w 0x1e941454a2d945a 0x2bce284851c95e3 0x2bd619e86c30bd1 0x1f7443687c51062) (w 0xa3a3e2c88310fe 0x182243fc64700ee 0x2aba57bc5310d82 0x2be61f583e70622)) (q (w 0x147257dc4e5089d 0x1e2257ec349006e 0xd7257fc1890316 0x177c30d4b01864e) (w 0x2c0af4b038c96 0x1a6415a4b05801a 0xbcc1658318960f 0x14e2584c3eb07ce))))) (q (q (q (q (w 0x169c29c4b0b8b5a 0x144429e4b0d8a1e 0x142429e4b0f82a6 0x2c4e0a989809623) (w 0x6b258ac5af0e59 0x1c444b4b178a16 0x273c5574b1980ee 0xf1c15a49cf878a)) (q (w 0x16dc39643c78772 0x1f8643b87e09637 0x14c258ec6570df1 0x5ca58fc60f1456) (w 0x1832590c44f1572 0xfe45224b238d82 0x2c962ef8618948b 0xd22593c04d0305))) (q (q (w 0x2ca608981850056 0x1762595c6a10e39 0x2cbe2c58b2d89e6 0x14aa418c86d1061) (w 0x216441f4b31901e 0x2cce2d885d6907f 0x2bfa41ccae71071 0x1a3c3944ae7815e)) (q (w 0x20ce42c8832966b 0x2cde0c1802902fd 0x61459cc02d0a39 0x2cf632586f89677) (w 0xd7a59fc2ef07d5 0x106430d4b418246 0x9dc1ae4b4384a6 0x2d1e4058868968b)))) (q (q (q (w 0x2c9a5a4c5870e4d 0x86c0bf4b2780ae 0x267c20e898e9697 0x2d3e027861a969b) (w 0x1caa5a8c1170a39 0xd125a9c61f0d92 0xffc2284b558da2 0x2d66272845096af)) (q (w 0x2d425adc6d10691 0xbcc3954b5d8a12 0x2d86195834896bf 0x225b1c4990bb1) (w 0x26c57f474d8e9a 0x2d960f781b3036a 0x26da5b3cb3f06b9 0x23e25b4c6450c7e))) (q (q (w 0x3625b5c95f027a 0x92c1a44b6d816a 0x2dc6347872a96df 0x1cac5b9c2f706b9) (w 0x17743054b758e0e 0x2ade55b834896ef 0x59a5bcc5af0a75 0xd8a5bdc00d0016)) (q (w 0xbc0e54b7d85de 0x2e062ee860c96ff 0x230a5c1c6e9083a 0x93a444c8890612) (w 0xd2428e8b85881a 0x2bf62848afc970f 0x2e26451830913a5 0x225a5c5c54b1321))))))) (q (q (q (q (q (q (w 0x5825c6c98f0612 0x20f20b0c1650022 0x161c28d416590da 0x21b61798a96907b) (w 0x2e3e1e483bb0569 0x2e4615782b307a5 0x2e4e5c782f31591 0xfaa5cac6cd0e55)) (q (w 0x10742954b7d96fa 0x1e3e3ee878e972f 0x117a5ccc5f30e3d 0x1bf43964b9b8832) (w 0x1924322898e973b 0x23f409e8962973f 0x2e8e54b872c9743 0x2e96193832b02cd))) (q (q (w 0x2e9e01782d1049d 0x10f2061c0530185 0x19c434f443d87f2 0x10e61fc84388d3f) (w 0x10da2f0c3fd0bc1 0xfdc20b443787f2 0x10ee1fc843a882f 0x1a32345c66f0d15)) (q (w 0xe8455d468d8cde 0x2aee1b389d68743 0x1a0a087c10f13c5 0x88c13146838cce) (w 0x99e111826684c7 0x101a132c22304c9 0x88411d440787de 0x1a5633486948477)))) (q (q (q (w 0x8f2202c3ef0809 0x1b6c520423d8442 0x29061bd8a6e93c7 0x1c12537c6271705) (w 0x1b8454a47058dd2 0x2a9e2a88aa6952b 0x2c7a3e2c6e10f89 0x1d2c0044b1f8dd2)) (q (w 0x1d063a080088e97 0x9a004c7470011 0x1d5c01347478ea2 0x11e3ad8046804f) (w 0x38a3a8c76b01c5 0x1dbc07147578eda 0x38e3b880e28eb7 0xab23b5c7a70559))) (q (q (w 0x1eb4156476d8f52 0xbb63d982ec855b 0x11ca1cdc7d10735 0x1fdc239476f8fea) (w 0x1e9e3fd84728ee3 0x124a239c7fd08e5 0x200424947a98ffe 0x12ee40184ba8927)) (q (w 0x15823d6c8150ac1 0x20642b047b3902e 0x1f4643086c68ac3 0x1b1a3fac8650d8d) (w 0x21e433646c790c6 0x1e36442878c8cdb 0x1d42023c885008d 0x22141cd4751910a))))) (q (q (q (q (w 0x1eb644287ac8737 0x1d5a3a3c87d0e8d 0x21f43d4475790fa 0x1ece43e87b28f53) (w 0x1da23e8c87d0fa1 0x20a43be476990b2 0x1d6e414875a8efb 0x9a3c5c7dd0f15)) (q (w 0x1f7407140278fba 0x1f5643a87d481c7 0x1daa3b1c8750ec5 0x21d43b7476b90ea) (w 0x1f7643b88468edf 0x1db23a0c8770e81 0x21dc3b8476d90ee 0x1e4e43387928ee3))) (q (q (w 0x1f8a3ccc8670f31 0x214c3f247e390ce 0x2642980088fcb 0x1e12156c8530559) (w 0x20843f347859042 0x1d2e410874a8fcf 0x5a3d3c8210f4d 0xfec00b447b88f6)) (q (w 0xfde1fb801687f7 0x5a3fbc907002d 0xfe400b43ed87da 0xff61fe801687f3) (w 0x5a23bc477002d 0x248400b447f88fe 0x1ff64b380168ff7 0x5a3ffc985002d)))) (q (q (q (w 0x25ac00b480192fa 0x20564a780169007 0x5a40bc975002d 0x25bc00b48199166) (w 0x5e49c80169043 0x120a00ac0150905 0x4c241400f801e 0x120e1188af48027)) (q (w 0x2a12414c2310bd9 0xcec1178321063e 0xac1274847866e 0x2602429c349156e) (w 0x272c0078013002a 0x52c0a183f690b3 0x52c0a1898090c3 0x16a42d9801290c7))) (q (q (w 0x219e16b872290cb 0x127c36588758d16 0x21de4fe851b0a42 0x293c19d48798b0e) (w 0x22161228b6090fb 0x22ce49d841d1285 0x14b4282841f0e85 0x13743d449078a5e)) (q (w 0x19fc2bc8401013a 0x1ea6121834889bb 0x248631b86431315 0x24e64dd863713a5) (w 0x253e3128637137d 0x26ea43ac8750e3d 0xfda4b3c6d70db2 0x25ae2908a170a1a)))))) (q (q (q (q (q (w 0x25be36c86db1281 0x25d628c849f10e9 0x25f62c38a030e0e 0x7724c2c1870ea1) (w 0x77405881d915ce 0xc745168a00949f 0x21b6165886c95cf 0xf9c3968af58e5e)) (q (w 0x2e0e2e08b6187d6 0xfaa5c9cb9307d5 0x2ea61f38b8f0622 0xf9a5d5c3ff0a3d) (w 0xcc1a24b939726 0xd345d381ca975b 0x2ec62708450975f 0x2ece25182d30d15))) (q (q (w 0x95e12b825d1509 0x93a5dac7070e59 0xd141a3803305a6 0x2ede39387230d9a) (w 0xd7411482530515 0xad25dcc3271546 0x1d0a5ddc3150622 0x3f40bd4bbd824e)) (q (w 0x2f0612d8b76977f 0x2f0e347859b0e51 0x2f1611182210515 0x23425e3c77f10b9) (w 0x2ee25e4c8930422 0xc941aa4bb986ce 0x26e25e6c1271797 0x2ed25e7c6450c76)))) (q (q (q (w 0x19dc51c4bd18b82 0xfd44b885e717a7 0xd9c5514bd587de 0x2f662dc885897af) (w 0x2f6e5648bb50996 0x2b25eec70b0e45 0x8cc2024bdf8942 0x2f8636c85e70bd2)) (q (w 0x18325f1c11d0a35 0x47c1f64be584b6 0x10a422f4be7821a 0x2fae251872297d3) (w 0x2f6e3838a3917b6 0x21625f6c42513c9 0x28e439184a30b02 0x164451b4bef8e0e))) (q (q (w 0x2fce08f851a97e3 0x1ab25fac0f90e95 0x2f6c4d04bc7978e 0xd5a5edc3c50e72) (w 0x21c06d4bf784b2 0x1f45b64bf98146 0x184095817896db 0x89c2f4890e97f7)) (q (w 0x4c45de4bfd8442 0x2ffe03b8178977b 0x179a600c1571475 0x25c44c18c038cf2) (w 0x1f6a602c3ef07ea 0x301e1c883db055a 0x2932604c0f70a35 0x2db44c04c0b82ae))))) (q (q (q (q (w 0x56c5894b6d97f2 0x2fe639b89d49627 0x5ea5edcbdb0e72 0x7fc1f44c0d81ee) (w 0x1a0c3ee87b6981f 0x304615f84890616 0x12243b788450d05 0xa32609c667057e)) (q (w 0x1dac3da4c1580d6 0x8c2f64c178616 0x306e3b788049833 0x1f843b883f517c1) (w 0x14e2403c4e9100e 0xafc3414be18856 0x10143a687e88d07 0x307e1f78023183b))) (q (q (w 0x30861938367068d 0x29e25e9c3c517a5 0xa1c1ab415982b2 0x308e3bf87cf02f2) (w 0x2a6a612c02302f5 0x1ffa613c3f107de 0xd42614c15b02a6 0xd4a615c2e105be)) (q (w 0x8cc3a1435385c2 0x5e414681250256 0x1fe440284e900ee 0x10c30648058ede) (w 0xb9416f8b768087 0x30b65da89d285cb 0x1bc42f4883310dd 0x30be36c86e30bba)))) (q (q (q (w 0x30c61b389cf0699 0x3092619c0770809 0x3743a64c2580d6 0xa24119817b02f2) (w 0x30de618895e986b 0x30e61e283c311c5 0x48c61dcabb12bd 0x1060208042987b)) (q (w 0x21ca021c59b1859 0x1bc40bc8c3f8efe 0x1cd45ed80429883 0x310e2e088f88087) (w 0xa243618c110bd1 0x1f3c0bc8c231856 0x170447e4c238efe 0x311624384049857))) (q (q (w 0x17b4623c4890d05 0x1d3442487e9188a 0x1cd44e947e98e86 0x2ff2621cc43176a) (w 0x179a624c2a91822 0xfd42f44c4b8bba 0x1dc03582890fd2 0x2fec0ba817b024a)) (q (w 0x313e03b828c989b 0xae461787e904ce 0x1d043dc87970616 0x1fa660886d90e86) (w 0x201260cc2331831 0x1afc33584870f5a 0xa1c25985e90bda 0x4940bc81d70512)))))))) (q (q (q (q (q (q (q (w 0x2fec3f480e101be 0x1b646088c4d1832 0x11c46138806850f 0xa1c236897708d2) (w 0x30d460a42879822 0x11a6422884d0e7a 0x5b41468229186d 0x11a46238c4d01ee)) (q (w 0xb8c4bd81dd024a 0xa1c16e82e105be 0x209c5fd85cb1892 0x1e943c7882f0fe2) (w 0x21ac43488710efe 0x1b642a986f110e6 0x4943a0428783ea 0x8cc335c17908db))) (q (q (w 0x1a0c24685eb0512 0xafc18587b70fba 0x1dfc5fd8825105e 0x11b43db47dd9056) (w 0xa24119830b02f2 0x20bc3ee85e90572 0x20ac3bf8bfb104a 0x260c1e28bd488db)) (q (w 0x258c1e28a388fbb 0xa240bd80f71862 0x1a0c24685eb0452 0x20bc415877f0cee) (w 0x30346184683904a 0x17a411482890fd3 0x77409284690d06 0xb7417082df05c6)))) (q (q (q (w 0x20bc3c787a508da 0x20ac3bf8bfb104a 0x24645e98bfc88d3 0x209441787dd08d2) (w 0x11b65fd866a88d3 0x13441ec80b303b9 0x6363ab8c45031a 0x31140eb84d10165)) (q (w 0x1d04092818d01be 0x2a8a0c6c7e103ea 0x1582335c367078a 0x1ed460b876f0322) (w 0x19ac4e646838616 0x12b425980468eaf 0x63409587570d06 0x1de43bb877f0f1a))) (q (q (w 0x1ed43ea876308da 0x8cc243830b0f6e 0x8a415c82890506 0x7d460885e90bce) (w 0x6365fd8c34808f 0x774092812b0e85 0x8cc0c687770f1a 0x5e20c6c849109a)) (q (w 0x309439e81251866 0x1ac3a1468397f6 0x77414681250256 0x1ddc3bd878d0f42) (w 0x1f9c0c685eb0d06 0x311c422884b1092 0x48c55d418d8912 0x1ddc3c681dd0913))))) (q (q (q (q (w 0x17a411482890fd2 0xb8416f82e3031a 0x172c3ee804705ba 0xc2a023c1f508d2) (w 0x11b416e86838f6e 0xae414482330fd2 0x12cc05942898452 0xa9c1ec81dd0573)) (q (w 0x1f643b287b90616 0xc2c15383d888db 0x1d8c3a487b50fb6 0x7640eb84b30166) (w 0x1ac236874301be 0x2ce5fd817902ea 0x37e237846b09d1 0x37c0ca82b903b5))) (q (q (w 0xf6403b816d036a 0xa9c15e82bb051a 0x20243cd830b04ce 0x1f643b287810f72) (w 0x76609287430e96 0xa34129836706c1 0x2cc09181d900d6 0x2ce5fd895f064e)) (q (w 0x6540da848b0141 0x1f4c40483b501be 0x4943a187610f02 0x76c03b806b02da) (w 0xb7c171828d03ba 0x2cc15582a305c2 0x2fec4af83330512 0x1dfc3d2878f0f16)))) (q (q (q (w 0x11a42e58047106e 0x24544af897b03ea 0x1adc35c86bb0dc6 0x1b642a982870d7a) (w 0x1dfc61e8178808f 0x5440a40b39056 0x128c2de800f0026 0x285451c8bb50ac6)) (q (w 0x37e4b1895d078a 0x304c0c681d30ac1 0x37c244817882db 0xab43ed83d8831b) (w 0x6560ee81d7072a 0x1cf42f387df1889 0x654092812b02da 0x8a414182330eae))) (q (q (w 0x6443b5412581be 0x311c60988450ac2 0x1aec09285e90cce 0x1f7437886b70d72) (w 0x1dfc417878d10e2 0x6343bc87770efa 0x172c27180cb09aa 0x7d436c85530166)) (q (w 0x11c17f830500e2 0xf141b383e4808f 0xbf406f80471232 0x172c0388c22808f) (w 0x1dfc417882702f2 0x1bc4439886b10e2 0x7d402386e7025a 0x2f6c39a80431886)))))) (q (q (q (q (q (w 0xd72021c6d90aa6 0x2ce193804786ce 0x32e1a586cd0e45 0x10c2b98a2113a5) (w 0x288448c404397b6 0x4ae5108982824b 0x5b637185dd0081 0x2e020c6c5090a3d)) (q (w 0x1dc22741918dc6 0x74e2848be2832b 0xfda0ebc4d1089d 0x1dc0bd41d9806e) (w 0x10e39a804283b7 0x26da0eec0210519 0xa42021c04317b6 0x562119c23300d6))) (q (q (w 0x47c3ff41598b82 0x1e841e28bb88507 0x1dec06f815b0506 0x294407b80e502ea) (w 0xa1e2a98c3b0246 0xa263bd87a1051d 0x5ec151cac10521 0xaae3f88870854f)) (q (w 0x274a156ca151325 0x1ae437842b9878a 0x1e84417886f0bd6 0x6ba15ec2910f3e) (w 0x74c46f42e383fe 0xaf636c82bc83a7 0xbfe50a8a4d0ffd 0xab2143c735050d)))) (q (q (q (w 0x48c15c850905fe 0x1bc4439877f02ea 0x3dc2a982870dce 0x1cd4528810d023e) (w 0x1b3439642878db2 0x32c1a58c2b055b 0x37c15e812d0452 0x3dc0c68c2107fe)) (q (w 0x257a065c17b02f2 0x1bc411486e717ae 0x1df43d088710522 0xae436c80cb0ef6) (w 0xa1c03b85530e6a 0x74a021cbdb0086 0x10e02181f917b6 0xf92065c12d06ad))) (q (q (w 0x12742cc40df8592 0x5440041d38a3a 0x128c143c00f0026 0x28e42de82b98cde) (w 0x30b44e983c50ac6 0x10e0218bdb0e6a 0x147215ec4a31471 0x541fc42ff87ee)) (q (w 0x2f6c02189b6860b 0x4c401404396d2 0xc2e4ce8015001e 0x10e0218bdb133d) (w 0x1cc21b0c1fd16d9 0x2c4c29d43958d92 0x43455b8b86876b 0x14f21ecca0b0656))))) (q (q (q (q (w 0x2f02234c42d02b6 0x20e4147446b8dd6 0x1dec3f7845088db 0x17a435f871c88df) (w 0x12ce36585188917 0xa32268c4030899 0x177412d85eb156a 0xf0c08e8c2089ab)) (q (w 0x15862c8885889d3 0x1cba333c25b0519 0x12dc306466f8d1e 0x1bac2ee86291782) (w 0x14245f044b784b6 0x2f6c02189d08d6f 0x147424e84168087 0x3408686bb8a36))) (q (q (w 0x14e402c815c8e93 0x3c20b47578a76 0x1d8e3e788428ec3 0x1bca3a2c7450f39) (w 0x170447647658c42 0x96c236860c8f03 0x11b631485dd0dd6 0x2ab23c6c77d02e1)) (q (w 0x2b040bc47b58c8e 0xd223dcc28f0f6f 0xdf437b47d38d9a 0x109421683048fab) (w 0x1f663758be4860b 0x1f6e4b1873712bd 0x9ea3eec5091415 0x9ee30d861705ee)))) (q (q (q (w 0x1782236c30908d9 0x43428e46738ce6 0x20165d683468fd3 0x10a403cbeb1471) (w 0x29c0e540438faa 0x209605a80d09013 0x179a413c12d11e1 0x20ae36e84010cfe)) (q (w 0x105a422c4190a71 0x9841ab4849893e 0x1ebc3d5874b177a 0x12c425686089097) (w 0x213642786948963 0x25924aec26906b9 0x26761f883ef088e 0x8ea526c5b90a71))) (q (q (w 0x1bac4254aad8586 0x185c53d86189097 0x2ad6263843894f7 0x3c1fc4b138c26) (w 0x14742c2857d01ca 0x10da5b6c0590a32 0x2e0602c84c50a6e 0xd8a5c3c5f90a3d)) (q (w 0x175a5d6c2530246 0x2f4e2da8bb989da 0x10f25eac69f0e55 0x44c0c24bdb898a) (w 0x161c2904be18116 0x2fee10d8b9297d7 0x2d42606c5f310e9 0x2ca40168b518da6))))))) (q (q (q (q (q (q (w 0x2d3e0268b4e805b 0x30464948637125d 0x6d2609c27506c5 0x106c3fc448f891e) (w 0x306604083fa982b 0x308e0bf804b0309 0x17fa5c2c40f1709 0x2adc1274c2596b6)) (q (w 0x142c28f4c278692 0x30c62cd872c985b 0x1c12619c737124d 0x190c4974b239646) (w 0x192c2ef85fa986b 0x2e165c28520986f 0x14b261dc4cb0d3d 0x2e541ae4c3d883a))) (q (q (w 0x9fa5cac2770d32 0x165450a4c4380ae 0x177c53d4c458796 0x4cc3a64c478c96) (w 0x1fe423989070252 0x14b451586089893 0x177436e8c02989b 0x3146366871e9807)) (q (w 0x1462629ca2b0c19 0xbcc1e34c558a12 0x2a640ff83e70e5e 0x1cb45b98a9698af) (w 0x2eec1f14c598e5e 0xbc0684c5b840e 0x317e206851898bb 0xd225acc07316b1)))) (q (q (q (w 0x298c57b4b85970a 0x1cc57d4af79016 0x2ea610e8ba898c3 0x318e2ee86230bd1) (w 0x16b4632c4ed0ba1 0x31a609a853098cf 0x146a635c9eb10d1 0xfb4636c519006a)) (q (w 0x31c610d85d298df 0xd341a3832b03b1 0x31d607f817498e7 0x146c63bc0e707d9) (w 0x15b62b4856d18da 0x31e622384e112f5 0x1fbc1f783f10c42 0x1cbc17c81e898f7))) (q (q (w 0x31de08a8c7698fb 0x31fe08d840f0a41 0x281a640c40d12c9 0x185a503c3f307e2) (w 0x17aa30bc697084e 0x14245024c838c7e 0x2a605481c2940b 0x70e10782050351)) (q (w 0x247a642c01507d9 0x17c044844d0c92 0x1cba643c3ef07e2 0x161c4c14c898b66) (w 0x5400783ec9917 0x322e36b8c8a991b 0x323e1ce83c30359 0x2d461a38c7316a1))))) (q (q (q (q (w 0x323e1bd8c77191e 0x6ac648c20302fd 0xd1c087839d1927 0xdec64780ed01e2) (w 0x1ce44bd4c8f98ee 0x86c64bc96d192b 0x8c426a4c9982fe 0x25cc301863312e2)) (q (w 0x10ac22984570946 0x25e45f6853d002a 0x114e02f86db07de 0x259226ac0ed1931) (w 0x6143f7808b190e 0x59c2988203101e 0x1b9c1f983f10246 0x59e29183ed129a))) (q (q (w 0x326610682030351 0x6142a4808b12c9 0x32641f6817f02ce 0x59e2b68c7709aa) (w 0x59c4b485091675 0x31dc26a83ed1932 0xaac37841678ada 0x22c4b28649190e)) (q (w 0x13561f68c9902fa 0xfbc1f886490899 0x164c5f680149677 0x114a643c50912f2) (w 0x247c0d582b1049a 0x24dc643800d0a12 0x17c59d8965140a 0x114e43887f1123e)))) (q (q (q (w 0xfd41f782311905 0x1d459d4a058db6 0x25c428e840d12ca 0x5f410b8895140a) (w 0x21c441787f108a6 0x142448f893710d6 0x10ac2ef827a88a7 0x18fc4b2897312e2)) (q (w 0x247c31086490c66 0x1b9c22986f09907 0x114e07689370db6 0x114c2a78b7912d9) (w 0x10341f6896501da 0x323c63b851d082a 0x2fb464244538a12 0x14742a78965081e))) (q (q (w 0x260c2c3859112da 0x21ac19c86f10e2a 0x20b4417875910be 0x25c41188a05106e) (w 0x25e42848c8308a6 0x31dc37383f507e6 0x323c49b86db063a 0xe1448f894d0ada)) (q (w 0x1ccc4bd445382ce 0x320e169824c8a9f 0x161c642c54f1305 0x32662a2896d190f) (w 0x17c28e8b3b1901 0x80c26a817d01e6 0x14c44b888ed0246 0x202c3f88a05140e)))))) (q (q (q (q (q (w 0x21ac4348871105e 0x31dc37383f307e2 0x135664789370db6 0x1354378864512f5) (w 0x1b9c22989691932 0x15b464789370db6 0x59c1c2891f129a 0x114e1e5872682cf)) (q (w 0x13561fa83f117c9 0x3232502c3cb0e45 0x174c2908495097e 0x325c4bc821b0bb2) (w 0x59e0b3856d18ee 0x2f9612283790699 0x25b46458b871691 0x92c1f680f3192a))) (q (q (w 0x1b5c4c183c517ce 0x147a5c3c6d912e2 0x6b41f68595082a 0xd2c36983290656) (w 0x25c41e28be7170e 0x2e1e36b86d91306 0xcac0d683cf192d 0x15b41a586cd0652)) (q (w 0x2fac4b643cf878a 0x20bc43586f10aa6 0x90c48f863f0bd6 0xfd41f783ed03b2) (w 0x2d244b641d98452 0x20bc43586f10aa6 0x93c31f82d30bd6 0x3c41a38379123e)))) (q (q (q (w 0xfbc4b881d9001a 0x3c611483c507ea 0x25940ecc40d0a39 0x10c413d4c778aaa) (w 0x13544b489731903 0x21a44058a6318d2 0x25ec00a86450de2 0xfc434285f50bde)) (q (w 0x253437383f312f2 0x3cc63b8a39123e 0x3c45f2824b07da 0x2e1c37383c5079e) (w 0x25342b681671162 0x16dc39740f1990a 0x3c65f380f0879f 0x31a22f7c5950e49))) (q (q (w 0xf2439047259016 0x2c525c3c6870e0e 0x1ccc4c18be78e0e 0x31de64a896d12f6) (w 0xcec07f8c4511a5 0x163c4b64c8b863a 0xeb464a872311a6 0x19b43d88c8b074e)) (q (w 0xe5c173854f1306 0x1d643e883550dfa 0x4d4409880d0f9e 0x25a42a68ac518d2) (w 0x24141f983f118ee 0x1b9c23883f512ee 0x253418e81671162 0x3c607889370db6))))) (q (q (q (q (w 0x540b3c39d100d 0x17042de81ab0352 0x25e43838c45176a 0x39c08d83ec88e3) (w 0x201c2e1800e8a9f 0xac4159839d1746 0x1c1c4bc81ad0352 0x24161c58a2e8cdb)) (q (w 0xf461fa83ef07a1 0x147a4bbcaf1106d 0x7fc2a781cb0062 0x1c8c365870b035e) (w 0x15b42ca83cb07da 0x2bc627885d68a9f 0xe1c37d86590d15 0x323e3ac883698ef))) (q (q (w 0x27c40ba4c95867a 0x19b264ccc6913e3 0xfb62b683ed0a9e 0x147406784590129) (w 0xf9c37d818118ee 0x14f2067c38907ca 0x15444b48965084a 0x131429e454f8a8e)) (q (w 0x31de4b4866d8a76 0x5d43bb880b13be 0xdf449b80ff0a9e 0x33c458812d0dee) (w 0xfc42c3896d03e2 0x67c47688d30946 0x39c00682b10346 0x128c00a80ed01e6)))) (q (q (q (w 0x80c0d540cf92f2 0x67e1c483e7041a 0x7e42a789f10a61 0x25b20d1c3f307e2) (w 0x1bb407f81a30b0e 0x165446941a3826a 0x31dc07680f30346 0x22c437b837d126e)) (q (w 0x128c00a80cf033e 0x3cc4bc87230e42 0x20f44b640cf81da 0x542c88a50833f) (w 0xe2437b41a38b7e 0x33e38380ce83e3 0xe741e583891925 0x27c63cf82908a9f))) (q (q (w 0x33c07680e70a9d 0x7e42a38c988a9f 0x4d437683f307e2 0x14ea0cfc0ff033e) (w 0x24dc0cf89690346 0xf2c1e288d30356 0x33c1ce854f1162 0xfb407380f301da)) (q (w 0x25fc2b6894d12f2 0x127428e40cf81e2 0x74c28d419f8a36 0x25b439b897a8347) (w 0x7c445841d39306 0x3c40f8897e87db 0x15b61c3891e8a9f 0x279263bc3870ded))))))))) (q (q (q (q (q (q (q (q (w 0x33c0e94c938862 0x1bac31a84d483a7 0x326e602897a9933 0x1cb264ec62d12f5) (w 0x1b746024c9f8746 0x192c3794ca192e2 0x329610a85d49947 0x25fa653c5850a41)) (q (w 0x32ae0788ca98de6 0x18244b9864b1935 0x20fc37e872b0d1e 0x2034407882f0fa2) (w 0x18841fa83f307e2 0x301453284d49937 0x25ec4b9891f195b 0x259432b86510cba))) (q (q (w 0x1bb464d8c690a96 0x326e31083f307e2 0x217c30486fd1669 0xfd41f983f114c6) (w 0x20ec5ce87d0966b 0x301432c891f09aa 0xfcc3758b35105a 0x25a42d7862107ea)) (q (w 0xc744c186df1936 0x2e764a688b1126e 0x3fc469858914a1 0x2e744b94caf81ee) (w 0x32ce3258cb192f6 0x32561e882311929 0x325448f86531961 0x25a46578cb312e2)))) (q (q (q (w 0x1b7c65586211936 0x260c4a68937063a 0x74c2a788b1019e 0x20b2067c0f112fe) (w 0x2594602854b0e4a 0xfcc1f8865112f6 0x18844c186dd0bc6 0x1f5406741d38dda)) (q (w 0x14e2067c0f112fe 0x1b2c39640f18a12 0x2de40ab87568a9f 0x33c00885af0a9e) (w 0x16429d472582d2 0x192c4b947578a72 0x178457481ae9957 0x4432b86511816))) (q (q (w 0x25ea605c7570ad6 0x13544b9864b1942 0x1fb43f5882f14c6 0x25942a88077089a) (w 0x1c944b685091816 0x25341f7897907e2 0x1c964c18621019e 0x2ba42b585c1035d)) (q (w 0x2ba600885090eae 0x247c32c86530bc2 0x178606789790e4a 0x4440d481cd0f01) (w 0x15ac2198013033e 0x53428487570a7a 0x444bc85e11162 0x15ac23845e1819e))))) (q (q (q (q (w 0x33c2f085090eae 0x178624f868a88e3 0x1bca392c5090ead 0x143c009447188e2) (w 0x295429e853f097e 0x1e06026805708ca 0x2ba436486110e55 0x11c437589730de6)) (q (w 0x174a238c0cf129a 0x6bc0d38569041e 0x304289420f82c2 0x8042e9858d0026) (w 0x327c0088979035a 0x29562b7872c8c23 0x8542e946118c22 0x6bc0d3856915d3))) (q (q (w 0x33c0088c9f0c22 0xfa41c383188c23 0x8542ec84f707ce 0x163415882b3073a) (w 0x16dc43281af0352 0x302e00889790ad6 0x2ed44b881d30de5 0x15c0a38b031162)) (q (w 0x327c308820f00b2 0x33c008894d1816 0x260a0e9c47112d2 0x83e4bd8bb50e6e) (w 0x25b2308c6890499 0x2cc2107c1d3041e 0x19444b2854318f6 0x1bcc37683f307e2)))) (q (q (q (w 0x74c4b6820f0b36 0x74e2388969129a 0x152c22689e718d1 0x247c458864700ee) (w 0xfcc1f883810706 0x174a107c6ed07de 0x20cc60242018402 0x2fac2f986f29663)) (q (w 0x51c0f44beb93fa 0x5e2602c0110386 0x32742234c0b80e6 0x82c2eb8c7b899e) (w 0xfc4634880f0fde 0x16d437683ef07e6 0x30460288b10a96 0x162400981a90b6a))) (q (q (w 0x444bc85690b0a 0x31ec2ec40c192da 0x31a440787ef0416 0xfbc1f983f10a96) (w 0x8145114c058dda 0x2f52511cc051162 0x12fc0d782b30746 0x442e985d90ad6)) (q (w 0x15ac27e85d0980b 0x70c10c847d08f2 0x15ac10a81a88387 0x86463d85d08433) (w 0x152c634880f0fde 0x288c60281c31162 0xfcc1f8843f0182 0x25b4376801107de)))))) (q (q (q (q (q (w 0x4a060c96912e6 0x174427984ed14aa 0x444bc8c050432 0x70e060896512da) (w 0x4c27688650bad 0x15a40d4858d0372 0x25b400889790386 0x2ed20dcc0c112ca)) (q (w 0x1b7465641c38b6e 0x19744b8897b123e 0x1bcc4c186210cae 0x3044b281b90386) (w 0x25a437680cf12da 0x74c4b9894d08e2 0x151c12d8ac48183 0xe1c49b88b1123e))) (q (q (w 0xfcc1f8837d0712 0xfc42a38c688373 0x284210cc6ed07e6 0x22c404081470372) (w 0x135442088110432 0x1bcc310865d123e 0x11c44b486ed019e 0x3040e98973129a)) (q (w 0x18840dc86fa9423 0x14d4407883f09aa 0x4f41f883f30b42 0xe1c51741b98dda) (w 0x23b40dc891f1447 0x253423889691422 0x6e606081d312e6 0x326442087f118f1)))) (q (q (q (w 0x150c1f783f10c6a 0x28be1c586f69423 0x31e252ac2191162 0x1fbc64e83ef07e2) (w 0x284448f8a55101e 0x25a40dc89650a86 0x74c4b9894d08e2 0x14245f840c18182)) (q (w 0x1c2c2b781ac8373 0x14240888a5283a7 0x6b40b3801288e3 0x1c1c008856b0b86) (w 0x284632486f082cf 0x6a41ce85691429 0x1cd44c18c45034e 0x31140b38bb48353))) (q (q (w 0x25e439a81a91306 0x3044bf80cf0022 0x15ac10585d282cf 0x1c8c1ce81ad034e) (w 0x74c0b3896d0b0e 0x2852067c0cf0022 0x25b4067858f0796 0x1b2c3ab40cf82ce)) (q (w 0x69e5b1872682cf 0xcea0d4c5b11801 0xaac59d41d3863a 0x2de2155c6490de2) (w 0x33c642458f8a12 0x1752060c0c112fe 0x16dc2ea40cf8b12 0x2b162848c5e94ab))))) (q (q (q (q (w 0x148250bc509142d 0x2de608b8b3b881a 0x3d25f8c21b0bb1 0x514083832b0a22) (w 0x22c410288ec820f 0xfcc1f88c69140e 0x281e26285d0840b 0x1bc2600c63f0de1)) (q (w 0x143428d4c058dce 0xe66284839898f3 0x300263dc0131919 0x25e463d4c018dce) (w 0x323616c868c98f7 0x4aa64ec50d03b1 0x1ccc4c1412b8e66 0x25ec2c3812a993f))) (q (q (w 0x31ea095c97b193e 0x174a64fc5a70b5a 0x1c342b84cad8b52 0x304657c50b0b52) (w 0x322c39f82049963 0x86c2d788b112d2 0x28541d385d90ba2 0x12fc260872e840b)) (q (w 0x1cfc6578c7a8e7f 0x161c50182050932 0x3044bd87331306 0x24dc36d894d0dce) (w 0x1d5c1fc412b8256 0x322e2848b0a840b 0x14fc0a6814518dd 0x152445889690a12)))) (q (q (q (w 0x13b425e89650aaa 0x16cc64385d1097e 0x31ec10d8b2c98df 0x15344b288b10b52) (w 0x4ac6378c870a92 0x32bc2d78968995f 0x32ce365871e995f 0x32d624a84990a32)) (q (w 0x32d463d850b14d1 0x32bc2e88c8514d3 0x4ac64380c118de 0x31be1c186f68257) (w 0x2852642c58517e1 0x162c2ec86f707be 0x1bca643c12b12fe 0xc742d789691936))) (q (q (w 0x1b7c4a6812b12fe 0x321c2c285d11306 0x1762642cc851162 0x1f5449b4c878b0a) (w 0x3216095897f190a 0x135264dccab12e1 0x16242ec4cab8dd6 0x22c265bc215195f)) (q (w 0x32dc46980ff0712 0x24dc18e86e1192a 0x25cc325897106fa 0x4ac4bf894d1956) (w 0x1bdc2b6862114c6 0x25fc379812b12fe 0x4ac654456d8256 0x1c1c58d88ec91a7))))))) (q (q (q (q (q (q (w 0xe244588b9d0196 0x96c26a88430f9e 0xdf449b831d0dd6 0x25fc46986210dee) (w 0x21d226ac94d0256 0x19645ce87070b0e 0xdf426a891f0716 0x25fc4698c850dee)) (q (w 0x57429d44d58256 0x1c9428487490412 0x175c22584e5112a 0x25a44588c9f00ee) (w 0x24dc37b820f0706 0x25944b8891f152a 0x25cc328864b0ca6 0x20b4469862109aa))) (q (q (w 0xfbc1f8856d0fd6 0x4ac4bf894d07ea 0x1a32107c97b190a 0x15f42b844d585ae) (w 0x234e2be8cb08adb 0x3264129861f12e5 0x1fac3d28a63051e 0xc2403a844b0fe6)) (q (w 0x25ec4b288950c8e 0x13b427884c1097a 0xfbc1f888d318f6 0x234e10784cf129a) (w 0x94c4b98b031941 0x20bc531828f1932 0x1fcc3f687eb0f4a 0x191c18480750896)))) (q (q (q (w 0x12f44bd8965112a 0xfc463d84ed09e2 0x23b638884cf07de 0x234c36486cf0ad9) (w 0x25fc10788ed0182 0x21d22b6c94d0256 0x25cc581861f0d92 0x298c1478c9904a6)) (q (w 0x112c3f987eb0f4a 0x259444a830900ea 0x13c426084bd12f6 0xfbc1f88c7b09da) (w 0x11f453448d3899e 0x1bcc310858711a6 0x260c10780c1129a 0x306095897f0ada))) (q (q (w 0x30425f85a918f5 0x2cc436340c1841e 0x1b8439686fd0e12 0x19644b989710dd6) (w 0xc7437986210ca6 0xfd41f98381126e 0x4ac4bf85a912f6 0x1bdc060891f129a)) (q (w 0x1be22b6c12b12fe 0x2cd43f546c78ca6 0xc7437080730896 0xe041c589371162) (w 0x25c431083ef07e2 0x194c4b986eb0cb2 0x259444a86f30dee 0x31ec27684bf09e2))))) (q (q (q (q (w 0x4ac4bf894d0ada 0x30448f820f099e 0x4ac63b897e8183 0x15b624b8cb48703) (w 0x15b4469cca11305 0x298c64c8973186e 0x112c3f687eb105e 0xe0448f864700ea)) (q (w 0x25fc4a683ef07e2 0x126424a84cf0256 0x22544bd84f312ca 0x30610780c109ee) (w 0x24dc64c8a951935 0x1bdc1c58383123e 0x13844ce85511162 0x25341fa83ef087e))) (q (q (w 0x1fbc31080c112da 0x25ca095c83f1066 0x1974328891f1956 0x253441f812b12ca) (w 0x1b841e8412b8c42 0x22c410c8042841f 0x3044b6894d0706 0x83c49b82198dee)) (q (w 0x25c4655883b105e 0x194432b891f12e6 0x203c310894d0cba 0x203c10c420f8256) (w 0x31bc458412b8256 0x326442087f1154e 0xfc4095864b12e6 0x25b41078965129a)))) (q (q (q (w 0x2a9c1f6412b8182 0x326442082198fe2 0x25b4107896507e2 0x20d21c0c94d0182) (w 0x192c4b88a950432 0x4ac49b838112e6 0x25941fa83ef07e2 0x4ae060896d041e)) (q (w 0x234c304868f1591 0x1fb43f5882f14c6 0x28bc4588551133a 0x138431083f507e2) (w 0x3044b6820f12ca 0x194c4b986eb0cb2 0x1bcc4a6812b123e 0x9ec3c0861a8257))) (q (q (w 0x83e2ef86510856 0x117a095c12b12f5 0x53429f8081097e 0xe0621c85388433) (w 0x67c2cc847d0ac6 0xe2e2848bec8707 0x4ac4bf80c1192d 0x4ae287853a8183)) (q (w 0xaae37285490555 0x1b3c2ff8c830bf5 0x1ccc5fd898287a3 0x42464e43ed92f2) (w 0x52c040818287eb 0x1ce41f6896c8897 0x21ac37843ed92f6 0x3041b883ec8f03)))))) (q (q (q (q (q (w 0x2256174869487db 0xdde06083770ded 0xdde1bb83ed12fd 0x280a1f6c5870a31) (w 0x20bc3c048d38b0e 0x23b6168824c8f03 0x247e1b482451511 0xd124a6c9f906ad)) (q (w 0x1d9a4b2c2450652 0x13c21e4767861a 0x25ce22e8467098e 0x98a4bcc0370499) (w 0x2676304860d05d2 0x2062534c20b1705 0x23040078013002a 0x1434086874e9033))) (q (q (w 0x13b427980128e9f 0x18c432189be9183 0x2a5636d86f09513 0x237a598c9f906a9) (w 0xa1a59ac0ff0b2a 0x7b463a4287938e 0x164c2c18286938f 0xcc01482989707)) (q (w 0x29362878a4c973b 0x28da344c6890c01 0x2fdc11e4a378b0a 0x1eac3a58793027e) (w 0x133434f423d8f5e 0x1b345b3479385f2 0x5d461f86f097f7 0x29bc515852c986f)))) (q (q (q (w 0x10744ee4c7b883a 0x107430649dd80ee 0x320e11382230dd2 0x313a642c6790bd1) (w 0x1ea2627c2210446 0x15c55d47a9823e 0x1cd44864c9586ba 0x326639c8914992f)) (q (w 0x5ea64dc3091789 0x3b40af4c3f987e 0xc9c3d44c9d84de 0x1cba650c369193f) (w 0x166c2974ca98b36 0x32c633c89149957 0x2452592c2771649 0x86c1f34cb58c8a))) (q (q (w 0x32e62f5890e996f 0x32ee39a8cb71219 0x1fda64ccc99122d 0x1fde4328015001e) (w 0x245c65ec7331229 0x1f2c41f860a997f 0x330e36983489983 0x88c3788c6b06ad)) (q (w 0x161c0924c6b844a 0x1bcc48b41258e22 0x331e09a8356998b 0x76237dc6590df5) (w 0x2f444724cc98a12 0x239611282230196 0x3262665c6b30a5d 0x496092890d0faa))))) (q (q (q (q (w 0x32a2666c13518d5 0x1b2c2a04ccf8d1e 0x86c1f54cd18e62 0x335639b890c99a7) (w 0x245c09287331231 0x3332092c9150faa 0x45c5764ccd8a9a 0x14341ec4cd78436)) (q (w 0x243c33c8bfc87b3 0xde41db896499b3 0x336e0fb817a92cb 0x44419f83b11195) (w 0x1b7c110822501ee 0x101266ec1251202 0xc2f585e90cfe 0x240436f82270442))) (q (q (w 0x286c48b467f824a 0x2bb250dc6210c7e 0x19fc50d88ff070a 0xcf408287750fca) (w 0x8941d888cb041a 0x1b7c11080070006 0x5a441781251202 0xe4848a5719ba)) (q (w 0x49448086df0671 0xc1128a570442 0x337448481d9121e 0x131c21b400394ae) (w 0x24523bac619000f 0x5fa50dcc6b0c86 0x245c2a48a1b0246 0x49448086df0dee)))) (q (q (q (w 0xbf41f44a1b841a 0x1bc443987a5178a 0x245c47f85490c92 0x1b7c50d8389070a) (w 0x286e10681251202 0x245a635c3711975 0x240c1b88c6b0dee 0xe9c1d888cb1436)) (q (w 0x88466e80030672 0x1b7c3e8850114ae 0x89411381251202 0x243c6588bfc8007) (w 0x240436f86210cb2 0x336250dc6f5024a 0x31ae09289010dbe 0x19fc658c1d9121d))) (q (q (w 0x1f44280882f0fc2 0x295c19e80f7044e 0x1b7c4848221044a 0x76233fc1251202) (w 0x162464b4cbb8a02 0x89c3e885010a36 0xcf407f88cb01ee 0x8841128a570dbe)) (q (w 0x1bdc48b81251202 0x147a64bc0031152 0x2eac2f54cd9881a 0x18fc65889089757) (w 0x19fc3414cb18c92 0xaa41528cbb18d6 0x2f146278909105e 0x21cc3d2828d00e2)))))))) (q (q (q (q (q (q (q (w 0x3dc658854d0de2 0x14041b98917067a 0x49448086df0fa2 0x8841118225044e) (w 0x22a464b836f11fe 0x32e2152ca570006 0x88428e81d907fe 0xe1c50d42a9844e)) (q (w 0xaa44848c4f11fe 0x1e8436f8ccd122e 0x240409a83570f96 0xaa61128223024a) (w 0x19fe3108cb11989 0x32fa341c2150bb1 0x188433f88ff143a 0x240c19e80f70552))) (q (q (w 0x140400188a9054a 0x89c11082250fa2 0x295c09289010dbe 0x1c5419c4003905e) (w 0x240436f8221044a 0xe52b8003024a 0x245c2a68cb51529 0x24041b7837311fe)) (q (w 0xa96001886b024a 0x88c1528cc71205 0xe00187c9044a 0xc4548389197d) (w 0xa9624c85fa8007 0x32f448b80030ded 0x8941118cc68007 0x19fe196835c8553)))) (q (q (q (w 0x1a2a38ac3a714c1 0x232a16cc4a705b2 0x1b2c28f4a1b8b2a 0x232c2ca85ef143b) (w 0x3fc1d3867707fe 0xce45fe85eb01ee 0x20ec3ac882f067a 0x24443708a6f1086)) (q (w 0x19643298909121e 0x88411282230cba 0x24640928901044e 0x88e37986210006) (w 0x3fc1d38a1b0e4d 0x17a419e83390cee 0x286e1b986f68bdf 0x88e1118a2f1151))) (q (q (w 0x1f2452b882f0bdd 0x1b840f888a90552 0x24041138221044a 0x246450d8903024a) (w 0x89e37986210006 0x22341c4821707d5 0x2f1464d88a905fa 0x210c3e787a50552)) (q (w 0x245448889091906 0x89c487864b0cae 0x286c481822311fe 0x2452111c6f30c42) (w 0x88c64c42278c6e 0x17be25f85d88553 0x1fde2d489130fed 0x1a14487822717f9))))) (q (q (q (q (w 0x2b245da84cb0fee 0x240436d8a030cee 0x1f044198587024a 0x161c50a83a70672) (w 0xc48c8221044a 0x240411189170db6 0xaa44864003824a 0x286c48140038006)) (q (w 0xc37289170dda 0x162466a89188007 0x3fc28d88cb0b2a 0x2454092890101ee) (w 0x88e001890b0a12 0x313c3ce89eb11c9 0x243c48c86571212 0xcf435786e10dbe))) (q (q (w 0x89437986210446 0x2404001890b0442 0x1bdc1b98903024a 0x1bac3518bc08447) (w 0x243c48886e118c6 0xdcc32b86511206 0x240411086f70de6 0x313c4848915024a)) (q (w 0x1e843dd8a63178a 0x49611187c11066 0x10ac107835b1605 0x243c48489110732) (w 0x18ec323862f0df2 0x244c14081250c42 0x49648a80031216 0x4960928c7711fd)))) (q (q (q (w 0x49609281f11151 0x242c39c8b151219 0x1c1c09289170006 0x162c0d34003922a) (w 0x32f40018918834f 0x1eea001c125122e 0xddc45841258eba 0x8862538c8c841f)) (q (w 0x5b20c8c6250321 0x1b64600416d8c4a 0x896284866c8447 0x30ba113c6e11051) (w 0x1c1c40342a98c4a 0xdde3768c6886b7 0xfaa1ccc11712d5 0x1ba457b44a7861a))) (q (q (w 0x120e37084828b17 0x2e12351c6ed1299 0x18a423546af956e 0x1d26286874888d7) (w 0x1fde49880831301 0x17aa403c23f0cd5 0x20a62ee82310dc2 0xc1d483af182d)) (q (w 0xc07e8bf49087 0x2c6454188b4911b 0x18943c088289153 0xb640e547818dc6) (w 0x21f454a48b18e4e 0x104542487d8db6 0xce4170839101ba 0x2a341ab828b067a)))))) (q (q (q (q (q (w 0xc743e787a50eb2 0xb86001825b0dd6 0xb8414582bb0671 0x96c18e87a50eb2) (w 0xbac3a2828a85c3 0x96c375862905ca 0x3743a542e588d6 0x17ac1ab80230082)) (q (w 0x295c41789eb067a 0xc74370879f0f3a 0x1bac2ee834f0182 0xc12d86290462) (w 0xb8400d833c8047 0xd3c060831d0eb2 0x110c24684048083 0x20dc2f585e9003e))) (q (q (w 0x1f9c011828d0082 0x18a430686e10f5e 0xb942ee86eb04b6 0x11ac3348231063a) (w 0x141c3fa401f8006 0x1f8c20240238e06 0xb8624680dd8ff2 0x7c17080231839)) (q (w 0x17a4221848d057e 0x1b8402088370bd6 0x19a425b834f0182 0xa3401f828b08d6) (w 0x1bac12d86290c1a 0xcf200fc0030bba 0x127c39340238472 0x27ac40586a28083)))) (q (q (q (w 0xb8627c85d8857f 0x152c28281290a61 0x17aa172c6e9083a 0xbae370833d191e) (w 0x110e01b85f7082d 0x12de37286e91381 0x1774283c41d0c11 0x1c0e09a81768d47)) (q (w 0x14ba3a2c03d04c5 0x107429847e38252 0x19ec2f347e78dd2 0x1fd636086b30802) (w 0x146a465c76306ad 0xc941ab48e5948a 0xafc43448ff8272 0x24062a681350446))) (q (q (w 0xe0a481c21b0309 0x2dec14c8aaf04da 0x68c10183e10902 0x2c0c28c6d0302) (w 0xf0c1e283270112 0x282c08b8243069a 0xe0e1bd87a90da6 0x11fc1fb85990a3d)) (q (w 0x1ce44e9490988ee 0x24365fc89d09217 0x24844db863d131d 0x242e39a890a8c7b) (w 0x254a487c6990c39 0x1cc2488c6e50dce 0x1bb44d049138d32 0xa6248ac91112c2))))) (q (q (q (q (w 0x1ccc4d6491784d6 0xf14490c9b11233 0x25ae3b383e4929b 0x26ac4a683470652) (w 0x26ba4a6c37b022e 0x25aa4a6c94d18de 0x147420b89051396 0xd1c3698329033e)) (q (w 0x24161bd811717ca 0x24324b5c73713a1 0x253448283c518de 0x245c15a49058706) (w 0x2424240807f0ece 0xf0c369832b0346 0xd241e083c5076e 0xe0c1bd8117069a))) (q (q (w 0x1d9c1bd83e49213 0x83419481a30902 0x1b4c28e83f71846 0xe0c1bd83470656) (w 0x67c3458721022e 0x45c1a386cd0da6 0x242411f824506f6 0xf14485894c8347)) (q (w 0x2c1a0d1c1a3120a 0x263a106c61f0ce2 0x174a1c1c4e709c6 0x16bc2a044818bde) (w 0x139e138835c89c7 0x20bc241454186de 0x43444287488bdf 0x12c027853e8e43)))) (q (q (q (w 0x4bc2d1852e8e93 0x13dc278800e920b 0x245e0018afe9213 0x211a4a6c00316c9) (w 0xc12b48478006 0x1cf6001873c84af 0x1d02004c0030011 0xc3a647418006)) (q (w 0x1d0e00187428e9b 0x1eba3a5c0030e95 0xc52747af8006 0x1ec600187b09397) (w 0x1daa3d5c0030f55 0xc3b6476b8006 0x241e00189068edb 0x305a3c4c0030f11))) (q (q (w 0xc60f4a2f8006 0x29860018c06949f 0x212a541c0031779 0xc624484b8006) (w 0xe001823c950b 0x99211ec5630b89 0x1eba546c74b0f36 0x8c44924af78e96)) (q (w 0x4c4104aff932e 0x26ae4d58015001e 0x2062583c74d08e5 0x1b0c3054b198b02) (w 0x21a43e78a6306ae 0x1ce445c4b6590e6 0x2e164618a210b0e 0x2e165c287d51189))))))) (q (q (q (q (q (q (w 0x144628881530a75 0xcf2020c49d0081 0xac14d453b8462 0x7dc4644bbd853e) (w 0x3cc58b4bc183e6 0x2c5e1b8835e81e7 0x1dbe3b7881b0af5 0x2a8a5e2c37b17c1)) (q (w 0x16743fc4aa386d2 0x9a45494be58b3e 0x2dba549c36306be 0x1482089c11306d6) (w 0x117a5fac40f022a 0x2ff620785210052 0xd52600c11f0a3d 0x301e18e86ed026a))) (q (q (w 0x2d4260bc2310521 0x6125a8c1171846 0x5e260ec18301ca 0x16bc2eb4c1f83e6) (w 0x14241c04c2f8436 0x19d43954c498e4a 0x96c48046718ce2 0x240612d828e8ceb)) (q (w 0x310e1ae8c4306bd 0x1c124bbc9770bd1 0x45448147059456 0x26aa627c08b1457) (w 0x10742234c698e72 0x320e66b81a298d7 0xc741488a7d0671 0xafa646c6e10462)))) (q (q (q (w 0x1c41474c97826a 0x326e03b8b569933 0x25e62fe89790bf5 0x14ba658c4150c01) (w 0x39c1fc4cb58272 0x14241f64035806a 0x161c2848c6c81cf 0xb0416285e89973)) (q (w 0xb1620e8b228583 0xb12591c0770521 0x10e2162c80b14c6 0x1a4c3c44cbb80b6) (w 0x2a4441c8b76997b 0x26743a5879a9073 0x179c55984468f37 0x2ace2c58776933b))) (q (q (w 0x32fe11886e10671 0x1b7c2ee82311909 0x33162c48520990b 0x179a663c0330499) (w 0xce2556c5eb155a 0x210c5178ccd863e 0x95e12b860c9087 0x642275cc1b09d5)) (q (w 0x114212ec25d0846 0x9643a14a2f80ee 0x4cc3a64c1b8f56 0xdbc1f54cd58252) (w 0x9943b6879699af 0x337608d8ade8edb 0x41639e87730209 0x1dce030813302ed))))) (q (q (q (q (w 0x33543a684230a61 0x2dde1428b7699ab 0xa3414882df04cd 0x337e038829085bf) (w 0x23ca5dbc3c5176d 0x24fa670c1ff042a 0x338e474894b0386 0x231a672c3230f5d)) (q (w 0x258a5c2c8ad170a 0x6c0ee4ce79576 0x33a63cb82de83bb 0x23d64d281c311e9) (w 0x1eaa675c37102fd 0x3332180c3070602 0xeac38e4ccd8752 0x28844d84ced8e02))) (q (q (w 0xdec1a64cef927e 0x180401788ec99e3 0x8ac1d68336805f 0x33ce09c875a91db) (w 0x19620f80650899 0x1d6a307c25b0c1d 0x2f2a3adc187026e 0xdec65b41398272)) (q (w 0x32de343824c9797 0xefa15ac6710569 0x19c454343bf8ce2 0x2abe3388aae950f) (w 0x2e3a1e3c671078d 0x19c41de4b8f8ce2 0x2be63388af8877b 0x2eea007c671001d)))) (q (q (q (w 0x19c40094bbb8ce2 0x5633880148027 0x1d82432c67110c9 0x19c45b647618ce2) (w 0x2e4e3388b9296db 0x316a182c6710609 0x19c462b4c5b8ce2 0x2ea63388ba898af)) (q (w 0x23023b3c6710ecd 0x19c448448c18ce2 0x2a963388aa49213 0x217a338c6711525) (w 0x1a644e7485f8646 0x1ffa549c72f07ce 0x193454341418282 0x1c0442f4cf58bbe))) (q (q (w 0xc9c5b38c428e03 0x5e007801690bf 0x205600780151029 0x3c5b3c0150ffd) (w 0x310e27984ed1182 0x3c00a8013102d 0x33de047845e902f 0xfac1868aaf07cd)) (q (w 0x236410588c899f3 0x4c00b4ce199c2 0xab41af4017802a 0x33ee3b383e2855b) (w 0x1fea67ec3bb0ecd 0xfaa3fdc00f002a 0xf9c1dd8cff8ece 0x340e2ee85e89a03)))))) (q (q (q (q (q (w 0xe941ae81df1939 0x77e33882b5065a 0x2d9a1d2c65b1849 0x14c25b3c00f0026) (w 0x17742f54c25883e 0x2e8e63e8ba2993b 0x17b2612c13f1849 0xee467f4d058cf2)) (q (w 0x2ec06843b987ce 0x341e09789c699ff 0x30da684c20b11d5 0x1b94685c12f03da) (w 0x24cc0e188e69a1b 0x2a8e1228aa29a1f 0x77a66bccfd19ad 0x77e1f2830d0626))) (q (q (w 0x1ca267ecce71295 0x344621e84c5098e 0x2ed456484cb0b89 0x16432a843c9a27) (w 0x16cc2e6845f08ce 0xe9612283a48b9b 0x2d9a3d9c6ff0f65 0x345645184f109ee)) (q (w 0x20523fdc0130ff5 0xb9c13248158026 0x33ea09cc8ff0272 0x7160e282658336) (w 0xf8c25283170155 0x70613281c50382 0xf9a0e2cd0912a9 0xa82132c20b19ae)))) (q (q (q (w 0x9144b2865b0ece 0x9ac03f8298894b 0x2ef4128829a99af 0x5540a78980977b) (w 0x1dd63ba861a99f7 0xee2431c86313ad 0x29240e043b9842a 0x21620e0c3c313b2)) (q (w 0xdda4ecc4f109ee 0x4d40ba4a4998a6 0x34262da885898a7 0x180a68bc5bb10b1) (w 0x1a1c15a46038d1a 0x346620c85348d0f 0x346e044807f0ffd 0x34762fe849f0d19))) (q (q (w 0xd34194823f0569 0x97c3054d1f868e 0x22141fb4d218d26 0x11bc0bc43a5874a) (w 0x348e3f7844e88df 0x34962d485b310b1 0x50268bc5c31a2d 0x12f421e4141828e)) (q (w 0x2c1a0a3c46308ce 0x1ef40ba4d27883e 0x34ae12983569a53 0x34b60a781550ffd) (w 0xd5c697c2e714c1 0x7cc4504d31980e 0x34d61b783b89a67 0x1cfc42c870d1635))))) (q (q (q (q (w 0x82c2e985d7092e 0x20ec2834d378b6e 0x1ba437689589a73 0x8062db82009a77) (w 0x2c1e2118421160d 0x157c69ec2031a01 0x77a69fc8c50502 0x77e1b78d010e0e)) (q (w 0x108c2c5877702e9 0x298c00f4d418266 0x2a3e547852e9a87 0x2cf64d38b3d1349) (w 0x351612c841f1585 0x255a02ac055086d 0x350a6a3c9510cae 0x17a441b882d0f4a))) (q (q (w 0x350e18e85dd0462 0x1c1c39584cb1769 0x166c382860e9a93 0x1c1c3958bb50d1e) (w 0x9ea382c41d0dd2 0x7ec5504007800e 0xa443cc83009543 0xeec5dd4d4b85be)) (q (w 0x353610383e707d6 0x211a151c2a302ed 0xdcc49a484791da 0x1c5424148ed86fa) (w 0x195c3794715866e 0x141e37485069a9f 0x5da6a8c2f70d3d 0x158c42c4d538f7a)))) (q (q (q (w 0x2e3c51c8a150946 0x2ed45648d490d32 0x17ec65b85fe9aab 0x26e431c89d0996f) (w 0x356618683e49aaf 0x248a5b4cb691821 0x1d9c14f4c11973e 0x357634c8ac89ab7)) (q (w 0x357e4d686371349 0x28545da85631a25 0xe1469e8d010436 0x358e34c86189ac3) (w 0x6d60da809d1299 0x1872055cbbb0155 0x4bc47d4427884e 0x25366ae8b8e8c3b))) (q (q (w 0x1ad43588cc106ad 0x9961b782649983 0x5400780130ff9 0x4d409781c48ffb) (w 0x35760ef895e838b 0x2ef61b782691779 0x26ca6b2c7bd066d 0x358a6b3c9b70c56)) (q (w 0x2a2a552c2b5154a 0x18a4681440b8816 0x340e68b8bb49517 0xb264bc82c90bf9) (w 0x95e190831f04ad 0xa1a18fc69f1591 0x25e65da85bb0b86 0x1c7a343c70b0d0d)))))))))) (q (q (q (q (q (w 0x5e22cbc6850b2e 0x126443a406180c2 0x1c8c34387269ac7 0x352418f43bf877e) (w 0x1a1e3748b96863f 0x1802393cd630e3d 0x15740c942cf859e 0x15761ff8cb68327)) (q (w 0x32f2592c6991649 0x8ac19c4b978d22 0x32f634b89ee996f 0x35120d7c56b035d) (w 0xc45ef456b827e 0x44e19381128063 0x1fd2414c6291051 0x1bb447f47f58c72))) (q (q (w 0x2f7e1bd8c8291ff 0x74a602c6db1809 0x1b643c041d38db6 0x241628189048f03) (w 0x1a8a011c6e10045 0x153438146a38dd2 0x240631989009907 0x183a508c6db1421)) (q (w 0xc946794d458dd6 0x32163118c8499e7 0x12923adc5050eb5 0x1b7468244a586f2) (w 0x33e61bc8cf89a0b 0x3482612c6ed1849 0xe1469e4d218dd6 0x358e1b78d009a7b)))) (q (q (q (w 0x217a162c6e90589 0xde40e0485f86ce 0x2c1e1f88b068383 0x2e5a660c6eb1981) (w 0x1ba46264b978cd2 0x20e63148838989b 0x2a4a686c0ff1a19 0x1409c4a938416)) (q (w 0x4e63148d42800b 0x7a547c6ed151d 0x1ba466a401f8462 0x272e0f789ca99ab) (w 0xa542c54b1509 0x189c35140038dda 0x33ce2828cf28d47 0x7026a1c3711725))) (q (q (w 0x153468641c183fe 0x2a4e2db8a929a1b 0x4e2002c6ed0009 0x1dc38141398dc2) (w 0x191c31a89be8e07 0xd5c2928d449ad3 0x149612d87c91076 0x34226b5c6cd06c9)) (q (w 0x76c4984d098b56 0x35b63b1860c83b7 0x2ee26b7c22f0679 0x1b0c5614d718b66) (w 0x292609a86ed1492 0x218a6b9c68f08d5 0x29ea089c36b0226 0xdae2ef864b0d2e))))) (q (q (q (w 0x218e3158633125d 0x29ee49386451359 0x30465cf8c351821 0xd7a61ac5a91769) (w 0xdd43384d758da2 0xef45ee82b486eb 0x253e4a78d66877b 0xa1a5eec6c90e45)) (q (w 0x18ac4c64d678b52 0x19044a04d77931e 0x20bc38a4d799236 0x5d238ac23114ae) (w 0x14cc0ba49f393e6 0x17be52b85ee8a67 0x21d26bdc6f313a1 0x16443fd4d7d8e12))) (w 0x14345294d7f8b02 0x35344794d818216 0x360e0fb81ed1136 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(2,93702598165064096694992915),(3,4848070369274782622717381442863238),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,981897982156111924),(15,7261835529744121302002566739337220),(17,11363649242107861958661),(19,130868728892618215167950853),(22,6789217058628868055173),(23,71335072983970160288530573),(24,108313439338637),(26,896324638145159302),(32,139101979844796),(33,8412530502476195242009),(35,100617462104230),(42,963883583378350223),(48,84628054184646193696653319),(50,812120101089538250969568321543),(84,4462669916623847844076646281920645),(85,7527109348922510909572),(89,12282405030),(96,1491011),(97,113260906021007),(101,93696104699460626340372505),(103,1013431975908999325),(110,262470492037476336092465086468),(111,103366442459301),(113,130869245464505973024653331),(115,139103322169540),(120,14899929286),(121,116010960257179),(130,19948309149407446254534660),(131,968373436022988947),(135,99517748977817),(137,9150616485492067344504),(146,11400619292548458135574),(149,122060489285782),(156,32644797613767974375989252),(160,9297875169613139968124),(163,70126184003803232857030790),(172,14429905055),(176,963870386419859607),(178,3449191),(179,138003609215111),(182,13208413748962577801223),(198,120960709066900),(200,13208413748962578186278),(201,10404391531424638009371),(202,812120101089506725772310945817),(203,1270082716897075218),(206,990912328638914717),(207,14094540948),(208,9224371956933029240979),(209,123157450399897),(211,1139534414541717664),(212,1013428127148531847),(215,1004404982089474194),(218,3166850113202627106908418604445470220431294481),(219,837758051981418645),(220,139102650998985),(224,815244451958202516),(225,16980385951),(226,6715339975152680247319),(233,11363739317949035880468),(235,812120101421584151194838286344),(236,125908175888532),(237,5679688758061265306070597486452756),(238,10920940888539839766533),(239,9335016374983665721496),(248,2039961),(256,123709823377565),(258,8191322758109002350724),(262,8523413684433733386406),(263,548888),(268,64987400661665223802036359),(272,16913375373),(273,13872496534515737878569),(274,14430101654),(275,107598382910851808959569961),(281,89464348029139843910148101),(285,10773132750418941878276),(286,8265145769249180598430),(299,32702415023542671729326757736682542253991788879876),(302,108203325431501441642864647),(305,10846928735012546469894),(306,1139534413065167007),(307,10847144912193109417990),(317,70126220951332925597876358),(321,9297974246605583335548),(323,119860593524848),(324,10367538570177045381128),(337,2109588490735310581551822616559624),(338,8560320698774741164228),(339,2109588490735310581555671108583432),(340,4464598511229095051300),(341,36574286079820937403113480),(342,122058140213398),(346,12483674284),(348,1067474622353096816),(350,139103053652156),(351,124825059259460919339827222),(352,107598678058756990325727277),(354,1022569908321500267456127115302),(356,71335183677961894102442152),(359,8707894651363545030829),(364,15906668685),(367,6004321182859828938078344638955526),(368,1013430875927609489),(369,8043618174189278814354),(370,12618036865012607426579),(373,257522057164172478927826354196),(374,126941269622481847775969294),(383,945837295407251588),(384,14610330271413866733609),(386,8043748802220925706372),(389,981902380337037398),(399,16980426926),(411,1387141674136010772),(416,3514653),(424,1396149973036613654),(425,93696104699460627078701094),(428,1121513967375269942),(429,16980222140),(432,5030552625516973389041000359534712),(437,136904701681871),(442,824253301151441046),(443,103366404595866019574505497),(448,69521425950599287018160262),(449,109957673000977),(453,14430101705),(458,15973769438),(460,990891434092576900),(461,124826092160020613624643610),(464,100067639189659),(466,567037293304356864596162691204),(474,74961592138865116760277112),(476,123707407540381),(478,1139531664151920812),(479,1139536614571491485),(483,12685000861),(486,11363716799950899028004),(487,15973752991),(488,70126147096801536703266948),(492,905324692319305875),(502,139103322128580),(506,125907571515539),(507,108311694327940),(508,109411205955716),(509,116008275722372),(510,124804368744580),(514,1459208065542299652),(515,1459221259950268420),(517,9335097462319832735945),(523,1026932878649892996),(531,8781695141206782714022),(539,963883583378350214),(540,1035941177416278150),(541,1035945575462789254),(542,1035945575865442438),(545,1049450876786745509),(549,7416419880578728534151),(553,139104060407965),(564,968389382095954055),(565,13208364209366676987945),(566,279805582444908603931017486344),(567,2109588500407897874208609993408520),(568,139102650605721),(569,15053020595190753755202),(571,112709740839044),(573,113809252466820),(575,120406322233476),(576,123709823770784),(577,881506399244266231986032812052),(580,12282404887),(581,63145550647122476612680803369643114532),(583,703177750449056501326776868884),(585,126941195970631135958433804),(594,1031434827734524040),(595,101166815191200),(600,108203214755541699263078479),(601,16846127300),(603,136354877857879),(605,126941269766614630185615374),(616,812120101569158100485777981445),(618,138554371571901),(622,126035128835749417312296977),(625,1013428127752831126),(627,1040432681274720425),(628,12282405021),(629,2271892347914856037619194541916176),(643,108202919607636519910301769),(648,122060220588179),(649,123705729663118),(658,69122249377527100802631781130030170153),(662,12617996333166656798742),(665,232759326963731751916120752148),(669,93091568209844249846685716),(672,127005875388585),(679,1818835),(686,626467786025566765833172058181),(687,101712878960664),(688,9335169515515287289976),(693,217903744076398367667885776903),(694,16980254925),(709,1022571721747150195846537592854),(711,15101255830),(715,1139548160047816861),(742,4564094346764094948289475138216072),(752,130307430326444),(759,126034501659974902867107860),(769,76170886956408317247062180),(775,886400735498763035595321565225),(776,71637304344289428509073540),(779,1044962122311262409),(782,9150296695277598482455),(798,125357748330601),(819,89464348038150891455676424),(821,139100503318692),(822,118211594543254),(823,1818735),(824,828762948294221974),(825,15436906723),(826,299612623073582792313586130969),(831,102816686727334),(833,123709823778973),(835,103366958029716727928602697),(836,8449626711987856973988),(837,130307430383788),(838,138554371571884),(842,1648379043718479918),(847,131407076245678),(849,13208364209366677250121),(855,66498336498684085033828500),(859,127008492937417),(861,1026936177184374916),(867,136904701313193),(893,136904567095465),(896,1022576255735541137062188507191),(897,693273021577906737622934560788),(898,5131707152385462891641086952267817),(906,1032518465439133596883513319444),(912,900821092691943571),(914,14899929223),(915,1139548159980830929),(926,1751936540138848260),(927,1712335),(928,1769950938648330244),(929,1787965337157812228),(930,10846928735012546469897),(931,126033025614159698469126149),(932,122060220211335),(933,1823994134176776196),(934,1842008532686258180),(935,99516138307731),(936,124824616366432827151122451),(937,255044061096568090691153240086),(938,84122639663156),(939,122060220809351),(940,3547445),(941,129660504112334830194294803),(942,15237542059880044871702),(944,8412697195593711812805),(945,2941239),(946,2039913),(947,12483698857),(948,3481873),(949,1751958533056086060),(950,262474118076930293647676858374),(951,262472305979671133941301526556),(952,14499618272979467206722),(953,84628054391816724358004743),(954,70126220951341722898841734),(958,3514649),(959,3547417),(960,36573806527533662142373929),(962,3318043),(963,3416349),(964,262470492037476332793191841836),(965,3547421),(966,15827450544176243048456),(967,3547423),(969,16040902799),(972,3252519),(973,3991994021096221501340137090413146846458331140),(976,3481897),(978,3547433),(979,14942340130748496445506),(980,828761849185247365),(981,1783483730447679532),(982,124826092304153396034289690),(983,1819512527466643500),(984,1842030525603495980),(985,126035128804232467466305562),(986,125351372595241),(987,10957762314144546209800),(988,2109588490735310590562870363340808),(990,2531609),(991,3121461),(994,115154169283443240294711316),(995,66497856775239681491239059),(999,3547447),(1000,126035018231867610875183154),(1001,1130504673687797908),(1002,2039989),(1004,108202698242201285109932073),(1005,138550679707702),(1006,118210990350469),(1008,3219781),(1009,846786653651262990050518048787),(1010,3285317),(1011,103366958002694580072947734),(1012,115461875736723),(1015,3481929),(1016,3514697),(1018,13134590742770001485897),(1019,74960817064825511073480744),(1020,14610298737421724516418),(1021,981897982156013608),(1022,981897982156275784),(1023,1134987379439861884),(1024,80273342496880),(1025,963850593599782998),(1026,846777897163571333),(1027,1139511323186798761),(1028,66498484090639526938181777),(1029,3383639),(1032,3514711),(1034,981897982156128310),(1035,1035947774888738918),(1036,981897982155882520),(1040,1008886589873487968),(1042,53198639737299335484866695),(1043,7895918079571503816727),(1044,13134545706772720951337),(1045,107599010100150317097787465),(1047,3416421),(1048,3449189),(1049,3481957),(1052,292187098531873319065309487142),(1054,139103322128532),(1055,3481959),(1057,419248647587067170928275128061873673764880),(1058,122060220809287),(1059,419247152002633912475140212972383449022470),(1060,1067478469435760772),(1061,3456759802610970293228846808983953707041439748),(1062,1765472634030112814),(1065,68915560935102388437680265),(1068,1117012568181407864),(1071,1035928531757236384),(1072,887309742174822532),(1073,92367097765991),(1074,123710025072775),(1075,1139548160584810669),(1078,138004749852849),(1082,1139548159980830924),(1083,139103523537044),(1084,139103523578004),(1085,3416445),(1086,299617156656059775173943246868),(1087,89464679944432381115809817),(1090,8449437547607555735699),(1092,684626311486185496),(1094,14942159953224739758086),(1098,1648379043718479911),(1108,900803498021822473),(1112,76472970796818189708927124),(1113,8486403092793753395252),(1120,1013429776953188487),(1125,13245293699919413297174),(1129,16980476129),(1138,990907380098572422),(1142,136901613240372),(1146,1139536056761974814),(1151,1396163716931960851),(1152,89464975227449398050234376),(1153,1013411081496985736),(1154,103367511418528140332621849),(1155,65969876167093161339265914265216925700),(1156,1013429776952729733),(1157,16912425057),(1158,138555109081185),(1159,1044962120431952038),(1160,117659958976631),(1161,137454457438383),(1162,136353804632183),(1163,2150128559605231334346751075393563),(1164,123153691910240),(1167,1031424932129874068),(1168,138553498476640),(1180,1135032458745421929),(1190,16980435133),(1191,126459139006569),(1198,828762948696924329),(1202,125906632220841),(1203,138553766912117),(1205,136347831435361),(1207,125356406153333),(1209,72241878047169870420320452),(1210,9335178531511306256594),(1211,2353026940507877404979661744947236),(1212,139101912424560),(1214,139103523578066),(1216,1116972980930379896),(1218,1022563257273840241868556894227),(1230,19275996696640531701773554442528407620),(1237,1008926177124515936),(1251,84628054238688839737745430),(1253,389300641935232441916208542080267184160785),(1255,103915996954748),(1259,101167352160406),(1260,9150598490336890331256),(1261,232759326963731751916120752136),(1262,31133418915280303409061913),(1263,12618009843414641926169),(1264,846776247694598292),(1265,11363739315200122454036),(1266,118211594543302),(1267,2810185),(1268,12138380987250208456726),(1269,3383607),(1270,2393542229418190921537392270819348),(1271,15973728467),(1272,15348159470078624301064),(1273,2393557092557860895820887300947988),(1274,2393557092557860895820887300947976),(1275,2393557092255444932944096265420817),(1276,12617996333166656643094),(1277,16846127252),(1278,139104060407956),(1279,11437512784544503603222),(1280,11437373172956055117855),(1281,16980476124),(1282,139104999932061),(1283,1013430876397756615),(1284,1013428127551529110),(1285,115462211281029),(1286,93091568025196665124397081),(1287,1134995625105686558),(1288,113643491687314119574593577),(1289,108203214782563847118823494),(1290,16980345020),(1291,120960708944025),(1292,1116981226327769118),(1293,2039991),(1294,138003474841748),(1295,101715094208552),(1296,16980345013),(1297,16711753897),(1298,15101296799),(1299,16711999689),(1300,14429708438),(1301,1013411081496887429),(1302,11474397264393022095380),(1303,812120101089506725772176728089),(1304,8596867351469420511256),(1305,1044961021121839240),(1306,8707894651363880632489),(1307,123709152665801),(1308,16980476092),(1309,999917328266346631),(1310,120960038019220),(1311,103366442475687),(1312,99516339658888),(1313,103366442524819),(1314,109413554888838),(1315,968384434159108228),(1316,2109625641027444646751466701504537),(1317,101166882218137),(1318,14698602694),(1319,2804229396311583113222),(1320,14765711508),(1321,139102315061396),(1322,1013430876397371551),(1323,3416373),(1324,10367606130769331109908),(1325,120959433678995),(1326,828762948495548566),(1327,963858841211764822),(1328,3910993503941141299230),(1329,3383655),(1330,2941285),(1331,107900983300638041969311782),(1332,123709488038047),(1333,16980385980),(1334,123709018079391),(1335,13208332683068834390054),(1336,703187724824897537175839735820),(1337,103367622126017478889357334),(1338,112713432014996),(1339,125908175454341),(1340,14899929238),(1341,1008898683628757088),(1342,2531625),(1343,1044961022799585444),(1344,16980492510),(1345,14647012062339038109700),(1346,3813588059840100953665745196412329075820142596),(1347,9298203974172413624516),(1348,126451958227017),(1349,107598678076772488547999780),(1350,252559716987521837668862312452),(1351,232759326963785807757710770198),(1352,89464348029142593159110694),(1353,8523409173137188970620),(1354,13872496543862660726837),(1355,16845750444),(1356,101166882218141),(1357,812119194395110487953636663321),(1358,8191196629828961018006),(1359,1026930674592751688),(1360,84628386437713650757320721),(1361,1031427681043259561),(1362,8560329705972452130985),(1363,99136086609449551411879961),(1364,66497856896837421320347788),(1365,812120101089475198925517692953),(1366,59156568563266547544185103954687098884),(1367,12685058222),(1368,11400484171913575432200),(1369,695755551375809803273168797718),(1370,1076486768202145926),(1371,828761849185280148),(1372,2695449),(1373,12282405014),(1374,900799097895395409),(1375,756683907134595081),(1376,2433305),(1377,217903744076384856869003640854),(1378,125908847091913),(1379,846777896827871377),(1380,2072814),(1381,6715326459403781218327),(1382,10367592616121956859924),(1383,11437512780696078565398),(1384,1044961022799282309),(1385,103367511405016790554009622),(1386,136904768413877),(1387,84628054238689389224984581),(1388,89464237222577360865640456),(1389,7674638256168252850185),(1390,12138353934861957513224),(1391,125908846542981),(1392,762637562868388334203147034674),(1393,137454121574547),(1394,554659404659050867546205044872),(1395,287228385538451353318900097044),(1396,123709958095005),(1397,15973728443),(1398,7416419872882147139732),(1399,136904768397465),(1400,1013431975841890449),(1401,14430011540),(1402,138003609002161),(1403,262463237744553761983627837444),(1404,101167217770641),(1405,812122821762932697843678453768),(1406,7932928713544292270213),(1407,8412679160296561352741),(1408,101167352160422),(1409,1121523316177813670),(1410,963857191877664901),(1411,262474421489161483201370275844),(1412,1076461477286903952),(1413,1013428127752904902),(1414,123709756727494),(1415,118210789040275),(1416,14430027926),(1417,1076488417469587590),(1418,16779059415),(1419,100617260572822),(1420,9335047910078071111704),(1421,16779059359),(1422,136904567234744),(1423,2231322579062941979623303044972566),(1424,17281748995341499459303909360840900616),(1425,89464347903039054343864345),(1426,1044962122512392367),(1427,828754151395762311),(1428,6789217068524942598277),(1429,940872213290279999756806357052),(1430,1013430876196380832),(1431,1139534414541824160),(1432,6937351642940008283642415571984406),(1433,1013428127618302111),(1434,9335047858390890127381),(1435,828750302635278469),(1436,115458654150789),(1437,125908846977172),(1438,9187487456185803374688),(1439,101166815174816),(1440,101167352135703),(1441,1044962122310148135),(1442,1040432681274720431),(1443,3088727),(1444,139104060448956),(1445,1013411081497002132),(1446,963880278937100359),(1447,1044962122310688903),(1448,846777897163423897),(1449,130857387475110),(1450,1022420481855627428),(1451,99139185693987379016704008),(1452,812122821762932697843544301585),(1453,1022418282630906004),(1454,118210654806169),(1455,16778666159),(1456,14899675296),(1457,1067476821510561952),(1458,933442456991607486040481513494),(1459,1135026966690889852),(1460,125355600846953),(1461,819742001116930071),(1462,8301980702354099962007),(1463,8449437547608159715461),(1464,2048111),(1465,1076461478293684399),(1466,1139511873076871343),(1467,7261394825205866787613915752996873),(1468,1031445274437263513),(1469,963870386419851397),(1470,828762948495474838),(1471,66497856797758229383905413),(1472,122608969900183),(1473,121509860581488),(1474,83571205636120),(1475,16980418733),(1476,1134986279256465449),(1477,9150485846462082768921),(1478,900799095143538729),(1479,16980091054),(1480,1135011022027219100),(1481,16980050080),(1482,127005942538415),(1483,279808000370424893023302664236),(1484,9335178529312350109893),(1485,936859236566106183),(1486,6789194545579406041221),(1487,109959283810345),(1488,9297978755151536250903),(1489,999893686014959766),(1490,7896021713497137275014),(1491,125355601207437),(1492,139103321915537),(1493,7221082575991346526734764930252836),(1494,101167350997015),(1495,4624934140076169162931527503552660),(1496,812122821762973238486863740936),(1497,130307430523045),(1498,2072798),(1499,9335079442970702160040),(1500,1013431975842226336),(1501,12483698833),(1502,574473093752453557095543177385),(1503,84628054144112147782762501),(1504,711654505246302225),(1505,16778125407),(1506,905323041642455173),(1507,84931208287543697500405808),(1508,819743646491574288),(1509,123707676074137),(1510,11437512784544503373843),(1511,1117018059497611305),(1512,16980304031),(1513,1013423729102028959),(1514,137454390198446),(1515,103366375415972),(1516,9150589481488167305336),(1517,1035950524204638342),(1518,139103456428220),(1519,110513066680473),(1520,7416419879479216906373),(1521,120960373399709),(1522,119687567288493311217205314),(1523,16980386007),(1524,7674777890300112208007),(1525,9335174023513431048340),(1526,118211594543305),(1527,1139547058992545912),(1528,123709823778969),(1529,120960373399685),(1530,120959769190533),(1531,93696104699460626541625351),(1532,1135043453593198689),(1533,1130504673822105760),(1534,990906280721301637),(1535,84628054328766330044620822),(1536,990907379897245829),(1537,107599010140684363347304516),(1538,13872496536165005320245),(1539,11437373172956055117849),(1540,14765670421),(1541,84628054328761381772509201),(1542,76473782530143369633038533),(1543,103365905473693),(1544,109962438058089),(1545,828762948495392903),(1546,980480550969046753614878007362),(1547,89464348029142593159110664),(1548,7785431306752970793092),(1549,17613609726801645310645872814238875652),(1550,828750302635253896),(1551,84628054139606348930883592),(1552,103366375415956),(1553,828750302635262087),(1554,103366404595866019775832071),(1555,68915560935102388437680260),(1556,9298127387684947132540),(1557,1135029716073283614),(1558,120960977502356),(1559,123709488234649),(1560,2048095),(1561,1008898683897258024),(1562,16980386011),(1563,2454463750953809558968432324689940),(1564,103915996545052),(1565,131407076384942),(1566,103366958029716727928528918),(1567,13909241365938074451976),(1568,2454463750953809558968432324689928),(1569,9298172442926567202940),(1570,2072733),(1571,136905171460325),(1572,1035949974515990728),(1573,107598678076773038438522948),(1574,2231322579063310946033274303594518),(1575,1013420429426237573),(1576,139104060407987),(1577,84628054391824421409202196),(1578,14765711556),(1579,122058140016797),(1580,999900284628385964),(1581,846778996876370065),(1582,53198824209243672341971077),(1583,125908847050953),(1584,812122821762932697843678519313),(1585,107598678099293235598630948),(1586,1013431976714690761),(1587,1013430876867518665),(1588,8265123243004034752625),(1589,812120101642945084477869203524),(1590,14765670533),(1591,16711590041),(1592,123709958095001),(1593,7268863942938726662278),(1594,84628054238689389493559318),(1595,2039977),(1596,14765162643),(1597,255046176938117856474140295190),(1598,999895335282401430),(1599,120959769223301),(1600,574474002033395901436303573126),(1601,84629271876933285769805832),(1602,107599010140683813456879657),(1603,123709018448032),(1604,15973753039),(1605,123709488226502),(1606,257522055762161382530610438152),(1607,2924853),(1608,828749752879464596),(1609,127008023134415),(1610,828762948898275463),(1611,124825059259460919339827225),(1612,89464347790445215167488017),(1613,812148209205144608904839503897),(1614,107598678058758090038738980),(1615,828762948898201733),(1616,100617462030469),(1617,16711999717),(1618,1013431976714698909),(1619,123708817047700),(1620,1949791),(1621,103371385356380809277882390),(1622,123709823869088),(1623,123709018079389),(1624,1062975421308764293),(1625,139104060408019),(1626,846786653651262990050518294547),(1627,93091568025196665124528169),(1628,139103322169477),(1629,1035941177416278183),(1630,127008492904655),(1631,11363649245956354228265),(1632,35365138975855109248172054),(1633,950360688592978068),(1634,123708212748436),(1635,810742502202318997),(1636,125908511432852),(1637,103367511535625029246705686),(1638,11363757363134139375652),(1639,909407),(1640,1071978771534889110),(1641,123707407597721),(1642,67963718123630520544414784668303507460),(1643,55617081744409742328144007),(1644,1031445275041407124),(1645,84628054130599149541924872),(1646,125908846616709),(1647,89464347790445215033270289),(1648,88517128732700),(1649,810716109090488350),(1650,14905446623357811671084),(1651,1135006621967024182),(1652,7951437456570546440298380358909958),(1653,824246703007907988),(1654,114852565071885135562367005),(1655,1008927271132332084),(1656,846776246755074196),(1657,15827698258648691277843),(1658,9298199470571309834436),(1659,7674750867053080813713),(1660,12148088992),(1661,9150409306713055330424),(1662,1134989577791389748),(1663,53199193144132843315757192),(1664,139100570329248),(1665,1139547058858090616),(1666,107599010140684363212816420),(1667,84628054391823321830498329),(1668,9150598493085333971064),(1669,20106967047813607907317098882370052116),(1670,299616552193145460409961259033),(1671,1013402283456921630),(1672,1126026365042745478),(1673,1139533865658531998),(1674,9298172442926566572048),(1675,1117015316825890936),(1676,103370499912668569754288150),(1677,9297920205609078169724),(1678,76170886956420411942076580),(1679,6936804533563708219540),(1680,108203030288100962167349295),(1681,128452205653182433972502536),(1682,1117016417612955768),(1683,17614096576439607659686152916426702852),(1684,11400484171913575448596),(1685,11437733491712570310678),(1686,9297983259302731743356),(1687,3910993503941007040542),(1688,3456776136663468934723753534793701462294863894),(1689,9150233644879191466009),(1690,123707340431517),(1691,136354542641272),(1692,1030001780055867147485499285577),(1693,126456051982423),(1694,139099563614361),(1695,9335169486924024840216),(1696,2231322579062941979595812234231815),(1697,139100503146649),(1698,108202919607636518030991401),(1699,9187527987482803634230),(1700,2072783),(1701,402913099930024543022337191212044221743110),(1702,139100570247313),(1703,16711983305),(1704,131407076245671),(1705,11400484168065083408392),(1706,139104865804408),(1707,1117018059967373385),(1708,103366442475689),(1709,8560127020898335375496),(1710,76472454143858491867922486),(1711,1026943868463816800),(1712,1139528366086758553),(1713,139100503220384),(1714,1265544484197007380),(1715,1013432525530955888),(1716,126450884223017),(1717,138000991568022),(1718,93998336375069806460190758),(1719,93091567993669817861308421),(1720,123708951306400),(1721,13208945173718607781929),(1722,124806919282838),(1723,1035937873579024456),(1724,8412526037910505988148),(1725,15570239600),(1726,1139536064816046284),(1727,1139532215585407016),(1728,16979828883),(1729,76472823060685427388424217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2852229c59508a5 0xcc2904d85929a 0x362620a8ad11b0f 0x4bc4508a1905c1) (w 0x5ec0ba899100e2 0x76e4d7893103b6 0x23ec5978d090ba5 0xb82684c9af1432)) (q (w 0x5c403888a1043a 0x152c4c88d09025e 0x26bc2c3893103b6 0x26e45e7871483b7) (w 0x1c1c4338a0285c3 0x251c24189b690cf 0x342618d83648907 0xad26c5c5030f11))) (q (q (w 0x164440c4d8d84ee 0x8bc16f4d8f8b02 0x28c08d81ca85bf 0x364e05e81e89b23) (w 0x36562ef864d14fd 0x2f40f484bf01b1 0x15862c085609b2f 0x1b1a691cd230ef5)) (q (w 0x91c56846c7870e 0x127c28c4d998bbe 0x1b4c4ba8c509b37 0x1fd43fc4c518d9a) (w 0x14bc48385030feb 0x367e24a84169b3b 0x1f1a68cc59b1a31 0x1b8429d47c78216)))) (q (q (q (w 0x36862c38d848a77 0x191c226800b0ab9 0x186420c84c7086e 0x177c3258b031af6) (w 0x363a2aec43f134a 0x105a6bdcd851a92 0x187a6c7c4fd1212 0x15345c5469b8d36)) (q (w 0x4c00a83f69717 0x147a6d1c4150822 0x3c3b0801507f6 0x10046934da58026) (w 0x276a693c451089e 0xf9a6d3c063083e 0x1d046744da9842a 0x121e243844c99d3))) (q (q (w 0x369a030c13300c1 0x8ac0014da78266 0xf2c6d440038462 0x263c31d898a9b53) (w 0x368446c47b58f6a 0x30418e80029b43 0x2cec43c4003869e 0x4d45654dab8b0e)) (q (w 0x11d423c85c49597 0x36b6281852e8b8b 0x241a082c20f0209 0x32d209dc7430276) (w 0x454410420f8a0a 0x2d40694cb58212 0x2de05b80d09b5f 0x2fda6d8c8110a5d))))) (q (q (q (q (w 0x105c1f64bf7827e 0x29f653e8336882f 0x2fba6d9c31d197d 0x15146aa4db59a92) (w 0x1bdc1c488b49b6f 0x151c6db8a271b73 0x142c28d4db78a86 0x304e6098b8e9b77)) (q (w 0x196c4c0826b1ab5 0x344a6dec09107ea 0x2e3c6de887508f2 0x1c1c5fa8a150776) (w 0x1cfc2334dbd9a7a 0x15826dfc40d0cb6 0x157c4988dbd1a92 0x2a426dec8c50a46))) (q (q (w 0x295c3d085250d4e 0x96c18e862f0f82 0x28e433b81388a4b 0x32fc29d83a70206) (w 0x2584292c31d0a4a 0x17142b088749523 0x350c5da8d490406 0x274429189b91522)) (q (w 0x2a4662288e10e0e 0x2604342850b0025 0x15845fa8a030a32 0x370620683f51a92) (w 0x270425b8dbd1522 0x151c2e388c51322 0x2a466db85430a8a 0x22ba6e1c55f0ded)))) (q (q (q (w 0xdcc51888a50a4a 0x1ba437b86f3188a 0x150c0f888bd1186 0x15145488dc31b6e) (w 0x20bc54545258a8e 0x25241e28db49463 0x36d629285451523 0x36d438881f11709)) (q (w 0x36f2292c5470a4a 0x21d26dac1690b8e 0x2ed42e28d130b02 0x148c32d8db78e0e) (w 0x36da6decd3d0b8e 0x37162e38db78a46 0x36fc233856d09fd 0x85c6de8dc5081a))) (q (q (w 0xe1469e8d010122 0x171c6da8739125e 0x20e43508976842f 0x34062ee82310dc2) (w 0x29962358a6518c5 0x96c68086a70d52 0x37141018d4312c2 0x35545e789c1096e)) (q (w 0x37044dc86e10462 0x293a6dac21713a2 0xe9c19c83370642 0x97433b848d1472) (w 0x1d643c082310552 0x1bc44348a6310e6 0x97636d86e50c66 0x1604190c50b0a31)))))) (q (q (q (q (q (w 0x171c2918d12891b 0x293e3428a028f03 0x170c1438dbd8b22 0x96c1ab81231746) (w 0x80c6a1895f063a 0x2e1c206848d0f02 0x21cc3e7825d136e 0x1b9421f86330de2)) (q (w 0x3524143425d8db6 0x36146dfc5810b22 0x9746e3c9bf1b83 0x149410b8db50e72) (w 0x9762468d12842f 0x203c3f7844707fe 0xdd44b044478b8e 0x111c2968123027a))) (q (q (w 0x18b420e8dc5170e 0x138429285231382 0x16844e882171322 0x5a44988d3f11f6) (w 0x1aa451843759aaa 0x96c5378d011076 0x8c41018d4312c2 0x191c4dc8dc50dc2)) (q (w 0x28c625b89c113a2 0x2b241b182f7063d 0x48c09e896106e2 0x23ec2d084470a5a) (w 0x10744e884e10a46 0x15845274d3f9382 0x3512527c5c31a2e 0x2e8c34781231196)))) (q (q (q (w 0xc7412d8a4f0e5e 0x34fc1018d4312c2 0x12dc20e8a31170e 0xdd432385251382) (w 0x355410b899113a2 0x30145a38a7286eb 0x23e42d0895f16d6 0x297463688609197)) (q (w 0xc7c2c0850b091a 0x26fc20e88cb1a26 0xe142e385231512 0x25346b04a319a7a) (w 0x28c64c785231462 0x304c539c1091001 0x285428d8c6d10c2 0x1604285848d06e2))) (q (q (w 0xb123c0c7811196 0x257c12d8d45199e 0x10743c082031a86 0x1b94508886914c6) (w 0x28c44978c111b8e 0x85c1ba8739131e 0x103412e42178a4a 0x9762e385231b6e)) (q (w 0x301c69083ad14c1 0x295c4f58a630676 0xc740ba87790eee 0x188c37080ff026a) (w 0x78452e42c58bba 0x358c5da836f063e 0x26e45278bb486eb 0x7341ba8961058a))))) (q (q (q (q (w 0x7e44e889c904ba 0x1e064e08c4511c2 0x148c47d844713bd 0x10744e8862d09c2) (w 0x19bc2c544479382 0x26e43bb8a4f10c3 0x258409a82c502ea 0x107422381cd06ea)) (q (w 0x27043c089910c5a 0x7e407f89d11392 0x23146aa8c4511c2 0x10242b68972858b) (w 0x148c3308d031592 0x111c12e89908f03 0x97610b88c50a4a 0xb842ee8d391321))) (q (q (w 0x97452789b90f02 0x352456485610d1e 0x270425b862f176a 0x311447080ff13a2) (w 0x85c1628931118a 0x357212ecd550a4a 0x181c19d80cb074e 0x27ac40589df13f2)) (q (w 0x1de43bb886314ae 0x4bc2d08d071a1a 0x3fc36d86e50a46 0x34ba162c9bf1186) (w 0x74c6038357075a 0x1de43bb8a5713d6 0x1b9409a831d02ea 0x20bc24143ad81fe)))) (q (q (q (w 0x21ac33b86850eb2 0x164454a8a0310e6 0xdd44bc892f10c6 0xb1447c83ad12be) (w 0x27143728333137e 0x311446f81f901fe 0x97439c8dc11186 0x74a10bc525042e)) (q (w 0x312a12ec1750f7a 0x8c415442c587fe 0xfec09082fe875b 0x202c665833a85ff) (w 0x5d43bc877714ae 0xc7409a81f901fe 0x27e4359833a888f 0x1ddc52b880b0a5e))) (q (q (w 0x2eb429644838ef2 0x120e24181748f03 0x1b4c1ae486381fe 0x14043608baa9197) (w 0x1f3c4058b3092f3 0x1b94378887310d2 0x33045b286f09463 0x29866df8a20949f)) (q (w 0x8fc1a24b31928e 0x85c598423f86f2 0x1cc4c84b318e72 0x85c5484b479142) (w 0x142c36a42179662 0x2cc63dd8cbe9523 0x22aa5b2c00d1091 0x229a5c3c8cd088e))))))) (q (q (q (q (q (q (w 0x22f25d1c8c9088e 0x22d25d5c8dd088e 0x2eac3a988d5088e 0x1d4e5c38ba3027a) (w 0x234409781f510c5 0x34ec3a988eb115e 0x12c05680d48ea7 0x87c1978b0502be)) (q (w 0xdcc5c9835d06c6 0x1bea06acbb50b8a 0x3543a9821f870e 0xbdc1798d4f09f6) (w 0x21d418f8793074e 0x16046c28867142a 0x344c6a4859b0b8a 0x171c2918bb50e56))) (q (q (w 0x1bee0f88c450e0e 0x1d4e09e8135114d 0x24d4382821f1235 0x18b462680d50d82) (w 0xbcc49d88b309f6 0x250c3c98d4f05ee 0x36144338875063e 0x35242e2868f0b02)) (q (w 0x148c5da872b1a26 0x1c1c6188c450b8e 0x7c45c2812f128e 0x35637d88e90e22) (w 0x29622e2cc771235 0x120e24181750d7a 0x35610b852501a9 0x22bc370823114c9)))) (q (q (q (w 0x1af646188ab1176 0x4d446d82bf1661 0xc745c3844704b6 0x211c6478c62888f) (w 0x7e437082311a82 0x23444ab862f01fe 0x111c4af891d12b6 0x2562223c6bd0182)) (q (w 0x34ec16e84471756 0x19dc6228d85063e 0x286c50a83a71406 0x1a3c5da859b03e2) (w 0x147a223c7070e56 0x3c00983fb0242 0x1bee3428da3002a 0x1b5428f80e90661))) (q (q (w 0x1bec63b844681d3 0x35240f88c451406 0xbfa223cbb50b76 0x164400a800f0026) (w 0x35240f88c45088e 0x210217fcbb50b76 0x4d423585011b62 0x3a6374893501d2)) (q (w 0xdcc5c981e106c5 0x3a42e241e1976a 0x127c4a0867303c2 0x280c17b89430df6) (w 0x16441dd8b8f129a 0xbfc5c2801706b6 0x35242cd85bb0d1e 0x31140f88bb50e56))))) (q (q (q (q (w 0x149406a87070e22 0x212428c40d5842e 0x14ea074c71f18da 0x20dc3d2875903ba) (w 0x18a411881391516 0x4e612d831d0dc2 0xd7c129812318f5 0x34a429d41dd86ba)) (q (w 0x5ea17fc0ff03f2 0x286c45744479a46 0x17166b2817a8a4b 0x113a382c5951409) (w 0x1aa4680484195ba 0x35b2431c25b0272 0x22ce56183570d82 0x17ba502cd2b0c35))) (q (q (w 0x286c4af46a98d52 0x292436288b294b3 0x3543ea82169167 0x26941d689a681ab) (w 0x85e49f89af124e 0x211a1d6cd491355 0x15244c447738ee6 0xb7407f8772908f)) (q (w 0xe9c1e58b8f11b6 0x147a3b9c971136a 0xfb24b8c601198e 0x302461b4a4987f6) (w 0x278608b89e094cb 0x25e2545c54d1a15 0x16444d549798d66 0x7dc6054add8b02)))) (q (q (q (w 0x2e1e07f81d29663 0x2e4e2a685491169 0x105e2c38c6d082d 0x280c5108677042d) (w 0x25cc56442179b0a 0x85c33085491312 0x361439389af0a46 0x1c1c43a8a03093e)) (q (w 0x3fc18e887c842f 0xdd445c89550a9a 0x344c1bac6e51a7a 0x285423c83a7042e) (w 0x1c4443a8cef1b0a 0x311446c87070a46 0x2b7210bc9af1abe 0x35410b8ba39a92))) (q (q (w 0x1a1c3608506842f 0x2ed4564859b0d1e 0x298c4058d85134e 0x1b6c37286f110d2) (w 0x2624206848c8a0f 0x2eaa283c5071757 0x1a144d585070a92 0x1c4456e8cef1406)) (q (w 0x22ce09a88b28a0f 0x141e53d8d490a0d 0x17e466b8cb50a35 0x343445c8385091a) (w 0xdd4186850b11e6 0xe9c5c7862b1356 0x285436d89a70d0a 0x2b746778d851406)))))) (q (q (q (q (q (w 0x311446c89ad0e22 0x26bc10b8d490a0e 0xaa44df421781aa 0x24bc4db8d850462) (w 0xdd61188c628553 0x343a283c8ab1176 0x1dca2fcc8cd1a1a 0x1c4428385f906ea)) (q (w 0x20bc43987590efe 0xdd637286f110d6 0x2372283cd7b1179 0x8c447a47739b42) (w 0x343407f83370bf2 0xaa41ba85070ee6 0xe9c46986770e22 0x21cc3ac8c45142a))) (q (q (w 0x25bc3728b690de2 0x5e2154c5871442 0x4bc0f6868f16ee 0x250c6318ce31592) (w 0x233c4a38b851b0a 0x298c154891b1282 0x21ac434877f105e 0x1b9438886f110e6)) (q (w 0x31145b488d30cee 0x1c9c5f88a2112de 0x1af2154c5870e0e 0x2dd456488bd0d1e) (w 0x2e141ef8d85171e 0x2e4c2a68b2f18a2 0x28543888bf10552 0x1c9c43a88d30cee)))) (q (q (q (w 0x85c06a85870e0e 0x3c00a8a488553 0x31c42d488651b46 0xdd646986850b0e) (w 0x1bea283c25b1165 0x234c1ba85f9986a 0x1af62c38a21188a 0x1dce12d841d1165)) (q (w 0xaa610b86bd0551 0x1e623f8079016d 0x2e3c05bc69d1911 0x23d62c386bd942a) (w 0x1c9a154c2a9042e 0x1c1c2c38bf106ea 0x1734025815e86eb 0x2ef43388ae30cbe))) (q (q (w 0xbdc5ce45cd84ca 0x14341ef8ac90242 0x1d9c43b897d0bb2 0x28541dd8c45171e) (w 0x1c1c2c38a210e4e 0xdbc2e68bb48ce3 0x127c51088671ac6 0x2e3c469870710ea)) (q (w 0x19cc50a83bb0ece 0x35da2e6c5871b0a 0x17e433848779512 0x234c6228a2106ea) (w 0x23d415482170b0e 0x218443442a9842e 0xb942024671826a 0x179c13082390e82))))) (q (q (q (q (w 0x202c41983570bd2 0xcec3dd87c113d6 0x17743f08135063a 0x1de40ed44058dc2) (w 0x23ec49881ed05c2 0x10144b081c30b9a 0x148c43a89b9090a 0x19dc38389d112fe)) (q (w 0x270425b83a711a6 0xdd446280ff1b0a 0x252450a8b8f016e 0x311447085871442) (w 0x2dc1ba88d30bf2 0x161c5108a15171e 0x142c62f41c3988a 0x18b44dc89910df6))) (q (q (w 0x221c1ba81c30c46 0x288439d89c1016e 0x1c446c28b8f188a 0x234c15489d101aa) (w 0x70e10b8587142a 0x4820edc69f0e5d 0x1a2c5a4421781ca 0x21d436683c5047e)) (q (w 0x13cc2e8423f8b0e 0xb865168c068553 0x21d21bac6ab0329 0xb8c0e445cd8e0e) (w 0x784202895485c7 0x22e437482f701fe 0x2e3c4d38ac911b2 0x7c46898677074e)))) (q (q (q (w 0x28546c28c45110e 0x1c44677873b1406 0x25b40e186ef0a46 0x1734242847901aa) (w 0x25520f0c0d5134a 0x2b3438144059436 0x3545d181e08b9b 0x17e60f888b883c3)) (q (w 0x94c12d855d134d 0x1dec4f587ef06ae 0x249c37785230eee 0x157649f831d0dda) (w 0x3fc33bcc4511b1 0x178c09a855d0e06 0x24fc49380770a96 0x353409788f28d17))) (q (q (w 0x1394352889b0b16 0x1ddc3bd87ef032a 0x5ea39dc41d0a96 0xd723f0c0ff1b06) (w 0x1c141df8a3f0d9a 0x1cec3f088d90796 0x1a2c4aa8373167a 0x17e449380770a96)) (q (w 0x26240f085e3135a 0xefe06a893f0386 0x152c09a855d0e05 0x1f822aec92700ee) (w 0x25541b98b3d0e76 0x165446c80ff0aba 0x17e42a58077077e 0x178c4c481c3127e)))))))) (q (q (q (q (q (q (q (w 0x35449389ad03c2 0xefe374850681ab 0x87c0e187d501a9 0x78206ac1e10386) (w 0x1d940e180d51a9e 0x7c429240d58386 0x87e365841683c3 0x1c9c283c3df0bb1)) (q (w 0x141c02045258e46 0x1b2c20b85190ada 0x1bdc2aec5870a4a 0x1cee0e180d50d17) (w 0x87a3b2c6cb07d9 0x87e2c387270ada 0x70a3f0c58717d5 0x2e64246486183e2))) (q (q (w 0x17cc3b2448d8e12 0x17ce2c38b490e46 0x368c37d8cb307d9 0x4c1fd46fb8b0e) (w 0x360466e86cb0b2e 0x161c6d186fb07da 0x1bcc24686bd0b2f 0x35439d858710c2)) (q (w 0x17cc379448d8386 0x17cc1a1848c8be7 0x35437b873b0fc2 0x18bc4c6448d8386) (w 0x27c22f9cd69131e 0x149235ec30900e2 0x1bdc292c5870e0e 0x12346a781c301aa)))) (q (q (q (w 0x32ac39640d58386 0x123636287e68387 0x18d42a586ed0ee5 0x202c2cd852c8df7) (w 0x19c609a88690ce2 0x2ab239dc63b10c5 0x1514423476587fe 0xfc41f9852a8a8b)) (q (w 0xfce13c835c87e3 0x1a8a259c4b30e45 0x4dc09d47738d1e 0xdec5a84137920e) (w 0x211e0358bbe8277 0x218634884211425 0x1802431c64d08cd 0x45453948758d9e))) (q (q (w 0x23d620d8d9c910f 0x1034048865b08cd 0x19a435189bc92df 0x1dc4174884c8cd3) (w 0xba633486a314de 0x19a620c85291409 0x31d2351c41d0ce1 0x3ec3a6484d826a)) (q (w 0x4740e049f18202 0x20c04688008383 0x28b632d8a7e940b 0x2542524c2450cd5) (w 0x17ea537c95f0c86 0x14b2539c499092a 0x181e40582bf0c0e 0x29ee46a864311bd))))) (q (q (q (q (w 0x356a544c00f07f5 0x1074555467f8cfe 0xb3e16789709557 0x6724b8c11507a1) (w 0x5541b24acd8a16 0x1b4c4ae8b8e95c7 0x2cf62a68c52965f 0x13425a8c0ff186d)) (q (w 0x14143f144d180da 0x1074172879a8fc7 0x2dd62d98d668f37 0x2dde09781ed02f1) (w 0x2b1a5c2c30919bd 0x23d42964ac7862e 0x2b8e13c8ae291eb 0x9c45ccc3691601))) (q (q (w 0x2eae1ff8c2c9747 0x1e6a5dfc24b1961 0x21023cdc80b14c6 0x151c45a4beb8246) (w 0x1a43a34c098a86 0x8e420181030132 0x40e2d7853880d3 0x2dba11ccb150d96)) (q (w 0x16bc35b4747823e 0x2dbe61f86f08d6f 0x1462608c2551835 0x2824b8c52112e2) (w 0x1b0429540a18922 0xd5a248c4b1095e 0x3ec0808c111506 0x1efc38e44af863a)))) (q (q (q (w 0x14ae2db8c568963 0x13f22f6c63b0bd9 0x1c9a3dfc47908fa 0x15fc38487bf18be) (w 0x174c10485d10a16 0x4b461b42098afe 0x1efe3218b508e4f 0x20f42b8839d036d)) (q (w 0x1c8c2bf87090a16 0x8242bf85d30e12 0x8261b78a5c836f 0x9420dbc5a7036d) (w 0x15fe14f82990bea 0x34322fac5a90e59 0x1d9c1f24c138db6 0xc6451f835c9837))) (q (q (w 0xc9c1e2824907ca 0x19ae1b38ba90cd6 0xd9c3358587176d 0xcbc0a9835e8cd7) (w 0x5c45d6828c947f 0x7dc38a87790f3e 0x235c31fc63f01fe 0x286c0388da91342)) (q (w 0x22644cb8aff0b0e 0x28fc49e88b7124a 0x1c565d4866b01aa 0x20f25d6c4250a71) (w 0x2ede2848cb90242 0x235c57f80710c7d 0x249444c89971342 0x36a45db893d116e)))))) (q (q (q (q (q (w 0x2ea438a85871436 0x266231fc66b01aa 0x18fa38ac6e31b0a 0x16b42cb45258a4a) (w 0x26842848cb9076a 0x3c42888204876b 0x142465c85970b5a 0x1b2436582ce840b)) (q (w 0xc2c342871f1692 0x161c1028d491b46 0x35461a866b0a4a 0x261c2aa87be859f) (w 0x2cbc52e8c5f0246 0x34d446b836f171e 0x161c38a8d6303d6 0x292449e86db133e))) (q (q (w 0x1c8c3858c1a8a23 0xed410288b70a22 0xdbc06a8c351492 0x81650d8587059e) (w 0x261a0efc1df059d 0x155414c851908b2 0x48c5828b5104a2 0x2cbc1348a5d177a)) (q (w 0x77c1e483e1171e 0x1c5445b836f127a 0x235c36c82650b0e 0x18dc6b181eb1a6a) (w 0x286c4d082cf133e 0x77e10280d5132e 0xf144038d590779 0x161c167836f03be)))) (q (q (q (w 0xf14020823e83bf 0x34d451f8bb6847f 0x8140ef80e7047e 0x2dba0efc2cf06de) (w 0x2eb2102c64300e6 0x363430f423f8b5a 0x22a449142658bbe 0x1c460f42cf957e)) (q (w 0x77c10d8d42876b 0x12f4009843883bf 0x14462d68af0877b 0x2b32292c00b02b9) (w 0x18b463546378b06 0x275439b89ae8c7f 0x56c0a983f68cd7 0x1c2e1d88b868db3))) (q (q (w 0x6e0bc801b02e9 0x1bb413084231165 0x108e10e80d884c3 0x1c5615882b30631) (w 0x368c3dfc5850a31 0x28fe1d78cb6900f 0x2b42524c6d3033d 0x183252ec24b16b6)) (q (w 0x5b40bc803d007e 0xfe41fd8538807b 0x5b632585fe807f 0x202c2c58bc30a59) (w 0x2bc61e383e6959b 0x3940af4b2f842a 0x275e09189d69693 0x347a170c31d05c1))))) (q (q (q (q (w 0x197a5adc379155e 0xa6414e876712ca 0x35449e4b6f86f2 0x13242668cd0970f) (w 0x18cc3784ba983d2 0x2cb62c28b2c8c67 0x4825d6c41b0a59 0x2ede28c851d0b12)) (q (w 0x174a5dec20b1665 0x15f42e94bc3892e 0x1cba60fc5a71837 0x16bc21c8c31898e) (w 0x31462e0815c987f 0xd12629c4f919ed 0x314429e40df81be 0xfe437b8373007e))) (q (q (w 0x206201fc16907f6 0x11fc23d803f03e2 0x16bc634403f88ee 0x260423f847708f6) (w 0xfec1fc8539007e 0xab61b982ac807f 0x1ffc39986f710b1 0x11ec01f830b01aa)) (q (w 0x2eda628c47f08ee 0xfec1fb8c5106fa 0x1cdc4d5873310b2 0xfc18580d50ffe) (w 0x7c423f847708f6 0x3543ff873310b2 0x11dc23d803f0616 0x195c543403f88fe)))) (q (q (q (w 0x11fe2d6875688ef 0x2a425dbc5a70ead 0x3544ea4a918e1a 0xda4137829898a3) (w 0xa961528a8698af 0xac2304c6988ba 0x17ec1698499049a 0x140c3804461950e)) (q (w 0x1bb43a68c1108e6 0x45428e425984b2 0xc9c1b38c948e03 0x325607d874098d7) (w 0xfa176c16505d9 0x54655c287001e 0x16a4658c4f31182 0x32ce2e984810bb2))) (q (q (w 0x147265ac07d1b5d 0x14ba221c19f0886 0x4143a1813517ca 0x1f863f08878820b) (w 0x1b2c24f8c0d0de5 0x27f628d852113fa 0x1b403186e90f35 0x30363db82908f37)) (q (w 0x25de12d85dd12ed 0x4d465bc25b159d 0x173618e85cc9973 0xf42660c0371b0d) (w 0x130c0684ccb881a 0x334610884c381b6 0x76266bc311078d 0x16141de4ccb9996))))))) (q (q (q (q (q (q (w 0x33762e985d70afa 0x2b62333c0770ccd 0x3a3dbc0770f6e 0x2c2a66fc5930b06) (w 0x15f40074b0b8862 0xbaa671ccc10b0a 0xec419b4cef8bba 0x14343f44cf781fe)) (q (w 0x34061d48c108fd3 0x2c8a616c57d1859 0xb440184d038c92 0x33be1188cee9a17) (w 0x5b2686c5a70255 0x15445ff416d8bbe 0x1c06207870097ff 0x299a687c5830a35))) (q (q (w 0x18a42ee882904b6 0x299e0888cc49053 0x344e286810d0a35 0x2c04588630879) (w 0x2aae2a58aaa90c7 0x347e23a847d0b31 0xc161828425001d 0x202c64b8b430a59)) (q (w 0x10446534b43826a 0x13dc2788016994f 0x11e42c680a89a47 0x1636584872a8153) (w 0x368c00b85910a31 0x252c5da8d490b72 0x16440744b098a12 0x35242dc80170372)))) (q (q (q (w 0x1c1c2848b09176a 0x3a64a58b871296 0x114a584c00b0241 0x165428c8c6d1092) (w 0x1c346914b878a12 0x34ae2c48ae89a53 0x175a697c57d1a45 0x321a694c7291a52)) (q (w 0x321e2d480171a46 0x348e10e8d290b66 0x8b42828259192d 0x1ddc20d84030bca) (w 0x21042378c0d13ee 0x5c0f983b5090a 0x16cc2db85a911d2 0x1dc4a289370b36))) (q (q (w 0x1b7409a854b0dda 0x328c4a0872f04b3 0x191c07486fb1286 0x224418481f1115a) (w 0x1cba2f2c9471a46 0x179449e48e98b5e 0x348c44888e909ca 0x34ac46745e5928e)) (q (w 0x1ab442e877f1662 0x152c272830904b2 0x19e41408d79026a 0x1bec4a18ca31282) (w 0x96607481f1115a 0x8742eb8d2f0ba5 0x964448821d190e 0x1bec4a18697128e))))) (q (q (q (q (w 0x40a12cc1f1115a 0x233e36581671626 0x24de379872d0b5e 0x24da4a2c5af1a9e) (w 0x11b249bc8e90b5e 0xbcc211889100e2 0x1a7c20c845708aa 0x1cb4365823f0206)) (q (w 0x289c4a387931286 0x24dc511891b0de6 0x16bc0f888ad1282 0x25144748a1b126a) (w 0x1cdc074423f91d2 0x11563118c4a85e7 0x2502236c3c707d1 0x191c31d893b1a9e))) (q (q (w 0x24d60f989da91d3 0x175a4a2c3231821 0x11aa608c5b30e7e 0x24fa235ca6316e2) (w 0x251c4a4823f05e6 0x17943478258847f 0x246c476823f127a 0x5a11fc949070e)) (q (w 0x175c2b185850b66 0x96610e84f91966 0x2244179c3091931 0x23a4235879d04b2) (w 0x96c6a78941128e 0x8fc49d8a271286 0x246c47681f1115a 0x1cba235c949070e)))) (q (q (q (w 0xa3c3ce8a631ae6 0x5c18480710b66 0x23a412c8a371122 0x96c6a78941128e) (w 0x8fc49d8a271286 0x246c47681f1115a 0x1c343658949070e 0x252437b893f08d6)) (q (w 0x5e07489470e6e 0x8fe1f58cd707cd 0x14fa019c0330a3d 0x18c3a14259877a) (w 0x91c51643bd80da 0x1796399894688d7 0x12f4448c9ef13c9 0x1b3c23b48ad8982))) (q (q (w 0x312223bc1d9081a 0x30622d3c47d0b4e 0x16f4540408b8116 0x2b616a80ac91d3) (w 0x296a16ac4350a79 0x45459c4435881a 0x29e407283f891db 0x2c2248dc0f10e4a)) (q (w 0xd42b8493b8022 0x7ec60540358a32 0x2eec1e38aa88ae3 0x1cc420493f8622) (w 0x250e386872c9283 0x1424636891b14a1 0x27be0808c94928f 0x32d2248c4ad0921)))))) (q (q (q (q (q (w 0x2eec21144ad89ea 0xbe01784a88847 0x235a167c2cf02ed 0x24f4254c8b701fe) (w 0x24f639988c289eb 0x1b52174c60505d1 0x177c193850d152e 0xd2a52dc2b10566)) (q (w 0x9242fe82d7021a 0xc9c2ef8277056a 0x3941b2427794b6 0xd2a13bc277064e) (w 0xb5e12485fd05ae 0x9dc16b8b250569 0x9de19385df14b6 0xb5e2ff8ad107ed))) (q (q (w 0x92c400c03f1001 0x1641b242d785ae 0x177c16b82790c36 0x2ca13bc277064e) (w 0x261a13bc2770c2a 0x2e2c4d08b930aaa 0x2abc5b9826484f3 0xd9c6108ab7076e)) (q (w 0x832132c277064e 0x434132420d8e1e 0x1856124868884ef 0x1a2634b8a910025) (w 0xfca132c11f04c9 0x994400832706ce 0x1ccc4d8426584ee 0xfce485892084ef)))) (q (q (q (w 0x17ea335c66b13a1 0x160c49d4a5b9b46 0x2a46285851d0a32 0x368c52d861102d9) (w 0x1fea308c64b0bbe 0x1442554c57d0b0a 0x3fc66d4511843a 0x211c03087429613)) (q (w 0x1b243878aa480c3 0x2a963628c24908f 0x1b8c0c888951425 0x22561b7895c8323) (w 0x22542a085af03b5 0x150621c853c83b7 0x22562be858510b1 0x2b720cdc19b03cd))) (q (q (w 0x193c6cc495d8b0e 0x28616380a095bb 0xaa213cc16904f1 0x1bb410742a98b0a) (w 0xb1e08f8a5c841f 0x2eda2fac70d0be9 0x16cc65e450f8a1e 0x22b62de88ac94bb)) (q (w 0x2182592c6ed17ed 0x1b8c31948618dd2 0x2ce62e18ba88c67 0x2a251fc6df147d) (w 0x18d455540a9801a 0x20a637588289557 0x15c2448c5bd1121 0x1b2410645718aa2))))) (q (q (q (q (w 0x7e18e801e841b 0x199a248c6e90921 0x18a467746678c6a 0x24fe108893e96e3) (w 0x2a2a483c3f1120d 0x1bac5274a8b8dca 0x4de1f88136949f 0x2d42459c6e91165)) (q (w 0x18a44bb4b518db6 0xb3e0b482ce8c53 0x1e6a102c5550409 0x7bc0da479b80ee) (w 0x149e2938668836b 0x23d221dcc3f0875 0x189401e43f187e2 0x34c17880c6807b))) (q (q (w 0x18c44e140c781b6 0x18944dd40d39326 0x19144e942f19386 0x18ac4e146699266) (w 0x24f649e88c691eb 0x79a47ac8f513a5 0x190c4e9439d873a 0x190c47c49779326)) (q (w 0x1b7c19d4b9391de 0x4404b4ba9863a 0xd4c1454bb7801a 0x1b7c1d88a0c86a7) (w 0x5140a68820941b 0xe4c1c8835497ef 0xe4e05384ac8723 0x1ff2256c5890401)))) (q (q (q (w 0x1d5a605c4f109ee 0x16143fe4c198b5e 0x42c63c47fd8afa 0x83455780de987f) (w 0x1cb430986990d9a 0x2f0c59940df8e5e 0x56c1b246138b62 0x2f0e06a89329667)) (q (w 0x231a2d5c5ab1835 0x1e343e14c1b83e2 0x270c12d887e8f1b 0x26ec65189d31712) (w 0x2c4c3974c798462 0x1bcc2c2857d060a 0x16bc4a380f10e4a 0x321e3ea80e89627))) (q (q (w 0x175a64ac5af0551 0xd2264cc5d3092e 0x228a65ac229021a 0x31dc4994cbd80e6) (w 0x305e3208c1699af 0x962589cb131345 0x283c2d88bbd0c26 0x48c0968d0d11fa)) (q (w 0x1efc5b342598b8e 0x14442d385091b46 0x199c56c8c791376 0x9641ab87cb0f42) (w 0x268c3ea894b063a 0x231c21f80770df6 0x96c375860503e2 0x40400f425999ae))))))))) (q (q (q (q (q (q (q (q (w 0x1e843e48a570a76 0xd5c00fc7cb107e 0x26ec643831d0b4f 0x1bac0f888c71a9e) (w 0x9644c98cd704b6 0x34346218bbc8c27 0x4d409689a311fa 0x9644c986130246)) (q (w 0x270a12cc1f1118e 0x3692309c259144e 0x146c29084950a16 0x8542c485d90902) (w 0x1efe07b80ff11c6 0x2c4c5dec54b0b99 0x26ec11886e10f7e 0x9644e18ca3190e))) (q (q (w 0x231c66b86131326 0x286c4b1425983e2 0x31fa12cc2590c27 0x105457947bf8b12) (w 0x155450589929627 0x2f341cb87d098f3 0x1dac39e832301c2 0x841618aad0f22)) (q (w 0x20bc2ee8c9d1896 0x142c2be8c5e81c3 0x196c1df89328587 0x1534302846711ea) (w 0x27541618c43081a 0x2f6c397439784b2 0xe5c22b804f12e6 0x181420682c31886)))) (q (q (q (w 0x1bc21cbc4191346 0x19c617884578ce2 0x181420c839712ce 0x9644ea854d0dd2) (w 0x181433843979346 0x275437489670a9a 0x7ac532467184b2 0x27542be850b0ba6)) (q (w 0x4d462185a904b2 0x259c2a6860505e2 0x299612c89d50dd2 0xffc330828101c1) (w 0x2d4402f845f08ca 0x21ac3028c371882 0x38637888730f9e 0x238c07081eb0bad))) (q (q (w 0x4d44c189cd0b12 0x274c6908a6504c2 0x21a453189bb0bba 0x1ba44b3854d0de2) (w 0x181412c89d505e2 0xb12070ca650ba2 0x17c583845f0cf6 0x21cc3bf8c410036)) (q (w 0x1534378886b105e 0x8464142c58dd2 0x179c33d8b07003a 0x21cc3bf85dd0bd6) (w 0x1534378886b105e 0x331447140218dd2 0x228c64181f701ee 0xffc22f8c5300be))))) (q (q (q (q (w 0x1dfc4e682c50042 0x83c532867110e6 0x202c09a852f0a06 0x181417886f110d2) (w 0x24cc37489670a9a 0x2754070859b0cea 0x864e989bb04b2 0x1bc44348ca9192d)) (q (w 0x96c527868f0dd2 0x4d412c89d50a9a 0x1e84353890081c3 0x38435a83570f96) (w 0x24cc4e9825b149e 0x117402f86210cb6 0x10341618c4308be 0x27542a683970042))) (q (q (w 0x268c09a86e904b2 0x3863b3829a8043 0x38214dc90b1361 0x3861bc824512ca) (w 0x278a162c1fb1145 0x238c0e0894b13de 0x260c3a0801b03f2 0xbc647e83db0fae)) (q (w 0x1b6c4b382451295 0x193c2ef8526872f 0x2f0c06a89671386 0x1b5c29785310fce) (w 0x4d437386b50d66 0x17ae54988fc87b7 0x270c1aa83d506f2 0x26c443980210f9e)))) (q (q (q (w 0xc8c373890b0de2 0x252c499899312ce 0x19c649c854d0a46 0x24604887211a35) (w 0x19d612d86eb1071 0x1c86091813519f9 0x9ea3ebc2470541 0x2fec18c427b886e)) (q (w 0xfac1f382cb0b1a 0x1c342dd872c8597 0x68c04889028633 0x2d2c14d409186fe) (w 0x14bc35986f08347 0x27521bfc80b10e2 0x68e0d1858d98de 0x1cb241cc5630e59))) (q (q (w 0x16322b3c5630ace 0x240610d89b11216 0x368c27880bf01ad 0xc44018829b0afa) (w 0x1ffc04a83990fd2 0x7345d288531652 0x308c04881a30a46 0x61409d83c1139e)) (q (w 0xb40a040319202 0x68c0c2803111fa 0x308c3ff40319202 0x163205fc3d917c2) (w 0x24448080bf0062 0x16ec24d8b668063 0x365c06881e901b2 0x33644728cc68123)))))) (q (q (q (q (q (w 0x14346c487fe817f 0x2a1c16984a3017e 0x10bc6ca840d0bf6 0x103463440bf8bbe) (w 0x2f5a05fc5df017e 0x5143ff40d1939e 0x43c018413b829a 0x4ec0a089a3174a)) (q (w 0x5fc6118185005a 0xb6480837b022e 0x45c476802b1985 0x1ffc0258c568063) (w 0xe5c53f410f8412 0x506138867e8277 0x1dc41de8487089d 0x51634a884f10a2))) (q (q (w 0xd520bfc41b03ad 0x1bb44f5880b15a6 0x68e2098520830b 0x21020e6c4f70bb1) (w 0x340ae41d789ca 0x142448d86ba83d3 0x5e37780168413 0x9fa188c6490329)) (q (w 0x2343eb439986de 0x1636097852c890f 0xb2e1dc823f0595 0x8e4366842503b5) (w 0x106427141db962a 0x138e24a85208773 0x16ee03981f31881 0x3a400b85e51291)))) (q (q (q (w 0x1f3c3d28352802f 0x15f465640e984aa 0x126461a830a86a7 0x161c46985d90902) (w 0x1ccc4d189950bcb 0x31c2324c99f0e72 0x1dc62be867f8b52 0x15fa3ebcaaf002d)) (q (w 0x17c43c8925173a 0x5c42cb825304b6 0x1df461a88d30196 0x74c3dd87c313d6) (w 0x5c27a80b7063a 0xf145c783c91332 0xe9c1f083df129a 0x4b4488821503d6))) (q (q (w 0x82c4788a5f116e 0x26540ef89530c92 0x2654535899f0e72 0x267a0e9c99f0e72) (w 0xf260e989a30e66 0x43a1f0c3c5002d 0x247c65080d1021a 0x1cba068c9650ece)) (q (w 0xc6c1a289cf05ee 0x94c64b83570b36 0x21cc3e78869026a 0x264c35189c2821f) (w 0x43c070865b0c9e 0xb4463854d0dca 0x1b94378824506f2 0x35401688c70a9a))))) (q (q (q (q (w 0x1ffc0868884821f 0xb1c07082a1009a 0x25943b3810f0c42 0x43e1bc80d5048a) (w 0x2abc5ad8a430505 0x7dc45142c786f2 0x356c02f808f1882 0x8414d408f8caa)) (q (w 0x35401688c70a46 0xd145808962868b 0xd1606a89c306f2 0x20fc22786a50c11) (w 0x17c1bb880f0fde 0x3445b789d312c6 0x1ac43598967072e 0x231c2a686e50dde))) (q (q (w 0x264c20e80d3005a 0xe5e06a89c3068a 0x91408780d112c5 0x1fd40a240d181aa) (w 0x12e426885030e86 0x1fc4296853105ca 0x21c4417880b0b16 0x1bc412f886b10d2)) (q (w 0x258c09a82611166 0xe5c06889bb1732 0xd144c980d3083a 0x260c4e686e51386) (w 0x35401688c70a9a 0x38632780e081a7 0x43e4b389390de1 0x2d541ed8a2d1325)))) (q (q (q (w 0x21c4087824501a2 0x1ddc3be89eb1016 0x3dc45181f7167a 0x1b945578b5b158e) (w 0x231c1bc82810a9a 0x3540e088e3005a 0x38607080d2828b 0x706139826d058d)) (q (w 0x94c561841d1386 0x34435a86b301c2 0xb446381350a9a 0x51447e434581aa) (w 0xb446381459516 0x238c07b893912ce 0xe5e06a8b5b023a 0x3dc08e814511c5))) (q (q (w 0x38449c896716b6 0x231c5d189630382 0x320a0a2c0d5005a 0x23c07e899300da) (w 0x6c0f583e31872 0x325c1078045151a 0x15344c186e50a5a 0x4d430283790502)) (q (w 0x23e405802d118e 0x834264865500a9 0x1a6439882fb108e 0xb74186808f0b36) (w 0x1dfc0a282af0566 0x258c087887310d2 0x3844b389391746 0x153437285230382))))))) (q (q (q (q (q (q (w 0x15606a802d118e 0x16841788cb51001 0x8418d89b10f52 0x19c41ab835111fe) (w 0x1dfc3ac8c971326 0x21cc434841d0f9e 0x24e408788b304c2 0x153419986e50a46)) (q (w 0x94c4e183790502 0x35401688c7026a 0x154069826b05ba 0xe9408683fc811f) (w 0x264c32d813b090e 0x9ac04780d1068a 0x34c1bc80d5061a 0x12944c9408f80aa))) (q (q (w 0xb1c1cb804d068a 0x15406980d5011e 0x9a413782c6811f 0x154069808f12c6) (w 0x31ac3ff405581aa 0xd9c5578a43100a 0x258a047c963064e 0x108434a40b38166)) (q (w 0x183430588510d4e 0x1e9441f80610516 0x14bc409880f0efe 0x23f40f68c590b36) (w 0x1d1c3908ce71a5a 0xccc35886b312ce 0x94c2a686e51306 0xb446380f90166)))) (q (q (q (w 0xd2411484e911c6 0x258c1b3832701ee 0x3461038c5c80c3 0xf640af40d39a5a) (w 0xbd42918ce701a6 0x228c03b899300be 0x21cc3d2828d00e2 0x9d417780610de2)) (q (w 0x94c2a686e505ba 0xabc5a289c30166 0xd241148669011e 0x258c1b3832701ee) (w 0x186499802d118e 0x24cc03b83d91325 0x2cfa069c02d118e 0x1e8c3be817b03d6))) (q (q (w 0x1ffa070c253051a 0x228a069c36701a6 0x17c03880d301a2 0x231c499822901c2) (w 0x9d43348367005a 0xa0a068c2ef05ea 0x3441a440d3821a 0xd9c193827501a6)) (q (w 0xd9c1ec87fe81a3 0x264c0688ce7160a 0xd2411480e100ee 0x2cc13a806101a6) (w 0x24cc334854d011e 0xc9c1b3802d118e 0x2752030c52312c6 0x1864b180611436))))) (q (q (q (q (w 0x56c61480d315f9 0x18455d89a3064e 0x309a030c96306ce 0x31e45798993081a) (w 0x142401688c70aaa 0x231a047c54d1346 0x259a059c02d18f2 0x34605986f114ee)) (q (w 0x3c22685ad1089 0x146c28e857d07fe 0x264c4d880771492 0x231c29187dd0086) (w 0x1a6a070c6d3005a 0x264c54d89cf0832 0x147450583ff18e6 0x3c069802d118e))) (q (q (w 0x147a087cc6d0afa 0x34c08785850826 0x4ee5dd83e4821f 0x14745ff840f1325) (w 0xca409d8c3903f2 0x2cc4d88aa11146 0x1b4c06888730efe 0x231c4d181350dce)) (q (w 0x96c4e1810f005a 0x268c09a835704a6 0x2cc18d89bb01c2 0x21c43f888730f9e) (w 0x1b4c19587ff01a2 0x231c37380d30da2 0x128c26a40b3805a 0x10545df834d1802)))) (q (q (q (w 0xcac3ff80b30496 0x2ce06986d10da6 0x117c24b8c430b31 0x23f40f581e481a3) (w 0x264c03b8b771882 0x14bc20c859b01a2 0x21a43bf880b06ee 0x4d42a6822310e6)) (q (w 0x159407989a302c6 0x231c1a785010a12 0x26ec4b3851d0dce 0x343a3802b006e) (w 0xf0c1db8c39005a 0x34c0598349068e 0x2fe32680be8057 0x182c3478c2b0e5d))) (q (q (w 0x1bc435a86b10196 0x268c4f58a6310de 0x199c37d879d0f42 0x3462aa86e704b6) (w 0x32c47e8a930535 0x386373802d118e 0x177c12984430c31 0x38435a86f0821f)) (q (w 0x1e743d089eb10de 0x1b9c34c810f051a 0xd241148347139e 0x231c4c980770aaa) (w 0x2be445140e1805a 0x270a087c1eb03ee 0xf644c980d101c2 0xac3ff8c270a1a)))))) (q (q (q (q (q (w 0xd24114802d118e 0x24cc03086690166 0x1aac4e9402b81a6 0x33fa070cc0d08de) (w 0x7b445188fd1776 0x368a09dc1eb03ee 0x268c47e81a51902 0x48c09a812d0e9e)) (q (w 0x3444e1813b01c2 0xffc2fb85f11a16 0xf6428f8993176e 0xd3c3a387ff0a1a) (w 0xedc61c802d118e 0x273c1a482290786 0x18433480b3068e 0x34601580d31266))) (q (q (w 0x63462081351345 0x309c5d380370276 0x231c068896710a6 0x30e41a486e7005a) (w 0x2cc1a389cf076e 0x34c49980610cd2 0x1abc4c940d18056 0xb446380d100ee)) (q (w 0x24cc03086690166 0x2cc047802b01a6 0xb4463893301a6 0x4a015c66900c2) (w 0x2be2047c50f08fe 0x2ce03888a3043a 0x264c4d1842d0471 0x154c2aa854d1362)))) (q (q (q (w 0x346015802d118e 0xa6c2848c190055 0xb405988c681c3 0x1f419484228167) (w 0x228c61380b509f2 0x2ddc0fb80f711fa 0x1dfc05981791906 0x2fc4dd822310e6)) (q (w 0x4d449980211386 0x268c14d802d118e 0xac00580d101c2 0x43c620402180c2) (w 0x231c03b81350dce 0x17ac4e140b3805a 0x2fe01688c70df6 0x94c2cd80df0a4d))) (q (q (w 0x202c1ab83770a5e 0x2fc5bb877713d6 0x1ad435989670bbe 0x1dc37d89c30166) (w 0x24cc14d80211326 0x4d406886e70cd2 0x231c03080e11346 0xb440554021805a)) (q (w 0x72c5d783e30822 0xd342c482150a3e 0x4741a383290da6 0x8461c88e30536) (w 0xfa2010c02b0016 0x2c92015c3c1062a 0x24fc67f4061954a 0xe7c15a40ab878e))))) (q (q (q (q (w 0x2fe2e181e68167 0x105a068c19b1775 0x16f45ec40df8a12 0x43e2c281a281c3) (w 0x5a09dc3251289 0x1f5400b414598de 0x66e51389be831b 0x6965ba8bb9050d)) (q (w 0x28a20e0c5b91285 0x32c1ab88f90246 0xc74375825b003e 0x288c0cd892f14b2) (w 0x26da0f2cd4f136e 0x96c1ab801f1a9e 0x4d4376831d125e 0x267c50d895f0336))) (q (q (w 0x66e51188c303ca 0x79608d810b1001 0x6340f8819b131d 0x88e12d85a68337) (w 0x2a841488a3f1085 0x8e63bf87a50eb2 0x9ae50687bd1611 0x5c213aca1b12a1)) (q (w 0x4b43c6428383e6 0x23bc45480ff141a 0x854105821d11aa 0x88a145c31d03d6) (w 0xa1a111c31d0dd6 0x6dc2c381b918ce 0x28e415c8a14851b 0x7d412e83a71a92)))) (q (q (q (w 0x4b40e08be7135a 0x3544cf8bd111f2 0x3dc59a8a508567 0x154c14689ac8573) (w 0x3544cf82b90566 0xaa45f68286851b 0xace2d785090382 0x154c4cf82c7935a)) (q (w 0x68452342dd8a9a 0xb1a0d0c70d0b72 0x227a163c28d1216 0x166c177c5d709f2) (w 0x97430381eb03ee 0x1c2c1d887bb10fa 0x4d418e86e701fe 0x174c2798b7485e3))) (q (q (w 0x237c10a85890bb2 0x242c4d682f105eb 0x274c16e82c7133e 0x27444c789bf051a) (w 0x16e4143428d8336 0xa1c15e8bdc858f 0x2ed46a4861b0b72 0x18844f580cb04a6)) (q (w 0x7d40ba8c370eee 0xae421588f9025a 0x3544a6899f17a2 0x1b9c4c785531216) (w 0xc740cd89d10db6 0x2f9c4cf42b9851a 0x7dc17742dd81aa 0x1f0c3be8c7503d6)))))))) (q (q (q (q (q (q (w 0xbbe69588df0e16 0x85412e83b111bd 0x14842ec80f703d6 0x2dd427984090b0a) (w 0x267c09a854d05de 0x26b416e89d30d6e 0x263c0cd89d10572 0x242c4e8428d851a)) (q (w 0x2fb416342b98336 0xb1e0dc850914f2 0x267a095c5b90255 0x263c15c80d5058e) (w 0x3540dc899e858f 0xb741c5828685bb 0xb7606a899f149a 0xb1c16e85370e59))) (q (q (w 0xae406a899f0e0e 0x15f463842b9931e 0xb763b888c2858f 0x6964d68b2d0349) (w 0xae44d6821b05ba 0xb764c7828d1186 0x2002177c5851479 0x1d545ef83d91846)) (q (w 0x5c1bd821b17c2 0x171c1a981a485e3 0x27ca18ac98f034b 0xaa4290859b01ee) (w 0x1cb21a2c5850812 0x267c2a6834516ea 0x1b9c36585010a12 0x82c47c812d03d6)))) (q (q (q (w 0x2da40388c40868b 0xd4e0ec8b5b125e 0x2004310842908b9 0x3dc08685171516) (w 0x2fb44cf854d06a6 0x274c14386d7016e 0x7ac2c385cf0afa 0x82c47c821511be)) (q (w 0x28dc505821d113e 0x20044a1801286a7 0x2dd41a98d1318ca 0x1b9c1a28a371416) (w 0x82c47c812d002e 0xb7418a82f11186 0xbc60cd89d1131e 0x242a18acc7315e5))) (q (q (w 0x5c0cd89d114c2 0xb7617889ad05ba 0x28e45108bb30699 0xae44d642f1878a) (w 0x112c4438cea8573 0x21c05180aa868b 0x2ae10e81a4810f 0x2c240bc89d7002d)) (q (w 0x338c6ca435383ee 0x18845b485df0c2e 0x1b5c31986f1137e 0x5a1cbc28113a6) (w 0x2c241a983a586ce 0x1c41cb88730efe 0x1efc46f80ab113e 0x27442a686e503be))))) (q (q (q (q (w 0x69610581a48157 0x1dfc2a68d0711f2 0xbd617a801710e6 0x117a1a9cc6b1001) (w 0x117a02dc05b009a 0xf641a9439780b2 0x28da1a9c28106ce 0x185c206828707a2)) (q (w 0x18845b485f50bbe 0xbd431986f1137e 0x1b942a680ab06a6 0x257c0ef89d30dae) (w 0x2002055c28113a2 0x267a0adc15b02a6 0xd7a055c0ab0566 0xd8c1378801065e))) (q (q (w 0x162461f428786de 0x1fa43ca87648567 0x5c01e801b111a 0x237c60981ed1516) (w 0x1dfc4178a630566 0x1bc4439886b10d2 0x26fc4db894f0bba 0x3bc07284e703b2)) (q (w 0x274c36b897b065e 0x267c2a686e506de 0xa1c09181df03b6 0x1e54556401b925e) (w 0x3f444685dd105e 0x304c54589bf10d6 0x119431086550de2 0x26dc2be83ff1182)))) (q (q (q (w 0x25ec0ec851b0a3a 0xec2a686e5125e 0xf42c488de807b 0x12944a7403d8a36) (w 0x237c10b8a8b1746 0x232c01e80f71a6a 0x2004502826f00b2 0x5a44e986d70036)) (q (w 0x77c0ed899f06de 0x200200dc92f050e 0x6c47c8155029e 0x50200dc92f050e) (w 0x304a01ec36f0caa 0x1efc23588df129e 0x2c1464f80171aea 0x23e401e81db133e))) (q (q (w 0xdbc00d808d034a 0x27440b480ab125e 0x50c400401b92be 0xdc42258345189e) (w 0x6c461403d8436 0xb744af82b9007a 0x17ba00dc19b131e 0x1094645403d81fe)) (q (w 0x1b943718998811b 0x13402583628157 0x2c3c686830481df 0x2824009414182a6) (w 0x82c52a41538a1e 0x69621d80f082ab 0x50e1978143162d 0xb8a0edc4e9002d)))))) (q (q (q (q (q (w 0x15bc1d1851f16ca 0x820e4c1c90d96 0x74a010c9a300aa 0x3544ca405581aa) (w 0x177c68e816c83a7 0x26c20b6c24d0c96 0x1f1c01f428784b2 0x1cdc4aa42b39b22)) (q (w 0x3fc52988d08573 0x142c48442dd81ee 0x30fc2ec803f18da 0x11455389550b12) (w 0x2f244688d4b0076 0x2e1467b8ccd1126 0x1e943ac87f115b2 0x8c42f48837106a))) (q (q (w 0x19e431d895b002e 0xdf448e80770dba 0x73440a42e392ae 0xffc10e83210902) (w 0x2e142b982271126 0x1f043cf871d1066 0x3fc50685ef0f8a 0x1b7433c863b0762)) (q (w 0x7cc4fb42f58462 0x205456581cd1126 0x16bc2d488eb12a6 0x34ac2cd84810402) (w 0xbd446882150b12 0xdf415c8957002e 0x1b0c35c86bf0d82 0x1b1c48e860505c6)))) (q (q (q (w 0x2542100cca312be 0x102100c201144e 0x1f8406f80e70686 0x1064a9804312aa) (w 0x5ec15386a90ef1 0x2554468855103f2 0x157411882dd170e 0x254c2848041002e)) (q (w 0x289c4a880d500ee 0x257c363891d0c76 0x8044b18ca312ae 0x10e33d85e88083) (w 0x37e34b84311121 0x1060208389115d 0x1bda073c15705a9 0xb2a020ca1b0082))) (q (q (w 0x2ac429d4157842a 0x23f40fa8bfe8403 0xb640e442a79326 0x165438284531162) (w 0x3dc4d184f50796 0xae606a89248393 0xb2e1f884410a69 0x31b216ccad5002d)) (q (w 0x8c417542dd99be 0x16746d642e3863a 0xc74074823885d7 0x136408240e98dbe) (w 0x20dc032845112f2 0x40407487f31026 0x8c417f8bbd01f6 0x1bb41a780c10c82))))) (q (q (q (q (w 0x1b7c09a8077063a 0x14ec6478d0480cb 0x152c38142398462 0x19e41d8848a85eb) (w 0x15ac08243218dc2 0x30403289790802 0x3dc18e82ff069e 0x1b842e6810101f6)) (q (w 0x190407488371026 0x4d437680770462 0x3a65d68a8480cb 0x4160078cdf0345) (w 0x4fe09f841f0a59 0x71a0d1c1f11185 0x73424d8715035e 0x34ac24085d91032))) (q (q (w 0x22942c48c3f095a 0x6be1d383b107d2 0x4f435c84030595 0x31542cd88a7116e) (w 0x1c742b985d3144a 0x17a41ff86bf0d82 0x202c4198883044e 0x32fc3dd87c10eb2)) (q (w 0xc7433c86dd117e 0x16a40d741c78462 0x71c1d888a51a56 0x5c36388ab0082) (w 0x32320d7c6f706fa 0x22a444488a50762 0x5c0d7821d042a 0x22ec45a86f706fa)))) (q (q (q (w 0x1b1c02081f11156 0x17e4328864b0c42 0x1a2a0d7c6f30346 0x22e451386f30c96) (w 0x6be0d7828703e2 0x3041aa813b06a1 0x1a5c64441c7869e 0x161c10f85d88597)) (q (w 0xc5618a8016843f 0xd3c06083af1a01 0x231a1a2c3390687 0x11e430843538e6e) (w 0xac419883678d12 0x6bc39b88c28747 0x7c406a88c7035f 0x6be0f881ae878b))) (q (w 0xf4621885bf01e1 0x36141ad8c931631 0xf1445b8509129a 0x6be0d781f1118e) (w 0x1e2c50b1a1d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,93702598165064096694992915),(3,4848070369274782622717381442863238),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1474612),(13,917576),(15,770029838001851637697752670233),(16,9298122884637088776313),(17,11363649242107861958661),(19,130868728892618215167950853),(21,99517413458065),(22,138550613057660),(23,4787215711312213236697871265726632),(24,828761847507263621),(25,990907379897114757),(26,619037123143232545581431955590),(30,1032474637598514404287347662873),(31,80273342496881),(32,16711999542),(33,881448370989392170525762625572),(35,100617462104230),(42,16980295801),(45,936859236566360199),(48,846844681869239052068368752647),(50,20097041462338937989535151135166901991527109959705),(52,126034243265919892595023877),(60,4442283510989952532075843041722500),(67,544754372781592879295945121925),(69,950370032562618505),(70,123709488226505),(71,1013428127752880263),(72,5111603023376948925511746670624892),(80,1207024624592855044),(84,68009641239055924328562821),(85,126458199482487),(86,918838238302544004),(89,138001394286764),(91,15101190319),(95,932333094467485838),(96,1491011),(97,113260906021007),(99,515045321926098099812703469702),(101,93696104699460626340372505),(103,1013431975908999325),(104,67101913856677374468432014),(105,1135006621899997308),(106,2072663),(110,262470492037476336092465086468),(111,15503909071),(112,1117015317564457080),(113,130869245464505973024653331),(115,1040449725516734599),(116,31240913386210107012432263249171464682584049631236),(119,101167351799943),(120,14899929286),(121,116010960257179),(129,123709488251078),(130,981897979001733253),(131,968373436022988947),(135,123708816654469),(137,9150616485492067344504),(146,11400619292548458135574),(149,14698602646),(155,8052963399303364421297108674666500),(156,3984960646211910934569),(157,262463237633895815541051154436),(159,103366625961301252696891399),(160,8302003219252859297939),(161,12282175635),(162,16711360564),(163,70126184003803232857030790),(169,8302003219252859027591),(170,123709823778975),(171,123707407655069),(172,14429905055),(173,118209782145156),(176,963870386419859607),(178,3449191),(179,138003609215111),(182,623997043955529854551355359364),(191,812120101421584155593287475208),(194,124824837894019089818902550),(198,2039860),(200,7424248316578778289887558092046406),(201,10404391531424638009371),(202,812120101089506725772310945817),(203,1270082716897075218),(205,16711024712),(206,990912328638914717),(207,14094540948),(208,66499000721093323551645828),(209,16711024664),(210,8486515705882772832390),(211,1139534414541717664),(212,1013428127148531847),(215,16711999512),(218,386578382959305066761281567924922548912145),(219,139103322202327),(220,139102650998985),(224,1794263),(225,103372381480560789593669654),(226,6715339975152680247319),(227,6287839163020111044943508718927876),(228,564565342824991149002800676885),(230,1013430876196044945),(233,139103255052384),(235,18777455028960228871613559858062827528),(236,125908175888532),(237,12282208308),(238,3732416506927285264232335075369033),(239,16980385975),(240,16710549528),(242,10537312390),(244,6715326495144419573893),(248,2039961),(256,2048741263435844908713440731889672),(258,2454463750954141532807764686045201),(260,1026942775261200516),(262,1130530513351966886),(263,12617996333166656675859),(267,6641530511650326749316),(268,64987400661665223802036359),(271,1139536065151434912),(272,16913375373),(273,31133566345106709893292054),(274,14430101654),(275,107598382910851808959569961),(281,89464348029139843910148101),(284,2535581006341135157492696559722516),(285,10773132750418941878276),(286,8265145769249180598430),(287,101165808459921),(299,32702415023542671729326757736682542253991788879876),(300,138555177050236),(302,2454389457624683023001919437324308),(304,31435871735624142365597703),(305,10846928735012546469894),(306,127008962437301),(307,10847144912193109417990),(309,309511608144956658305802051592),(314,136902620020790),(315,1135030259520774240),(316,1117010368754556953),(317,4706091024657542326584348369027206),(321,84625951183758698876117000),(323,138555176222816),(324,10367538570177045381128),(325,37388594262034125702552475287484178457),(326,504442744375517209),(333,138553498501241),(337,2109588490735310581551822616559624),(338,9298203974172413665476),(339,5679698671254388260722213331869718),(340,123709957972169),(341,36574286079820937403113480),(342,136904097325206),(345,544750442702763470776028938353),(346,12483674284),(348,139102583586856),(350,139103053652156),(351,124825059259460919339827222),(352,107598678058756990325727277),(353,125909182669001),(354,9297807599672186118169),(355,123709958086809),(356,71335183677961894102442152),(357,15503990991),(359,693306874489548260895185092628),(362,1040449725516660871),(363,8560320698772861632646),(364,136904768413748),(366,115462546628741),(367,49187399129987718660791845226631184389),(368,287228385538451353318900047892),(369,257522057164172480027539349524),(370,12618036865012607426579),(372,59485224696296771090072243376925253698),(373,103367511445551387431854102),(374,108505150873358752861700110),(375,123708817088660),(376,1139536062399815828),(377,89464680084040121072164881),(378,84628017435285879810891796),(383,2048763556934763688188181169250326),(384,14610330271413866733609),(386,981902929958609095),(389,981902380337037398),(392,812125239024240087946303447065),(394,7932946729590055813172),(396,1794207),(399,16980426926),(400,63145550647121569770728624058783793181),(411,1387141674136010772),(416,3514653),(417,2535563662182935433296210846433284),(418,3434484921033132443516923968822504812766707716),(424,1396149973036613654),(425,1134990676565172248),(428,1121513967375269942),(429,16980222140),(432,5030552625516973389041000359534712),(435,338960952825432447264662359866403302989956),(437,136904701681871),(442,6652910155881944660735416041021465),(443,103366404595866019574505497),(447,8681893885409724608926462415396886),(448,69521425950599287018160262),(449,109957673000977),(453,14430101705),(456,11437512783995016241174),(457,61964864567030738534408327),(458,15973769438),(459,7674750865950549016711),(460,8486335540454449537158),(461,124826092160020613624643610),(462,8191205651871689859214),(464,100067639189659),(465,22747284484472361844671398918730236749254195470468),(466,12416639028),(470,1139533865658450016),(474,84628054184645643940839441),(476,1013428127752437831),(478,14647043593583743614985),(479,257522661258232982507327135769),(482,14698127508),(483,12685000861),(484,14362288214),(486,11363716799950899028004),(487,15973752991),(488,127008023109791),(492,905324692319305875),(496,16980090932),(502,139103322128580),(504,3969998171224803875597914686913573309043097604),(505,16913268857),(506,125907571515539),(507,108311694327940),(508,109411205955716),(509,116008275722372),(514,136904230830134),(515,1459221259950268420),(517,9335097462319832735945),(531,8781695141206782714022),(538,1031445274437066899),(539,963883583378350214),(540,1035941177416278150),(542,1035945575865442438),(547,2109588500407897883215809248133128),(553,16980476061),(554,107598678099293235598630980),(555,20106967047813608460723955482361258009),(560,41875387953297746902003608734978605221),(564,968389382095954055),(566,96768701497501),(568,139102650605721),(569,15053020595190753755202),(571,9298280535364602503316),(573,113809252466820),(576,123709823770784),(577,1906764406486521671394827677384724),(580,12282404887),(582,103366958002694579468787734),(583,703177750449056501326776868884),(584,886468435123296014099766976591),(585,126941195970631135958433804),(594,1031434827734524040),(595,101166815191200),(596,7895909108658213396501),(598,15100797085),(599,4427119891651573693960647503465179189317148693),(600,93394131800751464596078652),(601,139102986469564),(603,136354877857879),(605,126941269766614630185615374),(609,7637744768020833730696),(616,812120101569158100485778120709),(618,138554371571901),(622,126035128835749417312296977),(625,120960306487444),(629,2271892347914856037619194541916176),(643,1013430876397609145),(647,123709756727431),(648,123709488226449),(649,123705729663118),(658,6715326495144419672197),(661,123707407458461),(662,12617996333166656798742),(665,232759326963731751916120752148),(669,11363649242107862130708),(672,69521167673662057521266822),(674,1008916275814670423),(679,1818835),(686,1139536065151434937),(687,101712878960664),(688,1139547059999326328),(691,1810651),(693,217903744076398367667885776903),(694,16980254925),(696,10330613570575056158737),(709,1022571721747150195846537592854),(710,103366625961301252495368217),(711,15101255830),(715,76473007712840831026495640),(723,19608202276097197868631411723912552470),(725,123709756276895),(733,20106967047813607907254048487318405137),(738,217895582757038166813528195080),(752,130307430326444),(754,1139534415145467990),(758,881448370989410184922258546724),(759,126034501659974902867107860),(761,126457259827241),(762,1843419),(769,76170886956408317247062180),(775,886400735498763035595321565225),(777,138555176222774),(778,8449626711987857039533),(779,1044962122311262409),(782,9150296695277598482455),(788,287234733911821991750637264932),(793,13872496542763081990185),(795,14698143901),(798,125357748330601),(799,812122821726039217393512292420),(819,89464311009554755215458329),(821,138555109933176),(822,118211594543254),(823,1818735),(825,15436906723),(826,33249260523575288963399721),(827,139103254085660),(831,123709823869081),(833,123709823778973),(835,103366958029716727928602697),(838,138554371571884),(847,131407076245678),(849,933438225492912351417513467929),(861,1026936177184374916),(862,125732454672478996179132433),(867,16711999657),(876,968382234062151812),(893,3800421132487614603289),(896,115462211051653),(901,93091900341310668878880793),(914,14899929223),(915,20106967047813607907172984244184227860),(925,35667481106718509660282921),(926,1751936540138848260),(927,1712335),(928,1769950938648330244),(929,1787965337157812228),(930,10846928735012546469897),(931,1031425481885761669),(932,122060220211335),(933,1823994134176776196),(934,1842008532686258180),(936,124824616366432827151122451),(937,711652309847171095),(939,122060220809351),(940,3547445),(941,129660504112334830194294803),(942,15237542059880044871702),(944,8412697195593711812805),(945,2941239),(948,3481873),(949,1751958533056086060),(950,262474118076930293647676858374),(951,262472305979671133941301526556),(953,13208945173718608044105),(954,70126220951341722898841734),(958,3514649),(959,3547417),(960,846806604210834098700056838183),(962,3318043),(963,3416349),(964,262470492037476332793191841836),(965,3547421),(966,11400231966485950660616),(967,3547423),(969,16040902799),(972,3252519),(973,68623504908040331697814292930874253321),(976,3481897),(978,3547433),(979,14942340130748496445506),(981,1783483730447679532),(982,124826092304153396034289690),(983,1819512527466643500),(984,1842030525603495980),(985,126035128804232467466305562),(986,125357748199465),(987,2048741269480584687254327867416598),(988,2109588490735310590562870363340808),(990,2531609),(994,115154169283443240294711316),(999,3547447),(1000,126035018231867610875183154),(1001,1130504673687797908),(1003,12685000756),(1004,108202698242201285109932073),(1005,138550679707702),(1006,118210990350469),(1008,139104932864148),(1009,103367511432038939214684179),(1010,3285317),(1011,103366958002694580072947734),(1012,13154820243),(1015,3481929),(1016,3514697),(1019,74960817064825511073480744),(1020,14610298737421724516418),(1021,981897982156013608),(1022,1013431426019295304),(1023,1134987379439861884),(1024,9798992004),(1025,963850593599782998),(1026,846777897163571333),(1027,8449622215535994978509),(1028,66498484090639526938181777),(1029,3383639),(1032,3514711),(1035,1035947774888738918),(1040,1008886589873487968),(1042,53198639737299335484866695),(1043,7895918079571503816727),(1044,31133566412668951580811305),(1045,107599010100150317097787465),(1047,3416421),(1048,3449189),(1049,3481957),(1052,16779026651),(1054,139103322128532),(1055,3481959),(1056,2109588500407897883215809248149512),(1060,1067478469435760772),(1061,3456759802610970293228846808983953707041439748),(1062,693273021577825671729526317081),(1068,1117012568181407864),(1071,1035928531757236384),(1072,108203030288100962368938063),(1073,4645201700444790253693602452676741),(1074,123710025072775),(1075,16980345005),(1078,138004749852849),(1082,1062975420302393508),(1083,126457259958377),(1085,3416445),(1086,299617156656059775173943246868),(1087,89464679944432381115809817),(1098,1117016417478754424),(1108,900803498021822473),(1110,14430118095),(1113,257522661258232982507327111193),(1120,1013429776953188487),(1127,75868913773947637013864648),(1140,139104194584783),(1142,115458989695109),(1146,1135033558257049705),(1153,1013411081496985736),(1154,103367511418528140332621849),(1155,8052963399303364421297108674592772),(1157,16912425057),(1158,138555109081185),(1159,1044962120431952038),(1161,137454457438383),(1162,136353804632183),(1163,2150128559605231334346751075393563),(1164,123153691910240),(1168,138553498476640),(1178,1906764406486890507193261574201352),(1179,136904298913992),(1180,1135032458745421929),(1181,810733705035423879),(1182,138548666638360),(1184,2109588500407897883215809248149521),(1185,1818843),(1187,14899970263),(1198,139103053660256),(1203,138553766912117),(1205,136347831435361),(1207,1031438677367398553),(1208,70126147137333933349601433),(1209,72241878047169870420320452),(1210,9335178531511306256594),(1211,1135017065582633065),(1212,107602515179684354985713700),(1214,139103523578066),(1216,1116972980930379896),(1218,1022563257273840241868556894227),(1230,19275996696640531701773554442528407620),(1237,1008926177124515936),(1251,84628054238688839737745430),(1253,389300641935232441916208542080267184160785),(1260,9150598490336890331256),(1261,232759326963731751916120752136),(1262,31133418915280303409061913),(1263,12618009843414641926169),(1264,103366241173657),(1265,11363739315200122454036),(1266,118211594543302),(1267,2810185),(1268,12138380987250208456726),(1269,3383607),(1270,2393542229418190921537392270819348),(1272,15089733919008555704326),(1274,2393557092557860895820887300947976),(1275,2393557092255444932944096265420817),(1276,12617996333166656643094),(1277,16846127252),(1278,139104932823188),(1279,11437512784544503603222),(1280,11437373172956055117855),(1281,16980476124),(1283,1013430876397756615),(1284,1013428127551529110),(1285,115462211281029),(1286,11363757328498918924313),(1287,1134995625105686558),(1288,113643491687314119574593577),(1289,108203214782563847118823494),(1291,120960708944025),(1292,1116981226327769118),(1293,2039991),(1294,138003474841748),(1295,101715094208552),(1296,16980345013),(1298,15101296799),(1299,16711999689),(1301,1013411081496887429),(1302,1031448572972048548),(1303,812120101089506725772176728089),(1304,2454458795566506023752210066104342),(1305,1044961021121839240),(1306,8707894651363880632489),(1307,123709152665801),(1309,999917328266346631),(1311,11363757328498919055401),(1312,99516339658888),(1313,103366442524819),(1314,109413554888838),(1316,13758783636),(1317,101166882218137),(1318,14698602694),(1319,299614738804488115303301300246),(1323,3416373),(1325,8707908163813708087502),(1326,127008694231247),(1327,963858841211764822),(1329,3383655),(1331,123708212748441),(1332,123709488038047),(1333,16980385980),(1334,123709018079391),(1335,900819989153259574),(1336,703187724824897537175839735820),(1337,1044961022799651021),(1338,112713432014996),(1340,14899929238),(1341,900805695502098460),(1342,1337602078234935316),(1343,1044961022799585444),(1344,16980492510),(1345,14647012062339038109700),(1346,3813588059840100953665745196412329075820142596),(1347,9298203974172413624516),(1348,8043730788922128744582),(1350,252559716987521837668862312452),(1351,232759326963785807757710770198),(1352,986396082614501511),(1354,13872496543862660726837),(1355,16845750444),(1356,101166882218141),(1358,8191196629828961018006),(1359,1026930674592751688),(1361,1031427681043259561),(1364,1013431426019033128),(1365,99135717629532080812924953),(1369,695755551375809803273168797718),(1370,1076486768202145926),(1371,828761849185280148),(1372,2695449),(1373,12282405014),(1374,900799097895395409),(1375,756683907134595081),(1376,2433305),(1378,125908847091913),(1380,2072814),(1381,819741999438700567),(1382,1022614034150836707867652309014),(1383,11437512780696078565398),(1384,1044961022799282309),(1387,84628054238689389224984581),(1388,89464237222577360865640456),(1389,7674638256168252850185),(1390,127008962322565),(1391,125908846542981),(1392,762637562868388334203147034674),(1393,1040432131183206535),(1394,554659404659050867546205044872),(1395,287228385538451353318900097044),(1396,123709958095005),(1397,15973728443),(1398,7416419872882147139732),(1399,136904768397465),(1400,101166748008605),(1402,138003609002161),(1403,262463237744553761983627837444),(1404,101167217770641),(1405,812122821762932697843678453768),(1407,8412679160296561352741),(1409,1121523316177813670),(1411,262474421489161483201370275844),(1412,84628054238687739957616648),(1413,1040455223410835663),(1414,123709756727494),(1416,14430027926),(1417,125908510998661),(1418,16779059415),(1421,16779059359),(1422,136904567234744),(1423,2231322579062941979623303044972566),(1424,17281748995341499459303909360840900616),(1425,89464347903039054343864345),(1426,11437373169107428777991),(1427,828754151395762311),(1429,940872213290279999756806357052),(1430,123708817088672),(1431,123707407581341),(1432,84628054328759732505067537),(1433,968374537145335943),(1435,828750302635278469),(1436,968387730076852374),(1437,125908846977172),(1440,101167352135703),(1441,8377209640310172735990668854747161),(1443,9150485859658302169097),(1444,7895918115861831000198),(1446,963880278937100359),(1447,1044962122310688903),(1448,2454463747326441646688199405412374),(1449,130857387475110),(1451,99139185693987379016704008),(1452,812122821762932697843544301585),(1453,99517480640660),(1454,118210654806169),(1455,16778666159),(1456,14899675296),(1457,1067476821510561952),(1459,1135026966690889852),(1461,819742001116930071),(1462,8301980702354099962007),(1464,31133566403653505653219348),(1465,1076461478293684399),(1466,123710025072752),(1467,84628054391811227068342280),(1468,1031445274437263513),(1469,963870386419851397),(1470,828762948495474838),(1471,66497856797758229383905413),(1472,122608969900183),(1473,121509860581488),(1474,89464680084040120937947153),(1476,1134986279256465449),(1477,1117002664724062233),(1478,900799095143538729),(1479,16980091054),(1480,1135011022027219100),(1481,900806795013726238),(1482,127005942538415),(1483,279808000370424893023302664236),(1485,936859236566106183),(1487,109959283810345),(1488,9297978755151536250903),(1492,11363757332347545362452),(1493,120960977109061),(1496,812122821762973238486863740936),(1498,2072798),(1501,12483698833),(1502,2352974937655355013874126740987924),(1504,711654505246302225),(1506,905323041642455173),(1507,84931208287543697500405808),(1509,123707676074137),(1511,1117018059497611305),(1512,16980304031),(1513,1013423729102028959),(1514,137454390198446),(1517,1035950524204638342),(1519,110513066680473),(1521,120960373399709),(1522,119687567288493311217205314),(1524,7674777890300112208007),(1525,3062901368278893432488107186528264),(1526,118211594543305),(1527,1139547058992545912),(1528,123709823778969),(1529,120960373399685),(1530,120959769190533),(1531,8265109703064537825376),(1532,1135043453593198689),(1534,990906280721301637),(1535,84628386370159656816549910),(1537,107599010140684363347304516),(1538,13872496536165005320245),(1539,11437373172956055117849),(1540,900803494868099159),(1541,8302016732800453058632),(1542,2109588490735310581555671108599816),(1543,103365905473693),(1544,15101190304),(1545,36573843357952170841579545),(1546,980480550969046753614878007362),(1547,89464237222577361335427080),(1548,123709488251015),(1549,138555176222744),(1550,828750302635253896),(1551,123709756727456),(1552,103366375415956),(1553,828750302635262087),(1554,103366404595866019775832071),(1557,1135029716073283614),(1558,123709756571796),(1559,123709488234649),(1560,14899863751),(1561,1008898683897258024),(1562,16980386011),(1564,103915996545052),(1565,131407076384942),(1566,103366958029716727928528918),(1567,14765236371),(1568,2454463750953809558968432324689928),(1570,2072733),(1571,136905171460325),(1572,1035949974515990728),(1574,2231322579063310946033274303594518),(1576,136347764326487),(1578,14765711556),(1581,846778996876370065),(1583,125908847050953),(1584,812122821762932697843678519313),(1585,107598678099293235598630948),(1586,1013431976714690761),(1589,12282404999),(1590,14765670533),(1592,123709958095001),(1593,7268863942938726662278),(1595,2039977),(1597,255046176938117856474140295190),(1598,999895335282401430),(1599,120959769223301),(1602,107599010140683813456879657),(1603,16711122996),(1606,257522055762161382530610438152),(1607,2924853),(1608,828749752879464596),(1610,123709488210121),(1612,123709957972128),(1613,812148209205144608904839503897),(1617,16711999717),(1618,1013431976714698909),(1619,125909182554260),(1621,981897982155833478),(1623,123709018079389),(1624,1013429776953229513),(1625,123709823721632),(1627,93696104915636158239940630),(1628,767558491469035524589986586649),(1629,1035941177416278183),(1630,9297807599670575439881),(1632,14765301893),(1633,950360688592978068),(1636,125908511432852),(1637,70126147051756743531069572),(1638,11363757363134139375652),(1639,909407),(1640,7637744766371566289032),(1641,123707407597721),(1642,67963718123630520544414784668303507460),(1644,1031445275041407124),(1646,8486515705881766191264),(1647,121509860581509),(1648,88517128732700),(1650,14905446623357811671084),(1652,402911604467305548626650698080924291088388),(1654,114852565071885135562367005),(1656,846776246755074196),(1657,15827698258648691277843),(1658,9298199470571309834436),(1659,11363757328497979400217),(1660,12148088992),(1661,9150409306713055330424),(1665,89464975092337560468619289),(1667,84628054391823321830498329),(1668,100616455241779),(1670,123709756727446),(1672,1126026365042745478),(1674,9298172442926566572048),(1675,1117015316825890936),(1676,103371385721188871769309206),(1679,1135030266232430748),(1680,108203030288100962167349295),(1682,1117016417612955768),(1683,245448422574926069058715598029328151317532899547348996),(1685,15101313181),(1686,9297983259302731743356),(1688,3456776136663468934723753534793701462294863894),(1689,9150233644879191466009),(1691,136354542641272),(1693,126456051982423),(1698,108202919607636518030991401),(1699,9187527987482803634230),(1700,2072783),(1703,16711983305),(1704,131407076245671),(1705,11400484168065083408392),(1707,1117018059967373385),(1711,1026943868463816800),(1717,138000991568022),(1719,93091567993669817861308421),(1720,123708951306400),(1726,1139536064816046284),(1727,1139532215585407016),(1730,16980435164),(1733,2150150844642001512495154605703212),(1735,564568668035208509967952314565),(1737,8191286701821508370577),(1738,127008962584740),(1741,130306893562061),(1743,1026935627428962436),(1745,125908712800453),(1747,28413003779754060390014983),(1749,139103322054804),(1753,11363649245956488470569),(1756,136902620020760),(1757,14765744276),(1758,16980418765),(1761,136897251049496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a164c2cd0591 0x4d44134117822e 0x13b44608a88859b 0x1f427f43db89e6) (w 0xf8e22e8463092e 0x17642cd81eb13e9 0x330466143fd8ba2 0x32aa209cbf3023e)) (q (w 0x73220bc0150026 0x18e449441cd8426 0x23a220fc7b5125e 0x1cdc4d144238d2e) (w 0x227a218c99f0857 0x27a40bf43838706 0x5a21dc59f0836 0x4c544411d823a))) (q (q (w 0x1c8c2b184168883 0x9ea221c70706b6 0x112e2ef800b15ba 0x1b456b87bd0045) (w 0x1f343be81768047 0x80603b820088cb 0xd5a011c1010045 0x295c4f5853b02d6)) (q (w 0xc7456c879f0f3a 0x354c29d416b80ee 0x12cc08d884888d7 0xf2c51389fd08a6) (w 0x2322229c5e30b2a 0x7d40fc88d717a2 0x105a237c1af01aa 0x361423fc5810b22)))) (q (q (q (w 0x1544100448781be 0x121c4c381c9124a 0x10418e86c7144e 0x63419980d50e22) (w 0x11bc2f181af02d2 0x121c4ca41c988a6 0x35437b8a270aba 0x265a0e4c1c90bc6)) (q (w 0x72406a8ca3090e 0x404035846a8393 0x1d641a2835680d7 0xd1636f831d0f9e) (w 0x1cdc05080730335 0x1e0c3af81970e3a 0x4c400c80090e7a 0x29c40d9812d024e))) (q (q (w 0xd04441817b02ea 0x15dc3e187590efa 0x30436f8a0d0762 0x3fc020831d069e) (w 0x260d781f9031a 0x15f42c28da30ec1 0x3c453c894716da 0x16bc2848b0b144e)) (q (w 0x7b403b81708033 0x194c16688f1124a 0x3fc02086f30b6e 0x289c4c3818d035e) (w 0x283400c87c30efa 0x6340d78041063a 0x226410e85d28143 0x265c1908b850ae6))))) (q (q (q (q (w 0x194c325892515fe 0x267c05086f30c42 0x1f0441987a10032 0xc7450687591106) (w 0x2860d78041031a 0xc841ff857318a9 0x20cc07f82310472 0x28343ac88830f82)) (q (w 0x6bc020818d063a 0x65c3638926832f 0x26240e482870c72 0x328c4d24197944e) (w 0x2844ca89ad032e 0x263a050c1c9050e 0x242a881978e6e 0x29e2004ca27035e))) (q (q (w 0x1b1c49941b39856 0x26ec100c2010643 0x3fc020831d1946 0x264c2a881f9031a) (w 0x6bc0e48a270012 0xf440ae40098142 0x3400582dd0cda 0x6bc0b48041069e)) (q (w 0x7d410040a18a12 0x42c3ff80e711fa 0xc744dd86bb01ee 0x264c2a88041031a) (w 0x14240d781c9144e 0x7244718ca30142 0x200409182d481cf 0x1aec07b810b08d6)))) (q (q (q (w 0x24bc050855100ee 0xc7446f828d136e 0x289c0d78041031a 0x11aa100c6c70a12) (w 0x1cdc100428d80ee 0xd0a073cca301ce 0x7d414687b701f6 0x36ca100c31d025a)) (q (w 0x2ffc3bc820114ae 0xc7409681f500d6 0x39e00480e68403 0x31542c980df082d) (w 0x8e441083ff1522 0x26b420f80f70216 0x28436386bb124e 0x262446c89a50a12))) (q (q (w 0x63418e833302d2 0xa1c51381af0082 0x39c00c8ca30392 0x17bc35e40198012) (w 0x73407b88990143 0x367c54880130a42 0x30fc19981691006 0x412073c9970b12)) (q (w 0x39c636811b0a16 0x2bfc4cf89970cf2 0x17642408621124a 0x162437986c71946) (w 0x268c51381af031a 0x6446b82150392 0x72421840098012 0x2600c8009132a)))))) (q (q (q (q (q (w 0x21043bb80450eb9 0x66098806302f2 0xcc458184c706cd 0x724005816d0562) (w 0x1c008818d0666 0x242918a270c96 0x39e020834f0bbe 0x5d60ba87bd1751)) (q (w 0x14143a881d50325 0x2ef41178003120e 0x1eac3d784af0f0a 0x202c2a5834f0182) (w 0x27ac1ab8255180e 0x64e18e81350dda 0x8e607f8d531419 0x1204158c5a9082d))) (q (q (w 0x105a0e6c1cd0ba6 0xb2c3fe42d5892a 0x3dc2f7879e85bb 0x125444b8521170a) (w 0x12042d484171816 0x8c416e85d90ba6 0x328c4c587b5153e 0x262436389230516)) (q (w 0x6bc020818d02d2 0xd5a145c737144e 0xf5c1d789eb0eda 0x27b40ba877707aa) (w 0x13940f982cf0032 0x66496831d0192 0x17642e984f70561 0x6444742dd843a)))) (q (q (q (w 0x26d40c9401991ce 0xea438c80190bde 0x1ddc52b8ba9075e 0x1b7c37682cf0ef2) (w 0x4d42a58abf0472 0xb541fe4019863a 0x148428d85010a16 0xb7455f801901ee)) (q (w 0x28942a581350dda 0x105a00cc6050596 0xb562be82cf8596 0x194c00c82dd8b0a) (w 0x6343798ca30c42 0x241458a270082 0x7b40ba4019835e 0xd0c0b587b68663))) (q (q (w 0x106c3fc85590e3a 0x1b042b585310e86 0x89c2f484010d7e 0x204c41b888307e2) (w 0x1ac11880fb068a 0xd3c0608679051a 0x1b7c09a86ed063a 0xe8a0b5c6470a96)) (q (w 0x112c13d816d0022 0x177c3258c4706d6 0x1b1c493816b134a 0x1cdc14580191352) (w 0x1040c68333069e 0x148c51381c9035e 0x81c04840198012 0x1df443f82a71712))))) (q (q (q (q (w 0x1f2c3e682c90f42 0x2c5a7835702da 0x1c129805700a6 0xccc1a7828101ce) (w 0x4d4376818d063a 0x289c4c981af0082 0x192c2ef80090a46 0x72400c8287188e)) (q (w 0x1e0e480190642 0x10043f6882f0bd9 0x1d0c3fc8d270cf6 0x27ac4058b2505d6) (w 0x1384376834f0182 0xa9a029c6390876 0x36cc17e83a7181e 0x1ddc3ce87bb182e))) (q (q (w 0xbfc07d88e300a6 0x1dc146806b0462 0x26ec37086c71266 0x264c4e68551000e) (w 0x63418e8019050e 0x2409a8a270392 0x274c003c041035e 0x194c49740198392)) (q (w 0x28fc0c94053800e 0x24618e8a0d0dbe 0x28fc5d484af0f55 0x39e18e834f0182) (w 0xff452e84951b1d 0xf144bc85210a36 0x26dc3768a270b12 0x4d400c823911be)))) (q (q (q (w 0x634020831d0012 0x1cba0b6c007035e 0x1945c185c30d2e 0x5b44d6820111f2) (w 0x3ec1a288df106e 0x1ac118823901ee 0x27144db8077051a 0xc74310864b00a6)) (q (w 0x10409a86ed031a 0x242a58019000e 0x1c4c786f3035e 0x233c3974007944e) (w 0xf6a004c5af0e5a 0xb0c62f84670a1a 0x35c45544019881a 0x2c66540419966))) (q (q (w 0x14740458aef028e 0xfd42068657000e 0x160401a851a80a7 0x1c940f440358e12) (w 0x5a032ca790412 0xdf400b406b8786 0x2aa46d18518828f 0x223c55f826a82db)) (q (w 0x161c27888cd1266 0x174c2eb8d2b1552 0x152c00b831d0b6e 0xdcc2af837d123a) (w 0x64e10586ef0dee 0x16c40038cdd01e1 0x82c21f8193124a 0x16ac59687fa8327))))))) (q (q (q (q (q (q (w 0x82c0c9892317a6 0x6be6888bfc8327 0x1bdc1be81211276 0x1424075821b042a) (w 0x28dc59682ef0d96 0x1c55487fb09e6 0x1bf42588a0c81d7 0x19e436e831d0762)) (q (w 0xdf449480170e5a 0x24cc37986f70cae 0x16cc2e885730b0e 0x13b450d891d125e) (w 0x854466821b1156 0x11e46be40418082 0x1042fa80ea8393 0x3ae6a485968083))) (q (q (w 0x5d42a580091249 0x248c0f680ff0762 0x14044fb4009825a 0x5b449281e983e6) (w 0x12042cd85af111e 0x8542c48d2b039a 0x3ac4998009119a 0xdf4331812d002e)) (q (w 0x1bcc2fa83890abe 0x1bac02089230dee 0x24ac3778a1b123a 0x260c988e7000e) (w 0x97c69087630195 0x188c60140418dd6 0x24bc0048c3281d7 0x5b62c081c88013)))) (q (q (q (w 0x6e40b68bed0ff5 0x1bcc00386630a12 0x31520b6c0091266 0x64e6a4847f1b46) (w 0x2449981c98382 0x2449982b902da 0x27942638a808013 0x368c2f0416d8b7a)) (q (w 0x2ed443385190b72 0x14240b68d7f1406 0x3242100c0d5124a 0x201400b41498292) (w 0x89e2e18d928413 0x5da13dc6cb0a39 0x24ca036c06d0202 0x1b9c393428b8e66))) (q (q (w 0x24c4100828a854f 0x4b42dd40098012 0x2449742018dce 0x86621282188013) (w 0xe6a145c40d12e1 0x16e462441898312 0xcac00b42b988fa 0x43e08a810e8593)) (q (w 0x30ba175c37b002d 0xd2400b42ff915a 0xcae1a380168643 0x5a1a1c36d002d) (w 0xf0400b4345876e 0xd261a58016868f 0x4821a5c34d002d 0x46400b41218666))))) (q (q (q (q (w 0x43608680168233 0x5a08fc11f002d 0x90c00b434d86f2 0xd9e1b480168487) (w 0xf4a193c327002d 0xca400b43698666 0x91612280168653 0x5a124c249002d)) (q (w 0xccc1c6424b8496 0x936199824c86d7 0x5a128c33304a1 0xccc1d0436d9482) (w 0xdee55d801686f3 0x5a1becb5d002d 0x2be400b438d956e 0xe861998b908737))) (q (q (w 0x5a1d1cc21002d 0x282c00b43b787b2 0xf0e51080168783 0x5a1e2cc39002d) (w 0x31cc00b43d196f2 0x41e083801687a7 0x5a1ecc7dd002d 0x291400b43fd942e)) (q (w 0x10965ef8016883f 0x5a21dcbc5002d 0x217c00b444b9796 0x11ae252801688a7) (w 0x5a237c489002d 0x33e400b447d9546 0x44e08980168913 0x165a245c9e1002d)))) (q (q (q (w 0x2d6c00b44a58666 0x85e1998216895f 0x1182258ccf1002d 0x1fa400b44618666) (w 0x12e652180168967 0x5a264cc6b002d 0xb5c00b426584ca 0x139e30a801685af)) (q (w 0x2a42017c333005d 0xccc49d44e98666 0x13d63a3801689e7 0x5a023c047002d) (w 0x1f4c00b402d805a 0xc6018801689f3 0x5a010c021002d 0x34c00b402b8056))) (q (q (w 0xbc6178801681a7 0x5a209c413002d 0xccc145401797c6 0xcce11483488517) (w 0x2c2227fcb7d15e1 0x1614512451780e6 0x160c2c984168a4f 0x3524221872c8a6f)) (q (w 0x36f433944438e0e 0x78c1bc80f30daa 0xf2c5c783bb05f2 0xc64185835b07be) (w 0x23c40918d491592 0xc741b980cb06ae 0xd6412d86eb028e 0x1c4cc8387124a)))))) (q (q (q (q (q (w 0x18bc30540f38e0e 0xcec4cf868f0d62 0x110c25483a71592 0x1f2c52b883f188a) (w 0xc740b480f30f92 0xd6412d86eb028e 0x1c4cc8387124a 0x32146a7899681e7)) (q (w 0x268c33389870336 0x1f0441987a101e6 0x26641c38925028e 0x261a0f1c359000e) (w 0xde603b82f99a9e 0x149c4ca85511761 0x1f7c3f78485080e 0x89c18582f90e7a))) (q (q (w 0xa3c1848899040e 0x18bc3e087a106f2 0x32c47883190246 0x2bfc118822f12d2) (w 0xd5c093813103c6 0x1bac18e87bb13d6 0x26641c3892504b6 0x267c0a38359000e)) (q (w 0x4c62328356824f 0x26540f1c5890399 0xc2444c82110e6e 0x49c50688d710fe) (w 0x1e844cf80f31346 0x51c18e83570f96 0x24941ac825b0dd6 0xbe40038999070e)))) (q (q (q (w 0x267c079842a85f3 0xc2c25689948617 0x283446b82f9059a 0xc7407989a3024e) (w 0x35ba185c359028e 0xc2c4cb43198202 0xc043d586930cea 0x28fc4b4899b1506)) (q (w 0xc640038999133e 0x1b7c6668387124a 0xc7409380f31346 0x265a079c359028e) (w 0x2664079822305f2 0x24941ac8147000e 0xc2c57f40f3870e 0x3ce0a3838701e6))) (q (q (w 0x2c744cb41278dee 0x69c240841685f3 0x51c09c88ae834f 0x1bdc463867906e6) (w 0x1c45e88c30fc2 0x353c45d8c771156 0x1f8412c4301918a 0xc2c6d589d48617)) (q (w 0x764692854e8617 0xbbc185871108ee 0x22546dd885886b3 0xd040da437985de) (w 0xb845d483d70f86 0x18a21a0c3b101fe 0x1cb44e086cd0666 0x1f5c49883090596))))) (q (q (q (q (w 0x25fc4e48341095e 0x12ac4dc86790dba 0xcce10e88a1016e 0x1c741d383b10745) (w 0x270422a88331102 0x258439682cb0dfa 0x238433c83ff0666 0x13b42eb8c650ae6)) (q (w 0x1b741bc808d1342 0xbbc6928d2b1372 0xccc13d872c8667 0x349469b88fb13a2) (w 0xd64185830105de 0x3d402e88008603 0x13340d5840f08b2 0x1b34387827b098e))) (q (q (w 0x9f4396872f0d96 0x1bcc63b8007016e 0x105c2d98c650b12 0x2340b082ef0bea) (w 0x82c17785f5082e 0x105c2d984ed0bae 0x33da046c2ef0bea 0x286c04640f5991e)) (q (w 0x13b4658408d8602 0x28611880a084f7 0x9ea0d5c5690355 0xb5a13ec5d71286) (w 0x177c326845d085e 0x1b3c0ec43018966 0x119c027841f05ae 0x21d2185c4b308ba)))) (q (q (q (w 0x47c01c851d0442 0xe625989810496 0x26844c881b91219 0x10ea070c9a101c2) (w 0x45456f42218436 0x13cc01483f88497 0x2cec28683db08ba 0xb0c62f840d0032)) (q (w 0x6c636803e8667 0xfe2848469087e 0xfe01f8c950281 0x57468683050a79) (w 0x325401f8509011e 0x28246868014807f 0x2002047cc9501ca 0xfc0d4850918da))) (q (q (w 0x5340a9403f811e 0x2fd4084851907ee 0x146c01f8c950a12 0xe2c00a403f8a12) (w 0x5601f85850afa 0x4c00783f90205 0x15f42c280150716 0x1f62007c509007e)) (q (w 0x19bc6a240158d86 0x31c201fc86914c6 0x23e2d78c2f092e 0x3ce0798389116d) (w 0x40e15a8b5f07c9 0x26840a0c0f30ded 0x5765bd8b3682a7 0x7620d4c3c902a5)))))))) (q (q (q (q (q (q (q (w 0x10a468841d98222 0x103422f84670c9a 0x1b2c28483f50116 0xd6606a8d1e8683) (w 0x16408b82eb0301 0x19342848341087a 0x22c206845f08ce 0x8f4397437987ea)) (q (w 0x14540be85090406 0x180412682af0d3e 0x16443185850946 0x119c3268509087a) (w 0xde4045840d08be 0xfd428583410882 0x26c20bec96f0d9e 0x6c485873317e2))) (q (q (w 0x86c596423d887e 0x8f44ea8737135e 0x5f401786850036 0x195c1a0844106f2) (w 0x103421f896f08ce 0xfd4045850b0d9e 0x5f624b85988117 0x19aa11ec96b135d)) (q (w 0xf6c0be828b0cae 0xa2e1fa850b0116 0x904157c4990d19 0x1b3c2068a2d146a) (w 0x14c33542418116 0x22c1ed828b0222 0x90428483f50a16 0x90639a891880a7)))) (q (q (q (w 0xfd428583db07e5 0x54a029c0530116 0x142402a828b81aa 0x12fc394405380a6) (w 0xf4424b84410982 0x1b2c285808b00a6 0x2fa420b405387ea 0x103416185851182)) (q (w 0xfd4400808118be 0x5f2045c0530e02 0x14fc22f847f0ac6 0x2040a6842d0432) (w 0xf2406a83f282fb 0xfd4400808b02fa 0x14c0ec8c5f0e02 0x159c20b4219881a))) (q (q (w 0x14c62f8497097a 0xde623f8bf88683 0xd641c4c9d1135e 0x2041a084630cae) (w 0x22c0be821902a6 0x317c38083f51002 0x5f6206805303b2 0x117c32b84290711)) (q (w 0x22c10c817d08ce 0x10341fa88010102 0x14e0298c5f0e02 0x20656582cd12a5) (w 0x1102045c2c5118d 0x5d20bec50d0a16 0xec407f81d9826a 0x7ac657421983f2))))) (q (q (q (q (w 0xb164d782c304f6 0x7b447d8d37135d 0x231416288e1059b 0x5f40ce42c580a6) (w 0x22840f58393082e 0x23840fa88fb03f6 0x14c46282c503f2 0x200404382b2833b)) (q (w 0xd8468b80d0810f 0xe4c0ce84ef0683 0x7ac4e88087016a 0x7d447d81fb1142) (w 0x231416281f911c2 0x2f41a0408780a6 0x21c29b859309de 0x23ec0fd88a103d6))) (q (q (w 0xb140fc88e103ea 0x2fa043c053118a 0x14dc05e819903d6 0x7e44708087086a) (w 0x7d447d81fb1142 0x21e02988c5058a 0x26bc4e8859517f1 0x1cdc62840b58b12)) (q (w 0x2fc24089ae817f 0x2d456289a113a2 0x66605f89a0816b 0x67605a85371675) (w 0x1034205846114fd 0x1cdc2ec89ae858b 0x116c017868513aa 0x20c027840d058a)))) (q (q (q (w 0x10d408d89d11302 0x67408e80b50a6e 0xbc2748416805f 0x260408e8053081a) (w 0x14dc21a819d0236 0x2fc4d7402f816a 0xbc3678c5e833b 0x662017c0b50a6e)) (q (w 0x8544d789d11992 0x2b140cc40b5805e 0x8544d780b5037e 0x2742017c9d1005e) (w 0x19b41bc40b5817e 0x142456289d101ca 0x39605a89a11992 0x39440080e10e91))) (q (q (w 0x2d44d08cc90052 0xa240b840e5887e 0xd8a0b8c13504b6 0x5c44b081bf874a) (w 0x270431088a10612 0xc2c03e804b009a 0x4843fb88010602 0x274420680f70052)) (q (w 0x17c0438053118a 0x2684161827b005e 0x23407289af001e 0xa607289af00a6) (w 0x11745438bdb0729 0x324049865b12e6 0x3400782c304f6 0xfb40298a370022)))))) (q (q (q (q (q (w 0x26bc20680290a1a 0x175a008c60501ca 0x228410e802f9a4a 0x28dc161827b0022) (w 0x3944d780290a1a 0x4467a89c08023 0xa42868a3707da 0x4620680e5135e)) (q (w 0xdea014c19d1341 0x77c01c404d82b6 0x26bc161827b00b6 0x268420681bf017e) (w 0x4419384f5009a 0xe5c01c405b93a2 0x1034161827b03be 0x268402d819d0022))) (q (q (w 0x274419384f5009a 0x16e0708538809b 0x16405a89a10a12 0x4344004059887e) (w 0x66403eccc907b2 0x28ea02cc9d100b2 0x2d44d0807d01c2 0xe202cc43f00b2)) (q (w 0x117c2c388950852 0x4420682c304f6 0x20fc00a83568073 0x14d4409880f0f9e) (w 0x4c15480158b36 0x104c28083fb0852 0x270412d803918be 0xc0409a86210832)))) (q (q (q (w 0x268448a830b08be 0xb0c007827b0966 0x1344b08059135e 0x2314206846b1262) (w 0x672009c01100a6 0x16a026c9d10072 0x2684284807d085a 0x10fc01c89af009a)) (q (w 0x4d412d80148073 0x27041d289610552 0x10a4498817d096e 0x188432d8419083e) (w 0x6422f83010a02 0xb0c13d8c5f1676 0x2b144d08059135e 0x231420680130072))) (q (q (w 0x13ca009c01100a6 0x5623a843d0d06 0x2cec00a8a0702f9 0x3c009805318be) (w 0x9ec233864d08be 0x103400889af0586 0x22542628c30802b 0xb0c13d845f002a)) (q (w 0x46008840d135e 0x158200ac9d512d6 0x66400a8ac50716 0x2022008c9d10022) (w 0x141c53540198b26 0x1bdc61a827b0b0e 0x14340d783fa8073 0x15b41778a3709e6))))) (q (q (q (q (w 0x2e3c61a80b710b2 0x29ac62283c31b0a 0x5a401c87070b0e 0x179201cc00f00aa) (w 0x171c06a88b714be 0x149201cc039001e 0x30f44d0400d801a 0xe14004404d9322)) (q (w 0x2164003881680a7 0x6dc252897c80b3 0x1546a4805b8a12 0x16e6a4805b0516) (w 0x86c3918709034d 0x1e203ec05b0b0e 0x5f45dd883d0212 0x15b427e80ad082e))) (q (q (w 0x2e3c10f85d90496 0x161c03e83bb0796 0xe46a4805b0436 0xe41f08a6a8073) (w 0x2c00685408073 0x23e4102888a801b 0x1e637382a711de 0x183a03ec1350a65)) (q (w 0xf545004087883a 0x21403d89808127 0x11f400440ad8012 0x2eec10383ea8193) (w 0x39650d895281c3 0xfdc5fb842d1621 0x10941db83c1001e 0x486284837d05d6)))) (q (q (q (w 0x13e41f088390b31 0xdc1e9890306da 0xbac35d800b11da 0xdf424e8509022e) (w 0x2e0d4812107fa 0x1ac1a281ab020d 0xdf41fe83d307ee 0xde08b82eb0292)) (q (w 0x5340c0804f1621 0x2a027c11705d6 0xdf40278037082a 0xa84004400b8352) (w 0x41e035834a806f 0x4861f082bd0785 0xe0a0a4c2450011 0x1cd4005414d957a))) (q (q (w 0x45c027831482e3 0xb41f0804f85d6 0x25aa0b8c1a902e2 0x2c1f0802d028a) (w 0x2e0d4804f02e2 0x672027c6cd0655 0x2744225800b028a 0x40a005c2eb0dee)) (q (w 0x122c19482eb009e 0x5c6120802c8207 0xbac081824905e2 0x2e00584b10896) (w 0x308c11083b71001 0x40e175821b15da 0x60610d82eb0735 0x240c0188c230129))))))) (q (q (q (q (q (q (w 0x40c0c0821b05d6 0xbac25387d68063 0xc600580310436 0x5c204ac25b149d) (w 0x8f4018800b07c2 0xc41f0802d028a 0x444dc400b8016 0xc62448452805b)) (q (w 0x2a03fc07f0011 0x19e409c400b822e 0x45e4ba871e8207 0x305a02cc80700b1) (w 0x220a2c23114fa 0x366c5014171853a 0x4ac2de89ab12ba 0x6e401a83048257))) (q (q (w 0x266201ac42d0a12 0xd3c3758915000e 0x18b432189c08303 0x16e42de8416833b) (w 0x3c2d781a4834f 0x6063768180834b 0x2fa0d4c0d50281 0x1c62440bf8e72)) (q (w 0x6be31188608357 0x4120dbc6e713fd 0x1b9c56741058236 0x6fe2a58da68237) (w 0x8fa0efc6eb0e75 0x150c0bf42058422 0x11e193804682ff 0x37210fc5550621)))) (q (q (q (w 0x7f415940dd87de 0x3460ff80d083fb 0x6420e6c2130399 0x155410041918c4a) (w 0xe11780028403 0x1b341c680b3009d 0x2ce1898008809f 0x22110c30d0011)) (q (w 0x1964004423f862e 0x91632e80088483 0x22124c64f0011 0x195400442898cb6) (w 0xa761c380088517 0x22150c36f0011 0xc3c00442a7869a 0xa5e14b80088567))) (q (q (w 0x2214ac2950011 0x22400442938526 0x21604280088113 0x2203dc07b0011) (w 0x90c00440838106 0xaf61b380088487 0x22134c2690011 0x9cc004426d84da)) (q (w 0x9c6138800884e7 0x22123c2470011 0xa64004426f84de 0x2614f80088533) (w 0x93a13fc28104fd 0xa04126424f8502 0xa7e1408664849b 0x1982162c2810cc5))))) (q (q (q (q (w 0xa0404b42eb8502 0xa06140836a812f 0x17fa177c2290bfd 0xb4c12642f18292) (w 0x186a126c5fb0bfe 0x14c66942d384e2 0x4bc0f684828603 0x140c66a8854860b)) (q (w 0x298c2a682e90322 0x64640582e5083a 0xb96378805512cd 0x166c273820d0e59) (w 0x368c20b82530832 0x17d41ab83770a5e 0x1acc2ef89b10596 0x1bc4172890b0d6a))) (q (q (w 0x1df44f5880b10e2 0x15544e986450eee 0x270c09a86e50a46 0x64471420d8df6) (w 0xed45bb87d71146 0x2c6c39588fd0d32 0x368c20b8585143a 0x242c4d882cb0bea)) (q (w 0x274c322887105ca 0x1bec4e186e50a46 0x5e40f5817701ee 0x155403b8135041a) (w 0x70e28081c285cb 0x1b942c2851f143a 0x1dc106817701ee 0xb944088555026a)))) (q (q (q (w 0x30b437d89c3059e 0x1dc106817701ee 0x2872167c555026a 0x5be07b816f16ae) (w 0xdfa174c2a70041 0xc3637287770efa 0x11420e806d1519 0x5dc00e833c808b)) (q (w 0x33c4d8401d8202 0x170c4e980bf0e7e 0x2a34583848516ce 0x260c00e89a3139a) (w 0xa6a187c63703fe 0x23f418782810a56 0x1bbc4e687af07aa 0x1b6c00e874b02d2))) (q (q (w 0x1b9454a88730eb2 0xd3c4c189a30a9a 0x10341448602861f 0x26ec5838993090a) (w 0x8ac11a8a8d008a 0x268c4e68983056e 0xc3c51842898452 0x1b6c4fc801d0512)) (q (w 0x14bc28188730eb2 0x21a4405852d0fc6 0x153418686e5152a 0x162414d42b79346) (w 0x26ec4c98cd90537 0x98c1338231083a 0x14bc280852d056e 0x1f8c4c187410f2e)))))) (q (q (q (q (q (w 0x21a440589f9003a 0x2a5443987590db6 0x268c2a6830d0dca 0x98e07f88e301ee) (w 0xa6c66c80431375 0x1074583899313a6 0x2a1a021c9a3139a 0x193420682110032)) (q (w 0x177c03889931146 0xaec4dd82911646 0x99c1c887ab0582 0x238c02189c3151a) (w 0xce407b80ff074e 0x1e943e789cd067a 0x1404296886b105e 0x1d0c29785030d82))) (q (q (w 0x1f8c4c187410f2e 0x21a440589f9003a 0x2a5443987590db6 0x268c2a6830d0dca) (w 0xe4414287448087 0x98c3d7817710fa 0x1f3c4e680430512 0x1d2c29785030a5a)) (q (w 0x1f8c4c187410f2e 0x21a440589f9003a 0x2a5443987590db6 0x268c2a6830d0dca) (w 0x1c0f888bc8087 0x9e420e858c84c7 0xd72133c9911342 0x29ba142c2710542)))) (q (q (q (w 0x16345a1841905a6 0x5546528b930b36 0x202c43b8b9f0c42 0x23e46838a7a8513) (w 0x1f0c3be81550512 0xc6c14242898f76 0xa6e4f1833d14de 0x26444508b4715f5)) (q (w 0x1634667858a856f 0xaee405841d025e 0x166c2db861d13b5 0x36c02480d68583) (w 0x35e08e81068093 0x264c4b182cf1345 0x2022083c0390822 0x7b407b88e3078a))) (q (q (w 0x31040bb88a303d6 0xb3e373812d076a 0x2002169c0891455 0x52e60e81830296) (w 0x52e0a580ef1001 0x4dc000806f05bd 0x15f420b40018f32 0x4de66f8c7e80df)) (q (w 0x4dc52685830341 0x6e44d841378716 0x4dc0d0c9ab1232 0x15544ca89890716) (w 0xe2c4d542df8a9a 0x74c4904137826e 0x44453a8137061b 0x2482088c2df1172))))) (q (q (q (q (w 0x4442a2899508e2 0x26ba088c2df1172 0x1bca09bc11103e2 0x2f4414342df848a) (w 0x4e4065867911e6 0x2694375825b003e 0x51c6a78955063a 0x269c0cd829d06e6)) (q (w 0x66e37b843f000e 0x4444d781371172 0xc3e14e86f6826f 0x20a418d8b3312a9) (w 0x368c4d2830f16e2 0x3dc08e851907fe 0x10e44d5819f0b26 0x2c4411284191976))) (q (q (w 0x142400382b9134e 0x1774171830e8623 0x1b644d289550c4e 0x3dc28c83ff1b46) (w 0x26ac082819f0b26 0x142400389a70b7a 0x3c461881aa820b 0x1c15c8989020a)) (q (w 0x4164d7818d0622 0xa1a09bc111026e 0x4e420241ab8352 0x4e633c8007134e) (w 0x2692171c9ad05be 0xb8e17183119a9e 0x26ba189c9af023a 0x51a18ac1110de6)))) (q (q (q (w 0x26bc4d682450272 0x29d423b89a50dee 0xc4c18a89af0e22 0x22e42a589890356) (w 0x4444d78137132a 0x44608889af03e2 0x4ac4ae824b17ed 0x4ae2848d49176a)) (q (w 0x26bc4d6848704ed 0x26ba09bc30d000e 0x7040d0424b861a 0x7c412541a18716) (w 0x177c1238ad08497 0x257408b42478492 0x1424383816d0256 0x4ae12589ad04ee))) (q (q (w 0x26ba13bc1f1135e 0x67a0d0c19b0342 0x17044d5800d042e 0x142458880f113ca) (w 0x10e2006c0070572 0x85e23a819f09e6 0x16f40b68d1f128d 0x51c00682171356)) (q (w 0x1c37b82b91436 0x6844c48555135e 0x142413b88b90222 0x44609c8310801b) (w 0x26c209cc2e31311 0x152c0c681390352 0x344ca854d135e 0x22006c2771172))))))))) (q (q (q (q (q (q (q (q (w 0x91437c400984a6 0x51e11082b48273 0x14ba0d0c53703f9 0x20920fec531096a) (w 0x354c19b421780f6 0x1a0411a85e884ef 0x18ac4d642e38dbe 0x158c4d5430d934e)) (q (w 0x26242058d85176a 0x26b46af86430bbe 0x24644d881d30846 0xeb2186c30d0c42) (w 0x16f45da41218242 0x26b439989b103a6 0x21f40918d088623 0xf2c46c80ff138e))) (q (q (w 0x2a54439877f074e 0xc7c17b835b001a 0x1b8c5e888f31592 0x269c0e981c10242) (w 0x4b44e3867685ef 0x21cc3bf82f712aa 0x26ac09588b9152a 0x70437181210622)) (q (w 0x2f444798137134e 0x26b439989b103a6 0x11a090c30d001a 0x45a023c7d704d2) (w 0x14243838d4908fe 0x15602a81178392 0xe02090c1211216 0x642095c5af1832)))) (q (q (q (w 0x20ac268844f0922 0x202c531879b0fe2 0x21ac4348871105e 0x4de2ee8631083a) (w 0x15400d87331325 0x70404784168323 0x4b428988fc811f 0x231c4b180950246)) (q (w 0x70609080551386 0x25401f81230771 0x1b5c4df895f0c66 0x1a3c3c981c10e66) (w 0x1e201fc1210b5e 0x4840f5820b043a 0x1a6405982b480f3 0x1cb439783e90e1e))) (q (q (w 0x70610e839a812b 0xad43eb80b307c9 0x1cb4397870f0d32 0x17d420b41d3854e) (w 0x23e17f808e84d3 0x105a17bc0551279 0x174c64c857d0e7e 0x14b217fc21b0bae)) (q (w 0xbfc2cd85b71742 0x107460288691016 0xf242a489c312c6 0xc360908055011e) (w 0x166c2db8b6b0a59 0x3014434880b05fe 0x1ccc4df895f169a 0x23c1e48549061a))))) (q (q (q (q (w 0xbfe43b81910242 0x4842848c190349 0x270c3518962861b 0x26fc351895e8623) (w 0x2ac54a83110e66 0xbdc2aa830d0792 0x21dc0c8805505fe 0x2dc027872885ff)) (q (w 0x4ac60c84c7083e 0x13e2d7850901e2 0x26fc4af8b4d08ad 0x2ac17487330dae) (w 0xbdc2aa804f0792 0x48417f800b054e 0x2de43b819100aa 0x4ae0788c310255))) (q (q (w 0x1cba186c5af0a12 0x4842d78509007e 0xbdc2aa80b710ee 0xfe0c882ff0016) (w 0xc464e186fb12c5 0x26fc189c6fb12bd 0xfc1e483110e66 0x2dc17f800b05ee)) (q (w 0x52a01fc19100aa 0xa8410d82d30286 0xb4e11f83ea816f 0x304c28b8a0f1146) (w 0x15409085c711c6 0x2d043f342ff8a92 0x237c506831b0d8a 0x202c17f8733137e)))) (q (q (q (w 0x21cc434877f0eb2 0xa840ab8549152a 0x82c5a442ff8242 0xc41bd84c90746) (w 0x2dc17b82ff008e 0xbfe05583c90242 0x30440a5810f082d 0x17d41b8821b0286)) (q (w 0x26ec2ed82ee821f 0x1aac50986091a06 0x2aac10f83ff0d4a 0x1544e989c3083a) (w 0x21a453188730f4a 0xca0a1c8710fe2 0x2a1c2ff824d0b0a 0x23e2019c6c90d96))) (q (q (w 0xcc58d8acd025e 0x2aac09b83ff136e 0x50c39989bf169a 0x21a443887f10556) (w 0x2ac1a786db1422 0x1bbc14f83c90a92 0xbfc08782f700ee 0xfc0908055061a)) (q (w 0x3102019c19110ee 0x8423781eb0dae 0x1dc0198031074a 0x152417f810f05ee) (w 0xfc18683c90156 0x64402a812110ee 0x175c60f8d148063 0x3fc5a8807903ee)))))) (q (q (q (q (q (w 0x25dc4b188e30dce 0x163c09185af1a56 0x15404782f70aaa 0xce36d81910242) (w 0x307c2ef8da30549 0x7ac310863d0bae 0xec407f825d10fa 0x257c46f86e7063a)) (q (w 0x34ac06f80330e66 0x15542c781230b5e 0x154018808f05ee 0x74c019c1910242) (w 0xfe01881210b5e 0xcec5f880f709c5 0xf9c20b83a70b0a 0x14c10d82cb0bea))) (q (q (w 0x12541d38ae080f3 0x1cb42ea80950d96 0x4fc02140ab8b0a 0x301c17388691016) (w 0x21cc3e781350236 0x238a021c549180a 0x2ac0f58215109a 0x1e417b80430b36)) (q (w 0x1d6416585f5082e 0x301418e88730efe 0x154090897712c6 0xfc1e485490062) (w 0x33209bc6db0322 0x2a343b68445013e 0x4fc29686f103de 0x24c1eb88df041e)))) (q (q (q (w 0x202c3b4886b036e 0x227c53382bf13d6 0x295c5b588f905fa 0x12542cd87bb0f82) (w 0x28941f584cf09ee 0x86c5f88c7100f2 0x1524060860500a6 0x257c18e89c50db6)) (q (w 0xb2c2fa84170b0a 0x11429640798242 0x854055859b0fc6 0x46c38582e711be) (w 0x1dfc3ac880b180e 0x152443988690f9e 0x105c18e87330db6 0x4d409082cb0bea))) (q (q (w 0x3dc144829a808b 0x17fc6538a730452 0x188431e85df1b46 0x1e417b8045152a) (w 0xb2c2fa84170b0a 0x245406080310242 0xfc1e485490dde 0x1ccc4af86db0322)) (q (w 0x368c1784045826e 0x804310863d0bbe 0x17d40e985b711f2 0xbdc01881910596) (w 0xa9c0e0889f0016 0x1ccc36b895f0242 0xfc02282a70042 0xc148403f80aa))))) (q (q (q (q (w 0x228c04983d700ea 0x23f4518820f1712 0x28942cd84f71742 0x152436d8c7117e2) (w 0x161402a8963139a 0x14ac47e40458242 0x310407f81d111c6 0xbd40218135180e)) (q (w 0x11417b828100ee 0x258c16585f5082e 0x1f3c36d812100aa 0x202c43987a50efe) (w 0x1bbc48a8a1110d2 0x362a021c3c90a92 0x14bc04983d70836 0x2dac47c8a310a5a))) (q (q (w 0x3046388a250b36 0x257c4e285490db6 0x1160908585090a 0xf5446f852b11f1) (w 0xa0460380910e16 0x271409086ef05ee 0x31c203cc73312be 0x1e40228b7505aa)) (q (w 0x1ccc4af831d147e 0x1f3c3ac880b0086 0x1524508887310d2 0x1bbc01983c9122a) (w 0x2e7c09080310322 0x67c0374033807e 0x37c60c841f0a36 0x10e2d7850901e2)))) (q (q (q (w 0x554022c4cf02dd 0x259c16788fd1636 0x1fc45cf8585020e 0x8340bc82f505ca) (w 0x10c1e4813500ee 0xfc02a89630062 0xbdc0c885550242 0x9a2037c0330016)) (q (w 0xc403780798596 0x114396406f8242 0x326a022c1eb0baa 0x140c1da851f09d6) (w 0x14bc47c841b0a02 0x1142cd85b70a5a 0x171c03c84850b0a 0x1fc417a80f7138a))) (q (q (w 0x21c4620877f1016 0x1bc409a887310d2 0x245439986d712be 0x1dc02183c900de) (w 0xcc00582f70aaa 0x1bbc060803f173e 0xce01881910242 0x2c540af84f31491)) (q (w 0xd8c366832f1636 0xa84138828502ae 0x56a01fc079021e 0x1be284858f18da) (w 0x484620804502ed 0x13dc06140458aaa 0x23f404fc1550a26 0x114091812f06ca))))))) (q (q (q (q (q (q (w 0x161402a872d0d9a 0x1632055c6e50242 0x64828001182a 0x2ac2cd85b711fa) (w 0xd3c02a8121139a 0x1dc36d82ab090a 0x202c43987a50efe 0x284443887f110d2)) (q (w 0x23e2055c5550dca 0x48c0978365013e 0xbdc39680450d9a 0x1bc1e486e5021e) (w 0x23e2022c1210b0a 0x1142cd85b70002 0x1fc40558733138a 0x21c43bf87a51016))) (q (q (w 0xaac508887310d2 0x1b6c01f8b9f00ee 0x1214165834f0c0a 0x64408782f70aaa) (w 0x161403783c90dca 0x484019803100f2 0x12e410488008003 0x13241938b950fae)) (q (w 0xc40198001074a 0xc610a846c8003 0xce45e80871169 0x1b1428183191509) (w 0x16d420b40458d0e 0x16cc15840878b56 0x48404fcb2d04fa 0x161420b40ab8002)))) (q (q (q (w 0x177c19982c30c2e 0x304c31088f51272 0xbdc39988fd11c6 0x85421f80550036) (w 0xf24055821b0416 0x2ae0908001001e 0x3c17487330035 0x10fc05580550242)) (q (w 0x36544e140c38002 0x1ee4114896704b6 0x1c460689631882 0x228c5c483a5025e) (w 0x19142a68021141e 0x171c00d82f70e66 0x2ac005843f00aa 0x400783c90dca))) (q (q (w 0x48410e81eb0186 0x60008121013e 0x8603f80891001 0x1b2c0b38ab50a71) (w 0x105a02ac72d0e5e 0x12406c80a70172 0x13dc278841680ff 0x23ca03fc07f0113)) (q (w 0x152055c9b117a2 0x2cc0a340558b82 0x2e639683e90e1e 0x30e47e81f5118d) (w 0x8541f58221165d 0x366171884a819b 0x130c16d849909f5 0x22e2052c0a501b6))))) (q (q (q (q (w 0x1b3458a40df8496 0x143a14107850a 0x2bd404a40058f32 0x14c2db8b1b1496) (w 0x2ec15982fa80a7 0xd2205dc69904da 0x1eaa08cc11916fe 0x46e0e383d507ae)) (q (w 0x78a04bc097018d 0xc7451f40c7842a 0x1dc0bf80448243 0x69c01a80f0808b) (w 0x21440040358372 0x63c071407b80f6 0x1440258ae4810b 0x22e41a988c28097))) (q (q (w 0x38e08a880080a3 0x3c645e862d1169 0x674311802d1321 0x9242fe402d9382) (w 0x4de12086f4822b 0x20020a1c2410de5 0x84c261807f0146 0x29c20b407f80f6)) (q (w 0x84c4ec807f01b6 0x3544395407f80f6 0x28e1af83630d9a 0x101a06dc7930e5d) (w 0xf5c3c44147804a 0x27c40ba89ed0752 0x5d20a5c12d08e6 0x11cc0a589f1075e)))) (q (q (q (w 0x564140414b825a 0x1cc44f415994d2 0x26bc08b890c82bf 0x5be4ec85d882cf) (w 0x8742888c1f112a 0x41e083830c82ff 0xec407f878d1751 0x63c0838960831f)) (q (w 0x163c69b8bc10246 0x23140bf88a1168e 0x23840b3803913aa 0x41c2d78d2a820f) (w 0xb74186410782ce 0x2f040c7896100de 0x163c695812311c2 0x5fc45085af02b2))) (q (q (w 0x1dc0b3803913aa 0x1be08388c51322 0x1ba083c0710505 0xa62037c167001e) (w 0x23c0374159847e 0x7fc1f3406f82ce 0x1cbc59c869e811f 0x226a0b3c5c118fa)) (q (w 0x59c1038ce104d6 0x48c09688f30156 0xc74375825b0262 0x1c4d38a1b12aa) (w 0x59e187806e8157 0x5fe31686391365 0x64600382b90325 0x6440c9c2c50de5)))))) (q (q (q (q (q (w 0x4b40984191800e 0x23f418e86eb04b6 0x270c50d805512c6 0x1dc2a880070e6e) (w 0x23ac3758cb68263 0x1dfc5ff81f511ee 0x48c0ad81510f9e 0x894219847b0fe6)) (q (w 0xffc6d18a2f13ca 0x4c407b8b130a3a 0x1c2f985090572 0x32da098c4e10aa2) (w 0x64a096c6eb025a 0x4c60c880070262 0x1c0fa805511f1 0x257c09688f882a3))) (q (q (w 0x1ddc4f58a1b00aa 0x26fc03b855102f6 0x2ffa02ac151000e 0x1064091844d1572) (w 0xffc6d189e5044a 0x54402a80f70a3a 0x154400385f30572 0x1c0c9850900ee)) (q (w 0x6441a940558262 0x1bc0b380551186 0x4b60cb899280ab 0x2aa02ac055022e) (w 0x3408288d901fe 0x1540b388b900ee 0x15449b898900de 0x15603781f100de)))) (q (q (q (w 0x7c06581230365 0xc7412d86eb0446 0x1c4b189c31376 0xd421f801b0e6e) (w 0x22ea00fca1b1a9e 0x286c6a788af03be 0x10fc00d8007117a 0x7c007819a806b)) (q (w 0x1bc02a8167006a 0x5ca00fc06f03e2 0xd64508b4703ee 0x7c02acc511341) (w 0x2ae01280dc80df 0x2543978699078d 0xc746984095842a 0x169447d40cb826a))) (q (q (w 0x204400e80e8820b 0x1f243e68a570efa 0x2b8c0f28a1c81d3 0x2c6c0aa86cd092a) (w 0xcd4591411780f2 0x1dc3bf87a502ee 0x17542fa80888263 0x8e40ba8b4703d6)) (q (w 0x4d418e827901fe 0x23820a8c01f1342 0xcc20a8c1511a56 0x18c224415b81fe) (w 0x4840028235028e 0x1d643f7806d079a 0x1f94409880f0efe 0x207c40e852d0ed6))))) (q (q (q (q (w 0x15ec20d84d31036 0x301c04982e70ede 0xc7436f80e906ae 0xc2002c13502b6) (w 0x1dd430f82970d32 0x2a34066803b086e 0x2ea41eb80fb01ce 0x176c603809300da)) (q (w 0x1f3c3bf875904a6 0x204c4068a8f0fa2 0x238400289050ab6 0x349447d848502b6) (w 0x5442cd85b70b66 0x258448a831d026a 0x27444d089c912fe 0x1b7c00f82791322))) (q (q (w 0x164d785731382 0x5143f6852906e9 0x1dc07f803d04ee 0x41201ec2310c8e) (w 0xf4470876f022e 0x1cb436580591372 0x27244bf859b0ab2 0xfc2b982791322)) (q (w 0x1e424282cb0bea 0x268405f89af1382 0x23ea031c9d1003e 0x268407f8d37060a) (w 0x2282073c01f04f2 0x4bc24181f3018e 0x2872063c01f1342 0x3a63968ca5092a)))) (q (q (q (w 0x6fc0bc8ac119d1 0x12404b410580ee 0x22400c80a707ba 0x8c408281f31142) (w 0x3ec0548ca71372 0x4bc06380f70202 0x8540ab811711f6 0x18c024c0e711c2)) (q (w 0x17d416580790c8e 0x25fc002834f007e 0x270446282791322 0x1c6c38987170ae6) (w 0x7c4d080bf135e 0x2162002c06f13a2 0xf1c34b81cb0942 0x14844fd89130e62))) (q (q (w 0x2252031c1ff0c6e 0x12c0d040978596 0xad43988a9d0d2e 0x2ec02f80a5152e) (w 0xbd40bb8229047e 0x7fc09a831d067a 0xa0403d8cd08097 0x34462d80ed037a)) (q (w 0x89c05e8aeb03ce 0x3dc03185370d2e 0x1df42b888a10096 0x7fc3e487cd14ae) (w 0x26bc2d088fb0196 0x9e44c889d11392 0x258409a89150dbe 0xe9c00f89a1118a)))))))) (q (q (q (q (q (w 0x1bc1d888e1075e 0x295c048404b8b36 0x25417a87790eee 0x258400f89a11392) (w 0x72c24d807880c7 0x18e652806301ee 0x166c0258589042a 0xea41d388c51322)) (q (w 0x12e03783b111c2 0xb04281841b0295 0x2d1c0f989f7037e 0x26444e4897f1142) (w 0x258409a891504f2 0x16dc47d801f1342 0x1fa03dcd25090a 0x640858281047e))) (q (q (w 0x16a4692807b07ce 0x8540318215118a 0x34cc08240638b12 0x40407d83350032) (w 0x25c0a8401981ee 0x1bc462859b0096 0x268405f89af1382 0x12e4b089d1003e)) (q (w 0x16a403d821d02dd 0x23144b0809702a2 0xea403188e080f7 0x12c03d83a70762) (w 0x26bc4e0806f1322 0x268446289d1017e 0x3dc074404b803e 0x1c7401e87c511c2)))) (q (q (q (w 0x268405f89af0dbe 0x1cb437e8647003e 0xf611886790b36 0x3dc17e812f0545) (w 0x45c074803111f6 0x8c401e83b111c2 0x1b2c34c80591372 0x17d42cd872d0e5e)) (q (w 0x1dc165889500f2 0x26bc4e0803f0c8e 0x274400f89a1017e 0x26844bf80488063) (w 0xd3c4e0801f04f2 0x191c46288950bea 0x180201ec99113a2 0x8a42ef8da316c6))) (q (q (w 0x9e414682a31372 0x264403b8895003e 0x4c440989f90032 0xfa447d82fd025e) (w 0xec44708215022e 0x191c018803d074e 0x26444bf803f112a 0x17d41a788c504f2)) (q (w 0x26bc4e080790596 0x274400f89a1017e 0x1603780050096 0xadc10b81bb0741) (w 0x1fac076816307d2 0x162c28981e70442 0x1cfc34787930d3e 0x23ec50c8155079e))))) (q (q (q (q (w 0x1814037871104f2 0x4d44e8862d083a 0x264446289610df6 0x26bc00f89a1000a) (w 0xfa411f84fc8033 0x1eec50640318e7e 0x162434788e10b16 0x9e447d8019079e)) (q (w 0x14316841d00de 0x258409a831d1322 0x268405f89af118a 0x276201ec9d1003e) (w 0xadc31f80f71756 0x162c3dd87eb1752 0x33c267872f0d1e 0x56c47082150b12))) (q (q (w 0x2744316841d04f2 0x7c4d081351322 0x33c24280308093 0xebc4708789042a) (w 0x1241d383b10752 0x166c01e85a30b4a 0x1bec03789c912fe 0x107413c88b304be)) (q (w 0x144c8862d118a 0x268405f89af12c2 0x62018c9d1003e 0x23842c488fb0b6e) (w 0x1344098759141a 0x9e400281350062 0x258418e806f118a 0x7c4d080bf135e)))) (q (q (q (w 0x8d44dc401993a2 0x24c69287ab194e 0x3ec3a180190092 0xe9c5d483cd01ee) (w 0x238411f821107d2 0x1fbc0368a0d056e 0x203c3e7877f0eb2 0x26bc018804d1026)) (q (w 0x1b7c4e4897f017e 0x1bec09a831d00de 0x9e4459825f04c2 0x231400f89a1083a) (w 0x144c889d10c5a 0x7c014401992c2 0x53c0d6402993a2 0x23ec50c851303ce))) (q (q (w 0x1cb438785f50b8e 0x2245dd8ada8063 0x1ddc01a8173043a 0xc409781ed0b16) (w 0x107413c88e101fe 0x17d44c8801f1342 0x1cbc347872d0e1e 0x231439787931a56)) (w 0x26444e8862d0c0a 0x6600c80050052 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,51509734987502575441508606129801043986),(2,9150485864056349311029),(3,2040039),(4,8560118009298818498599),(5,1253428),(6,15033172057),(7,15101255881),(8,136354811420792),(9,1117018615159128116),(10,1135043460908785784),(11,120960373202996),(12,9150584969638578159669),(13,917576),(14,6247675439408809938029185572454405),(15,14429388853),(16,84122438541352),(17,250090486997141690403250184197),(19,130868728892618215167950853),(20,136354475212853),(21,95118494408756),(22,1117019159479066729),(23,9150598484838996770936),(25,487322568792520986180545693438265178529816),(26,46528010385273302637171533040167600148),(27,8560118009300698333224),(28,2072801),(31,1040455221262065704),(32,2292169807874265781643837184401433),(33,127008694263860),(34,1152672666861892290816730556558855319966293805714021297484556990226457),(35,103916130172968),(38,6937198167393267421107041015103510),(39,8486515702033475371060),(40,138553498730520),(41,8523409159941572993064),(42,136353804157048),(44,69219305189670870863249510),(45,139103321653301),(48,846844681869239052068368752647),(50,68916963040786473261711512),(52,126034243265919892595023877),(53,12684861492),(55,136347764326453),(60,15503990988),(62,232759326963731764560974258196),(64,963870386418819095),(65,110510113611816),(66,1072083580109026775990007922707),(67,1013432525396377759),(68,123709689569425),(69,9297843639466133823521),(70,1013420427278712952),(71,103366442344605),(73,11437373171306787676191),(79,15101141152),(80,2292179711696922191041987394830353),(81,1035941176342405270),(85,32039854985043498058162213),(86,9150242665829321605160),(89,11879686184),(90,136347495702615),(91,123707340300328),(92,122058408460328),(95,136347025940567),(96,1491011),(97,9297870665461944557601),(100,1031427681042202664),(102,123707407441960),(105,1134989028707237940),(106,2072663),(107,101166076895284),(108,146465473580218195270801490466677927120467666850549134453364637700),(109,15436857487),(110,32039854985043498058162180),(111,123159664394264),(112,102266930716817),(113,84122639941766),(114,136903559659574),(117,13134644792563942072388),(119,101167351799943),(120,8486403077402335715352),(121,136903560470614),(122,13171538247721515458585),(129,37783101291044110716018729),(131,84626320145663420233056273),(134,10000425012),(135,15100993689),(136,616561846826171925847058325545),(137,9150616485490188025908),(138,8707903660214080274472),(140,66497856856305024539598900),(141,65803073630516355561479434714822656004),(142,10537312308),(143,10000310324),(146,11400619292548458135574),(147,136903559659545),(149,8486515705882772914376),(150,138551887667272),(155,136904567095336),(156,136902688047144),(157,262463237633895815541051154436),(159,103366625961301252696891399),(160,16711860310),(161,16711983144),(164,125905154768936),(165,93546884545815113971362315587717988171233438927626246),(166,109960827248721),(169,14362280022),(172,6789149506832943874088),(174,64684320570944889677881477),(175,648579923891658761),(176,963870386419859607),(178,3449191),(181,20771479608898340068388040859938267161),(182,139102651039951),(184,8560118003803140194344),(190,14161658060),(191,1035953266204942409),(192,14362271799),(194,124824837894019089818902550),(196,1022575346974888866813080494109),(198,2039860),(199,309501634506863772821818097672),(201,1121522766354907177),(202,812120101089506725772310945817),(204,1117010363386044513),(206,1117019159009239113),(209,16711024664),(210,126458938450054),(212,16980582614),(213,136903559970912),(215,13208377720165559361615),(218,386578382959305066761281567924922548912145),(224,123707407343668),(225,103372381899412047680692246),(226,6715339975152680247319),(227,6287839163020111044943508718927876),(228,16980418775),(230,123709823361169),(235,18777455028960228871613559858062827528),(236,2535519104199723463555937063870484),(237,12282208308),(238,3732416506927285264232335075369033),(240,16710549528),(244,4279880608632740632390174188421137),(248,2039961),(254,103367511405016791359545366),(258,12349317265),(268,309514329519489523862856769561),(272,11879702568),(273,31133566345106709893292054),(281,89464348029139843910148101),(285,10773132750418941878276),(286,136354475253880),(287,11879456808),(289,90718635196456),(290,136904835670056),(291,127008962027560),(292,128108608659496),(295,1026915284114505769),(296,1026915284114505781),(299,32702415023542671729326757736682542253991788879876),(300,138555177050236),(304,31435871735624142365597703),(305,16710942744),(306,127008962437172),(307,6937198167393267421107041014636569),(309,309511608144956658305802051592),(311,100616522227752),(313,127004801294376),(314,136902620020790),(316,1117010368754556953),(317,123709689569481),(318,123709957939360),(319,1035923583015108649),(323,138555176222816),(325,128108608430120),(329,128104984272936),(330,128104984256552),(332,6789194543930004275240),(334,16711622696),(336,12416639016),(338,9298203974172413665476),(339,12415565864),(340,123709957972169),(342,136904097325206),(343,138554371612844),(346,12483674284),(347,54503378359982797874707006628448223257),(349,1022569908321459731210250215449),(350,101717106917416),(355,123709958086809),(356,12013690932),(358,9150125545293995024409),(361,101165808361512),(363,8560320698770512724020),(364,136904768413748),(367,16711753768),(368,287228385538451353318900047892),(369,107599010100150317097590829),(373,1117020816129425449),(374,108505150873358752861700110),(376,8560320698773867495464),(377,89464680084040121072164881),(378,84628017435285879810891796),(380,9187442429540881432662),(384,123706870538280),(389,8560320688878599569460),(391,2039848),(392,623991299749632836744430034969),(393,55010257327056733662945305),(400,828760198978109492),(403,12282388532),(417,136901614297140),(419,12684992564),(420,846774597487591476),(421,846777896022474804),(424,1396149973036613654),(425,1134990676565172248),(436,9298010295745312423989),(445,12282150964),(460,8486335540454449537158),(462,8191205651871689859214),(464,1135011021691519029),(466,12416639028),(478,14647043593583743614985),(479,257522661258232982507327135769),(483,12685000861),(487,15973752991),(496,16980090932),(497,574471886228703599404045074567),(504,3969998171224803875597914686913573309043097604),(514,136904230830134),(527,109411407282228),(531,8781695141206782714022),(536,138552827191382),(547,2109588500407897883215809248133128),(554,107598678099293235598630980),(569,15053020595190753755202),(576,123709823770784),(577,1906764406486521671394827677384724),(582,103366958002694579468787734),(583,703177750449056501326776868884),(585,126941195970631135958433804),(598,15100797085),(604,103366442246196),(605,126941269766614630185615374),(612,12282028084),(618,138554371571901),(622,126035128835749417312296977),(633,702645114753835061),(634,1031425481684066356),(639,828762947488817302),(647,123709756727431),(649,123705729663118),(651,84628054328772926913060881),(709,1022571721747150195846537592854),(710,103366625961301252495368217),(723,19608202276097197868631411723912552470),(725,123709756276895),(738,217895582757038166813528195080),(761,126457259827241),(762,1843419),(777,138555176222774),(831,123709823869081),(838,138554371571884),(847,131407076245678),(893,3800421132487614603289),(927,1712335),(929,1787965337157812228),(933,1823994134176776196),(934,1842008532686258180),(936,124824616366432827151122451),(937,711652309847171095),(939,122060220809351),(940,3547445),(941,129660504112334830194294803),(949,1751958533056086060),(953,13208945173718608044105),(958,3514649),(959,3547417),(960,846806604210834098700056838183),(963,3416349),(964,262470492037476332793191841836),(965,3547421),(967,3547423),(969,16040902799),(976,3481897),(978,3547433),(979,14942340130748496445506),(982,124826092304153396034289690),(983,1819512527466643500),(984,1842030525603495980),(985,126035128804232467466305562),(988,2109588490735310590562870363340808),(999,3547447),(1003,12685000756),(1004,108202698242201285109932073),(1005,138550679707702),(1015,3481929),(1020,14610298737421724516418),(1024,9798992004),(1029,3383639),(1032,3514711),(1045,107599010100150317097787465),(1047,3416421),(1048,3449189),(1049,3481957),(1055,3481959),(1056,2109588500407897883215809248149512),(1061,3456759802610970293228846808983953707041439748),(1062,693273021577825671729526317081),(1068,1117012568181407864),(1074,123710025072775),(1078,138004749852849),(1085,3416445),(1087,89464679944432381115809817),(1098,1117016417478754424),(1108,900803498021822473),(1113,257522661258232982507327111193),(1154,103367511418528140332621849),(1159,1044962120431952038),(1162,136353804632183),(1163,2150128559605231334346751075393563),(1178,1906764406486890507193261574201352),(1184,2109588500407897883215809248149521),(1216,1116972980930379896),(1218,1022563257273840241868556894227),(1230,19275996696640531701773554442528407620),(1253,389300641935232441916208542080267184160785),(1260,9150598490336890331256),(1262,31133418915280303409061913),(1263,12618009843414641926169),(1267,2810185),(1269,3383607),(1272,15089733919008555704326),(1277,16846127252),(1286,11363757328498918924313),(1292,1116981226327769118),(1293,2039991),(1294,138003474841748),(1295,101715094208552),(1305,1044961021121839240),(1317,101166882218137),(1323,3416373),(1325,8707908163813708087502),(1329,3383655),(1331,123708212748441),(1332,123709488038047),(1334,123709018079391),(1355,16845750444),(1356,101166882218141),(1369,695755551375809803273168797718),(1381,819741999438700567),(1395,287228385538451353318900097044),(1396,123709958095005),(1403,262463237744553761983627837444),(1413,1040455223410835663),(1414,123709756727494),(1421,16779059359),(1423,2231322579062941979623303044972566),(1424,17281748995341499459303909360840900616),(1425,89464347903039054343864345),(1427,828754151395762311),(1429,940872213290279999756806357052),(1430,123708817088672),(1432,84628054328759732505067537),(1440,101167352135703),(1444,7895918115861831000198),(1446,963880278937100359),(1447,1044962122310688903),(1449,130857387475110),(1452,812122821762932697843544301585),(1456,14899675296),(1465,1076461478293684399),(1467,84628054391811227068342280),(1472,122608969900183),(1474,89464680084040120937947153),(1477,1117002664724062233),(1478,900799095143538729),(1479,16980091054),(1483,279808000370424893023302664236),(1485,936859236566106183),(1492,11363757332347545362452),(1507,84931208287543697500405808),(1511,1117018059497611305),(1514,137454390198446),(1517,1035950524204638342),(1522,119687567288493311217205314),(1524,7674777890300112208007),(1525,3062901368278893432488107186528264),(1527,1139547058992545912),(1528,123709823778969),(1540,900803494868099159),(1549,138555176222744),(1554,103366404595866019775832071),(1565,131407076384942),(1570,2072733),(1574,2231322579063310946033274303594518),(1584,812122821762932697843678519313),(1585,107598678099293235598630948),(1586,1013431976714690761),(1592,123709958095001),(1597,255046176938117856474140295190),(1602,107599010140683813456879657),(1603,16711122996),(1606,257522055762161382530610438152),(1619,125909182554260),(1627,93696104915636158239940630),(1628,767558491469035524589986586649),(1630,9297807599670575439881),(1639,909407),(1650,14905446623357811671084),(1654,114852565071885135562367005),(1657,15827698258648691277843),(1661,9150409306713055330424),(1676,103371385721188871769309206),(1679,1135030266232430748),(1680,108203030288100962167349295),(1682,1117016417612955768),(1683,245448422574926069058715598029328151317532899547348996),(1685,15101313181),(1686,9297983259302731743356),(1691,136354542641272),(1693,126456051982423),(1699,9187527987482803634230),(1703,16711983305),(1707,1117018059967373385),(1717,138000991568022),(1743,1026935627428962436),(1745,125908712800453),(1756,136902620020760),(1761,136897251049496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xadc10e80890bb1 0x2254133880f0fde 0x166c2db85b311f6 0x9e401485f50032) (w 0x7c4d0841d118a 0x26444e880050c5a 0x7c05a89a0800b 0x1415480788033)) (q (w 0x1c414584668053 0x2384450818f00be 0x10240f58215043a 0x7c4d08135013e) (w 0xa42d48d2504f6 0x23144b08019135e 0x270406a89d5000a 0x282014c01f1342))) (q (q (w 0x2f3c07b88a10cf2 0x23401f821d1372 0x2744462809f002a 0x270406a89d5000a) (w 0x26bc014801f1342 0x1d6c06c40298032 0x1f0c1ea89eb1066 0xb8403387bb0f82)) (q (w 0x22841d8818f141a 0x87407b804111c2 0x2340f58a19042a 0x177405f89af013e) (w 0x25fc00a802d1372 0xc7430289d11392 0x1bc36f8711026a 0x1400f89a10052)))) (q (q (q (w 0x7440a54015918a 0x135c25d40318b4a 0x1a4421085a50162 0x117417582a0807b) (w 0x34945ed80a30812 0xe641af403f8b66 0x21643668d6b0d3a 0x17d4154872d0e5e)) (q (w 0x8542798b49007e 0x27c046827b0416 0x4400c89af0bea 0xa43028005003e) (w 0x452002c01512c2 0x2f9402240118bbe 0x1d0c52b880b0fde 0x13643bc87770ef6))) (q (q (w 0x1714223817b045e 0x1dc20e83b103f2 0x95a00ac6df0c6a 0x1b0c117822b14c6) (w 0x145c13585c50eee 0x3fc31a807703ee 0xec424140298762 0xfe09780ff03da)) (q (w 0x295c405848d0675 0x1060bb87790eee 0x2a640478221078d 0x2cc1ce8368808b) (w 0x292c02283e70f26 0x2e3a024c2030e5e 0x12e1f383eb0442 0xa4414782550005))))) (q (q (q (q (w 0xe32380750612 0x296a031c10901c5 0x14643678601052a 0x14c2db804880db) (w 0x62c3d940498436 0xc0400240538b46 0x1b2037c019135e 0x19fc24082af1b46)) (q (w 0x1b6059821b17e2 0x22542c2873f005d 0x86c037806d00e3 0x644d78039000a) (w 0x1ebc1eb89ca80db 0x1d6c19f874b046a 0x216c3c7875900d2 0x1a3c356885d10ae))) (q (q (w 0x5c41c7865f16a6 0x60c12882b51702 0x2c9c17e82210166 0x18c18080210076) (w 0x148424280f70212 0x367c2cd8d251142 0x19fc63884cf13b2 0xc744e4897f17e2)) (q (w 0x23ec09e86df0436 0x26840028a1f0092 0x26446ab83b1003e 0xe44ea89b90cf2) (w 0x1c44e88019135e 0x86c0ae896100da 0x287c01c8049003e 0x23840028019135e)))) (q (q (q (w 0x644d7821b013e 0x1450f80cd000a 0x3492010c019135e 0x1262e985d9092a) (w 0x299a031c697084d 0x12024c5890092 0x644d78021016e 0x1a627b8bf08043)) (q (w 0x175c39784c11129 0x1a2036c21b18e2 0x12447040698b0a 0x349403488a08093) (w 0x1e843ad806d0006 0x1f043e183d513d6 0x27245d48ae70f76 0x84002801f1342))) (q (q (w 0x27541d886df063a 0xe00c89af0072 0x26e46538d2500d9 0x228403a8309191a) (w 0x27541d880210c8e 0x23ec00180f70072 0x644d780051a6e 0x222001c99113a2)) (q (w 0x1a40178d25058e 0xc02440218436 0x26bc002821b0042 0x12001c9610032) (w 0xc00c89af021e 0x8601c89d48007 0x26bc002821b013d 0x1a32001c0030032)))))) (q (q (q (q (q (w 0x1601b85fd0166 0x66001801f0351 0xbe42681351565 0x10c201bc29d0095) (w 0x8644e14039803e 0x333c03e4049917a 0x107402880ff005e 0x1c2a180490c5a)) (q (w 0x1c39b89c2805f 0xc0f8802e8093 0x7e40f88352805f 0xc00c8039005e) (w 0x274c10c81a2805f 0x6401c8543005e 0xbe00c87db0006 0x48c1038cbd1641))) (q (q (w 0x16841568b6111fa 0x1dc223404b8b36 0xdcc2a1804a80a3 0x313409180a28097) (w 0x1cb4395868f0996 0x12c034c1dd0d9a 0x50c39b89bb0bba 0x3fc028800706e6)) (q (w 0x150c270841d0c5a 0xd4a024c04906a6 0x2c82024c04903f2 0x23e4091820702be) (w 0x166c2d08b61055a 0x1dca025c3730a86 0x1b34411872b14c6 0x150c02581dd0b96)))) (q (q (q (w 0x12e1b98007137e 0x1cac39683a11875 0x77411f86cd07ca 0x26dc02585c9029a) (w 0x1c4df8543026e 0x4cc00a404b86e6 0x12c03b80410252 0x7e41b986f50c42)) (q (w 0x1b7c1d8857701fe 0x274c5a688c30dd2 0x1244df897b138a 0xbc0018007003e) (w 0x7c400c80390a86 0xe7c5ea40158006 0x2d8407083a10b86 0x1cdc471402f87ce))) (q (q (w 0x4b400c801511be 0xa7416940158032 0x7640f581f71136 0x3400389a70df6) (w 0x1a201cc3b101fe 0xdcc20e80070bba 0x23cc19680e08093 0x120c01f889b1682)) (q (w 0x1244d281430052 0x26a4006896d06e6 0x18b420e86e901fe 0xec44d68007134e) (w 0x269201fc03912aa 0x50c1de87f91056 0x5cc36085030a0a 0x20b458f827f0956))))) (q (q (q (q (w 0x94c02b869f0eee 0x1a3c1ae8b730b16 0x1cb439781230d9a 0xfc2cd8373055a) (w 0x3fc4d4800d12da 0x1c4d3862d083a 0xa1c01c8955135a 0x26244ca88d90032)) (q (w 0x54001801f01be 0x23cc1b9802e807f 0x7ac0fb81ed1136 0xa1c01c8955007e) (w 0x37c4c4899511b2 0x1c00f8019002a 0x7c0a040158006 0x7c445d402f8006))) (q (q (w 0x91411189ba8073 0x306c3798d4f026a 0x1c06a89c312c6 0xfe01780150006) (w 0xfc025ca1b0005 0x10fc39b801a807f 0x236a01fc03f002a 0x32dc16f40519a9e)) (q (w 0x269c374877713d6 0x28ca02bc135000e 0x88c20c89a50cae 0xa1c01b862f077e) (w 0x4d40068007134e 0xa7411f8008806f 0x27ac65b8357048a 0x226c01b8a0d0f76)))) (q (q (q (w 0x5dc0f581f700be 0xc7409a8057109a 0x269c37480ff001a 0x6aa004c405000e) (w 0x2446c4037803e 0xfc06f89ad132a 0x26001801f002a 0x2400ac5c7006d)) (q (w 0xbd44c640378006 0x1f0c4f5877d196e 0xfe09a8ba90f76 0x224c2d5808914d9) (w 0x10401481c50102 0x25642a58077083a 0x7c01f895b12a2 0x34ec06080ff0b8e))) (q (q (w 0x1b7c0018007005e 0xc01b830f0762 0xa014c04b0012 0x370c0014015802a) (w 0x144c2db80da805f 0x1ca201fc1230ea6 0x14d42b9859b13f6 0x1a3c35f86c11656)) (q (w 0x2ea401987d901ee 0x295c43d883f1022 0x32dc3e487cb0f9a 0x1b7c374802f007e) (w 0x107400380f10762 0x7c0a981f1116a 0x7c4457800304c6 0x2401480150006))))))) (q (q (q (q (q (q (w 0xc01481a31436 0xa616f8002802b 0x254c079810305f1 0xc003801f1332) (w 0x27c10e889c805f 0x26cc31d8231170a 0x2ea43e087a11a9e 0x3fc1d8800712b2)) (q (w 0x2ea409a81248067 0x1bca01fc31d04b6 0x3212020c43f1a8e 0xfc020823101ea) (w 0x34ec1d880ff0066 0x353c01c4033800e 0x7c413188af0206 0xc014802f0066))) (q (q (w 0x54025843f0036 0x235200ac0370012 0xc3c37d810300a2 0x1c46e8a1b11a2) (w 0x16c47181f1114a 0xc00f88d703e2 0x2600a88df0012 0x5600381a91385)) (q (w 0x3dc2b98a1d0e55 0x267403e85cb07fe 0x1a3c35089631046 0x277c62680491016) (w 0x1b842ee812f0b42 0x30c2708547083a 0x264c4dd817f11fa 0x50c02282871836)))) (q (q (q (w 0x1c0f88c45053a 0xc0a08009002a 0xa600182df003e 0x56001801f0029) (w 0x7fc0458beb09fd 0x1dc47e8373040a 0x2774270841d0622 0x311414389931812)) (q (w 0x17cc00f81410012 0xc0f880070052 0x311460d402f802a 0xc004802f0067) (w 0x4d42d389ba805f 0x184c6a7831d04b6 0xbc00a86e90032 0x7c00181410052))) (q (q (w 0x5600180090066 0xc00a81a913a5 0xa4c1f24015803e 0x1b345b9835d078e) (w 0x5200cc72d0e5e 0x7c4ca80298e6e 0x1c39b89a6805f 0xde0fd89408067)) (q (w 0x1d341aa8cf30f99 0x11cc01881cf13e2 0x4bc20184010296 0xe618e85a50b46) (w 0x20b426d80310309 0x98401c8455133a 0x166c2d1801912aa 0x344b686e90dbe))))) (q (q (q (q (w 0x19e42ee86211352 0x107402288f3025e 0x141407d80848033 0x20ac171884b172e) (w 0x1d644178093003a 0x203418e87cf0efe 0x31344aa825f1026 0x640248c7b0b1a)) (q (w 0x26242ee812f083a 0x4e44d288f30c42 0xa740a180450dea 0xa44b6800d1352) (w 0x1b7c004802f0066 0x23e200cc003002a 0xa742d0801d808a 0x26dc3108048805f))) (q (q (w 0x1c4df81430dea 0xb8c57b4031853a 0x97c01180fb0126 0x1f43e7882f04c2) (w 0x18842ee8c7b063a 0x26dc4af8813101a 0xc409789df0dea 0x26fc02288f90286)) (q (w 0x151c4e2897b000e 0x8e017829d131e 0xa7401181f50039 0x26fc00a8009169a) (w 0x7c4cf8003000e 0x6a00ec019135a 0x6400e8023887e 0x763748cb88033)))) (q (q (q (w 0x48c44d81eb03ad 0xdcc156820516c2 0x1dc20e862f001a 0x269c4c486fb12aa) (w 0x21fa017c59b000e 0x1fac3d2880b0f02 0x139418481950fe6 0x341b982051136)) (q (w 0x1bec4aa841d0c5e 0x26240178007134e 0x7c01489950222 0x6400180150012) (w 0x5340918036801b 0x7fc10284ff113e 0x17cc1df895f06e6 0x263c4ee88f90a8e))) (q (q (w 0x245a68007137e 0x267c0018007137e 0x344d68023003e 0xa406f400d8032) (w 0x340d1801f001a 0x24695800d8006 0xa618780028033 0xbe001801f024d)) (q (w 0x16447b81e91139 0x12042fa84ad039a 0x26340b582151366 0x162400a8007137a) (w 0x166c00f81810012 0xa401781350032 0xa3a00ac003001a 0x1e840e688a9171a)))))) (q (q (q (q (q (w 0x96c00e86fb0f96 0x242c4802f002a 0x1c01485f3001a 0x256200ac1690006) (w 0x224a00cc0071436 0x73456588eb126a 0x34ac50d859b095a 0x152c03b841d0b12)) (q (w 0x7c07282750032 0xc014800d0012 0x7c44534015802a 0x14d42cd8ae88033) (w 0x20fc40887d90d82 0x4f465b87cb0f9a 0x162420e84ad0032 0x36e40f082630dd2))) (q (q (w 0x540a980070be6 0x34001801f0052 0x85404f40158012 0x26004800d002a) (w 0x68c50d8313061d 0xc4c78007137e 0x8c00f8009133e 0x2cb404340038012)) (q (w 0xa004c20b04fa 0x15e424740038002 0x2e001800a801b 0xc9c1af84f51a59) (w 0x2d3c40040158006 0x127c26a80050972 0x924008824705e2 0xc15381490bbe)))) (q (q (q (w 0x464389d48033 0x15200ec1c90006 0x50c00fc01d0002 0x34c68f83e28047) (w 0x147428c8419023a 0xa944b186cf077e 0x103432b830b05b2 0x231c2a382591326)) (q (w 0xa1c00e81410016 0x1c4e189d30c5e 0xa60018023003e 0x27741a1801511f9) (w 0x740a080290622 0x270c143800b118e 0xc011801f000e 0x5600e801f0352))) (q (q (w 0x339200ec0011189 0x7e1a8835504aa 0x7c1ea83d70f61 0xd3c06084730f4e) (w 0x140c2ba8052803f 0x76005801c8047 0x3e423980fd0e99 0xb2408683208053)) (q (w 0xc15380d6805f 0xce00089d08063 0x8f400a40378e6e 0x6402740398002) (w 0x1c444d08039054e 0xc0008013002a 0xbe001802e8033 0x5e415b805f02b1))))) (q (q (q (q (w 0xc15387770fd6 0x162c667804c8073 0x22cc12980391016 0x26440ce89c1083a) (w 0xe65c581350a46 0xb5c24f8b4f0009 0x177c124801105e2 0xa9c01780150e22)) (q (w 0xa62002c0030292 0x2284129823f015a 0xe420e81f71166 0x2744002819d1382) (w 0xa9c018802f11c2 0x4c4c880191716 0xc00e81490002 0x4601b8014800b))) (q (q (w 0x4c30285af0255 0x268400889af0a12 0x2c3200cc0030002 0x16428d850f083e) (w 0x644e08b0b112a 0x26842848011135e 0x1e200cc0030002 0x47400889af194e)) (q (w 0x7400c86fb1382 0x40098991000a 0x7e416640118006 0x16436581c28063) (w 0x26bc03c847508f2 0x5e43bb87371016 0x4447089d10062 0x4d45c586fb1382)))) (q (q (q (w 0x264403b80190dda 0x5400280010026 0x702002c003003a 0x88414c40118006) (w 0x3240a487d701de 0x231200ac00304de 0x400289610226 0x544c040318006)) (q (w 0x52415e802f09ea 0x40028961064e 0xaec3bb40158006 0xdec67d88fb16ee) (w 0x76c1d288e109ea 0x1dc31a80191716 0xc9c0098991002a 0x144b082651382))) (q (q (w 0x1600180310002 0x14009c0030319 0xc2c48016800b 0x5e00183a4802b) (w 0xd2200cc003068d 0xc1a5402f8006 0xde001811c8063 0x47a01cc0030219)) (q (w 0xc11d403f8006 0x11600183268083 0x12e2024c00307c1 0xc264404b8006) (w 0xae001802a809b 0xa9a027c00300d5 0xc12140518006 0x10e001804280a7)))))))) (q (q (q (q (q (q (w 0x462023c003008d 0x1bec4c840038006 0x1a6454b40559342 0x200202bc72f0e5a) (w 0xc201cc039007e 0x12c400803f00a6 0xecc1d587b08063 0x12e0028064807f)) (q (w 0x93a005c00b1189 0x72c001802f05a2 0x102001c005006e 0x52017c76b0f22) (w 0x162410a80030da6 0x11c0184003809e 0x6bc0558c62802b 0x2fba01bc67901d6))) (q (q (w 0x14244ea804902da 0x4020c1990e6e 0x137c24940478066 0x12633e8579013a) (w 0x18c02e890f0189 0x5f2027c273085e 0x121428c886518ca 0x14e075803707fe)) (q (w 0x2c6c1f5886d0171 0x225202cc5b7079e 0x6c202dc5cf17d2 0xecc04d874d030e) (w 0x13a02ec78908e6 0xba027c0830516 0x15e40068ced0766 0x59401e400d804a)))) (q (q (q (w 0x318c012803701ba 0x9607586790dba 0xc0c1eb80af05d9 0xbe690825f0d26) (w 0x3ac631800d0049 0x1e1c417887b0046 0x14d2006c6790dba 0x140c2d1827b1736)) (q (w 0xffc02d80530aae 0x26e436e89c901d6 0x144c8800f1342 0x6c411b8916804b) (w 0x7dc04c8067004e 0xc8c0c440278f16 0x1c4c013805d07aa 0x124239803f036a))) (q (q (w 0x117a013c78b03ee 0x142c13d85d11a32 0x268402d85190a02 0x168c3d64037801e) (w 0x140c37f818b0aea 0x20c401b83ff004e 0x6bc0128837105a 0xbc006880d1076)) (q (w 0x13c4e0802d0bba 0x3dc01c803b0106 0x24544d081610ea6 0x3c004808d1432) (w 0xcc0608991013e 0x5a44b089b91392 0x4445081f70042 0x26bc06688e10016))))) (q (q (q (q (w 0x140008051008e 0x16bc534804a8013 0x7dc20e8840801b 0x228403984e51aae) (w 0xa40b9400f800a 0x1dfc4058c2503fa 0x179c3f987eb0d82 0x4d403981f716b2)) (q (w 0x9e2828984804b 0x106c3f78d27064a 0xd459087770ef6 0x10fc0fb89b91392) (w 0x1409a88a100e6 0x166c00c80568053 0x202c01d813f0062 0x349c23987eb0e9a))) (q (q (w 0x279c15b402d80a2 0xb42d2841b07e2 0x94201802901f2 0x19e436e89c90046) (w 0x1cc2728d57087e 0x2c09a800f1382 0x22844dc84dd105e 0x286402c4025800a)) (q (w 0xa64d7805111f6 0x3f4200841b0059 0x2d64630890501f2 0x1de43f6880d02e6) (w 0x3c4e08029004a 0x24544d08279026a 0x355c2728073001a 0x23840fb8009087e)))) (q (q (q (w 0x4401080cd1142 0x25844d7816900a2 0x44e489b90016 0x1406080470066) (w 0xa8402680148013 0x2702004c30f0012 0x10fc009896100aa 0x1c0c9400b8012)) (q (w 0x10fc0198009000a 0x1c4d9400d8036 0x245e7863b0c5e 0x1044d74007800a) (w 0x692007c00d0002 0x16bc28480430eae 0x46c0138742802b 0xbcc119822d0276))) (q (q (w 0x1dec4f587a1170a 0x41c4b089150eee 0x4bc01d804d0612 0x286407b80391142) (w 0x1c04f808d043a 0x25fc4dc89c90b8e 0x544d0800311c2 0x3400e8169001e)) (q (w 0x6e00280090002 0x114420d8401003d 0x1c18386ab089e 0x3e43a8401f8012) (w 0x4ec0ea87430a0a 0x8b41f8811b038e 0x7c43f8b230466 0x202c3d087ef00c2)))))) (q (q (q (w 0x1dec417802313d6 0x1c5bb87790eee 0x7e004813500ee 0xbf42728bc71661) (w 0x6401583e91142 0x16dc1e780570d1e 0x4d400f8a1911f6 0x1c4b089150016)) (q (w 0x19e44bf89c90b8e 0xc47080211372 0x268400d8b8b1322 0x4006800f002a) (w 0x160028009003a 0x94c18481f70f71 0x441ae8b411142 0x1dc0028045002e))) (q (w 0x268400d89911716 0x400188e1002a 0x34003801d001e 0x130012) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h64 h81 h95 h96 h106 h108 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,Z807,Z1724,(R Z2592 u122 122)⟩,⟨⟨Z176,Z3877,Z176,Z176⟩,Z989,(R u101 Z1901 101),Z2771⟩,⟨⟨Z473,Z3983,Z473,Z473⟩,Z1189,Z2064,(R u57 Z3112 57)⟩,⟨⟨(R Z615 u108 108),Z4098,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1435,(R u106 Z2361 106),Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z836 1) 21),Z1782,Z2647⟩,⟨⟨(R Z270 u5 5),Z3915,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1041,(R u101 Z1938 101),(R u64 Z2861 64)⟩,⟨⟨Z506,Z4021,Z506,Z506⟩,(R u57 Z1245 57),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,(R u85 Z1490 85),Z2389,Z3512⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3791,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,Z1820,Z2663⟩,⟨⟨Z344,Z3935,Z344,Z344⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,(R Z1314 u28 28),(R Z2222 u123 123),Z3319⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,(R u96 Z1537 96),(R u127 Z2427 127),Z3568⟩⟩,⟨⟨⟨Z149,Z3835,Z149,Z149⟩,Z956,Z1867,(R Z2695 u120 120)⟩,⟨⟨(R u1 Z415 1),Z3958,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1131 21),Z2028,(R u57 Z2955 57)⟩,⟨⟨Z561,Z4062,Z561,Z561⟩,(R Z1391 u123 123),Z2299,Z3375⟩,⟨Z757,(R u96 Z1646 96),(R Z2537 u81 81),Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3691,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z812,(R u106 Z1749 106),Z2615⟩,⟨⟨Z181,Z3895,Z181,Z181⟩,Z1001,(R u37 Z1908 37),Z2798⟩,⟨⟨(R u106 Z489 106),Z3993,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1201,(R u121 (R u106 Z2093 106) 121),(R u121 Z3137 121)⟩,⟨⟨Z621,Z4105,Z621,Z621⟩,(R u96 Z1439 96),(R u106 Z2368 106),Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1798,Z2651⟩,⟨⟨Z291,Z3920,Z291,Z291⟩,(R u21 Z1049 21),Z1957,(R u64 Z2874 64)⟩,⟨⟨Z516,Z4026,Z516,Z516⟩,(R u121 Z1268 121),Z2188,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4135,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,(R u127 Z2411 127),Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,Z927,Z1840,Z2667⟩,⟨⟨Z353,Z3940,Z353,Z353⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z545,Z4047,Z545,Z545⟩,(R Z1338 u122 122),Z2231,Z3324⟩,⟨⟨Z722,Z4156,Z722,Z722⟩,(R u96 Z1541 96),(R u64 Z2443 64),Z3574⟩⟩,⟨⟨⟨Z154,Z3858,Z154,Z154⟩,Z967,(R u37 Z1874 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3964,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1142 21),Z2034,(R u57 Z3013 57)⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,Z1422,(R u101 Z2311 101),Z3395⟩,⟨(R Z775 u95 95),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2563,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z817 96),(R u106 Z1755 106),Z2621⟩,⟨⟨Z187,Z3901,Z187,Z187⟩,(R Z1015 u28 28),(R u37 Z1915 37),Z2812⟩,⟨⟨(R u106 Z498 106),Z4003,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u96 Z1216 96),(R u121 Z2106 121),Z3158⟩,⟨⟨Z634,Z4111,Z634,Z634⟩,(R u21 Z1449 21),(R u106 Z2372 106),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,Z898,Z1808,Z2655⟩,⟨⟨Z309,Z3926,Z309,Z309⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u57 Z2916 57)⟩,⟨⟨Z520,Z4031,Z520,Z520⟩,(R Z1282 u81 81),Z2194,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨⟨Z692,Z4139,Z692,Z692⟩,Z1519,Z2415,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z934 u81 81),Z1844,Z2681⟩,⟨⟨Z400,Z3945,Z400,Z400⟩,(R u85 Z1108 85),Z2016,(R u121 Z2943 121)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,(R Z1362 u28 28),Z2241,Z3330⟩,⟨⟨Z734,(R Z4162 u120 120),Z734,Z734⟩,Z1546,(R (R Z2482 u108 108) u128 128),Z3589⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,Z971,(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3971,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1158 85),Z2046,(R Z3076 u28 28)⟩,⟨⟨(R Z586 u28 28),Z4087,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u96 Z1426 96),Z2325,Z3410⟩,⟨Z781,(R u37 (R u1 Z1672 1) 37),Z2577,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,Z821,Z1765,(R Z2642 u123 123)⟩,⟨⟨Z258,Z3908,Z258,Z258⟩,Z1036,(R u101 Z1934 101),(R u127 Z2850 127)⟩,⟨⟨Z502,Z4013,Z502,Z502⟩,(R Z1231 u120 120),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u64 Z3173 64)⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,(R u21 Z1467 21),Z2379,Z3501⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,Z903,Z1814,Z2659⟩,⟨⟨Z333,Z3931,Z333,Z333⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R u57 Z2920 57)⟩,⟨⟨Z528,Z4037,Z528,Z528⟩,(R Z1310 u28 28),(R (R Z2217 u108 108) u123 123),(R u64 Z3281 64)⟩,⟨⟨Z701,Z4145,Z701,Z701⟩,(R u96 Z1529 96),(R u127 Z2420 127),Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,Z944,Z1860,Z2688⟩,⟨⟨Z404,Z3952,Z404,Z404⟩,(R u85 Z1112 85),Z2022,(R u57 Z2948 57)⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,(R Z1366 u28 28),(R u37 Z2278 37),Z3339⟩,⟨Z747,(R (R Z1575 u32 32) u63 63),(R (R Z2487 u108 108) u128 128),Z3609⟩⟩,⟨⟨⟨Z172,Z3872,Z172,Z172⟩,Z982,(R u101 Z1891 101),Z2764⟩,⟨⟨Z460,(R Z3977 u120 120),Z460,Z460⟩,(R u85 Z1171 85),Z2055,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z590 u28 28),Z4092,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u96 Z1431 96),Z2349,Z3433⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),Z2586,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z809 96),Z1728,(R Z2593 u122 122)⟩,⟨⟨Z177,Z3879,Z177,Z177⟩,Z990,(R u101 (R Z1904 u69 69) 101),Z2777⟩,⟨⟨Z476,Z3985,Z476,Z476⟩,Z1192,(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨⟨(R Z616 u108 108),Z4099,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1436,(R u106 Z2362 106),Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z842 1) 21),Z1785,Z2648⟩,⟨⟨Z284,Z3916,Z284,Z284⟩,(R u21 Z1044 21),(R u101 Z1939 101),Z2863⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,(R u57 Z1248 57),Z2170,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z656,Z4131,Z656,Z656⟩,(R u85 Z1493 85),Z2395,Z3514⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3792,(R u1 Z103 1),(R u1 Z103 1)⟩,Z923,Z1822,Z2664⟩,⟨⟨(R Z349 u69 69),(R Z3936 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,Z1326,Z2228,Z3321⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,(R u96 Z1538 96),(R u127 Z2428 127),Z3569⟩⟩,⟨⟨⟨Z150,Z3839,Z150,Z150⟩,Z957,(R Z1868 u108 108),(R Z2696 u120 120)⟩,⟨⟨Z429,Z3959,Z429,Z429⟩,(R u21 Z1132 21),Z2029,(R u57 Z3001 57)⟩,⟨⟨Z562,Z4063,Z562,Z562⟩,(R (R Z1392 u95 95) u123 123),(R u101 Z2304 101),Z3382⟩,⟨(R Z771 u95 95),(R u96 (R Z1653 u95 95) 96),Z2541,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z813 96),Z1750,Z2616⟩,⟨⟨Z182,Z3897,Z182,Z182⟩,(R Z1011 u28 28),(R u37 Z1909 37),(R Z2802 u120 120)⟩,⟨⟨(R u106 Z492 106),Z3997,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1206 u32 32),(R u121 (R u106 Z2096 106) 121),(R u121 Z3138 121)⟩,⟨⟨Z622,Z4106,Z622,Z622⟩,Z1440,Z2369,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,Z1799,Z2652⟩,⟨⟨(R Z296 u69 69),Z3922,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1050 21),Z1958,(R u64 Z2879 64)⟩,⟨⟨Z517,Z4027,Z517,Z517⟩,(R u121 Z1271 121),Z2191,(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1510,Z2412,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,Z929,Z1841,Z2675⟩,⟨⟨Z363,Z3941,Z363,Z363⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,(R Z1339 u122 122),Z2232,Z3325⟩,⟨⟨Z723,Z4157,Z723,Z723⟩,(R u96 Z1542 96),Z2457,Z3577⟩⟩,⟨⟨⟨Z155,Z3859,Z155,Z155⟩,Z968,(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z441 65),Z3965,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),Z2035,(R u57 Z3014 57)⟩,⟨⟨Z566,Z4084,Z566,Z566⟩,Z1423,(R u101 Z2317 101),Z3401⟩,⟨Z777,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2565,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,Z818,(R u106 Z1756 106),Z2626⟩,⟨⟨Z188,Z3902,Z188,Z188⟩,Z1022,Z1931,Z2813⟩,⟨⟨Z499,Z4006,Z499,Z499⟩,(R u96 Z1219 96),(R u121 Z2109 121),(R u64 Z3161 64)⟩,⟨⟨(R Z642 u5 5),Z4112,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1452 21),(R u106 Z2373 106),Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,Z1809,Z2656⟩,⟨⟨(R Z323 u5 5),Z3927,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),(R u37 Z1962 37),(R u57 Z2917 57)⟩,⟨⟨Z521,Z4032,Z521,Z521⟩,Z1288,Z2195,(R u64 Z3275 64)⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,Z1520,(R u127 Z2416 127),Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,Z1848,Z2682⟩,⟨⟨Z401,Z3947,Z401,Z401⟩,(R u85 Z1109 85),Z2017,(R u121 Z2944 121)⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,(R Z1363 u28 28),Z2242,Z3335⟩,⟨⟨Z736,(R Z4163 u120 120),Z736,Z736⟩,Z1551,(R (R Z2484 u108 108) u128 128),Z3601⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,Z972,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3972,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1159 85),Z2048,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z587,Z4089,Z587,Z587⟩,(R u96 Z1427 96),Z2329,Z3412⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),Z2579,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3742,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z822 96),Z1770,(R Z2644 u123 123)⟩,⟨⟨Z261,Z3909,Z261,Z261⟩,Z1037,(R u101 Z1935 101),Z2851⟩,⟨⟨(R u106 Z503 106),Z4017,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1235,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u64 Z3174 64)⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,Z1470,Z2382,Z3505⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,Z904,Z1815,Z2660⟩,⟨⟨Z334,Z3932,Z334,Z334⟩,(R u21 Z1078 21),Z1983,(R u57 Z2921 57)⟩,⟨⟨Z530,Z4038,Z530,Z530⟩,(R Z1311 u28 28),(R (R Z2219 u108 108) u123 123),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,(R u96 Z1530 96),(R u127 Z2424 127),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,Z945,Z1863,Z2689⟩,⟨⟨Z405,Z3953,Z405,Z405⟩,Z1128,Z2023,(R u57 Z2950 57)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,Z1375,(R u37 Z2281 37),Z3340⟩,⟨Z748,(R (R Z1577 u32 32) u63 63),Z2488,Z3610⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,(R Z983 u81 81),(R u101 Z1894 101),Z2765⟩,⟨⟨Z462,Z3978,Z462,Z462⟩,(R Z1180 u95 95),(R Z2058 u120 120),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z591 u28 28),(R Z4095 u120 120),(R Z591 u28 28),(R Z591 u28 28)⟩,(R u96 Z1432 96),(R Z2351 u42 42),Z3436⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,(R Z1734 u42 42),Z2594⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,Z992,Z1905,Z2796⟩,⟨⟨(R Z481 u42 42),Z3989,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1194,(R u57 Z2080 57),(R Z3129 u63 63)⟩,⟨⟨(R Z617 u108 108),Z4100,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u96 Z1437 96),(R u106 Z2366 106),Z3447⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z847 1) 21),Z1796,Z2649⟩,⟨⟨Z287,Z3918,Z287,Z287⟩,(R u21 Z1045 21),(R u101 Z1940 101),(R u64 Z2867 64)⟩,⟨⟨Z513,Z4024,Z513,Z513⟩,(R u57 Z1251 57),Z2179,(R Z3209 u122 122)⟩,⟨⟨Z657,Z4133,Z657,Z657⟩,(R Z1496 u95 95),Z2400,Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,Z924,Z1828,Z2665⟩,⟨⟨(R Z350 u69 69),Z3937,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z542,Z4044,Z542,Z542⟩,(R Z1336 u122 122),Z2229,Z3322⟩,⟨⟨Z720,(R Z4154 u120 120),Z720,Z720⟩,(R u96 Z1539 96),Z2430,Z3570⟩⟩,⟨⟨⟨Z151,Z3841,Z151,Z151⟩,Z959,(R Z1869 u108 108),(R Z2698 u120 120)⟩,⟨⟨(R u65 Z434 65),Z3961,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1133 21),Z2030,(R u57 Z3002 57)⟩,⟨⟨Z563,Z4079,Z563,Z563⟩,(R (R Z1393 u95 95) u123 123),(R u101 Z2307 101),Z3385⟩,⟨(R Z773 u95 95),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2551,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z815 96),(R u106 Z1752 106),Z2618⟩,⟨⟨Z183,Z3898,Z183,Z183⟩,(R Z1013 u28 28),(R u37 Z1911 37),(R Z2803 u120 120)⟩,⟨⟨(R u106 Z495 106),Z3999,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u96 Z1213 96),(R u121 (R u106 Z2100 106) 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z630,Z4107,Z630,Z630⟩,Z1444,Z2370,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,Z1800,Z2653⟩,⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z2882⟩,⟨⟨Z518,Z4028,Z518,Z518⟩,(R u121 Z1274 121),Z2192,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩,⟨⟨(R Z669 u69 69),(R Z4137 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1517,Z2413,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z930 u81 81),Z1842,Z2676⟩,⟨⟨Z379,Z3943,Z379,Z379⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,(R Z1340 u122 122),Z2233,Z3327⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,Z1544,Z2470,Z3578⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,Z969,(R u37 Z1878 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3967,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1154,Z2042,(R u57 Z3015 57)⟩,⟨⟨Z567,Z4085,Z567,Z567⟩,Z1424,(R u101 Z2320 101),Z3403⟩,⟨Z778,Z1659,Z2567,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z819 96),(R u106 Z1758 106),Z2630⟩,⟨⟨Z190,Z3904,Z190,Z190⟩,Z1028,(R u101 Z1932 101),(R Z2830 u63 63)⟩,⟨⟨(R u106 Z500 106),(R Z4009 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u96 Z1222 96),(R u106 Z2150 106),(R u64 Z3162 64)⟩,⟨⟨(R Z643 u5 5),Z4124,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1461 21),(R u106 Z2374 106),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,Z901,Z1811,Z2657⟩,⟨⟨Z331,Z3928,Z331,Z331⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1969 37),(R u57 Z2918 57)⟩,⟨⟨Z522,Z4034,Z522,Z522⟩,Z1305,Z2196,(R u64 Z3276 64)⟩,⟨⟨Z697,Z4142,Z697,Z697⟩,(R Z1522 u32 32),Z2417,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,Z941,Z1850,Z2683⟩,⟨⟨Z402,Z3949,Z402,Z402⟩,(R u85 Z1110 85),Z2020,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,(R Z1364 u28 28),Z2243,Z3337⟩,⟨⟨Z740,Z4165,Z740,Z740⟩,Z1565,(R Z2485 u128 128),Z3606⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,Z979,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z3973,Z455,Z455⟩,(R u85 Z1167 85),Z2050,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z588 u28 28),Z4090,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1428,Z2339,Z3417⟩,⟨Z784,(R u37 (R u1 Z1678 1) 37),Z2580,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3745,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z823 96),Z1773,(R Z2645 u123 123)⟩,⟨⟨Z262,Z3911,Z262,Z262⟩,Z1039,(R u101 Z1936 101),(R u127 Z2852 127)⟩,⟨⟨(R u106 Z504 106),Z4018,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1239 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3183⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,(R u85 Z1481 85),Z2383,Z3508⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3787,(R u1 Z91 1),(R u1 Z91 1)⟩,Z906,Z1817,Z2661⟩,⟨⟨Z335,Z3933,Z335,Z335⟩,(R u21 Z1079 21),(R u101 Z1985 101),(R u57 Z2922 57)⟩,⟨⟨Z531,Z4040,Z531,Z531⟩,(R Z1312 u28 28),(R (R Z2220 u108 108) u123 123),Z3317⟩,⟨⟨Z706,Z4148,Z706,Z706⟩,Z1533,(R u127 Z2425 127),Z3564⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,Z946,(R Z1865 u108 108),Z2693⟩,⟨⟨(R u1 Z408 1),Z3954,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,Z2024,(R u57 Z2951 57)⟩,⟨⟨Z559,Z4060,Z559,Z559⟩,(R (R Z1389 u95 95) u123 123),(R u37 Z2291 37),Z3341⟩,⟨Z749,(R u96 Z1643 96),(R u57 Z2490 57),Z3620⟩⟩,⟨⟨⟨Z174,Z3875,Z174,Z174⟩,(R Z984 u81 81),(R u101 Z1895 101),Z2767⟩,⟨⟨Z470,Z3979,Z470,Z470⟩,Z1182,(R Z2060 u120 120),Z3105⟩,⟨⟨(R Z613 u108 108),(R Z4096 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 Z1433 96),(R u106 Z2356 106),Z3437⟩,⟨Z805,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z811 96),(R Z1737 u42 42),Z2604⟩,⟨⟨Z180,Z3888,Z180,Z180⟩,Z995,(R u37 Z1906 37),Z2797⟩,⟨⟨Z488,Z3990,Z488,Z488⟩,Z1195,(R u57 Z2083 57),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z619,Z4104,Z619,Z619⟩,(R u96 Z1438 96),(R u106 Z2367 106),Z3452⟩⟩,⟨⟨⟨Z61,Z3762,Z61,Z61⟩,(R u21 (R u1 Z849 1) 21),Z1797,Z2650⟩,⟨⟨Z288,Z3919,Z288,Z288⟩,(R u21 Z1046 21),(R u101 Z1941 101),(R u64 Z2868 64)⟩,⟨⟨Z515,Z4025,Z515,Z515⟩,(R u121 Z1265 121),Z2187,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4134,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1500,Z2409,Z3517⟩⟩,⟨⟨⟨Z113,Z3811,Z113,Z113⟩,Z925,Z1839,Z2666⟩,⟨⟨(R Z352 u69 69),Z3938,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R u57 Z2929 57)⟩,⟨⟨Z543,(R Z4046 u120 120),Z543,Z543⟩,(R Z1337 u122 122),Z2230,Z3323⟩,⟨⟨Z721,(R Z4155 u120 120),Z721,Z721⟩,(R u96 Z1540 96),Z2435,Z3572⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,Z962,(R Z1870 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3963,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1140 21),Z2031,(R u57 Z3003 57)⟩,⟨⟨Z564,Z4080,Z564,Z564⟩,(R u96 Z1421 96),(R u101 Z2310 101),Z3386⟩,⟨(R Z774 u95 95),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2562,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,Z816,(R u106 Z1753 106),Z2619⟩,⟨⟨Z186,Z3900,Z186,Z186⟩,(R Z1014 u28 28),(R u37 Z1912 37),Z2806⟩,⟨⟨Z497,Z4001,Z497,Z497⟩,Z1214,(R u121 Z2102 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z631,(R Z4110 u120 120),Z631,Z631⟩,Z1447,Z2371,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,Z897,Z1801,Z2654⟩,⟨⟨Z308,Z3924,Z308,Z308⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R u57 Z2914 57)⟩,⟨⟨Z519,(R Z4030 u120 120),Z519,Z519⟩,(R u121 Z1277 121),Z2193,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4138,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1518,(R u127 Z2414 127),Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z932 u81 81),Z1843,Z2677⟩,⟨⟨Z396,Z3944,Z396,Z396⟩,(R u85 Z1107 85),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,Z1341,Z2240,Z3328⟩,⟨⟨Z728,Z4159,Z728,Z728⟩,Z1545,Z2476,Z3579⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,Z970,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3969,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1156 85),Z2044,Z3052⟩,⟨⟨Z576,Z4086,Z576,Z576⟩,(R u96 Z1425 96),(R u101 Z2322 101),Z3408⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),Z2574,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3735,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z820 96),Z1761,(R Z2641 u123 123)⟩,⟨⟨Z191,Z3906,Z191,Z191⟩,Z1033,(R u101 Z1933 101),(R u127 Z2849 127)⟩,⟨⟨(R u106 Z501 106),Z4011,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u96 Z1225 96),(R u106 Z2161 106),(R u64 Z3172 64)⟩,⟨⟨(R Z644 u5 5),Z4125,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1462 21),Z2375,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,Z902,Z1813,Z2658⟩,⟨⟨Z332,Z3930,Z332,Z332⟩,Z1076,(R u37 Z1970 37),(R u57 Z2919 57)⟩,⟨⟨Z525,Z4036,Z525,Z525⟩,(R Z1309 u28 28),Z2214,(R u64 Z3278 64)⟩,⟨⟨Z698,(R Z4144 u120 120),Z698,Z698⟩,(R u96 Z1527 96),(R u127 Z2418 127),Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,Z943,Z1854,Z2687⟩,⟨⟨Z403,Z3951,Z403,Z403⟩,(R u85 Z1111 85),Z2021,(R u57 Z2947 57)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,(R Z1365 u28 28),Z2276,Z3338⟩,⟨Z746,Z1570,(R (R Z2486 u108 108) u128 128),Z3608⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,Z980,(R u101 Z1890 101),Z2753⟩,⟨⟨Z459,Z3974,Z459,Z459⟩,(R u85 Z1168 85),Z2052,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z589 u28 28),Z4091,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1430,Z2345,Z3432⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),Z2583,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,Z825,Z1774,(R Z2646 u123 123)⟩,⟨⟨Z264,(R Z3914 u120 120),Z264,Z264⟩,Z1040,(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨⟨(R u106 Z505 106),Z4020,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1242 57),(R (R u106 Z2168 106) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z650,(R Z4129 u120 120),Z650,Z650⟩,(R u85 Z1482 85),Z2387,Z3509⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,(R u1 Z92 1),(R u1 Z92 1)⟩,Z920,Z1818,Z2662⟩,⟨⟨Z336,Z3934,Z336,Z336⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z532,Z4041,Z532,Z532⟩,Z1313,(R (R Z2221 u108 108) u123 123),Z3318⟩,⟨⟨Z710,(R Z4150 u120 120),Z710,Z710⟩,Z1536,Z2426,Z3566⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,Z954,(R Z1866 u108 108),(R Z2694 u120 120)⟩,⟨⟨(R u1 Z411 1),(R Z3957 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1130 21),Z2027,(R u57 Z2953 57)⟩,⟨⟨Z560,(R Z4061 u120 120),Z560,Z560⟩,(R (R Z1390 u95 95) u123 123),(R u37 Z2296 37),Z3372⟩,⟨Z751,(R u96 Z1644 96),(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨Z175,Z3876,Z175,Z175⟩,(R Z985 u81 81),(R u101 Z1898 101),Z2770⟩,⟨⟨Z471,Z3981,Z471,Z471⟩,Z1188,(R Z2061 u120 120),(R u57 Z3111 57)⟩,⟨⟨(R Z614 u108 108),Z4097,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1434,Z2358,Z3439⟩,⟨(R u96 Z806 96),Z1712,(R Z2591 u122 122),Z3672⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
