import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2601695 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109963377180726) (lf 286725) (lf 286725)) (lf 828759099802157192) (lf 16040730831) (lf 1153061709118554334)) (node (node (lf 7379454313395251101828) (lf 15772467302) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1080961229026328744) (lf 118211594469526) (lf 3522869)) (node (lf 47832447049751) (lf 8389107741) (lf 61029808136231) (lf 3375481)) (node (lf 6509797393) (lf 127007486189767) (lf 1974385) (lf 126454441230366))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 53331750363153) (lf 1157564759124410592)) (node (node (lf 113810124955783) (lf 138555109113976) (lf 113810124955783) (lf 113810124955783)) (lf 846777897163571348) (lf 1826911) (lf 3178821)) (node (lf 100615985488007) (lf 4228309023) (lf 66527500755017) (lf 85771570872336)) (node (lf 10773132750418740527108) (lf 44535120453641) (lf 2056403) (lf 13423108168))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 132506252353737) (lf 3383707)) (node (lf 10134659219) (lf 828762948696850582) (lf 123710025097375) (lf 3359063)) (node (lf 102815008792731) (lf 516157) (lf 13429788191944845393964) (lf 136349106503696)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 17181909176) (lf 16912769148))) (node (node (node (lf 9740061023700435124228) (lf 139652204838996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719401) (lf 1531274456545656852) (lf 3326247)) (node (lf 14295408787) (lf 1414164371881811994) (lf 1585320401457348688) (lf 3178857)) (node (lf 103364630364308) (lf 13758963909) (lf 110621361578709332567638062) (lf 15771861020)) (node (lf 1384489) (lf 14027432133) (lf 1153060609606910140) (lf 139649252048936)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 13893165199) (lf 1148555359906676926)) (node (node (lf 112711552868493) (lf 139653412798566) (lf 112711552868493) (lf 112711552868493)) (lf 12148170899) (lf 6376104027) (lf 3473719)) (node (lf 10671546515) (lf 139100906021021) (lf 13208364209916567142438) (lf 3506553)) (node (lf 1335331) (lf 127007083520135) (lf 13577312604388730732592) (lf 138549069316126))) (node (node (node (lf 9463472261) (lf 1925187) (lf 9463472261) (lf 9463472261)) (lf 90673421238059478307602444) (lf 123709085573321) (lf 3162371)) (node (lf 79724190736521) (lf 1499191) (lf 53332690001951) (lf 3408201)) (node (lf 12416376981) (lf 69823216672799) (lf 66528037642281) (lf 92368640737296)) (node (lf 99517145063557) (lf 12101532526851584983048) (lf 1728691) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 131954818023496) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 8855446076609906966728) (lf 3490067)) (node (lf 10403111059) (lf 12416639157) (lf 140202699612319) (lf 3539287)) (node (lf 981871590655615122) (lf 1597507) (lf 139104396091597) (lf 10469269532)) (node (lf 96218610196615) (lf 1695939) (lf 16980599003) (lf 100066832859176))) (node (node (node (lf 110510650499207) (lf 131955757547606) (lf 110510650499207) (lf 110510650499207)) (lf 3288670225) (lf 117112082825364) (lf 3506473)) (node (lf 10537312389) (lf 12819325083) (lf 140752589668560) (lf 3211631)) (node (lf 122606218076311) (lf 14295867589) (lf 132507192058031) (lf 139648446742556)) (node (lf 10920940892388331929636) (lf 13758931085) (lf 2089087) (lf 109963242962996)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 1712209) (lf 141304358969585)) (node (node (lf 774704907479523460) (lf 16644923512) (lf 774704907479523460) (lf 774704907479523460)) (lf 6863008549520194945170) (lf 14967070875) (lf 3277117)) (node (lf 12282224791) (lf 139100905906333) (lf 130857387704518) (lf 3416479)) (node (lf 1368227) (lf 127008023044231) (lf 141303419117745) (lf 12080021539))) (node (node (node (lf 10000375941) (lf 16643981379) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 123709085573265) (lf 3252619)) (node (lf 7674638247921714299016) (lf 170427993604118) (lf 69825364418591) (lf 3162443)) (node (lf 10067542152) (lf 140200551866527) (lf 13282196226605860044840) (lf 13087408144)) (node (lf 12148056197) (lf 110514274869385) (lf 991285) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 14698586323) (lf 3326231)) (node (lf 14161240211) (lf 16711622839) (lf 140202699514015) (lf 3318163)) (node (lf 4093878299) (lf 1630403) (lf 15906480301) (lf 100066027552796)) (node (lf 127004935774343) (lf 1925339) (lf 16846119099) (lf 116559507521576))) (node (node (node (lf 9731907717) (lf 126458870415456) (lf 9731907717) (lf 9731907717)) (lf 97318524493969) (lf 52232641372183) (lf 3260715)) (node (lf 14295408773) (lf 9224227824150620029082) (lf 15906414757) (lf 3342703)) (node (lf 999903581552459926) (lf 1630279) (lf 140203773452495) (lf 98966650126366)) (node (lf 97318121824421) (lf 5436465223) (lf 1720444884026638398) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 53331750395977) (lf 141304224751841)) (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 103916265447589) (lf 53332555767837) (lf 3408193)) (node (lf 14429905047) (lf 1564735) (lf 1071983720075411622) (lf 3441023)) (node (lf 29140078370853) (lf 8486466154191170060422) (lf 9445818464107209818288) (lf 1597475))) (node (node (node (lf 13221666949) (lf 17046683715) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 114912724066449) (lf 3350935)) (node (lf 1204243) (lf 101717107859607) (lf 123710025162959) (lf 3342667)) (node (lf 12349243528) (lf 140200551768223) (lf 1958123) (lf 123154966773776)) (node (lf 30239321546759) (lf 114362699792520) (lf 2039929) (lf 16107462768))) (node (node (node (lf 1122313) (lf 15772319828) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 14698569875) (lf 3326241)) (node (lf 10182836931262867980292) (lf 16711622825) (lf 9371954918370892693662) (lf 3424615)) (node (lf 86322065875085) (lf 46734412161093) (lf 69826572574823) (lf 116558702215196)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 141304224768189) (lf 15771959336))) (node (node (node (lf 13490004101) (lf 136354475212896) (lf 13490004101) (lf 13490004101)) (lf 132503030833321) (lf 1540282755446259734) (lf 3375413)) (node (lf 117110136348821) (lf 4094074925) (lf 129757540286628) (lf 3482023)) (node (lf 253969) (lf 56630687948871) (lf 9372026984762366017742) (lf 109961766567966)) (node (lf 828759099802173604) (lf 7449862223) (lf 141304358887647) (lf 138550545711156))))) (node (node (node (node (node (lf 286727) (lf 116560447045686) (lf 286727) (lf 286727)) (lf 385069) (lf 14027448463) (lf 1153061709118554302)) (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 1080961229026328720) (lf 122060220711062) (lf 3359031)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 1612349146718330950) (lf 3424633)) (node (lf 794653) (lf 113812943986823) (lf 13577312605488510992464) (lf 15771877406))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 62127843385361) (lf 1157564759124345056)) (node (node (lf 113811198828687) (lf 139654620758136) (lf 113811198828687) (lf 113811198828687)) (lf 828761849185206420) (lf 53332690034775) (lf 3162439)) (node (lf 118208171532423) (lf 8523341879) (lf 66527500754985) (lf 86871082516496)) (node (lf 99517413531813) (lf 12101532530700077023300) (lf 2056371) (lf 14227767331))) (node (node (node (lf 4764917767) (lf 126457259802696) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 123709085524113) (lf 3178761)) (node (lf 10403094675) (lf 855785096552431766) (lf 140202833862815) (lf 3424599)) (node (lf 120407194837147) (lf 516145) (lf 16980517101) (lf 138548129792016)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 2039992) (lf 17046683683))) (node (node (node (lf 9740205138888510980100) (lf 123159664394326) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62125695688745) (lf 117112149942421) (lf 3375401)) (node (lf 99516339626131) (lf 12819341499) (lf 140752589668560) (lf 3342697)) (node (lf 103364630364300) (lf 14295834821) (lf 110621361574202983892762670) (lf 131951865233436)) (node (lf 57727649128487) (lf 15906513101) (lf 140754468946108) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 15772074038) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 16040845519) (lf 141304359002361)) (node (node (lf 95118293049477) (lf 16107044971) (lf 95118293049477) (lf 95118293049477)) (lf 12550856883) (lf 1558297154291458074) (lf 3506487)) (node (lf 12282159251) (lf 103915996946589) (lf 1612349146650951718) (lf 3539321)) (node (lf 303139) (lf 127008023109831) (lf 141303419363565) (lf 139648580960286))) (node (node (node (lf 10000343173) (lf 1925315) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 132505178595529) (lf 3187075)) (node (lf 114908697043081) (lf 34638307581975) (lf 69825498701855) (lf 3424585)) (node (lf 12416376969) (lf 96114251522628260181950494) (lf 62129453998121) (lf 98965710602256)) (node (lf 12148088997) (lf 12101532530700077023240) (lf 137454121795762) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 136352864600136) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 8855378520966094717072) (lf 3178773)) (node (lf 12013723795) (lf 136901614297269) (lf 140202699579599) (lf 3391835)) (node (lf 981886983818403986) (lf 565315) (lf 139104396091565) (lf 10940022812)) (node (lf 127005338443943) (lf 1794255) (lf 16980598971) (lf 11274838056))) (node (node (node (lf 11342520455) (lf 136353804124246) (lf 11342520455) (lf 11342520455)) (lf 7583703081) (lf 117112082825364) (lf 3522857)) (node (lf 12147990677) (lf 16845889723) (lf 140752589668560) (lf 3244399)) (node (lf 122608365592731) (lf 13758931077) (lf 140203907735759) (lf 10603487262)) (node (lf 10920940888539839889416) (lf 15906480269) (lf 210015244632158) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 139650191573046) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 53331750412361) (lf 141304358969569)) (node (node (lf 918828891648401540) (lf 16912449643) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 14698569883) (lf 3326271)) (node (lf 14429708439) (lf 851282596235411612) (lf 130857387704486) (lf 3359103)) (node (lf 1466531) (lf 8486466157489772093634) (lf 1153054011731837136) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 16644595832) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 132505178595473) (lf 3293443)) (node (lf 936845489248256140) (lf 1396149973036613654) (lf 123710025195735) (lf 3195211)) (node (lf 12349259924) (lf 105015642808479) (lf 893035) (lf 109960827043856)) (node (lf 6641602578041397330052) (lf 114362699792580) (lf 1024085) (lf 1925155))) (node (node (node (lf 13355901063) (lf 123159530176596) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 14295916691) (lf 3277083)) (node (lf 7748434236364146507923) (lf 12416622761) (lf 9371954918371161194702) (lf 3490145)) (node (lf 4093878293) (lf 1728707) (lf 139104127393965) (lf 10469531676)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 9372081034554964132026) (lf 117659019165736))) (node (node (node (lf 92918464454789) (lf 15033262176) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 188022797295686) (lf 3309867)) (node (lf 14295670933) (lf 1548349) (lf 15839543492) (lf 3375473)) (node (lf 999903581552427150) (lf 47834058006599) (lf 140203773452463) (lf 100066161770526)) (node (lf 101716705222823) (lf 6376005711) (lf 1720444884026638398) (lf 15772057652)))) (node (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 62127843418185) (lf 141304224686305)) (node (node (lf 96217938927759) (lf 136355548954736) (lf 96217938927759) (lf 96217938927759)) (lf 101716973625493) (lf 105181121531399715726983244) (lf 3440961)) (node (lf 100615985488019) (lf 4228341815) (lf 66528037642343) (lf 3473791)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 1153054011731607728) (lf 1335363))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 132506252353741) (lf 3449251)) (node (lf 1543675923) (lf 105015642742935) (lf 140202833862871) (lf 3359055)) (node (lf 1269787) (lf 860289795624386718) (lf 1925347) (lf 126453501706256)) (node (lf 56628540153895) (lf 114362699776136) (lf 25233924200) (lf 16643981347))) (node (node (node (lf 40134925950983) (lf 131955623329876) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 8043744303020015894674) (lf 3227941)) (node (lf 10182981046450943836164) (lf 1116994424628740264) (lf 1843297) (lf 3457383)) (node (lf 103914386186389) (lf 46734143692805) (lf 62129856897071) (lf 117658213859356)) (node (lf 8486322024707362447522) (lf 7315497029) (lf 139105067180221) (lf 131952670539816))) (node (node (node (lf 11342585993) (lf 138553498501216) (lf 11342585993) (lf 11342585993)) (lf 132503030833297) (lf 1540282755446259734) (lf 3391797)) (node (lf 117110136283269) (lf 4094074909) (lf 15839297700) (lf 3506545)) (node (lf 6509813777) (lf 56630687883271) (lf 8855513644349823500462) (lf 116558836432926)) (node (lf 792726454291169416) (lf 100949364644900102929432590) (lf 141304358887615) (lf 139650057355316))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 14966972615) (lf 1153061709118423230)) (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 12282405043) (lf 999917328870719638) (lf 3408183)) (node (lf 10256632915856606773254) (lf 103916399665309) (lf 1612349146718330918) (lf 3449251)) (node (lf 794641) (lf 127008023060679) (lf 13577312605488510992432) (lf 131951999451166))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 62128917192721) (lf 1157564758855909600)) (node (node (lf 927837190414786694) (lf 139654889193596) (lf 927837190414786694) (lf 927837190414786694)) (lf 846776247694688404) (lf 53332690001999) (lf 3227975)) (node (lf 118209782145159) (lf 8523341871) (lf 57731273269289) (lf 9663963152)) (node (lf 95119098552453) (lf 12101424440460528091144) (lf 1859795) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 13422649416) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 132505178546321) (lf 3211529)) (node (lf 12013707411) (lf 855784546461073558) (lf 140202699612375) (lf 3473751)) (node (lf 120407194820755) (lf 499761) (lf 16175177933) (lf 139647641436176)) (node (lf 88859811120685952352403462) (lf 1679555) (lf 17181909176) (lf 17046986878))) (node (node (node (lf 9731907719) (lf 126458199326806) (lf 9731907719) (lf 9731907719)) (lf 3288703017) (lf 14295908548) (lf 3408169)) (node (lf 117108525670547) (lf 12685107355) (lf 15101313232) (lf 3195245)) (node (lf 103364630315148) (lf 117111478853765) (lf 140203907735783) (lf 136349911810076)) (node (lf 57727649128457) (lf 14027432077) (lf 139105000063164) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 131953610063926) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 16040714383) (lf 141304359002353)) (node (node (lf 112710479093893) (lf 16108052592) (lf 112710479093893) (lf 112710479093893)) (lf 12282388627) (lf 14967070931) (lf 3522871)) (node (lf 14429642899) (lf 139100905971885) (lf 127008828350631) (lf 3187075)) (node (lf 319523) (lf 118211393151111) (lf 141303419363537) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 16107044931) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 114912858284177) (lf 3195139)) (node (lf 792713258540826760) (lf 170428463505446) (lf 69825364451415) (lf 3490121)) (node (lf 12416360585) (lf 105015911309471) (lf 66527500509225) (lf 100065222246416)) (node (lf 11342749829) (lf 12101532530700077006856) (lf 1024121) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (lf 11879702671) (lf 8855446076609906966672) (lf 3211543)) (node (lf 14161207443) (lf 12416639145) (lf 122609976598687) (lf 3440987)) (node (lf 981886983952621714) (lf 581699) (lf 16980484301) (lf 92369446043676)) (node (lf 100616656707719) (lf 1925327) (lf 17114816731) (lf 13087604776))) (node (node (node (lf 13490004103) (lf 138552827412566) (lf 13490004103) (lf 13490004103)) (lf 62125695639569) (lf 14295793812) (lf 3195179)) (node (lf 14295474325) (lf 12550824091) (lf 17181712592) (lf 3285391)) (node (lf 855771350710796430) (lf 14295801989) (lf 140203907735727) (lf 10940039198)) (node (lf 10920940892388331929608) (lf 1062963875027648652) (lf 210015244632126) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 13422362691) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 62127843434569) (lf 141304358904033)) (node (node (lf 918828892453707908) (lf 16913358972) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094074917) (lf 16846119067) (lf 3350935)) (node (lf 12282159239) (lf 1135011022429913260) (lf 127008761233574) (lf 3383707)) (node (lf 1859747) (lf 7896134315035445444742) (lf 1153054011731837104) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 16912449603) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 123709085556937) (lf 3318163)) (node (lf 936845489248256136) (lf 105015777091763) (lf 140202833862875) (lf 3260747)) (node (lf 101165137297544) (lf 140200551833775) (lf 909419) (lf 116557896908816)) (node (lf 1368103) (lf 936859236700815496) (lf 1024053) (lf 1925283))) (node (node (node (lf 13356032135) (lf 126458065109076) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 14698602707) (lf 3522845)) (node (lf 1220629) (lf 136901614280873) (lf 9371954918371161194654) (lf 3514795)) (node (lf 6241624093) (lf 1859779) (lf 9298240007368015970476) (lf 13087506460)) (node (lf 127005338427527) (lf 6241787981) (lf 2072701) (lf 123156577386536))) (node (node (node (lf 110510650499205) (lf 15772418144) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 188022797295638) (lf 3326251)) (node (lf 99516339626117) (lf 4094124085) (lf 15839543460) (lf 3441009)) (node (lf 253981) (lf 56630687899719) (lf 131407143362735) (lf 10603749406)) (node (lf 101716705222821) (lf 7449731143) (lf 141304358985967) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 62128917192781) (lf 141303956250849)) (node (node (lf 113810124972175) (lf 138554572243056) (lf 113810124972175) (lf 113810124972175)) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3522881)) (node (lf 118208171532435) (lf 8523341883) (lf 62129454243913) (lf 3506559)) (node (lf 29139809902597) (lf 1646665) (lf 1153054011597390000) (lf 1597603))) (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 123709085556881) (lf 3514795)) (node (lf 1812127763) (lf 855785096552530086) (lf 123710025162911) (lf 3211601)) (node (lf 10404369013426501156891) (lf 1144019321196298414) (lf 2056427) (lf 15771762704)) (node (lf 56627600613383) (lf 647245) (lf 2097401) (lf 16644333688))) (node (node (node (lf 40134925950981) (lf 136353669906516) (lf 40134925950981) (lf 40134925950981)) (lf 8781505959783715618958) (lf 1744981) (lf 3309861)) (node (lf 10537312403) (lf 4228358203) (lf 6510338141) (lf 3506535)) (node (lf 846763051944411276) (lf 11953868503918561476612) (lf 69826572574799) (lf 123155772080156)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 141304224653501) (lf 136350717116456))) (node (node (node (lf 13490069641) (lf 139653010145376) (lf 13490069641) (lf 13490069641)) (lf 132503030800529) (lf 122060220809414) (lf 3424565)) (node (lf 1237015) (lf 8389107765) (lf 1892455) (lf 3539313)) (node (lf 794655) (lf 98531217785703672605851654) (lf 9372026984762365821102) (lf 117658348077086)) (node (lf 828755251310133384) (lf 14027448519) (lf 141304358756543) (lf 12214362166))))) (node (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 385059) (lf 16040714439) (lf 1153061708313116862)) (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 12550840499) (lf 1794139) (lf 3424567)) (node (lf 10256777031044682629126) (lf 139100906021045) (lf 1612345848116068390) (lf 3473785)) (node (lf 1297089471254331408) (lf 118210990497927) (lf 13577312605488242360368) (lf 136350046027806))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 7315234829) (lf 101553310987325458780586000) (lf 1157563659344281824)) (node (lf 5435957257) (lf 846777897163456660) (lf 69825498701911) (lf 3375433)) (node (lf 10134659209) (lf 8523341855) (lf 66528037642313) (lf 10939924496)) (node (lf 11611218085) (lf 99135754491495030974873608) (lf 1859763) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 15772221512) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 132506252353681) (lf 3326217)) (node (lf 14161191059) (lf 101717107974313) (lf 122610245099679) (lf 3490135)) (node (lf 120409073901723) (lf 175926021685296) (lf 16175177901) (lf 86871887822876)) (node (lf 100617059377319) (lf 1794253) (lf 17114833147) (lf 98967321215016))) (node (node (node (lf 92918464454791) (lf 15772336214) (lf 92918464454791) (lf 92918464454791)) (lf 7583703085) (lf 14295908500) (lf 3457321)) (node (lf 117110136283283) (lf 16845873339) (lf 17181712606) (lf 3309933)) (node (lf 87421577519247) (lf 13490495621) (lf 132507192058063) (lf 138548935098396)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 140754468831420) (lf 13087703092)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 8781650092566125265038) (lf 141304359002337)) (node (node (lf 112711552966797) (lf 16643981419) (lf 112711552966797) (lf 112711552966797)) (lf 12550824083) (lf 16846151899) (lf 3440955)) (node (lf 10671546503) (lf 139100905971869) (lf 131407143297191) (lf 3219847)) (node (lf 1351843) (lf 127007486173319) (lf 141303419347121) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 132506252353743) (lf 3227907)) (node (lf 936828446616682632) (lf 170428463505430) (lf 69825364418639) (lf 3539273)) (node (lf 101165137297544) (lf 140200551866551) (lf 13282196226605860044872) (lf 9664225296)) (node (lf 12148121765) (lf 114912455614661) (lf 991317) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 139651399532616) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 14430150867) (lf 3293463)) (node (lf 12013756563) (lf 136901614297257) (lf 140202699579551) (lf 3277149)) (node (lf 1286173) (lf 1614019) (lf 16980484269) (lf 98966515908636)) (node (lf 127005875314855) (lf 1794243) (lf 17114816699) (lf 109962437656616))) (node (node (node (lf 110512261111943) (lf 139652339056726) (lf 110512261111943) (lf 110512261111943)) (lf 7583703057) (lf 1761367) (lf 3244331)) (node (lf 12147925125) (lf 16845856923) (lf 1892579) (lf 3309935)) (node (lf 999886538786652302) (lf 7822338331541218279556) (lf 132507191861423) (lf 92369580261406)) (node (lf 10920940892388331913224) (lf 1695823) (lf 210015244501054) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 62128917192783) (lf 141304224751857)) (node (node (lf 87420906365063) (lf 17046683755) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136010772) (lf 1126021967331868826) (lf 3375425)) (node (lf 14429642887) (lf 1135011022429847708) (lf 130857387475110) (lf 3408255)) (node (lf 1351717) (lf 8486430125394151096454) (lf 1085498367919390896) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 16913031292) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 132505178579145) (lf 3326211)) (node (lf 936845489248239752) (lf 105015777091751) (lf 123710025195679) (lf 3293515)) (node (lf 12349259912) (lf 140200551833759) (lf 1941739) (lf 117657408552976)) (node (lf 30239724216359) (lf 110514207752328) (lf 696373) (lf 16107044899))) (node (node (node (lf 7305658333200028598407) (lf 14227955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226767) (lf 14430134419) (lf 3244321)) (node (lf 46731190509587) (lf 16711622837) (lf 9371954918371161129118) (lf 3359079)) (node (lf 85837127663780156267462668) (lf 1613893) (lf 1957999) (lf 109961632350236)) (node (lf 127005875298439) (lf 7315529805) (lf 68726792364093) (lf 126455112319016))) (node (node (node (lf 11342520453) (lf 131956428636256) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 188022327394326) (lf 3440941)) (node (lf 117108525670533) (lf 4094124061) (lf 15168209060) (lf 3457393)) (node (lf 6509813789) (lf 47833655336967) (lf 140203773255855) (lf 13087522846)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 141304358985919) (lf 136351522422836)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 62128917192777) (lf 1157564759124410608)) (node (node (lf 96217938911367) (lf 139654083887216) (lf 96217938911367) (lf 96217938911367)) (lf 846777897163571364) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 118209782145171) (lf 4228309039) (lf 62129454243881) (lf 3539327)) (node (lf 10773096719422698307588) (lf 40136939708425) (lf 2056419) (lf 13422362659))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 132505178579089) (lf 3547567)) (node (lf 1234000593027235859) (lf 855785096552530070) (lf 140202833862863) (lf 3391829)) (node (lf 87421711769747) (lf 1144019321196232862) (lf 1941613) (lf 131951059927056)) (node (lf 56628540203047) (lf 745551) (lf 17181909176) (lf 16912449571))) (node (node (node (lf 40134926016521) (lf 138552693194836) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 6241820741) (lf 3211559)) (node (lf 12147925139) (lf 4094124059) (lf 6510338129) (lf 3539303)) (node (lf 86321998758028) (lf 117111747322053) (lf 110620845065368920025317422) (lf 126454307012636)) (node (lf 8486322024707295297670) (lf 6241755149) (lf 140754468946156) (lf 138549740404776))) (node (node (node (lf 13490266249) (lf 15435915366) (lf 13490266249) (lf 13490266249)) (lf 797232803100295312) (lf 122060220809366) (lf 3473717)) (node (lf 47832446984211) (lf 4094009373) (lf 61029942616135) (lf 3252619)) (node (lf 237585) (lf 118211393167559) (lf 9372022478413690945710) (lf 123155906297886)) (node (lf 828759099802173576) (lf 14966989007) (lf 140204578824383) (lf 13087719478))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x62453c37508e5 0xafa454c06500e2 0x8d40ae48ab850a 0x14c20748ad8466) (w 0x93c0a684c102e6 0x62457c2150496 0x24a458c06d00f2 0x132c23e48b387d2)) (q (w 0x22de38a86c0916b 0x144a45cc7150d05 0x15642f648bb8b4e 0x22fe2d08600917b) (w 0x1724460c5430bbd 0x594172814c9187 0x1c642f748c582be 0x119a463c6c30c76))) (q (q (w 0x232e2ef88c98b42 0x177a466c101055d 0x44c23f48cf8b8e 0x234e38a871291a3) (w 0x235609f80e302b9 0x235e084810f0031 0x40423b48d98106 0x2376463847491b7)) (q (w 0x120a46fc1010962 0x52a470c4b906fe 0x233a471c28d0516 0x150c3fc48e58c16) (w 0x150c42f48e78fea 0xb542e148e990b6 0xd8c0d584fa91d7 0x23be079846691db)))) (q (q (q (w 0x178a478c7110d31 0xb5c3ee48f38b8e 0x182c2de48f585a6 0x19f6382867c91ef) (w 0x23e636d86f90d89 0xafa47dc3370585 0x1c4435f48fd866e 0xd8c2a184f28d7f)) (q (w 0x24060e7851491ff 0x1b4a481c3850a29 0x23c433d46d38daa 0x24161c2848091e3) (w 0x1192483c4bd08fd 0xb643fb490986be 0x178247ac8f50f8e 0xe1c241490b8b8e))) (q (q (w 0x17ba487c4cf121b 0x1c5434b49118646 0x245630788f29227 0x1a5a326c64d0209) (w 0xb643a649179172 0x3cc3ac49198eca 0xd7c236491b8e9e 0x247e34182ac923b)) (q (w 0x1792490c44109d9 0x3cc3f449238a7e 0x1c543794925907a 0x2172494c6d7124f) (w 0x179a495c7f701e6 0x18d4327492d8a86 0x1fec07988608c6b 0x1fd4079885a8c9f))))) (q (q (q (q (w 0x19cc36886b6925f 0xa82498c2090782 0xfdc23949338512 0x24d61c3801887ef) (w 0x19d610486390ce9 0xb0a49bc44f08cd 0x73402b4939839a 0x24f618785e29277)) (q (w 0x1faa468c4cf11a1 0x246e48d80eb01da 0x24fe3e382cd0fc5 0x24fc16982c90f91) (w 0x1d341668750927f 0xedc1f083b89283 0x194631c86509287 0x6233dc7110cf5))) (q (q (w 0x203a419c7bd1066 0x179a4a2c2cd05b2 0xa3400c49478a92 0x252e18782a09293) (w 0x86a4a6c1c70585 0x244c389432f865e 0x253e2d4846a9227 0x24d24a8c60b0b7d)) (q (w 0x6440fe493586a2 0x1c143814953831e 0x24324aac69b0e07 0x12f424149578966) (w 0x1b5e38a86d692b3 0xb024adc5430b25 0x172424b495d8b52 0x19ce339820892bf)))) (q (q (q (w 0x1c4a4b0c4c309d5 0x249e2f68713924e 0x73c1c489490581 0x1db43bb80189293) (w 0x44c08b810d0eef 0x207c46b877c92c7 0x1dea4b1c9630f52 0x235e40d87a511ae)) (q (w 0x6440c982c10f2d 0x252e142894a92cb 0x2476228891d07a5 0x24744b3c36308d1) (w 0x38400c491d86a2 0xd4448e896981e2 0x25ae03e8130923b 0x1df405a812b02e5))) (q (q (w 0x25b60c2817d0e6e 0x119a4b7c36d08d1 0x4fc454496992d2 0x25a622789689153) (w 0x1f8a4b8c2d70fd5 0x247a4b9c2d105ae 0xc8c156491f8c82 0x3a406e801892eb)) (q (w 0x25e6074813892ef 0x10144bdc49109a5 0x1b224bec17302da 0x25fe346847b0c7e) (w 0x1540c883811239 0x26061b184f6923b 0x11ca4c1c5d10b55 0xab4345863d0d8e)))))) (q (q (q (q (q (w 0x1b0a4c2c323094e 0x262638c89878e0a 0x1b04239498b88e6 0x1c1435546418c82) (w 0x263e2e38600931b 0x1a1e38c87050d0d 0x264e2f78991855a 0x13cc27b82370aa9)) (q (w 0xc1c186821a932b 0xe8c32086a6932f 0x18ec36184729333 0x267614282a29337) (w 0x170a4cfc4a708e5 0x16405a49a183e6 0x26960a184969347 0x13d24d3c54d09e5))) (q (q (w 0x172c2d549a98a9a 0xc4410d428f851e 0xba419e43098612 0x18da4d5c17302de) (w 0xa2406946378c72 0xcb4119821a8c73 0xa1445582a30542 0x26be14585aa935b)) (q (w 0x24ca4d8c6d50d8d 0xc642f7493381c6 0x25ca4dac2bf1367 0xa2c10d49b78b6e) (w 0x26ee19189929373 0xab24dec5c90b55 0x26fe363863d0d16 0x1a2c31e86c708ed)))) (q (q (q (w 0x1a2c15849c18566 0x762363c6c70c7a 0x86a4e1c24903e6 0x9ac0f649c58b9e) (w 0xeac356863d0cd2 0x203231ec52b083e 0x1b5435649c7930a 0xeac334c6690d5b)) (q (w 0x18bc00249c983da 0x5040b8462f8c62 0x272e22a89828c63 0x1bc24e6c03b0365) (w 0xd5c27b46758cea 0x74c4dc82be939f 0xa1414f49b98322 0x19ae31f866a93a3))) (q (q (w 0x86a346c63f0d19 0x14ac1d549d38396 0x18fc34049d5883e 0x1a06165899c8c7f) (w 0xe8a4e7c197139d 0x19bc10449d7883e 0x276618c86088cdf 0x276e18583050435)) (q (w 0x227237bc6f90ded 0x227a4eec60b0c22 0x27764ee88a50c2e 0x277e2e684c91349) (w 0xa82147c457051d 0x185c2de49e18466 0x33e067829093c7 0x109620f84250e65))))) (q (q (q (q (w 0x27424f2c08302c9 0x153c27a49e78596 0x18ac314800493d3 0x18ae2db87f88c53) (w 0x170a4f5c6c708ed 0x1be433349ed8596 0x11e607e84788ccf 0x1da24e2c53d1389)) (q (w 0xaca4f7c751130a 0x171c30149f18642 0x270e0c889c293e7 0x19d24fac3190565) (w 0x17bc123855f063a 0x113c23f46758bd6 0x18ec38c891093ef 0xdb427b463b8d86))) (q (q (w 0x27e619b86088d87 0x5824fdc5b51021 0xdb423649fd827e 0x28061b183ba93ff) (w 0x280e229828d0b55 0x394502c13f01a5 0x2826229828d140f 0x1122505c3310c11)) (q (w 0x283605680b5010e 0x2834507c1830e9d 0x18f402c805f0e56 0x1fb41c2838b0fd2) (w 0x94c3fa87fb130a 0x1fe40ec86170c16 0xb5c16c88f51386 0x6440da82d112e6)))) (q (q (q (w 0x136c02a83710b72 0x284e05a87449423 0x285631e805900be 0x28462de8a110b85) (w 0x170a50bc5b710bd 0x1c40574a1985a2 0x287602f863c9437 0x15344d489cd09e5)) (q (w 0x6cc1b784f6939b 0x17242d582910012 0x112250fc9cd07a6 0x288605a80ad07ca) (w 0x273450f845507a5 0x287e38a8662939b 0x25a44e646838d06 0x7641058215042e))) (q (q (w 0x6441c585c305b2 0xa4c286805506a2 0x1f4a286ca191422 0x21a24e6c7c9130a) (w 0x236405749c7938e 0x1cb446cc9ab00f6 0x60c0c2877313de 0x6440da898502fa)) (q (w 0x27be2f4835106e2 0x1df43ad88d90e6d 0x27bc0be8183030a 0x10241fe84050322) (w 0x17a402a8351072a 0x23662868a190396 0x16402f80b50e59 0x27be4c288010c7a))))))) (q (q (q (q (q (q (w 0x271c4f7896d0b85 0x10241fe840506e2 0x25b430b859a92db 0x7644e6824904a2) (w 0xdc40c881b511b2 0xe541fe8a190a1e 0x236602a83510a1a 0x218246fc32911bd)) (q (w 0xb642e1496d8b6e 0x1f841248a14938f 0x277442789c703b2 0xdc40c881b50c16) (w 0xe5420483fd1432 0x23642de805506a2 0x16dc401450d8a1a 0x16dc42848d9930a))) (q (q (w 0x24741c28a11139b 0x286416c81d9042e 0x27be2e180550322 0x27ba50ac14302c1) (w 0x24744b6837111b2 0x1540c881d9042e 0x16f42e182d90c16 0x6d45088a190a1a)) (q (w 0x5b445481308a1b 0x6143c487430226 0xd440c8897702fa 0xdc44c2886d00aa) (w 0x9440c18767036a 0x170c16c81d904a6 0x22a640880550322 0x16402f8a0d0e85)))) (q (q (q (w 0x7643ef82530c7a 0x21342e182d91386 0x6440da83850716 0x277426d805506e2) (w 0x143445488a50c22 0x4fc0b648d99432 0x4c43c488b113df 0x6d44f580fd0202)) (q (w 0xd4402a897706e2 0x2d43a148b18322 0x18f450e83fd00b2 0x944458884d072a) (w 0x270c0ec87df04a6 0x6440da85c305b2 0x277402a835106e2 0x21b450c88111152))) (q (q (w 0x1d9a454c50d11b2 0x143445488b18306 0xc84156450d8b7a 0x236619385ee9153) (w 0x25a24bbc5b50a19 0xbb42d5496986a2 0x94c0564a1185de 0x28960418a1a9447)) (q (w 0x282a18ac2e50629 0x1fc09c45cf8b9e 0x289e16b85c29417 0x289c2d989690fd5) (w 0x25dc28680550322 0x18f44d1872a92d3 0xe543f483fd143a 0xd441b881b5123a))))) (q (q (q (q (w 0x1faa48ec7f300aa 0x1fd448e89a38b66 0x94c4c287fb0c22 0x23d44e187ed03b2) (w 0xb444b982d705b2 0xdc42dc8191036a 0x25a44bb850d00aa 0x1c4c2c2450d8b86)) (q (w 0x129c488491d8bd6 0x143628685bc92d3 0x21ea4bbc5b710a5 0x28a63f78a1d8b6a) (w 0x13d2515c2cb0b7d 0x2292516c4f707ce 0x28c630c8a2f8b6a 0x28ce2de850d10fa))) (q (q (w 0x139251ac6690751 0x1fea51bc40507fa 0x28ce5198a39944e 0x14343058a271451) (w 0x28a62de8a330c26 0x28ce309860b1439 0x236251dc44f08d1 0x8ac14f48d98962)) (q (w 0x8c611885e10b46 0x17aa51ec09b0169 0x1c4c2c34a3f8ab2 0x290638287188e27) (w 0x1452521c61d0b7d 0x2140b24a4589de 0x29262b9821a948f 0x1812360ca1f0d81)))) (q (q (q (w 0x108c3954a1f8986 0x142447c84769497 0x14c02a82c091f3 0x293e203857c949b) (w 0x144a528c23502c9 0x1c1437a4a5389de 0x295e379858694ab 0xa8a52cc049026d)) (q (w 0x3bc52dc139005a 0x1c1438c85f294bb 0x12dc0a545f38db2 0x10d4276470582da) (w 0x1b6652086d894bf 0x13aa36dc6f90db5 0x12e427546f9885e 0x12cc2734a41885e))) (q (q (w 0x92408a81dc94c3 0x298e15e82bf0322 0x299609b802b0265 0x1aaa533c0eb054d) (w 0xeb42c486ab94aa 0x145252ac05f0846 0x22dc3804a6986e2 0x5041784a6b88ea)) (q (w 0x29be4c4847494db 0x210a538c14102c1 0x217a539c52d0a46 0x29de2d68a758b5e) (w 0x215253cc5430bc1 0x212253dc85b0ab2 0x145253ec86906ea 0x12840b94a7f8096)))))) (q (q (q (q (q (w 0x2a0e2d3829e9503 0xa8a542c4230759 0xfac04a4a878b4e 0x18de31b80049513) (w 0xeb2545c4bb0905 0x75c1604a8d80be 0x2a461ba89c0951f 0x2d2549c09b02e5)) (q (w 0xb8c19f4a95812e 0xcbe19a832e952f 0x180c54cc2550579 0xb0254dc5c7066a) (w 0x2a7614288ab04a2 0xeaa54fc5cb0436 0x108c2ac85870d56 0x22ac54e8a969543))) (q (q (w 0x2a8e1c483b8952f 0x16124f0c9e10545 0xb9c2d54aa58ab2 0x1a7634f869c954f) (w 0xccc161825302e5 0x2aae19788aa9553 0x2362556c3750a0d 0x2a5a537c4b114de)) (q (w 0xa141508a9d135a 0x15641ba88f8935b 0xa1454d899691f3 0x15141b084f2952f) (w 0x2abe27785109537 0x266a558c02f08d1 0x4ca4cdc7190962 0x13c41514ab38222)))) (q (q (q (w 0x23bc23688cb0b52 0x14a44244ab581e6 0x44447e4ab78a5a 0x167c27c48fd850a) (w 0x181255dc5df1573 0x2af64e2821b0662 0x76a459c0351165 0x64c14841db8322)) (q (w 0x174e29e85d28523 0x15e22bfc5390afd 0xd441cd45798a72 0x15ee29c857a8737) (w 0xe5a1c9c3510725 0xd441ca439786a2 0x116e1a9845a872b 0x7621b7c34f06dd))) (q (q (w 0x6440ef41d98322 0x7760c881dc83bf 0x15f21ccc3510731 0x14dc2aa457d8a72) (w 0x6ce0c781b28aab 0x23f2067c2ed019d 0x14e452748fd8592 0x15062998540949f)) (q (w 0x70a0e2c18d0389 0xd2c1ae41c3831a 0xdf61a6837c86bb 0x158a2b0c5350ac1) (w 0x14d42af45638a6a 0x67e0c5819e8abf 0x243a0d0c18b0341 0x4044f8490f8246))))) (q (q (q (q (w 0x8c6186823093e3 0xfda4a4c3511291 0x9b452a43f7895e 0x23e628e88f894ab) (w 0x2a82457c24d115d 0x18cc0024aa18a3a 0x1631680048c67 0x82205fc649017d)) (q (w 0x19c4104462d8cda 0x8a633b82288413 0xf02170c68f05c1 0x1acc1e046498d62) (w 0x19c635a83c08cdb 0xf0233bc6b70781 0x1aec1fd43c18d72 0x1a3e365848a87f7))) (q (q (w 0xfea245c6cd0915 0x1c4434743fb8e2a 0x2fe36a80be8d1f 0x1a8a32ac69f0ca9) (w 0x1c34324469f8e1a 0x1a8e38786e48c93 0x18b2002c70f0009 0x1c3c336462d8e1e)) (q (w 0x196e37f865a8cdb 0x822352c6ff0d49 0x1bb433842098dda 0x18ce36886328ce3) (w 0x1a4a33bc6d10ced 0x1a5433046938d2a 0x191e34a86468cc3 0x6232cc6950cb1)))) (q (q (q (w 0xf2400c46959056 0xd4e1a980188793 0x621a7c34f0031 0xd2400c46b18f32) (w 0xd461a880188693 0x621aac3550031 0xf3c00c43c5878a 0x1ace3e68018879f)) (q (w 0x6235ac8170031 0x20dc00c46b79036 0x1aee41d80188d73 0x62365c82f0031) (w 0x1ffc00c46cd903e 0x1b5641380188da3 0x62372c8230031 0x1cc400c46ed8fce))) (q (q (w 0x663aa80188dff 0xf4a00bc01707a5 0x341e9470d8f3a 0x4e00983d2801b) (w 0x1a521e9c7b50e19 0x64c06746958f6a 0x1ac60c486b0819f 0xd521a4c79b0691)) (q (w 0x1e3c3594355832a 0x1ad63d086b48d67 0x1ae235bc7a50d6d 0x1f1435d46b98f82) (w 0x1b2e3dc86ca8d77 0x1b42366c7a90d99 0x1ec436a46d18f2e 0x1b963d686e48dab)))))))) (q (q (q (q (q (q (q (w 0x1bfa376c7930dd9 0x1d2c00c46ff8e4e 0x1c364dc82c28033 0x22ba387c52b14a9) (w 0xd941a94711801e 0x1c56233846d08a6 0x1c9e17d82fd0ecd 0x3400980171065)) (q (w 0xd9c1dd47319122 0x42c1a747558882 0x42c4194799822a 0xc84466479d822a) (w 0x1c7c34682ae8f9b 0x12d425f80128fcf 0x205e11d85e28fff 0xafa40dc3291199))) (q (q (w 0x3c4359481f865e 0xdd43f8482381c2 0x15942ca48278fd2 0x181412c833a9057) (w 0x1fc219dc5c7131e 0xa8a417c7f50ab2 0x12fc37c48378352 0x22be229834e9077)) (q (w 0x1bb24dcc46d11de 0x17b252ac1150216 0x2afe2cf85190aae 0x2b0612582570159) (w 0xeb2561c037053d 0x171c3024ac5883e 0x2b260dd8504958f 0x10741e04acb8ab2)))) (q (q (q (w 0xa1c5364417882e 0x14cc29a8584883b 0x6340c581e8959b 0x131c22a89a4959f) (w 0x4740694ad18b92 0x38c09f828908ae 0x19dc373854095a7 0x2b562678ac68dcf)) (q (w 0x1a4256bc5cb0bc5 0x252104c3030412 0x3e4233430387d2 0x2b660dd85068d23) (w 0x2b6e07380fb0691 0x1cc256ec4a10bdd 0xac256fc4cd098e 0x4c35d4ae18372))) (q (q (w 0x2da571c899001a 0x2a5203ac08300ea 0x2140564a9580d2 0x48c4864ae5812e) (w 0x2b9e46985ee921b 0x20ca574c4cd0905 0x263a03ac075152a 0xcdc5634a958c1a)) (q (w 0x104021850695d7 0xa942d185e28083 0x2bbe29a85ea95db 0x144218ec31d0bdd) (w 0xec1a74af1870a 0x2bd6227890495e7 0x2bca57bc6ad0e11 0x25542dd4af3831e))))) (q (q (q (q (w 0xc342a5890a92ab 0x27421980b295f3 0x2bf630688f295f7 0x19ca57fc01706a1) (w 0x144a130c26104ca 0x1b32580c56903a6 0x219c00b800d0026 0x2c1657386969607)) (q (w 0x2442583c0e712cd 0x172c2f24b0991a6 0x2b262f98ac89617 0x17aa586c8b9055d) (w 0xdc42414b0f8aae 0x10ac21b87309623 0x2c562e585e09627 0x2b1c4c782591579))) (q (q (w 0xc8c1574af995f2 0x2c6634686de962f 0x198a58dc68d0559 0x5c571491f923e) (w 0x133c3bd4ae39132 0x133c3bc4b1d90c2 0x18442de4b1f909e 0x2c8e20386089643)) (q (w 0xa7a592c3fd0891 0x1452593c193031e 0x1202594c4850b4a 0xe1c57f4b2b8722) (w 0x2c3434b4aff86fe 0x2cb60738350961b 0x762034c0690771 0x2cbe28a851104aa)))) (q (q (q (w 0xece1dc802f0765 0x1dea598c0e708d1 0xa82599c7890b66 0x1a344ba4ac39586) (w 0x6ec56586df166b 0x2b2e12c857a8dbf 0xd4a59bcac7131e 0x21c0b24b3988ae)) (q (w 0x2cf62a488ce9677 0x2cfe13a809b0165 0x17025a0c3390c05 0x25c0564b438c2e) (w 0x2d1e200857c968b 0xab25a4c3710749 0xe8a0dfc31f037e 0xcd415e4b4b86e2))) (q (q (w 0xd2c1d18814866b 0xf843984b4d869a 0x2d46262847c969f 0x28a62888a290a25) (w 0xa404a4b538bd2 0x13aa059c0b3016a 0x2925aac4c10852 0x12dc0b8816f04ae)) (q (w 0x18642e040a58796 0x2d6630985c096af 0x2d6e03c80ef0271 0x2d76084810f0d65) (w 0x11ca5afc61b0bbd 0x1c742f84b618942 0x2a861ba8aa096c7 0x241a5b2c04b072d)))))) (q (q (q (q (q (w 0x12453f49078226 0xb04024813494ff 0x2da608c847e96cf 0x229a5b5c0710271) (w 0x25742404b6d916e 0x1b41a94b6f8232 0x11fc202839696e3 0x2dd622b848116e7)) (q (w 0x1945bbc10f026d 0x2dee2ac85f096f3 0x1f5a5bec3270956 0x4e25bfc7cf0a42) (w 0x2da5c0c133008e 0x16c43e34b83810a 0x151c0d784f4970b 0x2e2629387da970f))) (q (q (w 0x1436288850d0a25 0x2d8e2ac89b116c5 0xce43024b8b914e 0x2e3e27784f4971b) (w 0x2e460748071025d 0x2a625c9c4ef09e5 0x113c2404a9984b2 0x2e5e1b1846c972b)) (q (w 0x14125ccc1d71489 0x1440ee4b9b8db2 0x2e7e0da82c2973b 0xfea5d0c4ef0a19) (w 0x22dc2ae837307ee 0xfee227846487ef 0x11da5d1c36308c9 0x93c3034ba5916e)))) (q (q (q (w 0xb0c0268172974f 0x1b6636c85ec9753 0xab25d5c1251729 0x22e43804bad831a) (w 0x2ec627785aa975f 0xd942324bb3872e 0x2ecc24985b71032 0xa4c06784950796)) (q (w 0x124c248847d0692 0x18642da88349767 0x2ede2d98818976b 0x2eca5dcc5b71031) (w 0x1244249847f0192 0x119401c84669767 0x2ecc16b87e49777 0x2ef62d988349767))) (q (q (w 0x124c5dd881916ae 0x2efc0be8820977f 0x3241a481130eea 0x2ecc248849308fe) (w 0x25e603b89789767 0x11ea5dfc5b70fc9 0xd22463c4b1118e 0x2eec2338bc18186)) (q (w 0x129c31d4bc38926 0x50c3e68774978b 0x16fc17282d70626 0x177c11d86c90d1a) (w 0x1dd22dfc4950bc6 0x267c0808839171a 0xb9410d85bf08ee 0xd342ef85e30476))))) (q (q (q (q (w 0x124424a88290f36 0xb5c2da87e48b7f 0x20742df88350b82 0x20822dfc7fd1766) (w 0x16fe24885bf09ce 0x267a5c6c6191779 0x182c41c8bc7978a 0x2e3441085b3106a)) (q (w 0x206440e834d0b7e 0x16fe3fe8bb31786 0x139a5c6c5571741 0x15b43034bb38c32) (w 0x181c12d81729787 0x2f060788bc09793 0xa9c14481b10691 0xd942364bcb8542))) (q (q (w 0x149c4eb4bcd81ee 0x20625e7c34b069a 0x16c43f24bd18b5e 0x2f442338adb17a7) (w 0x186c4604adb8926 0x16fc56d883097ab 0x236e1a688da8b7f 0x144256dc1b10549)) (q (w 0x2f662b88bd78702 0xb4c5edc1ab054d 0x2f7e2d6883497bb 0x4c25f0c44f11a1) (w 0x2f960748be380e2 0x13925f3c08d1189 0xd344634be98852 0xd3423b48c78202)))) (q (q (q (w 0x1f941b689b897d7 0x2f04236879b0b62 0x341a44bc197a2 0x2fbe2178bed802e) (w 0x2b625f8c2370365 0x10ec5f74bf3869a 0x2fd657b85ba97df 0x181a5fbc4f108d5)) (q (w 0x13443034bf98986 0xb942f14bfb8ad6 0x156436c850297fb 0x3006277898097ff) (w 0xd24601c0f113fd 0x301e2a685e4980b 0x16dc3f282d71585 0x2b6a604c14b05ca))) (q (q (w 0x4c256dc30f01ea 0x302e07481650052 0xd246048adb177d 0x2f044188c051032) (w 0xb5c5e54adb8b7e 0xbb40a580f5061e 0x20c42df8adb019e 0x1202176c3491782)) (q (w 0x5ca2dfc47f080a 0x1ec0974adb8672 0x3240618132977f 0x34406184669797) (w 0x2f2c16b87e51772 0xbb65e0883105da 0x11fa5dcc5690b2d 0x14945f94bcb8996))))))) (q (q (q (q (q (q (w 0x2fbe4148bee980b 0x302617782e90c09 0x30362da8a270fc9 0x184c2de4c0f906a) (w 0x4044bf88cc9823 0xd345ff4c138642 0x20c41768c0e97ff 0x18742de42ed9782)) (q (w 0x305619185ec9783 0x11fa60bcbc11059 0x275a60cc47d00a6 0x2dea4ebc34b069a) (w 0x24343ba4c1b8646 0x20b44eb8b7d102a 0x1ab430c86171042 0x1b6e36d871b0dba))) (q (q (w 0x16dc4ebc8eb0fc9 0x307e2278c18983b 0x156428f86db0a15 0x185c305882d1072) (w 0x1f2c0dd85bd069a 0x142e60f8819183a 0x2ef236dc51f17fd 0x142e60f88190a16)) (q (w 0x140a60ec5b513ad 0x20e42ac83230be6 0x308630b860b105a 0x1f2a5ffc32317fd) (w 0x3082611c82d0a3e 0xb646114c21869a 0x16f42e186171842 0x142c2508c0d106a)))) (q (q (q (w 0x15f2285c2ed0ffa 0x145428881d50816 0x308e1ff80129843 0x4a612c5f90b79) (w 0x120424183ff08aa 0x12402883b91286 0x169408b84809287 0x2f046104c278722)) (q (w 0x14540288a8b0906 0x185c5de4c298722 0x120422785bd1032 0x30ae2a184f4977b) (w 0x3082616c36f09ed 0x1445de8483184a 0xe4461385150a22 0x142e176850b104a))) (q (q (w 0x6ca5dec0510901 0x309627b8c218aa2 0x116c009836909e6 0x289c06785ab0926) (w 0x2e842b885f505b2 0x3c41485c309de 0x208428582ed000e 0x145a2fac5bd1822)) (q (w 0xd345e34c278aae 0x7545a383b8978f 0x13bc5228a7f0a22 0x18646074c2f8712) (w 0x16f441c8bc71042 0x142c40e87fd0bea 0x30c63468b168beb 0x2ffa31dc63b133d))))) (q (q (q (q (w 0x187441c882d0a3a 0xa6427a4bff8c26 0x180456586049867 0x1b6c47587ca9597) (w 0x20b42da83230fca 0x186430e8839106a 0xc8c36d48eb8c26 0x208447585bc8db7)) (q (w 0x23ae2fa88250ffa 0x261261ac36309e5 0x2f1c41c4c378376 0x30ee0dd89ea9873) (w 0x262430889691071 0xd343088839133e 0x30f619185f08c23 0x20d260dc4a71835))) (q (q (w 0x306a60ec60b183a 0x307441c899f1312 0x26261a68611105a 0x20e460dc60b181d) (w 0x2fcc36e89b1133e 0x1f2c308882d0a3e 0x209447585bd1312 0xd34285881d0bea)) (q (w 0x149c5fa450b8ffa 0x18345ef45f5979e 0x30e440a85f5105a 0x1846079846c8beb) (w 0x20643f288eb86c6 0x20c42fa85af0b62 0x20c22fac7fd0a16 0x2f3e28589898b5e)))) (q (q (q (w 0x12562e584950295 0x1f925f9c0ed08cd 0x206422785b111de 0x307640e8bf58b5e) (w 0x20c261cc44f17e5 0x17d628585f5183a 0x20c260ec06b05b5 0x52a5fac50b17ea)) (q (w 0x171c007849117fa 0x30fe249846697fb 0x2f1c41c8bfd1811 0x16b441a800f0296) (w 0x16c43f280f3187e 0x2fcc2d0893c97fb 0x20d43f28bfd1813 0x262440c85ad0b62))) (q (q (w 0x20c41768bf5103a 0x17d62fa87fd0a16 0x20c25fac7010b75 0x124c4774bfd97be) (w 0xb9411d814b0626 0x310624a85e30bbe 0x85400984c11355 0x4c40a58369008a)) (q (w 0x23bc079849308da 0x3c41485b10fca 0x17d4410850b1062 0x231c3ba82ed021e) (w 0x310430788390646 0x20843fe82ed001e 0x142c4188bd10bea 0x139c1f38c22808b)))))) (q (q (q (q (q (w 0x248a611c5df09da 0xb6c3878923861e 0x1ac40a872f0f96 0x4cc098806d00ca) (w 0xc8c4638775021e 0x183c30d8839105a 0x119c23685a11846 0x2f3c40c80ed187e)) (q (w 0x142c176834b1052 0x17d441080450ffa 0x124425e8148808b 0xe342a68012918f) (w 0x48c17284830bca 0x231c24a81490296 0x30620a4c829001e 0x524249800f118e))) (q (q (w 0x113c3488bd28293 0x52440e85af1032 0x17d44108045103a 0x2f7c176850b1062) (w 0x2072022c50b1062 0x52607e811717d6 0xed2176c49109cd 0x2f7a285c43506c2)) (q (w 0x2fba2fac4ed0c36 0x177c2e486918026 0x16b441a861b0a86 0x20a42fa843b085e) (w 0x231e22983528beb 0x37c144845701a5 0x255c0094bcf821a 0x114c23348e191c2)))) (q (q (q (w 0x2f7e0098bec92af 0x1a4258ac5431629 0x2f7a348c42f1052 0x1e43aa4bdf9052) (w 0xe1c28588e08eab 0x2062285c06d022e 0x1552470c5af11d6 0x114c4b34bed847a)) (q (w 0x308e27784f697df 0x3f4620c0590261 0x22dc3568beb0752 0x20742dd87010e12) (w 0xd2c1a68467089e 0x238440a8bd10a4e 0x2f422fac5f5105a 0x2f7a2fac5f501e6))) (q (q (w 0xd1a470c4b30972 0x173424b4bd18646 0x17d45e94beb896a 0x4044bf881a8beb) (w 0x11942d085de9037 0x17024bfc3e107c6 0x2ed42764bd385ae 0x17d44188a270fca)) (q (w 0x17d42de88309887 0x9bc2118586988b 0x20e440d8774988f 0x12841a684b5096e) (w 0x312611d85549037 0x1452625c4551831 0x20940b7804d009e 0x52446d8c050eea))))) (q (q (q (q (w 0x205402288b70dae 0x14ac60b404d8ffa 0x1343538b4c8293 0x310c625881d0822) (w 0x119c0708348809b 0x1345db84511776 0x17d441888150292 0x30bc1d78b2e809b)) (q (w 0x20e436d8825132a 0x110441685bd0c26 0x20c43fe8829009a 0x17540f08c430bea) (w 0x6d428c8824809b 0x19ac36b81ed180a 0x17c1d386af0d4e 0x2054397852b04da))) (q (q (w 0x10c420083fd105a 0x1345ef86910852 0x10443fe834b069a 0x2914412404d9886) (w 0x1b5c0f68c05036a 0xe9c35786a70cd6 0x1cbc295826d00be 0x10c41fe882d102a)) (q (w 0xd345ef86910852 0x125a0a4c4110696 0x114026859f0b4a 0x1363fe8c430292) (w 0x20d40a4c6190b79 0x1362fa8831009a 0xffc40e881b17bd 0x310c3fe804d11c2)))) (q (q (q (w 0x31145da89d6809b 0x1343e585f51062 0x1b743568b4c809b 0x20921a4c51d0a06) (w 0x20546228bff1726 0x13421a83e107c6 0x17d441887fd1886 0xe9e1358586809b)) (q (w 0x1ff40268bc71041 0x20e460d85bc8beb 0x1b5c28345f58bea 0x1b7622b89048d23) (w 0xe1459789430a29 0x271c3bac4ef0e5f 0x17d62fa881d1052 0x1b6c3e5c9c70f95))) (q (q (w 0x182c41c85f5104a 0x1ff460688350b7a 0xd342ac83488beb 0x30543fe4349902a) (w 0x2d3435388d3171a 0x205420f8349104a 0x20e42fa804d1042 0x16f460688350c16)) (q (w 0x1b6e07e82ae8693 0x20541a4852b0f95 0x185c60743498bea 0xd262de8349105a) (w 0x17d621f8087016d 0x2be23e5c30f1259 0xd8c5c947fd8c1a 0x20762b785949037))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c02681831041 0x1d4e0368130809b 0x2ff2412c1d90a25 0x16c4418482d8692) (w 0x5821a4c349106b 0x20b4022830f01d6 0x11602683490fca 0xfea026c0f3126d)) (q (w 0x115423f434986c6 0x20e62d284f2905b 0x236e27b8bf109e5 0x20d43f248e18b4a) (w 0x20d602282c905a2 0x4da482c0e117dd 0x1f924a1c11500da 0x16bc2d888190c22))) (q (q (w 0x18442e188308c23 0x4545b34611906a 0x275e29f8588906b 0x186c4964af98bca) (w 0x150c30685de969b 0x183c4674b678b8e 0x2ede0e782c0976b 0x26b25e3c0f30545)) (q (w 0x12c5b74bdf9556 0x12842724b6f8092 0x3cc4f08bde97df 0x16c43f282850592) (w 0x1f9602288290f36 0x20c4414ca190089 0xdb43cc47e58fca 0x1844022879b0fca)))) (q (q (q (w 0x6ac06f82a28c23 0x1f9603f81368f37 0x184440c88291311 0x206611a81b28c23) (w 0x2672414c3370589 0x1ada4c4c2c70356 0x2164009800d002e 0x1076198841c933b)) (q (w 0x9d410d89c513b6 0x3bc35b4bdf84f6 0xe4459c4bf181be 0x57a59cc48308fe) (w 0x93c2be4bfd810e 0x6ac143829e97ff 0x303601d81b2980b 0x13d4607c4f30466))) (q (q (w 0x24b42ef859f182f 0x7f260dc6170a86 0x265c14e82010492 0x310e2778900985f) (w 0x311610d83091615 0x52a626c5270b75 0x183c50f4c4f85d2 0x10a421a8012943f)) (q (w 0x1484293888298a3 0x315619789f298a7 0x8ec62bc2e30435 0x7da62cc5e30bbe) (w 0x2d42014c0330052 0x43c0984b5188aa 0x313e627816e98b7 0x196c0818ae1033d))))) (q (q (q (q (w 0x67e339866f0c66 0x15ee12d840d0af5 0x11d232dc4a708e9 0x4043458ae19362) (w 0x16cc3d14c5d919a 0x1ecc0c489ac98bf 0x318e2da879098c3 0x317a630c2d118c2)) (q (w 0x129c3d3847f089e 0x1e5419189930942 0x317e2f4818d18c2 0x1a243338c4103cd) (w 0x1e343ca826b12ea 0x62c0c682d905a2 0x1edc06a8c418266 0x35462f87bf0c2e))) (q (q (w 0x318606a813298bf 0x1efc63082d718c5 0x317e62f87c30c16 0x184c3db8c410f85) (w 0x35462f87ab0c3a 0x1a3438f88bc9883 0x318609585c298bf 0x4e2632c17d0f55)) (q (w 0x16d4633c79105ae 0x1f0c3058c698f7e 0xac434589b10cb6 0x18646344c6b831a) (w 0x1e543d38c6b0f56 0x318407e81110226 0x1efc30c8c6498d3 0x16d43df4c658b6a)))) (q (q (q (w 0x31a4632876a98d7 0x3546208c6118ce 0x318646988d89883 0x1ac2632c26b159d) (w 0xa1408a810b14ba 0x2ab60c68aac98cf 0x1eea41bc0fb106d 0x60c3a44c698b5a)) (q (w 0x31be2d787a298db 0x31c64f685af0f75 0x31ba55acab518dd 0x27b43dd8c7381e6) (w 0x37c07786b098eb 0x1eec0738c6e98ef 0x31c43d14c7993da 0x73463c86b1106e))) (q (q (w 0x31c616382850582 0x31e60d4802b03f9 0x68c1978a6f0f85 0x4843d381fd0ed6) (w 0x31e43588125008e 0xb1c3d981890576 0x31ba090c0c101fa 0xaf402886b1106e)) (q (w 0xa1463880c10242 0x48616389ed0f76 0x7e2092c5ad0f7d 0x4844c446b18496) (w 0x31c622283ba8243 0x294a63dc4410b2d 0x1a943754a5383a6 0x4962a181248d4b)))))) (q (q (q (q (q (w 0x16bc3df88ff0f45 0x1ebc375c4ef0b5a 0x14b447fc79f0a46 0x4843c685290f6e) (w 0x2d263ec9ed0f76 0x31d40974c7f888e 0x1c2c33581eb00b2 0x6344f687bb0b76)) (q (w 0x4843c68c7d0316 0x4861648c670592 0x79c341c68312e9 0x1c9454582690f86) (w 0x1ac032804b0f1a 0x45c0c5818d00b2 0x319e5ab87ba9517 0x4d407987a30b5e))) (q (q (w 0x4843ca8a8b022e 0x45c6398130826b 0x1eec09087951516 0x316209ac13505ae) (w 0x171c4c78ac704b2 0x1ecc0c4860f0976 0x31d62948c649517 0x16bc09288cb0f45)) (q (w 0x199c63a87b70c36 0x2a2c3e189750d12 0xb5c16987bb0f1a 0x31dc0908795031a) (w 0x150c5c74135826a 0x1ebc545c1ab1197 0x1346374c778a42 0xa8a09ac13518ce)))) (q (q (q (w 0x2ad43dd4c678b52 0x1fc6174ab596ae 0x13d43cf8a871506 0x1ecc0c4854318ee) (w 0x17746024c2f8356 0x27a427a81cb0436 0x1fc27781ab03fa 0x149c28d879f0f5e)) (q (w 0x1e342dd87b30312 0x22e4333870118ea 0x1edc3e189750d12 0x1eec55a861b0c1e) (w 0x4843ca818d16ae 0x1f0c3418c74956b 0x63430d860f0f6e 0x1dac26184e698fb))) (q (q (w 0x22e44ba89f10f86 0x13b24f8c18d0cc6 0x9a43928c81888e 0x27c463a8acf0f6e) (w 0x2c5410d49f198fa 0x164c14c81af0ad2 0x1104277854309ea 0x148c3db879f0f5e)) (q (w 0x31f44f885290a5a 0xb5c16987bb0f1a 0x62409a87a7156a 0x4d609087950f66) (w 0x6262938c770f6d 0x27c64ba88b917e9 0x13bc0d5898118dd 0x14b43c64ab58f5e))))) (q (q (q (q (w 0x1b1c23a41898312 0x31be0d789e88d8f 0x31de09083230f29 0x23fe2dd818911fd) (w 0x199c3808c750f6e 0x1eda63ec6891172 0x23fe2dd88ff0a52 0x18a641c56513e5)) (q (w 0x158413486f10c8e 0x141c1bc81eb159e 0xde62918aad0a0a 0x31d43db8c830f5e) (w 0x1c2c380866b0dae 0x1dac56a87a711fe 0x25d418c83210f86 0xb4c3c68c7d175a))) (q (q (w 0x62c0018001031a 0x1e545e987bb040e 0x6341bc45618242 0x81c0c580030002) (w 0x1c0436b870b0cd6 0x11140c287248003 0xc09285928007 0x141455685570f3e)) (q (w 0x30bc38086d7031a 0x2b543d380010f1a 0x4d43d583210ed6 0xc643e185810ac2) (w 0x4843ca8bd30f76 0x1e7c47687a28003 0x6242d781250f1a 0x4001c5bb11fe)))) (q (q (q (w 0x2eb2000cbd30f76 0x1eec0008003175e 0x6090879517a6 0x16ec0c486eb0f3d) (w 0xc645d688b90e02 0x1f0c00087af1906 0x4843ca8bd30f76 0x4960c689748003)) (q (w 0x49445c87010005 0x1eec09087950002 0x2ad43c6400197a6 0x14a4092c51b0f3e) (w 0x43db85bb0312 0x1eda0c4cbd30f76 0x1c2c335800118ea 0x65e987bb0312))) (q (q (w 0x1eac0c4c30f18d9 0x31cc5ee4207826a 0x1eec000878d040e 0xbcc2f2400197a6) (w 0x1edc632878c840f 0x16ec3dd861705aa 0x1a2445c86670e02 0x13bc57842d58002)) (q (w 0x22f42ac8b9a86f3 0x17b2375c18d0ac3 0x2eb4346871f171a 0x4d43d581210f2a) (w 0x189419186eb0f5e 0x4d409087950f86 0xa9a375c5810002 0x31d43c681ab01e6))))))) (q (q (q (q (q (q (w 0x16ec3d1870b0cd6 0x1bac30587bb0b5e 0x4d43d581890002 0x31d4169878c8313) (w 0x1eec2dd870b0cd6 0x2eb463b87c30c16 0x4843ca818905aa 0x27c43e141898002)) (q (w 0x1edc30b860d0f76 0x4843ca818d0312 0xc31241898002 0x289c00081350f76) (w 0x6344ba88b90e02 0xe3e181210f2a 0x1eec29485270249 0xc306860b0f6e))) (q (q (w 0x1412000c0010312 0x1a1c2f640038be6 0x4961f3836e8243 0x4d630485a10909) (w 0x26ea0c4c4a1147d 0x129c4dd418d831a 0x1efc5138c6885ab 0x114c58340018002)) (q (w 0x1bae20383948be7 0x463147258a26 0x13cc1f183ba8ed7 0x23fe1688b5691db) (w 0x27c63b581490f7d 0x196a556c5a108d5 0x28643ca4ab5978a 0x182c3e184a7031a)))) (q (q (q (w 0x1eac3b587bf0b7a 0x9c451e418d93e2 0xffc276476b80f6 0x1eae1458a6c8f2b) (w 0x6343ddc5b10f75 0x11d20c6c0010f22 0x185c63547bf81fa 0x1f0e2de80010f22)) (q (w 0x1d224f8c371076d 0x62c14b82fb17e6 0x1e9c22780010f22 0x1dd43d7418b831a) (w 0x2b3c295851f0f3e 0x9ac0c5867f0cce 0xb641688c410f1a 0x1e9c3d985bd0b86))) (q (q (w 0x62e3e187b7031a 0x1e440c585b70f45 0x43436e418b8002 0x1b7601d836e831b) (w 0x1d262a4843b0b39 0x1eea3c6c0590759 0x600087910316 0x2fc20c5c3eb17d9)) (q (w 0x185441d479181e6 0x1e8e2278bca8f3f 0x2dd23cdc2d30f35 0xf2c38847a7801e) (w 0x1ebe07989b88e23 0xfda299c5330dcd 0xf2c26c43f7895e 0xa243cd44d589aa))))) (q (q (q (q (w 0x1b9e2538b8a89b3 0x20ca1fbc41507ed 0x2fda037c7dd00de 0x178c2f38aed0b42) (w 0x1ece5398b7e8f37 0x24f23dbc60f131d 0xf9c2f347bb8b92 0x20ee22184ec8f87)) (q (w 0x140a16ec2dd0559 0x190438049b986ea 0x29b62e385aa8c83 0x29ce2a5830d0bcd) (w 0x2cb2567c37508ed 0xac256ac46701f6 0x192c06c4af181fe 0x2daa06cc0010c52))) (q (q (w 0x12a44374b0781de 0x129c3c54b2d8956 0x1822596cb2d0efa 0x12c423a4b578ae6) (w 0x14e45244b6b8202 0x1e542734a498a32 0x3fc08180d88f2b 0x161c10f853296eb)) (q (w 0x2c341a3421f8b06 0x8e462b4b0d8646 0x5bc0af816104ae 0x12c241425782e2) (w 0x1c4c2f84b7f808e 0x2e6e25685ea8e27 0x11aa5d6c60f15d5 0x433a4baf8b4a)))) (q (q (q (w 0x18a600086288ceb 0x18da002c0010009 0x431746378002 0x18ce00086328c5f) (w 0x19ba339c0010ce5 0x4316466f8002 0x24c600089308c5b 0x822130c00104c1)) (q (w 0x40cf42098002 0x217c30b885a8003 0x2f1633886ce833f 0x2f2e27781cf0a25) (w 0x8d42cb840d0161 0x18a43214bed8a96 0x2fc603d81368c87 0x161a5fbc41f0e25))) (q (q (w 0x1ac09b4c2f883e 0x1e7462bc8331883 0x4c372497992f2 0x318e43a8017001a) (w 0x177a31bc6370781 0x8ec0b24c658b46 0x6444e94c69847a 0x2a72635c51713a7)) (q (w 0x124c0a54c6d8592 0x2dfc098414b81a2 0x4644fb4c73822e 0x2ce41cb848298eb) (w 0x31f61b9847298ef 0xc4a326c0050c99 0x2742641c20b042a 0xe4428a4c85858e)))))) (q (q (q (q (q (w 0x2ec06c4c8783a2 0x3bc1648a5a81b3 0x322e1ac86369913 0xd961b280f108d9) (w 0x11aa41bc2c7106d 0x12c1ca4c8d81f6 0x144c02a8510991f 0x324e29d85391923)) (q (w 0x14e40eb8a4d0a31 0x31c34a4c958a76 0x14f456182a10b56 0x30409c4c978a76) (w 0x6ec1564c99826e 0x14ec29b8c349937 0x32762d78858986b 0xaca588cb110a11))) (q (q (w 0x1e0c40581bb0652 0xca607e81130232 0xafa64fc1bb03d9 0x4e25cec2bd173a) (w 0xdd41d14ca181e2 0xb141b884789947 0x179444a44798a32 0x16bc61a8858994b)) (q (w 0x14dc29e85de90b3 0x13d460684f2986b 0x14ec29b8211181b 0x37c0778694994f) (w 0x29660288a589953 0x21d430e84470b25 0x14ec29b85390a1a 0x14c02789aa9957)))) (q (q (q (w 0x32be2d68894995b 0x32c622385930c36 0x32ac44885370a72 0x85c108827f0502) (w 0x32d60be87829967 0x164c65bc60d195d 0x14e42884cb9888a 0x30c1a84cbb8a76)) (q (w 0x6d42894cbd8072 0x21d429d8539130a 0x226465d83711966 0xe4441249859016) (w 0x85c29c898510ce 0x329a412ccbb0a76 0x16408c81370592 0x16ec385866b03da))) (q (q (w 0x97c1c288470a5a 0xa0465588910fb2 0x32ec10b821104fe 0x14ec4128513036a) (w 0xadc0b849858a72 0xeec4b58137197a 0x1fca65ec07d0222 0x1ed465e4cbf8b62)) (q (w 0x844140827f088a 0x134c1ca8cb5042e 0x20942898c93130a 0x14ec1e883cd0a72) (w 0xf4665d8cb310ea 0xf342378cb90729 0x324c65588910a6e 0x3741a848258a72))))) (q (q (q (q (w 0x1d824c2c13101d2 0x16408c89850306 0x16ec385866b03da 0x219c1c288470a5a) (w 0x324c0da81d9104a 0x21d465d83d10a26 0x14e465588911966 0x1f6412f853b0f6a)) (q (w 0x85c108828104fe 0x14dc0d584f487a3 0x2cd438547b58a76 0x16c43da87f2904b) (w 0x1c2a649c3d1166b 0x26842894b1b9636 0x14ec29c8c931122 0x113c5dd43d187a2))) (q (q (w 0x324e4ae847e9343 0x32ae16681110585 0x14f417982fd1949 0x7d42e14ca58a6e) (w 0x224429d853709ea 0x23c41a341f5966a 0xa8c075831691e3 0x1f41dc4317853e)) (q (w 0x32ce5138ca6966b 0xa0430b85b51129 0x32e63f982170422 0x25d2659c1f51965) (w 0x32f63468cbb8376 0x32c443a4cc18e16 0xa0413f85370a72 0x22440fa82170422)))) (q (q (q (w 0x21644484cb19966 0xa146534cc39966 0xb141428cbe998b 0x32943f94cc78632) (w 0xd1c66282c10592 0x97c34e8329198e 0x148c2dd870b0d1a 0x32cc44881f50fb2)) (q (w 0x202a194c3d11102 0x1c2c34683291976 0x22043ec85230b76 0x32cc44881f507a2) (w 0x219c25388a68653 0x16ec38088b70652 0x148c6588cc3108e 0xf444408cb31122))) (q (q (w 0x32d2194c1f50fb2 0x32dc3014ca5866e 0xa0429c853d194a 0x22640fa82170422) (w 0x18542c94ca58652 0x32c629b8539088e 0x32ce40583190559 0x229c43384cf1969)) (q (w 0x22dc65986090942 0x1c2c38081bb0d1a 0x14f465285bb1016 0x22043ec85230a72) (w 0x2264658887507a2 0x7d413f82810652 0x18a652c2170422 0x40c23b46438c86)))))))) (q (q (q (q (q (q (q (w 0x21644234cb186f6 0x2c844484ca5994a 0xa041948899194a 0x84610b821103ea) (w 0x16ea194c2d10b81 0x234c45e4ca58e16 0x12045b281309967 0x32d638185ba96cb)) (q (w 0x2ef265bccc10b75 0x4642404bbd80aa 0x85c5de81df072e 0x113c1e88211079a) (w 0x330e3488700879b 0x148410881b50d21 0x2fd41e8888106ea 0x211c29083cd10ce))) (q (q (w 0xf3642c83d11102 0x3272348c055072d 0x170c44843cd879a 0xb2c65c4859879a) (w 0x76c1e6889110b2 0xf44108821703ea 0xf342de889083eb 0xb5c65341f583ea)) (q (w 0x2b3a108c5c305b2 0x1b5c4dc4217916e 0xf460cb8296879b 0x216620f84a709c1) (w 0x772494c9291371 0x2db437941dd94b2 0x1f9e3f38910993b 0xd1a4c5c98b147d)))) (q (q (q (w 0xdd44c54ca785e6 0x22f448983469317 0x32e602783969227 0x1f62662c0370365) (w 0x46c50347b58f6a 0x11ca08dc453051a 0xc3c2f243f187e2 0x331e29b853d140f)) (q (w 0x18ba664c44309c9 0x1622665c66f0372 0x9ac1a34ccd84d6 0x334629b8bb4999f) (w 0x1622669c0530729 0x32a409943d587aa 0xb241ba88471286 0x2fd636b8bf49953))) (q (q (w 0xc9c3c181111155 0x329a66ac2c90632 0x32543ec8c9704d6 0x325614282c9039e) (w 0x220465485590a11 0xb2416081b5192a 0x1c2c34e8111050a 0x22442dd87010dae)) (q (w 0x318438048818422 0x1e0c10888910b76 0x1cf23c1ccd51102 0x186c2cc844702fe) (w 0x14dc29c8783111a 0x1e0e663876103ea 0x115c52e8a590d29 0x219c08c85ab0582))))) (q (q (q (q (w 0xb2429d853d0f06 0x81c1a3453b850a 0x1a5629b853d040f 0x1b6c03d82d3026d) (w 0x9ac13787d90e7a 0x225434e868d0d2a 0x84465288908d2b 0x14ec40583230d2a)) (q (w 0x186c61a453b912a 0x16b444a853b111a 0x21d465f82111122 0x27fa29dc2111122) (w 0x19462d469581ee 0xb0c0da85088e7b 0x21d46688cae8f07 0x844448853b1132))) (q (q (w 0x224429687b48a77 0x14e463d47d98422 0x7d643a81f50a6e 0x7d444685290f69) (w 0x84444887d9108e 0x8444488cbf0a76 0x14e6584870083eb 0x1d8229dc8d3147d)) (q (w 0x14dc29e8183140e 0x224465787f303ea 0x84444885b10422 0xfe41f9858683eb) (w 0xfe62618bac8423 0x19ca0a9c153068d 0x1b3c24e42218442 0x186c3e5449d8ce2)))) (q (q (q (w 0xc3c2e387688a6f 0x1dfa29ec92d1182 0x1b435c476191fa 0x1f2e2a1859c8f6b) (w 0x1f6607582c91295 0xb023b0c761100d 0x6840f447f38592 0x202e1358acc8343)) (q (w 0x1452423c1f5153d 0x8c0f7486783ae 0xb244084875803a 0x25c03280569103) (w 0x224614287f2911b 0x22560cc82f9052d 0x2aba44cc09700ad 0xf742a0494b8aca))) (q (q (w 0x281e2a184fa8a83 0xdd41e086610389 0x183443b437386e6 0xf4455d4a9f8c1e) (w 0xf462a1892d05e6 0x2eb60b9840d0c11 0xf5261ac3db0b11 0x20621eac49d07ba)) (q (w 0x12241ea40338066 0x30d41e042118422 0x64415e43d5882e 0x3fc23b44178326) (w 0x13bc2b285128913 0xddc02d83a8893b 0x30d60dd85089033 0x1eda63dc59f09e5)))))) (q (q (q (q (q (w 0x3fc1574c958ae6 0x32962a781b2992f 0x239e3f888e71725 0x1c3210dc1f50435) (w 0x7d4184470d83ea 0x276e0fa89da8613 0xcba4cac1f51329 0x7d44cb432f83ea)) (q (w 0x2af60fa8abc932f 0x2a5a4d6c1f51359 0x7d45554a9783ea 0x207e0fa881e9557) (w 0x4a006c1f50019 0x7d400b401383ea 0x1ffe0fa87fe802f 0x2bfa3fec1f50ff9))) (q (q (w 0x7d42854aff83ea 0x31660fa8c588a17 0x3152397c1f50e5d 0x7d43ba4c5583ea) (w 0x2f7e0fa8bde8eeb 0x3112628c1f518a1 0x7d412b4c4583ea 0x31ae0fa8c6a84af)) (q (w 0x19320fac1f513a5 0x16224e9c6110176 0x32a62c1856304c6 0x2b3a657c1090d71) (w 0x1d8443e4cbf81fa 0x3437647618fde 0x1d1c47e8768998f 0xb241504cd18ea2)))) (q (q (q (w 0x7a266ac807050a 0xc7c3394cd78556 0x3400b86d0863f 0x336e2ac83a699b3) (w 0x331a66ec0170d71 0xa8a663c0170026 0x1aca66fc193031e 0x2f0a670c00d002e)) (q (w 0xce410d4bc38672 0x3396143833a99c7 0x43c0508c4f02e5 0x313e041803c8143) (w 0x3376006801319b9 0x2b1a673c37708ed 0xa8c4cb8ce50672 0x2f760d58cdf17ba))) (q (q (w 0x17825e4c3391791 0x2f244cb8abd0a9e 0x181a2f0c60f0b8e 0x27c423b4ce58672) (w 0xce45ab447781fa 0x5400586d096af 0x86c04586d099d3 0x5940b08141027e)) (q (w 0xce41844ce999d2 0x33ae2e381950c12 0x339a676cbc91579 0x1ec09c4ce78206) (w 0x33c60d58c2299df 0x2b23f9c1cd0fe5 0x59c1848cf384e2 0x59e041815f02ca))))) (q (q (q (q (w 0x15ea67ac09b0159 0x292c1d64cf7839e 0x24e608a89389497 0x33e613982790435) (w 0x33a63cb830919d1 0x21467dc1410435 0x33f6184816502c2 0x23ec0b98cf70c11)) (q (w 0x2bac08883370c1a 0x321247dc2cd0b8e 0xcb410d4c858356 0xc3c5ed432d8666) (w 0x1d343ec87c697b7 0x26c0b64cf78f92 0x58412b83090bfa 0x72404f805699ff))) (q (q (w 0x340e63485e49a03 0x3400b80130031 0x95e09f82569a0b 0x1bfa3f9c2850fe5) (w 0x1ac03d807709b2 0x13242688c629a0f 0x21dc54f88c09a13 0x4c6704a9f8b8e)) (q (w 0x33660098cd899c3 0x2eda2adc55b0b0d 0x29c410d4d0b850a 0x169c4804a718612) (w 0xbc410d4901976e 0x265c196894c9a1b 0x43c097494d861a 0x42412b4d0f80d6)))) (q (q (q (w 0x72403581f684af 0x322e1ad8c8a9a23 0x32aa12bc01504ad 0x92c0fb4cab865a) (w 0x293c5e54d13932e 0x7446744d159886 0x186c37c4ce98396 0xcb4318821a8df3)) (q (w 0x1e0e18c87828c63 0xccc19683091a05 0x340e2cf85a7058a 0x31ee460854318f5) (w 0x240268bc2230b11 0x1ac35a49499292 0x1c9639285149a33 0xf268dca4f0a25))) (q (q (w 0xcba01ec4fb0316 0x347615e81f7045a 0x3f40888a6f0f0d 0xb0c12c8a4e9a3f) (w 0x73c4808bb71176 0x348e3ce8aaa9a43 0x7fa689c29d1a25 0x266c46c41ff991e)) (q (w 0x2534442878706ea 0x1ef46428d1f1a16 0x1bc06082c2929b 0x31e40fc81fd0496) (w 0x71c0d5898903c2 0x253419a88a280df 0x265c0e3806f1096 0xa143de88a1190a))))))) (q (q (q (q (q (q (w 0x1be2d785b30b86 0x27a2001c5590005 0x271c3fb4335834e 0x1fda037c5af00de) (w 0x16bc03782cf058e 0x424087883280df 0x25362b48512859f 0x2626129825102e5)) (q (w 0x266e218843d0e61 0x107610d89c50839 0x31e64258b5b059d 0x252685c1770f0d) (w 0x2d40568029087a 0xc3404d82710396 0x31e43f24029932e 0x13043984c799096))) (q (q (w 0x349626086f89a3f 0x20ca052c1450149 0x13243984d2780d6 0x341c13881f69a53) (w 0x20ca695c1ab0e82 0x343e687812f00ee 0x2212572c06715c9 0x34ac01481b511f2)) (q (w 0x31e43de89970e82 0x1cc42a68c648053 0xa8c5ee84bf096a 0x2e9a47cc60f0356) (w 0x7243ff81f71a26 0x24542ef89970a9a 0x2e9e30785c70356 0x86a533c30f14cd)))) (q (q (q (w 0x92c0b94bdd8a9e 0x343c0778c5698f3 0x27a410d4c5789b2 0x226c0bf80289a1f) (w 0x1dc1538a871856 0x315c07e82cf01de 0xa60d58a670eca 0xa462bc8df0f0d)) (q (w 0x20cc0358ba68053 0xa445188f901de 0xa63de84d9101e 0x265c6028a831a1d) (w 0x23e60fe82010492 0x31025d3c1ab00fe 0x4e2602c833059e 0x136460280ef00ee))) (q (q (w 0x1d9401488791a16 0x1d92014c1ab14ce 0x342e49e8c0582ea 0x16bc2d980291141) (w 0x424368402980de 0x343e09284f480df 0x344e07589db054d 0x17b4695c5570a25)) (q (w 0x6ac4a988f89a5b 0x254e253898a91f3 0x13dc27a80390249 0xa62e18028824b) (w 0x27061bd81c11381 0xa9c14381a30435 0x9dc5724d2f8542 0x102c20689aa95cb))))) (q (q (q (q (w 0x16bc2e187f69a63 0x145c44240298052 0x287e2e38a1e9a67 0x13442bbc5770c11) (w 0x34d62d489df0e62 0x7842d788f50051 0x34de0a487f88053 0x2d2a69cc0df1065)) (q (w 0x1ac1aa4b4b8822 0x136447c8c2b00ee 0x15c43db4d3b8356 0x15141b084fa8f6f) (w 0x12d425f87309a7b 0x34a62688d289a7f 0x172c10d81f51299 0x16dc0144d418b3e))) (q (q (w 0x101c67c81fe8053 0x2edc480828b1176 0x3f453741ff839e 0x240603586ca9177) (w 0x1822537c10f195d 0x20ca2bdc1730af6 0x43c0374bb7827e 0x43c08486ba80df)) (q (w 0x350e2e7821a995f 0xd42282c6d90a09 0x9240ef46d9949a 0x351610081fd03bf) (w 0x3176254832118b9 0x13b26a3c3330589 0x12d43984d498876 0x35360a1815e9a97)))) (q (q (q (w 0x309a4dcc5591371 0x9dc0fb4c2786e2 0x69e03d8cab034e 0x32ae13b82710435) (w 0x7060e0837b13d5 0x212a1bdc3950a31 0x1cc252fc87914be 0xc7a5aacb55096e)) (q (w 0xce44f9431f8636 0x139c43c49f38ae6 0x35461938b7a9a9f 0x212c6a78a5f16a9) (w 0x153c4854b5590f2 0x1bc07481669a9f 0x2e820b3c07b0f2e 0x9bc5504d53949e))) (q (q (w 0x6e41bb89ea9543 0x355e02783949aab 0x2912698c5751a61 0x95412c825b12fa) (w 0x17c5424d598afa 0x180c2058ac6950b 0x254c3fa46038b8e 0x35626adc7f10fde)) (q (w 0x1bac5974d599a62 0x27a457984f28dd7 0x5bc318813f0a9e 0x13bc2ba840d0816) (w 0x9545224d5d8222 0x35742be83951abf 0xb0c1998a4e9abb 0x4446ae81d71732)))))) (q (q (q (q (q (w 0x322e1a58c8a9733 0xce44cb8d4f1579 0x159c28b4abd958e 0x357611981b29a9f) (w 0x1b1a6b0c09f0435 0x20ca0dcc1030372 0x329427b4d6383ae 0x4043c34ca589e6)) (q (w 0xd9c0d884f69acb 0x35a602885149acf 0x35ae0c781951855 0x227a6b6cab70f9d) (w 0x1f1a6b7c7e10a52 0x220a6b8c7f50a52 0x308a6b9c7d70a52 0x1e1a6bac367035a))) (q (q (w 0x3043864d7796aa 0x5b425b88e29af3 0x10b403a48e382e6 0x50c09f80870e62) (w 0x1f2a03ac16102ca 0x35ac3dc47cb8882 0x1ad26bdc5291ad7 0x35f600b800d0026)) (q (w 0x269a6a7c3811a9d 0x2b5c10d49a786c2 0x35fe3de856915af 0x28f26c0c54b0435) (w 0x15a46224a3d84ea 0x23c3984d838b16 0x36160b081650286 0x2f5a6c3c5b70fed)))) (q (q (q (w 0x9242ca4bd78ace 0x1eac10d4595929a 0xc442b68c548f57 0xcb45cf4c558612) (w 0x1c0d94b9f83d2 0x362e4f18d869b13 0x309a6c6c5c90bc9 0xcc46714c27836a)) (q (w 0x363e1ba8c3699c7 0x167c2e58b010435 0x364e08881309b23 0x2dee65e871f16f5) (w 0x247265ec42d015d 0x1c3248ec5e70a7e 0x44409b4d95865a 0xb445594d9785a2))) (q (q (w 0x2f762e58bdc9b33 0x1eaa575cd0915d5 0x1eae2f2854f065a 0x35f26cdc54d0bbd) (w 0x33826cec4c909a2 0x167c6064d9f8992 0x1b040f34da18bbe 0x1b066ac8ba083cf)) (q (w 0x13da6d1c3d70a65 0x2b22016c02f005a 0x1b02564c7e30646 0x237c55a877101fa) (w 0x11bc2e18a1912e6 0x2b22360c7fb0fde 0x614395807d1b2e 0x1fc40be851f0ee2))))) (q (q (q (q (w 0x1fd43f486c1105e 0x1fec30c87ef094e 0x16dc3e385bd0c16 0x27cc18446c19b16) (w 0x2f742f34ac98bc6 0x351a5eec3090bc6 0xdbc6524d4783a6 0x21fa6d3c0091b4b)) (q (w 0x21fe29a8acd1252 0x10541fb855d14ad 0x16dc47b87fa882b 0x60c5cc874e8abb) (w 0x1dc419187e312e6 0x2e842ab817d17ee 0x9ac3c9839d08de 0x136c6ad84a70bd2))) (q (q (w 0x1fba52bc7f50a56 0x1f1c52b8b998292 0x362c360855d0b6e 0x1b062b98a528abb) (w 0xd8421c808707d9 0x352c27343ed8a9a 0x5e441d874094af 0x361a41dc8791096)) (q (w 0x6143a04d4b8aba 0x362e69483ed1ab7 0xa5a4f2c0e913c9 0xdbc27c48f191e2) (w 0x23e04782350116 0x346068849308b5 0x124e14589af05e2 0x20ca4d7c38f0a29)))) (q (q (q (w 0x96c1bd4da980ca 0xc0a04fc0a3013e 0xa1441b4303806a 0x20de1428c8886f7) (w 0x1ba49cc2cd1271 0x186c3a4406f8222 0x248630d89208e93 0x1f2a405c5291015)) (q (w 0x133c3fe47cb8c36 0x322628d8aa48ffb 0x190a64fc523193d 0x184432646438c22) (w 0x36630880d88c9b 0x1072473c5d511cd 0x183459e441d93b6 0x29600780a49b57))) (q (q (w 0x2a125d3c2d3174d 0xb4c69d4a858a56 0x2c9e5938d2e9a77 0x2baa62ac60d18a9) (w 0x3c0504aeb87f2 0x34be2b88d308143 0x27020d3c2cd034d 0x94c04f49c18206)) (q (w 0x34c666f89ac813f 0x2fb24bcc2cd12f1 0x168c4da4bed84f6 0xdce1bb8372936b) (w 0x33a21bbc3f307e1 0x130c2f041cf839e 0xfce2d18d3487e3 0xf522f0caef0ce9)))))))))) (q (q (q (q (q (q (w 0x2b34108434b8696 0xf5609584768423 0x119a23bc30f1265 0xc3c07c82a10b52) (w 0x2861e580a081f3 0x2fb212bc0dd04ad 0xd341b946758866 0xdce19c83f2869b)) (q (w 0x1eaa0b3c11102cd 0x2b341a543f38612 0x1eae0ca8d028697 0x24ce5638c9518b1) (w 0x1da22aeca270ab9 0xb5c4a84ac78306 0x2af62618abc97db 0x1ad264ac1830ebd))) (q (q (w 0x1d42674c07100ca 0x17431b4d038306 0x149444146378836 0x10c46704d358a56) (w 0x179c2e58d8099c3 0x15726c0c3090bc6 0x12c46a84dad938e 0x6d46ac85129aa3)) (q (w 0x17a458b897501fa 0x1a1c6a84d5989de 0xb12343c323119a 0x12dc68f48cd8b46) (w 0x35466d68d869a3f 0x15f25e1cbc31b01 0x34041dc85170806 0x34061c481d100ae)))) (q (q (q (w 0x7fc669c40719a5 0x1d920ffcbcb1886 0x361e3ec8d818306 0x203c43c8dad1aa2) (w 0x37c6b14daf9b5a 0x265c69882c11586 0x229c07e888518da 0xb2414287bd08ea)) (q (w 0xa7c0d788469ac7 0x265a423c28514f2 0x1e744238a7998da 0x1ef430d82c9106e) (w 0x36bc6d6880f1aa2 0xcb45498630908f 0x29944a18d388c63 0x2a4e16481111566))) (q (q (w 0x2a4c69cc1750f0d 0x354440787d90eca 0x75c1a94daf9b5a 0x34c416085ab01be) (w 0x20dc277879d136a 0x262c4d888850e3a 0x226c14287bd1ac6 0x203c16488a3108e)) (q (w 0x36b46d7884b1aa2 0x6bc1968ba8908f 0xa8456180df1066 0x4445548997053e) (w 0x211c25084b10f0e 0x1ef440782850592 0x211e6d688a31aa2 0x582352c6a50abd))))) (q (q (q (q (w 0xc3c6058753176e 0x92c38249b581d6 0x8bc1408cc9042a 0x20cc04b80b5015e) (w 0x25ac22180df01de 0xfb4398422f80fa 0x22140c28d4f0e82 0x36344c981b50376)) (q (w 0x2e9c3ee8323061e 0x150c42387bd1aa2 0x36046d688a3094e 0x2d5462b47059b5a) (w 0x228c38288790c36 0x1c164238dad073a 0x1eec1f68d2f0e61 0x60c1b887650a2e))) (q (q (w 0x6ec4c3888508e6 0x24444c98719036a 0x2ad40c280fd0e82 0xc8c43c8625094e) (w 0x1f7438288df0f0e 0xaa43de8d51174e 0x2ea66d688471146 0x50c0468be90019)) (q (w 0x5940b082cf02d2 0x26d6075830f136a 0x2e9c117817f0e81 0x8be4da87650f7a) (w 0x2d6c34589b107a9 0x3f416782af06ce 0x237c3c38ba9045e 0x211c1918d510e0a)))) (q (q (q (w 0x35fa117cdad1146 0xc3c28b8c6f1b06 0xdc4442876509de 0x261c23988a70306) (w 0x24444c98719036a 0x211c1918d510f7a 0x21e4253822f1096 0x11ca1eacdad1146)) (q (w 0x1c64277898714d2 0x129c4c98911036a 0xf5444d86e7110a 0x212c423832310f2) (w 0xf566d688a3045e 0x1f0c2c98569132d 0x13cc0d8836f0876 0x150c30d84ef171e))) (q (q (w 0x1b9e58c85068b27 0x1494382c1bb055a 0x164c3ee888506ea 0x1ef422e889b1a76) (w 0x228c42383231aa2 0xf546d6822f1096 0x7bc16f82208b27 0x322c1cf868f0c66)) (q (w 0x20ca110c45f06b6 0x59409f8083111a 0x1d043b280eb02c2 0x8842308a8502aa) (w 0xd1c23982f306e2 0x19ac35f8987131a 0x1c640da81b70d3a 0x3f407f871f0e2e)))))) (q (q (q (w 0x23740dc89111326 0xc8c6a88831111e 0x105442388df0f0e 0x212c2c9852b04d6) (w 0x6e66d688a3045e 0x11841a381550421 0x1afc37b86970423 0x88634286891172)) (q (w 0x14ac1d186370751 0x1afc37d821086b7 0x1abc35486ad0d3a 0x40c2388c8b06b6) (w 0x846135852b01fe 0x194c0a882df0279 0x322c1a38671017e 0x22e4110869706b2))) (q (w 0x8441578d550d16 0x9ac20a81b9095a 0x20c444785d50a56 0x237c1ea84db0646) (w 0x8bc42588470b26 0x1f7205fcdad1146 0x2fe6d680bf0052 0x13d96ce)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017640905964235219188644524998660),(1,38387564205356127059689510),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,11342110805),(22,15167725701),(25,98967322140813),(30,76171181955672715442585733),(32,1612345848115683335),(34,1491011),(38,14430150837),(52,936859236700397703),(55,87421308928054),(58,5030535290427414479969607088218232),(71,71334962240457521801437325),(79,69823804974946434722029711),(80,999912927401312391),(82,8302021208908934307984),(89,62871669684270893469147278),(95,9372085466126713790484),(103,100067639189659),(104,117661972979867),(108,1918587497101152796676),(124,1139527816062607517),(141,959367336615452819),(144,170982581846078),(146,1017930077441392789),(154,77077802650529023699435670),(158,9335137934783766241300),(164,16980582625),(165,116010960257179),(169,1441185968840482837),(179,76470793806280871677927478),(196,1720497661725778023),(197,138554573168781),(198,127008023060627),(207,9482747966750479745108),(208,6004316231097827095129925926305796),(211,6752269530585059549329),(217,810742502202318980),(223,170431214968879),(224,463918594066137095),(225,10847144907794660253702),(226,10847144912193109417990),(231,626467481580236849407107170358),(236,819750800968704134),(237,1035927981531660455),(238,1035929081043288231),(239,1035927981732978822),(243,12654682629889404993544),(250,1040433780048076967),(255,596756922297743321976731410594),(259,11807055755334629441584),(260,307041168527758110209454997532),(267,1860043276791914518),(269,102266259734690),(271,61147003104704681136571173945312116802),(276,126941195826498353548787724),(280,9445872477612233072813),(299,122056462278803),(304,1819512527466668073),(327,1139534964968611987),(328,837769598330101906),(359,1116980128896811128),(362,572010484828921894),(366,1396149423549374502),(368,1891545932383084570),(374,140752589643931),(385,108313439338637),(388,1139514621251829917),(394,1135011022027194523),(395,76169189653278907144962212),(398,210015244501051),(399,1819512527802261548),(404,17181909175),(406,860288145685758111),(407,1148522920622260386),(410,139103388934313),(413,77380661434346623051677854),(420,14430150857),(421,8276134276314787336632057165553712),(422,2150158273491089243907087965470759),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(429,3657476037802967013552518815928230494878187526),(430,1459212463857246212),(434,14295834757),(439,954875284611965060),(441,631424380963437869832120541304),(443,188022327484495),(444,130857387614409),(445,959367338091946117),(446,12027736546106405347334),(457,1035945575865450695),(458,963883583378350214),(459,1035941177416278150),(460,1035945575462789254),(461,1035945575865442438),(467,13577312605488242360361),(473,114362699792517),(480,15053020595190753755202),(482,923326993851793540),(484,932334193106534532),(486,15237506058024617959497),(487,986377388634980484),(488,93096733982835395772456980),(489,119860593524899),(502,1139523419156750481),(504,77078356066343339754250390),(505,76473782286916550269329565),(507,15237582624165011775561),(508,1148557008301383839),(509,14430150852),(522,38387564205347329960124464),(523,104465954168995),(526,77075699505508196780597405),(530,900799097895395409),(557,981902380739747986),(571,1139511872942481555),(572,56829324605287432133439569433671221335),(580,1540278906014588947),(581,1891563526716874778),(585,619038331847659695132846284983),(586,1139548704904274066),(590,140203907670182),(618,1144037465621446814),(620,12148088979),(642,4685968447862754230310),(645,123709488177287),(646,1121527164602957921),(665,37480722203628425615786028),(667,1139543211976859805),(668,207266465431607),(669,1860056472676524126),(670,9445872508948314046492),(672,1639378441399410732),(682,1135039063399170220),(685,111225344837137533896097839),(686,9335173989971278880853),(687,13503521126143398363182),(688,4685981958661636341798),(689,13503584176538181550126),(699,9408965499558397722799),(700,1144046262788341966),(701,631424986754742959875395149974),(702,1144046262788145326),(703,1144045712428351662),(714,77380144857966264375328943),(735,118211594543254),(743,1148548761762881695),(745,1144052860663316666),(752,115457101750651048077934636),(761,117111478722707),(762,8892253978219175354504),(769,1153061709319626942),(776,67),(788,1751936540138848260),(789,138550545711189),(790,1769972931565568044),(791,1787965337157812228),(792,549700692145365843257385468049),(793,1823994134176776196),(794,3318039),(796,7748447747163028619411),(797,4685909895568966598711),(798,34155733401264832295256072),(799,3547445),(800,207264250781766),(801,2656412220204165152772),(803,3350793),(804,14352044320389790793794),(806,1992383480595044417540),(807,1143996227424780340),(808,3350807),(810,3547421),(812,3350817),(813,1540300898059345942),(816,3350823),(819,3481897),(820,2695465),(821,3547433),(822,14499618272979467206722),(823,1783483730447679532),(824,14794766178158820032578),(825,1819512527466643500),(826,76473450353609064999690376),(827,14942340130748496445506),(829,3416373),(830,3449141),(832,1121496924677243028),(833,163286000001062),(835,4685981958110806728735),(838,3547447),(840,1035941177416278183),(841,3350847),(842,14295474309),(846,3547457),(847,3187015),(849,3219821),(850,12064675088394053337134),(853,3023177),(854,3514697),(856,7047484994707095077028),(857,756685010740740136),(858,900800198816596040),(859,954843394345042004),(860,1134987379439861884),(861,1143994578694602878),(863,3416405),(864,140203236188335),(865,124259109470341),(867,423386197419933718),(869,1080944183911415920),(870,963850593599782998),(872,819735405523927094),(873,3514721),(874,1035908187637710950),(875,3383655),(876,60150848751903525773131908),(877,170434436251703),(878,954875284611965093),(879,4685981958661636284457),(882,1008886589873487968),(883,1400676665629655078),(885,591805162583386717836973244550),(886,810728206269186100),(891,3481969),(892,1139543211977195727),(895,657604719426961424),(897,3449209),(898,3837386676580274069545),(902,8523251547150365327510),(903,4169450589554852831249),(904,68009752131199995640766599),(905,314470926191642825358326612016),(906,959377232421355654),(914,8523413693230765883526),(915,138548934582325),(919,8523413693780588937384),(920,1117012568181407864),(926,87421107708039),(932,1139543211977056432),(937,110510986133639),(938,132506252288133),(944,8264708851355110244382),(949,936844941103194257),(954,1040449724912943272),(955,711649014467035166),(961,7261558255355645797758816974585919),(966,12101681162682389569604),(968,99515802632276),(970,17181712591),(972,887309742778802308),(973,9445872493555621470356),(974,1116993323036344440),(975,140203907621071),(977,1148536116775346326),(979,1035946125218201747),(981,626466273170921565242172555412),(983,959366237304963204),(985,1035937876733272169),(986,9298064316948259307644),(987,9408979015306290381007),(989,1153060607526084765),(991,188026622558295),(997,1139543211977023664),(998,170430141227039),(1004,139100503318685),(1010,110513268007062),(1011,572008833883758614),(1017,824258248953741447),(1022,77078356138419626764943519),(1023,1148541615004549255),(1029,1657391190910001193),(1035,1153060609606918317),(1036,99135754523020228232028167),(1037,129757875970249),(1038,9445818463005751771311),(1039,77075810226508334890238102),(1041,959359089606967336),(1042,207266465112102),(1043,8486403092793753395252),(1044,9408663734191356371094),(1045,9445881516151260635312),(1046,122060489285782),(1047,8855473082259450224692),(1049,1116972980930379896),(1050,828762948696703111),(1051,12282404997),(1052,15839420612),(1053,9445849924424019017759),(1068,106390158108042179981795401),(1075,1040455772025577607),(1082,10920940892388331790341),(1087,69517404073944176476626992),(1088,1135008823070654518),(1096,100617462005910),(1098,1387137825308483604),(1100,59847953106111429574983815),(1107,1540287703718486089),(1108,170427993604127),(1109,855785096552554646),(1110,779213455781740692),(1111,7859263343234412232836),(1112,138548935098465),(1113,108313439240333),(1114,1148536116574019782),(1115,3383639),(1116,3383607),(1117,83021651435551),(1118,1720444884228038718),(1119,1153061708313116883),(1120,140754468946161),(1121,140754468872411),(1122,8043492071200085131404),(1123,959382729979379844),(1124,16846069908),(1125,139104396042404),(1126,1130507972356915350),(1127,140754603188460),(1128,140202162667679),(1129,3383679),(1130,6936791010669057171596),(1131,954846142989500446),(1132,210015244443679),(1133,1017921280006226052),(1134,572008835561537558),(1135,69824827285535),(1136,950367285595668612),(1137,557130448407167381323044274318),(1138,140204713124076),(1139,9334935305787561263156),(1140,1067469668241768532),(1141,14295834805),(1142,1017926229218066568),(1143,14295908533),(1144,2287666510257906286612),(1145,140754603188412),(1146,101712879058984),(1147,17114833145),(1148,1139511872942579848),(1149,9408979010355669049503),(1150,140200014946463),(1151,139104932864183),(1152,8855198343991154212976),(1153,1040455773166575782),(1154,14295834771),(1155,123709488251039),(1156,117112082899145),(1157,1153061709319864508),(1158,999917328266420359),(1159,1148536115969646727),(1160,210015244501047),(1161,4685981958109129048112),(1162,140204712927420),(1163,2629943),(1164,833251701023899676),(1165,81919253839900),(1166,5192923313018905534799126735863856),(1167,163281637924902),(1168,139104395993289),(1169,1139548156826198125),(1170,900801844728102964),(1171,202868419051582),(1172,13614192579538177417289),(1173,1116974629257904180),(1174,140754468872380),(1175,1080945831702069300),(1176,262470492037476332793191841836),(1177,633902378470293661570809184418),(1178,7933005284632488460420),(1179,14430150804),(1180,104465886945415),(1181,59848580340445931772117127),(1182,1153060609606459549),(1183,101708449873960),(1184,833251696594714652),(1185,110513268121735),(1186,101716167950390),(1187,1153060609002676412),(1188,571989053461507392895953584260),(1189,140203907670214),(1190,1085494518957334694),(1191,117111143162004),(1192,140204713124024),(1193,4685981958111478079561),(1194,21542936680),(1195,14295400595),(1196,1013428126947205270),(1197,1153060609002946768),(1198,950360688727212182),(1199,1139532766213980314),(1200,1153061707440586911),(1201,83021986971678),(1202,101166009729078),(1203,117112082866324),(1204,1720444883154165815),(1205,110510986133649),(1206,139652204838965),(1207,117112082432133),(1208,1121512867863625780),(1209,136901613240372),(1210,170432825581606),(1211,123159530176565),(1212,9150409312211016237176),(1213,9371954918370892693659),(1214,628941247698974383220349649038),(1215,1153060607123661005),(1216,124259109773476),(1217,1017933926403367090),(1218,7342533810797765787782),(1220,999895335752163478),(1221,4685981958111276752969),(1222,3449161),(1223,1153061709319880926),(1224,210560637919270),(1225,572008833883758630),(1226,1135039062660972740),(1227,1139514621721690274),(1228,31435539689723368883929156),(1229,9150598490336890331256),(1230,981901280825409620),(1231,1540300898059345990),(1232,14430150789),(1233,116560313163828),(1234,9224371956382669463709),(1235,139103389196489),(1236,139103389196452),(1237,76774980719648479999344782),(1238,76773578771606326192816276),(1239,1040455772629418119),(1241,210019539738718),(1242,626472621581158682318662246520),(1243,136901613494326),(1244,108203546837467972772749385),(1245,69825297047590),(1246,1139534965237235890),(1247,188570405363750),(1248,463918594536169479),(1249,833265998501306502),(1250,1148555905367113890),(1251,2039977),(1252,257515709381291302889053274120),(1253,1017933926738911410),(1254,117661971955765),(1255,15167168549),(1256,846777897297813668),(1257,1992383480595245744132),(1258,99136086609449551411879944),(1259,13577871053491303743536),(1260,1148555359906676799),(1261,851279847053607069),(1262,1157562001888608368),(1263,1148538315596882077),(1264,828761849185280148),(1265,16980582641),(1266,103364630290565),(1267,1121499673590669476),(1268,139103388934308),(1269,391851654179504150),(1270,16711606453),(1271,7010478906672111837326),(1272,110514073043015),(1273,9445881522747994398879),(1274,1396220891536605206),(1275,122060220833942),(1276,9408965508355497320607),(1277,138550679355445),(1278,846764151657365651),(1279,14295400581),(1280,117111948648584),(1281,1126024165952250003),(1282,63475173286816934754680979),(1283,139104395755684),(1284,7859137221553789517971),(1285,110513268007060),(1286,4868332964281059952613237246247048),(1287,98966516277300),(1288,124258908332187),(1289,76774464183775224637931536),(1290,986391683158745236),(1291,138552693194805),(1292,2039991),(1293,936828446616682629),(1294,138553498271797),(1295,1148557008301441183),(1296,594278926303840326245927731336),(1297,6494042135699504857224),(1298,936835043887792261),(1299,2039989),(1300,1121527164602957950),(1301,140754199961781),(1302,15168282788),(1303,139654889193525),(1304,9482770505096359821365),(1305,1157565308677652533),(1306,10957834394281592782856),(1307,15101190343),(1308,139654687866932),(1309,118211795779732),(1310,8892267488468435869832),(1311,1720444884228038750),(1312,1153054010859249871),(1313,136905372737720),(1314,15503769766),(1315,846771848238760081),(1316,631419243840446821342454792354),(1317,6653076051937389574655468739395592),(1318,896317493198864519),(1319,1144046262788087982),(1320,846771848775704724),(1321,130857387352239),(1322,824257697989820468),(1323,77380661411830275524624504),(1324,12349399175),(1325,828761849185075333),(1326,101167217918085),(1327,9445849971154874007624),(1328,140752589643991),(1329,69520245219352135872159912),(1330,12349259909),(1331,1139511872942538909),(1333,207264250781718),(1334,1148557008368713906),(1335,1134994527406293116),(1336,76470978332271153245298836),(1337,1153060609002479789),(1338,138552693194873),(1339,16913170553),(1340,9334903782244068114582),(1341,8855473099851636269140),(1342,8855401035659521876039),(1343,127008760733831),(1344,855771350442295391),(1345,1022420481855627428),(1346,12101573059248096878609),(1347,1022418282630906004),(1348,1067447680156934276),(1349,1139543212379513001),(1350,99135754491495030840434705),(1351,8523224525002509566087),(1352,31133049917342388060471318),(1353,9150490384702501019768),(1354,1148557009375576286),(1355,633902378470018916152197423266),(1356,1076461478293684399),(1357,132506319429833),(1358,828762948898250902),(1359,1148557008233693280),(1360,38387564200843729929641992),(1361,1040445876621869191),(1362,111225861386506744800010288),(1363,1017928977191755954),(1364,8191183131675536384150),(1365,77075810226509984157679766),(1366,138003005079700),(1367,15973802182),(1368,959382179284066437),(1369,101167351980180),(1370,572010484828921878),(1371,1080973869852729385),(1372,138004548583588),(1373,1153060608667058340),(1374,77380661434348271983411359),(1375,115461677079162465094197310),(1376,860283745827127432),(1377,846777897163571333),(1378,99136086640987943144554504),(1379,139648446742625),(1380,633902378470293661566580809885),(1381,77380661420845722727334094),(1382,1657386792460812336),(1383,1540287703248609302),(1384,1139531116677685405),(1385,968373436358566035),(1386,7859258840735571787910),(1387,9445872479810786525346),(1388,13208337187766832390185),(1389,9408839372927086542990),(1390,210021687222334),(1391,9150589481488032718968),(1392,235851553103894),(1393,1144034165945630846),(1394,6383334645262242160775),(1395,227057674731582),(1396,968387732626989206),(1397,77380661434336727245512800),(1398,9445872479811256221844),(1399,210015244607582),(1400,1396163716931960851),(1401,108312969494662),(1402,1040449725718405270),(1403,3088713),(1404,911200342696349283335164002352),(1405,8892262985418564313228),(1406,140204713058492),(1407,65894390187793823386845316),(1408,1085494518957400239),(1409,981902380337037398),(1410,176480139853886),(1411,101167217647749),(1412,227057674731575),(1413,139104060145851),(1414,571990141716267030),(1415,210022760964190),(1416,886432171444096440866301599782),(1417,9150670547930928717944),(1418,1153060609002537147),(1419,170432825581590),(1421,207262103035942),(1422,8228216247351033626654),(1423,8228216240753963761694),(1424,17114800369),(1425,9408965499558397796542),(1426,8855446076609772716231),(1427,6936804533563708219540),(1428,8523395679381877997718),(1429,1040449725516660871),(1430,1144031963700273247),(1431,8523413684433464918150),(1432,959382182505652371),(1433,138552693473310),(1434,114362699792529),(1435,77380661434356521609445582),(1436,8523395679379461947524),(1437,923341288241266833),(1438,1153061709319905485),(1439,8892267488468435869836),(1440,9445881521099196719263),(1441,139104932995256),(1442,6493970066010503446663),(1443,1144046262788169902),(1444,12101960372664677203976),(1445,12102005474083973177412),(1446,139104395993276),(1447,9150566960191495512184),(1448,140202431144134),(1449,1148554810150936802),(1450,9445849945866106568776),(1451,9408965504507206557855),(1452,140204444491960),(1453,110513268105349),(1454,756692158707171368),(1455,1139548160853377249),(1456,188031454339142),(1457,12655038453846748414014),(1458,69521167673662057521266836),(1459,17114833137),(1460,122060220809399),(1461,1540300897387995167),(1462,1860043277261791305),(1463,968375087236456583),(1464,7785431311700773118084),(1465,69521167673658758919274630),(1466,215421516141055859897210675204),(1467,101165741179015),(1468,101165741252743),(1469,38387564200847577482453033),(1470,14093884491596093464607),(1471,122060220211335),(1472,12349243527),(1473,7674638263315883761800),(1474,98967321780264),(1475,132506319233197),(1476,8855193826645483528232),(1477,38387564200847579160322110),(1478,136904700715105),(1479,15839584420),(1480,828748653166469253),(1481,15839584452),(1482,118211795796118),(1483,14295834772),(1484,1139547607002775604),(1485,1720444884026613847),(1486,69520245219352135872135336),(1487,402924898390401051614844615763555439157284),(1488,136905171460193),(1489,14295908553),(1490,227054990180374),(1491,1139521218791415970),(1493,968391031162069127),(1494,77078245372382394145038486),(1495,124808865546388),(1496,137454457340082),(1497,139104932864222),(1498,140204713017569),(1499,74959267587872811111186552),(1500,8892393620047616409775),(1501,14295908485),(1502,118211594215559),(1503,828755250236260497),(1504,16712081633),(1505,633902378470253124222132150429),(1506,12876304794493026664514),(1507,959367887847833764),(1508,9445881505701805940886),(1509,130857387352233),(1510,117111478526085),(1511,118209647952019),(1512,1441221703773904944),(1513,17181909173),(1514,139105000104161),(1515,1085494518957596873),(1516,1148544913740783817),(1517,9334881263145614286996),(1518,1153060604506030237),(1519,631422264494694302494345109649),(1520,140202162692255),(1521,82473305383045),(1522,86321730297989),(1523,65894021045722573658275973),(1525,1148541614736162970),(1526,140204713124021),(1527,15101198431),(1528,101166412382353),(1529,14295908509),(1530,24093073512),(1531,2576145827361938038853907807453232),(1532,9445881514501254660255),(1533,9445881516149314142367),(1534,923324245609709713),(1535,1144046262788145329),(1536,127007888842916),(1537,1745029),(1538,136349911810079),(1539,139104999809212),(1540,1153060607123431581),(1541,103364630331525),(1542,1062973768954380456),(1543,8707881120222623891621),(1544,17114800353),(1545,423386198426705951),(1546,210015244632119),(1547,1062973769558425768),(1548,122060220809351),(1549,1139547611097104552),(1550,9150418326558639988871),(1551,122060220833927),(1552,8744680027829260558468),(1553,15503753380),(1554,71637193663833783150116996),(1555,127001042673703),(1556,9187519004481194483847),(1557,139104396001444),(1558,8338883196601329025156),(1559,111225344864159682557190192),(1560,238052790689814),(1561,1062973769558466741),(1562,108202919607636518030991401),(1563,38387195238940657773371433),(1564,14430150813),(1565,3800421130838347161622),(1566,1720444884026638391),(1567,120410818699412),(1568,101166412382343),(1569,127006882062505),(1570,9335115446478148223133),(1571,13577312605488242302993),(1572,1135039063399170237),(1573,122060489285767),(1574,206716307120201),(1575,59243416400319521383055493),(1576,1013429776953188487),(1577,1080990362527146057),(1578,77078356138405333248000157),(1579,9150296699128104280119),(1580,9445872513896787853474),(1581,87421107634311),(1582,53332152868895),(1583,1400689310684733502),(1584,227057674674207),(1585,1008926177124515936),(1586,140754468831411),(1587,950360688592978068),(1588,130303739011220),(1589,8781690619463803961513),(1590,100617462079638),(1591,139103388999853),(1592,1085478024269406344),(1593,122060220301447),(1594,122060220833975),(1595,549710364806472495737670254724),(1596,8191151602079024464014),(1597,140754468872388),(1598,1540282755446333513),(1599,8892344050210917433480),(1600,140753663434897),(1601,103915929854108),(1602,103366375415977),(1603,1040455773166313607),(1604,111225861422538290866479152),(1605,262470492295739760873408970758),(1606,959382182505652357),(1607,963883583378350217),(1608,130857387704455),(1609,8191322743814277611670),(1610,126454307012705),(1611,1396163717401862163),(1612,12349235336),(1613,1396172513494884393),(1614,1661884893657489481),(1615,89464975227449398050234376),(1616,117110337503365),(1617,99135754595085519656919108),(1618,9335070422577039343748),(1619,175934544527408),(1620,61151911480016112704235382378603331625),(1621,837766848812695697),(1622,76774980796214072717860999),(1623,1144001726661034110),(1624,1540287703248461831),(1625,1860056472676524094),(1626,28253823080),(1627,4686017987458655248425),(1628,1035941177416278159),(1629,1396185710385881129),(1630,7637857349764979458184),(1631,1540314092601532489),(1632,1697926885419704361),(1633,1697914241036107814),(1634,810742502202318997),(1635,981897982156111924),(1636,123709957939345),(1637,17613609726801645310645872814238875652),(1638,13577312604388730732585),(1639,1441214007326769193),(1640,6678423985497584156700),(1641,1076477972109123735),(1642,8264988121267559989302),(1643,732891937652792580756763607063),(1644,981897982156128310),(1645,111225861386504545709457449),(1646,1135026966690889852),(1647,101167217795220),(1648,68010121075103512023670824),(1649,1148522919883980959),(1650,9445881514501053210783),(1651,1540278906215915527),(1652,900800199554834504),(1653,631425893375307183753488752797),(1654,77380661294707545201696918),(1655,101166412365969),(1656,127006747828393),(1657,6457121613859492298888),(1658,6494042131301458346120),(1659,9334809135724735299612),(1660,1085469776657326242),(1661,6420241645857945133211),(1662,76470978287233507569860753),(1663,42706622005485980833861485194713923729),(1664,5152326320369263705272777752772743),(1665,100066027905078),(1666,981897982155915292),(1667,99517144834064),(1668,9408848406517640323168),(1669,77380587633873822646468639),(1670,619027450555899340452879679642),(1671,8338883194402104443012),(1672,6789194548878142374023),(1673,6789217066326187851933),(1674,9372026980360896495785),(1675,111225344837124887364870181),(1676,7379458818094390083656),(1677,76775645023140105271230630),(1678,42372976196676532995588376372647837832),(1679,9150598493085333971064),(1680,76775645023117014453264534),(1681,5172628522808001532572920202690680),(1682,1139543211977072799),(1683,9150346249170507038840),(1684,9408956492908697215096),(1685,127008760971375),(1686,14094352928083975069758),(1687,8818584112558756847766),(1688,9371774752393350267028),(1689,9150657026134043983974),(1690,1080990361453142057),(1691,1121520014353989684),(1692,136350046027805),(1693,139104395632809),(1694,132504910110884),(1695,9408956494009484279928),(1696,76473819441644812828483746),(1697,77077802650506481966006431),(1698,69520023849408354581545094),(1699,8523220018653901873302),(1700,140753663434957),(1701,9334863241596990316629),(1702,986375740105851020),(1703,1085494517682479270),(1704,1139509669825011797),(1705,76775977105068577468563553),(1707,963883583378350223),(1708,6288141258174606001915842683461687),(1709,136349106503777),(1710,851279296895164548),(1711,131407143289007),(1712,6862963503626974257287),(1714,9150296695277598728215),(1715,124258304303237),(1716,1040455772025315463),(1717,16979878000),(1718,8855337967673156640840),(1719,9372026945722454581353),(1720,8855247895680609230900),(1721,8855473075661977755750),(1722,127007083274373),(1723,9445849924424019017758),(1724,69822476674255792762953875),(1725,1139500324043431977),(1726,981897982156275784),(1728,136349911810145),(1730,614080526102013751624501198968),(1731,9335169494622082629729),(1732,810742502202318983),(1733,5172640921552683329800478139547745),(1734,139104060399804),(1735,38387195238940657974698025),(1736,76473819441644813566705826),(1737,100615985463432),(1738,69822255308817260636004502),(1739,136901479882888),(1740,136901479882900),(1741,140754468946125),(1742,9408843892472384053320),(1743,77077249176143169047486504),(1744,9445872506199468245160),(1745,37480722203630075017445420),(1746,626465972009548977187404972164),(1747,626465972009548977187404972179),(1748,9150242665829321703544),(1749,140204713058509),(1750,1139547602976170069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601695,get4 s2601695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a0dcc1011aed 0x354209ecdad027a 0x36b405f880f11fa 0x265c0d7829e8423) (w 0xa141648c6d1556 0x36b43de880f0443 0x8be07e80bf1aa2 0x6e643c860f0371)) (q (w 0x1cc420e80a315b5 0x17941f581430a9e 0xc3c6c5816502c2 0x1ef424c876501d6) (w 0x51c17842df8b8e 0x86c178c331050e 0x34a43988b57132e 0x13bc5ec8c6f134e))) (q (q (w 0x171c3de851f110a 0x1e1c6c58d808663 0xd666d680bf0202 0x265c10d82f10e61) (w 0x2d5c5ec8c6f134e 0xbc62e387bd09de 0x153c140824d15b5 0x6143a085e500ea)) (q (w 0x60c3b280eb061e 0x16042e38d5106b2 0x6e4080878701fa 0x36b405f884b045e) (w 0x5dc3b24075827a 0x1e1c4078d510fb2 0x2aaa0dccdad0422 0x2a5c3ce829f035e)))) (q (q (q (w 0x36b43de82c9106e 0x2fc3078d51050a 0x36b440781b910f2 0x15341b9841c8373) (w 0x6c42f28c69054a 0x1d94167830f01d6 0x171c3de849905be 0x6ec17888848423)) (q (w 0x60c3b286c71b16 0x8be6d680bf1aa2 0x8bc126c17d0f0d 0x147c0f4422f9b5a) (w 0x191c0c2806285bf 0x7b40f4834b003e 0x1afc33386f708c2 0xac40e086850d12))) (q (q (w 0x84417888850376 0x129425187870662 0x354411784a10952 0x1f74135884b017e) (w 0x6e403a813d1b5a 0x21e43078b5480c7 0x1d66d680bf00c6 0x183c03a883b0f0d)) (q (w 0x36b405f806310f2 0x212c3de8ba680c7 0x18e0318dad1aa2 0x35446d687bd0441) (w 0x5ba03ac0fd017e 0x4fc04380a91a52 0x194038883311aa 0x1d0418780eb0262))))) (q (q (q (q (w 0x3f40c181850eca 0x21e2054c1010f0e 0x4043c380a907e2 0x1ef407e8075101e) (w 0x1d605f8d511b5a 0x1bdc3b289231999 0x14ac23a86c50306 0x85c44241b9883e)) (q (w 0x10742c48b570de6 0x3ac2f28c690a7e 0x7062e387bd061e 0x12a43c381830eca) (w 0x354420f81b90942 0x18c29580bf0b8e 0x1f7403a813d04d6 0x1ef455e40639b5a))) (q (q (w 0x1d9469c80758c1e 0x18c43c860f127a 0x2fc2e38d511b5a 0x50c0b840638052) (w 0x297c3ca8a56817f 0x291209ec8790c1e 0x18f2108c38903aa 0x97c0f342178376)) (q (w 0xdf42cb81b5133e 0x1a7c1f78d2f1a9e 0x14bc4d386e10e62 0x150c2c084fd09de) (w 0x17c20f3cb13073a 0x6ec61b84ff1322 0x40c07e81e7110a 0x1e1c253832311ba)))) (q (q (q (w 0x150c6c6880f11be 0x353c0da899283cf 0x129c27789a70e62 0x8862a18d8d0646) (w 0x22140dd868303d5 0x8c00e81e70442 0x18c0a7830f01b2 0xc8c46e81030526)) (q (w 0x8e6c3880f094e 0x13cc1b783e902c9 0x212c6c7888509de 0x35422e85430046) (w 0x36400d8765061e 0x18c08182930306 0x129c407832311ba 0x15c5db40239b0e))) (q (q (w 0x92c124897d02da 0x2bc05a80850502 0xfb4398809d085a 0x19a443a41e780fa) (w 0x212c20f852b075a 0x6143dd874103ce 0x8c44d862504d6 0x36400d8025003a)) (q (w 0x40c3c381830eca 0xc8c46e88df01fa 0x352c1498d87101e 0x1f7443c88a3094e) (w 0x8e031846f0aba 0x960118bed1a95 0x1ef420e8d2919c9 0x134419c857681b3)))))) (q (q (q (q (q (w 0x20dc4f08d2283cf 0x7ae3de82c9050a 0x702110cd8b05e1 0x107c05481b90942) (w 0x171c110884b0a56 0x203c5b3889b04d6 0x1f7403180d503d6 0x6e60118d4b004a)) (q (w 0x3614042809d1979 0xd9c0d88c4e8383 0xce404d8173059e 0x1d0403e81c1083a) (w 0xc3c3de8d8b030a 0x7ac4078c5d0f0e 0x70603180d51a96 0x6ec1ba80a913d5))) (q (q (w 0x2a40e0884a8153 0x31743c381b9110a 0x18c06a81eb101e 0x940118d4b0fba) (w 0x2d4a012c0251b02 0x21e2054c4ef0ae2 0x8e011802511ee 0x2a42012cc8b06b5)) (q (w 0xc8c5bd41b98376 0x7ae63c89aa8383 0x886273843b1a3d 0x347c274422f89da) (w 0x6ec373897485e3 0x157411780228663 0x157403a8022845f 0xbc4218873080eb)))) (q (q (q (w 0x5940d8854d0126 0x1eec1058aed0bce 0xbc63de8bdd061e 0x221455484a11315) (w 0x27841508d95132e 0x1ef416482850222 0x12b423880248697 0x263467382af0bde)) (q (w 0x1a6c45c88b711a6 0x203c19181530d2e 0x1d9406b80258696 0x1d4451841505e2) (w 0x226c135852b1a96 0x18c06a8b55045e 0x20c4447802309b6 0x342a03ac55d0fba))) (q (q (w 0x352c03a87870b8e 0x1e7453c422f8aba 0xb2414288370542 0x8bc45188df101e) (w 0x1e1c3de806301aa 0x1d66a5855d00ea 0x2dd443a8ae70cc5 0x23a117c52b11ba)) (q (w 0x1bdc344408f8a9e 0x14fc1578ccd05e3 0x2dd43a084f90846 0x6c0d88083006a) (w 0x14ac0a782931062 0x7451a88748697 0x2ec5ba84711916 0x2ac1f2809286b3))))) (q (q (q (q (w 0xd2c167813109ca 0x59422e84ef011e 0x8bc25080d5061e 0x237c3c389b51096) (w 0x53c3ec880f0646 0x226c1358d4b0526 0x18c41887dd0c36 0x8c03a860f1146)) (q (w 0xd640dc408f8aba 0x12b404788851382 0x212c2958415045e 0x237c1918787136a) (w 0x18c0a787d9101e 0x183c4518831111e 0x186c44d87dd04d6 0xa4c2ae802300ea))) (q (q (w 0x28c0ec408f9a96 0x34bc1c0840f0a2e 0x20cc05280170852 0xb3c68f896b0ea6) (w 0x2a4c2778d67134e 0x28c45e88848147 0xc8c0a9869711a6 0x9ac06a8a93101e)) (q (w 0x105401240a38fba 0x354051884b0a56 0x183c4518831111e 0x186c44d87dd04d6) (w 0x35c6a5802300ea 0x18c2ae808f0eca 0x20dc3ce8d30804b 0x1e1c46f880f0592)))) (q (q (q (w 0x228c03180d5004a 0x157401180750c1e 0x2d8c23a40239a96 0x2c9a012c4a70646) (w 0xa40114063932e 0xa62ba83948047 0x1d63ea852310e1 0x23e28d85230fb5)) (q (w 0x28e3ea852910ed 0x29655b8b891ad9 0x17c2055cd7b0f1d 0x129c4cf8825184e) (w 0x35e38088d3116e 0x54e1d783e106dd 0x24c664816912d5 0x3ac187816102ca))) (q (q (w 0x8be25b84e682d3 0x35a011c5af0045 0x303c5c7434b8646 0xe241a8435989de) (w 0xb1418c85f086b7 0x145428b85a70aae 0x267c23a837101fa 0xdce25388b711a6)) (q (w 0x267c23a80430c99 0x1c0445b84a70696 0x12740f8882a8703 0x7c62a18b8f0c1a) (w 0xb343cc894903fd 0xe7e4cb8ad683ff 0x34521d4c59f0bc5 0x146c3f843af84b2))))))) (q (q (q (q (q (q (w 0xfbe2d883d58fea 0xe7c0e386b10579 0x13dc27d81950bba 0xc3416382850356) (w 0x146c42143f1990a 0x114c502445f9092 0x329401b8b9688c3 0x13fe1b184999302)) (q (w 0x13fa28dc03708d9 0x10c4272452f89de 0x15de07289568abb 0x164e1b6851b0d85) (w 0x233a31bc5b10fc5 0x1faa31ec5c7102e 0x64416046478b62 0x183443e464d8326))) (q (q (w 0x2740b946538c36 0x2d2341c4c10cd3 0x1a1604e817307fe 0x1a262a6836909f1) (w 0x1b0a125c24b0435 0x2f2a0d6c4ef035a 0xbfc33943af875e 0x12b4245467385ee)) (q (w 0x183c26189328917 0x12dc24b468f8b8e 0x1a7e0338898892f 0x1aa6179834515f1) (w 0x2672072c0e513f9 0x1a3c45146af8862 0x7ea358c7bd0f0e 0x1f3435846bf832e)))) (q (q (q (w 0x15d428c46b1962e 0x1b1e2cf8d2c8d8b 0x11e2370c5b110f1 0x26cc2cf85a3161e) (w 0xb1223cc8b711a6 0x16c43b246e78b52 0x4c00b834e8e2f 0x1f0e1b6836907a6)) (q (w 0x11b240bc1d317b9 0xa428a48258f86 0x20c09f86b68053 0x2692415c16102ca) (w 0x1fa241dc5c908a2 0x6640004847972e 0x211e62688468003 0x2446c4510f85))) (q (q (w 0x226a000c2a9008a 0x171c56448d58b62 0x26c19c825c91bb 0x33f42b981cb04e2) (w 0x1c96008872484bb 0x269a491cbaf09e5 0xb9418949338b4a 0x18a432580da85cb)) (q (w 0x7600e80db8c22 0x3332189c9d308e9 0x177c276853f0822 0x192e04b88e28c53) (w 0xad4471c4511761 0x5bc0b9899b092a 0x1256419809709ca 0x224232832d0dcd))))) (q (q (q (q (w 0x347c21e80af07d2 0x2de404b8065092a 0x5d40bf87870e82 0x75c3ce87bd01da) (w 0x16c407880e11066 0x3482044c0ed0e2e 0x2243704495859a 0x25262d889788113)) (q (w 0x10443e1840b09c9 0x16402583ad0a32 0xd5c08a81d70262 0x364c462497988da) (w 0xe9a462c035005e 0x1ab421185570df6 0x12c4bc87410a32 0x4c40eb852b00ca))) (q (q (w 0x16c43ce88330fba 0x1c5c46289490b4a 0x11b4233845308a2 0x1dc3bb471791aa) (w 0x2acc41a81750272 0x26344bc48c5859a 0xb1418c83470d36 0x14ac3ce883303ae)) (q (w 0xdb444d87dd04d6 0x1c5c17d88c50b62 0x16a42d2845308a2 0x233238bc46708da) (w 0x23162f18bdd0666 0x14640a1840b09a5 0x27c4be816d02e6 0x23141888309065a)))) (q (q (q (w 0x1c5c37048c58f56 0x103402b47178112 0x75c28c8013119b 0xe241af806d022a) (w 0x16c43de884b0e2a 0x119c23685a508a2 0x1f0a044c7170112 0x2ec42e48abf071e)) (q (w 0xd7e0eb82c50632 0x1c561c788cd0a31 0x2a1415a864b0e55 0x234c232835706be) (w 0x313438486ad0e02 0x81a15ac7f50fee 0x331c18c832d0aa6 0x169422882c50e2a))) (q (q (w 0x1dc415a85a10b52 0x24fc096826b02ea 0x246c07687930552 0x3c437681d70046) (w 0x3134385869d01c2 0x292a103c7f70fea 0xd5c09b805900ca 0x1ab4103895d08ca)) (q (w 0x1fdc2938c4d0e12 0x3c437681d70fea 0x1254297420781c2 0x81e3fd82070fd2) (w 0x119c229836d0dd9 0x25e43f442b588da 0x20d449f85290ea6 0x114438486ad056a)))))) (q (q (q (q (q (w 0x119c42385a90b4a 0x1fd43fb82a9040e 0x29aa103c0890fde 0x3c43b888470962) (w 0x81c07e8a550222 0x2243fd87f70fea 0x112c1b8869e8113 0x139420883e10746)) (q (w 0x81e1ab839d0142 0x1afa15ac097015d 0x18fc1a3829704be 0x9c4656435f8d3a) (w 0x139428b81fb0896 0x155c27786890142 0x65c48885ed0942 0xc8c1af871f052e))) (q (q (w 0x125640781d11146 0x4ec2e48451092d 0x25c05a82e11336 0x99c32f87410c5a) (w 0x90c0e1825f04de 0x22e434c8975068e 0x125433c867b0cfa 0x226c44781e109fa)) (q (w 0x228c4078323007e 0x1b245b587871a02 0x74419182fb06be 0x228c419880f1232) (w 0x3c4076812d0b62 0xb6c0f080d501c2 0x4c403b8d26807f 0xfc23384530b62)))) (q (q (q (w 0x139201fc08905b6 0x13bc34480a10896 0x234c488806d0942 0x1a5c0cb8b79026e) (w 0x5d41a388f10f0e 0xbec62087dd04d6 0x203c41987650646 0x3b42d888a31136)) (q (w 0x4cc06a80e101e2 0x119201fc089007e 0x5cc10382e90296 0xdc45b0809702de) (w 0x5fc395413b8d3e 0x22dc356813b040f 0x313429387010e12 0x7443fa8d010fd2))) (q (q (w 0x1bb4076812d05b6 0x237c3b880e101e2 0x4ee3fd87f70fc6 0x246c09d8b79040d) (w 0x38407886ed0046 0x1fec3f188df0ee2 0x1bb209dc089007e 0x4c4099802f183a)) (q (w 0x4ec233846d08a6 0x20ca01fc089007e 0x34e43b2413b8b62 0x4ec08785b1040f) (w 0x4ee07080f101da 0x11b42d8836d1065 0x4ee09d846708a6 0x90e1f084010025))))) (q (q (q (q (w 0x1e1c34584b115c1 0x16c4451880f0d62 0x3f4044813b021e 0x300c376413b807e) (w 0x237c3b88109021e 0xfc09d87fb0fc6 0x1b843f7403f8112 0xd3c232403f807e)) (q (w 0x4ee1e9808986a6 0x10ec009800d002e 0x186c27687951186 0x86a170c03f04cf) (w 0xb8437042e99a8e 0xb8413387ee85c3 0x144098403f807e 0xe3c0498a4500ca))) (q (q (w 0x17943728c6318d2 0x30fc2d0803507d2 0x5945f9857708da 0xbec3ae80ed02c2) (w 0x22e46ac42e185e6 0xd1c08086970efe 0x28644038323161a 0x1f54135846f05c2)) (q (w 0x21f44f18877138e 0xfe01f81490fde 0x8c01f864710b9 0x8c01f88530292) (w 0x168c2e582e885c3 0x4442f385e30a9e 0x205a174c74b0e8e 0xba42f184790322)))) (q (q (q (w 0x114423342e9894e 0xd8c41c896686bf 0x114423244798a86 0xd662a18358892b) (w 0x125e39d84211085 0x1a140b6897b02e5 0x22e43e6452f8136 0x18b622885aa8aa7)) (q (w 0x152e2a5822d0b31 0x230463d85c90f85 0x192e1ba8c3a8c8f 0xf4232fc5a108c9) (w 0x16621e8c46b01aa 0x19f621786f90816 0x1a1627c8cc508d5 0x2d9c345c5b10ff5))) (q (q (w 0x166421987388d33 0x23ba358c25f04d2 0x1b2646086bf8b42 0x86a370c5b10fdd) (w 0x172c19a8cf9103a 0x191e32385430b3e 0x2fac4778bf305c9 0x1462172c91508a2)) (q (w 0x1be62ba81d5071e 0x30ca22fcc5308bd 0x2d0c4968c1b0b3e 0xd4a38ac5431182) (w 0x147c42143d387a6 0x1eda38bcd351092 0x29cc1cf44bf897e 0x26723dbc5690ea7)))))))) (q (q (q (q (q (q (q (w 0x2ca40bc5df0a9a 0x1bb240ec20b04ea 0x114c5b8483980ca 0x211e1b284670262) (w 0xd3a059c09d0165 0x211c236810f0212 0x1a941be488f86ca 0x267c280824507ea)) (q (w 0xc8c08185f1055a 0x223a122c4a70cb6 0x21d4189437d81da 0x22dc469824487eb) (w 0x1bc0b945019172 0x100c1ff84330e46 0x2aec14e846a8cb7 0x1fec0c1853c853b))) (q (q (w 0x60c3a6453d96ce 0x16c43e38c090d4b 0x60c5f9874e90eb 0x230e2d888c10b42) (w 0x1d2c0378c6d0ea5 0x24440c187510e8e 0x16ec38088d311b2 0x159c2ca48cd894e)) (q (w 0x233405587b30ea6 0xa741b1836d0f86 0x16c429e88c31812 0x24b42cf85a10b92) (w 0x2a7a29ec5431182 0x1ce22cac53d0b02 0x5fc18c865b167e 0x1dfc3588bd1068e)))) (q (q (q (w 0x1c0434e88d311b2 0x15bc29685bb0e16 0xd8c1b687c31082 0x265c14e875d0606) (w 0x16c43f78c0914e6 0x150c46085a10b92 0x165443e87d50f5a 0xa7649682f30a7a)) (q (w 0x2e1229ec5b10fe9 0x178a2b7c74d1812 0x74c46245958cbe 0x20041b185948cbf) (w 0x1d8c604853c8b2b 0x144a358c29d0306 0x2db43f4475384a2 0x1d3c46e888f0fe2))) (q (q (w 0x1fec3b8891b0f26 0x16ec38080230b62 0xdb435d48c38a52 0x167c2d0810f0d0a) (w 0x95c2ef809b02e6 0x1da43a2831117ba 0x14fc30387c50f16 0x137c1d385890aae)) (q (w 0x60c0be88c30942 0xc6438386f7030a 0x16ec385869d068e 0x177e179826b0a52) (w 0x190c337841f1a2d 0x7a4578801f0c5e 0x1d7c0dd8c9f1962 0x334412089f30636))))) (q (q (q (q (w 0x1da43a587470436 0x177c604830d060e 0x18440c2818302fa 0x1c0445b866b0d1a) (w 0xbcc385869d068e 0x16ec38386f7159a 0x20ba00fc52904d6 0x223c3f48c2f0cbe)) (q (w 0x1f8c48d83090222 0x16c43b887930e9e 0x1c1c37b802308de 0x1a7400f8bd10bd2) (w 0x9ac29485bb0e16 0xbcc0be81830ade 0x1d7a2efc6b1053a 0xa140888d470a76))) (q (q (w 0x1d2c3a38751132e 0x129c38085df1812 0x1c2c34e801f17a2 0x15bc13585290b76) (w 0x1ac4179817d0306 0x14ee47987e0803f 0x107c076888f109d 0x33343e2878b0ed2)) (q (w 0x179c2f1853f0b8e 0x1bdc29d817d0306 0x1ac400f85bb0e0e 0x14ec4798d6e8a77) (w 0x210a29dc01f053a 0x1d7c3d8878106fa 0x244420f859505d2 0x247429f8559199a)))) (q (q (q (w 0x1bdc38088d30bce 0x16ec135817d0e0e 0x21d40c184a70a52 0x7e00f86b10a76) (w 0x16ec1ba81bb1985 0x23ac4f9884110e2 0x2bac40386e1132e 0x1f543d681750efe)) (q (w 0x233c2a6829d0146 0x1b82174c01f10fa 0x7c174875d1812 0x322429f8da085d3) (w 0x15be00f86e08a77 0xc9c3bf811118d9 0x25545e88347100e 0x28c3d6856f132e))) (q (q (w 0x21dc13582e905e6 0xba600f87d5053a 0x7c17488f310f9 0x1c1c37b8c888adf) (w 0x1b9437c85bb10e2 0x39c07d839f18c6 0x14fc2a7854d0b92 0x179c2f183a90f36)) (q (w 0x4444d640fb8f5a 0x33521cfc0f30592 0x3ec3f743a981e6 0x15bc17480a30b62) (w 0x1f5414e887704d6 0x10cc05a401f803e 0x1acc04380650026 0x27940b280e50286)))))) (q (q (q (q (q (w 0x127a051c0ed02c2 0x1efc42340fb978a 0xba6032812e853b 0x282429780831071) (w 0x4441998275167e 0x1e4c3b887e319fa 0x1fa224fc74f0e56 0x15be3b88793111e)) (q (w 0x222a2cacaef112d 0x26c40e45df9016 0x190e13a8bb88c0f 0x12661b188eb0931) (w 0x27541d1805d06b9 0x80c299435d883e 0xd741ba8ca90ac6 0x192433686a10dd2))) (q (q (w 0x184420f821f0a6a 0x1c1c37b87090d5a 0x3b423642038b76 0x1266277849886bb) (w 0x13ea29ac0a51ae6 0x7bc1ab853f032e 0x9b402f8a8d0b12 0xa76076829c84db)) (q (w 0x1da427dc36306b9 0x65c5c74649909e 0x3b43218cfc8cbf 0x1f143c587451112) (w 0x1fa2321c5430ed2 0x43c35a466f8b62 0xdf43b1468582e6 0x2382350c7850f72)))) (q (q (q (w 0xd8c1b28ba311d6 0x1e6e5ab8a708d63 0xc3c1ac88a70fad 0x1c0445b82750146) (w 0x26c44787cf0b76 0x1d343c780ed19fa 0x1ca40be876f0306 0x1c446347bf830a)) (q (w 0x9243e18a0d08d6 0x29240f384c903aa 0xdd43eb84ef16ae 0x18942e3864106e2) (w 0x82c10a809b0f7e 0x3b44478cfd0f9e 0x1e3c3a6876f0e52 0x16ec26d801f0b72))) (q (q (w 0x1efe0c2818302fa 0x6207dcc7d01f5 0xdb405c837303ae 0xd2c27983810ea2) (w 0x1c043b4875f09de 0x75c1b9481d86ea 0x13cc05c877315e6 0x13bc5c783810696)) (q (w 0x2e6380878b0f02 0x33f429782510a2d 0x1d1444485910b1a 0x3b430686430f8a) (w 0xe0613a852e86e7 0x1ec439d83f3065a 0xc44187835905b6 0x127a1acc5430bca))))) (q (q (q (q (w 0x196c44a8197054a 0xd0c1a083130452 0x17843e1836d0632 0x176423585ef1222) (w 0xd642d085a30b92 0x3f409780b906e6 0x17440e80ed08ea 0xeb41b8837500b2)) (q (w 0xf7c1ec88190746 0x138407d83bd07ba 0x16e4011846f0baa 0x22dc385863f0e06) (w 0x5f438486d30d5a 0x1efc30881850306 0x7c30685950a86 0x16ec38088d309b6))) (q (q (w 0x1d7c32f81ee8173 0x98423983750742 0x1c2c3358769063a 0x1c044698595116e) (w 0x30f41a642298b76 0x1e0467e82410abe 0x65c5c787b1092e 0xc7413081ed03de)) (q (w 0x19ac1ba83a10c86 0x234c2ca85430e16 0x104c20885bb0e02 0x11cc07686ef0832) (w 0x104c20c86770452 0x60c0be88b70172 0x150c3df8611030a 0x136c00f860d0b2a)))) (q (q (q (w 0x2e62dd870111a6 0x1741a1819b03dd 0x1da440e85ef0bc2 0x5f4469870b0cd6) (w 0x229c23983bf0306 0x66e2dd8701116e 0x1d1421f843315c5 0x1f6441342298c86)) (q (w 0x7a40cb8b8f1012 0x22543788661038a 0xc941a183f50abe 0x17bc2f589110bc2) (w 0x1c2c31f866b0336 0xefc2a1817d11a6 0x11cc23a8043114e 0x8a42dd8701116e))) (q (q (w 0x22dc05c8487114e 0x60c0be85bb0e02 0x7c30687bf030a 0x33a4297404389b6) (w 0x9d40888a09065a 0x3b467e88010416 0x1e843bc87330a02 0x11bc021884f0eae)) (q (w 0x60c0be85bb0e02 0x136c00f860d030a 0x1b433a80128087 0xd540d987211212) (w 0x3cc07880ed0b4a 0x281c23c849509e6 0x150c0218363120a 0x1b2a021c1850306))))))) (q (q (q (q (q (q (w 0x33fc506813f00e2 0x3f40f381d50492 0x220c23a84ef1492 0x26c320837114fa) (w 0x3b467e820b042a 0x1ee43c2873f0b8e 0x10c31286a10ec6 0x136c00f85b908de)) (q (w 0x5f42dd8701116e 0xcaa021c1850306 0x1504102822319ae 0x1ba437886a30d26) (w 0x91c23a88a70ac6 0x1aa407d8347077e 0x30bc2708ccd07ba 0x5f401185d5083e))) (q (q (w 0x2e613586110306 0x19ba07dc6b10ead 0x14fc0cdc5e5061e 0x1bdc40580b9199a) (w 0x22dc38486d30e0e 0x1c2c34e866b0e02 0x367434241c58b76 0x66c2ee854d01ca)) (q (w 0xce40e28411144a 0x1de43998cfd0136 0x2e40c2817d0f42 0x160431285e90b8e) (w 0x1bdc40585b909b6 0x22dc38486d30e0e 0x1c2c34e866b0e02 0x3b45cb80ed0b76)))) (q (q (q (w 0x171c05c818301f6 0x16e42c086250bd2 0x10c40584db003e 0x1b4c38386f70f7e) (w 0x19ac38088b70e12 0x10e2dd870b0d3a 0xdd41d183571245 0x1da441d80ed0452)) (q (w 0x18342a18b2d0c92 0x2e625384a108de 0x146430481b513e9 0x11c41ba875f09de) (w 0x27e41d1875106e2 0x3334101855707b6 0x1d343a38763074e 0x1c24356870b0d1a))) (q (q (w 0x12842dd87070dee 0x66e25184a5094e 0x2d5c0b98cbf0fad 0x1ca467e809b0672) (w 0x3b42e3878f0ede 0x5cc65f8882838b 0x33f404d833916ae 0x171c3dc87850e7e)) (q (w 0xd1c2ab89d88407 0x80c13583a70d52 0x17540cd80ed038a 0x22dc385869d0046) (w 0x128438386f70e02 0x137c05c86250b8e 0x5f40c181850086 0x16e42dd87090d5a))))) (q (q (q (q (w 0x30320cdc4db003e 0x82c2f2830f19d6 0x333467e85570a7e 0x1e843bc8733074e) (w 0x3b435887cf1092 0x18942e3819b01f6 0x136c00f85b90172 0x1c1c37b87090d5a)) (q (w 0x6140c1817d0b76 0x10e02184df0942 0x60c3af881b0ead 0x10c35285230a5a) (w 0x16c467b40b98a86 0x28a07dc14f11be 0x26c13a8c0d061e 0x6143948cfd0416))) (q (q (w 0x2ac3f080fb0ede 0x13bc26d801f0c1a 0x2e40768b970f66 0x35f2051c0430a86) (w 0x165c18784331b1a 0x82c13a8569181a 0x6143bc873319fa 0xda4051852d02fa)) (q (w 0x2e5c3d984ef09e6 0x2ac2a180b901da 0x23c29a40a38086 0x33f2021c0430146) (w 0x16ea047c0ed0ed6 0xa743a340a38a72 0x2002055c7790eda 0x2e63cb875106fa)))) (q (q (q (w 0x1ccc3ab80ed177d 0x2e416681110fca 0x1ccc04787568173 0x4445df408f8f42) (w 0x3ee3a887210e8e 0x2f6a0cdc167177d 0x1d8c3fa81c585a6 0x1ec16988f88407)) (q (w 0x1fea102c7210e9e 0x1cac413825d0696 0x8140e287930ee2 0x6142d8891b0c82) (w 0x10c011818302fa 0x1cea114c39d0b76 0x66c39642478336 0x73400c419b8ee6))) (q (q (w 0x3ec0d380f101c2 0x1d2c4a087470e42 0x14ba0d3c1e10ea2 0x59c28b827104b2) (w 0x73c12e807b19fa 0x1e5c3b988090e5a 0x91c3c0416781da 0xdd40b382cd1886)) (q (w 0x69c076864106e2 0x8a40c1817d030a 0x16ec02184db08de 0xd8c03f83ba82cf) (w 0x9145b38648834f 0x234c0b381830b02 0x1c2c3468701116e 0x10b468241cf8b76)))))) (q (q (q (q (q (w 0xd8c0d38439092a 0x1a7a114c7570e42 0x95c1e4810f0392 0x2b41ff83fd0106) (w 0x33f404d8271141a 0x1e84047873300f6 0x61411480ed172e 0x60c0e7817d0156)) (q (w 0x1c0445b804309b6 0x2aa047c1670b76 0x5f40c181850172 0x1c0445b8167011e) (w 0x1d1a047c0430b76 0x1dc40c182d301f2 0x2e616980f88157 0x18432284890009))) (q (q (w 0x32c41d183ab0042 0x1fc2002c61106ea 0x7143c9872b04ba 0x22dc3568005040a) (w 0x246c2dd87010e12 0x16c40558183030a 0x12a402181e10046 0x2b1a010c08f09be)) (q (w 0x16c43fd82d301f2 0x23c25380430042 0x1dc447d87fa8043 0x246c07d80f90336) (w 0x16c449f8183030a 0x10c0f080230042 0x23c25484a70942 0x1e4c1be874e8043)))) (q (q (q (w 0x1d5a030ca0b05a6 0x246c03087e90172 0x8c2d880ab0306 0x8404784a90086) (w 0x1863068bc28043 0xeda047c5b10fe1 0x1fc482836306b6 0x2ae600818f035a)) (q (w 0xb4c26c890111f1 0x136468c88f88173 0x2e605c852705a6 0x10c11484fb0cdd) (w 0x6140c1808f0a42 0x3ee0218d3b0042 0x15a463583710c75 0x1d3c2538c45042a))) (q (q (w 0x13bc19a85b10ff6 0x10c0f885431ad6 0x3ec31b81830b02 0x59e02180fb1516) (w 0xe6c00989331211 0x69c24a83b707fa 0x1d8a0cdc36300fe 0x117a0d3c7570a4e)) (q (w 0x149c2b741c58336 0x69c07685b10406 0x60c0d680ab0172 0x840b381c502fa) (w 0x13ca05cc46f0086 0x13bc0d68d6b03fe 0x14843f441678a86 0x59c07d41a78fe2))))) (q (q (q (q (w 0x2e4021846f0b02 0x63c0ca898081f7 0xd8c1f883ee82cf 0x2e4010804308be) (w 0xcbc1d7402181f6 0x2ac1ca80111272 0x310c2778407066a 0x2e407d80211796)) (q (w 0x194a010c46f0086 0x1f5403a8807196e 0x10e0108871003e 0x1f0c21d83d1198d) (w 0x97c250867d09d2 0x18fc4698bd11222 0x16ec38587010d3a 0x172430d85e705e6))) (q (q (w 0x18dc2a18b5f0b42 0x16845d187b30d32 0x1b24021854316be 0x1b82021c0430c36) (w 0x1eb41cf40b98042 0x1dfc010801f0c1a 0x194c2dd870118c2 0x3ee05c8021003e)) (q (w 0x3ea0e7c6330ce5 0x99c021802100ea 0x1d61ba8ad88087 0x1d843ec81750eb9) (w 0x1b5c0108075100e 0x2e414985bb0e02 0x1f5442086250bd2 0x2940108871003e)))) (q (q (q (w 0xf3203ac5b90086 0x171c31440fb8ab2 0x2e6c10e8da283e3 0xfdc29d8c89074e) (w 0x9ac0f8868b0ab2 0x1c0446985d50a7a 0x2e142dd87070dee 0x7c6052866f0c22)) (q (w 0x1d20ffc9b90fc1 0x1f0a0f8c04303e2 0x23bc23684510f2a 0x7c603a81f101e6) (w 0x7fe36b81ff0fb5 0xd5c27985a508c9 0x80e66683a30a7e 0x80c2088bef114d))) (q (q (w 0x1c0445b8375113e 0x1c1c37b87090d5a 0x3c447042038b76 0x3cc1648ab2840b) (w 0x318440687850a7a 0x1c040ff82031982 0x8a605285bb0c1e 0x2ec05e8157030d)) (q (w 0x89411381050936 0x14cc32886590d9e 0xf5c0de83c10ce2 0x2e942848b9b074e) (w 0xfdc2ac8c89188e 0x3184660822904d6 0x7fc2ef86110406 0x195436b88d30dee))))))))) (q (q (q (q (q (q (q (q (w 0x16ec38587010e0e 0x8401185d506ea 0x7ba05ec60f014a 0x1af41118427014e) (w 0xf5c1bb866d0a66 0x1bdc5cd8c89074e 0x1c1c33588b711a6 0x9ac2dd870b0e02)) (q (w 0x2124422884f0ab2 0x183c05e87cf102a 0x29401085d503e2 0x23c053c0750086) (w 0xc3c3888160811f 0x2bc05a80950502 0x1cec04c80650862 0x31bc3e18a850f5e))) (q (q (w 0x11441ab836906da 0x3cc477846d0b4a 0x220c3d887d7011e 0x210c2dd87090d5a) (w 0x10c0528075014e 0x8447586e08087 0x11444ef40758086 0x29e2d8864e811f)) (q (w 0x15343448d5d0bc9 0x31441da83830026 0xd9447586ed00da 0x16942d08363092a) (w 0x1d42d88ba308a6 0x12c458440438086 0x35ac3238bd480eb 0xb9441240bd8b02)))) (q (q (q (w 0x2ed42a7860f0f2a 0x3c4009813a820b 0x4143ca82e501c2 0x2ed42a7854d0c1e) (w 0x2e941558508820b 0x186c05e413b8dae 0x2f40cd8840817b 0x34420abc1c50a42)) (q (w 0xdb430486e5049e 0x79c631846b0992 0x26e443e41bd8672 0x1b5c0ba877f037a) (w 0x168c2d485bb0e02 0x3e415180630eba 0x210443b8a870d12 0x34ec0d580f305a6))) (q (q (w 0x1eb43f784d90336 0x8402181570b62 0xb4c633406388de 0x1fec07cc4670356) (w 0xb4c09941bd8c9e 0x3f44dc87f5125e 0x249407c41c5959e 0x1b5c0e240f98fd2)) (q (w 0x3e42dd8701116e 0x8c0cd8105037a 0x11bc01081570b62 0x18e0218063017a) (w 0x23bc16985a9178d 0x10c2d887f10356 0x2ee44cb404380c6 0x177460b40638bba))))) (q (q (q (q (w 0x55e27882a481f3 0x1e34056419b8bca 0x265c031809b0822 0x18c35f85e480c7) (w 0x1eb412f82690e72 0x1740e740638faa 0x7a40f78347036e 0xd5c181881900c6)) (q (w 0x13cc3bf8c97032e 0x2dac1918c6f09ea 0x10c27786530a86 0x2e400f88731042) (w 0x1c2c335868d0d3a 0x1c243568701116e 0x843ea852d0b76 0x43c0b64063829e))) (q (q (w 0x6c4229814b06a6 0x318c3e1868908d6 0x79c5ab809f0992 0x11bc18389970672) (w 0x8405c87ad09de 0x350a0dec0430b8e 0x16142ab8d0916ae 0x179429f854d0a9e)) (q (w 0x171c3e6877f037a 0x18c43b862504d6 0x7c3d680430b72 0x1c1c37b870b0d1a) (w 0x21043ea852d0b76 0xd4a031c14f0042 0x16ac5018a9d022a 0xa1416485d9132e)))) (q (q (q (w 0x13bc40383a9106e 0x75437241bd8f5a 0x29c40d886c701ca 0x31bc27a85e50efe) (w 0x194c2a18b6b0646 0x10c0de87ad09de 0x716010875d061e 0x1f343bf8d090f35)) (q (w 0x171c2f2854d0a9e 0x1d7418781c50c4a 0x1a343d685b900c6 0x1c0446988b70e16) (w 0x6f43ea852d0b76 0x10c00f88410172 0x7e05c80f30042 0x136447c806b0dc9))) (q (q (w 0x7c0d680b905a6 0x13e200fc0430042 0x41401f406386da 0x265a010c0430042) (w 0x1e5a01fc34f0df2 0x1f1413582c917a2 0xfc3c787b919be 0x1c2c34e819b05e6)) (q (w 0x1f0c5ea80a50b76 0x16a4229845106da 0x23bc082846d0b42 0x18a01fc4ef01e6) (w 0xfc01040638362 0x7a01fc01f0086 0x7444d7401f8042 0x114c22883530f86)))))) (q (q (q (q (q (w 0x6b4277846708da 0x7c16980f319be 0x126200fc043007e 0x7e00f80430156) (w 0x860c181850e41 0xfe3f083230f91 0x16940178a7f0f5d 0x288c0fb404391de)) (q (w 0x20c0d48d1304e2 0x296169807b0016 0x17c2055c44f08f9 0xb0c64983190942) (w 0x41630d84e28173 0xfea0cdc567155d 0x5f43c441bd8f86 0x5d43c441c58b6a))) (q (q (w 0x26220e8c767039f 0x15415981d901fa 0x13bc2888513036a 0x24442f684a10aae) (w 0x1fc434b88b911a6 0xc8c1358913068e 0x184c30e87fb0fea 0x5d43b881830fde)) (q (w 0x1fe43e389730602 0xb5c16882d90e9e 0x7de0db8cca83e3 0x17c412c825b1501) (w 0x29142898557149e 0x2c5c4ba80fd036a 0x221c2778613114a 0x16042da887b0f12)))) (q (q (q (w 0x1a5c45c8c9b11a6 0x7c4393826b068e 0x16d40ba876683ff 0x22720ffc1f103fe) (w 0x7fc2da887b0c3a 0x16d43ef41ff83e2 0x7fe0f882d903fe 0x80e0f88c111439)) (q (w 0x816236820508c9 0x28ba111c4c10ab9 0x7c40ff83230406 0x7fe0f882d113f6) (w 0x742101c52b185d 0xe5a0e8c1f10b6a 0x89623f8481099a 0x144c288805503b1))) (q (q (w 0x8a63078b36844f 0x1fb2122c2590679 0x1ada123c7eb0046 0x11f212ec01f0046) (w 0xd4a130c4b906fe 0xc404942758766 0x2672018c16302c2 0x135a14ecb030046)) (q (w 0xace2418481091a 0x2282172c51d1945 0x171c31243038b6a 0x1fa2189c5e70bca) (w 0x127218ec72b00fa 0x1192192c94b00aa 0xd4c23e432b8f86 0x8c401433d86a2))))) (q (q (q (q (w 0x108c1364341900a 0x45452c82c084db 0x67e2da819e8697 0x214a1a6c2fd068d) (w 0x14521aac023003e 0x331a1acc191032a 0x91a1adc4cb098a 0x1bb21b9c7ed003e)) (q (w 0x4451383778b6a 0x1f041c1c0150016 0x542ac86cb13c6 0x1f021cdc0110016) (w 0xe8e47b83a18b6a 0x2c00a82d70dda 0x83418b43a98022 0xc5e10c818f0326))) (q (q (w 0xea44a887c106ee 0x44005801506ef 0x1cbc1cd86d48753 0x2c00a82d905a2) (w 0x1f142e181950022 0x48464d439b8752 0x1cbc36886d50646 0x170c16c82d10d66)) (q (w 0x440058015032a 0x541bb87c50736 0xa0a090c0110016 0x8340fc8d4500f6) (w 0x84c0c8818f0022 0x1b44168896483f3 0x464008800b002a 0x4400580150da2)))) (q (q (q (w 0x6446a98a44841b 0xbc41d342838426 0xa0c36a85591936 0x440058015083e) (w 0x1ee429587c50646 0xa0c0a487ac8507 0x2c16c86b3041a 0x170c4f180150022)) (q (w 0x1ad41d483830f82 0x4400580150242 0x1934037833e8243 0x5436882d1082e) (w 0x86410980110016 0xc5c011879080df 0x440c982d70546 0x48609087a9031e))) (q (q (w 0x63c27a85430741 0x1ef409086ed032a 0x64e00a800b0022 0xaa427e82d903f1) (w 0x64c3de85e900de 0x1acc62f8c9a83f3 0x17a4037832303f2 0x1ee400a800b0022)) (q (w 0x1aea037c7bd0326 0x484376806f0746 0x4400580150f7a 0x291447b8d1a80df) (w 0x1bc3d885b50f82 0x1ef409086ed0326 0x5410981950322 0x1c92037c0110016))))))) (q (q (q (q (q (q (w 0x1f02090c1950322 0x54008825d0b5a 0x1e4a0c9c06f0016 0x1b3435b85b1009a) (w 0x7e6008800b002a 0x4d2106c54d09f1 0x4d60b98409081a 0x1bc0c985af03f1)) (q (w 0x64e1fe839680df 0x6560ca818f1459 0x29142898c11149d 0x84e089895883f3) (w 0x20ca10cc06f0679 0x16cc35b425d8b5a 0x2444618871e8507 0x120407e81190da2))) (q (q (w 0x86425084bb0d76 0x866037835306a2 0x1bc1a983510901 0x864631817d12c6) (w 0x1bc1e283c9079e 0x351c184421988de 0x1212178cc650bce 0xa0c35c4317899e)) (q (w 0x144412a857c8507 0x1bc044433f8a2a 0x22414e82828113 0xf241e283cf0432) (w 0x8cc528408980de 0x2821bbcc6909f2 0x12e460c43838982 0xe862d988a08737)))) (q (q (q (w 0x173431643a38046 0xeae1d1885c8753 0x1b321d7c60f09cd 0x1fca1dac0df01de) (w 0x45436643bd822a 0x19436643bf8216 0xe2c0cd43c180e2 0xf2651c88a28337)) (q (w 0x146a1e6ca310b79 0xd8c47043d18076 0x2dc20180ac87af 0xf762a284f287b3) (w 0x259a1efc5b513b9 0x41a1ebc84f07ae 0x2ec283804106ea 0x9ac16f4041852e))) (q (q (w 0x10406a83d68177 0x1f840dd8293052e 0x1da407681648083 0xc7c31a804105f6) (w 0x1b5c15682b11152 0x1994331867b1172 0x227c135851f03d2 0x1063f081bb112e)) (q (w 0x10406ac58107bd 0x41e263882c8083 0x34bc59787c3191e 0xb7e1b184ef14fe) (w 0xb4469780d50af9 0x5f43c58caf1742 0x8d42de80411112 0x6cc105821d0466))))) (q (q (q (q (w 0xb444098293032e 0x21f2020c3d10b86 0x10651780410292 0x228a06ac26b0699) (w 0x271c45140418082 0xdc23440418082 0xf2211ac44f0076 0x2292020c8610082)) (q (w 0x29c020434d8b5a 0x1444205847c814f 0x101c20584828793 0x2184053893687af) (w 0xf7e6b48b2e814f 0xfbe06080c902b9 0xd321f8c4531661 0x2184053886f003e))) (q (q (w 0xc540b240418082 0x12cc41640a782be 0xd360768768862b 0x4ca1f9c36d189d) (w 0x39c23343f585a2 0x13bc514440388a6 0x106603c83ba8827 0x6ca211c4bd18ed)) (q (w 0x2d6443d4427915a 0x26fc23d442d92a2 0x40425887df0376 0x5fc3b3443986ea) (w 0x119c01788ae887f 0x11c61ae8b810272 0xdcc239c5ad0ff1 0x11d60c2831c86e7)))) (q (q (q (w 0x11e657f837f0019 0x240c376828f03e9 0x13bc6ba8c87066a 0x9d20facd7107aa) (w 0xf242008051019a 0x13bc522833f07ae 0x16043c983851742 0x147c47a42758fee)) (q (w 0x18643f782750fe2 0x1fdc2e185bd11ee 0x7d62c0824703ea 0x170a13ac36908d9) (w 0x1c7c3468cbb11ea 0x1fd42dc8323117a 0x16f430987fb0c3a 0xa3c50c87e2851f))) (q (q (w 0x1a746538164851f 0x2444040871f010e 0x2ce406e84a10262 0x29a040c3230432) (w 0x236046836b06ee 0xc54663808101d2 0x1f1c13584ef0f26 0xc561e38be68103)) (q (w 0xd427a8c4902c9 0x86418a899515e6 0x204089810d0252 0x30a43978b2f0716) (w 0x184c3fd861d0fea 0x25cc50c84ef138e 0xa3c3f885c303e2 0x89a040c5bd0c32)))))) (q (q (q (q (q (w 0x13d420385550416 0x26541b38af3072a 0x2427783df00a6 0xfba046c4ef011a) (w 0x13d41f3818b1892 0x1bb406484271846 0xf7c0948053011a 0x286427789c70c3a)) (q (w 0xa3c3f885c303e2 0x23604085bd0c32 0x2cbc1d88a370729 0x100419f40c994fe) (w 0x8441c482270772 0x3b406e836f0dda 0x18744ca80c90262 0x286427789c70c26))) (q (q (w 0xa3c3f885c303e2 0x23404085bd0c32 0x15410581f88193 0xd841f38395181a) (w 0x2e4a094c3c309de 0xf0c19f8129184a 0x16f4309861d0192 0xa3c3f884ef138e)) (q (w 0xb409840818102 0x7c4046808101d2 0xa3c3f884ef0b86 0x4c2016c5bd0c32) (w 0x434376408181d2 0x14c376408d822e 0x3262d2845307be 0x3241ef896719a5)))) (q (q (q (w 0x29540468ba109de 0x3264e3802d0fde 0xd941ca412992de 0x113c1ef850d080e) (w 0x1fbc50c81290b4a 0x32400389c7005a 0x4a647b87f88193 0x1cbc2d281130901)) (q (w 0x128400141f1870a 0x1fc410c81bb121a 0x1f1c06e80e90646 0x44c4b587e303e2) (w 0x1d3c6cb872b138e 0x1fec0c18475030a 0x278c09487f503ea 0x1fe43f4845d048e))) (q (q (w 0x1fe45cc817d0ee2 0x1dc41be8a0e8007 0x1fbc3f5879302fa 0xe00187e9005a) (w 0x7c60f085b911e9 0x1fec4a989e30fe9 0x7d600187f90252 0x1fd4295826b17ed)) (q (w 0x155c30b89730646 0x7d43f88ba10b7a 0x1fec25380030f8e 0x7c42e187f90252) (w 0x44c5f841f18b86 0x6143b8872b05b2 0x7d60f887ed02fa 0x2ce4091811d0679))))) (q (q (q (q (w 0x20bc20f83a6823b 0x48e3f885250fea 0x13bc08e80f91815 0x1b4c27084a10b7a) (w 0x44c5c683a70df6 0x1fe43c9817d0ee2 0x14ac50781f10fda 0x1f1c3fa8003083e)) (q (w 0x13742f840f983ea 0x234c50c87e30646 0x4a43fd83a70de6 0x1f1c001841f0a56) (w 0x1fd407c8b8d03ea 0x25ca07cc7f913c6 0x44c2418371186a 0x14940f887ed0b82))) (q (q (w 0x7d43e380f90fe2 0x12840e041f98006 0x1b5c3b8897303f2 0x20bc09186f302fa) (w 0x1f1c2e089e30fea 0x1fc43fc800303ea 0x7e609487fb01f2 0x6d43f189731925)) (q (w 0x120c1b88509186a 0x1dc40898a3f0942 0x1bcc36b88d316fa 0x185c3fa882f0246) (w 0x1fe40f887ed03f2 0x1fc429281290ff6 0xc0fa87c701f2 0xc69b87ee8007)))) (q (q (q (w 0x144c02a89c28007 0x5040ae40f98a22 0x11fc24785aa8247 0x119c062c0c1018a) (w 0x2e4a094c4ef089e 0x331c3e1815d8a8a 0x6b437681290336 0x13bc3e387f5190e)) (q (w 0x1fa40d3852d0a4e 0x239c23941a78692 0x15f410a829083e3 0xd6c28c8bab0b56) (w 0x2ef460c8391091e 0x1bb20fac3c7089e 0x113c09481f51776 0x7d6227832b09de))) (q (q (w 0x7d42df8bbb0119 0x1f0c0f841f5889e 0x66c2c084fd0252 0x7d464381ad0dda) (w 0x1f0c23441ad89de 0x7c622780e10252 0x2340f88b2b079d 0x113c3c9836d0f86)) (q (w 0x7d40cd81ad040a 0x6b61ad847e8337 0x69c63a8cb70fc5 0x1fec3e3819b0fe2) (w 0xda41b6808d035a 0x5dc48d41ad889e 0x1fbc3b8845d08ce 0x113c0d684b3098e)))))))) (q (q (q (q (q (w 0x312c1cb41ad8f86 0x2342df41f196a2 0x6b61b6844f035a 0x2f43a781830fdd) (w 0x2f60d684731872 0x10041fe88bf1169 0x7d6089882c835b 0xa0fcc5471725)) (q (w 0x162c2f142118b66 0x133466342478bca 0xe146af428f898e 0x8a218ac5790afa) (w 0x1e45b842298976 0x15ac2658a94867b 0xd6e03282b4867f 0x2ac204ac2390129))) (q (q (w 0xbc51d423981e2 0x24da093c08d024e 0x120402586ed01c2 0x49e093844f0472) (w 0xcaa046c9a10119 0x113c23f85bf098a 0x5dc3b84365811a 0x1d3c259828f0fde)) (q (w 0x11943e183691872 0x2f44174177889e 0x66c3f881a70a06 0x5dc241837117ea) (w 0x69c046844f08ca 0x113c2df83650ff6 0x3b409840bd811a 0x66e48d813082ef)))) (q (q (q (w 0x66a0d3c9c70f8d 0xb43f7818308ba 0x49c04680bd0fee 0x27dc0608350811b) (w 0x263a055c0ab183e 0x171c3028c5904b2 0x2eec0558936817b 0xd7404840ab889e)) (q (w 0xc8c2b040919166 0x66e12c857c824f 0xdba147c4ef0669 0x1f7a19ac03507d2) (w 0x42c35b436585b2 0x8b41254377822a 0x14b42dd422d85c6 0x217c49088528497))) (q (q (w 0x1d9a1cbc85b107a 0xe5c00f884d09f6 0x101459143978b5e 0xe2443343b1872a) (w 0x359c2f986b8879f 0x22821eac4ef079e 0x13d411d89e70b5e 0xf5442f84ef035e)) (q (w 0x86c22c898287df 0x15545eb8b0119ba 0x66c28944058f82 0x124c15082b7065e) (w 0xb8c3864427850a 0x31c06684270532 0x11ce14285ab08ae 0xa1415082b90c71))))) (q (q (q (q (w 0xae414d8d788573 0x2714177857d0a26 0x11cc2d082e705d6 0x33416242ef8436) (w 0x294c2e982590b56 0xbbc10a81d30d82 0xf1c1b0854509ee 0xa143e084050786)) (q (w 0xf3c6b386b907aa 0xb12177c3ef09de 0xf560e98a5304b2 0x5c1ca8a9b084d) (w 0x1454162840705c6 0x54007828509de 0x115c22985a1041e 0xfbe22c80cd018e))) (q (q (w 0xa1417182b70541 0x15545eb801685c7 0x13d41f3836f080b 0x22ac183829909ee) (w 0x83c00484ef0926 0x33422b84530b42 0xfbc289442788b2 0x13bc063842705c6)) (q (w 0x5c54d839485c7 0xb142038a4f023e 0x174400785150a26 0xb8c2d589c505d6) (w 0x85400a84ef050a 0xf9c20243ef841e 0xa6c09284f709ea 0xae407380c11156)))) (q (w 0xb9c2e882eb07de 0xb8c2d58a110b96 0x39e14284ef041e 0x13d411d80df0549) (w 0x13bc0e9821b035e 0xae60738015050a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,136901278269492),(2,56831149707677812535844777337190416400),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,3099179116718851170310),(15,139102516093015),(16,10470162529),(17,16979255381),(18,38387564200849228427616278),(20,591805162583386717836503466118),(22,136904298627124),(24,7527118353371980054672),(25,98967322140813),(30,76171181955672715442585733),(31,1144014372185038888),(32,139649050722388),(33,8523355137088486129801),(34,1491011),(38,14430150837),(48,77078356138423473780547741),(49,1062973771169046661),(52,936859236700397703),(55,163),(58,1860056470931300383),(64,86321730224261),(68,9798992004),(70,118211795648564),(71,1148538315798208669),(72,959361288294736004),(74,918838238302544004),(79,69823804974946434722029711),(80,999912927401312391),(81,572023680109625399),(82,815244451823886469),(83,9297969755651077996684),(84,140204444541135),(85,122060220833954),(89,515045625780947561594412564625),(92,945851176566060885467527635054),(93,10920981455021548027940),(94,1153061709319749794),(95,8191340761509711290518),(98,8338914727846705537171),(100,75264155626138406749372468),(103,100067639189659),(104,117661972979867),(106,11806479219254102499369),(107,113949781466451338357882935),(108,42540468493656437207782447438632296568),(109,3099179116718851145732),(114,959370085394522259),(115,1040434330542186643),(124,8781690634856899723441),(125,124826276857169123924959305),(130,1139543211977195728),(131,120410952949910),(141,959367336615452819),(142,8523395679379462021252),(144,127007955943587),(145,6936818032266821402764),(146,1017930077441392789),(147,4685981958661636284454),(148,1040451924875976851),(154,77077212323189069018554518),(157,1022571721747150195295640870967),(158,9408979024645091754056),(164,16980582625),(165,116010960257179),(169,954878033323925636),(171,8744644003431160627348),(174,132506654974148),(179,14295834787),(180,5132006764404184245092179556671620),(187,117108525678728),(196,1720497661725778023),(197,138554573168781),(198,127008023060627),(201,1035942826683719814),(202,1679523),(205,1144046262788145343),(207,9482747966749674209333),(208,6004316231097827095129925926305796),(211,136901277679656),(214,9445881505704490705103),(217,810742502202318980),(220,31133049917342388060495894),(222,119861197578446),(223,170431214968879),(224,4685981958111276490793),(225,10847144907794660253702),(226,138549069094965),(231,138549069316125),(232,9482761497894420988060),(236,819750800968704134),(237,1035927981531660455),(238,1035929081043288231),(239,1035927981732978822),(243,1148555357825917087),(245,76774980719650129266786446),(248,77077507502626044510847176),(250,122060489285791),(251,2150098843603716459575852614696964),(252,132506654900397),(255,9482761497894420971616),(257,111225344864155832655675433),(258,117111143170216),(259,136350046322808),(260,307041168527758110209454997532),(262,1139534964297597092),(264,136901277950004),(265,123709488152735),(267,279805582297348170387500113928),(268,118207298977924),(269,102266259734690),(271,61147003104704681136571173945312116802),(272,77380403125888046400266360),(273,123708950962321),(274,69521167673658756234920070),(275,8781690634856698331304),(276,77078356133924276428005582),(278,105016045478050),(279,140752589643935),(280,9445872477612233072813),(282,118211795525765),(284,117112082342021),(289,1076480171736342663),(290,1144045709810942134),(291,1139548160853401788),(293,206716306792489),(294,136350046027873),(299,122056462278803),(302,1116972980930379901),(304,1013428127752904905),(307,139104395993301),(310,911223011752229737491532685329),(314,14295867540),(321,1135023664128901252),(327,139103724478633),(328,837769598330101906),(334,9335034403677772824780),(345,76775054655261157344133270),(346,7674561686727914750087),(348,1040432131384598675),(359,1116980128896811128),(362,572010484828921894),(366,1396149423549374502),(367,4848067887953467808401943398891657),(368,9372085527155850346583),(370,99136086636478846428848196),(372,828744804741554311),(374,140752589643931),(375,76171071432854603457536124),(376,5192923327529852608222573328834710),(385,138555109081141),(388,1139514621251829917),(393,9335169525961855860924),(394,9372026984761090752713),(395,9408807866973765755030),(398,810723254305456144),(399,1819512527802261548),(402,140203907670151),(404,17181909175),(405,119861063336142),(406,860288145685758111),(407,1148522920622260386),(408,4685941425713019543593),(410,116561655931021),(413,77380661434346623051677854),(414,950370033166598281),(415,1148557009375387855),(416,1139528367697477686),(420,14430150857),(421,101167352135815),(422,1144031413340717084),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,1139533859148005463),(428,15503769763),(429,936836143399403655),(430,14295793821),(431,14698586260),(434,1135044007711178792),(439,954875284611965060),(441,117659824758836),(443,954863736451006548),(444,130857387614409),(445,959367338091946117),(446,959377232421445789),(448,42207877481547381159018756632776679560),(449,1013423726283423879),(457,1035945575865450695),(458,963883583378350214),(459,37481165024575282790072348),(460,1035945575462789254),(461,1013428127752904839),(463,9371905356782544109727),(464,138555109081173),(465,136347495620693),(467,13577312605488242360361),(468,1148542164492001458),(469,136353669906519),(471,140204712927454),(472,77078245336349749439611014),(473,114362699792517),(474,963869836059918422),(478,100617462030471),(479,963870935705747542),(480,963850594338021462),(482,923326993851793540),(484,8523413693781193121990),(486,1144051209650290741),(487,1040455772226904199),(488,14295539845),(489,65894242622850078675615876),(490,1040432131183337622),(491,131406069620886),(492,932341889620869256),(494,132506319429828),(495,8523413684433464918167),(502,1139523419156750481),(504,117111143178387),(505,64381351133681695375556741),(506,136901479809172),(507,15237582624165011775561),(508,1148557008301383839),(509,14430150852),(513,14295670931),(521,136905171460222),(522,38387564205347329960124464),(523,104465954168995),(524,114362699776133),(526,77075699505508196780597405),(529,4564074537305577696359785356640388),(530,900799097895395409),(534,1148554806526181472),(540,41874089626512513956416921353924829215),(543,138548935098385),(557,981902380739747986),(559,1080990367828877417),(560,64381867651527906635710611),(568,959367886572593300),(570,810723255983341620),(571,1139511872942481555),(572,8043748802220925706402),(581,15495837029652341907482),(590,140203907670182),(607,1148557008704381135),(618,1144037465621446814),(639,9335070431924297564328),(642,4685968447862754230310),(645,123709488177287),(646,1121527164602957921),(663,42207532655818064223487422192606650504),(665,37480722203628425615786028),(667,1139543211976859805),(677,77380587593335930254500013),(681,227054990057503),(682,1135039063399170220),(685,111225344837137533896097839),(699,14295474323),(701,631424986754742959875395149974),(702,1144046262788145326),(703,1144045712428351662),(713,15168348293),(735,118211594543254),(743,1148548761762881695),(762,8892253978219175354504),(769,1153061709319626942),(771,72845455396146612872118417),(776,67),(789,138550545711189),(791,1787965337157812228),(792,549700692145365843257385468049),(793,1823994134176776196),(796,7748447747163028619411),(798,140754603188397),(805,3800421132487614603286),(807,1143996227424780340),(816,3350823),(819,3481897),(820,8191286718314182787217),(821,3547433),(825,1819512527667970077),(832,1121496924677243028),(833,8301967182756440096913),(835,4685981958110806728735),(838,3547447),(839,9408979015306289889439),(840,1035941177416278183),(842,14295474309),(846,3547457),(847,59848063818106017361830023),(853,3023177),(854,3514697),(855,68010121088617062100770900),(858,900800198816596040),(859,954843394345042004),(860,1134987379439861884),(861,1143994578694602878),(865,124259109470341),(866,8523413689382341042342),(870,963850593599782998),(872,819735405523927094),(873,3514721),(875,3383655),(876,60150848751903525773131908),(877,170434436251703),(878,954875284611965093),(879,4685981958661636284457),(882,1008886589873487968),(883,950363987262095510),(885,591805162583386717836973244550),(886,810728206269186100),(891,3481969),(895,657604719426961424),(897,3449209),(898,3837386676580274069545),(903,4169450589554852831249),(905,314470926191642825358326612016),(906,1153060609539842216),(907,1080990367828746281),(920,1117012568181407864),(926,87421107708039),(932,1139543211977056432),(937,1071983720075354287),(938,132506252288133),(954,1040449724912943272),(955,711649014467035166),(961,7261558255355645797758816974585919),(968,99515802632276),(970,17181712591),(972,887309742778802308),(974,1116993323036344440),(975,140203907621071),(977,1148536116775346326),(979,1035946125218201747),(981,626466273170921565242172555412),(983,959366237304963204),(986,9298064316948259307644),(987,77380587593336481553752226),(989,1153060607526084765),(993,119861063303365),(997,1139543211977023664),(998,170430141227039),(1004,139100503318685),(1011,572008833883758614),(1022,77078356138419626764943519),(1023,1148541615004549255),(1035,77380587633857332053131348),(1039,77075810226508334890238102),(1041,959359089606967336),(1043,8486403092793753395252),(1044,9408663734191356371094),(1045,524943402037294886083166781524),(1046,122060489285782),(1049,1116972980930379896),(1050,828762948696703111),(1051,12282404997),(1068,106390158108042179981795401),(1075,1040455772025577607),(1087,69517404073944176476626992),(1088,1135008823070654518),(1094,117112150016197),(1095,959377232421445780),(1096,100617462005910),(1098,1387137825308483604),(1100,59847953106111429574983815),(1108,170427993604127),(1112,138548935098465),(1113,108313439240333),(1114,1148536116574019782),(1115,3383639),(1116,3383607),(1117,83021651435551),(1120,140754468946161),(1124,16846069908),(1125,139104396042404),(1128,140202162667679),(1129,3383679),(1131,954846142989500446),(1133,1017921280006226052),(1135,69824827285535),(1136,950367285595668612),(1137,1126026915134218418),(1138,140204713124076),(1140,1067469668241768532),(1142,1017926229218066568),(1143,14295908533),(1146,101712879058984),(1147,17114833145),(1150,140200014946463),(1151,139104932864183),(1154,14295834771),(1155,123709488251039),(1157,1153061709319864508),(1159,1148536115969646727),(1160,210015244501047),(1161,4685981958109129048112),(1162,140204712927420),(1163,2629943),(1165,81919253839900),(1167,163281637924902),(1170,900801844728102964),(1171,202868419051582),(1172,13614192579538177417289),(1173,1116974629257904180),(1174,140754468872380),(1176,262470492037476332793191841836),(1178,7933005284632488460420),(1179,14430150804),(1181,59848580340445931772117127),(1182,1153060609606459549),(1185,110513268121735),(1186,101716167950390),(1187,1153060609002676412),(1189,140203907670214),(1190,1085494518957334694),(1191,117111143162004),(1192,140204713124024),(1193,4685981958111478079561),(1195,14295400595),(1197,1153060609002946768),(1199,1139532766213980314),(1200,1153061707440586911),(1201,83021986971678),(1202,101166009729078),(1203,117112082866324),(1204,1720444883154165815),(1205,110510986133649),(1206,139652204838965),(1208,1121512867863625780),(1209,136901613240372),(1210,170432825581606),(1211,123159530176565),(1214,628941247698974383220349649038),(1215,1153060607123661005),(1216,124259109773476),(1218,7342533810797765787782),(1221,4685981958111276752969),(1222,3449161),(1223,1153061709319880926),(1225,572008833883758630),(1226,1135039062660972740),(1227,1139514621721690274),(1228,31435539689723368883929156),(1229,9150598490336890331256),(1230,981901280825409620),(1232,14430150789),(1233,116560313163828),(1235,139103389196489),(1236,139103389196452),(1237,76774980719648479999344782),(1243,136901613494326),(1245,69825297047590),(1246,1139534965237235890),(1247,188570405363750),(1250,1148555905367113890),(1251,2039977),(1252,257515709381291302889053274120),(1253,1017933926738911410),(1254,117661971955765),(1255,15167168549),(1256,846777897297813668),(1259,13577871053491303743536),(1261,851279847053607069),(1262,1157562001888608368),(1264,828761849185280148),(1265,16980582641),(1266,103364630290565),(1268,139103388934308),(1270,16711606453),(1271,7010478906672111837326),(1272,110514073043015),(1275,122060220833942),(1277,138550679355445),(1279,14295400581),(1280,117111948648584),(1283,139104395755684),(1286,4868332964281059952613237246247048),(1289,76774464183775224637931536),(1290,986391683158745236),(1291,138552693194805),(1292,2039991),(1293,936828446616682629),(1294,138553498271797),(1295,1148557008301441183),(1296,594278926303840326245927731336),(1297,6494042135699504857224),(1299,2039989),(1301,140754199961781),(1305,1157565308677652533),(1310,8892267488468435869832),(1311,1720444884228038750),(1312,1153054010859249871),(1313,136905372737720),(1314,15503769766),(1315,846771848238760081),(1318,896317493198864519),(1319,1144046262788087982),(1321,130857387352239),(1324,12349399175),(1325,828761849185075333),(1326,101167217918085),(1328,140752589643991),(1329,69520245219352135872159912),(1330,12349259909),(1331,1139511872942538909),(1334,1148557008368713906),(1335,1134994527406293116),(1336,76470978332271153245298836),(1338,138552693194873),(1339,16913170553),(1341,8855473099851636269140),(1343,127008760733831),(1344,855771350442295391),(1345,1022420481855627428),(1346,12101573059248096878609),(1348,1067447680156934276),(1351,8523224525002509566087),(1355,633902378470018916152197423266),(1356,1076461478293684399),(1360,38387564200843729929641992),(1361,1040445876621869191),(1362,111225861386506744800010288),(1363,1017928977191755954),(1365,77075810226509984157679766),(1366,138003005079700),(1369,101167351980180),(1370,572010484828921878),(1371,1080973869852729385),(1372,138004548583588),(1376,860283745827127432),(1377,846777897163571333),(1378,99136086640987943144554504),(1379,139648446742625),(1381,77380661420845722727334094),(1383,1540287703248609302),(1384,1139531116677685405),(1385,968373436358566035),(1386,7859258840735571787910),(1388,13208337187766832390185),(1390,210021687222334),(1391,9150589481488032718968),(1394,6383334645262242160775),(1396,968387732626989206),(1400,1396163716931960851),(1401,108312969494662),(1402,1040449725718405270),(1403,3088713),(1405,8892262985418564313228),(1406,140204713058492),(1408,1085494518957400239),(1410,176480139853886),(1411,101167217647749),(1413,139104060145851),(1416,886432171444096440866301599782),(1418,1153060609002537147),(1419,170432825581590),(1421,207262103035942),(1422,8228216247351033626654),(1423,8228216240753963761694),(1424,17114800369),(1426,8855446076609772716231),(1428,8523395679381877997718),(1429,1040449725516660871),(1430,1144031963700273247),(1431,8523413684433464918150),(1433,138552693473310),(1434,114362699792529),(1436,8523395679379461947524),(1437,923341288241266833),(1438,1153061709319905485),(1439,8892267488468435869836),(1440,9445881521099196719263),(1441,139104932995256),(1442,6493970066010503446663),(1443,1144046262788169902),(1444,12101960372664677203976),(1445,12102005474083973177412),(1446,139104395993276),(1447,9150566960191495512184),(1449,1148554810150936802),(1453,110513268105349),(1454,756692158707171368),(1458,69521167673662057521266836),(1459,17114833137),(1460,122060220809399),(1462,1860043277261791305),(1463,968375087236456583),(1465,69521167673658758919274630),(1467,101165741179015),(1468,101165741252743),(1471,122060220211335),(1472,12349243527),(1473,7674638263315883761800),(1475,132506319233197),(1477,38387564200847579160322110),(1479,15839584420),(1480,828748653166469253),(1481,15839584452),(1482,118211795796118),(1486,69520245219352135872135336),(1487,402924898390401051614844615763555439157284),(1488,136905171460193),(1489,14295908553),(1490,227054990180374),(1494,77078245372382394145038486),(1495,124808865546388),(1496,137454457340082),(1497,139104932864222),(1498,140204713017569),(1501,14295908485),(1503,828755250236260497),(1504,16712081633),(1507,959367887847833764),(1508,9445881505701805940886),(1510,117111478526085),(1511,118209647952019),(1512,1441221703773904944),(1513,17181909173),(1515,1085494518957596873),(1519,631422264494694302494345109649),(1520,140202162692255),(1521,82473305383045),(1522,86321730297989),(1529,14295908509),(1532,9445881514501254660255),(1533,9445881516149314142367),(1534,923324245609709713),(1535,1144046262788145329),(1536,127007888842916),(1537,1745029),(1538,136349911810079),(1539,139104999809212),(1540,1153060607123431581),(1541,103364630331525),(1542,1062973768954380456),(1544,17114800353),(1545,423386198426705951),(1546,210015244632119),(1552,8744680027829260558468),(1553,15503753380),(1557,139104396001444),(1558,8338883196601329025156),(1559,111225344864159682557190192),(1564,14430150813),(1565,3800421130838347161622),(1570,9335115446478148223133),(1571,13577312605488242302993),(1578,77078356138405333248000157),(1579,9150296699128104280119),(1581,87421107634311),(1585,1008926177124515936),(1587,950360688592978068),(1588,130303739011220),(1590,100617462079638),(1591,139103388999853),(1592,1085478024269406344),(1593,122060220301447),(1594,122060220833975),(1599,8892344050210917433480),(1600,140753663434897),(1601,103915929854108),(1602,103366375415977),(1606,959382182505652357),(1608,130857387704455),(1610,126454307012705),(1611,1396163717401862163),(1612,12349235336),(1614,1661884893657489481),(1615,89464975227449398050234376),(1616,117110337503365),(1621,837766848812695697),(1622,76774980796214072717860999),(1625,1860056472676524094),(1626,28253823080),(1627,4686017987458655248425),(1628,1035941177416278159),(1632,1697926885419704361),(1633,1697914241036107814),(1638,13577312604388730732585),(1639,1441214007326769193),(1640,6678423985497584156700),(1644,981897982156128310),(1645,111225861386504545709457449),(1646,1135026966690889852),(1647,101167217795220),(1648,68010121075103512023670824),(1649,1148522919883980959),(1654,77380661294707545201696918),(1655,101166412365969),(1656,127006747828393),(1657,6457121613859492298888),(1658,6494042131301458346120),(1661,6420241645857945133211),(1662,76470978287233507569860753),(1665,100066027905078),(1667,99517144834064),(1670,619027450555899340452879679642),(1671,8338883194402104443012),(1673,6789217066326187851933),(1678,42372976196676532995588376372647837832),(1679,9150598493085333971064),(1682,1139543211977072799),(1684,9408956492908697215096),(1685,127008760971375),(1687,8818584112558756847766),(1688,9371774752393350267028),(1689,9150657026134043983974),(1692,136350046027805),(1693,139104395632809),(1694,132504910110884),(1695,9408956494009484279928),(1696,76473819441644812828483746),(1700,140753663434957),(1702,986375740105851020),(1703,1085494517682479270),(1707,963883583378350223),(1709,136349106503777),(1712,6862963503626974257287),(1714,9150296695277598728215),(1715,124258304303237),(1728,136349911810145),(1732,810742502202318983),(1734,139104060399804),(1735,38387195238940657974698025),(1736,76473819441644813566705826),(1739,136901479882888),(1740,136901479882900),(1741,140754468946125),(1743,77077249176143169047486504),(1746,626465972009548977187404972164),(1747,626465972009548977187404972179),(1748,9150242665829321703544),(1749,140204713058509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601695 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc27a85470335 0xb042d5821b0536 0x30406383d5058a 0x101c0738015050a) (w 0x13bc15c85130a2a 0x13d411d82a4818f 0x172400b423b835e 0x16cc42e42e3934e)) (q (w 0x2282202c5ad07df 0x2b54202842794ea 0x3341ca85ab05c6 0x2a641ea82cb023e) (w 0x101c063823b0436 0x39c15c85150a26 0xa14277800f002a 0x359c0928a5a802b))) (q (q (w 0x116c55340c78362 0x151c1e582a50436 0x359c27a8395024a 0xa0a066c0070362) (w 0x2a3a008c00b0022 0x1b64141851500a2 0x4414284ef018e 0x36441234011802a)) (q (w 0xe3c1ea857d132e 0x75c28a851300a6 0x1462778c6f050a 0x14435b80230d99) (w 0x97435c4051802a 0x47e2d788a281cf 0x462ea82c90021 0x265c0e9802914a5)))) (q (q (q (w 0x6c46b38125054a 0xa142778051000e 0x4403784270053 0x1554183821a8023) (w 0x4941b5823b054a 0x359c06684f709ea 0x6440eb83510362 0x13bc289851114a6)) (q (w 0x3432028c015050a 0x15cc19780d1132e 0x31bc0148a6d0b8e 0xa6028828509de) (w 0x6c457983cf06dd 0xf1c2aa899509ea 0x13bc4e285ab08b6 0x15940148015050a))) (q (q (w 0xf3c1a740cd80a2 0x8ec27b8039024a 0x5414284ef035e 0x4616580108323) (w 0x13bc0eb8515149a 0xa400a8283050a 0x31a014c191019a 0x13bc06680290022)) (q (w 0xe52008c191050a 0x145402983511ace 0x440e9857507aa 0x14400a828509de) (w 0x59c090401180de 0x1f0c1ee80128053 0xb1417585ab08a2 0xa14287839500a6))))) (q (q (q (q (w 0x13bc5808b870436 0x1462b380110052 0x31e0eb81b101cd 0x33627b86c3069d) (w 0x150c2c58a2b018d 0x14428a81d7019a 0x4401484ef002a 0x75c0668af309e6)) (q (w 0x5427780510a2a 0x332028c0110052 0x14440eb83510362 0xa400a84ef0a26) (w 0x6c404440c78022 0x118c27b40cd819a 0xcbc2d581af0476 0xf541628a4f0bfe))) (q (q (w 0x3340eb851500a6 0xa400a828509de 0x972014c0c70022 0x150c2c582ef1456) (w 0xf3c6b3836309e6 0x44063802900a2 0x134008c01509de 0x1461c888668053)) (q (w 0x3418385670aa9 0x2bcc1b582a509ea 0xe6277834f0072 0xe427b81b10431) (w 0x74c0c8821b1396 0xa1428a851106b2 0x440288029002a 0x176c2aa403989de)))) (q (q (q (w 0x86c2d581d3129a 0xa9400689cb08aa 0x13dc27a812506d6 0xa140c883510362) (w 0x13bc0288029002a 0x4401c838b070a 0x63c0ca8c2c802b 0xe41c280150016)) (q (w 0x4627780110052 0x26f200ac5af1135 0xdac106402988aa 0xa9201cc1b1001a) (w 0x4a028c1af061a 0x34c2063c5710752 0x33614289e1103e 0x2c2073c5af0fa1))) (q (q (w 0x13ca058c09d0862 0x16d443641218f86 0x6462db885a831f 0x65642e83a310d5) (w 0x21aa106c5af0fed 0x308a10cc85d0046 0x13bc3e181211842 0xfac1f48b928243)) (q (w 0x91e3098a2a8477 0x7e212ec8fd073d 0x10640d941f986c6 0xae621b83ba8507) (w 0x2f2162c10f05d1 0x16bc1d142cb8c1e 0xba608c83be85c7 0x7d2175c4b5075d)))))) (q (q (q (q (q (w 0x132c0d641f5898e 0x4d62688134835b 0xf2207bc0f707e5 0x1bc67642ef8716) (w 0x3ee28e80fa86b3 0x3321cfc5c7180d 0x16fc5b240cd99be 0x1f7c294889c8747)) (q (w 0x29c11981648753 0x31a405342338066 0xd840ae43af8316 0x144c124822682bb) (w 0x12dc27443bf8b2e 0xf3e037832e8793 0x343a1eac00d0111 0xf762778cf10356))) (q (q (w 0xfae426852d0fbd 0xfce42a85230fa1 0x2282213c61512c1 0xc3c0b24397872e) (w 0x116e1b384f6886f 0x11ce08681170dc9 0x6c40d58153077d 0x2e4c5c784ef0a22)) (q (w 0xefe25e84e682a7 0x299409b804b0845 0x2152109c1130426 0x2212211c023003e) (w 0x12e4272447d8b5e 0x2ebc27b44878862 0x1f7c00f87d08913 0x35241768cdc891b)))) (q (q (q (w 0x130c30a817117f6 0x2fe26480be85db 0x170a0d6c1ad09d5 0x289c001448f86ca) (w 0x29fc62d44938b6e 0x125e513862a892b 0x20224cc51f0dbd 0x169427a408180f2)) (q (w 0x3b423383af0466 0x217c2e182d703fe 0x136c2de861d0926 0x34ba0ffc48f03c2) (w 0x147c552423387be 0x3bc06f86b8875f 0x124e24b82e2891f 0x9641ca805312f9))) (q (q (w 0x27e5278407013e 0x1ed212cc395165d 0x3f4325439580f2 0x17342648604892f) (w 0x127e53781ce8937 0x8e611c85a914b9 0x127e3b3849f0265 0x128e03880650d71)) (q (w 0x1ae4228803712cd 0xedc215838919ba 0x300448283950776 0x124c42f815d06c6) (w 0xfac3ef8523110e 0x174447143958752 0x2f5c10d8cdd0516 0x7e427787c11602))))) (q (q (q (q (w 0x13bc57a83df02ba 0xe544368a75070a 0xea43ef8523110e 0x43435c41f987d6) (w 0xbb44524395822e 0x2a12176c3190646 0x223c42685bb15ee 0x5fc3b3835d06ae)) (q (w 0x22840fc87df0f82 0xb5c44e80f305a6 0xfae0d782a48753 0x187c1a38ce305e6) (w 0x130434184eb0632 0x18e40a287c30862 0x128c229828907e2 0x32d434d83a90e86))) (q (q (w 0x1f7c3e0889d04d6 0x228409882d303f2 0x128a0a2c0f305ae 0xea607981310806) (w 0x5942d483eb0121 0x1d9c1ae8467005e 0x1a6c1a3817f05e6 0xea43a18269196a)) (q (w 0x1f7c440813105da 0x228407982d303f2 0x1a5421f409185ae 0x2292176c09114de) (w 0x1d0c2238427162e 0x16ec385868d05da 0x7e4440809101fa 0x24616b88a105a6)))) (q (q (q (w 0x5140fcc9ff14dd 0x187a048c0f30122 0x139427687af0ffe 0x3cc3e083c313fe) (w 0x1144477414585ae 0xea6079827485db 0x11c45e383d1093d 0x23bc2d480f30f82)) (q (w 0xfac04881ce87d7 0x229421c8886839f 0x1e7c20580f9072e 0x5142728c7f0b02) (w 0x1d0c25184310132 0x1f043d781cf02f2 0x100c17683a919ba 0x13443688ef0b4a))) (q (q (w 0xc840ff82d30592 0xfac44080910f12 0x3cc236836d10f6 0x7e204cc17d0123) (w 0x26604c878901e6 0x128c0a2c1850e85 0x3cc04c813112ae 0x26653a80918122)) (q (w 0x1943b381810e85 0x4cc09b80eb091e 0x228416b81ff10f6 0x5ec3a141818132) (w 0x44c1ca8789160e 0x7fc16b887b0302 0x124c43680991142 0x124a048c09110be))))))) (q (q (q (q (q (q (w 0xe2403440998b66 0x5ee0dd850480d3 0x268a0c0c2110fd5 0x1f44c241cf811a) (w 0xe1e24181f9870e 0x8120e7c1cf0005 0x8160c08363138e 0x1640c1891b0271)) (q (w 0xe5e01687ef0422 0x3f4064864b0fe1 0x25cc0c1891b0262 0x8443f581a7072e) (w 0x1fbc02c82050fd2 0x69e0e787ed005a 0x1fbc3f88827042d 0x69c0e787ed005a))) (q (q (w 0xe744b985b911ea 0x7bc4e78ac4840b 0x1bf437a866b131a 0x13bc5d085570406) (w 0xb43f7852b040a 0x16e447a826b034e 0x6061b181808407 0x265411b83e30505)) (q (w 0x604102cc231726 0xb6400185d509de 0x11d44f842118b02 0x7b433186d715b2) (w 0x69c13589730376 0x1fa410887f10a3e 0x23d401687ef0406 0x80c3f481810b72)))) (q (q (q (w 0x1cac18e8c70834f 0xb43f781850302 0x6060d387f50fd2 0x80e0d38b210fe9) (w 0x246c3f880c90261 0x1fec2d98d8f0fd6 0xc01687ef0406 0x16e447a81cf0fda)) (q (w 0x2e82064c18112e6 0x1bb4229846905be 0x1dc4395807100ca 0x237c0c287eb0fe2) (w 0xb43f785b31b1e 0xb640e787ed0006 0x25cc16885b911ea 0x1fea001c12d0256))) (q (q (w 0x60406480031642 0x60c2e181a70fea 0x16aa001c02d0fde 0x832016c0d1019e) (w 0x2341b940c98006 0x3243f580030fee 0x23611e8a888007 0x282064c4091971)) (q (w 0x2b41f2844907fe 0x28604b8065016a 0x139a067c61b12b5 0xc8c0bd40d1896a) (w 0x5ee2778b86825b 0x2220c0c2c90199 0x113c23389a101c2 0x73e08b8b2a834f))))) (q (q (q (q (w 0x80e14282c9178d 0x222106c06d16ed 0x83610682118212 0x85e436849310bd) (w 0x259c4c0803711b5 0x1594209428386c6 0x7c011885a85bf 0x4c40368088863b)) (q (w 0x1314416406d8102 0xe5e2d7886086e7 0xb0a1d4c5af0eb1 0x214a023c049008e) (w 0x108c43243e58b5e 0xd561aa886287d7 0xa201c9fb0005 0xda42aa442b8b6a))) (q (q (w 0x6cc2778c2309ea 0x100c14989728863 0xf7c59544038b86 0xfc409043918722) (w 0x1b440948cd90f86 0x271c227839105de 0x8d436143f189de 0x170a11ac4ef07e2)) (q (w 0x3b424a43f1936e 0x60c04f8751165e 0x14344b9829309fe 0x271c0be877309de) (w 0x200c11a85c30c2e 0x16f430c880707e2 0x303204fc40311ee 0x230211ac57d0416)))) (q (q (q (w 0x166a147c28f1a82 0x13bc2c940f981f2 0x100e2d9885a87e3 0x298204fca19013d) (w 0xdac00644398c32 0x10fe0ff887a86d7 0x10fa234c02310c5 0x123e4f184758b6a)) (q (w 0x26224ac5b503fd 0x3b423840998046 0x1d64011875a893f 0xe2c26684848947) (w 0x42c0388088890b 0x3b41fa81391702 0x12a62db883c894b 0x2d1a25aca7f0d75))) (q (q (w 0x95402483b90b1a 0x27c1548a45165e 0x289c001425589de 0x2292264c5b70983) (w 0x29fc1a944d78856 0x10460044d98b4a 0x2b1a26ec4c910c2 0x21f4264886101da)) (q (w 0x13864e387e089bf 0xd4a25ac02f0969 0x138e0988be500ca 0x103438782811425) (w 0x1bac121853f0aea 0x13d44f487c3096a 0x278c2de89dd0826 0x114c22884d70baa)))))) (q (q (q (q (q (w 0x27c15484670b4a 0x137c49b83570082 0x137442784c910c2 0x119a121c4e103c2) (w 0x218402082d718ce 0x137c12182818992 0xa4c32782808487 0xf3412142818992)) (q (w 0x308a121c2810006 0x90e26482430082 0x11d2140c2110265 0x30521e6c5bd0c32) (w 0x6d4594440d91a6 0x104e58b897501fa 0x214a25ac1170111 0x293c12a446988d2))) (q (q (w 0x13bc04f82a9044e 0xc8c12142278b7a 0x16cc21f44d7813e 0x16f451984c089bb) (w 0x10aa26bc4d709bf 0x136409844e1944e 0x3b40728bf30036 0x1d740fb80fd0efe)) (q (w 0xbe458b89750f9a 0x289c00182fb05ea 0x1140118c9710a6 0xbcc04f88730552) (w 0x1d7461c89768037 0x218c513800305f6 0x1f5438f868d0036 0x138c02983de8037)))) (q (q (q (w 0x31a401a809306a6 0x16942f283e702ca 0x15dc5f9846d0b42 0xc17d875d01da) (w 0xaa40118853144e 0x1ce201ac2f3013e 0x11cc3bf817913ca 0x2b7459c40538226)) (q (w 0xbec3ae80531816 0x6c1798a270006 0x6e121803510c6 0xdac631854d1725) (w 0x1b6c1c5882d1672 0x17c201ac09f0826 0xb82029c1b51a56 0x14c4ba4093944e))) (q (q (w 0x24c43180350942 0x234c45c824309de 0x21dc13583470d2e 0x27c3ea801b13c6) (w 0x271c26f84e1087e 0x6e1e684d700de 0x130201ac4b51671 0x2f4c215401b8036)) (q (w 0x73c1a740538c26 0x24dc1fd8bbb01c2 0x289c1024093889e 0xa420fbc36309de) (w 0x15446c44205841e 0x308c4ca8259144e 0xaa427780a91726 0x43459c40a9813e))))) (q (q (q (q (w 0x44c5744035806a 0x1f0c062834e85eb 0x24dc2c9839105de 0x27c154844f07f6) (w 0x31a062c4ef138e 0x188c21880c7840a 0xdbc51385bd0b16 0x27c1548c2309ea)) (q (w 0x2e8427784db138e 0x2a8a102c00f0036 0x1bac5a942ef94fe 0xa0217cc09f0552) (w 0x100a140cb79160e 0xfc450b434f97c2 0x23dc2fc8003006a 0x6c5d085bd144e))) (q (q (w 0x31a1b5c4e100de 0xbe42188369001e 0x85c0fb83f10152 0x27c1548a2711ee) (w 0x2e8427784e1138e 0xdac2f482df0036 0xaa420382328153 0x31e27789c7013e)) (q (w 0xc8c2958927185d 0x2a4121801b04d6 0x8ca0fbc557013e 0x5f40fb877909de) (w 0x6c04f89c70552 0x5f43b741f7880e 0x271c0fb80c70467 0x34bc3c240c78036)))) (q (q (q (w 0x31c27783df02fa 0x271c1548567080e 0x6c5d0801b013e 0x31603780c4818f) (w 0x217c2a689e30469 0x271c51380c5133a 0x13bc06380a909c2 0x1cd2062c01b1742)) (q (w 0xf843bd835b030a 0x21442a68b9311be 0x2a412184e1042e 0x271c27782590036) (w 0x8ec04f82a9018e 0x7dc513812083ef 0x31412c80070026 0x31c4e3809f0552))) (q (q (w 0xa72062c4c909de 0x188a063ccdd09fe 0x101c06389a702ba 0x2e843ba85bd04aa) (w 0x271c04f82a909de 0x289c270801b09b6 0xa0a062c0a9018a 0x5b426a40c788a2)) (q (w 0x2ec44af82910196 0x1724016819b09b6 0x8541e5809f0552 0x85c4f1822704b6) (w 0x3142778a27018e 0x2e844e380a909c2 0x16dc3bd402d8036 0xcc056844c8197)))))))) (q (q (q (q (q (q (q (w 0xd4c22d83670832 0x96c0168459067a 0x85c4f1822717fe 0x9545138389018e) (w 0x271c03784db0b7a 0xf1c1e580a909c2 0x6c5d084ef018a 0x8541488bb0805b)) (q (w 0x17246d2857d08a2 0xf2c04f82a913c6 0x1d0a063c4ef078e 0x237c3c4818506b6) (w 0x188c102858d0066 0x16f451380c710da 0x2a412184e109b6 0x3c00d8ba1078e))) (q (q (w 0x13bc0168259000e 0xaa44e380c50796 0x369c148400f813e 0xa42be82150126) (w 0xf2c054806f13c6 0x2e8427780c5078e 0x27c15487750036 0xa60078a27138e)) (q (w 0xec579812906dd 0x188c2c584f51726 0x11542de83910052 0x13bc5d0800f0eea) (w 0xaa405480c5078e 0x6c26d89c7013e 0x6e30580bc801f 0x55a006c00d07a5)))) (q (q (q (w 0x1d6a014c5a908c6 0x4c1ea402d8602 0xb741044017802e 0x36009800c8067) (w 0x8a2049c435002d 0x215204fc4bb035a 0x6ec05d40a98b66 0x3165e980028177)) (q (w 0x263a063c9530fc1 0x48626588b5080e 0x4a62d685af0919 0xa0abc4d11b3d) (w 0x13445d6419b9586 0x7de2688668835b 0x3382102c37f05e9 0x3b41b484e506be))) (q (q (w 0x5d4394874d06ba 0x10ec082420982f2 0x89e27087de820b 0x7c2075c0eb0005) (w 0xa0f8c3cb098a 0xb4441a42298512 0x4cc11c8b5c846b 0x8ee00188f50272)) (q (w 0x56e0ad822d02d9 0x8b6449801f10ad 0x251c0438b3f0611 0x186c69283c9133a) (w 0x1aba121c7a5088e 0xfb400b4255887a 0x10da12cc4b70446 0x215417082931236))))) (q (q (q (q (w 0x21c12c883d1316 0x12f4430801710a2 0x136c25084c3096e 0x53c111824310b6) (w 0xc3c48d81608447 0x139412a81430006 0x21742d88223029e 0x50e11184e70c32)) (q (w 0x138c459823d0bc9 0x2fcc1ae81650b42 0xa111c0ed04ae 0x68c001423d8616) (w 0x90e16b80028347 0xa12cc29f0005 0xa84001425b8546 0x3ce07980028507))) (q (q (w 0xa144c2a50005 0x3d40014291854e 0x38e071800281eb 0xa06fc0df0005) (w 0xa6c00140ef81de 0xa7e16980028537 0xa0d4c1a90005 0xb2400142a1858e)) (q (w 0xa1614280028547 0xa143c2870005 0xc1c00142a5860a 0x6ae0d58002854f) (w 0xa0d7c1af0005 0xa4c16d41b18362 0x6ce14981b2858f 0xa14cc2990005)))) (q (q (q (w 0xc3400142c9861e 0xb5e477800285a7 0xa16dc9d10005 0x1a0400142dd93b6) (w 0xbe647e800285bf 0xa118c2310005 0x34c40014301932e 0xc1e54b8002860b)) (q (w 0xa185caab0005 0x2a0c001430d94ba 0xd6e5698002861f 0xa1afc7af0005) (w 0x24f4001436b8ffa 0xdfe5ad800286df 0xa1c4cbcf0005 0x1e44001404d809a))) (q (q (w 0xf2614988e08723 0xa1e5cbdf0005 0x1eec00143cd8a6e 0xf56583800287a7) (w 0xa1efcc090005 0x3234001437b86f6 0xfb6636800287cf 0x320a1f8c8370005)) (q (w 0x1f6400143fb8526 0x101e44880028807 0xa209ccf10005 0x32140014419883a) (w 0x10ae6688002883b 0xa218cd070005 0x299c00144359a26 0x10ee69d8002886f)))))) (q (q (q (q (q (w 0xa226cc6f0005 0x364001445588ee 0x11666b3800281b3 0xb820b4c1690005) (w 0x18c00142e18526 0x296052800280c7 0x29a021c0430005 0xef400140a78526)) (q (w 0x91e12380028527 0xa066c0cd0005 0xe4001425d84ba 0xef61ee80028073) (w 0xa028c0510005 0xbb400140118022 0x54e0a9800285db 0xa048c0910005))) (q (q (w 0x8e400143dd98ce 0x80e10180028473 0xa22dc9ed0005 0x60400143b5876a) (w 0x5ee0bd80028303 0xa140c2810005 0x1edc00140298052 0x217400788548007)) (q (w 0x11ce52c86cc88c7 0x11de3bd80230ef9 0x1236231802310c9 0x24a04fc60f013d) (w 0xa9414440938852 0x2c6c2dd42a5850e 0x1dea214c1bb0a46 0xc8c1908861143e)))) (q (q (q (w 0xa7c14844b58632 0x131430044b781de 0x8c24944d58b9a 0x135e18a83788927) (w 0xf0226cc3a90ec9 0x1386099813701ba 0xf1607480dd0789 0x13a62de8617031d)) (q (w 0xb4455981790ef9 0x25d4029886e89e3 0x6ec0f686631172 0x52443684f1100a) (w 0x164007886504d2 0x20fc39b85250fa6 0x1dc03c83c10fa6 0x3c43288630056))) (q (q (w 0x27341da40098012 0x90c09c402b81e2 0xac0a4886d0b6a 0x2626d8009000e) (w 0x17141218149031d 0x14e07583048057 0x11ca016c2fd005a 0xc6415f82c3051a)) (q (w 0xba4168802d1226 0x9ac2ac812d100a 0x21b443788690a3e 0xac30c86130c3a) (w 0x2400788650fa6 0x2643589c710d6 0x312015c9c710d5 0x444270402d8c2e))))) (q (q (q (q (w 0x5f43ad87370efa 0x244318183030a 0x21aa004c86b05a2 0x21ac437860b0b7a) (w 0xa36274886880f3 0x20140dd8079024e 0x21ac00788650012 0x260c7802b0fa6)) (q (w 0x2194004851f0519 0xac3e9886b001e 0x24260886a8013 0xae0c1875a8013) (w 0x11c203cc22908c1 0x5d43ad87a901e6 0x258c0798132824f 0x258c099418f8362))) (q (q (w 0xa341b683e6851b 0x49c079818f07ba 0x63e0758138824f 0x49c146c5af10a1) (w 0x4a43e941278012 0xafe6c088788253 0x24140b3833d1401 0x98e131855a85d3)) (q (w 0xedc1f183fd0019 0x11442d2836309e6 0xba44828167067a 0x16b443d400d9746) (w 0x6ec699416786aa 0x16c402642e9836a 0x6bc14441298252 0xf2c0418afa876b)))) (q (q (q (w 0xf060c187d4876f 0x113c26384cd0655 0x2ae119878f0156 0x8ce227882308cd) (w 0xcaa090c1210379 0x2ac3ea84390736 0x8cc09487dd089e 0x2ae09487dd044e)) (q (w 0x4a42da80f30475 0x8cc5d981fe8467 0x1dba119c1290fba 0xf04104c2330412) (w 0x8ee30b87148467 0x1a1c3e7837d0edd 0x16f430587e112a6 0x1f2400787d70f1e))) (q (q (w 0x8cc3a6823b0fb6 0x1f4c10487d5044e 0xe6e09487dd0156 0xf0609487dd0652) (w 0xd8c22d83c908c9 0x1f6c4a987cf179a 0x1f841cd83c10c2e 0x89c119874d0036)) (q (w 0x1f5c3c782090faa 0x1f4c09487dd001e 0x182c06342098156 0x1f5c47f83290faa) (w 0x1f4c09487dd001e 0x31e00687cf0156 0x12843f0803f1715 0x1f4c00687cf0412))))))) (q (q (q (q (q (q (w 0x1f7400787d70156 0x55a01fc0c70252 0x5f43b788e50a9a 0x1f7401f81490faa) (w 0x1f6a01fc2090252 0x4a43ee803f0476 0xfe09487dd044e 0x13243ee40ab81ce)) (q (w 0xfe01f87d10156 0x2ae04180f502c9 0x31e0328117025d 0x1cc2073c5b50925) (w 0xc1f540f58966 0x10a430d84470b32 0x9ac1a1831d11d2 0x7c3d285d504be))) (q (q (w 0x12d415740038046 0x92c385868d003e 0x9b442d41298046 0x8c0bf84a3079a) (w 0xeb420d893082af 0x218401383f70916 0xbfc17b89150c66 0xbcc339815502a2)) (q (w 0xaac465834710b6 0x7b40cb83eb036e 0xaa402281ef193e 0x14b42ea822d003e) (w 0x19ac34e87030e02 0x92c38486ad0e16 0x4a408180ff0046 0x9c2d88002804f)))) (q (q (q (w 0x11dc01181430946 0xe00f81290202 0xc39a85b102ad 0x1c2c335852d003e) (w 0x1c1c37b87090d5a 0x1672001c0230496 0x23a439a861b088e 0x97c1358269063a)) (q (w 0x9e011801f0baa 0x4a6011801f0969 0x19cc17f81b70341 0x197432b8075030e) (w 0x18cc317886105c2 0x17c02e805b122a 0x10a400182f307d6 0x9c0948c97068e))) (q (q (w 0x1c0434e868d0cd6 0x114296824b0e16 0x8b400f84db0552 0xef2001c0230baa) (w 0x245417081ab096e 0x136c25a834705e6 0x16ec385869d003e 0x153c1ac40278046)) (q (w 0xe5c30784c31216 0x3f45a6885b1966 0x1a741a38acf05e6 0x9c1f587cd08ee) (w 0x22dc1ce8003007e 0x16ec385868d0e02 0x2fe2022c01f0046 0x4ec1cb85570c1e))))) (q (q (q (q (w 0x11dc02283190646 0x9c1f583750f9a 0x16ec38587010d1a 0xc01f801f073a) (w 0xc7430d828e804f 0x1e94290852707d6 0x205a022c023003e 0x16e2e380d1097e)) (q (w 0xbc11780b10539 0xef423b89a9066a 0xb8403a81ab0826 0x9bc39a805b10c2) (w 0x136c277828f10b6 0x97c011801f0f4a 0x2d404b839080b7 0x1cd42188bbf04aa))) (q (q (w 0x10ec14f885b04de 0x11dc07e822f0b62 0x16c1f587cd159e 0x1c0445b801f073a) (w 0x1c2c346802704be 0xc01f80450b76 0xa7c100405b8046 0xef40d58413005e)) (q (w 0x218407d83eb05c2 0x16c30d860f10b6 0xe7426d802704be 0x1142dd8701003e) (w 0xe0118003007e 0x2ed42a68d3f0179 0x1e640c040278c1e 0x80c07983d108da)))) (q (q (q (w 0x1d044a28cee805f 0x116135826f007e 0x266c04a808d1b19 0x16e05a80ad087a) (w 0xb840f983930d3d 0x25c01382c700b6 0x1d041c1806516f2 0xe740c1817f10f2)) (q (w 0xaa407088330f7a 0x24ac0ba8787059e 0x3c407687650046 0x262a03ac46f0432) (w 0x15c44282b71502 0x226c45182e10726 0xe0c032809716f2 0x1e1c3a0826707f2))) (q (q (w 0x60c0ba817f10f2 0x20cc03a880f0f3a 0x3c407680e10eca 0x8641ce80231256) (w 0x1aac172405788de 0x128427284110b0e 0x22144c585590a3a 0xaa4017804505c2)) (q (w 0x99c44d84db0f7a 0x86402b846d06ae 0xb22022c8a308de 0x4c4111806b058e) (w 0x1e1c1678d1f0706 0x1f0c1a98b8111be 0x1144078c0304ea 0x114c23687bd1146)))))) (q (q (q (q (q (w 0x86402b846708a2 0x9e3de802708de 0x15dc39e8c031065 0x1e1c3a0846f0432) (w 0x60c0be81850eca 0x9e02b802710f2 0x58c05680970299 0xf1c0d9822b041e)) (q (w 0x21c0b281630186 0x44c013886a808b 0x8641be884a804f 0x9e3de8113004e) (w 0x21ba02bc41d007d 0x200a03ac8610046 0x16cc231408d8b5e 0x228c4c58884812b))) (q (q (w 0x8c39b40b190d6 0x16e400440238e6a 0x126c6cd80168187 0x34630585c70c06) (w 0x21aa094c09b19e5 0x99c061813b851a 0x536100803e8287 0x96a0a8c1ab007d)) (q (w 0x86a0aac0df0452 0xf543a041579582 0x43408b8832830f 0x6ae2d980908343) (w 0x31cc00484cf0499 0x12ec63941b78012 0x7bc0db887883df 0x2e0c20c41b78012)))) (q (q (q (w 0x8320f7ca3d0796 0x1ac01f41f386fe 0x80e0dd89c880d7 0x436007810d0f4d) (w 0x2002104c9531011 0x7f401f420d801a 0x83e007886483fb 0x88e28e85271109)) (q (w 0x105c15e81c705b9 0x2b2113c2a1050a 0x94c3bb808300e2 0x298c15e81150216) (w 0xb741e7830b044e 0xa8c17c8285047a 0x1c8c15182850506 0xaa421580eb05f2))) (q (q (w 0x5f40c2806f0bd2 0x8f4523422b8306 0x9dc0d18200845b 0x1dda100c07b0546) (w 0xa4c0ba823387e2 0xbe4100830b0216 0x136211dc06f0546 0xdec05281a905be)) (q (w 0x42c11d808901de 0xa8c03782010616 0x89c26c40a58526 0x4bc16f8d1d0576) (w 0x6a41bd8077096e 0x806151828501de 0x89e37f81790eed 0x89c08580df0301))))) (q (q (q (q (w 0x80614982f90402 0x8040bf81750e45 0x29617c806f014a 0x7761f681dd080d) (w 0xf543bb42018546 0x1c8c10081150216 0xa8c17c817f02ea 0x42c1194227814a)) (q (w 0x80617c8201022a 0xdda0c3c1871065 0x45400c879906ba 0x8e439a42338216) (w 0x246c09c823307aa 0x91c0c385af0546 0x1bc08581150546 0x294113820102f2))) (q (q (w 0xaf45118b9c830f 0x8b4038832f14c6 0x1ce437280eb0106 0x45408581870eba) (w 0x5e4151806f050a 0x8ac05282270402 0x29615180a503ba 0x1cd20c3c5af0ef5)) (q (w 0x2920eec7410b5e 0x60c00c40a58022 0x5f43a342018dca 0x3ac06642278306) (w 0x5d43bb422b8546 0x8b607780df0032 0x1ddc0bf80710e45 0x1c439042338e8e)))) (q (q (q (w 0x8cc0ba81790032 0x4cc5c081390216 0x641a5822c8033 0xb0200cc2a3050a) (w 0x6408882850092 0x8641d040498546 0xdd4661422d8b5e 0x21541f989250b76)) (q (w 0x6d411688511256 0x77404b88991276 0x365c07984d902fe 0x84c1c98049025e) (w 0xa141c18a8f1286 0x64088806f0546 0x3bc06f80888093 0x6408880490302))) (q (q (w 0x12615183048033 0x22200cc22b0031 0x42c1518285061a 0x6600c81dd822a) (w 0x6aa0c0c1dd0301 0x21e2109c85308d2 0x2de4100422d8b5e 0x1ce40c080df0403)) (q (w 0x1dfc115875d02fe 0xfc40ee80190546 0x89c10080208303 0x6415180eb01be) (w 0x7740c0830507e2 0x1d72010c0a50546 0x840ba817d00a6 0x294151801903ba))))))))) (q (q (q (q (q (q (q (q (w 0x4fc07181608043 0x296164831280a7 0x20f2067c441019d 0x7c1a040e38b5e) (w 0x132c00b4161900a 0x16bc4074181898a 0x2e445bc86d083bb 0x8060898257058e)) (q (w 0x5bc0b981591581 0x32b402784e300ca 0x120c23f8be506a2 0x13e12b81130036) (w 0x3364128838d1131 0x26c043806502e6 0x2ac67e81650da2 0x13c10082c901d6))) (q (q (w 0x44c568879704ae 0xf140328ac0809f 0x5ac0b1815f0612 0x2ae42f240ab810e) (w 0x1e5c075815b008a 0xf8c04b80ad000e 0x19404382b507c2 0x5b40a08cab18b6)) (q (w 0x44c0328097015a 0x133466c80ab010e 0x2f92022c79715a2 0x4fc36840ab8226) (w 0x1141e2815f0156 0x133466c80870f2e 0x5640ab404595a2 0x5bc0b98ae50282)))) (q (q (q (w 0x3b41a08045009e 0x25c032810f0f2e 0x1b42055c06518b6 0x3b42bb846d06da) (w 0x33f2056c0ab0682 0x1ec07480830252 0x11412b804f0da2 0x1163cb80ab015a)) (q (w 0x1232027c113062d 0x3c56540ab87d6 0x3a616884a4815b 0x98a01ac06f0069) (w 0x148c09641298a3e 0x2e00583b6825b 0x207a000c19d0001 0x55e14282a912ca))) (q (q (w 0x17140acc2d9007d 0x57e13b803e82b7 0xfa0b5c279007d 0x68c01f419d834a) (w 0x69613e803e8347 0xfa100c273007d 0x1ec01f422784e2 0x1fe03f803e80f7)) (q (w 0xfa03bc077007d 0x19c01f407380e6 0x6a60d4803e80cf 0xfa115c2cd007d) (w 0x71c01f42338542 0x7260e4803e838f 0xfa0e5c1cb007d 0xa7c01f41cd839a))))) (q (q (q (q (w 0xfe0fd803e8473 0x7620edc1e103b5 0x7840d941d983c2 0x7ee0f0827e8367) (w 0x6ca0f0c1e1058d 0x8de27984f7046e 0x7ba11dc1590b85 0x91e03d80050822)) (q (w 0xd520ecc25103b1 0x86a129c46f0006 0x21720b5c16b0402 0x12e407a42558b6e) (w 0x4dc08a808881eb 0x11c04441159932 0x1ac0444047822a 0x7c41e425b822a))) (q (q (w 0x9b617e884c84c7 0x4cc5b780dd0111 0x9be5328119026e 0x100417783b30111) (w 0xe141bc84ef062a 0x43e087821084e3 0x1a4416185fd0b81 0x4645b482d10902)) (q (w 0x245c06a4211801e 0x352139c3211152 0x1dfc45c83210d2e 0x9de07e81130562) (w 0x44c05683d70c01 0x115c04440ad899e 0x1dfc468890f0102 0x21ec0dd827704e6)))) (q (q (q (w 0x2c84305880710ee 0x21c42de84c11432 0x2040c879001e 0x8d404440018636) (w 0x2ea11ac5a908a6 0xab457881bf0002 0x19e433f88b90cce 0x113c09040018376)) (q (w 0x6fe36b8ad88243 0x2c4213bcb731729 0x28fc05c84a1036a 0x2e62ac86d711a6) (w 0x9c213cc3610571 0x328408a427d831a 0x9fe30b815a822b 0x3be07781a90521))) (q (q (w 0x9da0d4c5a5046d 0x12c5ca4237889e 0x12e007844f044a 0x7f2112c09910a5) (w 0x86a0efc14d03be 0xcbc14582c3038e 0x35840444277903e 0x5c40b9813f0282)) (q (w 0x89600682248517 0x97402488bb0efd 0x137c43e87ad01e6 0x4ca024c46f0426) (w 0x26442980f3092e 0x8ec1218049100e 0x3c43882251082 0xdd429283308093)))))) (q (q (q (q (q (w 0x2e7a109c00f10e2 0x66610e819904ca 0x14ca12ec5b50091 0x14941d785870836) (w 0x1e0c65942658ab2 0x992147c5590dae 0xa3c33186f30332 0x12c4256877f0222)) (q (w 0x21dc135898b082a 0x97443d83290c2e 0x124109880705a2 0x14941ba84df10fa) (w 0x21c411d82251082 0x1263d68821001e 0x3e6277843301f1 0x12443c846f02cd))) (q (q (w 0x59e0338b448093 0x6661b181a908c9 0x13cc61587490db9 0x2304173859f02d6) (w 0x5ae2a1806f125a 0x15fc2a581fb0b31 0x12ec03780bc8353 0xee01d81b2817b)) (q (w 0x462a1801102a5 0x7ee3aa850b0111 0x84e03580770111 0xc04112c1a305b5) (w 0x8e408c83ed02ae 0x42c06f80cc82af 0x8e4186825a819b 0xb4c112425b850a)))) (q (q (q (w 0x30404442258466 0xc040e6819b0506 0x9dc1e782bd038e 0x16c41198285044a) (w 0x1bc2dc8627011a 0x66e02488628183 0x8cc037830700ad 0x2342d88a7700af)) (q (w 0xb243a340c18182 0x14fc3048313099e 0xd0c61785890aae 0x1c1c37b85b90632) (w 0x71e0c1841f0b8e 0x2820d1c1a30869 0x3ac1c88ce302be 0x1cd403d812f0af6))) (q (q (w 0x1bc42f85c7030a 0x68c3ac40a18472 0x189c0c183591792 0x2c7408980a10baa) (w 0x8e403785e90b72 0x16c42d7817d0ef6 0x21440c280048143 0x215442d841f0142)) (q (w 0x22dc35685af107a 0x117c2dd87010e12 0x2bf2002c3e50182 0x5c262833b054e) (w 0x55c306836b167a 0x1dca050c06f067e 0x3063a8872d008a 0x33611580cd04b5))))) (q (q (q (q (w 0x5a0abc5f5002d 0x28209ac135017e 0x28653b80050b62 0x60c39a82470eb1) (w 0x154c356877b030a 0x16ec3808709116e 0x1e942d880cd1006 0x1405088510a42)) (q (w 0xf942d7883d10aa 0x28604f8090800b 0x2820d1c239024d 0x28600285b10b5a) (w 0x183c00180571005 0x2842d88a7710a2 0x15e00285af107a 0x5a050c61502d5))) (q (q (w 0x28453b416b813a 0x5a002c00500ae 0x15e102811306e6 0x28605f81f7002d) (w 0x77a05fc5c706dd 0x8e421a81fd0392 0x8040a641cd80fe 0x8960c187588403)) (q (w 0x140a880cd0399 0x7362d787a50b62 0x63e03f8239031d 0x7343ac818310a5) (w 0xbac53b41cd8b5e 0x77c02a83b90126 0x8e403f815103fa 0x4da002c0050b62)))) (q (q (q (w 0x140e6405583e6 0x1122002c5b1019a 0x2dc1ec823f07c6 0x183c05e40b7810a) (w 0x4e40848212817b 0x2cf426a8016819b 0x962084c33f0c1a 0x12ec16541cd850e)) (q (w 0xbac049896083e7 0xc3e6883d0ef6 0x8e448d82808007 0x214c0c181850e6a) (w 0x214c0be877b0b62 0x5d43bd40938b5e 0x2fc34784d90467 0x1403785b90c1e))) (q (q (w 0x29dc2d780930b62 0x120c1b881be800b 0x2fe27789a68127 0x6fe66783190af5) (w 0xe2c02785a900a1 0x7a40cb82a4847f 0x7a60da82510436 0xe7c20c823f002d)) (q (w 0x8fe18080eb15a2 0x49211ec23d0769 0x16c40104125861e 0xca123c5af1006) (w 0x87442a81bb0252 0xce46718ccf047e 0x20f4050841f038e 0x1d641648387073e))))))) (q (q (q (q (q (q (w 0x2c7439a81130306 0x1bdc0be81850ef6 0x1c2c383869d0d1a 0x215c03785e90b76) (w 0x1442d82470a52 0x16bc42985b110be 0x18042d1823c8067 0xce2d680328253)) (q (w 0x16bc03781f310bd 0x11a019c5ad0066 0x1cf4415404794ca 0x246c0be877b0e6a) (w 0x6140c187590592 0x16bc42985b110be 0x16c400c41c78b5a 0xc4014019838e))) (q (q (w 0x183c01988510032 0x71c2dd870b0d1a 0x142d7885b0a52 0xe2d685af10be) (w 0x762002c0d50041 0xc0200cc49d064a 0xce57e81090ada 0x55a050c1110141)) (q (w 0xa005c00b00e2 0x222001ca7716ce 0x2cea033c06700e6 0x3c4044407381da) (w 0x16c4026800281ab 0x17d40b580b481e3 0x55e21980168213 0x4260d285f50212)))) (q (q (q (w 0xbcc1a289d70bcd 0x2044022872c82d7 0x71e20f8cda808b 0xa2a0ecc06f05e1) (w 0x1bc041808519c6 0x88c006884a83e7 0x8fe076875e843b 0x13ca123c2d104dd)) (q (w 0x23042cf8c2b0076 0x464123403b8a86 0x16044ee85bc848f 0xee30b803a84b3) (w 0x2da12dc3231965 0x4fc0338089006e 0x82c67e816302ce 0x1bc042815f0622))) (q (q (w 0x12641238806806f 0x58e0dd827280cf 0x18643ca84390379 0x91e24c846282cf) (w 0x4145308a41002d 0x186c6a441058c36 0x95207ac10501ea 0x41625984b9037a)) (q (w 0x311c12f805b0e81 0x156434b86f3068e 0x874191825b0192 0x73c4078483110a) (w 0x2684425811716fe 0x113c1a481a718ea 0x41444d82fb10ba 0x2ba02dc76501ea))))) (q (q (q (q (w 0x33d207ac0c90326 0x15340c04105844e 0x60603788e50036 0x16fc23f84910e61) (w 0x1bc67d80308327 0x69e57d87308063 0x5a0dec00d04a9 0x1bc10d41cf820e)) (q (w 0x87603783088437 0xc0212dc06f05b9 0x1bc23c425d80de 0x9960378b3884bf) (w 0x3112137c06f0795 0x1bc196427380de 0xa0e037841884ef 0x18c2142c06f14e1))) (q (q (w 0x1bc62a428780de 0xa3e0378cfc8517 0x10a149c06f06f9 0x1bc08e404380de) (w 0xa7e0378ce2823b 0x7e2150c06f0679 0x1bc27141f980de 0xaae037835e854b)) (q (w 0x6a156c06f093d 0x1bc49a401b80de 0x1860378060855f 0xba0f7c06f03dd) (w 0x1bc0f4402f80de 0xce037803283d3 0x113c2df81070655 0xac6070821280df)))) (q (q (q (w 0x16a15bc0b90de5 0xafc2da88a10b6e 0x9545f08d3880b7 0x16e3b2805b1146) (w 0xade2ac82b70b0d 0x20c1fe88991065 0x7ac09f8ac1016a 0x274334816f1356)) (q (w 0x84a0f5c113099a 0x37609b813301ba 0x16dc02d8c3910b9 0xe8c22b82a480b7) (w 0xb145c888328267 0x874091821a826f 0x67405b4123820a 0x414091821d02be))) (q (q (w 0x16d444340b78106 0x4820afc00f020b 0x16dc42a41218c16 0x84210ec00f033b) (w 0x84622781190f46 0x16a15cca191005 0x2fcc64a42bb8476 0x1ba15ec44f001e)) (q (w 0x12640be878b0226 0x6244fb406f857a 0x1dcc379811311a6 0x204c404817d038e) (w 0x1c5c0378a19001e 0x12644b6406f801e 0x71e037821d0313 0x71c15ec5b70571)))))) (q (q (q (q (q (w 0xc64023406f80de 0xb4405c8697199e 0x1d7440382fb0232 0x21c443e80670932) (w 0x3c38b810d00de 0x19e0b38494808f 0x1e2a037c00f033a 0x59c48381ff02c6)) (q (w 0x12644b68499089e 0x1be02d82bb00de 0x11c03780670579 0x642023c05b0576) (w 0x21dc0c187631872 0x12540b3819080df 0x11e023806f00b6 0x1be3bf816310f5))) (q (q (w 0x57c0378be10389 0x2a4443406f97c2 0x6fc14a80ba8153 0x168404986970cc6) (w 0x1c5c08988d1099e 0x2a450e817d1666 0x1be007818100de 0x201c054c17d0ee5)) (q (w 0x171c30582d1015a 0x8444fd40b992a2 0x1be03780b9057a 0x2e630984bb09cd) (w 0x3c037809f0929 0x7c4090819080df 0x1e1205dc06f001e 0x2ec44e817d069e)))) (q (q (q (w 0x11c05c806f10ee 0x1ad2023c2bb00b6 0x10943bc8b7914ca 0x19c254406f82fa) (w 0xb4415b806f1082 0x213c24c88010232 0x3c4218717021a 0x9b2033c84904d6)) (q (w 0x1a5c05681bf0c16 0x44c46880930b42 0x1c5c0be8779163e 0x17a4424800f1086) (w 0x2132037ca191002 0xefc3bc809f02c6 0x200403788410c26 0x210c42480671432))) (q (q (w 0x16c00782bb008e 0xa841b088ec808f 0x234402b85a508ae 0x19e006821c80af) (w 0x302037c00d0311 0x1bc0be81850306 0x16f426d86231432 0x21f424c880680df)) (q (w 0x2864037843f0292 0x19c2da800d0322 0x5f406540678476 0x2040338057001a) (w 0x3044305805703a2 0x8ec2e185bd00ce 0x285a023c05b008e 0x6a202bc5b513c6))))) (q (q (q (q (w 0x179c1f483fb015e 0x185c2a4897f08ca 0x19e23380ed001e 0x19c037c5b51161) (w 0x324009846701da 0x2e5411b804b0b7e 0x44c11d800f089e 0x1e02009c05703ea)) (q (w 0x278c0e2404b82fa 0x4e590848f0026 0xeec0fc83670729 0x1d9c03e8445166a) (w 0x16d40c281830e86 0x278c23a801313c6 0x182009c05b008e 0x2bf2023cdab1a52))) (q (q (w 0x10246ab40578516 0x14bc147405b92fa 0x226412b808880c3 0x2d451083fd07fe) (w 0x1ec05b82270396 0x1d4a033c28f0136 0x4fc069816d0b4e 0x1c4c09b855708a6)) (q (w 0x19c135852b03c2 0x1d94076828f0136 0x1e1c07e87410306 0x5f455a8185110a) (w 0x129c4258953083e 0x86445183230552 0x226c009886b1142 0x228410c800d09b6)))) (q (q (q (w 0x741d240678026 0x2db433c86a7052e 0x14c44cc401d86ea 0x26ec0e186610dc6) (w 0x74442851706e2 0x11ac1ab803f032e 0x914128841108a2 0x8541208a3d0212)) (q (w 0x694147807b00c2 0xaa425381850e82 0x3f403385810926 0x3b455a810301fe) (w 0x60c3b288a10432 0x136c46f87871096 0x76451801310d6 0x285410981091ab5))) (q (q (w 0x19c00e82f301ca 0x1d94450821901da 0x21ac46f87870306 0x232a00ec8a30026) (w 0xa3c5c8820b0366 0x7844428d5b01da 0x60c3b2801d1b1e 0x2ad446f80fd0f0e)) (q (w 0x228c154886b1096 0x19c00988a10432 0x4c4508219001a 0x1b14269401d8b6a) (w 0xa1c3d5816d0922 0x1d0402d81d30136 0x31a40c28277050a 0x254c442862503b2)))))))) (q (q (q (q (q (q (q (w 0x228c0be87870222 0x212c26d886b1136 0x2c14002403f81da 0x228401f8218800b) (w 0x203c0c187650b6a 0x35201fc013003a 0x1c46d4405b81c2 0x9ec2fa81a680c3)) (q (w 0x19e0768d4d014e 0x5b2040c3330701 0x9dc10d80970282 0x19c04180851066) (w 0x46c0308081051e 0x44404c885d01da 0x5f40c287870e82 0x4c435801d101e))) (q (q (w 0x60c3b2803f09b6 0x51c10d401d837a 0x5cc0b887310136 0x10cc059403f8cd2) (w 0x3b40f981228103 0x1ec10c8027006e 0x34a40438122810b 0x864042803701da)) (q (w 0x6143a0830300f6 0x4c00e817d0f0e 0xde0c1876509b6 0x4dc19c809b13dd) (w 0x6143a08027051e 0x740f0817d0f0e 0x4c10c80ed006e 0x253a01bc1830eca)))) (q (q (q (w 0x924057882907c2 0x1840508a0d010e 0x46c19b81ad0136 0x1d043c38027051e) (w 0x3b401b818502fa 0x4c00e82190b8e 0xc0c0c1876509b6 0x1ee03d8108806f)) (q (w 0x7403d808f0755 0xdc0c1876510d6 0x1e1c0c287410026 0x95c09b407b82fa) (w 0x20c033408581da 0x11c0c2874100e2 0x1d9401b817d0f0e 0x34a2023c01d0306))) (q (q (w 0x20cc042813f17fa 0x3b41628047059e 0x1d040c18765003a 0x7840be8787030a) (w 0x4c43583ab00f6 0x7402b8302808f 0x11c01b81830eca 0x112a00ec255001a)) (q (w 0x13b43ca897f1336 0x1e1c1178303006f 0x21e43b2804782ea 0xf6c10f4057803a) (w 0x139420882e50b06 0x12b425786a70de6 0x88c2ac80fb0942 0x175417088850162))))) (q (q (q (q (w 0x39c42e80570c3e 0x21ac44d88311096 0x228c00e88790026 0x15c00683aa80af) (w 0x2172033c01310d6 0x4c43580e7008e 0xc0a023c01d10f2 0x11e02380718c1e)) (q (w 0x7443c80670eca 0xe7409e830280f7 0x19e00e806700f6 0x8bc2768795169d) (w 0x84c167817680f7 0x315c03385770d2a 0x4c407886b1146 0x13b41f08d3e8107))) (q (q (w 0xd74041807109ce 0x95400e887900ce 0x1854110842680cf 0x20e133830280e3) (w 0x95400e887900ce 0x2acc158811480cf 0x19c42e82070456 0x4540858212810b)) (q (w 0x8ac42e808501ba 0x2172033c5b700ce 0xdd4101408581ce 0x39c156885c810f) (w 0x784009886b00ae 0x7443c804700ce 0x11c1568764808f 0x11e12a806703c2)))) (q (q (q (w 0x11c00e808310f1 0x11e009886b010a 0xe9a02bc525010d 0x128427284111252) (w 0xb8444280b10ab2 0x21e4033852b10d6 0x226c4518013003a 0xc6437340859096)) (q (w 0x1402d846503ae 0x1ec250846d0162 0x214450861f09ce 0x7443c804700ce) (w 0x226c42e88a30026 0x5d43c381111096 0xb844424085808e 0x18430f87411542))) (q (q (w 0x212c435811b00f6 0x11c1ae88a31136 0x164009801d10f2 0x1417088a080f7) (w 0x19c19384b10162 0x228c023884b003a 0x5da002c01310d6 0x143c3811100f6)) (q (w 0x226c02380850eca 0xbac01b400590ba 0x21e400283030c1e 0x162db885d003a) (w 0x21e4073808310b9 0x4c4358005003a 0x254c3ab4005837a 0x763b1875f0ed2)))))) (q (q (q (q (q (w 0x1d1439c89530e65 0xde39b873f0e76 0x4c00481830039 0x240248005001e) (w 0x18f414f401d8026 0x5f43a3804781a2 0x1400e860b0306 0x1bc00ec0130336)) (q (w 0x1400e847480cf 0x4c061401d80ce 0x340554067800a 0x221c002800f0026) (w 0x1d62037c005001e 0x4c3ad8493001a 0x66c00e81830b6a 0x52421f401d8026))) (q (q (w 0x16d426d800500f7 0x136c03d401d803a 0x3b4109813880f7 0x742bb808382b2) (w 0x33406e4085800a 0x24e5e68198810f 0x2ad43c08d991011 0x12a04bc00f02fa)) (q (w 0xda04dc00f0526 0x25c07e82a5030a 0x15dc30588890136 0x3c11f8bf30b7a) (w 0x4c0cd814f000a 0x300c11a4037803a 0xd344098bf3012f 0x162204dc14f000a)))) (q (q (q (w 0x23945d2853f0de6 0x254c20f8c3b0136 0x147c135800506ea 0x1de40768d98813f) (w 0x66c0be80931002 0x1400e84990026 0x140618085006e 0x23dc42740a18026)) (q (w 0x21400e80a10126 0xc7c3824093800a 0x17406d8633112a 0x40c02b80ff0002) (w 0xdd428f861104d6 0x32742c44001883e 0x6c47284a10a7e 0x21fc04f80010136))) (q (q (w 0x147c0498953083e 0x740a7800f006e 0x9ac00280c30926 0x6e009819b010a) (w 0x30ec40880e90289 0xde007888706ea 0x3f400083f51021 0x221c249814f006e)) (q (w 0x60768893001e 0x401bc00d1099 0x74042819b0036 0x600980050186) (w 0x2ac012895100e9 0x124c15c885f001e 0x140ac80130186 0x6c07e80dc8037))))) (q (q (q (q (w 0x6e002801d02b2 0x1d43bd860b008d 0xae400d849902fa 0x442f80ab10a6) (w 0x140618493001e 0x3442440018026 0x3b404b401b9b1e 0x9400d880c804b)) (q (w 0x2fcc2de89dd0106 0x220c43b885b0aee 0x124c00e800f0002 0x1ec00980050186) (w 0x213a000c5b5000a 0x264033401b801a 0x179c188803a803b 0x42a180050c2e))) (q (q (w 0x44f18004804b 0x21a01dc00508ea 0x56c002404781da 0xd9402388b080bb) (w 0x16d400080050c2e 0x2d0c42f404780ba 0x402381590b6a 0x237c4044047800a)) (q (w 0x3c44487811432 0x1e2446f881080cf 0x185c50c85b500f7 0x4009800900ba) (w 0x304c409405d800a 0xdd402e878b1432 0x11c596800500ce 0x1d7a023c0130012)))) (q (q (q (w 0x3c0238183004a 0x140078105000a 0x363c0228d02804b 0x1160098009030a) (w 0x1d0c5bc805b1b31 0x11419482d10c2e 0x16d40c280050002 0xae2012c047004a)) (q (w 0x11600788551b1e 0x12e002800f0095 0x430b83290151 0x286403d405b800a) (w 0x16d40098009000a 0x940258d8f00b6 0x240238005008a 0x96400040258026))) (q (q (w 0x2c8401285b5000a 0x6a012c0050002 0x9fc01b4045894e 0x942da80050002) (w 0xdc0cf815a806f 0xde00280010b02 0x11600980450011 0x14007806f1085)) (q (w 0x944dd801a808f 0x11402380370376 0xca4106401b804a 0x4012801b0c2e) (w 0x28644084025800a 0x16d4002801b004a 0x6e00280011642 0x4c00482d510c1))))))) (w 0x3c42a82b90376 0xdc00d8b21000a 0x7401d8001000a 0x18b62))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,17114497145),(4,14362280022),(5,5172611201923062650468948386029620),(6,1745097),(7,2040039),(8,9335137999664616996916),(10,136355548889173),(11,14631420108),(12,9408924972108479905833),(15,139102516093015),(16,1499188),(17,1139528367697166352),(19,9335169481426332737656),(20,8744716073670656098356),(21,117658213949526),(22,139104932995124),(23,14295687220),(24,61662153559838706535473296),(25,1148557009375387700),(26,127008492937348),(28,9335070434673411792948),(30,76171181955672715442585733),(31,5030587288745284311781628219367544),(32,139649050722388),(33,1040448625132511284),(36,15033172055),(38,14430150708),(39,1148536116573946015),(40,1139508573870653492),(41,846764151657357364),(42,905324690842648628),(43,255041945181172799619887079432),(48,1116972981668618360),(49,1062973771168653364),(52,1040445876621942919),(53,9195020328),(54,905309846831792274),(56,9408956502805711151224),(57,959379433189515409),(58,1144053407936053374),(59,9195003944),(60,64381166666242057993084980),(63,13490004008),(64,596749668373782659737754763409),(68,9798992004),(70,116560447348790),(71,1148538315798208669),(72,16912449588),(74,116556622135398),(76,712789),(81,572023680109625399),(82,76473708756679523212435508),(94,140204712927447),(95,139103724740809),(97,16711860310),(98,17181909044),(99,968375084887711879),(103,1139543212849635529),(107,113949781466451338357882935),(108,42540468493656437207741907895025860660),(111,10000425012),(113,116561655308360),(117,10537312308),(119,846777893941313576),(120,17114521721),(121,14295408692),(122,69520614221766711202349190),(123,7859051652060552429701),(124,633898146676437106567666909329),(131,120410952949910),(135,10671546500),(142,1040453574142976132),(143,139654620758101),(146,64080447983982726102556724),(147,117660092907572),(148,633902377916765206679555047476),(150,4686017990757190131753),(153,69521167628599119857221777),(154,77076954019223093254529174),(155,5030493191700665568022053455536248),(157,136353804877910),(161,1139543211977130070),(164,16980582625),(165,116010960257179),(166,828759099466383400),(168,11073388584),(169,72846562344937013403631668),(170,101166076813364),(171,1085487370991141009),(174,132506654974153),(176,1139528365683712054),(180,5132006764404184204552635950334004),(181,111230621276984458475077693),(189,132506654711860),(195,116558836736030),(197,138554573168781),(198,127008023060627),(199,110511455109160),(201,74961333861926786275917944),(202,136353804877944),(205,15034138720),(208,1117010915222388856),(209,117653515960360),(213,16912130100),(215,11611185204),(216,11074052148),(219,9408956451672380342358),(220,31133049917342388060495894),(224,4685981958111276490793),(228,96218475716648),(229,127005338427432),(230,846779546632224820),(231,968387183273828502),(237,1035927981531652137),(238,136351656353846),(239,69520023849405603923410984),(243,1148555357825917087),(244,49185310210178036726575789556455833641),(245,345768095220773438244471735408773624299640),(247,631422265490737414931649462324),(249,77077212070959999410643085),(251,9408771827179013193873),(253,1085491219684466834),(254,828753601908244520),(256,8892159402077714448424),(258,118211393167519),(260,569507428882049346893318266934),(262,117110202761270),(263,136903559790678),(267,138552828133500),(268,1139547059529613432),(269,12483674284),(274,116558702321748),(276,12013690932),(278,136354475016277),(280,9445872477611964604468),(281,116558836432925),(284,12415565864),(285,2039848),(286,801735851965055028),(289,16711622708),(291,64077754453064151814561833),(293,206716306792489),(294,136350046027873),(297,9334597489634342150199),(301,103915527053364),(302,139100905914420),(303,981902929958609095),(304,1013428127752904905),(305,9334953287748799856712),(306,1040453574142902404),(311,77077913128300693647663156),(312,9372026980363044200594),(313,1139540459775164573),(314,14295867540),(316,132504910110856),(318,1144046262251348169),(320,828749752543879220),(321,9408623198495705374772),(324,846774597487591476),(326,117661972242518),(328,846777896022474804),(332,103916265316404),(333,101715899752500),(334,9335034403677772824780),(335,140200551743647),(337,12416639028),(339,139100906020916),(341,117106982027316),(343,968384434159108228),(345,76775054655261157344133270),(346,7674561686727914750087),(356,139100905775156),(359,1116980128896811128),(363,14295908404),(369,16643711061),(372,74962182358064795186700327),(374,14698586164),(378,118211393142943),(391,1022420481855488052),(398,1139542655241158743),(402,140203907670151),(428,9445881505701604614294),(429,968361341596360756),(444,130857387614409),(449,1013423726283423879),(452,118207835955252),(456,81922609545268),(459,139652204839033),(460,1035945575462789254),(463,140204712763580),(468,116558702518300),(469,136353669906519),(472,77078245336349749439611014),(489,1153060607525888052),(494,950360687451996212),(495,1153060607123234868),(498,123159530381408),(501,1139537163924217958),(503,136353669947512),(513,139100503121972),(514,16644735101),(518,227057674862647),(529,1139537157682937943),(534,1148554806526181472),(539,1139511871801630772),(550,139103388934196),(554,1139511871331786804),(556,124258303909940),(574,136354877718613),(578,8523364151436311257238),(579,123709488226449),(580,117111143039124),(585,8322211925),(588,572019281995685929),(607,1148557008704381135),(608,2039860),(619,9372026980363044241609),(622,138555175993429),(645,123709488177287),(743,1148548761762881695),(762,8892253978219175354504),(771,72845455396146612872118417),(821,3547433),(833,8301967182756440096913),(838,3547447),(842,14295474309),(846,3547457),(873,3514721),(891,3481969),(898,3837386676580274069545),(920,1117012568181407864),(970,17181712591),(993,119861063303365),(997,1139543211977023664),(1011,572008833883758614),(1068,106390158108042179981795401),(1094,117112150016197),(1100,59847953106111429574983815),(1124,16846069908),(1125,139104396042404),(1128,140202162667679),(1131,954846142989500446),(1135,69824827285535),(1160,210015244501047),(1167,163281637924902),(1189,140203907670214),(1192,140204713124024),(1200,1153061707440586911),(1201,83021986971678),(1204,1720444883154165815),(1205,110510986133649),(1208,1121512867863625780),(1210,170432825581606),(1222,3449161),(1225,572008833883758630),(1229,9150598490336890331256),(1237,76774980719648479999344782),(1247,188570405363750),(1265,16980582641),(1266,103364630290565),(1283,139104395755684),(1290,986391683158745236),(1292,2039991),(1293,936828446616682629),(1310,8892267488468435869832),(1313,136905372737720),(1339,16913170553),(1341,8855473099851636269140),(1366,138003005079700),(1371,1080973869852729385),(1379,139648446742625),(1384,1139531116677685405),(1391,9150589481488032718968),(1401,108312969494662),(1413,139104060145851),(1418,1153060609002537147),(1426,8855446076609772716231),(1437,923341288241266833),(1440,9445881521099196719263),(1444,12101960372664677203976),(1445,12102005474083973177412),(1459,17114833137),(1479,15839584420),(1481,15839584452),(1496,137454457340082),(1504,16712081633),(1508,9445881505701805940886),(1512,1441221703773904944),(1521,82473305383045),(1537,1745029),(1538,136349911810079),(1544,17114800353),(1557,139104396001444),(1600,140753663434897),(1608,130857387704455),(1627,4686017987458655248425),(1632,1697926885419704361),(1638,13577312604388730732585),(1639,1441214007326769193),(1679,9150598493085333971064),(1684,9408956492908697215096),(1687,8818584112558756847766),(1694,132504910110884),(1695,9408956494009484279928),(1703,1085494517682479270),(1709,136349106503777),(1714,9150296695277598728215),(1728,136349911810145),(1734,139104060399804),(1735,38387195238940657974698025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601695 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x5a002c3eb110d 0x3c443e40138966 0x584408401b90c6 0x21a4078889e803b) (w 0x20fc249883c804b 0xee0018074806f 0x213a022c263107d 0x2182023c83f01e2)) (q (w 0x115c130404b8006 0x21b202dc4d704e2 0x73a02ec19b0286 0xde2033c113040a) (w 0x45c13282b30816 0xbd2003c385000e 0x2234233406f8716 0x2cec00b407588da))) (q (q (w 0x4026407b942a 0x2162968cb68107 0x407980430261 0x13bc5c9806312c6) (w 0x740be8085000a 0x49c151854300ba 0x68c006845d008a 0x40418091003e)) (q (w 0x145b3886e800b 0x40418091003e 0x18941ef802a800b 0x7600084db0bd2) (w 0x10e00082c90bc9 0x7443785c70056 0x1c1c37b8ccd0a7e 0x14b42dc841f0b76)))) (q (q (q (w 0x117400f8869008a 0x10c1648028803b 0x5d43be40298002 0x1d4014875b0706) (w 0x300c464846d0556 0x1400e819b05ae 0x244079801f0346 0x160008083001a)) (q (w 0x8e400ec3dd05ad 0x7e00080f302a2 0xae000802d1095 0x14c2b48c9115e5) (w 0x360400082c904e6 0x13bc0bd88cb1726 0x237c2a188850f0e 0x7c006802b1b1e))) (q (q (w 0x100c6c0402b8002 0x44f1802b101e 0x18941ef8d808057 0x401585e909b6) (w 0x21240e08842805b 0x614140873a808b 0x1146c788df0f02 0x2032022c001094e)) (q (w 0x11450c820d0412 0xac016800f0486 0x400f800d01e6 0x9c69481f28057) (w 0x3cc1648b3b02ca 0x18c16740278002 0x153c0f38030805b 0xb241cf80270e62))))) (q (q (q (q (w 0x42e3808f0086 0x228c0be87871b02 0x72013c0090056 0x9c12189510082) (w 0x24079845d0056 0x12fc442401d8002 0x40419088a30372 0x203c1c1878711be)) (q (w 0xaac017884b0052 0x11b423388c91806 0x740cd814900ea 0x2400680f3003e) (w 0x24404180050002 0x8f414140058002 0x8200ec5a903ce 0xa9c58a40278002))) (q (q (w 0x16b400240298002 0x20c2d680088057 0x403c402f800a 0x1ec69780f88063) (w 0xd5c5a585168083 0x13dc2b481d5147a 0x212c020829904b6 0x18409b84ef001a)) (q (w 0x10600080f30062 0x10e00081b101ed 0x34bc1c782e912e9 0x2d22022c2a900f6) (w 0x7941ab85170822 0x13dc2b481d5147a 0xbcc14c825b068e 0x18841548041008a)))) (q (q (q (w 0x142ea85e909b6 0x13bc006884b0646 0x1840218089026e 0x10600080f30062) (w 0x216466785d71999 0x10444d852b083e 0x363c0c188850eca 0x1a344c686f70da6)) (q (w 0x1e1c3a080fd0d3a 0x1c6438d871d1096 0x16b40c287e70e3e 0x237c253832312d2) (w 0x11ea020c005001a 0x13942508d1f1aca 0x22141ba81bb137e 0x5c217884b0646))) (q (q (w 0xaaa022c00105da 0x427786951922 0x26ac2c7802c80a7 0x1d0404e80810c0e) (w 0x1e1c68f84eb02fe 0x5ec029876502ea 0xaa402284ef0ace 0x10bc006802b0bd2)) (q (w 0x3cc13a82ed002e 0xb600080410092 0x1754016861f0f29 0xbb400b80050bd2) (w 0x10402480f304ea 0xb600f802f0002 0x1940f785f502ad 0x2c08780310112)))))) (q (q (q (q (q (w 0x404780f304de 0x2ab42b98b408017 0x23c03d87c304b6 0xdb401e402f8002) (w 0x52c1148bb0807b 0x7dc0b780890bee 0x173c04e80f317c6 0x22020c0010ae2)) (q (w 0x66a004c001009a 0x1392022c46f02fa 0xbb40bc87411336 0x9d44518d3f0002) (w 0x11600080f3008a 0x108402f826900ad 0x1d040058d808093 0xec2005c8a30092))) (q (q (w 0x252c19280191192 0x3cc154800b110a 0x1143c388a31096 0x4006846f0336) (w 0x2cec59288988017 0x7cc12d81db056a 0x122200cc0011792 0x34a403983690532)) (q (w 0xc409780890032 0x1d0402c8043059e 0xaa427e804900ae 0x1d942ea862701e6) (w 0x34425841f0306 0x9ac002846f0336 0x36200cc0011136 0xf0c26885710252)))) (q (q (q (w 0x22140c28741005e 0x189c0c187650032 0x142ea819b0016 0x1e1c23788a301e6) (w 0x72005c001008a 0x407982d71192 0x4ac0d8803c8033 0x103c2fd8683059e)) (q (w 0x266c140809d12c2 0x13f41cc817f0e82 0x347c00680050baa 0x641c1876500e2) (w 0xbb407982750e62 0x62c50d400d8002 0x258402082cf00c6 0x5fc3a0899b013a))) (q (q (w 0xe0c006888509de 0x347c39880190eca 0x2c176827500e2 0x2423780450f0e) (w 0x3cc00f802b1146 0x401680050baa 0x262ab840c800b 0xac0028021101d)) (q (w 0x1600084c10002 0x8e2005c0010981 0x1dc0ef400d8002 0x73410d40198112) (w 0x7f411881c904ba 0x76000806b029a 0x3bc0fe81cb04b9 0x74044801900ee))))) (q (q (q (q (w 0x89200ec00102aa 0x10dc6c080050b5e 0x400681510122 0x7c0028404803f) (w 0x860d5885c803f 0x116403380070111 0x4277815d031a 0xae0028a76800f)) (q (w 0x218441e808510a9 0x24401583ee805b 0x1dea017c001000a 0x128425584830226) (w 0x6ec38283711326 0x218442a83230a46 0x1c00280318b5e 0xf6002808d09b6))) (q (q (w 0x92c00880090e01 0x14430883d005a 0x2c2c10d40098002 0x5ec2b482990083) (w 0x150c00280111196 0x16bc00440438002 0x26002803d011a 0x64c2408389055d)) (q (w 0x281c2d283670342 0xf60008c2b1a7a 0x9e41dc8d8d04bd 0x356c2a1807d088a) (w 0xf6000803d0532 0xb2414485a71855 0x1166c0800101d6 0x6c40d0829b0265)))) (q (q (q (w 0x10c0c28741008a 0x2401e8d810002 0x82004c01f005e 0x1400480030066) (w 0x1c01840098002 0x23426d80050006 0x16bc0164007800a 0xc2a18b8f005b)) (q (w 0xc016402f800a 0x15a412e8040805b 0xbc0d7802d0022 0x1c002802b0a86) (w 0x1e002808d0002 0x4002801f0042 0x61406387408043 0x10dc22a81b10112))) (q (q (w 0x846c0800101d6 0x4ec00f8009000e 0xd6c0364007800a 0x26000811301d6) (w 0x14001827d0061 0x141468007003e 0x333c20f816a8043 0x1a742d7883d10b6)) (q (w 0x16ec38386f70e16 0x18941918005156e 0xac00284db0006 0xb600f80070042) (w 0x2b1c017c0010149 0x11c20f8ccd0a7e 0x136c001802d113e 0x2adc2dd87070dee))))))) (q (q (q (q (q (q (w 0x1c010802b000a 0x86002808d003e 0x5f43c380091b01 0x7a2004c02110d6) (w 0x1bf401f81eb0cd6 0x15346668adf002e 0xf4c030853f0a9e 0x1d94075835b005e)) (q (w 0x9ac0c287410306 0x136c2f486251136 0x16cc04880010226 0x2174295817d0f0e) (w 0x444d841f000a 0x8f42d488d08057 0x21ac267811306b2 0x1d94126800101d6))) (q (q (w 0xb626d86270306 0x13c242806101e9 0x61404585a90e82 0x4d40d8829f0512) (w 0x6dc1cf8089002e 0x3ac1648ad106b6 0x3604000886b0226 0x228c016817d0f0e)) (q (w 0x21ac004884b0056 0x1e00f80070042 0x972004c1c903f9 0x64187806b0402) (w 0x5440aa88cb1856 0x3453b80178002 0x35c211401f800a 0x8619185bb1982)))) (q (q (q (w 0xa745e882f31b19 0x78c38f8d4f0d3a 0x5744c98911036a 0x129c01085230846) (w 0x16b410b85430646 0x82015c00508de 0x85c01580370a5a 0x23423780050b5a)) (q (w 0xec53b4021800a 0x14237801f0042 0x10dc1124021800e 0x11bc00282170926) (w 0x16b4000823902a2 0xc7429480a28057 0x11bc00285ad042e 0xac0468397094e))) (q (q (w 0x1400180070042 0x2c00380050756 0x1409282908007 0x124c06140078002) (w 0x7c2918cb68043 0x290a00fc0050096 0xae000800512e2 0xa410d85690021)) (q (w 0x5ec00280910c36 0x7c42a85ad0002 0x216c429802b10ba 0x5a008c003000a) (w 0x37a00bc0010472 0x4114401f8002 0xb600082c88057 0x312017c00104b9))))) (q (q (q (q (w 0x422640318002 0xee0008458806f 0xe201ec00102d1 0x402840398002) (w 0x1060008152807f 0x5ea021c0010121 0x41c840458002 0x1260008242808f)) (q (w 0x542026c00101d5 0x40aa404f8002 0x14e000818e80a3 0xca02ac00100a9) (w 0x142c00c40018002 0xce027800d00a2 0x64017806b0011 0x13c0068051000e))) (q (q (w 0x2c00b80148013 0x86a00bc0110086 0x93c015801f007e 0x1f2c06781fb0052) (w 0x664f1822d0c36 0x7b200fc61b1901 0x1d04134805f123e 0x16bc4258525003e)) (q (w 0x6ec1918019045a 0x44249805d13c6 0x5e00b80430006 0x21dc2d781491135) (w 0x440218003002e 0x278c000811e802f 0x10c001849300ba 0x226a000c0170022)))) (q (q (q (w 0x21dc012889f1822 0xc24980170002 0x600885b30022 0x5e438800f0459) (w 0x6600080110006 0x11402085690435 0xa45e0847d000a 0x16cc02185430c36)) (q (w 0x6600880010032 0x2e3c00e85dd000d 0xd2003c04f001a 0x1344f28b3b0026) (w 0x3c00a4013890e 0x4400080191106 0x1400183e48003 0x20345e081dc8023))) (q (q (w 0x44018003100e 0x126400b4001800a 0x4411d8878802b 0x5400040118006) (w 0xc008800510a6 0x1e02d80068023 0x10c00380330011 0x442f480010b02)) (q (w 0xfba004c5ad000f 0x1c00480050476 0x2600280e2800f 0x5642a8a7b0259) (w 0x400285810b5e 0x5244424017800e 0x1c24c80008033 0x5c00880430032)))))) (q (q (q (q (w 0x4740838038802f 0x13bc08984bd00de 0x17a402d80088033 0x2600085810022) (w 0x16bc39a80130eb1 0x333c0bc82f302ea 0x14125870b0d3a 0x1c00083230022)) (q (w 0x61a004c0170012 0x4400b80050032 0x1d02004c0430012 0x3c01681790026) (w 0x2400c8787180a 0x4400b800f0086 0x126404a85ad0013 0x40048007000a))) (q (q (w 0xea402a8232800f 0x20f4006805300fe 0x2172004c5af000a 0x862006c0050476) (w 0x1c2d982170042 0x26004800d000a 0x110c4b58069008d 0xf41d4817f0046)) (q (w 0x214446f877b11ae 0x13bc05f80370076 0x442c08217002a 0x20f400380090002) (w 0x362d785ad000a 0x21aa007c005048d 0x3c24c8099041e 0x40038009001a)))) (q (q (q (w 0x14003828c8003 0x241298a768013 0x6540008003000a 0x60058007000a) (w 0x21e2003c04b10b9 0x16bc00340098036 0x10a006c0050002 0x1400380bd0b66)) (q (w 0x228c43580030012 0x1c1718001001a 0x10b2003c001000a 0x1442980490b66) (w 0x1c001800110fa 0xc430c84dc8013 0x4001800510c2 0x2460880070012))) (w 0x2c0ee4001800e 0x9c00080051006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h64 h76 h108 h110 h114 h116 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2601695 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4053,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1041 u116 116),(R u101 Z1987 101),(R Z3258 u123 123)⟩,⟨⟨Z190,Z4149,Z190,Z190⟩,(R Z1230 u96 96),(R (R Z2220 u108 108) u123 123),Z3570⟩,⟨Z531,(R u32 Z1516 32),Z2613,Z3858⟩,⟨(R u16 Z792 16),Z1797,Z2859,Z3974⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),Z2029,(R Z3313 u96 96)⟩,⟨⟨Z344,Z4165,Z344,Z344⟩,(R Z1337 u122 122),Z2382,Z3632⟩,⟨Z555,(R u32 Z1559 32),Z2655,Z3896⟩,⟨(R Z908 u50 50),Z1825,(R u121 Z2940 121),Z3994⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2054,Z3341⟩,⟨(R u65 Z434 65),(R Z1391 u123 123),Z2417,Z3716⟩,⟨Z647,(R u32 (R u16 Z1609 16) 32),(R Z2778 u50 50),Z3915⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4014⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4123,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u32 Z1187 32),(R (R Z2139 u41 41) u44 44),Z3506⟩,⟨(R u76 Z489 76),(R (R Z1470 u25 25) u61 61),(R (R Z2456 u44 44) u64 64),Z3793⟩,⟨(R (R Z720 u80 80) u110 110),(R u114 Z1750 114),Z2830,Z3956⟩,⟨Z989,(R u101 Z1932 101),(R Z3206 u122 122),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R Z3263 u123 123)⟩,⟨⟨Z289,Z4153,Z289,Z289⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3577⟩,⟨(R u76 Z539 76),Z1536,(R Z2619 u59 59),Z3863⟩,⟨Z830,Z1801,(R Z2885 u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1102,Z2042,Z3317⟩,⟨Z380,Z1341,Z2389,Z3653⟩,⟨(R u76 Z594 76),Z1572,Z2665,Z3900⟩,⟨Z923,(R Z1842 u44 44),(R u121 Z2944 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),Z2058,Z3408⟩,⟨(R u65 Z443 65),(R u76 Z1423 76),Z2424,Z3724⟩,⟨(R Z666 u69 69),Z1659,Z2793,Z3941⟩,⟨Z968,(R u101 Z1894 101),(R u121 Z3137 121),Z4018⟩⟩,⟨⟨⟨Z174,Z4129,Z174,Z174⟩,(R u32 Z1199 32),(R (R Z2167 u108 108) u122 122),Z3514⟩,⟨(R u76 Z496 76),(R u85 Z1487 85),(R (R Z2485 u80 80) u110 110),Z3820⟩,⟨Z763,(R u114 Z1755 114),Z2839,Z3960⟩,⟨(R Z1011 u28 28),(R u101 Z1938 101),Z3211,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),Z2011,Z3295⟩,⟨⟨(R Z294 u69 69),Z4157,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1282,(R u101 Z2317 101),Z3602⟩,⟨(R u76 Z544 76),Z1546,(R (R Z2641 u116 116) u123 123),Z3875⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2905,Z3983⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4097,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),Z2046,Z3322⟩,⟨Z402,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2401,Z3661⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1595,(R Z2669 u50 50),Z3905⟩,⟨(R u114 Z929 114),Z1848,(R u58 (R u57 Z2950 57) 58),Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z3430⟩,⟨(R u65 Z450 65),(R u76 Z1430 76),Z2428,Z3756⟩,⟨(R u16 Z674 16),(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),Z3945⟩,⟨Z972,(R u101 Z1901 101),(R u121 Z3150 121),Z4023⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4134,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1214,Z2188,Z3522⟩,⟨(R u76 Z500 76),Z1496,(R u114 Z2586 114),Z3825⟩,⟨(R Z773 u80 80),Z1765,Z2849,Z3964⟩,⟨Z1016,(R u37 Z1959 37),(R (R Z3236 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z2022,Z3302⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,Z1325,Z2342,Z3615⟩,⟨(R u76 Z548 76),Z1553,(R Z2646 u123 123),Z3883⟩,⟨Z894,Z1815,Z2909,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4101,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),Z2050,Z3328⟩,⟨Z406,Z1375,Z2413,Z3670⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1599,(R u101 (R u85 Z2742 85) 101),Z3909⟩,⟨Z944,(R (R Z1869 u108 108) u116 116),Z3052,Z4010⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,(R u85 Z1170 85),(R u121 Z2109 121),Z3475⟩,⟨(R Z480 u12 12),(R u76 Z1440 76),Z2433,Z3787⟩,⟨Z702,Z1723,Z2811,Z3950⟩,⟨Z983,(R u37 Z1910 37),Z3188,Z4029⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4138,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1221,(R (R Z2195 u44 44) u59 59),Z3563⟩,⟨Z504,(R u32 Z1511 32),(R (R u114 Z2592 114) u122 122),Z3830⟩,⟨(R u32 (R u16 Z785 16) 32),Z1782,Z2853,Z3969⟩,⟨(R Z1037 u116 116),(R u37 Z1972 37),Z3245,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4054,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),(R u101 Z1988 101),(R Z3259 u123 123)⟩,⟨⟨Z284,Z4150,Z284,Z284⟩,(R Z1232 u96 96),(R (R Z2221 u108 108) u123 123),Z3572⟩,⟨Z532,Z1525,(R (R Z2615 u49 49) u59 59),Z3860⟩,⟨(R u32 (R u16 Z793 16) 32),Z1798,(R Z2880 u64 64),Z3976⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),Z2030,(R Z3314 u96 96)⟩,⟨⟨Z346,Z4166,Z346,Z346⟩,(R Z1338 u122 122),Z2383,Z3642⟩,⟨Z556,(R u32 Z1560 32),Z2656,Z3897⟩,⟨Z920,(R Z1839 u44 44),(R u121 Z2941 121),Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4107,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),Z2055,Z3351⟩,⟨(R u65 Z437 65),(R Z1392 u123 123),Z2418,Z3719⟩,⟨Z648,(R u32 (R u16 Z1614 16) 32),(R u114 Z2790 114),Z3916⟩,⟨Z959,(R u101 Z1889 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4015⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4124,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1189,Z2152,Z3508⟩,⟨Z491,(R u85 Z1475 85),(R (R Z2482 u108 108) u110 110),Z3800⟩,⟨(R (R Z721 u80 80) u110 110),(R u114 Z1752 114),Z2832,Z3957⟩,⟨Z996,(R u101 Z1934 101),(R (R Z3207 u110 110) u122 122),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),Z3291⟩,⟨⟨Z290,Z4154,Z290,Z290⟩,(R u121 Z1274 121),(R (R Z2299 u41 41) u61 61),Z3578⟩,⟨(R u76 Z541 76),Z1543,(R (R Z2620 u49 49) u59 59),Z3864⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2887,Z3980⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),Z2043,Z3318⟩,⟨Z392,Z1358,Z2392,Z3654⟩,⟨(R u76 Z599 76),Z1579,Z2666,Z3901⟩,⟨(R u114 Z924 114),(R Z1843 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4111,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),Z2060,Z3412⟩,⟨(R u65 Z446 65),Z1424,Z2425,Z3735⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2794,Z3942⟩,⟨Z969,(R u101 Z1895 101),(R u121 Z3138 121),Z4020⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4130,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1200 32),(R (R Z2168 u110 110) u122 122),Z3515⟩,⟨(R u76 Z497 76),(R u85 Z1488 85),(R (R Z2486 u80 80) u108 108),Z3821⟩,⟨Z766,(R u114 Z1757 114),Z2840,Z3961⟩,⟨(R Z1013 u28 28),(R u101 Z1941 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),Z2016,Z3296⟩,⟨⟨(R Z296 u69 69),Z4158,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,(R u101 Z2320 101),Z3612⟩,⟨(R u76 Z545 76),(R Z1547 u96 96),(R (R Z2642 u116 116) u123 123),Z3880⟩,⟨(R u85 (R u65 Z873 65) 85),Z1812,(R Z2906 u116 116),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),Z2047,Z3325⟩,⟨(R Z403 u80 80),(R (R Z1366 u28 28) u59 59),Z2409,Z3663⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1596,(R u37 (R u21 Z2710 21) 37),Z3906⟩,⟨Z930,(R (R Z1865 u108 108) u116 116),(R u58 (R u57 Z2952 57) 58),Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R u121 Z2100 121),Z3446⟩,⟨Z455,(R u76 Z1434 76),Z2429,Z3762⟩,⟨(R u16 Z683 16),(R u101 (R u65 Z1703 65) 101),Z2799,Z3947⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),Z3155,Z4024⟩⟩,⟨⟨⟨Z179,Z4135,Z179,Z179⟩,Z1215,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3524⟩,⟨(R u76 Z501 76),Z1500,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3826⟩,⟨(R Z775 u80 80),Z1770,Z2850,Z3965⟩,⟨Z1020,(R u37 Z1960 37),(R (R Z3237 u59 59) u61 61),Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),Z2023,Z3304⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,Z1328,Z2350,Z3616⟩,⟨Z550,(R u32 Z1554 32),Z2652,Z3884⟩,⟨Z895,Z1817,(R Z2910 u116 116),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),Z2051,Z3333⟩,⟨(R u1 Z408 1),Z1384,Z2414,Z3680⟩,⟨Z618,(R Z1600 u96 96),(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨Z945,(R (R Z1870 u108 108) u116 116),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z151,Z4120,Z151,Z151⟩,(R u85 Z1171 85),Z2112,Z3491⟩,⟨(R Z481 u12 12),(R Z1442 u96 96),Z2435,Z3789⟩,⟨Z703,Z1727,Z2813,Z3951⟩,⟨Z984,(R u37 Z1911 37),Z3193,Z4030⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4139,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1224,(R (R Z2196 u41 41) u59 59),Z3564⟩,⟨Z505,(R u32 Z1512 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3831⟩,⟨(R u16 Z786 16),Z1785,Z2855,Z3970⟩,⟨(R Z1038 u116 116),Z1983,Z3246,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1995 101),(R Z3260 u123 123)⟩,⟨⟨Z287,Z4151,Z287,Z287⟩,(R u121 Z1265 121),(R Z2222 u123 123),Z3574⟩,⟨(R Z533 u12 12),Z1532,(R (R Z2616 u49 49) u59 59),Z3861⟩,⟨(R u32 (R u16 Z797 16) 32),Z1799,(R Z2881 u64 64),Z3977⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),Z2031,(R Z3315 u96 96)⟩,⟨⟨(R Z349 u69 69),Z4167,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1339 u122 122),Z2387,Z3645⟩,⟨Z558,(R u32 Z1562 32),Z2657,Z3898⟩,⟨Z921,(R Z1840 u44 44),(R u121 Z2942 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),Z2056,Z3352⟩,⟨(R u65 Z440 65),(R Z1393 u123 123),Z2420,Z3721⟩,⟨Z657,(R u32 (R u16 Z1620 16) 32),(R u114 Z2791 114),Z3917⟩,⟨Z962,(R u101 Z1890 101),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4016⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4126,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u32 Z1193 32),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3509⟩,⟨Z492,(R u85 Z1481 85),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3811⟩,⟨(R (R Z723 u80 80) u110 110),Z1753,Z2837,Z3958⟩,⟨Z1008,(R u101 Z1935 101),(R (R Z3209 u110 110) u122 122),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4061,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u101 Z2000 101),Z3292⟩,⟨⟨Z291,Z4155,Z291,Z291⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3579⟩,⟨(R u76 Z542 76),Z1544,Z2636,Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,Z2893,Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),Z2044,Z3319⟩,⟨(R Z400 u80 80),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2394,Z3658⟩,⟨(R u76 Z605 76),Z1591,Z2667,Z3902⟩,⟨(R u114 Z925 114),(R Z1844 u44 44),(R u58 (R u57 Z2947 57) 58),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1158 85),Z2061,Z3424⟩,⟨(R u65 Z447 65),(R u76 Z1428 76),Z2426,Z3737⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1672 1) 37),(R u114 Z2796 114),Z3943⟩,⟨Z970,(R u101 Z1896 101),(R u121 Z3143 121),Z4021⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4131,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1201,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3519⟩,⟨(R u76 Z498 76),(R u85 Z1490 85),(R (R (R Z2487 u80 80) u108 108) u110 110),Z3823⟩,⟨(R Z771 u80 80),(R u114 Z1758 114),Z2841,Z3962⟩,⟨(R Z1014 u28 28),(R Z1957 u110 110),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),Z2017,Z3298⟩,⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u58 Z1306 58),(R u101 Z2322 101),Z3613⟩,⟨(R u76 Z546 76),(R Z1548 u96 96),(R (R Z2644 u116 116) u123 123),Z3881⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R Z2907 u116 116),Z3985⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),Z2048,Z3326⟩,⟨(R Z404 u80 80),Z1368,Z2411,Z3666⟩,⟨(R (R u76 Z615 76) u108 108),Z1597,(R u37 (R u21 Z2716 21) 37),Z3907⟩,⟨Z936,(R Z1866 u108 108),(R u58 (R u57 Z2953 57) 58),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R u121 Z2102 121),Z3458⟩,⟨Z459,Z1435,Z2431,Z3763⟩,⟨(R u16 Z687 16),(R u101 (R u65 Z1704 65) 101),Z2803,Z3948⟩,⟨Z981,(R u37 Z1907 37),Z3158,Z4025⟩⟩,⟨⟨⟨Z180,Z4136,Z180,Z180⟩,Z1218,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3525⟩,⟨Z502,(R u32 Z1501 32),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3828⟩,⟨(R u32 (R u16 Z780 16) 32),Z1773,Z2851,Z3967⟩,⟨Z1026,(R u37 Z1970 37),Z3239,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,Z2025,Z3307⟩,⟨⟨Z335,Z4163,Z335,Z335⟩,Z1331,Z2353,Z3619⟩,⟨Z551,(R u32 Z1557 32),Z2653,Z3885⟩,⟨Z897,Z1818,(R Z2911 u116 116),Z3992⟩⟩,⟨⟨⟨Z87,Z4103,Z87,Z87⟩,(R u85 Z1112 85),Z2052,Z3337⟩,⟨(R u1 Z417 1),(R Z1389 u123 123),Z2415,Z3690⟩,⟨(R Z642 u5 5),(R Z1601 u96 96),(R u101 (R u85 Z2746 85) 101),Z3913⟩,⟨Z946,(R u37 Z1873 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4012⟩⟩,⟨⟨⟨Z157,Z4121,Z157,Z157⟩,Z1180,Z2117,Z3495⟩,⟨(R u76 Z486 76),(R u21 Z1449 21),(R u16 Z2439 16),Z3791⟩,⟨(R Z718 u80 80),(R Z1737 u50 50),Z2814,Z3952⟩,⟨Z985,(R u37 Z1913 37),Z3199,Z4031⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4140,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1227,(R (R Z2217 u108 108) u123 123),Z3566⟩,⟨Z512,(R u32 Z1513 32),Z2594,Z3832⟩,⟨(R u32 (R u16 Z787 16) 32),Z1788,Z2856,Z3971⟩,⟨(R Z1039 u116 116),(R u101 Z1985 101),Z3247,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1049 21),(R u101 Z1996 101),(R Z3262 u123 123)⟩,⟨⟨Z288,Z4152,Z288,Z288⟩,(R u121 Z1268 121),Z2276,Z3575⟩,⟨(R Z534 u12 12),Z1533,(R (R Z2618 u49 49) u59 59),Z3862⟩,⟨(R u16 (R Z799 u12 12) 16),Z1800,(R Z2884 u64 64),Z3978⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1086 21),Z2033,(R Z3316 u96 96)⟩,⟨(R u16 Z371 16),(R Z1340 u122 122),Z2388,Z3652⟩,⟨(R u76 Z593 76),(R u32 Z1563 32),Z2664,Z3899⟩,⟨(R u114 Z922 114),Z1841,(R u121 Z2943 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4109,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),Z2057,Z3359⟩,⟨(R u65 Z441 65),Z1422,Z2421,Z3722⟩,⟨Z660,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2792 114),Z3940⟩,⟨Z967,(R u101 Z1891 101),(R u121 Z3132 121),Z4017⟩⟩,⟨⟨⟨Z173,Z4128,Z173,Z173⟩,(R u32 Z1197 32),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3512⟩,⟨Z495,(R u85 Z1482 85),(R (R (R Z2484 u80 80) u108 108) u110 110),Z3816⟩,⟨Z761,(R u114 Z1754 114),Z2838,Z3959⟩,⟨(R Z1010 u28 28),(R u101 Z1937 101),(R (R Z3210 u110 110) u122 122),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),Z2009,Z3293⟩,⟨⟨Z293,Z4156,Z293,Z293⟩,(R u121 Z1280 121),(R u101 Z2316 101),Z3593⟩,⟨(R u76 Z543 76),Z1545,Z2639,Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,Z2900,Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),Z2045,Z3321⟩,⟨(R Z401 u80 80),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2399,Z3660⟩,⟨(R (R u76 Z612 76) u80 80),Z1592,(R Z2668 u50 50),Z3904⟩,⟨(R u114 Z927 114),Z1845,(R u58 (R u57 Z2949 57) 58),Z4003⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R u121 Z2093 121),Z3428⟩,⟨(R u65 Z449 65),Z1429,Z2427,Z3746⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),Z3944⟩,⟨Z971,(R u101 Z1898 101),(R u121 Z3144 121),Z4022⟩⟩,⟨⟨⟨Z177,Z4132,Z177,Z177⟩,(R u32 Z1202 32),Z2170,Z3521⟩,⟨(R u76 Z499 76),(R u85 Z1493 85),(R u121 (R u114 Z2516 114) 121),Z3824⟩,⟨(R Z772 u80 80),Z1760,Z2842,Z3963⟩,⟨(R Z1015 u28 28),Z1958,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z2019,Z3301⟩,⟨⟨Z331,Z4160,Z331,Z331⟩,(R (R Z1309 u25 25) u28 28),(R Z2325 u110 110),Z3614⟩,⟨(R u76 Z547 76),(R Z1550 u96 96),(R (R Z2645 u116 116) u123 123),Z3882⟩,⟨Z883,Z1814,(R Z2908 u116 116),Z3986⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),Z2049,Z3327⟩,⟨(R Z405 u80 80),Z1372,Z2412,Z3668⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1598,(R u101 (R u85 Z2736 85) 101),Z3908⟩,⟨Z941,(R (R Z1868 u108 108) u116 116),(R u58 (R u57 Z2956 57) 58),Z4009⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z3471⟩,⟨Z466,(R u76 Z1436 76),Z2432,Z3784⟩,⟨Z696,Z1712,Z2806,Z3949⟩,⟨Z982,(R u37 Z1908 37),Z3178,Z4027⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4137,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1220,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3530⟩,⟨Z503,(R u32 Z1503 32),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3829⟩,⟨(R u16 Z781 16),Z1774,Z2852,Z3968⟩,⟨Z1036,(R u37 Z1971 37),Z3241,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),Z2028,(R Z3312 u96 96)⟩,⟨⟨Z343,Z4164,Z343,Z343⟩,(R Z1336 u122 122),Z2354,Z3620⟩,⟨Z554,(R u32 Z1558 32),Z2654,Z3886⟩,⟨(R Z906 u50 50),Z1822,(R u121 Z2939 121),Z3993⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,Z1128,Z2053,Z3339⟩,⟨(R (R Z429 u25 25) u41 41),(R Z1390 u123 123),Z2416,Z3708⟩,⟨Z645,(R Z1603 u96 96),Z2753,Z3914⟩,⟨Z954,(R u37 Z1879 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4013⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,Z1182,(R u58 Z2134 58),Z3500⟩,⟨(R u76 Z488 76),(R u21 Z1455 21),(R u16 Z2444 16),Z3792⟩,⟨(R (R Z719 u80 80) u110 110),Z1749,Z2829,Z3954⟩,⟨Z988,(R u37 Z1914 37),(R (R Z3205 u110 110) u122 122),Z4032⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4148,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1229 u96 96),(R (R Z2219 u108 108) u123 123),Z3568⟩,⟨Z528,(R u32 Z1514 32),Z2600,Z3854⟩,⟨(R u32 (R u16 Z791 16) 32),Z1796,Z2858,Z3972⟩,⟨(R Z1040 u116 116),(R u101 Z1986 101),Z3252,Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
