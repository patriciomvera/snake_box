import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2733207 : Store4 := (node (node (node (node (node (lf 57349) (lf 56628540137479) (lf 5839151123) (lf 3211569)) (node (lf 87420906365063) (lf 12550840499) (lf 12839366271999406604316) (lf 117660629778496)) (node (lf 87421443301523) (lf 35738221977645) (lf 8389501005) (lf 87421443301523)) (node (lf 105014032031887) (lf 6912925767) (lf 16712130777) (lf 105014032031887))) (node (node (lf 11074084997) (lf 1433773) (lf 1098997070428668052) (lf 3260747)) (node (lf 1204243) (lf 6936804533563976614036) (lf 53332690034775) (lf 1204243)) (node (lf 7895918115861830975622) (lf 106115557138605) (lf 1007735) (lf 7895918115861830975622)) (node (lf 53330676293663) (lf 745549) (lf 563017031416119356) (lf 53330676293663))) (node (node (lf 11208302727) (lf 4228259887) (lf 9076770979996205891734) (lf 3162479)) (node (lf 10182836931263069331474) (lf 9076653869361651925158) (lf 1008928926708908190) (lf 10182836931263069331474)) (node (lf 6789122479188201341064) (lf 35738356146207) (lf 2023603) (lf 6789122479188201341064)) (node (lf 106113677910169) (lf 14832738501) (lf 3195139) (lf 106113677910169))) (node (node (lf 1677860873) (lf 11215908654132681342992) (lf 6376087635) (lf 98966515908636)) (node (lf 1237015) (lf 4228358203) (lf 7315431461) (lf 1237015)) (node (lf 103914386186381) (lf 35738221944865) (lf 2072821) (lf 103914386186381)) (node (lf 3557072901) (lf 1712209) (lf 3277079) (lf 3557072901)))) (node (node (node (lf 1204357) (lf 127005875298439) (lf 1794259) (lf 3244349)) (node (lf 113810124955783) (lf 1482805) (lf 16980353243) (lf 1753174)) (node (lf 100615985504407) (lf 68723839311917) (lf 201218077605934) (lf 100615985504407)) (node (lf 8191210140627843104918) (lf 12027736550504854511622) (lf 2056315) (lf 8191210140627843104918))) (node (node (lf 11074183301) (lf 1417261) (lf 47834326425623) (lf 3162451)) (node (lf 3025491222364862709779) (lf 9002857884217955877012) (lf 53332689936415) (lf 3025491222364862709779)) (node (lf 18143619768329) (lf 139101174472861) (lf 1007699) (lf 18143619768329)) (node (lf 35736342732817) (lf 1794253) (lf 9335178535360133824700) (lf 35736342732817))) (node (node (lf 13355835527) (lf 7449468967) (lf 16711885015) (lf 3252619)) (node (lf 10537312403) (lf 9076653868811560468630) (lf 53332555735073) (lf 10537312403)) (node (lf 7969822190145161576584) (lf 11732412989545260630046) (lf 1859795) (lf 7969822190145161576584)) (node (lf 88521223381137) (lf 5436465223) (lf 3293443) (lf 88521223381137))) (node (node (lf 84122371432583) (lf 106114751766673) (lf 14967087323) (lf 126454307012636)) (node (lf 17044108140551) (lf 4228341787) (lf 63778922725412) (lf 17044108140551)) (node (lf 8117414157133615939732) (lf 35738154827808) (lf 8121147479) (lf 8117414157133615939732)) (node (lf 99517413499013) (lf 53331750395921) (lf 3211559) (lf 99517413499013)))) (node (node (node (lf 2483101701) (lf 3288653833) (lf 14564352149) (lf 3350935)) (node (lf 1187857) (lf 522450545680990228) (lf 16980386013) (lf 2031736)) (node (lf 118209782161559) (lf 68723570810909) (lf 1958097) (lf 118209782161559)) (node (lf 18144022470681) (lf 117661570228358) (lf 16980599003) (lf 18144022470681))) (node (node (lf 1543577607) (lf 7315365933) (lf 531472590289027094) (lf 3342685)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 123710025195735) (lf 7748434236364146507923)) (node (lf 13745371906056) (lf 139100905906333) (lf 679987) (lf 13745371906056)) (node (lf 53328528744465) (lf 5436448837) (lf 2072769) (lf 53328528744465))) (node (node (lf 1122313) (lf 12819226767) (lf 16711950553) (lf 86871082516496)) (node (lf 10537345173) (lf 106115288719513) (lf 53332488618016) (lf 10537345173)) (node (lf 102815008792731) (lf 106115691372703) (lf 8389599349) (lf 102815008792731)) (node (lf 123705863938193) (lf 14027448519) (lf 3195149) (lf 123705863938193))) (node (node (lf 9887797121270329483268) (lf 1466419) (lf 1810525) (lf 123155906297886)) (node (lf 47830433718279) (lf 12819325083) (lf 531481387455791142) (lf 47830433718279)) (node (lf 1302559) (lf 1613893) (lf 7986667575) (lf 1302559)) (node (lf 12080947332) (lf 123709085573265) (lf 3326247) (lf 12080947332)))) (node (node (node (lf 4630814725) (lf 3221536776) (lf 14564237461) (lf 3342663)) (node (lf 7674638247921714299016) (lf 99517816152213) (lf 14832738461) (lf 7674638247921714299016)) (node (lf 100615985488007) (lf 106115557187741) (lf 1071986469257216176) (lf 100615985488007)) (node (lf 35736342749209) (lf 4698177544) (lf 68727731888189) (lf 35736342749209))) (node (node (lf 4764917767) (lf 11611185293) (lf 135804250415255) (lf 3342687)) (node (lf 15944596496389) (lf 531458844581576726) (lf 123710025097375) (lf 15944596496389)) (node (lf 101715094462601) (lf 35738356244535) (lf 2007267) (lf 101715094462601)) (node (lf 88521357631633) (lf 7315497029) (lf 1843393) (lf 88521357631633))) (node (node (lf 1140924421) (lf 3288719377) (lf 1794139) (lf 1179664)) (node (lf 99516339626117) (lf 1116998273120780468) (lf 1884387) (lf 99516339626117)) (node (lf 51131384569877) (lf 864796144299327662) (lf 8389566517) (lf 51131384569877)) (node (lf 123708011454617) (lf 16040714439) (lf 3227925) (lf 123708011454617))) (node (node (lf 112710479126669) (lf 3959873587) (lf 68725987057741) (lf 117659958689846)) (node (lf 30238650327047) (lf 35738222026781) (lf 9076843046387410583718) (lf 30238650327047)) (node (lf 3468267126628559306766) (lf 13691822212) (lf 16577781975) (lf 3468267126628559306766)) (node (lf 3691307015) (lf 14027432081) (lf 3260715) (lf 3691307015))))) (node (node (node (node (lf 155653) (lf 10847144912193109417990) (lf 6107586579) (lf 3244337)) (node (lf 96217938927759) (lf 12148170899) (lf 12839492372788972978204) (lf 126456722931776)) (node (lf 100615582834835) (lf 35738221977629) (lf 8389500973) (lf 100615582834835)) (node (lf 122606218043535) (lf 5839052807) (lf 16712114393) (lf 122606218043535))) (node (node (lf 13221568645) (lf 1532077) (lf 1098999269451923604) (lf 3293515)) (node (lf 1543675923) (lf 9002857885867424759972) (lf 53332690034719) (lf 1543675923)) (node (lf 7896026205551422750854) (lf 106115557138589) (lf 974931) (lf 7896026205551422750854)) (node (lf 18143888220177) (lf 745551) (lf 563017031415988284) (lf 18143888220177))) (node (node (lf 13355786375) (lf 7449485359) (lf 9076798002144061472918) (lf 3211631)) (node (lf 10182836931262867980292) (lf 9076653869361651925142) (lf 1843297) (lf 10182836931262867980292)) (node (lf 7969714099905612644488) (lf 34638576148511) (lf 2056419) (lf 7969714099905612644488)) (node (lf 123705863954585) (lf 13758931085) (lf 3227907) (lf 123705863954585))) (node (node (lf 1677860873) (lf 106114751783057) (lf 8255168603) (lf 100066027552796)) (node (lf 17044108140563) (lf 4094124083) (lf 63778922971204) (lf 17044108140563)) (node (lf 121506572230797) (lf 35738289143856) (lf 16980549813) (lf 121506572230797)) (node (lf 434213) (lf 6510223439) (lf 3293463) (lf 434213)))) (node (node (node (lf 9798992004) (lf 126455515504774) (lf 1728659) (lf 3277117)) (node (lf 113811198828687) (lf 33538661720085) (lf 14832853149) (lf 126458870415456)) (node (lf 118208171548823) (lf 68723839311901) (lf 16040911055) (lf 118208171548823)) (node (lf 8191210140627843104910) (lf 127008023109831) (lf 8389615707) (lf 8191210140627843104910))) (node (node (lf 13221666949) (lf 3288703013) (lf 531476438915366982) (lf 3277139)) (node (lf 10134659219) (lf 9002857885867424645268) (lf 52232909938719) (lf 10134659219)) (node (lf 18143619751945) (lf 103915996946589) (lf 1007667) (lf 18143619751945)) (node (lf 53328528777233) (lf 1794255) (lf 2072825) (lf 53328528777233))) (node (node (lf 11208417415) (lf 12819243183) (lf 14564384921) (lf 3187075)) (node (lf 12147925139) (lf 106115288719541) (lf 53332622934096) (lf 12147925139)) (node (lf 7969822190145161560200) (lf 106115691405495) (lf 1859763) (lf 7969822190145161560200)) (node (lf 106113677893785) (lf 6376005711) (lf 3318163) (lf 106113677893785))) (node (node (lf 84122371432581) (lf 12953460909) (lf 14832853147) (lf 138548935098396)) (node (lf 30238650343447) (lf 4501284810151336230938) (lf 1892455) (lf 30238650343447)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 8121147447) (lf 8117414157133615939724)) (node (lf 98967590576260) (lf 6510223377) (lf 3227943) (lf 98967590576260)))) (node (node (node (lf 1409392645) (lf 3288637449) (lf 14832836805) (lf 3162439)) (node (lf 2951623176328392572936) (lf 522446697188851732) (lf 15101304989) (lf 2064508)) (node (lf 100615985488019) (lf 95507501207548606221221916) (lf 1941713) (lf 100615985488019)) (node (lf 35736342749213) (lf 126457663250566) (lf 2072701) (lf 35736342749213))) (node (node (lf 2617319431) (lf 11879686309) (lf 531476438915268630) (lf 3162463)) (node (lf 1220629) (lf 34638307581975) (lf 123710025195679) (lf 1220629)) (node (lf 17593863946248) (lf 9298023808194401697964) (lf 4501537042519412064306) (lf 17593863946248)) (node (lf 53330676293657) (lf 6241787981) (lf 2040033) (lf 53330676293657))) (node (node (lf 13745036271623) (lf 16040452239) (lf 15101272217) (lf 100065222246416)) (node (lf 99516071190661) (lf 106115288703129) (lf 15101321437) (lf 99516071190661)) (node (lf 120407194837147) (lf 106115691307167) (lf 991349) (lf 120407194837147)) (node (lf 123708011454621) (lf 14966989007) (lf 3244301) (lf 123708011454621))) (node (node (lf 9887797121271134814221) (lf 3691421747) (lf 68725987057755) (lf 1294366)) (node (lf 47832447000599) (lf 9224227824150620029082) (lf 9076870068535266394310) (lf 47832447000599)) (node (lf 34636831121435) (lf 630853) (lf 16712130791) (lf 34636831121435)) (node (lf 1368103) (lf 14027448465) (lf 3162411) (lf 1368103)))) (node (node (node (lf 2508919334607006007301) (lf 3221520392) (lf 1098999269854691524) (lf 3162443)) (node (lf 7674638256168252850316) (lf 103916265447589) (lf 16980353181) (lf 7674638256168252850316)) (node (lf 118208171532423) (lf 103916399665309) (lf 1007733) (lf 118208171532423)) (node (lf 53328528793625) (lf 5369282568) (lf 68727329366109) (lf 53328528793625))) (node (node (lf 4765048839) (lf 15906218149) (lf 9076798002144061571270) (lf 3178861)) (node (lf 29139004497941) (lf 531454995955236886) (lf 122610245099679) (lf 29139004497941)) (node (lf 119307280507017) (lf 35738356244511) (lf 2007251) (lf 119307280507017)) (node (lf 106113677910173) (lf 7315628109) (lf 138555109933248) (lf 106113677910173))) (node (node (lf 1677795333) (lf 35737416622097) (lf 6376104027) (lf 126454038577176)) (node (lf 10537312389) (lf 1116994424628740248) (lf 7315677253) (lf 10537312389)) (node (lf 51131384569869) (lf 864796144299262110) (lf 958517) (lf 51131384569869)) (node (lf 1351717) (lf 13893165199) (lf 3277077) (lf 1351717))) (node (node (lf 112711552868493) (lf 3691405331) (lf 53332555702301) (lf 123157516910646)) (node (lf 47832447049751) (lf 68723839311931) (lf 9076870067985174806694) (lf 47832447049751)) (node (lf 88521357615247) (lf 1630279) (lf 16577781943) (lf 88521357615247)) (node (lf 6912663591) (lf 15101206673) (lf 3309867) (lf 6912663591))))) (node (node (node (node (lf 141838207991812) (lf 100617059360903) (lf 1522266157846519826) (lf 3227955)) (node (lf 113810124972175) (lf 12550856883) (lf 15101305051) (lf 1572928)) (node (lf 118207768879251) (lf 68723839311925) (lf 1639378441399271468) (lf 118207768879251)) (node (lf 7010483411371519295630) (lf 6912794631) (lf 16711884985) (lf 7010483411371519295630))) (node (node (lf 11074117765) (lf 1532079) (lf 1098999269854576788) (lf 3342667)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 53332690001999) (lf 3422724115)) (node (lf 1253401) (lf 139101174472885) (lf 974899) (lf 1253401)) (node (lf 35736342732825) (lf 181425459019852) (lf 563017030879117372) (lf 35736342732825))) (node (node (lf 10134610055) (lf 4228243495) (lf 9076798001593970114710) (lf 3285391)) (node (lf 10268876947) (lf 9076626847213796245654) (lf 53332690051153) (lf 10268876947)) (node (lf 7969822190145161576596) (lf 34638307647519) (lf 2056403) (lf 7969822190145161576596)) (node (lf 106113677910161) (lf 8707854109071898083468) (lf 3252619) (lf 106113677910161))) (node (node (lf 139273) (lf 12953460911) (lf 6376087579) (lf 105563585773596)) (node (lf 30238247673875) (lf 8254890043) (lf 63778922971172) (lf 30238247673875)) (node (lf 6936696433977169445004) (lf 35738289143840) (lf 2007221) (lf 6936696433977169445004)) (node (lf 303109) (lf 53331750412305) (lf 3195163) (lf 303109)))) (node (node (node (lf 1089541) (lf 3288653861) (lf 14698602707) (lf 3211583)) (node (lf 927837190414786694) (lf 270245118056103956) (lf 139103053766813) (lf 1835104)) (node (lf 100615582834823) (lf 33538661785629) (lf 16040911023) (lf 100615582834823)) (node (lf 8191210140627843072142) (lf 118211393151111) (lf 8389615675) (lf 8191210140627843072142))) (node (node (lf 13221798021) (lf 4094042157) (lf 423386199232135190) (lf 3277149)) (node (lf 10403111059) (lf 1499191) (lf 12913153249393756454942) (lf 10403111059)) (node (lf 144128933447761928) (lf 139100905971885) (lf 811091) (lf 144128933447761928)) (node (lf 53330676293661) (lf 14631420108) (lf 16980582593) (lf 53330676293661))) (node (node (lf 13355901063) (lf 12819226791) (lf 123709622509721) (lf 3219847)) (node (lf 86321931657349) (lf 101717107974297) (lf 53332622934048) (lf 86321931657349)) (node (lf 10404368998033204142098) (lf 106115691405471) (lf 1728691) (lf 10404368998033204142098)) (node (lf 123705863938201) (lf 7449747535) (lf 3326211) (lf 123705863938201))) (node (node (lf 79174032212100) (lf 11879686289) (lf 14967070875) (lf 1277980)) (node (lf 47830836387863) (lf 12819341499) (lf 531485236082262086) (lf 47830836387863)) (node (lf 8117414155484147122316) (lf 12953559201) (lf 7986798679) (lf 8117414155484147122316)) (node (lf 12081004709) (lf 12396644407632502292496) (lf 3260711) (lf 12081004709)))) (node (node (node (lf 2483200005) (lf 3221536804) (lf 16443482329) (lf 3211591)) (node (lf 6493974569610265067656) (lf 522450545680875540) (lf 123709890863261) (lf 6493974569610265067656)) (node (lf 118208171532435) (lf 95509714816837451367415836) (lf 1908945) (lf 118208171532435)) (node (lf 53328528793629) (lf 5436399685) (lf 68727732019293) (lf 53328528793629))) (node (node (lf 4764803079) (lf 12685025453) (lf 122610110881943) (lf 3211615)) (node (lf 15944596496403) (lf 279253416822489110) (lf 123710025162959) (lf 15944596496403)) (node (lf 17593863929864) (lf 9298023808194401632412) (lf 2023669) (lf 17593863929864)) (node (lf 53330676293649) (lf 7315529805) (lf 2040001) (lf 53330676293649))) (node (node (lf 1677795335) (lf 1450033) (lf 16711884953) (lf 105562780467216)) (node (lf 10268876933) (lf 136902151184565) (lf 8302034753247350751392) (lf 10268876933)) (node (lf 981886983952621714) (lf 105015911309471) (lf 8121131061) (lf 981886983952621714)) (node (lf 106113677861009) (lf 14027448463) (lf 3178773) (lf 106113677861009))) (node (node (lf 86321394720901) (lf 3959857203) (lf 53332555816989) (lf 1474612)) (node (lf 30238650327059) (lf 1548349) (lf 9076870068535266394278) (lf 30238650327059)) (node (lf 52231030448159) (lf 565253) (lf 16712130775) (lf 52231030448159)) (node (lf 3691372583) (lf 15101206733) (lf 3195179) (lf 3691372583)))) (node (node (node (lf 9463472261) (lf 483375) (lf 990910679371776148) (lf 3195211)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 9298167940976811278492) (lf 7674638256168252850312)) (node (lf 118209782210711) (lf 139100906021045) (lf 958547) (lf 118209782210711)) (node (lf 35736342749201) (lf 5369266184) (lf 68726792364093) (lf 35736342749201))) (node (node (lf 9597689991) (lf 1433647) (lf 8191327264458147414166) (lf 3309933)) (node (lf 29138736029701) (lf 531458844581478422) (lf 122609976598687) (lf 29138736029701)) (node (lf 119309428007063) (lf 35738356211759) (lf 2007219) (lf 119309428007063)) (node (lf 123705863954589) (lf 7315496973) (lf 3162371) (lf 123705863954589))) (node (node (lf 1677795333) (lf 4362477613) (lf 6241869907) (lf 1245208)) (node (lf 12147990677) (lf 1116998273120780440) (lf 7315677221) (lf 12147990677)) (node (lf 2213753419977885646860) (lf 1581121) (lf 2040053) (lf 2213753419977885646860)) (node (lf 3557138469) (lf 14966972559) (lf 3293461) (lf 3557138469))) (node (node (lf 918828892453707908) (lf 11289668611578937106450) (lf 68725987057693) (lf 136351656640566)) (node (lf 47832446984199) (lf 68723570860085) (lf 16712016103) (lf 47832446984199)) (node (lf 88521357582479) (lf 5839118407) (lf 16577650871) (lf 88521357582479)) (node (lf 6912532487) (lf 1728595) (lf 3326251) (lf 6912532487))))) (node (node (node (node (lf 1106053) (lf 127005875364007) (lf 1761491) (lf 3178813)) (node (lf 96217938911367) (lf 12282388627) (lf 123709890977949) (lf 136353804124246)) (node (lf 87421443301511) (lf 35738221912093) (lf 16980484269) (lf 87421443301511)) (node (lf 8191075032088930599054) (lf 56630687883271) (lf 9187586568371679461560) (lf 8191075032088930599054))) (node (node (lf 13221601413) (lf 12483674284) (lf 1761367) (lf 3293521)) (node (lf 5570207763) (lf 9002839869819446395028) (lf 53332690001951) (lf 5570207763)) (node (lf 18143619768341) (lf 106115557073053) (lf 1007715) (lf 18143619768341)) (node (lf 53328528777241) (lf 1695949) (lf 563013732344234044) (lf 53328528777241))) (node (node (lf 11208351879) (lf 3154436111) (lf 15101272279) (lf 3342703)) (node (lf 99516339626131) (lf 9076653869361651826838) (lf 53332690051105) (lf 99516339626131)) (node (lf 7969822186296669536392) (lf 11732417495893935505438) (lf 2056371) (lf 7969822186296669536392)) (node (lf 123705863954577) (lf 1695823) (lf 3260675) (lf 123705863954577))) (node (node (lf 204809) (lf 11879702673) (lf 4501428942933745877018) (lf 123155772080156)) (node (lf 47830433718291) (lf 4228341811) (lf 63778251636772) (lf 47830433718291)) (node (lf 8117288054694580748428) (lf 35738289045536) (lf 8121147495) (lf 8117288054694580748428)) (node (lf 3557072901) (lf 6510223437) (lf 3162407) (lf 3557072901)))) (node (node (node (lf 1409359877) (lf 2617548809) (lf 14430134419) (lf 3277119)) (node (lf 927837191354310790) (lf 522450545680990244) (lf 15101305037) (lf 1884262)) (node (lf 118207768879239) (lf 68723570810925) (lf 1958121) (lf 118207768879239)) (node (lf 1318945) (lf 127008023044231) (lf 8255135803) (lf 1318945))) (node (node (lf 1105927) (lf 7315267629) (lf 531476438915366934) (lf 3293533)) (node (lf 12013756563) (lf 34638307680279) (lf 12913148743045081579550) (lf 12013756563)) (node (lf 17593863946260) (lf 139100905971869) (lf 811059) (lf 17593863946260)) (node (lf 35736342700049) (lf 1679437) (lf 2072801) (lf 35736342700049))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 136903762043033) (lf 85771570872336)) (node (lf 99516339658901) (lf 136901614297269) (lf 53332622835744) (lf 99516339658901)) (node (lf 87421711769747) (lf 106115691372719) (lf 9224480056518695862450) (lf 87421711769747)) (node (lf 106113677893777) (lf 6375989319) (lf 3350935) (lf 106113677893777))) (node (node (lf 83572078723204) (lf 12953460881) (lf 9224371956933029675162) (lf 105563719991326)) (node (lf 30238247673863) (lf 12685107355) (lf 531485236082262054) (lf 30238247673863)) (node (lf 8117414157133615890572) (lf 7121298999747529801888) (lf 7986798647) (lf 8117414157133615890572)) (node (lf 11544076420) (lf 15101206735) (lf 3309863) (lf 11544076420)))) (node (node (node (lf 4630683653) (lf 2550431752) (lf 14832836757) (lf 3293511)) (node (lf 7674566190327676371080) (lf 103915996995749) (lf 16980353229) (lf 7674566190327676371080)) (node (lf 118209782145171) (lf 106115557187765) (lf 1908913) (lf 118209782145171)) (node (lf 18144022437905) (lf 5436399625) (lf 68727732019261) (lf 18144022437905))) (node (node (lf 2617434119) (lf 12684992677) (lf 119311441649815) (lf 3318163)) (node (lf 29138736029715) (lf 531458844581576742) (lf 123710025162911) (lf 29138736029715)) (node (lf 88520954929289) (lf 1564735) (lf 2056437) (lf 88520954929289)) (node (lf 88521357631641) (lf 6241755205) (lf 16711950529) (lf 88521357631641))) (node (node (lf 1677795335) (lf 4362477615) (lf 1117015867454570648) (lf 123154966773776)) (node (lf 12147957909) (lf 136901614280857) (lf 843875) (lf 12147957909)) (node (lf 1286173) (lf 105015642808479) (lf 1024117) (lf 1286173)) (node (lf 123705863905425) (lf 14966972615) (lf 3195157) (lf 123705863905425))) (node (node (lf 95118293082253) (lf 3557187603) (lf 68725718605853) (lf 105565330604086)) (node (lf 47832446984211) (lf 35738222026805) (lf 8781695141208057757862) (lf 47832446984211)) (node (lf 52231030431767) (lf 13758931077) (lf 16712130743) (lf 52231030431767)) (node (lf 6912598055) (lf 123709085556881) (lf 3244331) (lf 6912598055)))) (node (node (node (lf 10000343173) (lf 163831125229612) (lf 1098999269854691476) (lf 3244363)) (node (lf 7674638256168252833928) (lf 103915996881045) (lf 1826911) (lf 7674638256168252833928)) (node (lf 118209782145159) (lf 139100906021021) (lf 958515) (lf 118209782145159)) (node (lf 53328528793617) (lf 647245) (lf 563017031416119388) (lf 53328528793617))) (node (node (lf 10134560903) (lf 3288719399) (lf 9076798002144061571222) (lf 3342701)) (node (lf 10182728842672787832836) (lf 7010591510958326464662) (lf 1008928926708973774) (lf 10182728842672787832836)) (node (lf 119309428007049) (lf 35738356211743) (lf 2023635) (lf 119309428007049)) (node (lf 88521357598865) (lf 14027432133) (lf 3187075) (lf 88521357598865))) (node (node (lf 73733) (lf 4362477585) (lf 6241869851) (lf 86871887822876)) (node (lf 12147925125) (lf 1116998273120764056) (lf 6644342821) (lf 12147925125)) (node (lf 3394471143134332141580) (lf 35738356162593) (lf 16712114357) (lf 3394471143134332141580)) (node (lf 368677) (lf 8781650092566125265038) (lf 3162391) (lf 368677))) (node (node (lf 43432789811215) (lf 12282405043) (lf 68725718491165) (lf 1490998)) (node (lf 84023517546408279781031942) (lf 68723570860061) (lf 16644907238) (lf 84023517546408279781031942)) (node (lf 87421577519247) (lf 6912860231) (lf 2039929) (lf 87421577519247)) (node (lf 56628540203047) (lf 6107619411) (lf 3178801) (lf 56628540203047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c34ac33f06c9 0x1a661c0842a8d2f 0xafe15f8541058d 0xa86150853d0555) (w 0x592155c27f0585 0x10b2163c2370472 0x129c216c4330a46 0xc8c16982a48867)) (q (w 0x5bc17781548a47 0x14c4217469b82ce 0x14ec20e469d8a4a 0x9cc15c441d884a) (w 0x14fc221442581f6 0x3b4219443d887a 0x110e32285ec8867 0xd361a68353044d))) (q (q (w 0x107a2f6c4d709d9 0x16b4342469f81ae 0x193430e45ad8d26 0x1a8e0e181428d43) (w 0xb0a2d6c5ad0d21 0x159434f46a58afa 0x179632685e48d3f 0x1982353c1b70309)) (q (w 0x1504152466181ae 0x1aae0db81868d53 0xa32356c2730525 0x1a22146c2950a3e) (w 0x172c2f142958aea 0x172e06b86748a3f 0xe942fd86370c45 0xa0c15245e3843e)))) (q (q (q (w 0x17f2358c0cb0d5f 0x107a2fec21f0b9e 0x14bc27346b3880e 0x1ade0db81428d6b) (w 0x1982356c5550d59 0x158420f466181a2 0xcbc15246b98936 0x1af60e681428d77)) (q (w 0x1afe29f854d0589 0x1aea2fdc5fb043d 0x2a35dc27f0ac6 0x19fc081c10d0206) (w 0x1b0e23684be8d83 0x170a362c0ab0015 0x142fb86c78c92 0xc7419682268d93))) (q (q (w 0x14363861e863b 0x9cc147432d874a 0x1b2e29384e48d8f 0x11ba366c27f054d) (w 0xada367c153091a 0xcc411346d184e6 0xbc41ac431f863e 0x17320c3c18d030e)) (q (w 0xa0c05842f18b9e 0xd5411b82268b9b 0x9fc15582a7054a 0x1abe06386ae8b9f) (w 0x139a142c285044d 0x15c421246d383c6 0x1b560768132884b 0x170e2e285c30009))))) (q (q (q (q (w 0x4ca2e2c1510311 0x19c1cc46d780c2 0x81c14282c28db3 0x1b6e13f82a2850b) (w 0x1b32364c6c9043d 0xfac26846cd859e 0x17de2fb821e8dbb 0xe9236fc52709c5)) (q (w 0xc5c113461f8c3e 0xcac18d8226862f 0x1b8e2d586928dc3 0xa92372c15308dd) (w 0x8403746e78052 0x1bae11b82a48dd3 0x1b6a376c2710551 0xb3c15546ef859e))) (q (q (w 0x6cc0d386648de3 0x16fc2de80048de7 0x16fe0d384cc8b7b 0x1bd62b880f30861) (w 0x4ca37bc49f0999 0x66c36a46f981de 0xaf429282b48dab 0xaf602e8134856b)) (q (w 0x1b8a292c2730575 0x19c09946fb8b26 0x1bfe05e81348dfb 0x5a2380c1e3042d) (w 0x1dc04d4703829e 0x1c1e29585a28e0b 0x156414847098522 0xd92386c3050e17)))) (q (q (q (w 0x9b404d470f860a 0x1c4e2da86848e23 0x2cc38ac0670269 0x1c660d986fc8e2f) (w 0x1c0238dc0bb0269 0x53c058471d80ce 0xa1c38fc0c90163 0x1ac04b47218816)) (q (w 0x11542ae85868e47 0x1c9e24d841e8e4b 0x10c2394c15302d1 0xcfc368472b8ae2) (w 0x1cbe182828e8e5b 0xda2398c407087d 0x1a8431a473384be 0xcca350c4af074a))) (q (q (w 0x93c046473585de 0x1cde16b8674811b 0x1a3218bc321062d 0xdc420e43218b66) (w 0x1cee249866c8e73 0x1cf6149852f09c9 0x86239fc24f011d 0x20c04e474180ce)) (q (w 0x884111835a8e87 0x2400381208e8b 0xcd617683348243 0x1bba3a3c4b50875) (w 0x1102373c27f0dce 0x1d262be8117081e 0xc6618c8327044d 0x88c14081ef0545)))))) (q (q (q (q (q (w 0x1d2e29684f0864f 0x34c0a58021054d 0x52400f81448e9b 0x1d4610382c08e9f) (w 0x1cc2179c15105e5 0xdc42734753888e 0x13e602184f88eab 0x1d0a3abc0d70841)) (q (w 0x152c153436b86d6 0x101c3ab45398a72 0xbc400247598aca 0x1d6e032839c85e3) (w 0x6323aec2090589 0xbb41ad475f8106 0xaac12682c485db 0x135c277435b84fe))) (q (q (w 0xaac1ad82ec89df 0xbb637582a68557 0x1bae00480070245 0x5ba3b0c337057d) (w 0x135c2784763804a 0xaaa3b3c3810ecb 0x9fc152835b0b9e 0xd6e2b687668557)) (q (w 0x107a025c04b0581 0x8c21045cf8922 0x1da62b486908ecf 0x943b5c23903dd) (w 0x1cfe023873e8edb 0x1bba046c0470119 0x15dc37846ef8abe 0x1b362af86cc8de3)))) (q (q (q (w 0x148a3acc44b0eb1 0xb3c3734523819e 0x1d5e2b287568dcf 0x1b4a34cc56d0d31) (w 0x15ec14246d38ab6 0x17262e48004850b 0x122e0c5c10009 0x17cc10f40058b8e)) (q (w 0x17ce2fa821e8b8f 0x9f210fc5f9043d 0x186c1d2427d8c0a 0x17e630e83a48beb) (w 0xe92302c6210749 0x18941d2461b8c46 0x18763158404874b 0x177a202c6290809))) (q (q (w 0x192c2f345df8c96 0x184e32586128bcf 0x1902310c64b0c65 0x192c2e346238c96) (w 0x17d632585f48b8f 0x1742202c64b0809 0x19342eb45d18c9a 0x170632685c08baf)) (q (w 0x17e22f9c64d0be5 0x19242ec45f98c9a 0x17ae32485ea8bb3 0x1213ec64904f9) (w 0x191410f40058c8a 0x18163228604843f 0x185a2eec6370bb9 0x18dc31346178c6e))))) (q (q (q (q (w 0x189e31b862e8c4b 0x186a2e4c6370b91 0x18442f8461b8c6e 0x18462af86e68be3) (w 0x1cf2142c285057d 0x78c274462983c6 0x78c35a828e8c57 0xc0c182866a8c5f)) (q (w 0x9dc13a86c88c67 0xa3414881e10c6f 0x191601081ee8c83 0x18ba324c2a705da) (w 0x3ec15c462f8ab6 0x9cc148464b867e 0x19ae18183688c9b 0x10b420083830b85))) (q (q (w 0x102c00546e7885e 0x1a5a3b7c69f0e7b 0xdc421147718616 0x92c12880948ee7) (w 0xa0401482a28497 0x1db40b74251864e 0x1394293859e8547 0x7f436443278aae)) (q (w 0x944152477583ee 0x14404f42518502 0x1de607285c28eef 0x13ba3bdc0b90269) (w 0x128c26644ef83f6 0x4cc15982188efb 0x79413c86c88eff 0x1b3a3c0c217056e)))) (q (q (q (w 0x1b3e2c884bb081a 0x3fc2f0c0050bc1 0xbc23c2c0370f07 0xae23c3c05b00aa) (w 0x17f4178827901ca 0x7940ef81f903ea 0xae23c4c21b0432 0x1e36072878b84f6)) (q (w 0x1e1e3c687870f11 0xb2c08e83510585 0x19ca3c4c57d04fe 0x4ba3c7c67f06a2) (w 0xb2c36d479181c6 0x1e5629882b88f27 0x1f23cbc0050bb5 0x2e43c247998786))) (q (q (w 0x4d40998219016a 0x19540dc86648f0b 0x1e7601683788f37 0x107a3bfc0670efd) (w 0x2d42e4479f81ba 0x1e8e070843e8f43 0x198a3d2c1f90575 0x198e0d386f30f12)) (q (w 0x1e2602a80e90265 0xaec3bcc0ef0ef1 0x9ec06181308f4f 0x85c0f287a7055e) (w 0x47433742af8bb2 0x66c331865e8bb3 0x181c189465f834e 0x592331c2e50b8e))))))) (q (q (q (q (q (q (w 0x1eae04a87a982fe 0x8342fb82af056d 0x149c2c684e50426 0x87c30742af8a56) (w 0x167a1a3c2e1068e 0xde2331c5a70cc6 0xf0e1e187ad804e 0x159406e816f0846)) (q (w 0x168c2c586a08f5f 0x1ece25e843c8f63 0xbfc3dac58d0b45 0x1ede24583ac85ff) (w 0xb723dcc0e90659 0x1eee15082a904fe 0x1540998037042d 0x17d431d85048f7b))) (q (q (w 0x126c19787ae8f7f 0x63c2d886f3080e 0x1f0e11787be8f83 0x1f1613085c70bfd) (w 0x1a4a3e3c01709d1 0x8bc28247c18f82 0x9fc16582a48f93 0x1f3600b81348f97)) (q (w 0x139429981db0dd9 0xc76103831c8ddb 0x1ef401c84e10db1 0x18ec25185df01fe) (w 0x28c11785050f7e 0x1efe0338133026a 0x76c27483750659 0x3a41b282f50f76)))) (q (q (q (w 0x158c09286a102ee 0x3fc1ba85e08f9f 0x4d405187bd09d2 0x17da2f0c0670266) (w 0x1a3a173c2e704fa 0x137c2998567063a 0xb9c3c180390db2 0x19fc2be827f0592)) (q (w 0x1eec17a8365066e 0x118c2f081db03ca 0x9743e784a308c2 0x3843df868504ae) (w 0x4d409980b30146 0xa24092806707ce 0xc762b183cb0aa6 0xe2436c83750b79))) (q (q (w 0x1a1412b850909de 0x141431d86130c46 0x4d405183cb045e 0x118e033813301de) (w 0x30a2f0c3750b81 0x17242ed85fb05f2 0xacc1ba8365000a 0x1efe051821709d2)) (q (w 0x1e042e483390bf5 0x9743df820d03ca 0x3bc231868504ae 0xf9c09a81330146) (w 0x16c418e856b00ce 0x134426685530512 0x1ee4350431d8f82 0xc7618e869288c7))))) (q (q (q (q (w 0xc8c1b782cb0cfd 0x8fc15a47818f1e 0x1e0434247b98482 0x66c0d9818f0cbe) (w 0x3bc00d85c28f7f 0x136c26e8129024e 0x174429982b900e6 0x1e34300860305c6)) (q (w 0x8bc1a382610f8a 0x140f2821685c7 0xad4305812901de 0x90411f83130f1a) (w 0x162c23082e3043a 0x8bc28086a10f62 0xada3d8c56b0aa6 0xabc10687c18482))) (q (q (w 0x167c193822d0a56 0x1e3420242af8b4e 0x16342d182e3068e 0x8bc13087c50bfe) (w 0x170c30447cf8a02 0x85c2d181e50626 0xadc09480ef0a56 0x90411f878d056a)) (q (w 0xe8c3e78609843a 0x154c157822f0f62 0x66c0d887bf0ad6 0x95414481a70366) (w 0x140c11685a6855f 0x1f3e17d87b48f63 0x1b642b584ef0711 0x6000837501fe)))) (q (q (q (w 0x17e405180c30946 0x140403381350266 0x184c311859f0a12 0x163417f85d70bbe) (w 0x9843e286010bfe 0x13441e585530f62 0x1e0c01c86d88baf 0x85c05181e509c2)) (q (w 0x1b622efc1350266 0xbc430c86238712 0x13842b580ef09de 0x85c2ef80e503ca) (w 0x162c2cf80670266 0x13be1e585530d42 0x38c07481e50b85 0x187c0338133042e))) (q (q (w 0x13441e584ef0946 0xec436f859e89df 0x8fc27745df8a02 0x177c14485d70486) (w 0x90e2a982af09a2 0x168c18580010185 0x178c051858b0946 0x142403381350266)) (q (w 0x177428f86170c8e 0x177c1e585fb0bfa 0x95c2a987cf09a2 0xabc3d882890486) (w 0x1e5c06140018aa6 0x13441f580008487 0x1822000c31d055e 0x178427342af8f62)))))) (q (q (q (q (q (w 0x100c15b820d03f2 0xb8c2fc83470a5a 0x163413c83e30b46 0x98433187c50c02) (w 0x6cc0d387b1055e 0x15ac2ef81b10336 0x426684cb0f7e 0x154c12a8289063a)) (q (w 0xabe01c84f08003 0xb8e2a984d709c9 0x1c5218ec067042d 0x16c3e644038486) (w 0x4cc05182f089cb 0x13be10981e5026a 0xe6a157c037055d 0x7943e343cf879e))) (q (q (w 0x158c19286da89e3 0x1e2427745d78596 0xedc1dd84e889df 0x18b405a84828bc3) (w 0x182630f86050b86 0x101622e80a70809 0xb0408e82cb0cdd 0xb0613f857d0592)) (q (w 0x117607780e50b81 0x18fa30bc3bb0f85 0x30a350c7c90bfa 0x16c434246df88ea) (w 0x175431084ae8f2f 0x11ec12180c301d2 0x12be051845b073e 0x116c30b84f108c5)))) (q (q (q (w 0x117415d44638146 0x1f1413082790c02 0x185e3cb869288bb 0x84615d82110261) (w 0x4d2310c4e10739 0x13141e7813308c6 0x6cc10980010aa6 0x101c21143cf8c2e)) (q (w 0x1b641b8856508c7 0x2cc23887830072 0x1b7c1d244c58146 0x1e2427780050bb6) (w 0x28c0f28289098a 0x6cc1098133026a 0x41e784cf07c6 0x133a1e7c6170366))) (q (q (w 0x4d41e783b3095e 0xa2410981e50266 0xf3e30b81b30002 0x1f24171c2e30405) (w 0xbc42e0863f0bd2 0x12be10b81350146 0x12ba262c5670ec9 0x154c2f087bd00ce)) (q (w 0x12be0d982570dfa 0x135c31d85e70405 0x85c27484e70f92 0x1784257805b09ca) (w 0x42a983cf0f7a 0xf3e30b82570366 0xbd41b283390bed 0x3bc05985c30542))))) (q (q (q (q (w 0x794099813501ca 0x97412b81db0426 0xd9417c8402895f 0x95c2e485fb0672) (w 0xe8c31144ef84ba 0x18f430986270906 0x7ec05c87c90c76 0x139410b813509d2)) (q (w 0x1bf407284ef00b6 0xb7425787bd0bc2 0xa2409283cf055a 0x6cc1ae80010aa6) (w 0x19c1cd43a38c2e 0x140c11685a0879f 0x101c06e8772895f 0xc4c31085a089df))) (q (q (w 0x3bc002852b0c16 0x9043dc878d056e 0x1efc2b5845d043a 0x95414481b10992) (w 0x84c115847d0aa6 0x14ca10ec1e5041a 0xe6a189c59509ba 0xe42fa845d87c6)) (q (w 0x28c06182430baa 0x87401cc133026a 0x11f423984790512 0xe2061c1e50426) (w 0x84c0f280c30366 0x11f423984790512 0x30e05182428073 0x3fa109c02d0015)))) (q (q (q (w 0x17bc2f9851f0676 0x167410183650bd2 0x85c27384e909ae 0xe001805b09ca) (w 0xc10ec0c30e29 0x1ef42a9847d0512 0xcec1b240038366 0xc37e44dd85f6)) (q (w 0x39420140038366 0xacc2ce83648807 0x16c272821709d2 0x1ef400186fd0806) (w 0xa240d9825704ba 0xe8c01c847d0aa6 0xa2410e40038002 0x9842f586028807))) (q (q (w 0x8fc26b822f0406 0x139410b84e709d2 0x24a201c40300b6 0x147c1f280ff00fe) (w 0x80c2f485ef0bf2 0x4c27284e709ae 0x85c09a80a30486 0xa24201806104b2)) (q (w 0x9543df87bd0dfa 0x18042f2814c8027 0x16743e2826105d6 0xac41598527045e) (w 0x85c27384e9047e 0x3ac10e805b09ca 0xfac1ce407f81ca 0x18409a80c309ca)))))))) (q (q (q (q (q (q (q (w 0xa243de86fd00fe 0x12ba03fc47d08e6 0x6a049c5030d96 0x17442e0807306ea) (w 0x85c11f82610c02 0x4a409380e501de 0x168426d839c80e7 0x101409583470a66)) (q (w 0x9e42ff82110572 0x1ee43e282610b1a 0x6c4264809300e6 0x4c2b5807f0336) (w 0x11cc23e80390006 0x154c00083a308f2 0xe02a86f88003 0xd22009c0e10df9))) (q (q (w 0xf8c267403982ee 0x17cc306803900e7 0xda41b382e10bc6 0x1fe12287408073) (w 0xc2437e83670072 0xe623c847306d2 0x8c410a87bd05c5 0x183c2f9844303be)) (q (w 0xda417083490c1a 0x16c10d40ef86ce 0x2d43c840ff83ca 0x17ec30385c9062a) (w 0x19c10d41278b8e 0x1e2409381df0253 0xda41b382e101de 0x1fc1b340ef81fe)))) (q (q (q (w 0x1dfc144803901de 0x30a01cc00106ce 0x8640998135006e 0x11f407f806700ff) (w 0xe400086170512 0x19b4277839c8073 0x11c40d384c900ce 0x57a01cc0390aca)) (q (w 0xe942e9846500e2 0xf8c1f585c305e2 0xdc05181df07ce 0x86c10c84d1099a) (w 0x19c099813501fe 0x49e3d1813281df 0x168a095c1b30d09 0x17cc3c3858f068e))) (q (q (w 0xe2430a86190bf2 0x14041cc839d07c6 0x7d40fc866309c2 0x6cc0d3856b03f6) (w 0x86c0ef82190336 0x194a0a6c55300ce 0x1e043c782c104de 0x63c144814d0cbe)) (q (w 0x7cc0d8819b0366 0x19620a6c0670432 0xd041b3415f84de 0x128c0fa878482ef) (w 0x86417f83a50bf6 0xb9423086ec8423 0x3bc1d285f705ea 0xf9c26683cb0aa6))))) (q (q (q (q (w 0x86c0ef80b309a2 0x4d405185c305e2 0x19c10c8133006e 0xe2436c84df01fe) (w 0x1e142b581fb03ea 0x84428285c10c2a 0x13341e582f10b92 0x28c2de863b0aa6)) (q (w 0x8640998037026a 0x77c26883e701fe 0xe92077c0670436 0xbc42b280ef0946) (w 0x86403f80370146 0x19c1f38133026a 0x3fc26884cd0796 0x1fe01c80010512))) (q (q (w 0xe40a640ef8256 0x185c00080ef00fe 0x26a000c07f0366 0x17ea01cc08507e6) (w 0x1eea03fc25704ba 0x1a22077c0dd065e 0xd22000c6910002 0xdd41cc414d8c1e)) (q (w 0x87626b84e68423 0x159419180dd0f95 0x27c0be80988463 0x10841e0837882fb) (w 0x240658243883e 0x12740dc809684c3 0xac61d5808507e6 0x157c36d861103dd)))) (q (q (q (w 0x112409342c1859e 0x40338575080e 0x10841e083ac824f 0xc2c2d142e3883e) (w 0x11c426642e588fa 0x157c20384490836 0x1b62175c371093e 0x101c224844106f6)) (q (w 0x112420f43158aea 0x38418a4389880e 0x19c00082eb0266 0x12f41d64127824e) (w 0xfa426842eb8976 0xe8e23e84cc862b 0x9961358265044d 0x1112135c547054d))) (q (q (w 0x25a1f4c0e106f6 0x1d4011808507a2 0xbac1bc83ad0876 0x10841c483c10916) (w 0x157c203844901ba 0x1bcc33786550aea 0x6c40cd81b3031e 0x609380010b6a)) (q (w 0x2a093c2670135 0x8cc04a42eb881e 0x101603c816e8807 0x103e13380830135) (w 0xa92221c3570ea1 0x1a22230c0dd0dc2 0x153415440018002 0x96c0bb44658eda)))))) (q (q (q (q (q (w 0xdcc28084e282ef 0x7fc15b425b8aae 0xaea0ffc56f067a 0x17dc2e487790402) (w 0xf2427642018bf6 0x190c28442b7879a 0x12be25484ce879b 0x168a100c56f0401)) (q (w 0xc142d044db8a52 0x138e056815489bf 0x13960d883eb099d 0x26c04e801d00f9) (w 0x116022808e803b 0x157421044ef87ba 0x147e2bd875c8a0b 0x52a27cc04109f1))) (q (q (w 0x20c0c2458f80d6 0x171e27e85868b2b 0x174608886bf0881 0x7ba2edc3d70725) (w 0xfc0a545e5805a 0xdb415045e7828a 0x17ae011802d0296 0xa9c0f7c2ed03dd)) (q (w 0x17fe20484228beb 0x1a62300c5650549 0x129c26746038e96 0x1ac0a046078342) (w 0x84c211460b819a 0x184e20384408c1f 0x9fc2bb804b0de1 0x39c07882f08097)))) (q (q (q (w 0x187c1d286e70c2b 0x188622386b28c33 0x1332311c2350129 0xda2313c4730942) (w 0xae231dc3090f62 0x107a31ec2730ad6 0x157431fc41b0056 0x197e0d384d08ca7)) (q (w 0xa8415282830425 0x198e07987188427 0x25234fc4530d3d 0xb640a246bf84ce) (w 0x1b6e2bc84408d97 0x1b7e2b0849b0b51 0x1102376c5610b9d 0x10fa378c43f07ae))) (q (q (w 0x108237cc5750892 0xd9a1e0c41f0782 0x13421f471984be 0xe3421e404d8876) (w 0x101c224804c871b 0x9cc385404d8aea 0x15ac29582b88e17 0x158406887268e83)) (q (w 0x1d2e203844b0e4f 0x27a3a8c34d06dd 0x13323aec3f900f2 0x1dce0ca8765894e) (w 0x1aca3bcc3930875 0x10fa359c0d70896 0x15f4164477f881a 0x142612485088f03))))) (q (q (q (q (w 0x1e0e24885610835 0x1e1606b8565054d 0x1e1e011802b028d 0x15f402080430ba1) (w 0x1e261d484c08ba3 0x7aa398c57d0e61 0xe3c17547918472 0xbae2bc843d087e)) (q (w 0x10f624a807902cd 0x13d427b85790721 0xeec22d83a4892b 0x102c06585cc89eb) (w 0x1e8e34e82b88b9b 0x1ada31bc6370521 0x67c26746b7820e 0x3f43d247bb87d6))) (q (q (w 0x1ef62fd85c90f4b 0x89611082250665 0x3f415d803b0861 0x1b5603386d48f7f) (w 0xe8a3e3c4550ead 0xdec02747c9835a 0x1f4603081348f9b 0x1aca3e9c5d10291)) (q (w 0xa9a248c5630922 0x181430e45638a9a 0x1c942a087848c3b 0x13dc1e884948fab) (w 0x13de0e08750892b 0x1c923a8c19b0ec9 0x1ce2392c57309fa 0x111c2e747398166)))) (q (q (q (w 0x10722e7c4070ac2 0x60c27747d78786 0xe262ae83888307 0x1be2025c2cf0095) (w 0x159435944ef880e 0x110e2bd84428d67 0x1f520e8c1d10879 0x15c4325443d85ae)) (q (w 0x18ae2ad862a8c97 0x5da130c56504c1 0x15942304177833a 0x136e28e84da88c3) (w 0x1c62015c02b0bd5 0x15c43df451d835e 0x18a62ad86288bd7 0x24a2efc5570bbd))) (q (q (w 0x166c18940938456 0xac61d382b08627 0x1932130c40b04c1 0xb4c015459b8aaa) (w 0x177e1d985de8057 0x1b4a049c5570125 0x2e43d0464d89ae 0x17662ec86768173)) (q (w 0x1b22369c5550521 0x90417080a3055e 0xaec10a8293051e 0x7ec2b782730da2) (w 0x854116828e855f 0xabe0fd8273055e 0x9cc157800f0525 0x135c0fd82170ab6))))))) (q (q (q (q (q (q (w 0xb860f38292855f 0xe0420080e70861 0xf043ce46f98ada 0x135c1c084ec8f43) (w 0x1efe079813089db 0x1f5608781050015 0x18d62fc86350959 0x1f662b683810861)) (q (w 0x1f6e07b827b0575 0x1e12069c0d30b1d 0x7be06b856503de 0x163e22981d90295) (w 0x1f7633984a70d11 0x19e23efc56b0cfd 0x1a1a3f0c5690ad6 0x19f63f0867d0ae2))) (q (q (w 0x10ba343c4470f05 0xeb2255c0ed0956 0x4ca1f8c3f707e2 0x13321fbc0ed0332) (w 0x178a1d9c4cf0766 0x1814316478387c6 0x1f8623484c08c0b 0x1fa3f1c5730d1d)) (q (w 0x1f961b283690672 0x1cc23f3c1e30525 0x128430f47318222 0x37c21147e9894a) (w 0x3cc15c47eb8aca 0x86a3f6c2730ae2 0x15343ab47ef83c6 0x35c2f382a50426)))) (q (q (q (w 0x2ac0a542138aca 0x65c09947578292 0x13420387788fe3 0x7ec10c47798aea) (w 0xaec29886f48fe7 0x1fde059859a8feb 0x51a3fcc0f7085d 0x7ba3fdc105018a)) (q (w 0x1bd20f7c27f059a 0x1a1a37ac0f30f2a 0x1d542114687880e 0x1e5619e85e28eab) (w 0x1ff613a82770ee9 0xda2301c3810c05 0xde420d428b8516 0x200606881448fff))) (q (q (w 0xa3a401c0690291 0xe4a402c1e30ab6 0x11cc26540498092 0xcb605b832c900f) (w 0x30a404c275051d 0x97410d40c3802e 0x44c38f41df83be 0x134238fc40b050e)) (q (w 0xede1f3839d076e 0x202e2fb81f90b85 0x20362c682fd0b41 0x16fa387c1b30e1d) (w 0x8c20e480f88fa 0x1ade03486b69023 0x13423c1c4730f05 0x192a409c47907ce))))) (q (q (q (q (w 0x192e25380fb0d3a 0xe9218ac4790629 0x3f42e148158942 0x1b44106828e902f) (w 0xf942f1420d86c6 0x1b460e5880086c7 0xbc2400c1b50e31 0xe1c218481981fa)) (q (w 0x82a1c3c61505e2 0x1a3a40dc047049e 0x8fc101481d8af6 0x85a40fc2170436) (w 0x16342d048218076 0x20962f8881e9047 0x1aee06782cd0d75 0x19fa413c2fb1045))) (q (q (w 0x89a35dc66d0d76 0xb0c1a5c34b069e 0x3c00a821a9053 0x70c0eb86509057) (w 0x1aee35d865c8ca3 0xa32416c5e9103d 0x86a417c1dd0602 0xbf44044831845e)) (q (w 0xcec1a085f69013 0x91412381788677 0xe942f8820282f3 0xa82123c37d0702) (w 0xd441045f185a6 0xdc01882169043 0x1e42410c8210862 0xc341464791804a)))) (q (q (q (w 0x1c40ae430d83ba 0x576086800a80e3 0x1e2a33dc5af0cf5 0x4240a0478b81ee) (w 0x20ce32e867f0fba 0x852080c1010015 0xc8c3e5483584aa 0xafa41bc67f0cda)) (q (w 0xcf42fd48398232 0x7140dd864e9077 0x9cc2f5479b8f36 0x20f6191866c8bd7) (w 0xe7e1cf83a10959 0x169a1d0c5350d51 0x14ac14744ad860a 0xbdc18085fa8d53))) (q (q (w 0x1aa635485a2907f 0x21060db81bf0c9d 0x89a421c0830129 0x5bc0b4807702a2) (w 0x7343324845863e 0xd54113484783b2 0x75c327435586ae 0x464005464f839a)) (q (w 0x171411341138226 0x20a415545c586aa 0x1b72424c27f05da 0x3cc097484b836a) (w 0x213e0418316909b 0x33e06786e10541 0x1332428c5c30fd1 0x6c432c48538336)))))) (q (q (q (q (q (w 0x406083810090ab 0xd1a3cac3390f29 0x216615d8857848a 0xb2219dc5c30675) (w 0x664097485b86ae 0x1f360f987cc90bb 0x13ea2d6c5930b59 0xce441d43918722)) (q (w 0x2176076885c9077 0x13ce279837b0e55 0x1b5a395c3eb0eb5 0x6c43e8475b8362) (w 0xc36186864090bf 0xb2410382f3044d 0xa40f842f38af6 0x20d60f988348c83))) (q (q (w 0xbca285c50b0759 0x99c3a142f386aa 0x164424685a88e87 0x19fc157868e891b) (w 0x20c35f486183c6 0x218e1aa818c8d7f 0x133a432c3550509 0x172441f43e587ca)) (q (w 0x21a602a813290cf 0x216a435c1b30e29 0x7741474207840e 0x81e2bd820690b7) (w 0x22c04382530721 0x94e0138798810f 0x1f6a1c8c44b0e61 0x112c3fd47318ae2)))) (q (q (q (w 0x1e2e2b8878a8f33 0x12aa350c22f0d41 0x156c17044ab87fe 0x13b62b684ec8fb7) (w 0x10aa3bcc4490ef1 0x156426f47fb8ad2 0x12b62ac84ac89bf 0x1bd2301c56d0c05)) (q (w 0x93c04346f58ae2 0x93e2b4842e810f 0xaba436c5510b45 0xe0c12342af83c6) (w 0xe1e2b68386848f 0x1efa3dec5710f79 0x6bc3e847bf80ce 0xd543af85c48fa3))) (q (q (w 0x1d7e03581428b8b 0x21ac437c5af0d19 0x9dc149486b8cba 0x2c620580b090e3) (w 0x1072373c0e10dcd 0x21ac2d648738052 0x151c28386de8b5b 0x15ec14282c30662)) (q (w 0x1fa142c57f05be 0x141c2d446df85ee 0x4c2435c865063e 0x16c4095487580ce) (w 0x13e2095c65d0e2a 0x25404d85430a2a 0x604435826d0016 0x8840b7816b01b6))))) (q (q (q (q (w 0xa1439080770662 0x195c33388650936 0x15ec2bf82df0ce2 0x6bc0d285af0ac2) (w 0x3b40958685031e 0x5ae2d680e10e2a 0xa1603a80db02dd 0x4ac33d816b10e9)) (q (w 0x12e4042818c8257 0x6341e9809c82d7 0x16c40954543810a 0x87c0a6412b8cba) (w 0x122424b83ac829b 0xbe418385fa843f 0x1f6c1ba86b485f3 0xefc1bc41e783ce))) (q (q (w 0x122613a8290877f 0x1c0a095c7bf0255 0x8ac1b444978192 0x1f9a180c301051a) (w 0xec21645ad8ab6 0xee2b880fd0576 0x86a07ec12b0cb9 0x6cc1b2412b84be)) (q (w 0x17ee2e0882c8b5f 0x1b92078c0f110d1 0x164624d85910812 0x211232bc1dd0f79) (w 0xca424d836f04c6 0xa2c10d41c5838a 0xa2e139865684c7 0x21aa194c83f0fc9)))) (q (q (q (w 0x3842a2854d0886 0x19c22b81330d72 0xb7c0d9849b0ac2 0x130c05d866d0d0a) (w 0x109c07e80b310de 0xf2430445458b62 0x4cc26783b3006a 0x66c21984ab0ea2)) (q (w 0x109c3ee867301da 0x2f42c98545006b 0x15162b4886f01fa 0x17ac1fe84570d71) (w 0xca22f5c4c3084e 0x19640e286850366 0x17ac2e4875b05b6 0x1fb415d8337048a))) (q (q (w 0x19b433f80f304e6 0x2dc05e80bb0166 0x15142b4886f01fa 0x2f42c98569006a) (w 0x1bec348886f01fa 0x8c04b40358cea 0x10ba07ec379004e 0x175405f41c587fe)) (q (w 0x10043fc40bf8b7a 0xd601a865c848b 0xeb439183dd09a9 0x10741bb802707e2) (w 0xb6e229841f0812 0xca631787390519 0x1d522a2c2731009 0x6322dec3fd0a5a))))))))) (q (q (q (q (q (q (q (q (w 0x20c2a181850d86 0x17ae2b487a28bab 0x195e03381a70265 0x1972333c23f0f89) (w 0x18aa338c6730daa 0x19c1fb467b86e2 0x1ae60fd835a8d6b 0x59a0d1c1a30dad)) (q (w 0x1fd2361c4230f5a 0x1b5e0fd86d581e6 0x15c40fd83810da9 0x1b960d2871a8dab) (w 0x4ca36bc56d0dad 0x20842e446fb81e6 0x9d413b801700fe 0x2014317828d0a62))) (q (q (w 0x19ac381c56903c6 0x6a38dc1ad0606 0x17e0f2837500be 0x7611082670039) (w 0x134217cc2f90fc9 0xd9a390c3e708f6 0xbe617c833d04ae 0x89a391c1a10ec9)) (q (w 0x69c426473984ce 0xb3408488488eab 0x11940b7476581ae 0x181424144658f5e) (w 0x84a2f0c5e10907 0x1a40a0421385a6 0x1e8e02d86148c0b 0xea3d6c2451031)))) (q (q (q (w 0x91417887ad0d3a 0x15430447ad8ad2 0x182630a812f0266 0x1bfa3bdc05b0ef5) (w 0x1f0c27447bd80b6 0x18641ba81e501fe 0x13b4284835a83cb 0x5640ad805e8fb7)) (q (w 0x6b426687e50f5a 0x3437382aa80bf 0x19fc0f782cd0af6 0x19d42b4835d00be) (w 0x190c3ed868f0e36 0x17e430d861f074a 0x6b426684750766 0x133c38d85cb07c6))) (q (q (w 0x17e3cb8561035a 0x3f4034873d0845 0x20c03c8075013a 0x3444228267081e) (w 0x19b433986590936 0x6d41f081598ac2 0x1c8c26684cb031e 0x17c3cb85930906)) (q (w 0xfe41f983ac82b7 0x6d4133c65902b2 0x1b9e30384cf031e 0x86c17b81790d41) (w 0x78c315862f0e02 0x1c8c35d845f0cea 0x7240ac81a10c96 0xfac1ca83970cb2))))) (q (q (q (q (w 0xf8433681250b26 0xffc21584590dce 0x17c3cb815b0ad2 0x18ac197867482b7) (w 0x132c37383bb091a 0x5641f383730a26 0x6840c785610cda 0x1e5c0ad83b3036a)) (q (w 0x54c361415980be 0x19cc0c783a90812 0x158430384cf0dce 0xf8c33680d10936) (w 0x17e02f879702b2 0x1c29f860f054d 0x1d94166827f0012 0x186c17c867f03de))) (q (q (w 0x5660d6847108f6 0x19fc347857b0ec9 0x186c32182f90fb6 0x1c6c33a81ad0bf2) (w 0x19d40ac84d107ce 0x158421387dd0b96 0x6b402f84a1094a 0x1b720acc7970e36)) (q (w 0x6d403283b70906 0x19b40db859104ce 0x127c21385930fba 0x56425384a1094a) (w 0xe9202fc79700be 0x11d43bd83e30c12 0xecc26684cf0cba 0x185437e4159835a)))) (q (q (q (w 0x20c00e415b874a 0x1dec390815a803b 0x56425284a10cba 0x1e5c0d6805f0b26) (w 0x164c0f2865c82b3 0x5e62b4805f0aa6 0x19720f2c1b30cb9 0x9fc10341ef80be)) (q (w 0x19fc0dc8845006a 0x2cc347866d0ce6 0x139438a86990cb2 0x3cc266847101c2) (w 0x7bc2558569085e 0x5e42b483ff02b2 0x17c3cb81e500be 0x17c3cb81e500e6))) (q (q (w 0xd40f283b2806b 0x13c201ac05f0f2e 0x16c07f81350f86 0x19d202dc55302b6) (w 0x15840ed81e301de 0xed41d884e881df 0x16c07785e109a2 0x128432e866d0366)) (q (w 0x15fc2c98035094a 0x17c2a9879706ba 0x9741b4403582b2 0x11d4266405b860e) (w 0x654339405f8942 0x3dc40b40ef8cda 0x17e412483cc81ff 0x2a0acc4ed06b6)))))) (q (q (q (q (q (w 0xd4437415b8196 0x5e61c086d8806b 0x4ba0f2c5cb0cb9 0x17410841ef8176) (w 0x3b40c8813280bb 0x2e415e85c88423 0x99e05180be8493 0x164c15ec6e30d21)) (q (w 0x14ec21d4307806a 0xe560708848865f 0x202a1cbc0110429 0x14b421543a983ea) (w 0x1e9a15bc2b70796 0x9cc05b80bd0752 0xf3629a843e876f 0xfa609983e90735))) (q (q (w 0x1a1433986950cfd 0x1c0411f821a8857 0x1fc222cc1e300ce 0x152427d445f80c2) (w 0xcbe29a832e88eb 0x11ee2d2851b0b4d 0x120e099800f025d 0x123612e830906d1)) (q (w 0xd4435244e98366 0x13c6187885a89db 0x1882289c4730749 0xd9a28dc56501ba) (w 0xcc36445918f72 0xad4241813304f2 0x15ac3c685910572 0xcfc0d083648067)))) (q (q (q (w 0x16460d787328907 0x11022c9c5510e5d 0x15f408883910bb6 0xde22d2c44b080e) (w 0xf441c945db8782 0x178617a84da8727 0x1072254c4a90995 0x124c28d45f98926)) (q (w 0x182608e85c48a37 0x106a307c4490a09 0x114c2fc46218aca 0x148429484308c57) (w 0x4cc06181348a43 0x17fe2b285fe8187 0x19fa300c0d70c01 0xa543f186438daa))) (q (q (w 0x1e7428242958aee 0xa862af82a10782 0x1cca282c7071009 0x6741b4455f836a) (w 0xc44282469584be 0xd22350c55508fa 0x16641b483650482 0x153415043498b1a)) (q (w 0x115416b86010543 0x1c943ec868e8b33 0x1d6407083fd0d12 0x192401681470842) (w 0x115416b855d0bea 0x1f1a14bc599052e 0x166622a855d0bb6 0xa5e33a85cb052d))))) (q (q (q (q (w 0x22edc0670df5 0xc84300c0670df6 0x4c32e46498d22 0xa7c2b9855d1092) (w 0x1974324867f0536 0x17e433646498d22 0x114434281a50bca 0x20f434245b78b6e)) (q (w 0x1a322fcc1b3034e 0x19242dbc5f90b6e 0xa7c11b865d0d22 0xa7c11b85b68bf3) (w 0x4cc1ca867e8b6f 0xe5634480670daa 0x1574210853f080e 0x19742db85e50cba))) (q (q (w 0x179611b829b053e 0x179422485810729 0x1a3c32e85b70aba 0x1a4414d829f0bf2) (w 0x4b6070812c853f 0xe5634487dd0c05 0x153c2ab858905c9 0x1a1418384d90d26)) (q (w 0xb140f9839506a2 0x19b402581a7025a 0x2cc06e84110016 0xb3c30882a50d62) (w 0xa5436b867f04fe 0x1a342ae84eb0702 0x19c224868908a2 0xa563aa867e825b)))) (q (q (q (w 0x44c16242098412 0x1a34104829505cb 0xa7414c866d0016 0x2cc06e80cb01be) (w 0x826224868908a2 0xa9413f86fb0cfd 0x1a242ae82090b0a 0x1f8c34780670892)) (q (w 0x1c4a096c65d025a 0x1144346812d0366 0xfdc342412d8cba 0x4b433980670b6a) (w 0x4b632e84490d12 0x416785db0cfd 0x82633a82970cba 0x171a14ac2a10549))) (q (q (w 0x157436a868f0fc6 0x11c04c42998d22 0x147417286590082 0x145c34286710eda) (w 0x12c19b85b50a2a 0x9fc30885870016 0x414c867f0aee 0x824358812d0cba)) (q (w 0x157433a8297053e 0x37414a40478d22 0x69c342866d05aa 0x19742ae80470366) (w 0x19d414b829f025a 0x1e8421040478d22 0x1a440238320825b 0x8261448640808f))))))) (q (q (q (q (q (q (w 0xa562ac83050d51 0x1b94336849b0d26 0x76c389829788e2 0xa66348865d00ce) (w 0x7c414ec02d10e5 0x55214cc2890532 0x5bc0b684090372 0x164432c82970846)) (q (w 0x8dc004802d060a 0x7b40f886930446 0x1b94336876d060e 0xa242ae81db0d0a) (w 0x197403384490d12 0xf5404a42098412 0xa860e7829f813e 0x1a4414c85b50411))) (q (q (w 0xa6614481f08413 0xa7423882950dc5 0x7c4342845503b6 0x1dfa14ac5b50512) (w 0xa5410442a58976 0x129421642098d22 0xb56203860e852b 0x45608a811b0015)) (q (w 0x1aa2023c209008d 0x15540ed829d08e2 0xdc099420988a6 0x12643db405780ae) (w 0x116417e87c485cb 0xa5c354875b0252 0x158423880670d26 0x76c21b812d053a)))) (q (q (q (w 0x19d40708553080e 0x7b411481f10052 0x252096c4270002 0x1d6c2668659031e) (w 0xa7424f818308e2 0x8407084070876 0x19b43d486728307 0x63c0d3819b012a)) (q (w 0x6c41f583e8872b 0x4ca21bc067080e 0x19c21b8659072a 0x4b40c18435072b) (w 0xa41108233046e 0x40f881ed0042 0x15e4070876d084e 0x72c2718164825b))) (q (q (w 0xc1433686850916 0x8dc34986a90622 0x19d40f685610446 0xa423887590842) (w 0x42c3ea829d005a 0x76c096865d0896 0x4b63b68553080e 0x60e2bc838b0e8d)) (q (w 0x10de24784850759 0x2cc43a4451853a 0x111c07084070782 0xde431044d98aca) (w 0x13641d6848509c7 0x11443ea81f10cba 0x4b434684470306 0x101c271412d880e))))) (q (q (q (q (w 0x2cc09744e3888e 0x124c33681910486 0x19cc2b284d909c6 0x1f5408a81f10cba) (w 0x45622380e1080e 0x13fc119823b0a31 0xcbc0f683d107b2 0x114421084b50aca)) (q (w 0x111c08a802d0052 0x45609684070afe 0xeb43ad82a10cb1 0x44424c848b0cba) (w 0xc14430866d0d0a 0x3842a986a90622 0x69c0f7432f88e2 0x1084336844b0cba))) (q (q (w 0xcbc34985610936 0x76c33a81ed0466 0x4b4070876d080e 0xb401081150d1a) (w 0x432e412d8052 0xf462138759065f 0x10e421a83950cb9 0x8cc11b829d0896)) (q (w 0xa41e881ed025a 0x3843b68021005a 0x7c2096c1150d1a 0x1a3409687d5065e) (w 0x90a08ac427022a 0x40f2865d0896 0x109c0f882890aca 0x7042dd412d880e)))) (q (q (q (w 0x10fc23483d70982 0x108429a85610882 0x101c2258143053a 0xcbe014802d0042) (w 0x126433683110d51 0x1a4c23483d7075a 0x14d42b08441087e 0x76c14e842108e2)) (q (w 0xe56014802d080e 0xf661d683f90789 0x19cc336819b0745 0x127c23684bb02da) (w 0xf741e9809882db 0x139432c816d07b2 0x5ec237416d893e 0x27c1ed83ad011e))) (q (q (w 0xfac1e286590132 0x11141bd83cf07c2 0x10542b0869302da 0x26620385350a6e) (w 0xbf43e281b10db9 0xa5c354812908b2 0x5b623880670aa6 0x19b405d81a70269)) (q (w 0x118c0b686930936 0x19741ca80670132 0x8cc11d8237065e 0x19d40f682210452) (w 0x84016802907a2 0x76c261812d000e 0x4543b685530afe 0x12d41e64099808e)))))) (q (q (q (q (q (w 0x101c01484510842 0x12d41c6412d888e 0x121406583ad0016 0x15943108421091e) (w 0x111c203812d03e2 0xbac10e868e825b 0x19cc0c8871482db 0x374336816d096e)) (q (w 0x154c0ed80b303ca 0x7c41448371088e 0x264346812d005a 0x15941218047022a) (w 0x111c096802d03e2 0x11c08a80990d1a 0x1f742664099880e 0x4b62dc868c822b))) (q (q (w 0x19b407086fd034e 0x1e6c3d5416d8462 0x7bc030866d0cb2 0x19620bdc0e10266) (w 0x5fc34680950eb6 0x19b40b781650926 0x63c03381310176 0x3840f6823302f6)) (q (w 0x2b40b2417b8cea 0xc4414640ab8156 0x5ec090417f8176 0x14409280250052) (w 0x1120c8c0e10262 0x8cc11c80950542 0x65c32c81eb0442 0x1440c881130ce6)))) (q (q (q (w 0xd740978131031e 0x19d40bf866d01c2 0x76c34480350d26 0x133c1e4861e808b) (w 0x1f7418a84330b86 0x4cc346865900a6 0x12ac0c781d3039e 0x14e34485690ce6)) (q (w 0x2ac0b7846b02a9 0x88c11c8053058e 0x19b4070811303d6 0x1a2401a869302fe) (w 0x2f405b80b303b6 0x5ea029c675008a 0x14c09080250042 0xd7409280450166))) (q (q (w 0x14e11b81ec808b 0x264023816d008a 0x1964076845e808b 0x2ae0dd81cf0ce6) (w 0xf4c266809710a9 0x89c045818d093e 0xeb43a8867302a2 0x11c424984990d1a)) (q (w 0xa40b2816f08d6 0x1e441a581eb0042 0x185440a84cc82ab 0x1d6c0d883150dfe) (w 0x19cc01c865900c2 0x1a341d68751078e 0x11ac23884930932 0x19b405582c702de))))) (q (q (q (q (w 0x76c01a869302fe 0x217c09640618466 0xf4c1f884be82db 0x6340c2809b08da) (w 0x5ee339878f0102 0x19640bd80ed10e9 0xa4064800b02da 0x55411980610166)) (q (w 0x19b43c880530156 0x1a4c0ed867502fe 0xa61568689006a 0x8c433680670421) (w 0xafc0f9831c80a7 0xb2c15681db0f1e 0xa434480530052 0xa604c8047008a))) (q (q (w 0x2dc05e82fd0751 0xaec35686c709e2 0x76c33a82730aa2 0x3cc01a86930ad2) (w 0xc8c2498464808b 0x68c3ad866d0d1a 0x102421040538aca 0xfec1fc8457075a)) (q (w 0x18604a809f07aa 0x115c1d684090485 0x26c1f983fb07f2 0x1db401086e9007a) (w 0x1841fc879c8157 0x14c32c80ab013e 0x63c2b281250eda 0x1efc09982550166)))) (q (q (q (w 0x15fc0ed80670252 0x19fc344804501e6 0xa602380990052 0x21b42d085fd09e9) (w 0xae43a0837d04f2 0x9741af85eb0dea 0x4a4099825706c2 0x1a4c2a881db00ce)) (q (w 0xa43428569006a 0x26434480f3008e 0x116c1be8634808b 0x3742de842f0862) (w 0x11c40d981a50cda 0x9cc2c940538aca 0xc14381812880c3 0x120422d86988157))) (q (q (w 0x17bc31681a5103e 0x172400283650b5e 0x14c42b4882105ce 0x14c099400580ce) (w 0xdd41fb800501ce 0x21b4094825700ce 0x14bc273852b008a 0x15a42a880ab0cea)) (q (w 0xd434980290d0a 0x76c02380990d12 0xd8403380c2800b 0x2ac002830b0252) (w 0x140c28084e71042 0xd4349855103b6 0x1a1404c86890ad2 0x14c429780470052)))))))) (q (q (q (q (q (q (q (w 0x14e0ed8128800b 0x9f407380a5025d 0x14c12b83610bee 0x168426f830905f6) (w 0x1a4c2a8852b000a 0x1a1404c8689006a 0x1602280470052 0x15c10180c302f1)) (q (w 0x17cc2f48067042e 0x11417d836104ae 0x76c002859302ae 0xa434280350d26) (w 0x8bc02380990d12 0x5e440e40a580a6 0x15c07080c30592 0x19c10b813303e6))) (q (q (w 0x142c9867504fe 0x1a1401a869303b6 0x11c04c86890052 0xcdc055c0450cfe) (w 0x55c014868506ca 0xfc37440a5814a 0x11841aa8743057e 0x37413f856505da)) (q (w 0xd540b583ac8187 0x8e403c811302a6 0xa6c0b7828502d2 0x85c1fd81f30186) (w 0x19cc32c849300ce 0x6cc0cc81af0d1a 0x19fc09280a5031e 0x164c33a80dd008a)))) (q (q (q (w 0xd434981db000a 0x26434480290d0a 0xbcc34740a5808e 0x16842c485290d32) (w 0x127c055827f06c2 0x11433f85510b8a 0x142c9867502ae 0x1a2401a869303b6)) (q (w 0x6e405280470132 0x1a14029825f0cb2 0x11c419340ab8052 0x5560ed82850187) (w 0x76c11c80c302dd 0x30c1aa80aa8187 0x11433f81550226 0x142c9867501ba))) (q (q (w 0x1a2401a869303b6 0x6e405280470132 0x1a14029825f0cb2 0xe7c34c40ab8052) (w 0x18341a481b30902 0x162c34786310c72 0x110c2fe85f30a52 0x1b8441185a108f6)) (q (w 0x5c405582f50536 0x164c33a827f0aa2 0xd434981db000a 0x19fc02380990d12) (w 0x95c0528157008a 0x14c014868504ba 0x29435a8672814b 0x26434480290d0a))))) (q (q (q (q (w 0x15405c807e814b 0x6941fb84dd10ba 0x16f441040558d26 0x14440f40ab8b82) (w 0x1db4299809f09ae 0x2cc05585e90b7a 0x170c2e9807103b6 0x100405a80a880e3)) (q (w 0xfec078807101ce 0xeec23e868d038e 0x163441182e908e2 0x1dec32c814d0f9e) (w 0x9542b2825f04ba 0xc2c0d283650482 0x19d402a86730aa2 0x15a434981db0b26))) (q (q (w 0x14c052866d006a 0xa43428045000a 0x1602380990d12 0x792014c47d0db9) (w 0x140ed80b3051a 0x1f3c1e585e2808b 0x1344390805f0f92 0x1fea029c55108fa)) (q (w 0xed41f683c90796 0xe6c3b6877680ab 0x15412d85e306fa 0x149c2c5807f0c4a) (w 0x21b426d87cf0b4e 0x154412e825704aa 0x94a02ac25f0cb2 0x18433a40718472)))) (q (q (q (w 0x85c1cc876f048e 0x1c404f805100d2 0x11dc14e841d06e2 0xfec02a847108fe) (w 0x14c346845303ae 0x95c12e8659008a 0xc2c1b4825504be 0x197434981db02ae)) (q (w 0x2643448035000a 0x1dbc0f84045808e 0x133401c87dc80a7 0x1264245868d075a) (w 0x10aa01cc4710926 0x2b409f83650ec2 0x59c02982f5029e 0x3441ae803902de))) (q (q (w 0x84034800b0392 0x86c10b81f304aa 0xe63b6805103b6 0x1964030c0510255) (w 0x19ca01cc1db0072 0xa6c15140718c96 0x52c0a1810305b2 0x3441ae84530926)) (q (w 0x1b040808070814b 0x8dc14d833280e3 0x1db40b3816f05de 0x1a34038814106ba) (w 0x1aaa054c0d10d12 0x196404282b102c6 0xeb4339849f07d6 0x122c39184cd09a2)))))) (q (q (q (q (q (w 0x1c405484710932 0x2ae34480a50d1a 0x5dc184847306c5 0x137439186070766) (w 0x19cc3ee86590d2a 0x7340db81c90d1a 0x17fc19940ad8d12 0x5bc34d82ef046e)) (q (w 0x5c4391847102ce 0x210c32c40c386ba 0xda42af822704aa 0x5bc17782f5046e) (w 0xc5432c40e782ce 0x8f404585e3012e 0x19d418285048117 0x1aa433a410383d2))) (q (q (w 0x5440b282f50636 0xf840458103044e 0x13441d684a1094a 0x122c266863b0f9e) (w 0x19cc07384710932 0x1a4c2a881db0186 0x940168009006a 0x114c249829c8013)) (q (w 0x2b405580090d1a 0x11433680d10072 0x1432e86930afe 0x11c04c8689006a) (w 0x196435f86728013 0x1a342af82270342 0x114c17782f5046e 0x63c14e816702de)))) (q (q (q (w 0xb6012802101a2 0x68432c82b10ce5 0x122c34683ad036a 0x9401684930932) (w 0x272016c0350042 0xf5c1e9804f106a 0x58c2e686ab0016 0xeb404282b10f22)) (q (w 0x126424586590ce6 0x2a40da81a100e2 0x15fc0ed80a50d1a 0x1a240168035031e) (w 0xee41de801a8073 0x177430d85c90182 0x1fc2c58821078e 0x11ec43684db075a))) (q (q (w 0x126424587cf0d52 0xd840ab800508e2 0x15a434985510436 0x11c04c8689006a) (w 0x7aa00dc00903b6 0x19cc0a782c70b9a 0x4ec229868d0342 0x2c050801b00a6)) (q (w 0x144030865900d2 0x76c068802d0072 0x26434480050cba 0x6e004818f008e) (w 0x11c424283f100a9 0x84034821b00a6 0x19b418581db00a2 0x1a3422980350d26))))) (q (q (q (q (w 0x8cc012807c805b 0xfc4042809d012e 0xe62478485075a 0x1e440f580810805) (w 0x50c06280d70016 0xb401c829d0202 0x1964339868d08a6 0x19b40d48193035a)) (q (w 0x26434480470036 0x240c780050cba 0x59c39a816e8013 0xb642c82b88037) (w 0x19b423e81950999 0x173405785230073 0x1eec32c80690016 0x1a1414c86750aca))) (q (q (w 0x11633980350d26 0x50416982990ce9 0x1432e87dd008a 0x1a2402380090d0a) (w 0x1f3410b40458132 0x19641f580650736 0x2c1d680890542 0x5bc0a781530932)) (q (w 0x8cc11b866d02ca 0x19d43c881eb0d42 0x1a4c0ed814105a6 0x143c27d404f806a) (w 0x1a3c00584f90086 0x7ec35783a10a96 0x19b441b83230a46 0xa2029c1f305a6)))) (q (q (q (w 0x1ec43e280298356 0x8fc029847d05fe 0x19d42b2821b042e 0x1a4c2a881db0532) (w 0x1a340278051006a 0x1432e80450d0a 0x1a24023868d0012 0x7d41a340458132)) (q (w 0x914398878b094e 0xa3c27887a5017e 0x19fc35086ad04e6 0x50416982d10cea) (w 0x76c022800d0042 0x1432e85510ad2 0xd434980090d0a 0x26434480470d1a))) (q (q (w 0x344350866c808b 0x1a2401a869303ca 0x1432e80470132 0xaec0b88856809f) (w 0x1b1c37584f10572 0x14e07082ad04e6 0xa4c1c18401017d 0x20cc34e842d085e)) (q (w 0x84029867f05a2 0x76c3508299001a 0x1432e85510ad2 0x38402780090d0a) (w 0x26434480350d26 0x17842174053808e 0x20dc41987cb08fa 0xb4c34485690cfe))))))) (q (q (q (q (q (q (w 0x213c27b40558cba 0xa432c815f012a 0x944132406185a6 0x184336832306de) (w 0x15415686eb069a 0x1a4c010802503d2 0x384344868d006a 0x9632e82d30aca)) (q (w 0x148c1b7828104c9 0xcdc01c82d30646 0x19cc3ee869d0572 0x159401281010d82) (w 0x19742b480530cea 0x1a4c0048685000a 0x2643448047006a 0x1a34027804501c2))) (q (q (w 0x19b43ee83a2804b 0x940c781cb0382 0x1a2401a86930d1a 0x1432e80470132) (w 0x1912012c0090d0a 0xb4c109858f046e 0x764229867503ca 0x19740048685004a)) (q (w 0xc441044009800a 0xa6414e84930cda 0x114c34480350d26 0x1432e80250012) (w 0xda2002c0470132 0x1f4a004c30b0352 0x12c43bf402585a2 0x116245841e8073)))) (q (q (q (w 0xc0c33687270d25 0x3443154047860a 0x8b4115828c809f 0x1560ce871880a7) (w 0x1861d383ab0939 0x11c423e8661083d 0x1f61fc840e80e3 0x2062be811d0ea5)) (q (w 0x1112044c2790751 0x10ea045c11d0afa 0x25e2bc84070896 0x15d4227810b0efd) (w 0x2861bc841c8133 0x1822052c3a70f11 0xe3c36d40a98372 0xa1c08b82c48157))) (q (q (w 0x3543b340ad8afa 0x30606a8810815f 0x1af2061c4a30bc5 0x15e421f40e781a2) (w 0x13436284ee8207 0x44e1168366809b 0x4ae2f685090989 0xe22019c22d0065)) (q (w 0xe220a5c1b30e2e 0x101c2248653009a 0x57e1f184ae82ab 0x1a220b1c3c9056d) (w 0x3a419d41658ed2 0xda4099825d01c6 0x22071c19906ca 0xed42f1400984be))))) (q (q (q (q (w 0xda41b285a70482 0x170a074c63b0f9e 0x18120b6c77b01e2 0x56c2114171820e) (w 0x56e33a85650fd6 0x133a095c5670255 0x5de1d984cd0f06 0x2020b2c57f02c9)) (q (w 0x12ec04c4081896e 0x5ae0e3816a8133 0x20320bdc5710489 0x474276417f8ab2) (w 0x39e22980e68323 0x13c20cac5710f49 0x43401241978ab2 0x4360dc85c4804b))) (q (q (w 0x16620b1c56d02c5 0xdf414a419d81ae 0x6a605b88708347 0x14120d5c55b03cd) (w 0x19c07141c78aae 0x73e1f783de81c7 0x74e2c5845b0b45 0x49a0edc7c10429)) (q (w 0x47c3c0412787f6 0x54c243846e823f 0x2bc2a6874c83cf 0x1a6034800a83d3) (w 0x7ae20484850d3d 0x35c05780210ac5 0x6fc0b840218aca 0x35e29b826a815f)))) (q (q (q (w 0x1520f6c53b0ac5 0x3940974055867e 0x128c30f40b98172 0x4bc3d1813483df) (w 0x80e1be845c83e3 0x1ce2104c3770839 0x134121421184da 0x3c4178404d880e)) (q (w 0x85603b87108427 0x1d7a10ec47d0cbd 0x14f42d440cd819a 0x3a607484d08443) (w 0x11e426583b50b3d 0x1261ed80488447 0x76a113c36b062d 0xc5c33a41db83ea))) (q (q (w 0x8ae19286748453 0x103a100c0e50401 0x20c0dc818b02c2 0x8be24587288317) (w 0x6e40b085950631 0x8de1a983188467 0x2aa11cc48f0411 0x4dc0f4423b821e)) (q (w 0x22209bc5650276 0xb343c2408984f6 0x12cc0f341e984fe 0x167433d841c83cf) (w 0xf740c2423d88e2 0xb2c33a41898312 0x10401f82be847f 0x8c61188674848b)))))) (w 0x84a128c0bd0659 0x8f2109c0bd016e 0x78c19386290166 0x46e08d80aa847b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,99512312578073),(1,30238717452295),(2,165),(4,68723839049745),(9,10133700633),(13,5111711971772587458231506138464396),(14,62871669679760696973426833),(16,7969822201690033561733),(18,65289927228437014676447367),(20,68725986533393),(21,7969880755084138324101),(22,292173194335214081405803020310),(25,2454332512987560175262018752946198),(26,16979533911),(28,9076811514592278274198),(29,423386197420032007),(34,9002997515050005274772),(35,7969939279881276203061),(36,15436669071),(37,1121500773102297223),(38,9187577549076723064964),(39,123708212748441),(41,29140346839060),(42,35737819144209),(43,21442624430087),(45,35737148063773),(46,4697825285),(47,436899197472735261),(48,1135030266232430748),(52,689131017068421252),(56,604180028913846394553193177140),(57,53332622827552),(62,7563953288127307718796),(63,222105711362097),(64,123709488029855),(67,74357461319992923332534415),(68,247726020004995076),(69,8191322758108935544991),(70,113260906021007),(73,8389009453),(75,1040453574143295641),(76,1121516718168203417),(80,990910678968729732),(82,123160269267102),(84,67103315912816914783772817),(85,8523368657784918950023),(86,968375087236694163),(87,6789117975588439728263),(88,6567757048903082606739),(92,122405768521960444662013958),(95,1033125766064871882756),(96,990910675546087557),(97,240189082487614001732624154655),(102,65287897924442826694860933),(103,6789217066326187810969),(105,65288783476248604302254213),(107,1130504673687797908),(113,292766963208495108),(115,1013396238090027144),(116,2535588431865418743148354831089696),(119,86871888371745),(120,47830903496711),(126,7674764377299790995598),(127,1787976884513071108),(128,87421443301508),(129,8523395679932775022742),(134,67102135271649454511538321),(137,292768064733552672),(138,963857188186193952),(141,8523368657784919023751),(143,7932955736241568268423),(144,963857191877664901),(147,8301823051074750234764),(148,3221520409),(149,1648383990983934022),(150,1581152),(155,6789217054780443140229),(165,9187469458829388292121),(166,2324550991755692310558),(170,136904097628375),(172,463920245481521228),(173,990907379896860724),(174,824242854582960260),(175,53331615809567),(177,56630687965263),(178,14362288247),(181,8301967182756440096913),(182,14647106625287097622546),(184,55616491376532992417734791),(187,37782510954677715259981856),(188,56630687858713),(189,51682885427219),(190,62870636590030026458628232),(191,68726724976693),(193,8523409190731657134287),(195,549703412597448901392638066830),(196,7637807818416556556438),(197,549708248595942827329437540497),(200,7932969247590541836447),(202,47832447205383),(203,68723033915437),(206,1121511768084127876),(209,53332153065494),(212,522446696249237523),(213,3556933637),(226,531476439183843350),(227,68725651243061),(231,8781663611061588770958),(232,8301958157414907936913),(233,563013731471810620),(237,531454995955310628),(239,4362444808),(242,9999646744),(243,9224385467181551575197),(244,100617461989529),(245,123709756448921),(246,950360688592978068),(247,14610258207773857251359),(248,1842020078498029588),(255,463906499438460975),(256,2089231806845254059076751081005060),(257,53332153065480),(259,8523220018653901873302),(260,990910679035838597),(262,292188910518474554870438731826),(264,12483698833),(265,15089828494601200279573),(266,7674624745370176069774),(270,563003285104205849),(271,16980353230),(272,9335178530961013309619),(273,4612235521360111845453),(274,1135012671898681519),(275,515041393987199099582081540232),(276,106115557081140),(277,139101174472756),(279,8080520668986331078804),(280,106115154288692),(281,477902286114173899521553211533),(283,869299744127836317),(284,1013428677172691077),(285,8523368657784918974599),(286,972846246237020213),(287,106115288719412),(289,1098997070428274820),(290,855785096552194183),(291,27204041017110589860069415),(292,14942006830837409136646),(293,7047444454062500708488),(295,544987237797478422),(296,27203708975707365537128454),(301,8389410893),(304,14496997523),(305,2398315446752919068680),(306,12953534641),(307,1033125767164584837124),(322,8117414157133615865989),(325,215419098289421144135032782852),(326,32988905898004),(335,7637744768020833730696),(338,9076784491345179041942),(341,609140250887782074883392061588),(343,6912663605),(346,34088551759894),(350,1015928),(351,855785096552431766),(352,1121499673590669484),(362,136903627669652),(365,604182749365906949537004658821),(368,522446697188720645),(369,9002993011450378305684),(370,14832746653),(371,19042574141505591390339090),(380,1819489987276832797),(384,292763115857379348),(387,2072663),(390,35061062616829162177069062),(393,37783285785502049341161509),(394,563003284902903825),(399,139100905914525),(400,2039904),(404,990910669304274980),(410,9298023809294114586780),(421,106115691372716),(426,105015642783903),(429,6912925734),(451,123616465476733266517180420),(452,136903963369620),(456,122060220588185),(457,126457864577158),(459,26390829277189),(465,563003286043754525),(466,224306412503116),(468,2140070034721686568964),(473,53332622811168),(475,982960056644340609500382961685),(479,14027366532),(480,1098997070428741780),(481,1613965),(487,5369282585),(498,436900846203306001),(500,609133602644441458769033109512),(504,123709689569425),(507,391848903789715464),(514,66498484090639526938181777),(526,120960776175764),(530,391847256133115935),(539,15101305038),(542,1121523862712123545),(545,8523224525002509770911),(560,828761849185288349),(570,9076870067984168173734),(577,436884902009823263),(580,522450546083667988),(582,68723839180832),(584,1139534415212748953),(586,71939646596776409890603142),(587,8117414157133750182035),(596,436899746759172127),(598,563009333223759925),(622,562985691508899871),(626,53332622385169),(628,563003284097703961),(631,136904097587350),(633,4990062092083231716573771790213142),(636,9076843046387410083975),(645,131407143452876),(649,15053106167432971141196),(653,123709488013469),(655,8523224525002509566087),(656,67625804152854),(658,531454996156563478),(668,1022418282630906004),(673,512564606734553706001419346056),(674,4026982453),(687,53330676514833),(711,8301904129062719357064),(712,35738154639377),(713,4612230989719984816164),(717,544968543952085012),(722,1035946124077375622),(726,3557179412),(735,436900847075696665),(737,218254266122244),(740,222652312633348),(741,10268876852),(743,139103322169492),(744,65289927187904617560219783),(746,37222724788103240020365959704943403144),(747,1139516820879220900),(748,7932964725840985636894),(751,8389271629),(753,3320765255823988736044),(755,7969822190145161560199),(757,4464535452035601326102),(760,7121289988698641997972),(762,9002839869819446263940),(763,217707194990636),(765,30829600810672487313489924),(766,224854020571180),(768,815204862559256601),(773,55616491367525793297211525),(777,1108004270018969750),(779,1015872),(780,292182262348916477983153397764),(781,222657145061452),(782,3320801288470640820242),(785,57128128270896396512624776),(787,563003285842878496),(791,4563894325),(793,1134992872366907445),(795,287220224957064504800886964228),(798,544969643463712790),(799,1098999269854691461),(801,100062471053337),(805,436896996973273119),(806,6912770101),(807,1013398437112283152),(808,1013398437112299536),(811,53328260309014),(817,436896996973273113),(819,2361444477154198085648),(821,292763116058705949),(830,136353804632183),(835,139103322169540),(843,292766964819157021),(849,68010047062919197062496392),(851,57429843203460139597349006),(854,544965795038658580),(857,120960708944025),(858,47833118138393),(859,65287861030954679141539975),(860,6912925751),(869,5030572429837740316498609529077908),(870,1121496924677243028),(871,1139531116677685405),(872,7969862735736215904406),(873,544968543817842708),(874,56630687752217),(876,4698177561),(879,1819489987679658033),(880,103915996954781),(881,2039932),(882,292763114783580168),(886,1139534415280095380),(887,1121499673590669476),(888,9076770979996205965462),(889,864776896871931929),(891,122602056810528),(892,56630687506451),(894,2147688470),(896,3557081096),(898,62870636653085369849487502),(900,4612208486565724725268),(901,562982942461566996),(902,562985691106394132),(903,4612122903329531928601),(905,2039872),(906,2147688468),(910,3557081113),(911,100615985537171),(912,53331481591837),(914,136904701313177),(915,1139529467074683033),(917,6510116881),(918,4353724365611360108575),(919,4612208471721847963684),(923,136901614051380),(925,15101304860),(927,113260906135695),(929,7674633752569565028488),(930,105565935476894),(932,972895730301067411),(933,139102650605721),(935,7969822190145161576581),(939,7969822190145161552008),(940,118210654806169),(942,7563957791726800871560),(943,65287897906426778783719557),(945,66497856797758229383905413),(949,11074117764),(952,562985691240456221),(953,436899747228540957),(954,3800290512154428325892),(956,1121522765952377038),(958,436899747496984607),(960,7932955736241568268438),(962,828761849185206425),(963,7969880750134456926341),(969,9002880406064719110308),(970,27203708975713965157310508),(971,2072640),(972,968375085223272584),(975,9003002018649632841885),(983,8117513251720191541405),(985,7969961827575153287318),(986,563013731270230075),(989,53332622434321),(990,29139205824517),(991,47832447000596),(994,2361444477154332344336),(995,1121511769090990233),(996,563003286044024861),(999,563013731270271035),(1000,35735805788177),(1002,118207768879236),(1003,120960775782541),(1007,12214804599),(1008,1008928926910234782),(1012,1783478785128718412),(1015,3557163016),(1017,56628540211208),(1019,671102868958666805),(1022,3800267998004917886980),(1023,9003002018649633030276),(1024,53330676531217),(1025,65288783381669163635449991),(1026,4026966066),(1027,563003286044237904),(1028,563013729055580196),(1031,563003286043729945),(1033,68725986926624),(1037,15436406927),(1040,531472590288748551),(1042,15089896049145634947078),(1043,563013732344012859),(1044,74356059178275094828253334),(1045,3221397509),(1047,35737685041172),(1048,59926403907592),(1052,7010591510957521100935),(1053,1819489987813892140),(1055,1819489987679658030),(1056,725166961448943632),(1057,53199193144132843315757192),(1059,1013398437112578076),(1061,53332488495121),(1064,29319956398883712532529156),(1065,436900847075713049),(1071,53327991832593),(1072,15436529717),(1073,67102135271650004401569934),(1074,8523224525002106986646),(1075,19647295310230786880356356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733207,get4 s2733207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb02129c3090bf9 0x147c08c8745066a 0x95613f82cf0096 0x71a135c1e30651) (w 0x7c2135c26b08e2 0x11cc1f183a50426 0x7c626684cf0766 0x532109c30504d5)) (q (w 0x433a42799012 0x9ee1a888388003 0x18fa02bc0570bf5 0x110c090427d85ca) (w 0x37423082ab0bea 0x13e4005412184fe 0xb3c10986748527 0x13f42b9855d0b0e))) (q (q (w 0x16d434286e30cfe 0xa542c28724852b 0x105c208815a852f 0x48436682550832) (w 0x16ac33f85730512 0xa5c2c185850b6a 0x48614a8449000a 0xda41fb825704f1)) (q (w 0xc140f184e90e1e 0x1a2403381210cea 0xa5437185570892 0x1a1414b865d0366) (w 0x16b2090c3210b6a 0x1bcc38a415b84e6 0x1a3414480dd03ca 0x56c33a42558166)))) (q (q (q (w 0x95605982550242 0x197213cc0230525 0x142c27942938cc6 0x9742f184fd075e) (w 0xce41b481210ae6 0x68c1b28627067a 0x50a0d1c3050242 0x19640df84fd04f2)) (q (w 0x38407d86730abe 0x48422a85730346 0x33403441a3860a 0x21431140cd8286) (w 0xddc01383ad0036 0x3340808139050a 0x6d433686730cb2 0x68c0c781ad0342))) (q (q (w 0xff433a86930e4a 0x107c204840b0a92 0xe24344829308aa 0x95409086850d1a) (w 0xe2434483070aba 0x7b420f41a384aa 0x9e62ae845505ae 0xa4a0e2c4a10389)) (q (w 0xe2434481a304f2 0x14090868d04aa 0x68e2da85b30d0a 0x19d212ac18305c5) (w 0x9cc386402b8056 0x19740d9860084f3 0x2012142c67505ae 0xa1414ac273060a))))) (q (q (q (q (w 0x161c34686e30d0a 0x15cc27e85b30b6a 0x68c209855d0242 0x101c224841a8347) (w 0x2ac00542858aba 0x101c06280d50faa 0x46c42986728157 0x1a3424f8471080e)) (q (w 0x2ac32e828509a6 0x46e22481a305aa 0x2c06485bf0cd9 0x127c269868d0236) (w 0xa14238855d009a 0x68c16a80ab0cba 0x16fc346404d8892 0x11c4277849f09a6))) (q (q (w 0x46c07086568237 0x197402680db0cda 0xa1416a84490156 0x60c21b404d8346) (w 0x1124142804d0d1a 0x482026c1a3080e 0x1a242d9868d0526 0x2ae3898125009a)) (q (w 0x19d413981e30e5d 0x155c389872505ae 0x2ac32e83070d26 0x13602686890242) (w 0x822055c27d0485 0xad208dc3ad05ca 0x832044c2b90112 0x10423a412184e6)))) (q (q (q (w 0x60e08587b28083 0x17d2022c4090089 0x1efa0d1c2430a9a 0xaec0fa85f7076e) (w 0x65c13980f30ae2 0xedc2fb420984e6 0x83613981970e16 0x1dca13ec3230ce9)) (q (w 0x10c1c9429388fa 0x12403b8705012a 0xa5e28d8674812b 0x1c2206ec0dd0ce9) (w 0x129403942998ab2 0xa6e0df875e80e7 0x8e2141c2830ce9 0x19d211cc45301aa))) (q (q (w 0x2ec180429d85a6 0xcac33a42a1834a 0xa9e15386748547 0x19d2154c2a90ce9) (w 0x31c33a40d981b2 0x32e0658674818f 0x19d206fc0df0ce9 0x9fc33a42ab8aca)) (q (w 0xa06140867484ff 0xb7a158c31b0ce9 0xa2416c42b58512 0xb063778674856f) (w 0x19d2163c6e10ce9 0x1d6433a42cb8d9a 0xb3e29c8674859b 0x19d2169c5d70ce9)))))) (q (q (q (q (q (w 0x1ebc33a42d58f26 0x986130867485af 0x19d216cc4610ce9 0x124433a404b8096) (w 0xba63c2867485bf 0x19d2112c2890449 0x10f433a42eb8d66 0x34e069867485db)) (q (w 0x19d2067c0cf0ce9 0x67433a42ef8be2 0x6e144801a833b 0x19d2178c7c70ce9) (w 0x35c33a41eb83d6 0x7b60f6867481af 0x19d2010c0210ce9 0x89c33a41e983d2))) (q (q (w 0xa2614486ca844f 0x19d209bc1370ce9 0x1e7c33a41a38346 0xb8605e82e085e7) (w 0xa0614082b10551 0x1512129c2fb04a5 0x150415342b18622 0x3e415d42ff8a6a)) (q (w 0x77441841f983f2 0xc2620582428603 0x2022058c2830161 0x14ac2d0431783c6) (w 0xc6e20483ac8633 0x5ba18ec4990809 0xd92191c07501b2 0xc1c34441138226)))) (q (q (q (w 0xc6e18d8422860f 0x30a192c3430849 0x1a9a061c17702be 0x2360db8189011a) (w 0x172c155802b0485 0xae16684070896 0x5de32c80290cd9 0x1a220c4c1cb03aa)) (q (w 0x754401402b8056 0xbbe00282ee83ab 0x114c01085e700d9 0x860ec829d0b1e) (w 0x163c229806b0345 0x8614e80210556 0xa4c33941a38d1a 0x9f401581a30cda))) (q (q (w 0x68e177822b0d26 0x1a3c28a85110929 0x7cc0fd8177044e 0x41c08082bb026e) (w 0x9c41b6827d01c2 0x1a4c14e800505d2 0x1ac00541078456 0x41c0a0817702e2)) (q (w 0x68c1b6869304fa 0x19fc01584270cfa 0xa0c16782ef0456 0x16d414e800505d2) (w 0x7a2010c0210d1a 0x172c010802b800a 0xa42d886928043 0x1b4433686590d1a))))) (q (q (q (q (w 0x5240ec810f03aa 0xa63cc800b021e 0x18da035c5b50d21 0xc41b282a10482) (w 0x155409a812f06d2 0x99a018c0bb0606 0xac32e4107802a 0x4de3398199021f)) (q (w 0xac32e81a50cd9 0x53c06381688057 0x50606e8168818f 0x2c08c816b0759) (w 0x54c06e816f00f2 0x31e06383230282 0xd5403b80dd02dd 0x1e41d640c7818e))) (q (q (w 0x20c09384b90966 0xa8c16383550316 0x124c063411987f6 0x19640c7802b0232) (w 0x6cc346810f035e 0x1a3a015c137021e 0x1343bc40c7809a 0x4660e4860a821f)) (q (w 0x202206dc0db0235 0xaac179411b8ab2 0x5062b58524826f 0x1c20a9c1d705b5) (w 0x8dc11940718556 0x5ae0f0828a82d3 0xd920b8c23d04d5 0x1df2019c3670066)))) (q (q (q (w 0xfac1cd417788e6 0x85c04986668317 0x74c07440938436 0x191a074c4d10796) (w 0x56409583ff070e 0xaa2095c6f90702 0x20842fd41598556 0x4d4008828c8347)) (q (w 0x69405d83030062 0x27c01e809a8023 0x7e00f806e8063 0xf63ab815d0291) (w 0xf601e82450015 0x9dc3fe80370bf5 0x78c2d681ab0262 0xa201bc71d00ce))) (q (q (w 0xa616880070ba2 0x1f8420e80c106f1 0x3d4433406f814a 0xfc0218612813f) (w 0xb0c126820a807f 0x2ee1438117015a 0x5e00c80170d59 0x1ab438582fd02d5)) (q (w 0x57617e84888033 0x6ae032825f0fe5 0x1741cd81630255 0x135c1c0806704b6) (w 0x6be1f783ac80bb 0xce19f80eb0065 0xca075c3e30951 0x2141d640338332))))))) (q (q (q (q (q (q (w 0x17e0d6805e83a7 0x7561b386df06c9 0x7d431e809f0241 0x9cc0fc872d067e) (w 0x1d8c154409f8ad6 0x42c14d40d981b2 0x30e40980c283af 0x6201ec74f0079)) (q (w 0x7d61398195017e 0xacc07f83970431 0x82e05a816c83f3 0x1ed20cbc273032d) (w 0xc14106421985fa 0xf92106c33d0672 0x7e40e2861b094a 0xbec19e883b0bee))) (q (q (w 0x97c2af8801062a 0x6d60da856b091a 0x3a2090c3050241 0x6b418587c908fa) (w 0x9220fcc55501d3 0x83409040b98172 0x19c1318714841b 0x172441d81d48437)) (q (w 0x1bf4001825d01ca 0x9cc17081b30436 0x25404540e58aaa 0x38e3de80e2812b) (w 0xda41b3834104a5 0x57c1d2861b00fe 0x1fe409817709ba 0x2a001c0030171)))) (q (q (q (w 0x172c1e040b981aa 0x35615584070896 0x6e43ae81d30139 0x2360a8808c813b) (w 0x12f40b0807d0759 0xd5c04180a9030a 0x6e408e831f0662 0x12f4431407d8d9e)) (q (w 0x4741f98085042a 0x151c11040838372 0x1a44238814a82a3 0x19a4068865a8297) (w 0xa141c483710c9a 0x11f4348814b009a 0x464005414b88e2 0x52c15e40af815e))) (q (q (w 0x19342d9868a8233 0x11c4026828506e2 0x25405441198232 0x2560dc840d0976) (w 0x193208cc1190d21 0x11c4341828506e2 0xe14128414b809a 0x16d40a5415f86fe)) (q (w 0x5a40b341198232 0x6ec064814f092e 0x52e08d80928193 0x17da08cc1190d21) (w 0x1e020a7c2fd061e 0x124045854d1036 0x22e25b80a88093 0x170a024c0490319))))) (q (q (q (q (w 0x1cb2054c0f901ea 0x12207ac56f03f6 0x1ac3424049823a 0x254136810c80d7) (w 0x4c37840958976 0x1b94059866d0156 0x11242ae80670e2a 0x6cc3488575080e)) (q (w 0xc84348401380d6 0xb8a009c0130157 0x4c32e40f98de2 0x2943f087fe8027) (w 0x16941c886f1000e 0x15d402684070aba 0x1a4a086c111089e 0x3442d586330532))) (q (q (w 0x1bc41d683c10166 0x113c2ba84070aba 0x26604c810b0e26 0x1a3c33f80f50ce5) (w 0x1c4c261804d021a 0x1a4400983210132 0x23413240138232 0x42415f836f04de)) (q (w 0x2e2046c1cb06a2 0xc40474099818a 0x89411a80770e0a 0x1a3a00dc16f0036) (w 0x4c344408f8daa 0x190c06386908027 0x3c42fd40b98026 0x156c0f181a90f7a)))) (q (q (q (w 0x19c05c82ad0026 0x201205cc06b0366 0x172441f81df0ffa 0x6a40fb81fd017a) (w 0x156c0f1835b0e2a 0x2e403581b300ce 0xaf2009c0ab0026 0x1ac32e84550426)) (q (w 0x1e52009c0130d22 0x2a035c2b9038a 0x127c1f440ab8612 0x2dc42840b989ca) (w 0x1c5440980f103e2 0x78441240c58f7a 0xe6c30c83a50706 0x131c264847908e6))) (q (q (w 0x19c00982030ad2 0xdec30940c7818a 0xdc409886d901c2 0x111c2e786870166) (w 0x1a4a078c57900ce 0x4400940f5806a 0x155418b82088023 0x20bc01b41098026)) (q (w 0xfac05c410d8212 0x1ef402b40b98362 0x78c0d4871d00ce 0x54202bc0130aaa) (w 0x2194162807d0a0e 0x176433786550936 0x6c42d882b50de6 0x1c740f980570336)))))) (q (q (q (q (q (w 0xab400985790afe 0x4c072861680fb 0x15c0d9807c81cb 0x1a3c34680e50cfe) (w 0x1a2203ec6890d26 0x1a3c349807d01e2 0x39629881a280fb 0x1f600980f500f9)) (q (w 0x2e2078c61d0625 0x78c0a5406380c6 0x1a242bc840700c6 0x1f4342812d00ce) (w 0x15ac10640b98d1e 0x15a08cc0130aaa 0x20408c868d0366 0x1a2433981190cfe))) (q (q (w 0x38a02bc07d0172 0x2e418280570332 0x78c049405780fa 0x31c0d882190173) (w 0x15543468109018a 0x1f402b801300ce 0x31e2dc8684818b 0x39440240c5818a)) (q (w 0x2dc009856903c6 0xc14084810d017a 0x1f402b8067018a 0x86423980f080af) (w 0x155413a811b02fe 0xfd40d7407d8026 0xbdc13a86d2818b 0x111c3eb40e38026)))) (q (q (q (w 0x9cc0ff820081cb 0x774029812881e3 0x19c42f80b880a7 0x15543cb869302ba) (w 0x426342812d0026 0x155413982e101e1 0x7c0e840f18026 0xeb402480310302)) (q (w 0x9b403b8705013a 0x22c0418095096e 0x19b432c868d07f6 0x19cc078867f0d12) (w 0x1f4407181b30332 0x38402981090022 0x13ac38a8131031e 0x1c72008c06700ae))) (q (q (w 0x7e05b80bd0eea 0x1f40af83e3079d 0x155410c847908e6 0x2e405b80130ace) (w 0x19fc2be80630c2e 0x16e4203868d055e 0xc603386890d0a 0xbdc024c2751009)) (q (w 0xa3a00fc031003e 0x97411686170632 0x7c0ee83010252 0x4c02b85550022) (w 0x14c01b401180ce 0x2f4095401f8daa 0xf3c0b183b1003e 0x15c008838102f2))))) (q (q (q (q (w 0xa1c41440118026 0x197200fc57d022e 0x11e428940118022 0xde25088068063) (w 0xa22029c3c302dd 0x101c0814057837e 0x5ec05f40638896 0x5400881250076)) (q (w 0x15541398291051e 0x1641ce40158026 0x27c339403b87d6 0x1964085805680b3) (w 0x120c2af80b30ce6 0x1a1420380470b36 0x4c2bf80110cfe 0x11e008868d0896))) (q (q (w 0x1bc438f80db0015 0x15f41528407007e 0x1c9c03f869280af 0x19cc0d08011080e) (w 0xe8c349407d8d1a 0x1f8420f807f8ac2 0x101c1c886f1093e 0x1a3400881110afa)) (q (w 0x19cc0d0807d0cda 0x34400840838d1a 0xd941a0830c8117 0x4c2aa8099005e) (w 0x19b418180b30022 0x19cc0d0808300fa 0x15c0a1407d8d1a 0x1f40088111036e)))) (q (q (q (w 0xf0202bc0470d0a 0x1bc424f83ad00fe 0x4442be84070722 0x15c33681ad0022) (w 0x1a1403e82a50d1a 0x11c2be80110222 0xda4120830c808f 0x155404c802f06ca)) (q (w 0xc0c05980110026 0x22c33681ad005f 0x112c342868d008e 0x16433f40478022) (w 0x414085800b001a 0x15fc15b81450bce 0x73422680130aaa 0x1b202bc011008e))) (q (q (w 0x39406083bf0036 0x13c376803f0de2 0x11340a184070926 0x4442be8011039a) (w 0x204008804700ae 0x44068804700ae 0x44226826a8037 0x173a01fc66d0606)) (q (w 0x64c01f8693005e 0x6c02386730cda 0x19fc3fb8144805f 0x4c2bf8011056e) (w 0x70c33683030102 0x113400d802f0216 0x6e3428011008e 0x1bc4031806f0285)))))))) (q (q (q (q (q (q (q (w 0x101c11d80990af2 0x3bc37b402f8896 0x87c1c58183012e 0x1d2c2b0841f08e2) (w 0x101c11d80990d26 0xfe008844b10c2 0x11e00d81890021 0x140423380eb0bc5)) (q (w 0x5cc05385970b3a 0x15140ad817102ea 0xd141a183a90186 0x1f5431e8141001a) (w 0x19cc023802f01c2 0x130c008844b10c2 0xbe009803f032e 0xb9400580c900d9))) (q (q (w 0xac4336404781b6 0xa943788143008e 0xfc017810b0382 0x8ec04c85790036) (w 0x442258861080e 0x1a342dc801a805f 0x51a017c67f005e 0x1f8404c80a10182)) (q (w 0xe4401486f1014a 0x15f4168844b080e 0x6c00884c30222 0x112c01e4029805e) (w 0x7041a88191050e 0xa6014868c807b 0x1cfc1d6807b0135 0x7c056838b04d2)))) (q (q (q (w 0x2c1f887490176 0x1d3c0a4802500da 0xa40ec844d0072 0x4442be801b05a2) (w 0x44401e8011005e 0x6c008802f05a2 0x1a4c01a86888037 0x1a0200fc0130036)) (q (w 0xe72012c01b052a 0x83c25683b50772 0x12940a0803100d6 0xce400a81070bfa) (w 0x9e42c981f9067a 0x440928121060a 0x15541398195032e 0x5c27340158026))) (q (q (w 0x93c0fa816b0a5a 0x129c149834502f6 0x49421280fb064a 0x7c2aa80250022) (w 0xec04940298026 0xb407f8017001e 0x56c0ed811b029e 0x65c13981e30a8a)) (q (w 0x7c01280150052 0x6c009857f0cfa 0xdd441080be801f 0x18bc146853104ee) (w 0x4409281e3100a 0x19dc18281f9002b 0x15fc33e800f0cf2 0x3e009801f0036))))) (q (q (q (q (w 0x4434684530425 0x3e007801f0d0a 0xf92012c01b0d11 0x88c3e285e3033e) (w 0xea429480191056 0x5040e2842f02f6 0x3ec19284a7068a 0x4c2aa8197084a)) (q (w 0x20ac01d87c48053 0x3dc07f8019002e 0x9cc17e814f005a 0x15140ed8013032e) (w 0x94014827303c6 0x7c007812d06ba 0x6c009857f0cfa 0xc741d6400f8cfe))) (q (q (w 0x15a400a4017845e 0x7c1828013004a 0x129c3dd86588033 0x964123401b804a) (w 0xdc3f787010316 0x1cac1f5806506e6 0x9400782ad0caa 0x23417a80148053)) (q (w 0x4c01285690ce6 0xa4008800f05a2 0x6e00c86170036 0x9b40b7829f05c9) (w 0x64342402980ee 0xbe00c8616805b 0xdbc02880290695 0x5408d82f50126)))) (q (q (q (w 0x34400c826f03c6 0x24400980250ad2 0x3c00882d10392 0x1a3400d802d005e) (w 0xbd4029400f8cda 0x940098569002a 0x211c068804f0926 0x4e00c8011001e)) (q (w 0x6400785b90cc9 0x1242f1400f8026 0x1c8402d807304ae 0x17c18181ad0cd6) (w 0x185c012868d001e 0x11f418881c68027 0x4e00780130d1a 0x44009845304d5))) (q (q (w 0x3e007801f0622 0x46042801d030d 0x1a22009c00f0161 0x56007866d052e) (w 0x1a2432c810b0021 0x1a5c33986510972 0xab400a81570616 0xeb41f780210d0a)) (q (w 0x1352008c00f03d6 0x17ac327849f0e76 0x3ec3b8833f00aa 0x32c153401988a6) (w 0x1c5200dc00f0506 0x1c843f4401d8416 0x7640781a7003a 0x7e0078493026d)))))) (q (q (q (q (q (w 0x7242f380d30015 0xa9a012c00f01a2 0x3c11f4029801e 0xbe00782a8805b) (w 0x32a018c00f01b9 0x3c06f4037801e 0xf600782aa8077 0xb0201fc00f04fd)) (q (w 0x3c1634047801e 0x13e00782ca8093 0xb32028c00f0451 0x3c1674053801e) (w 0x15e00782d280ab 0xb5a02cc00f05a9 0x3c130405b801e 0x18e00782e680bf))) (q (q (w 0xb62000c00f0001 0x3c0254065801e 0x1ae00782ea8097 0x33a036c00f05d9) (w 0x3c0f2406f801e 0x1de007829680e7 0x1c203dc00f0339 0x3c1784071801e)) (q (w 0x1fe00780d680fb 0x7a2040c00f03d9 0x3c1184083801e 0x23600782de8117) (w 0x1cda048c00f03d5 0x3c2e54093801e 0x25e007827c812b 0xbfa04cc00f0501)))) (q (q (q (w 0x3c010409b801e 0xae007802a8043 0x36204ec00f02b1 0x3c06a409f801e) (w 0x28606880cc801f 0x12a044c0a90111 0x1e1c121404b866e 0x254029844b0216)) (q (w 0x2a029c407007a 0x43a005c0370076 0x1f8201bc15500c2 0xdc029806b00c2) (w 0x24412a40378126 0x113401e8407012a 0x14e2a6805a8077 0x18622980950d45))) (q (q (w 0x5bc04f876b0139 0x19204ac031007a 0x252029c04900a6 0x1b202dc05b0a9a) (w 0x177c3f44065800a 0x2d40b6880f043a 0x3cc01a812f0d26 0x7ba036c1a70002)) (q (w 0x1344266808907ce 0xcfc0d080eb0226 0x212c32c81d70ce6 0x1ac1218471001a) (w 0x3601e84070896 0x4e403a829f01b5 0x1adc01280a10156 0x11601e805f008a))))) (q (q (q (q (w 0x17542a18049002d 0xefc172831a80d7 0x92c3a1807507e6 0x4fc3ae806b06b2) (w 0x11401e8013015e 0x1d442140138422 0x4f4080813b00de 0x26410880450026)) (q (w 0x6d433688410cb2 0x192c349867301d2 0x154c0068689006a 0x19fc346803d0fbe) (w 0x48a006c65d06ba 0x19640be8025006e 0x8c01380070f0e 0x1c428a85171096))) (q (q (w 0x6c349807d00f6 0x1942d584550102 0x1cc00686910126 0x1a34002803d0cba) (w 0x1c3318000800f 0x1082003c67f0d1a 0xfcc042854d01fa 0x196400b831d005e)) (q (w 0x6c401880970ce6 0x4cc336818f0336 0x134348845700da 0x421380f3011e) (w 0x1a14010865d00ce 0x1401e867f000e 0x81c02440078d1a 0xbc339868f0cda)))) (q (q (q (w 0x384076805d003a 0x4d409986930166 0x19c01f803d006a 0x20c32e80010056) (w 0x2c02583648003 0x1a44023804f05ea 0x452000c02b0002 0xd3c102811f04f6)) (q (w 0x14400581a708fa 0x164014866d0d26 0x1a14016808b00ae 0xfc041865d0002) (w 0xf4002868d000e 0x90c02180408003 0x42003c03d0156 0x3c349868f0356))) (q (q (w 0x1974344808d0076 0x1c073400b8cfe 0x10bc06d850d01c2 0xff424f84b90092) (w 0x7c26a805b0a7e 0x24406284530926 0xa6c03440078386 0x1482006c45300c2)) (q (w 0x2140e785a306f6 0xeb428584710972 0x384080823902a6 0xc2c0048659001a) (w 0x1ae434780070cda 0x31401e80190ce6 0x15c4229805f0122 0x16cc34840078aae))))))) (q (q (q (w 0xc1c34980070013 0x1cc33f800b084e 0x1972003c0010cba 0x1e00380050106) (w 0x1c32e80210d09 0x69400182f8800f 0x3f403c81268007 0x79c0438659018a)) (q (w 0x108c02982f50b22 0x26c040807f00aa 0x124c0de805b011e 0x19b400a803100ee) (w 0xb7401986730006 0xf41ae81250afe 0x3e2001c0090cfe 0x15f420384470072))) (q (q (w 0x10a436c400b807a 0x7cc10b831309c2 0x15ec41387cf0592 0x17435a868f029a) (w 0x2c344816501ea 0x28c19b825700c6 0x77c1b2836901c2 0x2cc01782f50266)) (w 0xf40338553026a 0x24015803f055a 0x1c00080050006 0xc06380008007)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h63 h114 h127 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u106 := (R (R (R Z4123 u42 42) u63 63) u127 127)
  have u50 := (R (R (R Z4147 u63 63) u114 114) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u120 := (R (R (R Z4164 u56 56) u63 63) u127 127)
  have u52 := (R u50 (R u36 (R u20 Z2663 20) 36) 50)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733207 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z956,(R u57 Z2080 57),Z3546⟩,⟨Z331,(R u121 Z1268 121),(R Z2351 u42 42),Z4069⟩,⟨Z539,Z1511,(R u50 Z2770 50),Z539⟩,⟨Z764,(R u36 Z1773 36),(R u128 Z3084 128),Z764⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1060 85),(R u106 Z2167 106),Z3666⟩,⟨Z406,Z1335,Z2383,Z406⟩,⟨Z560,Z1537,(R u57 Z2919 57),Z560⟩,⟨Z787,(R u37 Z1875 37),(R (R Z3180 u64 64) u190 190),Z787⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),Z2220,Z3818⟩,⟨(R Z482 u42 42),Z1389,(R Z2432 u127 127),(R Z482 u42 42)⟩,⟨Z612,Z1561,(R u121 Z2938 121),Z612⟩,⟨Z809,(R u101 Z1936 101),Z3319,Z809⟩⟩,⟨⟨(R u20 Z158 20),(R Z1206 u56 56),(R u37 Z2287 37),Z3944⟩,⟨Z512,(R u21 Z1449 21),(R u50 Z2560 50),Z512⟩,⟨Z705,Z1620,(R u121 (R u106 Z2978 106) 121),Z705⟩,⟨(R u20 Z897 20),Z2011,Z3427,(R u20 Z897 20)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z982,(R u121 (R u106 Z2096 106) 121),Z3601⟩,⟨Z344,Z1288,(R u106 Z2361 106),(R (R Z4132 u63 63) u127 127)⟩,⟨Z544,Z1515,(R (R (R Z2830 u53 53) u56 56) u63 63),Z544⟩,⟨Z773,(R Z1791 u33 33),Z3105,Z773⟩⟩,⟨⟨(R u65 Z69 65),Z1076,Z2185,Z3697⟩,⟨(R Z429 u137 137),Z1339,Z2391,(R Z429 u137 137)⟩,⟨Z570,Z1542,(R u57 Z2924 57),Z570⟩,⟨Z791,(R u101 Z1891 101),Z3209,Z791⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1142 21),(R u106 Z2252 106),Z3854⟩,⟨(R u106 Z492 106),Z1393,Z2450,(R u106 Z492 106)⟩,⟨Z616,(R Z1579 u63 63),(R u121 Z2942 121),Z616⟩,⟨Z814,(R u37 Z1959 37),Z3325,Z814⟩⟩,⟨⟨Z172,Z1222,(R u101 Z2304 101),Z3954⟩,⟨Z517,(R u21 Z1461 21),(R (R (R u50 Z2567 50) u52 52) u178 178),Z517⟩,⟨Z720,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3002 57),Z720⟩,⟨Z926,Z2026,Z3500,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u20 Z995 20),(R u106 Z2147 106),Z3613⟩,⟨Z353,(R (R Z1311 u28 28) u154 154),(R u106 Z2367 106),(R (R Z4166 u63 63) u127 127)⟩,⟨Z548,Z1519,(R u128 (R u120 Z2893 120) 128),Z548⟩,⟨Z778,(R (R Z1813 u97 97) u100 100),(R u121 Z3137 121),Z778⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1085 21),(R (R Z2194 u44 44) u171 171),Z3749⟩,⟨Z455,Z1355,Z2409,Z455⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1546,(R u57 Z2928 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z795,(R u37 Z1906 37),(R u128 (R u120 Z3305 120) 128),Z795⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R u106 Z2261 106),Z3897⟩,⟨(R u106 Z498 106),Z1426,(R (R (R Z2461 u44 44) u64 64) u176 176),(R u106 Z498 106)⟩,⟨Z647,Z1585,(R u57 Z2947 57),Z647⟩,⟨Z818,(R u101 Z1985 101),Z3373,Z818⟩⟩,⟨⟨(R Z270 u5 5),Z1235,Z2329,Z3972⟩,⟨Z521,(R u85 Z1487 85),(R (R Z2618 u52 52) u179 179),Z521⟩,⟨Z724,Z1712,(R u57 Z3015 57),Z724⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),Z2046,Z3506,(R (R (R Z933 u81 81) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u106 Z2158 106),Z3651⟩,⟨Z402,Z1322,(R u106 Z2373 106),Z402⟩,⟨Z555,Z1529,(R u120 Z2908 120),Z555⟩,⟨Z783,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3168,Z783⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1108 85),Z2206,Z3757⟩,⟨Z470,(R (R Z1364 u28 28) u155 155),Z2417,Z470⟩,⟨Z599,Z1554,(R u121 Z2932 121),Z599⟩,⟨Z805,(R u37 Z1911 37),(R u128 (R u120 Z3310 120) 128),Z805⟩⟩,⟨⟨(R u36 Z154 36),(R u20 Z1188 20),Z2276,(R (R Z3917 u63 63) u127 127)⟩,⟨Z502,(R Z1442 u84 84),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z502⟩,⟨Z690,(R Z1601 u127 127),(R u57 Z2953 57),Z690⟩,⟨Z822,(R u101 Z1996 101),Z3415,Z822⟩⟩,⟨⟨Z288,(R u57 Z1248 57),Z2343,Z4055⟩,⟨Z529,Z1503,Z2644,Z529⟩,⟨(R Z748 u143 143),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u121 Z3039 121),(R Z748 u143 143)⟩,⟨(R u20 Z944 20),(R u120 Z2053 120),Z3522,(R u20 Z944 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z962 u17 17),(R u57 Z2083 57),Z3547⟩,⟨Z334,(R u121 Z1271 121),(R Z2354 u42 42),Z4072⟩,⟨Z541,Z1512,(R u50 Z2771 50),Z541⟩,⟨Z768,(R u36 Z1774 36),(R u128 Z3090 128),Z768⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1062 85),(R u106 Z2168 106),Z3668⟩,⟨(R u1 Z408 1),Z1336,Z2386,(R u1 Z408 1)⟩,⟨Z564,Z1538,(R u57 Z2921 57),Z564⟩,⟨Z788,(R u37 Z1879 37),(R (R Z3181 u64 64) u190 190),Z788⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),Z2221,Z3820⟩,⟨(R Z484 u42 42),Z1390,Z2435,(R Z484 u42 42)⟩,⟨Z613,Z1565,(R u121 Z2939 121),Z613⟩,⟨Z810,(R u101 Z1938 101),Z3321,Z810⟩⟩,⟨⟨(R u36 Z159 36),Z1216,(R u37 Z2290 37),Z3945⟩,⟨Z513,(R u21 Z1452 21),(R (R (R u50 Z2562 50) u52 52) u178 178),Z513⟩,⟨Z706,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2979 121),Z706⟩,⟨(R u50 (R u20 Z898 20) 50),(R u36 Z2016 36),Z3428,(R u50 (R u20 Z898 20) 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z985 u81 81) u84 84),(R u121 (R u106 Z2100 106) 121),Z3602⟩,⟨Z346,Z1305,(R u106 Z2362 106),Z4134⟩,⟨Z545,Z1516,(R u120 Z2838 120),Z545⟩,⟨Z774,Z1808,(R u57 Z3111 57),Z774⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1077 21),(R (R Z2191 u44 44) u171 171),Z3703⟩,⟨(R u65 Z434 65),Z1340,Z2395,(R u65 Z434 65)⟩,⟨Z576,Z1543,(R u57 Z2925 57),Z576⟩,⟨Z792,(R u101 Z1895 101),(R u128 (R u120 Z3301 120) 128),Z792⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R u106 Z2253 106),Z3866⟩,⟨(R u106 Z495 106),Z1421,(R (R (R Z2456 u44 44) u64 64) u176 176),(R u106 Z495 106)⟩,⟨Z617,Z1580,(R u121 Z2943 121),Z617⟩,⟨Z815,(R u37 Z1960 37),Z3326,Z815⟩⟩,⟨⟨Z178,(R u120 Z1223 120),(R u101 Z2311 101),Z3959⟩,⟨Z518,(R Z1470 u157 157),Z2594,Z518⟩,⟨Z721,(R u128 Z1647 128),(R u57 Z3003 57),Z721⟩,⟨(R (R Z930 u81 81) u84 84),(R u36 Z2029 36),Z3501,(R (R Z930 u81 81) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u20 Z1001 20),(R u106 Z2154 106),Z3642⟩,⟨(R Z375 u136 136),(R (R Z1312 u28 28) u154 154),(R u106 Z2368 106),(R (R Z4167 u63 63) u127 127)⟩,⟨Z550,Z1521,(R u128 (R u120 Z2899 120) 128),Z550⟩,⟨Z780,(R (R Z1814 u97 97) u100 100),Z3158,Z780⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1103 85),(R (R Z2195 u44 44) u171 171),Z3750⟩,⟨Z459,Z1358,Z2412,Z459⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1548,(R (R u57 Z2929 57) u185 185),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z796,(R u37 Z1907 37),(R u128 (R u120 Z3307 120) 128),Z796⟩⟩,⟨⟨Z146,(R u85 Z1171 85),(R u106 Z2262 106),Z3902⟩,⟨Z499,Z1432,(R u128 Z2464 128),Z499⟩,⟨Z648,Z1587,(R u57 (R u50 Z2948 50) 57),Z648⟩,⟨Z819,(R u101 Z1986 101),Z3375,Z819⟩⟩,⟨⟨(R Z271 u5 5),(R u57 Z1239 57),Z2332,(R (R Z3980 u63 63) u127 127)⟩,⟨Z522,Z1496,Z2641,Z522⟩,⟨Z727,(R u50 (R u36 Z1724 36) 50),(R u121 Z3027 121),Z727⟩,⟨Z936,(R u120 Z2047 120),Z3517,Z936⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u106 Z2164 106),Z3661⟩,⟨Z403,Z1325,(R u106 Z2374 106),Z403⟩,⟨Z556,Z1532,(R u57 Z2915 57),Z556⟩,⟨Z784,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3175,Z784⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1109 85),Z2217,Z3810⟩,⟨Z471,(R (R Z1365 u28 28) u155 155),Z2421,Z471⟩,⟨Z600,Z1556,(R u121 Z2933 121),Z600⟩,⟨Z806,(R u37 Z1913 37),(R u128 (R Z3313 u127 127) 128),Z806⟩⟩,⟨⟨(R u20 Z155 20),Z1190,(R u37 Z2278 37),Z3933⟩,⟨(R u106 Z503 106),(R Z1444 u84 84),(R u50 Z2547 50),(R u106 Z503 106)⟩,⟨Z691,(R Z1603 u127 127),(R u57 (R u50 Z2955 50) 57),Z691⟩,⟨Z883,(R u101 Z1997 101),Z3417,Z883⟩⟩,⟨⟨Z289,(R u57 Z1251 57),Z2344,Z4056⟩,⟨Z531,Z1504,Z2646,Z531⟩,⟨Z752,Z1765,(R u121 Z3040 121),Z752⟩,⟨(R u20 Z945 20),(R u120 Z2057 120),Z3524,(R u20 Z945 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z979,(R (R Z2086 u33 33) u42 42),Z3557⟩,⟨Z335,(R u121 Z1274 121),(R u106 Z2356 106),(R (R Z4078 u63 63) u127 127)⟩,⟨Z542,Z1513,(R (R Z2777 u53 53) u56 56),Z542⟩,⟨Z771,(R u36 Z1775 36),(R u128 Z3097 128),Z771⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1066 85),(R u106 Z2169 106),Z3670⟩,⟨(R u1 Z414 1),Z1337,Z2387,(R u1 Z414 1)⟩,⟨Z565,Z1539,(R u57 Z2922 57),Z565⟩,⟨Z789,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3182 u64 64) u190 190),Z789⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1140 21),Z2222,Z3823⟩,⟨(R u106 Z489 106),Z1391,Z2437,(R u106 Z489 106)⟩,⟨Z614,Z1570,(R u121 Z2940 121),Z614⟩,⟨Z811,Z1957,Z3322,Z811⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u120 Z1217 120),(R u37 Z2291 37),Z3946⟩,⟨Z515,(R u21 Z1456 21),(R (R (R u50 Z2563 50) u52 52) u178 178),Z515⟩,⟨Z718,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 (R u106 Z2982 106) 121),Z718⟩,⟨(R u50 (R u20 Z899 20) 50),Z2020,Z3443,(R u50 (R u20 Z899 20) 50)⟩⟩⟩,⟨⟨⟨Z35,(R u20 Z990 20),(R u121 Z2102 121),Z3608⟩,⟨(R Z349 u69 69),(R (R Z1309 u28 28) u154 154),Z2365,(R (R Z4140 u63 63) u127 127)⟩,⟨Z546,Z1517,(R u120 Z2839 120),Z546⟩,⟨Z775,Z1809,(R u57 Z3112 57),Z775⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1078 21),(R (R Z2192 u44 44) u171 171),Z3746⟩,⟨(R u65 Z443 65),Z1341,(R Z2406 u63 63),(R u65 Z443 65)⟩,⟨(R (R Z587 u44 44) u140 140),Z1544,(R u57 Z2926 57),(R (R Z587 u44 44) u140 140)⟩,⟨Z793,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u128 Z3303 128),Z793⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),Z2256,Z3868⟩,⟨Z496,Z1423,(R (R (R Z2458 u44 44) u64 64) u176 176),Z496⟩,⟨(R Z640 u5 5),Z1582,(R u121 Z2944 121),(R Z640 u5 5)⟩,⟨Z816,(R u37 Z1961 37),Z3327,Z816⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u120 Z1224 120),(R u101 Z2317 101),(R (R Z3960 u63 63) u127 127)⟩,⟨Z519,(R u85 Z1475 85),(R (R Z2615 u52 52) u179 179),Z519⟩,⟨Z722,(R u128 Z1648 128),(R u57 Z3013 57),Z722⟩,⟨(R (R (R Z931 u81 81) u84 84) u114 114),(R Z2035 u56 56),Z3503,(R (R (R Z931 u81 81) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u106 Z2155 106),Z3644⟩,⟨Z400,(R (R Z1314 u28 28) u154 154),Z2370,Z400⟩,⟨Z551,Z1525,(R u128 (R u120 Z2902 120) 128),Z551⟩,⟨Z781,(R u36 Z1819 36),Z3166,Z781⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1104 85),Z2203,Z3752⟩,⟨Z460,(R (R Z1362 u28 28) u155 155),Z2413,Z460⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1550,(R u121 Z2930 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z797,(R u37 Z1908 37),(R u128 (R u120 Z3308 120) 128),Z797⟩⟩,⟨⟨(R u20 Z149 20),Z1182,(R u106 Z2265 106),Z3903⟩,⟨(R u106 Z500 106),Z1433,Z2483,(R u106 Z500 106)⟩,⟨(R Z670 u69 69),Z1591,(R u57 Z2950 57),(R Z670 u69 69)⟩,⟨Z820,(R u101 Z1988 101),Z3412,Z820⟩⟩,⟨⟨Z284,(R u57 Z1242 57),Z2333,(R (R Z4049 u63 63) u127 127)⟩,⟨Z524,Z1500,Z2642,Z524⟩,⟨Z734,(R u50 (R u36 Z1728 36) 50),(R u121 Z3028 121),Z734⟩,⟨(R u20 Z941 20),(R u120 Z2051 120),Z3519,(R u20 Z941 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1050 21),(R u106 Z2165 106),Z3663⟩,⟨Z404,Z1328,Z2379,Z404⟩,⟨Z557,Z1533,(R u57 Z2917 57),Z557⟩,⟨Z785,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3178,Z785⟩⟩,⟨⟨(R u65 Z115 65),Z1129,Z2218,Z3816⟩,⟨Z473,(R (R Z1366 u28 28) u155 155),Z2426,Z473⟩,⟨Z601,Z1558,(R u121 Z2934 121),Z601⟩,⟨Z807,(R u37 Z1915 37),Z3317,Z807⟩⟩,⟨⟨(R u36 Z156 36),(R u20 Z1193 20),(R u37 Z2281 37),(R (R Z3939 u63 63) u127 127)⟩,⟨(R u106 Z504 106),(R Z1445 u84 84),(R u50 Z2548 50),(R u106 Z504 106)⟩,⟨(R Z692 u142 142),Z1606,(R u121 (R u106 Z2975 106) 121),(R Z692 u142 142)⟩,⟨(R u20 Z894 20),(R u101 Z1999 101),Z3418,(R u20 Z894 20)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1256 u17 17),Z2345,Z4062⟩,⟨Z532,Z1507,(R u120 Z2678 120),Z532⟩,⟨Z755,(R u36 Z1770 36),(R u121 Z3041 121),Z755⟩,⟨(R u20 Z946 20),Z2064,Z3525,(R u20 Z946 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z980,(R u121 (R u106 Z2093 106) 121),Z3598⟩,⟨Z343,(R u121 Z1277 121),Z2359,Z4130⟩,⟨Z543,Z1514,(R u120 Z2794 120),Z543⟩,⟨Z772,Z1785,Z3102,Z772⟩⟩,⟨⟨(R u65 Z68 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,Z3694⟩,⟨(R u1 Z415 1),Z1338,Z2389,(R u1 Z415 1)⟩,⟨Z566,Z1540,(R u57 Z2923 57),Z566⟩,⟨Z790,(R u101 Z1889 101),(R (R Z3184 u64 64) u190 190),Z790⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1141 21),(R u106 Z2250 106),Z3825⟩,⟨Z491,Z1392,Z2439,Z491⟩,⟨Z615,(R Z1577 u63 63),(R u121 Z2941 121),Z615⟩,⟨Z812,Z1958,Z3323,Z812⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u120 Z1218 120),(R Z2299 u173 173),Z3952⟩,⟨Z516,(R u21 Z1458 21),(R (R (R u50 Z2565 50) u52 52) u178 178),Z516⟩,⟨Z719,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3001 57),Z719⟩,⟨(R u50 Z903 50),(R u36 Z2022 36),Z3498,(R u50 Z903 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u20 Z992 20),(R u121 Z2106 121),Z3610⟩,⟨(R Z352 u69 69),(R (R Z1310 u28 28) u154 154),(R u106 Z2366 106),(R (R Z4153 u63 63) u127 127)⟩,⟨Z547,Z1518,(R u128 (R u120 Z2890 120) 128),Z547⟩,⟨Z777,Z1811,(R u57 Z3124 57),Z777⟩⟩,⟨⟨Z88,(R u21 Z1080 21),(R (R Z2193 u44 44) u171 171),Z3747⟩,⟨(R u65 Z449 65),Z1353,(R Z2408 u63 63),(R u65 Z449 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1545,(R u57 Z2927 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z794,Z1905,(R u128 (R u120 Z3304 120) 128),Z794⟩⟩,⟨⟨Z139,(R u85 Z1167 85),Z2259,Z3896⟩,⟨Z497,Z1424,(R (R (R Z2460 u44 44) u64 64) u176 176),Z497⟩,⟨Z645,Z1584,(R u121 Z2945 121),Z645⟩,⟨Z817,(R u37 Z1969 37),Z3328,Z817⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u120 Z1228 120),Z2325,Z3966⟩,⟨Z520,(R u85 Z1481 85),(R (R Z2616 u52 52) u179 179),Z520⟩,⟨Z723,Z1653,(R u57 Z3014 57),Z723⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u120 Z2045 120),Z3505,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u106 Z2156 106),Z3649⟩,⟨Z401,Z1319,(R u106 Z2372 106),Z401⟩,⟨Z554,Z1527,(R u128 (R u120 Z2903 120) 128),Z554⟩,⟨Z782,(R u36 Z1825 36),Z3167,Z782⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1107 85),Z2205,Z3756⟩,⟨Z462,(R (R Z1363 u28 28) u155 155),Z2415,Z462⟩,⟨Z596,Z1553,(R u121 Z2931 121),Z596⟩,⟨Z804,(R u37 Z1910 37),(R u128 Z3309 128),Z804⟩⟩,⟨⟨(R u36 Z150 36),(R u20 Z1187 20),(R Z2274 u100 100),Z3909⟩,⟨(R u106 Z501 106),Z1436,(R u57 (R u50 Z2490 50) 57),(R u106 Z501 106)⟩,⟨Z671,Z1596,(R u57 (R u50 Z2951 50) 57),Z671⟩,⟨Z821,(R u101 Z1995 101),Z3413,Z821⟩⟩,⟨⟨Z287,(R u57 Z1245 57),Z2339,Z4050⟩,⟨Z528,Z1501,Z2643,Z528⟩,⟨Z743,(R u106 Z1756 106),(R u121 Z3029 121),Z743⟩,⟨(R u20 Z943 20),Z2052,Z3521,(R u20 Z943 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2166 106),Z3665⟩,⟨Z405,Z1331,Z2382,Z405⟩,⟨Z558,Z1536,(R u57 Z2918 57),Z558⟩,⟨Z786,(R u37 Z1873 37),(R (R Z3179 u64 64) u190 190),Z786⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),Z2219,Z3817⟩,⟨(R Z481 u42 42),Z1388,(R Z2429 u127 127),(R Z481 u42 42)⟩,⟨Z611,Z1559,(R u121 Z2937 121),Z611⟩,⟨Z808,(R u101 Z1932 101),Z3318,Z808⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u20 Z1199 20),(R u37 Z2285 37),Z3940⟩,⟨(R u106 Z505 106),(R Z1446 u84 84),(R u50 Z2551 50),(R u106 Z505 106)⟩,⟨(R Z695 u142 142),Z1614,(R u121 Z2976 121),(R Z695 u142 142)⟩,⟨(R u50 (R u20 Z896 20) 50),Z2009,Z3422,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨Z309,(R u121 Z1265 121),Z2349,(R (R Z4064 u63 63) u127 127)⟩,⟨Z538,Z1510,(R (R (R Z2697 u84 84) u100 100) u114 114),Z538⟩,⟨Z761,(R u36 Z1771 36),Z3052,Z761⟩,⟨Z954,(R u57 Z2076 57),Z3545,Z954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
