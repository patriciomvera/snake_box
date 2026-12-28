import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2733665 : Store4 := (node (node (node (node (node (lf 57349) (lf 2617548809) (lf 52232641470487) (lf 3178833)) (node (lf 918828892453707908) (lf 3557187603) (lf 12987084341976316379168) (lf 14228258832)) (node (lf 84023517438318590189256710) (lf 9298023808194401697964) (lf 811059) (lf 548899)) (node (lf 35736342749213) (lf 630851) (lf 3293463) (lf 1597526))) (node (node (lf 1089541) (lf 1532079) (lf 1810525) (lf 3457381)) (node (lf 1204243) (lf 1396149973036711974) (lf 13208364209916567142438) (lf 13087473688)) (node (lf 6789122479188201341064) (lf 12819325087) (lf 13946297033705294348346) (lf 1966115)) (node (lf 53330676293657) (lf 7315529805) (lf 3424553) (lf 1736790))) (node (node (lf 1006706695) (lf 15906349229) (lf 139103322218653) (lf 3482023)) (node (lf 29139004465157) (lf 68723839311931) (lf 1941739) (lf 105563585773596)) (node (lf 981886983818403986) (lf 869299194305118368) (lf 70926889590849) (lf 15772057652)) (node (lf 123705863938201) (lf 7449747535) (lf 3522869) (lf 16912449622))) (node (node (lf 1677795333) (lf 35737416622097) (lf 15101321435) (lf 3391869)) (node (lf 6641530511650192507012) (lf 106115557187741) (lf 16040714415) (lf 10603749406)) (node (lf 1302559) (lf 1630279) (lf 3482023) (lf 16912449590)) (node (lf 6778363941) (lf 12396644407632502292496) (lf 3227973) (lf 1966182)))) (node (node (node (lf 548883) (lf 1333122667527847972) (lf 1540278906820018198) (lf 3490135)) (node (lf 96217938927759) (lf 11363464594523139899412) (lf 1013431976714698912) (lf 15771762704)) (node (lf 83573018345606) (lf 35738356211759) (lf 8121131109) (lf 1736867)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 3490073) (lf 1597540))) (node (node (lf 2483134469) (lf 1417261) (lf 53332555702301) (lf 3539303)) (node (lf 82814444134824463330082835) (lf 106115288703129) (lf 7047274597) (lf 10201366552)) (node (lf 7969822190145161560200) (lf 11806208975238779502624) (lf 114852675792889672658419804) (lf 16912449571)) (node (lf 88521357631641) (lf 14027432133) (lf 3162411) (lf 1736811))) (node (node (lf 4764852231) (lf 7449485359) (lf 139103053652125) (lf 3375481)) (node (lf 86321931657363) (lf 35738221977645) (lf 68726792429613) (lf 10469687324)) (node (lf 51129505521685) (lf 1597507) (lf 1729453183732547648) (lf 12885426230)) (node (lf 106113677861009) (lf 7449862223) (lf 3522871) (lf 15772418144))) (node (node (lf 204809) (lf 11215908654132681342992) (lf 15101321375) (lf 3309953)) (node (lf 17044108140551) (lf 139100906021021) (lf 132507124990128) (lf 10604019742)) (node (lf 52231030431771) (lf 56630687948871) (lf 3178765) (lf 12885606464)) (node (lf 55528894275589) (lf 132505178579089) (lf 3211591) (lf 1966315)))) (node (node (node (lf 1335429) (lf 483373) (lf 15034163352) (lf 3375457)) (node (lf 927837190414786694) (lf 11363716799950764670996) (lf 55531981545509) (lf 85772107743256)) (node (lf 1261025489527685140) (lf 34638307647519) (lf 7852564533) (lf 15033720928)) (node (lf 18143888220177) (lf 1794255) (lf 3522845) (lf 1925187))) (node (node (lf 9463472261) (lf 7315234853) (lf 123709890977949) (lf 3309933)) (node (lf 84672462880915) (lf 4228358203) (lf 8121032805) (lf 16107372568)) (node (lf 87421711769747) (lf 11806492703664571285536) (lf 114852675792886373586534460) (lf 12080144436)) (node (lf 88521357598865) (lf 15906480325) (lf 3309867) (lf 16913170556))) (node (node (lf 9597689991) (lf 7449468943) (lf 53332690034719) (lf 3473785)) (node (lf 99516339658901) (lf 68723839311917) (lf 139104396091565) (lf 16107405340)) (node (lf 85837127663781805736280076) (lf 811075) (lf 3227907) (lf 704566)) (node (lf 1335331) (lf 16040714383) (lf 3277119) (lf 835684))) (node (node (lf 83572078723204) (lf 106114751766673) (lf 1843297) (lf 86871082516496)) (node (lf 47830433718279) (lf 106115557073053) (lf 1007733) (lf 10604183582)) (node (lf 86441664369572614550765582) (lf 5436399625) (lf 3358995) (lf 12885778496)) (node (lf 6912598055) (lf 5839151123) (lf 3457353) (lf 16913358972)))) (node (node (node (lf 1597575) (lf 1433773) (lf 14967087323) (lf 3514795)) (node (lf 7674566190327676371080) (lf 101167217803412) (lf 107598678058756990325784612) (lf 98966247473176)) (node (lf 101715631349909) (lf 12953575611) (lf 206716307144808) (lf 1335398)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 3326241) (lf 983107))) (node (node (lf 11074183301) (lf 15906250925) (lf 139103322218709) (lf 3244399)) (node (lf 29139004465171) (lf 104466222637210) (lf 893035) (lf 10469269532)) (node (lf 120409073901723) (lf 106115691389105) (lf 16980345020) (lf 123157382692916)) (node (lf 123705863954577) (lf 8707854109071898083468) (lf 3375413) (lf 876630))) (node (node (lf 1677795335) (lf 16040452239) (lf 52232909938719) (lf 3187075)) (node (lf 117110136316053) (lf 68723570810909) (lf 1648378493627121710) (lf 10940039198)) (node (lf 121508719730843) (lf 6778560517) (lf 3318163) (lf 876598)) (node (lf 811043) (lf 53331750412305) (lf 3440961) (lf 983140))) (node (node (lf 95117487743109) (lf 864788446912544912) (lf 12987084341976450695248) (lf 9664118800)) (node (lf 30238650327047) (lf 139100905971885) (lf 1007715) (lf 442403)) (node (lf 8191210140627843072142) (lf 1477237857080344584) (lf 3293461) (lf 138551351017536)) (node (lf 56628540203047) (lf 120960776315028) (lf 3195211) (lf 56628540203047))))) (node (node (node (node (lf 286725) (lf 3288653833) (lf 52232641372183) (lf 3359063)) (node (lf 1171471) (lf 3959873587) (lf 123710025179297) (lf 9664380944)) (node (lf 84023517546408279781031942) (lf 1564735) (lf 679987) (lf 1335363)) (node (lf 53328528793629) (lf 647235) (lf 3375385) (lf 15033172035))) (node (node (lf 1409359877) (lf 1925295) (lf 68725987057755) (lf 3539301)) (node (lf 1543675923) (lf 1396149973036711958) (lf 13208364209366475784230) (lf 14228324376)) (node (lf 7969714099905612644488) (lf 12819226783) (lf 2072701) (lf 1966243)) (node (lf 53330676293649) (lf 6241755205) (lf 3457321) (lf 15034122336))) (node (node (lf 1543577607) (lf 1433647) (lf 139103053717709) (lf 3359091)) (node (lf 10182728842672787832836) (lf 33539064504349) (lf 1958123) (lf 10469531676)) (node (lf 981886983952621714) (lf 869299194305052832) (lf 70926889394241) (lf 16107601972)) (node (lf 106113677893777) (lf 6375989319) (lf 3359031) (lf 15033204832))) (node (node (lf 1677860873) (lf 4362477613) (lf 123710025195679) (lf 3416479)) (node (lf 1237015) (lf 139101174472891) (lf 132507192107185) (lf 14228373534)) (node (lf 34636831121431) (lf 5839118407) (lf 3514795) (lf 12885450816)) (node (lf 3557072901) (lf 132506252353743) (lf 3293509) (lf 983142)))) (node (node (node (lf 9518817198302440767492) (lf 1333122666856742920) (lf 1540282755446259734) (lf 3539287)) (node (lf 113810124972175) (lf 11363716799950764785700) (lf 1013431976446263456) (lf 16107307024)) (node (lf 86871553228934) (lf 35738356211743) (lf 8121131061) (lf 704547)) (node (lf 35736342749201) (lf 1695949) (lf 3522841) (lf 835651))) (node (node (lf 2483200005) (lf 3288703013) (lf 68725987057693) (lf 3178861)) (node (lf 10134659219) (lf 12886417588) (lf 8121032807) (lf 10201382936)) (node (lf 1269787) (lf 11806492703664705601584) (lf 114852675792889672658419772) (lf 16912769148)) (node (lf 88521357631633) (lf 14832771277) (lf 3195179) (lf 1925332))) (node (node (lf 2617434119) (lf 4228243495) (lf 9298167940976811278492) (lf 3408249)) (node (lf 117108257235091) (lf 35738221977629) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 51131384569877) (lf 565315) (lf 3162371) (lf 548918)) (node (lf 123705863905425) (lf 14966989007) (lf 3178813) (lf 16107962464))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 14967070879) (lf 3342721)) (node (lf 30238650343447) (lf 106115557138605) (lf 1085498367919390896) (lf 10604036126)) (node (lf 52231030431767) (lf 56630687883271) (lf 3244301) (lf 123158187999296)) (node (lf 99517413499013) (lf 132506252353681) (lf 3293511) (lf 983147)))) (node (node (node (lf 1597573) (lf 385059) (lf 1794139) (lf 3408225)) (node (lf 927837191354310790) (lf 846777897163456660) (lf 59930162274341) (lf 86871619387416)) (node (lf 1261021641035644936) (lf 11732417495893935505438) (lf 1693423836756607080) (lf 819235)) (node (lf 35736342732825) (lf 1925327) (lf 3490079) (lf 1925315))) (node (node (lf 10000343173) (lf 7315365933) (lf 139103053766869) (lf 3342701)) (node (lf 1220629) (lf 12819341499) (lf 8121032805) (lf 10201530392)) (node (lf 102815008792731) (lf 106115691421881) (lf 139104127525053) (lf 13087703092)) (node (lf 106113677910169) (lf 13758931085) (lf 3326251) (lf 15033172054))) (node (node (lf 10134560903) (lf 12819243183) (lf 53332690001999) (lf 3506553)) (node (lf 117108525703317) (lf 68723839311901) (lf 1080994218401956012) (lf 10469965852)) (node (lf 88521223397525) (lf 1614019) (lf 3252619) (lf 15033172022)) (node (lf 303139) (lf 8781650092566125265038) (lf 3350935) (lf 876644))) (node (node (lf 24740957921293) (lf 132504104607917) (lf 53332690051105) (lf 9663963152)) (node (lf 47832447000599) (lf 139101174472877) (lf 958563) (lf 138549069316126)) (node (lf 122608365592727) (lf 5436383241) (lf 3178773) (lf 15772155968)) (node (lf 3691307015) (lf 121510599237829) (lf 3490121) (lf 1966200)))) (node (node (node (lf 1335443) (lf 1532077) (lf 14832853147) (lf 3539297)) (node (lf 7674638256168252850316) (lf 103366241058964) (lf 13208364209916567371846) (lf 10200989720)) (node (lf 119309428007061) (lf 106115691307167) (lf 206716776947816) (lf 1925155)) (node (lf 53330676293661) (lf 1679437) (lf 3211559) (lf 1597560))) (node (node (lf 13221666949) (lf 12684992677) (lf 123709890928797) (lf 3285391)) (node (lf 15944596496389) (lf 1548349) (lf 909419) (lf 10940022812)) (node (lf 837756402579759250) (lf 106115691323553) (lf 139104060407996) (lf 12080414772)) (node (lf 123708011454623) (lf 1695823) (lf 3391797) (lf 1925206))) (node (node (lf 73735) (lf 1450033) (lf 52232641437727) (lf 3219847)) (node (lf 99516339626117) (lf 68723570745373) (lf 16175194319) (lf 98966650126366)) (node (lf 8117288054694580748428) (lf 11953940561512599404548) (lf 3326211) (lf 1925174)) (node (lf 1351843) (lf 6510223437) (lf 3506497) (lf 16912449636))) (node (node (lf 95118293082253) (lf 1080969475564880044) (lf 12986944728738600452128) (lf 105562780467216)) (node (lf 47832447049751) (lf 139100905971869) (lf 1007699) (lf 1335350)) (node (lf 8191210140077751713934) (lf 1477237857751449608) (lf 3162391) (lf 1736771)) (node (lf 56628540137479) (lf 118761551593620) (lf 3244363) (lf 56628540137479))))) (node (node (node (node (lf 548869) (lf 7046832167) (lf 1540282755446358086) (lf 3408215)) (node (lf 9961593105863934074886) (lf 3691405331) (lf 1013431976714764496) (lf 123154966773776)) (node (lf 87421443301523) (lf 35738356244535) (lf 13651140117477859147826) (lf 1597603)) (node (lf 18144022437905) (lf 745539) (lf 3408153) (lf 15033983072))) (node (node (lf 2483101701) (lf 1532067) (lf 53332555816989) (lf 3359079)) (node (lf 1812111379) (lf 1396146124410372118) (lf 66527500755045) (lf 10201251864)) (node (lf 7969822190145161576596) (lf 1581121) (lf 68727731888189) (lf 983075)) (node (lf 87045020344130017658339344) (lf 7315497029) (lf 3506473) (lf 1736804))) (node (node (lf 2617319431) (lf 3288719399) (lf 121510330736797) (lf 3391859)) (node (lf 10182836929063844724740) (lf 68723570860085) (lf 1941613) (lf 13087506460)) (node (lf 1286173) (lf 869299194036617376) (lf 70926620958785) (lf 12080578612)) (node (lf 123705863938193) (lf 7449731143) (lf 3473719) (lf 15033221216))) (node (node (lf 1677860873) (lf 35737416605713) (lf 15101321423) (lf 3383707)) (node (lf 30238247673875) (lf 103916399665309) (lf 132507191877809) (lf 10603905054)) (node (lf 52229017165847) (lf 6912925767) (lf 3547567) (lf 13087801408)) (node (lf 6778429477) (lf 132505178595473) (lf 3342661) (lf 16912449638)))) (node (node (node (lf 1106053) (lf 1333122667527847944) (lf 123709622493337) (lf 3211615)) (node (lf 96217938911367) (lf 11363716799950764785684) (lf 1013430876934635680) (lf 9664659472)) (node (lf 1253401) (lf 35738356146207) (lf 8389566565) (lf 1335382)) (node (lf 53328528793617) (lf 1794253) (lf 3293467) (lf 1597542))) (node (node (lf 4630683653) (lf 4094042157) (lf 123709890978005) (lf 3195245)) (node (lf 10403094675) (lf 12416614552) (lf 8121032807) (lf 10201423896)) (node (lf 32437673631771) (lf 11806492703664705601568) (lf 114852675792889672658288700) (lf 12080037940)) (node (lf 106113677910173) (lf 15906513101) (lf 3244331) (lf 1966292))) (node (node (lf 4764917767) (lf 7449468967) (lf 1826911) (lf 3424633)) (node (lf 117110136283283) (lf 68723839311925) (lf 13429788191944845393964) (lf 10469802012)) (node (lf 85835946946058649289785356) (lf 581699) (lf 3187075) (lf 1597494)) (node (lf 123708011454617) (lf 16040730831) (lf 3162431) (lf 15033368672))) (node (node (lf 84122371432581) (lf 132504104607919) (lf 14966972575) (lf 83572547584016)) (node (lf 47830836387863) (lf 106115557138589) (lf 1085498367919390896) (lf 15771877406)) (node (lf 86441664234464075638292494) (lf 98531217821735768159698950) (lf 3293453) (lf 12885721152)) (node (lf 94569074278532) (lf 1008921229322190992) (lf 3375433) (lf 1925240)))) (node (node (node (lf 1204359) (lf 483363) (lf 6376104027) (lf 3440993)) (node (lf 44533509398541) (lf 103366442524836) (lf 107598678076773038304280644) (lf 10200834072)) (node (lf 1261025489527685128) (lf 11732412989545260630046) (lf 1693423836756607080) (lf 1335396)) (node (lf 53328528777241) (lf 1794243) (lf 3522847) (lf 1966147))) (node (node (lf 13221568645) (lf 12685025453) (lf 121510733455517) (lf 3162479)) (node (lf 15944596496403) (lf 12685107355) (lf 860261) (lf 138548666662936)) (node (lf 120407194837147) (lf 106115691421873) (lf 16980476124) (lf 14228553780)) (node (lf 123705863954585) (lf 15906611405) (lf 3178801) (lf 819286))) (node (node (lf 1122313) (lf 11879702671) (lf 53332690001951) (lf 3539321)) (node (lf 99516071190661) (lf 33538661785629) (lf 1135037413930401964) (lf 138548935098396)) (node (lf 103914654638235) (lf 1613893) (lf 3260675) (lf 819254)) (node (lf 319523) (lf 1712209) (lf 3375425) (lf 1925220))) (node (node (lf 9887797121270329483268) (lf 132503030833297) (lf 53332689952801) (lf 10939924496)) (node (lf 30238650327059) (lf 139101174472861) (lf 958547) (lf 12080021539)) (node (lf 8191075032088930599054) (lf 1477237857751449668) (lf 3195157) (lf 16107700288)) (node (lf 6912663591) (lf 121510599237781) (lf 3539273) (lf 16913399932)))) (node (node (node (lf 1597587) (lf 1925293) (lf 14967070875) (lf 3375461)) (node (lf 7674638256168252850312) (lf 34638307680279) (lf 13208364209916567371814) (lf 105563317338136)) (node (lf 119309428072601) (lf 12953575599) (lf 8389615707) (lf 1335403)) (node (lf 35736342700049) (lf 5436448837) (lf 3375401) (lf 16912449603))) (node (node (lf 13221798021) (lf 15906218149) (lf 139103322218701) (lf 3309935)) (node (lf 29139004497941) (lf 35738222026805) (lf 876643) (lf 98966515908636)) (node (lf 981871590655615122) (lf 106115557171361) (lf 15973728446) (lf 12080431156)) (node (lf 88521223381137) (lf 5436465223) (lf 3473717) (lf 1966166))) (node (node (lf 1140924421) (lf 4362477615) (lf 12913153249393756454942) (lf 3277179)) (node (lf 117108525670533) (lf 95507501207548606221221916) (lf 16175194287) (lf 10603642910)) (node (lf 8117414157133615939732) (lf 117111747289221) (lf 3350935) (lf 1966134)) (node (lf 1351717) (lf 53331750395921) (lf 3522881) (lf 876646))) (node (node (lf 112710479126669) (lf 3691421747) (lf 12987084341976450695200) (lf 9664225296)) (node (lf 47832446984199) (lf 139100905906333) (lf 1007667) (lf 12885426211)) (node (lf 1318945) (lf 1477237857751433224) (lf 3211543) (lf 1736899)) (node (lf 88859811120685952352403462) (lf 120960574849172) (lf 3293515) (lf 88859811120685952352403462))))) (node (node (node (node (lf 286739) (lf 3288637449) (lf 1540282755446358038) (lf 3473751)) (node (lf 87420906365063) (lf 1482805) (lf 1013431976714764448) (lf 9664512016)) (node (lf 87421443301511) (lf 35738356244511) (lf 8389599349) (lf 1736739)) (node (lf 35736342749209) (lf 876635) (lf 3473689) (lf 819267))) (node (node (lf 4630585349) (lf 1053944579064430754) (lf 68725987057741) (lf 3457383)) (node (lf 3422724115) (lf 1396149973036613654) (lf 7047274597) (lf 123155503644696)) (node (lf 7969822190145161576584) (lf 35738356260897) (lf 68726792364093) (lf 1335416)) (node (lf 87046201075363972919820304) (lf 7315628109) (lf 3522857) (lf 1736806))) (node (node (lf 4764803079) (lf 4228259887) (lf 139103053717661) (lf 3252619)) (node (lf 10182836931262867980292) (lf 68723570860061) (lf 68726792429645) (lf 14228357148)) (node (lf 51129237069845) (lf 869298094524989600) (lf 1729453183732744256) (lf 138550545711156)) (node (lf 123708011454621) (lf 5302181903) (lf 3506487) (lf 15033262176))) (node (node (lf 139273) (lf 4362477585) (lf 123710025097375) (lf 3211649)) (node (lf 47830433718291) (lf 139100906021045) (lf 132507124990160) (lf 123155906297886)) (node (lf 52231030448159) (lf 5839052807) (lf 3383707) (lf 14228652096)) (node (lf 6778298373) (lf 132506252353741) (lf 3162439) (lf 1966187)))) (node (node (node (lf 1204357) (lf 1333122667527831560) (lf 14564360344) (lf 3318163)) (node (lf 113811198828687) (lf 11363716796102272647188) (lf 6913040483) (lf 138548129792016)) (node (lf 13745439023113) (lf 34638576148511) (lf 8389566517) (lf 15033172003)) (node (lf 53330676293663) (lf 1925325) (lf 3391773) (lf 876611))) (node (node (lf 4630814725) (lf 7315267629) (lf 139103322218715) (lf 3244397)) (node (lf 10403111059) (lf 12886417560) (lf 860263) (lf 15771828248)) (node (lf 10404369013426501156891) (lf 11806492703664705503264) (lf 114852675792889672121417788) (lf 105565196386356)) (node (lf 123705863954589) (lf 14832738501) (lf 3260715) (lf 1736824))) (node (node (lf 4765048839) (lf 7449600047) (lf 53332690034775) (lf 3449251)) (node (lf 86321931657349) (lf 35738221912093) (lf 139104396091597) (lf 10469818396)) (node (lf 85837127537679366701088780) (lf 680003) (lf 3195139) (lf 1736758)) (node (lf 123708011454609) (lf 14027448463) (lf 3211583) (lf 138553498501216))) (node (node (lf 79174032212100) (lf 132503030849681) (lf 1008928926708908190) (lf 85771570872336)) (node (lf 30238247673863) (lf 139101174472885) (lf 132507124760752) (lf 16107421726)) (node (lf 86441664369572614550798358) (lf 4765294601) (lf 3293455) (lf 12885737536)) (node (lf 3691372583) (lf 6107619411) (lf 3424585) (lf 16912449643)))) (node (node (node (lf 1335431) (lf 10994736881380318609442) (lf 6376087579) (lf 3490145)) (node (lf 6493974569610265067656) (lf 103366442524820) (lf 107598678076773038304280612) (lf 10939990040)) (node (lf 1261025489527668744) (lf 106115691405471) (lf 206716776947828) (lf 835619)) (node (lf 35736342732817) (lf 1925339) (lf 3178785) (lf 1966275))) (node (node (lf 13221601413) (lf 11879686285) (lf 123709890928845) (lf 3211631)) (node (lf 29138736029715) (lf 12819325083) (lf 991337) (lf 86871887822876)) (node (lf 120407194820755) (lf 106115691421857) (lf 16980476092) (lf 12080300084)) (node (lf 106113677910161) (lf 14832738445) (lf 3211569) (lf 835670))) (node (node (lf 1677795335) (lf 12819226767) (lf 53332689936415) (lf 3162491)) (node (lf 117108257235077) (lf 68723570810925) (lf 1957999) (lf 10603487262)) (node (lf 103914386186389) (lf 6778626117) (lf 3293443) (lf 835638)) (node (lf 417827) (lf 6510223439) (lf 3408193) (lf 1966180))) (node (node (lf 86321394720901) (lf 132504104607889) (lf 53332555735073) (lf 98965710602256)) (node (lf 47832446984211) (lf 103915996946589) (lf 958515) (lf 12080930868)) (node (lf 8191210140627843104918) (lf 1477224662940811272) (lf 3277077) (lf 12885884992)) (node (lf 6912532487) (lf 120960776315076) (lf 3162443) (lf 16912449656)))) (node (node (node (lf 873787397950718084) (lf 1433763) (lf 122060556427418) (lf 3391845)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 13208337187768711561254) (lf 10201096216)) (node (lf 119309428007049) (lf 12953575583) (lf 8389615675) (lf 1925283)) (node (lf 53328528744465) (lf 6241787981) (lf 3408169) (lf 16913031292))) (node (node (lf 7231862348606289805445) (lf 12684992653) (lf 123709890863261) (lf 3342703)) (node (lf 29138736029701) (lf 35738222026781) (lf 1007723) (lf 10469425180)) (node (lf 981886983952629915) (lf 869299194305118384) (lf 70926889590881) (lf 12080472116)) (node (lf 106113677893785) (lf 6376005711) (lf 3506485) (lf 983126))) (node (node (lf 1677795333) (lf 3288719377) (lf 12913148743045081579550) (lf 3375485)) (node (lf 117110136348821) (lf 106115557187765) (lf 132507191861423) (lf 105563719991326)) (node (lf 8117414157133615890572) (lf 112163408068740) (lf 3416479) (lf 983094)) (node (lf 3557138469) (lf 6510223377) (lf 3547567) (lf 1925222))) (node (node (lf 112710479093893) (lf 3959857203) (lf 12987084341976450596896) (lf 13087408144)) (node (lf 84022336846697872777953286) (lf 7084401006900703232156) (lf 811091) (lf 12886237248)) (node (lf 18144022470681) (lf 647245) (lf 3277079) (lf 704579)) (node (lf 3288653861) (lf 990910679573102740) (lf 3342667) (lf 3288653861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb2290c4bf0a41 0x10123fcc1810616 0x114c20247fb86ca 0x111c369436986d2) (w 0x7ac17b82928ffb 0xc7411340db81b6 0x198c30f43198632 0x1ffe22a840a8c3f)) (q (w 0xbb4400c2a9052d 0x201633286029007 0x201e24f85010549 0x15842b186270b8e) (w 0x7d420586070c12 0x170a2b0c365095e 0x20262c185638cca 0x184c405c6630cc1))) (q (q (w 0x203e23e8529101b 0xd7a048c2590121 0x20461fb83f90076 0x54e0a980ad0275) (w 0x56c0af82b50285 0x204e40285828287 0xa8a40ac503080d 0x206607d881784fa)) (q (w 0xa3240dc0fb0811 0x3b43ff481d817a 0xc5c18d82268fff 0x207e247849a862f) (w 0xfe22c7c6630b1d 0x198c2eb482181b2 0x209632d85f89047 0x1ad4413c2ef0a71)))) (q (q (q (w 0x199430848298d3a 0x159c32185049057 0x6ec23484868c87 0x20be1918226905b) (w 0x181e31386410c0d 0xa84418c5630b71 0x180e41586029067 0x186430b482b880a)) (q (w 0x16ea41bc5db106b 0x13dc28b48399046 0x15f407f483b8542 0x15f62b185d481ff) (w 0x20f635e80d90d8d 0x20fe38487ab0631 0xa82420c1a902e9 0x9f414748438b86))) (q (q (w 0xa4427b8288908b 0x1d1406c87ae8513 0x15662ac85808523 0xe242d8860f0bf9) (w 0x13741134581842e 0x211e17182f30986 0xd12424c5090a2d 0x14e2425c1b3063e)) (q (w 0x15742d9484d8576 0x20cc42245b3842e 0x16ec331864a9067 0x2114428c517109f) (w 0x20ce13e883290a7 0x14e242ac5010931 0x142c429485785f6 0x344069873490a7))))) (q (q (q (q (w 0x111c1fc483d907a 0x216e33185ba90b3 0x1e6e393879b003d 0x112622484cf0a75) (w 0x145a42ec44710ad 0x20e4198485f8a16 0x1ce40e6872e90c3 0x1ecc0e6876890c7)) (q (w 0x7040df876a90cb 0x7040d486e690cf 0x14ee262853a90d3 0x1764326c64f0c99) (w 0x121a436c51510d7 0x1892437c1b50872 0x16c410b46258cca 0x21c621c85388b63))) (q (q (w 0x21ce0da84690915 0xcb243ac44110ad 0x208c33048778afa 0x193c2ec4823865a) (w 0x19642d445a18b42 0x30c10b857310f3 0x85c43c856890f7 0x63c349456980ea)) (q (w 0xe24412863690f3 0x185432785ee90fb 0x193e23f837b0bdf 0x154243fc0670cd9) (w 0x2c2d688818c8e 0xb9c17c82269107 0x2c44085fa910b 0x203429648818712)))) (q (q (q (w 0xa2a443c481101b 0x13e424b488984fa 0x223613e82a09117 0xba617482fd044d) (w 0x15742ad42fd82be 0x157630c86088ab7 0x20dc19646098b8e 0x20ac23e488f88fa)) (q (w 0x208e411852c9057 0x11f241cc8390659 0x8e4273480d901a 0x224627384d509de) (w 0x17ca304c6090549 0xdec2d285f38c32 0x15942c545a5841a 0xd1417883168b17))) (q (q (w 0x2a449c1ad068e 0x210a2a8c5530aa2 0x12d41bc45538ace 0x225609981769087) (w 0x210a44bc0630229 0x15942d3484380d2 0x17262b285c88b4f 0xdde24085ef06ed)) (q (w 0x85a2b2c5650b81 0xf7c1bb45c19106 0x16b62d6821686ef 0xde22f7c4f90929) (w 0x5f408b488380d2 0x17ee2fd83889133 0x89a44dc2df044d 0x107a172c2f705ca)))))) (q (q (q (q (q (w 0x161217bc46b026a 0xa5a2c2c5bb0cc6 0x19042f8423b8476 0x227603b815e8be3) (w 0x152e2a6854b0015 0x11f22a6c6410b45 0x182420445a3832a 0x22860318682913f)) (q (w 0xa9a451c0ef0229 0x3b436e48a58616 0x22a62c2828e914f 0xa92455c061022d) (w 0x1a408a48ad84fa 0x79425a820a915f 0x159c2e182a49163 0x170e43b888c8acf))) (q (q (w 0xa3443bc4fd0a59 0x157e2af85bb0cc2 0x16ee205860308fd 0x22c2330c2750135) (w 0x4c405848b180d2 0x22d603680989167 0x120241cc8390515 0x176c30c83df0c2e)) (q (w 0x18322edc2670662 0x185e22f8389104a 0xc02412c0771169 0x99c1984301856a) (w 0x226e175889a916b 0x82245bc35507fd 0x140424b48b98b4e 0x83245ec28f1177)))) (q (q (q (w 0x13fc24d48bf80d2 0x9ac44d48c18812 0xc62461c3450682 0x23161a0834704e2) (w 0x27211cc2390a6d 0x1ec0af48c78112 0xbbc3f8889a9193 0xb8417882269197)) (q (w 0x86c0f6829485c3 0x233627f849e8437 0x14da467c26d0689 0x9cc18b48d1898a) (w 0x189a469c341068e 0xf8c24546278c82 0x1886320862091ab 0xce09380330249))) (q (q (w 0x1922320c8cd0811 0x236620588d7900a 0x101a46dc3650a26 0xae246ec51311ae) (w 0x4cc0ae48df8266 0x238e28387b091c3 0x2a472c3650f79 0xc0c1a0455b8ab6)) (q (w 0x12cc3eb48e78576 0x1d7407d86ee91d3 0x23b61b284a091d7 0xa62477c48f0939) (w 0x177c2ee423b8476 0x23c6247849e8bbb 0x22c1e948f386ca 0x6ec18b834487a7))))) (q (q (q (q (w 0x23d621c83f8862f 0x23de17982e3044d 0x165247cc03507f5 0x21ac19745958bbe) (w 0x12dc28c48fb8a2e 0x1d8416986be91fb 0x24062a087f491ff 0x240e20684391041)) (q (w 0x24161758273068d 0x1d5a483c2ef052d 0x242484c6eb01f6 0xd4c1af409187a2) (w 0xf4626084d286bf 0x7b2269c4c109a9 0x34440141ed83b6 0x133625c84cc81a3))) (q (q (w 0x7f2265c4b90995 0xd2c1ad41fd83aa 0xdb61a6836c86b7 0x211226ac4bb09b1) (w 0x6f441244d98a16 0x209625388f29007 0x2292419c50b1065 0xbe411c484581f6)) (q (w 0x86e112821a8473 0xc62112c3951021 0x155c00543958eb6 0x153e2a7800a8aaf) (w 0x2a2005c5550015 0x16a410b40a98ae2 0x15c62d582168aab 0xe2210bc5af042d)))) (q (q (q (w 0x17e41c445a98bee 0x16be2fe83888b57 0x14121c4c5ff0711 0x197429045058c8a) (w 0x148632b85208bef 0x1412054c6650151 0x18642c445058cc6 0x164e30c85928b13)) (q (w 0x17322c8c5df0b21 0x19642bd45cd8cb2 0x177e32c85e68af7 0x15522f3c6590c69) (w 0x19642d445558cb2 0x148632c85208b53 0x18b22bac65b0ae9 0x196c2a745f98cb6))) (q (q (w 0x15c632d85708a9f 0x17822d5c65b0b55 0x18ec00545e18c8e 0x85e31d82168017) (w 0x15ba2b6c60f0ad9 0x183c2bc456f8c1e 0x1636307858c8af3 0x17aa2f1c60f0bc5)) (q (w 0x183c2ab45eb8c1e 0x16be30785ae8aaf 0x7a2ccc5d30b31 0xd4c00f45d38f26) (w 0xd261a4801e86a7 0x7a2fec789003d 0x1d9400f45ff8efa 0x18663cf801e8c1f))))))) (q (q (q (q (q (q (w 0x7a316c797003d 0x1d3400f46358f02 0x19163c6801e8c77 0x7a323c6a1003d) (w 0x1ccc00f46578f0a 0x196e33f801e8cb3 0xe6200fc6c5003d 0x1c141cc401d803a)) (q (w 0x4e00983988cbb 0x197200cc0190731 0x1c7c2e943998e3e 0xd2638183488ba7) (w 0x17fa2fec7150bf9 0x1bfc30745ff8e12 0x186639586188c1f 0x18d2316c7230c59))) (q (q (w 0x1bec31d46358e1a 0x191638c86448c77 0x195a323c6970c8d 0x1bdc32c46578e22) (w 0x196e33a865a8cb3 0x89200fc6bb003d 0x12ac46d4225871a 0xe5637d83948cbb)) (q (w 0xcc2331c1e51179 0x15f4194466590da 0xa2a2bec30b1032 0x1b5233ac1e510aa) (w 0x170233fc2cb059a 0x19d2350c28104fe 0x19d6288885b0c3e 0x4c00c801d0f35)))) (q (q (q (w 0x3ec15146c58fda 0x119400c47058616 0x90429c471188c2 0xa32391c3d10e3f) (w 0x9f428a8733909e 0x1d96435832c8e9b 0x14523bec2cb0cc9 0x14243d247818eca)) (q (w 0x1e261b2873c8f0b 0x102c1f883670aa1 0x11642d7478d880e 0x21b43fc445b88b6) (w 0x1e5e25887548f27 0x1af23cfc4b10f49 0x14d2408c2cd05a6 0x14243ed47238e46))) (q (q (w 0xf8c242484f8a0e 0x142c39d486d88ca 0x12c439d48bd8a12 0x23ce25887da91b7) (w 0x145a2bec2cb0af9 0xb4c3fc890b90d6 0xc741a2490d8a82 0x2186430828a921f)) (q (w 0xa52488c35507f9 0x86e10d80398072 0xa541da823d07a1 0x170211ec5370a72) (w 0xa5a1e8c1f103ee 0x9ac113421b8436 0x3942a8427184e2 0x245605d81169227))))) (q (q (q (q (w 0x11f248bc1f511dd 0x74c104491988a2 0x2c2bf491b83aa 0x247e025891d8206) (w 0x248633c81c30d7d 0x394491c2850545 0x249e2a68650924b 0xa8a494c31f0db9)) (q (w 0x77414d492b8a06 0x15de0058576925b 0x247a497c3b30101 0x45410680b50176) (w 0x247e2d3858b022e 0x24c61d8803d06bd 0x1b12499c1f5093d 0x14dc29c83b50866))) (q (q (w 0x24de05a8556926b 0x4c00c801d0c1d 0x24ee0f982a49273 0x244a49ec31f0685) (w 0x3ac151491381de 0x25062ca816e927f 0x174216ec5cb05b9 0x172e1588313042e)) (q (w 0xff41d9803706bd 0x14a21d9c0df02be 0x147c2964943897e 0x14da163c2c7128b) (w 0x3a4440494789a2 0x22060d6893c81d3 0x9a426685f90b6d 0x16d22fcc22f0742)))) (q (q (q (w 0x18024a4c2690aaa 0x80c15245a98b52 0x18062c585c9022a 0x252e1a6834b1085) (w 0x253630f892d092d 0x153a4a7c4bd092d 0x12f4306849506b2 0x127a22fc61708be)) (q (w 0x3a430b49518a02 0x91c12282a681d3 0x254e12382a08c2f 0x82a4a1c4b91285) (w 0x14c24aac1d503a6 0x25662648957845a 0xdb24adc2c11289 0xd640818843122e))) (q (q (w 0x31c22880018002 0x45c08a85ab0146 0x135426380691296 0x15ec2ef85e70a52) (w 0x16d428f82c70aea 0x162c13489490b6e 0x17cc32486250caa 0x192c40589591286)) (q (w 0x20d424083bf0a12 0x24f2081c51b0ca6 0x17bc2944269836e 0x25522bac4c7073a) (w 0x4063457b80d2 0x1474228852d05a6 0x45c08a85810146 0x18fc26a80691296)))))) (q (q (q (q (q (w 0x16cc2bc85590bd6 0x189432a858b0b62 0xefc4a185f30c92 0x194c41a84810aea) (w 0x192c405895b0c3e 0x31a000c5090a36 0x13424f40c78aee 0x92412288ee8ab3)) (q (w 0x15de31086508493 0x14242478519092e 0xf0c1e4849a8b6b 0x177e034820a8b6f) (w 0x15622f3c58b115d 0x162c32a45598096 0x14642f7c1150bd7 0x14042fc849692b3))) (q (q (w 0x4543008617040e 0x12522fcc58b0b92 0x18c2fc4601891e 0x25762f5851a8bf3) (w 0x253a4afc06906f5 0x8b4295494f8972 0x28c06349618992 0xb04183832c92c7)) (q (w 0x13244458960860f 0x258626881ec9117 0x17f2451c0571145 0x2596009801d0032) (w 0x11fa4abc22f12ad 0x17c107496787ae 0x1a4107496983ce 0x45c025896292d7)))) (q (q (q (w 0x258e48d820d022a 0xdf44b6c5f30ca5 0xbbc39588ca92df 0xcc4435851a9197) (w 0x1d40a849718a8a 0x156c1c4856b082e 0xf6c1eb83df0aa2 0x11f402580a303c2)) (q (w 0x25a4107820d0902 0x164441a8115022e 0x1954329858b0b4e 0x24e22b5c0690a36) (w 0x14fc3bc49398ee6 0x1ec18c49738a8a 0x9dc33c49758686 0xb4c4b849778eba))) (q (q (w 0x11440f7891e92f3 0x250c16383890b62 0x25ee2d3820d1236 0x14242b582bb1299) (w 0x162c08b80b30c96 0x194c2f9894b00d2 0x146c32a85a71236 0x15ac1c3845e8ad7)) (q (w 0x7d41b688430922 0x153c2f4861f123e 0x156c2ab897b099a 0x192c405847d077e) (w 0x28c2a5862b0a12 0x162c08a804b022e 0x246c2f9894b041a 0x20d424083db12d2))))) (q (q (q (q (w 0x1a410781e10ca6 0xdb628d86550b4e 0x19421c3c92d0411 0x124628c845f8c4e) (w 0x26a17cc2f9128d 0x132a266c08b07ca 0xfe22b5c5af0c62 0x1a408b87a10166)) (q (w 0x162c238810d0822 0x1da42a2851b0caa 0x22f4c7b50966 0x20d423e825d04c6) (w 0x12cc2a2851b0ca6 0x37c12583869087 0xaec16886c90002 0x210c4b8832f12f2))) (q (q (w 0x97413185b08003 0x1c2c14380009087 0x11f432a85a70bba 0x151428d8653106a) (w 0xf4a000c4b30ed2 0x4c372836109b6 0xd541af845106f2 0x28c05d83fb01d2)) (q (w 0xf6c08a81170166 0x11c4086841100d2 0x1ee43bf870b0f76 0x1a0c1ea83bf089a) (w 0x110c21986c907be 0x1ef400087c1088e 0x12042f986550b16 0x20d42f4842108fa)))) (q (q (q (w 0x1da42a2851b0ca6 0x63d087b50966 0x220437280eb0bcd 0x25d40af436184b6) (w 0x18c34182770386 0x1d441b0896912c6 0xbb406f858b0b4e 0x10ac28d86c90caa)) (q (w 0x209c3d087c10a7e 0x1c343dd82870842 0x82a1b0c4b30efe 0x90c122889b125a) (w 0xf7c08b81030166 0x1c343dd828700d2 0x169c2c583250e16 0x20d4240847d0caa))) (q (q (w 0xd84259851b0ca6 0x40e29f87bd0f6a 0x28c1b6845101d1 0x1a408a811712c6) (w 0x11f41df858b050e 0x25a432988350902 0x12cc28d86550b4e 0x15d43dc877f0e16)) (q (w 0x192c30f880b0902 0x146c32988350a12 0x1ef41b0853f0966 0x1eda074c7b50206) (w 0x12cc29e84d7122e 0x4c00c86348207 0x4521b6c7bb003a 0x11b437280eb0bf2)))))))) (q (q (q (q (q (q (q (w 0x113420c847b06da 0x187c31288350206 0x192c32486530b16 0x12cc3a885190caa) (w 0xc641b083250a12 0x1eec38687bd05f2 0x209c1778537076a 0x124408143618f82)) (q (w 0xc6428484b30ea2 0x40e3dd870d05f2 0x169c08880b3070d 0x19540fa80eb0b16) (w 0x1b9428c87b70ea2 0x40c20c836d08da 0x209c29b83b506c2 0x1ef407487c105de))) (q (q (w 0x43da85090966 0xbb413b88808003 0x1b243b486e50d06 0x6540d08189033e) (w 0xc52000c7bd0002 0xd641bc40e98ba2 0x9dc0db83428207 0x245c1e2849e86c3)) (q (w 0xe1e0fa848f0952 0xd7a000c0010f7d 0x3341fc83fb075e 0x6ac04c43af801e) (w 0xe4404583e50896 0x89c44289468357 0xed62e486288723 0x150c21582d31045)))) (q (q (q (w 0x45440482a6878b 0xfee2a9859c87a7 0x1202225c5a10651 0x10ac23e43dd87ba) (w 0x9cc13682268923 0x174617c83188aeb 0x12522f3c575067d 0x158c15145e98c3e)) (q (w 0xe414b45f98baa 0x202615d88d08073 0x14d2411c4db1121 0x26a448c4cf0886) (w 0x1b92468c26f0112 0x86c2f3491f81d6 0xe44b082948bcf 0x131c24a40398a6e))) (q (q (w 0xa8a14ac50d06ae 0xd7a496c0eb0616 0x178c31843b18762 0x3ac1858170929b) (w 0xc240fc82a092c3 0x244c0fd82a483f3 0x258e2d885ad0aae 0xf061e083bd0935)) (q (w 0xdd24b4c63709a9 0x11fa4bac34d0696 0x3ac452445788ae 0x18543268512914b) (w 0xb34295497988fa 0x25f641a865292f7 0xf7c23f497f88fa 0xc4040419f833e))))) (q (q (q (q (w 0x144a018c09b013a 0x180c20340818956 0x1b4094460388fa 0x6c408381269303) (w 0xc641a0498380d6 0xe411e4985920a 0x49402981288073 0x203427d860280a7)) (q (w 0x261e03d809e847b 0x1154289897d08f1 0x233646687fa9313 0x262e0c7845508fd) (w 0x33e067806d0241 0x102a4c6c3d509d9 0x111c29c498f86ca 0x3c42ad499185ea))) (q (q (w 0x17ec1c4878d01ce 0x2656303849e9327 0x23024cbc35507ed 0xdea460c8050c4a) (w 0xfbc30149998bda 0xb444ab83309337 0x7540eb82a0933b 0x26860798408933f)) (q (w 0xd344d088d70a2d 0x158c32449a3869e 0x1514151885f134b 0xec1fc49a784fa) (w 0x4d4370403b87ee 0x2f408849a98d86 0x26b605683489357 0xc744d7c4dd0a79)))) (q (q (q (w 0x35c4d649b18f2a 0x1c0c4d888f6935b 0x106c20e85390f22 0x7943c349b38f3a) (w 0x4d436182d90516 0x201420480fb0dc2 0x1dfc32a86490aca 0xd3c1a6827d0a2e)) (q (w 0x26ce4d9853f0a0e 0xff41af803d0531 0xe343bd82a9135a 0xf64d987310836) (w 0xd7e32186490a2d 0x121c321c40d0ef5 0x1e6401e8783039a 0xf63a5841d0836))) (q (q (w 0xd2c1a684b706e9 0x26d620688209367 0x209c3ce850711f9 0x1dfc4d088050c92) (w 0x26de20d834f069a 0x14624dcc4ab0f15 0x26e44ddc8050c92 0x142c1a7834d1342)) (q (w 0x26dc4dec7310efe 0x1e643a5803d0d3e 0x268e4d1877e807b 0x268a4dbc0eb115d) (w 0x209c3ce49bf8a0e 0x8ac10b85f69383 0xa2c1988309060a 0x1c04165819b065a)))))) (q (q (q (q (q (w 0x15942ee83850f1e 0x12c424a49c384fa 0xd2c26287870a12 0x66c4d449c586a2) (w 0x187c4e249a9831e 0x1e1c28485170c96 0x12524e3c5450a6a 0x12944e4c5190aee)) (q (w 0x14241a8834b0f16 0x106c29a84c50f0e 0xfe24e6c79d1397 0x12224e7c41b135a) (w 0x27343cc49d187d6 0x1dec20689ce939b 0xd3c1a6881a939f 0x268e4d1869e9037))) (q (q (w 0x1504283874b139e 0x1e6401e8763139a 0x25604a8568939f 0x267419683310612) (w 0xb4c240815112b6 0x1b8409a86c30856 0x202c40288351036 0x192432985dd0b22)) (q (w 0x1dfc28b86550c96 0x15044e787831352 0xf43b189cd0a0e 0x143c787010f32) (w 0xf6095874b0702 0x5444ce80950661 0x10ac0cd82d30902 0xe04002878f0e02)))) (q (q (q (w 0x1354251878a812b 0x18fc1a88383069a 0x1c044ce81518b66 0x177418283090f1e) (w 0x1894325880b0caa 0x151428385170c92 0x1e541f483b88707 0x1314009844506ba)) (q (w 0x19f429880770116 0x1e441c181a3064e 0x141c28b864b1016 0xc0c0d481790a8a) (w 0x89c044867c864f 0x1e44381822904ca 0x11cc292833102a2 0x4c40bc8349064e))) (q (q (w 0x25436181330352 0xa7414f844d0a0a 0x20d4204840501c6 0x164440588050c4a) (w 0x192c32486530bba 0xd3428385170caa 0xd443c78701069e 0xc2418185450256)) (q (w 0x22417e4095860a 0x2443c8870300ee 0xbf628487868123 0x201432483278a2e) (w 0xee607184090707 0xd2429e809102f2 0xd340d48131088e 0x26b41818545069e))))) (q (q (q (q (w 0xd3c1a683b88123 0x1cc167814c8773 0x17dc2b98217018a 0xbf428289c30a42) (w 0x16444028409053a 0xc9c32a864b0c92 0x1e3c380834f069a 0xe141a88009000a)) (q (w 0xc1418485450256 0x1c04132815080e7 0x43403941518f1e 0x2543ce80910d86) (w 0x110c4e340738ef6 0x14e214ec791003a 0x4c1c2c2b50886 0x22c14e83490282))) (q (q (w 0x1cc33e81b102f2 0x2441dc83030f22 0x15143bd80950f3a 0x1e7404886c30336) (w 0xd22039c77b012a 0x4c422382fb113a 0x66c0d186c30cfa 0x11341c184048123)) (q (w 0x15141a7834d00e6 0x256259849880e7 0x15e403a80c5029d 0x1c0442182670ada) (w 0xe0400480050f1e 0x111c36182cb057e 0xaec11685390842 0x17742c8832d065e)))) (q (q (q (w 0x1514086812b0caa 0x1cc3bd8545064e 0x1b4155812080eb 0x4c44d3834901c6) (w 0x244361867d0e62 0x1d40be819b0346 0x1d8c3bd89ad00e6 0x21ea03ac74b007a)) (q (w 0x66c2398957048a 0xcb4195828d0a3e 0x9f4166888d0a0a 0x143c78701069e) (w 0x1640583510012 0x4a004c4751365 0x25c04f808b07d2 0x1e5433e806d00ee))) (q (q (w 0x6a412d879104ce 0xb4c36181310692 0x101400488fb065a 0x194c2ee88050be6) (w 0x141c28b86550c92 0xd3403980750f3a 0x15143a5803d069e 0x250430540098ec6)) (q (w 0x63c40d845501f6 0x4ac00486e10616 0x146a004c7630e96 0x1924197883b040a) (w 0x182c40285dd0b92 0x1ce0c7830b0a8a 0x263c180090efd 0x4f203ac07f0285))))))) (q (q (q (q (q (q (w 0x145a03fc1c1036a 0x14e43ce409192da 0x17743fc82d3018b 0x53c2a080c4829f) (w 0x3143058408818b 0x4fc37082b501f6 0xd340e081b50d86 0x1022062c77f069e)) (q (w 0x48a0a7c34f069a 0x1dec4d683ff006a 0xa7625b8378840b 0xd2c1a6838180aa) (w 0x38c321820488e7 0x1d8c3bf80c5029e 0x81601e874b0012 0x492251c96d06f1))) (q (q (w 0x1dec20688210556 0x38c1028349015a 0x24062877f029e 0x3163a5803d0ec6) (w 0xc9c2a088f50f39 0x1d8c00489ad081a 0x1dec06288050c92 0x816232853c818b)) (q (w 0x7415b850589b6 0x1dea290c13d027e 0xd22292c79d0872 0xf8c2b4c01d0026) (w 0x15e63c883ab0adb 0x1dec21b843b0a41 0x190c2bc879110e6 0x1e5401e8009018a)))) (q (q (q (w 0x31628385248013 0x19f40e483810241 0xd2c1a689b307be 0xbb40a043818552) (w 0x15dc24c4521856a 0x1e1c28484b30a32 0xd2c290829303ba 0x148615489ad06a2)) (q (w 0x1e0c29f80910701 0x6cc2838125081a 0xad4177813f0f3a 0x1484057829701a2) (w 0xa72048c9ad0552 0x252068c34b069a 0x142c1a8834b03ca 0x4fe3258514812b))) (q (q (w 0x187c14ec64b0a31 0x12dc3c380950a43 0x1dec04887310a16 0x1e2a004c009007a) (w 0xc7c29e84d70936 0x101425b86e1089a 0xd3c1a6877f1036 0x1924312880506a2)) (q (w 0x2461f3856c807b 0x146a292c53f1381 0x1a425b80d112da 0x12cc4dd89a08adb) (w 0x194c2f9894a8aef 0xbf42bcc4b30a32 0x15e43c345918f0e 0x17de234853c8af3))))) (q (q (q (q (w 0x2600485910d3d 0x1c0626d846d0a79 0x1e3e325861f0129 0xd3c1a685770efd) (w 0x22e431145778f0e 0x20862b286228ff3 0x204e4d088130221 0x204a41dc27d127d)) (q (w 0x3cc1a7834d032a 0x1b41bb867c9027 0xdde1a5834d00aa 0x1b41bb81a30cf9) (w 0x21ee2fc832c86ef 0x24244ec267065d 0x243cc40918f22 0xc2c0c7832e8013))) (q (q (w 0x252e2c985c69283 0x3ac496830b02de 0x9f4287828c92af 0x8dc15b882e934f) (w 0x21c04c8179013a 0xf7c02a867d0362 0xd344ba837907aa 0x12dc1a587910e06)) (q (w 0x8de165828c813b 0xd7a15bc0d310b1 0xd7e1a8834f04fa 0x101422681070139) (w 0xd3c1a68649100a 0x6204ec6530be6 0x10742368141070a 0x2744dc8518870b)))) (q (q (q (w 0xe1600a8384813b 0x14e204ec2fd0139 0x4ec09e82b50836 0xbf629f879d1322) (w 0x1cc3248763064e 0x274370881b100a 0x2400a877f0ef6 0x14f2039c74b0f32)) (q (w 0xc7c00c838509b6 0x1e7420d8443088e 0x14fc17e85250f2a 0x2762b680150f22) (w 0x1dfa17ec56d0d3d 0xc9e36180bd1026 0xbf429f879d1322 0x1dec34f809d0e62))) (q (q (w 0xbf62a2856c813b 0x1a7c004809d0ec6 0x1ce3a5879900e6 0x14e415a89cb0281) (w 0x1e6400480150872 0x2763bd80730f06 0x1dec20680d307f1 0x1cc3c1809d0882)) (q (w 0x1a7c43a89bc8283 0x1d2c3cc809d0282 0x121a04ec0730f06 0x6d42434141839a) (w 0x1924402881b0dc2 0x1e742a085070a2e 0x190c20d841d0f32 0x150428389a30efe)))))) (q (q (q (q (q (w 0x26fa1c2c7990f3a 0x235c0a7441d8a82 0x15b6071877f0a2e 0x2044409c27d0519) (w 0x1dec06c80d30e62 0x19542b281230166 0x11cc2a085070a2e 0x15b428b86530be6)) (q (w 0x5403f85070a82 0x1a7c321841d0d3e 0x2743ce8385083a 0x1e0c3a580090f32) (w 0x25b4068400980e6 0x1462039c4b70a32 0x1fe28384b7007a 0x1dea1c2c4e50685))) (q (q (w 0x1fc3b1441d8876 0x1e6404e879d0012 0x141c2bb40098e96 0xc2c0c3832c80ff) (w 0x11ce2348488813b 0x13962c886430d3d 0x242039c06700e5 0x72c24640918032)) (q (w 0x19c1ea869f0cfa 0x346068897500d2 0x3422b6c4b30a31 0x12c428c86530be6) (w 0x34627287870a12 0x15de3b1890d0dc1 0x1a7a2c8c1cd036a 0x10e43ce85910af2)))) (q (q (q (w 0x31420e877b0d86 0x15a220ec74b01a2 0x242c19845698032 0xf8c3c880908af3) (w 0x10143bf40918756 0x244245844d0b23 0x1924402877b085a 0xd3420e87870ada)) (q (w 0x34406284e5069e 0x3163c885688123 0xd2c1a684a30a25 0x246048879481a3) (w 0x14f220ec461083d 0x122a251c3cb079a 0x2443cc44e5839a 0x15a6166828a8123))) (q (q (w 0x27a321c30302ed 0x1812417c3e900fa 0x1e2c20284a50bd2 0x136c29e844d0efe) (w 0x1e1c06283190a12 0x110c21984c509a2 0x1c0c1a685390a6e 0xd441a5834f0f22)) (q (w 0x242e3bd85e98f32 0xbbc17a83270e61 0x1e0c3a5879d1216 0x1e6403f87630122) (w 0x2443c182fd0e96 0x12dc28d407f8f32 0x1fe03f879485fb 0xdd41ea84db09cd))))) (q (q (q (q (w 0x194c30f85f3138a 0x142425885170c96 0x1e1c3cc834b069a 0x66c19643278f2a) (w 0x10cc19380c49347 0x143b143278886 0x141c3c78516800b 0x1e3e193879d0f32)) (q (w 0x1e0c181831f0009 0x141c03f874b0122 0x1e3c3c340058f32 0xd3c1a685908f1f) (w 0x7242bb86c28b23 0x1a7c3a581bd0362 0x15de3cc850700fe 0xcc4184829f02a1))) (q (q (w 0x1d8c16382d3065a 0x6a40d9867d0d86 0x1fc34f817d0aee 0x192c40586550bba) (w 0x206c370814f0c4a 0x141c28b8649100a 0xd220a8c74b0f32 0x1443b183770162)) (q (w 0x5dc0ba8123063e 0x53c37080e302a2 0x1e0c004877f1036 0x1fc34f80d90122) (w 0x19244028591089a 0x1d2c3cc85070a2e 0x1ce039867c80a3 0x1ca091c799010e)))) (q (q (q (w 0xddc0f5803f00f2 0x89c05881230692 0xe0419183210ec6 0x1b84071817702ea) (w 0x1dfc40d814f02a2 0x1644226805107e6 0x17cc3c7873101b2 0x145c3248653100a)) (q (w 0x1e0c00487910e06 0x1fc34f874b0122 0xc9c3ce85070842 0x115423e403f8f32) (w 0x1ce25184ec80a3 0x14cc47b826d063a 0x17a426d87910e06 0x1e742198443018a))) (q (q (w 0x151429f87630f2a 0x1e640488783007e 0x12dc3cc403f8ef6 0x38c321832e80f3) (w 0x206c0a782070dc2 0x1dfc068847502a2 0x113401e876312ea 0x19542ee80090b22)) (q (w 0x194c2f98649100a 0x144c325861f0932 0x2443c1853f0e96 0x141c3c3834b06a2) (w 0x81c332403d8f32 0x17cc4ba80d108ee 0x1e0c29f85130ca6 0x1d8c3cc85070122))))))))) (q (q (q (q (q (q (q (q (w 0x149c361829b05da 0x12540ee803d0856 0x144c325861f0932 0x14fc28383510696) (w 0x3643cc80910f06 0x1dec3c3807f0d3e 0x5da01ec79d00f2 0x38c2268577000a)) (q (w 0x53c202867d0dc2 0x25d43bf83df1036 0x17242b288050be6 0x192c32486530bba) (w 0xd3c1a685150caa 0x1cc429f85070012 0x1e0c3ce874b007a 0x1603c87990122))) (q (q (w 0xba40ae80d30ef5 0x1c0c0d481770646 0x1fc34f80090f22 0x206c3708005007e) (w 0x1014226814f01c6 0xf61a7834d0e96 0x1d8c18f81b302ed 0x113401e86c31386)) (q (w 0x53c20286e101c6 0x195432488051036 0xd34285835f0a2e 0x1a7c3a58009069e) (w 0x1e0c002852300fe 0x14e201ec7990122 0x14f412c8079910a 0xfc00287910e06)))) (q (q (q (w 0x1e2004c00902f6 0x1b8422680090646 0x1c0c1a6881b080a 0xfc3a5834f0f22) (w 0xe0c002803d0e62 0x263cc83b90f32 0x15143b1890b0009 0x2443c180090f2a)) (q (w 0x129424a403d8f32 0x187c3c383510696 0x14d4302878b098a 0x23dc4d8844d080a) (w 0x1494398850b007a 0xd3400485450ec6 0x1e0c1a787910e06 0x1401f87990122))) (q (q (w 0x93426a40058efe 0xf625885128013 0x14d201fc43907ed 0x36414c40798872) (w 0x246255849a80ff 0x2c61c583e31045 0x17fa062c8150549 0x1eac00c8013003a)) (q (w 0x48e19088de81a3 0x9d4137822705ca 0x5460d08878829f 0x191a0bac4f70545) (w 0x1abc0098019003a 0x966285851883d7 0x3cc193c8150545 0x89a1a4c8050ac6))))) (q (q (q (q (w 0x14d412082b38566 0x151423e434b8a72 0xd7e0bf89aa86a3 0x11fa1bbc6a10519) (w 0x24ea1c0c3df031a 0x16c42ab838381fa 0x74c0eb85688773 0x17ac28c43f38a1e)) (q (w 0x181c20544778222 0x203224ac365104a 0x1c4a292c42b05a6 0xd9424f4527896a) (w 0x15ea0ecc1d903aa 0x45a2b4c6550b4e 0x142438945778bd6 0x164606c87068af7))) (q (q (w 0x12722f4c063022d 0xa92302c5c50c4e 0x75428c8607934a 0x240c383464383ae) (w 0x19f6234886e8c8f 0x15ec2b4c5690a31 0x191e25b86470d2a 0x1c9234fc0f30549)) (q (w 0x15342ef46478c8e 0x75407982a50b8a 0x1c4a2efc1d303ae 0x19242bd86a18ada) (w 0x1c2c07982a50ac6 0x75437c87250d2a 0x12b40ec457b83ae 0x1924312871703b3)))) (q (q (q (w 0x151438582fd0d87 0x1c3c2bd82a90dfa 0x7622bdc7250c8e 0x1c9438586490c4a) (w 0x74417785e683b3 0xbf22bdc57b0e36 0x15ec37e81d90a8a 0x1c94323870f0606)) (q (w 0x7442e8857a83b3 0x26944cf41d18e36 0x1c3c2a281d905fa 0x1c940e886fd0c8e) (w 0x74639087170df2 0x76626b844d0a79 0x15ee0eb81d50d3d 0x141c2a086c30a2d))) (q (q (w 0x179e39281d10e52 0x1272323c5070a2d 0x179c385469f895a 0x4840e486728bcf) (w 0x2554071805500ce 0x7542e485a7054a 0x179c37e82a903ae 0x141c28c45e78df2)) (q (w 0x1c9425b81d10e52 0x19542c885e68ce7 0x164639284b70ce6 0x15a22f3c3df0901) (w 0x74439485070a4e 0x74639285910d2a 0x241444d8319119d 0x21f426a4569930a)))))) (q (q (q (q (q (w 0x19ce25487168b23 0x3ec2e48313133d 0x12dc28c86430caa 0x143c10a82130e4a) (w 0x173437c81d10dea 0xa2c16c80c30ae6 0xc08683f3051e 0x143c42d81d3000e)) (q (w 0xe0eb81d10dea 0x1a5437c85270bbd 0x62402840038006 0x1bd42878518800f) (w 0x192c39284b703a2 0x14fc28b40038006 0x84e15d853a80a3 0x85629c84470d71))) (q (q (w 0x22da1f9c2bb0596 0xfcc37a45278166 0x151428b43f383a2 0x1c3c206867c8a77) (w 0xa2c42d864b0a76 0xc39481d307e6 0x1bd4392850b0e0e 0xa9407d86d703a2)) (q (w 0x246a1f9c1d703aa 0xaec1a1825b0ce6 0x75c2d385650516 0x6cc0e886f503a6) (w 0x146425287168b9b 0x1bf438985cd0caa 0x1bd4392850b07e6 0x1b5c4cf830303a2)))) (q (q (q (w 0x75c0ea82a501f6 0x192435041d58d2a 0x1c9428581d50ac6 0x12320eac1d10dea) (w 0x75437c43f38796 0x158c2bd86f883ab 0x8522bdc1d50b72 0xa3c14580bd0576)) (q (w 0x74c0eb81d50af6 0x142c00187290e0e 0xe0e886f50e4a 0x122a0e8c8510515) (w 0x7560e581d387d6 0x1c2a0ebc85b0539 0x189434f40038006 0x23c210ac5170c92))) (q (q (w 0x9dc134429d894a 0x15b6284856c84d3 0x15f2112c4330449 0x12942da457b8302) (w 0x16d60c389608afb 0xf12058c3930161 0x61c4ab43c58336 0x177e285877c8b9b)) (q (w 0x2432321c5110cc5 0x8ac44546638a0e 0x6ae1c581aa8ce7 0x245a33ec50712f1) (w 0x142c3a646958952 0x19ce28686728d3f 0x1f4233ec53f0cf9 0x145a350c4ad0966))))) (q (q (q (q (w 0x144424c46b98f0a 0x24da361c48f03ca 0x21fa36bc0030176 0x148436146e180d2) (w 0x1ccc12c46f5894a 0x15642e046f98a16 0xa2c12382b10146 0x22341528209051e)) (q (w 0x9f42e485a70aca 0xa2a2e0c00303ea 0x15942e08209045a 0x17060fa827d0b4e) (w 0x92412783fb0411 0xfee34a81f50952 0xb42ac80a30aad 0x158c1478499054a))) (q (q (w 0x167c2ce885b0c3e 0x123c002827d0a22 0xc0fa84a903ca 0x1704011828e8ab3) (w 0x1676002827d0aca 0x1674311836f0931 0x16c42ac820b06df 0x7d4254849f0a22)) (q (w 0x79413e83fb091e 0xfee00186950976 0x1a5425d851106dd 0x7d4254849f0416) (w 0x18e426a436f891e 0x167e0f4828e8ab3 0x17062b188050189 0xd941f880e70811)))) (q (q (q (w 0xa3c41084988dfb 0x103c24347078a22 0x126e1b2849a8e17 0x3cc089470f891e) (w 0x1c5e3ea89648e27 0x1c6e289897d0901 0x11762d5860d08b9 0xa92306c3650811)) (q (w 0x2602390c0f7050a 0x170432440d581aa 0x1ca6079856d0e4b 0x1cc620681cd0251) (w 0x19f2399c3df0e35 0x144a33ec1830856 0x3ec301474b92de 0x14243aa87b50dd2))) (q (q (w 0x1854326851309ea 0x66435b460388fa 0x63433746158ce2 0x196a30ac6150306) (w 0x1a2400c8013003a 0xfce1f984868cb7 0x1a261f3843f0911 0xaca2fcc5f90655)) (q (w 0x56c0ae8257047e 0x101a12bc1771082 0x452159c0ed08b2 0xe7c23e4459830e) (w 0xc1e8474d88fe 0x152e001854a87a3 0x153a005c0030015 0xc2ad454f8006))))))) (q (q (q (q (q (q (w 0x154600185508ab7 0x16c22abc0030aad 0xc2d945b18006 0x16b600185ac8b67) (w 0x15c22aac0030aa9 0xc10b45718006 0x1df6001878c842f 0x16023c3c0031239)) (q (w 0xc42145818006 0x1e3600189488f17 0x172a063c003018d 0xc48945cb8006) (w 0x1e4600189628f1f 0xdda3cac0031325 0xc1dc43778006 0xee61eb85808007))) (q (q (w 0x1ed23cec5570b61 0x6432b481b83ca 0x195e3e4801d0026 0x1e2a410c55b0711) (w 0x208e1968331060a 0x2092248c19b0921 0x1464420c6490c4a 0x1a6c352850903ea)) (q (w 0x1aa435584a90d66 0xa94280849c9087 0x195432485c90c4a 0x117e22f8694893b) (w 0x1a4a428c9a50a31 0xc0c18f869b1032 0x21e60f2828e90df 0x131e28e84c70b01)))) (q (q (q (w 0x17ea07fc54f01fd 0xa8a43ec453089e 0x1bb243fc27d01e6 0x17243ad8819063e) (w 0x142c18185130caa 0x22de26085369117 0x83a467c1e50fa9 0x22e432a48f183ca)) (q (w 0x3643d548b98ada 0xce419a8297120b 0x1464493820c9217 0x7d44678832921b) (w 0xc0c3ad80530166 0x1d043ef833b0672 0x2ac09448339216 0x15341068055024e))) (q (q (w 0x1d6c0fa888d0b8a 0x96c41985d3095a 0x1f7c19d83390606 0x2ae3f6890b0e82) (w 0x1fb425688cf0411 0x7d415185c50a9a 0xcc071875b04fa 0xce4181825b0156)) (q (w 0x242c3a087df0676 0x2ae0fa888c8067 0x1eec32b853f1115 0xe3c45b840d0fe2) (w 0xcd43d583970726 0x12b4019890b0e82 0xa9a019c7df0fda 0x1724093c1f501d6))))) (q (q (q (q (w 0xf4a19ac5190caa 0x1d6c0c280eb03ea 0x18c181831f0dda 0x7ac3f482770cb6) (w 0xe3c1c983970066 0x61408a40338fbe 0xaa448282988673 0x22e40ee81e50e82)) (q (w 0x7d439486af04b6 0x14f422687bb0eb6 0x130c01987ed0952 0x7d410640338faa) (w 0xe3e3fc84968677 0xe4e2df858906bd 0x101a019c0330fbd 0xfac273439781ee))) (q (q (w 0x1421e9c4c10986 0x10ec24440518a0e 0x3cc49589a089cf 0x192440286550b92) (w 0x174e18485808b7f 0xf4613f828107a1 0x195e3dd88250fa9 0x195a32dc3651199)) (q (w 0x1d6c32481f50c4a 0x15143ef84ad0a36 0x9e413d83d30f92 0xcc3b98223043a) (w 0xdac07e86408067 0xce01987ec843b 0x1582111c5090a29 0x2544150427981f6)))) (q (q (q (w 0x2014312865a84f7 0xf4e2d9863e8543 0x20c4145464189aa 0x794288828a8caf) (w 0x79428886568cb7 0x130c01984e88caf 0x25b41bd40338982 0x130e13f828a8983)) (q (w 0x18aa019c0330fd1 0xa043c3462b8aaa 0x784131820e8d5f 0xf862d483e08ddb) (w 0x16a60fb836b0539 0xf6c1be83a30901 0x1d06034837c8e53 0x1d6e2d681f30aa1))) (q (q (w 0x14a2062c1f50189 0x156a3b9c51d082a 0x14aa073c0e701e2 0x168a3c3c51f058a) (w 0xc0c19645a38856 0x1eee1f584ec8f57 0x12021dcc4230771 0x1c123e4c42707b6)) (q (w 0x1f5622a80fb102a 0xcba1eec42707b9 0x1542130c2610612 0x7ec10e47df81fa) (w 0x1d963b2851a843b 0xcac44681ff0515 0x1fa62ee85c90aca 0x794247859d0415)))))) (q (q (q (q (q (w 0x1fb60d1889c8b3b 0x39c2ad836b0811 0x1fc623489d086d7 0x82c107824503f9) (w 0x10c421f893883fb 0x2056027820a8ff3 0x14aa189c5cf0625 0xbbc1a348318a3e)) (q (w 0x8c015820e9067 0x6d40e586709117 0x7f62cd81fc916f 0x166e15481cd1065) (w 0xa4a261c2c50985 0x1ada149c2a91196 0x11c40a4833836a 0x12c021820a808f))) (q (q (w 0xde2023c0470812 0x128240ac36700b6 0x3dc49148b983ea 0xbc013820a9197) (w 0xcb2466c7210ab6 0xc620a4c14b0292 0xcc113414b8066 0xc660198892844f)) (q (w 0xb92174c03305d1 0xcc44d42e58066 0xb8601982e09127 0xc5a44dc03311a5) (w 0xcc47b43178066 0x22160198884919f 0x4a461c0331185 0xcc46240138066)))) (q (q (q (w 0x9c60198270918b 0x7200cc0330031 0xcc388401d8066 0xe4601983908e23) (w 0x15a22bac0330ae9 0xcc2e845698066 0xd2e019834a8ba3 0x95a0a7c033029d)) (q (w 0x14fc4a140338066 0xaa434d42578fde 0x1966009865891a7 0xb7247bc3090b61) (w 0x7431d42dd8aaa 0x7430c45558026 0x7400c8644920b 0x135c277490b8026))) (q (q (w 0x74e0e781d29227 0x196248bc2eb0295 0x206248dc01d0032 0x18ea48ec6550b92) (w 0x248e00d8011002e 0x2214493c323135d 0x24ee2478496926f 0x14c24a4c323044d)) (q (w 0x13f41454951859a 0x4c00c890492ab 0xaf416485b0920b 0x25564aa852c92af) (w 0x1a624b0c3670811 0x276185809d1032 0x25824b1c4d70a79 0x20cc365496181fa))))) (q (q (q (q (w 0x24dc29c483390d2 0x24de0a5834490d3 0x11da1afc0ed06bd 0x1b024b2c0ed02fe) (w 0x24e24b6c1cd0382 0x7a4b7c46b08da 0x7e009801d0032 0x19ba019c1310065)) (q (w 0x1552337c1c10396 0x41401945558032 0xf8c24440338036 0xe7e1cf837492eb) (w 0x1e6a119c23305b9 0x89a16ec105020e 0x68c2f341238246 0x25e64ca89a08bcf))) (q (q (w 0x13b24bec46712e9 0x11ac36244df89be 0xe2410e855a9303 0x154443e421d86d2) (w 0x2014312821c86d3 0x26162e48174843b 0x264e23084650d89 0x18b24c0c46d1301)) (q (w 0xd9c4104995820a 0x174e18285d286cf 0x2086152824b0b95 0x2252315c62b0995) (w 0xf8c36248958642 0x26861f3848c933f 0x56a4d4c1870221 0xb841a34135826a)))) (q (q (q (w 0xc243ce4347837e 0xc1447b49ad860a 0x26a607689a891ef 0x26c6235846d0aa9) (w 0xdba4d9c2e90a71 0x182420349b98c4a 0x18742d389b88c13 0x123c0f284970c46)) (q (w 0x188e2b282888c3b 0x84e14482130c85 0x44a321c4d10295 0x190c29b45858b0a) (w 0x23604682269373 0x1c524dec4b30f85 0x181415249bf8966 0x1db2302c4f709e6))) (q (q (w 0xc8411349c18966 0x13a24e2c4d11387 0x231a274c4d1046a 0x12a449d48c784de) (w 0x1b2a310c6211277 0xc844a449c78326 0xf661ec847e9293 0x242a02bc0570229)) (q (w 0xeb439149cb88d6 0x105c09743ad8a6a 0x105e1a48582825f 0x1e6a391c1df0515) (w 0xdc49749cd80d6 0x1b0e25486c2806f 0x204a3f8c1b90fe1 0x142437a48138a16)))))))) (q (q (q (q (q (q (q (w 0xace1f782b28deb 0xcea2cfc5110b3d 0x142c47e433b895a 0x12462a18490925f) (w 0x48a07fc00501fd 0x143c4bd412385ca 0x2546287895085cb 0x18724b2c0bd12c9)) (q (w 0x7941b7461d8952 0xbec06f829686df 0x129e253870e85f7 0x1872019c0c90065) (w 0x1a438940c98a22 0x1c3e19083908c3b 0x1c4e38a86e90646 0x16f22f4c19d0bd1))) (q (q (w 0x15341b746218c42 0x249c4d9497b8c4a 0xed61da849e939f 0x160a4e9c46910d1) (w 0x78c14745678ace 0x66c0d08690851f 0x25e4280889e93ab 0xb9c10d450181e6)) (q (w 0x25e60d784888437 0x94e1a5825309dd 0x1184388801d0cb1 0x17ac088465988ca) (w 0x275e44285388e23 0x84a1b8c37108fd 0x84e0f2885b0c3e 0x12dc4aec95d022d)))) (q (q (q (w 0x1c7c29a49d980d2 0x38c03481128e3f 0x2776045817893b7 0x1b12074c21701d1) (w 0x1b1a10bc4330886 0x16c2220c4390882 0x16c24efc2bf059e 0x21524f0c2c305aa)) (q (w 0x7a60f4859f06b2 0xcc242ac27f0519 0xb2616482890456 0x102a43cc51110f1) (w 0x13e07e82a5009e 0x27424f1c4471365 0x6843b249e5838a 0xdec1ab836693cf))) (q (q (w 0x153c0fe436786fa 0xdf61ce837883fb 0xa02bc0f100ad 0x67444b400383be) (w 0x1413e800281e3 0x229a4f5c28b13d3 0xe3423748a781e6 0xfbc203438b8716)) (q (w 0x152c2b980c293db 0xfc41cb40c3800a 0xe641a9803e872f 0xf9c00c8013003a) (w 0x10e424683f3044a 0x22ec32d403f881a 0x19d4059891086a7 0x79424b42138426))))) (q (q (q (q (w 0x19d4293828887e7 0x2e406085568a4f 0x9f432d457393c2 0xb2c3fe85389177) (w 0x260429e47fd8576 0x794310865a9223 0x14d43ec84c50a22 0x27860f6829a8c43)) (q (w 0x3163ae88eb0189 0x1d724f7c5450fe5 0x27c63eb882503ea 0x27ce45c81d90541) (w 0x24bc324862513e1 0x17024f8c7f30fc2 0x159c08849f583ea 0x27de079827d03ea))) (q (q (w 0x17142a6862706dd 0x16f42a688cc93f3 0x153c060859f0e0e 0x123c4fc83830e42) (w 0x7d413e81e50952 0x1e643af87d90a9f 0x19ac4c886d30fc6 0x148c19285470cce)) (q (w 0x2cc42c86d28b3f 0xd242c189a906be 0x27da1afc4550616 0x133c4884707817a) (w 0x26cc29a84dd0646 0x1bc438386d3088e 0x1d7c0d0872706be 0x263a1afc7e30eee)))) (q (q (q (w 0x3ec38285c70aba 0x1b12383c27d08aa 0x14f426d8217083e 0xf9434648599122) (w 0xca411a826709da 0x158c26885d50a6e 0xc8c19080ab044e 0x85c26d853d0606)) (q (w 0x1ff4393819b0c42 0x1c1c378898104fa 0x22442cf87770fc6 0xadc369432393e2) (w 0x167c1af86b30646 0x146215bc75f13e2 0x12b4191c1f50e4a 0x9621afc45501f6))) (q (q (w 0x9f425681f50c0e 0x14dc321833e8c0f 0x3ec2858322867f 0x1ba2191c455096e) (w 0xb0e16a82c307f6 0x1894161865b0dd1 0x146432a86490aca 0x9f42858323095a)) (q (w 0x15cc43c87d08587 0x30400142d58fba 0xc3c16a88130516 0x20641c1839703de) (w 0x17242b288050b82 0x1a8428c86550c92 0x1f7448486eb08aa 0x1413e850b0586)))))) (q (q (q (q (q (w 0x1b3c1af86b68007 0xe4c8850b0006 0x11ac29c88470a79 0x14e421987168587) (w 0xd944f942d59122 0x7d428c86490c4a 0xd7e18f850b095a 0xd7c48584330585)) (q (w 0xc18f87011122 0xb0c11283988587 0x2244001831f0e02 0x14e409c82fe8007) (w 0x24e4219841f0e3e 0x25bc49389e30e02 0x14da09cc6ff1122 0x24e426884db09d2))) (q (q (w 0xd2c1908433044e 0x1b7c4b789270272 0xc37f876f0646 0x11ea001c891050e) (w 0xb0e2108533131a 0x1d5426283550c01 0x20d4161853507ee 0x146432586530c3e)) (q (w 0x14cc039846e8587 0xb0a039c53d0866 0xb8c467857509ba 0xc8e0f2857c8587) (w 0xb0c29b8755098a 0x1afc22a8183095a 0x264428589230dba 0x249a161c0030eae)))) (q (q (q (w 0x15521afc8cf1362 0x22441af85390866 0xb0c37d831f0e02 0xe00187490006) (w 0xade4f882b70a8a 0x27d2161c91d04b1 0x7d415043fb81f6 0x14ce238841088df)) (q (w 0x3ec23d814702d9 0x20d432a85950306 0x1bd437541478ca6 0x51c409416d8dd2) (w 0x1d520a3c6550aca 0x30a2cac7570dea 0x204c0278397028e 0x20c0b6859504fa))) (q (q (w 0xdc1d880970042 0x47c08d83fd06aa 0x128c1f681c9068a 0x14d422684ef07aa) (w 0x15d426e853d00e6 0xbcc17188cf0296 0x4344c884710576 0x201432a85650b92)) (q (w 0x142c25b85190c92 0x4741a140379122 0x14dc268814b067e 0x46e1ef86868107) (w 0x19e208ec3df0ce1 0x46c08e83fb07be 0x185429e844d08f6 0x52c041827709c6))))) (q (q (q (q (w 0x14e429b842109a2 0x20d43248991006e 0x142c25b85190ca6 0x1f8422a80c4806f) (w 0xfea062c8050dde 0x1c6436c892308aa 0x19242e480c5006e 0x14cc25b85190caa)) (q (w 0x11bc48540378a16 0xd7c493844d08d6 0x31618f8701119e 0x13140f2893b1215) (w 0x14e429b82d50866 0x192c324861f018a 0x224428584b70a32 0x84a062c31f0e02))) (q (q (w 0x192c29c87150576 0x26fc1cc85190866 0x1c04448850b018a 0x18944f9411b863e) (w 0x1d7428c81f50c92 0x46c3f084ad11ca 0x167c01b831f0a16 0x236412c411b856e)) (q (w 0x3cc303411d81f6 0x4741b2876e823f 0x11543b687490962 0x113c10e411d8dbe) (w 0x11ec200802b06ae 0x232c145881306ea 0x15942f988350546 0x194c3b681990b92)))) (q (q (q (w 0x146433d86550c92 0xd9425583d507ca 0x136c15d823509da 0x10cc26889390a6e) (w 0xd2c11386c10842 0xc843b7827d13c6 0x4e43a489270606 0x1d8c448811d12de)) (q (w 0x15143ba86ff0ee2 0x47608d82870a16 0x9f418586571031 0x1ff4378875f0fb2) (w 0xad442c41398eee 0x1c9c38f834b044e 0xc842748226828f 0x51c10b84db0e02))) (q (q (w 0x22444c08727124e 0x14dc4e28700828f 0x26044938147126a 0x1ddc4f788910272) (w 0x46e08d811d0e4e 0x3ec1b289bb0815 0x115439688bd11b6 0x47617786db0e7a)) (q (w 0xa4c09cc2790db5 0xae409e800f03da 0x20c0a5826d0aea 0x20e29b84d10a46) (w 0x76c10f82930ded 0x20c400873c827b 0x20e2918411027a 0x4f629b84d113c1))))))) (q (q (q (q (q (q (w 0x20a0a3c0110dee 0x7742be408388e2 0x1cb43ab87550536 0x136c009813c82db) (w 0x113422a853d0db6 0x51c0a5816d0106 0x10cc1fa84c509a2 0x264408e85390a6e)) (q (w 0xd544e440839122 0x22f446d848f098a 0x1cc39d853507ee 0x15d4113814b09ba) (w 0xbcc17186f70e7a 0xfec324407385de 0x229c2b0411d8ada 0x4e401c82a91086))) (q (q (w 0x1aaa09cc47100e6 0x1954154858b115e 0x1f440c1856d0072 0x1cf437586cf1212) (w 0x11c403989910272 0x15b426b845e8273 0x1bac37485d10a7a 0x113422a86db0db2)) (q (w 0x229c23b41398272 0x2cc0c1850911a6 0x1afc3cb87550072 0x1314396816d0dba) (w 0x20c03981390a6e 0x1822039c99108e2 0x192428c84f709ea 0x1f8425681f507f6)))) (q (q (q (w 0x1bbc22a875d11d6 0x11da041c11b00e6 0x201419341398a12 0x146432a86490b92) (w 0x1b7c22a811c827b 0x20c3a4876f0eda 0x11ac49340838a8a 0xb8c37b891b044e)) (q (w 0xc7c38082ef05e6 0x7d4420856c823b 0x74009863b028f 0xb5421980191216) (w 0x2244380811d0a72 0x51c3f0411d863e 0x181424e851882db 0x1d740b687d6843b))) (q (q (w 0x46c08ec11d043f 0xc8438042358106 0x10cc1c8893904f3 0x22444b78869124e) (w 0x8d439787750dfe 0x20e08d85450106 0x160c45186d70221 0xe415483fb0d66)) (q (w 0xbbc2a387e30cd2 0x1b4c3cc8523064a 0x8d63af80fb10ba 0x124042856f0f15) (w 0x5c4205812d078e 0x164c2ae826702de 0x21142ea85c70652 0xc2c07d81f507f6))))) (q (q (q (q (w 0x158c40287d48093 0x90c02487e2810b 0x1c9c3f582bb110a 0x2174369818308aa) (w 0xa4e378875f0eee 0x12426a82cf07a5 0x5bc0b8812d04a2 0x171c31385930d2a)) (q (w 0x3ec0fa88450b8a 0xeec3ec87e30616 0x11543f58293126a 0x217436986f10306) (w 0x1263bb87450ebe 0x1bc40c18455046a 0x46c3a2885d0da6 0x9e4113412d8106))) (q (q (w 0x26044348927042e 0x5be393889105f2 0x46c04187450fe6 0xec41fe4083825a) (w 0xa1405285cc8237 0x3ec0798692814b 0x5c6122878c825b 0x9f406488090cb5)) (q (w 0xa9427f83b4846b 0x14042818245913e 0x1f0c19187c484a3 0x1d4a149c7390f9a) (w 0x1f0c3e286cb0a9e 0x10e415bc7390f06 0x1f1406487528573 0xa4c01f82ac85ab)))) (q (q (q (w 0x14d429c84c5067a 0x19ac33389910572 0x19ac15b86668527 0xd14241853c856f) (w 0x233c0a5857509ba 0x153c37d42b985c6 0x1c643358667000a 0xbce37b86bb0e2a)) (q (w 0x10e429c84d10572 0xa4c4c882b700f2 0x118400e80e08573 0xd1401d853d039a) (w 0x233c0a5857509ba 0x21b44c8889111ea 0x14e4171807909a2 0x264415b82f30872))) (q (q (w 0xfa149c2930572 0xa4c2a442b7839a 0xa4e19280830a46 0x10e442684390425) (w 0xae628c82138c96 0x137a179c9bf0e2a 0xb8e17188cf0aea 0xa2a16ac4c505a9)) (q (w 0x1d4c0ebc27d03ae 0x1ce40f2850b0576 0xb5429b43218106 0x1ce43e189bd0642) (w 0xb5604187cd0106 0x894206811f0d51 0x22f415c87550fa2 0x12cc15c43218d42)))))) (q (q (q (q (q (w 0x94c29e42b98e2e 0xf8c21c846509b6 0x133c19082b904a7 0x22f403c82f3117a) (w 0x16fa179c2d50573 0x1a6439686db0616 0xbfc20682f70a32 0x107415a82250f12)) (q (w 0x224438f82531236 0xbcc37b88db0e5e 0xb5421c8293117a 0x1f8c064875e8527) (w 0x1f643a28079098a 0x10e429c82d50526 0x72c01f429385aa 0xbce0fa882485ab))) (q (q (w 0xc8632486250f8a 0x26f43a985090a32 0x20c191c7cd0f86 0xc9e06c88008107) (w 0x209a19ec46d124d 0xa4c041833f8872 0x3c066811a86af 0x7ac20e835f8276)) (q (w 0x224403c89d304a6 0x240c15786970436 0x20c149843910ba 0x24c414c41eb86ae) (w 0x1e603c843907fa 0x64c28484b308ed 0x107449c801f0e2e 0x21744e982530276)))) (q (q (q (w 0x4e200fc8910872 0x26fc38a86bb0326 0x2cc066801f0dfe 0xabc10d885d00f2) (w 0x4e6079801f821a 0x229a03cc2af00f1 0x10e437d801f13a6 0x20c0f5801f8272)) (q (w 0x107209cc3570526 0x1e436280cd0276 0x2174448816f04a6 0x10e439389d70442) (w 0x20c1ab81391206 0x233c29c40798526 0x33618f87008107 0x225a09cc31d0409))) (q (q (w 0x2f440941eb8322 0x86e230853c840b 0xbca110c0f304a1 0x87a128c6490c4a) (w 0xd94110425380f2 0x138409c422183ea 0x230418189628273 0xa4e07986490b7e)) (q (w 0x1e603c82530fe5 0x15ea129c8a90c39 0x10e41d6435784ce 0xc2c20b89a88733) (w 0x1e9c0a3874e875b 0x159411a414780f2 0x1eba11ac2f30c52 0x1e603c87a5028e))))) (q (q (w 0x102a0a3c4af0441 0x19241498805089a 0x7d42ce429381e6 0xbbc01c43b18b4e) (w 0xc0628036876b 0xc943e287190007 0x9342db8558806f 0x154425388250ff6)) (q (w 0xa2428180a7005a 0x131429b82bb0cb6 0x7942d486c3092e 0x19542b28095091e) (w 0x1894402864b0c3e 0x142c03c85150c92 0x12b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,99512312578073),(1,42041723954833237916813541302591815733),(2,67),(3,106390194929469984247898137),(4,201218077605927),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,5132046384832744701640089677783065),(24,515044718053547161499015979150),(25,67103500276667713489936531),(27,5132046384530513251207045387575349),(28,139100838887605),(29,120960776315013),(30,1693423836756607077),(31,9335137992516583030937),(35,103374078517964625997496327),(36,626462042262558257125310259252),(39,103374594981762691779411975),(40,206716575621217),(41,7969822190145161560199),(43,1261055726567235591),(57,5132046381205229219877879481557044),(58,4462669916623847844076646281920645),(60,16979599447),(63,959367887847719065),(64,1693423836756607079),(65,1139531664957227170),(66,15237447501881062907935),(70,6862963503626974257287),(72,13208413752811003330630),(74,76469022671122125885726773),(78,53175407824078124980624292706817335327),(82,28412155085388391460806675),(84,124824616366432827151122451),(85,1396172513494884405),(88,138554640179407),(97,1033125766064871882756),(99,19949194611137382822494212),(100,486445391383289909),(102,132505044263071),(103,55616491367525793297211525),(104,119860996194508),(106,65288783476248604302254213),(109,828761848849604741),(115,15089828501747556081668),(116,32038858770779428822024222),(120,1261043631469543441),(127,16321605477540953080250372),(129,12101532542244747280389),(141,1067474072261263492),(142,76472417272882842946953268),(143,4464575984431777882137),(145,6678505075586893078685),(147,11437445230550092865561),(150,711652309847171095),(151,10404391531424638009371),(154,66499000473372251483439244),(156,123708951240879),(158,299616552193177004301131112470),(159,1873567821851426920),(160,8302034753247350628505),(161,544759509646406076895413289100),(163,56630687752217),(164,96718788354523707256053781),(165,106115691282594),(167,72844459150362295791755409),(168,711652310518341665),(169,837758051981418645),(182,1080930437801107511),(183,9335137985917365772408),(184,32038895664264827327799312),(186,1396180210076278806),(207,12987084341976450146321),(213,5111763974927156791759565879345288),(232,38690090862184516983078948),(233,8892344075504450019473),(234,8892344075504449691793),(235,36574286156374983437623332),(236,12751593567),(244,881506399539414137165385465861),(245,1261023840260243473),(246,11544076420),(252,11437445232199360462895),(254,49183545467200384353816668648668971012),(258,93091752492638501932867609),(265,113950593564607117876043829),(266,38690090862212008129609766),(267,1139532216055480440),(269,130856984993982),(270,36574064795469738422878230),(271,16107118679),(272,468430991934283801),(273,1693423836756508773),(274,139102919524565),(275,102266259734690),(281,269902967459890680502558244892),(282,9334516427589828403253),(283,93091568047714663261249556),(284,139100369068205),(285,101167217877140),(286,21270183520990519459000049760876101654),(290,257522661221262924919569956886),(292,13208337187768912715823),(296,1697913691146215479),(297,287228385280165408339654811668),(299,114857250567402254978785372),(300,206716307046453),(304,96718788228417419124932625),(308,1085473625686139025),(312,869296994543485073),(316,132505044213919),(317,886458763716739087169086742566),(324,1387141674136010772),(327,11363716796102272516101),(328,84122639728692),(329,113945095885364726375833625),(330,13134644787616005505101),(334,13208413748962578186278),(336,15237479035876493942822),(345,1540281106178498585),(347,9335137992516583301273),(348,626470505961028399360828432437),(353,36573843357957120254713887),(355,114852675792886372512522269),(356,792374717153412948367394471956),(362,9335137992516582973585),(366,716156463525953656),(368,869298643609600157),(369,626470506366834265832541364386),(370,114852675792889672121196597),(372,1139514621251829917),(377,1612345298226176055),(379,120960977199261),(380,139104395632813),(381,1139527816062607517),(382,25233981561),(384,9298023808193998979227),(387,96718788498638895130607647),(393,14462535618802949144606),(395,68009198625294442967613599),(396,7121271971551219277981),(400,13909853893425313275959),(401,15033172055),(403,959372836119945369),(410,299616552193217522953412141081),(412,10330316306611169271816),(413,10921017483819506597896),(414,132505044115615),(415,1139534415078629557),(419,58337459990954185596313753),(420,15237433991081979469849),(421,1139531664823009442),(424,106389936675054052161626144),(425,7221300425027028199148617258672164),(427,26296534901074885435695121),(429,1459221259950268420),(431,586850077400499799354160414875),(432,8892199942722308792465),(435,3657466509564609364549745593785629328673931268),(436,2150175607069896720337864199553028),(437,8296352310013454361379438493581316),(438,119860593524822),(439,13209201878897367900213),(440,106390194929471082685792265),(443,419247152002633912475140212974032112369668),(446,12101532531250101272584),(448,12987084341976450195473),(449,1396163716932059143),(450,72846599116807078686458016),(451,1612345298226110519),(452,15053020595190753755202),(453,123160269267102),(455,287234733948715503537556340772),(456,9335137971073958920354),(457,11400326545377130127382),(458,106115691282486),(459,1540282755446136851),(460,1139542662221308113),(463,12101532537847171039300),(470,28412966787176825497002004),(471,118761551470739),(472,8783169758512061572844852945018933),(473,8117526762519073652893),(474,139101174431925),(476,20771337609745775726571586984662646828),(480,13208337187768711651407),(482,37783433390982034291671069),(488,262474420603564631530274086916),(492,106390194929471083222663185),(494,106390195055573521922261009),(496,262472305868950137102397882384),(505,107598678076773038304280629),(544,139103322218524),(548,1139543210634739869),(549,10957658747848140128288),(555,106390194929463386641268767),(556,10330469432297236119560),(557,122407650373614628820762655),(558,262472306053458110236139733022),(567,15237479035876493942839),(569,1013430876397371551),(571,36574286156359588261314580),(584,12987070831177568362525),(586,3800484194429417340950),(589,13208364209916567371863),(593,14027448510),(595,1612349146651205719),(608,1697914239492603912),(609,11363757363134139375652),(611,20771682440423528494610438377968091180),(613,1639370194458083372),(614,72845418376549429549342860),(617,138554371571884),(618,201218077605934),(620,11363739315200122454036),(626,8302034751047790502041),(627,8302034749398522790045),(642,132506252337342),(656,196270946680936),(658,2596457951153752739106108653961245),(659,69292256807205571728209434992437534756),(669,1693419988130209857),(677,1751936540138848260),(678,3481897),(680,1787965337157812228),(681,1860020734655873062),(682,119860593524790),(683,1823994134176776196),(685,1842008532686258180),(687,1032480683002443303965184925716),(689,3383607),(690,3547445),(691,1265541735216627734),(692,8892199939423304171680),(693,269902968788186869195566759980),(694,25233924197),(696,1769972931565568044),(697,262463237855265752723526688774),(698,1085473625552068770),(699,1697874653382606856),(700,38690090862187266231894048),(701,26296534901074886576562205),(702,544994935452770340),(704,262470492037476332793191841836),(706,1391626030229389320),(708,3514649),(709,3547417),(710,3318043),(711,3416349),(712,33551602609416438540681262),(716,3350817),(717,9335065917328211706009),(720,2629929),(721,106390195055573523063087129),(722,3837283093787904884744),(723,3547433),(724,13208413748962578325511),(725,14499618272979467206722),(726,1783483730447679532),(727,14942340130748496445506),(728,1819512527466643500),(729,1842030525603495980),(730,86441664383096057816621070),(731,13208337187768711766095),(733,316941969976562748141802356758),(736,15237433991081509568534),(737,316932297389292599456018251808),(740,3547447),(741,32038895686789422668677150),(745,2150158270771006118245676999958572),(749,38689205310385337116393489),(750,3547457),(751,316949223900316223354356105245),(752,3252549),(753,3318085),(755,12987084341976316256273),(756,1261043631469527057),(757,3088665),(759,1697874653382623240),(760,3481929),(761,3514697),(763,130856984756383),(764,316932297389292599455817007126),(765,14610298737421724516418),(766,80273342496868),(767,116558031536260),(768,107598678076773038438522948),(769,391227742504988328533294809120),(774,1540287703248683030),(775,864771401797632064),(779,1396146124343336982),(780,1134987379439861884),(782,1261055728110739476),(783,3416421),(785,1950091627557322772),(786,3383655),(789,32947139744644019507281964),(790,131951194325124),(794,80273342496854),(797,80273342496822),(800,4095654608808867905580),(802,80273342496870),(803,206716776980601),(806,3449209),(807,316944085707459063382506995720),(812,1013432525396541492),(813,1387164214594281522),(814,38690090862208159234842646),(816,72845455256526777146785932),(817,4612230989720118878237),(818,316949224343213728106727997472),(823,1013398437112283152),(825,940942028977764200924332826669),(826,15385052987364913676341),(830,37783396443450693290024989),(831,1134992872366907445),(836,8892344075503711551645),(842,1612349146651205687),(847,38690090808141321588875284),(848,991337),(855,1744450650321683476025132579864580),(860,206722414149753),(865,1603338098971279413),(866,119860593524856),(875,14942159953224739758086),(880,10201726985),(886,10920940921527000735752),(892,4464580473187864035348),(894,1540287703248216083),(896,132505044238495),(898,11437373174605322534943),(901,8302034753247081922712),(903,76473450281555869612392607),(904,1697874653382623252),(905,9335137973822737383454),(907,119860593524836),(909,316949224343213745701061787680),(911,16980345005),(912,1396163716931960851),(913,11363716799950764785709),(916,871608924296951023683682697224),(920,68009936535594184767340680),(921,316949224343213745701061394449),(928,1477237857751433241),(933,38690090862208708050976776),(934,12987084341976450572320),(941,2150098843603716468584701136879620),(946,38690090808144070837764128),(953,114852675792886373586559067),(958,119998505593084561080893444),(960,316949224343213728106862313504),(962,14228070517),(963,114852675792886373586264117),(964,98961885552692),(965,1819512527936503857),(966,32038895664264827462058000),(967,14647012062339038109700),(968,3456759802610970293228846808983953707041439748),(969,2596448045819606860650316225044509),(970,56826646987983072070380302455355416580),(971,8121032758),(973,80273342496888),(974,262463237744553761983627837444),(975,14228070505),(981,11806776465076047544352),(989,8892402629996791070865),(996,12987084357369814687776),(1007,119989097627488584571437060),(1012,8782600306092477475729528228061234),(1014,11806492721257092988945),(1016,1085491220019667089),(1020,8302030241949530955840),(1021,1540287703718486098),(1023,12618009843414641926169),(1025,7674552683927042113669),(1026,3383639),(1027,886458763716739087168616841238),(1029,3416445),(1030,2596457951153752739106110466129952),(1031,2596457951153752788647355769126944),(1032,810733703222796349),(1033,11363739317949035880468),(1034,1477237858221195271),(1035,1396149973036736534),(1036,11437373172956055117855),(1037,5771796517),(1038,93091568025196665124397081),(1039,13208364209916567396422),(1040,51509734930558845013025570053903597590),(1041,1000352270531000332620770238496),(1042,1612345298226176038),(1043,139102986444981),(1044,8117382627535962505240),(1045,316941969976585269989035524128),(1046,1013430876934512799),(1047,72845344589573134576918664),(1048,114852675792886373586272315),(1049,725163659088871452),(1050,3514721),(1051,2892097),(1052,2596435651003860257737006890909728),(1053,11437260579116945760281),(1054,84122639171612),(1055,116561186119852),(1058,11437373174605322436639),(1060,206716776947813),(1061,869295894964723865),(1063,16912425077),(1064,170982179242088),(1065,4722911448664683872276),(1066,11363716799951167463444),(1067,139102986346653),(1069,3416373),(1070,139102516584605),(1071,206716776947765),(1072,2596435651003786439233865259450400),(1073,6641553030194527731764),(1074,725163659089330240),(1075,725165861937872960),(1076,76473450421188899007381663),(1077,3088705),(1078,1085491220020134095),(1079,93698872323617310477033496),(1080,139103322153148),(1081,1013428677374107801),(1082,139103321890973),(1083,114852675792886372512530483),(1084,1387164214124494868),(1085,316932297389292599455816876054),(1086,119687567288493311217205314),(1087,11437373172956055117849),(1088,869298093987979421),(1089,1477237857080344601),(1090,1139514621721690274),(1091,2596457951153752739105010149195808),(1092,11363716799950899028004),(1093,1333122667527708677),(1094,1396149973036736550),(1095,316941969976585257893065359392),(1096,139104395894989),(1097,869298644079460514),(1098,8191196629828961018006),(1100,1261096408027660296),(1101,72844901921771755551326367),(1102,11806492703664705372177),(1104,79170608766985),(1106,11437274089914821238809),(1107,86867257270295),(1109,1261025489527668741),(1110,1396146124611698710),(1111,153933775577110),(1112,1333121018595950617),(1113,716158662482231443),(1114,11806492703664571154449),(1115,1013398437112299536),(1116,13208364209916567142455),(1117,1387164214594297909),(1118,12080586869),(1119,1333122667527847961),(1120,124825649627337670324174870),(1121,58337681387915715420618897),(1122,7121289990347775279249),(1123,72845455265533977341075592),(1124,66497856833787026402869393),(1128,72845455265533977341075596),(1130,8892344075504450134176),(1131,3088727),(1133,98964167532596),(1134,316949224343213744051458818070),(1135,855787295844065437),(1136,66497856896837421320347796),(1137,138552693170293),(1138,16106971207),(1139,869295893890195517),(1140,16107118697),(1141,131951999246359),(1142,13208364209916567281702),(1143,13208364209916567396390),(1144,10920940921526195453960),(1145,138546787590249),(1146,1139534415280119956),(1147,14905446628856175190060),(1148,972894627433619589),(1149,38690090862187266366111776),(1150,25233924212),(1151,1134992872366907446),(1152,1135039056150732865),(1153,1139534415078531225),(1154,1135026966690889852),(1155,1139516820946329748),(1157,119860593524838),(1158,4464634540572312649736),(1159,869295894964854944),(1161,132505111232623),(1162,10330320812410021150725),(1163,869299744128016546),(1164,106390194929469984516341791),(1165,981897982156111924),(1167,711616023815725079),(1168,869283242392649744),(1169,1335350),(1170,1396149973036507155),(1171,132506050748575),(1172,106115690315806),(1173,1396161518378606614),(1174,11437274089915626545177),(1175,25233924149),(1177,13208337187768711561271),(1179,7121271971551890391200),(1180,981897982156210240),(1181,13134604257418516668452),(1182,869298093987987615),(1183,11437260579116744433689),(1184,96718788372538105295929375),(1185,14020102025498824892508),(1186,114852675792886372512530491),(1187,139104395690157),(1188,105014904504479),(1189,2547999),(1190,2990405),(1191,13134604256868827963428),(1192,114852675792881974466060341),(1193,11437229051170506792998),(1194,7708078259142072991503992664530980),(1195,14905446628856040955950),(1196,36574286156359588261314568),(1197,114852675792886372512571451),(1198,38690090808125926412550152),(1199,1477237857751449625),(1200,1540278906819895303),(1201,14899724399),(1202,299616552193145460409961259033),(1203,12987084341976450588704),(1204,215511728767022),(1205,1333122667527831577),(1206,1013398437112578076),(1208,36573843402994766131363872),(1209,1135012667871666273),(1210,8892344075504718569632),(1211,106114750791696),(1212,8302034753246813479069),(1213,15681592505930850164789),(1214,8892344074404334141599),(1215,13909421545661928276000),(1216,122609238007928),(1217,7969822189595405721735),(1218,1950122964242849814),(1219,62870636653085369849487496),(1220,2596448045819607004783098634829855),(1221,106390194929467234999345183),(1223,1540287703718486038),(1224,139102516682909),(1225,123710025072760),(1226,8855153311844110745732),(1227,120960776314949),(1228,1855540226450571272),(1229,316941969976585272188394012694),(1230,7708107969703015840630590578991136),(1231,8892344073304957091960),(1232,8892344074404938490016),(1233,96718788372538105765789725),(1234,3088695),(1235,11363757332347545362452),(1237,10330415389651731947542),(1238,2150098845719631841347876782391300),(1239,132506050871471),(1240,122609238007862),(1242,1013430876733087897),(1243,1261038134381240345),(1244,9335137974922920820898),(1247,10939736169),(1248,105561237299264),(1249,860283197883433119),(1251,8264843959344669401113),(1253,1004415980292792422),(1254,5645361291824506896504),(1255,76473450421188897732288669),(1256,8892344075504718184593),(1257,76473450434699697889493151),(1258,702645111263600673),(1259,1139531664151920802),(1260,576527274904592404),(1261,153941761531924),(1262,67103020796430335752716433),(1263,14905446628856040898589),(1265,1139527815391363229),(1266,8892344075504718160017),(1267,316949223900460345140441481241),(1268,51509734987502575441508606129532452868),(1269,28320028695955450043137993170677102140295747878916),(1270,1540282755714834454),(1276,1400676115739500597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733665,get4 s2733665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2543e187150005 0xe25b8325006e 0xc191811d00e5 0x142c1d887488007) (w 0x19543b689c10ee2 0x1dbc49786490c4a 0xcf44e140378006 0xc0c0ec40738e02)) (q (w 0x2ac45c82a1014f 0x19542e4836503ea 0x12dc28a86490c4a 0x252062c50b00f2) (w 0x2560628755096e 0xb2c29c84470d9d 0x9f43e8865b0576 0x19542b280950eae))) (q (q (w 0xde01b807910be 0x192431282f30edd 0x1e425885090a26 0xe001876d0e92) (w 0x25629e89270e1d 0x1e4062c2511091 0x76623689ca823b 0x10cc1c882791215)) (q (w 0x1cf40ec8869124e 0x76637588910e32 0x21243248085023a 0x11ac434411d80f2) (w 0x1c4c38087170866 0x146c32480850dd2 0x47438a873b096e 0x23ba08ec89100f2)))) (q (q (q (w 0x15e40ff825b1226 0x14e426282bb1276 0x11f41ea84210a6a 0x142422a818f1316) (w 0x1924312864b0c3e 0x1e44248653106a 0x25213cc6dd094a 0x135c25340959362)) (q (w 0x9e439686fb012a 0xdc191811d1122 0xc42486490c4a 0x13744eb409580f2) (w 0x96c38c873d09de 0x108429c82bb0af2 0x63c4c5847d07aa 0x2540ec807908aa))) (q (q (w 0x14244248653106a 0xc01b832300f2 0xc8c001811d0eaa 0x253c1d84003806e) (w 0xf6c2d5403783ca 0x4764ef8822812b 0x7661ed84290901 0x9e6184825d065d)) (q (w 0x13141a9411d823a 0x79429c85350576 0x26c11f80308543 0x8fe13782268063) (w 0x22f43eb82a10e85 0x192c30f86550aca 0x9be03c88e90a36 0xa8635f82f30d9d))))) (q (q (q (q (w 0x101210fc003043d 0x872191c34d069e 0x11c410f434d83ea 0xd4e0358120869f) (w 0x24521c8c05f01cd 0x98c198405f80be 0x9944b842cf859e 0xf1e07b87de84cb)) (q (w 0xf4e25d84a70fb9 0x20942d5824d12d1 0xd6a1e9c3d3094e 0x9e1bd8375004e) (w 0x26aa1fac3650525 0x2dc2ad43f781e6 0x21432443fb817e 0x38605680e08803))) (q (q (w 0xadc43182130ed9 0x84c34c440b807e 0x22f428a840b0d52 0x102c48188288817) (w 0xc21c80790a46 0x1b8408a440b869e 0x24dc086817d039e 0x9b410c8317114e)) (q (w 0x19542c584390106 0xab403c80030a36 0x866350840b021a 0x8643b682130e5d) (w 0x1e435080030a36 0x1d24110876e8427 0xc2058213067e 0xec439c40038d42)))) (q (q (q (w 0x1f1c3e287530f86 0x1cf4179873a8427 0x84c15c872d0433 0x145432a86490c4a) (w 0x1a841a78079117a 0x1aac17986a88427 0x240c00f82b98d36 0x1e428d86490c4a)) (q (w 0x84c350821f064a 0x94428a40038006 0x1c5437d87190a12 0xe35080790006) (w 0x197200fc3651105 0xcc4195816302ce 0x59e0dc848882c7 0x87c21c800304dd))) (q (q (w 0x155c31e84d48427 0x20941ac83c103e2 0x1d5424785a9094e 0x88437e801f12be) (w 0x1894402800506ca 0x146c32985f30c92 0x84c48186b100f2 0x7c610f8003096e)) (q (w 0x1f82109c0e70bc9 0xa4a001c00303e2 0x24ac30641f18f12 0x40e0308102843f) (w 0x9be460829f0941 0x9ba18bc4f90935 0x11343fd426f8c4a 0x3b40bf8114867f)))))) (q (q (q (q (q (w 0x1b5c4558556869f 0x102e05180c28763 0x1f643f182350e89 0xc3af42358006) (w 0xc3f94235846a 0x886110875e882f 0xed220ec003095e 0x5bc02443b58552)) (q (w 0x1acc1da82870006 0x107400182350f9a 0xc3f14049882e 0x240c35940498092) (w 0x8840018049046a 0xc3f187d90952 0x5be1f987d28093 0x88639f82e50ee1))) (q (q (w 0x85625e84bb0429 0x24211ac5770a31 0x822048c4bd0976 0x7bc3ad42e5804a) (w 0x17242b289ea87e7 0xe94265441784fa 0xefc27f8404883b 0x68c23f43c18782)) (q (w 0xfcc3c782a48853 0x117e13e80b7017e 0xd9a23dc2250f5d 0x2ec2f9837b06c6) (w 0x1ae411a8653016a 0x1943c287a50f3e 0x1b1c35186810ef6 0x104c00180790f52)))) (q (q (q (w 0x8943d040bb87aa 0x6d40dc847b0176 0x1214243817d035e 0x1e4c3a740bb885e) (w 0x1e143cf85390576 0x1b1c3b387a100f2 0x5040e082250dc6 0xd9e05d842f090e)) (q (w 0x1e143cf85ef0a25 0x1e84076806500f2 0x89437186a30d02 0x1d9c0018768844b) (w 0x107c173815288f7 0x10bc00188f50e6e 0x8941f585390f5a 0x12140be80bb06ce))) (q (q (w 0x107a241c42f090e 0x1eb447a803b01c2 0xfac0e28483050e 0x5f42428367044a) (w 0x38605d842f090e 0x23d420f82b502a5 0x38429c87af085e 0x2ee05d842f090e)) (q (w 0x1e843a780790139 0x19543b385dd0b92 0x14e412c82bb05ea 0x1b8c21788570e6a) (w 0x2740d7870a813b 0x1d0204ec79f085e 0x12ac12c86530be6 0xff41ea83550f6e))))) (q (q (q (q (w 0x107c0aa81570912 0xc35287370a72 0x2762178857013a 0x4ec00780ad0235) (w 0x2b629c82b50a6a 0x10c030827d0d5d 0x142c23b82350df2 0x46e25887b481c3)) (q (w 0x1a0c04489db02f1 0x38432a81910b16 0x6ec18d811b04b2 0x89c17f80ad02c2) (w 0x107c15d82b50482 0x1cdc05e85390a6a 0x1e843bf86c90d4a 0x2b604e842f0e1a))) (q (q (w 0x1d3a070c17d0e15 0x19542c580e107ee 0x1a8c39a86c710be 0x10bc056800300f2) (w 0xc20740ad813a 0x249c3de40e18176 0x10bc29c870d110a 0x3843d0841f06be)) (q (w 0x2b429c853505ce 0x1e9204ec09d085e 0x9f429c82bb0cb6 0x144c32a85650e9e) (w 0x1d9c41387350a16 0x1e8403c842f0f3e 0x2b605d809d081a 0x142c3d280370f4d)))) (q (q (q (w 0x1894325861f0caa 0x1e8403c851b0c92 0x27405d840d0f3e 0x1cd443487ac81c3) (w 0x2ec206870901c2 0x1e9a070c42f013a 0x1b8c07d830b043e 0x19242e4880501c2)) (q (w 0x1e43cf851b0caa 0x2ec04e840d0f42 0x274206874f015a 0x17ac28b409d8176) (w 0x6740c38670815b 0x38628589648177 0xce209dc0030bfd 0x46c3df415380c6))) (q (q (w 0x55e4d2888c82ab 0x64616982db0b95 0x87e29784f10a61 0x812112c43505ed) (w 0x8c088420585b2 0x252c4224235822a 0x10602080450b6a 0x1c8a120c8f70bf1)) (q (w 0x108c1c442db85ae 0x145c4d2861685cf 0x1143ce42f591f6 0xa9c11a81150506) (w 0x24942c582f50546 0x11628b86550b92 0x99c033844b041d 0xbde00187a285eb))))))) (q (q (q (q (q (q (w 0x74628382cd03a1 0xbfe39b80030e69 0x78449d822f0411 0x192c30f86550b4e) (w 0x1bdc41e829a845f 0x76c15d82cd05a6 0xfbc20a84048637 0xd7e1d1839e8673)) (q (w 0x4400d83050c75 0x63c3b24367802e 0xf54101837a873f 0x1972101c25b09d6) (w 0x135418a85b7053e 0x16cc2b8863f0b9e 0x80c0b1832b06ce 0x1c7426284c90c5a))) (q (q (w 0x19542ee831b06ca 0x135c24786530be6 0x18942538825049a 0x12ac28385130c92) (w 0x5c09d872b0a82 0x16020b1c0110036 0x147420283c903c2 0x14ac418849709f6)) (q (w 0x209414a824d02c6 0x1c74381848f094e 0x202c30f831b06ca 0x192431288050c96) (w 0x150425585070a26 0x6c00b813b0e56 0x6c30787150022 0x1a5c38c80170022)))) (q (q (q (w 0x6c31a41638e4e 0x58e0b180170022 0x1952101c4ad0a31 0x1894325861f006e) (w 0x1c544df85190c92 0x144438a43158e4e 0x1c2218ac923062a 0xc5437b82a900fe)) (q (w 0x58e0b1869703b6 0x16f218ac7110a35 0xffa18dc5b912f6 0x10b424343678876) (w 0x76c154807e8747 0x9f4166887a80ff 0xfbc3b9840483b7 0xd9e206836687ef))) (q (q (w 0xc47e85070d69 0x103e20687a0880b 0x216c40588770cb5 0x11de0d188b48897) (w 0x120e42d880b12a9 0x125e133818b0661 0xe3e0fa848f071d 0x94a24dc1f51159)) (q (w 0xf3c04b425384fa 0x20e204bc1c3013e 0x9120e1c50f059a 0x16ea122c1f506ca) (w 0x4521e7c45307ae 0x7ee02c81fb0ace 0x2f426c80eb0725 0x111421a80128727))))) (q (q (q (q (w 0x12c621b89a0893b 0x132602c80ef12b1 0x133e05e82d90511 0x1cca268c42d07f9) (w 0xca26fc5070856 0xc040af40338352 0x2084151415f82b6 0x14fc0cc84de8603)) (q (w 0x137e1ce835a8333 0x65e16981970661 0xfe218dc31b0cb5 0x9f418d44e1886a) (w 0xd9e06983668637 0x138e116822b0511 0x246a0c5c18b1139 0xf2e20c83cb0756))) (q (q (w 0x1d61c6843f00e9 0x1e1a48611000d 0x246a1a4c3e51235 0xfca1c6c3e307ce) (w 0x243c1a342838506 0x9b41704347837e 0xc6618c81ad1136 0x16603080590aa1)) (q (w 0x1e4a030c0ad0229 0xd22056c5071022 0x1b6c33b86bd044a 0x1c6c4c481a30336) (w 0x141c1d5842107aa 0x1d0c25b87370e6a 0xd2617f87470a82 0xd321c6c42d0719)))) (q (q (q (w 0x106c0bb872d01c6 0x128c29e891b09ae 0x5f436d872f063e 0x14fc38d89890692) (w 0xf543a1838d0e72 0x141c1d583cb0842 0x1cd439e82ff0e8e 0xd263a284b70e6e)) (q (w 0x9ac0db80890061 0x122c1a48486871b 0xf2e13b87ba8693 0x1af220cc0d711f1) (w 0x1602056c541015a 0x10d409a441b88a2 0x10fe116832e826b 0x2640f80090539))) (q (q (w 0x191a14ec3d708ad 0xf0222bc53f12fe 0x2f436443bd877a 0x13a639b83c18d4a) (w 0x124c20e894d09bd 0x1492118c02f0462 0x226424444938336 0x1ada1b9c3d506e6)) (q (w 0x24043ba44eb830e 0x99c0cb44f18fe6 0x91c1d08580832f 0x256c198832d0a62) (w 0xac41194331933a 0x17c02b85508467 0xd4e08383528563 0xcd2280c50312c1)))))) (q (q (q (q (q (w 0x1cac28387190956 0x5c00d80110276 0x58c38c413b8e1a 0xc7c36c83030276) (w 0x11fa09dc14b0df6 0xcd63a6847d0772 0xb6a1dcc50f0f0d 0x3c03a42db8a1e)) (q (w 0x7e257801e801f 0x74203ac4b90465 0x12a411741d18a82 0x8ce1b183ce845f) (w 0x124a1e7c50f0905 0xc8c3be44838a86 0x124e2a289e68647 0xe7a0f4c51103d1))) (q (q (w 0x1154003439f8a8a 0x112e286844a800f 0x9121c7c4a9071d 0x12a401b4245895e) (w 0x3be07781fa806f 0xcc20fdc1a30bb5 0x95404943319286 0x882049c09f0132)) (q (w 0x118c4bc40998972 0x1054296409f8862 0x254c10442218a3a 0x143c16c881c8413) (w 0x105600187a684ab 0x12a636380030da9 0x1286125824f0941 0xde61bd84df06f1)))) (q (q (q (w 0xa3226fc40d0f61 0x149613e82a311ce 0x23c21d1c4630745 0x27e41524463896a) (w 0x172431288068a57 0x80c297c6550c92 0x1fb2298c4ad03ea 0xc944b9851510d6)) (q (w 0x1f0417987e48a67 0x23cc28c86490c4a 0x26a2a3c7db109e 0x15cc26c409b876e) (w 0x24121dbc50b1112 0x12c41d1887307c6 0x137e3fa81b509be 0x13b22a4c42d1369))) (q (q (w 0xc2c1cf44d389a6 0x1d842a387f6873f 0xaec0be866489db 0xd4e0d883528a8f) (w 0xc2c28a886b0315 0x1b5c07283148317 0x177408e8557062b 0x146c32a858b00be)) (q (w 0xe4408b405f8326 0xdf41bd41118222 0x18dc31c85ab00b2 0x19641a4405989aa) (w 0x236c3a241178962 0xdf615688c48693 0xffa1c8c4690db5 0x9d411f435d86ba))))) (q (q (q (q (w 0xf5c1b1864e847f 0x113c1f7882a86c7 0xffe25b895e87af 0xe222a7c07b0cc1) (w 0xcc42404559877a 0x20446b860c8663 0x11e41d085288103 0x86439b455d884e)) (q (w 0x14fc32386490c4a 0x86639687390e8a 0x1d1a2b0c2ff0e89 0x56a10cc5610432) (w 0x100429d45678262 0x86420681168803 0xbfc3a341178e6a 0x70436d8349015a))) (q (q (w 0x1cb43a28117036a 0x14f2056c72f0432 0x1cb4181830b0722 0x3cc39b42ff8432) (w 0x172417f82a70723 0xbfe39681f50caa 0xbfc26b83910439 0x1a6428385410a2a)) (q (w 0x1d14256872d03ea 0x8742b08746843b 0x2b6056872f0e7a 0x1cb43a288db03e1) (w 0x142439d41f18e7a 0x7c428c421d8e8a 0x1cdc10e87450692 0x1a64431811683e3)))) (q (q (q (w 0x11c4056832503e2 0x6144ac40ad8432 0x2b43a1406580ca 0x17242d38208815b) (w 0x3343de411783de 0x23520c2c43706da 0x131406441f188ca 0x14da104c5350f6a)) (q (w 0xaa42b4421985c6 0xb8e01f87a0843b 0xbfe1b688910f41 0x2721a4c46512e9) (w 0x2761a482ff08c2 0x1ef404e84390f41 0xbfe10e80ac813b 0xe1c127830f0c81))) (q (q (w 0x7843a88695024e 0x1724312840f0d4a 0x14642be86550c92 0x1ed425287b9098a) (w 0x135c1e58682824f 0x1d44075869502a6 0x162c3da840f0d4a 0x80c32486250caa)) (q (w 0x11a437287b7024e 0x1da41f3848d0912 0x2743e085070a82 0x9242c841278f7a) (w 0x83414a8695070e 0x19242d3861f0c4a 0x7d403386550c96 0x1a0c24784a50406)))))))) (q (q (q (q (q (q (q (w 0x11844e887b70ea2 0x49c1a4836d0826 0x141c3de877f0f72 0x49e3da809d0f82) (w 0xeac1b6842d0f41 0xb64409420d87c6 0x1a941c987508493 0x1b94232848b081a)) (q (w 0x10ec0c2836d0d92 0x206c3d08437085a 0x15043b48127041a 0x8363de809d0f82) (w 0x1b24372817f136d 0x1a94216843b030a 0x15b432a858b043a 0x1c3410680ad0ea2))) (q (q (w 0x1f042a08769024e 0x1e843da87bd013a 0x9dc450833a813b 0x11840a0412784b6) (w 0x224c0564141885a 0x55e0ab8258830b 0x8361da80010d49 0x187c31280370f69)) (q (w 0x96432a864b0c92 0x12b410680ad0a16 0x1da43e087510f6e 0x2743d985450a7e) (w 0xa1c17184e8813b 0x8744c887a0843b 0x15b432a856510f2 0x8763a8827d0f6a)))) (q (q (q (w 0xc7426e821b06d9 0x10e404181391122 0x1be209cc70d0f42 0x18041aa83fd0166) (w 0x12943a8827d0a42 0x14e426287b70576 0x22f43da80ad0a6a 0x2b210dc7a1104e)) (q (w 0x13143da80c9041a 0x1ecc3db84a30432 0x10cc1b6870d0272 0x32610d87a10886) (w 0x1c3406483371371 0x3263de8751013a 0x3ac031815512b1 0x1a94283817d0ea2))) (q (q (w 0x6ec372832510ca 0x14fc3d981cf0d06 0x18e04e80c90f82 0xe414d8119055d) (w 0x14dc262838f03ba 0xdb201cc7b70f6a 0x274c282842f087a 0x46617c870d1292)) (q (w 0xca42ec864d0a31 0x14240be80390576 0x1ed404e87b70956 0x1ecc08c86e50616) (w 0x1ef42a087c10a8a 0x229201cc0630ed2 0x1a0c0e586a510a2 0x142401c826703ea))))) (q (q (q (q (w 0x2743db84ab0f6a 0x1ecc05681190dca 0x1da42a087c10a8a 0xe63a880630f7a) (w 0x1d443d084390411 0x1f043d987b70072 0x18c3b485410a8a 0x27617780ac8073)) (q (w 0x466230846506d9 0x4e603c853f0f61 0x158c32981750a31 0x1e420bac5830b12) (w 0x213c4ac40e581ca 0x7760ca80f300d2 0x1e92104c5010705 0x6842bc420d8006))) (q (q (w 0x86e14282828433 0x3cc3d381f50a55 0x1d3c3d087a504fa 0x96600187ac849f) (w 0xa0e0e3843b090d 0x238212cc2590fe9 0x6b4136857505c2 0x32603c80c884db)) (q (w 0x1eca142c4150f6d 0x8343da429b85ee 0x11f41e78612841b 0x1474227880e85c3) (w 0xbbe16885b285c7 0xbde0f2885b0a4d 0xbde17b84210895 0x27b218ec0010159)))) (q (q (q (w 0x23dc43d4337889e 0x4c24e835c8677 0xe3e4ca812486bb 0xe4607d830b10f5) (w 0x14151821b054d 0xe4e13e87e88437 0xe6621c83990919 0x1b044b687f9090d)) (q (w 0x231448b88c28757 0x260c06a838e8797 0x111c36440d58362 0xf3e079891e871f) (w 0x1b1a000c0010f65 0x11621fec19310ea 0x158c10d440f81d6 0x113c212899a8437))) (q (q (w 0x10562ee87aa8827 0x4ba0edc30b03b5 0xc8c1f880a902d2 0x163412981e313d2) (w 0x142d685b108be 0xa940f7887f100a 0x2a613e80f30ac6 0x4be05e858504a9)) (q (w 0x95428782db0151 0x117c2d640a984fa 0x1416d89a702d3 0xbb4056425384fa) (w 0x60c22a845685db 0x15d444041838856 0x1096075806487e3 0x157a06fc0df0159)))))) (q (q (q (q (q (w 0x108c1eb442f8a1e 0x10f6229896687af 0x115e28e84231019 0x11663f780030f51) (w 0x1e143d382510079 0x2b201ec0790f4a 0x2f416442518552 0x234417442a98326)) (q (w 0x27c068844900fa 0x6e438483eb12fa 0x27e3d681450882 0x2b2068c2990159) (w 0xa5c05640db81b6 0xa5e16f80ac8373 0x2b214cc2eb0159 0xa1c15640d981b2))) (q (q (w 0xaae14382aa855b 0x2b211cc2390159 0xbe4056423b8476 0xb7e1d980ac8593) (w 0x2b2174c3af0159 0x2174056414f829e 0xbe62cd80ac85d7 0x2b21d7c8690159)) (q (w 0x241c05641238246 0xbee17d80ac8767 0x2b2193c3270159 0xa1c0af407f80fe) (w 0x266143809882bf 0xdf2220c5490159 0xed40564287850e 0xed61e580ac86fb)))) (q (q (q (w 0x2b206ac0d50159 0xff405640018002 0xf2e3888516815b 0x1efc01c8751079e) (w 0x76e07d81da87fb 0x40418783110b61 0x2e00585570afe 0xff2080c1df0511)) (q (w 0x5f40e381bb0782 0xc440b443c1821a 0xf3c49f830f0a4a 0xb6c36483190dca) (w 0xf0410e87c104aa 0xab432a85c90aca 0x18c285827d10be 0x1ef43bf870d0f72))) (q (q (w 0xa3a031c10d0ea2 0xe340c24169817e 0x95616082ee843b 0xa3e230843113c9) (w 0xab627a84fb0905 0x1a22177c42f0c95 0x189413d4319835e 0x195432485c904f7)) (q (w 0xf060e482fe871b 0xff607d84550929 0x24e2218c4ab0a35 0xe32224c437085a) (w 0x258c45c438d83ea 0x19241c686250606 0xed612883b488bf 0x3e60f980f90549))))) (q (q (q (q (w 0x21ea232c0390a35 0x1f02245c27d0596 0xe3e16682cb071e 0x6621d3c3a70995) (w 0x11442d74199896e 0x1146240847d07b6 0xe9a23ec2cd0b85 0x84426183b903ca)) (q (w 0x192c40586550aca 0x18941b787b4874f 0x145432a86490b4e 0x142c01c87b7095a) (w 0x6cc17f87bf092b 0xbfa24ec7510e1a 0x1efc3a8870d092a 0xc9e19387a0892b))) (q (q (w 0x14b410f8243098d 0xe1c19382bb030a 0x19244058625058e 0x10ac111822f0c96) (w 0xdf43e087b5109e 0xe43bf870d0f72 0x2a117c1f50f7e 0x3d41db81df03c6)) (q (w 0x2ac45680f90622 0x145432a85c90aca 0x7d4117850b04fa 0x4343bf87b90f6e) (w 0x219424e86e50072 0x1da424a81bf0d92 0x1ef40aa87bf0ea2 0x62423586e48017)))) (q (q (q (w 0xfa4251847f06da 0x1a0a055c44d07aa 0x194c41a80ab033e 0x2ae226803905fa) (w 0x2ac3d983e70231 0x20ec00040ab8a7a 0x195434185c907d6 0x46c0ba846502a6)) (q (w 0xc0c18f86e5079e 0x635287510156 0x153432882230f69 0xe408d87b7024e) (w 0x427740ab8ea2 0x1ed2000c6a50156 0x119432486250d2a 0x426b87b70236))) (q (q (w 0x2c3de87690ea2 0x55411140018f7e 0x1d82005c0390f6a 0x217a055c6bf05b2) (w 0xf3c3a840f58aee 0x141c29440f9914e 0x9ac044809a8233 0x2260db8185043a)) (q (w 0x26e088805707f5 0x216c0a680290511 0xf7c21440298b1e 0x53c03b84cc8223) (w 0x49e28582368237 0x53618580fb0915 0x12220aac3eb02cd 0x1d920b3c185070a))))))) (q (q (q (q (q (q (w 0x12c40b419f887e 0xc9400041b7911a 0x402487ae837f 0xf43d0421d864a) (w 0x18c352403d843a 0x87401e8003056e 0x18e00181be807b 0x1efc10ec1470fc5)) (q (w 0x18e03186b300c6 0x18c111c03d0f59 0x1e840a387a680c7 0x10341cc422f8d46) (w 0xf403181cd0446 0x8e406c883e807b 0x94417c83b30682 0x8bc01e809d039a))) (q (q (w 0xf404e887080c7 0x1243df403d80c6 0xbcc14240638f5e 0x12dc28c86490c4a) (w 0x1e84031820d0a12 0x1ef416a86828447 0x151c438422f84ce 0xe411787bd007e)) (q (w 0x83428482230006 0xf403184b708f6 0xbec02f86c8807f 0x1445f846303e6) (w 0x1a401c87b9096e 0x1ef43f8868280bf 0x103c372805f04ce 0x195421c858b0b4e)))) (q (q (q (w 0x1a9400580690f42 0xfc157847b041a 0x182005c063007a 0x3cc034824f015a) (w 0x2c03c80490d46 0x834284847b007e 0x22e2005c03d00c6 0x6040a6403d86ca)) (q (w 0x17e1878818807f 0x17ec1f085e1004d 0x18e00186a280c3 0x106a056c29d08a1) (w 0x2b42138335053a 0x1d42056c78b04ba 0x6c44ee414d8016 0x19542ee833083e7))) (q (q (w 0x194c41a864b1016 0x88e17f87ac841b 0x231c0a789870245 0x1b440c186ee845f) (w 0x9440dc42378f96 0x42c00d83b48473 0x734128812500a6 0x9dc0b983448487)) (q (w 0x49412180d503a6 0xed206ac1cd04a2 0x73406a840d0e12 0x734384822281ab) (w 0x1064029806e82e7 0x7341288731081a 0xfb2037c0d502e6 0xe2c269838b0946))))) (q (q (q (q (w 0x52c1e084dd135e 0x8e404e8299030a 0x356128884b00de 0x35203fc07f0e11) (w 0x1fc11c82970aea 0x13b4176823681ab 0x354128884b013a 0x1fcc0df806f0472)) (q (w 0x664345417381aa 0x13b417687cb0da2 0x1fcc11c806f013a 0x5cc14b827101aa) (w 0x88a037c23900fe 0x4340b1806f01b2 0x4e4062407f839a 0xa440df807f0f46))) (q (q (w 0x1fe03780d90e9e 0x1fc03780d90f49 0x1be03780d90f4e 0x87a03fc1f50b49) (w 0x1f6204ec2d90856 0x52c1a140c58636 0xaa4123837681ab 0x10c2ee8565065a)) (q (w 0x3d41e585790caa 0x2f4165850b0a2e 0x4e6015840a8087 0x58e0c981810d25) (w 0x58e0b184eb0d21 0x54437381870d4d 0x27544e386a682a3 0x19b40d0868482e7)))) (q (q (q (w 0x6740d186a68303 0x27e04f8680830b 0x6663a880030e9d 0x19e449082f1050d) (w 0x3b407080650d7e 0x1d441ca850b0df6 0x1d3c206869b0f2e 0x6ec23940658ebe)) (q (w 0x17fc0248634833b 0x6140c040498c32 0x26625f80988303 0xd72067c1bd019d) (w 0x143c26140dd81ba 0x6ee25c862a830b 0x15aa0e9c4af08dd 0x114c1b142238972))) (q (q (w 0x2261768088846f 0xda014c0c10051 0x129400440378a22 0x8e621182e28013) (w 0x27a208dc0110235 0x151410c424383c6 0x90613e82408433 0x11202cc4bb00b1)) (q (w 0x11647d832d045a 0x144a116c4231231 0x141c29f83df0982 0x18941798644849f) (w 0x18d447e86490c76 0x1e6c2fe80490a0e 0x82c33981708093 0xbbc42f4171841e)))))) (q (q (q (q (q (w 0x832107c2cd0a82 0xefc325880b0442 0x83632988350902 0x241f7836b0c7d) (w 0x1bf41b2862507a6 0x29c1534009900a 0x1464064884e814f 0x9431140c98a36)) (q (w 0x217c02180f50caa 0x269a012c0bd0596 0x1344d64043859a 0x16c2026c2a5111a) (w 0x1d5a074c0e908b6 0x1ad207ac751131e 0x12c0fe406380c6 0x7a4089828107a2))) (q (q (w 0x15942c581e510f2 0x22c4034864b0c3e 0x572025c6550b4e 0x57615d82cd10ce) (w 0x41608381050091 0xb342a082f7027d 0x902083c4b30a12 0x1e6a09fc5af078e)) (q (w 0x5e40988133011a 0xb426c408d82ee 0x15c4189402d805e 0x269c16282428267) (w 0x19542b285c910a6 0xb1442a41e990be 0x1d4c1b787c283fb 0x192431286550b4e)))) (q (q (q (w 0x141c3e2806f0406 0x8863e6829b0f9e 0x1fec0b581650f01 0x145c32488050102) (w 0x1504190851682cb 0x1dac14d87cf0a0e 0x1f0c3a987cd0442 0x8862c2828882d7)) (q (w 0xd342e480a70b81 0x146432a864903ea 0x1a9c3e2850701e6 0x1ecc3a987cf02d6) (w 0x1f3a053c4b70536 0x1e401c42418536 0x117c22681d284a3 0x94429f84ec84d7))) (q (q (w 0xd9413540a7814e 0x142c0eb426b8c92 0x1ec42a0876683af 0x265c1ba427184a2) (w 0x13b2143c48507aa 0x1d22148c2510a82 0x17d405985651026 0xb64053828707f2)) (q (w 0xeac1f389390882 0x1034278886d090a 0xa1e1288779014e 0x13c414380b10891) (w 0xd941288271014e 0xa443b784ab0072 0x1d2407d85308163 0x141c05884690dbe))))) (q (q (q (q (w 0xa443bc876f06ca 0x2c601c8251014e 0x3c437987f10d1d 0x182c2e4858b0e0a) (w 0x146427b84f50812 0x13c405380f307ea 0x15043f2803906ca 0xc0c4c240f184a2)) (q (w 0x241420485050c16 0x1464216843709ea 0x29c07983f501e2 0xe41b2827109e2) (w 0x1d8412885410fca 0x23cc031854104a2 0xe405882510a82 0xdec1de800881e3))) (q (q (w 0x1a42f982950206 0x194c30f88050c4a 0x12ac1b2864b0c92 0x1db428c8103891e) (w 0x1de428384ab0ec6 0x2c4078876f0d3a 0x1462058c2510072 0x11a447540f18526)) (q (w 0x1d74472849b08be 0x24bc32a85c90fc2 0x9c605388e90072 0xe43f081470eb9) (w 0x2c4138806f0d62 0x7400c804884e3 0x71c34440138026 0x1aac10286ce8033)))) (q (q (q (w 0x11a4371401d8fca 0xd94122845f01f6 0x1e9c3a7851904fa 0x29c28584b70072) (w 0xf8c26d84ee840b 0xd9425580f0850f 0xe43d3874f0d46 0x944102806f11c6)) (q (w 0xa0c35f40f18162 0x3d403280e1089a 0x21bc43f88a71252 0x195432485c9100a) (w 0xe407880a70a32 0x2c418f83030a16 0x1bac0a9868680cb 0x50400940e18d56))) (q (q (w 0x3d620681cd0962 0x1a6c3ab81030ea9 0x146400282510ec2 0x2c413880f101ea) (w 0x29c25b850b0072 0xf601e86aa8283 0x2a4112830f0dd5 0x21fc3f287dd003a)) (q (w 0x14f426b803d023e 0x15942e4825108c2 0x146432486250caa 0x2c4138850501ea) (w 0x7605384b70a16 0x1aac375805f0151 0x4b424d87e50fba 0x4c21b83e7033a))))))))) (q (q (q (q (q (q (q (q (w 0x17242b28141003a 0x3d428c86550c92 0x9c405882510a0a 0x12dc053803901e2) (w 0xa1c07a401d8a16 0x7409d806504e6 0x3c413880b1014e 0x2cc1b9401d896e)) (q (w 0xd54216846109a2 0x54c1598060807b 0x10dc0ce86dd114e 0xf541de803d0aaa) (w 0x17cc00f83ff073a 0x40c2c588050c4a 0xd9432a86490ca6 0x1a6c3ab85070406))) (q (q (w 0x94423887590ec2 0x12dc05380f1000a 0xe4058801d00de 0x117c234812c807b) (w 0x10140fa83650a5e 0x18625b80a70d56 0x26bc29e817d02cd 0x1a4216846112b2)) (q (w 0x1f9438c890b0a0e 0x141425b8251028e 0x18407980a704e2 0xd0a032c0b100de) (w 0x5fc13b86cf05da 0x10944ac868702fa 0x1f94375850700d2 0x10dc1f3819d028e)))) (q (q (q (w 0xf403080f300ca 0x3c413882510a0a 0x7403784b7014e 0x1222032c0390162) (w 0x242a08fc42d08c2 0x47c22686cf0032 0x73c1f5813d069e 0x1bac070850700d2)) (q (w 0x4b40ba81470fca 0x9cc143803d00c2 0x194181813b063e 0xe425b801d00de) (w 0x2c412880a701e2 0xf8c009401984e2 0xe620684e4803b 0x121c1f1842d0025))) (q (q (w 0x10340e680390962 0xfbc0b48794807b 0x4a030c7fb0a06 0x1eca032c3a308ce) (w 0x3ac02240a782d6 0x11600280190616 0x92058c82f0025 0x61c02240258326)) (q (w 0x1c60388092808b 0x159413e8117076d 0x6428585150caa 0xe0c06181e88127) (w 0x217c32a85c904fa 0x222c0f440e18032 0x7fc15d81d681d7 0x3ec18188ad0686))))) (q (q (q (q (w 0x2432078c25b0586 0x4b614f83c705ca 0x1a6a05ac0b50561 0xb6a09dc74900de) (w 0x1bc354413d84fa 0x54e16289448283 0x15e20a0c1410ed9 0x59e00c826305a2)) (q (w 0x15942e482cd04a5 0x1e9a0b5c309060a 0x6428d874f04d6 0x1b405841758f42) (w 0x59c05640b18236 0x640c78941060e 0x46e033824e815b 0xcdc2d7845307b1))) (q (q (w 0xc2447b85ad025a 0x11dc3f683dd0582 0x19542d385dd04ce 0x194c41a8649100a) (w 0x68c0b380190a36 0x59e1668392825b 0x24b20bac4b702e9 0x9a022c04509ee)) (q (w 0x10cc009417f8bc6 0x1244215820c830f 0x676329883505a6 0x1220e7c22b11ed) (w 0x4600d8011002e 0x6400bc19b0339 0xc541d8401b8a16 0x88c1dc419d8032)))) (q (q (q (w 0x5ac0b341d78422 0xcbc186825482d7 0xe242d7878b12e2 0x12dc1168307053a) (w 0x20d43e486550bba 0x80e00c82fd0ca6 0x1220cec4c90339 0x6f441740d781ae)) (q (w 0x8161f28012837b 0x16e02d81f70415 0x1dc03d89490119 0xa42eb41f78022) (w 0xd2418c80128053 0xb5c08041af835e 0xbe017835a8203 0x4a00ac0150285))) (q (q (w 0x16b20a1c445086a 0x1b12105c2c505ae 0x440a5420d899a 0x84600882268297) (w 0x53a113c0110695 0x441d7414f8022 0x48e00881228457 0x278a041c0110105)) (q (w 0x441a3422d8022 0x9460088948849f 0x9b211fc011047d 0x441f842538022) (w 0x226008808884b7 0x273a06ac01101a9 0x44117426b8022 0x1ce0088072845f)))))) (q (q (q (q (q (w 0x21e2008c0110119 0x33c3cd408d84fa 0x150c3fb40cf86a6 0x15442f8881484db) (w 0xa042c381e3005e 0x1a409781130442 0xbe2f082d9017a 0x133c01781e301cd)) (q (w 0x1aca017c09b034e 0x1f8c3af87bf028e 0x1efc10e875e8137 0x39e4c0826a817b) (w 0x8940d7412f9122 0x27e43ec41a78876 0x1f8c0d7c75f0936 0x52c19988c8843b))) (q (q (w 0x9f412287e28297 0x249c04142218f7e 0x22440668981042e 0x1d7c07d86f10fe6) (w 0x1fdc3d7821d0eee 0x74c4cc40838f7e 0xf7c0338365095e 0x1d7c06287e2843b)) (q (w 0x4616e8010818b 0x1bc43f180fb035d 0xc7c46f825a835f 0x1f8a122c4550de2) (w 0x6bc134868d043a 0x1b4c3f9875f048a 0x1ddc3df808305b2 0x94a041c0c50576)))) (q (q (q (w 0x31649e80cd0286 0x11da065c0cb01ad 0x2732066c111106e 0x6ac0a140d780da) (w 0x9d4417820c8357 0x26c069813502be 0x20c19284710356 0x1b1415a841e826b)) (q (w 0x89c38f87010422 0x57e49388910a72 0x179c38084150c35 0x6ae0af8421042e) (w 0x251a03cc07904d9 0xc0c38040318062 0x57c2108217111e 0xc20d7c8911302))) (q (q (w 0x1cc1f2808b04ea 0x57c34682170362 0xc63d788910356 0x16bc1e380290239) (w 0x4dc362839b10fa 0x4ac065812101ae 0x7cc0bc8177010e 0x66c03c87eb0f32)) (q (w 0x113c22680830596 0x26c0d887bf08a6 0x78c1f9402981c6 0x70c23e82290a3e) (w 0xa41818251078a 0x7ec346822101ee 0xc43fb850f0856 0x1fac3cc844d0fe6))))) (q (q (q (q (w 0xb2c0cd81450136 0x1e43af87af04fa 0x20c19282ab0f7e 0xc240f184168053) (w 0xb8428f861b01ee 0x120c248823d111e 0x6bc3fb850f0856 0x1d7c3d780290fe6)) (q (w 0x66c3df80790fd6 0x20aa014c0830596 0xc60cd842b055a 0xa4378803f0ebd) (w 0xa63df808300f2 0xaec07383910de1 0x1ebc22388910a72 0x4fc43e403f8f7e))) (q (q (w 0x218421381df03c6 0x143c13e826703f6 0x21e229844f059a 0x10c44481390675) (w 0x158c42d8383027a 0x9f441185d50bae 0x42065c2cd0a1e 0x59c401854f0606)) (q (w 0x1b1430d83e50116 0x1a342d7839b0f92 0x11342278453010e 0x8940d4850f0f32) (w 0x1fdc06581db0de2 0x1b4c3f9827d007e 0x20c03c80290ebe 0x1fac3df809b021a)))) (q (q (q (w 0x1f42b380ce8023 0x8cc362814301c6 0x21e06981a90776 0x184c07e8139085d) (w 0x109c3e4823d05c2 0x115c34680870b5e 0x8940658011019a 0x26c08687eb0f32)) (q (w 0x76c37882cd0a1e 0x9f401f87f70556 0x1e401486d30fe6 0x20c192875f0f7e) (w 0x111c09740118f5e 0x8fc2668142807f 0x7dc06788950066 0x1dc09a403381a6))) (q (q (w 0x1a340be809b00da 0x63c378803f0346 0xa436987f30106 0x1f4222815a807f) (w 0x1e6c01981311302 0x34c1a9803f05ba 0x1fcc01486d30136 0x1bc40d1868d02fa)) (q (w 0xc941558011031e 0xf12008c7af0106 0x16bc2c088f70a3e 0x12341d489928053) (w 0xe8c4cf4033890e 0x6d420688730962 0x10ec0198366807f 0x1b61b2807e8067))))))) (q (q (q (q (q (q (w 0x72c37883570d19 0x1f3404d87bf036a 0x264c01e40778022 0x1fe20681cd0962) (w 0x99c4c981d50d19 0x1efc03b857b0962 0x1ddc01f86f1081a 0x26c00887cd00fe)) (q (w 0x1b4c0e08032807f 0x1f3404d840d007e 0x463f9875f0022 0x1eba019c4af00d9) (w 0x51c3e240118022 0x19446a8012807f 0x127a032c4b10746 0xcdc2e9406d849a))) (q (q (w 0xa143f240778546 0x1b1c04f86e280ff 0x5600a80708107 0x17da038c21306f1) (w 0x3c00a4087863e 0x43c038400f80fa 0x4400c8024802b 0x54c31983a6804b)) (q (w 0x187410480a907f6 0x19542b2858b0b92 0x1924402864b1016 0x4428580190a2e) (w 0x2e00587c080e3 0x142c25c84bd02dd 0x1fc008407d8022 0x142c00c816a80ff)))) (q (q (q (w 0x2643a8808b8022 0x1954192864b1016 0x1fc000801905fa 0xdc408a409b8022) (w 0x3b43ff84550312 0x11a40d386ce813f 0x1f7403887568153 0x7940b84071800a)) (q (w 0x26a065c0110032 0x72038c07f00e2 0x9fc37c401d87ce 0x39203fc011057a) (w 0x4204dc27d03f2 0x73c24940cd8482 0x155c4ab88890432 0x7e406681a101de))) (q (q (w 0x12ac285827d0016 0x10c432a85650b92 0x443bf87b90032 0x33e0cc87608017) (w 0x1de2041c0030105 0x1b402c40d788f6 0x230427f83ef0792 0x12ac285865d0102)) (q (w 0xd9432985f30c4a 0x10c432488050dfa 0x25aa02cc0110032 0x26a036c1df09c6) (w 0x44285827d02d2 0x1ee4000807f0ea2 0x1724255811300da 0x19542b285a70b16))))) (q (q (q (q (w 0x6400280710862 0x2a03fc0690022 0x6421886550116 0x43a880110f72) (w 0x1c403f80b7017e 0x166412f802e8017 0x18bc4b581fd0376 0xfdc20e82310c66)) (q (w 0x64002850b019e 0xbe036839d0022 0x12a404184e70f61 0x942f4820f019a) (w 0x12c22e8339005e 0x2764036817d08ea 0x192c40585a70b16 0x18422683d5028e))) (q (q (w 0x19542b2801f073a 0x194c2f983ff077a 0xd9404888050956 0x142c21886490c4a) (w 0x64002805901da 0x2400a40258022 0xe7402c8025017e 0xd9400f83ff077a)) (q (w 0x18942f980050016 0x10c43248653100a 0x4400c80710956 0xdd41d2821e8013) (w 0x61a005c3db084e 0x2435240158886 0x9600486aa803f 0x6ec01383f70ab1)))) (q (q (q (w 0x1894402864b1016 0x144c32985f30c92 0xd9400880190a16 0x5fa013c5b30bca) (w 0xe9c1118631077a 0x54c1dc835f0672 0x1894402864b1016 0x144c32985f30c92)) (q (w 0x4400c84b70a16 0xcfc29e402f86ca 0x23b424f84d709fe 0x7d434d404b86ca) (w 0x1724004886f0096 0x192431288050caa 0x12dc285801f0a26 0x12e01280110032))) (q (q (w 0x16612e84a10655 0x18fc29684d5062d 0x9c2d9837f06be 0x1894325880b005e) (w 0x144c32985f30c92 0x4400c84b70a16 0xd641e8402786ca 0x9c36188250cb6)) (q (w 0x192c30f86550aca 0x142c28986490c4a 0x9e0088019096e 0x222c040816501fd) (w 0x98c02d85030502 0x77c080813d05b6 0x1a741668059004e 0x189401283650096)))))) (q (q (q (q (q (w 0x18c2ee85a70aca 0x7c28986550c92 0x2400286ad096e 0x26008850b0032) (w 0xb9a00fc4590f71 0x11a40d34025884e 0x34c33f869e804f 0x2400880190166)) (q (w 0x34c12486c0805f 0x12e00480110166 0x142c14581390519 0x166004810d0022) (w 0x30a02dc27d01fa 0x24086804f072e 0xac32488050b92 0x142c13e828d0516))) (q (q (w 0x6442f86550aca 0x1743a5402b8022 0x44285801907be 0x10340da8064809f) (w 0x29c22a867c80bb 0x1f6a030c0090022 0x187c32a87e5006e 0xde32486250c96)) (q (w 0x4437280030de5 0x19606b801080c7 0xaec1c785390f81 0x172418583930e0a) (w 0x6428585150caa 0x33a036c27d0022 0x642858515006e 0xcf400940378022)))) (q (q (q (w 0x1c64488225045a 0x81c0ff804d06f1 0x222405c80c10bc6 0x4742ef82cf1176) (w 0x1b240cd82cb024e 0xdc00187bd00e2 0x15942e485dd000a 0x7c32985f30caa)) (q (w 0x194036806304fa 0x642858515019e 0xc0a6401f8022 0x29c004801109be) (w 0x1940368063003e 0x7e00880cf0012 0x4401b80030001 0x1ed200fc01f064a))) (q (q (w 0x15943b482cd1176 0xe943a540378caa 0x1dc10089510742 0x16cc22988ad004a) (w 0xc24182802b0272 0xb3402181d10036 0x24086800502ce 0x1924402864b1016)) (q (w 0x9f41c18565027a 0x142c28a86550b92 0x1262026c0110032 0x90c27f876d005a) (w 0xc441cb88dd01c2 0x3ec02f84550306 0x1724004810d1032 0x201430f86550aca))))) (q (q (q (q (w 0x26401b804d0c92 0x142c28a864b1016 0x18e008801f0032 0xb4011804f02e1) (w 0x6141058301078e 0x79445d808d022e 0x187c2d385c90eda 0x1594031813d04fa)) (q (w 0xdc02680050caa 0x1454325880b0132 0x4400f80190a16 0xd6402380c28047) (w 0x19d414485030502 0x2408681e50cb6 0x19542b285a70c96 0x142c28a8649100a))) (q (q (w 0x1d5401bc0110032 0x1d443a482cd0036 0x142c28a80050046 0x6e0088019003e) (w 0x443b481070f69 0x1b32011c009081a 0x4a4024803506ce 0x28405c883300a6)) (q (w 0xc2418288890486 0xb34021802f020e 0x15942e481670e0a 0x6428585150caa) (w 0x29c20685230022 0x22ea017c27d0012 0x42c3b680af02ba 0x25b421d812500a6)))) (q (q (q (w 0x29c20682ab0d82 0x90a01ac04b0012 0xd412480930172 0x58440c805f0622) (w 0x9f41c18565000a 0x8c01786550b92 0x26400d8009014e 0x142c28a864b1016)) (q (w 0x4400f82ab0032 0x1b7c02e8774806b 0xaac011802f006a 0x1454325880b0132) (w 0x4400c801f0a16 0x8e004801b014e 0x8c3a481070ea9 0x2400d80a7081a))) (q (q (w 0x16200dc01f0022 0x15942e48817036e 0x6341ec402384fa 0x222c2ae878d0b02) (w 0xe5c1f984fb03d2 0xc444568337080e 0x206407d805f08aa 0x202c2d385c9000a)) (q (w 0x20d432488050c96 0x19542b2813d0ca6 0x4400c850b0a2a 0x222c027878c805f) (w 0x3dc1e381e9005a 0x14162820b0602 0x4f413e85a70b92 0x142c28a86550aca)))))))) (q (q (q (q (q (q (w 0x75a016c0110032 0x4cc2298153084e 0x16c011802b066e 0x192c4058005005a) (w 0x159409e8649100a 0x6428585150caa 0xe22011c02f0022 0x1f2421e84cb0472)) (q (w 0x165c4868067034a 0x156c2a582470c66 0x45c390815703c6 0x434002802303de) (w 0x4f432988350012 0x172413e83830aca 0x6428585150caa 0xb2011c02f0022))) (q (q (w 0x15940f288bb022e 0x6428585150caa 0x11e2015c27d0022 0x132c1d0800b0806) (w 0x156c1f98633115a 0x27405c80c102a6 0x8c124842b05b2 0x192c40580050056)) (q (w 0x4f432988350be6 0x172413e83830aca 0x6428585150caa 0xc940df802f0022) (w 0x1454325861f00fa 0x8e00880190a16 0x169c1cb80eb0645 0x16b407d8649100a)))) (q (q (q (w 0x172440c831100be 0x145432a8565027a 0xae00880190a16 0xac226803d0fc1) (w 0x8c05381cd01e2 0x6fc07d849b0012 0x19542e4801f0036 0x4400c850b0a2a)) (q (w 0xb60f880f48057 0x24017c40d039a 0xe41e68012806b 0x11a40438437085a) (w 0x103401a86ef105a 0xb43f340358012 0x10340e680350056 0x6c0048023014e))) (q (q (w 0xae3aa8023803e 0x52c03d80970285 0x93c15d834301aa 0x1d4435f803701a6) (w 0x2433c81c912ee 0x8c3ac80cb00aa 0xac2b281e5030a 0x169c30f801b064a)) (q (w 0x1454325880b0caa 0x7c00880190a16 0x20d422a838100c2 0x6428585150ca6) (w 0x240538751003e 0x312016c0230022 0x6cc15d80ab01a6 0x10ac22540358012))))) (q (q (q (q (w 0xb436e8035006e 0x192c00480a70056 0x4400c850b0a2a 0x1d4400d801f0a46) (w 0x1d7401780230eba 0x5d4011801b0012 0x47c00940098022 0xfac00dc1f10962)) (q (w 0x2200fc40d0396 0x812004c011096e 0x124035822f037a 0x53c05881051166) (w 0x2411281a901b2 0x16ac12a800a8023 0xc2426a86370c7e 0x23b4229844f071a))) (q (q (w 0x7d40e98365042a 0x202c2838019000a 0x17cc32486250c96 0x8e25b80510ca6) (w 0x1b3c09680110d0d 0x141c00287dd0dd6 0x4640c880748057 0x18dc2d584270016)) (q (w 0x24cc25084f909aa 0x114c2278455071a 0x7d40e9836511da 0x192c4058019000a) (w 0x194c2f986490c4a 0xb600484b700a2 0x198c0c5866f0035 0x12dc20685070032)))) (q (q (q (w 0xd61b28530805f 0xf7c03382670065 0x17542b1827a8067 0x221a01bc1f51346) (w 0x13cc27c8637012a 0x1894137893309aa 0xd941eb84af000a 0xb3c00585808073)) (q (w 0xe42ea865f0bda 0x114c01b8309060a 0x66c215803107ae 0x1a3400886d305a6) (w 0x1425783650066 0x1bc3bb85430fd6 0x8c016400b8012 0x11401386e4805b))) (q (q (w 0x46a013c7b90d92 0x63c1014031896e 0x6405a89d88067 0x76412b887c806f) (w 0x10ac2d18195006e 0x6400285070a46 0x175427e8552806f 0xb4c2a183c5065a)) (q (w 0x2406840398336 0x10e00480da807b 0x37a022c0090371 0x2411d40478012) (w 0x12e00482c88093 0xba2026c00905bd 0x24063404f8012 0x14e004831c80a3)))))) (q (q (q (q (q (w 0x8aa02ac00905d5 0x2409140598012 0x17e004844080b7 0xbb2030c00901b1) (w 0x2404440638012 0x1ae004806e80cb 0x4ea036c0090281 0x1940aa40098012)) (q (w 0x1eba032c3eb06c2 0x29c353406f82ea 0x1d9c03586a280e3 0x12602481ec80eb) (w 0x67203bc2590fe5 0x714007407b800a 0x1a4c03586de801f 0xf6024803c80fb))) (q (q (w 0x12637685a1059d 0x1fe3bb806b0d65 0x18c21d81c70099 0x4c2358058809b) (w 0x22440258073002a 0xeb42ea8148802b 0xc2c22a8007010a 0x29411a8050800f)) (q (w 0x1c04283ad0b06 0x1e0d080f308aa 0x12e16083050659 0x942c0825504c9) (w 0x9602582610846 0x6042f383dd087a 0x11c435680190cda 0x160c020840e8097)))) (q (q (q (w 0x1e22a8007010a 0x1a843aa83f50fa1 0xc240f780388083 0x11c0d680c48073) (w 0x106c301405180c6 0x1b2421082bf03b2 0x13b415d80550a72 0xe7c0cf829d04f2)) (q (w 0x1b94185818f015a 0x19542ee84b7000a 0x6417e8653106a 0x1ed428487b90ea2) (w 0xf741e1802480ab 0xc42f381110346 0x5c36480110d06 0x142402a801509da))) (q (q (w 0x1d4435287b50f72 0x19542ee84b7000a 0x6417e8653106a 0x8c0158692804b) (w 0x13b400b84b70802 0xc427801905fa 0xc60028071004a 0xc43ac80330db9)) (q (w 0x9400184ed000a 0xac025403180e2 0x20d432a85dd096e 0xbf427680170ca6) (w 0xc42780710032 0x1aaa015c161000a 0x8c367802b0022 0x6417e84ed002e))))) (q (q (q (q (w 0x1c40128003109e 0x3a2011c031000a 0x1bb448682c10496 0x68c23b83dd0a66) (w 0x19e4033811104ce 0x1d5434d86bf0022 0x5c01880230eb2 0x9400184ed109e)) (q (w 0x194c2ee85a7106a 0x12dc17e80710caa 0x1efa008c0050032 0x1c43f181f507fa) (w 0x5e3af86f10fb2 0x1d7c3df800b0fc5 0x1acc00a84ed00e2 0x22ba005c011002e))) (q (q (w 0x162c08680f902a2 0x4600c82fd0caa 0x114047815902f5 0x424236825100b6) (w 0x3401d80dd0086 0x13c02384e1007a 0xd4402b8368801b 0x202c029872904ae)) (q (w 0x194c41a85f30c96 0x12dc4ae80a3109e 0xbf432a858b022a 0x1eca00bc0690032) (w 0x108400b875301e6 0x2cc01e80210076 0x540b9895d022a 0x19542c58011001a)))) (w 0x12dc17e8411055e 0x1a408683250032 0x11800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,704576),(1,139102516093015),(2,67),(3,316941969718213747270350004249),(4,4295409688),(5,1085490669793320984),(6,7969952807728897564824),(7,306290688420809041223192458876294318424209),(8,8892339566950643933209),(9,14631420108),(10,139104395894943),(12,1056889),(13,8892344072205713932448),(14,132506252427473),(15,1085491219549855889),(19,435612942132255750600689907221388377423897),(20,11419275129165036114145303387490260045741236256797),(22,37783396452461191281434679),(23,40047557442606738820531236679956488223),(26,4464634540025174220822),(27,7708187243804711272844841153962009),(28,37783211944467163999756317),(31,1008859098928046105),(32,1697923586683756569),(36,316944085854902392338986016776),(38,123709353894045),(40,1085484621137961117),(41,6510264345),(46,1085491219549905049),(47,123709756711065),(48,14295441557),(50,72846082666519809974591633),(53,1581209),(54,6711410712),(55,212),(58,14227603480),(59,16107143255),(60,581030329138733121),(61,8215069172475212491024813395255321),(62,86865713807384),(63,8053587992),(67,130856984780959),(79,871613161145237959685225832473),(84,8892344070552821743644),(93,711647910324084761),(94,983065),(100,206721139023976),(103,8322490422),(129,933444573017615676566156099609),(142,1000352270531000332620434505757),(163,56630687752217),(177,711654513232584737),(182,1080930437801107511),(185,1008892088639037473),(197,316949224343213728106392313873),(203,11806492736650255507473),(238,623958353643234665409582178329),(245,1261023840260243473),(269,124825501864207505133060100),(283,38689463587332463089942536),(327,1085491219952541841),(336,1612374435284312092),(348,196822782631960),(377,1612345298226176055),(378,31434469665966105446055953),(382,25233981561),(420,1085491220020060320),(423,10330568511489306730504),(521,38689205305893830237855766),(587,11806492703664571146257),(595,1612349146651205719),(630,2064508),(709,3547417),(740,3547447),(750,3547457),(782,1261055728110739476),(786,3383655),(996,12987084357369814687776),(1026,3383639),(1029,3416445),(1050,3514721),(1060,206716776947813),(1063,16912425077),(1111,153933775577110),(1115,1013398437112299536),(1146,1139534415280119956),(1151,1134992872366907446),(1196,36574286156359588261314568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1d7c3788079000d 0x1e3e68053000a 0x3620882af0019 0x44003810d064a) (w 0x4400340178016 0x186c3e440078016 0x8dc45780290b16 0x3cc02480390826)) (q (w 0x1e436984b50a1a 0x1fac3ec875f0fee 0x1f34029800500d2 0x5c0b98007002a) (w 0x1e005810d0022 0xbcc355806b0edd 0x212400086490c4a 0x1fc03680090032))) (q (q (w 0x51c375400b800e 0x14400640118dba 0x1d840ee86d4801b 0x51c3674015896e) (w 0x3400a80370d7e 0xc086809f0022 0x192c40586550b16 0x194c41a8649100a)) (q (w 0x3625b80190a36 0x4006803f0ea5 0x1d240a3876e801b 0x2c00680bc8023) (w 0x1f82003c06f000e 0x1ef43f38077005a 0x1c3f980070f96 0x1b92003c0070eba)))) (q (q (q (w 0x17428486830316 0x1d4435287b5003e 0x2e3df8019096e 0x70435b8197116d) (w 0x23fc24b8678801b 0x6c0e0800d005e 0x103400f805d003a 0x19542ee800300be)) (q (w 0x1aaa006c01905fa 0x3415c401585e6 0xbf427686490c4a 0x3600580190006) (w 0x17540f081e70435 0x1b4c169832905ea 0x12d413380fb0616 0x1a34378817d0382))) (q (q (w 0x1fac3ec875f0fee 0x17447a801d0036 0x18402f840d003e 0x1bc005800d0d66) (w 0xd43b7400b800e 0x1da403e850901f6 0x1b4035805d00fe 0x189400a400d8012)) (q (w 0x1fc25a80c90c92 0x24006869d0002 0x1c005807500da 0x142403d811c8013) (w 0x9c3da87b90326 0x17242ee84b70ea2 0x6417e86550b16 0xd2400780128017))))) (q (q (q (w 0x2ec21d828f07d6 0x2a40be810d02c6 0x18744ac80b30326 0x12dc03480f3028e) (w 0x6417e86550b16 0x1d5a001c003109e 0xc3aa80cf0206 0x1400c82fd0016)) (q (w 0x1c004806f017a 0x1b7417986ea8007 0x1a1c07981ea800b 0x135c03284a70eae) (w 0x142348087063e 0x10402682a1069e 0x19542c580690022 0x6417e86490c4a))) (w 0x1c0378001017a 0x1fca000c0030012 0x1d743eb87bd02da 0x2)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h20 h28 h36 h42 h44 h56 h63 h114 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R (R (R (R (R Z2697 u84 84) u100 100) u114 114) u115 115) u124 124)
  have good : Claims4 f s2733665 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u20 Z992 20),Z2183,Z3689⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),(R Z2461 u44 44),(R Z3907 u42 42)⟩,⟨Z534,Z1548,(R u57 Z2927 57),Z3989⟩,⟨Z780,(R u37 Z1874 37),Z3428,(R Z4084 u107 107)⟩⟩,⟨⟨Z35,(R u85 Z1066 85),Z2329,Z3780⟩,⟨Z406,(R (R Z1363 u28 28) u59 59),(R Z2619 u59 59),Z3927⟩,⟨Z612,(R u127 Z1595 127),(R Z3129 u63 63),(R Z4009 u56 56)⟩,⟨Z796,(R u37 Z1908 37),Z3510,(R (R Z4114 u42 42) u107 107)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1111 85),Z2371,Z3830⟩,⟨Z476,Z1504,(R u101 (R u85 Z2736 85) 101),Z3946⟩,⟨(R Z669 u69 69),(R Z1655 u128 128),Z3277,Z4045⟩,⟨Z816,(R u37 Z1961 37),Z3570,(R Z4131 u107 107)⟩⟩,⟨⟨(R u36 Z156 36),Z1190,(R u127 Z2411 127),Z3874⟩,⟨Z506,Z1529,(R u127 Z2852 127),Z3967⟩,⟨Z724,Z1765,Z3335,(R Z4063 u91 91)⟩,⟨(R u20 Z896 20),(R Z2035 u56 56),Z3635,(R (R Z4150 u56 56) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R u20 Z1011 20) u28 28),(R (R Z2194 u44 44) u59 59),Z3722⟩,⟨Z334,(R Z1309 u28 28),(R Z2485 u128 128),Z3913⟩,⟨(R (R Z562 u91 91) u107 107),Z1558,(R u57 Z2948 57),(R Z3996 u42 42)⟩,⟨Z784,(R u37 (R Z1888 u5 5) 37),Z3437,(R Z4088 u114 114)⟩⟩,⟨⟨(R u1 Z41 1),Z1076,Z2344,Z3792⟩,⟨Z429,Z1432,(R u20 Z2651 20),(R Z3932 u114 114)⟩,⟨Z617,(R Z1627 u28 28),Z3179,Z4013⟩,⟨Z804,(R u101 Z1932 101),Z3517,(R Z4118 u42 42)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1133 21),Z2375,Z3858⟩,⟨Z486,Z1511,Z2771,(R Z3951 u107 107)⟩,⟨Z684,Z1659,(R (R Z3288 u56 56) u63 63),(R Z4050 u91 91)⟩,⟨Z820,(R u37 Z1972 37),Z3579,Z4136⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R Z1206 u56 56),(R u127 Z2418 127),Z3891⟩,⟨Z517,Z1536,(R (R Z2907 u116 116) u128 128),(R Z3973 u114 114)⟩,⟨Z740,Z1782,Z3372,(R Z4069 u107 107)⟩,⟨Z903,Z2053,Z3644,(R Z4155 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1046 21),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3758⟩,⟨(R Z349 u69 69),(R Z1314 u28 28),Z2551,Z3918⟩,⟨(R (R Z588 u28 28) u44 44),Z1570,(R u57 Z2955 57),Z4000⟩,⟨Z788,(R u101 Z1895 101),Z3458,Z4092⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1083 21),Z2359,Z3816⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1449 21),(R u36 Z2661 36),(R Z3936 u56 56)⟩,⟨Z645,(R Z1632 u28 28),Z3184,Z4036⟩,⟨Z808,(R u101 Z1937 101),Z3524,(R Z4122 u42 42)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1145 21),Z2386,Z3862⟩,⟨Z497,Z1515,Z2794,(R Z3957 u56 56)⟩,⟨Z695,(R u37 (R u1 Z1678 1) 37),Z3321,(R (R Z4055 u91 91) u107 107)⟩,⟨Z830,(R u101 Z2000 101),Z3610,(R (R Z4141 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1222,Z2435,Z3897⟩,⟨Z521,Z1540,(R u57 Z2915 57),(R Z3978 u124 124)⟩,⟨Z749,(R u36 Z1825 36),Z3401,Z4073⟩,⟨(R u20 Z943 20),(R u57 Z2080 57),Z3656,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1060 85),(R u101 Z2304 101),Z3763⟩,⟨Z401,(R (R Z1338 u89 89) u122 122),Z2565,Z3923⟩,⟨Z603,(R u127 Z1583 127),(R (R (R Z3076 u28 28) u44 44) u59 59),(R Z4004 u115 115)⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),Z3475,(R Z4097 u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),Z2367,Z3821⟩,⟨Z465,(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2710 21) 37),Z3941⟩,⟨Z660,Z1637,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4041⟩,⟨Z812,Z1957,Z3563,(R Z4127 u107 107)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1171 85),Z2395,Z3866⟩,⟨Z501,Z1519,(R (R Z2830 u56 56) u63 63),Z3962⟩,⟨Z707,(R u36 Z1728 36),Z3326,(R Z4059 u91 91)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2020,Z3616,(R (R Z4145 u114 114) u124 124)⟩⟩,⟨⟨Z285,(R Z1229 u84 84),(R Z2456 u44 44),(R Z3902 u91 91)⟩,⟨Z529,Z1544,(R u57 Z2923 57),(R Z3985 u91 91)⟩,⟨Z775,(R (R u36 Z1842 36) u44 44),Z3418,Z4077⟩,⟨Z954,(R (R Z2166 u105 105) u122 122),Z3663,Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u20 Z995 20),Z2188,Z3716⟩,⟨Z300,(R u57 Z1248 57),Z2468,(R Z3908 u107 107)⟩,⟨Z538,Z1553,(R u57 Z2928 57),Z3991⟩,⟨Z781,(R u37 Z1878 37),Z3432,Z4085⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1068 85),Z2332,Z3783⟩,⟨(R u1 Z408 1),(R (R Z1364 u28 28) u59 59),(R Z2620 u59 59),(R Z3929 u42 42)⟩,⟨Z613,(R u127 Z1599 127),Z3158,(R Z4010 u56 56)⟩,⟨Z797,(R u37 Z1910 37),Z3512,(R Z4115 u42 42)⟩⟩,⟨⟨(R u1 Z90 1),Z1129,Z2372,Z3833⟩,⟨(R Z481 u42 42),Z1506,(R u101 (R u85 Z2742 85) 101),Z3947⟩,⟨(R Z670 u69 69),(R Z1656 u128 128),Z3280,(R Z4046 u56 56)⟩,⟨Z817,(R u37 Z1969 37),Z3572,(R Z4133 u114 114)⟩⟩,⟨⟨(R u20 Z158 20),(R u20 Z1193 20),Z2412,Z3875⟩,⟨Z512,Z1530,Z2889,(R Z3970 u42 42)⟩,⟨Z730,(R u36 Z1770 36),Z3337,Z4065⟩,⟨(R u20 Z897 20),Z2045,Z3639,(R (R Z4151 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u20 Z1013 20) u28 28),(R (R Z2195 u44 44) u59 59),Z3724⟩,⟨Z335,(R Z1310 u28 28),(R Z2486 u128 128),(R Z3914 u56 56)⟩,⟨(R (R Z564 u91 91) u107 107),Z1559,(R u57 Z2950 57),(R Z3997 u107 107)⟩,⟨Z785,(R u101 Z1889 101),Z3439,(R Z4089 u115 115)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1077 21),Z2345,Z3810⟩,⟨(R u65 Z434 65),(R (R (R Z1442 u84 84) u91 91) u124 124),(R u36 Z2655 36),(R Z3933 u115 115)⟩,⟨Z618,(R Z1628 u28 28),Z3180,Z4014⟩,⟨Z805,(R u101 Z1933 101),Z3519,(R Z4119 u42 42)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),Z2379,Z3859⟩,⟨Z489,Z1512,(R Z2776 u56 56),Z3952⟩,⟨Z690,(R u37 (R u1 Z1666 1) 37),Z3317,(R Z4051 u91 91)⟩,⟨Z821,(R u101 Z1986 101),Z3598,(R Z4137 u56 56)⟩⟩,⟨⟨Z172,Z1216,(R u127 Z2424 127),Z3892⟩,⟨Z518,Z1537,(R Z2908 u116 116),(R Z3974 u115 115)⟩,⟨Z743,Z1785,Z3375,Z4070⟩,⟨Z926,Z2057,Z3649,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1049 21),Z2276,Z3759⟩,⟨(R Z352 u69 69),(R Z1335 u89 89),Z2560,Z3919⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1577 u63 63),(R (R Z3073 u44 44) u59 59),(R Z4001 u114 114)⟩,⟨Z789,(R u101 Z1896 101),Z3465,Z4094⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1085 21),Z2361,Z3817⟩,⟨Z459,(R u85 Z1475 85),(R u20 Z2662 20),(R Z3937 u124 124)⟩,⟨Z647,Z1633,Z3204,Z4037⟩,⟨Z809,(R u101 Z1938 101),Z3525,(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),Z2387,Z3863⟩,⟨Z498,Z1516,(R Z2802 u114 114),(R Z3958 u124 124)⟩,⟨Z698,(R u101 (R u65 Z1692 65) 101),Z3322,(R Z4056 u91 91)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2009,Z3613,(R Z4142 u114 114)⟩⟩,⟨⟨Z261,Z1223,Z2439,Z3898⟩,⟨Z522,Z1541,(R u57 Z2916 57),Z3979⟩,⟨Z769,(R u36 Z1831 36),Z3412,Z4074⟩,⟨(R u20 Z944 20),Z2154,Z3658,(R (R Z4162 u56 56) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1062 85),(R u101 Z2311 101),Z3764⟩,⟨Z403,(R (R Z1339 u89 89) u122 122),(R Z2615 u59 59),(R Z3924 u91 91)⟩,⟨Z607,Z1587,(R (R (R Z3077 u28 28) u44 44) u59 59),Z4006⟩,⟨Z793,Z1905,Z3500,(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),Z2368,Z3823⟩,⟨Z470,Z1500,(R u37 (R u21 Z2716 21) 37),Z3942⟩,⟨(R Z665 u69 69),Z1640,(R (R Z3210 u122 122) u128 128),(R Z4042 u114 114)⟩,⟨Z813,Z1958,Z3564,(R Z4128 u107 107)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1182,Z2400,Z3868⟩,⟨Z502,Z1520,(R u127 Z2840 127),Z3964⟩,⟨Z719,(R Z1737 u42 42),Z3327,(R Z4060 u91 91)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2022 36),Z3618,(R Z4146 u114 114)⟩⟩,⟨⟨Z287,(R Z1230 u84 84),(R Z2457 u44 44),Z3903⟩,⟨Z531,Z1545,(R u57 Z2924 57),(R Z3986 u91 91)⟩,⟨Z776,(R (R u36 Z1843 36) u44 44),Z3422,(R Z4081 u42 42)⟩,⟨Z956,(R (R Z2167 u105 105) u122 122),Z3665,Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u20 Z996 20),(R (R Z2191 u44 44) u59 59),Z3718⟩,⟨(R Z323 u5 5),(R u57 Z1251 57),(R Z2482 u128 128),Z3909⟩,⟨Z539,Z1554,(R (R u57 Z2929 57) u59 59),Z3992⟩,⟨Z782,(R u37 Z1882 37),Z3433,Z4086⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1069 85),Z2333,Z3784⟩,⟨(R u1 Z411 1),(R (R Z1365 u28 28) u59 59),Z2649,(R Z3930 u107 107)⟩,⟨Z614,Z1606,Z3168,(R Z4011 u124 124)⟩,⟨Z798,(R u37 Z1911 37),Z3514,(R (R Z4116 u42 42) u114 114)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),Z2373,Z3835⟩,⟨(R Z483 u42 42),Z1507,Z2753,Z3948⟩,⟨Z671,(R Z1657 u128 128),Z3283,(R Z4047 u124 124)⟩,⟨Z818,(R u37 Z1970 37),Z3577,(R Z4134 u115 115)⟩⟩,⟨⟨(R u36 Z159 36),Z1196,(R u127 Z2416 127),Z3881⟩,⟨Z515,Z1532,Z2895,(R Z3971 u107 107)⟩,⟨Z731,(R u36 Z1773 36),Z3339,Z4066⟩,⟨(R u20 Z898 20),Z2047,Z3641,(R Z4152 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u20 Z1014 20) u28 28),Z2262,Z3752⟩,⟨Z343,(R Z1311 u28 28),(R Z2487 u128 128),(R Z3915 u124 124)⟩,⟨Z565,Z1561,(R u57 Z2951 57),(R Z3998 u107 107)⟩,⟨Z786,(R u101 Z1891 101),Z3447,(R Z4090 u115 115)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1078 21),Z2356,Z3811⟩,⟨(R u65 Z437 65),(R (R (R Z1444 u84 84) u91 91) u124 124),(R u20 Z2656 20),Z3934⟩,⟨Z621,(R Z1629 u28 28),Z3181,(R Z4034 u91 91)⟩,⟨Z806,(R u101 Z1934 101),Z3521,(R (R Z4120 u42 42) u56 56)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),Z2382,Z3860⟩,⟨Z495,Z1513,(R Z2777 u56 56),(R Z3953 u114 114)⟩,⟨Z692,(R u37 (R u1 Z1672 1) 37),Z3318,(R Z4052 u91 91)⟩,⟨Z822,(R u101 Z1987 101),Z3606,(R Z4138 u124 124)⟩⟩,⟨⟨Z178,Z1217,(R u127 Z2428 127),Z3895⟩,⟨Z519,Z1538,(R Z2909 u128 128),Z3976⟩,⟨Z746,Z1791,Z3378,(R Z4071 u114 114)⟩,⟨(R (R Z932 u84 84) u114 114),(R Z2059 u100 100),Z3652,(R Z4157 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1053 21),(R u37 Z2278 37),Z3760⟩,⟨Z369,(R (R Z1336 u89 89) u122 122),Z2562,Z3920⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1579 u63 63),(R (R Z3074 u28 28) u59 59),(R Z4002 u114 114)⟩,⟨Z790,(R u101 Z1898 101),Z3467,(R Z4095 u56 56)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1104 85),Z2362,Z3818⟩,⟨Z460,(R u85 Z1481 85),(R u36 (R u20 Z2663 20) 36),Z3938⟩,⟨Z648,Z1634,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4039 u42 42)⟩,⟨Z810,(R u101 Z1939 101),Z3545,(R (R Z4125 u107 107) u114 114)⟩⟩,⟨⟨Z141,(R u85 Z1158 85),Z2389,Z3864⟩,⟨Z499,Z1517,(R Z2804 u114 114),Z3959⟩,⟨Z700,Z1712,Z3323,(R (R Z4057 u91 91) u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z3614,(R Z4143 u114 114)⟩⟩,⟨⟨(R Z270 u5 5),Z1224,Z2444,Z3899⟩,⟨Z524,Z1542,(R u57 Z2917 57),Z3983⟩,⟨Z772,(R (R u36 Z1839 36) u44 44),Z3413,(R Z4075 u56 56)⟩,⟨(R u20 Z945 20),Z2156,Z3660,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1064 85),(R u101 Z2317 101),Z3775⟩,⟨Z404,Z1353,(R Z2616 u59 59),Z3925⟩,⟨Z610,(R u127 Z1588 127),(R u57 Z3111 57),Z4007⟩,⟨Z794,(R u37 Z1906 37),Z3508,Z4099⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),Z2369,Z3824⟩,⟨Z471,Z1501,(R u37 (R u21 Z2719 21) 37),Z3944⟩,⟨(R Z666 u69 69),Z1644,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4043 u115 115)⟩,⟨Z814,(R u37 Z1959 37),Z3568,(R (R Z4129 u56 56) u107 107)⟩⟩,⟨⟨(R u36 Z154 36),(R u20 Z1187 20),(R Z2406 u63 63),Z3870⟩,⟨Z503,Z1521,(R u127 Z2841 127),(R Z3965 u91 91)⟩,⟨Z720,Z1756,Z3328,(R (R Z4061 u56 56) u91 91)⟩,⟨Z883,Z2026,Z3619,(R Z4148 u115 115)⟩⟩,⟨⟨Z288,(R u57 Z1239 57),(R Z2458 u44 44),Z3904⟩,⟨Z532,Z1546,(R u57 Z2925 57),Z3987⟩,⟨Z777,(R (R u36 Z1844 36) u44 44),Z3424,(R Z4082 u42 42)⟩,⟨Z962,(R (R Z2168 u105 105) u122 122),Z3668,Z962⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u20 Z1001 20),(R (R Z2193 u44 44) u59 59),Z3721⟩,⟨Z331,Z1288,(R Z2484 u128 128),(R Z3911 u115 115)⟩,⟨Z543,Z1556,(R u57 Z2947 57),(R Z3995 u42 42)⟩,⟨Z783,(R u37 Z1885 37),Z3436,(R Z4087 u114 114)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 (R Z1075 u69 69) 85),Z2343,Z3789⟩,⟨(R u1 Z414 1),(R (R Z1366 u28 28) u59 59),(R u36 Z2650 36),Z3931⟩,⟨Z616,Z1609,Z3178,(R Z4012 u124 124)⟩,⟨Z801,(R u37 Z1913 37),Z3515,(R (R Z4117 u42 42) u115 115)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1131 21),Z2374,Z3854⟩,⟨(R Z484 u42 42),Z1510,Z2770,(R Z3950 u42 42)⟩,⟨Z678,(R Z1658 u128 128),(R (R Z3286 u56 56) u63 63),Z4048⟩,⟨Z819,(R u37 Z1971 37),Z3578,Z4135⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u20 Z1199 20),Z2417,Z3888⟩,⟨Z516,Z1533,(R (R Z2906 u116 116) u128 128),Z3972⟩,⟨Z734,(R u36 Z1774 36),Z3341,(R Z4068 u42 42)⟩,⟨(R u20 Z899 20),Z2051,Z3642,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u20 Z1015 20) u28 28),(R (R (R Z2273 u100 100) u107 107) u124 124),Z3756⟩,⟨Z346,(R Z1312 u28 28),(R u57 Z2490 57),Z3916⟩,⟨Z567,Z1565,(R u57 Z2953 57),Z3999⟩,⟨Z787,(R u101 Z1892 101),Z3452,Z4091⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1080 21),Z2358,Z3813⟩,⟨(R u65 Z443 65),(R (R (R Z1445 u84 84) u91 91) u124 124),(R u36 (R u20 Z2657 20) 36),Z3935⟩,⟨(R Z642 u5 5),(R Z1631 u28 28),Z3182,Z4035⟩,⟨Z807,(R u101 Z1936 101),Z3522,(R (R Z4121 u42 42) u124 124)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),Z2383,Z3861⟩,⟨Z496,Z1514,Z2793,(R Z3954 u115 115)⟩,⟨Z693,(R u37 (R u1 Z1677 1) 37),Z3319,(R (R Z4054 u42 42) u91 91)⟩,⟨Z823,(R u101 Z1988 101),Z3608,Z4139⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1218,(R Z2430 u107 107),Z3896⟩,⟨Z520,Z1539,(R (R Z2910 u116 116) u128 128),(R Z3977 u56 56)⟩,⟨Z747,(R u36 Z1822 36),Z3388,(R Z4072 u115 115)⟩,⟨(R u20 Z941 20),(R u57 Z2076 57),Z3654,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 (R Z1059 u5 5) 21),(R u37 Z2291 37),Z3762⟩,⟨Z400,(R (R Z1337 u89 89) u122 122),Z2563,Z3921⟩,⟨(R (R Z591 u28 28) u44 44),Z1582,(R (R (R Z3075 u28 28) u44 44) u59 59),(R Z4003 u115 115)⟩,⟨Z791,(R u101 Z1901 101),Z3469,(R Z4096 u56 56)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1105 85),Z2366,Z3820⟩,⟨Z462,(R u85 Z1487 85),(R u36 (R u20 Z2667 20) 36),Z3940⟩,⟨Z657,Z1635,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4040 u107 107)⟩,⟨Z811,(R u101 Z1940 101),Z3546,(R (R Z4126 u107 107) u115 115)⟩⟩,⟨⟨(R u20 Z149 20),(R u85 Z1169 85),Z2391,Z3865⟩,⟨Z500,Z1518,Z2806,Z3961⟩,⟨Z703,(R u36 Z1724 36),Z3325,(R (R Z4058 u91 91) u115 115)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2016 36),Z3615,(R (R Z4144 u56 56) u114 114)⟩⟩,⟨⟨Z284,Z1228,Z2450,Z3901⟩,⟨Z528,Z1543,(R u57 Z2918 57),Z3984⟩,⟨Z773,(R (R u36 Z1840 36) u44 44),Z3417,(R Z4076 u124 124)⟩,⟨(R u20 Z946 20),(R (R Z2164 u105 105) u122 122),Z3661,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1065 85),(R (R Z2325 u105 105) u125 125),Z3776⟩,⟨Z405,Z1358,(R Z2618 u59 59),Z3926⟩,⟨Z611,(R u127 Z1589 127),(R u57 Z3112 57),Z4008⟩,⟨Z795,(R u37 Z1907 37),Z3509,Z4100⟩⟩,⟨⟨Z87,(R u85 Z1110 85),Z2370,Z3825⟩,⟨Z473,Z1503,(R u37 (R u21 Z2720 21) 37),(R Z3945 u91 91)⟩,⟨(R Z668 u69 69),(R Z1654 u128 128),Z3276,Z4044⟩,⟨Z815,(R u37 Z1960 37),Z3569,(R (R Z4130 u107 107) u124 124)⟩⟩,⟨⟨(R u20 Z155 20),(R u20 Z1188 20),(R Z2408 u63 63),Z3873⟩,⟨Z504,Z1527,Z2842,Z3966⟩,⟨Z723,(R (R Z1761 u100 100) u114 114),Z3331,(R (R Z4062 u91 91) u124 124)⟩,⟨(R u20 Z894 20),(R u36 Z2029 36),Z3620,(R Z4149 u115 115)⟩⟩,⟨⟨Z291,(R u57 Z1242 57),(R Z2460 u44 44),Z3905⟩,⟨Z533,Z1547,(R u57 Z2926 57),Z3988⟩,⟨Z778,(R u37 Z1873 37),Z3427,(R Z4083 u107 107)⟩,⟨(R u20 Z990 20),(R Z2169 u122 122),Z3670,(R u20 Z990 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
